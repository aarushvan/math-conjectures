/-! The dimension-five residue witness, its exact density comparison, and the
finite interval decomposition used to count edges in Phan's boxes. -/

namespace PhanFiniteBlocks

def lowerMasks : Fin 8 → Nat :=
  fun r => #[27, 28, 27, 14, 25, 13, 11, 13][r.val]!

def upperMasks : Fin 8 → Nat :=
  fun r => #[30, 23, 30, 23, 29, 23, 15, 23][r.val]!

def labels : Fin 5 → Nat :=
  fun i => #[6, 4, 5, 5, 0][i.val]!

def residue (phase : Int) : Fin 8 :=
  ⟨(phase % 8).toNat, by omega⟩

def squareUpper (r : Fin 8) (i j : Fin 5) : Fin 8 :=
  ⟨(r.val + labels i + labels j) % 8, Nat.mod_lt _ (by decide)⟩

theorem square_residue (phase : Int) (i j : Fin 5) :
    residue (phase + (labels i : Int) + (labels j : Int)) =
      squareUpper (residue phase) i j := by
  apply Fin.ext
  simp only [residue, squareUpper]
  grind [Int.emod_add_emod, Int.toNat_emod, Int.toNat_of_nonneg]

def keeps (mask : Nat) (i : Fin 5) : Bool := mask.testBit i.val

/-- Every translated square loses an edge in the eight-residue model. -/
theorem residue_square_hit :
    ∀ (r : Fin 8) (i j : Fin 5), i < j →
      ¬ (keeps (lowerMasks r) i = true ∧ keeps (lowerMasks r) j = true ∧
         keeps (upperMasks (squareUpper r i j)) i = true ∧
         keeps (upperMasks (squareUpper r i j)) j = true) := by
  decide

def degree (mask : Nat) : Nat :=
  ((List.finRange 5).filter (keeps mask)).length

def intervalSum (weight : Int → Nat) (start : Int) : Nat → Nat
  | 0 => 0
  | length + 1 => intervalSum weight start length + weight (start + length)

theorem interval_append (weight : Int → Nat) (start : Int) (m n : Nat) :
    intervalSum weight start (m + n) =
      intervalSum weight start m + intervalSum weight (start + m) n := by
  induction n with
  | zero => simp [intervalSum]
  | succ n ih =>
    rw [Nat.add_succ, intervalSum, intervalSum, ih]
    rw [show start + (↑(m + n) : Int) = start + m + n by omega, Nat.add_assoc]

/-- Each complete block has the same mass. The remaining interval begins
immediately after the complete blocks, even when the starting point is negative. -/
theorem finite_block_decomposition (weight : Int → Nat) (size mass : Nat)
    (block : ∀ start, intervalSum weight start size = mass)
    (start : Int) (length : Nat) :
    intervalSum weight start length =
      (length / size) * mass +
        intervalSum weight (start + ↑(size * (length / size))) (length % size) := by
  have full (k : Nat) : intervalSum weight start (size * k) = k * mass := by
    induction k with
    | zero => simp [intervalSum]
    | succ k ih => rw [Nat.mul_succ, interval_append, ih, block, Nat.succ_mul]
  conv => lhs; rw [← Nat.mod_add_div length size, Nat.add_comm]
  rw [interval_append, full]

def fiberDegree (masks : Fin 8 → Nat) (phase x : Int) : Nat :=
  degree (masks (residue (phase + 5 * x)))

private theorem shift_block (masks : Fin 8 → Nat) (phase start : Int) (length : Nat) :
    intervalSum (fiberDegree masks phase) start length =
      intervalSum (fiberDegree masks (phase + 5 * start)) 0 length := by
  induction length with
  | zero => rfl
  | succ length ih =>
    simp only [intervalSum, ih, fiberDegree, Int.zero_add]
    rw [show phase + 5 * (start + length) = (phase + 5 * start) + 5 * length by omega]

private theorem reduce_block (masks : Fin 8 → Nat) (phase : Int) (length : Nat) :
    intervalSum (fiberDegree masks phase) 0 length =
      intervalSum (fiberDegree masks (phase % 8)) 0 length := by
  induction length with
  | zero => rfl
  | succ length ih => simp [intervalSum, ih, fiberDegree, residue]

theorem residue_block_totals (phase start : Int) :
    intervalSum (fiberDegree lowerMasks phase) start 8 = 26 ∧
      intervalSum (fiberDegree upperMasks phase) start 8 = 32 := by
  have finite : ∀ r : Fin 8,
      intervalSum (fiberDegree lowerMasks r.val) 0 8 = 26 ∧
        intervalSum (fiberDegree upperMasks r.val) 0 8 = 32 := by
    decide
  rw [shift_block, reduce_block, shift_block upperMasks, reduce_block upperMasks]
  have h := finite (residue (phase + 5 * start))
  have cast : ((residue (phase + 5 * start)).val : Int) = (phase + 5 * start) % 8 := by
    exact Int.toNat_of_nonneg (by omega)
  rwa [cast] at h

/-- All fibers have uniform complete blocks, with the remaining short tails explicit. -/
theorem fiber_counts (phase start : Int) (length : Nat) :
    let tail := start + ↑(8 * (length / 8))
    intervalSum (fiberDegree lowerMasks phase) start length =
      (length / 8) * 26 + intervalSum (fiberDegree lowerMasks phase) tail (length % 8) ∧
    intervalSum (fiberDegree upperMasks phase) start length =
      (length / 8) * 32 + intervalSum (fiberDegree upperMasks phase) tail (length % 8) := by
  exact ⟨finite_block_decomposition _ 8 26 (fun x => (residue_block_totals phase x).1)
    start length, finite_block_decomposition _ 8 32
    (fun x => (residue_block_totals phase x).2) start length⟩

/-- With K = 58 and E = 80, this is the squared comparison
5 * (2K - E)^2 > E^2 and the positivity needed before taking square roots. -/
theorem density_exceeds_threshold :
    80 < 2 * (26 + 32) ∧ 80 ^ 2 < 5 * (2 * (26 + 32) - 80) ^ 2 := by
  decide

/-- For degrees k from zero through five, binomial(k, 2) + 6 is at least 3k. -/
theorem degree_wedge_bound :
    ∀ k : Fin 6, 3 * k.val ≤ k.val * (k.val - 1) / 2 + 6 := by
  decide

#print axioms square_residue
#print axioms residue_square_hit
#print axioms finite_block_decomposition
#print axioms residue_block_totals
#print axioms fiber_counts
#print axioms density_exceeds_threshold
#print axioms degree_wedge_bound

end PhanFiniteBlocks
