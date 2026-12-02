/-! Finite algebra for the extreme-rank Bessel factor. Elementary products
are cleared of their common Laurent denominator before comparing them. -/

namespace StanleyExtremeRank

structure Matrix where
  a : Int
  b : Int
  c : Int
  d : Int

def mul (M N : Matrix) : Matrix :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def power (M : Matrix) : Nat → Matrix
  | 0 => ⟨1, 0, 0, 1⟩
  | n + 1 => mul M (power M n)

def trace (M : Matrix) : Int := M.a + M.d

def det (M : Matrix) : Int := M.a * M.d - M.b * M.c

theorem trace_recurrence (M : Matrix) (n : Nat) :
    trace (power M (n + 2)) =
      trace M * trace (power M (n + 1)) - det M * trace (power M n) := by
  simp only [show power M (n + 2) = mul M (mul M (power M n)) from rfl,
    show power M (n + 1) = mul M (power M n) from rfl, mul, trace, det]
  grind

/-- The power sum is the trace, with two counting multiplicity at order zero. -/
theorem trace_power (M : Matrix) (r s : Int)
    (hsum : r + s = trace M) (hprod : r * s = det M) (n : Nat) :
    trace (power M n) = r ^ n + s ^ n := by
  have step (m : Nat) :
      r ^ (m + 2) + s ^ (m + 2) =
      (r + s) * (r ^ (m + 1) + s ^ (m + 1)) - (r * s) * (r ^ m + s ^ m) := by
    simp only [Int.pow_succ]
    grind
  have aux (m : Nat) :
      trace (power M m) = r ^ m + s ^ m ∧
      trace (power M (m + 1)) = r ^ (m + 1) + s ^ (m + 1) := by
    induction m with
    | zero => simp [power, mul, trace, Int.pow_succ] at hsum ⊢
              omega
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      change trace (power M (m + 2)) = r ^ (m + 2) + s ^ (m + 2)
      rw [trace_recurrence, ih.1, ih.2, ← hsum, ← hprod, ← step]
  exact (aux n).1

def besselMatrix (u v : Int) : Matrix := ⟨1 + u, 1, v, v⟩

theorem bessel_trace_det (u v : Int) :
    trace (besselMatrix u v) = 1 + u + v ∧ det (besselMatrix u v) = u * v := by
  simp only [besselMatrix, trace, det]
  grind

private def nonnegEntries (M : Matrix) : Prop :=
  0 ≤ M.a ∧ 0 ≤ M.b ∧ 0 ≤ M.c ∧ 0 ≤ M.d

private theorem mul_nonneg {M N : Matrix} (hm : nonnegEntries M) (hn : nonnegEntries N) :
    nonnegEntries (mul M N) := by
  obtain ⟨ha, hb, hc, hd⟩ := hm
  obtain ⟨he, hf, hg, hh⟩ := hn
  exact ⟨Int.add_nonneg (Int.mul_nonneg ha he) (Int.mul_nonneg hb hg),
    Int.add_nonneg (Int.mul_nonneg ha hf) (Int.mul_nonneg hb hh),
    Int.add_nonneg (Int.mul_nonneg hc he) (Int.mul_nonneg hd hg),
    Int.add_nonneg (Int.mul_nonneg hc hf) (Int.mul_nonneg hd hh)⟩

/-- Every trace of a power of the Bessel matrix is nonnegative. -/
theorem bessel_trace_nonneg (u v : Int) (hu : 0 ≤ u) (hv : 0 ≤ v) (n : Nat) :
    0 ≤ trace (power (besselMatrix u v) n) := by
  have hm : nonnegEntries (besselMatrix u v) :=
    ⟨Int.add_nonneg (by decide) hu, (by decide : (0 : Int) ≤ 1), hv, hv⟩
  have hp : nonnegEntries (power (besselMatrix u v) n) := by
    induction n with
    | zero => simp [power, nonnegEntries]
    | succ n ih => exact mul_nonneg hm ih
  exact Int.add_nonneg hp.1 hp.2.2.2

def traceTwo (u v : Int) : Int := 1 + 2 * (u + v) + u ^ 2 + v ^ 2

def traceThree (u v : Int) : Int :=
  1 + 3 * (u + v) + 3 * (u ^ 2 + u * v + v ^ 2) + u ^ 3 + v ^ 3

theorem width_three_trace_identities (u v : Int) :
    (1 + u + v) ^ 2 - 2 * (u * v) = traceTwo u v ∧
    (1 + u + v) ^ 3 - 3 * (1 + u + v) * (u * v) = traceThree u v := by
  simp only [traceTwo, traceThree]
  constructor <;> grind

/-- Width-three elementary expansion with the two cancellation polynomials
already written with positive coefficients. Here h*k = u*v. -/
theorem width_three_factor (x y z h k u v : Int) (hprod : h * k = u * v) :
    let g := 1 + u + v
    let e₁ := x + y + z
    let e₂ := x*y + x*z + y*z
    let d := x*y*z
    (h*x^2 + g*x + k) * (h*y^2 + g*y + k) * (h*z^2 + g*z + k) =
      d * traceThree u v + h * e₁ * d * traceTwo u v + k * e₂ * traceTwo u v
      + g*h^2*e₂*d + g*k^2*e₁ + g*h*k*e₁*e₂
      + h^3*d^2 + k^3 + h^2*k*e₂^2 + h*k^2*e₁^2 := by
  dsimp only
  rw [← (width_three_trace_identities u v).1, ← (width_three_trace_identities u v).2,
    ← hprod]
  grind

#print axioms trace_recurrence
#print axioms trace_power
#print axioms bessel_trace_det
#print axioms bessel_trace_nonneg
#print axioms width_three_trace_identities
#print axioms width_three_factor

end StanleyExtremeRank
