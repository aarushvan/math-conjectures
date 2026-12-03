/-! Johnston's rescaled m = 3, k = 2 lower bound for arbitrary finite
lists of rational entries, including negative entries. -/

namespace JohnstonM3

def elementary : Nat → List Rat → Rat
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, y :: ys => elementary (k + 1) ys + y * elementary k ys

def weightedSquares : List Rat → Rat
  | [] => 0
  | y :: ys => y ^ 2 * (1 - y) + weightedSquares ys

theorem weightedSquares_nonneg (ys : List Rat) (hle : ∀ y ∈ ys, y ≤ 1) :
    0 ≤ weightedSquares ys := by
  induction ys with
  | nil => decide
  | cons y ys ih =>
    have hy : y ≤ 1 := hle y (by simp)
    have hsub : 0 ≤ 1 - y := by grind
    have hsq : 0 ≤ y ^ 2 := by
      by_cases hn : 0 ≤ y
      · exact Rat.pow_nonneg hn
      · have hp : 0 ≤ -y := by grind
        have h : 0 ≤ (-y) ^ 2 := Rat.pow_nonneg hp
        grind
    exact Rat.add_nonneg (Rat.mul_nonneg hsq hsub)
      (ih fun z hz => hle z (List.mem_cons_of_mem y hz))

theorem weightedSquares_identity (ys : List Rat) :
    weightedSquares ys =
      elementary 1 ys ^ 2 - 2 * elementary 2 ys -
      (elementary 1 ys ^ 3 - 3 * elementary 1 ys * elementary 2 ys +
        3 * elementary 3 ys) := by
  induction ys with
  | nil => simp [weightedSquares, elementary] <;> grind
  | cons y ys ih =>
    simp only [weightedSquares, elementary, ih]
    grind

theorem e2_lower_bound (ys : List Rat) (hle : ∀ y ∈ ys, y ≤ 1)
    (hsum : elementary 1 ys = 2) (he3 : 0 ≤ elementary 3 ys) :
    1 ≤ elementary 2 ys := by
  have hn := weightedSquares_nonneg ys hle
  rw [weightedSquares_identity, hsum] at hn
  grind

#print axioms weightedSquares_nonneg
#print axioms weightedSquares_identity
#print axioms e2_lower_bound

end JohnstonM3
