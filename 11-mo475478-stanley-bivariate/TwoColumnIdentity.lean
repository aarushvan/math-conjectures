/-! The factorial cancellation in TWO_COLUMN_PROOF.md, over natural numbers. -/

namespace StanleyTwoColumn

def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

/-- Pascal's triangle, with out-of-range coefficients zero. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_diag (n : Nat) : choose n n = 1 := by
  have above (n k : Nat) (h : n < k) : choose n k = 0 := by
    induction n generalizing k with
    | zero => cases k <;> simp_all [choose]
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k =>
        simp [choose, ih k (by omega), ih (k + 1) (by omega)]
  induction n with
  | zero => rfl
  | succ n ih => simp [choose, ih, above n (n + 1) (by omega)]

theorem choose_mul_factorials (a b : Nat) :
    choose (a + b) a * (factorial a * factorial b) = factorial (a + b) := by
  induction a generalizing b with
  | zero => simp [choose, factorial]
  | succ a ihA =>
    induction b with
    | zero => simp [choose_diag, factorial]
    | succ b ihB =>
      have index : a + 1 + b = a + b + 1 := by omega
      have stepA := ihA (b + 1)
      rw [index] at ihB
      rw [Nat.add_succ] at stepA
      calc
        _ = (choose (a + b + 1) a + choose (a + b + 1) (a + 1)) *
            (factorial (a + 1) * factorial (b + 1)) := by
              rw [Nat.add_succ, index]
              rfl
        _ = (a + 1) * (choose (a + b + 1) a *
              (factorial a * factorial (b + 1))) +
            (b + 1) * (choose (a + b + 1) (a + 1) *
              (factorial (a + 1) * factorial b)) := by
              rw [Nat.add_mul]
              congr 1
              · conv => lhs; rw [show factorial (a + 1) = (a + 1) * factorial a from rfl]
                ac_rfl
              · conv => lhs; rw [show factorial (b + 1) = (b + 1) * factorial b from rfl]
                ac_rfl
        _ = factorial (a + 1 + (b + 1)) := by
              rw [stepA, ihB, ← Nat.add_mul, Nat.add_succ, index, factorial]
              rfl

theorem factorial_pos (n : Nat) : 0 < factorial n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ n) ih

/-- The width-two factorial cancellation with N = l + k. -/
theorem binomial_balance_split (l k h : Nat) :
    (choose ((l + k) + 2 * h) (l + h) * choose (l + k) l) *
        (factorial ((l + k) + h) * factorial ((l + k) + h)) =
    (choose ((l + k) + h) l * choose ((l + k) + h) k) *
        (factorial (l + k) * factorial ((l + k) + 2 * h)) := by
  have p := choose_mul_factorials (l + h) (k + h)
  have q := choose_mul_factorials l k
  have u := choose_mul_factorials l (k + h)
  have v := choose_mul_factorials k (l + h)
  rw [show l + h + (k + h) = l + k + 2 * h by omega] at p
  rw [show l + (k + h) = l + k + h by omega] at u
  rw [show k + (l + h) = l + k + h by omega] at v
  let d := (factorial (l + h) * factorial (k + h)) * (factorial l * factorial k)
  have positive : 0 < d :=
    Nat.mul_pos (Nat.mul_pos (factorial_pos _) (factorial_pos _))
      (Nat.mul_pos (factorial_pos _) (factorial_pos _))
  apply Nat.eq_of_mul_eq_mul_right positive
  calc
    _ = ((choose (l + k + 2 * h) (l + h) *
            (factorial (l + h) * factorial (k + h))) *
          (choose (l + k) l * (factorial l * factorial k))) *
          (factorial (l + k + h) * factorial (l + k + h)) := by
            dsimp [d]
            ac_rfl
    _ = (factorial (l + k + 2 * h) * factorial (l + k)) *
          (factorial (l + k + h) * factorial (l + k + h)) := by rw [p, q]
    _ = (factorial (l + k + 2 * h) * factorial (l + k)) *
          ((choose (l + k + h) l * (factorial l * factorial (k + h))) *
            (choose (l + k + h) k * (factorial k * factorial (l + h)))) := by rw [u, v]
    _ = _ := by
      dsimp [d]
      ac_rfl

/-- Cross-multiplied form of the binomial identity in the two-column proof. -/
theorem binomial_balance (N h l : Nat) (bound : l ≤ N) :
    (choose (N + 2 * h) (l + h) * choose N l) *
        (factorial (N + h) * factorial (N + h)) =
    (choose (N + h) l * choose (N + h) (N - l)) *
        (factorial N * factorial (N + 2 * h)) := by
  have result := binomial_balance_split l (N - l) h
  rwa [show l + (N - l) = N by omega] at result

#print axioms binomial_balance

end StanleyTwoColumn
