/-! The largest-first reduction for the {132, 213}-avoiding stack sort.
Stacks are written in top-to-bottom order. -/

namespace Berlow132213

def forbidden (x a b : Nat) : Bool :=
  decide (x < b ∧ b < a ∨ a < x ∧ x < b)

def blocked (x : Nat) : List Nat → Bool
  | [] => false
  | a :: rest => rest.any (forbidden x a) || blocked x rest

def containsForbidden : List Nat → Bool
  | [] => false
  | x :: rest => blocked x rest || containsForbidden rest

theorem literal_push_test (x : Nat) (stack : List Nat)
    (h : containsForbidden stack = false) :
    containsForbidden (x :: stack) = blocked x stack := by
  simp [containsForbidden, h]

def classicalBlocked (x : Nat) : List Nat → Bool
  | [] => false
  | a :: _ => decide (a < x)

/-- The first component is the retained stack, the second the emitted prefix. -/
def release (test : Nat → List Nat → Bool) (x : Nat) :
    List Nat → List Nat × List Nat
  | [] => ([], [])
  | a :: rest =>
    if test x (a :: rest) then
      let (kept, popped) := release test x rest
      (kept, a :: popped)
    else (a :: rest, [])

def run (test : Nat → List Nat → Bool) : List Nat → List Nat → List Nat
  | [], stack => stack
  | x :: xs, stack =>
    let (kept, popped) := release test x stack
    popped ++ run test xs (x :: kept)

def sort (xs : List Nat) : List Nat := run blocked xs []

def classical (xs : List Nat) : List Nat := run classicalBlocked xs []

def literalTest (x : Nat) (stack : List Nat) : Bool :=
  containsForbidden (x :: stack)

private theorem safe_tail (a : Nat) (stack : List Nat)
    (hsafe : containsForbidden (a :: stack) = false) :
    containsForbidden stack = false :=
  (Bool.or_eq_false_iff.mp hsafe).2

private theorem release_literal (x : Nat) (stack : List Nat)
    (hsafe : containsForbidden stack = false) :
    release literalTest x stack = release blocked x stack := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    have htest := literal_push_test x (a :: as) hsafe
    change literalTest x (a :: as) = blocked x (a :: as) at htest
    simp [release, htest, ih (safe_tail a as hsafe)]

private theorem release_safe (x : Nat) (stack : List Nat)
    (hsafe : containsForbidden stack = false) :
    containsForbidden (x :: (release blocked x stack).1) = false := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    by_cases hp : blocked x (a :: as) = true
    · simpa [release, hp] using ih (safe_tail a as hsafe)
    · simp [release, hp, literal_push_test x (a :: as) hsafe]

private theorem run_literal (xs stack : List Nat) (hsafe : containsForbidden stack = false) :
    run literalTest xs stack = run blocked xs stack := by
  induction xs generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    simp only [run, release_literal x stack hsafe,
      ih (x :: (release blocked x stack).1) (release_safe x stack hsafe)]

theorem sort_literal_eq (xs : List Nat) : run literalTest xs [] = sort xs :=
  run_literal xs [] rfl

private theorem release_partition (test : Nat → List Nat → Bool) (x : Nat)
    (stack : List Nat) :
    (release test x stack).2 ++ (release test x stack).1 = stack := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    by_cases h : test x (a :: as) = true
    · simp [release, h, ih]
    · simp [release, h]

private theorem release_sublist (test : Nat → List Nat → Bool) (x : Nat)
    (stack : List Nat) : (release test x stack).1.Sublist stack := by
  have h := List.sublist_append_right (release test x stack).2 (release test x stack).1
  rwa [release_partition] at h

private theorem run_perm (test : Nat → List Nat → Bool) (input stack : List Nat) :
    (run test input stack).Perm (input ++ stack) := by
  induction input generalizing stack with
  | nil => simp [run]
  | cons x xs ih =>
    let result := release test x stack
    have h₁ := (ih (x :: result.1)).append_left result.2
    have h₂ : (xs ++ x :: result.1).Perm (x :: (xs ++ result.1)) := List.perm_middle
    have h₃ : (result.2 ++ x :: (xs ++ result.1)).Perm
        (x :: (result.2 ++ (xs ++ result.1))) := List.perm_middle
    have h₄ : (result.2 ++ xs ++ result.1).Perm (xs ++ result.2 ++ result.1) :=
      (List.perm_append_comm).append_right _
    have h := h₁.trans ((h₂.append_left _).trans (h₃.trans
      ((by simpa [List.append_assoc] using h₄ : (result.2 ++ (xs ++ result.1)).Perm
        (xs ++ (result.2 ++ result.1))).cons x)))
    change (run test (x :: xs) stack).Perm (x :: xs ++ stack)
    simpa [run, result, release_partition] using h

theorem sort_perm (xs : List Nat) : (sort xs).Perm xs := by
  simpa [sort] using run_perm blocked xs []

private theorem release_bottom (x b : Nat) (stack : List Nat) :
    ∃ kept, (release blocked x (stack ++ [b])).1 = kept ++ [b] := by
  induction stack with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
    by_cases h : blocked x (a :: (as ++ [b])) = true
    · simpa [release, h] using ih
    · exact ⟨a :: as, by simp [release, h]⟩

private theorem run_bottom (b : Nat) (input stack : List Nat) :
    ∃ out, run blocked input (stack ++ [b]) = out ++ [b] := by
  induction input generalizing stack with
  | nil => exact ⟨stack, rfl⟩
  | cons x xs ih =>
    let r := release blocked x (stack ++ [b])
    obtain ⟨kept, hk⟩ : ∃ kept, r.1 = kept ++ [b] := release_bottom x b stack
    obtain ⟨out, ho⟩ := ih (x :: kept)
    refine ⟨r.2 ++ out, ?_⟩
    change r.2 ++ run blocked xs (x :: r.1) = (r.2 ++ out) ++ [b]
    rw [hk, ← List.cons_append, ho, List.append_assoc]

theorem sort_last_eq_head (x : Nat) (xs : List Nat) :
    (sort (x :: xs)).getLast? = some x := by
  obtain ⟨out, ho⟩ := run_bottom x xs []
  change (run blocked xs [x]).getLast? = some x
  rw [show [x] = [] ++ [x] from rfl, ho, List.getLast?_append]
  rfl

private theorem no_block_on_increasing (x : Nat) (stack : List Nat)
    (hinc : stack.Pairwise (· ≤ ·)) (hmin : ∀ y ∈ stack, x ≤ y) :
    blocked x stack = false := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    rw [List.pairwise_cons] at hinc
    have htail := ih hinc.2 fun y hy => hmin y (List.mem_cons_of_mem _ hy)
    have ha := hmin a (by simp)
    have hpair : as.any (forbidden x a) = false := by
      apply List.any_eq_false.mpr
      intro b hb
      have hab := hinc.1 b hb
      simp [forbidden]
      omega
    simp [blocked, hpair, htail]

private theorem blocked_max_bottom (x b : Nat) (stack : List Nat)
    (hx : x < b) (hinc : stack.Pairwise (· ≤ ·))
    (hlt : ∀ y ∈ stack, y < b) :
    blocked x (stack ++ [b]) = classicalBlocked x stack := by
  cases stack with
  | nil => rfl
  | cons a as =>
    by_cases ha : a < x
    · have h : (as ++ [b]).any (forbidden x a) = true :=
        List.any_eq_true.mpr ⟨b, by simp, by simp [forbidden, ha, hx]⟩
      simp [blocked, classicalBlocked, h, ha]
    · have hsort : ((a :: as) ++ [b]).Pairwise (· ≤ ·) := by
        refine List.pairwise_append.mpr ⟨hinc, by simp, ?_⟩
        intro y hy z hz
        have hz' : z = b := by simpa using hz
        exact hz' ▸ Nat.le_of_lt (hlt y hy)
      have hbound : ∀ y ∈ (a :: as) ++ [b], x ≤ y := by
        intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · have hxy : x ≤ a := by omega
          exact (List.mem_cons.mp hy).elim (fun he => he ▸ hxy) fun hm =>
            Nat.le_trans hxy ((List.pairwise_cons.mp hinc).1 y hm)
        · have : y = b := by simpa using hy
          omega
      have hpass := no_block_on_increasing x _ hsort hbound
      change blocked x (a :: (as ++ [b])) = false at hpass
      simpa [classicalBlocked, ha] using hpass

private theorem release_max_bottom (x b : Nat) (stack : List Nat)
    (hx : x < b) (hinc : stack.Pairwise (· ≤ ·))
    (hlt : ∀ y ∈ stack, y < b) :
    release blocked x (stack ++ [b]) =
      ((release classicalBlocked x stack).1 ++ [b], (release classicalBlocked x stack).2) := by
  induction stack with
  | nil => rfl
  | cons a as ih =>
    have hsame := blocked_max_bottom x b (a :: as) hx hinc hlt
    change blocked x (a :: (as ++ [b])) = classicalBlocked x (a :: as) at hsame
    by_cases hp : classicalBlocked x (a :: as) = true
    · have hrec := ih (List.pairwise_cons.mp hinc).2
        fun y hy => hlt y (List.mem_cons_of_mem _ hy)
      simp [release, hsame, hp, hrec]
    · simp [release, hsame, hp]

private theorem classical_release_lower_bound (x : Nat) (stack : List Nat)
    (hinc : stack.Pairwise (· ≤ ·)) :
    ∀ y ∈ (release classicalBlocked x stack).1, x ≤ y := by
  induction stack with
  | nil => simp [release]
  | cons a as ih =>
    by_cases ha : a < x
    · simpa [release, classicalBlocked, ha] using ih (List.pairwise_cons.mp hinc).2
    · intro y hy
      have hy' : y ∈ a :: as := by simpa [release, classicalBlocked, ha] using hy
      have hxa : x ≤ a := by omega
      exact (List.mem_cons.mp hy').elim (fun he => he ▸ hxa) fun hm =>
        Nat.le_trans hxa ((List.pairwise_cons.mp hinc).1 y hm)

private theorem run_max_bottom (b : Nat) (input stack : List Nat)
    (hin : ∀ y ∈ input, y < b) (hinc : stack.Pairwise (· ≤ ·))
    (hlt : ∀ y ∈ stack, y < b) :
    run blocked input (stack ++ [b]) = run classicalBlocked input stack ++ [b] := by
  induction input generalizing stack with
  | nil => rfl
  | cons x xs ih =>
    have hx := hin x (by simp)
    let kept := (release classicalBlocked x stack).1
    have hsub : kept.Sublist stack := release_sublist classicalBlocked x stack
    have hn : (x :: kept).Pairwise (· ≤ ·) := List.pairwise_cons.mpr
      ⟨classical_release_lower_bound x stack hinc, hinc.sublist hsub⟩
    have hl : ∀ y ∈ x :: kept, y < b := fun y hy =>
      (List.mem_cons.mp hy).elim (fun he => he ▸ hx) fun hm => hlt y (hsub.subset hm)
    have hrec := ih (x :: kept) (fun y hy => hin y (List.mem_cons_of_mem _ hy)) hn hl
    simp only [run, release_max_bottom x b stack hx hinc hlt]
    change _ ++ run blocked xs ((x :: kept) ++ [b]) =
      (_ ++ run classicalBlocked xs (x :: kept)) ++ [b]
    rw [hrec, List.append_assoc]

/-- After any largest-first state, the output is a West image followed by
the maximum. This is the state-space reduction used by the exact verifier. -/
theorem sort_max_start (b : Nat) (xs : List Nat) (h : ∀ y ∈ xs, y < b) :
    sort (b :: xs) = classical xs ++ [b] :=
  run_max_bottom b xs [] h (by simp) (by simp)

#print axioms literal_push_test
#print axioms sort_literal_eq
#print axioms sort_perm
#print axioms sort_last_eq_head
#print axioms sort_max_start

end Berlow132213
