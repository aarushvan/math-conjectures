/-
  Gus Wiseman's conjecture for OEIS A384350.
  https://oeis.org/A384350
  Finite sets and strict partitions are represented by decreasing lists.
-/

namespace WisemanA384350

def IsSubset (n : Nat) (S : List Nat) : Prop :=
  S.Pairwise (· > ·) ∧ ∀ x ∈ S, 0 < x ∧ x ≤ n

def StrictPartition (x : Nat) (parts : List Nat) : Prop :=
  parts.Pairwise (· > ·) ∧ (∀ y ∈ parts, 0 < y) ∧ parts.sum = x

def HasNonElementSum (n : Nat) (S : List Nat) : Prop :=
  ∃ x ∈ S, ∃ parts : List Nat, StrictPartition x parts ∧
    ∀ y ∈ parts, y ≤ n ∧ y ∉ S

def DisjointFamily (S : List Nat) (P : Nat → List Nat) : Prop :=
  (∀ x ∈ S, StrictPartition x (P x)) ∧
  ∀ x ∈ S, ∀ z ∈ S, x ≠ z → ∀ y ∈ P x, y ∉ P z

def HasTwoFamilies (S : List Nat) : Prop :=
  ∃ P Q : Nat → List Nat, DisjointFamily S P ∧ DisjointFamily S Q ∧
    ∃ x ∈ S, P x ≠ Q x

private theorem sum_pos_of_nonempty {parts : List Nat}
    (h : ∀ y ∈ parts, 0 < y) (hne : parts ≠ []) : 0 < parts.sum := by
  cases parts with
  | nil => exact (hne rfl).elim
  | cons y ys =>
    have hy := h y List.mem_cons_self
    simp only [List.sum_cons]
    omega

private theorem perm_sum {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem part_lt {x y : Nat} {parts : List Nat}
    (h : StrictPartition x parts) (hn : parts ≠ [x]) (hy : y ∈ parts) : y < x := by
  have hp := List.perm_cons_erase hy
  have he := perm_sum hp
  have hsum : x = y + (parts.erase y).sum := by simpa [h.2.2] using he
  have hne : parts.erase y ≠ [] := by
    intro hz
    simp [hz] at hsum
    rw [hz, ← hsum] at hp
    exact hn (List.perm_singleton.mp hp)
  have hpos := sum_pos_of_nonempty (fun z hz => h.2.1 z (List.mem_of_mem_erase hz)) hne
  omega

private theorem least_witness (p : Nat → Prop) (x : Nat) (hx : p x) :
    ∃ z, p z ∧ ∀ y < z, ¬ p y := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases h : ∃ y < x, p y
    · obtain ⟨y, hy, hp⟩ := h
      exact ih y hy hp
    · exact ⟨x, hx, fun y hy hp => h ⟨y, hy, hp⟩⟩

private theorem singleton_family {n : Nat} {S : List Nat} (hS : IsSubset n S) :
    DisjointFamily S (fun x => [x]) := by
  constructor
  · intro x hx
    simpa [StrictPartition] using (hS.2 x hx).1
  · intro x _ z _ hne y hy
    simpa using (show y ≠ z from by simpa using fun h => hne (List.mem_singleton.mp hy ▸ h))

/-- Pointwise equivalence for every subset of `{1, ..., n}`, including the empty set. -/
theorem wiseman_A384350_iff (n : Nat) (S : List Nat) (hS : IsSubset n S) :
    HasNonElementSum n S ↔ HasTwoFamilies S := by
  constructor
  · rintro ⟨x, hx, parts, hparts, hout⟩
    let P := fun z => if z = x then parts else [z]
    refine ⟨P, fun z => [z], ⟨?_, ?_⟩, singleton_family hS, x, hx, ?_⟩
    · intro z hz
      by_cases hzx : z = x
      · simpa [P, hzx] using hparts
      · simpa [P, hzx, StrictPartition] using (hS.2 z hz).1
    · intro a ha b hb hab y hy hy'
      by_cases hax : a = x
      · have hbx : b ≠ x := fun h => hab (hax.trans h.symm)
        have hmem : y ∈ parts := by simpa [P, hax] using hy
        have hyb : y = b := by simpa [P, hbx] using hy'
        exact (hout y hmem).2 (hyb ▸ hb)
      · have hya : y = a := by simpa [P, hax] using hy
        by_cases hbx : b = x
        · have hmem : y ∈ parts := by simpa [P, hbx] using hy'
          exact (hout y hmem).2 (hya ▸ ha)
        · have hyb : y = b := by simpa [P, hbx] using hy'
          exact hab (hya.symm.trans hyb)
    · intro he
      have he' : parts = [x] := by simpa [P] using he
      exact (hout x (he' ▸ List.mem_cons_self)).2 hx
  · rintro ⟨P, Q, hP, hQ, x, hx, hPQ⟩
    have nontrivial : ∃ R, DisjointFamily S R ∧ ∃ z ∈ S, R z ≠ [z] := by
      by_cases he : P x = [x]
      · refine ⟨Q, hQ, x, hx, fun h => hPQ (he.trans h.symm)⟩
      · exact ⟨P, hP, x, hx, he⟩
    obtain ⟨R, hR, z, hz, hn⟩ := nontrivial
    obtain ⟨m, ⟨hm, hmn⟩, hmin⟩ := least_witness (fun t => t ∈ S ∧ R t ≠ [t]) z ⟨hz, hn⟩
    refine ⟨m, hm, R m, hR.1 m hm, ?_⟩
    intro y hy
    have hlt := part_lt (hR.1 m hm) hmn hy
    refine ⟨Nat.le_trans (Nat.le_of_lt hlt) (hS.2 m hm).2, fun hys => ?_⟩
    have he : R y = [y] := Classical.byContradiction (fun h => hmin y hlt ⟨hys, h⟩)
    apply hR.2 m hm y hys (by omega) y hy
    rw [he]
    exact List.mem_cons_self

/-- Enumerate subsets of `{1, ..., n}` in canonical decreasing form. -/
def subsets : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => subsets n ++ (subsets n).map (List.cons (n + 1))

theorem mem_subsets (n : Nat) (S : List Nat) : S ∈ subsets n ↔ IsSubset n S := by
  induction n generalizing S with
  | zero =>
    cases S with
    | nil => simp [subsets, IsSubset]
    | cons x xs =>
      simp only [subsets, List.mem_singleton, List.cons_ne_nil, false_iff]
      exact fun h => by have := h.2 x List.mem_cons_self; omega
  | succ n ih =>
    constructor
    · intro h
      rcases List.mem_append.mp h with h | h
      · have hs := (ih S).mp h
        exact ⟨hs.1, fun x hx => ⟨(hs.2 x hx).1, by have := (hs.2 x hx).2; omega⟩⟩
      · obtain ⟨T, ht, rfl⟩ := List.mem_map.mp h
        have ht' := (ih T).mp ht
        refine ⟨List.pairwise_cons.mpr ⟨fun x hx => ?_, ht'.1⟩, fun x hx => ?_⟩
        · have := (ht'.2 x hx).2
          omega
        · rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · obtain ⟨hp, hl⟩ := ht'.2 x hx
            omega
    · intro hs
      change S ∈ subsets n ++ (subsets n).map (List.cons (n + 1))
      by_cases hh : n + 1 ∈ S
      · cases S with
        | nil => simp at hh
        | cons x xs =>
          obtain ⟨hgt, hxs⟩ := List.pairwise_cons.mp hs.1
          rcases List.mem_cons.mp hh with he | ht
          · subst x
            refine List.mem_append_right _ (List.mem_map.mpr ⟨xs, (ih xs).mpr ⟨hxs, ?_⟩, rfl⟩)
            intro y hy
            have hp := (hs.2 y (List.mem_cons_of_mem _ hy)).1
            have := hgt y hy
            omega
          · have := hgt _ ht
            have := (hs.2 x List.mem_cons_self).2
            omega
      · refine List.mem_append_left _ ((ih S).mpr ⟨hs.1, fun x hx => ?_⟩)
        obtain ⟨hp, hl⟩ := hs.2 x hx
        have he : x ≠ n + 1 := fun he => hh (he ▸ hx)
        omega

theorem subsets_nodup (n : Nat) : (subsets n).Nodup := by
  induction n with
  | zero => simp [subsets]
  | succ n ih =>
    rw [subsets, List.nodup_append]
    refine ⟨ih, ?_, ?_⟩
    · exact ih.map (List.cons (n + 1)) (fun _ _ h he => h (List.cons.inj he).2)
    · intro S hs T ht he
      obtain ⟨U, _, rfl⟩ := List.mem_map.mp ht
      subst S
      have := ((mem_subsets n _).mp hs).2 (n + 1) List.mem_cons_self
      omega

noncomputable def a384350 (n : Nat) : Nat := by
  classical
  exact (subsets n).countP (fun S => decide (HasNonElementSum n S))

noncomputable def disjointFamilyCount (n : Nat) : Nat := by
  classical
  exact (subsets n).countP (fun S => decide (HasTwoFamilies S))

/-- The OEIS equality of counts, for every `n ≥ 0`. -/
theorem wiseman_A384350 (n : Nat) : a384350 n = disjointFamilyCount n := by
  classical
  unfold a384350 disjointFamilyCount
  apply List.countP_congr
  intro S hS
  simpa only [decide_eq_true_eq] using wiseman_A384350_iff n S ((mem_subsets n S).mp hS)

end WisemanA384350

#print axioms WisemanA384350.wiseman_A384350_iff
#print axioms WisemanA384350.wiseman_A384350
