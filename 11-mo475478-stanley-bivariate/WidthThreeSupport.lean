/-! Finite coefficient and support reduction for the width-three Bessel
norm. Degrees record A, B, C, F, E₁, E₂ and D, with one extra slot for
the Bessel weight. The common denominator D is cleared in each factor. -/

namespace StanleyWidthThree

abbrev Exponent (n : Nat) := Fin n → Nat
abbrev Polynomial (n : Nat) := List (Exponent n × Int)

def constant (c : Int) : Polynomial n := [(fun _ => 0, c)]

def atom (i : Fin n) : Polynomial n := [(fun j => if j = i then 1 else 0, 1)]

def multiply (p q : Polynomial n) : Polynomial n :=
  p.flatMap fun (a, c) => q.map fun (b, d) => (fun i => a i + b i, c * d)

local infixl:70 " ⋆ " => multiply

/-- The positive elementary expansion of D times one norm, with its
weight stored as a formal variable (slot zero). -/
def norm : Polynomial 8 :=
  let rho := atom 0
  let a := atom 1
  let b := atom 2
  let c := atom 3
  let f := atom 4
  let e₁ := atom 5
  let e₂ := atom 6
  let d := atom 7
  let u := rho ⋆ a ⋆ b
  let v := rho ⋆ c ⋆ f
  let h := rho ⋆ a ⋆ c
  let k := rho ⋆ b ⋆ f
  let g := constant 1 ++ u ++ v
  let t₂ := constant 1 ++ constant 2 ⋆ (u ++ v) ++ u ⋆ u ++ v ⋆ v
  let t₃ := constant 1 ++ constant 3 ⋆ (u ++ v) ++
    constant 3 ⋆ (u ⋆ u ++ u ⋆ v ++ v ⋆ v) ++ u ⋆ u ⋆ u ++ v ⋆ v ⋆ v
  d ⋆ t₃ ++ h ⋆ e₁ ⋆ d ⋆ t₂ ++ k ⋆ e₂ ⋆ t₂ ++
    g ⋆ h ⋆ h ⋆ e₂ ⋆ d ++ g ⋆ k ⋆ k ⋆ e₁ ++ g ⋆ h ⋆ k ⋆ e₁ ⋆ e₂ ++
    h ⋆ h ⋆ h ⋆ d ⋆ d ++ k ⋆ k ⋆ k ++ h ⋆ h ⋆ k ⋆ e₂ ⋆ e₂ ++ h ⋆ k ⋆ k ⋆ e₁ ⋆ e₁

noncomputable def coeff (a : Exponent n) : Polynomial n → Int
  | [] => 0
  | (b, c) :: rest => (@ite Int (a = b) (Classical.propDecidable _) c 0) + coeff a rest

def Nonnegative (p : Polynomial n) : Prop := ∀ t ∈ p, 0 ≤ t.2

def specialize (rho : Int) (p : Polynomial 8) : Polynomial 7 :=
  p.map fun (a, c) => (fun i => a i.succ, c * rho ^ a 0)

def besselProduct (weights : List Int) : Polynomial 7 :=
  (weights.map fun rho => specialize rho norm).foldr multiply (constant 1)

private theorem multiply_nonnegative {p q : Polynomial n}
    (hp : Nonnegative p) (hq : Nonnegative q) : Nonnegative (p ⋆ q) := by
  intro t ht
  obtain ⟨⟨a, c⟩, hc, hs⟩ := List.mem_flatMap.mp ht
  obtain ⟨⟨b, d⟩, hd, rfl⟩ := List.mem_map.mp hs
  exact Int.mul_nonneg (hp (a, c) hc) (hq (b, d) hd)

private theorem coeff_nonnegative (p : Polynomial n) (a : Exponent n)
    (hp : Nonnegative p) : 0 ≤ coeff a p := by
  induction p with
  | nil => simp [coeff]
  | cons t rest ih =>
    obtain ⟨b, c⟩ := t
    have hc := hp (b, c) (by simp)
    have hr := ih fun t ht => hp t (List.mem_cons_of_mem _ ht)
    simp only [coeff]
    split <;> omega

theorem coeff_pos_iff (p : Polynomial n) (a : Exponent n) (hp : Nonnegative p) :
    0 < coeff a p ↔ ∃ c, (a, c) ∈ p ∧ 0 < c := by
  induction p with
  | nil => simp [coeff]
  | cons t rest ih =>
    obtain ⟨b, c⟩ := t
    have hc : 0 ≤ c := hp (b, c) (by simp)
    have hn : Nonnegative rest := fun t ht => hp t (List.mem_cons_of_mem _ ht)
    have hr := coeff_nonnegative rest a hn
    by_cases h : a = b
    · subst b
      simp only [coeff, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro hsum
        by_cases hpos : 0 < c
        · exact ⟨c, Or.inl rfl, hpos⟩
        · obtain ⟨v, hv, hvp⟩ := (ih hn).mp (by omega)
          exact ⟨v, Or.inr hv, hvp⟩
      · rintro ⟨v, hv | hv, hvp⟩
        · subst v
          exact Int.add_pos_of_pos_of_nonneg hvp hr
        · exact Int.add_pos_of_nonneg_of_pos hc ((ih hn).mpr ⟨v, hv, hvp⟩)
    · simpa [coeff, h] using ih hn

private theorem norm_nonnegative : Nonnegative norm := by
  have h : norm.all (fun t => decide (0 ≤ t.2)) = true := by decide
  exact fun t ht => of_decide_eq_true (List.all_eq_true.mp h t ht)

private theorem besselProduct_terms_nonnegative (weights : List Int)
    (hw : ∀ rho ∈ weights, 0 ≤ rho) : Nonnegative (besselProduct weights) := by
  induction weights with
  | nil =>
    intro t ht
    simp [besselProduct, constant] at ht
    simp [ht]
  | cons rho rest ih =>
    change Nonnegative (specialize rho norm ⋆ besselProduct rest)
    refine multiply_nonnegative ?_ (ih fun w hw' => hw w (List.mem_cons_of_mem _ hw'))
    intro t ht
    obtain ⟨⟨a, c⟩, hc, rfl⟩ := List.mem_map.mp ht
    exact Int.mul_nonneg (norm_nonnegative (a, c) hc)
      (Int.pow_nonneg (hw rho (by simp)))

theorem besselProduct_nonnegative (weights : List Int) (a : Exponent 7)
    (hw : ∀ rho ∈ weights, 0 ≤ rho) :
    0 ≤ coeff a (besselProduct weights) :=
  coeff_nonnegative _ a (besselProduct_terms_nonnegative weights hw)

def Supported (p : Polynomial n) (a : Exponent n) : Prop :=
  ∃ c, (a, c) ∈ p ∧ 0 < c

private theorem support_multiply (p q : Polynomial n) (a : Exponent n)
    (hp : Nonnegative p) (hq : Nonnegative q) :
    Supported (p ⋆ q) a ↔
      ∃ b c, a = (fun i => b i + c i) ∧ Supported p b ∧ Supported q c := by
  constructor
  · rintro ⟨v, hv, hvpos⟩
    obtain ⟨⟨b, x⟩, hx, ht⟩ := List.mem_flatMap.mp hv
    obtain ⟨⟨c, y⟩, hy, heq⟩ := List.mem_map.mp ht
    obtain ⟨hb, hxy⟩ := Prod.mk.inj heq
    have hx0 : 0 ≤ x := hp (b, x) hx
    have hy0 : 0 ≤ y := hq (c, y) hy
    have hpositive : 0 < x * y := hxy ▸ hvpos
    refine ⟨b, c, hb.symm, ⟨x, hx, ?_⟩, ⟨y, hy, ?_⟩⟩
    · by_cases h : x = 0
      · simp [h] at hpositive
      · omega
    · by_cases h : y = 0
      · simp [h] at hpositive
      · omega
  · rintro ⟨b, c, rfl, ⟨x, hx, hxpos⟩, ⟨y, hy, hypos⟩⟩
    exact ⟨x * y, List.mem_flatMap.mpr ⟨(b, x), hx,
      List.mem_map.mpr ⟨(c, y), hy, rfl⟩⟩, Int.mul_pos hxpos hypos⟩

private theorem specialize_nonnegative (rho : Int) (hr : 0 ≤ rho) :
    Nonnegative (specialize rho norm) := by
  intro t ht
  obtain ⟨⟨a, c⟩, hc, rfl⟩ := List.mem_map.mp ht
  exact Int.mul_nonneg (norm_nonnegative (a, c) hc) (Int.pow_nonneg hr)

private theorem support_specialize (rho : Int) (hr : 0 < rho) (a : Exponent 7) :
    Supported (specialize rho norm) a ↔
      ∃ (b : Exponent 8) (c : Int), (b, c) ∈ norm ∧ a = (fun i => b i.succ) ∧ 0 < c := by
  constructor
  · rintro ⟨v, hv, hvpos⟩
    obtain ⟨⟨b, c⟩, hc, heq⟩ := List.mem_map.mp hv
    obtain ⟨hb, he⟩ := Prod.mk.inj heq
    have hprod : 0 < c * rho ^ b 0 := he ▸ hvpos
    refine ⟨b, c, hc, hb.symm, ?_⟩
    have hn : 0 ≤ c := norm_nonnegative (b, c) hc
    by_cases hz : c = 0
    · simp [hz] at hprod
    · omega
  · rintro ⟨b, c, hc, rfl, hpos⟩
    exact ⟨c * rho ^ b 0, List.mem_map.mpr ⟨(b, c), hc, rfl⟩,
      Int.mul_pos hpos (Int.pow_pos hr)⟩

private theorem besselProduct_support (weights : List Int)
    (hw : ∀ rho ∈ weights, 0 < rho) (a : Exponent 7) :
    Supported (besselProduct weights) a ↔
      Supported (besselProduct (List.replicate weights.length 1)) a := by
  induction weights generalizing a with
  | nil => rfl
  | cons rho rest ih =>
    have hr := hw rho (by simp)
    have hw' : ∀ w ∈ rest, 0 < w := fun w hm => hw w (List.mem_cons_of_mem _ hm)
    have hn := besselProduct_terms_nonnegative rest
      (fun w hm => Int.le_of_lt (hw' w hm))
    have hones := besselProduct_terms_nonnegative (List.replicate rest.length 1) (by
      intro w hm
      have := List.eq_of_mem_replicate hm
      omega)
    change Supported (specialize rho norm ⋆ besselProduct rest) a ↔
      Supported (specialize 1 norm ⋆ besselProduct (List.replicate rest.length 1)) a
    rw [support_multiply _ _ _ (specialize_nonnegative rho (Int.le_of_lt hr)) hn,
      support_multiply _ _ _ (specialize_nonnegative 1 (by decide)) hones]
    simp only [support_specialize rho hr, support_specialize 1 (by decide), ih hw']

/-- Finite width-three coefficient support is unchanged when every strictly
positive weight is replaced by 1. The Laurent shifts can then be tracked
separately by subtracting one from the D exponent per factor. -/
theorem besselProduct_pos_iff_unit_weights (weights : List Int)
    (hw : ∀ rho ∈ weights, 0 < rho) (a : Exponent 7) :
    0 < coeff a (besselProduct weights) ↔
      0 < coeff a (besselProduct (List.replicate weights.length 1)) := by
  rw [coeff_pos_iff _ _ (besselProduct_terms_nonnegative weights
      (fun w hm => Int.le_of_lt (hw w hm))),
    coeff_pos_iff _ _ (besselProduct_terms_nonnegative _ (by
      intro w hm
      have := List.eq_of_mem_replicate hm
      omega))]
  exact besselProduct_support weights hw a

#print axioms coeff_pos_iff
#print axioms besselProduct_nonnegative
#print axioms besselProduct_pos_iff_unit_weights

end StanleyWidthThree
