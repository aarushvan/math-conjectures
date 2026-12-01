/-
  Gus Wiseman's divisor-sum conjecture for OEIS A383093 and A323774.
  https://oeis.org/A383093
  https://oeis.org/A323774
-/

namespace WisemanA383093

abbrev Frequencies := Nat → Nat

def partSizes (n : Nat) : List Nat := List.range' 1 n

@[simp] theorem mem_partSizes {n x : Nat} : x ∈ partSizes n ↔ 0 < x ∧ x ≤ n := by
  rw [partSizes, List.mem_range']
  simp only [Nat.one_mul]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · rintro ⟨hx, hxn⟩
    exact ⟨x - 1, by omega, by omega⟩

def divisors (n : Nat) : List Nat := (partSizes n).filter (fun x => decide (x ∣ n))

@[simp] theorem mem_divisors {n x : Nat} (hn : 0 < n) :
    x ∈ divisors n ↔ x ∣ n := by
  simp only [divisors, List.mem_filter, mem_partSizes, decide_eq_true_eq]
  exact ⟨And.right, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h hn, Nat.le_of_dvd hn h⟩, h⟩⟩

private theorem partSizes_nodup (n : Nat) : (partSizes n).Nodup := List.nodup_range'

private theorem divisors_nodup (n : Nat) : (divisors n).Nodup :=
  (partSizes_nodup n).sublist List.filter_sublist

def supported (keys : List Nat) (f : Frequencies) : Prop :=
  ∀ x, x ∉ keys → f x = 0

def total (keys : List Nat) (f : Frequencies) : Nat := (keys.map f).sum

def mass (f : Frequencies) (x : Nat) : Nat := x * f x

def IsPartition (n : Nat) (f : Frequencies) : Prop :=
  supported (partSizes n) f ∧ total (partSizes n) (mass f) = n

/-- At every present part size `x`, a sum-`s` block uses `s / x` copies of `x`. -/
def HasBlocks (f : Frequencies) (s : Nat) : Prop :=
  0 < s ∧ ∀ x, f x ≠ 0 → 0 < x ∧ x ∣ s ∧ s ∣ mass f x

def IsBlockPartition (n : Nat) (f : Frequencies) : Prop :=
  IsPartition n f ∧ ∃ s, HasBlocks f s

private theorem total_perm {α : Type} {l r : List α} (h : l.Perm r) (f : α → Nat) :
    (l.map f).sum = (r.map f).sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem perm_of_members {α : Type} [DecidableEq α] {l r : List α}
    (hl : l.Nodup) (hr : r.Nodup) (h : ∀ x, x ∈ l ↔ x ∈ r) : l.Perm r :=
  (List.perm_ext_iff_of_nodup hl hr).mpr h

private theorem total_filter (l : List Nat) (f : Frequencies) (p : Nat → Bool)
    (h : ∀ x ∈ l, p x = false → f x = 0) : total (l.filter p) f = total l f := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases he : p x with
    | true => simp [total] at ht ⊢; simp [he, ht]
    | false => simp [total] at ht ⊢; simp [he, ht, h x List.mem_cons_self he]

private theorem total_supported {l r : List Nat} {f : Frequencies}
    (hl : l.Nodup) (hr : r.Nodup) (hfl : supported l f) (hfr : supported r f) :
    total l f = total r f := by
  let p := fun x => decide (f x ≠ 0)
  have hf (x : Nat) (hx : p x = false) : f x = 0 := by simpa [p] using hx
  rw [← total_filter l f p (fun x _ => hf x), ← total_filter r f p (fun x _ => hf x)]
  apply total_perm _ f
  apply perm_of_members (hl.sublist List.filter_sublist) (hr.sublist List.filter_sublist)
  intro x
  simp only [List.mem_filter, p, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ => ⟨Classical.byContradiction (fun hn => h (hfr x hn)), h⟩, fun ⟨_, h⟩ => ⟨Classical.byContradiction (fun hn => h (hfl x hn)), h⟩⟩

private theorem total_mul (l : List Nat) (a : Nat) (f : Frequencies) :
    total l (fun x => a * f x) = a * total l f := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    change a * f x + total xs (fun y => a * f y) = a * (f x + total xs f)
    rw [ih, Nat.mul_add]

private theorem le_total_of_mem {l : List Nat} {f : Frequencies} {x : Nat} (h : x ∈ l) :
    f x ≤ total l f := by
  have hp := total_perm (List.perm_cons_erase h) f
  simp [total] at hp ⊢
  omega

private theorem mass_supported {keys : List Nat} {f : Frequencies} (h : supported keys f) :
    supported keys (mass f) := by
  intro x hx
  simp [mass, h x hx]

private theorem support_of_mass {keys : List Nat} {f : Frequencies} {d : Nat}
    (hs : supported keys f) (hk : ∀ x ∈ keys, 0 < x) (ht : total keys (mass f) = d) :
    supported (partSizes d) f := by
  intro x hx
  by_cases hf : f x = 0
  · exact hf
  · have hm : x ∈ keys := Classical.byContradiction (fun h => hf (hs x h))
    have hl := le_total_of_mem (f := mass f) hm
    rw [ht] at hl
    have hle : x ≤ mass f x := Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hf)
    exact (hx (mem_partSizes.mpr ⟨hk x hm, Nat.le_trans hle hl⟩)).elim

def gcdOn (l : List Nat) (f : Frequencies) : Nat :=
  l.foldr (fun x g => Nat.gcd (f x) g) 0

private theorem dvd_gcdOn {l : List Nat} {f : Frequencies} {q : Nat} :
    q ∣ gcdOn l f ↔ ∀ x ∈ l, q ∣ f x := by
  induction l with
  | nil => simp [gcdOn]
  | cons x xs ih =>
    change q ∣ Nat.gcd (f x) (gcdOn xs f) ↔ _
    rw [Nat.dvd_gcd_iff, ih]
    simp

private theorem gcdOn_global {l : List Nat} {f : Frequencies} (h : supported l f) {q : Nat} :
    q ∣ gcdOn l f ↔ ∀ x, q ∣ f x := by
  rw [dvd_gcdOn]
  exact ⟨fun hh x => by
    by_cases hx : x ∈ l
    · exact hh x hx
    · simp [h x hx], fun hh x _ => hh x⟩

private theorem gcdOn_mul (l : List Nat) (a : Nat) (f : Frequencies) :
    gcdOn l (fun x => a * f x) = a * gcdOn l f := by
  induction l with
  | nil => simp [gcdOn]
  | cons x xs ih =>
    change Nat.gcd (a * f x) (gcdOn xs (fun y => a * f y)) = a * Nat.gcd (f x) (gcdOn xs f)
    rw [ih, Nat.gcd_mul_left]

private theorem gcdOn_dvd_total (l : List Nat) (f : Frequencies) : gcdOn l f ∣ total l f := by
  have hall := dvd_gcdOn.mp (Nat.dvd_refl (gcdOn l f))
  generalize gcdOn l f = q at hall ⊢
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    exact Nat.dvd_add (hall x List.mem_cons_self) (ih (fun y hy => hall y (List.mem_cons_of_mem x hy)))

/-- Gcd of the sums contributed by each part size. -/
def massGcd (n : Nat) (f : Frequencies) : Nat := gcdOn (partSizes n) (mass f)

private theorem massGcd_blocks {n : Nat} {f : Frequencies} (hf : IsPartition n f)
    (hn : n > 0) (hb : ∃ s, HasBlocks f s) : HasBlocks f (massGcd n f) := by
  have hd := gcdOn_dvd_total (partSizes n) (mass f)
  rw [hf.2] at hd
  obtain ⟨s, hs, hb⟩ := hb
  have hg := gcdOn_global (mass_supported hf.1) (q := massGcd n f)
  have hsg : s ∣ massGcd n f := (gcdOn_global (mass_supported hf.1)).mpr (fun x => by
    by_cases hx : f x = 0
    · simp [mass, hx]
    · exact (hb x hx).2.2)
  exact ⟨Nat.pos_of_dvd_of_pos hd hn, fun x hx =>
    ⟨(hb x hx).1, Nat.dvd_trans (hb x hx).2.1 hsg, hg.mp (Nat.dvd_refl _) x⟩⟩

private theorem gcdOn_congr_support {l r : List Nat} {f : Frequencies}
    (hl : supported l f) (hr : supported r f) : gcdOn l f = gcdOn r f :=
  Nat.dvd_antisymm
    ((gcdOn_global hr).mpr ((gcdOn_global hl).mp (Nat.dvd_refl _)))
    ((gcdOn_global hl).mpr ((gcdOn_global hr).mp (Nat.dvd_refl _)))

private theorem gcdOn_congr_fun (l : List Nat) {f g : Frequencies}
    (h : ∀ x, f x = g x) : gcdOn l f = gcdOn l g := by
  rw [funext h]

private theorem dvd_total {l : List Nat} {f : Frequencies} {s : Nat}
    (h : ∀ x, s ∣ f x) : s ∣ total l f :=
  Nat.dvd_trans (dvd_gcdOn.mpr (fun x _ => h x)) (gcdOn_dvd_total l f)

private theorem block_dvd_mass {f : Frequencies} {s : Nat} (h : HasBlocks f s) (x : Nat) :
    s ∣ mass f x := by
  by_cases hx : f x = 0
  · simp [mass, hx]
  · exact (h.2 x hx).2.2

/-- A decomposition records how many constant blocks there are of each value. -/
def HasBlockDecomposition (f : Frequencies) (s : Nat) : Prop :=
  0 < s ∧ ∃ b : Frequencies, supported (divisors s) b ∧
    ∀ x, f x = (s / x) * b x

/-- The divisibility criterion is equivalent to a literal constant-block decomposition. -/
theorem hasBlocks_iff_decomposition (f : Frequencies) (s : Nat) :
    HasBlocks f s ↔ HasBlockDecomposition f s := by
  constructor
  · intro h
    let b : Frequencies := fun x => mass f x / s
    refine ⟨h.1, b, ?_, ?_⟩
    · intro x hx
      have hz : f x = 0 := Classical.byContradiction (fun hne =>
        hx ((mem_divisors h.1).mpr (h.2 x hne).2.1))
      simp [b, mass, hz]
    · intro x
      by_cases hx : f x = 0
      · simp [b, mass, hx]
      · obtain ⟨hxpos, hxs, hsm⟩ := h.2 x hx
        apply Nat.mul_left_cancel hxpos
        change mass f x = x * ((s / x) * b x)
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' hxs]
        exact (Nat.mul_div_cancel' hsm).symm
  · rintro ⟨hs, b, hb, he⟩
    refine ⟨hs, fun x hx => ?_⟩
    have hmem : x ∈ divisors s := Classical.byContradiction (fun hn =>
      hx (by rw [he x, hb x hn, Nat.mul_zero]))
    have hd := (mem_divisors hs).mp hmem
    refine ⟨Nat.pos_of_dvd_of_pos hd hs, hd, b x, ?_⟩
    change x * f x = s * b x
    rw [he x, ← Nat.mul_assoc, Nat.mul_div_cancel' hd]

def PartitionObject (n : Nat) (p : Nat × Frequencies) : Prop :=
  p.1 ∣ n ∧ IsBlockPartition p.1 p.2

def BlockObject (n : Nat) (b : Nat × Frequencies) : Prop :=
  b.1 ∣ n ∧ supported (divisors b.1) b.2 ∧ total (divisors b.1) b.2 = n / b.1

/-- The common sum becomes the normalized partition's mass gcd. -/
def Corresponds (n : Nat) (p b : Nat × Frequencies) : Prop :=
  b.1 = massGcd p.1 p.2 ∧ ∀ x, b.1 * b.2 x = (n / p.1) * mass p.2 x

private theorem blocks_for_partition {n d : Nat} {f : Frequencies}
    (hn : 0 < n) (hp : PartitionObject n (d, f)) :
    ∃ b, BlockObject n b ∧ Corresponds n (d, f) b := by
  obtain ⟨hd, hf, hb⟩ := hp
  have hdpos := Nat.pos_of_dvd_of_pos hd hn
  let s := massGcd d f
  let g := n / d
  have hs := massGcd_blocks hf hdpos hb
  have hsd : s ∣ d := by
    have h := gcdOn_dvd_total (partSizes d) (mass f)
    rwa [hf.2] at h
  let b : Frequencies := fun x => g * (mass f x / s)
  have hrel (x : Nat) : s * b x = g * mass f x := by
    change s * (g * (mass f x / s)) = _
    rw [Nat.mul_left_comm, Nat.mul_div_cancel' (block_dvd_mass hs x)]
  have hsup : supported (divisors s) b := by
    intro x hx
    have hz : f x = 0 := Classical.byContradiction (fun h =>
      hx ((mem_divisors hs.1).mpr (hs.2 x h).2.1))
    simp [b, mass, hz]
  have hmassSup : supported (divisors s) (mass f) := by
    intro x hx
    have hz : f x = 0 := Classical.byContradiction (fun h =>
      hx ((mem_divisors hs.1).mpr (hs.2 x h).2.1))
    simp [mass, hz]
  have htotal : total (divisors s) (mass f) = d :=
    (total_supported (divisors_nodup s) (partSizes_nodup d) hmassSup (mass_supported hf.1)).trans hf.2
  have hsum : s * total (divisors s) b = n := by
    rw [← total_mul, show (fun x => s * b x) = (fun x => g * mass f x) from funext hrel,
      total_mul, htotal]
    exact Nat.div_mul_cancel hd
  have hsn := Nat.dvd_trans hsd hd
  exact ⟨(s, b), ⟨hsn, hsup, Nat.mul_left_cancel hs.1 (hsum.trans (Nat.mul_div_cancel' hsn).symm)⟩,
    ⟨rfl, hrel⟩⟩

private theorem partition_for_blocks {n s : Nat} {b : Frequencies}
    (hn : 0 < n) (hb : BlockObject n (s, b)) :
    ∃ p, PartitionObject n p ∧ Corresponds n p (s, b) := by
  obtain ⟨hsn, hb, htotal⟩ := hb
  let keys := divisors s
  have hs := Nat.pos_of_dvd_of_pos hsn hn
  have hn' : s * total keys b = n := by
    change total keys b = n / s at htotal
    rw [htotal, Nat.mul_div_cancel' hsn]
  have hpos : 0 < total keys b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at hn'
    omega
  let g := gcdOn keys b
  have hg := Nat.pos_of_dvd_of_pos (gcdOn_dvd_total keys b) hpos
  let c : Frequencies := fun x => b x / g
  have hc (x : Nat) : g * c x = b x :=
    Nat.mul_div_cancel' ((gcdOn_global hb).mp (Nat.dvd_refl g) x)
  have hcs : supported keys c := by
    intro x hx
    change b x / g = 0
    have hz : b x = 0 := hb x hx
    simp [hz]
  have hprim : gcdOn keys c = 1 := by
    apply Nat.mul_left_cancel hg
    rw [← gcdOn_mul, show (fun x => g * c x) = b from funext hc, Nat.mul_one]
  let f : Frequencies := fun x => (s / x) * c x
  let d := s * total keys c
  have hmass (x : Nat) : mass f x = s * c x := by
    by_cases hx : x ∈ keys
    · change x * ((s / x) * c x) = s * c x
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' ((mem_divisors hs).mp hx)]
    · simp [mass, f, hcs x hx]
  have hfs : supported keys f := fun x hx => by simp [f, hcs x hx]
  have hft : total keys (mass f) = d := by rw [funext hmass, total_mul]
  have hks (x : Nat) (hx : x ∈ keys) : 0 < x :=
    Nat.pos_of_dvd_of_pos ((mem_divisors hs).mp hx) hs
  have hfd := support_of_mass hfs hks hft
  have hpart : IsPartition d f := ⟨hfd,
    (total_supported (partSizes_nodup d) (divisors_nodup s) (mass_supported hfd)
      (mass_supported hfs)).trans hft⟩
  have hd : g * d = n := by
    change g * (s * total keys c) = n
    rw [Nat.mul_left_comm, ← total_mul, show (fun x => g * c x) = b from funext hc, hn']
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos ⟨g, by rw [Nat.mul_comm, hd]⟩ hn
  have hex : HasBlocks f s := ⟨hs, fun x hx => by
    have hm : x ∈ keys := Classical.byContradiction (fun h => hx (hfs x h))
    exact ⟨hks x hm, (mem_divisors hs).mp hm, ⟨c x, hmass x⟩⟩⟩
  have hgs : massGcd d f = s := by
    unfold massGcd
    rw [gcdOn_congr_support (mass_supported hfd) (mass_supported hfs),
      funext hmass, gcdOn_mul, hprim, Nat.mul_one]
  refine ⟨(d, f), ⟨⟨g, by rw [Nat.mul_comm, hd]⟩, hpart, s, hex⟩, hgs.symm, fun x => ?_⟩
  change s * b x = (n / d) * mass f x
  rw [← hd, Nat.mul_div_cancel _ hdpos, hmass, Nat.mul_left_comm, hc]

private theorem blocks_unique {n : Nat} {p b b' : Nat × Frequencies}
    (hn : 0 < n) (hb : BlockObject n b)
    (h : Corresponds n p b) (h' : Corresponds n p b') : b = b' := by
  have he : b.1 = b'.1 := h.1.trans h'.1.symm
  apply Prod.ext he
  funext x
  have hs := Nat.pos_of_dvd_of_pos hb.1 hn
  apply Nat.mul_left_cancel hs
  rw [h.2 x, he, h'.2 x]

private theorem scale_eq_gcd {n : Nat} {p b : Nat × Frequencies}
    (hn : 0 < n) (hp : PartitionObject n p) (hb : BlockObject n b)
    (h : Corresponds n p b) : n / p.1 = gcdOn (divisors b.1) b.2 := by
  have hs := Nat.pos_of_dvd_of_pos hb.1 hn
  have hscale : supported (divisors b.1) (fun x => (n / p.1) * mass p.2 x) := by
    intro x hx
    change (n / p.1) * mass p.2 x = 0
    rw [← h.2 x, hb.2.1 x hx, Nat.mul_zero]
  have hf : supported (partSizes p.1) (fun x => (n / p.1) * mass p.2 x) := by
    intro x hx
    simp [mass, hp.2.1.1 x hx]
  have he := gcdOn_congr_fun (divisors b.1) h.2
  rw [gcdOn_mul, gcdOn_congr_support hscale hf, gcdOn_mul, ← massGcd, ← h.1] at he
  apply Nat.mul_left_cancel hs
  rw [he, Nat.mul_comm]

private theorem partitions_unique {n : Nat} {p p' b : Nat × Frequencies}
    (hn : 0 < n) (hp : PartitionObject n p) (hp' : PartitionObject n p')
    (hb : BlockObject n b) (h : Corresponds n p b) (h' : Corresponds n p' b) :
    p = p' := by
  have hg := (scale_eq_gcd hn hp hb h).trans (scale_eq_gcd hn hp' hb h').symm
  have hgpos := Nat.pos_of_dvd_of_pos (show n / p.1 ∣ n from ⟨p.1, (Nat.div_mul_cancel hp.1).symm⟩) hn
  have hd : p.1 = p'.1 := by
    apply Nat.mul_left_cancel hgpos
    rw [Nat.div_mul_cancel hp.1, hg, Nat.div_mul_cancel hp'.1]
  apply Prod.ext hd
  funext x
  by_cases hx : x = 0
  · subst x
    rw [hp.2.1.1 0 (by simp), hp'.2.1.1 0 (by simp)]
  · apply Nat.mul_left_cancel (Nat.pos_of_ne_zero hx)
    change mass p.2 x = mass p'.2 x
    apply Nat.mul_left_cancel hgpos
    rw [← h.2 x, hg, ← h'.2 x]

private theorem nodup_map_on {α β : Type} {xs : List α} {f : α → β}
    (hn : xs.Nodup) (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hxs (fun y hy z hz => hi y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz))⟩
    rintro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact hx ((hi y (List.mem_cons_of_mem x hy) x List.mem_cons_self he) ▸ hy)

private theorem nodup_flatMap_of {α β : Type} {xs : List α} {f : α → List β}
    (hn : xs.Nodup) (hf : ∀ x ∈ xs, (f x).Nodup)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, ∀ z ∈ f x, z ∈ f y → x = y) : (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf x List.mem_cons_self, ih hxs (fun y hy => hf y (List.mem_cons_of_mem x hy))
      (fun y hy z hz => hi y (List.mem_cons_of_mem x hy) z (List.mem_cons_of_mem x hz)), ?_⟩
    rintro z hz _ hw rfl
    obtain ⟨y, hy, hw⟩ := List.mem_flatMap.mp hw
    exact hx ((hi x List.mem_cons_self y (List.mem_cons_of_mem x hy) z hz hw).symm ▸ hy)

/-- All length-`t` vectors with coordinates between zero and `bound`. -/
def boundedVectors : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | t + 1, bound => (List.range (bound + 1)).flatMap fun c =>
      (boundedVectors t bound).map (List.cons c)

private theorem mem_boundedVectors {t bound : Nat} {xs : List Nat} :
    xs ∈ boundedVectors t bound ↔ xs.length = t ∧ ∀ c ∈ xs, c ≤ bound := by
  induction t generalizing xs with
  | zero => cases xs <;> simp [boundedVectors]
  | succ t ih =>
    cases xs with
    | nil => simp [boundedVectors]
    | cons x xs =>
      simp only [boundedVectors, List.mem_flatMap, List.mem_range, List.mem_map, List.cons.injEq,
        List.length_cons, Nat.succ.injEq, List.forall_mem_cons]
      constructor
      · rintro ⟨_, hc, _, hv, rfl, rfl⟩
        obtain ⟨hl, hb⟩ := ih.mp hv
        exact ⟨hl, by omega, hb⟩
      · rintro ⟨hl, hx, hb⟩
        exact ⟨x, by omega, xs, ih.mpr ⟨hl, hb⟩, rfl, rfl⟩

private theorem boundedVectors_nodup (t bound : Nat) : (boundedVectors t bound).Nodup := by
  induction t with
  | zero => simp [boundedVectors]
  | succ t ih =>
    rw [boundedVectors]
    apply nodup_flatMap_of List.nodup_range
    · intro c _
      exact nodup_map_on ih (fun _ _ _ _ e => (List.cons.inj e).2)
    · intro x _ y _ z hx hy
      obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨ys, _, he⟩ := List.mem_map.mp hy
      exact (List.cons.inj he).1.symm

private def incHead : List Nat → List Nat
  | [] => []
  | x :: xs => (x + 1) :: xs

/-- Weak compositions, determined by a zero head or a positive head. -/
def weakCompositions : Nat → Nat → List (List Nat)
  | 0, 0 => [[]]
  | 0, _ + 1 => []
  | t + 1, 0 => [List.replicate (t + 1) 0]
  | t + 1, k + 1 =>
      (weakCompositions t (k + 1)).map (List.cons 0) ++
      (weakCompositions (t + 1) k).map incHead
termination_by t k => t + k

private theorem sum_zero_iff_replicate (xs : List Nat) :
    xs.sum = 0 ↔ xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp [List.replicate_succ, Nat.add_eq_zero_iff, ih]

theorem mem_weakCompositions (t k : Nat) (xs : List Nat) :
    xs ∈ weakCompositions t k ↔ xs.length = t ∧ xs.sum = k := by
  match t, k with
  | 0, 0 => cases xs <;> simp [weakCompositions]
  | 0, k + 1 =>
    cases xs <;> simp [weakCompositions]
  | t + 1, 0 =>
    rw [weakCompositions, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨List.length_replicate, (sum_zero_iff_replicate _).mpr (by simp)⟩
    · rintro ⟨hl, hs⟩
      simpa [hl] using (sum_zero_iff_replicate xs).mp hs
  | t + 1, k + 1 =>
    rw [weakCompositions]
    constructor
    · intro hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hl, hs⟩ := (mem_weakCompositions t (k + 1) ys).mp hy
        simp [hl, hs]
      · obtain ⟨ys, hy, rfl⟩ := List.mem_map.mp hm
        obtain ⟨hl, hs⟩ := (mem_weakCompositions (t + 1) k ys).mp hy
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          simp only [incHead, List.length_cons, List.sum_cons] at hl hs ⊢
          exact ⟨hl, by omega⟩
    · rintro ⟨hl, hs⟩
      cases xs with
      | nil => simp at hl
      | cons x xs =>
        cases x with
        | zero =>
          exact List.mem_append_left _ (List.mem_map.mpr
            ⟨xs, (mem_weakCompositions t (k + 1) xs).mpr (by simpa using And.intro hl hs), rfl⟩)
        | succ x =>
          apply List.mem_append_right _
          refine List.mem_map.mpr ⟨x :: xs, (mem_weakCompositions (t + 1) k (x :: xs)).mpr ⟨hl, ?_⟩, rfl⟩
          simp only [List.sum_cons] at hs ⊢
          omega
termination_by t + k

private theorem incHead_injective {xs ys : List Nat} (h : incHead xs = incHead ys) : xs = ys := by
  cases xs <;> cases ys <;> simp_all [incHead]

private theorem weakCompositions_nodup (t k : Nat) : (weakCompositions t k).Nodup := by
  match t, k with
  | 0, 0 => simp [weakCompositions]
  | 0, k + 1 => simp [weakCompositions]
  | t + 1, 0 => simp [weakCompositions]
  | t + 1, k + 1 =>
    rw [weakCompositions, List.nodup_append]
    refine ⟨nodup_map_on (weakCompositions_nodup t (k + 1)) (fun _ _ _ _ e => (List.cons.inj e).2),
      nodup_map_on (weakCompositions_nodup (t + 1) k) (fun _ _ _ _ => incHead_injective), ?_⟩
    intro xs hx ys hy he
    obtain ⟨xs, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hy
    cases zs with
    | nil => simp [incHead] at he
    | cons z zs => simp [incHead] at he
termination_by t + k

/-- Binomial coefficients with Pascal's recurrence. -/
def binomial : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binomial n k + binomial n (k + 1)

private theorem binomial_above (n k : Nat) (h : n < k) : binomial n k = 0 := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [binomial]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp [binomial, ih k (by omega), ih (k + 1) (by omega)]

theorem weakCompositions_length (t k : Nat) :
    (weakCompositions (t + 1) k).length = binomial (k + t) k := by
  match t, k with
  | t, 0 => simp [weakCompositions, binomial]
  | 0, k + 1 =>
    rw [weakCompositions]
    simp only [List.length_append, List.length_map, Nat.add_zero]
    rw [weakCompositions, weakCompositions_length 0 k]
    simp [binomial, binomial_above k (k + 1) (by omega)]
  | t + 1, k + 1 =>
    rw [weakCompositions, List.length_append, List.length_map, List.length_map,
      weakCompositions_length t (k + 1), weakCompositions_length (t + 1) k]
    have h₁ : k + 1 + t = k + t + 1 := by omega
    have h₂ : k + (t + 1) = k + t + 1 := by omega
    have h₃ : k + 1 + (t + 1) = (k + t + 1) + 1 := by omega
    rw [h₁, h₂, h₃]
    exact Nat.add_comm (binomial (k + t + 1) (k + 1)) (binomial (k + t + 1) k)
termination_by t + k

/-- Read a vector as frequencies on a list of permitted sizes. -/
def assign : List Nat → List Nat → Frequencies
  | x :: xs, c :: cs => fun y => if y = x then c else assign xs cs y
  | _, _ => fun _ => 0

private theorem assign_supported (keys vals : List Nat) : supported keys (assign keys vals) := by
  induction keys generalizing vals with
  | nil => simp [supported, assign]
  | cons x xs ih =>
    intro y hy
    simp only [List.mem_cons, not_or] at hy
    cases vals with
    | nil => rfl
    | cons c cs => simp [assign, hy.1, ih cs y hy.2]

private theorem map_assign {keys vals : List Nat} (hn : keys.Nodup) (hl : vals.length = keys.length) :
    keys.map (assign keys vals) = vals := by
  induction keys generalizing vals with
  | nil => simp_all
  | cons x xs ih =>
    cases vals with
    | nil => simp at hl
    | cons c cs =>
      obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hn
      simp only [List.length_cons, Nat.succ.injEq] at hl
      simp only [List.map_cons, assign, ite_true, List.cons.injEq, true_and]
      exact (List.map_congr_left (fun y hy => ite_eq_right (fun he : y = x => hx (he ▸ hy)))).trans
        (ih hxs hl)

private theorem assign_map {keys : List Nat} {f : Frequencies} (hn : keys.Nodup) (hs : supported keys f) :
    assign keys (keys.map f) = f := by
  have hmap := map_assign (vals := keys.map f) hn (by simp)
  funext x
  by_cases hx : x ∈ keys
  · exact List.map_inj_left.mp hmap x hx
  · rw [assign_supported _ _ x hx, hs x hx]

private theorem assign_nodup {keys : List Nat} {vectors : List (List Nat)}
    (hk : keys.Nodup) (hv : vectors.Nodup) (hl : ∀ v ∈ vectors, v.length = keys.length) :
    (vectors.map (assign keys)).Nodup := by
  apply nodup_map_on hv
  intro xs hx ys hy he
  rw [← map_assign hk (hl xs hx), ← map_assign hk (hl ys hy), he]

noncomputable def blockPartitions (d : Nat) : List Frequencies := by
  classical
  exact ((boundedVectors d d).map (assign (partSizes d))).filter
    (fun f => decide (IsBlockPartition d f))

theorem mem_blockPartitions {d : Nat} {f : Frequencies} :
    f ∈ blockPartitions d ↔ IsBlockPartition d f := by
  classical
  simp only [blockPartitions, List.mem_filter, decide_eq_true_eq]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨⟨hs, ht⟩, _⟩ := h
  refine List.mem_map.mpr ⟨(partSizes d).map f, mem_boundedVectors.mpr ⟨by simp [partSizes], ?_⟩,
    assign_map (partSizes_nodup d) hs⟩
  intro c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc
  have hm := le_total_of_mem (f := mass f) hx
  rw [ht] at hm
  exact Nat.le_trans (Nat.le_mul_of_pos_left _ (mem_partSizes.mp hx).1) hm

private theorem blockPartitions_nodup (d : Nat) : (blockPartitions d).Nodup := by
  classical
  unfold blockPartitions
  refine (assign_nodup (partSizes_nodup d) (boundedVectors_nodup d d) ?_).sublist List.filter_sublist
  intro v hv
  simpa [partSizes] using (mem_boundedVectors.mp hv).1

def blockMultisets (s k : Nat) : List Frequencies :=
  (weakCompositions (divisors s).length k).map (assign (divisors s))

theorem mem_blockMultisets {s k : Nat} {b : Frequencies} :
    b ∈ blockMultisets s k ↔ supported (divisors s) b ∧ total (divisors s) b = k := by
  constructor
  · intro h
    obtain ⟨cs, hc, rfl⟩ := List.mem_map.mp h
    obtain ⟨hl, ht⟩ := (mem_weakCompositions _ _ _).mp hc
    exact ⟨assign_supported _ _, by unfold total; rw [map_assign (divisors_nodup s) hl, ht]⟩
  · rintro ⟨hs, ht⟩
    exact List.mem_map.mpr ⟨(divisors s).map b, (mem_weakCompositions _ _ _).mpr ⟨by simp, ht⟩,
      assign_map (divisors_nodup s) hs⟩

private theorem blockMultisets_nodup (s k : Nat) : (blockMultisets s k).Nodup :=
  assign_nodup (divisors_nodup s) (weakCompositions_nodup _ _)
    (fun _ h => ((mem_weakCompositions _ _ _).mp h).1)

def tau (s : Nat) : Nat := (divisors s).length

theorem blockMultisets_length (s k : Nat) (hs : 0 < s) :
    (blockMultisets s k).length = binomial (k + tau s - 1) k := by
  have ht : 0 < tau s := List.length_pos_of_mem ((mem_divisors hs).mpr (Nat.one_dvd s))
  cases h : tau s with
  | zero => omega
  | succ t =>
    unfold blockMultisets
    rw [List.length_map, ← tau, h, weakCompositions_length]
    congr 1

private def tagged {α : Type} (keys : List Nat) (f : Nat → List α) : List (Nat × α) :=
  keys.flatMap (fun d => (f d).map (Prod.mk d))

private theorem mem_tagged {α : Type} {keys : List Nat} {f : Nat → List α} {p : Nat × α} :
    p ∈ tagged keys f ↔ p.1 ∈ keys ∧ p.2 ∈ f p.1 := by
  rcases p with ⟨d, x⟩
  simp [tagged, List.mem_flatMap, List.mem_map]

private theorem tagged_nodup {α : Type} {keys : List Nat} {f : Nat → List α}
    (hk : keys.Nodup) (hf : ∀ d ∈ keys, (f d).Nodup) : (tagged keys f).Nodup := by
  apply nodup_flatMap_of hk
  · intro d hd
    exact nodup_map_on (hf d hd) (fun _ _ _ _ e => congrArg Prod.snd e)
  · intro x _ y _ p hx hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, _, e⟩ := List.mem_map.mp hy
    exact (congrArg Prod.fst e).symm

private theorem tagged_length {α : Type} (keys : List Nat) (f : Nat → List α) :
    (tagged keys f).length = total keys (fun d => (f d).length) := by
  simp [tagged, total, List.length_flatMap]

noncomputable def partitionObjects (n : Nat) : List (Nat × Frequencies) :=
  tagged (divisors n) blockPartitions

def blockObjects (n : Nat) : List (Nat × Frequencies) :=
  tagged (divisors n) (fun s => blockMultisets s (n / s))

theorem mem_partitionObjects {n : Nat} (hn : 0 < n) (p : Nat × Frequencies) :
    p ∈ partitionObjects n ↔ PartitionObject n p := by
  rw [partitionObjects, mem_tagged, mem_divisors hn, mem_blockPartitions, PartitionObject]

theorem mem_blockObjects {n : Nat} (hn : 0 < n) (b : Nat × Frequencies) :
    b ∈ blockObjects n ↔ BlockObject n b := by
  rw [blockObjects, mem_tagged, mem_divisors hn, mem_blockMultisets, BlockObject]

private theorem length_eq_of_matching {α β : Type} [Nonempty β]
    {xs : List α} {ys : List β} {R : α → β → Prop}
    (hx : xs.Nodup) (hy : ys.Nodup)
    (forward : ∀ x ∈ xs, ∃ y ∈ ys, R x y)
    (backward : ∀ y ∈ ys, ∃ x ∈ xs, R x y)
    (unique_x : ∀ x ∈ xs, ∀ x' ∈ xs, ∀ y ∈ ys, R x y → R x' y → x = x')
    (unique_y : ∀ x ∈ xs, ∀ y ∈ ys, ∀ y' ∈ ys, R x y → R x y' → y = y') :
    xs.length = ys.length := by
  classical
  let f (x : α) : β :=
    if h : x ∈ xs then Classical.choose (forward x h) else Classical.choice inferInstance
  have hf (x : α) (h : x ∈ xs) : f x ∈ ys ∧ R x (f x) := by
    simpa [f, h] using Classical.choose_spec (forward x h)
  have hm := nodup_map_on hx (f := f) (fun x hx x' hx' he => by
    have hrel := (hf x' hx').2
    rw [← he] at hrel
    exact unique_x x hx x' hx' (f x) (hf x hx).1 (hf x hx).2 hrel)
  have hp : (xs.map f).Perm ys := perm_of_members hm hy (fun y => by
    constructor
    · intro h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact (hf x hx).1
    · intro hy
      obtain ⟨x, hx, hrel⟩ := backward y hy
      exact List.mem_map.mpr ⟨x, hx, unique_y x hx (f x) (hf x hx).1 y hy (hf x hx).2 hrel⟩)
  simpa using hp.length_eq

/-- The two enumerations are related by a bijection for every positive total. -/
theorem block_partition_bijection (n : Nat) (hn : 0 < n) :
    (∀ p ∈ partitionObjects n, ∃ b ∈ blockObjects n, Corresponds n p b ∧
      ∀ b' ∈ blockObjects n, Corresponds n p b' → b' = b) ∧
    (∀ b ∈ blockObjects n, ∃ p ∈ partitionObjects n, Corresponds n p b ∧
      ∀ p' ∈ partitionObjects n, Corresponds n p' b → p' = p) := by
  constructor
  · rintro ⟨d, f⟩ hp
    obtain ⟨b, hb, hr⟩ := blocks_for_partition hn ((mem_partitionObjects hn _).mp hp)
    exact ⟨b, (mem_blockObjects hn _).mpr hb, hr, fun _ _ hr' => (blocks_unique hn hb hr hr').symm⟩
  · rintro ⟨s, b⟩ hb
    have hbo := (mem_blockObjects hn _).mp hb
    obtain ⟨p, hp, hr⟩ := partition_for_blocks hn hbo
    exact ⟨p, (mem_partitionObjects hn _).mpr hp, hr, fun p' hp' hr' =>
      (partitions_unique hn hp ((mem_partitionObjects hn _).mp hp') hbo hr hr').symm⟩

/-- A383093 counts each qualifying integer partition once. -/
noncomputable def a383093 (d : Nat) : Nat := (blockPartitions d).length

theorem a383093_zero : a383093 0 = 1 := by
  classical
  have h : IsBlockPartition 0 (fun _ => 0) :=
    ⟨⟨fun _ _ => rfl, rfl⟩, 1, by decide, fun _ hne => (hne rfl).elim⟩
  simp [a383093, blockPartitions, boundedVectors, partSizes, assign, h]

/-- The divisor and binomial formula for A323774 at positive indices. -/
def a323774 (n : Nat) : Nat :=
  if n = 0 then 1 else total (divisors n) (fun s => binomial (n / s + tau s - 1) (n / s))

/-- The OEIS identity `∑ d ∣ n, A383093(d) = A323774(n)` for every `n ≥ 1`. -/
theorem wiseman_A383093_mobius (n : Nat) (hn : 0 < n) :
    ((divisors n).map a383093).sum = a323774 n := by
  have hleft : (partitionObjects n).length = ((divisors n).map a383093).sum :=
    tagged_length (divisors n) blockPartitions
  have hright : (blockObjects n).length = a323774 n := by
    rw [blockObjects, tagged_length, a323774, ite_eq_right (Nat.ne_of_gt hn)]
    unfold total
    rw [List.map_congr_left (fun s hs =>
      blockMultisets_length s (n / s) (Nat.pos_of_dvd_of_pos ((mem_divisors hn).mp hs) hn))]
  obtain ⟨hf, hg⟩ := block_partition_bijection n hn
  have he : (partitionObjects n).length = (blockObjects n).length := by
    apply length_eq_of_matching (R := Corresponds n)
      (tagged_nodup (divisors_nodup n) (fun d _ => blockPartitions_nodup d))
      (tagged_nodup (divisors_nodup n) (fun s _ => blockMultisets_nodup s (n / s)))
    · intro p hp
      obtain ⟨b, hb, hr, _⟩ := hf p hp
      exact ⟨b, hb, hr⟩
    · intro b hb
      obtain ⟨p, hp, hr, _⟩ := hg b hb
      exact ⟨p, hp, hr⟩
    · intro p hp p' hp' b hb hr hr'
      obtain ⟨q, _, _, hu⟩ := hg b hb
      exact (hu p hp hr).trans (hu p' hp' hr').symm
    · intro p hp b hb b' hb' hr hr'
      obtain ⟨c, _, _, hu⟩ := hf p hp
      exact (hu b hb hr).trans (hu b' hb' hr').symm
  exact hleft.symm.trans (he.trans hright)

end WisemanA383093

#print axioms WisemanA383093.hasBlocks_iff_decomposition
#print axioms WisemanA383093.a383093_zero
#print axioms WisemanA383093.block_partition_bijection
#print axioms WisemanA383093.wiseman_A383093_mobius
