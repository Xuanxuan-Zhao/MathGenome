import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_C06_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerIntegral

namespace JointGeometry.GEO13

open Set

set_option linter.style.haveILetI false
open scoped BigOperators
open Specs.JointGeometry.GEO13_EulerIntegral
open private exists_stackCell stackCell_unique from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders
open private compatible_cell_subset definableLevelCarriers from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

universe u v w

section Order

variable {F : Type u} [LinearOrder F] [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F]
  [Nonempty F]

omit [NoMinOrder F] [NoMaxOrder F] [Nonempty F] in
private theorem rightValue_eq {f : F → ℤ} {a b : F} {k : ℤ} (hab : a < b)
    (h : ∀ t ∈ Ioo a b, f t = k) : rightValue f a = k := by
  classical
  unfold rightValue
  let hex : ∃ l : ℤ, ∃ c > a, ∀ t ∈ Ioo a c, f t = l := ⟨k, b, hab, h⟩
  rw [dite_eq_left hex]
  obtain ⟨c, hc, he⟩ := hex.choose_spec
  obtain ⟨t, hat, ht⟩ := exists_between (lt_min hab hc)
  exact (he t ⟨hat, ht.trans_le (min_le_right _ _)⟩).symm.trans
    (h t ⟨hat, ht.trans_le (min_le_left _ _)⟩)

omit [DenselyOrdered F] [NoMaxOrder F] [Nonempty F] in
private theorem leftTail_eq {f : F → ℤ} {b : F} {k : ℤ}
    (h : ∀ t < b, f t = k) : leftTail f = k := by
  classical
  unfold leftTail
  let hex : ∃ l : ℤ, ∃ c : F, ∀ t < c, f t = l := ⟨k, b, h⟩
  rw [dite_eq_left hex]
  obtain ⟨c, he⟩ := hex.choose_spec
  obtain ⟨t, ht⟩ := exists_lt (min b c)
  exact (he t (ht.trans_le (min_le_right _ _))).symm.trans
    (h t (ht.trans_le (min_le_left _ _)))

omit [DenselyOrdered F] [NoMinOrder F] [Nonempty F] in
private theorem finite_right_bound (s : Finset F) (a : F) :
    ∃ b > a, ∀ x ∈ s, a < x → b ≤ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨b, hab⟩ := exists_gt a
    exact ⟨b, hab, by simp⟩
  | insert x s _ ih =>
    obtain ⟨b, hb, hs⟩ := ih
    by_cases hx : a < x
    · refine ⟨min b x, lt_min hb hx, ?_⟩
      intro y hy hay
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs y hy hay)
    · exact ⟨b, hb, fun y hy hay => by
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact (hx hay).elim
        · exact hs y hy hay⟩

omit [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F] [Nonempty F] in
private theorem cut_or_band {m : ℕ} (c : Fin m → F) (hc : StrictMono c) (t : F) :
    t ∈ range c ∨ ∃ j, t ∈ cutBand c j := by
  letI : TopologicalSpace F := Preorder.topology F
  let stack : Stack (pointCell F) :=
    ⟨m, fun i _ => c i, fun _ => continuous_const, fun _ => hc⟩
  let z : Fin 1 → F := fun _ => t
  obtain ⟨i, hi⟩ := exists_stackCell stack (z := z) (mem_univ _)
  cases i with
  | inl i => exact Or.inl ⟨i, hi.2.symm⟩
  | inr j => exact Or.inr ⟨j, hi.2⟩

private theorem cut_germs {m : ℕ} (c : Fin m → F) (hc : StrictMono c)
    (f : F → ℤ) (values : Fin (m + 1) → ℤ)
    (h : ∀ j t, t ∈ cutBand c j → f t = values j) :
    (∀ a, ∃ b > a, ∀ t ∈ Ioo a b, f t = rightValue f a) ∧
    (∃ b : F, ∀ t < b, f t = leftTail f) ∧
    (Function.support (fun a => f a - rightValue f a) ⊆ range c) ∧
    (∀ i, rightValue f (c i) = values i.succ) ∧ leftTail f = values 0 := by
  classical
  let s := Finset.univ.image c
  have hm (i : Fin m) : c i ∈ s := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have tail : ∃ b : F, ∀ t < b, f t = values 0 := by
    obtain ⟨b, hb⟩ : BddBelow (s : Set F) := s.finite_toSet.bddBelow
    exact ⟨b, fun t ht => h 0 t ⟨by simp, fun i _ => ht.trans_le (hb (hm i))⟩⟩
  obtain ⟨b, hb⟩ := tail
  have htail := leftTail_eq hb
  have atCut (i : Fin m) : ∃ b > c i, ∀ t ∈ Ioo (c i) b, f t = values i.succ := by
    obtain ⟨b, hb, hbound⟩ := finite_right_bound s (c i)
    refine ⟨b, hb, fun t ht => h i.succ t ⟨?_, ?_⟩⟩
    · intro k hk
      have hki : k ≤ i := Nat.le_of_lt_succ hk
      exact ((hc.monotone hki).trans_lt ht.1)
    · intro k hk
      have hik : i < k := hk
      exact ht.2.trans_le (hbound (c k) (hm k) (hc hik))
  have offCut {a : F} (ha : a ∉ range c) : ∃ b > a, ∀ t ∈ Ioo a b, f t = f a := by
    obtain ⟨j, hj⟩ := (cut_or_band c hc a).resolve_left ha
    obtain ⟨b, hb, hbound⟩ := finite_right_bound s a
    refine ⟨b, hb, fun t ht => (h j t ⟨?_, ?_⟩).trans (h j a hj).symm⟩
    · exact fun i hi => (hj.1 i hi).trans ht.1
    · exact fun i hi => ht.2.trans_le (hbound (c i) (hm i) (hj.2 i hi))
  have hcut (i : Fin m) : rightValue f (c i) = values i.succ := by
    obtain ⟨b, hb, h⟩ := atCut i
    exact rightValue_eq hb h
  refine ⟨?_, ⟨b, by simpa only [htail]⟩, ?_, hcut, htail⟩
  · intro a
    by_cases ha : a ∈ range c
    · obtain ⟨i, rfl⟩ := ha
      simpa only [hcut i] using atCut i
    · obtain ⟨b, hb, h⟩ := offCut ha
      exact ⟨b, hb, fun t ht => (h t ht).trans (rightValue_eq hb h).symm⟩
  · intro a ha
    by_contra hn
    obtain ⟨b, hb, h⟩ := offCut hn
    exact ha (sub_eq_zero.mpr (rightValue_eq hb h).symm)

theorem unaryCutFormula : unaryCutFormulaStatement.{u} := by
  classical
  intro F _ _ _ _ _ m c hc f values h
  obtain ⟨_, _, hs, hr, hl⟩ := cut_germs c hc f values h
  unfold Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.univ.image c) (by simpa using hs),
    Finset.sum_image hc.injective.injOn, Fin.sum_univ_succ values, Finset.sum_sub_distrib, hl]
  simp only [hr]
  omega

private def HasEulerGerms (f : F → ℤ) : Prop :=
  (∀ a, ∃ b > a, ∀ t ∈ Ioo a b, f t = rightValue f a) ∧
  (∃ b : F, ∀ t < b, f t = leftTail f) ∧
  (Function.support (fun a => f a - rightValue f a)).Finite

private theorem cut_hasEulerGerms {m : ℕ} (c : Fin m → F) (hc : StrictMono c)
    (f : F → ℤ) (values : Fin (m + 1) → ℤ)
    (h : ∀ j t, t ∈ cutBand c j → f t = values j) : HasEulerGerms f := by
  obtain ⟨hr, hl, hs, _, _⟩ := cut_germs c hc f values h
  exact ⟨hr, hl, (finite_range c).subset hs⟩

/-- A point contributes one to the unary Euler integral. -/
theorem unaryEulerIntegral_singleton (a : F) :
    unaryEulerIntegral (eulerIndicator {a}) = 1 := by
  classical
  let c : Fin 1 → F := fun _ => a
  have hc : StrictMono c := by intro i j h; exact (not_lt_of_ge (Subsingleton.elim i j).ge h).elim
  have hw (j : Fin 2) (t : F) (ht : t ∈ cutBand c j) : eulerIndicator {a} t = 0 := by
    have hne : t ≠ a := by
      intro he
      subst t
      rcases lt_or_ge (0 : Fin 1).val j.val with h | h
      · exact (lt_irrefl a) (ht.1 0 h)
      · exact (lt_irrefl a) (ht.2 0 h)
    simp [eulerIndicator, hne]
  simpa [c, eulerIndicator] using unaryCutFormula c hc (eulerIndicator {a}) (fun _ => 0) hw

/-- Every open band, including those with infinite endpoints, contributes minus one. -/
theorem unaryEulerIntegral_cutBand {m : ℕ} (c : Fin m → F) (hc : StrictMono c)
    (j : Fin (m + 1)) : unaryEulerIntegral (eulerIndicator (cutBand c j)) = -1 := by
  classical
  have hcut (i : Fin m) : eulerIndicator (cutBand c j) (c i) = 0 := by
    apply indicator_of_notMem
    intro hi
    rcases lt_or_ge i.val j.val with h | h
    · exact (lt_irrefl _) (hi.1 i h)
    · exact (lt_irrefl _) (hi.2 i h)
  have hdisj (i k : Fin (m + 1)) (hik : i < k) {t : F}
      (hi : t ∈ cutBand c i) (hk : t ∈ cutBand c k) : False := by
    let l : Fin m := ⟨i.val, by have := k.isLt; exact Nat.lt_of_lt_of_le hik (Nat.le_of_lt_succ this)⟩
    exact (not_lt_of_ge (hk.1 l hik).le) (hi.2 l le_rfl)
  have hv (k : Fin (m + 1)) (t : F) (ht : t ∈ cutBand c k) :
      eulerIndicator (cutBand c j) t = if k = j then 1 else 0 := by
    rcases lt_trichotomy k j with h | rfl | h
    · have hn : t ∉ cutBand c j := fun hj => hdisj k j h ht hj
      simp [eulerIndicator, h.ne, hn]
    · simp [eulerIndicator, ht]
    · have hn : t ∉ cutBand c j := fun hj => hdisj j k h hj ht
      simp [eulerIndicator, h.ne.symm, hn]
  simpa [hcut] using unaryCutFormula c hc (eulerIndicator (cutBand c j)) _ hv

theorem unaryEulerIntegral_openInterval (a : WithBot F) (b : WithTop F)
    (hne : (openInterval a b).Nonempty) :
    unaryEulerIntegral (eulerIndicator (openInterval a b)) = -1 := by
  cases a using WithBot.recBotCoe with
  | bot =>
    cases b using WithTop.recTopCoe with
    | top =>
      have he : openInterval (⊥ : WithBot F) ⊤ = cutBand (m := 0) Fin.elim0 0 := by
        ext t
        simp [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval, cutBand]
      rw [he]
      exact unaryEulerIntegral_cutBand Fin.elim0 (by intro i; exact i.elim0) 0
    | coe b =>
      have he : openInterval (⊥ : WithBot F) (b : WithTop F) =
          cutBand (m := 1) (fun _ => b) 0 := by
        ext t
        simp [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval, cutBand]
      rw [he]
      exact unaryEulerIntegral_cutBand _ (by
        intro i j h
        have he : i = j := Subsingleton.elim _ _
        subst j
        exact (lt_irrefl i h).elim) 0
  | coe a =>
    cases b using WithTop.recTopCoe with
    | top =>
      have he : openInterval (a : WithBot F) ⊤ = cutBand (m := 1) (fun _ => a) 1 := by
        ext t
        simp [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval, cutBand]
      rw [he]
      exact unaryEulerIntegral_cutBand _ (by
        intro i j h
        have he : i = j := Subsingleton.elim _ _
        subst j
        exact (lt_irrefl i h).elim) 1
    | coe b =>
      obtain ⟨t, ht⟩ := hne
      have h : a < t ∧ t < b := by simpa [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval] using ht
      have he : openInterval (a : WithBot F) (b : WithTop F) = cutBand ![a, b] 1 := by
        ext t
        simp [openInterval, Specs.JointGeometry.GEO13_OMin.openInterval, cutBand, Fin.forall_fin_succ]
      rw [he]
      apply unaryEulerIntegral_cutBand
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact (lt_irrefl _ hij).elim
      · exact h.1.trans h.2
      · exact ((by decide : ¬ (1 : Fin 2) < 0) hij).elim
      · exact (lt_irrefl _ hij).elim

omit [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F] [Nonempty F] in
private theorem stackCell_section_value {n : ℕ} {base : Cell F n} (s : Stack base)
    (x : base.carrier) (i : Fin s.count) :
    Fin.snoc (α := fun _ => F) x.val (s.cut i x) ∈ (stackCell s (.inl i)).carrier := by
  change ∃ h : Fin.init (Fin.snoc (α := fun _ => F) x.val _) ∈ base.carrier, _
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨x.property, trivial⟩

omit [DenselyOrdered F] [NoMinOrder F] [NoMaxOrder F] [Nonempty F] in
private theorem stackCell_band_iff {n : ℕ} {base : Cell F n} (s : Stack base)
    (x : base.carrier) (j : Fin (s.count + 1)) (t : F) :
    Fin.snoc (α := fun _ => F) x.val t ∈ (stackCell s (.inr j)).carrier ↔ t ∈ cutBand (fun i => s.cut i x) j := by
  change (∃ h : Fin.init (Fin.snoc (α := fun _ => F) x.val t) ∈ base.carrier, _) ↔ _
  simp only [Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h => h.2, fun h => ⟨x.property, h⟩⟩

private theorem stack_integral {n : ℕ} {base : Cell F n} (s : Stack base)
    (x : base.carrier) (f : (Fin (n + 1) → F) → ℤ)
    (v : Fin s.count ⊕ Fin (s.count + 1) → ℤ)
    (hv : ∀ i z, z ∈ (stackCell s i).carrier → f z = v i) :
    unaryEulerIntegral (fun t => f (Fin.snoc (α := fun _ => F) x.val t)) =
      (∑ i, v (.inl i)) - ∑ j, v (.inr j) := by
  calc
    _ = (∑ i, f (Fin.snoc (α := fun _ => F) x.val (s.cut i x))) - ∑ j, v (.inr j) :=
      unaryCutFormula (fun i => s.cut i x) (s.strictMono_cut x) _ (fun j => v (.inr j))
        (fun j t ht => hv (.inr j) _ ((stackCell_band_iff s x j t).mpr ht))
    _ = _ := by simp only [hv (.inl _) _ (stackCell_section_value s x _)]

private theorem eulerGerms_const (k : ℤ) : HasEulerGerms (fun _ : F => k) :=
  cut_hasEulerGerms (m := 0) Fin.elim0 (by intro i; exact i.elim0) _ (fun _ => k)
    (fun _ _ _ => rfl)

private theorem unaryIntegral_const (k : ℤ) : unaryEulerIntegral (fun _ : F => k) = -k := by
  have h := unaryCutFormula (F := F) (m := 0) Fin.elim0 (by intro i; exact i.elim0)
    (fun _ => k) (fun _ => k) (fun _ _ _ => rfl)
  simpa using h

omit [NoMaxOrder F] [Nonempty F] in
private theorem eulerGerms_linear {f g : F → ℤ} (hf : HasEulerGerms f) (hg : HasEulerGerms g)
    (a b : ℤ) :
    HasEulerGerms (fun t => a * f t + b * g t) ∧
      unaryEulerIntegral (fun t => a * f t + b * g t) =
        a * unaryEulerIntegral f + b * unaryEulerIntegral g := by
  let h := fun t => a * f t + b * g t
  have hr (x : F) : ∃ y > x, ∀ t ∈ Ioo x y, h t = a * rightValue f x + b * rightValue g x := by
    obtain ⟨y, hxy, hy⟩ := hf.1 x
    obtain ⟨z, hxz, hz⟩ := hg.1 x
    refine ⟨min y z, lt_min hxy hxz, fun t ht => ?_⟩
    simp only [h, hy t ⟨ht.1, ht.2.trans_le (min_le_left _ _)⟩,
      hz t ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩]
  have hrv (x : F) : rightValue h x = a * rightValue f x + b * rightValue g x := by
    obtain ⟨y, hy, he⟩ := hr x
    exact rightValue_eq hy he
  have hl : ∃ y : F, ∀ t < y, h t = a * leftTail f + b * leftTail g := by
    obtain ⟨y, hy⟩ := hf.2.1
    obtain ⟨z, hz⟩ := hg.2.1
    exact ⟨min y z, fun t ht => by
      simp only [h, hy t (ht.trans_le (min_le_left _ _)),
        hz t (ht.trans_le (min_le_right _ _))]⟩
  obtain ⟨y, hy⟩ := hl
  have hlv := leftTail_eq hy
  have hd (t : F) : h t - rightValue h t =
      a * (f t - rightValue f t) + b * (g t - rightValue g t) := by
    rw [hrv]
    simp only [h, mul_sub]
    omega
  have hm (k : ℤ) (p : F → ℤ) (hp : (Function.support p).Finite) :
      (Function.support (fun t => k * p t)).Finite :=
    hp.subset (fun t ht ht' => ht (by exact mul_eq_zero_of_right k ht'))
  change HasEulerGerms h ∧ _
  refine ⟨⟨fun x => by simpa only [hrv] using hr x, ⟨y, by simpa only [hlv]⟩,
    (hf.2.2.union hg.2.2).subset ?_⟩, ?_⟩
  · intro t ht
    by_contra hnot
    have hfz : f t - rightValue f t = 0 := Function.notMem_support.mp
      (fun ht => hnot (Or.inl ht))
    have hgz : g t - rightValue g t = 0 := Function.notMem_support.mp
      (fun ht => hnot (Or.inr ht))
    apply ht
    change h t - rightValue h t = 0
    rw [hd, hfz, hgz]
    simp
  · change unaryEulerIntegral h = _
    simp only [Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral]
    rw [hlv, finsum_congr hd, finsum_add_distrib (hm _ _ hf.2.2) (hm _ _ hg.2.2),
      ← mul_finsum' _ _ hf.2.2, ← mul_finsum' _ _ hg.2.2, mul_sub, mul_sub]
    omega

end Order

section Definability

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F}

open private definableVerticalFiber from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellStep

omit [IsRealClosed F] in
private theorem compatibleLevelValues {n : ℕ} {d : CylindricalDecomposition F n}
    {f : (Fin n → F) → ℤ} (hc : Compatible d ((fun k => f ⁻¹' {k}) '' range f)) :
    ∃ v : d.1 → ℤ, ∀ c z, z ∈ c.val.carrier → f z = v c := by
  classical
  choose x hx using decompositionCellNonempty d
  refine ⟨fun c => f (x c), fun c z hz => ?_⟩
  have mark : f ⁻¹' {f (x c)} ∈ (fun k => f ⁻¹' {k}) '' range f :=
    ⟨_, mem_range_self _, rfl⟩
  exact mem_singleton_iff.mp (compatible_cell_subset hc mark c (hx c)
    (show x c ∈ f ⁻¹' {f (x c)} from rfl) hz)

private theorem decomposeLevelValues {n : ℕ} (ho : IsOMinimal E)
    {f : (Fin n → F) → ℤ} (hf : HasDefinableLevels E f) :
    ∃ d : CylindricalDecomposition F n, IsDefinableDecomposition E d ∧
      ∃ v : d.1 → ℤ, ∀ c z, z ∈ c.val.carrier → f z = v c := by
  obtain ⟨d, hd, hc⟩ := cell_decomposition E ho n ((fun k => f ⁻¹' {k}) '' range f)
    (hf.1.image _) (by rintro _ ⟨k, _, rfl⟩; exact hf.2 k)
  exact ⟨d, hd, compatibleLevelValues hc⟩

private theorem unary_definable_hasGerms (ho : IsOMinimal E) {f : F → ℤ}
    (hf : (range f).Finite) (hd : ∀ k, Definable₁ E (f ⁻¹' {k})) : HasEulerGerms f := by
  let g (z : Fin 1 → F) := f (z 0)
  have hg : HasDefinableLevels E g :=
    ⟨hf.subset (by rintro _ ⟨z, rfl⟩; exact mem_range_self _), hd⟩
  obtain ⟨⟨_, D⟩, _, V, hV⟩ := decomposeLevelValues ho hg
  cases D with
  | succ prev stack =>
    let c : _ := (decompositionPartition ⟨_, prev⟩ (Fin.elim0 : Fin 0 → F)).choose
    let x : c.val.carrier := ⟨Fin.elim0, (decompositionPartition ⟨_, prev⟩ Fin.elim0).choose_spec.1⟩
    let s := stack c
    refine cut_hasEulerGerms (fun i => s.cut i x) (s.strictMono_cut x) f
      (fun j => V ⟨stackCell s (.inr j), ⟨c, .inr j, rfl⟩⟩) ?_
    intro j t ht
    simpa only [g, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last] using
      hV ⟨stackCell s (.inr j), ⟨c, .inr j, rfl⟩⟩ (Fin.snoc (α := fun _ => F) x.val t)
        ((stackCell_band_iff s x j t).mpr ht)

theorem unaryEulerLinearity : unaryEulerLinearityStatement.{u,v,w} := by
  intro F _ _ _ _ E ho f g hf hg a b
  exact (eulerGerms_linear (unary_definable_hasGerms ho hf.1 hf.2)
    (unary_definable_hasGerms ho hg.1 hg.2) a b).2

private theorem indicator_hasLevels {n : ℕ} {s : Set (Fin n → F)} (hs : Definable E s) :
    HasDefinableLevels E (eulerIndicator s) := by
  classical
  letI := E.interpretation
  have h1 : eulerIndicator s ⁻¹' {(1 : ℤ)} = s := by ext x; by_cases h : x ∈ s <;> simp [eulerIndicator, h]
  have h0 : eulerIndicator s ⁻¹' {(0 : ℤ)} = sᶜ := by ext x; by_cases h : x ∈ s <;> simp [eulerIndicator, h]
  refine ⟨(finite_singleton (1 : ℤ)).insert 0 |>.subset ?_, fun k => ?_⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ s <;> simp [eulerIndicator, hx]
  · rcases eq_or_ne k 1 with rfl | hk
    · rwa [h1]
    rcases eq_or_ne k 0 with rfl | h0'
    · rw [h0]
      exact hs.compl
    · have he : eulerIndicator s ⁻¹' {k} = ∅ := by
        ext x
        by_cases hx : x ∈ s <;> simp [eulerIndicator, hx, Ne.symm hk, Ne.symm h0']
      rw [he]
      exact Set.definable_empty

private theorem fiber_definableLevels {n : ℕ} {f : (Fin (n + 1) → F) → ℤ}
    (hf : HasDefinableLevels E f) (x : Fin n → F) :
    (range (fun t => f (Fin.snoc x t))).Finite ∧
      ∀ k, Definable₁ E ((fun t => f (Fin.snoc x t)) ⁻¹' {k}) :=
  ⟨hf.1.subset (by rintro _ ⟨t, rfl⟩; exact mem_range_self _),
    fun k => definableVerticalFiber (hf.2 k) x⟩

private theorem levels_of_cell_values {n : ℕ} (d : CylindricalDecomposition F n)
    (hd : IsDefinableDecomposition E d) {f : (Fin n → F) → ℤ}
    (v : d.1 → ℤ) (hv : ∀ c z, z ∈ c.val.carrier → f z = v c) :
    HasDefinableLevels E f := by
  classical
  letI := E.interpretation
  letI := (decompositionFinite d).to_subtype
  refine ⟨(finite_range v).subset ?_, fun k => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨c, hc, _⟩ := decompositionPartition d x
    exact ⟨c, (hv c x hc).symm⟩
  · have he : f ⁻¹' {k} = ⋃ c : {c : d.1 // v c = k}, c.val.val.carrier := by
      ext z
      constructor
      · intro hz
        obtain ⟨c, hc, _⟩ := decompositionPartition d z
        exact mem_iUnion.mpr ⟨⟨c, (hv c z hc).symm.trans hz⟩, hc⟩
      · intro hz
        obtain ⟨c, hc⟩ := mem_iUnion.mp hz
        exact (hv c.val z hc).trans c.property
    rw [he]
    exact Set.definable_iUnion_of_finite (fun c => definableLevelCarriers d.2 hd _ c.val.property)

theorem lastIntegralLevels : lastIntegralLevelsStatement.{u,v,w} := by
  intro F _ _ _ _ E ho n f hf
  obtain ⟨⟨_, D⟩, hd, v, hv⟩ := decomposeLevelValues ho hf
  cases D with
  | succ prev stack =>
    let w (c : _) (i : Fin (stack c).count ⊕ Fin ((stack c).count + 1)) :=
      v ⟨stackCell (stack c) i, ⟨c, i, rfl⟩⟩
    exact levels_of_cell_values ⟨_, prev⟩ hd.1
      (fun c => (∑ i, w c (.inl i)) - ∑ j, w c (.inr j))
      (fun c x hx => stack_integral (stack c) ⟨x, hx⟩ f (w c)
        (fun i z hz => hv _ z hz))


private theorem unaryIndicator_hasGerms (ho : IsOMinimal E) {s : Set F} (hs : Definable₁ E s) :
    HasEulerGerms (eulerIndicator s) := by
  classical
  let t : Set (Fin 1 → F) := {x | x 0 ∈ s}
  have h := indicator_hasLevels (show Definable E t from hs)
  have he (x : Fin 1 → F) : eulerIndicator t x = eulerIndicator s (x 0) := by
    by_cases hx : x 0 ∈ s <;> simp [eulerIndicator, t, hx]
  refine unary_definable_hasGerms ho (h.1.subset ?_) (fun k => ?_)
  · rintro _ ⟨x, rfl⟩
    exact ⟨fun _ => x, he _⟩
  · change Definable E ((fun x : Fin 1 → F => eulerIndicator s (x 0)) ⁻¹' {k})
    simpa only [← he] using h.2 k

omit [IsRealClosed F] in
private theorem unaryIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → F → ℤ)
    (hf : ∀ i ∈ s, HasEulerGerms (f i)) :
    HasEulerGerms (fun x => ∑ i ∈ s, f i x) ∧
      unaryEulerIntegral (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, unaryEulerIntegral (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [unaryIntegral_const] using eulerGerms_const (F := F) 0
  | insert i s hi ih =>
    obtain ⟨hs, he⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    have hh := eulerGerms_linear (hf i (Finset.mem_insert_self _ _)) hs 1 1
    simpa only [Finset.sum_insert hi, one_mul, he] using hh

theorem unaryLevelFormula : unaryLevelFormulaStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho f hf hd
  have hg (k : ℤ) := unaryIndicator_hasGerms ho (hd k)
  have hcoeff (k : ℤ) :
      HasEulerGerms (fun x => k * eulerIndicator (f ⁻¹' {k}) x) ∧
        unaryEulerIntegral (fun x => k * eulerIndicator (f ⁻¹' {k}) x) =
          k * unaryEulerIntegral (eulerIndicator (f ⁻¹' {k})) := by
    simpa only [zero_mul, add_zero] using eulerGerms_linear (hg k) (eulerGerms_const 0) k 0
  have he : (fun x => ∑ k ∈ hf.toFinset, k * eulerIndicator (f ⁻¹' {k}) x) = f := by
    funext x
    rw [Finset.sum_eq_single (f x)]
    · simp [eulerIndicator]
    · intro k _ hk
      simp [eulerIndicator, Ne.symm hk]
    · exact fun hm => (hm (hf.mem_toFinset.mpr (mem_range_self _))).elim
  have h := (unaryIntegral_finset_sum hf.toFinset _ (fun k _ => (hcoeff k).1)).2
  rw [he] at h
  rw [h]
  exact Finset.sum_congr rfl fun k _ => (hcoeff k).2

theorem eulerIntegral_linear (ho : IsOMinimal E) {n : ℕ}
    {f g : (Fin n → F) → ℤ} (hf : HasDefinableLevels E f) (hg : HasDefinableLevels E g)
    (a b : ℤ) :
    eulerIntegral n (fun x => a * f x + b * g x) = a * eulerIntegral n f + b * eulerIntegral n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral]
    have he : (fun x => unaryEulerIntegral (fun t => a * f (Fin.snoc x t) + b * g (Fin.snoc x t))) =
        (fun x => a * unaryEulerIntegral (fun t => f (Fin.snoc x t)) +
          b * unaryEulerIntegral (fun t => g (Fin.snoc x t))) := by
      funext x
      exact unaryEulerLinearity E ho _ _ (fiber_definableLevels hf x) (fiber_definableLevels hg x) a b
    rw [he]
    exact ih (lastIntegralLevels E ho f hf) (lastIntegralLevels E ho g hg)

theorem eulerAdditive : eulerAdditiveStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho n s t hs ht hd
  have he : eulerIndicator (s ∪ t) = fun x => eulerIndicator s x + eulerIndicator t x := by
    funext x
    by_cases hxs : x ∈ s
    · have hxt : x ∉ t := fun hm => Set.disjoint_left.mp hd hxs hm
      simp [eulerIndicator, hxs, hxt]
    · by_cases hxt : x ∈ t <;> simp [eulerIndicator, hxs, hxt]
  change eulerIntegral n (eulerIndicator (s ∪ t)) =
    eulerIntegral n (eulerIndicator s) + eulerIntegral n (eulerIndicator t)
  rw [he]
  simpa only [one_mul] using eulerIntegral_linear ho (indicator_hasLevels hs) (indicator_hasLevels ht) 1 1

omit [IsRealClosed F] in
theorem eulerCharacteristic_empty {n : ℕ} :
    eulerCharacteristic (∅ : Set (Fin n → F)) = 0 := by
  have hzero (m : ℕ) : eulerIntegral (F := F) m (fun _ => 0) = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => simpa only [eulerIntegral, unaryIntegral_const, neg_zero] using ih
  simpa [eulerCharacteristic, eulerIndicator] using hzero n

/-- Finite additivity for an arbitrary finite disjoint family. -/
theorem eulerCharacteristic_biUnion {ι : Type*} {n : ℕ} (ho : IsOMinimal E)
    (I : Finset ι) (s : ι → Set (Fin n → F)) (hs : ∀ i ∈ I, Definable E (s i))
    (hd : (I : Set ι).PairwiseDisjoint s) :
    eulerCharacteristic (⋃ i ∈ I, s i) = ∑ i ∈ I, eulerCharacteristic (s i) := by
  classical
  letI := E.interpretation
  induction I using Finset.induction_on with
  | empty => simp [eulerCharacteristic_empty]
  | insert i I hi ih =>
    have hs' j (hj : j ∈ I) := hs j (Finset.mem_insert_of_mem hj)
    have hd' : (I : Set ι).PairwiseDisjoint s := by
      intro j hj k hk hne
      exact hd (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hk) hne
    have hd₀ : Disjoint (s i) (⋃ j ∈ I, s j) := by
      rw [disjoint_iUnion_right]
      intro j
      rw [disjoint_iUnion_right]
      intro hj
      exact hd (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hj)
        (fun h => hi (h ▸ hj))
    have hu : Definable E (⋃ j ∈ I, s j) := by
      rw [← Set.iUnion_subtype (s := fun j : {j // j ∈ I} => s j.val)]
      exact Set.definable_iUnion_of_finite (fun j : I => hs' j j.property)
    rw [Finset.set_biUnion_insert, Finset.sum_insert hi,
      eulerAdditive E ho _ _ (hs i (Finset.mem_insert_self _ _)) hu hd₀, ih hs' hd']


private theorem append_integral (ho : IsOMinimal E) {m n : ℕ}
    {f : (Fin m → F) → ℤ} {g : (Fin n → F) → ℤ}
    (hf : HasDefinableLevels E f) (hg : HasDefinableLevels E g) :
    eulerIntegral (m + n) (fun z => f (fun i => z (i.castAdd n)) * g (fun j => z (j.natAdd m))) =
      eulerIntegral m f * eulerIntegral n g := by
  induction n with
  | zero =>
    have he : (fun z : Fin m → F => f (fun i => z (i.castAdd 0)) * g (fun j => z (j.natAdd m))) =
        (fun z => g Fin.elim0 * f z) := by
      funext z
      have h₁ : (fun i => z (i.castAdd 0)) = z := rfl
      have h₂ : (fun j => z (j.natAdd m)) = Fin.elim0 := Subsingleton.elim _ _
      rw [h₁, h₂, mul_comm]
    change eulerIntegral m _ = eulerIntegral m f * g Fin.elim0
    calc
      _ = eulerIntegral m (fun z => g Fin.elim0 * f z) := congrArg (eulerIntegral m) he
      _ = _ := by
        rw [mul_comm (eulerIntegral m f)]
        simpa only [zero_mul, add_zero] using eulerIntegral_linear ho hf hf (g Fin.elim0) 0
  | succ n ih =>
    change eulerIntegral ((m + n) + 1) _ = _
    simp only [Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral]
    have he (z : Fin (m + n) → F) (t : F) :
        Fin.snoc z t = Fin.append (fun i : Fin m => z (i.castAdd n))
          (Fin.snoc (α := fun _ => F) (fun j : Fin n => z (j.natAdd m)) t) := by
      rw [Fin.append_snoc, Fin.append_castAdd_natAdd]
    have hs (z : Fin (m + n) → F) :
        unaryEulerIntegral (fun t =>
          f (fun i => Fin.snoc (α := fun _ => F) z t (i.castAdd (n + 1))) *
          g (fun j => Fin.snoc (α := fun _ => F) z t (j.natAdd m))) =
        f (fun i => z (i.castAdd n)) * unaryEulerIntegral (fun t => g (Fin.snoc
          (α := fun _ => F) (fun j : Fin n => z (j.natAdd m)) t)) := by
      simp only [he, Fin.append_left, Fin.append_right]
      let x := fun j : Fin n => z (j.natAdd m)
      obtain ⟨hfin, hdef⟩ := fiber_definableLevels hg x
      have h := unary_definable_hasGerms ho hfin hdef
      simpa only [zero_mul, add_zero] using
        (eulerGerms_linear h h (f (fun i => z (i.castAdd n))) 0).2
    rw [funext hs]
    exact ih (lastIntegralLevels E ho g hg)

theorem eulerProduct : eulerProductStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E ho m n s t hs ht
  have he : eulerIndicator (Set.image2 Fin.append s t) =
      fun z => eulerIndicator s (fun i => z (i.castAdd n)) *
        eulerIndicator t (fun j => z (j.natAdd m)) := by
    funext z
    have hm : z ∈ Set.image2 Fin.append s t ↔
        (fun i => z (i.castAdd n)) ∈ s ∧ (fun j => z (j.natAdd m)) ∈ t := by
      constructor
      · rintro ⟨x, hx, y, hy, rfl⟩
        simpa only [Fin.append_left, Fin.append_right] using And.intro hx hy
      · rintro ⟨hx, hy⟩
        exact ⟨_, hx, _, hy, Fin.append_castAdd_natAdd⟩
    by_cases hx : (fun i : Fin m => z (i.castAdd n)) ∈ s <;>
      by_cases hy : (fun j : Fin n => z (j.natAdd m)) ∈ t <;>
      simp [eulerIndicator, hm, hx, hy]
  change eulerIntegral (m + n) (eulerIndicator (Set.image2 Fin.append s t)) =
    eulerIntegral m (eulerIndicator s) * eulerIntegral n (eulerIndicator t)
  rw [he]
  exact append_integral ho (indicator_hasLevels hs) (indicator_hasLevels ht)

open private stackCell_base from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cylinders

private noncomputable def liftCellEquiv {n : ℕ} {cells : Set (Cell F n)}
    (prev : CylindricalLevels F cells) (stack : ∀ c : cells, Stack c.val) :
    (Σ c : cells, Fin (stack c).count ⊕ Fin ((stack c).count + 1)) ≃ liftCells cells stack := by
  classical
  let e : (Σ c : cells, Fin (stack c).count ⊕ Fin ((stack c).count + 1)) →
      liftCells cells stack := fun q => ⟨stackCell (stack q.1) q.2, ⟨q.1, q.2, rfl⟩⟩
  refine Equiv.ofBijective e ⟨?_, ?_⟩
  · rintro ⟨c, i⟩ ⟨b, j⟩ hij
    obtain ⟨z, hz⟩ := decompositionCellNonempty
      ⟨_, Specs.JointGeometry.GEO13_Cylinders.CylindricalLevels.succ prev stack⟩ (e ⟨c, i⟩)
    have hz' : z ∈ (e ⟨b, j⟩).val.carrier := hij ▸ hz
    obtain ⟨a, _, ha⟩ := decompositionPartition ⟨_, prev⟩ (Fin.init z)
    have hcb : c = b :=
      (ha c (stackCell_base (stack c) i hz)).trans (ha b (stackCell_base (stack b) j hz')).symm
    subst b
    cases stackCell_unique (stack c) hz hz'
    rfl
  · rintro ⟨_, c, i, rfl⟩
    exact ⟨⟨c, i⟩, rfl⟩

omit [IsRealClosed F] in
/-- The iterated integral of a function constant on every cell is its
weighted cell sum. This identity only uses the geometry of the stacks. -/
private theorem integral_cell_values {n : ℕ} {cells : Set (Cell F n)}
    (L : CylindricalLevels F cells) (f : (Fin n → F) → ℤ)
    (v : cells → ℤ) (hv : ∀ c z, z ∈ c.val.carrier → f z = v c) :
    eulerIntegral n f = ∑ᶠ c : cells, (-1 : ℤ) ^ c.val.dimension * v c := by
  classical
  induction L with
  | zero =>
    let c : ({pointCell F} : Set (Cell F 0)) := ⟨pointCell F, rfl⟩
    letI : Unique ({pointCell F} : Set (Cell F 0)) :=
      ⟨⟨c⟩, fun b => Subtype.ext b.property⟩
    rw [finsum_eq_sum_of_fintype, Finset.univ_unique, Finset.sum_singleton]
    change f Fin.elim0 = (-1 : ℤ) ^ c.val.dimension * v c
    simpa [eulerIntegral, c, pointCell, Specs.JointGeometry.GEO13_Cylinders.pointCell] using
      hv c Fin.elim0 (mem_univ _)
  | succ prev stack ih =>
    let e := liftCellEquiv prev stack
    let w (c : _) (i : Fin (stack c).count ⊕ Fin ((stack c).count + 1)) := v (e ⟨c, i⟩)
    let W := fun c => (∑ i, w c (.inl i)) - ∑ j, w c (.inr j)
    have hW c x hx : unaryEulerIntegral (fun t => f (Fin.snoc x t)) = W c :=
      stack_integral (stack c) ⟨x, hx⟩ f (w c) (fun i z hz => hv (e ⟨c, i⟩) z hz)
    rw [eulerIntegral, ih _ W hW, ← finsum_comp_equiv e]
    letI := (decompositionFinite ⟨_, prev⟩).fintype
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    rw [Fintype.sum_sigma' (fun c i => (-1 : ℤ) ^ (e ⟨c, i⟩).val.dimension * w c i)]
    apply Finset.sum_congr rfl
    intro c _
    rw [Fintype.sum_sum_type]
    simp only [W, mul_sub, Finset.mul_sum]
    have hsec (i : Fin (stack c).count) :
        (e ⟨c, .inl i⟩).val.dimension = c.val.dimension := rfl
    have hband (j : Fin ((stack c).count + 1)) :
        (e ⟨c, .inr j⟩).val.dimension = c.val.dimension + 1 := rfl
    simp only [hsec, hband, pow_succ, mul_neg_one, neg_mul, Finset.sum_neg_distrib,
      sub_eq_add_neg, w]

theorem eulerCellSum : eulerCellSumStatement.{u,v,w} := by
  classical
  intro F _ _ _ _ E n s d _ hc
  let v (c : d.1) : ℤ := if c.val.carrier ⊆ s then 1 else 0
  have hv (c : d.1) (z : Fin n → F) (hz : z ∈ c.val.carrier) :
      eulerIndicator s z = v c := by
    by_cases hs : z ∈ s
    · simp [eulerIndicator, hs, v, compatible_cell_subset hc (mem_singleton _) c hz hs]
    · have hn : ¬ c.val.carrier ⊆ s := fun h => hs (h hz)
      simp [eulerIndicator, hs, v, hn]
  change eulerIntegral n (eulerIndicator s) = _
  rw [integral_cell_values d.2 _ v hv]
  apply finsum_congr
  intro c
  by_cases h : c.val.carrier ⊆ s <;> simp [v, h]

end Definability

noncomputable abbrev unaryEulerIntegral := @Specs.JointGeometry.GEO13_EulerIntegral.unaryEulerIntegral
noncomputable abbrev eulerIntegral := @Specs.JointGeometry.GEO13_EulerIntegral.eulerIntegral
noncomputable abbrev eulerCharacteristic := @Specs.JointGeometry.GEO13_EulerIntegral.eulerCharacteristic
abbrev HasDefinableLevels := @Specs.JointGeometry.GEO13_EulerIntegral.HasDefinableLevels

end JointGeometry.GEO13
