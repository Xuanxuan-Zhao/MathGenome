import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_OMin
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Definability
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.IsLUB
import Mathlib.Topology.Clopen

namespace JointGeometry.GEO13

open Set FirstOrder Filter Topology
open Specs.JointGeometry.GEO13_Definability

set_option linter.style.haveILetI false

universe u v w i j k
variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]

section FormulaCalculus

variable {E : Expansion.{u,v,w} F}
local instance : E.language.Structure F := E.interpretation

private abbrev D {ι : Type*} (E : Expansion F) (P : (ι → F) → Prop) :=
  Definable E {x | P x}

private theorem dCongr {ι : Type*} {P Q : (ι → F) → Prop}
    (hP : D E P) (h : ∀ x, Q x ↔ P x) : D E Q :=
  (congrArg (Definable E) (Set.ext h)).mpr hP

private theorem dPull {ι κ : Type*} {P : (ι → F) → Prop}
    (h : D E P) (f : ι → κ) : D E (fun x => P (x ∘ f)) :=
  Set.Definable.preimage_comp f h

private theorem dAnd {ι : Type*} {P Q : (ι → F) → Prop}
    (hP : D E P) (hQ : D E Q) : D E (fun x => P x ∧ Q x) :=
  Set.Definable.inter hP hQ

private theorem dNot {ι : Type*} {P : (ι → F) → Prop}
    (hP : D E P) : D E (fun x => ¬ P x) :=
  Set.Definable.compl hP

private theorem dImp {ι : Type*} {P Q : (ι → F) → Prop}
    (hP : D E P) (hQ : D E Q) : D E (fun x => P x → Q x) := by
  classical
  change Definable E {x | P x → Q x}
  rw [show {x | P x → Q x} = {x | ¬ P x ∨ Q x} from ext (fun _ => imp_iff_not_or), ofPred_or]
  exact Set.Definable.union (dNot hP) hQ

private theorem dEx {ι κ : Type*} [Finite κ] {P : ((ι ⊕ κ) → F) → Prop}
    (hP : D E P) : D E (fun x => ∃ y : κ → F, P (Sum.elim x y)) :=
  Set.Definable.exists_of_finite hP

private theorem dAll {ι κ : Type*} [Finite κ] {P : ((ι ⊕ κ) → F) → Prop}
    (hP : D E P) : D E (fun x => ∀ y : κ → F, P (Sum.elim x y)) :=
  Set.Definable.forall_of_finite hP

private theorem dFiniteAll {ι κ : Type*} [Finite κ] {P : κ → (ι → F) → Prop}
    (h : ∀ k, D E (P k)) : D E (fun x => ∀ k, P k x) := by
  change Definable E {x | ∀ k, P k x}
  rw [ofPred_forall]
  exact Set.definable_iInter_of_finite h

private theorem dLe {ι : Type*} (a b : ι) : D E (fun x => x a ≤ x b) := by
  letI := orderedRingStructure F
  have h : (∅ : Set F).Definable orderedRingLanguage {x : ι → F | x a ≤ x b} := by
    apply (Set.empty_definable_iff).2
    refine ⟨(Language.leSymb : orderedRingLanguage.Relations 2).formula
      (fun i => Language.Term.var (![a,b] i)), ?_⟩
    ext x
    change (x a ≤ x b) ↔ x (![a,b] 0) ≤ x (![a,b] 1)
    rfl
  letI : E.inclusion.IsExpansionOn F := E.preserves
  exact (h.map_expansion E.inclusion).mono (empty_subset _)

private theorem dLt {ι : Type*} (a b : ι) : D E (fun x => x a < x b) := by
  simpa only [not_le] using dNot (E := E) (dLe b a)

private theorem dBox {ι : Type*} {n : ℕ} (a b c : Fin n → ι) :
    D E (fun x => x ∘ c ∈ openBox (x ∘ a) (x ∘ b)) :=
  dFiniteAll fun j => dAnd (dLt (a j) (c j)) (dLt (c j) (b j))

theorem definable_boolean : booleanStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ι s t hs ht
  letI := E.interpretation
  exact ⟨Set.Definable.inter hs ht, Set.Definable.union hs ht,
    Set.Definable.compl hs, Set.Definable.sdiff hs ht⟩

theorem definable_finite_boolean : finiteBooleanStatement.{u,v,w,i,j} := by
  intro F _ _ _ _ E ι κ _ s hs
  letI := E.interpretation
  exact ⟨Set.definable_iInter_of_finite hs, Set.definable_iUnion_of_finite hs⟩

theorem definable_coordinates : coordinatesStatement.{u,v,w,i,j} := by
  intro F _ _ _ _ E ι κ f s hs
  exact dPull (P := fun x => x ∈ s) hs f

theorem definable_product : productStatement.{u,v,w,i,j} := by
  intro F _ _ _ _ E ι κ s t hs ht
  exact dAnd (dPull (P := fun x => x ∈ s) hs Sum.inl)
    (dPull (P := fun x => x ∈ t) ht Sum.inr)

theorem definable_projection : projectionStatement.{u,v,w,i,j} := by
  intro F _ _ _ _ E ι κ _ r hr
  exact ⟨dEx (P := fun x => x ∈ r) hr, dAll (P := fun x => x ∈ r) hr⟩

theorem definable_unique_selection : uniqueSelectionStatement.{u,v,w,i,j} := by
  classical
  intro F _ _ _ _ E ι κ s r hs hr hex
  let f : s → κ → F := fun x => Classical.choose (hex x x.property)
  have hf (x : s) := Classical.choose_spec (hex x x.property)
  refine ⟨f, ?_, fun x => (hf x).1⟩
  have h := dAnd (dPull (P := fun x => x ∈ s) hs (Sum.inl : ι → ι ⊕ κ)) hr
  change Definable E (graph f)
  convert h using 1
  ext z
  change (∃ x : s, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = f x) ↔
    z ∘ Sum.inl ∈ s ∧ z ∈ r
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx ▸ x.property, ?_⟩
    have hp : Sum.elim x.val (f x) ∈ r := (hf x).1
    rwa [← hx, ← hy, Sum.elim_comp_inl_inr] at hp
  · rintro ⟨hx, hrz⟩
    refine ⟨⟨z ∘ Sum.inl, hx⟩, rfl, (hf _).2 _ ?_⟩
    simpa only [Sum.elim_comp_inl_inr] using hrz

theorem definable_composition : compositionStatement.{u,v,w,i,j,k} := by
  intro F _ _ _ _ E ι κ τ _ s t f g hf hg h
  have hfg := dEx (dAnd
    (dPull (P := fun z => z ∈ graph f) hf
      (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr : ι ⊕ κ → (ι ⊕ τ) ⊕ κ))
    (dPull (P := fun z => z ∈ graph g) hg
      (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr) : κ ⊕ τ → (ι ⊕ τ) ⊕ κ)))
  change Definable E (graph fun x : s => g ⟨f x, h x⟩)
  convert hfg using 1
  ext z
  change (∃ x : s, z ∘ Sum.inl = x.val ∧ z ∘ Sum.inr = g ⟨f x, h x⟩) ↔
    ∃ y : κ → F, (∃ x : s, z ∘ Sum.inl = x.val ∧ y = f x) ∧
      (∃ w : t, y = w.val ∧ z ∘ Sum.inr = g w)
  constructor
  · rintro ⟨x, hx, hz⟩
    exact ⟨f x, ⟨x, hx, rfl⟩, ⟨⟨f x, h x⟩, rfl, hz⟩⟩
  · rintro ⟨y, ⟨x, hx, rfl⟩, ⟨w, hw, hz⟩⟩
    have he : (⟨f x, h x⟩ : t) = w := Subtype.ext hw
    exact ⟨x, hx, he ▸ hz⟩

end FormulaCalculus

section Boxes

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

omit [IsRealClosed F] in
private theorem nhds_openBox {n : ℕ} (a : Fin n → F) :
    (𝓝 a).HasBasis
      (fun z : Fin n ⊕ Fin n → F => a ∈ openBox (z ∘ Sum.inl) (z ∘ Sum.inr))
      (fun z => openBox (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  constructor
  intro U
  constructor
  · intro hU
    rw [nhds_pi, Filter.mem_pi] at hU
    obtain ⟨I, hI, V, hV, hVU⟩ := hU
    choose l r ha hsub using
      fun i => mem_nhds_iff_exists_Ioo_subset.mp (hV i)
    exact ⟨Sum.elim l r, ha, fun x hx => hVU (fun i _ => hsub i (hx i))⟩
  · rintro ⟨z, ha, hz⟩
    apply mem_of_superset _ hz
    rw [show openBox (z ∘ Sum.inl) (z ∘ Sum.inr) =
      univ.pi (fun i => Ioo (z (Sum.inl i)) (z (Sum.inr i))) from
      ext (fun x => by simp [Specs.JointGeometry.GEO13_OMin.openBox, Set.mem_pi])]
    apply set_pi_mem_nhds (i := univ) finite_univ
    exact fun i _ => Ioo_mem_nhds (ha i).1 (ha i).2

omit [IsRealClosed F] in
private theorem graphLimit_iff_boxes {n m : ℕ} {r : Set (Fin n ⊕ Fin m → F)}
    {a : Fin n → F} {b : Fin m → F} :
    graphLimit r a b ↔
      ∀ B : Fin m ⊕ Fin m → F, b ∈ openBox (B ∘ Sum.inl) (B ∘ Sum.inr) →
        ∃ A : Fin n ⊕ Fin n → F, a ∈ openBox (A ∘ Sum.inl) (A ∘ Sum.inr) ∧
          ∀ z : Fin n ⊕ Fin m → F, z ∈ r →
            z ∘ Sum.inl ∈ openBox (A ∘ Sum.inl) (A ∘ Sum.inr) →
            z ∘ Sum.inr ∈ openBox (B ∘ Sum.inl) (B ∘ Sum.inr) := by
  constructor
  · intro h B hB
    obtain ⟨U, hU, h⟩ := h _ ((nhds_openBox b).mem_of_mem hB)
    obtain ⟨A, hA, hAU⟩ := (nhds_openBox a).mem_iff.mp hU
    exact ⟨A, hA, fun z hz hx => h _ (hAU hx) _ (by simpa only [Sum.elim_comp_inl_inr])⟩
  · intro h V hV
    obtain ⟨B, hB, hBV⟩ := (nhds_openBox b).mem_iff.mp hV
    obtain ⟨A, hA, h⟩ := h B hB
    exact ⟨_, (nhds_openBox a).mem_of_mem hA,
      fun x hx y hy => hBV (h (Sum.elim x y) hy hx)⟩

theorem graphLimit_graph_iff : graphLimitMapStatement.{u} := by
  intro F _ _ _ _ n m s f a b
  change (∀ V ∈ 𝓝 b, ∃ U ∈ 𝓝 a, ∀ x ∈ U, ∀ y, Sum.elim x y ∈ graph f → y ∈ V) ↔
    Tendsto f (comap Subtype.val (𝓝 a)) (𝓝 b)
  simp only [Filter.tendsto_def, Filter.mem_comap]
  constructor
  · intro h V hV
    obtain ⟨U, hU, h⟩ := h V hV
    exact ⟨U, hU, fun x hx => h x.val hx (f x) ⟨x, rfl, rfl⟩⟩
  · intro h V hV
    obtain ⟨U, hU, h⟩ := h V hV
    refine ⟨U, hU, fun x hx y ⟨z, hz, hy⟩ => ?_⟩
    change y = f z at hy
    change x = z.val at hz
    exact hy.symm ▸ h (show z.val ∈ U from hz ▸ hx)

theorem graphLimit_continuousAt_iff : graphLimitContinuousAtStatement.{u} := by
  intro F _ _ _ _ n m s f x
  rw [ContinuousAt, nhds_subtype]
  exact graphLimit_graph_iff f x.val (f x)

theorem definable_closure_family : closureFamilyStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ι n s hs
  -- Quantify over a box about the center, then over a point of the fiber in that box.
  have hForm := dAll
    (dImp
      (dBox (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
        (fun i => Sum.inl (Sum.inr i)))
      (dEx (dAnd
        (dBox (fun i => Sum.inl (Sum.inr (Sum.inl i))) (fun i => Sum.inl (Sum.inr (Sum.inr i)))
          Sum.inr)
        (dPull (P := fun z => z ∈ s) hs
          (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr)))))
  convert hForm using 1
  ext z
  rw [mem_ofPred_eq, mem_closure_iff_nhds_basis (nhds_openBox (z ∘ Sum.inr))]
  simp only [fiber, mem_ofPred_eq, Sum.comp_elim, and_comm]
  rfl

theorem definable_limit_family : limitFamilyStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ι n m r hr
  -- Append the target box, the source box, and the test graph point in that order.
  have hForm := dAll
    (dImp
      (dBox (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
        (fun i => Sum.inl (Sum.inr (Sum.inr i))))
      (dEx (dAnd
        (dBox (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i))
          (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inl i)))))
        (dAll (dImp
          (dPull (P := fun z => z ∈ r) hr
            (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
              (Sum.elim (fun i => Sum.inr (Sum.inl i)) (fun i => Sum.inr (Sum.inr i)))))
          (dImp
            (dBox (fun i => Sum.inl (Sum.inr (Sum.inl i))) (fun i => Sum.inl (Sum.inr (Sum.inr i)))
              (fun i => Sum.inr (Sum.inl i)))
            (dBox (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inl i))))
              (fun i => Sum.inl (Sum.inl (Sum.inr (Sum.inr i))))
              (fun i => Sum.inr (Sum.inr i)))))))))
  convert hForm using 1
  ext z
  have resum (q : Fin n ⊕ Fin m → F) :
      Sum.elim (fun i => q (Sum.inl i)) (fun i => q (Sum.inr i)) = q :=
    Sum.elim_comp_inl_inr q
  simp only [mem_ofPred_eq, fiber, Sum.comp_elim]
  simpa only [mem_ofPred_eq, fiber, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, resum] using
    (graphLimit_iff_boxes (r := fiber r (z ∘ Sum.inl))
      (a := z ∘ Sum.inr ∘ Sum.inl) (b := z ∘ Sum.inr ∘ Sum.inr))

theorem definable_continuity_family : continuityFamilyStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ι n m r hr
  have hl := definable_limit_family E hr
  letI := E.interpretation
  exact Set.Definable.inter (L := E.language) (A := (univ : Set F)) hr hl

end Boxes

private theorem finOne_eq_constant {K : Type*} (x : Fin 1 → K) : (fun _ => x 0) = x :=
  funext fun i => (congrArg x (Fin.eq_zero i)).symm

private theorem forall_finOne {K : Type*} {P : (Fin 1 → K) → Prop} :
    (∀ y, P y) ↔ ∀ y : K, P (fun _ => y) :=
  ⟨fun h y => h (fun _ => y), fun h y => finOne_eq_constant y ▸ h (y 0)⟩

theorem definable_extrema_family : extremaFamilyStatement.{u,v,w,i} := by
  intro F _ _ _ _ E ι s hs
  constructor
  · have hForm := dAnd (ι := ι ⊕ Fin 1)
      (dAll (dImp
        (dPull (P := fun z => z ∈ s) hs (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
        (dLe (E := E) (Sum.inr 0) (Sum.inl (Sum.inr 0)))))
      (dAll (κ := Fin 1) (dImp
        (dAll (dImp
          (dPull (P := fun z => z ∈ s) hs
            (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr))
          (dLe (E := E) (Sum.inr 0) (Sum.inl (Sum.inr 0)))))
        (dLe (E := E) (Sum.inl (Sum.inr 0)) (Sum.inr 0))))
    refine dCongr (ι := ι ⊕ Fin 1) hForm (Q := fun z => IsLUB
      {x | Sum.elim (z ∘ Sum.inl) (fun _ => x) ∈ s} (z (Sum.inr 0))) ?_
    intro z
    simp only [IsLUB, IsLeast, mem_upperBounds, mem_lowerBounds, Sum.comp_elim]
    simp only [mem_ofPred_eq, forall_finOne, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  · have hForm := dAnd (ι := ι ⊕ Fin 1)
      (dAll (dImp
        (dPull (P := fun z => z ∈ s) hs (Sum.elim (fun i => Sum.inl (Sum.inl i)) Sum.inr))
        (dLe (E := E) (Sum.inl (Sum.inr 0)) (Sum.inr 0))))
      (dAll (κ := Fin 1) (dImp
        (dAll (dImp
          (dPull (P := fun z => z ∈ s) hs
            (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) Sum.inr))
          (dLe (E := E) (Sum.inl (Sum.inr 0)) (Sum.inr 0))))
        (dLe (E := E) (Sum.inr 0) (Sum.inl (Sum.inr 0)))))
    refine dCongr (ι := ι ⊕ Fin 1) hForm (Q := fun z => IsGLB
      {x | Sum.elim (z ∘ Sum.inl) (fun _ => x) ∈ s} (z (Sum.inr 0))) ?_
    intro z
    simp only [IsGLB, IsGreatest, mem_upperBounds, mem_lowerBounds, Sum.comp_elim]
    simp only [mem_ofPred_eq, forall_finOne, Function.comp_def, Sum.elim_inl, Sum.elim_inr]

section DefinableCompleteness

@[to_dual]
private theorem exists_isLUB_union {K : Type*} [LinearOrder K] {s t : Set K}
    (hs : s.Nonempty → ∃ a, IsLUB s a) (ht : t.Nonempty → ∃ a, IsLUB t a)
    (hne : (s ∪ t).Nonempty) : ∃ a, IsLUB (s ∪ t) a := by
  classical
  by_cases hs' : s.Nonempty
  · by_cases ht' : t.Nonempty
    · obtain ⟨a, ha⟩ := hs hs'
      obtain ⟨b, hb⟩ := ht ht'
      exact ⟨a ⊔ b, ha.union hb⟩
    · rw [Set.not_nonempty_iff_eq_empty.mp ht', union_empty]
      exact hs hs'
  · rw [Set.not_nonempty_iff_eq_empty.mp hs', empty_union] at hne ⊢
    exact ht hne

@[to_dual]
private theorem exists_isLUB_finset_union {K κ : Type*} [LinearOrder K]
    (I : Finset κ) (s : κ → Set K)
    (hs : ∀ i ∈ I, BddAbove (s i) → (s i).Nonempty → ∃ a, IsLUB (s i) a)
    (hb : BddAbove (⋃ i ∈ I, s i)) (hne : (⋃ i ∈ I, s i).Nonempty) :
    ∃ a, IsLUB (⋃ i ∈ I, s i) a := by
  classical
  induction I using Finset.induction_on with
  | empty => simp at hne
  | insert i I hi ih =>
    rw [Finset.set_biUnion_insert] at hb hne ⊢
    exact exists_isLUB_union (hs i (Finset.mem_insert_self ..) (hb.mono subset_union_left))
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)) (hb.mono subset_union_right)) hne

omit [IsRealClosed F] in
private theorem exists_isLUB_openInterval {a : WithBot F} {b : WithTop F}
    (hb : BddAbove (openInterval a b)) (hne : (openInterval a b).Nonempty) :
    ∃ c, IsLUB (openInterval a b) c := by
  cases b with
  | top =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨M, hM⟩ := hb
    obtain ⟨y, hy⟩ := exists_gt (max M x)
    have hxy := (le_max_right M x).trans_lt hy
    have hmy := (le_max_left M x).trans_lt hy
    have hz : y ∈ openInterval a ⊤ :=
      ⟨hx.1.trans (WithBot.coe_lt_coe.mpr hxy), WithTop.coe_lt_top y⟩
    exact (not_lt_of_ge (hM hz) hmy).elim
  | coe b =>
    refine ⟨b, ?_⟩
    cases a with
    | bot =>
      have he : openInterval (⊥ : WithBot F) (b : WithTop F) = Iio b := by
        ext x
        simp [Specs.JointGeometry.GEO13_OMin.openInterval]
      rw [he]
      exact isLUB_Iio
    | coe a =>
      have he : openInterval (a : WithBot F) (b : WithTop F) = Ioo a b := by
        ext x
        simp [Specs.JointGeometry.GEO13_OMin.openInterval]
      rw [he] at hne ⊢
      obtain ⟨x, hx⟩ := hne
      refine ⟨fun _ hy => hy.2.le, fun M hM => le_of_not_gt fun hMb => ?_⟩
      obtain ⟨y, hy₁, hy₂⟩ := exists_between (max_lt (hx.1.trans hx.2) hMb)
      exact (not_lt_of_ge (hM ⟨(le_max_left a M).trans_lt hy₁, hy₂⟩))
        ((le_max_right a M).trans_lt hy₁)

omit [IsRealClosed F] in
private theorem exists_isGLB_openInterval {a : WithBot F} {b : WithTop F}
    (hb : BddBelow (openInterval a b)) (hne : (openInterval a b).Nonempty) :
    ∃ c, IsGLB (openInterval a b) c := by
  cases a with
  | bot =>
    obtain ⟨x, hx⟩ := hne
    obtain ⟨M, hM⟩ := hb
    obtain ⟨y, hy⟩ := exists_lt (min M x)
    have hyx := hy.trans_le (min_le_right M x)
    have hym := hy.trans_le (min_le_left M x)
    have hz : y ∈ openInterval ⊥ b :=
      ⟨WithBot.bot_lt_coe y, (WithTop.coe_lt_coe.mpr hyx).trans hx.2⟩
    exact (not_lt_of_ge (hM hz) hym).elim
  | coe a =>
    refine ⟨a, ?_⟩
    cases b with
    | top =>
      have he : openInterval (a : WithBot F) (⊤ : WithTop F) = Ioi a := by
        ext x
        simp [Specs.JointGeometry.GEO13_OMin.openInterval]
      rw [he]
      exact isGLB_Ioi
    | coe b =>
      have he : openInterval (a : WithBot F) (b : WithTop F) = Ioo a b := by
        ext x
        simp [Specs.JointGeometry.GEO13_OMin.openInterval]
      rw [he] at hne ⊢
      obtain ⟨x, hx⟩ := hne
      exact isGLB_Ioo (hx.1.trans hx.2)

theorem exists_isLUB_of_definable : supStatement.{u,v,w} := by
  intro F _ _ _ _ E ho s hd hn hb
  obtain ⟨points, intervals, rfl⟩ := ho s hd
  apply exists_isLUB_union _ _ hn
  · intro hp
    have hne : points.Nonempty := hp
    exact ⟨points.max' hne, (show IsGreatest (points : Set F) _ from
      ⟨points.max'_mem hne, fun _ hx => points.le_max' _ hx⟩).isLUB⟩
  · exact exists_isLUB_finset_union intervals (fun p => openInterval p.1 p.2)
      (fun _ _ => exists_isLUB_openInterval) (hb.mono subset_union_right)

theorem exists_isGLB_of_definable : infStatement.{u,v,w} := by
  intro F _ _ _ _ E ho s hd hn hb
  obtain ⟨points, intervals, rfl⟩ := ho s hd
  apply exists_isGLB_union _ _ hn
  · intro hp
    have hne : points.Nonempty := hp
    exact ⟨points.min' hne, (show IsLeast (points : Set F) _ from
      ⟨points.min'_mem hne, fun _ hx => points.min'_le _ hx⟩).isGLB⟩
  · exact exists_isGLB_finset_union intervals (fun p => openInterval p.1 p.2)
      (fun _ _ => exists_isGLB_openInterval) (hb.mono subset_union_right)

end DefinableCompleteness

section ConnectedIntervals

local instance : TopologicalSpace F := Preorder.topology F
local instance : OrderTopology F := ⟨rfl⟩

private theorem dSingleton (E : Expansion F) (c : F) :
    D E (fun x : Fin 1 → F => x 0 = c) := by
  letI := E.interpretation
  exact Set.Definable.singleton_of_mem E.language (mem_univ c)

private theorem dScalarSection {E : Expansion F} {ι : Type*}
    {P : (ι ⊕ Fin 1 → F) → Prop} (hP : D E P) (c : F) :
    D E (fun x => P (Sum.elim x (fun _ => c))) := by
  have h := dEx (dAnd hP (dPull (dSingleton E c) Sum.inr))
  refine (congrArg (Definable E) ?_).mpr h
  ext x
  change P (Sum.elim x (fun _ => c)) ↔ ∃ y : Fin 1 → F, P (Sum.elim x y) ∧ y 0 = c
  constructor
  · exact fun hx => ⟨_, hx, rfl⟩
  · rintro ⟨y, hy, hc⟩
    have he : y = fun _ => c := funext fun j => Fin.eq_zero j ▸ hc
    rwa [← he]

private theorem dIcc (E : Expansion F) (a b : F) : Definable₁ E (Icc a b) :=
  dAnd (dScalarSection (dLe (Sum.inr 0) (Sum.inl 0)) a)
    (dScalarSection (dLe (Sum.inl 0) (Sum.inr 0)) b)

private theorem dIio (E : Expansion F) (c : F) : Definable₁ E (Iio c) :=
  dScalarSection (dLt (Sum.inl 0) (Sum.inr 0)) c

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem relative_mem_of_closure {s t A : Set F} (hst : A ⊆ s) (ht : A ⊆ t)
    (hc : IsClosed ((Subtype.val : s → F) ⁻¹' t)) {c : F} (hs : c ∈ s)
    (hcl : c ∈ closure A) : c ∈ t := by
  have hi : (⟨c, hs⟩ : s) ∈ closure ((Subtype.val : s → F) ⁻¹' A) := by
    rw [closure_subtype, image_preimage_eq_of_subset]
    · exact hcl
    · simpa only [Subtype.range_coe] using hst
  exact hc.closure_subset (closure_mono (preimage_mono ht) hi)

private theorem no_increasing_cut {E : Expansion F} (ho : IsOMinimal E)
    {s t : Set F} (hs : OrdConnected s) (hd : Definable₁ E t)
    (ht : IsClopen ((Subtype.val : s → F) ⁻¹' t))
    {a b : F} (ha : a ∈ s) (hb : b ∈ s) (hat : a ∈ t) (hbt : b ∉ t) (hab : a ≤ b) :
    False := by
  let A := t ∩ Icc a b
  have hA : A.Nonempty := ⟨a, hat, le_rfl, hab⟩
  obtain ⟨c, hc⟩ := exists_isLUB_of_definable E ho
    (show Definable₁ E A from dAnd hd (dIcc E a b)) hA ⟨b, fun _ hx => hx.2.2⟩
  have hac : a ≤ c := hc.1 (show a ∈ A from ⟨hat, le_rfl, hab⟩)
  have hcb : c ≤ b := hc.2 (fun _ hx => hx.2.2)
  have hcs : c ∈ s := hs.out ha hb ⟨hac, hcb⟩
  have hct : c ∈ t := relative_mem_of_closure (fun _ hx => hs.out ha hb hx.2)
    inter_subset_left ht.1 hcs (hc.mem_closure hA)
  have hcb' : c < b := lt_of_le_of_ne hcb (fun he => hbt (he ▸ hct))
  have hnot : Ioc c b ⊆ tᶜ := fun x hx hxt =>
    (not_le_of_gt hx.1) (hc.1 (show x ∈ A from ⟨hxt, hac.trans hx.1.le, hx.2⟩))
  have hclosed : IsClosed ((Subtype.val : s → F) ⁻¹' tᶜ) := ht.compl.1
  exact relative_mem_of_closure (fun _ hx => hs.out ha hb ⟨hac.trans hx.1.le, hx.2⟩)
    hnot hclosed hcs ((isGLB_Ioc hcb').mem_closure ⟨b, hcb', le_rfl⟩) hct

private theorem no_definable_cut {E : Expansion F} (ho : IsOMinimal E)
    {s t : Set F} (hs : OrdConnected s) (hd : Definable₁ E t)
    (ht : IsClopen ((Subtype.val : s → F) ⁻¹' t))
    {a b : F} (ha : a ∈ s) (hb : b ∈ s) (hat : a ∈ t) (hbt : b ∉ t) : False := by
  rcases le_total a b with hab | hba
  · exact no_increasing_cut ho hs hd ht ha hb hat hbt hab
  · exact no_increasing_cut ho hs (t := tᶜ) (dNot hd) ht.compl hb ha hbt
      (fun h => h hat) hba

theorem interval_definablyConnected : intervalConnectedStatement.{u,v,w} := by
  intro F _ _ _ _ E ho s hne hs
  let S : Set (Fin 1 → F) := {x | x 0 ∈ s}
  change DefinablyConnected E S
  obtain ⟨a, ha⟩ := hne
  refine ⟨⟨fun _ => a, ha⟩, ?_⟩
  intro T hTS hT hd hcl
  let t : Set F := {x | (fun _ : Fin 1 => x) ∈ T}
  have hdt : Definable₁ E t := by
    change Definable E {x | (fun _ : Fin 1 => x 0) ∈ T}
    exact (congrArg (Definable E) (ext fun x => by rw [mem_ofPred_eq, finOne_eq_constant x])).mpr hd
  let e : s → S := fun x => ⟨fun _ => x.val, x.property⟩
  have he : Continuous e :=
    (continuous_pi fun _ => continuous_subtype_val).subtype_mk _
  have hcl' : IsClopen ((Subtype.val : s → F) ⁻¹' t) :=
    (show IsClopen ((Subtype.val : S → (Fin 1 → F)) ⁻¹' T) from hcl).preimage he
  apply subset_antisymm hTS
  intro y hy
  by_contra hyt
  obtain ⟨x, hx⟩ := hT
  exact no_definable_cut ho hs hdt hcl' (hTS hx) hy
    (show (fun _ : Fin 1 => x 0) ∈ T from finOne_eq_constant x ▸ hx)
    (fun hh => hyt (show y ∈ T from finOne_eq_constant y ▸ hh))

theorem definable_intermediate_value : ivtStatement.{u,v,w} := by
  intro F _ _ _ _ E ho s hs f hd hf
  constructor
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ c hc
  by_contra hcr
  have hac : f a < c := lt_of_le_of_ne hc.1 (fun he => hcr ⟨a, he⟩)
  have hcb : c < f b := lt_of_le_of_ne hc.2 (fun he => hcr ⟨b, he.symm⟩)
  let t : Set F := {x | ∃ hx : x ∈ s, f ⟨x, hx⟩ < c}
  let S : Set (Fin 1 → F) := {x | x 0 ∈ s}
  let g : S → Fin 1 → F := fun x _ => f ⟨x.val 0, x.property⟩
  have hForm := dEx (dAnd (P := fun z => z ∈ graph g) hd (dPull (dIio E c) Sum.inr))
  have hdt : Definable₁ E t := by
    change Definable E {x | x 0 ∈ t}
    refine (congrArg (Definable E) ?_).mpr hForm
    ext x
    change (∃ hx : x 0 ∈ s, f ⟨x 0, hx⟩ < c) ↔
      ∃ y : Fin 1 → F, (∃ z : S, x = z.val ∧ y = g z) ∧ y 0 < c
    constructor
    · rintro ⟨hx, xlt⟩
      exact ⟨g ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl, rfl⟩, xlt⟩
    · rintro ⟨y, ⟨z, rfl, rfl⟩, hy⟩
      exact ⟨z.property, hy⟩
  have hpre : (Subtype.val : s → F) ⁻¹' t = f ⁻¹' Iio c := by
    ext x
    exact ⟨fun ⟨_, hx⟩ => hx, fun hx => ⟨x.property, hx⟩⟩
  have hpre' : f ⁻¹' Iio c = f ⁻¹' Iic c := by
    ext x
    exact ⟨le_of_lt, fun hx => lt_of_le_of_ne hx (fun he => hcr ⟨x, he⟩)⟩
  have hcl : IsClopen ((Subtype.val : s → F) ⁻¹' t) :=
    ⟨(hpre.trans hpre') ▸ isClosed_Iic.preimage hf, hpre ▸ isOpen_Iio.preimage hf⟩
  exact no_definable_cut ho hs hdt hcl a.property b.property ⟨a.property, hac⟩
    (fun ⟨_, h⟩ => (not_lt_of_gt hcb) h)

end ConnectedIntervals

end JointGeometry.GEO13
