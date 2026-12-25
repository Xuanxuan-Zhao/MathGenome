import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_GenericClosure
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_FamilyContinuity

namespace JointGeometry.GEO13

open Set Filter Topology
open Specs.JointGeometry.GEO13_Definability
open Specs.JointGeometry.GEO13_Dimension (intrinsicDimension)
open Specs.JointGeometry.GEO13_CellGeometry
open Specs.JointGeometry.GEO13_FamilyContinuity

open private dCongr dPull dAnd dNot dEx dFiniteAll nhds_openBox
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private definable_cell_carrier compatible_cell_subset from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_ContinuityStep
open private squashPower scalar_squash scalar_coord scalar_lt scalar_const
  definable_restrict_map from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellGeometry
open private graph_elim_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

universe u v w

variable {F : Type u} [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F]
  {E : Expansion.{u,v,w} F} {m n k : ℕ}

private local instance : TopologicalSpace F := Preorder.topology F
private local instance : OrderTopology F := ⟨rfl⟩

private theorem definable_restrict_family {ι : Type*} {B : Set (Fin m → F)}
    {A : Set (Fin m ⊕ ι → F)} (hB : Definable E B) (hA : Definable E A) :
    Definable E (restrictFamily A B) :=
  dAnd hA (dPull hB Sum.inl)

omit [Field F] [LinearOrder F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem fiber_restrict_family {ι : Type*} {B : Set (Fin m → F)}
    {A : Set (Fin m ⊕ ι → F)} {x : Fin m → F} (hx : x ∈ B) :
    fiber (restrictFamily A B) x = fiber A x := by
  ext y
  simp [fiber, restrictFamily, Specs.JointGeometry.GEO13_Dimension.restrictFamily, hx]

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem closure_on_open_piece {A : Set (Fin m ⊕ Fin n → F)}
    {B C : Set (Fin m → F)} (hC : IsOpen C) (hCB : C ⊆ B)
    {x : Fin m → F} (hx : x ∈ C) :
    fiber (closure (restrictFamily A C)) x = fiber (closure (restrictFamily A B)) x := by
  ext y
  change Sum.elim x y ∈ closure (restrictFamily A C) ↔
    Sum.elim x y ∈ closure (restrictFamily A B)
  constructor
  · intro hy
    apply closure_mono (s := restrictFamily A C) (t := restrictFamily A B) _ hy
    exact fun z hz => ⟨hz.1, hCB hz.2⟩
  · intro hy
    apply mem_closure_iff.mpr
    intro U hU hxy
    have hO : IsOpen {z : Fin m ⊕ Fin n → F | z ∘ Sum.inl ∈ C} :=
      hC.preimage (continuous_pi fun i => continuous_apply (Sum.inl i))
    obtain ⟨z, hz, hzB⟩ := mem_closure_iff.mp hy _ (hU.inter hO) ⟨hxy, by simpa⟩
    exact ⟨z, hz.1, hzB.1, hz.2⟩

private theorem singleton_partition {C : Set (Fin m → F)}
    (hne : C.Nonempty) (hd : Definable E C) : IsDefinablePartition E C {C} := by
  refine ⟨finite_singleton _, ?_, ?_⟩
  · simp [hne, hd]
  · intro x hx
    exact ⟨C, ⟨rfl, hx⟩, fun _ h => h.1⟩

private theorem partition_refinement {B : Set (Fin m → F)} {P : Set (Set (Fin m → F))}
    (hP : IsDefinablePartition E B P) {Q : P → Set (Set (Fin m → F))}
    (hQ : ∀ C : P, IsDefinablePartition E C.val (Q C)) :
    IsDefinablePartition E B (⋃ C : P, Q C) := by
  have := hP.1.to_subtype
  refine ⟨finite_iUnion fun C => (hQ C).1, ?_, ?_⟩
  · intro D hD
    obtain ⟨C, hC⟩ := mem_iUnion.mp hD
    obtain ⟨hne, hDC, hd⟩ := (hQ C).2.1 D hC
    exact ⟨hne, hDC.trans (hP.2.1 C C.property).2.1, hd⟩
  · intro x hx
    obtain ⟨C, ⟨hCP, hxC⟩, hu⟩ := hP.2.2 x hx
    obtain ⟨D, ⟨hDQ, hxD⟩, hv⟩ := (hQ ⟨C, hCP⟩).2.2 x hxC
    refine ⟨D, ⟨mem_iUnion.mpr ⟨⟨C, hCP⟩, hDQ⟩, hxD⟩, ?_⟩
    intro D' hD'
    obtain ⟨C', hC'⟩ := mem_iUnion.mp hD'.1
    have he : C' = (⟨C, hCP⟩ : P) := Subtype.ext
      (hu C' ⟨C'.property, (hQ C').2.1 D' hC' |>.2.1 hD'.2⟩)
    subst C'
    exact hv D' ⟨hC', hD'.2⟩

private abbrev chartParameter {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) (b : Fin k → F) : Fin m → F :=
  (e ⟨b, mem_univ _⟩).val

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem chart_parameter_injective {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) : Function.Injective (chartParameter e) :=
  fun _ _ h => congrArg Subtype.val (e.injective (Subtype.ext h))

private theorem chart_image_definable {C : Set (Fin m → F)}
    {e : (univ : Set (Fin k → F)) ≃ₜ C}
    (hei : DefinableMap E (fun y => (e.symm y).val)) {Q : Set (Fin k → F)}
    (hQ : Definable E Q) : Definable E (chartParameter e '' Q) := by
  apply dCongr ((definable_projection E (dAnd hei (dPull hQ Sum.inr))).1)
  intro x
  symm
  change (∃ y, (∃ c : C, x = c.val ∧ y = (e.symm c).val) ∧ y ∈ Q) ↔ _
  constructor
  · rintro ⟨_, ⟨c, rfl, rfl⟩, hc⟩
    exact ⟨(e.symm c).val, hc, congrArg Subtype.val (e.apply_symm_apply c)⟩
  · rintro ⟨b, hb, rfl⟩
    let x : (univ : Set (Fin k → F)) := ⟨b, mem_univ _⟩
    exact ⟨(e.symm (e x)).val, ⟨e x, rfl, rfl⟩, by simpa using hb⟩

private theorem chart_push_partition {C : Set (Fin m → F)}
    {e : (univ : Set (Fin k → F)) ≃ₜ C}
    (hei : DefinableMap E (fun y => (e.symm y).val)) {P : Set (Set (Fin k → F))}
    (hP : IsDefinablePartition E univ P) :
    IsDefinablePartition E C ((fun Q => chartParameter e '' Q) '' P) := by
  refine ⟨hP.1.image _, ?_, ?_⟩
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨hne, _, hd⟩ := hP.2.1 Q hQ
    exact ⟨hne.image _, by rintro _ ⟨b, _, rfl⟩; exact (e ⟨b, mem_univ _⟩).property,
      chart_image_definable hei hd⟩
  · intro x hx
    let b := (e.symm ⟨x, hx⟩).val
    have he : chartParameter e b = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    obtain ⟨Q, hQ, hu⟩ := hP.2.2 b (mem_univ _)
    refine ⟨_, ⟨mem_image_of_mem _ hQ.1, ⟨b, hQ.2, he⟩⟩, ?_⟩
    rintro _ ⟨⟨R, hR, rfl⟩, b', hb', he'⟩
    have hb : b' = b := chart_parameter_injective e (he'.trans he.symm)
    rw [hu R ⟨hR, hb ▸ hb'⟩]

private abbrev chartFamily {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) (z : Fin k ⊕ Fin n → F) :
    Fin m ⊕ Fin n → F :=
  Sum.elim (chartParameter e (z ∘ Sum.inl)) (z ∘ Sum.inr)

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem chart_family_embedding {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) : IsEmbedding (chartFamily (n := n) e) := by
  let h : (Fin k → F) ≃ₜ (univ : Set (Fin k → F)) := (Homeomorph.Set.univ _).symm
  have he : IsEmbedding (chartParameter e) :=
    IsEmbedding.subtypeVal.comp (e.isEmbedding.comp h.isEmbedding)
  exact Homeomorph.sumArrowHomeomorphProdArrow.symm.isEmbedding.comp
    ((he.prodMap IsEmbedding.id).comp Homeomorph.sumArrowHomeomorphProdArrow.isEmbedding)

private theorem chart_pull_definable {C : Set (Fin m → F)}
    {e : (univ : Set (Fin k → F)) ≃ₜ C}
    (he : DefinableMap E (fun y => (e y).val))
    {A : Set (Fin m ⊕ Fin n → F)} (hA : Definable E A) :
    Definable E (chartFamily e ⁻¹' A) := by
  let select : Fin k ⊕ Fin m → (Fin k ⊕ Fin n) ⊕ Fin m :=
    Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr
  let input : Fin m ⊕ Fin n → (Fin k ⊕ Fin n) ⊕ Fin m :=
    Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)
  apply dCongr (dEx (dAnd (dPull he select) (dPull hA input)))
  intro z
  symm
  have hinput (b : Fin m → F) : Sum.elim z b ∘ input = Sum.elim b (z ∘ Sum.inr) := by
    funext j
    cases j <;> rfl
  simp only [hinput]
  change (∃ b : Fin m → F, (∃ x : (univ : Set (Fin k → F)),
    z ∘ Sum.inl = x.val ∧ b = (e x).val) ∧ Sum.elim b (z ∘ Sum.inr) ∈ A) ↔ _
  constructor
  · rintro ⟨b, ⟨x, hx, rfl⟩, hb⟩
    have heq : (⟨z ∘ Sum.inl, mem_univ _⟩ : (univ : Set (Fin k → F))) = x :=
      Subtype.ext hx
    change Sum.elim ((e ⟨z ∘ Sum.inl, mem_univ _⟩).val) (z ∘ Sum.inr) ∈ A
    rwa [heq]
  · intro hz
    exact ⟨_, ⟨⟨_, mem_univ _⟩, rfl, rfl⟩, hz⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem chart_restricted_image {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) (Q : Set (Fin k → F))
    (A : Set (Fin m ⊕ Fin n → F)) :
    chartFamily e '' restrictFamily (chartFamily e ⁻¹' A) Q =
      restrictFamily A (chartParameter e '' Q) := by
  ext z
  constructor
  · rintro ⟨w, ⟨hA, hQ⟩, rfl⟩
    exact ⟨hA, ⟨w ∘ Sum.inl, hQ, by simp [chartFamily]⟩⟩
  · rintro ⟨hA, b, hb, he⟩
    have hz : chartFamily e (Sum.elim b (z ∘ Sum.inr)) = z := by
      funext j
      cases j with
      | inl i => exact congrFun he i
      | inr i => rfl
    exact ⟨_, ⟨by simpa only [mem_preimage, hz], by simpa using hb⟩, hz⟩

omit [Field F] [IsStrictOrderedRing F] [IsRealClosed F] in
private theorem chart_closure_agreement {C : Set (Fin m → F)}
    (e : (univ : Set (Fin k → F)) ≃ₜ C) {Q : Set (Fin k → F)}
    {A : Set (Fin m ⊕ Fin n → F)} {b : Fin k → F}
    (h : closure (fiber (chartFamily e ⁻¹' A) b) =
      fiber (closure (restrictFamily (chartFamily e ⁻¹' A) Q)) b) :
    closure (fiber A (chartParameter e b)) =
      fiber (closure (restrictFamily A (chartParameter e '' Q))) (chartParameter e b) := by
  have hf : fiber (chartFamily e ⁻¹' A) b = fiber A (chartParameter e b) := rfl
  rw [← hf, h]
  ext y
  change Sum.elim b y ∈ closure _ ↔ chartFamily e (Sum.elim b y) ∈ closure _
  rw [(chart_family_embedding e).closure_eq_preimage_closure_image, chart_restricted_image]
  rfl

private theorem cell_partition {B : Set (Fin m → F)} {marked : Set (Set (Fin m → F))}
    {d : CylindricalDecomposition F m} (hd : IsDefinableDecomposition E d)
    (hc : Compatible d marked) (hB : B ∈ marked) :
    IsDefinablePartition E B
      ((fun c : Cell F m => c.carrier) '' {c ∈ d.1 | c.carrier ⊆ B}) := by
  refine ⟨((decompositionFinite d).subset (fun _ hc => hc.1)).image _, ?_, ?_⟩
  · rintro _ ⟨c, ⟨hc, hsub⟩, rfl⟩
    exact ⟨decompositionCellNonempty d ⟨c, hc⟩, hsub, definable_cell_carrier hd ⟨c, hc⟩⟩
  · intro x hx
    obtain ⟨c, hxc, hu⟩ := decompositionPartition d x
    refine ⟨_, ⟨mem_image_of_mem _ ⟨c.property, compatible_cell_subset hc hB c hxc hx⟩,
      hxc⟩, ?_⟩
    rintro _ ⟨⟨c', ⟨hc', _⟩, rfl⟩, hx'⟩
    exact congrArg (fun c : d.1 => c.val.carrier) (hu ⟨c', hc'⟩ hx')

theorem fiber_closure_partition : fiberClosurePartitionStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro B A hB hA
    let R := restrictFamily A B
    let X := {b | closure (fiber R b) ≠ fiber (closure R) b}
    obtain ⟨hX, hdim⟩ := generic_fiber_closure E ho (definable_restrict_family hB hA)
    have hX' : Definable E X := hX
    have hXi : ¬ (interior X).Nonempty :=
      fun h => (ne_of_lt hdim) ((intrinsic_dimension_full_iff_interior E ho hX').mpr h)
    obtain ⟨d, hd, hc⟩ := cell_decomposition E ho m {B, X}
      ((finite_singleton X).insert B) (by
        intro C hC
        simp only [mem_insert_iff, mem_singleton_iff] at hC
        rcases hC with rfl | rfl
        · exact hB
        · exact hX')
    let P := (fun c : Cell F m => c.carrier) '' {c ∈ d.1 | c.carrier ⊆ B}
    have hp : IsDefinablePartition E B P := cell_partition hd hc (by simp)
    have localPart (C : P) : ∃ Q, IsDefinablePartition E C.val Q ∧
        ∀ U ∈ Q, ∀ x ∈ U, closure (fiber A x) = fiber (closure (restrictFamily A U)) x := by
      obtain ⟨c, ⟨hcd, hcB⟩, hcarrier⟩ := C.property
      let cell : d.1 := ⟨c, hcd⟩
      change cell.val.carrier = C.val at hcarrier
      obtain ⟨hle, hopen, _⟩ := cell_interior d cell
      rcases lt_or_eq_of_le hle with hlt | heq
      · -- Pull the family back along the cell chart and apply induction in its dimension.
        obtain ⟨e, he, hei⟩ := cell_power E d hd cell
        have hUniv : Definable E (univ : Set (Fin c.dimension → F)) := by
          let := E.interpretation
          exact Set.definable_univ
        obtain ⟨Q, hQ, hgood⟩ := ih c.dimension hlt hUniv (chart_pull_definable (e := e.symm) hei hA)
        refine ⟨(fun V => chartParameter e.symm '' V) '' Q, ?_, ?_⟩
        · rw [← hcarrier]
          exact chart_push_partition (e := e.symm) he hQ
        rintro U ⟨V, hV, rfl⟩ x ⟨b, hb, rfl⟩
        exact chart_closure_agreement e.symm (hgood V hV b hb)
      · -- An open cell cannot be contained in the exceptional set.
        have hOpen : IsOpen c.carrier := hopen heq
        refine ⟨{C.val}, singleton_partition (hp.2.1 C C.property).1
          (hp.2.1 C C.property).2.2, ?_⟩
        rintro U (rfl : U = C.val) x hx
        rw [← hcarrier] at hx ⊢
        have hnX : x ∉ X := by
          intro hxX
          have hsub := compatible_cell_subset hc (show X ∈ ({B, X} : Set _) by simp)
            cell hx hxX
          have hne := decompositionCellNonempty d cell
          exact hXi ((by simpa [hOpen.interior_eq] using hne :
            (interior c.carrier).Nonempty).mono (interior_mono hsub))
        have he : closure (fiber R x) = fiber (closure R) x := not_not.mp hnX
        rw [fiber_restrict_family (hcB hx)] at he
        exact he.trans (closure_on_open_piece hOpen hcB hx).symm
    choose Q hQ hg using localPart
    refine ⟨⋃ C : P, Q C, partition_refinement hp hQ, ?_⟩
    intro U hU
    obtain ⟨C, hC⟩ := mem_iUnion.mp hU
    exact hg C U hC

private abbrev graphFiber {D : Set (Fin m ⊕ Fin n → F)} (f : D → Fin k → F)
    (b : Fin m → F) : Set (Fin n ⊕ Fin k → F) :=
  {z | Sum.elim (Sum.elim b (z ∘ Sum.inl)) (z ∘ Sum.inr) ∈ graph f}

private abbrev restrictGraph {D : Set (Fin m ⊕ Fin n → F)} (f : D → Fin k → F)
    (C : Set (Fin m → F)) : Set ((Fin m ⊕ Fin n) ⊕ Fin k → F) :=
  {z ∈ graph f | z ∘ Sum.inl ∘ Sum.inl ∈ C}

private abbrev graphIndex (m n k : ℕ) :
    (Fin m ⊕ Fin n) ⊕ Fin k ≃ Fin m ⊕ Fin (n + k) :=
  (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)

private theorem graph_closure_partition (ho : IsOMinimal E) {B : Set (Fin m → F)}
    {D : Set (Fin m ⊕ Fin n → F)} {f : D → Fin k → F}
    (hB : Definable E B) (hf : DefinableMap E f) :
    ∃ P, IsDefinablePartition E B P ∧ ∀ C ∈ P, ∀ x : D, x.val ∘ Sum.inl ∈ C →
      ∀ y, Sum.elim x.val y ∈ closure (restrictGraph f C) →
        Sum.elim (x.val ∘ Sum.inr) y ∈ closure (graphFiber f (x.val ∘ Sum.inl)) := by
  let H := (Homeomorph.piCongrLeft (Y := fun _ => F) (graphIndex m n k)).symm
  let J := (Homeomorph.piCongrLeft (Y := fun _ => F)
    (finSumFinEquiv : Fin n ⊕ Fin k ≃ Fin (n + k))).symm
  obtain ⟨P, hP, hgood⟩ := fiber_closure_partition E ho hB
    (show Definable E (H ⁻¹' graph f) from dPull hf (graphIndex m n k))
  refine ⟨P, hP, ?_⟩
  intro C hC x hx y hy
  let b := x.val ∘ Sum.inl
  let w := Sum.elim (x.val ∘ Sum.inr) y
  have hH (b : Fin m → F) (v : Fin (n + k) → F) :
      H (Sum.elim b v) = Sum.elim (Sum.elim b (J v ∘ Sum.inl)) (J v ∘ Sum.inr) := by
    funext i
    rcases i with (i | i) | i <;> rfl
  have he : H (Sum.elim b (J.symm w)) = Sum.elim x.val y := by
    rw [hH, J.apply_symm_apply]
    simp [b, w]
  have hr : H ⁻¹' restrictGraph f C = restrictFamily (H ⁻¹' graph f) C := rfl
  have hcl : Sum.elim b (J.symm w) ∈ closure (restrictFamily (H ⁻¹' graph f) C) := by
    rw [← hr, ← H.preimage_closure, mem_preimage, he]
    exact hy
  change J.symm w ∈ fiber (closure (restrictFamily (H ⁻¹' graph f) C)) b at hcl
  rw [← hgood C hC b hx] at hcl
  have hfiber : fiber (H ⁻¹' graph f) b = J ⁻¹' graphFiber f b := by
    ext v
    change H (Sum.elim b v) ∈ graph f ↔ _
    rw [hH]
    rfl
  rw [hfiber, ← J.preimage_closure, mem_preimage, J.apply_symm_apply] at hcl
  exact hcl

private theorem graph_fiber_limit_eq {D : Set (Fin m ⊕ Fin n → F)}
    {f : D → Fin k → F} (b : Fin m → F)
    (hf : ContinuousOn f {x : D | x.val ∘ Sum.inl = b})
    {x : D} (hx : x.val ∘ Sum.inl = b) {y : Fin k → F}
    (hy : Sum.elim (x.val ∘ Sum.inr) y ∈ closure (graphFiber f b)) :
    y = f x := by
  let S := fiber D b
  let lift : S → D := fun u => ⟨Sum.elim b u.val, u.property⟩
  have hlift : Continuous lift :=
    (continuous_pi fun j => match j with
      | .inl _ => continuous_const
      | .inr i => (continuous_apply i).comp continuous_subtype_val).subtype_mk _
  have hg : Continuous (f ∘ lift) := hf.comp_continuous hlift (fun _ => rfl)
  let emb : S × (Fin k → F) → Fin n ⊕ Fin k → F :=
    fun p => Sum.elim p.1.val p.2
  have hemb : IsEmbedding emb :=
    Homeomorph.sumArrowHomeomorphProdArrow.symm.isEmbedding.comp
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id)
  let G : Set (S × (Fin k → F)) := {p | p.2 = f (lift p.1)}
  have hG : IsClosed G := isClosed_eq continuous_snd (hg.comp continuous_fst)
  have himage : emb '' G = graphFiber f b := by
    ext z
    constructor
    · rintro ⟨⟨p, q⟩, hpq, rfl⟩
      exact ⟨lift p, rfl, hpq⟩
    · intro hz
      change (∃ p : D, _ ∧ _) at hz
      rw [graph_elim_iff] at hz
      obtain ⟨hu, hv⟩ := hz
      refine ⟨(⟨z ∘ Sum.inl, hu⟩, z ∘ Sum.inr), hv, ?_⟩
      exact Sum.elim_comp_inl_inr z
  have hx' : Sum.elim b (x.val ∘ Sum.inr) = x.val := by
    rw [← hx, Sum.elim_comp_inl_inr]
  let u : S := ⟨x.val ∘ Sum.inr, by change Sum.elim b _ ∈ D; rw [hx']; exact x.property⟩
  have hgmem : (u, y) ∈ closure G := by
    rw [hemb.closure_eq_preimage_closure_image, himage]
    exact hy
  rw [hG.closure_eq] at hgmem
  exact (show y = f (lift u) from hgmem).trans (congrArg f (Subtype.ext hx'))

private theorem closed_projection_for_family (ho : IsOMinimal E)
    {R : Set ((Fin m ⊕ Fin n) ⊕ Fin k → F)}
    (hd : Definable E R) (hc : IsClosed R)
    (hb : ∃ M : F, ∀ z ∈ R, ∀ i, |z (Sum.inr i)| ≤ M) :
    IsClosed {a : Fin m ⊕ Fin n → F | ∃ y : Fin k → F, Sum.elim a y ∈ R} := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let H := (Homeomorph.piCongrLeft (Y := fun _ => F)
    (Equiv.sumCongr e (Equiv.refl (Fin k)))).symm
  let J := Homeomorph.piCongrLeft (Y := fun _ => F) e
  have hH (a : Fin m ⊕ Fin n → F) (y : Fin k → F) :
      H (Sum.elim (J a) y) = Sum.elim a y := by
    funext j
    cases j with
    | inl i => exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ => F) e a i
    | inr i => rfl
  have hproj := closed_projection E ho (r := H ⁻¹' R)
    (dPull hd (Equiv.sumCongr e (Equiv.refl (Fin k)))) (hc.preimage H.continuous)
    (by
      obtain ⟨M, hM⟩ := hb
      exact ⟨M, fun z hz i => hM (H z) hz i⟩)
  convert hproj.preimage J.continuous using 1
  ext a
  change (∃ y, Sum.elim a y ∈ R) ↔ ∃ y, H (Sum.elim (J a) y) ∈ R
  simp only [hH]

private theorem continuous_on_of_bounded_graph (ho : IsOMinimal E)
    {D : Set (Fin m ⊕ Fin n → F)} {f : D → Fin k → F}
    {C : Set (Fin m → F)} (hC : Definable E C) (hf : DefinableMap E f)
    (hbound : ∀ x i, |f x i| ≤ (1 : F))
    (hclosed : ∀ x : D, x.val ∘ Sum.inl ∈ C →
      ∀ y, Sum.elim x.val y ∈ closure (restrictGraph f C) → y = f x) :
    ContinuousOn f {x : D | x.val ∘ Sum.inl ∈ C} := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  intro x
  apply tendsto_def.mpr
  intro U hU
  obtain ⟨p, hp, hpU⟩ := (nhds_openBox (f x.val)).mem_iff.mp hU
  let V := openBox (p ∘ Sum.inl) (p ∘ Sum.inr)
  have hV : IsOpen V := by
    rw [show V = ⋂ i : Fin k,
      ({y : Fin k → F | p (.inl i) < y i} ∩ {y | y i < p (.inr i)}) from
      Set.ext fun y => by simp [V, Specs.JointGeometry.GEO13_OMin.openBox]]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (continuous_apply i)).inter
        (isOpen_lt (continuous_apply i) continuous_const)
  -- The closed projection excludes domain points approachable by graph values outside the box.
  let R := {z ∈ restrictGraph f C | z ∘ Sum.inr ∉ V}
  have hd : Definable E R :=
    dAnd (dAnd hf (dPull hC (Sum.inl ∘ Sum.inl)))
      (dNot (dFiniteAll fun i : Fin k =>
        dAnd (scalar_lt (scalar_const (p (.inl i))) (scalar_coord (Sum.inr i)))
          (scalar_lt (scalar_coord (Sum.inr i)) (scalar_const (p (.inr i))))))
  let S := {a : Fin m ⊕ Fin n → F | ∃ y : Fin k → F, Sum.elim a y ∈ closure R}
  have hS : IsClosed S := closed_projection_for_family ho (definable_closure hd) isClosed_closure
    ⟨1, fun z hz i => by
      have hc : IsClosed {z : (Fin m ⊕ Fin n) ⊕ Fin k → F | |z (.inr i)| ≤ 1} :=
        isClosed_le (continuous_apply _).abs continuous_const
      apply closure_minimal _ hc hz
      rintro w ⟨⟨⟨a, _, ha⟩, _⟩, _⟩
      exact (congrArg (fun y : Fin k → F => |y i|) ha).trans_le (hbound a i)⟩
  have hxnot : x.val.val ∉ S := by
    rintro ⟨y, hy⟩
    have he := hclosed x.val x.property y (closure_mono (fun _ hz => hz.1) hy)
    have hbadclosed : IsClosed {z : (Fin m ⊕ Fin n) ⊕ Fin k → F | z ∘ Sum.inr ∉ V} :=
      hV.isClosed_compl.preimage (show Continuous (fun z : (Fin m ⊕ Fin n) ⊕ Fin k → F =>
        z ∘ Sum.inr) from continuous_pi fun i => continuous_apply (Sum.inr i))
    have hbad := closure_minimal (fun _ (hz : _ ∈ R) => hz.2) hbadclosed hy
    exact hbad (he.symm ▸ hp)
  have hval : Continuous (fun a : {x : D | x.val ∘ Sum.inl ∈ C} => a.val.val) :=
    continuous_subtype_val.comp continuous_subtype_val
  apply mem_of_superset ((hS.isOpen_compl.preimage hval).mem_nhds hxnot)
  intro a ha
  apply hpU
  by_contra hn
  exact ha ⟨f a.val, subset_closure
    ⟨⟨⟨a.val, rfl, rfl⟩, a.property⟩, hn⟩⟩

theorem family_continuity : familyContinuityStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n k B D f hB hf hfiber
  let p := squashPower (F := F) k
  let S := (univ : Set (Fin k → F))
  let lift : (Fin k → F) → S := fun y => ⟨y, mem_univ _⟩
  let q : D → Fin k → F := fun x => (p (lift (f x))).val
  have hS : Definable E S := by
    let := E.interpretation
    exact Set.definable_univ
  have hp : DefinableMap E (fun y => (p y).val) :=
    definable_restrict_map hS (fun i => scalar_squash (scalar_coord i))
  have hq : DefinableMap E q :=
    definable_composition E hf hp (fun _ => mem_univ _)
  have hcont : Continuous (fun y : Fin k → F => (p (lift y)).val) :=
    continuous_subtype_val.comp (p.continuous.comp (continuous_id.subtype_mk _))
  have hqfiber (b : Fin m → F) (hb : b ∈ B) :
      ContinuousOn q {x : D | x.val ∘ Sum.inl = b} :=
    hcont.comp_continuousOn (hfiber b hb)
  have hbound (x : D) (i : Fin k) : |q x i| ≤ (1 : F) := by
    have h := (p (lift (f x))).property i
    exact (abs_of_pos h.1).trans_le h.2.le
  obtain ⟨P, hP, hgood⟩ := graph_closure_partition ho hB hq
  refine ⟨P, hP, ?_⟩
  intro C hC
  have hCdata := hP.2.1 C hC
  have hqc := continuous_on_of_bounded_graph ho hCdata.2.2 hq hbound
    (fun x hx y hy => graph_fiber_limit_eq (x.val ∘ Sum.inl)
      (hqfiber _ (hCdata.2.1 hx)) rfl (hgood C hC x hx y hy))
  rw [continuousOn_iff_continuous_domRestrict] at hqc ⊢
  have h : Continuous (fun x : {x : D | x.val ∘ Sum.inl ∈ C} => p (lift (f x.val))) :=
    hqc.subtype_mk _
  have hresult := continuous_subtype_val.comp (p.symm.continuous.comp h)
  change Continuous (fun x : {x : D | x.val ∘ Sum.inl ∈ C} =>
    (p.symm (p (lift (f x.val)))).val) at hresult
  change Continuous (fun x : {x : D | x.val ∘ Sum.inl ∈ C} => f x.val)
  simpa only [Homeomorph.symm_apply_apply, lift] using hresult

private theorem partition_intersection {B : Set (Fin m → F)} {P Q : Set (Set (Fin m → F))}
    (hP : IsDefinablePartition E B P) (hQ : IsDefinablePartition E B Q) :
    IsDefinablePartition E B
      ({C | ∃ U ∈ P, ∃ V ∈ Q, C = U ∩ V} ∩ {C | C.Nonempty}) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ((hP.1.prod hQ.1).image (fun uv => uv.1 ∩ uv.2)).subset
    rintro C ⟨⟨U, hU, V, hV, rfl⟩, _⟩
    exact ⟨(U,V), ⟨hU,hV⟩, rfl⟩
  · rintro C ⟨⟨U, hU, V, hV, rfl⟩, hne⟩
    exact ⟨hne, inter_subset_left.trans (hP.2.1 U hU).2.1,
      dAnd (hP.2.1 U hU).2.2 (hQ.2.1 V hV).2.2⟩
  · intro x hx
    obtain ⟨U, hU, hu⟩ := hP.2.2 x hx
    obtain ⟨V, hV, hv⟩ := hQ.2.2 x hx
    refine ⟨U ∩ V, ⟨⟨⟨U, hU.1, V, hV.1, rfl⟩, ⟨x, hU.2, hV.2⟩⟩,
      hU.2, hV.2⟩, ?_⟩
    rintro C ⟨⟨⟨U', hU', V', hV', rfl⟩, _⟩, hxU', hxV'⟩
    rw [hu U' ⟨hU', hxU'⟩, hv V' ⟨hV', hxV'⟩]

theorem simultaneous_family_continuity : simultaneousFamilyContinuityStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m n k B D T f g hB hf hg hfc hgc
  obtain ⟨P, hP, hfp⟩ := family_continuity E ho hB hf hfc
  obtain ⟨Q, hQ, hgq⟩ := family_continuity E ho hB hg hgc
  refine ⟨_, partition_intersection hP hQ, ?_⟩
  rintro C ⟨⟨U, hU, V, hV, rfl⟩, _⟩
  exact ⟨(hfp U hU).mono (fun _ hx => hx.1), (hgq V hV).mono (fun _ hx => hx.2)⟩

end JointGeometry.GEO13
