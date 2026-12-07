import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HorizontalCycleSpecialization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped AlgebraicGeometry

universe u

namespace SchemeFoundations.HorizontalCycleSpecialization

open ChowCycleSpecs
open _root_.Specs.SchemeFoundations.ProperIntersectionSpecialization
open _root_.Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open _root_.Specs.SchemeFoundations.HorizontalCycleSpecialization
  (cyclePointEmbeddingType totalSpaceMap reducedClosureIsoType liftHorizontalCycleType
    horizontalFibresChowType)
open _root_.Specs.SchemeFoundations.SpecializationCycleTransport (closedCyclePoint)
open SchemeFoundations.Specs.RationalEquivalenceByFibres
open SchemeFoundations.Specs.ProperPushforwardOnChow (noetherianOfFiniteType chowAddCommGroup)

open private pointDim_closedImmersion residueFieldMap_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private genericPointsIn_range_iff closedCycle_apply_at closedCycle_apply_of_not_mem
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport
open private residueDegree_preimmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperPushforwardOnChow
open private fibreCycle_apply proper_projection singleton_closed_of_section
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

noncomputable section

set_option linter.style.haveILetI false

/-- The closed immersion carries each cycle generator to its image of the same dimension. -/
abbrev cyclePointEmbedding : cyclePointEmbeddingType.{u} := @closedCyclePoint

/-- A closed immersion identifies the reduced closures over the ambient scheme. -/
theorem reducedClosure_iso : reducedClosureIsoType.{u} := by
  intro X Y i _ z
  have hk : (reducedClosureι z ≫ i).ker = (reducedClosureι (i z)).ker := by
    rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
      Scheme.IdealSheafData.ker_subschemeι]
    unfold reducedClosureIdeal
    rw [Scheme.IdealSheafData.map_vanishingIdeal]
    congr 1
    apply SetLike.coe_injective
    change closure (i '' closure ({z} : Set X)) = closure ({i z} : Set Y)
    rw [← i.isClosedEmbedding.closure_image_eq, closure_closure, Set.image_singleton]
  let m := IsClosedImmersion.lift (reducedClosureι (i z)) (reducedClosureι z ≫ i) hk.symm.le
  have : IsIso m := IsClosedImmersion.isIso_lift _ _ hk.symm
  exact ⟨asIso m, IsClosedImmersion.lift_fac _ _ _⟩

private lemma properPush_closed {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (r : ℤ) (c : Cycles X r) :
    properPush i r c = c.embDomain (cyclePointEmbedding i r) := by
  classical
  rw [Finsupp.embDomain_eq_mapDomain]
  change (properPush i r) c = (Finsupp.mapDomain.addMonoidHom (cyclePointEmbedding i r)) c
  congr 1
  apply Finsupp.addHom_ext
  intro z m
  have hd : HasDimension (pointDim (i z.1)) r := (cyclePointEmbedding i r z).2
  simp [properPush, pushGenerator, hd, residueDegree_preimmersion, Finsupp.smul_single,
    cyclePointEmbedding, closedCyclePoint]
  rfl

private lemma properPush_closedCycle {Z X Y : Scheme.{u}} [IsNoetherian X] [IsNoetherian Y]
    (r : ℤ) (j : Z ⟶ X) [IsClosedImmersion j] (i : X ⟶ Y) [IsClosedImmersion i] :
    properPush i r (closedCycle r j) = closedCycle r (j ≫ i) := by
  classical
  rw [properPush_closed]
  ext y
  by_cases hy : y.1 ∈ Set.range i
  · obtain ⟨x, hx⟩ := hy
    have hd : HasDimension (pointDim (i x)) r := hx.symm ▸ y.2
    have hdim : pointDim (i x) = pointDim x := pointDim_closedImmersion i x
    let x' : CyclePoint X r := ⟨x, hdim ▸ hd⟩
    have hxy : cyclePointEmbedding i r x' = y := Subtype.ext hx
    rw [← hxy, Finsupp.embDomain_apply_self]
    by_cases hxj : x ∈ Set.range j
    · obtain ⟨z, hz⟩ := hxj
      have hc : (j ≫ i) z = (cyclePointEmbedding i r x').1 := congrArg i hz
      exact (closedCycle_apply_at r j x' z hz).trans
        (closedCycle_apply_at r (j ≫ i) (cyclePointEmbedding i r x') z hc).symm
    · rw [closedCycle_apply_of_not_mem r j x' hxj, closedCycle_apply_of_not_mem]
      rintro ⟨z, hz⟩
      exact hxj ⟨z, i.isClosedEmbedding.injective hz⟩
  · rw [Finsupp.embDomain_of_notMem_range, closedCycle_apply_of_not_mem]
    · rintro ⟨z, hz⟩
      exact hy ⟨j z, hz⟩
    · rintro ⟨x, hx⟩
      exact hy ⟨x.1, congrArg Subtype.val hx⟩

variable {k : Type u} [Field k]

private lemma totalSpaceMap_isPullback {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) :
    IsPullback (totalSpaceMap p i) (pullback.fst _ _) (pullback.fst _ _) i := by
  apply IsPullback.of_right _ _ (IsPullback.of_hasPullback p (parameterProjection k)).flip
  · simpa [totalSpaceMap] using (IsPullback.of_hasPullback (i ≫ p) (parameterProjection k)).flip
  · simp [totalSpaceMap]

private lemma totalSpaceMap_projection {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) :
    totalSpaceMap p i ≫ projection p = projection (i ≫ p) := by
  simp [totalSpaceMap, projection]

private lemma totalSpaceMap_fst {P X : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) :
    totalSpaceMap p i ≫ pullback.fst p (parameterProjection k) =
      pullback.fst (i ≫ p) (parameterProjection k) ≫ i := by
  simp [totalSpaceMap]

private lemma fiberCycle_component_push {P X : Scheme.{u}} [IsNoetherian P] [IsNoetherian X]
    (p : P ⟶ Spec (.of k)) (i : X ⟶ P) [IsClosedImmersion i]
    (d : ℤ) (a : ParameterPoint k) (z : totalSpace (i ≫ p)) :
    properPush i d (closedCycle d (familyFiberι (i ≫ p) (reducedClosureι z) a)) =
      closedCycle d (familyFiberι p (reducedClosureι (totalSpaceMap p i z)) a) := by
  let j := totalSpaceMap p i
  let f := reducedClosureι z
  let g := reducedClosureι (j z)
  obtain ⟨e, he⟩ : ∃ e : reducedClosure z ≅ reducedClosure (j z), e.hom ≫ g = f ≫ j :=
    reducedClosure_iso j z
  have hparam : e.hom ≫ (g ≫ projection p) = f ≫ projection (i ≫ p) := by
    rw [← Category.assoc, he, Category.assoc, totalSpaceMap_projection]
  let u := pullback.map (f ≫ projection (i ≫ p)) a.val (g ≫ projection p) a.val
    e.hom (𝟙 _) (𝟙 _) (by simpa using hparam.symm) (by simp)
  haveI : IsIso u := pullback.map_isIso _ _ _ _ e.hom (𝟙 _) (𝟙 _) _ _
  rw [properPush_closedCycle]
  refine SpecializationCycleTransport.closedCycle_iso d _ _ (asIso u) ?_
  change u ≫ (_ ≫ g ≫ pullback.fst p (parameterProjection k)) =
    (pullback.fst _ _ ≫ f ≫ pullback.fst (i ≫ p) (parameterProjection k)) ≫ i
  rw [← Category.assoc u, show u ≫ pullback.fst _ _ =
      pullback.fst (f ≫ projection (i ≫ p)) a.val ≫ e.hom by simp [u]]
  simp only [Category.assoc]
  rw [← Category.assoc e.hom, he, Category.assoc, totalSpaceMap_fst]

set_option maxHeartbeats 600000 in
/-- Lift the whole horizontal cycle along the closed constant-family inclusion. -/
theorem liftHorizontalCycle : liftHorizontalCycleType.{u} := by
  classical
  intro k _ P X p _ _ i _ r η hη hsupport
  letI : IsNoetherian P := noetherianOfFiniteType p
  letI : IsNoetherian X := noetherianOfFiniteType (i ≫ p)
  let j := totalSpaceMap p i
  let e := cyclePointEmbedding j r
  have hj := totalSpaceMap_isPullback p i
  have hrange : Set.range (constantFamilyι p i) = Set.range j := by
    change Set.range (constantFamilyι p i) = Set.range (totalSpaceMap p i)
    rw [← hj.isoPullback_hom_fst]
    exact (hj.isoPullback.hom.homeomorph.surjective.range_comp (constantFamilyι p i)).symm
  have hs : (↑η.support : Set (CyclePoint (totalSpace p) r)) ⊆ Set.range e := by
    intro y hy
    have hy' : y.1 ∈ cycleSupport η := Set.mem_iUnion₂.mpr
      ⟨y, hy, subset_closure (Set.mem_singleton _)⟩
    obtain ⟨z, hz⟩ := hrange ▸ hsupport hy'
    have hd : HasDimension (pointDim z) r := by
      have hdim : pointDim (j z) = pointDim z := pointDim_closedImmersion j z
      rw [← hdim, hz]
      exact y.2
    exact ⟨⟨z, hd⟩, Subtype.ext hz⟩
  let γ := η.comapDomain e e.injective.injOn
  have hγ : γ.embDomain e = η := Finsupp.embDomain_comapDomain hs
  have hmem (z : CyclePoint (totalSpace (i ≫ p)) r) (hz : z ∈ γ.support) : e z ∈ η.support := by
    rw [← hγ, Finsupp.support_embDomain]
    exact Finset.mem_map.mpr ⟨z, hz, rfl⟩
  refine ⟨γ, ?_, hγ, ?_, ?_⟩
  · intro z hz
    have hd := hη (e z) (hmem z hz)
    change IsDominant (reducedClosureι (j z.1) ≫ projection p) at hd
    obtain ⟨E, hE⟩ := reducedClosure_iso j z.1
    have hcomp : E.hom ≫ reducedClosureι (j z.1) ≫ projection p =
        reducedClosureι z.1 ≫ projection (i ≫ p) := by
      rw [← Category.assoc, hE, Category.assoc, totalSpaceMap_projection]
    rw [← hcomp]
    infer_instance
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hwz⟩ := Set.mem_iUnion₂.mp hw
    refine Set.mem_iUnion₂.mpr ⟨e z, hmem z hz, ?_⟩
    have hcl := image_closure_subset_closure_image (s := {z.1}) j.continuous
      (show j w ∈ j '' closure {z.1} from ⟨w, hwz, rfl⟩)
    change j w ∈ closure ({j z.1} : Set (totalSpace p))
    simpa only [Set.image_singleton] using hcl
  · intro a
    rw [← hγ, Finsupp.embDomain_eq_mapDomain]
    unfold fiberCycle
    have hsum := Finsupp.sum_mapDomain_index_addMonoidHom (f := e) (s := γ)
      (fun y ↦ zmultiplesHom _ (closedCycle (r - 1) (familyFiberι p (reducedClosureι y.1) a)))
    simp only [zmultiplesHom_apply] at hsum
    rw [hsum]
    simp only [Finsupp.sum, map_sum, map_zsmul]
    exact Finset.sum_congr rfl fun z _ ↦
      congrArg (γ z • ·) (fiberCycle_component_push p i (r - 1) a z.1)

private def asEndpoint (a : ParameterPoint k) : Endpoint k := ⟨a.val, a.property⟩

private lemma parameterFactor (a : ParameterPoint k) :
    ∃ e : Spec (.of k) ≅ Spec ((parameterLine k).residueField (asEndpoint a).point),
      e.hom ≫ (parameterLine k).fromSpecResidueField (asEndpoint a).point = a.val := by
  let z : Spec (.of k) := IsLocalRing.closedPoint k
  let F := (Spec (.of k)).fromSpecResidueField z
  haveI : IsClosedImmersion a.val :=
    isClosedImmersion_of_comp_eq_id (parameterProjection k) a.val a.property
  have hz : ({z} : Set (Spec (.of k))) = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ Set.mem_singleton_iff.mpr (Subsingleton.elim x z)
  haveI : IsClosedImmersion F :=
    isClosed_singleton_iff_isClosedImmersion.mp (hz.symm ▸ isClosed_univ)
  haveI : Surjective F := ⟨Set.range_eq_univ.mp (by
    change Set.range ((Spec (.of k)).fromSpecResidueField z) = Set.univ
    rw [Scheme.range_fromSpecResidueField, hz])⟩
  haveI : IsIso F := isIso_of_isClosedImmersion_of_surjective F
  let m := a.val.residueFieldMap z
  have hm : IsIso m :=
    (ConcreteCategory.isIso_iff_bijective m).mpr (residueFieldMap_bijective a.val z)
  let e := Scheme.Spec.mapIso (@asIso _ _ _ _ m hm).op
  refine ⟨(asIso F).symm ≪≫ e, ?_⟩
  change inv F ≫ Spec.map m ≫ (parameterLine k).fromSpecResidueField (a.val z) = a.val
  rw [a.val.SpecMap_residueFieldMap_fromSpecResidueField z, IsIso.inv_hom_id_assoc]

private lemma asEndpoint_point_ne {a b : ParameterPoint k} (h : a ≠ b) :
    (asEndpoint a).point ≠ (asEndpoint b).point := by
  intro hab
  apply h
  obtain ⟨e, he⟩ := parameterFactor a
  obtain ⟨f, hf⟩ := parameterFactor b
  let m := (parameterLine k).fromSpecResidueField (asEndpoint b).point
  let e' := e ≪≫ eqToIso (congrArg (fun x ↦ Spec ((parameterLine k).residueField x)) hab)
  have hcongr {u v : parameterLine k} (h : u = v) :
      eqToHom (congrArg (fun x ↦ Spec ((parameterLine k).residueField x)) h) ≫
        (parameterLine k).fromSpecResidueField v =
      (parameterLine k).fromSpecResidueField u := by
    subst v
    simp
  have he' : e'.hom ≫ m = a.val := by
    change (e.hom ≫ eqToHom (congrArg (fun x ↦ Spec ((parameterLine k).residueField x)) hab)) ≫ m = _
    rw [Category.assoc, hcongr hab, he]
  have ha : e'.hom ≫ (m ≫ parameterProjection k) = 𝟙 _ := by
    rw [← Category.assoc, he', a.property]
  have hb : f.hom ≫ (m ≫ parameterProjection k) = 𝟙 _ := by
    rw [← Category.assoc, show f.hom ≫ m = b.val from hf, b.property]
  have heq : e'.hom = f.hom := by
    have hm : m ≫ parameterProjection k = e'.inv := by
      rw [← cancel_epi e'.hom, ha, e'.hom_inv_id]
    rw [hm] at hb
    rw [← cancel_mono e'.inv, e'.hom_inv_id, hb]
  apply Subtype.ext
  rw [← he', heq, hf]

/-- The two presentations of a rational fibre agree over the base scheme. -/
private lemma rationalFiber_iso {X : Scheme.{u}} {p : X ⟶ Spec (.of k)} {r : ℤ}
    (A : HorizontalComponent p r) (a : ParameterPoint k) :
    ∃ e : familyFiber p A.ι a ≅ A.parameter.fiber (asEndpoint a).point,
      e.hom ≫ A.parameter.fiberι (asEndpoint a).point ≫ A.projection =
        familyFiberι p A.ι a := by
  obtain ⟨e, he⟩ := parameterFactor a
  let q := A.parameter
  let b := (parameterLine k).fromSpecResidueField (asEndpoint a).point
  let m := pullback.map q a.val q b (𝟙 _) e.hom (𝟙 _)
    (by simp) (by simpa [b] using he.symm)
  have hm : IsIso m := pullback.map_isIso q a.val q b (𝟙 _) e.hom (𝟙 _) _ _
  refine ⟨@asIso _ _ _ _ m hm, ?_⟩
  change m ≫ pullback.fst q b ≫ A.projection = _
  rw [← Category.assoc, show m ≫ pullback.fst q b = pullback.fst q a.val by simp [m]]
  rfl


/-- Both fibre cycles read the local length at the same generic point. -/
private lemma closedCycle_eq_fibreCycle {X T : Scheme.{u}} [IsNoetherian X]
    (q : X ⟶ T) (a : T) [IsClosedImmersion (q.fiberι a)] (r : ℤ) :
    closedCycle r (q.fiberι a) = fibreCycle q a r := by
  classical
  ext x
  rw [fibreCycle_apply]
  by_cases hx : x.1 ∈ Set.range (q.fiberι a)
  · obtain ⟨z, hz⟩ := hx
    have he : x.1 ∈ genericPointsIn (q ⁻¹' {a}) ↔ z ∈ genericPoints (q.fiber a) := by
      rw [← q.range_fiberι a, ← hz, genericPointsIn_range_iff]
    rw [closedCycle_apply_at r (q.fiberι a) x z hz]
    by_cases h : x.1 ∈ genericPointsIn (q ⁻¹' {a})
    · rw [ite_eq_left (he.mp h), dite_eq_left h]
      have hz' (w : q ⁻¹' {a}) (hw : w.1 = x.1) : (q.fiberHomeo a).symm w = z := by
        apply (q.fiberι a).isClosedEmbedding.injective
        rw [q.fiberι_fiberHomeo_symm, hw, hz]
      rw [hz' _ rfl]
    · rw [ite_eq_right (mt he.mpr h), dite_eq_right h]
  · rw [closedCycle_apply_of_not_mem r (q.fiberι a) x hx, dite_eq_right]
    rintro ⟨w, _, hw⟩
    exact hx ((q.range_fiberι a).symm ▸ (hw ▸ w.property))

private lemma rationalCut_eq_push {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    (r : ℤ) (A : HorizontalComponent p r) [IsClosedImmersion A.ι]
    (a : ParameterPoint k) [IsProper A.projection] :
    closedCycle r (familyFiberι p A.ι a) =
      properPush A.projection r (fibreCycle A.parameter (asEndpoint a).point r) := by
  let q := A.parameter
  let y := (asEndpoint a).point
  haveI : IsClosedImmersion ((parameterLine k).fromSpecResidueField y) :=
    isClosed_singleton_iff_isClosedImmersion.mp (singleton_closed_of_section (asEndpoint a))
  let f := q.fiberι y
  haveI : IsClosedImmersion f := by
    change IsClosedImmersion (pullback.fst q ((parameterLine k).fromSpecResidueField y))
    infer_instance
  haveI : IsNoetherian A.scheme := noetherianOfFiniteType (A.projection ≫ p)
  obtain ⟨e, he⟩ := rationalFiber_iso A a
  haveI : IsClosedImmersion (f ≫ A.projection) := by
    have he' : e.hom ≫ (f ≫ A.projection) = familyFiberι p A.ι a := he
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := @IsClosedImmersion) e.hom (f ≫ A.projection)).mp
        (he'.symm ▸ (inferInstance : IsClosedImmersion (familyFiberι p A.ι a)))
  haveI : IsNoetherian (q.fiber y) := noetherianOfFiniteType (f ≫ A.projection ≫ p)
  let c := closedCycle r (𝟙 (q.fiber y))
  have hclosed (M : Scheme.{u}) [IsNoetherian M] (g : q.fiber y ⟶ M)
      [IsClosedImmersion g] : properPush g r c = closedCycle r g := by
    simpa [c] using properPush_closedCycle r (𝟙 (q.fiber y)) g
  rw [SpecializationCycleTransport.closedCycle_iso r _ (f ≫ A.projection) e he,
    ← hclosed _ (f ≫ A.projection), ProperPushforwardOnChow.properPushComp p f A.projection r]
  change properPush A.projection r (properPush f r c) = _
  rw [hclosed _ f, closedCycle_eq_fibreCycle q y r]

/-- Two distinct rational cuts of any horizontal cycle agree in the Chow group. -/
theorem horizontalFibresChow : horizontalFibresChowType.{u} := by
  classical
  intro k _ X p _ _ r γ hγ a b hab
  letI : IsNoetherian X := noetherianOfFiniteType p
  let Q : Cycles X (r - 1) →+ Chow X (r - 1) :=
    QuotientAddGroup.mk' (RationalEquivalence X (r - 1))
  change Q (fiberCycle p γ a) = Q (fiberCycle p γ b)
  simp only [fiberCycle, Finsupp.sum, map_sum, map_zsmul]
  apply Finset.sum_congr rfl
  intro z hz
  let A : HorizontalComponent p (r - 1) :=
    ⟨reducedClosure z.1, reducedClosureι z.1, inferInstance, ChowCycleGroups.reducedClosureIntegral z.1,
      by rw [ChowCycleGroups.reducedClosureDimension, sub_add_cancel]; exact z.2, hγ z hz⟩
  letI : IsClosedImmersion A.ι := A.closed
  letI : IsProper A.projection := proper_projection A
  have hzero := RationalEquivalenceByFibres.horizontalDifferenceZero p (r - 1)
    (asEndpoint a) (asEndpoint b) (asEndpoint_point_ne hab) (Finsupp.single A 1)
  simp only [Finsupp.sum_single_index, zero_smul, one_smul] at hzero
  apply congrArg (γ z • ·)
  apply sub_eq_zero.mp
  rw [← map_sub]
  change Q (closedCycle (r - 1) (familyFiberι p A.ι a) -
    closedCycle (r - 1) (familyFiberι p A.ι b)) = 0
  rw [rationalCut_eq_push p (r - 1) A a, rationalCut_eq_push p (r - 1) A b, ← map_sub]
  exact hzero

end
end SchemeFoundations.HorizontalCycleSpecialization
