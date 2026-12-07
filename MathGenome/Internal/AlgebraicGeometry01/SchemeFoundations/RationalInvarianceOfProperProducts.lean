import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RationalInvarianceOfProperProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingByProjectiveTranslation
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionResidualCycle
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionSpecialization
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Topology
open scoped AlgebraicGeometry BigOperators

universe u

namespace SchemeFoundations.RationalInvarianceOfProperProducts

open ChowCycleSpecs
open Specs.SchemeFoundations.ProperIntersectionTorCycle
open Specs.SchemeFoundations.ProperIntersectionSpecialization
open Specs.SchemeFoundations.AssociativityOfProperIntersections (cycleSupport)
open Specs.SchemeFoundations.MovingByProjectiveTranslation
open Specs.SchemeFoundations.ClassicalProjectiveMorphisms (ClassicallyProjective)

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open private cycleProductLeft cycleProductRight addHom_eq_on_cycle range_reducedClosureι
  properIn_iff_pointwise properIn_iff_dim properIn_mono exists_generic_specializing
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.AssociativityOfProperIntersections
open private pointDim_closedImmersion residueFieldMap_bijective
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ChowCycleGroups
open private dim_range_closed from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.CartierFiberCycleProducts
open private closedCycle_apply_at closedCycle_apply_of_not_mem genericPointsIn_range_iff
  genericPoints_homeomorph
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.SpecializationCycleTransport

variable {X : Scheme.{u}}

private def productInRight [IsNoetherian X] (n : ℕ) {r s : ℤ} (α : Cycles X r) :
    Cycles X s →+ Cycles X (r + s - n) :=
  cycleProductRight ProperIntersectionTorCycle.cycleProductAddRight n α

private theorem support_add_cases {r : ℤ} (a b : Cycles X r) {x : CyclePoint X r}
    (hx : x ∈ (a + b).support) : x ∈ a.support ∨ x ∈ b.support := by
  classical
  exact Finset.mem_union.mp (Finsupp.support_add hx)

private theorem meet_single_right {r s : ℤ} (n : ℕ) (α : Cycles X r)
    (y : CyclePoint X s) :
    CyclesMeetProperly n α (Finsupp.single y 1) ↔
      ∀ x ∈ α.support, ProperIn (closure ({x.1} : Set X) ∩ closure ({y.1} : Set X))
        (r + s - n) := by
  classical
  simp [CyclesMeetProperly]

private theorem dimBound_mono : Monotone dimBound := by
  intro a b h
  by_cases ha : 0 ≤ a
  · rw [dimBound, ite_eq_left ha, dimBound, ite_eq_left (ha.trans h)]
    exact_mod_cast (show a.toNat ≤ b.toNat by omega)
  · simp [dimBound, ha]

private theorem dimensionPred_mono :
    Monotone Specs.SchemeFoundations.MovingProjectionResidualCycle.dimensionPred := by
  intro a b h
  unfold Specs.SchemeFoundations.MovingProjectionResidualCycle.dimensionPred
  refine iSup_mono fun j => ?_
  split_ifs with hj hj'
  · exact le_rfl
  · exact False.elim (hj' (hj.trans_le h))
  · exact bot_le
  · exact le_rfl

private theorem dimensionPred_dimBound (a : ℤ) :
    Specs.SchemeFoundations.MovingProjectionResidualCycle.dimensionPred (dimBound (a + 1)) =
      dimBound a := by
  by_cases ha : 0 ≤ a
  · have hcast : (a + 1).toNat = a.toNat + 1 := by omega
    rw [dimBound, ite_eq_left (show 0 ≤ a + 1 by omega), hcast,
      MovingProjectionResidualCycle.dimensionPred_succ, dimBound, ite_eq_left ha]
  · by_cases hm : a = -1
    · subst a
      simp [dimBound, MovingProjectionResidualCycle.dimensionPred_zero]
    · have hb : ¬ 0 ≤ a + 1 := by omega
      simp [dimBound, ha, hb, MovingProjectionResidualCycle.dimensionPred_bot]

private theorem pointDim_le_dimension (x : X) : pointDim x ≤ topologicalKrullDim X :=
  IsEmbedding.subtypeVal.isInducing.topologicalKrullDim_le

private theorem dim_closed_immersion {Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i] :
    topologicalKrullDim X ≤ topologicalKrullDim Y :=
  i.isClosedEmbedding.isEmbedding.isInducing.topologicalKrullDim_le

open Specs.RationalEquivalenceByFibres (Endpoint HorizontalComponent projectedDifference)
open Specs.SchemeFoundations.SpecializationCycleTransport (closedCyclePoint pushClosedCycle)
open private fibreCycle_apply proper_projection projectedDifference_eq
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.RationalEquivalenceByFibres

private abbrev toParameterPoint {k : Type u} [Field k] (a : Endpoint k) : ParameterPoint k :=
  ⟨a.sectionMap, a.overBase⟩

private abbrev toEndpoint {k : Type u} [Field k] (a : ParameterPoint k) : Endpoint k :=
  ⟨a.val, a.property⟩

private lemma properPush_closed {Y : Scheme.{u}} (j : X ⟶ Y) [IsClosedImmersion j] (r : ℤ) :
    properPush j r = pushClosedCycle j r := by
  classical
  apply Finsupp.addHom_ext
  intro x m
  have hdeg : j.residueDegree x.1 = 1 := by
    letI : Algebra (Y.residueField (j x.1)) (X.residueField x.1) :=
      (j.residueFieldMap x.1).hom.toAlgebra
    unfold Scheme.Hom.residueDegree
    exact Module.finrank_of_bijective_algebraMap (residueFieldMap_bijective j x.1)
  change (Finsupp.liftAddHom (fun x => zmultiplesHom _ (pushGenerator j x)))
      (Finsupp.single x m) = _
  rw [Finsupp.liftAddHom_apply_single, zmultiplesHom_apply]
  change m • pushGenerator j x = Finsupp.mapDomain (closedCyclePoint j r) (Finsupp.single x m)
  rw [Finsupp.mapDomain_single]
  have hd : HasDimension (pointDim (j x.1)) r := (closedCyclePoint j r x).property
  unfold pushGenerator
  rw [dite_eq_left hd, hdeg]
  simpa [Finsupp.smul_single] using congrArg (fun y : CyclePoint Y r => Finsupp.single y m)
    (show ⟨j x.1, hd⟩ = closedCyclePoint j r x from Subtype.ext rfl)

private def parameterResidueIso {k : Type u} [Field k] (a : Endpoint k) :
    Spec (.of k) ≅ Spec ((parameterLine k).residueField a.point) := by
  let j := a.sectionMap
  letI : IsClosedImmersion j :=
    isClosedImmersion_of_comp_eq_id (parameterProjection k) j a.overBase
  let h := (parameterLine k).descResidueField (Scheme.stalkClosedPointTo j)
  have hh : Function.Surjective (Scheme.stalkClosedPointTo j) := by
    change Function.Surjective ((stalkClosedPointIso (.of k)).hom ∘ j.stalkMap _)
    exact (ConcreteCategory.bijective_of_isIso (stalkClosedPointIso (.of k)).hom).2.comp
      (j.stalkMap_surjective _)
  have hh' : Function.Surjective h := by
    intro b
    obtain ⟨x, rfl⟩ := hh b
    exact ⟨(parameterLine k).residue a.point x, rfl⟩
  letI : IsIso h := (ConcreteCategory.isIso_iff_bijective h).mpr ⟨h.hom.injective, hh'⟩
  exact Scheme.Spec.mapIso (asIso h).op

private theorem parameterResidueIso_over {k : Type u} [Field k] (a : Endpoint k) :
    (parameterResidueIso a).hom ≫ (parameterLine k).fromSpecResidueField a.point =
      a.sectionMap :=
  Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k _ a.sectionMap

private theorem closedCycle_of_pointFibre {Y : Scheme.{u}} [IsNoetherian X]
    (q : X ⟶ Y) (a : Y) (r : ℤ) [IsClosedImmersion (q.fiberι a)] :
    Specs.RationalEquivalenceByFibres.fibreCycle q a r = closedCycle r (q.fiberι a) := by
  classical
  ext x
  rw [fibreCycle_apply]
  by_cases hx : x.1 ∈ Set.range (q.fiberι a)
  · obtain ⟨z, hz⟩ := hx
    rw [closedCycle_apply_at r (q.fiberι a) x z hz]
    have h : x.1 ∈ genericPointsIn (q ⁻¹' {a}) ↔ z ∈ genericPoints (q.fiber a) := by
      rw [← Scheme.Hom.range_fiberι, ← hz]
      exact genericPointsIn_range_iff (q.fiberι a) z
    by_cases hz' : z ∈ genericPoints (q.fiber a)
    · rw [dite_eq_left (h.mpr hz'), ite_eq_left hz']
      let z' := (q.fiberHomeo a).symm ⟨x.1, by
        rw [← Scheme.Hom.range_fiberι]
        exact ⟨z, hz⟩⟩
      have he : z' = z := by
        apply (q.fiberHomeo a).injective
        rw [show (q.fiberHomeo a) z' = _ from (q.fiberHomeo a).apply_symm_apply _]
        exact Subtype.ext hz.symm
      change ((Module.length ((q.fiber a).presheaf.stalk z')
        ((q.fiber a).presheaf.stalk z')).toNat : ℤ) = _
      rw [he]
    · rw [dite_eq_right (h.not.mpr hz'), ite_eq_right hz']
  · rw [closedCycle_apply_of_not_mem r _ x hx]
    apply dite_eq_right
    rw [← Scheme.Hom.range_fiberι]
    exact fun h => hx (by obtain ⟨z, _, hz⟩ := h; exact hz ▸ z.property)

private def sectionFibreIso {k : Type u} [Field k] {Z : Scheme.{u}}
    (q : Z ⟶ parameterLine k) (a : Endpoint k) :
    pullback q a.sectionMap ≅ q.fiber a.point :=
  by
    let e := parameterResidueIso a
    have h₁ : q ≫ 𝟙 _ = 𝟙 _ ≫ q := by simp
    have h₂ : a.sectionMap ≫ 𝟙 _ = e.hom ≫ (parameterLine k).fromSpecResidueField a.point := by
      simpa only [Category.comp_id] using (parameterResidueIso_over a).symm
    let m := pullback.map q a.sectionMap q ((parameterLine k).fromSpecResidueField a.point)
      (𝟙 Z) e.hom (𝟙 _) h₁ h₂
    have hm : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
    exact @asIso _ _ _ _ m hm

private theorem sectionFibreIso_fst {k : Type u} [Field k] {Z : Scheme.{u}}
    (q : Z ⟶ parameterLine k) (a : Endpoint k) :
    (sectionFibreIso q a).hom ≫ q.fiberι a.point = pullback.fst q a.sectionMap := by
  change (sectionFibreIso q a).hom ≫ pullback.fst q ((parameterLine k).fromSpecResidueField a.point) =
    pullback.fst q a.sectionMap
  dsimp only [sectionFibreIso, asIso, pullback.map]
  exact pullback.lift_fst _ _ _

private theorem properIn_range_of_generic_dimensions {Y : Scheme.{u}} (i : Y ⟶ X)
    [IsClosedImmersion i] (r : ℤ)
    (h : ∀ z ∈ genericPoints Y, HasDimension (pointDim z) r) :
    topologicalKrullDim ↥(Set.range i) ≤ dimBound r := by
  apply (properIn_iff_dim i.isClosedEmbedding.isClosed_range).mp
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨z, hz⟩ := y.property
  rw [← hz, show pointDim (i z) = pointDim z from pointDim_closedImmersion i z]
  have H := h z ((genericPointsIn_range_iff i z).mp ⟨y, hy, hz.symm⟩)
  rw [dimBound, ite_eq_left H.1, H.2]

private theorem familyFiber_pure {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] {r : ℤ} (A : HorizontalComponent p r)
    (a : Endpoint k) :
    ∀ z ∈ genericPoints (familyFiber p A.ι (toParameterPoint a)),
      HasDimension (pointDim z) r := by
  letI := A.integral
  letI := A.closed
  letI := A.dominant
  letI := proper_projection A
  have hbase : A.parameter ≫ parameterProjection k = A.projection ≫ p := by
    simp only [HorizontalComponent.parameter, HorizontalComponent.projection, Category.assoc]
    rw [← pullback.condition]
  letI : LocallyOfFiniteType (A.parameter ≫ parameterProjection k) :=
    hbase.symm ▸ inferInstanceAs (LocallyOfFiniteType (A.projection ≫ p))
  letI : QuasiCompact (A.parameter ≫ parameterProjection k) :=
    hbase.symm ▸ inferInstanceAs (QuasiCompact (A.projection ≫ p))
  obtain ⟨charts⟩ := RelativeProjectiveSpace.standardCharts (Spec (.of k)) 1
  intro z hz
  have h := ProperIntersectionSpecialization.dominant_fiber_pure A.parameter charts
    RelativeProjectiveSpace.projectiveLine (toParameterPoint a)
    (r + 1).toNat A.dimension.2 z hz
  have he : ((r + 1).toNat : ℤ) - 1 = r := by have := A.dimension.1; omega
  simpa only [he] using h

private theorem familyFiber_eq_projected {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X] {r : ℤ}
    (A : HorizontalComponent p r) (a : Endpoint k) [IsProper A.projection] [IsClosedImmersion A.ι] :
    properPush A.projection r (Specs.RationalEquivalenceByFibres.fibreCycle A.parameter a.point r) =
      closedCycle r (familyFiberι p A.ι (toParameterPoint a)) := by
  letI := A.closed
  letI := Specs.ProperPushforwardOnChow.noetherianOfFiniteType (A.projection ≫ p)
  let j := pullback.fst A.parameter a.sectionMap
  letI : IsClosedImmersion a.sectionMap :=
    isClosedImmersion_of_comp_eq_id (parameterProjection k) a.sectionMap a.overBase
  letI : IsClosedImmersion j := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  let E := sectionFibreIso A.parameter a
  have hE : E.hom ≫ A.parameter.fiberι a.point = j := sectionFibreIso_fst A.parameter a
  letI : IsClosedImmersion (E.hom ≫ A.parameter.fiberι a.point) :=
    hE.symm ▸ inferInstanceAs (IsClosedImmersion j)
  have h_inv : E.inv ≫ E.hom ≫ A.parameter.fiberι a.point = A.parameter.fiberι a.point := by simp
  letI : IsClosedImmersion (A.parameter.fiberι a.point) :=
    h_inv ▸ inferInstanceAs (IsClosedImmersion (E.inv ≫ (E.hom ≫ A.parameter.fiberι a.point)))
  rw [closedCycle_of_pointFibre, ← SpecializationCycleTransport.closedCycle_iso r j
    (A.parameter.fiberι a.point) E hE]
  letI : IsClosedImmersion (j ≫ A.projection) := by
    change IsClosedImmersion (familyFiberι p A.ι (toParameterPoint a))
    infer_instance
  letI : IsNoetherian (pullback A.parameter a.sectionMap) :=
    Specs.ProperPushforwardOnChow.noetherianOfFiniteType ((j ≫ A.projection) ≫ p)
  change properPush A.projection r (closedCycle r j) = closedCycle r (j ≫ A.projection)
  -- The first projection need not itself be a closed immersion. Its composition
  -- with the fibre inclusion is one, so use functoriality of proper pushforward.
  have hj : topologicalKrullDim ↥(Set.range j) ≤ dimBound r :=
    properIn_range_of_generic_dimensions j r (familyFiber_pure p A a)
  have hf : topologicalKrullDim ↥(Set.range (𝟙 (pullback A.parameter a.sectionMap))) ≤
      dimBound r := by
    rw [dim_range_closed (𝟙 _), ← dim_range_closed j]
    exact hj
  have hId := SpecializationCycleTransport.closedCycle_comp r (𝟙 (pullback A.parameter a.sectionMap))
    j hf
  have hcomp := SpecializationCycleTransport.closedCycle_comp r (𝟙 (pullback A.parameter a.sectionMap))
    (j ≫ A.projection) hf
  simp only [Category.id_comp] at hId hcomp
  rw [← hId, ← hcomp, ← properPush_closed j, ← properPush_closed (j ≫ A.projection),
    ProperPushforwardOnChow.properPushComp p j A.projection r]
  rfl


private theorem generic_mem_support_closedCycle {Y : Scheme.{u}} [IsNoetherian X]
    (j : Y ⟶ X) [IsClosedImmersion j] {r : ℤ} (x : CyclePoint X r)
    (hx : x.1 ∈ genericPointsIn (Set.range j)) : x ∈ (closedCycle r j).support := by
  classical
  have hcoh := ChowCycleGroups.closedModuleCoherent j
  have hS := ChowCycleGroups.closedModuleSupport j
  have hx' : x.1 ∈ genericPointsIn (moduleSupport (closedModule j)) := hS.symm ▸ hx
  have hL := ChowCycleGroups.genericStalkLength (closedModule j) x.1 hcoh hx'
  have hNt : Nontrivial (ModuleStalk (closedModule j) x.1) := by
    change x.1 ∈ moduleSupport (closedModule j)
    rw [hS]
    obtain ⟨y, _, he⟩ := hx
    exact he ▸ y.property
  have hpos := Module.length_pos (R := X.presheaf.stalk x.1)
    (M := ModuleStalk (closedModule j) x.1)
  have hfin := Module.length_ne_top_iff.mpr hL
  apply Finsupp.mem_support_iff.mpr
  change (if x.1 ∈ genericPointsIn (closure (moduleSupport (closedModule j))) then
    ((Module.length (X.presheaf.stalk x.1) (ModuleStalk (closedModule j) x.1)).toNat : ℤ)
    else 0) ≠ 0
  rw [hS, j.isClosedEmbedding.isClosed_range.closure_eq, ite_eq_left hx]
  exact_mod_cast (ENat.toNat_pos hpos.ne' hfin).ne'

private theorem cycleSupport_closedCycle_eq {Y : Scheme.{u}} [IsNoetherian X]
    (j : Y ⟶ X) [IsClosedImmersion j] (r : ℤ)
    (hpure : ∀ z ∈ genericPoints Y, HasDimension (pointDim z) r) :
    cycleSupport (closedCycle r j) = Set.range j := by
  apply Set.Subset.antisymm (SpecializationCycleTransport.cycleSupport_closedCycle_subset r j)
  intro x hx
  obtain ⟨η, hη, hξη⟩ := exists_generic_specializing j.isClosedEmbedding.isClosed_range hx
  obtain ⟨w, hw, he⟩ := (show η ∈ genericPointsIn (Set.range j) from hη)
  obtain ⟨z, hz⟩ := w.property
  let y : CyclePoint X r := ⟨η, by
    rw [← he, ← hz, show pointDim (j z) = pointDim z from pointDim_closedImmersion j z]
    exact hpure z ((genericPointsIn_range_iff j z).mp (by simpa only [hz, he] using hη))⟩
  exact Set.mem_iUnion₂.mpr ⟨y, generic_mem_support_closedCycle j y hη, hξη⟩

private theorem toCycle_injective {r : ℤ} : Function.Injective (toCycle (X := X) (r := r)) := by
  intro a b h
  ext x
  simpa only [toCycle_apply_of_dim] using congrArg (fun c : AlgebraicCycle X ℤ => c x.1) h

private theorem rational_mem_of_cycle_eq [IsNoetherian X] {d e : ℤ} (h : d = e)
    {a : Cycles X d} {b : Cycles X e} (he : toCycle a = toCycle b)
    (hb : b ∈ RationalEquivalence X e) : a ∈ RationalEquivalence X d := by
  subst e
  rwa [toCycle_injective he]

private theorem horizontal_component_difference_mem {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    (r : ℤ) (A : HorizontalComponent p r) (a b : Endpoint k) [IsClosedImmersion A.ι] :
    closedCycle r (familyFiberι p A.ι (toParameterPoint a)) -
        closedCycle r (familyFiberι p A.ι (toParameterPoint b)) ∈
      RationalEquivalence X r := by
  letI := A.closed
  letI := proper_projection A
  rw [← familyFiber_eq_projected p A a, ← familyFiber_eq_projected p A b, ← map_sub]
  by_cases h : a.point = b.point
  · rw [h, sub_self, map_zero]
    exact AddSubgroup.zero_mem _
  · rw [← projectedDifference_eq]
    have hzero := RationalEquivalenceByFibres.horizontalDifferenceZero p r a b h
      (Finsupp.single A (1 : ℤ))
    apply (QuotientAddGroup.eq_zero_iff _).mp
    simpa [Finsupp.sum_single_index] using hzero

private theorem horizontal_difference_mem {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    {r : ℤ} (γ : Cycles (totalSpace p) r) (hγ : Horizontal p γ)
    (a b : ParameterPoint k) :
    fiberCycle p γ a - fiberCycle p γ b ∈ RationalEquivalence X (r - 1) := by
  classical
  simp only [fiberCycle, Finsupp.sum, ← Finset.sum_sub_distrib, ← smul_sub]
  apply AddSubgroup.sum_mem
  intro x hx
  apply AddSubgroup.zsmul_mem
  let A : HorizontalComponent p (r - 1) :=
    { scheme := reducedClosure x.1
      ι := reducedClosureι x.1
      closed := inferInstance
      integral := ChowCycleGroups.reducedClosureIntegral x.1
      dimension := by
        rw [sub_add_cancel, ChowCycleGroups.reducedClosureDimension]
        exact x.2
      dominant := hγ x hx }
  letI : IsClosedImmersion A.ι := A.closed
  exact horizontal_component_difference_mem p (r - 1) A (toEndpoint a) (toEndpoint b)

/-- A relation together with both endpoint schemes, retained even when
some of their components cancel in a sum of relations. -/
private structure FibreRelation {k : Type u} [Field k] (p : X ⟶ Spec (.of k)) (r : ℤ) where
  a : Endpoint k
  b : Endpoint k
  distinct : a.point ≠ b.point
  family : HorizontalComponent p r

private def FibreRelation.left {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {r : ℤ}
    [IsNoetherian X] (F : FibreRelation p r) : Cycles X r :=
  letI := F.family.closed
  closedCycle r (familyFiberι p F.family.ι (toParameterPoint F.a))

private def FibreRelation.right {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {r : ℤ}
    [IsNoetherian X] (F : FibreRelation p r) : Cycles X r :=
  letI := F.family.closed
  closedCycle r (familyFiberι p F.family.ι (toParameterPoint F.b))

private def relationSum {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {r : ℤ}
    [IsNoetherian X] : (FibreRelation p r →₀ ℤ) →+ Cycles X r :=
  Finsupp.liftAddHom fun F => zmultiplesHom _ (F.left - F.right)

private theorem exists_relationSum {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    {r : ℤ} (α : Cycles X r) (hα : α ∈ RationalEquivalence X r) :
    ∃ c : FibreRelation p r →₀ ℤ, relationSum c = α := by
  apply show α ∈ (relationSum (p := p) (r := r)).range from ?_
  refine ((AddSubgroup.closure_le _).mpr ?_) hα
  rintro _ ⟨Z, i, hi, hZ, hdim, D, hD, rfl⟩
  letI := hi
  letI := hZ
  obtain hzero | ⟨a, b, hab, A, hA⟩ :=
    RationalEquivalenceByFibres.principalIsFibreDifference p i r hdim D hD
  · rw [hzero]
    exact AddSubgroup.zero_mem _
  · let F : FibreRelation p r := ⟨a, b, hab, A⟩
    refine ⟨Finsupp.single F 1, ?_⟩
    letI := proper_projection A
    letI : IsClosedImmersion A.ι := A.closed
    rw [hA]
    change relationSum (Finsupp.single F 1) =
      RationalEquivalenceByFibres.projectedDifference p r a b A
    rw [projectedDifference_eq, map_sub, familyFiber_eq_projected, familyFiber_eq_projected]
    change Finsupp.liftAddHom _ (Finsupp.single F 1) = F.left - F.right
    simp

private def relationComponents {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {r : ℤ}
    [IsNoetherian X] (c : FibreRelation p r →₀ ℤ) : Finset (CyclePoint X r) := by
  classical
  exact c.support.biUnion fun F => F.left.support ∪ F.right.support

private theorem relationSum_support {k : Type u} [Field k] {p : X ⟶ Spec (.of k)} {r : ℤ}
    [IsNoetherian X] (c : FibreRelation p r →₀ ℤ) :
    (relationSum c).support ⊆ relationComponents c := by
  classical
  intro y hy
  by_contra h
  apply Finsupp.mem_support_iff.mp hy
  change (c.sum fun F m => m • (F.left - F.right)) y = 0
  simp only [Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply]
  apply Finset.sum_eq_zero
  intro F hF
  have hempty : y ∉ F.left.support ∪ F.right.support :=
    fun hz => h (Finset.mem_biUnion.mpr ⟨F, hF, hz⟩)
  have hl := Finsupp.notMem_support_iff.mp fun hz => hempty (Finset.mem_union_left _ hz)
  have hr := Finsupp.notMem_support_iff.mp fun hz => hempty (Finset.mem_union_right _ hz)
  rw [hl, hr, sub_self, smul_zero]

private theorem properIn_fibre_of_component_bounds {k : Type u} [Field k]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsNoetherian X]
    {r : ℤ} (A : HorizontalComponent p r) [IsClosedImmersion A.ι]
    (a : Endpoint k) {Z : Scheme.{u}} (z : Z ⟶ X) [IsClosedImmersion z] (d : ℤ)
    (h : ∀ x ∈ (closedCycle r (familyFiberι p A.ι (toParameterPoint a))).support,
      ProperIn (Set.range z ∩ closure ({x.1} : Set X)) d) :
    ProperIn (IntersectionSupport z (familyFiberι p A.ι (toParameterPoint a))) d := by
  let j := familyFiberι p A.ι (toParameterPoint a)
  have hR := cycleSupport_closedCycle_eq j r (familyFiber_pure p A a)
  apply (properIn_iff_pointwise (z.isClosedEmbedding.isClosed_range.inter
    j.isClosedEmbedding.isClosed_range)).mpr
  intro y hy
  have hySupport : y ∈ cycleSupport (closedCycle r j) := by
    rw [hR]
    exact hy.2
  obtain ⟨x, hx, hxy⟩ := Set.mem_iUnion₂.mp hySupport
  exact (properIn_iff_pointwise (z.isClosedEmbedding.isClosed_range.inter isClosed_closure)).mp
    (h x hx) y ⟨hy.1, hxy⟩

private theorem toCycle_sub {d : ℤ} (a b : Cycles X d) :
    toCycle (a - b) = toCycle a - toCycle b := by
  ext x
  change toCycle (a - b) x = toCycle a x - toCycle b x
  by_cases h : HasDimension (pointDim x) d
  · simp only [toCycle_apply_of_dim (a - b) (⟨x, h⟩ : CyclePoint X d),
      toCycle_apply_of_dim a (⟨x, h⟩ : CyclePoint X d),
      toCycle_apply_of_dim b (⟨x, h⟩ : CyclePoint X d), Finsupp.sub_apply]
  · simp only [toCycle_apply_of_not_dim _ _ h, sub_zero]

private theorem single_times_family_difference_mem {k : Type u} [Field k] [IsAlgClosed k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsNoetherian X]
    (hp : ClassicallyProjective p) (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {r s : ℤ} (x : CyclePoint X r) (A : HorizontalComponent p s)
    (a b : Endpoint k) [IsClosedImmersion A.ι]
    (ha : ProperIn (IntersectionSupport (reducedClosureι x.1)
       (familyFiberι p A.ι (toParameterPoint a))) (r + s - n))
    (hb : ProperIn (IntersectionSupport (reducedClosureι x.1)
       (familyFiberι p A.ι (toParameterPoint b))) (r + s - n))
    (hab : toParameterPoint a ≠ toParameterPoint b) :
    let F := productInRight n (Finsupp.single x 1) (s := s)
    F (closedCycle s (familyFiberι p A.ι (toParameterPoint a)) -
      closedCycle s (familyFiberι p A.ι (toParameterPoint b))) ∈ RationalEquivalence X (r + s - n) := by
  dsimp only
  letI := A.integral
  letI := A.dominant
  letI := ChowCycleGroups.reducedClosureIntegral x.1
  have he : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg x.2.1
  have hf : (((s + 1).toNat : ℕ) : ℤ) - 1 = s := by have := A.dimension.1; omega
  have hZ : topologicalKrullDim (reducedClosure x.1) = (r.toNat : WithBot ℕ∞) :=
    (ChowCycleGroups.reducedClosureDimension x.1).trans x.2.2
  obtain ⟨hX, γ, hγ, _, hga, hgb⟩ :=
    ProperIntersectionSpecialization.specialization p hp A.ι (reducedClosureι x.1)
      A.dominant _ _ hab n r.toNat (s + 1).toNat hn hZ A.dimension.2
      (by simpa only [he, hf] using ha) (by simpa only [he, hf] using hb)
  letI := hX
  have hδ := horizontal_difference_mem p γ hγ (toParameterPoint a) (toParameterPoint b)
  apply rational_mem_of_cycle_eq (by omega) (b := fiberCycle p γ _ - fiberCycle p γ _) _ hδ
  rw [map_sub, toCycle_sub, toCycle_sub, hga, hgb]
  have compare (r' s' : ℤ) (hr : r' = r) (hs : s' = s) (c : Endpoint k) :
      toCycle (cycleProduct n (closedCycle r' (reducedClosureι x.1))
        (closedCycle s' (familyFiberι p A.ι (toParameterPoint c)))) =
      toCycle (cycleProduct n (Finsupp.single x 1)
        (closedCycle s (familyFiberι p A.ι (toParameterPoint c)))) := by
    subst r'
    subst s'
    rw [show closedCycle r (reducedClosureι x.1) = Finsupp.single x 1 from
      AssociativityOfProperIntersections.moduleCycle_reducedClosure x]
  rw [compare _ _ he hf a, compare _ _ he hf b]
  rfl

private theorem family_times_single_difference_mem {k : Type u} [Field k] [IsAlgClosed k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsNoetherian X]
    (hp : ClassicallyProjective p) (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {r s : ℤ} (y : CyclePoint X s) (F : FibreRelation p r)
    (ha : ProperIn (IntersectionSupport (reducedClosureι y.1)
      (familyFiberι p F.family.ι (toParameterPoint F.a))) (s + r - n))
    (hb : ProperIn (IntersectionSupport (reducedClosureι y.1)
      (familyFiberι p F.family.ι (toParameterPoint F.b))) (s + r - n)) :
    cycleProduct n (F.left - F.right) (Finsupp.single y 1) ∈ RationalEquivalence X (r + s - n) := by
  letI := F.family.closed
  apply rational_mem_of_cycle_eq (e := s + r - n) (by omega)
    (b := cycleProduct n (Finsupp.single y 1) (F.left - F.right))
  · ext x
    exact ProperIntersectionTorCycle.cycleProductSymm n _ _ x
  · exact single_times_family_difference_mem p hp n hn y F.family F.a F.b ha hb (by
      intro h
      exact F.distinct (congrArg (fun c : ParameterPoint k =>
        c.val (IsLocalRing.closedPoint k)) h))

private theorem product_relationSum_base {k : Type u} [Field k] [IsAlgClosed k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsNoetherian X]
    (hp : ClassicallyProjective p) (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {r s : ℤ} (c : FibreRelation p r →₀ ℤ) (y : CyclePoint X s)
    (h : ∀ x ∈ relationComponents c,
      ProperIn (closure ({y.1} : Set X) ∩ closure ({x.1} : Set X)) (s + r - n)) :
    cycleProduct n (relationSum c) (Finsupp.single y 1) ∈ RationalEquivalence X (r + s - n) := by
  classical
  let L := cycleProductLeft ProperIntersectionTorCycle.cycleProductAddLeft n (Finsupp.single y 1)
    (r := r)
  change L (c.sum fun F m => m • (F.left - F.right)) ∈ _
  rw [Finsupp.sum, map_sum]
  apply AddSubgroup.sum_mem
  intro F hF
  rw [map_zsmul]
  apply AddSubgroup.zsmul_mem
  letI := F.family.closed
  change cycleProduct n (F.left - F.right) (Finsupp.single y 1) ∈ _
  apply family_times_single_difference_mem p hp n hn y F
  · apply properIn_fibre_of_component_bounds p F.family F.a
    intro x hx
    rw [range_reducedClosureι]
    exact h x (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_left _ hx⟩)
  · apply properIn_fibre_of_component_bounds p F.family F.b
    intro x hx
    rw [range_reducedClosureι]
    exact h x (Finset.mem_biUnion.mpr ⟨F, hF, Finset.mem_union_right _ hx⟩)

private theorem properIn_closed_image {Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    {S : Set X} (hS : IsClosed S) (d : ℤ) :
    ProperIn (i '' S) d ↔ ProperIn S d := by
  rw [properIn_iff_pointwise (i.isClosedEmbedding.isClosedMap S hS), properIn_iff_pointwise hS]
  constructor
  · intro h x hx
    simpa only [pointDim_closedImmersion] using h (i x) ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    simpa only [pointDim_closedImmersion] using h x hx

private theorem properIn_pullback_intersection {Y Z W : Scheme.{u}}
    (i : X ⟶ Y) [IsClosedImmersion i] (z : Z ⟶ Y) [IsClosedImmersion z]
    (w : W ⟶ X) [IsClosedImmersion w] (d : ℤ) :
    ProperIn (IntersectionSupport (w ≫ i) z) d ↔
    ProperIn (Set.range w ∩ Set.range (pullback.fst i z)) d := by
  rw [Scheme.Pullback.range_fst, ← properIn_closed_image i
    (w.isClosedEmbedding.isClosed_range.inter (z.isClosedEmbedding.isClosed_range.preimage i.continuous))]
  suffices Set.range (i ∘ w) ∩ Set.range z = i '' (Set.range w ∩ i ⁻¹' Set.range z) by rw [← this]; rfl
  rw [Set.range_comp, Set.image_inter_preimage]

private theorem parameterChart_endpoints_ne {k : Type u} [Field k] (D : ParameterChart k) :
    D.endpoint (0 : k) ≠ D.endpoint (1 : k) := by
  intro he
  have h := congrArg Subtype.val he
  change affinePoint (0 : k) ≫ D.inclusion = affinePoint (1 : k) ≫ D.inclusion at h
  have h' := (cancel_mono D.inclusion).mp h
  have h'' : CommRingCat.ofHom (Polynomial.evalRingHom (0 : k)) =
      CommRingCat.ofHom (Polynomial.evalRingHom (1 : k)) := AlgebraicGeometry.Spec.map_injective h'
  have := congrArg (fun f : CommRingCat.of (Polynomial k) ⟶ .of k => f Polynomial.X) h''
  simp at this

private abbrev productEmbedding {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (i : X ⟶ Y) : totalSpace (i ≫ q) ⟶ totalSpace q :=
  pullback.map _ _ _ _ i (𝟙 _) (𝟙 _) (by simp) (by simp)

private theorem productEmbedding_fibre {k : Type u} [Field k] {Y : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (i : X ⟶ Y) (a : ParameterPoint k) :
    fiberInclusion (i ≫ q) a ≫ productEmbedding q i = i ≫ fiberInclusion q a := by
  apply pullback.hom_ext <;> simp [fiberInclusion, productEmbedding]

private theorem deformation_fibre_support {k : Type u} [Field k] {Y B : Scheme.{u}}
    (q : Y ⟶ Spec (.of k)) (i : X ⟶ Y) (f : B ⟶ totalSpace q)
    {d : ℤ} (γ : Cycles (totalSpace (i ≫ q)) d)
    (hs : productEmbedding q i '' cycleSupport γ ⊆ Set.range f)
    (a : ParameterPoint k) (y : CyclePoint (totalSpace (i ≫ q)) d) (hy : y ∈ γ.support) :
    Set.range (familyFiberι (i ≫ q) (reducedClosureι y.1) a) ⊆
      i ⁻¹' Set.range (familyFiberι q f a) := by
  rw [ProperIntersectionSpecialization.range_familyFiberι,
    ProperIntersectionSpecialization.range_familyFiberι, range_reducedClosureι]
  intro z hz
  have hmem : fiberInclusion (i ≫ q) a z ∈ cycleSupport γ :=
    Set.mem_iUnion₂.mpr ⟨y, hy, hz⟩
  have h := hs ⟨_, hmem, rfl⟩
  change (i ≫ fiberInclusion q a) z ∈ Set.range f
  rwa [← productEmbedding_fibre q i a]

private theorem product_horizontal_difference_mem {k : Type u} [Field k] [IsAlgClosed k]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p] [IsNoetherian X]
    (hp : ClassicallyProjective p) (n : ℕ) (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    {r s : ℤ} (α : Cycles X r) (γ : Cycles (totalSpace p) s) (hγ : Horizontal p γ)
    (a b : ParameterPoint k) (hab : a ≠ b)
    (ha : ∀ x ∈ α.support, ∀ y ∈ γ.support,
      ProperIn (closure ({x.1} : Set X) ∩
        Set.range (familyFiberι p (reducedClosureι y.1) a)) (r + (s - 1) - n))
    (hb : ∀ x ∈ α.support, ∀ y ∈ γ.support,
      ProperIn (closure ({x.1} : Set X) ∩
        Set.range (familyFiberι p (reducedClosureι y.1) b)) (r + (s - 1) - n)) :
    cycleProduct n α (fiberCycle p γ a - fiberCycle p γ b) ∈ RationalEquivalence X (r + (s - 1) - n) := by
  classical
  let β := fiberCycle p γ a - fiberCycle p γ b
  let L := cycleProductLeft ProperIntersectionTorCycle.cycleProductAddLeft n β (r := r)
  change L α ∈ _
  rw [← Finsupp.sum_single α, Finsupp.sum, map_sum]
  refine AddSubgroup.sum_mem _ fun x hx => ?_
  rw [← Finsupp.smul_single_one x (α x), map_zsmul]
  apply AddSubgroup.zsmul_mem
  let F := productInRight n (Finsupp.single x (1 : ℤ)) (s := s - 1)
  change F β ∈ _
  simp only [β, fiberCycle, Finsupp.sum, ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_zsmul]
  apply AddSubgroup.sum_mem
  intro y hy
  apply AddSubgroup.zsmul_mem
  let A : HorizontalComponent p (s - 1) :=
    { scheme := reducedClosure y.1
      ι := reducedClosureι y.1
      closed := inferInstance
      integral := ChowCycleGroups.reducedClosureIntegral y.1
      dimension := by
        rw [sub_add_cancel, ChowCycleGroups.reducedClosureDimension]
        exact y.2
      dominant := hγ y hy }
  have ha' := ha x hx y hy
  have hb' := hb x hx y hy
  rw [← range_reducedClosureι] at ha' hb'
  exact single_times_family_difference_mem p hp n hn x A (toEndpoint a) (toEndpoint b) ha' hb' hab

/-- Once the geometric deformation is available, the excess argument is an
induction on the relaxed dimension bound. Properness for the original support
is carried separately at every residual component. -/
private theorem mem_of_decreasing_excess {G : Type*} [DecidableEq G]
    {M : Type*} [AddCommGroup M]
    (f : (G →₀ ℤ) →+ M) (H : AddSubgroup M)
    (proper : G → Prop) (bound : ℕ → G → Prop)
    (initial : ∀ y, ∃ d, bound d y)
    (base : ∀ y, bound 0 y → f (Finsupp.single y 1) ∈ H)
    (step : ∀ d y, proper y → bound (d + 1) y →
      ∃ A R : G →₀ ℤ,
        (∀ z ∈ A.support, bound 0 z) ∧
        (∀ z ∈ R.support, proper z ∧ bound d z) ∧
        f (Finsupp.single y 1 + R - A) ∈ H)
    (β : G →₀ ℤ) (hβ : ∀ y ∈ β.support, proper y) : f β ∈ H := by
  have of_components (c : G →₀ ℤ) (h : ∀ y ∈ c.support, f (Finsupp.single y 1) ∈ H) :
      f c ∈ H := by
    rw [← Finsupp.sum_single c, Finsupp.sum, map_sum]
    refine H.sum_mem fun y hy => ?_
    rw [← Finsupp.smul_single_one y (c y), map_zsmul]
    exact H.zsmul_mem (h y hy) _
  have induction_on_bound (d : ℕ) :
      ∀ y, proper y → bound d y → f (Finsupp.single y 1) ∈ H := by
    induction d with
    | zero => exact fun y _ hb => base y hb
    | succ d ih =>
      intro y hy hb
      obtain ⟨A, R, hA, hR, hd⟩ := step d y hy hb
      have hA' := of_components A fun z hz => base z (hA z hz)
      have hR' := of_components R fun z hz => ih z (hR z hz).1 (hR z hz).2
      have hsum := H.sub_mem (H.add_mem hd hA') hR'
      simpa only [map_sub, map_add, sub_add_cancel, add_sub_cancel_right] using hsum
  apply of_components
  intro y hy
  obtain ⟨d, hd⟩ := initial y
  exact induction_on_bound d y (hβ y hy) hd


open private closedModuleStalkQuotient from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ProperIntersectionTorCycle
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport (flatTorBaseChangeEquiv)
open CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.Specs (Tor)
open scoped TensorProduct

private def stalkQuotientIso {Y Z : Scheme.{u}}
    (e : X ⟶ Y) [IsIso e] (i : Z ⟶ X) [IsClosedImmersion i]
    (x : X) (z : Z) (hz : x = i z) :
    let R := Y.presheaf.stalk (e x)
    let S := X.presheaf.stalk x
    letI : Algebra R S := (e.stalkMap x).hom.toAlgebra
    (S ⊗[R] ModuleStalk (closedModule (i ≫ e)) (e x)) ≃ₗ[S]
      ModuleStalk (closedModule i) x := by
  intro R S
  letI : Algebra R S := (e.stalkMap x).hom.toAlgebra
  let φ : R →+* S := (e.stalkMap x).hom
  let ψ : S →+* Z.presheaf.stalk z :=
    ((X.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ i.stalkMap z).hom
  let ψ' : R →+* Z.presheaf.stalk z :=
    ((Y.presheaf.stalkCongr (Inseparable.of_eq (congrArg e hz))).hom ≫ (i ≫ e).stalkMap z).hom
  have hψ : ψ' = ψ.comp φ := by
    change ((Y.presheaf.stalkCongr (Inseparable.of_eq (congrArg e hz))).hom ≫
      (i ≫ e).stalkMap z).hom = (e.stalkMap x ≫
        (X.presheaf.stalkCongr (Inseparable.of_eq hz)).hom ≫ i.stalkMap z).hom
    subst x
    simp [Scheme.Hom.stalkMap_comp]
  have hK : (RingHom.ker ψ').map φ = RingHom.ker ψ := by
    rw [hψ, ← RingHom.comap_ker, Ideal.map_comap_of_surjective φ]
    exact (ConcreteCategory.bijective_of_isIso (e.stalkMap x)).surjective
  let a := (closedModuleStalkQuotient i z x hz).some
  let b := (closedModuleStalkQuotient (i ≫ e) z (e x) (congrArg e hz)).some
  exact ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl S S) b).trans
    (Algebra.TensorProduct.quotIdealMapEquivTensorQuot S (RingHom.ker ψ')).symm.toLinearEquiv).trans
      ((Submodule.quotEquivOfEq _ _ hK).trans a.symm)

private theorem stalkTor_zero_of_iso {Y U V : Scheme.{u}}
    (e : X ⟶ Y) [IsIso e] (i : U ⟶ X) (j : V ⟶ X)
    [IsClosedImmersion i] [IsClosedImmersion j]
    (x : X) (hx : x ∈ IntersectionSupport i j) (q : ℕ)
    (h : Subsingleton (stalkTor (closedModule (i ≫ e)) (closedModule (j ≫ e)) (e x) q)) :
    Subsingleton (stalkTor (closedModule i) (closedModule j) x q) := by
  obtain ⟨u, hu⟩ := hx.1
  obtain ⟨v, hv⟩ := hx.2
  let R := Y.presheaf.stalk (e x)
  let S := X.presheaf.stalk x
  letI : Algebra R S := (e.stalkMap x).hom.toAlgebra
  letI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp
    (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (e.stalkMap x)))
  let M := stalkModule (closedModule (i ≫ e)) (e x)
  let N := stalkModule (closedModule (j ≫ e)) (e x)
  let D := P103.Ch11.ExtTorDefinitions.resolutionFamily R M
  let h₁ := flatTorBaseChangeEquiv (S := S) M N D.val D.property q
  let h₂ := AssociativityOfProperIntersections.tor_congr
    (M := ModuleCat.of S (S ⊗[R] M)) (N := ModuleCat.of S (S ⊗[R] N))
    (M' := stalkModule (closedModule i) x) (N' := stalkModule (closedModule j) x)
    (stalkQuotientIso e i x u hu.symm) (stalkQuotientIso e j x v hv.symm) q
  letI : Subsingleton (Tor M N q) := h
  exact (h₁.trans h₂).symm.injective.subsingleton

/-- Properness transports generic points as well as the dimension bound under
a change of model of the ambient projective space. -/
private theorem genericPointsIn_image_of_iso {Y : Scheme.{u}}
    (e : X ⟶ Y) [IsIso e] {S : Set X} (hS : IsClosed S)
    {x : X} (hx : x ∈ genericPointsIn S) : e x ∈ genericPointsIn (e '' S) := by
  obtain ⟨y, hy, rfl⟩ := hx
  let E := e.isClosedEmbedding.isEmbedding.homeomorphImage S
  letI : QuasiSober S := hS.isClosedEmbedding_subtypeVal.quasiSober
  letI : QuasiSober (e '' S) :=
    (e.isClosedEmbedding.isClosedMap _ hS).isClosedEmbedding_subtypeVal.quasiSober
  exact ⟨E y, (genericPoints_homeomorph E y).mpr hy, rfl⟩


private theorem range_comp_of_iso {Y Z : Scheme.{u}} (f : Y ⟶ X) (e : X ⟶ Z) [IsIso e] :
    Set.range (f ≫ e) = e '' Set.range f := by
  change Set.range (e ∘ f) = _
  exact Set.range_comp _ _

private theorem intersectionSupport_change_model {U V Y : Scheme.{u}}
    (e : X ⟶ Y) [IsIso e] (i : U ⟶ X) (j : V ⟶ X) :
    IntersectionSupport (i ≫ e) (j ≫ e) = e '' IntersectionSupport i j := by
  rw [IntersectionSupport, range_comp_of_iso, range_comp_of_iso, Set.image_inter
    e.isClosedEmbedding.injective]

private def pullbackChangeModel {U V Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (i : U ⟶ X) (j : V ⟶ X) : pullback i j ≅ pullback (i ≫ e) (j ≫ e) := by
  let m := pullback.map i j (i ≫ e) (j ≫ e) (𝟙 _) (𝟙 _) e
    (by simp) (by simp)
  have hm : IsIso m := pullback.map_isIso _ _ _ _ _ _ _ _ _
  exact @asIso _ _ _ _ m hm

private theorem pullbackChangeModel_fst {U V Y : Scheme.{u}} (e : X ⟶ Y) [IsIso e]
    (i : U ⟶ X) (j : V ⟶ X) :
    (pullbackChangeModel e i j).hom ≫ pullback.fst (i ≫ e) (j ≫ e) = pullback.fst i j := by
  simp only [pullbackChangeModel, asIso_hom, pullback.map, pullback.lift_fst, Category.comp_id]

private theorem fiberCycle_support_of_family_ranges {k : Type u} [Field k] [IsNoetherian X]
    (p : X ⟶ Spec (.of k)) {r : ℤ} (γ : Cycles (totalSpace p) r)
    (a : ParameterPoint k) {S : Set X}
    (h : ∀ y ∈ γ.support, Set.range (familyFiberι p (reducedClosureι y.1) a) ⊆ S) :
    cycleSupport (fiberCycle p γ a) ⊆ S := by
  classical
  rintro x hx
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.mp hx
  have hy : ∃ y ∈ γ.support, z ∈ (closedCycle (r - 1)
      (familyFiberι p (reducedClosureι y.1) a)).support := by
    by_contra! hn
    apply Finsupp.mem_support_iff.mp hz
    simp only [fiberCycle, Finsupp.sum, Finsupp.finsetSum_apply, Finsupp.smul_apply]
    exact Finset.sum_eq_zero fun y hy => by rw [Finsupp.notMem_support_iff.mp (hn y hy), smul_zero]
  obtain ⟨y, hy, hzy⟩ := hy
  exact h y hy (SpecializationCycleTransport.cycleSupport_closedCycle_subset (r - 1) _
    (Set.mem_iUnion₂.mpr ⟨z, hzy, hxz⟩))

private theorem relative_cone_first_fibre {k : Type u} [Field k] [IsAlgClosed k]
    {N n s m : ℕ} (hm : n + m = N + s) {C : Scheme.{u}}
    [IsIntegral C] [IsNoetherian X] [IsNoetherian (Projective k N)] [IsIntegral (Projective k N)]
    [Smooth (projectiveProjection k N)] [QuasiCompact (projectiveProjection k N)]
    [IsSeparated (projectiveProjection k N)]
    (i : X ⟶ Projective k N) [IsClosedImmersion i] [IsIntegral X]
    (c : C ⟶ Projective k N) [IsClosedImmersion c]
    (hN : topologicalKrullDim (Projective k N) = (N : WithBot ℕ∞))
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞))
    (hc : topologicalKrullDim C = (m : WithBot ℕ∞))
    (hproper : ProperIn (IntersectionSupport i c) s)
    (hTor : ∀ z ∈ genericPointsIn (IntersectionSupport i c), ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule i) (closedModule c) z q))
    (b : Cycles X s)
    (hb : toCycle (properPush i s b) = toCycle (cycleProduct N (closedCycle n i) (closedCycle m c))) :
    b = closedCycle s (pullback.fst i c) ∧
      cycleSupport (closedCycle s (pullback.fst i c)) = Set.range (pullback.fst i c) := by
  let p := projectiveProjection k N
  let f := pullback.fst i c
  have hdeg : (n : ℤ) + m - N = s := by omega
  have hproper' : ProperIn (IntersectionSupport i c) ((n : ℤ) + m - N) := hdeg ▸ hproper
  have hdim : topologicalKrullDim (IntersectionSupport i c) ≤ dimBound s :=
    (properIn_iff_dim (i.isClosedEmbedding.isClosed_range.inter c.isClosedEmbedding.isClosed_range)).mp hproper
  have hpro := SpecializationCycleTransport.closedProduct_eq_intersection p N hN
    n m i c
    (by rw [dim_range_closed i, hn]; simp [dimBound])
    (by rw [dim_range_closed c, hc]; simp [dimBound])
    (by rwa [hdeg])
  have hIntersection := ProperIntersectionTorCycle.torIndependent s i c hTor
  have hdim_f : topologicalKrullDim ↥(Set.range f) ≤ dimBound s := by
    rw [dim_range_closed f, ← dim_range_closed (intersectionι i c), Scheme.Pullback.range_fst_comp]
    exact hdim
  have hPush := SpecializationCycleTransport.closedCycle_comp s f i hdim_f
  refine ⟨?_, ?_⟩
  · apply SpecializationCycleTransport.pushClosedCycle_injective i s
    rw [hPush, ← properPush_closed i]
    apply toCycle_injective
    rw [hb, hpro]
    change toCycle (intersectionCycle ((n : ℤ) + m - N) i c) =
      toCycle (closedCycle (s : ℤ) (intersectionι i c))
    rw [hdeg, hIntersection]
  · apply cycleSupport_closedCycle_eq
    intro z hz
    have hpoint := (genericPointsIn_range_iff (intersectionι i c) z).mpr hz
    rw [Scheme.Pullback.range_fst_comp] at hpoint
    have h := (ProperIntersectionTorCycle.properDimension p i c N n m hN hn hc hproper').1
      (intersectionι i c z) hpoint
    rw [show pointDim (intersectionι i c z) = pointDim z from
      pointDim_closedImmersion (intersectionι i c) z, hdeg] at h
    exact h

open private closedImmersion_iso_of_equal_finite_dim canonicalTor_vanishes_of_right_flat
  from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.MovingProjectionResidualCycle

private theorem positiveTor_of_left_iso {Y U : Scheme.{u}} (i : X ⟶ Y) [IsIso i]
    (j : U ⟶ Y) (x : Y) (q : ℕ) (hq : 0 < q) :
    Subsingleton (stalkTor (closedModule i) (closedModule j) x q) := by
  obtain ⟨z, hz⟩ := i.homeomorph.surjective x
  have hz' : i z = x := hz
  rw [← hz']
  let R := Y.presheaf.stalk (i z)
  let S := X.presheaf.stalk z
  letI : Algebra R S := (i.stalkMap z).hom.toAlgebra
  have h : Function.Bijective (algebraMap R S) :=
    ConcreteCategory.bijective_of_isIso (i.stalkMap z)
  let e := (ProperIntersectionTorCycle.closedModuleStalkEquiv i z).some
  letI : Module.Flat R S := RingHom.flat_algebraMap_iff.mp (RingHom.Flat.of_bijective h)
  letI : Module.Flat R (ModuleStalk (closedModule i) (i z)) := Module.Flat.of_linearEquiv e
  letI := canonicalTor_vanishes_of_right_flat
    (stalkModule (closedModule j) (i z)) (stalkModule (closedModule i) (i z)) q hq
  exact (CommutativeAlgebraNotes.Intersection.IsolatedTorSupport.torSymmetryEquiv _ _ q).injective.subsingleton


private abbrev reducedIntersection {r s : ℤ} (x : CyclePoint X r) (y : CyclePoint X s) : Set X :=
  closure ({x.1} : Set X) ∩ closure ({y.1} : Set X)

private theorem proper_test_of_top_dimension {r s : ℤ} (n : ℕ)
    (hs : s = n) (x : CyclePoint X r) (y : CyclePoint X s) :
    ProperIn (reducedIntersection x y) (r + s - n) := by
  have h : r + s - n = r := by omega
  rw [h]
  apply properIn_mono isClosed_closure Set.inter_subset_left
  apply (properIn_iff_dim isClosed_closure).mpr
  change pointDim x.1 ≤ dimBound r
  rw [dimBound, ite_eq_left x.2.1, x.2.2]

private def regradeCycle {r s : ℤ} (h : r = s) (a : Cycles X r) : Cycles X s :=
  h ▸ a

private lemma regradeCycle_support {r s : ℤ} (h : r = s) (a : Cycles X r) :
    cycleSupport (regradeCycle h a) = cycleSupport a := by
  subst s
  rfl

private lemma toCycle_properPush_regrade {Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {r s : ℤ} (h : r = s) (a : Cycles X r) :
    toCycle (properPush f s (regradeCycle h a)) = toCycle (properPush f r a) := by
  subst s
  rfl

private lemma regrade_difference_product_mem [IsNoetherian X] (n : ℕ)
    {r s t : ℤ} (h : s = t) (α : Cycles X r) (a b : Cycles X s)
    (hm : cycleProduct n α (a - b) ∈ RationalEquivalence X (r + s - n)) :
    cycleProduct n α (regradeCycle h a - regradeCycle h b) ∈ RationalEquivalence X (r + t - n) := by
  subst t
  exact hm

private theorem move_component_step
    {k : Type u} [Field k] [IsAlgClosed k] [IsIntegral X] [IsNoetherian X]
    (N n s r : ℕ) (i : X ⟶ Projective k N) [IsClosedImmersion i]
    [Smooth (i ≫ projectiveProjection k N)]
    (hn : topologicalKrullDim X = (n : WithBot ℕ∞)) (hsn : s < n)
    (α : Cycles X r) (tests : Finset (CyclePoint X r)) (hα : α.support ⊆ tests)
    (y : CyclePoint X s) (excess : ℕ)
    (hproper : CyclesMeetProperly n α (Finsupp.single y 1))
    (hbound : ∀ x ∈ tests, ProperIn (reducedIntersection x y) ((r : ℤ) + s - n + (excess + 1 : ℕ))) :
    ∃ A R : Cycles X s,
      (∀ z ∈ A.support, ∀ x ∈ tests, ProperIn (reducedIntersection x z) ((r : ℤ) + s - n)) ∧
      (∀ z ∈ R.support, CyclesMeetProperly n α (Finsupp.single z 1) ∧
        ∀ x ∈ tests, ProperIn (reducedIntersection x z) ((r : ℤ) + s - n + excess)) ∧
      cycleProduct n α (Finsupp.single y 1 + R - A) ∈ RationalEquivalence X ((r : ℤ) + s - n) := by
  classical
  let p := projectiveProjection k N
  let pX := i ≫ p
  let z := reducedClosureι y.1
  letI := ChowCycleGroups.reducedClosureIntegral y.1
  have hZ : topologicalKrullDim (reducedClosure y.1) = (s : WithBot ℕ∞) := by
    simpa using (ChowCycleGroups.reducedClosureDimension y.1).trans y.2.2
  obtain ⟨eOver⟩ := RelativeProjectiveSpace.fieldModel k N
  let e : Projective k N ≅ Specs.SchemeFoundations.MovingProjectionResidualCycle.P k N :=
    (Over.forget (Spec (.of k))).mapIso eOver
  let δ := Specs.SchemeFoundations.MovingProjectionResidualCycle.projectiveSpace k N
  have hOver : e.hom ≫ δ.hom = p := Over.w eOver.hom
  have hN : topologicalKrullDim (Projective k N) = (N : WithBot ℕ∞) :=
    (e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq _).trans
      (MovingProjectionResidualCycle.projectiveDimension k N)
  have hnN : n ≤ N := by
    have h := dim_closed_immersion i
    rw [hn, hN] at h
    exact_mod_cast h
  letI : IsIntegral (Projective k N) := by
    letI : IsIntegral (Specs.SchemeFoundations.MovingProjectionResidualCycle.P k N) :=
      MovingProjectionResidualCycle.projectiveIntegral k N
    letI : Nonempty (Projective k N) :=
      Nonempty.map e.inv (inferInstanceAs (Nonempty (Specs.SchemeFoundations.MovingProjectionResidualCycle.P k N)))
    exact isIntegral_of_isOpenImmersion e.hom
  letI : Smooth δ.hom := MovingProjectionResidualCycle.projectiveStructureSmooth k N
  letI : Smooth p := hOver ▸ inferInstanceAs (Smooth (e.hom ≫ δ.hom))
  letI : IsProper p := ProperProjectiveSpace.isProper (Spec (.of k)) N
  letI : IsProper pX := inferInstanceAs (IsProper (i ≫ p))
  have hpX : ClassicallyProjective pX := ⟨N, i, inferInstance, rfl⟩
  let iC := i ≫ e.hom
  letI : Smooth (iC ≫ δ.hom) := by
    rw [Category.assoc, hOver]
    exact inferInstanceAs (Smooth (i ≫ projectiveProjection k N))
  let T := fun x : ↥tests => reducedClosure x.1.1
  let t := fun x : ↥tests => reducedClosureι x.1.1
  letI : ∀ x : ↥tests, IsIntegral (T x) := fun x => ChowCycleGroups.reducedClosureIntegral x.1.1
  have hT (x : ↥tests) : topologicalKrullDim (T x) = (r : WithBot ℕ∞) := by
    simpa using (ChowCycleGroups.reducedClosureDimension x.1.1).trans x.1.2.2
  obtain ⟨C, hC, cC, hic, R, hdC, hInc, _, hR, hresidual, _, hprojection⟩ :=
    MovingProjectionResidualCycle.residualCone k N n s hnN hsn iC z hn hZ
      (ι := ↥tests) (T := T) t (fun _ => r) hT
  letI := hC
  letI := hic
  let c := cC ≫ e.inv
  have hcC : c ≫ e.hom = cC := by simp [c]
  have hInc' : ProperIn (IntersectionSupport i c) s := by
    apply (properIn_closed_image e.hom
      (i.isClosedEmbedding.isClosed_range.inter c.isClosedEmbedding.isClosed_range) _).mp
    change ProperIn (e.hom '' IntersectionSupport i c) s
    rw [← intersectionSupport_change_model e.hom i c, hcC]
    exact hInc
  let test := fun x : ↥tests => (⟨T x, t x, inferInstance, ‹∀ x, IsIntegral (T x)› x, r, hT x⟩ :
    TestSubvariety X)
  let m := s + N - n
  have hm : n + m = N + s := by dsimp [m]; omega
  have hd : (n : ℤ) + m - N = (s : ℤ) := by omega
  have hmove := MovingByProjectiveTranslation.movingDeformation
    N n m i c hn hdC test (hd.symm ▸ hInc')
  dsimp only at hmove
  obtain ⟨g, F, _, htests, _, _, _, ea, eb, hP, hX, γ, hγ, hSupport, hZero, _, _⟩ := hmove
  letI := hP
  letI := hX
  let a := F.parameter.endpoint (0 : k)
  let b := F.parameter.endpoint (1 : k)
  have hdegree : (n : ℤ) + m - N + 1 - 1 = (s : ℤ) := by omega
  let D := regradeCycle hdegree (fiberCycle pX γ b)
  let c' := c ≫ F.translate.hom
  have hTor : ∀ w ∈ genericPointsIn (IntersectionSupport i c), ∀ q : ℕ, 0 < q →
      Subsingleton (stalkTor (closedModule i) (closedModule c) w q) := by
    intro w hw q hq
    by_cases hnn : n = N
    · letI : IsIso i := closedImmersion_iso_of_equal_finite_dim i N (hnn ▸ hn) hN
      exact positiveTor_of_left_iso i c w q hq
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTorCoord, _, _⟩ :=
        hprojection (lt_of_le_of_ne hnN hnn)
      have hg := genericPointsIn_image_of_iso e.hom
        (i.isClosedEmbedding.isClosed_range.inter c.isClosedEmbedding.isClosed_range) hw
      change e.hom w ∈ genericPointsIn (e.hom '' IntersectionSupport i c) at hg
      rw [← intersectionSupport_change_model e.hom i c, hcC] at hg
      refine stalkTor_zero_of_iso e.hom i c w (by
        obtain ⟨v, _, rfl⟩ := hw
        exact v.property) q ?_
      simpa only [hcC] using hTorCoord (e.hom w) hg q hq
  have hcone : closedCycle s (pullback.fst i c) = Finsupp.single y 1 + R := by
    rw [SpecializationCycleTransport.closedCycle_iso s (pullback.fst i c)
      (pullback.fst iC cC)
      (pullbackChangeModel e.hom i c ≪≫ pullback.congrHom rfl hcC)
      (by
        change (pullbackChangeModel e.hom i c).hom ≫
          (pullback.congrHom rfl hcC).hom ≫ pullback.fst iC cC = pullback.fst i c
        have hfst : (pullback.congrHom rfl hcC).hom ≫ pullback.fst iC cC =
            pullback.fst (i ≫ e.hom) (c ≫ e.hom) := by
          simp [pullback.congrHom_hom, pullback.map, iC]
        rw [hfst, pullbackChangeModel_fst])]
    rw [hR]
    exact congrArg (· + R) (AssociativityOfProperIntersections.moduleCycle_reducedClosure y)
  obtain ⟨hZeroCycle, hFull⟩ := relative_cone_first_fibre hm i c hN hn hdC hInc' hTor
    (regradeCycle hdegree (fiberCycle pX γ a)) (by
      rw [toCycle_properPush_regrade]
      exact hZero)
  have hDtop : ∀ (x) (hx : x ∈ tests), ProperIn (IntersectionSupport ((test ⟨x, hx⟩).ι ≫ i) c')
      ((r : ℤ) + s - n) := by
    intro x hx
    have hh := htests ⟨x, hx⟩
    change ProperIn (IntersectionSupport (reducedClosureι x.1 ≫ i) c') ((r : ℤ) + m - N) at hh
    convert hh using 1
    omega
  have hA : ∀ x ∈ tests,
      ProperIn (closure ({x.1} : Set X) ∩ Set.range (pullback.fst i c')) ((r : ℤ) + s - n) := by
    intro x hx
    rw [← range_reducedClosureι]
    exact (properIn_pullback_intersection i c' (reducedClosureι x.1) _).mp (hDtop x hx)
  have hRbound (v : CyclePoint X s) (hv : v ∈ R.support) (x : CyclePoint X r) (hx : x ∈ tests) :
      topologicalKrullDim (reducedIntersection x v) ≤
        max (dimBound ((r : ℤ) + s - n))
          (Specs.SchemeFoundations.MovingProjectionResidualCycle.dimensionPred
            (topologicalKrullDim (reducedIntersection x y))) := by
    have h := (hresidual v hv).2.2 ⟨x, hx⟩
    change topologicalKrullDim ↥(closure ({v.1} : Set X) ∩ Set.range (reducedClosureι x.1)) ≤
      max (dimBound ((s : ℤ) + r - n))
        (Specs.SchemeFoundations.MovingProjectionResidualCycle.dimensionPred
          (topologicalKrullDim ↥(Set.range (reducedClosureι y.1) ∩ Set.range (reducedClosureι x.1)))) at h
    have hxR : Set.range (reducedClosureι x.1) = closure ({x.1} : Set X) :=
      range_reducedClosureι x.1
    have hyR : Set.range (reducedClosureι y.1) = closure ({y.1} : Set X) :=
      range_reducedClosureι y.1
    rw [hxR, hyR, Set.inter_comm (closure ({v.1} : Set X)),
      Set.inter_comm (closure ({y.1} : Set X)), add_comm (s : ℤ) r] at h
    exact h
  have hR' (v : CyclePoint X s) (hv : v ∈ R.support) :
      CyclesMeetProperly n α (Finsupp.single v 1) ∧
        ∀ x ∈ tests, ProperIn (reducedIntersection x v) ((r : ℤ) + s - n + excess) := by
    constructor
    · apply (meet_single_right n α v).mpr
      intro x hx
      apply (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mpr
      apply (hRbound v hv x (hα hx)).trans (max_le le_rfl ?_)
      have hp := (meet_single_right n α y).mp hproper x hx
      have hdim := (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp hp
      exact (dimensionPred_mono (hdim.trans (dimBound_mono (by omega)))).trans_eq
        (dimensionPred_dimBound _)
    · intro x hx
      apply (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mpr
      apply (hRbound v hv x hx).trans (max_le (dimBound_mono (by omega)) ?_)
      have hdim := (properIn_iff_dim (isClosed_closure.inter isClosed_closure)).mp (hbound x hx)
      exact (dimensionPred_mono (hdim.trans (dimBound_mono (by omega)))).trans_eq
        (dimensionPred_dimBound _)
  have hB (x : CyclePoint X r) (hx : x ∈ α.support) :
      ProperIn (closure ({x.1} : Set X) ∩ Set.range (pullback.fst i c)) ((r : ℤ) + s - n) := by
    rw [← hFull, hcone]
    apply (properIn_iff_pointwise (isClosed_closure.inter
      (by rw [← hcone, hFull]; exact (pullback.fst i c).isClosedEmbedding.isClosed_range))).mpr
    intro w hw
    obtain ⟨v, hv, hwv⟩ := Set.mem_iUnion₂.mp hw.2
    have hv' := support_add_cases _ _ hv
    have hp : ProperIn (reducedIntersection x v) ((r : ℤ) + s - n) := by
      rcases hv' with hv' | hv'
      · have he : v = y := by simpa using hv'
        subst v
        exact (meet_single_right n α y).mp hproper x hx
      · exact (meet_single_right n α v).mp (hR' v hv').1 x hx
    exact (properIn_iff_pointwise (isClosed_closure.inter isClosed_closure)).mp hp w ⟨hw.1, hwv⟩
  have hfRange (v : CyclePoint (totalSpace pX) _) (hv : v ∈ γ.support)
      (t : ParameterPoint k) {morphism : C ⟶ Projective k N}
      (iso : familyFiber p (graphFamilyMap c F).imageι t ≅ C)
      (hiso : iso.hom ≫ morphism = familyFiberι p (graphFamilyMap c F).imageι t) :
      Set.range (familyFiberι pX (reducedClosureι v.1) t) ⊆ i ⁻¹' Set.range morphism := by
    have h := deformation_fibre_support p i (graphFamilyMap c F).imageι γ
      (fun w hw => (hSupport hw).2) t v hv
    have he : Set.range (familyFiberι p (graphFamilyMap c F).imageι t) = Set.range morphism := by
      rw [← hiso]
      change Set.range (morphism ∘ iso.hom) = _
      rw [Set.range_comp, (show Function.Surjective iso.hom from iso.hom.homeomorph.surjective).range_eq,
        Set.image_univ]
    rwa [he] at h
  have frA (v) (hv : v ∈ γ.support) :
      Set.range (familyFiberι pX (reducedClosureι v.1) a) ⊆ Set.range (pullback.fst i c) := by
    obtain ⟨iso, hiso⟩ := ea
    rw [Scheme.Pullback.range_fst]
    exact hfRange v hv a iso hiso
  have frB (v) (hv : v ∈ γ.support) :
      Set.range (familyFiberι pX (reducedClosureι v.1) b) ⊆ Set.range (pullback.fst i c') := by
    obtain ⟨iso, hiso⟩ := eb
    rw [Scheme.Pullback.range_fst]
    exact hfRange v hv b iso hiso
  refine ⟨D, R, ?_, hR', ?_⟩
  · intro v hv x hx
    exact properIn_mono (isClosed_closure.inter (pullback.fst i c').isClosedEmbedding.isClosed_range)
      (Set.inter_subset_inter_right _ fun w hw => by
        apply fiberCycle_support_of_family_ranges pX γ b frB
        rw [← regradeCycle_support hdegree]
        exact Set.mem_iUnion₂.mpr ⟨v, hv, hw⟩) (hA x hx)
  · have heq := product_horizontal_difference_mem pX hpX n hn α γ hγ a b
      (parameterChart_endpoints_ne F.parameter)
      (fun x hx v hv => properIn_mono
        (isClosed_closure.inter (pullback.fst i c).isClosedEmbedding.isClosed_range)
        (Set.inter_subset_inter_right _ (frA v hv)) (by simpa only [hdegree] using hB x hx))
      (fun x hx v hv => properIn_mono
        (isClosed_closure.inter (pullback.fst i c').isClosedEmbedding.isClosed_range)
        (Set.inter_subset_inter_right _ (frB v hv)) (by simpa only [hdegree] using hA x (hα hx)))
    have heq' := regrade_difference_product_mem n hdegree α (fiberCycle pX γ a) (fiberCycle pX γ b) heq
    simpa only [hZeroCycle, hcone, D] using heq'

open Specs.SchemeFoundations.RationalInvarianceOfProperProducts (rationalInvarianceType)

/-- On a smooth projective integral variety, proper intersection with a
rationally trivial cycle is rationally trivial. -/
theorem rationalInvariance : rationalInvarianceType.{u} := by
  classical
  intro k _ _ X _ p _ hp n hn
  letI : IsProper p := ProjectiveMorphismCalculus.isProper_of_classicallyProjective p hp
  letI := Specs.ProperPushforwardOnChow.noetherianOfFiniteType p
  refine ⟨‹IsNoetherian X›, ?_⟩
  intro r s α β hα hproper
  by_cases hr : 0 ≤ r
  · by_cases hs : 0 ≤ s
    · lift r to ℕ using hr
      lift s to ℕ using hs
      obtain ⟨q, hq⟩ := exists_relationSum p α hα
      obtain ⟨N, i, hi, hover⟩ := hp
      letI := hi
      letI : Smooth (i ≫ projectiveProjection k N) := hover.symm ▸ inferInstanceAs (Smooth p)
      let f := productInRight n α (s := (s : ℤ))
      let proper := fun (y : CyclePoint X s) => CyclesMeetProperly n α (Finsupp.single y 1)
      let bound := fun (d : ℕ) (y : CyclePoint X s) => ∀ x ∈ relationComponents q,
        ProperIn (reducedIntersection x y) ((r : ℤ) + s - n + d)
      have hα' : α.support ⊆ relationComponents q := by rw [← hq]; exact relationSum_support q
      have hbase (y : CyclePoint X s) (hy : bound 0 y) :
          f (Finsupp.single y 1) ∈ RationalEquivalence X ((r : ℤ) + s - n) := by
        change cycleProduct n α _ ∈ _
        rw [← hq]
        apply product_relationSum_base p ⟨N, i, hi, hover⟩ n hn q y
        intro x hx
        simpa only [Nat.cast_zero, add_zero, add_comm (s : ℤ) r, Set.inter_comm] using hy x hx
      apply mem_of_decreasing_excess f (RationalEquivalence X _) proper bound
      · intro y
        refine ⟨n + n, ?_⟩
        intro x hx z _
        refine (pointDim_le_dimension z).trans ?_
        rw [hn, dimBound, ite_eq_left (by omega : 0 ≤ (r : ℤ) + s - n + ((n + n : ℕ) : ℤ))]
        exact_mod_cast (show n ≤ ((r : ℤ) + s - n + ((n + n : ℕ) : ℤ)).toNat by omega)
      · exact hbase
      · intro excess y hy hb
        by_cases hy' : bound 0 y
        · refine ⟨Finsupp.single y 1, 0, ?_, by simp, ?_⟩
          · intro z hz
            have he : z = y := by simpa using hz
            subst z
            exact hy'
          · simp
        · have hsn : s < n := by
            have hs₀ := pointDim_le_dimension y.1
            rw [y.2.2, Int.toNat_natCast, hn] at hs₀
            have hle : s ≤ n := by exact_mod_cast hs₀
            by_contra! h
            have he : (s : ℤ) = n := by omega
            exact hy' (fun x _ => by simpa using proper_test_of_top_dimension n he x y)
          obtain ⟨A, R, hA, hR, hclose⟩ := move_component_step N n s r i hn hsn α
            (relationComponents q) hα' y excess hy hb
          refine ⟨A, R, ?_, hR, hclose⟩
          intro z hz x hx
          simpa only [Nat.cast_zero, add_zero] using hA z hz x hx
      · intro y hy
        exact (meet_single_right n α y).mpr fun x hx => hproper x hx y hy
    · letI := ChowCycleGroups.negativeCycles X s (lt_of_not_ge hs)
      rw [Subsingleton.elim β 0]
      change productInRight n α (0 : Cycles X s) ∈ _
      rw [map_zero]
      exact AddSubgroup.zero_mem _
  · letI := ChowCycleGroups.negativeCycles X r (lt_of_not_ge hr)
    rw [Subsingleton.elim α 0]
    change cycleProductLeft ProperIntersectionTorCycle.cycleProductAddLeft n β (0 : Cycles X r) ∈ _
    rw [map_zero]
    exact AddSubgroup.zero_mem _


end
end SchemeFoundations.RationalInvarianceOfProperProducts
