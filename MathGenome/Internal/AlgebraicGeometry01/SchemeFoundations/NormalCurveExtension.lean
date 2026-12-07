import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.NormalCurveExtension
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.ValuativeCriterionOfProperness
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace SchemeFoundations.NormalCurveExtension

open IntegralCurves
open Specs.IntegralSchemeDimension (functionFieldAlgebra)

universe u

variable {k : Type u} [Field k]

/-- A stalk of a normal proper curve is a valuation ring, including at its generic point. -/
theorem stalk_valuationRing (X : NormalProperCurve k) (x : X.scheme) :
    ValuationRing (X.scheme.presheaf.stalk x) := by
  let : LocallyOfFiniteType X.structureMap := X.isCurve.2.1
  let : IsLocallyNoetherian X.scheme :=
    LocallyOfFiniteType.isLocallyNoetherian X.structureMap
  let : IsIntegrallyClosed (X.scheme.presheaf.stalk x) := (X.normal x).2
  have hd := Order.coheight_le_krullDim x
  rw [← Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X.scheme))] at hd
  change (Order.coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X.scheme at hd
  rw [X.isCurve.2.2.2] at hd
  let : Ring.KrullDimLE 1 (X.scheme.presheaf.stalk x) :=
    krullDimLE_of_coheight_le (WithBot.coe_le_coe.mp hd)
  apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
    (X.scheme.presheaf.stalk x)).out 4 2).mp
  exact ⟨inferInstance, fun P hP hp ↦ IsLocalRing.eq_maximalIdeal
    (Ring.krullDimLE_one_iff_of_isPrime_bot.mp inferInstance P hP hp)⟩

private noncomputable abbrev genericToStalk (X : Scheme.{u}) [IsIntegral X] (x : X) :
    Spec X.functionField ⟶ Spec (X.presheaf.stalk x) :=
  Spec.map (X.presheaf.stalkSpecializes (genericPoint_specializes x))

private theorem genericToStalk_fromSpecStalk (X : Scheme.{u}) [IsIntegral X] (x : X) :
    genericToStalk X x ≫ X.fromSpecStalk x = X.fromSpecStalk (genericPoint X) :=
  Scheme.SpecMap_stalkSpecializes_fromSpecStalk _

private theorem genericToStalk_fromSpecStalkOfMem {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} {x : X} (hx : x ∈ U) (hη : genericPoint X ∈ U) :
    genericToStalk X x ≫ U.fromSpecStalkOfMem x hx =
      U.fromSpecStalkOfMem (genericPoint X) hη := by
  apply (cancel_mono U.ι).mp
  rw [Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Opens.fromSpecStalkOfMem_ι, genericToStalk_fromSpecStalk]

set_option backward.isDefEq.respectTransparency false in
private theorem genericRestriction (X : Scheme.{u}) [IsIntegral X]
    (p : X ⟶ Spec (.of k)) :
    X.fromSpecStalk (genericPoint X) ≫ p =
      Spec.map (CommRingCat.ofHom (letI := functionFieldAlgebra p
        algebraMap k X.functionField)) := by
  apply (cancel_mono (Spec (.of k)).toSpecΓ).mp
  rw [Category.assoc, Scheme.toSpecΓ_naturality, Scheme.fromSpecStalk_toSpecΓ_assoc,
    ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  change _ = (Scheme.ΓSpecIso _).hom ≫ (Scheme.ΓSpecIso _).inv ≫ _
  rw [Iso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem genericRestriction_hom {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f] :
    X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (genericStalkMap f) ≫ Y.fromSpecStalk (genericPoint Y) := by
  simp only [genericStalkMap, Specs.IntegralCurves.genericStalkMap, Spec.map_comp,
    Category.assoc, TopCat.Presheaf.stalkCongr_hom]
  rw [Scheme.SpecMap_stalkSpecializes_fromSpecStalk, Scheme.SpecMap_stalkMap_fromSpecStalk]

private theorem dominant_of_map_genericPoint {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : f (genericPoint X) = genericPoint Y) : IsDominant f :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_spec Y)).mono (by
    rw [Set.singleton_subset_iff, ← hf]
    exact Set.mem_range_self _)⟩

private theorem fromSpecFunctionField_dominant (X : Scheme.{u}) [IsIntegral X] :
    IsDominant (X.fromSpecStalk (genericPoint X)) :=
  ⟨(dense_iff_closure_eq.mpr (genericPoint_spec X)).mono (by
    rw [Set.singleton_subset_iff]
    exact ⟨IsLocalRing.closedPoint _, Scheme.fromSpecStalk_closedPoint⟩)⟩

private theorem separated (Y : NormalProperCurve k) : Y.scheme.IsSeparated := by
  rw [Scheme.isSeparated_iff, ← Limits.terminal.comp_from Y.structureMap]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem liftGenericMorphism (X Y : NormalProperCurve k)
    (g : Spec X.scheme.functionField ⟶ Y.scheme)
    (hg : g ≫ Y.structureMap = X.scheme.fromSpecStalk (genericPoint X.scheme) ≫
      X.structureMap) :
    ∃ f : X.scheme ⟶ Y.scheme, f ≫ Y.structureMap = X.structureMap ∧
      X.scheme.fromSpecStalk (genericPoint X.scheme) ≫ f = g := by
  let : LocallyOfFiniteType Y.structureMap := Y.isCurve.2.1
  let : Y.scheme.IsSeparated := separated Y
  let r := Scheme.RationalMap.ofFunctionField X.structureMap Y.structureMap g hg
  have hr : r.fromFunctionField = g := Scheme.RationalMap.fromFunctionField_ofFunctionField _ _ _ _
  -- A valuative lift at each point spreads to a representative of the rational map.
  have hdom : r.domain = ⊤ := by
    apply top_unique
    intro x _
    let : IsDomain (X.scheme.presheaf.stalk x) := (X.normal x).1
    let : ValuationRing (X.scheme.presheaf.stalk x) := stalk_valuationRing X x
    let sq : ValuativeCommSq Y.structureMap :=
      { R := X.scheme.presheaf.stalk x
        K := X.scheme.functionField
        i₁ := g
        i₂ := X.scheme.fromSpecStalk x ≫ X.structureMap
        commSq := ⟨by
          change g ≫ Y.structureMap = genericToStalk X.scheme x ≫ _
          rw [← Category.assoc (genericToStalk X.scheme x),
            genericToStalk_fromSpecStalk, hg]⟩ }
    have : sq.commSq.HasLift :=
      (SchemeFoundations.universallyClosed_iff_valuativeExistence Y.structureMap).mp
        (inferInstance : UniversallyClosed Y.structureMap) sq
    let φ := sq.commSq.lift
    have hφ : φ ≫ Y.structureMap = X.scheme.fromSpecStalk x ≫ X.structureMap :=
      sq.commSq.fac_right
    have hφg : genericToStalk X.scheme x ≫ φ = g := sq.commSq.fac_left
    let p := Scheme.PartialMap.ofFromSpecStalk X.structureMap Y.structureMap φ hφ
    have hx : x ∈ p.domain := Scheme.PartialMap.mem_domain_ofFromSpecStalk _ _ _ _
    have hη : genericPoint X.scheme ∈ p.domain :=
      (genericPoint_specializes x).mem_open p.domain.2 hx
    have hp : p.fromSpecStalkOfMem hx = φ :=
      Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk _ _ _ _
    refine Scheme.RationalMap.mem_domain.mpr ⟨p, hx, ?_⟩
    apply Scheme.RationalMap.eq_of_fromFunctionField_eq
    rw [hr, Scheme.RationalMap.fromFunctionField_toRationalMap, ← hφg, ← hp]
    change p.domain.fromSpecStalkOfMem (genericPoint X.scheme) hη ≫ p.hom =
      genericToStalk X.scheme x ≫ (p.domain.fromSpecStalkOfMem x hx ≫ p.hom)
    rw [← Category.assoc, genericToStalk_fromSpecStalkOfMem hx hη]
  -- Separatedness glues all representatives on the domain of the rational map.
  let p := r.toPartialMap
  let : IsIso p.domain.ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    (by rw [Scheme.Opens.opensRange_ι]; exact hdom)
  let f := inv p.domain.ι ≫ p.hom
  have hf : p.domain.ι ≫ f = p.hom := by simp [f]
  have hfg : X.scheme.fromSpecStalk (genericPoint X.scheme) ≫ f = g := by
    have hh := r.toRationalMap_toPartialMap
    rw [← hh, Scheme.RationalMap.fromFunctionField_toRationalMap] at hr
    rw [← hr]
    change _ = p.domain.fromSpecStalkOfMem (genericPoint X.scheme) _ ≫ p.hom
    have hη : genericPoint X.scheme ∈ p.domain :=
      ((genericPoint_spec X.scheme).mem_open_set_iff p.domain.2).mpr (by
        simpa using p.dense_domain.nonempty)
    calc
      _ = (p.domain.fromSpecStalkOfMem (genericPoint X.scheme) hη ≫ p.domain.ι) ≫ f := by
        rw [Scheme.Opens.fromSpecStalkOfMem_ι]
      _ = _ := by rw [Category.assoc, hf]
  refine ⟨f, ?_, hfg⟩
  let := fromSpecFunctionField_dominant X.scheme
  apply ext_of_isDominant (X.scheme.fromSpecStalk (genericPoint X.scheme))
  rw [← Category.assoc, hfg, hg]

set_option backward.isDefEq.respectTransparency false in
theorem existsUniqueCurveHom : Specs.NormalCurveExtension.existsUniqueCurveHomType.{u} := by
  intro k _ X Y
  let := functionFieldAlgebra X.structureMap
  let := functionFieldAlgebra Y.structureMap
  intro i
  let g := Spec.map (CommRingCat.ofHom i.toRingHom) ≫
    Y.scheme.fromSpecStalk (genericPoint Y.scheme)
  have hg : g ≫ Y.structureMap = X.scheme.fromSpecStalk (genericPoint X.scheme) ≫
      X.structureMap := by
    dsimp only [g]
    rw [Category.assoc, genericRestriction, genericRestriction, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact RingHom.ext i.commutes
  obtain ⟨f, hf, hfg⟩ := liftGenericMorphism X Y g hg
  have hη : f (genericPoint X.scheme) = genericPoint Y.scheme := by
    have h := congrArg (fun m : Spec X.scheme.functionField ⟶ Y.scheme ↦
        m (IsLocalRing.closedPoint X.scheme.functionField)) hfg
    let z : PrimeSpectrum Y.scheme.functionField :=
      PrimeSpectrum.comap i.toRingHom (IsLocalRing.closedPoint X.scheme.functionField)
    change f (X.scheme.fromSpecStalk (genericPoint X.scheme)
      (IsLocalRing.closedPoint X.scheme.functionField)) =
      Y.scheme.fromSpecStalk (genericPoint Y.scheme) z at h
    have hz : z = IsLocalRing.closedPoint Y.scheme.functionField := Subsingleton.elim _ _
    rw [Scheme.fromSpecStalk_closedPoint, hz, Scheme.fromSpecStalk_closedPoint] at h
    exact h
  let : IsDominant f := dominant_of_map_genericPoint f hη
  refine ⟨⟨f, hf, inferInstance⟩, ?_, ?_⟩
  · change (genericStalkMap f).hom = (CommRingCat.ofHom i.toRingHom).hom
    apply congrArg CommRingCat.Hom.hom
    apply Spec.map_injective
    apply (cancel_mono (Y.scheme.fromSpecStalk (genericPoint Y.scheme))).mp
    rw [← genericRestriction_hom, hfg]
  · intro f' hf'
    apply Subtype.ext
    let := f'.property.2
    have hmap : genericStalkMap f'.val = CommRingCat.ofHom i.toRingHom := by
      apply CommRingCat.hom_ext
      exact hf'
    let : Y.scheme.IsSeparated := separated Y
    let := fromSpecFunctionField_dominant X.scheme
    apply ext_of_isDominant (X.scheme.fromSpecStalk (genericPoint X.scheme))
    rw [genericRestriction_hom f'.val, hmap]
    exact hfg.symm

/-- Full faithfulness of the canonical contravariant function-field functor. -/
theorem functionFieldFunctor_fullyFaithful (k : Type u) [Field k] :
    Nonempty (functionFieldFunctor k).FullyFaithful := by
  rw [Functor.FullyFaithful.nonempty_iff_map_bijective]
  intro X Y
  constructor
  · intro f g hfg
    change functionFieldMap f.unop = functionFieldMap g.unop at hfg
    obtain ⟨m, _, hm⟩ := existsUniqueCurveHom k Y.unop X.unop (functionFieldMap f.unop)
    apply Quiver.Hom.unop_inj
    exact (hm f.unop rfl).trans
      (hm g.unop (congrArg AlgHom.toRingHom hfg.symm)).symm
  · intro i
    obtain ⟨f, hf, _⟩ := existsUniqueCurveHom k Y.unop X.unop i
    exact ⟨f.op, AlgHom.toRingHom_injective hf⟩

end SchemeFoundations.NormalCurveExtension
