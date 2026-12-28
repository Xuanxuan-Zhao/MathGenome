import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BFreeSplit
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality

noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open P202Specs.ThomClass P202.PoincareDuality.ConcentratedChains
namespace JointTopology.Bundles.BFreeSplit
universe u v
set_option backward.isDefEq.respectTransparency false


private theorem tensorAdditive (R : Type v) [CommRing R] :
    (ModuleCat.extendScalars.{0,v,u} (Int.castRingHom R)).Additive where
  map_add := by
    intro X Y f g
    apply ModuleCat.hom_ext
    let := ((algebraMap R R).comp (Int.castRingHom R)).toAlgebra
    exact LinearMap.baseChange_add (A := R) f.hom g.hom

private theorem concentration (r : ℕ) :
    Nonempty (integers.{u} ≅ (fiberChains.{u} r).homology r) ∧
    ∀ i : ℤ, i ≠ (r : ℤ) → IsZero ((fiberChains.{u} r).homology i) := by
  cases r with
  | zero =>
    rw [Nat.cast_zero]
    exact ⟨⟨(P202.TransverseThomProduct.modelZeroHomologyIso ℤ).symm⟩,
      P202.TransverseThomProduct.modelZeroHomology_isZero ℤ⟩
  | succ n =>
    exact ⟨⟨(P202.ThomClass.modelHomologySelfIso ℤ n).symm⟩,
      P202.ThomClass.modelHomology_isZero ℤ n⟩

theorem split : split_type.{u,v} := by
  intro r
  obtain ⟨hne, hz⟩ := concentration.{u} r
  refine ⟨hne, ?_⟩
  intro g
  let K := fiberChains.{u} r
  let S := (single _ (.down ℤ) (r : ℤ)).obj integers.{u}
  have : Projective integers.{u} := ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  -- Lift the chosen generator through the quotient from cycles to homology.
  let c := Projective.factorThru g.hom (K.homologyπ r)
  have hc : c ≫ K.homologyπ r = g.hom := Projective.factorThru_comp _ _
  have : IsIso (c ≫ K.homologyπ r) := hc.symm ▸ g.isIso_hom
  let f : S ⟶ K := fromSingleCycles K r c
  have : QuasiIso f := fromSingleCycles_quasiIso K r c hz
  have : ∀ i, Projective (K.X i) := by
    intro i
    have : Module.Free ℤ (K.X i) :=
      P202.CohomologyExcisionMV.relative_ordinary_free ℤ (modelPair r) i
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ _)
  have : ∀ i, Projective (S.X i) := by
    intro i
    by_cases h : i = (r : ℤ)
    · subst i
      exact Projective.of_iso (singleObjXSelf (.down ℤ) (r : ℤ) integers).symm inferInstance
    · exact (isZero_single_obj_X (.down ℤ) (r : ℤ) integers i h).projective
  obtain ⟨e, he⟩ := P202.CohomologyExcisionMV.projective_comparison_homotopy ℤ
    ⟨(r : ℤ), fun i hi => isZero_single_obj_X (.down ℤ) (r : ℤ) integers i hi.ne⟩
    ⟨0, fun i hi => (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (modelPair r) i hi).1⟩ f
  refine ⟨e, ?_, ?_⟩
  · rw [he, show f = fromSingleCycles K r c from rfl, fromSingleCycles_homologyMap, hc]
  · intro R _
    let F := ModuleCat.extendScalars.{0,v,u} (Int.castRingHom R)
    have ha : F.Additive := tensorAdditive R
    exact ⟨ha, F.mapHomotopyEquiv e, rfl, rfl⟩

end JointTopology.Bundles.BFreeSplit
