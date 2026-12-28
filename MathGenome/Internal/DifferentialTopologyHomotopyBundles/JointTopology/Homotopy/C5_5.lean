import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HChangeLimit
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HLocalTest
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.UniversalCoefficientsCohomology
import Mathlib.Algebra.Group.Equiv.TypeTags

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HChangeLimit
noncomputable section
open CategoryTheory P202Specs.CohomologyPairs P202Specs.SingularChains
open P202Specs.UniversalCoefficientsCohomology
universe u v
namespace JointTopology.Homotopy.C5_5
open HStageData.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem locality_conditional : Spec.locality.{u,v} := HLocalTest.locality.{u,v}

/-- Postcomposition by an isomorphism of coefficients commutes with pullback. -/
private def cochainIso {A D : Type u} [AddCommGroup A] [AddCommGroup D]
    (e : A ≃ₗ[ℤ] D) :
    ordinaryCochainFunctor.{0,u,u} ℤ A ≅ ordinaryCochainFunctor ℤ D :=
  NatIso.ofComponents (fun X =>
    { hom := coefficientMap ℤ A D (ordinaryComplex ℤ ℤ X.unop) e.toLinearMap
      inv := coefficientMap ℤ D A (ordinaryComplex ℤ ℤ X.unop) e.symm.toLinearMap
      hom_inv_id := by
        ext i a
        change (ordinaryComplex ℤ ℤ X.unop).X i →ₗ[ℤ] A at a
        apply LinearMap.ext
        intro c
        exact e.symm_apply_apply (a c)
      inv_hom_id := by
        ext i a
        change (ordinaryComplex ℤ ℤ X.unop).X i →ₗ[ℤ] D at a
        apply LinearMap.ext
        intro c
        exact e.apply_symm_apply (a c) }) (by
    intro X Y f
    ext i a
    rfl)

private lemma transport {B : Type v} [CommRing B] {A D : Type u}
    [AddCommGroup A] [AddCommGroup D] (e : A ≃+ D) (h : comparison B D) :
    comparison B A := by
  intro U V _ _ _ _ a b ha hb f hf q
  let E := Functor.isoWhiskerRight (cochainIso e.toIntLinearEquiv)
    (HomologicalComplex.homologyFunctor _ _ q)
  exact (NatIso.isIso_map_iff E (TopCat.ofHom f.map).op).mpr (h ha hb f hf q)

theorem change_conditional (tower : HChangeLimit.Spec.change.{u,v}) :
    Spec.change.{u,v} := by
  intro B _ X _ _ _ x hx D _ φ h
  obtain ⟨Y,t,c,y,f,hy,sc,hf,labels,_⟩ := tower B x hx D φ h
  refine ⟨Y,t,c,y,f,hy,sc,hf,labels,?_⟩
  apply locality_conditional B y hy
  intro r
  obtain ⟨e,_⟩ := labels r
  exact transport (MulEquiv.toAdditiveLeft e) (h r).2

end JointTopology.Homotopy.C5_5

universe v8_closure_dea0e37aff5c3879_u0 v8_closure_dea0e37aff5c3879_u1
theorem _root_.«JointTopology».«Homotopy».«C5_5».«change» : _root_.«JointTopology».«Homotopy».«C5_5».«Spec».«change».{v8_closure_dea0e37aff5c3879_u0, v8_closure_dea0e37aff5c3879_u1} :=
  @_root_.«JointTopology».«Homotopy».«C5_5».«change_conditional».{v8_closure_dea0e37aff5c3879_u0, v8_closure_dea0e37aff5c3879_u1} (@_root_.«JointTopology».«Homotopy».«HChangeLimit».«change».{v8_closure_dea0e37aff5c3879_u0, v8_closure_dea0e37aff5c3879_u1})
theorem _root_.«JointTopology».«Homotopy».«C5_5».«locality» : _root_.«JointTopology».«Homotopy».«C5_5».«Spec».«locality».{v8_closure_dea0e37aff5c3879_u0, v8_closure_dea0e37aff5c3879_u1} :=
  @_root_.«JointTopology».«Homotopy».«C5_5».«locality_conditional».{v8_closure_dea0e37aff5c3879_u0, v8_closure_dea0e37aff5c3879_u1}
