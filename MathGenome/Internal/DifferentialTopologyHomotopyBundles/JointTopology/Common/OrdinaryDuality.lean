import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.OrdinaryDuality
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCup
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
open CategoryTheory HomologicalComplex
open P202Specs.SingularChains P202Specs.CohomologyPairs P202Specs.CupProduct
open P202Specs.PoincareDuality
open P202Specs.UniversalCoefficientsCohomology (evaluation)
namespace JointTopology.OrdinaryDuality
open OrdinaryDualitySpec DCupSpec
universe u w

theorem duality : dualityType.{u,w} := by
  intro R _ n M _ A o hc μ hμ
  obtain ⟨d⟩ := P202.CompactSupport.construction.{u,w} R
  obtain ⟨h,g,hg,rep⟩ := P202.PoincareDuality.compactIdentification R d n M A o hc
  have he := (Orientation.ordinary R n M A o hc).2.unique hμ hg
  subst μ
  exact ⟨fun p => (LinearEquiv.ofBijective (forgetSupport R M p) (h p)).symm.trans
    (LinearEquiv.ofBijective (d.D n M A o p)
      (P202.PoincareDuality.duality R d n M A o p)), rep⟩

private def regrade (K : ChainComplex (ModuleCat.{w} ℚ) ℤ) {i j : ℤ} (h : i = j) :
    K.homology i ≃ₗ[ℚ] K.homology j :=
  (eqToIso (congrArg (fun n => K.homology n) h)).toLinearEquiv

theorem pairing : pairingType.{w} := by
  intro p k M _ A o hc μ hμ hf B
  obtain ⟨D,rep⟩ := duality ℚ (p+k) M A o hc μ hμ
  let X := TopCat.of M
  let K := ordinaryComplex ℚ ℚ X
  let n : ℤ := ((p+k : ℕ) : ℤ)
  have h : n-p = (k : ℤ) := by unfold n; omega
  let ev : H ℚ X k ≃ₗ[ℚ] Module.Dual ℚ (K.homology (k : ℤ)) :=
    LinearEquiv.ofBijective (evaluation ℚ ℚ K (k : ℤ))
      (P202.UniversalCoefficients.evaluation_bijective ℚ K (k : ℤ))
  refine ⟨(((D p).trans (regrade K h)).trans
    (Module.evalEquiv ℚ (K.homology (k : ℤ)))).trans ev.dualMap, ?_⟩
  intro a b
  change evaluation ℚ ℚ K (k : ℤ) b (shiftH ℚ K h (D p a)) = _
  obtain ⟨a,rfl⟩ := DCup.lift_class (ordinaryCochains ℚ ℚ X) (p : ℤ) a
  obtain ⟨b,rfl⟩ := DCup.lift_class (ordinaryCochains ℚ ℚ X) (k : ℤ) b
  obtain ⟨z,rfl⟩ := DCup.lift_class K n μ
  obtain ⟨v,hv,evv⟩ := rep p a z rfl
  obtain ⟨u,hu,eu⟩ := B.represents p k a b
  erw [evv, eu]
  refine (DCup.eval_shift ℚ K h b v).trans ?_
  refine Eq.trans ?_ (DCup.eval_rep ℚ K n u z).symm
  erw [hv, DCup.shifted_cap]
  refine (P202.CapProducts.pairing ℚ X p (p+k) k rfl (cocycleValue ℚ X p a)
    (cocycleValue ℚ X k b) ((ordinaryNonnegativeIso ℚ ℚ X (p+k)).hom (K.iCycles n z))).trans ?_
  rw [← hu]
  unfold cocycleValue
  change (show K.X n →ₗ[ℚ] ℚ from (ordinaryCochains ℚ ℚ X).iCycles n u)
    ((ordinaryNonnegativeIso ℚ ℚ X (p+k)).inv
      ((ordinaryNonnegativeIso ℚ ℚ X (p+k)).hom (K.iCycles n z))) = _
  rw [Iso.hom_inv_id_apply]
  rfl

end JointTopology.OrdinaryDuality
