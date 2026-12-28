import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BChernForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BEulerForm
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.C5_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BInduced
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BPfaffian
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.C2_4

noncomputable section
namespace JointTopology.Bundles.NormalizedForms
open Specs.Geo0702.Euler.ExteriorCalculus
open Specs.Geo0702.Euler.DeRhamBridge (comparisonValue)
open P202Specs.CupProduct P202Specs.CohomologyPairs
open Geo0702.Cohomology.Spec
open CategoryTheory BundleOrientationSpec BOrientationSpec EulerSpec ThomSpec
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
universe w

private lemma changeDegree (X : TopCat.{0})
    (F : CoefficientMaps.{0,0} (Int.castRingHom ℝ).toAddMonoidHom)
    {k l : ℕ} (h : k = l) (a : ℤ) (c : H ℤ X k) :
    cast (congrArg (fun i : ℕ => (Absolute ℝ X (i : ℤ) : Type)) h)
      (a • absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F X k c) =
    absoluteCoefficientMap (Int.castRingHom ℝ).toAddMonoidHom F X l
      (a • (h ▸ c : H ℤ X l)) := by
  subst l
  exact (map_zsmul _ a c).symm

private theorem pontryagin (hc : ChernForm.resultType) : pontryaginType := by
  intro r C j Q hQ n X P _ _ S V T A m B J hJ ω D μ F
  have e := (hc r C (2*j)).2 Q hQ A m B J hJ ω D μ F
  rw [map_zsmul, map_zsmul, e]
  exact changeDegree (TopCat.of X) F (show 2*(2*j) = 4*j by omega)
    ((-1 : ℤ)^j) (Characteristic.chern μ T.W (2*j))

attribute [-instance] AddCommGroup.toIntModule
private theorem oddEuler : oddType.{w} := by
  intro X _ V O h ho t
  have two := (EulerLaws.odd V O ℝ h ho).1
  rw [two_zsmul] at two
  have neg := eq_neg_of_add_eq_zero_left two
  obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective _ (integralEuler V O h)
  have image := (Euler.images V O ℝ h).2 t
  obtain ⟨b,hb,eb⟩ := image a ha
  obtain ⟨c,hc,ec⟩ := image (-a) ((congrArg Neg.neg ha).trans neg.symm)
  have e : c = -b := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    change c.val.val s = -b.val.val s
    rw [ec,eb]
    exact map_neg _ _
  have sign : orientedEuler V O ℝ h t = -orientedEuler V O ℝ h t :=
    hc.symm.trans ((congrArg Submodule.Quotient.mk e).trans (congrArg Neg.neg hb))
  have hz : (2 : ℝ) • orientedEuler V O ℝ h t = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp sign
  exact (smul_eq_zero.mp hz).resolve_left (by norm_num)

theorem comparison_conditional.{u,v} (hc : ChernForm.resultType)
    (he : EulerForm.comparisonType.{u,v}) : comparisonType.{u,v} :=
  ⟨hc, Induced.complex, pontryagin hc, Pfaffian.Results.normalization, he, oddEuler⟩

end JointTopology.Bundles.NormalizedForms

section
universe manual_level0 manual_level1
theorem _root_.«JointTopology».«Bundles».«NormalizedForms».«comparison» : _root_.«JointTopology».«Bundles».«NormalizedForms».«comparisonType».{manual_level0, manual_level1} :=
  @_root_.«JointTopology».«Bundles».«NormalizedForms».«comparison_conditional».{manual_level0, manual_level1} (@_root_.«JointTopology».«Bundles».«ChernForm».«comparison») (@_root_.«JointTopology».«Bundles».«EulerForm».«comparison».{manual_level0, manual_level1})
end
