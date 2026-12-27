import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN07.C04_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.C04_03
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.GeneralBipolar

namespace JointAnalysis.AN07.C04_04

open ExpandedFA.P1 C12DualPairSpec
universe u v w

theorem bipolar : Spec.bipolar.{u,v,w} := GeneralBipolar.bipolar_theorem

theorem doubleAnnihilator : Spec.doubleAnnihilator.{u,v,w} :=
  GeneralBipolar.double_annihilator

private theorem addGroup (𝕜 : Type u) (E : Type v) [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul 𝕜 E] : IsTopologicalAddGroup E where
  continuous_neg := by
    have h : Continuous (fun x : E => (-1 : 𝕜) • x) := continuous_const.smul continuous_id
    simp only [neg_one_smul] at h
    exact h

theorem compatible : Spec.compatible.{u,v,w} := by
  intro 𝕜 E F _ _ _ _ _ B hF hE t ha hs hc hd
  let := Module.restrictScalars ℝ 𝕜 E
  let := IsScalarTower.restrictScalars ℝ 𝕜 E
  obtain ⟨htw, hcw, haw, hsw, _, hdw, _⟩ :=
    (C04_03.weakDualPair.{u,v,w,0} 𝕜 E F B hF hE).1
  have ht : T2Space E := by
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.separatingRight_iff_flip_ker_eq_bot.mp hE)
    apply T2Space.of_injective_continuous (f := fun x y => B y x)
    · exact fun x z h => hinj (LinearMap.ext fun y => congrFun h y)
    · exact continuous_pi fun y => (hd (B y)).mpr ⟨y, rfl⟩
  refine compatible_convex_closed_sets 𝕜 E t (DualPairTopologyValue 𝕜 E F B)
    ⟨⟨addGroup 𝕜 E, hs⟩, hc⟩ ?_ ht htw ?_
  · let := DualPairTopologyValue 𝕜 E F B
    let := haw
    let := hsw
    exact ⟨⟨addGroup 𝕜 E, hsw⟩, hcw⟩
  · intro g
    rw [hd g, hdw g]
    have hinj := LinearMap.ker_eq_bot.mp (LinearMap.separatingLeft_iff_ker_eq_bot.mp hF)
    constructor
    · rintro ⟨y, hy⟩
      exact ⟨y, hy, fun z hz => hinj (hz.trans hy.symm)⟩
    · exact ExistsUnique.exists

end JointAnalysis.AN07.C04_04
