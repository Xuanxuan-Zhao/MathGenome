import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.RademacherPart
import MathGenome.Internal.FourierSobolev.P102.U4.Rademacher

open MeasureTheory TopologicalSpace P102.U4
open scoped NNReal Topology ContDiff

namespace A056

/-- Local Rademacher theorem with the weak derivative in standard coordinates. -/
theorem rademacherPart :
  ∀ {d q : ℕ} {U : Set (E d)} (hU : IsOpen U) {f : E d → E q},
    LocallyLipschitzOn U f →
    (∀ᵐ x ∂volume.restrict U, DifferentiableAt ℝ f x) ∧
    (∀ (i : Fin q) (j : Fin d),
      LocallyIntegrableOn (fun x => f x i) U volume ∧
      LocallyIntegrableOn
        (fun x => fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) i) U volume ∧
      ∀ φ : TestFunction (⟨U, hU⟩ : Opens (E d)) ℝ ⊤,
        (∫ x in U, fderiv ℝ f x (EuclideanSpace.basisFun (Fin d) ℝ j) i * φ x) =
          -(∫ x in U, f x i * fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j))) ∧
    (∀ (x : E d) (V : Set (E d)) (L : ℝ≥0), V ∈ 𝓝 x →
      LipschitzOnWith L f V → ‖fderiv ℝ f x‖ ≤ L) := by
  intro d q U hU f hf
  let Ω : Opens (E d) := ⟨U, hU⟩
  refine ⟨ae_differentiableAt_of_locallyLipschitzOn (U := Ω) hf, ?_,
    fun _ _ _ hV hL => norm_fderiv_le_of_lipschitzOn ℝ hV hL⟩
  intro i j
  let entry : (E d →L[ℝ] E q) →L[ℝ] ℝ :=
    (EuclideanSpace.proj i : E q →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ (E q) (coordinateVector d j))
  have hu : LocallyIntegrableOn (fun x => f x i) Ω volume :=
    (locallyLipschitzOn_component (U := Ω) hf i).continuousOn.locallyIntegrableOn hU.measurableSet
  have hv : LocallyIntegrableOn (fun x => fderiv ℝ f x (coordinateVector d j) i) Ω volume :=
    entry.locallyIntegrableOn_comp (fderiv_locallyIntegrableOn (U := Ω) hf)
  refine ⟨hu, hv, ?_⟩
  intro φ
  -- The existence of a column already implies positive source dimension.
  have hw := acl_converse d (Nat.zero_lt_of_lt j.isLt) ℝ Ω j _ _ hu hv
    (component_has_acl_representative (U := Ω) hf i j)
  have hp := congrArg (fun T : DistributionSpace ℝ Ω => T φ) hw.symm
  change regularDistribution Ω _ φ = distributionPartial {j} (regularDistribution Ω _) φ at hp
  rw [regular_pairing d ℝ Ω _ hv] at hp
  have hs (T : DistributionSpace ℝ Ω) :
      distributionPartial {j} T φ = -T (testPartialWord Ω [j] φ) := by
    simp [distributionPartial]
  rw [hs, regular_pairing d ℝ Ω _ hu, testPartialWord_coe] at hp
  exact hp

end A056
