import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.TorusKernel
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_01
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_04
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_05
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_06
import Batteries.Tactic.OpenPrivate

open ExpandedFA.PartIV.Periodic JointAnalysis.AN07 JointAnalysis.AN07.TorusProductSpec
namespace JointAnalysis.AN11.TorusKernel

open private tensorLinear from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN07.D04_05

variable {a b : ℕ}

private theorem joint (B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ)
    (h : (∀ g, Continuous (fun f => B f g)) ∧ (∀ f, Continuous (B f))) :
    Continuous (fun z : Smooth ℂ a × Smooth ℂ b => B z.1 z.2) := by
  obtain ⟨ea, ma, pa⟩ := D04_04.smoothTopology a
  obtain ⟨eb, mb, pb⟩ := D04_04.smoothTopology b
  exact (D04_06.separateContinuity ea eb pa pb ma mb B h.1 h.2).2

theorem forms : Spec.Forms := by
  intro a b ha hb B sep
  obtain ⟨iffU, uniq⟩ := D04_05.schwartzKernel a b ha hb B
  constructor
  · constructor
    · intro h
      obtain ⟨U, hu⟩ := iffU.mp (joint B h)
      exact ⟨U, hu, fun V hv => uniq V U hv hu⟩
    · intro h
      have hj := iffU.mpr h.exists
      exact ⟨fun g => hj.comp (continuous_id.prodMk continuous_const),
        fun f => hj.comp (continuous_const.prodMk continuous_id)⟩
  · constructor
    · intro h
      let L : Smooth ℂ a →ₗ[ℂ] StrongDual ℂ (Smooth ℂ b) :=
        { toFun := fun f => ⟨B f, h.2 f⟩
          map_add' := by
            intro f g
            apply ContinuousLinearMap.coe_injective
            exact map_add B f g
          map_smul' := by
            intro c f
            apply ContinuousLinearMap.coe_injective
            exact map_smul B c f }
      have hc := ContinuousLinearMap.continuous_of_continuous_uncurry L (joint B h)
      refine ⟨⟨L, hc⟩, fun _ _ => rfl, ?_⟩
      intro A hA
      exact ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g => (hA f g).symm
    · rintro ⟨A, hA, _⟩
      constructor
      · intro g
        simp_rw [hA]
        exact (AN07.StrongDual.evaluation ℂ (Smooth ℂ b) g).comp A.continuous
      · intro f
        exact (A f).continuous.congr (fun g => (hA f g).symm)

theorem operators : Spec.Operators := by
  intro a b ha hb
  constructor
  · intro A
    let B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ :=
      (ContinuousLinearMap.coeLM ℂ).comp A.toLinearMap
    exact (forms a b ha hb B).1.mp
      ⟨fun g => (AN07.StrongDual.evaluation ℂ (Smooth ℂ b) g).comp A.continuous,
       fun f => (A f).continuous⟩
  · intro U
    let B : Smooth ℂ a →ₗ[ℂ] Smooth ℂ b →ₗ[ℂ] ℂ :=
      tensorLinear.compr₂ U.toLinearMap
    have h := (D04_05.schwartzKernel a b ha hb B).2
    obtain ⟨A, hA, _⟩ := (forms a b ha hb B).2.mp ((forms a b ha hb B).1.mpr
      ⟨U, fun _ _ => rfl, fun V hv => h V U hv (fun _ _ => rfl)⟩)
    refine ⟨A, fun f g => (hA f g).symm, ?_⟩
    intro C hC
    exact ContinuousLinearMap.ext fun f => ContinuousLinearMap.ext fun g =>
      (hC f g).trans (hA f g)

end JointAnalysis.AN11.TorusKernel
