import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.C03_OBSTRUCTIONS
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C03_BASIS
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.P1.UnconditionalReflexivity

open ExpandedFA.P1 EquivalentBases.Spec
namespace JointAnalysis.AN08.Obstructions
universe u v

private theorem unconditional {𝕜 : Type u} {E : Type v} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {e : ℕ → E}
    (hu : Bases.IsUnconditionalBasis (𝕜 := 𝕜) e) :
    C15Unconditional.Spec.IsUnconditionalSchauderBasisValue 𝕜 E e := by
  obtain ⟨h, hnet⟩ := hu
  have ordered (x : E) (a : ℕ → 𝕜) :=
    C01Banach.hasSequentialSum_iff E (fun n => a n • e n) x
  refine ⟨⟨h.1, ?_⟩, ?_⟩
  · intro x
    refine ⟨C15Basis.rawCoordinates h x,
      (ordered x _).mpr (C15Basis.rawCoordinates_tendsto h x), ?_⟩
    intro a ha
    exact C15Basis.rawCoordinates_unique h x a ((ordered x a).mp ha)
  · intro x a ha
    rw [C15Basis.rawCoordinates_unique h x a ((ordered x a).mp ha)]
    exact ⟨x, hnet x⟩

theorem basis : Spec.basis.{u,v} := by
  intro 𝕜 E _ _ _ _ e h
  have hu := unconditional (𝕜 := 𝕜) (e := e) h
  obtain ⟨b, hb, hs, hc, hr⟩ :=
    UnconditionalReflexivity.unconditional_basis_characterization hu
  rw [hb] at hc
  exact ⟨b, hb, hs, (DualBases.dual_bases b).2.1.symm.trans hs, hc, hr⟩

theorem onClosedSpan : Spec.onClosedSpan.{u,v} := by
  intro 𝕜 E _ _ _ _ e
  exact basis (𝕜 := 𝕜) (e := spanVector (𝕜 := 𝕜) e)

end JointAnalysis.AN08.Obstructions
