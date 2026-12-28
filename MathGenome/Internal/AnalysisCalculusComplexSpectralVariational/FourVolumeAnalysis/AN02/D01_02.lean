import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.D01_02
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Differential.ImplicitFunction

open Set Filter
open scoped Topology ContDiff

namespace FourVolumeAnalysis.AN02

theorem implicit_function : Specs.FourVolumeAnalysis.AN02.implicit_function := by
  intro P X Y _ _ _ _ _ _ _ _ _ H p₀ b Ω hΩ hH hzero hB
  obtain ⟨B, hB⟩ := hB
  obtain ⟨U, hUΩ, hU, hbase⟩ := mem_nhds_iff.mp hΩ
  obtain ⟨W, V, φ, hW, hV, hp₀, hb, hsub, hφ₀, hmap, hφ, hgraph, hder, _, _, _⟩ :=
    ExpandedFA.Differential.ImplicitFunction.implicit_function ℝ P X Y U hU H
      (hH.mono hUΩ) p₀ b hbase hzero B hB.symm
  refine ⟨W, V, φ, hW, hV, hp₀, hb, hsub.trans hUΩ, hφ₀, hmap, hφ, hgraph,
    fun p hp => ⟨(hder p hp).1, (hder p hp).2.2⟩, ?_⟩
  -- On the smaller domain, local solutions agree with φ by germ uniqueness.
  intro k hk p hp
  have hsol (q : P) (hq : q ∈ W) : H (q, φ q) = 0 :=
    (hgraph q hq (φ q) (hmap hq)).mpr rfl
  obtain ⟨A, hA⟩ := (hder p hp).1
  obtain ⟨W', _, ψ, hW', _, hp', _, _, _, _, _, _, _, _, huniq, hreg⟩ :=
    ExpandedFA.Differential.ImplicitFunction.implicit_function ℝ P X Y (W ×ˢ V)
      (hW.prod hV) H (hH.mono (hsub.trans hUΩ)) p (φ p) ⟨hp, hmap hp⟩
      (hsol p hp) A hA.symm
  have heq : φ =ᶠ[𝓝 p] ψ :=
    huniq φ (hφ.continuousOn.continuousAt (hW.mem_nhds hp)) rfl
      (eventually_of_mem (hW.mem_nhds hp) hsol)
  exact ((hreg k hk).contDiffAt (hW'.mem_nhds hp') |>.congr_of_eventuallyEq heq).contDiffWithinAt

end FourVolumeAnalysis.AN02
