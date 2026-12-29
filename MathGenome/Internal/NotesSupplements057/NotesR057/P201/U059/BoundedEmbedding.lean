import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.BoundedEmbedding
import MathGenome.Internal.LinearPDE.P201.Elliptic.NonsymmetricResolvent
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SupportedCompactness
import MathGenome.Internal.FunctionalAnalysis.ExpandedFA.Sobolev.KolmogorovRiesz

open MeasureTheory P201 P102.Sobolev
open P102.U4 (sobolevUnderlying lpZeroExtension lpZeroExtension_ae sobolevZeroExtensionLI)
open ExpandedFA.Sobolev (lpRestrict lpRestrict_lipschitz lpRestrict_representative)

namespace NotesR057.P201.U059

set_option maxHeartbeats 1000000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

/-- R057-P2-01-059. The complex inclusion is compact without boundary regularity. -/
theorem boundedEmbedding : Specs.NotesR057.P201.U059.boundedEmbedding := by
  intro m Ω hb
  refine ⟨P201.Elliptic.Nonsymmetric.sobolev_injective ℂ Ω,
    P201.Elliptic.Nonsymmetric.sobolev_denseRange ℂ Ω, ?_⟩
  let J := hZeroUnderlying (𝕜 := ℂ) Ω
  let B := (Ω : Set (Space (m + 1)))
  -- Change the finite product norm and restrict the codomain to the test closure.
  let T := (hToW ℂ Ω 1).toContinuousLinearMap.comp (P201Specs.hZeroSubmodule ℂ Ω).subtypeL
  let E : H10 ℂ Ω →L[ℂ] WholeSobolev (m + 1) ℂ 2 :=
    (sobolevZeroExtensionLI Ω 1 2).toContinuousLinearMap.comp
      (T.codRestrict (P102.U4.sobolevZeroSubmodule ℂ Ω 1 2)
        (fun u => (hZeroClosureBridge ℂ Ω).le u.property))
  have hrep (u : H10 ℂ Ω) :
      (wholeLp (sobolevUnderlying (E u)) : Space (m + 1) → ℂ) =ᵐ[volume]
        B.indicator (J u) :=
    (wholeLp_ae (sobolevUnderlying (E u))).trans (lpZeroExtension_ae Ω 2 (J u))
  let A := Metric.ball (0 : H10 ℂ Ω) 1
  have hc := supported_compactness (Nat.succ_pos m) 2 (by norm_num) (E '' A)
    (E.lipschitzWith.isBounded_image Metric.isBounded_ball) B hb (by
      rintro _ ⟨u, _, rfl⟩
      filter_upwards [hrep u] with x hx hxB
      exact hx.trans (Set.indicator_of_notMem hxB _))
  let R := lpRestrict (E := ℂ) 2 volume B
  have hR : Continuous R := (lpRestrict_lipschitz _).continuous
  have hres (u : H10 ℂ Ω) : R (wholeLp (sobolevUnderlying (E u))) = J u := by
    apply MeasureTheory.Lp.ext
    filter_upwards [lpRestrict_representative B (wholeLp (sobolevUnderlying (E u))),
      ae_restrict_of_ae (hrep u), ae_restrict_mem Ω.isOpen.measurableSet] with x hx hy hxB
    exact hx.trans (hy.trans (Set.indicator_of_mem hxB _))
  refine ⟨_, hc.image hR, Filter.mem_of_superset (Metric.ball_mem_nhds _ zero_lt_one) ?_⟩
  intro u hu
  exact ⟨_, subset_closure ⟨E u, ⟨u, hu, rfl⟩, rfl⟩, hres u⟩

end NotesR057.P201.U059
