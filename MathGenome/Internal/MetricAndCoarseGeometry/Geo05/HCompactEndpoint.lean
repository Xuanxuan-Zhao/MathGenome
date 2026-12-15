import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HClosedEndpoint
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HCompactPaths
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HClosedQuotient
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HCompactEndpoint

/-! Compactness and sequential convergence of the pointed endpoint quotient. -/

namespace Geo05.EndpointSpace

open Filter Set Topology TopologicalSpace

universe u

variable {X : Type u} [MetricSpace X] [ProperSpace X] {o : X} {τ : ℝ}

/-- The quotient of the compact stopped-path space by endpoint equality
is compact, Hausdorff and metrizable. -/
theorem compactHausdorffMetrizable (o : X) {τ : ℝ} (hG : Geodesic X)
    (hτ : UniformTripodFiberBound X τ) :
    CompactSpace (EndpointSpace o) ∧ T2Space (EndpointSpace o) ∧
      MetrizableSpace (EndpointSpace o) := by
  let _ : CompactSpace (StoppedPath o) := StoppedPath.compactSpace o
  let _ : MetrizableSpace (StoppedPath o) := StoppedPath.metrizableSpace o
  exact closedQuotient endpoint (endpoint_isQuotientMap hG) (isClosed_endpointRelation hG hτ)

/-- A sequence converges to an endpoint class if and only if each convergent
subsequence of the chosen representatives has its limit in that class. -/
theorem tendsto_iff_subsequence_endpoints (hG : Geodesic X) (hτ : UniformTripodFiberBound X τ)
    (x : ℕ → EndpointSpace o) (c : EndpointSpace o) (p : ℕ → StoppedPath o)
    (hp : ∀ n, endpoint (p n) = x n) :
    Tendsto x atTop (𝓝 c) ↔
      ∀ (φ : ℕ → ℕ) (q : StoppedPath o), StrictMono φ →
        Tendsto (p ∘ φ) atTop (𝓝 q) → endpoint q = c := by
  let _ : CompactSpace (StoppedPath o) := StoppedPath.compactSpace o
  let _ : MetrizableSpace (StoppedPath o) := StoppedPath.metrizableSpace o
  let _ : T2Space (EndpointSpace o) := (compactHausdorffMetrizable o hG hτ).2.1
  have hπ : Continuous (endpoint (o := o)) := (endpoint_isQuotientMap hG).continuous
  constructor
  · intro hx φ q hφ hq
    have hq' : Tendsto (x ∘ φ) atTop (𝓝 (endpoint q)) := by
      simpa only [Function.comp_def, hp] using (hπ.tendsto q).comp hq
    exact tendsto_nhds_unique hq' (hx.comp hφ.tendsto_atTop)
  · intro hlim
    refine tendsto_def.mpr fun U hU => ?_
    obtain ⟨V, hVU, hV, hcV⟩ := mem_nhds_iff.mp hU
    suffices h : ∀ᶠ n in atTop, x n ∈ V from h.mono fun _ hn => hVU hn
    by_contra h
    have hclosed : IsClosed (endpoint (o := o) ⁻¹' Vᶜ) :=
      hV.isClosed_compl.preimage hπ
    have hfreq : ∃ᶠ n in atTop, p n ∈ endpoint (o := o) ⁻¹' Vᶜ := by
      simpa only [mem_preimage, mem_compl_iff, hp] using (not_eventually.mp h)
    obtain ⟨q, hqout, φ, hφ, hq⟩ := hclosed.isCompact.tendsto_subseq' hfreq
    have hqnot : endpoint q ∉ V := hqout
    exact hqnot ((hlim φ q hφ hq).symm ▸ hcV)

end Geo05.EndpointSpace
