import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.C06_01
import Batteries.Tactic.OpenPrivate

open Filter SingleVariableAnalysis
open scoped Topology
namespace FourVolumes.AN01

open private interchange_on_filter real_scalar_complete from
  MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch12.InterchangeLimits

/-- The filter can be any approach in E, including a one-sided approach to a
point outside E. Only uniform convergence on one filter member is needed. -/
theorem boundary_limit_local :
  ∀ {E : Set ℝ} (L : Filter E) [L.NeBot] (F : ℕ → E → ℝ) (f : E → ℝ) (b : ℕ → ℝ),
    ∀ S : Set E, S ∈ L →
    RealUniformConverges (fun n (x : S) => F n x) (fun x => f x) →
    (∀ n, Tendsto (F n) L (𝓝 (b n))) →
    ∃ B, Tendsto b atTop (𝓝 B) ∧ Tendsto f L (𝓝 B) := by
  intro E L _ F f b S hS hu hb
  have h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      ∀ᶠ x in L, dist (F n x) (f x) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    filter_upwards [hS] with x hx
    rw [Real.dist_eq]
    exact hN n hn ⟨x, hx⟩
  obtain ⟨B, hB, hf, _⟩ := interchange_on_filter real_scalar_complete L F f b h hb
  exact ⟨B, hB, hf⟩

theorem boundary_limit :
  ∀ {E : Set ℝ} (L : Filter E) [L.NeBot] (F : ℕ → E → ℝ) (f : E → ℝ) (b : ℕ → ℝ),
    RealUniformConverges F f →
    (∀ n, Tendsto (F n) L (𝓝 (b n))) →
    ∃ B, Tendsto b atTop (𝓝 B) ∧ Tendsto f L (𝓝 B) := by
  intro E L _ F f b hu hb
  refine boundary_limit_local L F f b Set.univ univ_mem ?_ hb
  intro ε hε
  obtain ⟨N, hN⟩ := hu ε hε
  exact ⟨N, fun n hn x => hN n hn x.val⟩

theorem uniform_limit_continuousAt :
  ∀ {E : Set ℝ} (c : E) (F : ℕ → E → ℝ) (f : E → ℝ),
    RealUniformConverges F f → (∀ n, ContinuousAt (F n) c) →
    Tendsto (fun n => F n c) atTop (𝓝 (f c)) ∧ ContinuousAt f c := by
  intro E c F f hu hc
  have hp : Tendsto (fun n => F n c) atTop (𝓝 (f c)) :=
    ((realUniformConverges_iff F f).mp hu).tendsto_at c
  obtain ⟨B, hB, hf⟩ := boundary_limit (𝓝 c) F f (fun n => F n c) hu hc
  obtain rfl := tendsto_nhds_unique hB hp
  exact ⟨hp, hf⟩

theorem continuousAt_isolated :
  ∀ {E : Set ℝ} (c : E) (f : E → ℝ), ({c} : Set E) ∈ 𝓝 c → ContinuousAt f c := by
  intro E c f h
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  filter_upwards [h] with x hx
  rw [Set.mem_singleton_iff.mp hx, dist_self]
  exact hε

end FourVolumes.AN01
