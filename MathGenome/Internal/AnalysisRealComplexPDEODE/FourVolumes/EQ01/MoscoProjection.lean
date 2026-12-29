import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.MoscoProjection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

open Filter Topology InnerProductSpace
open scoped ComplexConjugate
namespace FourVolumes.EQ01
variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private theorem weakSubsequence (u : ℕ → H) (R : ℝ) (hu : ∀ n, ‖u n‖ ≤ R) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ w : H,
      ∀ f : H →L[𝕜] 𝕜, Tendsto (fun n => f (u (s n))) atTop (𝓝 (f w)) := by
  let S := Submodule.span 𝕜 (Set.range u)
  let K := S.topologicalClosure
  let : CompleteSpace K := S.isClosed_topologicalClosure.completeSpace_coe
  let : TopologicalSpace.SeparableSpace K :=
    ((Set.countable_range u).isSeparable.span (R := 𝕜)).closure.separableSpace
  let v : ℕ → K := fun n =>
    ⟨u n, S.le_topologicalClosure (Submodule.subset_span (Set.mem_range_self n))⟩
  let d : ℕ → WeakDual 𝕜 K := fun n => StrongDual.toWeakDual (toDual 𝕜 K (v n))
  have hd : ∀ n, d n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual 𝕜 K) R := by
    intro n
    change toDual 𝕜 K (v n) ∈ Metric.closedBall (0 : StrongDual 𝕜 K) R
    rw [Metric.mem_closedBall, dist_zero_right, LinearIsometryEquiv.norm_map]
    exact hu n
  obtain ⟨a, -, s, hs, ha⟩ := WeakDual.isSeqCompact_closedBall 𝕜 K 0 R hd
  let w := (toDual 𝕜 K).symm (WeakDual.toStrongDual a)
  refine ⟨s, hs, w, ?_⟩
  intro f
  let y := (toDual 𝕜 K).symm (f.comp K.subtypeL)
  have h : Tendsto (fun n => inner 𝕜 (v (s n)) y) atTop (𝓝 (inner 𝕜 w y)) := by
    unfold w
    rw [toDual_symm_apply]
    exact ((WeakDual.eval_continuous y).tendsto a).comp ha
  have h' := (RCLike.continuous_conj.tendsto _).comp h
  simp only [Function.comp_def, inner_conj_symm, y, toDual_symm_apply] at h'
  exact h'

/-- Strong convergence of projections under the two Mosco conditions. -/
theorem moscoProjection (V : ℕ → Submodule 𝕜 H) (W : Submodule 𝕜 H)
    [∀ n, CompleteSpace (V n)] [CompleteSpace W]
    (recover : ∀ w ∈ W, ∃ u : ℕ → H, (∀ n, u n ∈ V n) ∧ Tendsto u atTop (𝓝 w))
    (closed : ∀ (s : ℕ → ℕ), StrictMono s → ∀ (u : ℕ → H), (∀ n, u n ∈ V (s n)) →
      ∀ w : H, (∀ f : H →L[𝕜] 𝕜, Tendsto (fun n => f (u n)) atTop (𝓝 (f w))) → w ∈ W)
    (x : H) : Tendsto (fun n => (V n).starProjection x) atTop (𝓝 (W.starProjection x)) := by
  let p := W.starProjection x
  let r := x - p
  obtain ⟨u, hu, hlim⟩ := recover p (W.starProjection_apply_mem x)
  have hp : Tendsto (fun n => (V n).starProjection p) atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero] at hlim ⊢
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => dist_nonneg) ?_
    intro n
    change dist ((V n).starProjection p) p ≤ dist (u n) p
    rw [dist_comm, (V n).dist_starProjection_eq_infDist, dist_comm (u n)]
    exact Metric.infDist_le_dist_of_mem (hu n)
  -- On the orthogonal complement the squared projection norm is a
  -- fixed continuous linear test (followed by taking real parts).
  have hr : Tendsto (fun n => (V n).starProjection r) atTop (𝓝 0) := by
    apply tendsto_of_subseq_tendsto
    intro a ha
    obtain ⟨b, -, hb⟩ := strictMono_subseq_of_tendsto_atTop ha
    let z := fun n => (V (a (b n))).starProjection r
    obtain ⟨c, hc, w, hw⟩ := weakSubsequence (𝕜 := 𝕜) z ‖r‖
      (fun n => (V (a (b n))).norm_starProjection_apply_le r)
    have hmem := closed ((a ∘ b) ∘ c) (hb.comp hc) (z ∘ c)
      (fun n => (V (a (b (c n)))).starProjection_apply_mem r) w hw
    have ht : Tendsto (fun n => inner 𝕜 r (z (c n))) atTop (𝓝 (inner 𝕜 r w)) :=
      hw (innerSL 𝕜 r)
    rw [show inner 𝕜 r w = 0 from Submodule.starProjection_inner_eq_zero x w hmem] at ht
    have he (n : ℕ) : RCLike.re (inner 𝕜 r (z n)) = ‖z n‖ ^ 2 := by
      rw [← RCLike.conj_re, inner_conj_symm]
      exact (V (a (b n))).re_inner_starProjection_eq_normSq r
    have hsq := (RCLike.continuous_re.tendsto _).comp ht
    simp only [Function.comp_def, he, map_zero] at hsq
    refine ⟨b ∘ c, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using! hsq.sqrt
  simpa only [← map_add, show p + r = x by simp [r], add_zero] using hp.add hr

end FourVolumes.EQ01
