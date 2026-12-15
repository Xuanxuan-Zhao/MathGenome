import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HMorse
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.CoarseInverse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HInvariance
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Positivity

/-! Quasi-isometric invariance of hyperbolicity. -/

open Set unitInterval

namespace Geo05

universe u v

open SegmentSpec (arcParameter arcStart arcEnd)
open private unitParameter arcParameter_unitParameter from MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Segments

private theorem hausdorffEDist_image_segment_le {X : Type u} {Y : Type v}
    [MetricSpace X] [MetricSpace Y] {f : X → Y} {x y : X}
    {lam ε M : ℝ}
    (hf : IsQuasiIsometricEmbeddingWith lam ε f)
    (hM : ∀ {a b : ℝ} (hab : a ≤ b) (q : Icc a b → Y),
      IsQuasiIsometricEmbeddingWith lam ε q →
      ∀ γ : GeodesicSegment (q ⟨a, le_rfl, hab⟩) (q ⟨b, hab, le_rfl⟩),
        Metric.hausdorffEDist (range q) (range (fun s : I => γ.val s)) ≤ ENNReal.ofReal M)
    (p : GeodesicSegment x y) (γ : GeodesicSegment (f x) (f y)) :
    Metric.hausdorffEDist (f '' range (fun t : I => p.val t)) (range (fun t : I => γ.val t))
      ≤ ENNReal.ofReal M := by
  obtain ⟨e, he⟩ := segment_equiv x y
  let s := e.symm p
  let q := f ∘ s.val
  have hqs : q (arcStart x y) = f x := congrArg f s.property.2.1
  have hqt : q (arcEnd x y) = f y := congrArg f s.property.2.2
  have hq : IsQuasiIsometricEmbeddingWith lam ε q := by
    refine ⟨hf.1, hf.2.1, fun r t => ?_⟩
    simpa only [q, Function.comp_apply, s.property.1.dist_eq] using hf.2.2 (s.val r) (s.val t)
  have hArc : Function.Surjective (arcParameter x y) :=
    fun r => ⟨unitParameter r, arcParameter_unitParameter r⟩
  have hrange : range q = f '' range (fun t : I => p.val t) := by
    have hEval (t : I) : s.val (arcParameter x y t) = p.val t := by
      rw [← he s t]
      exact congrArg (fun p : GeodesicSegment x y => p.val t) (e.apply_symm_apply p)
    have hReparam : q ∘ arcParameter x y = fun t : I => f (p.val t) :=
      funext fun t => congrArg f (hEval t)
    rw [← hArc.range_comp q, hReparam, range_comp']
  rw [← hrange]
  revert γ
  rw [← hqs, ← hqt]
  exact hM dist_nonneg q hq

private theorem exists_dist_lt_of_hausdorffEDist_le {Y : Type*} [MetricSpace Y]
    {s t : Set Y} {p : Y} {M R : ℝ} (hp : p ∈ s) (h : Metric.hausdorffEDist s t ≤ ENNReal.ofReal M)
    (hM : 0 ≤ M) (hR : M < R) : ∃ q ∈ t, dist p q < R := by
  have hRpos := hM.trans_lt hR
  obtain ⟨q, hq, hd⟩ := Metric.exists_edist_lt_of_hausdorffEDist_lt hp
    (h.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hRpos).2 hR))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hRpos] at hd
  exact ⟨q, hq, hd⟩

theorem uniformlySlim_of_quasiIsometricEmbeddingWith :
    HInvarianceSpec.uniformlySlim_of_quasiIsometricEmbeddingWith.{u, v} := by
  classical
  intro δ lam ε hδ hlam hε
  obtain ⟨M, hM, hMorse⟩ := morse_stability.{v} δ lam ε hδ hlam hε
  let R := M + 1
  have hMR : M < R := lt_add_one M
  have hR : 0 ≤ R := hM.trans hMR.le
  have hC : 0 ≤ lam * (2 * R + δ + ε) := by positivity
  refine ⟨R, hR, ?_⟩
  intro X Y _ _ f hgeo hslim hf
  refine ⟨hC, fun T => ⟨hC, ?_⟩⟩
  have hexists := geodesic_iff_normalized.mp hgeo
  let U : GeodesicTriangle Y :=
    ⟨fun i => f (T.v i), fun i => Classical.choice (hexists (f (T.v i)) (f (T.v (i + 1))))⟩
  have hSides (i : Fin 3) :
      Metric.hausdorffEDist (f '' triangleSide T i) (triangleSide U i) ≤ ENNReal.ofReal M :=
    hausdorffEDist_image_segment_le hf (hMorse hgeo hslim) (T.side i) (U.side i)
  intro i p hp
  obtain ⟨a, ha, hpa⟩ := exists_dist_lt_of_hausdorffEDist_le
    (mem_image_of_mem f hp) (hSides i) hM hMR
  obtain ⟨b, hb, hab⟩ := (hslim.2 U).2 i a ha
  obtain ⟨j, hj⟩ := mem_iUnion.mp hb
  have hReverse : Metric.hausdorffEDist (triangleSide U j.val) (f '' triangleSide T j.val)
      ≤ ENNReal.ofReal M := by
    rw [Metric.hausdorffEDist_comm]
    exact hSides j.val
  obtain ⟨_, ⟨q, hq, rfl⟩, hbq⟩ := exists_dist_lt_of_hausdorffEDist_le hj hReverse hM hMR
  refine ⟨q, mem_iUnion.mpr ⟨j, hq⟩, ?_⟩
  have hImage : dist (f p) (f q) ≤ 2 * R + δ := by
    linarith only [dist_triangle (f p) a (f q), dist_triangle a b (f q), hpa, hab, hbq]
  have hLower := (hf.2.2 p q).1
  have hLamPos := zero_lt_one.trans_le hlam
  rw [← div_eq_inv_mul] at hLower
  rw [mul_comm lam, ← div_le_iff₀ hLamPos]
  linarith only [hImage, hLower]

theorem hyperbolic_of_quasiIsometricEmbedding :
    HInvarianceSpec.hyperbolic_of_quasiIsometricEmbedding.{u, v} := by
  intro X Y _ _ f hx hf hy
  obtain ⟨hyGeo, δ, hδ⟩ := hy
  obtain ⟨lam, ε, hEmbed⟩ := hf
  obtain ⟨M, _, hM⟩ :=
    uniformlySlim_of_quasiIsometricEmbeddingWith.{u, v} δ lam ε hδ.1 hEmbed.1 hEmbed.2.1
  exact ⟨hx, lam * (2 * M + δ + ε), hM hyGeo hδ hEmbed⟩

theorem hyperbolic_iff_of_quasiIsometry :
    HInvarianceSpec.hyperbolic_iff_of_quasiIsometry.{u, v} := by
  classical
  intro X Y _ _ f hx hy hf
  refine ⟨?_, hyperbolic_of_quasiIsometricEmbedding hx hf.1⟩
  intro hX
  obtain ⟨D, hD⟩ := isCoarselySurjective_iff.mp hf.2
  by_cases hY : Nonempty Y
  · let : Nonempty Y := hY
    let : Nonempty X := hY.elim fun y => (hD y).elim fun x _ => ⟨x⟩
    obtain ⟨lam, ε, hEmbed⟩ := hf.1
    obtain ⟨g, hg, _⟩ := exists_quasiInverse hEmbed hD
    exact hyperbolic_of_quasiIsometricEmbedding hy hg.1 hX
  · exact ⟨hy, 0, le_rfl, fun T => (hY ⟨T.v 0⟩).elim⟩

end Geo05
