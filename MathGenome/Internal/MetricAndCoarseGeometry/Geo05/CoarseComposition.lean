import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Coarse
import Mathlib.Tactic.Ring

open Filter
open scoped NNReal

namespace Geo05

universe u v w

/-- The lower and upper controls of the composite are the corresponding
composites of the controls for its factors. -/
theorem IsCoarseEmbedding.comp
    {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsCoarseEmbedding g) (hf : IsCoarseEmbedding f) :
    IsCoarseEmbedding (g ∘ f) := by
  obtain ⟨lf, uf, hlf, huf, hlf_top, hf_dist⟩ := hf
  obtain ⟨lg, ug, hlg, hug, hlg_top, hg_dist⟩ := hg
  refine ⟨lg ∘ lf, ug ∘ uf, hlg.comp hlf, hug.comp huf, hlg_top.comp hlf_top, ?_⟩
  intro x x'
  exact ⟨(hlg (hf_dist x x').1).trans (hg_dist (f x) (f x')).1,
    (hg_dist (f x) (f x')).2.trans (hug (hf_dist x x').2)⟩

private theorem coarselySurjective_comp
    {X : Type u} {Y : Type v} {Z : Type w} [MetricSpace Y] [MetricSpace Z]
    {f : X → Y} {g : Y → Z} (hg : IsCoarseEmbedding g)
    (hg_surj : IsCoarselySurjective g) (hf_surj : IsCoarselySurjective f) :
    IsCoarselySurjective (g ∘ f) := by
  obtain ⟨_, upper, _, h_upper, _, hg_dist⟩ := hg
  obtain ⟨Df, hf_dense⟩ := isCoarselySurjective_iff.mp hf_surj
  obtain ⟨Dg, hg_dense⟩ := isCoarselySurjective_iff.mp hg_surj
  refine isCoarselySurjective_iff.mpr ⟨upper Df + Dg, ?_⟩
  intro z
  obtain ⟨y, hy⟩ := hg_dense z
  obtain ⟨x, hx⟩ := hf_dense y
  have hx_nn : nndist (f x) y ≤ Df := hx
  have h_image : dist (g (f x)) (g y) ≤ (upper Df : ℝ) :=
    (hg_dist (f x) y).2.trans (h_upper hx_nn)
  exact ⟨x, (dist_triangle (g (f x)) (g y) z).trans (add_le_add h_image hy)⟩

theorem IsCoarseEquivalence.comp
    {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsCoarseEquivalence g) (hf : IsCoarseEquivalence f) :
    IsCoarseEquivalence (g ∘ f) :=
  ⟨IsCoarseEmbedding.comp hg.1 hf.1, coarselySurjective_comp hg.1 hg.2 hf.2⟩

/-- The positive part of the lower affine bound is a divergent nonnegative
control. Its value reaches any radius r once the input reaches λ(r + ε). -/
theorem IsQuasiIsometricEmbedding.isCoarseEmbedding
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] [Nonempty X] [Nonempty Y]
    {f : X → Y}
    (hf : IsQuasiIsometricEmbedding f) : IsCoarseEmbedding f := by
  obtain ⟨lam, ε, hlam, hε, h_dist⟩ := hf
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam
  let lower (s : ℝ≥0) : ℝ≥0 := (lam⁻¹ * (s : ℝ) - ε).toNNReal
  let upper (s : ℝ≥0) : ℝ≥0 := (lam * (s : ℝ) + ε).toNNReal
  refine ⟨lower, upper, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    have hst_real : (s : ℝ) ≤ (t : ℝ) := hst
    exact Real.toNNReal_mono
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hst_real (inv_nonneg.mpr hlam_pos.le)) ε)
  · intro s t hst
    have hst_real : (s : ℝ) ≤ (t : ℝ) := hst
    exact Real.toNNReal_mono (add_le_add (mul_le_mul_of_nonneg_left hst_real hlam_pos.le) le_rfl)
  · refine tendsto_atTop.2 fun r => ?_
    refine (eventually_ge_atTop (((r : ℝ) + ε) * lam).toNNReal).mono fun s hs => ?_
    have hthreshold : ((r : ℝ) + ε) * lam ≤ (s : ℝ) :=
      (Real.le_coe_toNNReal _).trans (show (_ : ℝ) ≤ (s : ℝ) from hs)
    have hscaled := mul_le_mul_of_nonneg_left hthreshold (inv_nonneg.mpr hlam_pos.le)
    rw [mul_comm ((r : ℝ) + ε) lam, inv_mul_cancel_left₀ hlam_pos.ne'] at hscaled
    exact NNReal.le_toNNReal_of_coe_le (le_sub_iff_add_le.mpr hscaled)
  · intro x x'
    exact ⟨Real.toNNReal_le_iff_le_coe.mpr (h_dist x x').1,
      NNReal.le_toNNReal_of_coe_le (h_dist x x').2⟩

theorem IsQuasiIsometricEmbedding.comp
    {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsQuasiIsometricEmbedding g) (hf : IsQuasiIsometricEmbedding f) :
    IsQuasiIsometricEmbedding (g ∘ f) := by
  obtain ⟨a, e, ha, he, hf_dist⟩ := hf
  obtain ⟨b, d, hb, hd, hg_dist⟩ := hg
  have hb_nonneg : 0 ≤ b := zero_le_one.trans hb
  have hb_inv_nonneg : 0 ≤ b⁻¹ := inv_nonneg.mpr hb_nonneg
  have hb_inv_le : b⁻¹ ≤ b := (inv_le_one_of_one_le₀ hb).trans hb
  refine ⟨b * a, b * e + d, one_le_mul_of_one_le_of_one_le hb ha,
    add_nonneg (mul_nonneg hb_nonneg he) hd, ?_⟩
  intro x x'
  obtain ⟨hf_lower, hf_upper⟩ := hf_dist x x'
  obtain ⟨hg_lower, hg_upper⟩ := hg_dist (f x) (f x')
  constructor
  · calc
      (b * a)⁻¹ * dist x x' - (b * e + d) ≤ b⁻¹ * (a⁻¹ * dist x x' - e) - d := by
        rw [mul_inv_rev, mul_comm a⁻¹ b⁻¹, mul_assoc, mul_sub, sub_sub]
        exact sub_le_sub_left (add_le_add (mul_le_mul_of_nonneg_right hb_inv_le he) le_rfl) _
      _ ≤ b⁻¹ * dist (f x) (f x') - d :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hf_lower hb_inv_nonneg) d
      _ ≤ dist (g (f x)) (g (f x')) := hg_lower
  · calc
      dist (g (f x)) (g (f x')) ≤ b * dist (f x) (f x') + d := hg_upper
      _ ≤ b * (a * dist x x' + e) + d :=
        add_le_add (mul_le_mul_of_nonneg_left hf_upper hb_nonneg) le_rfl
      _ = (b * a) * dist x x' + (b * e + d) := by ring

theorem IsQuasiIsometry.comp
    {X : Type u} {Y : Type v} {Z : Type w}
    [MetricSpace X] [MetricSpace Y] [MetricSpace Z] [Nonempty X] [Nonempty Y] [Nonempty Z]
    {f : X → Y} {g : Y → Z}
    (hg : IsQuasiIsometry g) (hf : IsQuasiIsometry f) :
    IsQuasiIsometry (g ∘ f) :=
  ⟨IsQuasiIsometricEmbedding.comp hg.1 hf.1,
    coarselySurjective_comp (IsQuasiIsometricEmbedding.isCoarseEmbedding hg.1) hg.2 hf.2⟩

end Geo05
