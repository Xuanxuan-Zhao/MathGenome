import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.KernelCompact
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicVolume
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCauchy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelComparison
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelData
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelLimit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelUniqueness
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace IndexGeometry.GEO12.KernelCompact
open RicciFlow Geometry
open private densityOf densityMeasure from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.ParabolicVolume
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ}

theorem volumes (h : Closed M) (g : ℝ → RiemannianMetric M) :
    Nonempty (∀ t, Volume (g t)) := by
  exact ⟨fun t => ⟨densityOf (g t), rfl, Classical.choice (densityMeasure h _)⟩⟩

variable {V : ∀ t, Volume (g t)} {u : ℝ → M → ℝ} {φ : M → ℝ} {C : ℝ}

lemma test_bound {t : ℝ} (hn : ∀ x, 0 ≤ u t x)
    (hm : (∫ x, u t x ∂(V t).measure.μ) = 1) (hf : ∀ x, ‖φ x‖ ≤ C) :
    ‖test V u φ t‖ ≤ C := by
  have hi := Integrable.of_integral_ne_zero (hm ▸ one_ne_zero : (∫ x, u t x ∂(V t).measure.μ) ≠ 0)
  apply le_trans (norm_integral_le_of_norm_le (hi.const_mul C) _)
  · rw [integral_const_mul, hm, mul_one]
  · exact Eventually.of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (hn x)]
      exact mul_le_mul_of_nonneg_right (hf x) (hn x)

lemma estimate_closed {J : Set ℝ} (hsub : Icc a b ⊆ J) (hab : a ≤ b)
    (hm : ∀ t ∈ J, (∀ x, 0 ≤ u t x) ∧ (∫ x, u t x ∂(V t).measure.μ) = 1)
    (hd : ∀ t ∈ J, HasDerivWithinAt (test V u φ)
      (-test V u (laplacian (g t) φ) t) J t)
    (hl : ∀ t ∈ Ico a b, ∀ x, ‖laplacian (g t) φ x‖ ≤ C) :
    ‖test V u φ b - test V u φ a‖ ≤ C * (b-a) := by
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t ht => (hd t (hsub ht)).mono hsub) ?_ b (right_mem_Icc.mpr hab)
  intro t ht
  obtain ⟨hn,h1⟩ := hm t (hsub (Ico_subset_Icc_self ht))
  rw [norm_neg]
  exact test_bound hn h1 (hl t ht)

lemma terminal_of_approximation {q : M} (hab : a < b)
    (w : ℕ → ℝ → M → ℝ)
    (hm : ∀ i t, t ∈ Icc a b → (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1)
    (hd : ∀ i t, t ∈ Icc a b → HasDerivWithinAt (test V (w i) φ)
      (-test V (w i) (laplacian (g t) φ) t) (Icc a b) t)
    (hl : ∀ t ∈ Ico a b, ∀ x, ‖laplacian (g t) φ x‖ ≤ C)
    (hb : Tendsto (fun i => test V (w i) φ b) atTop (𝓝 (φ q)))
    (ht : ∀ t ∈ Ico a b, Tendsto (fun i => test V (w i) φ t) atTop (𝓝 (test V u φ t))) :
    Tendsto (test V u φ) (𝓝[<] b) (𝓝 (φ q)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun t => C * (b-t)) (𝓝[<] b) (𝓝 0) by
      simpa using (tendsto_const_nhds (x := b) |>.sub
        (show Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds)).const_mul C)
  filter_upwards [Ico_mem_nhdsLT hab] with t h
  rw [norm_sub_rev]
  exact le_of_tendsto (hb.sub (ht t h)).norm (Eventually.of_forall fun i =>
    estimate_closed (Icc_subset_Icc_left h.1) h.2.le (hm i) (hd i)
      (fun s hs => hl s ⟨h.1.trans hs.1,hs.2⟩))

lemma moment_of_barrier {q : M} (hc : Closed M) (hk : Kernel V a b q u)
    (hf : ScalarOn M univ φ) (hz : φ q = 0) (hp : ∀ x, 0 ≤ φ x)
    (hdom : ∀ x, distance (g b) q x ^ 2 ≤ ENNReal.ofReal (φ x))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt (test V u φ)
      (-test V u (laplacian (g t) φ) t) (Ico a b) t)
    (hl : ∀ t ∈ Ico a b, ∀ x, ‖laplacian (g t) φ x‖ ≤ C)
    (t : ℝ) (ht : t ∈ Ico a b) :
    (∫⁻ x, distance (g b) q x ^ 2 * ENNReal.ofReal (u t x) ∂(V t).measure.μ) ≤
      ENNReal.ofReal (C * (b-t)) := by
  have lim := hk.2.2 φ hf
  rw [hz] at lim
  have bound : ‖0 - test V u φ t‖ ≤ C * (b-t) := by
    refine le_of_tendsto_of_tendsto (lim.sub tendsto_const_nhds).norm
      ((show Tendsto (fun t => t) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds).sub tendsto_const_nhds |>.const_mul C) ?_
    filter_upwards [Ico_mem_nhdsLT ht.2] with r hr
    exact estimate_closed (J := Ico a b) (a := t) (b := r) (fun s hs => ⟨ht.1.trans hs.1,hs.2.trans_lt hr.2⟩)
      hr.1 hk.2.1 hd (fun s hs => hl s ⟨ht.1.trans hs.1,hs.2.trans hr.2⟩)
  rw [zero_sub, norm_neg, Real.norm_eq_abs] at bound
  have hi := Integrable.of_integral_ne_zero ((hk.2.1 t ht).2.trans_ne one_ne_zero)
  have hcont : Continuous φ := continuousOn_univ.mp hf.continuousOn
  let : CompactSpace M := hc.1
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  have hi' := hi.bdd_mul hcont.aestronglyMeasurable
    (Eventually.of_forall fun x => hB x (mem_univ x))
  apply le_trans _ (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans bound))
  unfold test
  rw [ofReal_integral_eq_lintegral_ofReal hi' (Eventually.of_forall fun x =>
    mul_nonneg (hp x) ((hk.2.1 t ht).1 x))]
  apply lintegral_mono
  intro x
  dsimp only
  rw [ENNReal.ofReal_mul (hp x)]
  exact mul_le_mul_left (hdom x) _

lemma assemble_estimates {q : M} (hc : Closed M) (hk : Kernel V a b q u)
    (hd : ∀ f : M → ℝ, ScalarOn M univ f → ∀ t ∈ Ico a b,
      HasDerivWithinAt (test V u f) (-test V u (laplacian (g t) f) t) (Ico a b) t)
    (hl : ∀ f : M → ℝ, ScalarOn M univ f → ∃ L : ℝ,
      ∀ t ∈ Ico a b, ∀ x, ‖laplacian (g t) f x‖ ≤ L)
    (hb : ∃ f : M → ℝ, ScalarOn M univ f ∧ f q = 0 ∧ (∀ x, 0 ≤ f x) ∧
      ∀ x, distance (g b) q x ^ 2 ≤ ENNReal.ofReal (f x))
    (hs : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ ∀ t ∈ Ico a b, b-t ≤ δ →
      ∀ x, u t x ≤ A * (b-t)^(-(M.dim : ℝ)/2)) : Estimates V a b q u := by
  obtain ⟨f,hf,hq,hp,hdom⟩ := hb
  obtain ⟨L,hL⟩ := hl f hf
  obtain ⟨A,δ,hA,hδ,hu⟩ := hs
  refine ⟨max A L,δ,hA.trans_le (le_max_left _ _),hδ,fun t ht hδt => ⟨fun x => ?_,?_⟩⟩
  · exact (hu t ht hδt x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
  · exact (moment_of_barrier hc hk hf hq hp hdom (hd f hf) hL t ht).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (sub_nonneg.mpr ht.2.le)))

/-- The regular-pole conjugate kernel on a connected closed Ricci flow.
The test estimate is uniform over smooth nonnegative terminal data of mass one. -/
theorem existsUnique : _root_.IndexGeometry.GEO12.KernelCompact.result := by
  intro M hc hconn g a b hab hg
  refine ⟨volumes hc g, ?_⟩
  intro V q
  obtain ⟨dual, lapBound, mass⟩ := KernelDuality.duality hc hconn g a b hab hg V q
  obtain ⟨z, hz, hpoint⟩ := KernelData.approximation hc (V b) q
  choose w hw hwz using fun i =>
    (KernelCauchy.result_theorem hc hconn g a b hab hg V q (z i) (hz i).1).1
  have endData (i : ℕ) : w i b = z i := funext (hwz i)
  have admissible (i : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      (∀ x, 0 ≤ w i t x) ∧ (∫ x, w i t x ∂(V t).measure.μ) = 1 := by
    constructor
    · apply KernelComparison.nonnegative hc hconn g a b hab hg (w i) (hw i) _ t ht
      rw [endData i]
      exact (hz i).2.1
    · apply mass (w i) (hw i) _ t ht
      rw [endData i]
      exact (hz i).2.2
  obtain ⟨σ, u, hσ, hu, hm, hlim, hsup⟩ :=
    KernelLimit.result_theorem hc hconn g a b hab hg V q w hw admissible
  -- Apply the same test bound along the extracted subsequence up to the pole.
  have hk : Kernel V a b q u := by
    refine ⟨hu, hm, ?_⟩
    intro φ hφ
    obtain ⟨L, hL⟩ := lapBound φ hφ
    refine terminal_of_approximation hab (fun i => w (σ i)) (fun i => admissible (σ i))
      (fun i => (dual _ (.inl rfl) _ (hw (σ i))).2 φ hφ) hL ?_
      (fun t ht => hlim t ht φ hφ)
    simpa only [test, endData, Function.comp_def] using (hpoint φ hφ).comp hσ.tendsto_atTop
  have hd := (dual _ (.inr rfl) u hu).2
  exact ⟨u, hk, KernelComparison.normalized hc hconn g a b hab hg V u hu hm,
    fun v hv => KernelUniqueness.unique hc hconn g a b hab hg V q v u hv hk,
    hd, assemble_estimates hc hk hd lapBound (KernelData.barrier hc hconn (g b) q) hsup⟩

end IndexGeometry.GEO12.KernelCompact
