import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.KernelCompact
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.TerminalWeakGaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.LevyConvergence

noncomputable section
open MeasureTheory Filter Topology Set
open scoped Manifold ContDiff InnerProductSpace ENNReal
namespace IndexGeometry.GEO12.TerminalWeakGaussian
open Geometry TerminalEntropy KernelCompact

variable {n : ℕ} {s : ℝ}

def heatLaw (n : ℕ) (s : ℝ) : Measure (E n) :=
  volume.withDensity fun x => ENNReal.ofReal (gaussian (s,x))

lemma heatLaw_integral {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (hs : 0 < s) (f : E n → B) :
    (∫ x, f x ∂heatLaw n s) = ∫ x, gaussian (s,x) • f x := by
  have hc : Continuous (fun x : E n => gaussian (s,x)) := by
    unfold gaussian
    simp only
    fun_prop
  rw [heatLaw, integral_withDensity_eq_integral_toReal_smul hc.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    dsimp only
    rw [ENNReal.toReal_ofReal (show 0 ≤ gaussian (s,x) by unfold gaussian; dsimp; positivity)])

open Complex in
lemma heatLaw_char (hs : 0 < s) (w : E n) :
    charFun (heatLaw n s) w = Complex.exp (-(s : ℂ) * ‖w‖ ^ 2) := by
  let d := 1 / (4*s)
  have hd : 0 < d := by unfold d; positivity
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (show 0 < (d : ℂ).re from hd) I w
  rw [charFun_apply, heatLaw_integral hs]
  let c := (4 * Real.pi * s) ^ (-(n : ℝ)/2)
  calc
    _ = ∫ x : E n, (c : ℂ) * Complex.exp (-(d : ℂ) * ‖x‖ ^ 2 + I * ⟪w,x⟫_ℝ) := by
      apply integral_congr_ae
      filter_upwards with x
      change (c * Real.exp (-‖x‖^2 / (4*s))) • _ = _
      rw [real_inner_comm w, Complex.real_smul, ofReal_mul, ofReal_exp, mul_assoc, ← Complex.exp_add]
      unfold d
      push_cast
      ring_nf
    _ = _ := by
      rw [integral_const_mul, h, ← mul_assoc]
      have he : (Real.pi : ℂ) / d = ↑(4 * Real.pi * s) := by
        unfold d
        push_cast
        field_simp
      rw [he, show Module.finrank ℝ (E n) = n by simp [E]]
      have hp : 0 < 4 * Real.pi * s := by positivity
      have hc : (c : ℂ) * (↑(4 * Real.pi * s) : ℂ) ^ ((n : ℂ)/2) = 1 := by
        unfold c
        rw [neg_div, Real.rpow_neg hp.le, ofReal_inv, ofReal_cpow hp.le]
        push_cast
        exact inv_mul_cancel₀ (Complex.cpow_ne_zero_iff.mpr (.inl (by simpa using ofReal_ne_zero.mpr hp.ne')))
      rw [hc, one_mul, I_sq]
      congr 1
      unfold d
      push_cast
      field_simp

lemma heatLaw_probability (n : ℕ) (hs : 0 < s) : IsProbabilityMeasure (heatLaw n s) := by
  have h := heatLaw_char hs (0 : E n)
  simp [charFun_apply, integral_const, Complex.real_smul, Measure.real] at h
  constructor
  have h1 : (heatLaw n s univ).toReal = 1 := by exact_mod_cast h
  have hf : heatLaw n s univ ≠ ⊤ := fun e => by simp [e] at h1
  rw [← ENNReal.ofReal_toReal hf, h1, ENNReal.ofReal_one]

lemma levy (hs : 0 < s) (μ : ℝ → ProbabilityMeasure (E n))
    (h : ∀ w, Tendsto (fun ε => charFun (μ ε : Measure (E n)) w) (𝓝[>] 0)
      (𝓝 (Complex.exp (-(s : ℂ) * ‖w‖^2))))
    {φ : E n → ℝ} (hc : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun ε => ∫ y, φ y ∂(μ ε)) (𝓝[>] 0)
      (𝓝 (∫ y, φ y * gaussian (s,y))) := by
  let ν : ProbabilityMeasure (E n) := ⟨heatLaw n s, heatLaw_probability n hs⟩
  have ht : Tendsto μ (𝓝[>] 0) (𝓝 ν) := by
    refine tendsto_iff_seq_tendsto.mpr fun x hx =>
      ProbabilityMeasure.tendsto_of_tendsto_charFun fun w => ?_
    change Tendsto _ _ (𝓝 (charFun (heatLaw n s) w))
    rw [heatLaw_char hs]
    exact (h w).comp hx
  have hφ := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht
    (ofCompactSupport φ hc hk)
  change Tendsto (fun ε => ∫ y, φ y ∂(μ ε)) _ (𝓝 (∫ y, φ y ∂heatLaw n s)) at hφ
  rw [heatLaw_integral hs] at hφ
  simpa only [smul_eq_mul, mul_comm] using hφ

lemma damped_bound {a b t k D z : ℝ} {f f' : ℝ → ℝ} (ht : t ∈ Ico a b)
    (hk : 0 ≤ k) (hz : Tendsto f (𝓝[<] b) (𝓝 z))
    (hd : ∀ r ∈ Ico a b, HasDerivWithinAt f (f' r) (Ico a b) r)
    (he : ∀ r ∈ Ico t b, ‖f' r - k * f r‖ ≤ D) :
    ‖f t - Real.exp (-(b-t)*k) * z‖ ≤ D * (b-t) := by
  let w := fun r => Real.exp (-(r-t)*k)
  have dw (r : ℝ) : HasDerivAt w (-k*w r) r := by
    simpa [w, mul_comm] using (((hasDerivAt_id' r).sub_const t).neg.mul_const k).exp
  have hw : Tendsto w (𝓝[<] b) (𝓝 (w b)) := (dw b).continuousAt.continuousWithinAt
  rw [norm_sub_rev]
  have h0 : w t = 1 := by simp [w]
  rw [← one_mul (f t), ← h0]
  refine le_of_tendsto_of_tendsto ((hw.mul hz).sub tendsto_const_nhds).norm
    ((show Tendsto (fun r => r) (𝓝[<] b) (𝓝 b) from nhdsWithin_le_nhds).sub
      tendsto_const_nhds |>.const_mul D) ?_
  filter_upwards [Ico_mem_nhdsLT ht.2] with u hu
  have sub : Icc t u ⊆ Ico a b := fun r hr => ⟨ht.1.trans hr.1,hr.2.trans_lt hu.2⟩
  refine norm_image_sub_le_of_norm_deriv_le_segment'
    (fun r hr => ((dw r).hasDerivWithinAt.mul (hd r (sub hr))).mono sub) ?_
    u (right_mem_Icc.mpr hu.1)
  intro r hr
  rw [show -k * w r * f r + w r * f' r = w r * (f' r - k*f r) by ring, norm_mul]
  have hw1 : ‖w r‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hr.1)) hk
  exact (mul_le_of_le_one_left (norm_nonneg _) hw1).trans (he r ⟨hr.1, hr.2.trans hu.2⟩)

lemma multiplier {a b k z : ℝ} (hab : a < b) (hs : 0 < s) (hk : 0 ≤ k)
    (f f' : ℝ → ℝ → ℝ)
    (hz : ∀ ε, Tendsto (f ε) (𝓝[<] b) (𝓝 z))
    (hd : ∀ ε r, r ∈ Ico a b → HasDerivWithinAt (f ε) (f' ε r) (Ico a b) r)
    (he : ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ r ∈ Ico (b-ε^2*s) b,
      ‖ε^2 * f' ε r - k * f ε r‖ ≤ η) :
    Tendsto (fun ε => f ε (b-ε^2*s)) (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-s*k) * z)) := by
  have hb : Tendsto (fun ε => b-ε^2*s) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using (show Continuous (fun ε : ℝ => b-ε^2*s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  filter_upwards [he (δ/2/s) (by positivity), self_mem_nhdsWithin,
    hb.eventually (lt_mem_nhds hab)] with ε heε hε ht
  have hε' : 0 < ε := hε
  have ht' : b-ε^2*s ∈ Ico a b := ⟨le_of_lt ht, sub_lt_self _ (by positivity)⟩
  have h := damped_bound (D := δ/2/s/ε^2) ht' (div_nonneg hk (sq_nonneg ε))
    (hz ε) (hd ε) (fun r hr => by
      rw [le_div_iff₀ (sq_pos_of_pos hε'), mul_comm, ← Real.norm_of_nonneg (sq_nonneg ε), ← norm_mul]
      rw [Real.norm_of_nonneg (sq_nonneg ε), mul_sub, show ε^2 * (k / ε^2 * f ε r) = k * f ε r by field_simp]
      exact heε r hr)
  rw [show -(b-(b-ε^2*s))*(k/ε^2) = -s*k by field_simp; ring,
      show δ/2/s/ε^2 * (b-(b-ε^2*s)) = δ/2 by field_simp; ring] at h
  rw [dist_eq_norm]
  exact h.trans_lt (half_lt_self hδ)

open RicciFlow
local instance (M : Manifold) : MeasurableSpace M := borel M
local instance (M : Manifold) : BorelSpace M := ⟨rfl⟩
variable {M : Manifold} {g : ℝ → RiemannianMetric M} {a b : ℝ} {q : M}
    {V : ∀ t, Volume (g t)} {u : ℝ → M → ℝ}

lemma properties (h : KernelCompact.result) (hc : Closed M) (hn : ConnectedSpace M)
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u) :
    Estimates V a b q u ∧
    ∀ φ : M → ℝ, ScalarOn M univ φ → ∀ t ∈ Ico a b,
      HasDerivWithinAt (test V u φ) (-test V u (laplacian (g t) φ) t) (Ico a b) t := by
  obtain ⟨v,_,_,uniq,hd,C,δ,hC,hδ,he⟩ := (h hc hn g a b hab hg).2 V q
  have e := uniq u hu
  refine ⟨⟨C,δ,hC,hδ,fun t ht ht' => by rw [e ht]; exact he t ht ht'⟩,?_⟩
  intro φ hφ t ht
  have eq (ψ : M → ℝ) : EqOn (test V u ψ) (test V v ψ) (Ico a b) := by
    intro r hr
    unfold test
    rw [e hr]
  rw [eq _ ht]
  exact (hd φ hφ t ht).congr (eq φ) (eq φ ht)

def law (V : ∀ t, Volume (g t)) (u : ℝ → M → ℝ) (t : ℝ) :=
  (V t).measure.μ.withDensity (fun x => ENNReal.ofReal (u t x))

lemma law_integral (hu : Kernel V a b q u) {t} (ht : t ∈ Ico a b) (f : M → ℝ) :
    (∫ x, f x ∂law V u t) = test V u f t := by
  obtain ⟨hp,hm⟩ := hu.2.1 t ht
  have hi := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  rw [law, integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with x
  simp [ENNReal.toReal_ofReal (hp x), mul_comm]

lemma law_prob (hu : Kernel V a b q u) {t} (ht : t ∈ Ico a b) :
    IsProbabilityMeasure (law V u t) := by
  have h := law_integral hu ht (fun _ => 1)
  simp [integral_const, Measure.real, test, (hu.2.1 t ht).2] at h
  constructor
  have hf : law V u t univ ≠ ⊤ := fun e => by simp [e] at h
  rw [← ENNReal.ofReal_toReal hf, h, ENNReal.ofReal_one]

lemma char_law (hu : Kernel V a b q u) {t} (ht : t ∈ Ico a b)
    (Y : M → E n) (hY : Continuous Y) (w : E n) :
    charFun ((law V u t).map Y) w =
      (test V u (fun x => Real.cos ⟪Y x,w⟫_ℝ) t : ℂ) +
      (test V u (fun x => Real.sin ⟪Y x,w⟫_ℝ) t : ℂ) * Complex.I := by
  let := law_prob hu ht
  rw [charFun_apply, integral_map hY.measurable.aemeasurable (by fun_prop),
    ← law_integral hu ht, ← law_integral hu ht, ← integral_complex_ofReal,
    ← integral_complex_ofReal, ← integral_mul_const]
  have hi : Integrable (fun x => Complex.exp (↑⟪Y x,w⟫_ℝ * Complex.I)) (law V u t) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp)
  rw [← integral_add]
  · apply integral_congr_ae
    filter_upwards with x
    simp [Complex.exp_mul_I]
  · simpa using hi.re.ofReal (𝕜 := ℂ)
  · simpa using hi.im.ofReal.mul_const Complex.I

lemma terminal_time (hab : a < b) (hs : 0 < s) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), b-ε^2*s ∈ Ico a b := by
  have hb : Tendsto (fun ε => b-ε^2*s) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using (show Continuous (fun ε : ℝ => b-ε^2*s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, hb.eventually (lt_mem_nhds hab)] with ε hε ht
  have : 0 < ε := hε
  exact ⟨le_of_lt ht, sub_lt_self _ (by positivity)⟩

lemma weak_coordinates (hab : a < b) (hs : 0 < s) (hu : Kernel V a b q u)
    (Y : ℝ → M → E n) (hY : ∀ ε, Continuous (Y ε))
    (hc : ∀ w : E n, Tendsto
      (fun ε => test V u (fun x => Real.cos ⟪Y ε x,w⟫_ℝ) (b-ε^2*s))
      (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-s*‖w‖^2))))
    (hi : ∀ w : E n, Tendsto
      (fun ε => test V u (fun x => Real.sin ⟪Y ε x,w⟫_ℝ) (b-ε^2*s))
      (𝓝[>] (0:ℝ)) (𝓝 0))
    {φ : E n → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ) :
    Tendsto (fun ε => test V u (φ ∘ Y ε) (b-ε^2*s)) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y, φ y * gaussian (s,y))) := by
  classical
  let μ : ℝ → ProbabilityMeasure (E n) := fun ε =>
    if ht : b-ε^2*s ∈ Ico a b then
      ⟨(law V u (b-ε^2*s)).map (Y ε), by
        let := law_prob hu ht
        constructor
        rw [Measure.map_apply (hY ε).measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
    else ⟨heatLaw n s, heatLaw_probability n hs⟩
  have mapeq (ε : ℝ) (ht : b-ε^2*s ∈ Ico a b) : (μ ε : Measure (E n)) = (law V u (b-ε^2*s)).map (Y ε) := by
    unfold μ
    erw [dite_eq_left ht]
    rfl
  refine (levy hs μ ?_ hφ hk).congr' ?_
  · intro w
    have h := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hc w)).add
      ((Complex.continuous_ofReal.continuousAt.tendsto.comp (hi w)).mul_const Complex.I)
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_exp,
      Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow] at h
    apply h.congr'
    filter_upwards [terminal_time hab hs] with ε ht
    rw [mapeq ε ht]
    exact (char_law hu ht _ (hY ε) w).symm
  · filter_upwards [terminal_time hab hs] with ε ht
    rw [mapeq ε ht]
    rw [integral_map (hY ε).measurable.aemeasurable hφ.aestronglyMeasurable]
    exact law_integral hu ht _

lemma shrinking_window {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝[<] b, P t) (s : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (b-ε^2*s) b, P t := by
  obtain ⟨d,hd,hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
  have hb : Tendsto (fun ε => b-ε^2*s) (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa using (show Continuous (fun ε : ℝ => b-ε^2*s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [hb.eventually (lt_mem_nhds hd)] with ε hε
  exact fun t ht => hsub ⟨lt_of_lt_of_le hε ht.1,ht.2⟩

lemma residual (hu : Kernel V a b q u) (hab : a < b) (s k : ℝ)
    (F : ℝ → M → ℝ) (hF : ∀ ε, Continuous (F ε))
    (hL : ∀ ε t, Continuous (laplacian (g t) (F ε)))
    (hc : Closed M)
    (hmajor : ∀ η : ℝ, 0 < η → ∃ ρ : M → ℝ, ScalarOn M univ ρ ∧ ρ q = 0 ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (b-ε^2*s) b, ∀ x,
        ‖ε^2 * -laplacian (g t) (F ε) x - k * F ε x‖ ≤ η + ρ x) :
    ∀ η : ℝ, 0 < η → ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (b-ε^2*s) b,
      ‖ε^2 * -test V u (laplacian (g t) (F ε)) t - k * test V u (F ε) t‖ ≤ η := by
  let : CompactSpace M := hc.1
  intro η hη
  obtain ⟨ρ,hρ,hz,hb⟩ := hmajor (η/2) (half_pos hη)
  have h := hu.2.2 ρ hρ
  rw [hz] at h
  filter_upwards [hb, shrinking_window (h.eventually (gt_mem_nhds (half_pos hη))) s,
    shrinking_window (P := fun t => t ∈ Ico a b) (Ico_mem_nhdsLT hab) s] with ε he hh ht
  intro t hr
  let := law_prob hu (ht t hr)
  have cint {f : M → ℝ} (hf : Continuous f) : Integrable f (law V u t) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi := cint (continuousOn_univ.mp hρ.continuousOn)
  rw [← law_integral hu (ht t hr), ← law_integral hu (ht t hr), ← integral_neg,
    ← integral_const_mul, ← integral_const_mul]
  erw [
    ← integral_sub ((cint (hL ε t)).neg.const_mul (ε^2)) ((cint (hF ε)).const_mul k)]
  refine (norm_integral_le_of_norm_le ((integrable_const (η/2)).add hi)
    (Eventually.of_forall (he t hr))).trans ?_
  erw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    law_integral hu (ht t hr)]
  have hlt : test V u ρ t < η/2 := hh t hr
  linarith

lemma coefficient_error (hc : Closed M) (hab : a < b)
    (A : ℝ → M → ℝ) (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (Icc a b ×ˢ univ))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ t in 𝓝[<] b, ∀ x, |A t x - A b x| < η := by
  let : CompactSpace M := hc.1
  have hb : Continuous (A b) := continuousOn_univ.mp (ha.comp (f := fun x : M => (b,x))
    (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨right_mem_Icc.mpr hab.le, mem_univ _⟩))
  have h : ∀ᶠ t in 𝓝 b, ∀ x ∈ (univ : Set M), t ∈ Icc a b → |A t x - A b x| < η := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro x _
    have hd := (ha (b,x) ⟨right_mem_Icc.mpr hab.le, mem_univ _⟩).sub
      (hb.comp continuous_snd).continuousWithinAt
    have hl := hd.abs.eventually (gt_mem_nhds (by simpa using hη : |A b x - A b x| < η))
    rw [eventually_nhdsWithin_iff] at hl
    exact hl.mono fun p hp h => hp ⟨h,mem_univ _⟩
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, Ico_mem_nhdsLT hab] with t ht hr
  exact fun x => ht x (mem_univ _) (Ico_subset_Icc_self hr)

lemma majorant (hc : Closed M) (hab : a < b) (s : ℝ) (A B : ℝ → M → ℝ)
    (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (Icc a b ×ˢ univ))
    (hb : ContinuousOn (fun p : ℝ × M => B p.1 p.2) (Icc a b ×ˢ univ))
    (hs : ScalarOn M univ (A b)) (q : M) {η : ℝ} (hη : 0 < η) :
    ∃ ρ : M → ℝ, ScalarOn M univ ρ ∧ ρ q = 0 ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ t ∈ Ico (b-ε^2*s) b, ∀ x,
        |A t x - A b q| + ε * |B t x| ≤ η + ρ x := by
  let : CompactSpace M := hc.1
  let D := fun x => A b x - A b q
  refine ⟨fun x => (η⁻¹ * D x) * D x, ?_, by simp [D], ?_⟩
  · have hD : ScalarOn M univ D := hs.sub contMDiffOn_const
    exact (contMDiffOn_const.mul hD).mul hD
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hb
  have hl : Tendsto (fun ε : ℝ => ε*C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).mul_const C
  filter_upwards [self_mem_nhdsWithin, hl.eventually (gt_mem_nhds (show 0 < η/4 by positivity)),
    shrinking_window (coefficient_error hc hab A ha (show 0 < η/4 by positivity)) s,
    shrinking_window (P := fun t => t ∈ Ico a b) (Ico_mem_nhdsLT hab) s] with ε hε he hd ht
  intro t hr x
  have h1 : ε * |B t x| ≤ ε * C :=
    mul_le_mul_of_nonneg_left (hC (t,x) ⟨Ico_subset_Icc_self (ht t hr),mem_univ _⟩) (le_of_lt hε)
  have h2 : |D x| ≤ η/2 + η⁻¹ * D x * D x := by
    field_simp
    nlinarith [sq_nonneg (|D x| - η), sq_abs (D x)]
  have h3 : |A t x - A b q| ≤ |A t x - A b x| + |D x| := abs_sub_le _ _ _
  have he' : ε*C < η/4 := he
  linarith [hd t hr x]

lemma mode_limit (h : KernelCompact.result) (hc : Closed M) (hn : ConnectedSpace M)
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u) (hs : 0 < s)
    (F : ℝ → M → ℝ) (A B : ℝ → M → ℝ) (z : ℝ)
    (ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (Icc a b ×ˢ univ))
    (hb : ContinuousOn (fun p : ℝ × M => B p.1 p.2) (Icc a b ×ˢ univ))
    (hA : ScalarOn M univ (A b)) (hk : 0 ≤ A b q)
    (hF : ∀ ε, ScalarOn M univ (F ε)) (hz : ∀ ε, F ε q = z)
    (hL : ∀ ε t, Continuous (laplacian (g t) (F ε)))
    (he : ∀ ε : ℝ, 0 < ε → ∀ t x,
      ‖ε^2 * -laplacian (g t) (F ε) x - A b q * F ε x‖ ≤
        |A t x - A b q| + ε * |B t x|) :
    Tendsto (fun ε => test V u (F ε) (b-ε^2*s)) (𝓝[>] (0:ℝ))
      (𝓝 (Real.exp (-s * A b q) * z)) := by
  apply multiplier hab hs hk (fun ε => test V u (F ε))
    (fun ε t => -test V u (laplacian (g t) (F ε)) t)
  · intro ε
    simpa only [hz] using hu.2.2 _ (hF ε)
  · exact fun ε => (properties h hc hn hab hg hu).2 _ (hF ε)
  apply residual hu hab s _ F (fun ε => continuousOn_univ.mp (hF ε).continuousOn) hL hc
  intro η hη
  obtain ⟨ρ,hρ,hq,hb'⟩ := majorant hc hab s A B ha hb hA q hη
  refine ⟨ρ,hρ,hq,?_⟩
  filter_upwards [hb', self_mem_nhdsWithin] with ε hε hp
  exact fun t ht x => (he ε hp t x).trans (hε t ht x)

lemma localize (hc : Closed M) (hab : a < b) (hs : 0 < s)
    (hu : Kernel V a b q u) {χ : M → ℝ} (hχ : ScalarOn M univ χ)
    (hq : χ q = 1) (hle : ∀ x, χ x ≤ 1)
    (Y : ℝ → M → E n) (hY : ∀ ε, Continuous (Y ε))
    {φ : E n → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ)
    {l : ℝ} (ht : Tendsto (fun ε => test V u (φ ∘ Y ε) (b-ε^2*s)) (𝓝[>] (0:ℝ)) (𝓝 l)) :
    Tendsto (fun ε => test V u (fun x => χ x * φ (Y ε x)) (b-ε^2*s))
      (𝓝[>] (0:ℝ)) (𝓝 l) := by
  let : CompactSpace M := hc.1
  let ψ := ofCompactSupport φ hφ hk
  have hm : Tendsto (fun ε => b-ε^2*s) (𝓝[>] (0:ℝ)) (𝓝[<] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(terminal_time hab hs).mono fun _ h => h.2⟩
    simpa using (show Continuous (fun ε : ℝ => b-ε^2*s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hd : Tendsto (fun ε => ‖ψ‖ * (1 - test V u χ (b-ε^2*s))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa [hq,Function.comp_def] using
      (tendsto_const_nhds (x := (1:ℝ)) |>.sub ((hu.2.2 χ hχ).comp hm)).const_mul ‖ψ‖
  refine ht.congr_dist ?_
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hd
  filter_upwards [terminal_time hab hs] with ε hε
  let t := b-ε^2*s
  let := law_prob hu hε
  have cint {f : M → ℝ} (hf : Continuous f) : Integrable f (law V u t) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hχ' := continuousOn_univ.mp hχ.continuousOn
  have hf := hφ.comp (hY ε)
  rw [dist_eq_norm, ← law_integral hu hε, ← law_integral hu hε, ← law_integral hu hε]
  have hi := (integrable_const (1:ℝ) (μ := law V u t)).sub (cint hχ')
  erw [← integral_sub (cint hf) (cint (hχ'.mul hf))]
  refine (norm_integral_le_of_norm_le (hi.const_mul ‖ψ‖) ?_).trans ?_
  · filter_upwards with x
    change ‖φ (Y ε x) - χ x * φ (Y ε x)‖ ≤ ‖ψ‖ * (1-χ x)
    rw [← one_sub_mul, norm_mul, Real.norm_of_nonneg (sub_nonneg.mpr (hle x)), mul_comm]
    exact mul_le_mul_of_nonneg_right (ψ.norm_coe_le_norm _) (sub_nonneg.mpr (hle x))
  · erw [integral_const_mul, integral_sub (integrable_const _) (cint hχ'), integral_const,
      probReal_univ, one_smul]

lemma sup_bound (hu : Kernel V a b q u) (he : Estimates V a b q u)
    (hab : a < b) (hs : 0 < s) :
    ∃ B : ℝ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ x, ‖ε^M.dim * u (b-ε^2*s) x‖ ≤ B := by
  obtain ⟨C,δ,hC,hδ,h⟩ := he
  refine ⟨C*s^(-(M.dim : ℝ)/2),?_⟩
  have ht : Tendsto (fun ε : ℝ => ε^2*s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => ε^2*s) by fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, terminal_time hab hs,
    ht.eventually (gt_mem_nhds hδ)] with ε hp hr hd
  have hp' : 0 < ε := hp
  intro x
  have h1 := (h _ hr (by simpa using le_of_lt hd)).1 x
  rw [sub_sub_cancel] at h1
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp'.le _) ((hu.2.1 _ hr).1 x))]
  refine (mul_le_mul_of_nonneg_left h1 (pow_nonneg hp'.le _)).trans ?_
  rw [mul_left_comm, Real.mul_rpow (sq_nonneg ε) hs.le, ← mul_assoc (ε^M.dim),
    ← Real.rpow_natCast_mul hp'.le, Nat.cast_ofNat,
    show (2:ℝ) * (-(M.dim:ℝ)/2) = -(M.dim:ℝ) by ring,
    Real.rpow_neg hp'.le, Real.rpow_natCast, mul_inv_cancel₀ (by positivity), one_mul]

lemma shrink {K : Set (E n)} (hk : IsCompact K) {U : Set (E n)} (hu : U ∈ 𝓝 0) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ y ∈ K, ε • y ∈ U := by
  apply Eventually.filter_mono nhdsWithin_le_nhds
  apply hk.eventually_forall_of_forall_eventually
  intro y _
  exact (show ContinuousAt (fun p : ℝ × E n => p.1 • p.2) (0,y) by fun_prop).preimage_mem_nhds
    (by simpa using hu)

lemma remove_density {K : Set (E n)} (hk : IsCompact K) {l B : ℝ}
    (F d : ℝ → E n → ℝ)
    (hf : ∀ᶠ ε in 𝓝[>] (0:ℝ), ContinuousOn (F ε) K ∧ ContinuousOn (d ε) K ∧
      ∀ y ∈ K, ‖F ε y‖ ≤ B)
    (hd : TendstoUniformlyOn d (fun _ => 1) (𝓝[>] (0:ℝ)) K)
    (hl : Tendsto (fun ε => ∫ y in K, d ε y * F ε y) (𝓝[>] (0:ℝ)) (𝓝 l)) :
    Tendsto (fun ε => ∫ y in K, F ε y) (𝓝[>] (0:ℝ)) (𝓝 l) := by
  let G := fun ε y => (d ε y - 1) * F ε y
  have hlim : Tendsto (fun ε => ∫ y in K, G ε y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    conv_rhs => rw [← integral_zero (μ := volume.restrict K) (G := ℝ)]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ ?_ ?_
    · filter_upwards [hf] with ε h
      exact ((h.2.1.sub continuousOn_const).mul h.1).aestronglyMeasurable hk.measurableSet
    · filter_upwards [hf, Metric.tendstoUniformlyOn_iff.mp hd 1 one_pos] with ε h h1
      filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      have he := h1 y hy
      rw [dist_comm,dist_eq_norm] at he
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) he.le).trans (h.2.2 y hy))
    · exact continuousOn_const.integrableOn_compact hk
    · filter_upwards [ae_restrict_mem hk.measurableSet] with y hy
      apply tendsto_iff_norm_sub_tendsto_zero.mpr
      simp only [sub_zero]
      refine (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (show Tendsto (fun ε => ‖d ε y - 1‖ * B) (𝓝[>] 0) (𝓝 0) by
          simpa using ((hd.tendsto_at hy).sub (tendsto_const_nhds (x := (1:ℝ)))).norm.mul_const B))
      filter_upwards [hf] with ε h
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (h.2.2 y hy) (norm_nonneg _))
  have hh := hl.sub hlim
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hf] with ε h
  erw [← integral_sub ((h.2.1.mul h.1).integrableOn_compact hk)
    (((h.2.1.sub continuousOn_const).mul h.1).integrableOn_compact hk)]
  exact setIntegral_congr_fun hk.measurableSet fun y _ => by simp only [Pi.mul_apply, Pi.sub_apply]; ring

open scoped Pointwise

lemma chart_transfer (hc : Closed M) (hab : a < b) (hs : 0 < s)
    (hu : Kernel V a b q u) (he : Estimates V a b q u)
    (X : E M.dim → M) (c : OpenPartialHomeomorph (E M.dim) M)
    (h0 : 0 ∈ c.source) (hq : c 0 = q) (hx : X =ᶠ[𝓝 0] c)
    (ρ : ℝ → E M.dim → ℝ) (hρ : ρ b 0 = 1)
    (hcont : ContinuousOn (fun p : ℝ × E M.dim => ρ p.1 p.2) (Icc a b ×ˢ c.source))
    (hvol : ∀ t ∈ Icc a b, ∀ S : Set (E M.dim), IsCompact S → S ⊆ c.source →
      ∀ f : M → ℝ, Continuous f →
        (∫ x in c '' S, f x ∂(V t).measure.μ) = ∫ y in S, ρ t y * f (c y))
    (Z : M → E M.dim) (hZ : Continuous Z)
    (χ : M → ℝ) (hχ : ScalarOn M univ χ) (hχq : ∀ᶠ x in 𝓝 q, χ x = 1)
    (hle : ∀ x, χ x ≤ 1) (hz : ∀ x, χ x ≠ 0 → x ∈ c.target ∧ Z x = c.symm x)
    {φ : E M.dim → ℝ} (hφ : Continuous φ) (hk : HasCompactSupport φ)
    {l : ℝ} (hl : Tendsto (fun ε : ℝ => test V u (fun x => φ (ε⁻¹ • Z x)) (b-ε^2*s))
      (𝓝[>] (0:ℝ)) (𝓝 l)) :
    Tendsto (fun ε => ∫ y, φ y * scaled b u X ε (s,y)) (𝓝[>] (0:ℝ)) (𝓝 l) := by
  let K := tsupport φ
  have hK : IsCompact K := hk
  have outside (y) (hy : y ∉ K) : φ y = 0 := image_eq_zero_of_notMem_tsupport hy
  let T := fun ε : ℝ => b-ε^2*s
  let Y := fun (ε : ℝ) (x : M) => ε⁻¹ • Z x
  let F := fun ε y => φ y * scaled b u X ε (s,y)
  let D := fun ε y => ρ (T ε) (ε • y)
  have ht : Tendsto T (𝓝[>] 0) (𝓝[Icc a b] b) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,(terminal_time hab hs).mono fun _ h => Ico_subset_Icc_self h⟩
    simpa [T] using (show Continuous T by unfold T; fun_prop).continuousWithinAt
      (s := Ioi 0) (x := 0) |>.tendsto
  have hd : TendstoUniformlyOn D (fun _ => 1) (𝓝[>] (0:ℝ)) K := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun η hη => ?_
    have hh := (hcont (b,0) ⟨right_mem_Icc.mpr hab.le,h0⟩).preimage_mem_nhdsWithin
      (Metric.ball_mem_nhds _ hη)
    rw [nhdsWithin_prod_eq,nhdsWithin_eq_nhds.mpr (c.open_source.mem_nhds h0)] at hh
    obtain ⟨I,hI,W,hW,hw⟩ := Filter.mem_prod_iff.mp hh
    filter_upwards [ht hI,shrink hK hW] with ε hi hW' y hy
    have h : dist (D ε y) (ρ b 0) < η := hw
      (show (T ε,ε • y) ∈ I ×ˢ W from ⟨hi,hW' y hy⟩)
    rwa [dist_comm,hρ] at h
  have hnear : ∀ᶠ y in 𝓝 0, y ∈ c.source ∧ X y = c y ∧ χ (c y) = 1 := by
    rw [← hq] at hχq
    exact (c.open_source.eventually_mem h0).and (hx.and ((c.continuousAt h0).eventually hχq))
  have hsmall := shrink hK (show {y | y ∈ c.source ∧ X y = c y ∧ χ (c y) = 1} ∈ 𝓝 0 from hnear)
  have cu (t) (ht : t ∈ Ico a b) : Continuous (u t) :=
    continuousOn_univ.mp (hu.1.1.continuousOn.comp (f := fun x : M => (t,x))
      (continuous_const.prodMk continuous_id).continuousOn (fun x _ => ⟨ht, mem_univ _⟩))
  obtain ⟨B,hB⟩ := sup_bound hu he hab hs
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn hφ.continuousOn
  suffices Tendsto (fun ε => ∫ y in K, F ε y) (𝓝[>] (0:ℝ)) (𝓝 l) by
    apply this.congr'
    exact Eventually.of_forall fun ε => setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by simp only [F,outside y hy,zero_mul])
  refine remove_density hK (B := A*B) F D ?_ hd ?_
  · filter_upwards [hsmall,hB,terminal_time hab hs] with ε he hB' hr
    have hsm : Continuous (fun y : E M.dim => ε • y) := by fun_prop
    have hX : ContinuousOn (fun y => X (ε • y)) K :=
      (c.continuousOn.comp hsm.continuousOn (fun y hy => (he y hy).1)).congr
        (fun y hy => (he y hy).2.1)
    refine ⟨hφ.continuousOn.mul (continuousOn_const.mul ((cu _ hr).comp_continuousOn hX)),
      hcont.comp (continuous_const.prodMk hsm).continuousOn
        (fun y hy => ⟨Ico_subset_Icc_self hr,(he y hy).1⟩),?_⟩
    intro y hy
    exact (norm_mul_le _ _).trans (mul_le_mul (hA y hy) (hB' (X (ε • y)))
      (norm_nonneg _) ((norm_nonneg _).trans (hA y hy)))
  have hY (ε) : Continuous (Y ε) := by unfold Y; fun_prop
  apply (localize hc hab hs hu hχ hχq.self_of_nhds hle Y hY hφ hk hl).congr'
  filter_upwards [hsmall,terminal_time hab hs,self_mem_nhdsWithin] with ε he hr hp
  have hp' : 0 < ε := hp
  let f := fun x => χ x * φ (Y ε x) * u (T ε) x
  have hf : Continuous f := ((continuousOn_univ.mp hχ.continuousOn).mul
    (hφ.comp (hY ε))).mul (cu _ hr)
  have hsub : ε • K ⊆ c.source := by
    rintro _ ⟨y,hy,rfl⟩
    exact (he y hy).1
  have hi : IsCompact (ε • K) := hK.image (show Continuous (fun y : E M.dim => ε • y) by fun_prop)
  change (∫ x, f x ∂(V (T ε)).measure.μ) = _
  have hout (x) (hn : x ∉ c '' (ε • K)) : f x = 0 := by
    by_cases hx : χ x = 0
    · simp [f,hx]
    have hx' : Y ε x ∉ K := by
      intro h
      obtain ⟨hm,hz'⟩ := hz x hx
      apply hn
      exact ⟨ε • Y ε x, smul_mem_smul_set h, by simp [Y,hz',smul_inv_smul₀ hp'.ne',c.right_inv hm]⟩
    simp [f,outside _ hx']
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    hvol _ (Ico_subset_Icc_self hr) _ hi hsub f hf]
  let H := fun y => ρ (T ε) y * f (c y)
  have eq := Measure.setIntegral_comp_smul_of_pos volume H K hp'
  rw [finrank_euclideanSpace_fin,smul_eq_mul] at eq
  calc
    _ = ε^M.dim * (∫ y in K, H (ε • y)) := by
      rw [eq,← mul_assoc,mul_inv_cancel₀ (pow_pos hp' _).ne',one_mul]
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun hK.measurableSet
      intro y hy
      obtain ⟨hm,hx',hw⟩ := he y hy
      have hy' := (hz _ (hw.trans_ne one_ne_zero)).2
      simp only [H,f,Y,F,D,scaled,T,hw,hy',c.left_inv hm,inv_smul_smul₀ hp'.ne',hx']
      ring

open Sobolev.Scale

set_option maxHeartbeats 800000 in
lemma coordinate_germ (hc : Closed M) (q : M) (X : E M.dim → M) (hx : X 0 = q)
    (hsm : ∀ᶠ y in 𝓝 0, ContMDiffAt 𝓘(ℝ, E M.dim) M.model ∞ X y)
    (L : E M.dim ≃L[ℝ] Model M)
    (hd : HasFDerivAt (Sobolev.chart q ∘ X) (L : E M.dim →L[ℝ] Model M) 0) :
    ∃ c : OpenPartialHomeomorph (E M.dim) M,
      0 ∈ c.source ∧ c 0 = q ∧ X =ᶠ[𝓝 0] c ∧ c.target ⊆ (Sobolev.chart q).source ∧
      (∀ x ∈ c.source, ContDiffAt ℝ ∞ (Sobolev.chart q ∘ c) x) ∧
      ∃ Z : M → E M.dim, ContMDiff M.model 𝓘(ℝ, E M.dim) ∞ Z ∧ Z q = 0 ∧
        HasFDerivAt (Z ∘ (Sobolev.chart q).symm)
          (L.symm : Model M →L[ℝ] E M.dim) (Sobolev.chart q q) ∧
        ∃ χ : M → ℝ, ScalarOn M univ χ ∧ (∀ᶠ x in 𝓝 q, χ x = 1) ∧
          (∀ x, χ x ≤ 1) ∧ ∀ x, χ x ≠ 0 → x ∈ c.target ∧ Z x = c.symm x := by
  let r := openChart hc q
  let f := Sobolev.chart q ∘ X
  have hq : q ∈ r.source := mem_extChartAt_source q
  have h0 : f 0 = r q := by simp only [f,Function.comp_apply,hx]; rfl
  have hr : ∀ᶠ y in 𝓝 0, X y ∈ r.source :=
    hsm.self_of_nhds.continuousAt.preimage_mem_nhds (r.open_source.mem_nhds (hx ▸ hq))
  have hs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ f y := by
    filter_upwards [hsm,hr] with y hy hy'
    exact contMDiffAt_iff_contDiffAt.mp
      ((contMDiffOn_extChartAt.contMDiffAt (by rw [← extChartAt_source (I := M.model)]; exact r.open_source.mem_nhds hy')).comp y hy)
  have hf := hs.self_of_nhds
  have hi : (fderiv ℝ f 0).IsInvertible := ⟨L,hd.fderiv.symm⟩
  have hu := hs.and ((hf.continuousAt_fderiv (by simp)).eventually hi.eventually_nhds)
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hu
  let e := hf.toOpenPartialHomeomorph f hd (by simp)
  let c := (e.restrOpen U ho).trans r.symm
  have hmem : 0 ∈ c.source :=
    ⟨⟨hf.mem_toOpenPartialHomeomorph_source hd (by simp),hm⟩,
      show f 0 ∈ r.target from h0.symm ▸ r.map_source hq⟩
  have heq : c 0 = q := by
    change r.symm (f 0) = q
    rw [h0,r.left_inv hq]
  have hqt : q ∈ c.target := heq ▸ c.map_source hmem
  refine ⟨c,hmem,heq,?_,fun _ hy => hy.1,?_,?_⟩
  · filter_upwards [hr] with y hy
    exact (r.left_inv hy).symm
  · intro y hy
    have hy' : ContDiffAt ℝ ∞ f y := (hU hy.1.2).1
    apply hy'.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hy] with z hz
    exact r.right_inv hz.2
  have hcs (x) (ht : x ∈ c.target) : ContMDiffAt M.model 𝓘(ℝ,E M.dim) ∞ c.symm x := by
    have h1 : e.symm (r x) ∈ U := ht.2.2
    have h2 : ContDiffAt ℝ ∞ f (e.symm (r x)) := (hU h1).1
    obtain ⟨D,hD⟩ := (hU h1).2
    have h3 : ContDiffAt ℝ ∞ e.symm (r x) :=
      e.contDiffAt_symm ht.2.1 (f₀' := D) (by rw [hD]; exact (h2.differentiableAt (by simp)).hasFDerivAt) h2
    exact h3.contMDiffAt.comp x
      (contMDiffOn_extChartAt.contMDiffAt (by rw [← extChartAt_source (I := M.model)]; exact r.open_source.mem_nhds ht.1))
  obtain ⟨β,_,hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp
    (c.open_target.mem_nhds hqt)
  let Z := fun x => β x • c.symm x
  have hZ : ContMDiff M.model 𝓘(ℝ,E M.dim) ∞ Z := by
    apply contMDiff_of_tsupport
    intro x hx'
    exact (β.contMDiff x).smul (hcs x (hβ (tsupport_smul_subset_left _ _ hx')))
  have hz : e.symm (r q) = 0 := by
    rw [← h0]
    exact e.left_inv hmem.1.1
  have hb : ∀ᶠ x in 𝓝 q, β x = 1 := β.eventuallyEq_one
  refine ⟨Z,hZ,by change β q • e.symm (r q) = 0; rw [hz,smul_zero],?_,?_⟩
  · have hd' : HasFDerivAt e.symm (L.symm : Model M →L[ℝ] E M.dim) (r q) :=
      e.hasFDerivAt_symm hqt.2.1 (f' := L) (by rw [hz]; exact hd)
    apply hd'.congr_of_eventuallyEq
    have ht := (r.symm.continuousAt (r.map_source hq)).tendsto
    rw [r.left_inv hq] at ht
    filter_upwards [ht.eventually hb,r.open_target.mem_nhds (r.map_source hq)] with y hy hy'
    change β (r.symm y) • e.symm (r (r.symm y)) = e.symm y
    rw [hy,one_smul,r.right_inv hy']
  · obtain ⟨χ,_,hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := M.model) q).mem_iff.mp
      (inter_mem (c.open_target.mem_nhds hqt) hb)
    refine ⟨χ,χ.contMDiff.contMDiffOn,χ.eventuallyEq_one,fun _ => χ.le_one,?_⟩
    intro x hx'
    obtain ⟨ht,h1⟩ := hχ (subset_tsupport _ hx')
    exact ⟨ht,by change β x = 1 at h1; simp [Z,h1]⟩

open Transport.Native

lemma phase_energy (hc : Closed M) (G : RiemannianMetric M) (q : M)
    (L : E M.dim ≃L[ℝ] Model M) (hL : ∀ v w, G.g q (L v) (L w) = ⟪v,w⟫_ℝ)
    (Z : M → E M.dim)
    (hd : HasFDerivAt (Z ∘ (Sobolev.chart q).symm)
          (L.symm : Model M →L[ℝ] E M.dim) (Sobolev.chart q q)) (w : E M.dim) :
    gradSq G (fun x => ⟪w,Z x⟫_ℝ) q = ‖w‖^2 := by
  let r := openChart hc q
  let F := (innerSL ℝ w) ∘ (Z ∘ (Sobolev.chart q).symm)
  have hf := (innerSL ℝ w).hasFDerivAt.comp _ hd
  have hq : q ∈ r.source := mem_extChartAt_source q
  have he : (fun x => ⟪w,Z x⟫_ℝ) =ᶠ[𝓝 q] F ∘ Sobolev.chart q := by
    filter_upwards [r.open_source.mem_nhds hq] with x hx
    change ⟪w,Z x⟫_ℝ = ⟪w,Z (r.symm (r x))⟫_ℝ
    rw [r.left_inv hx]
  have h : gradient G (fun x => ⟪w,Z x⟫_ℝ) q = L w := by
    apply metric_ext G q
    intro i
    unfold Geometry.gradient
    erw [sharp_basis,d, he.mfderiv_eq, ContinuousLinearMap.comp_apply]
    have hr : MDifferentiableAt M.model 𝓘(ℝ,Model M) (Sobolev.chart q) q :=
      contMDiffAt_extChartAt.mdifferentiableAt (n := ∞) (by simp)
    have hd' : MDifferentiableAt 𝓘(ℝ,Model M) 𝓘(ℝ,ℝ) F (Sobolev.chart q q) :=
      mdifferentiableAt_iff_differentiableAt.mpr hf.differentiableAt
    erw [mfderiv_comp_apply q hd' hr, mfderiv_eq_fderiv]
    unfold Sobolev.chart at *
    erw [mfderiv_extChartAt_self]
    have hf' : fderiv ℝ F (extChartAt M.model q q) = _ := hf.fderiv
    erw [hf']
    change ⟪w, L.symm (basis q i)⟫_ℝ = _
    erw [← hL, L.apply_symm_apply, G.symm]
  rw [gradSq,h,hL, real_inner_self_eq_norm_sq]

lemma d_chain {f : M → ℝ} (hf : ScalarOn M univ f) {H H' : ℝ → ℝ}
    (hd : ∀ z, HasDerivAt H (H' z) z) (x : M) (v : Tangent M x) :
    d (H ∘ f) x v = H' (f x) * d f x v := by
  have hh := (hd (f x)).hasFDerivAt
  have hf' := (hf.contMDiffAt (univ_mem : univ ∈ 𝓝 x)).mdifferentiableAt (by simp)
  rw [d,mfderiv_comp_apply x (mdifferentiableAt_iff_differentiableAt.mpr hh.differentiableAt) hf',
    mfderiv_eq_fderiv, hh.fderiv]
  exact mul_comm _ _

open TensorCalculus

lemma lap_chain (G : RiemannianMetric M) {f : M → ℝ} (hf : ScalarOn M univ f)
    (hg : VectorFieldOn M univ (Geometry.gradient G f))
    {H H' H'' : ℝ → ℝ} (hs : ContDiff ℝ ∞ H')
    (h1 : ∀ z, HasDerivAt H (H' z) z) (h2 : ∀ z, HasDerivAt H' (H'' z) z)
    (x : M) : laplacian G (H ∘ f) x =
      H'' (f x) * gradSq G f x + H' (f x) * laplacian G f x := by
  let Y := Geometry.gradient G f
  have he : Geometry.gradient G (H ∘ f) = (H' ∘ f) • Y := by
    funext y
    apply metric_ext G y
    intro i
    change G.g y _ (sharp G y (d (H ∘ f) y)) =
      G.g y _ (H' (f y) • sharp G y (d f y))
    rw [sharp_basis,map_smul,sharp_basis, smul_eq_mul,d_chain hf h1]
  have hD : ScalarOn M univ (H' ∘ f) := hs.contMDiff.comp_contMDiffOn hf
  have hn (v : Tangent M x) :
      leviCivita G ((H' ∘ f) • Y) x v =
        (H'' (f x) * d f x v) • Y x + H' (f x) • leviCivita G Y x v := by
    have h := nabla_leibniz G (diff_scalar_on isOpen_univ (mem_univ x) hD)
      (diff_extend v) (diff_of_smooth isOpen_univ (mem_univ x) hg)
    unfold nabla act at h
    rw [extend_self,d_chain hf h2] at h
    exact h
  have htr : (∑ i, ∑ j, (gram G x (basis x))⁻¹ i j *
      (d f x (basis x i) * G.g x (Y x) (basis x j))) = gradSq G f x := by
    have hg' (v : Tangent M x) : G.g x (Y x) v = d f x v :=
      (G.symm x _ _).trans (metricDual M G x (mfderiv M.model 𝓘(ℝ,ℝ) f x).toLinearMap v)
    change _ = G.g x (Y x) (sharp G x (d f x))
    simp only [sharp, map_sum, map_smul, smul_eq_mul]
    simp only [hg']
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [laplacian,he,← htr]
  simp only [laplacian,divergence,traceMetric,hn,map_add,map_smul,LinearMap.add_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold Y
  ring

lemma mode (h : KernelCompact.result) (hc : Closed M) (hn : ConnectedSpace M)
    (hab : a < b) (hg : IsFlow g (Icc a b)) (hu : Kernel V a b q u) (hs : 0 < s)
    (grad : ∀ G : RiemannianMetric M, ∀ f, ScalarOn M univ f →
      VectorFieldOn M univ (Geometry.gradient G f))
    (lap : ∀ G : RiemannianMetric M, ∀ f, ScalarOn M univ f →
      ScalarOn M univ (laplacian G f))
    (joint : ∀ f, ScalarOn M univ f → ContinuousOn
      (fun p : ℝ × M => laplacian (g p.1) f p.2) (Icc a b ×ˢ univ))
    (f : M → ℝ) (hf : ScalarOn M univ f) (hz : f q = 0) (k : ℝ) (hk : 0 ≤ k)
    (hen : gradSq (g b) f q = k)
    (H J : ℝ → ℝ) (hH : ContDiff ℝ ∞ H) (hJ : ContDiff ℝ ∞ J)
    (dH : ∀ z, HasDerivAt H (J z) z) (dJ : ∀ z, HasDerivAt J (-H z) z)
    (bH : ∀ z, |H z| ≤ 1) (bJ : ∀ z, |J z| ≤ 1) :
    Tendsto (fun ε : ℝ => test V u (fun x => H (ε⁻¹ * f x)) (b-ε^2*s))
      (𝓝[>] (0:ℝ)) (𝓝 (Real.exp (-s*k) * H 0)) := by
  let A := fun t => gradSq (g t) f
  let B := fun t => laplacian (g t) f
  have sq (t x) : A t x = laplacian (g t) (fun y => f y * f y) x / 2 - f x * B t x := by
    have he := lap_chain (g t) hf (grad _ _ hf)
      (H := fun z => z * z) (H' := fun z => z + z) (H'' := fun _ => 2)
      (by fun_prop) (fun z => by simpa [Pi.mul_def] using (hasDerivAt_id' z).mul (hasDerivAt_id' z))
      (fun z => by simpa [Pi.add_def,one_add_one_eq_two] using (hasDerivAt_id' z).add (hasDerivAt_id' z)) x
    unfold A B
    rw [Function.comp_def] at he
    rw [he]
    ring
  have ha : ContinuousOn (fun p : ℝ × M => A p.1 p.2) (Icc a b ×ˢ univ) := by
    simp_rw [sq, div_eq_mul_inv]
    exact ((joint _ (hf.mul hf)).mul continuousOn_const).sub
      (((continuousOn_univ.mp hf.continuousOn).comp continuous_snd).continuousOn.mul (joint _ hf))
  have ha' : ScalarOn M univ (A b) := by
    rw [show A b = _ from funext (sq b)]
    simp_rw [div_eq_mul_inv]
    exact ((lap _ _ (hf.mul hf)).mul contMDiffOn_const).sub (hf.mul (lap _ _ hf))
  let F := fun (ε : ℝ) x => H (ε⁻¹ * f x)
  have hF (ε : ℝ) : ScalarOn M univ (F ε) :=
    hH.contMDiff.comp_contMDiffOn (contMDiffOn_const.mul hf)
  rw [← hen]
  refine mode_limit h hc hn hab hg hu hs F A B (H 0) ha (joint _ hf) ha'
    (by unfold A; rw [hen]; exact hk) hF (by simp [F,hz]) (fun ε t =>
      continuousOn_univ.mp (lap _ _ (hF ε)).continuousOn) ?_
  intro ε hp t x
  have he := lap_chain (g t) hf (grad _ _ hf)
    (H := fun z => H (ε⁻¹ * z)) (H' := fun z => J (ε⁻¹ * z) * ε⁻¹)
    (H'' := fun z => -H (ε⁻¹ * z) * ε⁻¹ * ε⁻¹)
    (by fun_prop)
    (fun z => by simpa [Function.comp_def] using (dH (ε⁻¹*z)).comp z ((hasDerivAt_id' z).const_mul ε⁻¹))
    (fun z => by simpa [Function.comp_def] using ((dJ (ε⁻¹*z)).comp z ((hasDerivAt_id' z).const_mul ε⁻¹)).mul_const ε⁻¹) x
  have hident : ε^2 * -laplacian (g t) (F ε) x - A b q * F ε x =
      (A t x - A b q) * H (ε⁻¹ * f x) - ε * B t x * J (ε⁻¹ * f x) := by
    rw [Function.comp_def] at he
    unfold F A B
    rw [he]
    field_simp
    ring
  rw [hident, Real.norm_eq_abs]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (bH _)
  · rw [abs_mul,abs_mul,abs_of_pos hp]
    exact mul_le_of_le_one_right (by positivity) (bJ _)
open KernelDuality KernelInterior.Coordinates
lemma nativeIntegral (hc : Closed M) {G : RiemannianMetric M} (V : Volume G)
    (q : M) {K : Set M} (hk : IsCompact K) (hs : K ⊆ (Sobolev.chart q).source)
    {f : M → ℝ} (hf : Continuous f) :
    (∫ x in K, f x ∂V.measure.μ) =
      ∫ y in Sobolev.chart q '' K, Sobolev.rho V.density q ((Sobolev.chart q).symm y) *
        f ((Sobolev.chart q).symm y) := by
  let c := openChart hc q
  let S := c '' K
  have hS : MeasurableSet S := (hk.image_of_continuousOn (c.continuousOn.mono hs)).measurableSet
  have hT : S ⊆ c.target := image_subset_iff.mpr (hs.trans c.mapsTo)
  let r := fun y => ENNReal.ofReal (Sobolev.rho V.density q (c.symm y))
  have hr : AEMeasurable r (volume.restrict c.target) :=
    (ENNReal.continuous_ofReal.comp_continuousOn
      ((KernelInterior.rho_cont V q).comp c.continuousOn_symm c.mapsTo_symm)).aemeasurable
        c.open_target.measurableSet
  have hm := c.continuousOn.aemeasurable (μ := V.measure.μ) c.open_source.measurableSet
  have hmap : Measure.map c (V.measure.μ.restrict c.source) =
      (volume.restrict c.target).withDensity r := V.measure.formula q
  have hfm : AEStronglyMeasurable (f ∘ c.symm) (Measure.map c (V.measure.μ.restrict c.source)) := by
    rw [hmap]
    exact ((hf.comp_continuousOn c.continuousOn_symm).aestronglyMeasurable
      c.open_target.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _)
  have he := setIntegral_map hS hfm hm
  have heq : c ⁻¹' S ∩ c.source = K := by
    ext x
    constructor
    · rintro ⟨⟨z,hz,hzx⟩,hx⟩
      exact c.injOn (hs hz) hx hzx ▸ hz
    exact fun hx => ⟨mem_image_of_mem c hx,hs hx⟩
  rw [Measure.restrict_restrict' c.open_source.measurableSet,heq,hmap,
    restrict_withDensity hS,Measure.restrict_restrict_of_subset hT,
    integral_withDensity_eq_integral_toReal_smul₀ (hr.mono_measure (Measure.restrict_mono_set _ hT))
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at he
  refine Eq.trans ?_ (he.symm.trans ?_)
  · apply setIntegral_congr_fun hk.measurableSet
    intro x hx
    simp only [Function.comp_apply,c.left_inv (hs hx)]
  apply setIntegral_congr_fun hS
  intro y hy
  have hp := rho_pos V.density q (c.mapsTo_symm (hT hy))
  simp only [r,ENNReal.toReal_ofReal hp.le,smul_eq_mul,Function.comp_apply]
  rfl

lemma piIntegral (K : Set (E M.dim)) (f : Model M → ℝ) :
    (∫ z in piEquiv M '' K, f z) = ∫ x in K, f (piEquiv M x) := by
  have hp : Measure.map (piEquiv M) volume = volume :=
    (PiLp.volume_preserving_ofLp (Fin M.dim)).map_eq
  have he := (piEquiv M).toHomeomorph.measurableEmbedding.setIntegral_map
    (μ := volume) f (piEquiv M '' K)
  change (∫ z in piEquiv M '' K, f z ∂Measure.map (piEquiv M) volume) =
    ∫ y in piEquiv M ⁻¹' (piEquiv M '' K), f (piEquiv M y) at he
  rwa [hp,preimage_image_eq _ (piEquiv M).injective] at he

def transition (q : M) (X : E M.dim → M) : Model M → Model M :=
  Sobolev.chart q ∘ X ∘ (piEquiv M).symm

def chartJacobian (q : M) (X : E M.dim → M) (x : E M.dim) : ℝ :=
  |(fderiv ℝ (transition q X) (piEquiv M x)).det|

set_option maxHeartbeats 900000 in
lemma newChartIntegral (hc : Closed M) {G : RiemannianMetric M} (V : Volume G) (q : M)
    (X : OpenPartialHomeomorph (E M.dim) M)
    (hs : X.target ⊆ (Sobolev.chart q).source)
    (hd : ∀ x ∈ X.source, DifferentiableAt ℝ (transition q X) (piEquiv M x))
    {K : Set (E M.dim)} (hk : IsCompact K) (hK : K ⊆ X.source)
    {f : M → ℝ} (hf : Continuous f) :
    (∫ x in X '' K, f x ∂V.measure.μ) =
      ∫ y in K, (chartJacobian q X y * Sobolev.rho V.density q (X y)) * f (X y) := by
  let c := Sobolev.chart q
  let T := transition q X
  let S := piEquiv M '' K
  have hx : ∀ x ∈ K, X x ∈ c.source := fun _ h => hs (X.map_source (hK h))
  have ht (x) : T (piEquiv M x) = c (X x) := by simp [T,transition,c]
  have heq : Sobolev.chart q '' (X '' K) = T '' S := by
    rw [image_image,show S = piEquiv M '' K from rfl,image_image]
    exact image_congr fun x _ => (ht x).symm
  have hi : InjOn T S := by
    rintro _ ⟨x,hx',rfl⟩ _ ⟨y,hy,rfl⟩ e
    rw [ht,ht] at e
    exact congrArg _ (X.injOn (hK hx') (hK hy) (c.injOn (hx x hx') (hx y hy) e))
  have hD : ∀ z ∈ S, HasFDerivWithinAt T (fderiv ℝ T z) S z := by
    rintro _ ⟨x,hx',rfl⟩
    exact (hd x (hK hx')).hasFDerivAt.hasFDerivWithinAt
  rw [nativeIntegral hc V q (hk.image_of_continuousOn (X.continuousOn.mono hK))
    (image_subset_iff.mpr hx) hf, heq,
    integral_image_eq_integral_abs_det_fderiv_smul volume
      (hk.image (piEquiv M).continuous).measurableSet hD hi]
  rw [piIntegral]
  apply setIntegral_congr_fun hk.measurableSet
  intro y hy
  dsimp only
  rw [ht,show (Sobolev.chart q).symm (c (X y)) = X y from c.left_inv (hx y hy),
    smul_eq_mul,mul_assoc]
  rfl


open scoped InnerProductSpace

lemma jacobianAtPole {G : RiemannianMetric M} (V : Volume G)
    (q : M) (X : E M.dim → M)
    (h : ∀ v w : Model M,
      G.g q (fderiv ℝ (transition q X) 0 v) (fderiv ℝ (transition q X) 0 w) =
        ⟪(piEquiv M).symm v, (piEquiv M).symm w⟫_ℝ) :
    chartJacobian q X 0 * Sobolev.rho V.density q q = 1 := by
  let L := fderiv ℝ (transition q X) 0
  have hq : q ∈ (Sobolev.chart q).source := mem_extChartAt_source q
  have hid : (tangentCoordChange M.model q q q).comp L = L := by
    ext v i
    rw [ContinuousLinearMap.comp_apply,tangentCoordChange_self hq]
  have hj := KernelInterior.jac_rho V hq L
  rw [hid] at hj
  unfold chartJacobian
  rw [map_zero,← hj]
  have hmat : (Matrix.of fun i j : Fin M.dim =>
      G.g q (L (Pi.single i 1)) (L (Pi.single j 1))) = 1 := by
    ext i j
    rw [Matrix.of_apply,h]
    change ⟪EuclideanSpace.single i 1, EuclideanSpace.single j 1⟫_ℝ = _
    rw [← EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_inner,
      PiLp.single_apply,Matrix.one_apply]
  rw [KernelInterior.coordJac,hmat,Matrix.det_one,Real.sqrt_one]

lemma densityContinuous (V : ∀ t, Volume (g t)) (hg : SmoothMetrics g (Icc a b)) (q : M) :
    ContinuousOn (fun p : ℝ × M => Sobolev.rho (V p.1).density q p.2)
      (Icc a b ×ˢ (Sobolev.chart q).source) := by
  have hr := (ratioJoint V hg b).continuousOn.mono
    (prod_mono (Subset.refl _) (subset_univ (Sobolev.chart q).source))
  have hs : ContinuousOn (fun p : ℝ × M => Sobolev.rho (V b).density q p.2)
      (Icc a b ×ˢ (Sobolev.chart q).source) :=
    (KernelInterior.rho_cont (V b) q).comp continuous_snd.continuousOn (fun _ hp => hp.2)
  apply (hr.mul hs).congr
  intro p hp
  exact (div_eq_iff (rho_pos (V b).density q hp.2).ne').mp (rhoRatio (V p.1) (V b) q hp.2)


set_option maxHeartbeats 1200000 in
theorem weak : weakType := by
  intro M hc hn g a b hab hg V q u hu X hx hsm hd s hs φ hφ hk
  obtain ⟨L,hL,hd⟩ := hd
  obtain ⟨c,h0,hq,heq,ht,hcsm,Z,hZ,hz,hdz,χ,hχ,hχq,hle,hχz⟩ :=
    coordinate_germ hc q X hx hsm L hd
  have hD (x) (hx : x ∈ c.source) :
      ContDiffAt ℝ ∞ (transition q c) (piEquiv M x) := by
    have h : ContDiffAt ℝ ∞ (Sobolev.chart q ∘ c) ((piEquiv M).symm (piEquiv M x)) := by
      simpa using hcsm x hx
    exact h.comp _ (piEquiv M).symm.contDiff.contDiffAt
  let ρ := fun t x => chartJacobian q c x * Sobolev.rho (V t).density q (c x)
  have hρ : ρ b 0 = 1 := by
    unfold ρ
    rw [hq]
    apply jacobianAtPole
    have hdc : HasFDerivAt (Sobolev.chart q ∘ c) (L : E M.dim →L[ℝ] Model M) 0 :=
      hd.congr_of_eventuallyEq (heq.symm.fun_comp _)
    have ht' : HasFDerivAt (transition q c)
        ((L : E M.dim →L[ℝ] Model M).comp (piEquiv M).symm.toContinuousLinearMap) 0 :=
      (show HasFDerivAt (Sobolev.chart q ∘ c) (L : E M.dim →L[ℝ] Model M)
        ((piEquiv M).symm 0) by simpa only [map_zero] using hdc).comp _ (piEquiv M).symm.hasFDerivAt
    intro v w
    rw [ht'.fderiv]
    exact hL _ _
  have hcont : ContinuousOn (fun p : ℝ × E M.dim => ρ p.1 p.2) (Icc a b ×ˢ c.source) := by
    have hj : ContinuousOn (chartJacobian q c) c.source := by
      intro x hx'
      exact ((ContinuousLinearMap.continuous_det.continuousAt.comp
        (((hD x hx').continuousAt_fderiv (by simp)).comp (piEquiv M).continuous.continuousAt)).abs).continuousWithinAt
    have hy : ContinuousOn (fun p : ℝ × E M.dim => c p.2) (Icc a b ×ˢ c.source) :=
      c.continuousOn.comp continuous_snd.continuousOn (fun _ hp => hp.2)
    exact (hj.comp continuous_snd.continuousOn (fun _ hp => hp.2)).mul
      ((densityContinuous V hg.1 q).comp (continuous_fst.continuousOn.prodMk hy)
        (fun _ hp => ⟨hp.1,ht (c.map_source hp.2)⟩))
  have est := (properties KernelCompact.existsUnique hc hn hab hg hu).1
  refine chart_transfer hc hab hs hu est X c h0 hq heq ρ hρ hcont
    (fun t _ _ hK hS _ hf => newChartIntegral hc (V t) q c ht
      (fun x hx => (hD x hx).differentiableAt (by simp)) hK hS hf)
    Z hZ.continuous χ hχ hχq hle hχz hφ hk ?_
  let Y := fun (ε : ℝ) (x : M) => ε⁻¹ • Z x
  have hy (ε) : Continuous (Y ε) := by
    have := hZ.continuous
    unfold Y
    fun_prop
  have hphase (ε : ℝ) (x : M) (w : E M.dim) :
      ⟪Y ε x,w⟫_ℝ = ε⁻¹ * ⟪w,Z x⟫_ℝ := by
    rw [real_inner_comm, show Y ε x = ε⁻¹ • Z x from rfl, real_inner_smul_right]
  have hf (w : E M.dim) : ScalarOn M univ (fun x => ⟪w,Z x⟫_ℝ) :=
    ((innerSL ℝ w).contDiff.contMDiff.comp hZ).contMDiffOn
  have hm (w : E M.dim) := mode KernelCompact.existsUnique hc hn hab hg hu hs
    (fun G _ h => gradient_smooth G h) (fun G _ h => lapSmooth G h)
    (fun _ h => (lapJoint (convex_Icc a b) hg.1 (fixed h)).continuousOn)
    _ (hf w) (by simp [hz]) _ (sq_nonneg _) (phase_energy hc (g b) q L hL Z hdz w)
  refine weak_coordinates hab hs hu Y hy ?_ ?_ hφ hk
  · intro w
    simp_rw [hphase]
    simpa using hm w Real.cos (fun z => -Real.sin z) Real.contDiff_cos Real.contDiff_sin.neg
      Real.hasDerivAt_cos (fun z => (Real.hasDerivAt_sin z).neg)
      Real.abs_cos_le_one (fun z => by simpa using Real.abs_sin_le_one z)
  · intro w
    simp_rw [hphase]
    simpa using hm w Real.sin Real.cos Real.contDiff_sin Real.contDiff_cos
      Real.hasDerivAt_sin Real.hasDerivAt_cos Real.abs_sin_le_one Real.abs_cos_le_one

end IndexGeometry.GEO12.TerminalWeakGaussian
