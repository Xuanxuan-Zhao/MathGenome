import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D01_LEVI
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SingularWeight
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.RadialMeans
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C03_CARTAN_THULLEN
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C03_DISTANCE

import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.SingularWeight
noncomputable section
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal
namespace FourVolumes.AN05
namespace Levi
open Radial
variable {n : ℕ}

lemma meanLower {U : Set (Cn n)} {u : Cn n → ℂ} (ho : IsOpen U)
    (hu : HolomorphicOn u U) {x : Cn n} {s : ℝ} (hs : 0 < s)
    (hb : euclideanClosedBall x s ⊆ U) (hx : 1 ≤ ‖u x‖) :
    ENNReal.ofReal ((ballLaw n).real univ) ≤
      ∫⁻ y, ‖u (x + s • y)‖ₑ ^ 2 ∂ballLaw n := by
  have law : IsAveragingLaw (ballLaw n) := .inr (.inl rfl)
  obtain ⟨hr,er⟩ := (holomorphicMeans ho hu).1 hs.le hb _ law
  obtain ⟨hi,ei⟩ := (holomorphicMeans ho hu).2 hs.le hb _ law
  let f := fun y : Cn n => 2 * (u x).re * (u (x + s • y)).re +
    2 * (u x).im * (u (x + s • y)).im - ‖u x‖ ^ 2
  have hf : Integrable f (ballLaw n) :=
    ((hr.const_mul _).add (hi.const_mul _)).sub (integrable_const _)
  have he : (∫ y, f y ∂ballLaw n) = (ballLaw n).real univ * ‖u x‖ ^ 2 := by
    unfold f
    have hg : Integrable (fun y : Cn n => 2 * (u x).re * (u (x + s • y)).re + 2 * (u x).im * (u (x + s • y)).im) (ballLaw n) := (hr.const_mul _).add (hi.const_mul _)
    rw [integral_sub hg (integrable_const _),
      integral_add (hr.const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul, er, ei, integral_const, smul_eq_mul, Complex.sq_norm,
      Complex.normSq_apply]
    ring
  have hl : (ballLaw n).real univ ≤ ∫ y, f y ∂ballLaw n := by
    rw [he]
    exact le_mul_of_one_le_right measureReal_nonneg (one_le_pow₀ hx)
  refine (ENNReal.ofReal_le_ofReal (hl.trans (integral_mono hf hf.pos_part
    (fun y => le_max_left _ _)))).trans ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf.pos_part (ae_of_all _ fun y => le_max_right _ _)]
  apply lintegral_mono
  intro y
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine max_le ?_ (sq_nonneg _)
  unfold f
  simp only [Complex.sq_norm, Complex.normSq_apply]
  nlinarith [sq_nonneg ((u x).re - (u (x + s • y)).re),
    sq_nonneg ((u x).im - (u (x + s • y)).im)]

def scale (n : ℕ) (s : ℝ) := |(s ^ Module.finrank ℝ (Cn n))⁻¹|

lemma changeBall {x : Cn n} {s : ℝ} (hs : 0 < s) {L : Set (Cn n)}
    (hb : euclideanClosedBall x s ⊆ L) (g : Cn n → ℝ≥0∞) :
    (∫⁻ y, g (x + s • y) ∂ballLaw n) ≤
      ENNReal.ofReal (scale n s) * ∫⁻ z in L, g z ∂lebesgueVolume n := by
  let T := fun y : Cn n => x + s • y
  have ht : MeasurableEmbedding T :=
    ((Homeomorph.smulOfNeZero s hs.ne').trans (Homeomorph.addLeft x)).measurableEmbedding
  have hp : T ⁻¹' euclideanBall x s = euclideanBall 0 1 := by
    ext y
    simp only [T, mem_preimage, euclideanBall, mem_ofPred_eq, euclideanDist,
      add_sub_cancel_left, sub_zero, len_smul, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_iff_lt_one_right hs
  have hm : MeasurableSet (euclideanBall x s) :=
    (isOpen_lt (len_cont.comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have he : (lebesgueVolume n).map T = ENNReal.ofReal (scale n s) • lebesgueVolume n := by
    unfold lebesgueVolume scale
    rw [show T = (fun y => x + y) ∘ (fun y : Cn n => s • y) from rfl,
      ← Measure.map_map (by fun_prop) (by fun_prop), Measure.map_addHaar_smul _ hs.ne',
      Measure.map_smul _ (by fun_prop), map_add_left_eq_self]
  rw [← ht.lintegral_map g, ballLaw, ← hp, ← Measure.restrict_map ht.measurable hm,
    he, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right (lintegral_mono_set (fun z hz =>
    hb (show euclideanDist z x ≤ s from le_of_lt hz))) _

lemma unweight {D L : Set (Cn n)} (hl : IsCompact L) (hd : L ⊆ D)
    {ρ : Cn n → ℝ} {a : Cn n} {A B M C t : ℝ} (hA : 0 < A)
    (ha : ∀ z ∈ L, euclideanDist z a ^ (2*n) ≤ A)
    (hb : ∀ z ∈ L, euclideanLength z ^ 2 ≤ B)
    (hm : ∀ z ∈ L, ρ z ≤ M) (ht : 0 < t) (u : Cn n → ℂ)
    (h : (∫⁻ z in D, ‖u z‖ₑ ^ 2 *
          (ENNReal.ofReal (Real.exp (-(euclideanLength z ^ 2 + t * ρ z))) /
            ENNReal.ofReal (euclideanDist z a) ^ (2 * n)) ∂lebesgueVolume n)
          ≤ ENNReal.ofReal (C * Real.exp (-t * (M + 1)))) :
    (∫⁻ z in L, ‖u z‖ₑ ^ 2 ∂lebesgueVolume n) ≤
      ENNReal.ofReal (A * C * Real.exp B * Real.exp (-t)) := by
  have eq : A * C * Real.exp B * Real.exp (-t) =
      (A * Real.exp (B + t*M)) * (C * Real.exp (-t * (M+1))) := by
    rw [mul_mul_mul_comm A, mul_assoc (A * C), ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [eq, ENNReal.ofReal_mul (by positivity)]
  refine le_trans ?_ (mul_le_mul_right ((lintegral_mono_set hd).trans h) _)
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' hl.measurableSet
  intro z hz
  rw [mul_left_comm]
  apply le_mul_of_one_le_right (bot_le)
  rw [div_eq_mul_inv, ← mul_assoc, ← div_eq_mul_inv, ← ENNReal.ofReal_mul (by positivity)]
  apply (ENNReal.le_div_iff_mul_le (.inr (by positivity)) (.inr ENNReal.ofReal_ne_top)).mpr
  rw [one_mul, ← ENNReal.ofReal_pow (show 0 ≤ euclideanDist z a from len_nonneg _),
    mul_assoc, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  refine (ha z hz).trans (le_mul_of_one_le_right hA.le (Real.one_le_exp_iff.mpr ?_))
  linarith [hb z hz, mul_le_mul_of_nonneg_left (hm z hz) ht.le]

lemma whole : IsPseudoconvex (univ : Set (Cn n)) := by
  refine ⟨fun z => euclideanLength z ^ 2, (len_cont.pow 2).continuousOn,
    Boundary.qpsh isOpen_univ, ?_⟩
  intro c
  refine ⟨euclideanClosedBall 0 (Real.sqrt c), Radial.compact _ (Real.sqrt_nonneg _),
    subset_univ _, ?_⟩
  intro z hz
  change euclideanLength (z - 0) ≤ Real.sqrt c
  rw [sub_zero]
  exact Real.le_sqrt_of_sq_le (le_of_lt hz.2)

lemma smallFactor (p m : ℝ) (hm : 0 < m) :
    ∃ t : ℝ, 0 < t ∧ p * Real.exp (-t) < m := by
  obtain ⟨t,ht,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_gt_atTop (p / m)))).exists
  refine ⟨t,ht,?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _), mul_comm m]
  exact (div_lt_iff₀ hm).mp he

lemma radius {K L : Set (Cn n)} (hk : IsCompact K) (hi : K ⊆ interior L) :
    ∃ s : ℝ, 0 < s ∧ ∀ x ∈ K, euclideanClosedBall x s ⊆ L := by
  obtain ⟨s,hs,h⟩ := hk.exists_cthickening_subset_open isOpen_interior hi
  refine ⟨s,hs,?_⟩
  intro x hx y hy
  apply interior_subset (h (mem_cthickening_of_dist_le y x s K hx ?_))
  rw [dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg hs.le).mpr
  intro i
  exact le_trans (Real.le_sqrt_of_sq_le (Finset.single_le_sum
    (f := fun j => ‖(y-x) j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) hy

lemma convexity (solve : SingularWeight.Expected.solve) {D : Set (Cn n)}
    (hD : IsDomain D) (hp : IsPseudoconvex D) : IsHolomorphicallyConvex D := by
  obtain ⟨ρ,hρ⟩ := hp
  refine ⟨hD,?_⟩
  intro K hd hn hk
  obtain ⟨L,hl,hi,hld⟩ := exists_compact_between hk hD.1 hd
  have hkl : K ⊆ L := hi.trans interior_subset
  have hln := hn.mono hkl
  obtain ⟨s,hs,hball⟩ := radius hk hi
  obtain ⟨b,hb,hm⟩ := hl.exists_isMaxOn hln (hρ.1.mono hld)
  have hmax : IsGreatest (ρ '' L) (ρ b) := by
    refine ⟨mem_image_of_mem _ hb,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact hm hz
  obtain ⟨w,_,hw⟩ := hl.exists_isMaxOn hln (len_cont.pow 2).continuousOn
  have bound : ∀ a ∈ holomorphicHull D K, ρ a ≤ ρ b + 2 := by
    intro a ha
    by_contra! hbig
    obtain ⟨r,χ,C,_,hr,_,hsupp,hχ,_,hc,hsol⟩ :=
      solve ⟨D,hD.1⟩ ρ hρ K L hn hk hi hl hld _ hmax a ha.1 hbig
    obtain ⟨v,_,hv⟩ := hl.exists_isMaxOn hln
      (show Continuous (fun z => euclideanDist z a ^ (2*n)) from
        (len_cont.comp (continuous_id.sub continuous_const)).pow _).continuousOn
    let A := euclideanDist v a ^ (2*n) + 1
    let B := euclideanLength w ^ 2
    have hA : 0 < A := by
      have : 0 ≤ euclideanDist v a := len_nonneg _
      unfold A
      positivity
    have hmass : 0 < (ballLaw n).real univ :=
      ENNReal.toReal_pos ballMass.ne' (measure_ne_top _ _)
    obtain ⟨t,ht,htiny⟩ := smallFactor (scale n s * (A * C * Real.exp B)) _ hmass
    obtain ⟨u,U,ho,hU,_,hu,hua,hF,hest⟩ := hsol t ht
    have hsmall := unweight hl hld hA (fun z hz => (hv hz).trans (le_add_of_nonneg_right
      zero_le_one)) (B := B) (fun z hz => hw hz) (fun z hz => hm hz) ht u hest
    obtain ⟨x,hx,ex⟩ := Hull.exists_norm_maximizer hd hn hk hF
    have hxχ : χ x = 0 := by
      by_contra h
      exact (hr (hsupp (subset_tsupport χ h))).2 (hkl hx)
    have hxlarge := ha.2 _ hF
    rw [ex, Pi.sub_apply, Pi.sub_apply, hχ.self_of_nhds, hua, hxχ, sub_zero, zero_sub,
      norm_neg, norm_one] at hxlarge
    have hxu := (hball x hx).trans ((subset_insert a L).trans hU)
    have hle := (meanLower ho hu hs hxu hxlarge).trans
      ((changeBall hs (hball x hx) (fun z => ‖u z‖ₑ ^ 2)).trans (mul_le_mul_right hsmall _))
    rw [← ENNReal.ofReal_mul (show 0 ≤ scale n s from abs_nonneg _), ← mul_assoc] at hle
    exact (not_lt_of_ge hle) ((ENNReal.ofReal_lt_ofReal_iff hmass).mpr htiny)
  obtain ⟨T,hT,hTD,hsub⟩ := hρ.2.2 (ρ b + 3)
  obtain ⟨F,hF,he⟩ := isClosed_induced_iff.mp (Hull.hullRelativelyClosed hD hd hn hk)
  have eq : holomorphicHull D K = T ∩ F := by
    ext z
    have hz (h : z ∈ D) : z ∈ F ↔ z ∈ holomorphicHull D K := Set.ext_iff.mp he ⟨z,h⟩
    exact ⟨fun h => ⟨hsub ⟨h.1, by linarith [bound z h]⟩, (hz h.1).mpr h⟩,
      fun h => (hz (hTD h.1)).mp h.2⟩
  rw [eq]
  exact hT.inter_right hF

end Levi

theorem leviProblem_conditional (solve : SingularWeight.Expected.solve) :
    Expected.leviProblem := by
  intro n D hD
  refine ⟨⟨Levi.convexity solve hD, ?_⟩, (cartanThullen hD).symm⟩
  intro hc
  by_cases h : D = univ
  · subst D
    exact Levi.whole
  exact (boundaryDistance hc h).2

end FourVolumes.AN05

theorem _root_.«FourVolumes».«AN05».«leviProblem» : _root_.«FourVolumes».«AN05».«Expected».«leviProblem» :=
  @_root_.«FourVolumes».«AN05».«leviProblem_conditional» (@_root_.«FourVolumes».«AN05».«SingularWeight».«solve»)
