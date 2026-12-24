import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiReflection
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarmonicReflection
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.LocalConjugateRegularity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch13.HarnackInequality
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.MeasureTheory.Measure.Hausdorff

open Set Filter Metric Complex InnerProductSpace MeasureTheory
open scoped Topology ComplexConjugate
attribute [local instance] Classical.propDecidable
noncomputable section

namespace YeChenII

private theorem disk_mem {z : ℂ} :
    z ∈ DiskSpec.unitDisk ↔ ‖z‖ < 1 := by
  simp [DiskSpec.unitDisk, DiskSpec.disk]

private theorem circle_mem {z : ℂ} :
    z ∈ DiskSpec.unitCircle ↔ ‖z‖ = 1 := by
  simp [DiskSpec.unitCircle, DiskSpec.unitDisk, DiskSpec.disk,
    frontier_ball _ (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Properness gives a continuous modulus after assigning value one on the
complement of the domain. -/
private theorem continuous_inverseModulus {Ω : Set ℂ} {g v : ℂ → ℂ}
    (h : D12Complex.BiholomorphicPair Ω DiskSpec.unitDisk g v) :
    Continuous (fun z => if z ∈ Ω then ‖g z‖ else 1) := by
  classical
  rcases h with ⟨⟨ho, hg⟩, ⟨_, hv⟩, hmap, hback, hleft, _⟩
  let N : ℂ → ℝ := fun z => if z ∈ Ω then ‖g z‖ else 1
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ Ω
  · have he : N =ᶠ[𝓝 z] (fun w => ‖g w‖) :=
      (show ∀ᶠ w in 𝓝 z, w ∈ Ω from ho.mem_nhds hz).mono fun w hw => ite_eq_left hw
    exact ((hg z hz).continuousAt.norm.congr he.symm)
  have hNz : N z = 1 := ite_eq_right hz
  change Tendsto N (𝓝 z) (𝓝 (N z))
  rw [hNz]
  apply tendsto_order.2
  constructor
  · intro t ht
    have hsub : closedBall (0 : ℂ) t ⊆ DiskSpec.unitDisk := fun w hw =>
      disk_mem.mpr (((mem_closedBall_zero_iff.mp hw)).trans_lt ht)
    have hc : IsCompact (v '' closedBall 0 t) :=
      (isCompact_closedBall (0 : ℂ) t).image_of_continuousOn fun w hw =>
        (hv w (hsub hw)).continuousAt.continuousWithinAt
    have hnot : z ∉ v '' closedBall 0 t := by
      rintro ⟨w, hw, rfl⟩
      exact hz (hback (hsub hw))
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hnot] with w hw
    by_cases hwΩ : w ∈ Ω
    · rw [show N w = ‖g w‖ from ite_eq_left hwΩ]
      by_contra! hh
      exact hw ⟨g w, mem_closedBall_zero_iff.mpr hh, hleft hwΩ⟩
    · simpa [N, hwΩ] using ht
  · intro t ht
    exact Eventually.of_forall fun w => by
      by_cases hw : w ∈ Ω
      · rw [show N w = ‖g w‖ from ite_eq_left hw]
        exact (disk_mem.mp (hmap hw)).trans ht
      · simpa [N, hw] using ht

private theorem upper_odd_extension {R : ℝ} {f : ℂ → ℂ} {u : ℂ → ℝ}
    (hR : 0 < R)
    (hf : D12Complex.HolomorphicOn {z | ‖z‖ < R ∧ 0 < z.im} f)
    (hc : ContinuousOn u {z | ‖z‖ < R ∧ 0 ≤ z.im})
    (hzero : ∀ z : ℂ, ‖z‖ < R → z.im = 0 → u z = 0)
    (hu : ∀ z : ℂ, ‖z‖ < R → 0 < z.im →
      0 < ‖f z‖ ∧ ‖f z‖ < 1 ∧ u z = Real.log ‖f z‖) :
    ∃ s : ℝ, 0 < s ∧ s ≤ R ∧ ∃ H : ℂ → ℂ,
      D12Complex.HolomorphicOn (ball 0 s) H ∧
      (∀ z ∈ ball (0 : ℂ) s, 0 < z.im → H z = f z) ∧
      (∀ z ∈ ball (0 : ℂ) s, (‖H z‖ < 1 ↔ 0 < z.im) ∧ (‖H z‖ = 1 ↔ z.im = 0)) ∧
      deriv H 0 ≠ 0 := by
  let D : Set ℂ := {z | ‖z‖ < R ∧ 0 < z.im}
  have hlog : D12Complex.HarmonicOn D u := by
    apply (D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd D u hf.1).2
    intro z hz
    have he : u =ᶠ[𝓝 z] (fun w => Real.log ‖f w‖) :=
      (show ∀ᶠ w in 𝓝 z, w ∈ D from hf.1.mem_nhds hz).mono fun w hw => (hu w hw.1 hw.2).2.2
    have ha : AnalyticAt ℂ f z :=
      (show DifferentiableOn ℂ f D from fun w hw =>
        (hf.2 w hw).differentiableWithinAt).analyticAt (hf.1.mem_nhds hz)
    exact (harmonicAt_congr_nhds he).2
      (ha.harmonicAt_log_norm (norm_pos_iff.mp (hu z hz.1 hz.2).1))
  let U := Specs.D12Complex.Ch13.HarmonicReflection.oddReflection_value u
  have hU : D12Complex.HarmonicOn (ball (0 : ℂ) R) U :=
    D12Complex.HarmonicReflection.harmonic_oddReflection R u hR hlog hc hzero
  obtain ⟨s, hs, hsub, w, _, hhol⟩ :=
    D12Complex.LocalConjugateRegularity.local_conjugate _ U hU 0 (mem_ball_self hR)
  have hsR : s ≤ R := by
    by_contra! hlt
    have hmem : (R : ℂ) ∈ ball 0 s := by
      simpa [mem_ball_zero_iff, abs_of_pos hR] using hlt
    simpa [mem_ball_zero_iff, abs_of_pos hR] using hsub hmem
  let P : ℂ → ℂ := fun z => (U z : ℂ) + I * (w z : ℂ)
  have hP : D12Complex.HolomorphicOn (ball 0 s) P := hhol
  have hPre (z : ℂ) : (P z).re = U z := by simp [P, mul_re]
  have hUpos {z : ℂ} (hz : 0 < z.im) : U z = u z := by
    simp [U, Specs.D12Complex.Ch13.HarmonicReflection.oddReflection_value, hz]
  have hUzero {z : ℂ} (hz : z.im = 0) : U z = 0 := by
    simp [U, Specs.D12Complex.Ch13.HarmonicReflection.oddReflection_value, hz]
  have hUlt {z : ℂ} (hz : z ∈ ball 0 s) (hi : 0 < z.im) : U z < 0 := by
    rw [hUpos hi, (hu z ((mem_ball_zero_iff.mp hz).trans_le hsR) hi).2.2]
    exact Real.log_neg (hu z ((mem_ball_zero_iff.mp hz).trans_le hsR) hi).1
      (hu z ((mem_ball_zero_iff.mp hz).trans_le hsR) hi).2.1
  have hUgt {z : ℂ} (hz : z ∈ ball 0 s) (hi : z.im < 0) : 0 < U z := by
    have hj : 0 < (conj z).im := by simpa using neg_pos.mpr hi
    have hzc : ‖conj z‖ < R := by
      simpa using (mem_ball_zero_iff.mp hz).trans_le hsR
    have he := Real.log_neg (hu (conj z) hzc hj).1 (hu (conj z) hzc hj).2.1
    rw [← (hu (conj z) hzc hj).2.2] at he
    simpa [U, Specs.D12Complex.Ch13.HarmonicReflection.oddReflection_value,
      not_lt.mpr hi.le, hi] using neg_pos.mpr he
  let B : Set ℂ := ball 0 s ∩ {z | 0 < z.im}
  have hBopen : IsOpen B := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hBconv : Convex ℝ B := (convex_ball _ _).inter
    (convex_halfSpace_im_gt 0)
  have hBD : B ⊆ D := fun z hz => ⟨(mem_ball_zero_iff.mp hz.1).trans_le hsR, hz.2⟩
  let q : ℂ → ℂ := fun z => f z / Complex.exp (P z)
  have hq : DifferentiableOn ℂ q B := by
    intro z hz
    exact (((hf.2 z (hBD hz)).div
      (Complex.differentiable_exp.differentiableAt.comp z (hP.2 z hz.1))
      (Complex.exp_ne_zero _))).differentiableWithinAt
  have hqnorm (z : ℂ) (hz : z ∈ B) : ‖q z‖ = 1 := by
    change ‖f z / Complex.exp (P z)‖ = 1
    rw [norm_div, Complex.norm_exp, hPre, hUpos hz.2, (hu z (hBD hz).1 hz.2).2.2,
      Real.exp_log (hu z (hBD hz).1 hz.2).1, div_self (ne_of_gt (hu z (hBD hz).1 hz.2).1)]
  let p : ℂ := (s / 2 : ℝ) * I
  have hp : p ∈ B := by
    constructor
    · simpa [p, mem_ball_zero_iff, norm_mul, abs_of_pos hs] using half_lt_self hs
    · simpa [p, mul_im] using half_pos hs
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hBconv.isPreconnected
    hBopen hq hp (show IsMaxOn (norm ∘ q) B p from fun z hz => by
      change ‖q z‖ ≤ ‖q p‖
      rw [hqnorm z hz, hqnorm p hp])
  let H : ℂ → ℂ := fun z => q p * Complex.exp (P z)
  have hH : D12Complex.HolomorphicOn (ball 0 s) H := by
    refine ⟨isOpen_ball, fun z hz => ?_⟩
    exact (Complex.differentiable_exp.differentiableAt.comp z (hP.2 z hz)).const_mul _
  have hHnorm (z : ℂ) : ‖H z‖ = Real.exp (U z) := by
    change ‖q p * Complex.exp (P z)‖ = _
    rw [norm_mul, hqnorm p hp, Complex.norm_exp, hPre, one_mul]
  refine ⟨s, hs, hsR, H, hH, ?_, ?_, ?_⟩
  · intro z hz hi
    have he : q z = q p := hconst (show z ∈ B from ⟨hz, hi⟩)
    change q p * Complex.exp (P z) = f z
    rw [← he]
    exact div_mul_cancel₀ _ (Complex.exp_ne_zero _)
  · intro z hz
    rw [hHnorm, ← Real.exp_zero, Real.exp_lt_exp, Real.exp_injective.eq_iff]
    rcases lt_trichotomy z.im 0 with hi | hi | hi
    · have := hUgt hz hi
      simp [not_lt.mpr hi.le, this.not_gt, hi.ne, this.ne']
    · simp [hi, hUzero hi]
    · simp [hi, hUlt hz hi, (hUlt hz hi).ne, hi.ne']
  · let d : ℝ := s / 4
    have hd : 0 < d := by dsimp [d]; positivity
    let c : ℂ := (d : ℂ) * I
    have hcn : ‖c‖ = d := by simp [c, abs_of_pos hd]
    have hci : c.im = d := by simp [c, mul_im]
    have hdisk : ball c d ⊆ B := by
      intro z hz
      have hzdist : ‖z - c‖ < d := by simpa [dist_eq_norm] using hz
      refine ⟨mem_ball_zero_iff.mpr ?_, ?_⟩
      · calc
          ‖z‖ = ‖z - c + c‖ := by rw [sub_add_cancel]
          _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
          _ < s := by rw [hcn]; dsimp [d] at *; linarith
      · change 0 < z.im
        have hh := Complex.abs_im_le_norm (z - c)
        rw [sub_im, hci] at hh
        linarith [neg_abs_le (z.im - d)]
    have hl : D12Complex.HarmonicOn (ball c d) (fun z => -U z) := by
      apply (D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd
        _ _ isOpen_ball).2
      intro z hz
      exact ((D12Complex.HarmonicFoundation.harmonicOn_iff_harmonicOnNhd
        _ _ isOpen_ball).1 hU z (hsub (hdisk hz).1)).neg
    have hnon (z : ℂ) (hz : z ∈ ball c d) : 0 ≤ -U z :=
      neg_nonneg.mpr (hUlt (hdisk hz).1 (hdisk hz).2).le
    let k := -U c / (2 * d)
    have hk : 0 < k := div_pos
      (neg_pos.mpr (hUlt (hdisk (mem_ball_self hd)).1 (by rw [hci]; exact hd)))
      (by positivity)
    have hbound (t : ℝ) (ht : 0 < t) (htd : t < d) :
        k * t ≤ -U ((t : ℂ) * I) := by
      have hn : ‖(t : ℂ) * I - c‖ = d - t := by
        rw [show (t : ℂ) * I - c = ((t - d : ℝ) : ℂ) * I by push_cast; ring,
          norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr htd)]
        ring
      have hmem : (t : ℂ) * I ∈ ball c d := by
        rw [mem_ball, dist_eq_norm, hn]
        linarith
      have hh := (D12Complex.HarnackInequality.harnack_disk _ c d hd hl hnon _ hmem).1
      rw [hn, show d - (d - t) = t by ring] at hh
      refine le_trans ?_ hh
      rw [show k * t = (t / (2 * d)) * (-U c) by dsimp [k]; ring]
      apply mul_le_mul_of_nonneg_right _ (hnon c (mem_ball_self hd))
      exact div_le_div_of_nonneg_left ht.le (by linarith) (by linarith)
    have hP' := (hP.2 0 (mem_ball_self hs)).hasDerivAt
    have hPnz : deriv P 0 ≠ 0 := by
      intro hbad
      rw [hbad] at hP'
      have hzeroD : HasFDerivAt (𝕜 := ℝ) P 0 0 := by
        simpa using hP'.hasFDerivAt.restrictScalars ℝ
      have hline : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I 0 :=
        (ofRealCLM.hasFDerivAt.hasDerivAt).mul_const I |>.congr_deriv (by simp)
      have hreal' : HasDerivAt (fun t : ℝ => -U ((t : ℂ) * I)) 0 0 := by
        have h' : HasFDerivAt P (0 : ℂ →L[ℝ] ℂ) (((0 : ℝ) : ℂ) * I) := by
          simpa using hzeroD
        have hcomp : HasDerivAt (fun t : ℝ => P ((t : ℂ) * I)) 0 0 := by
          simpa [Function.comp_def] using h'.comp_hasDerivAt 0 hline
        have hre : HasDerivAt (fun t : ℝ => (P ((t : ℂ) * I)).re) (0 : ℂ).re 0 :=
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hcomp
        change HasDerivAt (-(fun t : ℝ => U ((t : ℂ) * I))) 0 0
        rw [show (fun t : ℝ => U ((t : ℂ) * I)) = (fun t : ℝ => (P ((t : ℂ) * I)).re)
          from funext fun t => (hPre _).symm]
        exact (by simpa using hre.neg)
      have hlim := hreal'.tendsto_slope_zero_right
      have hlower : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
          k ≤ t⁻¹ • (-U (((0 + t : ℝ) : ℂ) * I) - -U (((0 : ℝ) : ℂ) * I)) := by
        filter_upwards [self_mem_nhdsWithin,
          eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hd)] with t ht htd
        have ht' : 0 < t := ht
        simp only [zero_add, ofReal_zero, zero_mul, hUzero (show (0 : ℂ).im = 0 by simp),
          neg_zero, sub_zero, smul_eq_mul, ← div_eq_inv_mul]
        exact (le_div_iff₀ ht').2 (hbound t ht' htd)
      exact hk.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hlim hlower)
    have hderiv : HasDerivAt H (q p * (Complex.exp (P 0) * deriv P 0)) 0 :=
      ((Complex.hasDerivAt_exp (P 0)).comp 0 hP').const_mul _
    rw [hderiv.deriv]
    exact mul_ne_zero (norm_ne_zero_iff.mp (hqnorm p hp ▸ one_ne_zero))
      (mul_ne_zero (Complex.exp_ne_zero _) hPnz)

theorem local_disk_reflection : HiReflectionSpec.local_disk_reflection_type := by
  intro Ω g v pair a ha O ho haO heq
  have han := circle_mem.mp ha
  have ha0 : a ≠ 0 := norm_ne_zero_iff.mp (han ▸ one_ne_zero)
  have haΩ : a ∉ Ω := by
    intro h
    have hh := disk_mem.mp (show a ∈ DiskSpec.unitDisk from
      (show a ∈ O ∩ DiskSpec.unitDisk by rw [← heq]; exact ⟨haO, h⟩).2)
    linarith
  have hv0 : v 0 ∈ Ω := pair.2.2.2.1 (disk_mem.mpr (by simp))
  let N : ℂ → ℝ := fun z => if z ∈ Ω then ‖g z‖ else 1
  have hN : Continuous N := continuous_inverseModulus pair
  have hNpos {z : ℂ} (hz : z ≠ v 0) : 0 < N z := by
    by_cases hw : z ∈ Ω
    · have hne : g z ≠ 0 := by
        intro hg
        exact hz (by rw [← hg]; exact (pair.2.2.2.2.1 hw).symm)
      simpa [N, hw] using norm_pos_iff.mpr hne
    · simp [N, hw]
  let γ : ℂ → ℂ := fun z => a * Complex.exp (I * z)
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ : Differentiable ℂ γ := by fun_prop
  have hγn (z : ℂ) : ‖γ z‖ = Real.exp (-z.im) := by
    simp [γ, han, Complex.norm_exp, mul_re]
  have hO' : IsOpen (O \ {v 0}) := ho.sdiff isClosed_singleton
  have hc : γ ⁻¹' (O \ {v 0}) ∈ 𝓝 (0 : ℂ) :=
    hγ.continuous.continuousAt.preimage_mem_nhds
      (hO'.mem_nhds (by rw [hγ0]; exact ⟨haO, fun h => haΩ (h ▸ hv0)⟩))
  obtain ⟨R, hR, hRsub⟩ := Metric.mem_nhds_iff.mp hc
  have hγΩ {z : ℂ} (hz : ‖z‖ < R) (hi : 0 < z.im) : γ z ∈ Ω := by
    have hmem : γ z ∈ O ∩ DiskSpec.unitDisk := ⟨(hRsub (mem_ball_zero_iff.mpr hz)).1,
      disk_mem.mpr (by rw [hγn, ← Real.exp_zero, Real.exp_lt_exp]; linarith)⟩
    rw [← heq] at hmem
    exact hmem.2
  let f := g ∘ γ
  let u : ℂ → ℝ := fun z => Real.log (N (γ z))
  have hfh : D12Complex.HolomorphicOn {z | ‖z‖ < R ∧ 0 < z.im} f := by
    refine ⟨?_, fun z hz => (pair.1.2 _ (hγΩ hz.1 hz.2)).comp z (hγ z)⟩
    exact (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const continuous_im)
  have huc : ContinuousOn u {z | ‖z‖ < R ∧ 0 ≤ z.im} := by
    intro z hz
    have hcomp : ContinuousAt (N ∘ γ) z :=
      (hN.continuousAt (x := γ z)).comp hγ.continuous.continuousAt
    have hlogc : ContinuousAt Real.log (N (γ z)) :=
      Real.continuousAt_log (ne_of_gt (hNpos (hRsub (mem_ball_zero_iff.mpr hz.1)).2))
    have hh : ContinuousAt (Real.log ∘ (N ∘ γ)) z :=
      ContinuousAt.comp (f := N ∘ γ) (x := z) hlogc hcomp
    exact hh.continuousWithinAt
  have huz (z : ℂ) (hz : ‖z‖ < R) (hi : z.im = 0) : u z = 0 := by
    have hn : γ z ∉ Ω := by
      intro hw
      have hh : γ z ∈ O ∩ Ω := ⟨(hRsub (mem_ball_zero_iff.mpr hz)).1, hw⟩
      rw [heq] at hh
      have := disk_mem.mp hh.2
      simp [hγn, hi] at this
    simp [u, N, hn]
  have hu (z : ℂ) (hz : ‖z‖ < R) (hi : 0 < z.im) :
      0 < ‖f z‖ ∧ ‖f z‖ < 1 ∧ u z = Real.log ‖f z‖ := by
    have hm := hγΩ hz hi
    have hh := hNpos (hRsub (mem_ball_zero_iff.mpr hz)).2
    exact ⟨by simpa [N, f, hm] using hh, disk_mem.mp (pair.2.2.1 hm),
      by simp [u, N, f, hm]⟩
  obtain ⟨s, hs, hsR, H, hH, hagree, hside, hderiv⟩ :=
    upper_odd_extension hR hfh huc huz hu
  let φ : ℂ → ℂ := fun z => -I * Complex.log (z / a)
  let V : Set ℂ := {z | z / a ∈ Complex.slitPlane}
  have hV : IsOpen V := Complex.isOpen_slitPlane.preimage (continuous_id.div_const _)
  have haV : a ∈ V := by simp [V, ha0]
  have hφa : φ a = 0 := by simp [φ, ha0]
  have hφ {z : ℂ} (hz : z ∈ V) :
      HasDerivAt φ (-I * ((z / a)⁻¹ * (1 / a))) z := by
    exact (((Complex.hasDerivAt_log hz).comp z
      ((hasDerivAt_id z).div_const a))).const_mul _
  have hInv (z : ℂ) (hz : z ∈ V) : γ (φ z) = z := by
    have hmul : I * φ z = Complex.log (z / a) := by
      simp [φ, ← mul_assoc, Complex.I_mul_I]
    rw [show γ (φ z) = a * Complex.exp (I * φ z) from rfl, hmul,
      Complex.exp_log (Complex.slitPlane_ne_zero hz), mul_comm, div_mul_cancel₀ _ ha0]
  let W := V ∩ φ ⁻¹' ball 0 s
  have hW : IsOpen W :=
    (show ContinuousOn φ V from fun z hz =>
      (hφ hz).continuousAt.continuousWithinAt).isOpen_inter_preimage hV isOpen_ball
  have haW : a ∈ W := ⟨haV, by simp [hφa, hs]⟩
  have hWO : W ⊆ O := by
    intro z hz
    have hh : φ z ∈ ball 0 R := ball_subset_ball hsR hz.2
    simpa [hInv z hz.1] using (hRsub hh).1
  have heNorm (z : ℂ) (hz : z ∈ W) : ‖z‖ = Real.exp (-(φ z).im) := by
    rw [← hγn, hInv z hz.1]
  refine ⟨W, H ∘ φ, hW, haW, hWO,
    ⟨hW, fun z hz => (hH.2 _ hz.2).comp z (hφ hz.1).differentiableAt⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hw : ‖z‖ < 1 := disk_mem.mp
      (show z ∈ O ∩ DiskSpec.unitDisk by rw [← heq]; exact ⟨hWO hz.1, hz.2⟩).2
    rw [heNorm z hz.1, ← Real.exp_zero, Real.exp_lt_exp] at hw
    change H (φ z) = g z
    rw [hagree _ hz.1.2 (by linarith)]
    exact congrArg g (hInv z hz.1.1)
  · have hD : HasDerivAt (H ∘ φ)
        (deriv H 0 * (-I * ((a / a)⁻¹ * (1 / a)))) a := by
      apply HasDerivAt.comp a _ (hφ haV)
      simpa [hφa] using (hH.2 0 (mem_ball_self hs)).hasDerivAt
    rw [hD.deriv]
    simp [hderiv, ha0, Complex.I_ne_zero]
  · intro z hz
    change (‖H (φ z)‖ < 1 ↔ ‖z‖ < 1) ∧ (‖H (φ z)‖ = 1 ↔ ‖z‖ = 1)
    rw [(hside _ hz.2).1, (hside _ hz.2).2, heNorm z hz, ← Real.exp_zero,
      Real.exp_lt_exp, Real.exp_injective.eq_iff, neg_eq_zero]
    simp

private theorem biholomorphic_lipschitz_neighborhood {O : Set ℂ} {F : ℂ → ℂ} {a : ℂ}
    (hF : D12Complex.HolomorphicOn O F) (ha : a ∈ O) (hd : deriv F a ≠ 0) :
    ∃ (W V : Set ℂ) (G : ℂ → ℂ) (L K : NNReal),
      a ∈ W ∧ W ⊆ O ∧ D12Complex.BiholomorphicPair W V F G ∧
      LipschitzOnWith L F W ∧ LipschitzOnWith K G V := by
  have hdiff : DifferentiableOn ℂ F O := fun z hz => (hF.2 z hz).differentiableWithinAt
  let i : ℂ ≃L[ℂ] ℂ := .unitsEquivAut ℂ (Units.mk0 _ hd)
  have hstrict : HasStrictFDerivAt F (i : ℂ →L[ℂ] ℂ) a :=
    (hdiff.analyticAt (hF.1.mem_nhds ha)).hasStrictDerivAt
  obtain ⟨S, haS, hS, hA⟩ := hstrict.approximates_deriv_on_open_nhds
  let W := S ∩ (O ∩ {z | deriv F z ≠ 0})
  have hdopen : IsOpen (O ∩ {z | deriv F z ≠ 0}) :=
    ((hdiff.deriv hF.1).continuousOn).isOpen_inter_preimage hF.1
      (isOpen_compl_singleton (x := (0 : ℂ)))
  have hW : IsOpen W := hS.inter hdopen
  have haW : a ∈ W := ⟨haS, ha, hd⟩
  have hAW := hA.mono_set (show W ⊆ S from inter_subset_left)
  have hsmall : Subsingleton ℂ ∨ ‖(i.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ / 2 <
      ‖(i.symm : ℂ →L[ℂ] ℂ)‖₊⁻¹ :=
    i.subsingleton_or_nnnorm_symm_pos.imp id fun hi => NNReal.half_lt_self (ne_of_gt (inv_pos.mpr hi))
  let P := hAW.toOpenPartialHomeomorph F W hsmall hW
  have hLip := lipschitzOnWith_iff_restrict.mpr hAW.lipschitzWith
  have hLip' := lipschitzOnWith_iff_restrict.mpr (hAW.to_inv hsmall).lipschitzWith
  refine ⟨W, P.target, P.symm, _, _, haW, fun z hz => hz.2.1, ?_, hLip, hLip'⟩
  · refine ⟨⟨hW, fun z hz => hF.2 z hz.2.1⟩, ⟨P.open_target, ?_⟩,
      (fun _ hz => P.map_source hz), (fun _ hz => P.map_target hz),
      (fun _ hz => P.left_inv hz), (fun _ hz => P.right_inv hz)⟩
    intro z hz
    have hzs : P.symm z ∈ W := P.map_target hz
    have hsd := (hdiff.analyticAt (hF.1.mem_nhds hzs.2.1)).hasStrictDerivAt
    exact (P.hasStrictDerivAt_symm hz hzs.2.2 hsd).hasDerivAt.differentiableAt

private def radial (z : ℂ) : ℂ := z / (‖z‖ : ℂ)

private theorem radial_continuousAt {a : ℂ} (ha : a ≠ 0) : ContinuousAt radial a :=
  continuousAt_id.div (Complex.continuous_ofReal.continuousAt.comp continuous_norm.continuousAt)
    (by exact_mod_cast norm_ne_zero_iff.mpr ha)

private theorem radial_norm {z : ℂ} (hz : z ≠ 0) : ‖radial z‖ = 1 := by
  rw [radial, norm_div, norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr hz)]

private theorem radial_fixed {z : ℂ} (hz : ‖z‖ = 1) : radial z = z := by simp [radial, hz]

private theorem radial_distance {z : ℂ} (hz : z ≠ 0) (hz₁ : ‖z‖ < 1) :
    ‖z - radial z‖ = 1 - ‖z‖ := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have he : z - radial z = ((‖z‖ - 1 : ℝ) : ℂ) * radial z := by
    simp only [radial, ofReal_sub, ofReal_one]
    field_simp [show (‖z‖ : ℂ) ≠ 0 by exact_mod_cast hpos.ne']
  rw [he, norm_mul, radial_norm hz, mul_one, norm_real, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr hz₁)]
  ring

private theorem sector_locally_disk {r : ℝ} {A : Set ℂ}
    (hA : IsOpen A) (hr : r < 1) {a : ℂ} (ha : a ∈ DiskSpec.unitCircle ∩ A) :
    ∃ O : Set ℂ, IsOpen O ∧ a ∈ O ∧ O ∩ DiskSpec.unitCircle ⊆ A ∧
      O ∩ HiReflectionSpec.annularSector r A = O ∩ DiskSpec.unitDisk := by
  have hnorm := circle_mem.mp ha.1
  let O := {z | r < ‖z‖} ∩ ({0}ᶜ ∩ (radial ⁻¹' A))
  have hrad : ContinuousOn radial ({0}ᶜ : Set ℂ) := fun z hz =>
    (radial_continuousAt (by simpa using hz)).continuousWithinAt
  have ho : IsOpen O := (isOpen_lt continuous_const continuous_norm).inter
    (hrad.isOpen_inter_preimage isOpen_compl_singleton hA)
  have haO : a ∈ O := ⟨by change r < ‖a‖; rwa [hnorm], by
    simpa [radial_fixed hnorm, show a ≠ 0 from norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)]
      using ha.2⟩
  refine ⟨O, ho, haO, ?_, ?_⟩
  · intro z hz
    simpa [radial_fixed (circle_mem.mp hz.2)] using hz.1.2.2
  · ext z
    constructor
    · exact fun hz => ⟨hz.1, disk_mem.mpr hz.2.2.1⟩
    · exact fun hz => ⟨hz.1, hz.1.1, disk_mem.mp hz.2, hz.1.2.2⟩

private theorem circle_closure_disk {a : ℂ} (ha : a ∈ DiskSpec.unitCircle) :
    a ∈ closure DiskSpec.unitDisk := frontier_subset_closure ha

private theorem sector_arc_closure {r : ℝ} {A : Set ℂ}
    (hA : IsOpen A) (hr : r < 1) {a : ℂ} (ha : a ∈ DiskSpec.unitCircle ∩ A) :
    a ∈ closure (HiReflectionSpec.annularSector r A) := by
  obtain ⟨O, ho, haO, _, heq⟩ := sector_locally_disk hA hr ha
  have hN : NeBot (𝓝[DiskSpec.unitDisk] a) :=
    mem_closure_iff_nhdsWithin_neBot.mp (circle_closure_disk ha.1)
  apply mem_closure_iff_nhdsWithin_neBot.mpr
  apply Filter.neBot_of_le (f := 𝓝[DiskSpec.unitDisk] a)
  rw [← nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds (ho.mem_nhds haO)), ← heq]
  exact nhdsWithin_mono _ inter_subset_right

private theorem tendsto_of_local_extension {U W : Set ℂ} {a : ℂ} {F f : ℂ → ℂ}
    (ho : IsOpen W) (ha : a ∈ W) (hc : ContinuousAt F a) (he : EqOn F f (W ∩ U)) :
    Tendsto f (𝓝[U] a) (𝓝 (F a)) := by
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ha), self_mem_nhdsWithin]
    with z hz hzU
  exact he ⟨hz, hzU⟩

private theorem sector_local_charts {r : ℝ} {A : Set ℂ}
    (hA : IsOpen A) (hr : r < 1) {g v : ℂ → ℂ}
    (pair : D12Complex.BiholomorphicPair (HiReflectionSpec.annularSector r A)
      DiskSpec.unitDisk g v)
    {a : ℂ} (ha : a ∈ DiskSpec.unitCircle ∩ A) :
    ∃ (W V : Set ℂ) (F G : ℂ → ℂ) (L K : NNReal),
      a ∈ W ∧ W ∩ DiskSpec.unitCircle ⊆ A ∧
      D12Complex.BiholomorphicPair W V F G ∧
      EqOn F g (W ∩ HiReflectionSpec.annularSector r A) ∧
      EqOn G v (V ∩ DiskSpec.unitDisk) ∧
      LipschitzOnWith L F W ∧ LipschitzOnWith K G V ∧
      (∀ z ∈ W, (‖F z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖F z‖ = 1 ↔ ‖z‖ = 1)) := by
  obtain ⟨O, ho, haO, hoA, heq⟩ := sector_locally_disk hA hr ha
  obtain ⟨S, F, _, haS, hSO, hF, hFg, hD, hside⟩ :=
    local_disk_reflection _ g v pair a ha.1 O ho haO heq
  obtain ⟨W, V, G, L, K, haW, hWS, hpair, hL, hK⟩ :=
    biholomorphic_lipschitz_neighborhood hF haS hD
  have hWO := hWS.trans hSO
  refine ⟨W, V, F, G, L, K, haW, fun z hz => hoA ⟨hWO hz.1, hz.2⟩,
    hpair, fun z hz => hFg ⟨hWS hz.1, hz.2⟩, ?_, hL, hK,
    fun z hz => hside z (hWS hz)⟩
  intro z hz
  have hG := hpair.2.2.2.1 hz.1
  have hh : G z ∈ O ∩ DiskSpec.unitDisk := ⟨hWO hG, disk_mem.mpr
    ((hside _ (hWS hG)).1.mp (by rw [hpair.2.2.2.2.2 hz.1]; exact disk_mem.mp hz.2))⟩
  rw [← heq] at hh
  have hEq : g (G z) = z :=
    (hFg ⟨hWS hG, hh.2⟩).symm.trans (hpair.2.2.2.2.2 hz.1)
  exact ((pair.2.2.2.2.1 hh.2).symm).trans (congrArg v hEq)

private theorem depth_le_mul_depth {W V : Set ℂ} {F G : ℂ → ℂ}
    {a : ℂ} {K : NNReal} (hpair : D12Complex.BiholomorphicPair W V F G)
    (ha : a ∈ W) (hb : ‖F a‖ = 1) (hK : LipschitzOnWith K G V)
    (hcircle : ∀ w ∈ V, ‖w‖ = 1 → ‖G w‖ = 1) :
    ∀ᶠ z in 𝓝 a, ‖F z‖ < 1 → 1 - ‖z‖ ≤ K * (1 - ‖F z‖) := by
  have hbV := hpair.2.2.1 ha
  have hb0 : F a ≠ 0 := norm_ne_zero_iff.mp (hb ▸ one_ne_zero)
  have hF : ContinuousAt F a := (hpair.1.2 a ha).continuousAt
  have hproj : ContinuousAt (radial ∘ F) a :=
    (radial_continuousAt hb0).comp hF
  have hev : ∀ᶠ z in 𝓝 a, radial (F z) ∈ V := hproj.tendsto
    (hpair.2.1.1.mem_nhds (by simpa [radial_fixed hb] using hbV))
  have hne : ∀ᶠ z in 𝓝 a, F z ≠ 0 :=
    hF.tendsto (isOpen_compl_singleton.mem_nhds (show F a ∈ ({0} : Set ℂ)ᶜ from hb0))
  filter_upwards [hev, hne,
    (show ∀ᶠ z in 𝓝 a, z ∈ W from hpair.1.1.mem_nhds ha)] with z hp hn hz hzF
  have hG : ‖G (radial (F z))‖ = 1 := hcircle _ hp (radial_norm hn)
  have hh := hK.dist_le_mul (F z) (hpair.2.2.1 hz) (radial (F z)) hp
  rw [dist_eq_norm, dist_eq_norm, hpair.2.2.2.2.1 hz, radial_distance hn hzF] at hh
  calc
    1 - ‖z‖ = ‖G (radial (F z))‖ - ‖z‖ := by rw [hG]
    _ ≤ ‖z - G (radial (F z))‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    _ ≤ K * (1 - ‖F z‖) := hh

private theorem nontangential_comp {Y : Type} [TopologicalSpace Y]
    {W V U U' : Set ℂ} {F G f : ℂ → ℂ} {a : ℂ} {L K : NNReal}
    (pair : D12Complex.BiholomorphicPair W V F G)
    (ha : a ∈ W) (hb : ‖F a‖ = 1)
    (hL : LipschitzOnWith L F W) (hK : LipschitzOnWith K G V)
    (hc : ∀ w ∈ V, ‖w‖ = 1 → ‖G w‖ = 1)
    (he : EqOn F f (W ∩ U)) (hf : MapsTo f U U')
    (hU' : U' ⊆ DiskSpec.unitDisk)
    (h : ℂ → Y) (y : Y)
    (hl : HiReflectionSpec.nontangentialLimit h U' (F a) y) :
    HiReflectionSpec.nontangentialLimit (h ∘ f) U a y := by
  intro M hM
  let Q := U ∩ {z : ℂ | ‖z - a‖ < M * (1 - ‖z‖)}
  let N : ℝ := M * (L : ℝ) * (K : ℝ) + 2
  have hM0 : 0 ≤ M := by linarith
  have hN : 1 < N := by
    have hh : 0 ≤ M * (L : ℝ) * (K : ℝ) := by positivity
    dsimp [N]
    linarith
  apply (hl N hN).comp
  show Tendsto f (𝓝[Q] a) (𝓝[U' ∩ {z | ‖z - F a‖ < N * (1 - ‖z‖)}] (F a))
  have hW : ∀ᶠ z in 𝓝[Q] a, z ∈ W :=
    mem_nhdsWithin_of_mem_nhds (pair.1.1.mem_nhds ha)
  have hQ : ∀ᶠ z in 𝓝[Q] a, z ∈ Q := self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · apply ((pair.1.2 a ha).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [hW, hQ] with z hz hq
    exact he ⟨hz, hq.1⟩
  · have hD := (depth_le_mul_depth pair ha hb hK hc).filter_mono
      (show 𝓝[Q] a ≤ 𝓝 a from nhdsWithin_le_nhds)
    filter_upwards [hW, hQ, hD] with z hz hq hd
    have hzU' := hf hq.1
    have hzF : ‖f z‖ < 1 := disk_mem.mp (hU' hzU')
    have hEq := he ⟨hz, hq.1⟩
    have hdep := hd (hEq ▸ hzF)
    rw [hEq] at hdep
    have hh := hL.dist_le_mul z hz a ha
    rw [dist_eq_norm, dist_eq_norm, hEq] at hh
    refine ⟨hzU', ?_⟩
    calc
      ‖f z - F a‖ ≤ (L : ℝ) * ‖z - a‖ := hh
      _ ≤ (L : ℝ) * (M * (1 - ‖z‖)) :=
        mul_le_mul_of_nonneg_left hq.2.le L.coe_nonneg
      _ ≤ (L : ℝ) * (M * ((K : ℝ) * (1 - ‖f z‖))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdep hM0) L.coe_nonneg
      _ < N * (1 - ‖f z‖) := by
        have hpos : 0 < 1 - ‖f z‖ := sub_pos.mpr hzF
        dsimp [N]
        linarith [show 0 < 2 * (1 - ‖f z‖) by positivity]

private theorem hausdorff_null_image {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {f : X → Z} {S : Set X} {C : NNReal} (hL : LipschitzOnWith C f S)
    (hS : μH[1] S = 0) : μH[1] (f '' S) = 0 := by
  apply nonpos_iff_eq_zero.mp
  simpa [hS] using hL.hausdorffMeasure_image_le (d := 1) zero_le_one

private theorem hausdorff_null_of_local_images {X Z : Type*}
    [MetricSpace X] [SecondCountableTopology X] [MetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z]
    {S : Set X} {f : X → Z}
    (h : ∀ x ∈ S, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ μH[1] (f '' (S ∩ W)) = 0) :
    μH[1] (f '' S) = 0 := by
  choose W hOpen hMem hNull using (fun x : S => h x x.2)
  obtain ⟨J, hJ, hcover⟩ := IsLindelof.elim_countable_subcover
    (HereditarilyLindelofSpace.isLindelof S) W hOpen
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hMem _⟩)
  let : Countable J := hJ.to_subtype
  have hsubset : f '' S ⊆ ⋃ j : J, f '' (S ∩ W j) := by
    rintro y ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    obtain ⟨hiJ, hxW⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hiJ⟩, mem_image_of_mem _ ⟨hx, hxW⟩⟩
  exact measure_mono_null hsubset (measure_iUnion_null fun j => hNull j)

private theorem hausdorff_null_of_lipschitz_inverse {X Z : Type*} [MetricSpace X] [MetricSpace Z]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Z] [BorelSpace Z]
    {S : Set X} {f : X → Z} {g : Z → X} {K : NNReal}
    (hInv : LeftInvOn g f S) (hLip : LipschitzOnWith K g (f '' S))
    (h : μH[1] (f '' S) = 0) : μH[1] S = 0 := by
  have he : g '' (f '' S) = S := by
    rw [image_image]
    exact (show EqOn (g ∘ f) id S from fun _ hz => hInv hz).image_eq.trans (image_id S)
  rw [← he]
  exact hausdorff_null_image hLip h

private theorem angularNull_iff_hausdorff {E : Set ℂ} (hE : E ⊆ DiskSpec.unitCircle) :
    HiReflectionSpec.angularNull E ↔ μH[1] E = 0 := by
  let P : ℂ → ℂ := fun z => Complex.exp (z * I)
  let p : ℝ → ℂ := fun t => P t
  let S := p ⁻¹' E
  have hPS : p '' S = E := by
    refine image_preimage_eq_inter_range.trans (inter_eq_left.mpr fun z hz => ?_)
    refine ⟨z.arg, ?_⟩
    simpa [p, P, circle_mem.mp (hE hz)] using Complex.norm_mul_exp_arg_mul_I z
  have hd (z : ℂ) : HasDerivAt P (Complex.exp (z * I) * I) z := by
    have hi : HasDerivAt (fun z : ℂ => z * I) I z := by
      simpa using (hasDerivAt_id z).mul_const I
    exact (Complex.hasDerivAt_exp (z * I)).comp z hi
  have hol : D12Complex.HolomorphicOn univ P := ⟨isOpen_univ, fun z _ => (hd z).differentiableAt⟩
  change volume S = 0 ↔ μH[1] E = 0
  rw [← hausdorffMeasure_real, ← hPS]
  constructor
  · intro hS
    apply hausdorff_null_of_local_images
    intro t _
    obtain ⟨W, _, _, L, _, ht, _, pair, hL, _⟩ :=
      biholomorphic_lipschitz_neighborhood hol (mem_univ (t : ℂ))
        (by rw [(hd (t : ℂ)).deriv]; exact mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero)
    let V := ((↑) : ℝ → ℂ) ⁻¹' W
    refine ⟨V, pair.1.1.preimage Complex.continuous_ofReal, ht, ?_⟩
    exact hausdorff_null_image
      ((hL.comp Complex.isometry_ofReal.lipschitzWith.lipschitzOnWith
        (show MapsTo ((↑) : ℝ → ℂ) V W from fun _ h => h)).mono inter_subset_right)
      (measure_mono_null inter_subset_left hS)
  · intro h
    rw [← image_id S]
    apply hausdorff_null_of_local_images
    intro t _
    obtain ⟨W, V, G, _, K, ht, _, pair, _, hK⟩ :=
      biholomorphic_lipschitz_neighborhood hol (mem_univ (t : ℂ))
        (by rw [(hd (t : ℂ)).deriv]; exact mul_ne_zero (Complex.exp_ne_zero _) I_ne_zero)
    let T := ((↑) : ℝ → ℂ) ⁻¹' W
    refine ⟨T, pair.1.1.preimage Complex.continuous_ofReal, ht, ?_⟩
    rw [image_id]
    have hs : p '' (S ∩ T) ⊆ V := by
      rintro z ⟨u, hu, rfl⟩
      exact pair.2.2.1 hu.2
    exact hausdorff_null_of_lipschitz_inverse (f := p) (g := Complex.re ∘ G)
      (fun u hu => by
        change (G (P u)).re = u
        rw [pair.2.2.2.2.1 hu.2, ofReal_re])
      (Complex.reCLM.lipschitzWith.comp_lipschitzOnWith (hK.mono hs))
      (measure_mono_null (image_mono inter_subset_left) h)

private theorem nontangential_congr {Y : Type} [TopologicalSpace Y]
    {U : Set ℂ} {h₁ h₂ : ℂ → Y} {a : ℂ} {y : Y} (he : EqOn h₁ h₂ U)
    (hl : HiReflectionSpec.nontangentialLimit h₁ U a y) :
    HiReflectionSpec.nontangentialLimit h₂ U a y := by
  intro M hM
  apply (hl M hM).congr'
  exact (show ∀ᶠ z in 𝓝[U ∩ {z | ‖z - a‖ < M * (1 - ‖z‖)}] a,
    z ∈ U ∩ {z | ‖z - a‖ < M * (1 - ‖z‖)} from self_mem_nhdsWithin).mono
    fun _ hz => he hz.1

theorem sector_boundary_reflection : HiReflectionSpec.sector_boundary_reflection_type := by
  intro r A v g _ hr hA pair
  dsimp only
  let U := HiReflectionSpec.annularSector r A
  let D := DiskSpec.unitDisk
  let C := DiskSpec.unitCircle
  let E := C ∩ A
  have hUD : U ⊆ D := fun _ hz => disk_mem.mpr hz.2.1
  have hswap : D12Complex.BiholomorphicPair U D g v :=
    ⟨pair.2.1, pair.1, pair.2.2.2.1, pair.2.2.1, pair.2.2.2.2.2, pair.2.2.2.2.1⟩
  let b : ℂ → ℂ := fun a => limUnder (𝓝[U] a) g
  have hlocal (a : ℂ) (ha : a ∈ E) :
      ∃ (W V : Set ℂ) (F G : ℂ → ℂ) (L K : NNReal),
        a ∈ W ∧ W ∩ C ⊆ E ∧ D12Complex.BiholomorphicPair W V F G ∧
        EqOn F g (W ∩ U) ∧ EqOn G v (V ∩ D) ∧ EqOn F b (W ∩ E) ∧
        LipschitzOnWith L F W ∧ LipschitzOnWith K G V ∧
        (∀ z ∈ W, (‖F z‖ < 1 ↔ ‖z‖ < 1) ∧ (‖F z‖ = 1 ↔ ‖z‖ = 1)) := by
    obtain ⟨W, V, F, G, L, K, haW, hWA, hl, hF, hG, hL, hK, hs⟩ :=
      sector_local_charts hA hr hswap ha
    refine ⟨W, V, F, G, L, K, haW, fun _ hz => ⟨hz.2, hWA hz⟩,
      hl, hF, hG, ?_, hL, hK, hs⟩
    intro z hz
    have : NeBot (𝓝[U] z) :=
      mem_closure_iff_nhdsWithin_neBot.mp (sector_arc_closure hA hr hz.2)
    have ht := tendsto_of_local_extension hl.1.1 hz.1 (hl.1.2 z hz.1).continuousAt hF
    exact ht.limUnder_eq.symm
  have hbC : MapsTo b E C := by
    intro a ha
    obtain ⟨W, V, F, G, L, K, haW, hWE, hl, _, _, hbF, _, _, hs⟩ := hlocal a ha
    rw [← hbF ⟨haW, ha⟩]
    exact circle_mem.mpr ((hs a haW).2.mpr (circle_mem.mp ha.1))
  have hlim (a : ℂ) (ha : a ∈ E) : Tendsto v (𝓝[D] (b a)) (𝓝 a) := by
    obtain ⟨W, V, F, G, L, K, haW, hWE, hl, _, hG, hbF, _, _, _⟩ := hlocal a ha
    have ht := tendsto_of_local_extension hl.2.1.1 (hl.2.2.1 haW)
      (hl.2.1.2 _ (hl.2.2.1 haW)).continuousAt hG
    have hba : F a = b a := hbF ⟨haW, ha⟩
    have hGa : G (b a) = a := (congrArg G hba.symm).trans (hl.2.2.2.2.1 haW)
    rwa [hba, hGa] at ht
  have hbInj : InjOn b E := by
    intro a ha c hc he
    have : NeBot (𝓝[D] (b a)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (circle_closure_disk (hbC ha))
    exact tendsto_nhds_unique (hlim a ha) (he ▸ hlim c hc)
  refine ⟨b, hbC, hbInj, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨W, V, F, G, L, K, haW, hWE, hl, hF, hG, hbF, hL, hK, hs⟩ := hlocal a ha
    refine ⟨W, V, F, G, L, K, haW, ?_, hl, hF, hG, hbF, hL, hK⟩
    intro w hw
    have hwW := hl.2.2.2.1 hw.1
    have he := hl.2.2.2.2.2 hw.1
    have hGC : G w ∈ C := circle_mem.mpr ((hs _ hwW).2.mp (by rw [he]; exact circle_mem.mp hw.2))
    have hGE : G w ∈ E := hWE ⟨hwW, hGC⟩
    exact ⟨G w, hGE, (hbF ⟨hwW, hGE⟩).symm.trans he⟩
  · intro B hBE
    rw [angularNull_iff_hausdorff (show b '' B ⊆ C by
      rintro _ ⟨a, ha, rfl⟩; exact hbC (hBE ha)),
      angularNull_iff_hausdorff (hBE.trans inter_subset_left)]
    constructor
    · intro h
      rw [← image_id B]
      apply hausdorff_null_of_local_images
      intro a ha
      obtain ⟨W, V, F, G, L, K, haW, _, hl, _, _, hbF, _, hK, _⟩ := hlocal a (hBE ha)
      refine ⟨W, hl.1.1, haW, ?_⟩
      rw [image_id]
      have hB : b '' (B ∩ W) ⊆ V := by
        rintro _ ⟨z, hz, rfl⟩
        rw [← hbF ⟨hz.2, hBE hz.1⟩]
        exact hl.2.2.1 hz.2
      exact hausdorff_null_of_lipschitz_inverse
        (fun z hz => by rw [← hbF ⟨hz.2, hBE hz.1⟩]; exact hl.2.2.2.2.1 hz.2)
        (hK.mono hB) (measure_mono_null (image_mono inter_subset_left) h)
    · intro h
      apply hausdorff_null_of_local_images
      intro a ha
      obtain ⟨W, V, F, G, L, K, haW, _, hl, _, _, hbF, hL, _, _⟩ := hlocal a (hBE ha)
      refine ⟨W, hl.1.1, haW, ?_⟩
      rw [← (show EqOn F b (B ∩ W) from fun z hz => hbF ⟨hz.2, hBE hz.1⟩).image_eq]
      exact hausdorff_null_image (hL.mono inter_subset_right)
        (measure_mono_null inter_subset_left h)
  all_goals
    intro Y inst h a ha y
    obtain ⟨W, V, F, G, L, K, haW, hWE, hl, hF, hG, hbF, hL, hK, hs⟩ := hlocal a ha
    have hba : F a = b a := hbF ⟨haW, ha⟩
    have hbV := hl.2.2.1 haW
    have hGa : G (F a) = a := hl.2.2.2.2.1 haW
    have hrev : D12Complex.BiholomorphicPair V W G F :=
      ⟨hl.2.1, hl.1, hl.2.2.2.1, hl.2.2.1, hl.2.2.2.2.2, hl.2.2.2.2.1⟩
    have hc₁ (z : ℂ) (hz : z ∈ V) (hn : ‖z‖ = 1) : ‖G z‖ = 1 :=
      (hs _ (hl.2.2.2.1 hz)).2.mp (by rw [hl.2.2.2.2.2 hz]; exact hn)
    have hc₂ (z : ℂ) (hz : z ∈ W) (hn : ‖z‖ = 1) : ‖F z‖ = 1 :=
      (hs z hz).2.mpr hn
    have toU (k : ℂ → Y) (hk : HiReflectionSpec.nontangentialLimit k D (b a) y) :
        HiReflectionSpec.nontangentialLimit (k ∘ g) U a y :=
      nontangential_comp hl haW (hba.symm ▸ circle_mem.mp (hbC ha)) hL hK hc₁
        hF hswap.2.2.1 Subset.rfl k y (hba.symm ▸ hk)
    have toD (k : ℂ → Y) (hk : HiReflectionSpec.nontangentialLimit k U a y) :
        HiReflectionSpec.nontangentialLimit (k ∘ v) D (b a) y :=
      hba ▸ nontangential_comp hrev hbV (hGa.symm ▸ circle_mem.mp ha.1) hK hL hc₂
        hG pair.2.2.1 hUD k y (hGa.symm ▸ hk)
  · exact ⟨fun hk => nontangential_congr
      (fun z hz => congrArg h (pair.2.2.2.2.2 hz)) (toU (h ∘ v) hk), toD h⟩
  · exact ⟨fun hk => nontangential_congr
      (fun z hz => congrArg h (pair.2.2.2.2.1 hz)) (toD (h ∘ g) hk), toU h⟩

end YeChenII
