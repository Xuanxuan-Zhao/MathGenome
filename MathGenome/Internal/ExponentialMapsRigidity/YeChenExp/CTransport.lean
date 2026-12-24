import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CTransport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CDensityError
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Complex.Liouville

noncomputable section

open Set MeasureTheory Function Complex D12Complex
open scoped ENNReal

namespace YeChenExp

open private density_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Hyperbolic
open private weightedArea_aemeasurable from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CMass
open private isOpen_rightHalfPlane simplyConnected_rightHalfPlane
  exp_neg_mem_disk_iff from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel

private abbrev rightHalfPlane : Set ℂ := {w | 0 < w.re}
private abbrev negExp (w : ℂ) : ℂ := Complex.exp (-w)
private abbrev strip : Set ℂ := {w | 0 < w.re ∧ w.im ∈ Ioc (-Real.pi) Real.pi}
private abbrev coords (w : ℂ) : ℝ × ℝ := (w.re, w.im)

private def shift (j : ℤ) (w : ℂ) : ℂ :=
  w + (j : ℂ) * (2 * Real.pi * I)

private theorem shift_re (j : ℤ) (w : ℂ) : (shift j w).re = w.re := by
  simp [shift, add_re, mul_re, mul_im]

private theorem shift_im (j : ℤ) (w : ℂ) : (shift j w).im = w.im + 2 * Real.pi * j := by
  simp [shift, add_im, mul_re, mul_im]
  ring

private theorem negExp_shift (j : ℤ) (w : ℂ) : negExp (shift j w) = negExp w := by
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨-j, ?_⟩
  push_cast
  unfold shift
  ring

private theorem strip_translate_unique {z w : ℂ} (hz : z ∈ strip) (hw : w ∈ strip)
    {j k : ℤ} (h : shift j z = shift k w) : j = k := by
  have hi := congrArg Complex.im h
  rw [shift_im, shift_im] at hi
  have hp := Real.pi_pos
  have hlt (a b : ℤ) (hab : a < b) : (a : ℝ) + 1 ≤ (b : ℝ) := by
    exact_mod_cast (Int.add_one_le_iff.mpr hab)
  rcases lt_trichotomy j k with hj | rfl | hk
  · have h := mul_le_mul_of_nonneg_left (hlt j k hj) (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hz.2.2, hw.2.1]
  · rfl
  · have h := mul_le_mul_of_nonneg_left (hlt k j hk) (show 0 ≤ 2 * Real.pi by positivity)
    linarith [hz.2.1, hw.2.2]

private theorem negExp_injOn : InjOn negExp strip := by
  intro z hz w hw he
  obtain ⟨j, hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h : shift 0 z = shift (-j) w := by
    unfold shift
    push_cast
    simp only [zero_mul, add_zero]
    linear_combination -hj
  have h0 := strip_translate_unique hz hw h
  rw [← h0] at h
  simpa [shift] using h

private theorem exists_shift_mem {w : ℂ} (hw : w ∈ rightHalfPlane) :
    ∃ j : ℤ, ∃ z ∈ strip, shift j z = w := by
  let hp : 0 < 2 * Real.pi := by positivity
  let j := toIocDiv hp (-Real.pi) w.im
  let θ := toIocMod hp (-Real.pi) w.im
  have hθ : θ ∈ Ioc (-Real.pi) Real.pi := by
    convert toIocMod_mem_Ioc hp (-Real.pi) w.im using 2; ring
  have hs : θ + 2 * Real.pi * j = w.im := by
    simpa only [zsmul_eq_mul, mul_comm (2 * Real.pi)] using
      toIocMod_add_toIocDiv_zsmul hp (-Real.pi) w.im
  exact ⟨j, ⟨w.re, θ⟩, ⟨hw, hθ⟩, Complex.ext (shift_re _ _) (by rw [shift_im]; exact hs)⟩

private theorem strip_measurable : MeasurableSet strip :=
  (Complex.continuous_re.measurable measurableSet_Ioi).inter
    (Complex.continuous_im.measurable measurableSet_Ioc)

private theorem negExp_image_strip : negExp '' strip = unitDisk \ {0} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨exp_neg_mem_disk_iff.mpr hw.1, Complex.exp_ne_zero _⟩
  · rintro ⟨hz, h0⟩
    have he : negExp (-Complex.log z) = z := by
      simpa only [negExp, neg_neg] using Complex.exp_log (show z ≠ 0 from h0)
    have hw : -Complex.log z ∈ rightHalfPlane :=
      exp_neg_mem_disk_iff.mp (by change negExp (-Complex.log z) ∈ unitDisk; rwa [he])
    obtain ⟨j, w, hw', hj⟩ := exists_shift_mem hw
    exact ⟨w, hw', (negExp_shift j w).symm.trans (by rw [hj]; exact he)⟩

private def diskStripDensity (p u : ℝ) (w : ℂ) : ℝ :=
  planeGreen unitDisk (negExp (u : ℂ)) (negExp w) ^ p / Real.sinh w.re ^ 2

private def liftStripDensity (p u : ℝ) (w : ℂ) (j : ℤ) : ℝ :=
  (halfPlaneGreenTerm u w.re w.im j).toReal ^ p / w.re ^ 2

private theorem liftStripDensity_measurable (p u : ℝ) (j : ℤ) :
    Measurable (fun w => ENNReal.ofReal (liftStripDensity p u w j)) := by
  let d : ℂ → ℝ := fun w => (w.re - u)^2 + (w.im + 2 * Real.pi * (j : ℝ))^2
  have hd : Measurable d := by unfold d; fun_prop
  have hterm : Measurable (fun w : ℂ => halfPlaneGreenTerm u w.re w.im j) := by
    change Measurable (fun w => if d w = 0 then ⊤ else
      ENNReal.ofReal (Real.log (1 + 4 * u * w.re / d w) / 2))
    exact Measurable.ite (hd (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold liftStripDensity
  fun_prop

private theorem complex_strip_error_le {p u : ℝ} {C : ℝ}
    (h : (∫⁻ x in Ioi (0 : ℝ) ×ˢ Ioc (-Real.pi) Real.pi,
      greenDensityError p u x ∂volume) ≤ ENNReal.ofReal (C * u ^ p)) :
    (∫⁻ w in strip, greenDensityError p u (coords w) ∂planeArea) ≤
      ENNReal.ofReal (C * u ^ p) :=
  (Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding _ _).trans_le h

private theorem disk_jacobian_density {w : ℂ} (hw : w ∈ rightHalfPlane) :
    ‖deriv negExp w‖ ^ 2 * hyperbolicDensity unitDisk (negExp w) ^ 2 =
      1 / Real.sinh w.re ^ 2 := by
  have hD : HasDerivAt negExp (-Complex.exp (-w)) w := by
    convert (Complex.hasDerivAt_exp (-w)).comp w ((hasDerivAt_id w).neg) using 1
    · rfl
    · rw [mul_neg_one]
  rw [hD.deriv, norm_neg, density_disk (exp_neg_mem_disk_iff.mpr hw), Complex.norm_exp, neg_re]
  have ht : 0 < w.re := hw
  have hE := Real.exp_pos w.re
  have hS := Real.sinh_pos_iff.mpr ht
  have he : (1 - Real.exp (-w.re) ^ 2) = 2 * Real.exp (-w.re) * Real.sinh w.re := by
    rw [Real.sinh_eq, Real.exp_neg]
    field_simp
  rw [he]
  field_simp


private theorem stripDensity_le (p u : ℝ) (w : ℂ) :
    ENNReal.ofReal (diskStripDensity p u w) ≤
      (∑' j : ℤ, ENNReal.ofReal (liftStripDensity p u w j)) +
        greenDensityError p u (coords w) := by
  let a := diskStripDensity p u w
  let b : ℤ → ℝ := liftStripDensity p u w
  have hb (j : ℤ) : 0 ≤ b j := by
    exact div_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg _) (sq_nonneg _)
  have he : greenDensityError p u (coords w) = ENNReal.ofReal (a - ∑' j, b j) := by
    change ENNReal.ofReal (a - (∑' j : ℤ,
      (halfPlaneGreenTerm u w.re w.im j).toReal ^ p) / w.re ^ 2) = _
    simp only [a, b, liftStripDensity, div_eq_mul_inv, tsum_mul_right]
  have hsum : ENNReal.ofReal (∑' j, b j) ≤ ∑' j, ENNReal.ofReal (b j) := by
    by_cases hs : Summable b
    · exact (ENNReal.ofReal_tsum_of_nonneg hb hs).le
    · rw [tsum_eq_zero_of_not_summable hs, ENNReal.ofReal_zero]
      exact bot_le
  rw [he]
  change ENNReal.ofReal a ≤ _
  calc
    ENNReal.ofReal a = ENNReal.ofReal ((∑' j, b j) + (a - ∑' j, b j)) := by
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_add_le.trans (add_le_add_left hsum _)

/-- Change variables on the half-open strip and on each of its integer translates.
The target integral omits the origin and its marked pole. Only lifts over the
remaining target set are needed for the lower bound on the source measure. -/
private theorem model_transport {p u C : ℝ} (hu : 0 < u) (B : Set ℂ)
    (hB : MeasurableSet B)
    (herr : (∫⁻ w in strip, greenDensityError p u (coords w) ∂planeArea) ≤
      ENNReal.ofReal (C * u ^ p)) :
    greenWeightedArea unitDisk (negExp (u : ℂ)) p B ≤
      greenWeightedArea rightHalfPlane (u : ℂ) p (negExp ⁻¹' B) +
        ENNReal.ofReal (C * u ^ p) := by
  let x := negExp (u : ℂ)
  let E := B ∩ (unitDisk \ {x})
  let S := strip ∩ negExp ⁻¹' E
  have hexp : Continuous negExp := Complex.continuous_exp.comp continuous_neg
  have hE : MeasurableSet E :=
    hB.inter (Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _))
  have hS : MeasurableSet S := strip_measurable.inter (hexp.measurable hE)
  have him : negExp '' S = E \ {0} := by
    rw [show S = strip ∩ negExp ⁻¹' E from rfl, image_inter_preimage, negExp_image_strip]
    ext z
    simp [E, and_left_comm, and_assoc, and_comm]
  have htarget : greenWeightedArea unitDisk x p B =
      ∫⁻ w in S, ENNReal.ofReal (diskStripDensity p u w) ∂planeArea := by
    rw [greenWeightedArea_apply unitDisk x p B (show IsOpen unitDisk from Metric.isOpen_ball)]
    change (∫⁻ z in E, _ ∂planeArea) = _
    rw [← setLIntegral_congr (show E \ {0} =ᵐ[planeArea] E from by
      filter_upwards [planeArea.ae_ne (0 : ℂ)] with z hz
      simp [hz])]
    rw [← him, conformal_change univ S negExp
      ⟨isOpen_univ, fun z _ => Complex.differentiableAt_exp.comp z differentiableAt_id.neg⟩
      (subset_univ _) hS.nullMeasurableSet (negExp_injOn.mono inter_subset_left)]
    apply setLIntegral_congr_fun hS
    intro w hw
    dsimp only
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    unfold diskStripDensity
    congr 1
    change ‖deriv negExp w‖^2 *
      (planeGreen unitDisk x (negExp w) ^ p * hyperbolicDensity unitDisk (negExp w)^2) = _
    rw [mul_left_comm, disk_jacobian_density hw.1.1, mul_one_div]
  let T : ℤ → Set ℂ := fun j => shift j '' S
  have hshift (j : ℤ) : Continuous (shift j) := continuous_id.add continuous_const
  have hinj (j : ℤ) : Injective (shift j) := add_left_injective _
  have hmT (j : ℤ) : MeasurableSet (T j) := by
    have he : T j = shift (-j) ⁻¹' S := by
      have hinv (w : ℂ) : shift j (shift (-j) w) = w := by
        unfold shift
        push_cast
        ring
      ext w
      constructor
      · rintro ⟨a, ha, h⟩
        change shift (-j) w ∈ S
        rwa [← h, hinj j (hinv (shift j a))]
      · exact fun h => ⟨_, h, hinv w⟩
    rw [he]
    exact (hshift (-j)).measurable hS
  have hdT : Pairwise (Disjoint on T) := by
    intro j k hjk
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨v, hv, rfl⟩ ⟨w, hw, h⟩
    exact hjk (strip_translate_unique hv.1 hw.1 h.symm)
  have hsource :
      (∫⁻ w in S, ∑' j : ℤ, ENNReal.ofReal (liftStripDensity p u w j) ∂planeArea) ≤
        greenWeightedArea rightHalfPlane (u : ℂ) p (negExp ⁻¹' B) := by
    rw [lintegral_tsum (fun j => (liftStripDensity_measurable p u j).aemeasurable),
      greenWeightedArea_apply _ _ _ _ isOpen_rightHalfPlane]
    let weight : ℂ → ℝ≥0∞ := fun w =>
      ENNReal.ofReal (planeGreen rightHalfPlane (u : ℂ) w ^ p *
        hyperbolicDensity rightHalfPlane w ^ 2)
    have hsub : (⋃ j, T j) ⊆ negExp ⁻¹' B ∩ (rightHalfPlane \ {(u : ℂ)}) := by
      intro z hz
      obtain ⟨j, w, hw, rfl⟩ := mem_iUnion.mp hz
      have hwE : negExp w ∈ E := hw.2
      rw [mem_inter_iff, mem_preimage, negExp_shift]
      exact ⟨hwE.1, by
        refine ⟨?_, ?_⟩
        · change 0 < (shift j w).re
          rw [shift_re]
          exact hw.1.1
        · intro h
          exact hwE.2.2 (by rw [← negExp_shift j w, mem_singleton_iff.mp h]; rfl)⟩
    calc
      _ = ∑' j : ℤ, ∫⁻ z in T j, weight z ∂planeArea := by
        apply tsum_congr
        intro j
        rw [conformal_change univ S (shift j)
          ⟨isOpen_univ, fun z _ => (differentiableAt_id.add_const _ : DifferentiableAt ℂ _ z)⟩
          (subset_univ _) hS.nullMeasurableSet (hinj j).injOn]
        apply setLIntegral_congr_fun hS
        intro w hw
        have hd : deriv (shift j) w = 1 := ((hasDerivAt_id w).add_const _).deriv
        dsimp only
        rw [hd, norm_one, one_pow, ENNReal.ofReal_one, one_mul]
        have hshiftEq : shift j w = ⟨w.re, w.im + 2 * Real.pi * (j : ℝ)⟩ :=
          Complex.ext (shift_re _ _) (shift_im _ _)
        have hm : (shift j w) ∈ rightHalfPlane := by
          change 0 < (shift j w).re
          rw [shift_re]
          exact hw.1.1
        have hρ : hyperbolicDensity rightHalfPlane (shift j w) =
            1 / ((shift j w).re - 0) := (hyperbolicDensity_halfPlane 0).2 _ hm
        have hG := congrArg ENNReal.toReal (halfPlaneGreenTerm_eq_green (θ := w.im) hu hw.1.1 j)
        change _ = planeGreen rightHalfPlane (u : ℂ) _ at hG
        unfold liftStripDensity weight
        rw [← hshiftEq] at hG
        rw [hG, hρ, sub_zero, shift_re, div_pow, one_pow, div_eq_mul_inv, one_div]
      _ = ∫⁻ z in ⋃ j, T j, weight z ∂planeArea := (lintegral_iUnion hmT hdT _).symm
      _ ≤ _ := lintegral_mono_set hsub
  rw [htarget]
  calc
    _ ≤ ∫⁻ w in S, (∑' j : ℤ, ENNReal.ofReal (liftStripDensity p u w j)) +
        greenDensityError p u (coords w) ∂planeArea :=
      lintegral_mono (stripDensity_le p u)
    _ ≤ _ := by
      rw [lintegral_add_left (Measurable.tsum (liftStripDensity_measurable p u))]
      exact add_le_add hsource ((lintegral_mono_set inter_subset_left).trans herr)


open private pair_comp pair_symm rotation_pair from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Disk
open private ball_simplyConnected ball_proper from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Green
open private holomorphic_continuousOn from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.PuncturedModel

private theorem verticalTranslation_pair (b : ℝ) :
    BiholomorphicPair rightHalfPlane rightHalfPlane
      (fun w => w - (b : ℂ) * I) (fun w => w + (b : ℂ) * I) := by
  refine ⟨⟨isOpen_rightHalfPlane, fun _ _ => differentiableAt_id.sub_const _⟩,
    ⟨isOpen_rightHalfPlane, fun _ _ => differentiableAt_id.add_const _⟩,
    ?_, ?_, ?_, ?_⟩
  · intro z hz
    change 0 < (z - (b : ℂ) * I).re
    simpa [sub_re, mul_re, mul_im] using hz
  · intro z hz
    change 0 < (z + (b : ℂ) * I).re
    simpa [add_re, mul_re, mul_im] using hz
  · intro z _
    exact sub_add_cancel _ _
  · intro z _
    exact add_sub_cancel_right _ _

private theorem proper_of_halfPlane_pair {V : Set ℂ} {g k : ℂ → ℂ}
    (hg : BiholomorphicPair V rightHalfPlane g k) : V ≠ univ := by
  intro he
  let f := negExp ∘ g
  have hd : Differentiable ℂ f := fun z =>
    (Complex.differentiableAt_exp.comp (g z) differentiableAt_id.neg).comp z
      (hg.1.2 z (by rw [he]; exact mem_univ z))
  have hmaps : MapsTo f V unitDisk := fun z hz =>
    exp_neg_mem_disk_iff.mpr (hg.2.2.1 hz)
  have hb : Bornology.IsBounded (range f) :=
    Metric.isBounded_ball.subset (range_subset_iff.mpr (fun z => hmaps (by rw [he]; exact mem_univ z)))
  have h1 : (1 : ℂ) ∈ rightHalfPlane := by change 0 < (1 : ℂ).re; simp
  have h2 : (2 : ℂ) ∈ rightHalfPlane := by change 0 < (2 : ℂ).re; simp
  have hh := hd.apply_eq_apply_of_bounded hb (k 1) (k 2)
  change negExp (g (k 1)) = negExp (g (k 2)) at hh
  rw [hg.2.2.2.2.2 h1, hg.2.2.2.2.2 h2] at hh
  have hn := congrArg norm hh
  simp [negExp, Complex.norm_exp, Real.exp_injective.eq_iff, neg_re] at hn

private theorem weightedArea_preimage_congr {U : Set ℂ} {x : ℂ} {p : ℝ}
    (ho : IsOpen U) {A B : Set ℂ} (h : ∀ z ∈ U, z ∈ A ↔ z ∈ B) :
    greenWeightedArea U x p A = greenWeightedArea U x p B := by
  rw [greenWeightedArea_apply _ _ _ _ ho, greenWeightedArea_apply _ _ _ _ ho]
  have he : A ∩ (U \ {x}) = B ∩ (U \ {x}) :=
    Set.ext fun z => ⟨fun hz => ⟨(h z hz.2.1).mp hz.1, hz.2⟩,
      fun hz => ⟨(h z hz.2.1).mpr hz.1, hz.2⟩⟩
  rw [he]

theorem greenWeightedArea_punctured_le :
    Specs.YeChenExp.CTransport.greenWeightedArea_punctured_le_type := by
  classical
  intro p hp hp'
  obtain ⟨C₀, hC₀, herror⟩ := greenDensityError_integral p hp hp'
  let M := greenWeightedMass p
  have hM := (greenWeightedMass_lt_top p).mpr hp
  change M < ⊤ at hM
  let C := max C₀ M.toReal
  refine ⟨C, hC₀.trans_le (le_max_left _ _), ?_⟩
  intro U V F y hUo hUs hUp h0 hVs hF hy B hB hBU
  obtain ⟨ψ, φ, g, k, hψ, hψ0, hg, hcomm⟩ :=
    universal_cover_model hUo hUs hUp h0 hVs hF
  have hVo := hg.1.1
  have hVp := proper_of_halfPlane_pair hg
  obtain ⟨hFmap, _, _⟩ := hF.2.2.1
  have hx := hFmap hy
  let u := (g y).re
  let b := (g y).im
  have hu : 0 < u := hg.2.2.1 hy
  have hheight : (Specs.YeChenExp.Geometry.green U 0 (F y)).toReal = u := by
    have hcp := hUs.isPathConnected.isConnected.2.connectedComponentIn h0
    have hgreen := planeGreen_eq_riemann
      (isRiemannComponent_of_domain hUo hUs hUp h0)
      (by rw [hcp]; exact hψ) hψ0 (hcp.symm ▸ hx.1) hx.2
    change Specs.YeChenExp.Green.planeGreen U 0 (F y) = _
    rw [hgreen, show φ (F y) = negExp (g y) from hcomm hy]
    simp [negExp, Complex.norm_exp, neg_re, u]
  change greenWeightedArea U (F y) p B ≤
    greenWeightedArea V y p (F ⁻¹' B) + ENNReal.ofReal (C * min _ 1)
  rw [hheight]
  by_cases hbig : 1 ≤ u
  · have hp0 : 0 < p := by linarith
    have he := Real.one_le_rpow hbig hp0.le
    rw [min_eq_right he, mul_one]
    calc
      _ ≤ greenWeightedArea U (F y) p U := measure_mono hBU
      _ = M := greenWeightedArea_mass p hUo hUs hUp hx.1
      _ ≤ ENNReal.ofReal C := by
        rw [← ENNReal.ofReal_toReal hM.ne]
        exact ENNReal.ofReal_le_ofReal (le_max_right C₀ M.toReal)
      _ ≤ _ := le_add_of_nonneg_left bot_le
  · have hsmall := lt_of_not_ge hbig
    have hp0 : 0 < p := by linarith
    rw [min_eq_left (Real.rpow_le_one hu.le hsmall.le hp0.le)]
    let c := Complex.exp ((b : ℂ) * I)
    have hc : ‖c‖ = 1 := by simp [c, Complex.norm_exp, mul_re]
    let q := (fun z => c * z) ∘ φ
    let r := ψ ∘ (fun z => c⁻¹ * z)
    have hq : BiholomorphicPair U unitDisk q r :=
      pair_comp (rotation_pair hc) (pair_symm hψ)
    let a := (fun w => w - (b : ℂ) * I) ∘ g
    have ha : BiholomorphicPair V rightHalfPlane a
        (k ∘ fun w => w + (b : ℂ) * I) := pair_comp (verticalTranslation_pair b) hg
    have hay : a y = (u : ℂ) := by
      apply Complex.ext <;> simp [a, u, b, sub_re, sub_im, mul_re, mul_im]
    have hqF {z : ℂ} (hz : z ∈ V) : q (F z) = negExp (a z) := by
      change c * φ (F z) = Complex.exp (-(g z - (b : ℂ) * I))
      rw [show φ (F z) = negExp (g z) from hcomm hz]
      unfold c negExp
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add]
    have hqy : q (F y) = negExp (u : ℂ) := (hqF hy).trans (congrArg negExp hay)
    let D := unitDisk ∩ (unitDisk.piecewise r (fun _ => 0)) ⁻¹' B
    have hdO : IsOpen unitDisk := Metric.isOpen_ball
    have hdS : IsSimplyConnected unitDisk := ball_simplyConnected 0 zero_lt_one
    have hdP : unitDisk ≠ univ := ball_proper 0 1
    have hHproper : rightHalfPlane ≠ univ := by
      intro h
      have hz : (0 : ℂ) ∈ rightHalfPlane := by rw [h]; exact mem_univ _
      simp at hz
    have hD : MeasurableSet D := hdO.measurableSet.inter
      ((holomorphic_continuousOn hq.2.1).measurable_piecewise continuousOn_const
        hdO.measurableSet hB)
    have hqD {z : ℂ} (hz : z ∈ U) : q z ∈ D ↔ z ∈ B := by
      change (q z ∈ unitDisk ∧ unitDisk.piecewise r (fun _ => 0) (q z) ∈ B) ↔ _
      rw [piecewise_eq_of_mem _ _ _ (hq.2.2.1 hz), hq.2.2.2.2.1 hz]
      simp [hq.2.2.1 hz]
    have htarget : greenWeightedArea U (F y) p B =
        greenWeightedArea unitDisk (negExp (u : ℂ)) p D := by
      have hmap := greenWeightedArea_map p hUo hUs hUp hdO hdS hdP hx.1 ⟨r, hq⟩
      have he := congrArg (fun μ : Measure ℂ => μ D) hmap
      change Measure.map q (greenWeightedArea U (F y) p) D =
        greenWeightedArea unitDisk (q (F y)) p D at he
      rw [Measure.map_apply_of_aemeasurable
        (weightedArea_aemeasurable hUo (holomorphic_continuousOn hq.1) (F y) p) hD, hqy] at he
      rw [← he]
      exact weightedArea_preimage_congr hUo (fun z hz => (hqD hz).symm)
    have hsource : greenWeightedArea V y p (F ⁻¹' B) =
        greenWeightedArea rightHalfPlane (u : ℂ) p (negExp ⁻¹' D) := by
      have hmap := greenWeightedArea_map p hVo hVs hVp isOpen_rightHalfPlane
        simplyConnected_rightHalfPlane hHproper hy ⟨_, ha⟩
      have he := congrArg (fun μ : Measure ℂ => μ (negExp ⁻¹' D)) hmap
      change Measure.map a (greenWeightedArea V y p) (negExp ⁻¹' D) =
        greenWeightedArea rightHalfPlane (a y) p (negExp ⁻¹' D) at he
      have hpre : MeasurableSet (negExp ⁻¹' D) :=
        (Complex.continuous_exp.comp continuous_neg).measurable hD
      rw [Measure.map_apply_of_aemeasurable
        (weightedArea_aemeasurable hVo (holomorphic_continuousOn ha.1) y p) hpre, hay] at he
      rw [← he]
      apply weightedArea_preimage_congr hVo
      intro z hz
      change F z ∈ B ↔ negExp (a z) ∈ D
      rw [← hqF hz, hqD (hFmap hz).1]
    rw [htarget, hsource]
    apply (model_transport hu D hD (complex_strip_error_le (herror u hu hsmall))).trans
    exact add_le_add_right (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C₀ M.toReal) (Real.rpow_nonneg hu.le _))) _

/-- The preimage evaluation of the pushforward is valid for a total representative
of a holomorphic covering, with no measurability assumption off its source. -/
theorem greenWeightedArea_map_cover_apply {V U : Set ℂ} {F : ℂ → ℂ}
    (hF : PlaneHolomorphicCover V U F) (y : ℂ) (p : ℝ) {B : Set ℂ}
    (hB : MeasurableSet B) :
    Measure.map F (greenWeightedArea V y p) B = greenWeightedArea V y p (F ⁻¹' B) := by
  have hhol := (Cover.plane_holomorphic_iff V F).mp hF.2.1
  exact Measure.map_apply_of_aemeasurable
    (weightedArea_aemeasurable hhol.1 (holomorphic_continuousOn hhol) y p) hB

end YeChenExp
