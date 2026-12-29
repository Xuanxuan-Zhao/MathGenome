import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.InitialResolvent
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.D04_06
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
open MeasureTheory Filter Topology
namespace JointExpansions.AN19
namespace InitialResolvent

open private spectral denom weakEq A A_apply reg from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FreeInverse
open private U from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.WeakSobolev
open private pull pull_inner pos from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.FourierScale

private lemma mult (μ : Measure (E 3)) (V : E 3 → ℂ) (h : MemLp V ⊤ μ) :
    ∃ M : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ, ∀ f, ∀ᵐ x ∂μ, M f x = V x * f x := by
  let b := ContinuousLinearMap.mul ℂ ℂ
  refine ⟨b.holderL μ ⊤ 2 2 (h.toLp V), fun f => ?_⟩
  filter_upwards [b.coeFn_holder (r := 2) (h.toLp V) f, h.coeFn_toLp] with x hx hy
  exact hx.trans (by rw [hy]; rfl)

private lemma scale (f : spaceL2) :
    ‖U 3 f‖ = Real.sqrt |(((2 * Real.pi)⁻¹ : ℝ) ^ 3)⁻¹| * ‖f‖ := by
  let T := Lp.fourierTransformₗᵢ (E 3) ℂ
  have h := pull_inner (inv_ne_zero pos.ne') (T f) (T f)
  change inner ℂ (U 3 f) (U 3 f) = _ at h
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, Complex.real_smul, T.norm_map] at h
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
  apply Complex.ofReal_injective
  push_cast
  exact h

private lemma bound (k : ℂ) (R : spaceL2 →L[ℂ] spaceL2) (hr : isFreeInverse k R) :
    ‖R‖ ≤ (k.im ^ 2)⁻¹ := by
  have hk := hr.1
  refine R.opNorm_le_bound (by positivity) fun f => ?_
  have hw : weakEq k f (R f) := by
    intro φ
    rw [reg, reg]
    simpa [testPairing, A_apply, sub_eq_add_neg] using ((hr.2 f (R f)).mpr rfl).2 φ
  have hn : ‖U 3 (R f)‖ ≤ (k.im ^ 2)⁻¹ * ‖U 3 f‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(spectral k f (R f)).mp hw] with x hx
    rw [← hx, norm_mul, le_inv_mul_iff₀ (by positivity : 0 < k.im ^ 2)]
    exact mul_le_mul_of_nonneg_right (denom k hk x) (norm_nonneg _)
  rw [scale, scale, mul_left_comm (k.im ^ 2)⁻¹] at hn
  exact le_of_mul_le_mul_left hn (by positivity)

private lemma graph (V : E 3 → ℂ) (N : spaceL2 →L[ℂ] spaceL2)
    (hN : ∀ f, ∀ᵐ x ∂volume, N f x = V x * f x) (k : ℂ) (f u : spaceL2) :
    schrodingerGraph V k u f ↔ schrodingerGraph 0 k u (f - N u) := by
  unfold schrodingerGraph
  refine and_congr_right fun _ => forall_congr' fun φ => ?_
  have hi (g : spaceL2) (ψ : SchwartzTests 3) :
      Integrable (fun x => g x * ψ x) volume :=
    (Lp.memLp g).integrable_mul (ψ.memLp 2 volume)
  have hs : testPairing (f - N u : spaceL2) φ =
      testPairing f φ - testPairing (N u) φ := by
    unfold testPairing euclideanVolume
    rw [← integral_sub (hi f φ) (hi (N u) φ)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub f (N u)] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  have ha : testPairing u (fun x => (∑ j : Fin 3, D j (D j φ) x) +
      (V x - k ^ 2) * φ x) = testPairing u (A k φ) + testPairing (N u) φ := by
    unfold testPairing euclideanVolume
    rw [← integral_add (hi u (A k φ)) (hi (N u) φ)]
    apply integral_congr_ae
    filter_upwards [hN u] with x hx
    rw [hx, A_apply]
    ring
  rw [hs, ha, sub_eq_iff_eq_add]
  simp [testPairing, A_apply, sub_eq_add_neg]

private lemma neumann {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
    (R M : H →L[ℂ] H) {a : ℝ} (ha : 0 < a) (hr : ‖R‖ ≤ a⁻¹) (hm : ‖M‖ < a) :
    ∃ W : (H →L[ℂ] H)ˣ, ↑W = 1 + R * M := by
  have h : ‖-(R * M)‖ < 1 := by
    rw [norm_neg]
    refine (norm_mul_le _ _).trans_lt ((mul_le_mul_of_nonneg_right hr (norm_nonneg _)).trans_lt ?_)
    rwa [inv_mul_lt_iff₀ ha, mul_one]
  exact ⟨Units.oneSub _ h, by rw [Units.val_oneSub, sub_neg_eq_add]⟩

private lemma invert {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (W : (H →L[ℂ] H)ˣ) (f u : H) :
    f = (↑W : H →L[ℂ] H) u ↔ (↑(W⁻¹) : H →L[ℂ] H) f = u := by
  constructor
  · rintro rfl
    rw [← mul_apply_eq_comp, Units.inv_mul]
    rfl
  · rintro rfl
    rw [← mul_apply_eq_comp, Units.mul_inv]
    rfl

private lemma restrictBound {B : Set (E 3)} (hb : MeasurableSet B)
    {k : ℂ} {R : spaceL2 →L[ℂ] spaceL2} (hr : isFreeInverse k R)
    {K : restrictedL2 B →L[ℂ] restrictedL2 B} (hK : isRestrictedGreen B k K) :
    ‖K‖ ≤ (k.im ^ 2)⁻¹ := by
  refine K.opNorm_le_bound (by positivity) fun f => ?_
  obtain ⟨F,hF,h⟩ := outgoingFreeGreen.2.2 B hb k R K hr hK f
  have he : ‖F‖ = ‖f‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hF,
      eLpNorm_indicator_eq_eLpNorm_restrict hb.nullMeasurableSet]
  refine le_trans (b := ‖R F‖) ?_ ((R.le_opNorm F).trans ?_)
  · rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae h]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top (R F))
      (eLpNorm_mono_measure _ Measure.restrict_le_self)
  · rw [he]
    exact mul_le_mul_of_nonneg_right (bound k R hr) (norm_nonneg _)

private lemma compareSolutions {B : Set (E 3)} (hb : MeasurableSet B)
    {V : E 3 → ℂ} (hs : ∀ᵐ x ∂volume, x ∉ B → V x = 0)
    {N : spaceL2 →L[ℂ] spaceL2} (hN : ∀ f, ∀ᵐ x ∂volume, N f x = V x * f x)
    {M : restrictedL2 B →L[ℂ] restrictedL2 B}
    (hM : ∀ f, ∀ᵐ x ∂volume.restrict B, M f x = V x * f x)
    {k : ℂ} {R : spaceL2 →L[ℂ] spaceL2} (hr : isFreeInverse k R)
    {K : restrictedL2 B →L[ℂ] restrictedL2 B} (hK : isRestrictedGreen B k K)
    (W : (restrictedL2 B →L[ℂ] restrictedL2 B)ˣ) (hw : ↑W = 1 + K * M)
    (f : restrictedL2 B) (F u : spaceL2) (hf : ⇑F =ᵐ[volume] B.indicator (⇑f))
    (hu : schrodingerGraph V k u F) :
    ⇑u =ᵐ[volume.restrict B] ⇑((↑(W⁻¹) : restrictedL2 B →L[ℂ] restrictedL2 B) (K f)) := by
  let v : restrictedL2 B := ((Lp.memLp u).restrict B).toLp _
  have hv : ⇑v =ᵐ[volume.restrict B] ⇑u := ((Lp.memLp u).restrict B).coeFn_toLp
  have he : ⇑(F - N u) =ᵐ[volume] B.indicator (⇑(f - M v)) := by
    filter_upwards [hf, hs, hN u, Lp.coeFn_sub F (N u), (ae_restrict_iff' hb).mp hv,
      (ae_restrict_iff' hb).mp (hM v), (ae_restrict_iff' hb).mp (Lp.coeFn_sub f (M v))]
      with x h1 h2 h3 h4 h5 h6 h7
    rw [h4, Pi.sub_apply, h1, h3]
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, h7 hx, Pi.sub_apply, h6 hx, h5 hx]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, h2 hx, zero_mul, sub_zero]
  obtain ⟨G,hG,ha⟩ := outgoingFreeGreen.2.2 B hb k R K hr hK (f - M v)
  have hg : G = F - N u := Lp.ext (hG.trans he.symm)
  rw [hg, (hr.2 _ u).mp ((graph V N hN k F u).mp hu)] at ha
  have eq : K (f - M v) = v := Lp.ext (ha.trans hv.symm)
  rw [map_sub, sub_eq_iff_eq_add] at eq
  have hi := (invert W (K f) v).mp (by rw [hw]; exact eq)
  rw [hi]
  exact hv.symm

end InitialResolvent
open InitialResolvent

theorem initialResolvent : Expected.initialResolvent := by
  intro B hb _ V hV hC hs
  obtain ⟨C,hC⟩ := hC
  have hm := memLp_top_of_bound hV C hC
  obtain ⟨M,hM⟩ := mult _ V (hm.restrict B)
  obtain ⟨N,hN⟩ := mult _ V hm
  refine ⟨M,hM,?_⟩
  filter_upwards [eventually_gt_atTop (‖M‖ + ‖N‖ + 1)] with τ hτ
  have hp : ‖M‖ + ‖N‖ + 1 < ((τ : ℂ) * Complex.I).im := by simpa using hτ
  filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hp)] with k hk
  change ‖M‖ + ‖N‖ + 1 < k.im at hk
  have ht : 0 < k.im := by linarith [norm_nonneg M, norm_nonneg N]
  have ht' : ‖M‖ + ‖N‖ < k.im ^ 2 := by nlinarith [norm_nonneg M, norm_nonneg N]
  obtain ⟨R,hr,_⟩ := FreeInverse.freeInverse k ht
  have hR := bound k R hr
  obtain ⟨W,hw⟩ := neumann R N (by positivity : 0 < k.im ^ 2) hR (by linarith [norm_nonneg M])
  let S := (↑(W⁻¹) : spaceL2 →L[ℂ] spaceL2) * R
  have hS : isSchrodingerInverse V k S := by
    intro f u
    change _ ↔ (↑(W⁻¹) : spaceL2 →L[ℂ] spaceL2) (R f) = u
    rw [graph V N hN, hr.2, map_sub, sub_eq_iff_eq_add, ← invert, hw]
    rfl
  refine ⟨⟨R,hr,hR⟩, S,hS, fun K hK => ?_⟩
  have h := restrictBound hb hr hK
  obtain ⟨Z,hZ⟩ := neumann K M (by positivity : 0 < k.im ^ 2) h (by linarith [norm_nonneg N])
  exact ⟨h,Z,hZ, fun f F hf =>
    compareSolutions hb hs hN hM hr hK Z hZ f F (S F) hf ((hS F _).mpr rfl)⟩

end JointExpansions.AN19
