import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PacketEstimate
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PacketResolution
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ContDiff
namespace JointExpansions.AN19.PacketEstimate
open PacketResolution
open private packet_smooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PacketResolution
variable {d : ℕ}

set_option maxHeartbeats 800000 in
def packetMap (h : SemiParam) (w : Phase d) : SchwartzMap (E d) ℂ where
  toFun := packet h w
  smooth' := by
    have H : ContDiff ℝ ∞ (fun x : E d => (w,x)) := contDiff_const.prodMk contDiff_id
    change ContDiff ℝ ∞ ((fun z : Phase d × E d => packet h z.1 z.2) ∘ (fun x => (w,x)))
    exact (packet_smooth (d:=d) h).comp H
  decay' k n := by
    obtain ⟨m,A,H⟩ := packet_growth h d k n
    exact ⟨_, H w⟩

theorem packets : Expected.packets := fun _ h w => ⟨packetMap h w, rfl⟩

lemma phase_dim : Module.finrank ℝ (Phase d) = 2*d := by
  simp [Phase, E, Module.finrank_prod, two_mul]

lemma sq_smul (r : ℝ) (x : Phase d) :
    lengthSq (r • x) = r^2 * lengthSq x := by
  simp [lengthSq, norm_smul, mul_pow, ← mul_add]

private def profile (N : ℕ) (x : Phase d) := ((1 + lengthSq x)^N)⁻¹

private lemma profile_int (N : ℕ) (hN : d < N) :
    Integrable (profile (d:=d) N) (volume.prod volume) := by
  have e : (Module.finrank ℝ (Phase d) : ℝ) < 2 * (N : ℝ) := by
    rw [phase_dim]
    exact_mod_cast Nat.mul_lt_mul_of_pos_left hN (by decide : 0 < 2)
  refine (integrable_rpow_neg_one_add_norm_sq e).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · unfold profile lengthSq
    exact (by fun_prop (disch := intro x; positivity) : Continuous _).aestronglyMeasurable
  rw [show -(2*(N:ℝ))/2 = -(N:ℝ) by ring, Real.rpow_neg (by positivity), Real.rpow_natCast]
  unfold profile lengthSq
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  rw [Prod.norm_def]
  rcases le_total ‖x.1‖ ‖x.2‖ with ha|ha
  · rw [max_eq_right ha]; exact le_add_of_nonneg_left (by positivity)
  · rw [max_eq_left ha]; exact le_add_of_nonneg_right (by positivity)

theorem schur : Expected.schur := by
  intro d N hN
  let B := ((2*Real.pi)^d)⁻¹ * ∫ x : Phase d, profile N x ∂volume.prod volume
  refine ⟨|B|+1, by positivity, fun h z => ?_⟩
  have hp := h.property.1
  let r := Real.sqrt h.val
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr2 : r^2 = h.val := Real.sq_sqrt hp.le
  let f := fun x : Phase d => profile N (r⁻¹ • x)
  have he (x y : Phase d) : weight N h x y = f (x-y) := by
    unfold weight f profile
    rw [sq_smul, inv_pow, hr2, div_eq_inv_mul]
  have hf : Integrable f (volume.prod volume) :=
    (profile_int N hN).comp_smul (inv_ne_zero hr.ne')
  have hb : (∫ x, f x ∂packetMeasure d h) ≤ |B| + 1 := by
    refine le_trans (le_of_eq ?_) ((le_abs_self B).trans (by simp))
    unfold packetMeasure f B
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
      Measure.integral_comp_inv_smul, phase_dim, pow_mul, hr2, abs_of_pos (by positivity),
      smul_eq_mul, smul_eq_mul, mul_pow (2 * Real.pi) h.val]
    field_simp
  rw [show weight N h z = fun w => f (z-w) from funext (he z)]
  simp_rw [he]
  unfold packetMeasure at hb ⊢
  rw [integral_smul_measure] at hb
  have sym (w : Phase d) : f (z-w) = f (w-z) := by
    unfold f profile; rw [← neg_sub w z, smul_neg]; simp only [lengthSq, Prod.fst_neg, Prod.snd_neg, norm_neg]
  simp_rw [sym]
  have hi := (hf.comp_sub_right z).smul_measure (c := ENNReal.ofReal (((2*Real.pi*h.val)^d)⁻¹)) ENNReal.ofReal_ne_top
  refine ⟨hi, hi, ?_, ?_⟩
  all_goals rw [integral_smul_measure, integral_sub_right_eq_self]; exact hb

private def center (r : ℝ) (z w v : Phase d) := (2:ℝ)⁻¹ • (z+w) + r • v
private def shift (r : ℝ) (z w : Phase d) (t : E d) := z.1-w.1 + (2*r) • t
private def angle (h : SemiParam) (z w : Phase d) :=
  (dot w.2 z.1 - dot z.2 w.1) / (2*h.val)

private lemma realPart (r : ℝ) (hr : 0 < r) (z w v : Phase d) (t : E d) :
    let X := (center r z w v).1
    let s := shift r z w t
    (-‖X - (2:ℝ)⁻¹ • s - w.1‖^2 / (2*r^2)) +
    (-‖X + (2:ℝ)⁻¹ • s - z.1‖^2 / (2*r^2)) = -‖v.1‖^2 - ‖t‖^2 := by
  dsimp [center, shift]
  rw [show (2:ℝ)⁻¹ • (z.1+w.1) + r • v.1 - (2:ℝ)⁻¹ • (z.1-w.1 + (2*r) • t) - w.1 =
    r • (v.1-t) by module,
    show (2:ℝ)⁻¹ • (z.1+w.1) + r • v.1 + (2:ℝ)⁻¹ • (z.1-w.1 + (2*r) • t) - z.1 =
    r • (v.1+t) by module]
  simp only [norm_smul, Real.norm_of_nonneg hr.le]
  field_simp
  rw [norm_sub_sq_real, norm_add_sq_real]
  ring

private lemma imagPart (h : SemiParam) (r : ℝ) (hr : 0 < r) (hr2 : r^2 = h.val)
    (z w v : Phase d) (t : E d) :
    let X := (center r z w v).1
    let s := shift r z w t
    dot s (center r z w v).2 / h.val +
    dot w.2 (X - (2:ℝ)⁻¹ • s - (2:ℝ)⁻¹ • w.1) / h.val -
    dot z.2 (X + (2:ℝ)⁻¹ • s - (2:ℝ)⁻¹ • z.1) / h.val =
    angle h z w + phaseDot (rotation (z-w)) v / r + 2 * dot v.2 t := by
  dsimp [center, shift, angle, phaseDot, rotation, dot]
  rw [real_inner_comm _ (z.1 - w.1 + (2*r) • t), ← hr2]
  simp only [inner_add_left, inner_sub_left, inner_neg_left, real_inner_smul_left,
    inner_add_right, inner_sub_right, real_inner_smul_right]
  rw [real_inner_comm z.1 v.2, real_inner_comm w.1 v.2]
  field_simp
  ring

private lemma affine_integral {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (μ : Measure V) [μ.IsAddHaarMeasure] (f : V → ℂ) (x : V) {r : ℝ} (hr : 0 < r) :
    (∫ y, f y ∂μ) = (r : ℂ)^Module.finrank ℝ V * ∫ t, f (x+r • t) ∂μ := by
  rw [Measure.integral_comp_smul_of_nonneg μ (fun y => f (x+y)) r (hR:=hr.le)]
  simp only [integral_add_left_eq_self, real_smul, ofReal_inv, ofReal_pow]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.mpr hr.ne')), one_mul]

private def amp (d : ℕ) (h : SemiParam) : ℝ := (Real.pi*h.val)^(-(d:ℝ)/4)

private lemma factor (h : SemiParam) (z w v : Phase d) (t : E d)
    (r : ℝ) (hr : 0 < r) (hr2 : r^2 = h.val) :
    let X := center r z w v
    let s := shift r z w t
    exp (I * ((dot s X.2 / h.val : ℝ) : ℂ)) *
      hermitian (packet h w (X.1 - (2:ℝ)⁻¹ • s)) (packet h z (X.1 + (2:ℝ)⁻¹ • s)) =
    ((amp d h : ℂ)^2 * exp (I * angle h z w) *
      exp (-(‖v.1‖:ℂ)^2) * exp (I * ((phaseDot (rotation (z-w)) v / r : ℝ) : ℂ))) *
      exp (-(1:ℂ) * (‖t‖:ℂ)^2 + (2*I) * dot v.2 t) := by
  have A := realPart r hr z w v t
  have B := imagPart h r hr hr2 z w v t
  rw [hr2] at A
  dsimp only at A B ⊢
  simp only [hermitian, RCLike.inner_apply, packet, map_mul, ← exp_conj, conj_ofReal,
    map_add, conj_I, amp]
  generalize (Real.pi*h.val)^(-(d:ℝ)/4) = c
  rw [show ∀ a b e : ℂ, exp a * (↑c * exp b * (↑c * exp e)) =
    (c:ℂ)^2 * exp (a+b+e) by intros; rw [exp_add, exp_add]; ring]
  simp only [mul_assoc, ← exp_add]
  congr 2
  have a := congrArg Complex.ofReal A
  have b := congrArg Complex.ofReal B
  simp only [ofReal_add, ofReal_sub, ofReal_neg, ofReal_pow, ofReal_mul, ofReal_ofNat] at a b ⊢
  linear_combination a + I * b

private lemma fourierGaussian (u : E d) :
    (∫ t : E d, exp (-(1:ℂ) * (‖t‖:ℂ)^2 + (2*I) * dot u t)) =
    ((Real.pi ^ ((d:ℝ)/2) : ℝ) : ℂ) * exp (-(‖u‖:ℂ)^2) := by
  unfold dot
  rw [GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by simp : 0 < (1:ℂ).re),
    ofReal_cpow Real.pi_pos.le]
  simp [E, mul_pow, I_sq]
  ring_nf

private lemma normalization (d : ℕ) (h : SemiParam) (r : ℝ) (hr : 0 < r) (hr2 : r^2 = h.val) :
    (((2*Real.pi*h.val)^d : ℝ):ℂ)⁻¹ * (r:ℂ)^(2*d) *
      (((2*r:ℝ):ℂ)^d * (amp d h : ℂ)^2 * ((Real.pi ^ ((d:ℝ)/2) : ℝ) : ℂ)) =
    ((Real.pi:ℂ)^d)⁻¹ := by
  have hp := h.property.1
  have H : r^d * amp d h ^ 2 * Real.pi ^ ((d:ℝ)/2) = 1 := by
    unfold amp
    rw [← Real.rpow_mul_natCast (by positivity), show -(d:ℝ)/4 * (↑(2:ℕ):ℝ) = -((d:ℝ)/2) by norm_num; ring,
      Real.rpow_neg (by positivity), Real.mul_rpow Real.pi_pos.le hp.le, ← hr2,
      ← Real.rpow_natCast_mul hr.le, show (↑(2:ℕ):ℝ) * ((d:ℝ)/2) = d by norm_num; ring,
      Real.rpow_natCast]
    field_simp
  norm_cast
  rw [pow_mul, hr2, mul_pow (2*Real.pi), mul_pow 2 r, mul_pow 2 Real.pi]
  field_simp
  exact H

private lemma test_eval (h : SemiParam) (z w v : Phase d) (r : ℝ) (hr : 0 < r)
    (hr2 : r^2 = h.val) (u g : SchwartzMap (E d) ℂ)
    (hu : ⇑u = packet h w) (hg : ⇑g = packet h z) :
    weylTest h u g (center r z w v) =
    (((2*r:ℝ):ℂ)^d * (amp d h : ℂ)^2 * ((Real.pi ^ ((d:ℝ)/2) : ℝ) : ℂ)) *
      exp (I * angle h z w) * Real.exp (-lengthSq v) *
      exp (I * ((phaseDot (rotation (z-w)) v / r : ℝ) : ℂ)) := by
  unfold weylTest euclideanVolume
  rw [hu, hg, affine_integral volume _ (z.1-w.1) (show 0 < 2*r by positivity)]
  simp_rw [← show ∀ t, shift r z w t = z.1-w.1 + (2*r) • t from fun _ => rfl,
    factor h z w v _ r hr hr2]
  rw [integral_const_mul, fourierGaussian, ofReal_exp]
  simp only [E, finrank_euclideanSpace, Fintype.card_fin, lengthSq, ofReal_neg, ofReal_add,
    ofReal_pow, neg_add, exp_add]
  ring

theorem formula : Expected.formula := by
  intro d h z w
  refine ⟨angle h z w, fun a u g hu hg => ?_⟩
  let r := Real.sqrt h.val
  have hr : 0 < r := Real.sqrt_pos.mpr h.property.1
  have hr2 : r^2 = h.val := Real.sq_sqrt h.property.1.le
  unfold weylPairing euclideanVolume gaussianIntegral
  rw [affine_integral _ _ ((2:ℝ)⁻¹ • (z+w)) hr, phase_dim,
    ← normalization d h r hr hr2, ← integral_const_mul, ← integral_const_mul,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have ev := test_eval h z w v r hr hr2 u g hu hg
  unfold center at ev
  rw [ev]
  unfold r
  ring

open scoped FourierTransform

private def coord (v : Phase d) : Fin d ⊕ Fin d → ℝ := Sum.elim v.1 v.2

private lemma expand (v : Phase d) : ∑ j, coord v j • axis j = v := by
  rw [Fintype.sum_sum_type]
  ext i <;> simp [coord, axis, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]

private lemma coord_le (v : Phase d) (j : Fin d ⊕ Fin d) : ‖coord v j‖ ≤ ‖v‖ := by
  cases j with
  | inl i => exact (PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)
  | inr i => exact (PiLp.norm_apply_le v.2 i).trans (norm_snd_le v)

private lemma op_le {k : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin k => Phase d) ℂ) :
    ‖T‖ ≤ ∑ J : Fin k → Fin d ⊕ Fin d, ‖T (axis ∘ J)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have e : T m = ∑ J : Fin k → Fin d ⊕ Fin d, (∏ i, coord (m i) (J i)) • T (axis ∘ J) := by
    have h := T.map_sum (fun i (j : Fin d ⊕ Fin d) => coord (m i) j • axis j)
    simp_rw [expand, T.map_smul_univ] at h
    exact h
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [norm_smul, norm_prod, mul_comm]
  exact mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
    fun i _ => coord_le _ _) (norm_nonneg _)

variable {a : SemiParam → Phase d → ℂ}

lemma deriv_le (ha : IsSemiSymbol a) (h : SemiParam) {k m : ℕ} (hk : k ≤ m) (x : Phase d) :
    ‖iteratedFDeriv ℝ k (a h) x‖ ≤ derivativeSum m (a h) := by
  have bd (i : ℕ) (J : Fin i → Fin d ⊕ Fin d) :
      BddAbove (Set.range fun y => ‖iteratedFDeriv ℝ i (a h) y (axis ∘ J)‖) := by
    obtain ⟨C,hC⟩ := ha.2 i
    refine ⟨C * ∏ j, ‖axis (J j)‖, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact ((iteratedFDeriv ℝ i (a h) y).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hC h y) (by positivity))
  apply (op_le _).trans
  unfold derivativeSum
  refine le_trans ?_ (Finset.single_le_sum (f:=fun i => ∑ J : Fin i → Fin d ⊕ Fin d,
    ⨆ y, ‖iteratedFDeriv ℝ i (a h) y (axis ∘ J)‖) ?_ (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
  · exact Finset.sum_le_sum fun J _ => le_ciSup (bd k J) x
  · exact fun i _ => Finset.sum_nonneg fun J _ => (norm_nonneg _).trans (le_ciSup (bd i J) x)


private abbrev H (d : ℕ) := WithLp 2 (Phase d)

private def bell (d : ℕ) : SchwartzMap (H d) ℂ :=
  let e := (stdOrthonormalBasis ℝ (H d)).repr
  SchwartzMap.postcompCLM Complex.ofRealCLM
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ e.toContinuousLinearEquiv
      (gaussianReal _ 1 one_pos))

private lemma bell_eq (x : H d) : bell d x = (Real.exp (-lengthSq x.ofLp) : ℂ) := by
  change (Real.exp (-1 * ‖(stdOrthonormalBasis ℝ (H d)).repr x‖^2) : ℂ) = _
  rw [LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2, neg_one_mul]
  rfl

private def rescale (d : ℕ) (h : SemiParam) : H d →L[ℝ] Phase d :=
  Real.sqrt h.val • (WithLp.prodContinuousLinearEquiv 2 ℝ (E d) (E d)).toContinuousLinearMap

private lemma rescale_le (h : SemiParam) : ‖rescale d h‖ ≤ 1 := by
  refine (rescale d h).opNorm_le_bound zero_le_one ?_
  intro x
  change ‖Real.sqrt h.val • x.ofLp‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul (Real.sqrt_le_one.mpr h.property.2) _ (norm_nonneg _) zero_le_one
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, Prod.norm_def]
  change max ‖x.fst‖ ‖x.snd‖ ^ 2 ≤ _
  cases le_total ‖x.fst‖ ‖x.snd‖ with
  | inl h => rw [max_eq_right h]; exact le_add_of_nonneg_left (sq_nonneg _)
  | inr h => rw [max_eq_left h]; exact le_add_of_nonneg_right (sq_nonneg _)

private def shifted (a : SemiParam → Phase d → ℂ) (h : SemiParam) (p : Phase d) :=
  (fun y => a h (p+y)) ∘ (rescale d h)

private lemma shifted_le (ha : IsSemiSymbol a) (h : SemiParam) (p : Phase d)
    {k m : ℕ} (hk : k ≤ m) (x : H d) :
    ‖iteratedFDeriv ℝ k (shifted a h p) x‖ ≤ derivativeSum m (a h) := by
  have e : ContDiff ℝ ∞ (fun y => a h (p+y)) := (ha.1 h).comp (contDiff_const.add contDiff_id)
  unfold shifted
  rw [(rescale d h).iteratedFDeriv_comp_right e x (by simp : (k : ℕ∞ω) ≤ ∞),
    iteratedFDeriv_comp_add_left]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (rescale_le h))).trans
    (deriv_le ha h hk _)

private lemma shifted_temp (ha : IsSemiSymbol a) (h : SemiParam) (p : Phase d) :
    Function.HasTemperateGrowth (shifted a h p) := by
  refine ⟨(ha.1 h).comp (contDiff_const.add (rescale d h).contDiff), fun n =>
    ⟨0, derivativeSum n (a h), fun x => ?_⟩⟩
  simpa using shifted_le ha h p (le_refl n) x

private def localized (a : SemiParam → Phase d → ℂ) (h : SemiParam) (p : Phase d) :=
  SchwartzMap.smulLeftCLM ℂ (shifted a h p) (bell d)


private def cost (d i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (i+1), (i.choose j : ℝ) *
    ∫ x, ‖iteratedFDeriv ℝ (i-j) (bell d) x‖

private lemma derivativeIntegral (ha : IsSemiSymbol a) (h : SemiParam) (p : Phase d)
    {i m : ℕ} (hi : i ≤ m) :
    (∫ x, ‖iteratedFDeriv ℝ i (localized a h p) x‖) ≤ cost d i * derivativeSum m (a h) := by
  have ig (k : ℕ) : Integrable (fun x => ‖iteratedFDeriv ℝ k (bell d) x‖) := by
    simpa using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume (bell d) 0 k
  have it : Integrable (fun x => ‖iteratedFDeriv ℝ i (localized a h p) x‖) := by
    simpa using SchwartzMap.integrable_pow_mul_iteratedFDeriv volume (localized a h p) 0 i
  let b := fun j (x : H d) => (i.choose j : ℝ) * ‖iteratedFDeriv ℝ (i-j) (bell d) x‖ *
    derivativeSum m (a h)
  have ib (j : ℕ) (_ : j ∈ Finset.range (i+1)) : Integrable (b j) :=
    ((ig (i-j)).const_mul _).mul_const _
  unfold cost
  rw [Finset.sum_mul]
  simp_rw [← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ ib]
  refine integral_mono it (integrable_finsetSum _ ib) fun x => ?_
  unfold localized
  rw [SchwartzMap.smulLeftCLM_apply (shifted_temp ha h p)]
  apply (norm_iteratedFDeriv_mul_le (shifted_temp ha h p).1 ((bell d).smooth ⊤) x
    (n:=i) (by simp)).trans
  refine Finset.sum_le_sum fun j hj => ?_
  unfold b
  rw [mul_right_comm]
  have e := shifted_le ha h p (le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hi) x
  gcongr

private def budget (d n : ℕ) : ℝ := 2^n * ∑ i ∈ Finset.range (n+1), cost d i

private lemma fourier_le (ha : IsSemiSymbol a) (h : SemiParam) (p : Phase d)
    (w : H d) {n m : ℕ} (hn : n ≤ m) :
    ‖w‖^n * ‖𝓕 (⇑(localized a h p)) w‖ ≤ budget d n * derivativeSum m (a h) := by
  let g := localized a h p
  have e := Real.pow_mul_norm_iteratedFDeriv_fourier_le (K:=⊤) (N:=⊤) (k:=0) (n:=n)
    (g.smooth _) (fun i j _ _ => SchwartzMap.integrable_pow_mul_iteratedFDeriv volume g i j)
    le_top le_top w
  simp only [norm_iteratedFDeriv_zero, pow_zero, Nat.cast_zero, mul_zero, zero_add, one_mul,
    Finset.sum_product, Finset.sum_range_one] at e
  apply e.trans
  unfold budget
  rw [mul_assoc, Finset.sum_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun i hi => derivativeIntegral ha h p
    ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hn)

private def frequency (h : SemiParam) (q : Phase d) : H d :=
  (-(2*Real.pi*Real.sqrt h.val)⁻¹ : ℝ) • WithLp.toLp 2 (rotation q)

private lemma freq_norm (h : SemiParam) (q : Phase d) :
    lengthSq q / h.val = (2*Real.pi)^2 * ‖frequency h q‖^2 := by
  have hp := h.property.1
  rw [frequency, norm_smul, mul_pow ‖(-(2*Real.pi*Real.sqrt h.val)⁻¹ : ℝ)‖, Real.norm_eq_abs, sq_abs, neg_sq, inv_pow,
    mul_pow (2*Real.pi), Real.sq_sqrt hp.le, WithLp.prod_norm_sq_eq_of_L2]
  change lengthSq q / h.val = (2*Real.pi)^2 * (((2*Real.pi)^2*h.val)⁻¹ *
    (‖-q.2‖^2 + ‖q.1‖^2))
  rw [norm_neg, add_comm]
  unfold lengthSq
  field_simp

private lemma integral_eq (ha : IsSemiSymbol a) (h : SemiParam) (z w : Phase d) :
    gaussianIntegral h (a h) z w =
      𝓕 (⇑(localized a h ((2:ℝ)⁻¹ • (z+w)))) (frequency h (z-w)) := by
  unfold gaussianIntegral
  rw [show (volume.prod volume : Measure (Phase d)) = volume from rfl, ← (WithLp.volume_preserving_ofLp (E d) (E d)).integral_comp
    (MeasurableEquiv.toLp 2 (Phase d)).symm.measurableEmbedding, Real.fourier_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, localized,
    SchwartzMap.smulLeftCLM_apply (shifted_temp ha h _)]
  dsimp only
  rw [smul_eq_mul, bell_eq, mul_comm (exp _)]
  congr 1
  rw [frequency, real_inner_smul_right, real_inner_comm, WithLp.prod_inner_apply]
  change exp (I * ((phaseDot (rotation (z-w)) x.ofLp / Real.sqrt h.val : ℝ) : ℂ)) =
    exp (((2*Real.pi*(-(-(2*Real.pi*Real.sqrt h.val)⁻¹ *
      phaseDot (rotation (z-w)) x.ofLp)) : ℝ) : ℂ) * I)
  rw [mul_comm I]
  have hp := h.property.1
  congr 3
  field_simp

private lemma combine (N : ℕ) (x y c B : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (h0 : y ≤ B) (hn : x^(2*N)*y ≤ B) :
    y ≤ ((1+c)^N * B) * ((1+c*x^2)^N)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  rcases le_total x 1 with h|h
  · have e : 1 + c*x^2 ≤ 1+c := by
      gcongr
      exact mul_le_of_le_one_right hc (pow_le_one₀ hx h)
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) e N) h0 hy (by positivity)
  · have e : 1 + c*x^2 ≤ (1+c)*x^2 := by
      rw [add_mul, one_mul]
      exact add_le_add_left (one_le_pow₀ h) _
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) e N) hy).trans ?_
    rw [mul_pow, mul_assoc, ← pow_mul]
    exact mul_le_mul_of_nonneg_left hn (by positivity)

theorem decay : Expected.decay := by
  intro d N
  let B := |budget d 0| + |budget d (2*N)| + 1
  let c := (2*Real.pi)^2
  have hB : 0 < B := by unfold B; positivity
  have hc : 0 ≤ c := sq_nonneg _
  refine ⟨(Real.pi^d)⁻¹ * ((1+c)^N * B), by positivity, ?_⟩
  intro a ha h z w u v hu hv
  let p := (2:ℝ)⁻¹ • (z+w)
  let q := frequency h (z-w)
  let S := derivativeSum (2*N) (a h)
  have hs : 0 ≤ S := (norm_nonneg _).trans (deriv_le ha h (Nat.zero_le (2*N)) z)
  have b0 : budget d 0 ≤ B := by
    unfold B
    linarith [le_abs_self (budget d 0), abs_nonneg (budget d (2*N))]
  have bn : budget d (2*N) ≤ B := by
    unfold B
    linarith [le_abs_self (budget d (2*N)), abs_nonneg (budget d 0)]
  have lo := (fourier_le ha h p q (Nat.zero_le (2*N))).trans (mul_le_mul_of_nonneg_right b0 hs)
  rw [pow_zero, one_mul] at lo
  have hi := (fourier_le ha h p q (le_refl (2*N))).trans (mul_le_mul_of_nonneg_right bn hs)
  have est := combine N ‖q‖ _ c (B*S) (norm_nonneg _) (norm_nonneg _) hc lo hi
  obtain ⟨θ, Hθ⟩ := formula d h z w
  rw [Hθ (a h) u v hu hv, integral_eq ha h z w, norm_mul, norm_mul, norm_inv, norm_pow,
    norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_comm I, norm_exp_ofReal_mul_I, mul_one,
    weight, freq_norm]
  refine (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ (Real.pi^d)⁻¹)).trans_eq ?_
  unfold S c q
  ring

end JointExpansions.AN19.PacketEstimate
