import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.RealMethod
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.KSampling
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
namespace JointExpansions.AN13

variable {𝕜 : Type*} [RCLike 𝕜]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  (i : InterpolationInclusion 𝕜 Y X) (f : X)

theorem kFunctional_le_norm {t : ℝ} (ht : 0 ≤ t) : kFunctional i f t ≤ ‖f‖ := by
  simpa using kFunctional_le_cost i f ht 0

theorem kFunctional_properties : KSamplingSpec.properties := by
  intro 𝕜 _ Y _ _ X _ _ i f
  have m : MonotoneOn (kFunctional i f) (Ioi 0) := by
    intro s hs t _ h
    exact le_ciInf fun y => (kFunctional_le_cost i f (le_of_lt hs) y).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right h (norm_nonneg _)))
  refine ⟨m, ?_, (show Monotone (fun t : ↥(Ioi (0 : ℝ)) => kFunctional i f t.val)
    from fun s t h => m s.property t.property h).measurable, ?_⟩
  · intro s hs t ht h
    change 0 < s at hs
    change 0 < t at ht
    rw [le_div_iff₀ hs]
    apply le_ciInf
    intro y
    rw [div_mul_eq_mul_div, div_le_iff₀ ht]
    apply (mul_le_mul_of_nonneg_right (kFunctional_le_cost i f ht.le y) hs.le).trans
    nlinarith [mul_le_mul_of_nonneg_left h (norm_nonneg (f - i.val y))]
  · intro t ht
    refine le_antisymm (kFunctional_le_norm i f (le_trans zero_le_one
      ((le_max_left _ _).trans ht))) (le_ciInf fun y => ?_)
    exact (norm_le_norm_sub_add f (i.val y)).trans (add_le_add le_rfl
      ((i.val.le_opNorm y).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans ht) (norm_nonneg y))))

private def wt (θ : InterpolationTheta) (t : ℝ) :=
  ENNReal.ofReal (t ^ (-θ.val) * kFunctional i f t)

private lemma compareWt (θ : InterpolationTheta) {s t b : ℝ}
    (hs : 0 < s) (ht : s ≤ t) (hb : 0 < b) (h : b*t ≤ s) :
    ENNReal.ofReal b * wt i f θ t ≤ wt i f θ s ∧
    wt i f θ s ≤ ENNReal.ofReal (b ^ (-θ.val)) * wt i f θ t := by
  have tp := hs.trans_le ht
  obtain ⟨m,a,_⟩ := kFunctional_properties i f
  have hK : b * kFunctional i f t ≤ kFunctional i f s := by
    have d := a (show s ∈ Ioi 0 from hs) (show t ∈ Ioi 0 from tp) ht
    rw [div_le_div_iff₀ tp hs] at d
    apply le_of_mul_le_mul_right _ tp
    rw [mul_comm b, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h (kFunctional_nonneg i f tp.le)).trans d
  have hn := neg_nonpos.mpr θ.property.1.le
  unfold wt
  rw [← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (Real.rpow_nonneg hb.le _)]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_left_comm]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hs ht hn) hK
      (mul_nonneg hb.le (kFunctional_nonneg i f tp.le)) (by positivity)
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc, ← Real.mul_rpow hb.le tp.le]
    exact mul_le_mul (Real.rpow_le_rpow_of_nonpos (mul_pos hb tp) h hn)
      (m hs tp ht) (kFunctional_nonneg i f hs.le) (by positivity)

private lemma mass {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (c : ℝ≥0∞) :
    (∫⁻ t in Ioc a b, c / ENNReal.ofReal t) = c * ENNReal.ofReal (Real.log (b/a)) := by
  have hi : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc a b) :=
    (continuousOn_id.inv₀ (fun x (hx : x ∈ Icc a b) => (ha.trans_le hx.1).ne')).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  rw [← integral_inv_of_pos ha (ha.trans_le h), intervalIntegral.integral_of_le h,
    ofReal_integral_eq_lintegral_ofReal hi (ae_restrict_of_forall_mem measurableSet_Ioc
      (fun t ht => inv_nonneg.mpr (ha.trans ht.1).le)),
    ← lintegral_const_mul c (by fun_prop)]
  apply setLIntegral_congr_fun measurableSet_Ioc
  intro t ht
  dsimp
  rw [div_eq_mul_inv, ENNReal.ofReal_inv_of_pos (ha.trans ht.1)]

private lemma equivBounds {Z : Type*} {F G : Z → ℝ≥0∞} (c d : ℝ≥0∞)
    (hc : c ≠ ∞) (hd : d ≠ ∞)
    (h : ∀ z, F z ≤ c * G z ∧ G z ≤ d * F z) : scaleEquivalent F G := by
  refine ⟨c.toNNReal + 1, d.toNNReal + 1, by positivity, by positivity, fun z => ?_⟩
  simp only [ENNReal.coe_add, ENNReal.coe_one, ENNReal.coe_toNNReal hc, ENNReal.coe_toNNReal hd]
  exact ⟨(h z).1.trans (by gcongr; exact le_self_add),
    (h z).2.trans (by gcongr; exact le_self_add)⟩

private lemma invertBound {a x y : ℝ≥0∞} (ha : 0 < a) (hf : a ≠ ∞)
    (h : a * x ≤ y) : x ≤ a⁻¹ * y := by
  calc
    x = a⁻¹ * (a * x) := by rw [← mul_assoc, ENNReal.inv_mul_cancel ha.ne' hf, one_mul]
    _ ≤ _ := by gcongr

private lemma partition {b : ℝ} (hb : 0 < b) (hl : b < 1) :
    Ioc 0 1 = ⋃ n : ℕ, Ioc (b^(n+1)) (b^n) ∧
    Pairwise (Function.onFun Disjoint (fun n : ℕ => Ioc (b^(n+1)) (b^n))) := by
  have m : Antitone (fun n : ℕ => b^n) := pow_right_anti₀ hb.le hl.le
  constructor
  · ext t
    rw [mem_iUnion]
    constructor
    · intro ht
      have ex := exists_pow_lt_of_lt_one ht.1 hl
      have e := Nat.find_spec ex
      cases h : Nat.find ex with
      | zero => rw [h, pow_zero] at e; exact (not_lt.mpr ht.2 e).elim
      | succ n =>
        rw [h] at e
        exact ⟨n, e, le_of_not_gt (Nat.find_min ex (by omega : n < Nat.find ex))⟩
    · rintro ⟨n, h⟩
      exact ⟨lt_trans (by positivity) h.1, h.2.trans (pow_le_one₀ hb.le hl.le)⟩
  · intro n k h
    apply Set.disjoint_left.mpr
    intro t hn hk
    rcases lt_or_gt_of_ne h with l|l
    · exact (not_lt.mpr (hk.2.trans (m l))) hn.1
    · exact (not_lt.mpr (hn.2.trans (m l))) hk.1

private lemma samplePow (θ : InterpolationTheta) {b p : ℝ} (hb : 0 < b) (hl : b < 1)
    (hp : 0 < p) (c : ℝ≥0∞) (n : ℕ) :
    (∫⁻ t in Ioc (b^(n+1)) (b^n), (c * wt i f θ (b^n)) ^ p / ENNReal.ofReal t) =
      (c ^ p * ENNReal.ofReal (Real.log (1/b))) * wt i f θ (b^n) ^ p := by
  have e : b^n / b^(n+1) = 1/b := by rw [pow_succ]; field_simp
  rw [mass (by positivity) (show b^(n+1) ≤ b^n from pow_right_anti₀ hb.le hl.le (Nat.le_succ n)), e,
    ENNReal.mul_rpow_of_nonneg _ _ hp.le]
  ac_rfl

private lemma geomSampling (θ : InterpolationTheta) (q : ScaleExponent)
    {b : ℝ} (hb : 0 < b) (hl : b < 1) :
    scaleEquivalent (realMethodTerm i θ q)
      (fun x => ellQ q fun n : ℕ => wt i x θ (b^n)) := by
  let L := ENNReal.ofReal b
  let U := ENNReal.ofReal (b ^ (-θ.val))
  have l : 0 < L := ENNReal.ofReal_pos.mpr hb
  have lf : L ≠ ∞ := ENNReal.ofReal_ne_top
  have uf : U ≠ ∞ := ENNReal.ofReal_ne_top
  let S := fun n : ℕ => Ioc (b^(n+1)) (b^n)
  have cmp (x : X) (n : ℕ) (t : ℝ) (h : t ∈ S n) :
      L * wt i x θ (b^n) ≤ wt i x θ t ∧ wt i x θ t ≤ U * wt i x θ (b^n) :=
    compareWt i x θ (lt_trans (by positivity) h.1) h.2 hb
      (by rw [mul_comm, ← pow_succ]; exact h.1.le)
  have sub : Ioc (0:ℝ) 1 ∩ Ioi 0 = Ioc 0 1 := inter_eq_left.mpr fun _ h => h.1
  obtain ⟨cover,dis⟩ := partition hb hl
  change scaleEquivalent (fun x => ScaleDataSpec.scaleIntegral q (Ioc 0 1) (wt i x θ))
    (fun x => ScaleDataSpec.ellQ q fun n : ℕ => wt i x θ (b^n))
  by_cases hq : q.val = ∞
  · refine equivBounds U L⁻¹ uf (ENNReal.inv_ne_top.mpr l.ne') fun x => ?_
    simp only [ScaleDataSpec.scaleIntegral, ScaleDataSpec.ellQ, hq, ite_true, sub]
    constructor
    · refine iSup₂_le fun t ht => ?_
      rw [cover, mem_iUnion] at ht
      obtain ⟨n,hn⟩ := ht
      exact (cmp x n t hn).2.trans (by gcongr; exact le_iSup (fun k : ℕ => wt i x θ (b^k)) n)
    · apply invertBound l lf
      rw [ENNReal.mul_iSup]
      refine iSup_le fun n => ?_
      have hn : b^n ∈ S n := ⟨by rw [pow_succ]; exact mul_lt_of_lt_one_right (by positivity) hl, le_rfl⟩
      exact (cmp x n _ hn).1.trans (le_iSup₂_of_le (b^n)
        ⟨by positivity, pow_le_one₀ hb.le hl.le⟩ le_rfl)
  let p := q.val.toReal
  have hp : 0 < p := ENNReal.toReal_pos q.property.ne' hq
  let A := ENNReal.ofReal (Real.log (1/b))
  have ha : 0 < A := ENNReal.ofReal_pos.mpr (Real.log_pos ((lt_div_iff₀ hb).mpr (by simpa)))
  have af : A ≠ ∞ := ENNReal.ofReal_ne_top
  have hi := (inv_pos.mpr hp).le
  let C := fun c : ℝ≥0∞ => (c ^ p * A) ^ p⁻¹
  have fin (c : ℝ≥0∞) (hc : c ≠ ∞) : C c ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg hi
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hp.le hc).ne af)).ne
  have pos : 0 < C L := ENNReal.rpow_pos_of_nonneg
    (ENNReal.mul_pos (ENNReal.rpow_pos_of_nonneg l hp.le).ne' ha.ne') hi
  refine equivBounds (C U) (C L)⁻¹ (fin U uf) (ENNReal.inv_ne_top.mpr pos.ne') fun x => ?_
  let B := fun n : ℕ => wt i x θ (b^n)
  have eq (c : ℝ≥0∞) :
      C c * (∑' n, B n ^ p) ^ p⁻¹ =
      (∑' n, ∫⁻ t in S n, (c * B n) ^ p / ENNReal.ofReal t) ^ p⁻¹ := by
    simp only [S, B, samplePow i x θ hb hl hp, ENNReal.tsum_mul_left]
    exact (ENNReal.mul_rpow_of_nonneg _ _ hi).symm
  simp only [ScaleDataSpec.scaleIntegral, ScaleDataSpec.ellQ, hq, ite_false, sub]
  rw [cover, lintegral_iUnion (fun _ => measurableSet_Ioc) dis]
  constructor
  · rw [eq]
    apply ENNReal.rpow_le_rpow _ hi
    exact ENNReal.tsum_le_tsum fun n => setLIntegral_mono' measurableSet_Ioc fun t ht =>
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (cmp x n t ht).2 hp.le) _
  · apply invertBound pos (fin L lf)
    rw [eq]
    apply ENNReal.rpow_le_rpow _ hi
    exact ENNReal.tsum_le_tsum fun n => setLIntegral_mono' measurableSet_Ioc fun t ht =>
      ENNReal.div_le_div_right (ENNReal.rpow_le_rpow (cmp x n t ht).1 hp.le) _

theorem realMethod_sampling : KSamplingSpec.sampling := by
  intro 𝕜 _ Y _ _ X _ _ i θ q r hr
  have h := geomSampling i θ q (b := (2:ℝ)^(-r)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hr))
  have e (j : ℕ) : ((2:ℝ)^(-r))^j = (2:ℝ)^(-(j:ℝ)*r) := by
    rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  have d (j : ℕ) : ((2:ℝ)^(-(j:ℝ)*r))^(-θ.val) = (2:ℝ)^((j:ℝ)*θ.val*r) := by
    rw [← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    ring
  simp only [wt, e, d] at h
  exact h

private def tailCoeff (θ : InterpolationTheta) (p a : ℝ) :=
  ENNReal.ofReal (-(a ^ (-θ.val * p - 1 + 1)) / (-θ.val * p - 1 + 1))

private lemma tailPos (θ : InterpolationTheta) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    0 < tailCoeff θ p a := by
  apply ENNReal.ofReal_pos.mpr
  exact div_pos_of_neg_of_neg (neg_neg_of_pos (by positivity))
    (by nlinarith [mul_pos θ.property.1 hp])

private lemma tailMass (θ : InterpolationTheta) {p a : ℝ} (hp : 0 < p) (ha : 0 < a) :
    (∫⁻ t in Ioi a, (ENNReal.ofReal (t ^ (-θ.val) * ‖f‖)) ^ p / ENNReal.ofReal t) =
      tailCoeff θ p a * ENNReal.ofReal ‖f‖ ^ p := by
  have h : -θ.val * p - 1 < -1 := by nlinarith [mul_pos θ.property.1 hp]
  unfold tailCoeff
  rw [← integral_Ioi_rpow_of_lt h ha,
    ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt h ha)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
        Real.rpow_nonneg (ha.trans ht).le _), mul_comm,
    ← lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top).ne]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have ht' := ha.trans ht
  dsimp
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht'.le _), ENNReal.mul_rpow_of_nonneg _ _ hp.le,
    ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht'.le _) hp.le,
    ← Real.rpow_mul ht'.le, Real.rpow_sub ht', Real.rpow_one,
    ENNReal.ofReal_div_of_pos ht', mul_comm (ENNReal.ofReal ‖f‖ ^ p), div_eq_mul_inv, div_eq_mul_inv]
  ac_rfl

private lemma combine {p : ℝ} (hp : 0 < p) {N T H c d : ℝ≥0∞}
    (hc : 0 < c) (cf : c ≠ ∞) (hT : T ≤ H) (hN : c * N ^ p ≤ H)
    (hH : H ≤ T + d * N ^ p) :
    N + T ^ p⁻¹ ≤ ((c ^ p⁻¹)⁻¹ + 1) * H ^ p⁻¹ ∧
    H ^ p⁻¹ ≤ (1 + d) ^ p⁻¹ * (N + T ^ p⁻¹) := by
  have hi := (inv_pos.mpr hp).le
  constructor
  · rw [add_mul, one_mul]
    refine add_le_add (invertBound (ENNReal.rpow_pos_of_nonneg hc hi)
      (ENNReal.rpow_lt_top_of_nonneg hi cf).ne ?_) (ENNReal.rpow_le_rpow hT hi)
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hi, ENNReal.rpow_rpow_inv hp.ne'] using
      ENNReal.rpow_le_rpow hN hi
  · have e : H ≤ (1 + d) * (N + T ^ p⁻¹) ^ p := by
      rw [add_mul, one_mul]
      refine hH.trans (add_le_add ?_ ?_)
      · exact (ENNReal.rpow_inv_rpow hp.ne' T).symm.le.trans
          (ENNReal.rpow_le_rpow le_add_self hp.le)
      · gcongr
        exact le_self_add
    simpa only [ENNReal.mul_rpow_of_nonneg _ _ hi, ENNReal.rpow_rpow_inv hp.ne'] using
      ENNReal.rpow_le_rpow e hi

theorem realMethod_allScales : KSamplingSpec.allScales := by
  intro 𝕜 _ Y _ _ X _ _ i θ q
  let a := max 1 ‖i.val‖
  have ha : 0 < a := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have eq (x : X) (t : ℝ) (ht : a ≤ t) : kFunctional i x t = ‖x‖ :=
    (kFunctional_properties i x).2.2.2 t ht
  have sub : Ioc (0:ℝ) 1 ⊆ Ioi 0 := fun _ h => h.1
  change scaleEquivalent (fun x => ENNReal.ofReal ‖x‖ +
    ScaleDataSpec.scaleIntegral q (Ioc 0 1) (wt i x θ))
    (fun x => ScaleDataSpec.scaleIntegral q (Ioi 0) (wt i x θ))
  by_cases hq : q.val = ∞
  · let c := ENNReal.ofReal (a ^ (-θ.val))
    have hc : 0 < c := ENNReal.ofReal_pos.mpr (by positivity)
    refine equivBounds (c⁻¹ + 1) 1 (ENNReal.add_ne_top.mpr
      ⟨ENNReal.inv_ne_top.mpr hc.ne', ENNReal.one_ne_top⟩) ENNReal.one_ne_top fun x => ?_
    simp only [ScaleDataSpec.scaleIntegral, hq, ite_true, inter_eq_left.mpr sub,
      inter_self, add_mul, one_mul]
    constructor
    · refine add_le_add (invertBound hc ENNReal.ofReal_ne_top ?_) ?_
      · refine le_iSup₂_of_le a ha ?_
        unfold wt
        rw [eq x a le_rfl, ENNReal.ofReal_mul (by positivity)]
      · exact iSup₂_le fun t ht => le_iSup₂_of_le t ht.1 le_rfl
    · refine iSup₂_le fun t ht => ?_
      rcases le_total t 1 with h|h
      · exact (le_iSup₂_of_le t (show t ∈ Ioc (0:ℝ) 1 from ⟨ht,h⟩)
          (le_refl (wt i x θ t))).trans le_add_self
      · apply le_trans _ le_self_add
        apply ENNReal.ofReal_le_ofReal
        exact (mul_le_of_le_one_left (kFunctional_nonneg i x (le_of_lt ht))
          (Real.rpow_le_one_of_one_le_of_nonpos h (neg_nonpos.mpr θ.property.1.le))).trans
          (kFunctional_le_norm i x (le_of_lt ht))
  let p := q.val.toReal
  have hp : 0 < p := ENNReal.toReal_pos q.property.ne' hq
  have hi := (inv_pos.mpr hp).le
  let c := tailCoeff θ p a
  let d := tailCoeff θ p 1
  have hc : 0 < c := tailPos θ hp ha
  refine equivBounds ((c ^ p⁻¹)⁻¹ + 1) ((1 + d) ^ p⁻¹)
    (ENNReal.add_ne_top.mpr ⟨ENNReal.inv_ne_top.mpr
      (ENNReal.rpow_pos_of_nonneg hc hi).ne', ENNReal.one_ne_top⟩)
    (ENNReal.rpow_lt_top_of_nonneg hi (ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩)).ne fun x => ?_
  simp only [ScaleDataSpec.scaleIntegral, hq, ite_false, inter_eq_left.mpr sub, inter_self]
  apply combine hp hc ENNReal.ofReal_ne_top (lintegral_mono_set sub)
  · change tailCoeff θ p a * ENNReal.ofReal ‖x‖ ^ p ≤ _
    rw [← tailMass x θ hp ha]
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi ha.le))
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    dsimp [wt]
    rw [eq x t (le_of_lt ht)]
  · let g := fun t : ℝ => wt i x θ t ^ p / ENNReal.ofReal t
    have u : Ioi (0:ℝ) = Ioc 0 1 ∪ Ioi 1 := by
      ext t
      simp only [mem_union, mem_Ioi, mem_Ioc]
      grind
    change (∫⁻ t in Ioi 0, g t) ≤ (∫⁻ t in Ioc 0 1, g t) +
      tailCoeff θ p 1 * ENNReal.ofReal ‖x‖ ^ p
    rw [u, ← tailMass x θ hp zero_lt_one]
    refine (lintegral_union_le g _ _).trans (add_le_add le_rfl ?_)
    apply setLIntegral_mono' measurableSet_Ioi
    intro t ht
    dsimp [g, wt]
    have ht' : 0 < t := zero_lt_one.trans ht
    exact ENNReal.div_le_div_right (ENNReal.rpow_le_rpow
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (kFunctional_le_norm i x ht'.le)
        (Real.rpow_nonneg ht'.le _))) hp.le) _

end JointExpansions.AN13
