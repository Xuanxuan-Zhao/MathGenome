import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN17.D03_03
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.AnnularPartition
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.MassEnergy
import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.FourVolumeAnalysis.AN17.WholeSobolev

noncomputable section
open MeasureTheory TopologicalSpace VariationalNotes.Sobolev Filter Metric
open scoped Topology ENNReal NNReal
namespace FourVolumeAnalysis.AN17.D03_03
open AnnularPartition WholeSobolev MassEnergy.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {d : ℕ}

private lemma moment {E : Type} [NormedAddCommGroup E] {f : Domain d → E}
    {q : ℝ≥0∞} (hf : MemLp f q volume) (h : q ≠ 0) (ht : q ≠ ⊤) :
    (∫ x, ‖f x‖ ^ q.toReal) = (eLpNorm f q volume).toReal ^ q.toReal := by
  have hi : 0 ≤ ∫ x, ‖f x‖ ^ q.toReal := integral_nonneg fun _ => by positivity
  rw [hf.eLpNorm_eq_integral_rpow_norm h ht, ENNReal.toReal_ofReal (by positivity),
    ← Real.rpow_mul hi, inv_mul_cancel₀ (ENNReal.toReal_pos h ht).ne', Real.rpow_one]

private lemma square {E : Type} [NormedAddCommGroup E]
    (f : Lp E Exponent.two.ennreal (domainMeasure (⊤ : Opens (Domain d)))) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have hf := Lp.memLp f
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hf
  have ht : Exponent.two.ennreal = 2 := by norm_num [Exponent.two, Exponent.ennreal]
  have he := moment hf (by rw [ht]; norm_num) (by rw [ht]; norm_num)
  have hr : Exponent.two.ennreal.toReal = 2 := by rw [ht]; norm_num
  rw [Lp.norm_def]
  simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ]
  simpa only [hr, Real.rpow_two] using he.symm

variable [NeZero d]

omit [NeZero d] in
private lemma allowed {q : ℝ} (hq : 2 ≤ q) (hu : q ≤ 2 + 4 / (d : ℝ)) :
    admissible d (ENNReal.ofReal q) := by
  refine ⟨by simpa using ENNReal.ofReal_le_ofReal hq, fun _ => ENNReal.ofReal_ne_top, ?_⟩
  intro hd
  have hd' : (2 : ℝ≥0) < d := by exact_mod_cast (show 2 < d by omega)
  have hr : (2 : ℝ) < d := by exact_mod_cast (show 2 < d by omega)
  apply (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (by simp [critical])).mp
  rw [ENNReal.toReal_ofReal (by linarith)]
  simp only [critical, ENNReal.coe_toReal, P102.Sobolev.criticalExponent,
    NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hd'.le, NNReal.coe_natCast, NNReal.coe_ofNat]
  apply hu.trans
  field_simp
  linarith

private def power (q : ℝ) (u : Whole d) (x : Domain d) := ‖valFn u x‖ ^ q

private lemma bound {q : ℝ} (hq : 2 ≤ q) (hu : q ≤ 2 + 4 / (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Whole d, Integrable (power q u) ∧
      (∫ x, power q u x) ≤ (C * ‖u‖) ^ q := by
  obtain ⟨C,hC,h⟩ := embedding d (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) _ (allowed hq hu)
  refine ⟨C,hC,fun u => ?_⟩
  obtain ⟨hf,hb⟩ := h u
  have hp : 0 < q := by linarith
  have hn := (ENNReal.ofReal_pos.mpr hp).ne'
  have he : (fun x => ‖scalar d u x‖ ^ q) =ᵐ[volume] power q u := by
    have hc := coordinateLp_ae ⊤ Exponent.two (0 : Fin 1) (valFn u)
    simp only [domainMeasure, Opens.coe_top, Measure.restrict_univ] at hc
    filter_upwards [hc] with x hx
    change scalar d u x = valFn u x 0 at hx
    change ‖scalar d u x‖ ^ q = ‖valFn u x‖ ^ q
    rw [hx]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hi := hf.integrable_norm_rpow hn ENNReal.ofReal_ne_top
  have hm := moment hf hn ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp.le] at hi hm
  refine ⟨hi.congr he, ?_⟩
  rw [← integral_congr_ae he, hm]
  exact Real.rpow_le_rpow ENNReal.toReal_nonneg hb hp.le

/-- Split the p-th power at amplitude T so the high-amplitude coefficient tends to zero. -/
private lemma threshold {x T p b : ℝ} (hx : 0 ≤ x) (hT : 0 < T)
    (hp : 2 < p) (hb : p < b) :
    x ^ p ≤ T ^ (p - 2) * x ^ 2 + T ^ (-(b-p)) * x ^ b := by
  rcases le_total x T with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ = x ^ (p-2) * x ^ (2 : ℝ) := by
        rw [← Real.rpow_add_of_nonneg hx (by linarith) (by norm_num), sub_add_cancel]
      _ ≤ _ := by
        rw [Real.rpow_two]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx h (by linarith)) (sq_nonneg _)
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ = x ^ (-(b-p)) * x ^ b := by
        rw [← Real.rpow_add (hT.trans_le h), show -(b-p)+b = p by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hT h (by linarith))
        (by positivity)

private lemma vanish (u : ℕ → Whole d) {M : ℝ} (hu : ∀ j, ‖u j‖ ≤ M)
    (s : ℕ → Set (Domain d))
    (hs : Tendsto (fun j => ∫ x in s j, density (u j) x) atTop (𝓝 0))
    {p : ℝ} (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) :
    Tendsto (fun j => ∫ x in s j, power p (u j) x) atTop (𝓝 0) := by
  let b := 2 + 4 / (d : ℝ)
  have hb : p < b := hp.2
  have h2 := hp.1
  obtain ⟨C,hC,h⟩ := bound (d := d) (show 2 ≤ b by linarith) le_rfl
  obtain ⟨_,_,hh⟩ := bound (d := d) h2.le hb.le
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun j => ha.trans_le
    (integral_nonneg fun _ => by unfold power; positivity), ?_⟩
  intro ε hε
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).mul_const ((C*M)^b)
  rw [zero_mul] at ht
  obtain ⟨T,hT,he⟩ := ((eventually_gt_atTop (0 : ℝ)).and (ht.eventually (gt_mem_nhds hε))).exists
  have hl := (hs.const_mul (T^(p-2))).add_const (T^(-(b-p)) * (C*M)^b)
  rw [mul_zero, zero_add] at hl
  filter_upwards [hl.eventually (gt_mem_nhds he)] with j hj
  apply lt_of_le_of_lt _ hj
  have hi := (density_integrable (u j)).integrableOn (s := s j)
  have hk := (h (u j)).1.integrableOn (s := s j)
  calc
    _ ≤ ∫ x in s j, T^(p-2) * density (u j) x + T^(-(b-p)) * power b (u j) x :=
      integral_mono (hh (u j)).1.integrableOn
        ((hi.const_mul _).add (hk.const_mul _)) fun x => threshold (norm_nonneg _) hT h2 hb
    _ ≤ _ := by
      rw [integral_add (hi.const_mul _) (hk.const_mul _), integral_const_mul, integral_const_mul]
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (setIntegral_le_integral (h (u j)).1
        (ae_of_all _ fun _ => by unfold power; positivity)).trans
        ((h (u j)).2.trans (Real.rpow_le_rpow (by positivity)
          (mul_le_mul_of_nonneg_left (hu j) hC.le) (by linarith)))

private lemma defect {u v w : Whole d} {y : Domain d} {r R p : ℝ}
    {θ χ η : Domain d → ℝ} {L : ℝ≥0} (hc : Cut y r R u v w θ χ η L)
    (hp : p ∈ Set.Ioo 2 (2 + 4 / (d : ℝ))) :
    (∫ x, power p u x) - ((∫ x, power p v x) + (∫ x, power p w x)) ∈
      Set.Icc 0 (∫ x in ball y R \ ball y r, power p u x) := by
  obtain ⟨_,_,h⟩ := bound (d := d) hp.1.le hp.2.le
  let s := ball y R \ ball y r
  have hs : MeasurableSet s := measurableSet_ball.diff measurableSet_ball
  rw [← integral_add (h v).1 (h w).1,
    ← integral_sub (g := fun x => power p v x + power p w x) (h u).1 ((h v).1.add (h w).1),
    ← integral_indicator hs]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hc.products] with x hx
    obtain ⟨ha,hb,he⟩ := hc.partition x
    have ht := hp.1
    have aux (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1) : a ^ p ≤ a ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_ge_of_imp ha ha' ht.le (by intros; linarith)
    have hh : χ x ^ p + η x ^ p ≤ 1 :=
      (add_le_add (aux _ ha (by nlinarith [sq_nonneg (η x)]))
        (aux _ hb (by nlinarith [sq_nonneg (χ x)]))).trans_eq he
    simp only [power, hx.1, hx.2, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb,
      Real.mul_rpow ha (norm_nonneg _), Real.mul_rpow hb (norm_nonneg _)]
    rw [← add_mul]
    exact sub_nonneg.mpr (mul_le_of_le_one_left (by positivity) hh)
  · apply integral_mono_ae ((h u).1.sub ((h v).1.add (h w).1)) ((h u).1.indicator hs)
    filter_upwards [hc.products] with x hx
    by_cases hxs : x ∈ s
    · rw [Set.indicator_of_mem hxs]
      exact sub_le_self _ (add_nonneg (by unfold power; positivity) (by unfold power; positivity))
    rw [Set.indicator_of_notMem hxs]
    have hn : p ≠ 0 := by linarith [hp.1]
    by_cases hr : dist x y < r
    · obtain ⟨_,h1,h2⟩ := hc.inner x hr.le
      simp [power,hx.1,hx.2,h1,h2,Real.zero_rpow hn]
    · have hR : R ≤ dist x y := le_of_not_gt fun hR => hxs ⟨mem_ball.mpr hR,hr⟩
      obtain ⟨_,h1,h2⟩ := hc.outer x hR
      simp [power,hx.1,hx.2,h1,h2,Real.zero_rpow hn]

theorem cutting : Cutting := by
  intro d inst u m a hM _ _ y r R hr _ hgap hi hs ho p hp
  obtain ⟨M,hM⟩ := hM
  obtain ⟨v,w,θ,χ,η,L,hc,hv,hw,hg⟩ :=
    AnnularPartition.partition u y r R m a (fun j => (hr j).2) hgap hi hs ho
  refine ⟨v,w,?_,?_,?_⟩
  · simp only [MassValue, square]
    exact hv
  · simp only [MassValue, square]
    exact hw
  have hz := vanish u hM (fun j => ball (y j) (R j) \ ball (y j) (r j)) hs hp
  have hd : Tendsto (fun j => (∫ x, power p (u j) x) -
      ((∫ x, power p (v j) x) + (∫ x, power p (w j) x))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
      (fun j => (defect (hc j) hp).1) (fun j => (defect (hc j) hp).2)
  have he := (hg.neg.div_const 2).sub (hd.div_const p)
  rw [neg_zero, zero_div, zero_div, sub_zero] at he
  apply he.congr'
  filter_upwards with j
  simp only [EnergyValue, square, kinetic, gradFn, power, valFn]
  ring

end FourVolumeAnalysis.AN17.D03_03
