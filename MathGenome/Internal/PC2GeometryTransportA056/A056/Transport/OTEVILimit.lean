import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCompactEVI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUCouplings
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_C06_04
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEVILimit
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.Semicontinuity.Basic

noncomputable section
open MeasureTheory Set Filter A056.Transport
open scoped NNReal Topology
namespace A056.OT.Mixture
set_option maxHeartbeats 800000
open private aeDiff from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTCompactEVI

section Stability
variable {Z : Type} [MetricSpace Z] {F : Z → EReal} {m : ℝ → Z} {κ : ℝ}

private lemma plusReal {g : Z → ℝ} (hf : LowerSemicontinuous F) (hg : Continuous g) :
    LowerSemicontinuous (fun x => F x + (g x : EReal)) :=
  hf.add' (continuous_coe_real_ereal.comp hg).lowerSemicontinuous
    fun _ => EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private def Reg (m : ℝ → Z) : Prop :=
  ∀ a b : ℝ, 0 < a → a ≤ b → ∃ K, LipschitzOnWith K m (Icc a b)

private lemma sqLip (hm : Reg m) (y : Z) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ K, LipschitzOnWith K (fun r => dist (m r) y ^ 2) (Icc a b) := by
  obtain ⟨L,hL⟩ := hm a b ha hab
  have J : LipschitzOnWith L (fun r => dist (m r) y) (Icc a b) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
      (dist_dist_dist_le_left (m s) (m t) y).trans (hL.dist_le_mul s hs t ht)
  obtain ⟨B,hB⟩ := (isCompact_Icc.image_of_continuousOn J.continuousOn).bddAbove
  obtain ⟨K,hK⟩ := (show ContDiffOn ℝ 1 (fun x : ℝ => x^2) (Icc 0 B) by fun_prop
    ).exists_lipschitzOnWith one_ne_zero (convex_Icc ..) isCompact_Icc
  exact ⟨_,hK.comp J fun r hr => ⟨dist_nonneg,hB (mem_image_of_mem _ hr)⟩⟩

/-- Localize the integrated comparison by a constant minorant of the integrand. -/
private def Minor (F : Z → EReal) (κ : ℝ) (m : ℝ → Z) : Prop :=
  ∀ y, F y ≠ ⊤ → ∀ t : ℝ, 0 < t → ∀ c : ℝ,
    (c : EReal) < F (m t) + ((κ / 2 * dist (m t) y ^ 2 : ℝ) : EReal) →
    ∀ᶠ b in 𝓝[>] t, slope (fun r => dist (m r) y ^ 2) t b / 2 + c ≤ (F y).toReal

private lemma passMinor (hF : IsEnergy F) (hm : Reg m)
    (u : ℕ → ℝ → Z) (err : ℕ → ℝ) (he : Tendsto err atTop (𝓝 0))
    (hu : ∀ i t, 0 < t → dist (u i t) (m t) ≤ err i)
    (hf : ∀ i t, 0 < t → F (u i t) ≠ ⊤)
    (hi : ∀ i y, F y ≠ ⊤ → ∀ a b : ℝ, 0 < a → a ≤ b →
      let g := fun r => κ / 2 * dist (u i r) y ^ 2 + (F (u i r)).toReal
      IntervalIntegrable g volume a b ∧
      (dist (u i b) y ^ 2 - dist (u i a) y ^ 2) / 2 +
        (∫ r in a..b, g r) ≤ (b-a) * (F y).toReal) :
    Minor F κ m := by
  intro y hy t ht c hc
  obtain ⟨ε,hε,H⟩ := Metric.eventually_nhds_iff.mp
    (plusReal (g := fun x => κ / 2 * dist x y ^ 2) hF.1 (by fun_prop) (m t) c hc)
  obtain ⟨L,hL⟩ := hm t (t+1) ht (by linarith)
  have near : ∀ᶠ b in 𝓝[>] t, b < t+1 ∧ (L : ℝ) * (b-t) < ε/2 := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact (gt_mem_nhds (by linarith : t < t+1) : ∀ᶠ b in 𝓝 t, b < t+1).and
      ((show Continuous (fun b : ℝ => (L : ℝ) * (b-t)) by fun_prop).continuousAt.eventually
        (gt_mem_nhds (by simpa using half_pos hε)))
  filter_upwards [near,self_mem_nhdsWithin] with b hb tb
  change t < b at tb
  rw [slope_def_field,div_right_comm,div_add' _ _ _ (sub_pos.mpr tb).ne',div_le_iff₀ (sub_pos.mpr tb)]
  have lim (r : ℝ) (hr : 0 < r) : Tendsto (fun i => u i r) atTop (𝓝 (m r)) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun i => hu i r hr) he)
  apply le_of_tendsto ((((lim b (ht.trans tb)).dist tendsto_const_nhds |>.pow 2).sub
    ((lim t ht).dist tendsto_const_nhds |>.pow 2)).div_const 2 |>.add tendsto_const_nhds)
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε))] with i ei
  obtain ⟨ig,ineq⟩ := hi i y hy t b ht tb.le
  have cmp := intervalIntegral.integral_mono_on tb.le
    (intervalIntegrable_const (c := c)) ig (by
      intro r hr
      have rt := ht.trans_le hr.1
      have d := hL.dist_le_mul r ⟨hr.1,hr.2.trans hb.1.le⟩ t ⟨le_rfl,by linarith⟩
      rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)] at d
      have D := (dist_triangle (u i r) (m r) (m t)).trans
        (add_le_add (hu i r rt) (d.trans (mul_le_mul_of_nonneg_left
          (show r - t ≤ b - t by linarith [hr.2]) L.coe_nonneg)))
      have q := H (y := u i r) (D.trans_lt (by linarith [hb.2]))
      dsimp only at q
      rw [← EReal.coe_toReal (hf i r rt) (hF.2 _), ← EReal.coe_add] at q
      simpa only [add_comm] using (EReal.coe_lt_coe_iff.mp q).le)
  rw [intervalIntegral.integral_const,smul_eq_mul] at cmp
  linarith

/-- A comparison with one finite-energy law bounds the energy from above via the
Lipschitz constant of the squared distance. Lower semicontinuity gives the lower bound. -/
private lemma localEnergy (hF : IsEnergy F) (hk : 0 ≤ κ) (hm : Reg m)
    (hmn : Minor F κ m) (y : Z) (hy : F y ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∀ t ∈ Icc a b, F (m t) ≠ ⊤) ∧
    (∃ C : ℝ, ∀ t ∈ Icc a b, |(F (m t)).toReal| ≤ C) ∧
    IntegrableOn (fun t => (F (m t)).toReal) (Icc a b) volume := by
  obtain ⟨K,hK⟩ := sqLip hm y ha (show a ≤ b + 1 by linarith)
  let B := (F y).toReal + K / 2 + 1
  have upper (t) (ht : t ∈ Icc a b) : F (m t) ≤ (B : EReal) := by
    by_contra! hh
    have h : (B : EReal) < F (m t) + ((κ / 2 * dist (m t) y ^ 2 : ℝ) : EReal) :=
      hh.trans_le (le_add_of_nonneg_right (EReal.coe_nonneg.mpr (by positivity)))
    obtain ⟨r,hr,tr,rb⟩ := ((hmn y hy t (ha.trans_le ht.1) B h).and
      ((show ∀ᶠ r in 𝓝[>] t, t < r from self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (by linarith [ht.2] : t < b+1))))).exists
    change t < r at tr
    change r < b+1 at rb
    have d := hK.dist_le_mul t ⟨ht.1,by linarith [ht.2]⟩ r ⟨ht.1.trans tr.le,rb.le⟩
    rw [Real.dist_eq,Real.dist_eq t,abs_sub_comm t,abs_of_nonneg (sub_pos.mpr tr).le] at d
    rw [slope_def_field] at hr
    have low : -(K : ℝ) ≤ (dist (m r) y ^ 2 - dist (m t) y ^ 2) / (r-t) := by
      rw [le_div_iff₀ (sub_pos.mpr tr)]
      linarith [(abs_le.mp d).2]
    unfold B at hr
    linarith
  have fin (t) (ht : t ∈ Icc a b) := (upper t ht).trans_lt (EReal.coe_lt_top B) |>.ne
  obtain ⟨_,hl⟩ := hm a b ha hab
  have ls : LowerSemicontinuousOn (F ∘ m) (Icc a b) :=
    (hF.1.lowerSemicontinuousOn univ).comp hl.continuousOn (mapsTo_univ _ _)
  obtain ⟨s,hs,hs'⟩ := ls.exists_isMinOn (nonempty_Icc.mpr hab) isCompact_Icc
  let C := max (-(F (m s)).toReal) B
  have bd (t) (ht : t ∈ Icc a b) : |(F (m t)).toReal| ≤ C := by
    have lo := EReal.toReal_le_toReal (hs' ht) (hF.2 _) (fin t ht)
    have up := EReal.toReal_le_toReal (upper t ht) (hF.2 _) (EReal.coe_ne_top _)
    rw [EReal.toReal_coe] at up
    exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg lo).trans (le_max_left _ _)),up.trans (le_max_right _ _)⟩
  refine ⟨fin,⟨C,bd⟩,IntegrableOn.of_bound measure_Icc_lt_top ?_ C ?_⟩
  · let := borel Z
    let : BorelSpace Z := ⟨rfl⟩
    exact (hF.1.measurable.ereal_toReal.comp_aemeasurable
      (hl.continuousOn.aemeasurable measurableSet_Icc)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact Real.norm_eq_abs _ ▸ bd t ht

private lemma comparisonLimit (hF : IsEnergy F) (hm : Reg m) (hn : Minor F κ m)
    (fin : ∀ t, 0 < t → F (m t) ≠ ⊤)
    (integ : ∀ a b, 0 < a → a ≤ b →
      IntegrableOn (fun t => (F (m t)).toReal) (Icc a b) volume)
    (y : Z) (hy : F y ≠ ⊤) :
    (∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ∃ v : ℝ,
      HasDerivAt (fun r => dist (m r) y ^ 2) v t ∧
      v / 2 + κ / 2 * dist (m t) y ^ 2 ≤ (F y).toReal - (F (m t)).toReal) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b →
      (dist (m b) y ^ 2 - dist (m a) y ^ 2) / 2 +
        (∫ r in a..b, κ / 2 * dist (m r) y ^ 2 + (F (m r)).toReal) ≤
          (b-a) * (F y).toReal := by
  let f := fun r => dist (m r) y ^ 2
  have ac (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval f a b := by
    obtain ⟨L,hL⟩ := sqLip hm y ha hab
    rw [← uIcc_of_le hab] at hL
    exact hL.absolutelyContinuousOnInterval
  let g := fun r => κ / 2 * f r + (F (m r)).toReal
  have ev : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      HasDerivAt f (deriv f t) t ∧ deriv f t / 2 + g t ≤ (F y).toReal := by
    filter_upwards [aeDiff ac,ae_restrict_mem measurableSet_Ioi] with t dt ht
    refine ⟨dt.hasDerivAt,?_⟩
    by_contra! bad
    obtain ⟨c,hc,hc'⟩ := exists_between (show (F y).toReal - deriv f t / 2 < g t by linarith)
    have hc'' : (c : EReal) < F (m t) + ((κ / 2 * dist (m t) y ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (fin t ht) (hF.2 _), ← EReal.coe_add, EReal.coe_lt_coe_iff,add_comm]
      exact hc'
    have lim : Tendsto (slope f t) (𝓝[>] t) (𝓝 (deriv f t)) :=
      dt.hasDerivAt.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ h => ne_of_gt h))
    have q : deriv f t / 2 + c ≤ (F y).toReal :=
      le_of_tendsto ((lim.div_const 2).add_const c) (hn y hy t ht c hc'')
    linarith
  constructor
  · filter_upwards [ev] with t ht
    refine ⟨_,ht.1,?_⟩
    change deriv f t / 2 + κ / 2 * f t ≤ _
    unfold g at ht
    linarith [ht.2]
  intro a b ha hab
  have A := ac a b ha hab
  have ig : IntervalIntegrable g volume a b :=
    ((continuousOn_const.mul A.continuousOn).intervalIntegrable).add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (integ a b ha hab))
  have idf := A.intervalIntegrable_deriv.div_const 2
  have le : (fun t => deriv f t / 2 + g t) ≤ᵐ[volume.restrict (Icc a b)]
      (fun _ => (F y).toReal) := by
    have sub : Icc a b ⊆ Ioi (0:ℝ) := fun _ hr => ha.trans_le hr.1
    exact (ev.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))).mono fun _ h => h.2
  have J := intervalIntegral.integral_mono_ae_restrict hab (idf.add ig) intervalIntegrable_const le
  rw [intervalIntegral.integral_add idf ig,intervalIntegral.integral_div,
    A.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at J
  exact J

end Stability

open private bound from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUCouplings
variable {n : ℕ}
local notation "P" => Pp (E n) 2 one_le_two
local notation "M" => Measure (E n)

private lemma squareInt (μ : P) : Integrable (fun x => ‖x‖ ^ 2) (μ.law : M) := by
  simpa only [Real.rpow_two] using (euclideanMomentIff (p := 2) one_le_two μ.law).mp μ.2

private lemma truncateLaw (μ : P) :
    ∃ p : ℕ → P, (∀ i, BoundedLaw (p i).law) ∧
      Tendsto (fun i => Wp (p i) μ) atTop (𝓝 0) := by
  let T (i : ℕ) (x : E n) := if ‖x‖ ≤ (i:ℝ) then x else 0
  have mt (i) : Measurable (T i) :=
    measurable_id.ite (measurableSet_le measurable_norm measurable_const) measurable_const
  have bt (i) (x : E n) : ‖T i x‖ ≤ (i:ℝ) := by
    unfold T
    split
    · assumption
    · simp
  have e (i) : (μ.law.map (T i)).toMeasure = (μ.law : M).map (T i) :=
    ProbabilityMeasure.toMeasure_map μ.law (f := T i)
  have b (i : ℕ) : ∀ᵐ x ∂(μ.law.map (T i)).toMeasure, ‖x‖ ≤ (i:ℝ) := by
    rw [e]
    exact ae_map_iff (mt i).aemeasurable (measurableSet_le measurable_norm measurable_const)
      |>.mpr (Eventually.of_forall (bt i))
  have h (i) : HasFiniteMoment 2 (μ.law.map (T i)) := by
    apply (euclideanMomentIff one_le_two _).mpr
    simp only [Real.rpow_two]
    refine (integrable_const ((i:ℝ)^2)).mono' (by fun_prop) ?_
    filter_upwards [b i] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    gcongr
  let p : ℕ → P := fun i => ⟨_,h i⟩
  refine ⟨p,fun i => ⟨i,by positivity,b i⟩,?_⟩
  have lim : Tendsto (fun i => ∫ x, ‖T i x - x‖ ^ 2 ∂(μ.law : M)) atTop (𝓝 0) := by
    rw [← MeasureTheory.integral_zero (μ := (μ.law : M)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖x‖ ^ 2)
      (fun i => (((mt i).sub measurable_id).norm.pow_const 2).aestronglyMeasurable)
      (squareInt μ) (fun i => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      unfold T
      split <;> simp
    · apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with i hi
      simp [T,hi]
  have rt := lim.rpow_const (p := (1/2:ℝ)) (by right; norm_num)
  rw [Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)] at rt
  refine squeeze_zero (fun i => wp_nonneg _ _) (fun i => ?_) rt
  refine (bound (μ := p i) (ν := μ) (μ.law : M) (T i) id (mt i) measurable_id
    (e i).symm Measure.map_id).trans ?_
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    ((mt i).sub measurable_id).aestronglyMeasurable]
  simp [one_div]

/-- Use the Gaussian reference formula. Its correction and the potential integral
are continuous by convergence of second moments in the Wasserstein metric. -/
private lemma energyLSC (κ : ℝ) [d : MetricSpace P] (hd : d.dist = Wp)
    : IsEnergy (fun ξ : P => freeEnergy (ouPotential κ) ξ.law) := by
  let S := fun ξ : P => ∫ x, ‖x‖ ^ 2 ∂(ξ.law : M)
  have conv {p : ℕ → P} {q : P} (h : Tendsto p atTop (𝓝 q)) :
      Tendsto (fun i => (p i).law) atTop (𝓝 q.law) ∧ Tendsto (S ∘ p) atTop (𝓝 (S q)) := by
    rw [tendsto_iff_dist_tendsto_zero,hd] at h
    simpa only [dist_zero_left,Real.rpow_two,Function.comp_def,S] using wpNarrow p q 0 h
  have cl : Continuous (fun ξ : P => ξ.law) :=
    continuous_iff_seqContinuous.mpr fun {_ _} h => (conv h).1
  have cs : Continuous S := continuous_iff_seqContinuous.mpr fun {_ _} h => (conv h).2
  have eq (ξ : P) : (secondMoment ξ.law).toReal = S ξ :=
    (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖x‖)
      (squareInt ξ).aestronglyMeasurable).symm
  obtain ⟨γ,_,hg⟩ := gaussianEntropy n (show (0:ℝ) < 1 by norm_num)
  have ls : LowerSemicontinuous (fun ξ : P => entropy ξ.law) := by
    have H := (lowerSemicontinuous_relativeEntropy (X := E n)).comp (cl.prodMk (continuous_const (y := γ)))
    have A := plusReal H (g := fun ξ => -1 * S ξ - Real.log (gaussianMass n 1).toReal)
      ((continuous_const.mul cs).sub continuous_const)
    convert A using 1
    funext ξ
    rw [hg ξ.law ξ.2,eq]
    rfl
  have pot (ξ : P) : potentialIntegral (ouPotential κ) ξ.law = ((κ * S ξ / 2 : ℝ) : EReal) := by
    have hi : Integrable (ouPotential κ) (ξ.law : M) := ((squareInt ξ).const_mul κ).div_const 2
    rw [potentialIntegral,integral_real hi]
    unfold ouPotential
    rw [integral_div,integral_const_mul]
  constructor
  · simp only [freeEnergy,pot]
    exact plusReal ls ((continuous_const.mul cs).div_const 2)
  · intro ξ
    have lb := entropy_lowerBound ξ.law ξ.2 (show (0:ℝ) < 1 by norm_num)
    simp only [freeEnergy,pot,ne_eq,EReal.add_eq_bot_iff]
    exact not_or.mpr ⟨((EReal.bot_lt_coe _).trans_le lb).ne',EReal.coe_ne_bot _⟩

theorem limitEVI : limitEVISpec := by
  intro n κ hk μ m law d hd
  let F := fun ξ : Pp (E n) 2 one_le_two => freeEnergy (ouPotential κ) ξ.law
  have hF : IsEnergy F := energyLSC κ hd
  obtain ⟨hm,ac⟩ := OUCoupling.timeRegularity hk μ m law hd
  obtain ⟨p,bp,lim⟩ := truncateLaw μ
  choose u hu hf _hac hi he using fun i => compactEVI (bp i) hk
  have uniform (i : ℕ) (t : ℝ) (ht : 0 < t) : dist (u i t) (m t) ≤ Wp (p i) μ := by
    rw [hd]
    exact (OUCoupling.contraction hk ht.le (p i) μ _ _ (hu i t ht) (law t ht.le)).trans
      (mul_le_of_le_one_left (wp_nonneg _ _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk) ht.le)))
  have hn : Minor F κ m := by
    refine passMinor hF hm u _ lim uniform (fun i t ht => (hf i t ht).1) ?_
    intro i y hy a b ha hab
    constructor
    · let v : ℝ → Pp (E n) 2 one_le_two :=
        fun t => ⟨_, OUCoupling.flowMoment κ t (p i)⟩
      have hreg := (OUCoupling.timeRegularity hk (p i) v (fun _ _ => rfl) hd).1
      obtain ⟨_,hl⟩ := sqLip hreg y ha hab
      refine IntervalIntegrable.add ?_ (hi i a b ha hab)
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      apply continuousOn_const.mul
      refine hl.continuousOn.congr ?_
      intro t ht
      have eq : u i t = v t := Subtype.ext (hu i t (ha.trans_le ht.1))
      simp only [eq]
    · simp only [hd]
      exact (he i y hy).2 a b ha hab
  have loc := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) =>
    localEnergy hF hk hm hn (u 0 1) (hf 0 1 one_pos).1 ha hab
  have fin (t) (ht : 0 < t) := (loc ht le_rfl).1 t ⟨le_rfl,le_rfl⟩
  have ce := comparisonLimit hF hm hn fin (fun _ _ ha hab => (loc ha hab).2.2)
  refine ⟨⟨hF,?_,?_,?_,fun y hy => (ce y hy).1⟩,ac,
    fun t ht => ⟨fin t ht,hF.2 _⟩,fun a b ha hab => (loc ha hab).2.1,?_⟩
  · intro a b hab sub
    exact ac a b (le_of_lt (show 0 < a from sub (left_mem_Icc.mpr hab))) hab
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact fin t ht
  · intro t ht
    change 0 < t at ht
    exact ⟨Icc (t/2) (t+1),mem_nhdsWithin_of_mem_nhds
      (Icc_mem_nhds (by linarith) (by linarith)),(loc (half_pos ht) (by linarith)).2.2⟩
  · intro y hy
    simpa only [hd] using (ce y hy).2
end A056.OT.Mixture
