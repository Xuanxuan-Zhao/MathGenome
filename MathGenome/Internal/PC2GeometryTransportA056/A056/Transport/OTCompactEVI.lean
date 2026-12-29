import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTCompactEVI
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFlowComparison
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.AN20_D02_07
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter A056.Transport
open scoped RealInnerProductSpace NNReal Topology ContDiff
namespace A056.OT.Mixture
open private grad pot vp from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUExistence
open private decomposition from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
open private boundsV smoothV planValue cost from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTFlowComparison
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096
variable {n : ℕ} {μ : ProbabilityMeasure (E n)} {κ a b t : ℝ}
local notation "P" => Pp (E n) 2 one_le_two
local notation "M" => Measure (E n)

private lemma intV (κ : ℝ) (ξ : P) :
    Integrable (ouPotential κ) (ξ.law : M) :=
  ((SmoothSupport.square ξ).const_mul κ).div_const 2

private lemma lpId (ξ : P) : MemLp id 2 (ξ.law : M) :=
  (memLp_two_iff_integrable_sq_norm continuous_id.aestronglyMeasurable).2
    (SmoothSupport.square ξ)

private lemma logBound (h : BoundedLaw μ) (hk : 0 ≤ κ) (ha : 0 < a) (hab : a ≤ b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r ∈ Icc a b, ∀ x,
      |Real.log (rho μ κ r x)| ≤ C * (1 + ‖x‖ ^ 2) := by
  obtain ⟨c,C,hc,hC,H⟩ := estimates μ h hk a b ha hab
  refine ⟨C + |Real.log c|, by positivity, fun r hr x => ?_⟩
  obtain ⟨l,u,_⟩ := H r hr x
  have L := Real.log_le_log (by positivity) l
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne',Real.log_exp] at L
  have U := u.trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by have := sq_nonneg ‖x‖; nlinarith)))
  have R := Real.log_le_self (rho_pos h hk (ha.trans_le hr.1) x).le
  have J := mul_nonneg (abs_nonneg (Real.log c)) (sq_nonneg ‖x‖)
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log c)],by
    linarith [abs_nonneg (Real.log c), norm_nonneg (fderiv ℝ (rho μ κ r) x),
      norm_nonneg (fderiv ℝ (fderiv ℝ (rho μ κ r)) x),
      abs_nonneg (deriv (fun s => rho μ κ s x) r)]⟩

private lemma energyEq (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t)
    (ξ : P) (e : ξ.law = ouFlow κ t μ) :
    freeEnergy (ouPotential κ) ξ.law =
      ↑(∫ x, Real.log (rho μ κ t x) + ouPotential κ x ∂(ξ.law : M)) := by
  obtain ⟨C,_,H⟩ := logBound h hk ht le_rfl
  have hm := (rho_diff h κ t).continuous.measurable
  have hi : Integrable (fun x => Real.log (rho μ κ t x)) (ξ.law : M) := by
    refine (((integrable_const (1 : ℝ)).add (SmoothSupport.square ξ)).const_mul C).mono'
      hm.log.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact H t ⟨le_rfl,le_rfl⟩ x
  have he : (euclideanVolume n).withDensity (fun x => ENNReal.ofReal (rho μ κ t x)) =
      (ξ.law : M) := by rw [e,density h hk ht]
  have hc : (ξ.law : M) ≪ euclideanVolume n := he ▸ withDensity_absolutelyContinuous _ _
  have A := (decomposition ξ.law ξ.law hm (rho_pos h hk ht) he hi hc).2
  rw [relativeEntropy_self,zero_add] at A
  rw [freeEnergy,A,potentialIntegral,integral_real (intV κ ξ),← EReal.coe_add,
    MeasureTheory.integral_add hi (intV κ ξ)]

private lemma supportBound (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t)
    (hn : 1 ≤ n) (ξ ν : P) (e : ξ.law = ouFlow κ t μ)
    (hf : freeEnergy (ouPotential κ) ν.law ≠ ⊤)
    {π : ProbabilityMeasure (E n × E n)} (hp : IsPowerOptimal ξ ν π) :
    (∫ z, ⟪z.1 - z.2, velocity μ κ t z.1⟫ ∂π.toMeasure) + κ / 2 * Wp ξ ν ^ 2 ≤
      (freeEnergy (ouPotential κ) ν.law).toReal -
      (freeEnergy (ouPotential κ) ξ.law).toReal := by
  have ent (η : P) (hh : freeEnergy (ouPotential κ) η.law ≠ ⊤) : entropy η.law ≠ ⊤ := by
    rw [freeEnergy,potentialIntegral,integral_real (intV κ η)] at hh
    exact (EReal.add_ne_top_iff_ne_top_left (EReal.coe_ne_bot _) (EReal.coe_ne_top _)).mp hh
  have fin := energyEq h hk ht ξ e
  have hx := ent ξ (fin ▸ EReal.coe_ne_top _)
  have hy := ent ν hf
  have he : (euclideanVolume n).withDensity (fun x => ENNReal.ofReal (rho μ κ t x)) =
      (ξ.law : M) := by rw [e,density h hk ht]
  have sm : ContDiff ℝ 1 (rho μ κ t) := by
    have A := (smooth_rho h hk).comp_contDiff
      (f := fun x : E n => (t,x)) (by fun_prop) (fun _ => ⟨ht,trivial⟩)
    exact A.of_le (by simp)
  obtain ⟨R,hr,H⟩ := h
  have gr (x : E n) : ‖gradient (Real.log ∘ rho μ κ t) x‖ ≤
      ((ouVariance κ t)⁻¹ * (R+1)) * (1 + ‖x‖) := by
    rw [Function.comp_def,score ⟨R,hr,H⟩ hk ht,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (vp hk ht)),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr (vp hk ht)).le
    exact (norm_sub_le _ _).trans (by nlinarith [mean_bound H hr hk ht x,norm_nonneg x])
  have cv : ConvexOn ℝ univ (fun x : E n => ouPotential κ x - κ / 2 * ‖x‖ ^ 2) := by
    simp_rw [show ∀ x : E n, ouPotential κ x - κ / 2 * ‖x‖ ^ 2 = 0 by
      intro x; unfold ouPotential; ring]
    exact convexOn_const _ convex_univ
  have lp : MemLp (gradient (ouPotential κ)) 2 (ξ.law : M) := by
    rw [show gradient (ouPotential (n := n) κ) = fun x => κ • id x from funext (grad κ)]
    exact (lpId ξ).const_smul κ
  have B := ((entropySubgradient hn ξ ν _ _ π hx hy he (rho_pos ⟨R,hr,H⟩ hk ht) sm gr hp).2
    _ κ (pot κ) cv (intV κ ξ) (intV κ ν) lp).2
  have nb : freeEnergy (ouPotential κ) ν.law ≠ ⊥ := by
    rw [freeEnergy,potentialIntegral,integral_real (intV κ ν)]
    exact EReal.add_ne_bot_iff.mpr ⟨(SmoothSupport.entropyData hn ν hy).1, EReal.coe_ne_bot _⟩
  rw [← EReal.coe_toReal hf nb,fin,← EReal.coe_sub] at B
  rw [fin,EReal.toReal_coe]
  have eq (z : E n × E n) : ⟪z.1 - z.2, velocity μ κ t z.1⟫ =
      ⟪gradient (Real.log ∘ rho μ κ t + ouPotential κ) z.1,z.2 - z.1⟫ := by
    rw [velocity,inner_neg_right,real_inner_comm,← inner_neg_right,neg_sub]
    rfl
  simp_rw [eq]
  exact EReal.coe_le_coe_iff.mp B

private lemma localBounds (h : BoundedLaw μ) (hk : 0 ≤ κ)
    (m : ℝ → P) (law : ∀ t, 0 < t → (m t).law = ouFlow κ t μ)
    (ha : 0 < a) (hab : a ≤ b) :
    (∃ L, LipschitzOnWith L m (Icc a b)) ∧
    ContinuousOn (fun r => (freeEnergy (ouPotential κ) (m r).law).toReal) (Icc a b) := by
  obtain ⟨K,H⟩ := boundsV h hk ha hab
  obtain ⟨S,C,I,D,_,_,_,G,_⟩ := OTVelocityFlow.existsFlow (velocity μ κ) K
    ((smoothV h hk).continuousOn.mono fun _ hp => ⟨ha.trans_le hp.1.1,trivial⟩)
    (fun r hr => (H r hr).1)
  have aa : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have T (r) (hr : r ∈ Icc a b) : IsTransportMap (m a).law (m r).law (S a r) := by
    rw [law a ha,law r (ha.trans_le hr.1)]
    exact push h hk ha aa _ (I a aa) (D a aa) r hr
  let B := fun x : E n => (C : ℝ) * (1 + ‖x‖)
  have hB : MemLp B 2 ((m a).law : M) :=
    ((memLp_const (1 : ℝ)).add (lpId (m a)).norm).const_mul (C : ℝ)
  constructor
  · let U := fun x => (K : ℝ) * (1 + B x)
    have hU : MemLp U 2 ((m a).law : M) :=
      ((memLp_const (1 : ℝ)).add hB).const_mul (K : ℝ)
    let q := ∫ x, U x ^ 2 ∂((m a).law : M)
    have hq : 0 ≤ q := integral_nonneg fun _ => sq_nonneg _
    refine ⟨⟨Real.sqrt q,Real.sqrt_nonneg _⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
    intro s hs t ht
    let Z := fun x => (S a s x,S a t x)
    have mz : Measurable Z := (T s hs).1.prodMk (T t ht).1
    have cp : (m a).law.map Z ∈ couplings (m s).law (m t).law := by
      constructor
      · rw [← (T s hs).2]
        apply Subtype.ext
        change (((m a).law : M).map Z).map Prod.fst = ((m a).law : M).map (S a s)
        rw [Measure.map_map measurable_fst mz]; rfl
      · rw [← (T t ht).2]
        apply Subtype.ext
        change (((m a).law : M).map Z).map Prod.snd = ((m a).law : M).map (S a t)
        rw [Measure.map_map measurable_snd mz]; rfl
    have A := (planValue (α := m s) (β := m t) cp).1
    rw [ProbabilityMeasure.toMeasure_map,MeasureTheory.integral_map mz.aemeasurable
      (show Continuous (cost (n := n)) by unfold cost; fun_prop).aestronglyMeasurable] at A
    have J : (∫ x, cost (Z x) ∂((m a).law : M)) ≤
        ∫ x, U x ^ 2 * dist s t ^ 2 / 2 ∂((m a).law : M) := by
      refine integral_mono_of_nonneg (Eventually.of_forall fun x => by unfold cost; positivity)
        ((hU.integrable_sq.mul_const _).div_const _) (Eventually.of_forall fun x => ?_)
      have V (r) (hr : r ∈ Icc a b) : ‖velocity μ κ r (S a r x)‖ ≤ U x :=
        ((H r hr).2 _).trans (mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (G a aa r hr x)) K.coe_nonneg)
      have Q := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
        (D a aa x) V ht hs
      dsimp only [cost,Z]
      rw [dist_eq_norm,← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) Q 2) (by norm_num)
    rw [integral_div,integral_mul_const] at J
    change dist (m s) (m t) ≤ Real.sqrt q * dist s t
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hq]
    change Wp (m s) (m t) ^ 2 ≤ _
    exact (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp (A.trans J)
  · obtain ⟨L,hL,HL⟩ := logBound h hk ha hab
    let f := fun r x => Real.log (rho μ κ r x) + ouPotential κ x
    have mf (r) : Measurable (f r) :=
      (rho_diff h κ r).continuous.measurable.log.add (pot κ).continuous.measurable
    have ct (x : E n) : ContinuousOn (fun r => S a r x) (Icc a b) :=
      fun r hr => (D a aa x r hr).continuousWithinAt
    have bound (r) (hr : r ∈ Icc a b) (x) :
        ‖f r (S a r x)‖ ≤ L * (1 + B x ^ 2) + κ * B x ^ 2 / 2 := by
      have U : ‖S a r x‖ ^ 2 ≤ B x ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (G a aa r hr x) _
      rw [Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ((HL r hr _).trans
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl U) hL)) ?_)
      unfold ouPotential
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left U hk) (by norm_num)
    have cont : ContinuousOn (fun r => ∫ x, f r (S a r x) ∂((m a).law : M)) (Icc a b) := by
      refine continuousOn_of_dominated (F := fun r x => f r (S a r x)) (fun r hr => ((mf r).comp (T r hr).1).aestronglyMeasurable)
        (fun r hr => Eventually.of_forall (bound r hr))
        ((((integrable_const (1:ℝ)).add hB.integrable_sq).const_mul L).add
          ((hB.integrable_sq.const_mul κ).div_const 2)) (Eventually.of_forall fun x => ?_)
      have R : ContinuousOn (fun r => rho μ κ r (S a r x)) (Icc a b) :=
        (smooth_rho h hk).continuousOn.comp (f := fun r => (r, S a r x)) (continuousOn_id.prodMk (ct x))
          (fun r hr => ⟨ha.trans_le hr.1,trivial⟩)
      exact (R.log (fun r hr => (rho_pos h hk (ha.trans_le hr.1) _).ne')).add
        ((pot κ).continuous.comp_continuousOn (ct x))
    apply cont.congr
    intro r hr
    have p := ha.trans_le hr.1
    dsimp only
    rw [energyEq h hk p _ (law r p),EReal.toReal_coe,← (T r hr).2,
      ProbabilityMeasure.toMeasure_map,MeasureTheory.integral_map (T r hr).1.aemeasurable
        (mf r).aestronglyMeasurable]

private lemma zeroUnique (ξ ν : Pp (E 0) 2 one_le_two) : ξ = ν := by
  apply Subtype.ext
  apply Subtype.ext
  change (ξ.law : Measure (E 0)) = ν.law
  ext s
  rcases s.eq_empty_or_nonempty with e | ⟨x,hx⟩
  · simp [e]
  · have e : s = univ := eq_univ_of_forall fun y => (Subsingleton.elim x y) ▸ hx
    simp [e]

private lemma aeDiff {f : ℝ → ℝ}
    (H : ∀ a b, 0 < a → a ≤ b → AbsolutelyContinuousOnInterval f a b) :
    ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), DifferentiableAt ℝ f t := by
  have aux (i : ℕ) := (H (1 / ((i:ℝ)+1)) (i+1) (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg (α := ℝ) i)])).ae_differentiableAt
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr aux] with t ht pt
  change 0 < t at pt
  obtain ⟨i,hi⟩ := exists_nat_gt (max t (1/t))
  obtain ⟨hi1,hi2⟩ := max_lt_iff.mp hi
  apply ht i
  apply Icc_subset_uIcc
  rw [div_lt_iff₀ pt] at hi2
  exact ⟨(div_le_iff₀ (by positivity)).mpr (by nlinarith),by linarith⟩

theorem compactEVI : compactEVISpec := by
  intro n μ h κ hk
  obtain ⟨m,law,comp⟩ := comparison h hk
  let F := fun ξ : Pp (E n) 2 one_le_two => freeEnergy (ouPotential κ) ξ.law
  have bounds := fun {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) => localBounds h hk m law ha hab
  refine ⟨m,law,?_,?_,?_,?_⟩
  · intro t ht
    dsimp only
    rw [energyEq h hk ht (m t) (law t ht)]
    exact ⟨EReal.coe_ne_top _,EReal.coe_ne_bot _⟩
  · intro d hd a b ha hab
    obtain ⟨L,hL⟩ := (bounds ha hab).1
    refine ⟨fun _ => (L : ℝ),memLp_const _,Eventually.of_forall fun _ => L.coe_nonneg,?_⟩
    intro s hs t ht st
    rw [intervalIntegral.integral_const,smul_eq_mul,hd]
    clear hd d
    have e := hL.dist_le_mul s hs t ht
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr st),mul_comm] at e
    exact e
  · intro a b ha hab
    exact ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact (bounds ha hab).2)
  intro ν hf
  let f := fun r => Wp (m r) ν ^ 2
  have ac (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
      AbsolutelyContinuousOnInterval f a b := by
    obtain ⟨L,hL⟩ := (bounds ha hab).1
    have J : LipschitzOnWith L (fun r => Wp (m r) ν) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact LipschitzOnWith.of_dist_le_mul fun s hs t ht =>
        (dist_dist_dist_le_left (m s) (m t) ν).trans (hL.dist_le_mul s hs t ht)
    unfold f
    simp_rw [pow_two]
    exact J.absolutelyContinuousOnInterval.mul J.absolutelyContinuousOnInterval
  have ev : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), HasDerivAt f (deriv f t) t ∧
      deriv f t / 2 + κ / 2 * f t ≤ (F ν).toReal - (F (m t)).toReal := by
    filter_upwards [aeDiff ac,ae_restrict_mem measurableSet_Ioi] with t dt ht
    refine ⟨dt.hasDerivAt,?_⟩
    by_cases hn : n = 0
    · subst n
      have eq : f = fun _ => 0 := by
        funext r
        change dist (m r) ν ^ 2 = 0
        rw [zeroUnique (m r) ν,dist_self]; norm_num
      rw [eq,zeroUnique (m t) ν]
      simp
    obtain ⟨π,hp⟩ := exists_powerOptimal (m t) ν
    have B := supportBound h hk ht (by omega) (m t) ν (law t ht) hf hp
    refine le_trans (add_le_add_left ?_ _) B
    let q := ∫ z, ⟪z.1 - z.2,velocity μ κ t z.1⟫ ∂π.toMeasure
    change deriv f t / 2 ≤ q
    by_contra! lt
    obtain ⟨c,hc,hc'⟩ := exists_between lt
    have lim := (dt.hasDerivAt.div_const 2).tendsto_slope_zero_right
    obtain ⟨u,hu,hu'⟩ := ((comp t ht ν π hp).2 c hc |>.and
      (lim.eventually (lt_mem_nhds hc'))).exists
    rw [div_eq_inv_mul] at hu
    exact (not_lt_of_ge hu.le) hu'
  constructor
  · exact ev.mono fun t ht => ⟨_,ht⟩
  intro a b ha hab
  have A := ac a b ha hab
  let g := fun r => κ / 2 * f r + (F (m r)).toReal
  have ig : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    have J := (bounds ha hab).2
    rw [← uIcc_of_le hab] at J
    exact (continuousOn_const.mul A.continuousOn).add J
  have idf := A.intervalIntegrable_deriv.div_const 2
  have le : (fun t => deriv f t / 2 + g t) ≤ᵐ[volume.restrict (Icc a b)]
      (fun _ => (F ν).toReal) := by
    have sub : Icc a b ⊆ Ioi (0:ℝ) := fun _ hr => ha.trans_le hr.1
    filter_upwards [ev.filter_mono (ae_mono (Measure.restrict_mono sub le_rfl))] with t ht
    unfold g
    linarith [ht.2]
  have J := intervalIntegral.integral_mono_ae_restrict hab (idf.add ig)
    (intervalIntegrable_const) le
  rw [intervalIntegral.integral_add idf ig,intervalIntegral.integral_div,
    A.integral_deriv_eq_sub,intervalIntegral.integral_const,smul_eq_mul] at J
  exact J

end A056.OT.Mixture
