import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C05_10
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TailMatrix
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.UniformLyapunov
import Batteries.Tactic.OpenPrivate
open Set MeasureTheory Filter
open scoped Matrix Matrix.Norms.Operator Topology
noncomputable section
namespace FourVolumes.EQ02.C05_10
open TailMatrix
open private tr test transfer from MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.TailMatrix
open Types D13Unified.Ch07.EvolutionMatrix
universe u
theorem forward : Types.forward.{u} := UniformLyapunov.uniformLyapunov

variable {n : ℕ} {A Q : ℝ → Mat n}
local instance : TopologicalSpace.PseudoMetrizableSpace (Mat n) :=
  (fun (E : Type) [NormedAddCommGroup E] => (inferInstance : TopologicalSpace.PseudoMetrizableSpace E)) (Mat n)
-- Freeze only the integrand at the left endpoint for the ordinary FTC.
private def frozen (A Q : ℝ → Mat n) (r : ℝ) := kernel A Q 0 (max r 0)
private def prim (A Q : ℝ → Mat n) (t : ℝ) := ∫ r in (0:ℝ)..t, frozen A Q r
private def Y (A : ℝ → Mat n) (t : ℝ) := evolution ray A 0 t
-- The upper endpoint enters solely through B, the primitive at that endpoint.
-- Joint continuity in B and time gives uniform convergence on compact intervals.
private def family (A Q : ℝ → Mat n) (B : Mat n) (t : ℝ) :=
  (Y A t)ᵀ * (B - prim A Q t) * Y A t

private lemma cf (ha : ContinuousOn A (Ici 0)) (hq : ContinuousOn Q (Ici 0)) :
    Continuous (frozen A Q) := by
  have hu : ContinuousOn (fun r => evolution ray A r 0) (Ici 0) :=
    continuousOn_U ray A 0 (le_refl (0:ℝ)) ha
  have hk : ContinuousOn (kernel A Q 0) (Ici 0) :=
    (((tr n).continuous.comp_continuousOn hu).mul hq).mul hu
  exact hk.comp_continuous (continuous_id.max continuous_const) (fun r => le_max_right r (0:ℝ))

private lemma dy (ha : ContinuousOn A (Ici 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (Y A) (-Y A t * A t) (Ici 0) t :=
  starting_time_derivative ℝ n ray A ha 0 (le_refl (0:ℝ)) t ht

private lemma sandwich (ha : ContinuousOn A (Ici 0)) (Q : ℝ → Mat n)
    {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    (Y A t)ᵀ * frozen A Q r * Y A t = kernel A Q t r := by
  unfold frozen kernel Y evolution
  rw [max_eq_left hr, ← composition ℝ n ray A ha 0 (le_refl (0:ℝ)) t ht r hr,
    Matrix.transpose_mul]
  simp only [mul_assoc]

private lemma dp (hc : Continuous (frozen A Q)) (t : ℝ) :
    HasDerivAt (prim A Q) (frozen A Q t) t :=
  intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

private lemma df (ha : ContinuousOn A (Ici 0)) (hq : ContinuousOn Q (Ici 0))
    (B : Mat n) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (family A Q B) (rate A Q (family A Q B) t) (Ici 0) t := by
  have d := dy ha ht
  have dt : HasDerivWithinAt (fun u => (Y A u)ᵀ) (-Y A t * A t)ᵀ (Ici 0) t :=
    (tr n).hasFDerivAt.comp_hasDerivWithinAt t d
  have h := (dt.mul ((dp (cf ha hq) t).const_sub B).hasDerivWithinAt).mul d
  have e := sandwich ha Q ht ht
  simp only [kernel, evolution, U_self ray A t ht ha, one_mul, mul_one, Matrix.transpose_one] at e
  convert h using 1 <;> try rfl
  simp only [rate, family, Pi.mul_apply, Matrix.transpose_mul, Matrix.transpose_neg,
    add_mul, neg_mul, mul_neg, e]
  simp only [mul_assoc]
  abel

private lemma finiteEq (ha : ContinuousOn A (Ici 0)) (hq : ContinuousOn Q (Ici 0))
    {N t : ℝ} (hN : 0 ≤ N) (ht : 0 ≤ t) :
    truncation A Q N t = family A Q (prim A Q N) t := by
  let L := ((ContinuousLinearMap.mul ℝ (Mat n)).flip (Y A t)).comp
    (ContinuousLinearMap.mul ℝ (Mat n) (Y A t)ᵀ)
  have hc := cf ha hq
  unfold truncation family prim
  rw [intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  refine (intervalIntegral.integral_congr (g := fun r => L (frozen A Q r)) ?_).trans
    (L.intervalIntegral_comp_comm (hc.intervalIntegrable _ _))
  intro r hr
  exact (sandwich ha Q ht ((le_min ht hN).trans hr.1)).symm

private lemma uniform {F : Mat n → ℝ → Mat n} {R : ℝ} {b : ℝ → Mat n} {B : Mat n}
    (hf : Continuous (fun p : Mat n × Icc 0 R => F p.1 p.2))
    (hb : Tendsto b atTop (𝓝 B)) :
    TendstoUniformlyOn (fun N => F (b N)) (F B) atTop (Icc 0 R) := by
  let g : C(Mat n × Icc 0 R, Mat n) := ⟨_, hf⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp
    ((g.curry.continuous.tendsto B).comp hb)

private lemma along (ha : ContinuousOn A (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (d : HasDerivWithinAt (P A Q) (rate A Q (P A Q) t) (Ici 0) t) (x : Vec n) :
    HasDerivWithinAt (fun r => energy (P A Q r)
        (WithLp.toLp 2 (evolution ray A r t *ᵥ x.ofLp))) (-energy (Q t) x) (Ici 0) t := by
  let X := fun r => evolution ray A r t
  have dx : HasDerivWithinAt X (A t * X t) (Ici 0) t :=
    hasDerivWithinAt_U ray A t ht ha t ht
  have dt : HasDerivWithinAt (fun r => (X r)ᵀ) (A t * X t)ᵀ (Ici 0) t :=
    (tr n).hasFDerivAt.comp_hasDerivWithinAt t dx
  have h := (dt.mul d).mul dx
  have hx : X t = 1 := U_self ray A t ht ha
  simp only [Pi.mul_apply, hx, Matrix.transpose_one, one_mul, mul_one, rate] at h
  rw [show ((A t)ᵀ * P A Q t + (-Q t - (A t)ᵀ * P A Q t - P A Q t * A t)) +
    P A Q t * A t = -Q t by abel] at h
  have z := (test x).hasFDerivAt.comp_hasDerivWithinAt t h
  erw [map_neg (test x) (Q t)] at z
  exact z.congr (fun r _ => (transfer (X r) (P A Q r) x).symm)
    (transfer (X t) (P A Q t) x).symm

private lemma derivative_congr {F G : ℝ → Mat n} (A Q : ℝ → Mat n)
    (e : EqOn F G (Ici 0)) {t : ℝ} (ht : 0 ≤ t)
    (d : HasDerivWithinAt G (rate A Q G t) (Ici 0) t) :
    HasDerivWithinAt F (rate A Q F t) (Ici 0) t := by
  unfold rate
  rw [e ht]
  exact d.congr (fun _ h => e h) (e ht)

theorem converse : Types.converse := by
  intro n A Q C α m M ha hb hα decay hq hm hpos
  have bound := TailMatrix.bounds A Q C α m M ha hb hα decay hq hm hpos
  have lim (t : ℝ) (ht : 0 ≤ t) :
      Tendsto (fun N => truncation A Q N t) atTop (𝓝 (P A Q t)) := by
    unfold P
    rw [integral_Ici_eq_integral_Ioi]
    exact intervalIntegral_tendsto_integral_Ioi t
      (by rw [← integrableOn_Ici_iff_integrableOn_Ioi]; exact (bound t ht).1) tendsto_id
  let B := P A Q 0
  have lp : Tendsto (prim A Q) atTop (𝓝 B) := by
    apply (lim 0 le_rfl).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hN] at hr
    simp [frozen, max_eq_left hr.1]
  have cp : Continuous (prim A Q) := continuous_iff_continuousAt.mpr
    fun t => (dp (cf ha hq) t).continuousAt
  have cy : ContinuousOn (Y A) (Ici 0) := fun _ ht => (dy ha ht).continuousWithinAt
  have eq : EqOn (P A Q) (family A Q B) (Ici 0) := by
    intro t ht
    have c : Continuous (fun b => family A Q b t) :=
      (continuous_const.mul (continuous_id.sub continuous_const)).mul continuous_const
    apply tendsto_nhds_unique (lim t ht)
    apply ((c.tendsto B).comp lp).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN
    exact (finiteEq ha hq hN ht).symm
  have d (t : ℝ) (ht : 0 ≤ t) := derivative_congr A Q eq ht (df ha hq B ht)
  refine ⟨?_, ?_, fun t ht => ⟨d t ht, (bound t ht).2⟩, ?_, ?_, fun t ht => along ha ht (d t ht)⟩
  · have c : ContinuousOn (P A Q) (Ici 0) := fun t ht => (d t ht).continuousWithinAt
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici _)]
    refine ⟨fun t ht => (d t ht).differentiableWithinAt, ?_⟩
    have cr : ContinuousOn (rate A Q (P A Q)) (Ici 0) :=
      (hq.neg.sub (((tr n).continuous.comp_continuousOn ha).mul c)).sub (c.mul ha)
    exact cr.congr fun t ht => (d t ht).derivWithin (uniqueDiffOn_Ici _ t ht)
  · refine ⟨m * Real.exp (-2 * supNorm A), max 1 (M * C ^ 2 / (2 * α)),
      mul_pos hm (Real.exp_pos _), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro t ht x
    have e := (bound t ht).2.2 x
    exact ⟨e.1, e.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩
  · intro N hN t ht
    exact derivative_congr A Q (fun _ hu => finiteEq ha hq hN hu) ht (df ha hq _ ht)
  · intro R
    let z := fun p : Mat n × Icc 0 R => (p.2 : ℝ)
    have cz : Continuous z := continuous_subtype_val.comp continuous_snd
    have hz : ∀ p, z p ∈ Ici 0 := fun p => p.2.property.1
    have y := cy.comp_continuous cz hz
    have a := ha.comp_continuous cz hz
    have q := hq.comp_continuous cz hz
    have f : Continuous (fun p : Mat n × Icc 0 R => family A Q p.1 p.2) :=
      (((tr n).continuous.comp y).mul (continuous_fst.sub (cp.comp cz))).mul y
    have g : Continuous (fun p : Mat n × Icc 0 R => rate A Q (family A Q p.1) p.2) :=
      (q.neg.sub (((tr n).continuous.comp a).mul f)).sub (f.mul a)
    constructor
    · apply ((uniform (F := family A Q) f lp).congr_right
        (g := P A Q) (fun _ ht => (eq ht.1).symm)).congr
      filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN t ht
      exact (finiteEq ha hq hN ht.1).symm
    · apply ((uniform (F := fun b => rate A Q (family A Q b)) g lp).congr_right
        (g := rate A Q (P A Q)) (fun t ht => by unfold rate; rw [eq ht.1])).congr
      filter_upwards [eventually_ge_atTop (0:ℝ)] with N hN t ht
      unfold rate
      rw [finiteEq ha hq hN ht.1]

private lemma minusIdentity (n : ℕ) {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    evolution ray (fun _ => -(1 : Mat n)) r t = Real.exp (t-r) • 1 := by
  let A := fun _ : ℝ => -(1 : Mat n)
  let X := fun u => evolution ray A u t
  let F := fun u => Real.exp u • X u
  have d (u : ℝ) (hu : u ∈ Ici (0:ℝ)) : HasDerivWithinAt F 0 (Ici 0) u := by
    have dx : HasDerivWithinAt X (-(1 : Mat n) * X u) (Ici 0) u :=
      hasDerivWithinAt_U ray A t ht continuousOn_const u hu
    simpa only [neg_mul, one_mul, smul_neg, neg_add_cancel] using!
      (Real.hasDerivAt_exp u).hasDerivWithinAt.smul dx
  have e : F r = F t := by
    refine (convex_Ici (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
      (fun u hu => (d u hu).differentiableWithinAt) ?_ hr ht
    intro u hu
    refine ((d u hu).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici _ u hu)).trans ?_
    apply ContinuousLinearMap.ext
    intro v
    exact smul_zero v
  have xt : X t = 1 := U_self ray A t ht continuousOn_const
  unfold F at e
  rw [xt] at e
  change X r = _
  rw [Real.exp_sub, div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ (Real.exp_pos r).ne']

theorem exampleDecay : Types.exampleDecay := by
  refine ⟨?_, fun _ => Real.exp_pos _, ?_⟩
  · intro n t ht
    unfold P
    rw [integral_Ici_eq_integral_Ioi]
    have e : EqOn (kernel (fun _ => -(1 : Mat n)) (fun r => Real.exp (-r) • 1) t)
        (fun r => (Real.exp (2*t) * Real.exp (-3*r)) • 1) (Ioi t) := by
      intro r hr
      unfold kernel
      rw [minusIdentity n ht (ht.trans (le_of_lt hr))]
      simp only [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_assoc,
        one_mul, smul_smul, ← Real.exp_add]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_Ioi e, integral_smul_const, integral_const_mul,
      integral_exp_mul_Ioi (by norm_num : (-3:ℝ) < 0)]
    congr 1
    rw [← mul_div_assoc, mul_neg, ← Real.exp_add, show 2*t + -3*t = -t by ring]
    ring
  · intro c hc
    obtain ⟨t, ht, h⟩ := ((eventually_ge_atTop (0:ℝ)).and
      (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hc))).exists
    exact ⟨t, ht, by change Real.exp (-t) < c at h; linarith⟩

end FourVolumes.EQ02.C05_10
