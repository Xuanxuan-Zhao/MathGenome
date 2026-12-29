import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.PolynomialGalerkin
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace FourVolumes.EQ01.PolynomialGalerkin
open Spec P201 MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology NNReal
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

lemma dual_pos {p : ℕ} (hp : 1 ≤ p) : 0 < dual p := by
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
  unfold dual
  exact div_pos (by linarith) (by linarith)

theorem growth : Growth := by
  intro p hp F hd hl
  have hq := dual_pos hp
  let L := F.leadingCoeff
  have hL : 0 < L := hl
  have hdeg : F.natDegree + 1 = 2*p := by omega
  have he : (F.natDegree : ℝ) * dual p = ↑(2*p : ℕ) := by
    have h : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [hd, Nat.cast_sub (by omega)]
    push_cast
    unfold dual
    field_simp [show (2:ℝ)*p-1 ≠ 0 by linarith]
  have h := (Polynomial.isEquivalent_cobounded_leading_monomial (P := F)).bound
    (show (0:ℝ) < 1/2 by norm_num)
  rw [Metric.cobounded_eq_cocompact] at h
  obtain ⟨K,hK,hout⟩ := mem_cocompact.mp h
  let f := fun s : ℝ => max (L/2 * |s|^(2*p) - s * F.eval s) (|F.eval s| ^ dual p)
  have hf : Continuous f := by
    have hc : Continuous F.eval := F.continuous
    exact (by fun_prop : Continuous (fun s : ℝ => L/2 * |s|^(2*p) - s * F.eval s)).max
      (hc.abs.rpow_const fun _ => Or.inr hq.le)
  obtain ⟨M,hM⟩ := hK.bddAbove_image hf.continuousOn
  let C := max (max M 1) ((2*L) ^ dual p)
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨L/2,C,by positivity,hC,fun s => ?_⟩
  have hs := pow_nonneg (abs_nonneg s) (2*p)
  by_cases hk : s ∈ K
  · have hm : f s ≤ C := (hM (mem_image_of_mem f hk)).trans
      ((le_max_left _ _).trans (le_max_left _ _))
    obtain ⟨h1,h2⟩ := max_le_iff.mp hm
    exact ⟨by linarith, h2.trans (by nlinarith)⟩
  have h1 : |F.eval s - L * s^F.natDegree| ≤ 1/2 * |L * s^F.natDegree| := by
    simpa only [mem_ofPred_eq, Pi.sub_apply, Real.norm_eq_abs] using hout (show s ∈ Kᶜ from hk)
  rw [abs_mul, abs_of_pos hL, abs_pow] at h1
  constructor
  · have ha := mul_le_mul_of_nonneg_left h1 (abs_nonneg s)
    rw [← abs_mul, mul_sub, show s * (L * s ^ F.natDegree) = L * |s|^(2*p) by
      rw [(even_two_mul p).pow_abs, ← hdeg, pow_succ]; ring,
      show |s| * (1/2 * (L * |s| ^ F.natDegree)) = L/2 * |s|^(2*p) by
        rw [← hdeg,pow_succ]; ring] at ha
    linarith [(abs_le.mp ha).1]
  · have ha := abs_sub_abs_le_abs_sub (F.eval s) (L * s^F.natDegree)
    rw [abs_mul,abs_of_pos hL,abs_pow] at ha
    have hb : |F.eval s| ≤ 2*L * |s|^F.natDegree := by
      nlinarith [show 0 ≤ L * |s|^F.natDegree by positivity]
    apply (Real.rpow_le_rpow (abs_nonneg _) hb hq.le).trans
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (abs_nonneg _),
      he, Real.rpow_natCast]
    exact (mul_le_mul_of_nonneg_right (show (2*L)^dual p ≤ C from le_max_right _ _) hs).trans
      (by nlinarith)

variable {n m : ℕ} {Ω : Domain n} (hb : Bornology.IsBounded (Ω : Set (Space n)))
  (e : ℕ → Test ℝ Ω) (F : Polynomial ℝ)

lemma field_cont (a : Fin m → ℝ) : Continuous (field e a) :=
  continuous_finsetSum _ fun j _ => continuous_const.mul (e j).continuous

include hb in
lemma spatial_int {f : Space n → ℝ} (hf : Continuous f) : Integrable f (domainMeasure Ω) :=
  (hf.continuousOn.integrableOn_compact (Metric.isCompact_of_isClosed_isBounded
    isClosed_closure hb.closure)).mono_set subset_closure

include hb in
lemma moment (k : ℕ) (w : Space n → ℝ) (hw : Continuous w) :
    ContDiff ℝ 1 (fun a : Fin m → ℝ => ∫ x, field e a x ^ k * w x ∂domainMeasure Ω) := by
  induction k generalizing w with
  | zero => simp only [pow_zero,one_mul]; exact contDiff_const
  | succ k ih =>
    have he (a : Fin m → ℝ) :
        (∫ x, field e a x ^ (k+1) * w x ∂domainMeasure Ω) =
        ∑ j : Fin m, a j * ∫ x, field e a x ^ k * (e j x * w x) ∂domainMeasure Ω := by
      simp_rw [← integral_const_mul]
      rw [← integral_finsetSum]
      · congr 1
        ext x
        rw [pow_succ]
        conv_lhs => arg 1; arg 2; unfold field
        rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      · intro j _
        exact spatial_int hb (continuous_const.mul (((field_cont e a).pow k).mul
          ((e j).continuous.mul hw)))
    simp_rw [he]
    exact ContDiff.sum fun j _ => (by fun_prop : ContDiff ℝ 1 (fun a : Fin m → ℝ => a j)).mul
      (ih _ ((e j).continuous.mul hw))

include hb in
lemma reaction (w : Space n → ℝ) (hw : Continuous w) :
    ContDiff ℝ 1 (fun a : Fin m → ℝ => ∫ x, F.eval (field e a x) * w x ∂domainMeasure Ω) := by
  induction F using Polynomial.induction_on' with
  | add P Q ih jh =>
    simp_rw [Polynomial.eval_add,add_mul]
    have hi (a : Fin m → ℝ) (G : Polynomial ℝ) : Integrable (fun x => G.eval (field e a x) * w x) (domainMeasure Ω) :=
      spatial_int hb ((G.continuous.comp (field_cont e a)).mul hw)
    simp_rw [fun a => integral_add (hi a P) (hi a Q)]
    exact ih.add jh
  | monomial k c =>
    simp_rw [Polynomial.eval_monomial,mul_assoc,integral_const_mul]
    exact contDiff_const.mul (moment hb e k w hw)

include hb in
lemma smooth_rhs : ContDiff ℝ 1 (rhs (m := m) e F) := by
  apply contDiff_pi.mpr
  intro j
  unfold rhs
  refine ContDiff.sub (ContDiff.neg ?_) (reaction hb e F _ (e j).continuous)
  simp only [grad,sum_inner,real_inner_smul_left]
  fun_prop

include hb in
lemma test_self (a : Fin m → ℝ) :
    ∑ j, a j * rhs e F a j = -‖grad e a‖^2 -
      ∫ x, field e a x * F.eval (field e a x) ∂domainMeasure Ω := by
  have hg : ‖grad e a‖^2 = ∑ j, a j * ⟪grad e a, gradMode e j⟫ := by
    rw [← real_inner_self_eq_norm_sq]
    conv_lhs => arg 3; unfold grad
    simp only [inner_sum,real_inner_smul_right]
  simp only [rhs,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,hg]
  congr 1
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum]
  · congr 1
    ext x
    unfold field
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  · intro j _
    exact spatial_int hb (continuous_const.mul ((F.continuous.comp
      (field_cont e a)).mul (e j).continuous))

variable {p : ℕ} {c C : ℝ} {F}
include hb in
lemma dissipation (h : Estimates p F c C) (a : Fin m → ℝ) :
    (∑ j, a j * rhs e F a j) + ‖grad e a‖^2 +
      c * (∫ x, |field e a x|^(2*p) ∂domainMeasure Ω) ≤ C * (domainMeasure Ω).real univ := by
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc := field_cont e a
  have h1 := (spatial_int hb (hc.abs.pow (2*p))).const_mul c
  have h2 := spatial_int hb (hc.mul (F.continuous.comp hc))
  have hi := integral_mono (h1.sub (integrable_const C)) h2 (fun x => (h.2.2 _).1)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub h1 (integrable_const C),integral_const_mul,integral_const,smul_eq_mul] at hi
  rw [test_self hb]
  simp only [Pi.pow_apply, Pi.mul_apply, Function.comp_apply] at hi
  linarith

lemma mass_deriv {a : ℝ → Fin m → ℝ} {s : Set ℝ} {t : ℝ} {v : Fin m → ℝ}
    (h : HasDerivWithinAt a v s t) :
    HasDerivWithinAt (fun r => mass (a r)) (2 * ∑ j, a t j * v j) s t := by
  rw [Finset.mul_sum]
  apply HasDerivWithinAt.fun_sum
  intro j _
  simpa [mul_assoc] using! (hasDerivWithinAt_pi.mp h j).pow 2

section Extension
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] {f : E → E} {x : E} {T : ℝ}
open Metric

def Runs (f : E → E) (x : E) (T : ℝ) (a : ℝ → E) :=
  a 0 = x ∧ ∀ t ∈ Icc 0 T, HasDerivWithinAt a (f (a t)) (Icc 0 T) t

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma join_runs {u v : ℝ} {a b : ℝ → E} (hu : 0 ≤ u) (hv : u ≤ v)
    (ha : Runs f x u a) (h0 : b u = a u)
    (hb' : ∀ t ∈ Icc u v, HasDerivWithinAt b (f (b t)) (Icc u v) t) :
    ∃ d, Runs f x v d := by
  let d := fun t => if t ≤ u then a t else b t
  have h1 : EqOn d a (Icc 0 u) := fun t ht => ite_eq_left ht.2
  have h2 : EqOn d b (Icc u v) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl|hlt
    · simp [d,h0]
    · exact ite_eq_right hlt.not_ge
  refine ⟨d,(h1 (left_mem_Icc.mpr hu)).trans ha.1,fun t _ => ?_⟩
  have aux {S : Set ℝ} (hS : IsClosed S) (w : ℝ → E) (he : EqOn d w S)
      (hw : ∀ r ∈ S, HasDerivWithinAt w (f (w r)) S r) :
      HasDerivWithinAt d (f (d t)) S t := by
    by_cases ht : t ∈ S
    · rw [he ht]
      exact (hw t ht).congr (fun _ h => he h) (he ht)
    · exact HasFDerivWithinAt.of_notMem_closure (by rwa [hS.closure_eq])
  rw [← Icc_union_Icc_eq_Icc hu hv]
  exact (aux isClosed_Icc a h1 ha.2).union (aux isClosed_Icc b h2 hb')

lemma continue_ode (hf : ContDiff ℝ 1 f) (hT : 0 ≤ T) (R : ℝ) (hx : ‖x‖ ≤ R)
    (bound : ∀ u ∈ Icc 0 T, ∀ a, Runs f x u a → ‖a u‖ ≤ R) :
    ∃ a, Runs f x T a := by
  let r := R.toNNReal
  have hr : (r : ℝ) = R := Real.coe_toNNReal _ ((norm_nonneg _).trans hx)
  let A := r + 1
  have hc := isCompact_closedBall (0 : E) (A : ℝ)
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hc
    hf.locallyLipschitz.locallyLipschitzOn
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf.continuous.continuousOn
  let L := M.toNNReal + 1
  have hL : 0 < (L : ℝ) := by simp [L]; positivity
  let δ := 1 / (L : ℝ)
  have hd : 0 < δ := by positivity
  have step (u v : ℝ) (hu : u ≤ v) (hv : v - u ≤ δ) (y : E) (hy : ‖y‖ ≤ R) :
      ∃ b : ℝ → E, b u = y ∧ ∀ t ∈ Icc u v, HasDerivWithinAt b (f (b t)) (Icc u v) t := by
    let t₀ : Icc u v := ⟨u,left_mem_Icc.mpr hu⟩
    have hp : IsPicardLindelof (fun _ => f) t₀ (0 : E) A r L K := by
      refine ⟨fun _ _ => hK, fun _ _ => continuousOn_const, fun _ _ z hz =>
        (hM z hz).trans ?_, ?_⟩
      · simp only [L,NNReal.coe_add,NNReal.coe_one]
        linarith [Real.le_coe_toNNReal M]
      · change (L : ℝ) * max (v-u) (u-u) ≤ (A : ℝ) - r
        rw [sub_self,max_eq_left (sub_nonneg.mpr hu)]
        simp only [A,NNReal.coe_add,NNReal.coe_one,add_sub_cancel_left]
        rw [mul_comm]
        exact (le_div_iff₀ hL).mp hv
    exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt (x := y) (by simpa [hr] using hy)
  have reach (k : ℕ) (v : ℝ) (hv : v ∈ Icc 0 T) (hk : v ≤ k * δ) :
      ∃ a, Runs f x v a := by
    induction k generalizing v with
    | zero =>
      simp only [Nat.cast_zero,zero_mul] at hk
      exact step 0 v hv.1 (by linarith) x hx
    | succ k ih =>
      let u := min v (k * δ)
      have hu : u ∈ Icc 0 T := ⟨le_min hv.1 (by positivity),(min_le_left _ _).trans hv.2⟩
      obtain ⟨a,ha⟩ := ih u hu (min_le_right _ _)
      have huv : v - u ≤ δ := by
        rw [Nat.cast_succ,add_mul] at hk
        dsimp [u]
        rcases le_total v (k*δ) with h|h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
      obtain ⟨b,h0,hb'⟩ := step u v (min_le_left _ _) huv _ (bound u hu a ha)
      exact join_runs hu.1 (min_le_left _ _) ha h0 hb'
  obtain ⟨k,hk⟩ := exists_nat_gt (T/δ)
  exact reach k T (right_mem_Icc.mpr hT) ((div_lt_iff₀ hd).mp hk).le

end Extension

variable {T : ℝ} {a : ℝ → Fin m → ℝ} {x : Fin m → ℝ}

abbrev timeVol (T : ℝ) := (volume : Measure ℝ).restrict (Icc 0 T)

def powerField (p : ℕ) (a : ℝ → Fin m → ℝ) (z : ℝ × Space n) :=
  |field e (a z.1) z.2|^(2*p)

def cost (a : ℝ → Fin m → ℝ) (t : ℝ) := ‖grad e (a t)‖^2

include hb in
lemma spaceTime_int (ha : ContinuousOn a (Icc 0 T)) {G : ℝ → ℝ} (hG : Continuous G) :
    Integrable (fun z : ℝ × Space n => G (field e (a z.1) z.2))
      ((timeVol T).prod (domainMeasure Ω)) := by
  change Integrable _ ((volume.restrict (Icc 0 T)).prod
    (volume.restrict (Ω : Set (Space n))))
  rw [Measure.prod_restrict]
  apply IntegrableOn.mono_set _ (Set.prod_mono (Subset.refl (Icc 0 T))
    (subset_closure (s := (Ω : Set (Space n)))))
  apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hb.closure))
  apply hG.comp_continuousOn
  unfold field
  apply continuousOn_finsetSum
  intro j _
  exact ((continuous_apply j).comp_continuousOn
    (ha.comp continuous_fst.continuousOn (fun _ hz => hz.1))).mul
      ((e j).continuous.comp continuous_snd).continuousOn

lemma cost_int (ha : ContinuousOn a (Icc 0 T)) : Integrable (cost e a) (timeVol T) := by
  have hc : Continuous (fun y : Fin m → ℝ => ‖grad e y‖^2) := by unfold grad; fun_prop
  exact (hc.comp_continuousOn ha).integrableOn_compact isCompact_Icc

lemma integrate_le {g d w : ℝ → ℝ} {K : ℝ} (ht : 0 ≤ T)
    (hd : ∀ t ∈ Icc 0 T, HasDerivWithinAt g (d t) (Icc 0 T) t)
    (hw : Integrable w (timeVol T)) (hle : ∀ t ∈ Icc 0 T, d t / 2 + w t ≤ K) :
    g T / 2 + (∫ t, w t ∂timeVol T) ≤ g 0 / 2 + T*K := by
  have hi : Integrable (fun t => K - w t) (timeVol T) :=
    (integrable_const _).sub hw
  have h := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g := g) (g' := d) (φ := fun t => 2 * (K - w t)) ht
    (fun t ht' => (hd t ht').continuousWithinAt)
    (fun t ht' => ((hd t (Ioo_subset_Icc_self ht')).hasDerivAt
      (Icc_mem_nhds ht'.1 ht'.2)).hasDerivWithinAt)
    (hi.const_mul 2) (fun t ht' => by linarith [hle t (Ioo_subset_Icc_self ht')])
  rw [intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_const_mul,integral_sub (integrable_const K) hw,setIntegral_const,
    smul_eq_mul,Real.volume_real_Icc_of_le ht,sub_zero] at h
  unfold timeVol at *
  linarith

include hb in
lemma energy (h : Estimates p F c C) (ht : 0 ≤ T) (ha : Runs (rhs e F) x T a) :
    mass (a T) / 2 + (∫ t, cost e a t ∂timeVol T) +
      c * (∫ z, powerField e p a z ∂(timeVol T).prod (domainMeasure Ω)) ≤
      mass x / 2 + T * (C * (domainMeasure Ω).real univ) := by
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hc : ContinuousOn a (Icc 0 T) := fun t ht' => (ha.2 t ht').continuousWithinAt
  have hi : Integrable (powerField e p a) ((timeVol T).prod (domainMeasure Ω)) :=
    spaceTime_int hb e hc (continuous_id.abs.pow (2*p))
  let w := fun t => ∫ y, powerField e p a (t,y) ∂domainMeasure Ω
  have hw : Integrable w (timeVol T) := hi.integral_prod_left
  have hg := cost_int e hc
  have H := integrate_le (K := C * (domainMeasure Ω).real univ)
    (w := fun t => cost e a t + c * w t) ht
    (fun t ht' => mass_deriv (ha.2 t ht')) (hg.add (hw.const_mul c))
    (fun t _ => by
      dsimp [cost,w,powerField]
      linarith [dissipation hb e h (a t)])
  rw [integral_add hg (hw.const_mul c),integral_const_mul,ha.1] at H
  rw [integral_prod _ hi,add_assoc]
  exact H

lemma mass_nonneg (y : Fin m → ℝ) : 0 ≤ mass y := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_bound {R : ℝ} (hy : mass x ≤ R) : ‖x‖ ≤ Real.sqrt R := by
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  intro j
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((Finset.single_le_sum (f := fun i => (x i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hy)

include hb in
lemma mass_bound (h : Estimates p F c C) (ht : 0 ≤ T) (ha : Runs (rhs e F) x T a) :
    mass (a T) ≤ 2 * (mass x / 2 + T * (C * (domainMeasure Ω).real univ)) := by
  have hg : 0 ≤ ∫ t, cost e a t ∂timeVol T := integral_nonneg fun _ => sq_nonneg _
  have hu : 0 ≤ ∫ z, powerField e p a z ∂(timeVol T).prod (domainMeasure Ω) :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  linarith [energy hb e h ht ha, mul_nonneg h.1.le hu]

lemma reaction_bound {X : Type} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (h : Estimates p F c C) {B : ℝ}
    (hu : BoundedIntegral μ B (fun z => |u z|^(2*p)))
    (hi : Integrable (fun z => |F.eval (u z)| ^ dual p) μ) :
    (∫ z, |F.eval (u z)| ^ dual p ∂μ) ≤ C * (μ.real univ + B) := by
  have h1 := integrable_const (μ := μ) (1 : ℝ)
  have h2 : Integrable (fun z => C * (1 + |u z|^(2*p))) μ := (h1.add hu.1).const_mul C
  apply (integral_mono hi h2 (fun z => (h.2.2 (u z)).2)).trans
  rw [integral_const_mul,integral_add h1 hu.1,integral_const,smul_eq_mul,mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hu.2) h.2.1.le

lemma mass_eq_norm (he : Orthonormal ℝ (mode e)) (y : Fin m → ℝ) :
    mass y = ‖∑ j, y j • mode e j‖^2 := by
  have ho := he.comp (fun j : Fin m => j.val) Fin.val_injective
  rw [← real_inner_self_eq_norm_sq]
  simpa [mass,sq,Function.comp_def] using (ho.inner_sum y y Finset.univ).symm

theorem galerkin : Galerkin := by
  intro p hp F hd hl
  obtain ⟨c,C,h⟩ := growth p hp F hd hl
  refine ⟨c,C,h,?_⟩
  intro n Ω hb e he g T hT
  let : IsFiniteMeasure (domainMeasure Ω) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  let μ := (timeVol T).prod (domainMeasure Ω)
  let K := C * (domainMeasure Ω).real univ
  have hK : 0 ≤ K := mul_nonneg h.2.1.le measureReal_nonneg
  let D := ‖g‖^2 / 2 + T * K
  let B := max (max (2*D) D) (max (D/c) (C * (μ.real univ + D/c)))
  refine ⟨B,fun m => ?_⟩
  let x : Fin m → ℝ := fun j => ⟪g,mode e j⟫
  have hx : mass x ≤ ‖g‖^2 := by
    have ho := he.comp (fun j : Fin m => j.val) Fin.val_injective
    simpa only [mass,x,Function.comp_apply,Real.norm_eq_abs,sq_abs,real_inner_comm g]
      using ho.sum_inner_products_le (s := Finset.univ) g
  have hD (t : ℝ) (ht : t ≤ T) : mass x / 2 + t * K ≤ D :=
    add_le_add (by linarith) (mul_le_mul_of_nonneg_right ht hK)
  have hbnd (t : ℝ) (ht : t ∈ Icc 0 T) (b : ℝ → Fin m → ℝ)
      (hr : Runs (rhs e F) x t b) : mass (b t) ≤ 2*D :=
    (mass_bound hb e h ht.1 hr).trans (mul_le_mul_of_nonneg_left (hD t ht.2) (by norm_num))
  have hx' : mass x ≤ 2*D := by linarith [hD 0 hT.le]
  obtain ⟨a,ha⟩ := continue_ode (smooth_rhs hb e F) hT.le _ (norm_bound hx')
    (fun t ht b hr => norm_bound (hbnd t ht b hr))
  have hc : ContinuousOn a (Icc 0 T) := fun t ht => (ha.2 t ht).continuousWithinAt
  have hi : Integrable (powerField e p a) μ :=
    spaceTime_int hb e hc (continuous_id.abs.pow (2*p))
  have hg : 0 ≤ ∫ t, cost e a t ∂timeVol T := integral_nonneg fun _ => sq_nonneg _
  have hu : 0 ≤ ∫ z, powerField e p a z ∂μ :=
    integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  have hen : mass (a T) / 2 + (∫ t, cost e a t ∂timeVol T) +
      c * (∫ z, powerField e p a z ∂μ) ≤ D :=
    (energy hb e h hT.le ha).trans (hD T le_rfl)
  have hpw : BoundedIntegral μ (D/c) (powerField e p a) := by
    refine ⟨hi,(le_div_iff₀ h.1).mpr ?_⟩
    linarith [mass_nonneg (a T)]
  refine ⟨a,fun j => congrFun ha.1 j, ha.2, ?_, ?_, ⟨cost_int e hc,?_⟩,
    ⟨hi,hpw.2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩, ?_⟩
  · intro t ht
    refine ⟨_,mass_deriv (ha.2 t ht),?_⟩
    linarith [dissipation hb e h (a t)]
  · intro t ht
    have hr : Runs (rhs e F) x t a := ⟨ha.1,fun r hr =>
      (ha.2 r ⟨hr.1,hr.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2)⟩
    exact (hbnd t ht a hr).trans ((le_max_left _ _).trans (le_max_left _ _))
  · apply le_trans _ ((show D ≤ max (2*D) D from le_max_right _ _).trans (le_max_left _ _))
    change (∫ t, cost e a t ∂timeVol T) ≤ D
    linarith [mass_nonneg (a T),mul_nonneg h.1.le hu]
  · have hr := spaceTime_int hb e hc (F.continuous.abs.rpow_const
      (fun _ => Or.inr (dual_pos hp).le))
    exact ⟨hr,(reaction_bound μ (fun z => field e (a z.1) z.2) h hpw hr).trans
      ((le_max_right _ _).trans (le_max_right _ _))⟩

end FourVolumes.EQ01.PolynomialGalerkin
