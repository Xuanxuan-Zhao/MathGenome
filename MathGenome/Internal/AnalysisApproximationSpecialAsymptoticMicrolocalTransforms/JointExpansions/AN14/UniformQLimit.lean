import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.UniformQLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.D01_BASIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C02_GAUSS
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
open Filter Topology Complex Finset
namespace JointExpansions.AN14
open Specs (qExponent qPair qLower)

private lemma slopeCont : Continuous (dslope exp 0) := by
  rw [← continuousOn_univ, continuousOn_dslope (univ_mem)]
  exact ⟨continuous_exp.continuousOn, (hasDerivAt_exp 0).differentiableAt⟩

private lemma slopeEq (x : ℂ) : x * dslope exp 0 x = exp x - 1 := by
  simpa using sub_smul_dslope exp 0 x

private def rat (h : ℝ) (u v : ℂ) (k : ℕ) :=
  (1 - exp (-(h : ℂ) * (u + k))) / (1 - exp (-(h : ℂ) * (v + k)))

theorem qRatioBound : Specs.qRatioBound := by
  intro R d hd
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : ℂ) (|R|+|R|)).exists_bound_of_continuousOn
    slopeCont.continuousOn
  refine ⟨(|R|+|R|)*|B|, by positivity, ?_⟩
  intro h hh h1 u v hu hv hvd k
  let x := (h : ℂ) * (v + k)
  let y := (h : ℂ) * (v - u)
  have hx : h * (k + d) ≤ ‖exp x - 1‖ := by
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [norm_exp, norm_one]
    have he := Real.add_one_le_exp x.re
    have hle : h * (k + d) ≤ x.re := by
      simp [x]
      nlinarith
    linarith
  have nx := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hx)
  have hy : ‖y‖ ≤ h * (|R|+|R|) := by
    rw [show y = (h : ℂ) * (v - u) from rfl, norm_mul, norm_real, Real.norm_of_nonneg hh.le]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (hv.trans (le_abs_self R)) (hu.trans (le_abs_self R)))) hh.le
  have hy' : ‖exp y - 1‖ ≤ h * ((|R|+|R|)*|B|) := by
    rw [← slopeEq, norm_mul, ← mul_assoc]
    refine mul_le_mul hy ((hB y ?_).trans (le_abs_self B)) (norm_nonneg _) (by positivity)
    simpa using hy.trans (mul_le_of_le_one_left (by positivity) h1)
  have heq : rat h u v k = 1 - (exp y - 1) / (exp x - 1) := by
    have ee : -(h : ℂ) * (u + k) = y - x := by unfold y x; ring
    unfold rat
    rw [ee, neg_mul, exp_sub, exp_neg, show (h : ℂ) * (v + k) = x from rfl,
      show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by rw [sub_div, div_self (exp_ne_zero x), one_div]]
    field_simp [exp_ne_zero x, nx]
    ring
  change ‖rat h u v k‖ ≤ _
  rw [heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_div]
  apply add_le_add_right
  exact (div_le_div₀ (by positivity) hy' (by positivity) hx).trans_eq
    (mul_div_mul_left _ _ hh.ne')

private def coeff (h : ℝ) (p : GaussParam) (n : ℕ) :=
  (∏ k ∈ range n, rat h p.1 1 k) * ∏ k ∈ range n, rat h p.2.1 p.2.2 k

private lemma term_eq (h : ℝ) (p : GaussParam) (z : ℂ) (n : ℕ) :
    Specs.basicTerm (qPair (Real.exp (-h)) p) (qLower (Real.exp (-h)) p)
      (Real.exp (-h)) z n = coeff h p n * z^n := by
  have he (a : ℂ) (k : ℕ) :
      exp (-(h : ℂ) * (a + k)) = qExponent (Real.exp (-h)) a * (Real.exp (-h) : ℂ)^k := by
    simp only [qExponent, Real.log_exp, ofReal_neg, ofReal_exp, ← exp_nat_mul, ← exp_add]
    congr 1
    ring
  have e1 : qExponent (Real.exp (-h)) 1 = (Real.exp (-h) : ℂ) := by
    simp [qExponent, ofReal_exp]
  simp only [Specs.basicTerm, qPair, qLower, Fin.prod_univ_two, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, coeff, rat, he, e1, prod_div_distrib,
    Specs.qProd, div_mul_div_comm]
  norm_num

private lemma ordinary_eq (p : GaussParam) (n : ℕ) :
    gaussCoeff p.1 p.2.1 p.2.2 n =
    (∏ k ∈ range n, (p.1 + k : ℂ) / (1 + k)) *
    ∏ k ∈ range n, (p.2.1 + k : ℂ) / (p.2.2 + k) := by
  simp only [gaussCoeff, rising_eq_prod, prod_div_distrib, div_mul_div_comm,
    Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
  rw [mul_comm (∏ k ∈ range n, (p.2.2 + k : ℂ))]
  simp only [add_comm (1 : ℂ)]

private lemma poly {C d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    {N : ℕ} (hN : C ≤ N*d) (f : ℕ → ℂ) (hf : ∀ k : ℕ, ‖f k‖ ≤ 1 + C / (k+d))
    (n : ℕ) : ‖∏ k ∈ range n, f k‖ ≤ (n + 1 : ℝ)^N := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have aux : C / (n+d) ≤ (N : ℝ) * (1 / (n+1 : ℝ)) := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) hn]
      calc
        _ ≤ (N*d) * (n+1 : ℝ) := by gcongr
        _ = (N : ℝ) * (d*n+d) := by ring
        _ ≤ _ := by gcongr; exact mul_le_of_le_one_left (by positivity) hd1
    have hb := (hf n).trans ((add_le_add_right aux 1).trans
      (one_add_mul_le_pow (by linarith [one_div_pos.mpr hn]) N))
    rw [prod_range_succ, norm_mul, Nat.cast_succ]
    refine (mul_le_mul ih hb (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [← mul_pow, mul_add, mul_one, mul_one_div_cancel hn.ne']

theorem qCoeffGrowth : Specs.qCoeffGrowth := by
  intro K hK hp
  rcases K.eq_empty_or_nonempty with rfl | ne
  · exact ⟨0, by simp⟩
  obtain ⟨p₀,hm,hmin⟩ := hK.exists_isMinOn ne
    (f := fun p => p.2.2.re) (by fun_prop)
  let d := min p₀.2.2.re 1
  have hd : 0 < d := lt_min (hp p₀ hm) zero_lt_one
  have hd1 : d ≤ 1 := min_le_right _ _
  obtain ⟨R,hR⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨C,_,hC⟩ := qRatioBound (max R 1) d hd
  obtain ⟨N,hN⟩ := exists_nat_gt (C / d)
  have hN' := (div_lt_iff₀ hd).mp hN
  refine ⟨N+N, ?_⟩
  intro h hh h1 p hm' n
  have hb : ‖p‖ ≤ max R 1 := (hR p hm').trans (le_max_left _ _)
  simp only [Prod.norm_def, max_le_iff] at hb
  dsimp only
  rw [term_eq, one_pow, mul_one, coeff, norm_mul, pow_add]
  have hb1 := poly hd hd1 hN'.le (rat h p.1 1)
    (hC h hh h1 _ _ hb.1 (by rw [norm_one]; exact le_max_right _ _) (by simpa using hd1)) n
  have hb2 := poly hd hd1 hN'.le (rat h p.2.1 p.2.2)
    (hC h hh h1 _ _ hb.2.1 hb.2.2 ((min_le_left _ _).trans (hmin hm'))) n
  exact mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity)

private lemma lower_ne {v : ℂ} (hv : 0 < v.re) (k : ℕ) : v + k ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  simp at this
  linarith [(Nat.cast_nonneg (α := ℝ) k)]

variable {ι : Type} {l : Filter ι}

private lemma normFactor {h : ι → ℝ} (hh : Tendsto h l (𝓝 0))
    (hn : ∀ᶠ i in l, h i ≠ 0) {a : ι → ℂ} {u : ℂ} (ha : Tendsto a l (𝓝 u)) :
    Tendsto (fun i => (1 - exp (-(h i : ℂ) * a i)) / h i) l (𝓝 u) := by
  have ht : Tendsto (fun i => -(h i : ℂ) * a i) l (𝓝 0) := by
    simpa using (hh.ofReal.neg.mul ha)
  have hs : Tendsto (fun i => dslope exp 0 (-(h i : ℂ) * a i)) l (𝓝 1) := by
    simpa [Function.comp_def, dslope_same, Complex.deriv_exp] using
      (slopeCont.tendsto 0).comp ht
  rw [← mul_one u]
  apply (ha.mul hs).congr'
  filter_upwards [hn] with i hi
  apply (eq_div_iff (ofReal_ne_zero.mpr hi)).mpr
  linear_combination -slopeEq (-(h i : ℂ) * a i)

private lemma ratLim {h : ι → ℝ} (hh : Tendsto h l (𝓝 0))
    (hn : ∀ᶠ i in l, h i ≠ 0) {a b : ι → ℂ} {u v : ℂ} (ha : Tendsto a l (𝓝 u))
    (hb : Tendsto b l (𝓝 v)) (hv : 0 < v.re) (k : ℕ) :
    Tendsto (fun i => rat (h i) (a i) (b i) k) l (𝓝 ((u+k)/(v+k))) := by
  apply ((normFactor hh hn (ha.add_const (k : ℂ))).div
    (normFactor hh hn (hb.add_const (k : ℂ))) (lower_ne hv k)).congr'
  filter_upwards [hn] with i hi
  exact div_div_div_cancel_right₀ (ofReal_ne_zero.mpr hi) _ _

private lemma nearQ : ∀ᶠ q : ℝ in 𝓝[<] 1, 0 < q ∧ 0 < -Real.log q ∧ -Real.log q ≤ 1 := by
  have ht := (Real.continuousAt_log (one_ne_zero : (1:ℝ) ≠ 0)).continuousWithinAt
    (s := Set.Iio 1)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1)), ht (lt_mem_nhds
      (show (-1:ℝ) < Real.log 1 by simp))] with q hq hp hl
  exact ⟨hp, neg_pos.mpr (Real.log_neg hp hq), neg_le.mpr (le_of_lt hl)⟩

private lemma joint {q : ι → ℝ} (hq : Tendsto q l (𝓝[<] 1))
    {p : ι → GaussParam} {x : GaussParam} (hp : Tendsto p l (𝓝 x))
    (hx : 0 < x.2.2.re) (n : ℕ) :
    Tendsto (fun i => Specs.basicTerm (qPair (q i) (p i)) (qLower (q i) (p i)) (q i) 1 n)
      l (𝓝 (gaussCoeff x.1 x.2.1 x.2.2 n)) := by
  have ht : Tendsto (fun i => -Real.log (q i)) l (𝓝 0) := by
    simpa using ((hq.mono_right nhdsWithin_le_nhds).log one_ne_zero).neg
  have hn := (hq.eventually nearQ).mono fun i hi => hi.2.1.ne'
  rw [ordinary_eq]
  apply ((tendsto_finsetProd (range n) fun k _ =>
    ratLim ht hn hp.fst_nhds (tendsto_const_nhds (x := (1:ℂ))) (by simp) k).mul
    (tendsto_finsetProd (range n) fun k _ => ratLim ht hn hp.snd_nhds.fst_nhds hp.snd_nhds.snd_nhds hx k)).congr'
  filter_upwards [hq.eventually nearQ] with i hi
  simpa only [neg_neg, Real.exp_log hi.1, one_pow, mul_one, coeff] using
    (term_eq (-Real.log (q i)) (p i) 1 n).symm

private lemma ordinaryLim {p : ι → GaussParam} {x : GaussParam} (hp : Tendsto p l (𝓝 x))
    (hx : 0 < x.2.2.re) (n : ℕ) :
    Tendsto (fun i => gaussCoeff (p i).1 (p i).2.1 (p i).2.2 n)
      l (𝓝 (gaussCoeff x.1 x.2.1 x.2.2 n)) := by
  simp only [ordinary_eq]
  exact (tendsto_finsetProd (range n) fun k _ =>
    (hp.fst_nhds.add_const (k : ℂ)).div_const (1+k)).mul
    (tendsto_finsetProd (range n) fun k _ =>
    (hp.snd_nhds.fst_nhds.add_const (k : ℂ)).div
      (hp.snd_nhds.snd_nhds.add_const (k : ℂ)) (lower_ne hx k))

theorem qCoeffLimit : Specs.qCoeffLimit := by
  intro K hK hpos n
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hp : Tendsto Prod.snd ((𝓝[<] (1:ℝ)) ×ˢ 𝓝[K] x) (𝓝 x) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  exact ((ordinaryLim hp (hpos x hx) n).prodMk_nhds
    (joint tendsto_fst hp (hpos x hx) n)).mono_right (nhds_le_uniformity _)

set_option maxHeartbeats 800000 in
private lemma sumBound (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (n+1 : ℝ)^N * r^n) := by
  by_cases hz : r = 0
  · subst r
    rw [← summable_nat_add_iff 1]
    simp
  have hs := (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ)^N * r^n) 1).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (r := r) N
      (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr]))
  apply (hs.div_const r).congr
  intro n
  simp only [Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hz]

private lemma term_z (q : ℝ) (p : GaussParam) (z : ℂ) (n : ℕ) :
    Specs.basicTerm (qPair q p) (qLower q p) q z n =
    Specs.basicTerm (qPair q p) (qLower q p) q 1 n * z^n := by
  simp [Specs.basicTerm]

private abbrev Point := GaussParam × ℂ
private def ord (x : Point) (n : ℕ) :=
  gaussCoeff x.1.1 x.1.2.1 x.1.2.2 n * x.2^n

private lemma ordSum (x : Point) (hp : 0 < x.1.2.2.re) (hz : ‖x.2‖ < 1) :
    ∑' n, ord x n = gaussF x.1.1 x.1.2.1 x.1.2.2 x.2 :=
  (gaussF_disk _ _ _ _ (fun n e => lower_ne hp n (eq_neg_iff_add_eq_zero.mp e)) hz).tsum_eq

set_option maxHeartbeats 1000000 in
theorem uniformQLimit : Specs.uniformQLimit := by
  intro K hK hp r hr hr1
  let S := K ×ˢ Metric.closedBall (0 : ℂ) r
  have hs : IsCompact S := hK.prod (isCompact_closedBall _ _)
  have hz (x : Point) (hx : x ∈ S) : ‖x.2‖ ≤ r := by
    simpa using (Metric.mem_closedBall.mp hx.2)
  obtain ⟨N,hN⟩ := qCoeffGrowth K hK hp
  have hb : ∀ᶠ q : ℝ in 𝓝[<] 1, ∀ x ∈ S, ∀ n : ℕ,
      ‖Specs.basicTerm (qPair q x.1) (qLower q x.1) q 1 n‖ ≤ (n+1 : ℝ)^N := by
    filter_upwards [nearQ] with q hq x hx n
    simpa only [neg_neg, Real.exp_log hq.1] using
      hN (-Real.log q) hq.2.1 hq.2.2 x.1 hx.1 n
  have ho (x : Point) (hx : x ∈ S) (n : ℕ) : ‖ord x n‖ ≤ (n+1 : ℝ)^N * r^n := by
    rw [ord, norm_mul, norm_pow]
    refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (hz x hx) n)
      (by positivity) (by positivity)
    exact le_of_tendsto (joint (show Tendsto (fun q : ℝ => q) (𝓝[<] 1) (𝓝[<] 1) from tendsto_id)
      (tendsto_const_nhds (x := x.1)) (hp _ hx.1) n).norm
      (hb.mono fun q h => h x hx n)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).mp
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  let L := (𝓝[<] (1 : ℝ)) ×ˢ 𝓝[S] x
  have tq : Tendsto Prod.fst L (𝓝[<] 1) := tendsto_fst
  have tx : Tendsto Prod.snd L (𝓝[S] x) := tendsto_snd
  have tx' := tx.mono_right nhdsWithin_le_nhds
  have em : ∀ᶠ i in L, i.2 ∈ S := tx.eventually self_mem_nhdsWithin
  have t1 : Tendsto (fun i : ℝ × Point => gaussF i.2.1.1 i.2.1.2.1 i.2.1.2.2 i.2.2)
      L (𝓝 (∑' n, ord x n)) := by
    refine (tendsto_tsum_of_dominated_convergence (𝓕 := L) (g := ord x) (f := fun i : ℝ × Point => ord i.2)
      (sumBound N hr hr1) (fun n => (ordinaryLim tx'.fst_nhds (hp _ hx.1) n).mul
        (tx'.snd_nhds.pow n)) (em.mono fun i hi => ho i.2 hi)).congr' ?_
    exact em.mono fun i hi => ordSum i.2 (hp _ hi.1) ((hz _ hi).trans_lt hr1)
  refine (Tendsto.prodMk_nhds t1 ?_).mono_right (nhds_le_uniformity _)
  apply tendsto_tsum_of_dominated_convergence (𝓕 := L) (g := ord x) (f := fun i : ℝ × Point =>
    Specs.basicTerm (qPair i.1 i.2.1) (qLower i.1 i.2.1) i.1 i.2.2) (sumBound N hr hr1)
  · intro n
    simp only [ord]
    simp_rw [term_z _ _ (Prod.snd (Prod.snd _))]
    exact (joint tq tx'.fst_nhds (hp _ hx.1) n).mul (tx'.snd_nhds.pow n)
  · filter_upwards [tq.eventually hb, em] with i hi hi' n
    rw [term_z, norm_mul, norm_pow]
    exact mul_le_mul (hi _ hi' n) (pow_le_pow_left₀ (norm_nonneg _) (hz _ hi') n)
      (by positivity) (by positivity)

end JointExpansions.AN14
