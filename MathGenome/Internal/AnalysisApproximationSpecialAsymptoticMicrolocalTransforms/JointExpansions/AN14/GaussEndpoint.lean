import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GaussEndpoint
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.EulerGaussIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.ParameterIdentity
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C01_STIRLING
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Batteries.Tactic.OpenPrivate

noncomputable section
open Complex Filter Set Metric Topology
namespace JointExpansions.AN14
open private diff_rising ordinary_coeff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.GaussSeries

namespace Endpoint
abbrev P := ℂ × ℂ × ℂ
def gap (p : P) := p.2.2 - p.1 - p.2.1
def term (n : ℕ) (p : P) := gaussCoeff p.1 p.2.1 p.2.2 n
def pref (p : P) := Gamma p.2.2 * (Gamma p.1)⁻¹ * (Gamma p.2.1)⁻¹

lemma diff (n : ℕ) (p : P) (hc : allowed p.2.2) : DifferentiableAt ℂ (term n) p := by
  have h : rising p.2.2 n ≠ 0 := by
    rw [rising_eq_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => mt eq_neg_of_add_eq_zero_left (hc i)
  have d := diff_rising n
  have da : DifferentiableAt ℂ (fun q : P => rising q.1 n) p :=
    (d.comp (show Differentiable ℂ (fun q : P => q.1) by fun_prop)) p
  have db : DifferentiableAt ℂ (fun q : P => rising q.2.1 n) p :=
    (d.comp (show Differentiable ℂ (fun q : P => q.2.1) by fun_prop)) p
  have dc : DifferentiableAt ℂ (fun q : P => rising q.2.2 n) p :=
    (d.comp (show Differentiable ℂ (fun q : P => q.2.2) by fun_prop)) p
  have dd : DifferentiableAt ℂ (fun q : P => rising q.2.2 n * n.factorial) p :=
    dc.mul (differentiableAt_const _)
  have nz : rising p.2.2 n * n.factorial ≠ 0 := mul_ne_zero h (by exact_mod_cast Nat.factorial_ne_zero n)
  unfold term gaussCoeff
  simp only [div_eq_mul_inv]
  exact (da.mul db).mul (dd.inv (by exact nz))

lemma rise (a : ℂ) (n : ℕ) (h : ‖a‖ < n) :
    rising a n = Gamma (n+a) / Gamma a := by
  by_cases ha : allowed a
  · rw [rising_gamma a ha, add_comm]
  unfold allowed at ha
  push Not at ha
  obtain ⟨m,rfl⟩ := ha
  simp only [norm_neg, norm_natCast] at h
  rw [rising_terminate m n (by exact_mod_cast h), Gamma_neg_nat_eq_zero, div_zero]

lemma formula (p : P) (n : ℕ) (ha : ‖p.1‖ < n) (hb : ‖p.2.1‖ < n)
    (hc : ‖p.2.2‖ < n) :
    term n p = pref p * (Gamma (n+p.1) / Gamma (n+p.2.2)) *
      (Gamma (n+p.2.1) / Gamma (n+1)) := by
  unfold term gaussCoeff pref
  rw [rise _ _ ha, rise _ _ hb, rise _ _ hc, Gamma_nat_eq_factorial]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

lemma ratios (A : Set ℂ) (h : IsCompact A) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ A, ∀ b ∈ A,
      ‖Gamma (n+a) / Gamma (n+b)‖ ≤ (n : ℝ) ^ (a-b).re * 2 := by
  obtain ⟨C,R,_,_,he⟩ := gammaRatioSector (Real.pi/2) (by positivity)
    (by linarith [Real.pi_pos]) A A h h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R),
    eventually_gt_atTop 0] with n hn hr hn0
  intro a ha b hb
  obtain ⟨e,he,eq⟩ := he n (by simpa using hr) (by simp; linarith [Real.pi_pos]) a ha b hb
  rw [eq, norm_mul, norm_natCast_cpow_of_pos hn0]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  rw [norm_natCast] at he
  linarith [he.trans ((div_le_one (by positivity : (0:ℝ) < n)).mpr hn)]

lemma pref_cont (p : P) (hc : allowed p.2.2) : ContinuousAt pref p := by
  have H := differentiable_one_div_Gamma.continuous
  unfold pref
  refine ContinuousAt.mul (ContinuousAt.mul ?_ ?_) ?_
  · exact (continuousAt_Gamma _ hc).comp (f := fun q : P => q.2.2) (by fun_prop)
  · exact (H.comp (show Continuous (fun q : P => q.1) by fun_prop)).continuousAt
  · exact (H.comp (show Continuous (fun q : P => q.2.1) by fun_prop)).continuousAt

end Endpoint
open Endpoint

theorem gaussEndpoint_normal : Specs.gaussEndpoint_normal := by
  intro K hK hs
  rcases K.eq_empty_or_nonempty with rfl | hn
  · exact ⟨fun _ => 0, summable_zero, by simp⟩
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn hn
    (show ContinuousOn (fun p => (gap p).re) K by unfold gap; fun_prop)
  have hpos : 0 < (gap x).re := (hs x hx).2
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := pref)
    (fun p hp => (pref_cont p (hs p hp).1).continuousWithinAt)
  have hm := (norm_nonneg _).trans (hM x hx)
  let A := (Prod.fst '' K) ∪ ((fun p : P => p.2.1) '' K) ∪
    ((fun p : P => p.2.2) '' K) ∪ {1}
  have hA : IsCompact A := (((hK.image continuous_fst).union
    (hK.image continuous_snd.fst)).union (hK.image continuous_snd.snd)).union isCompact_singleton
  obtain ⟨B,hB⟩ := hA.exists_bound_of_continuousOn continuousOn_id
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g (n : ℕ) : C(K, ℂ) := ⟨fun p => term n p, continuous_iff_continuousAt.mpr
    fun p => (diff n p (hs _ p.property).1).continuousAt.comp continuous_subtype_val.continuousAt⟩
  refine ⟨fun n => ‖g n‖, ?_, fun n p hp => (g n).norm_coe_le_norm ⟨p,hp⟩⟩
  have hv : Summable (fun n : ℕ => (n : ℝ) ^ (-1 - (gap x).re)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  apply Summable.of_norm_bounded_eventually (hv.mul_left (M * 4))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ratios A hA, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop B),
    eventually_gt_atTop 0] with n hr hnb hn0
  simp only [Real.norm_of_nonneg (norm_nonneg _)]
  apply ((g n).norm_le (by positivity)).mpr
  rintro ⟨p,hp⟩
  have ha : p.1 ∈ A := .inl (.inl (.inl ⟨p,hp,rfl⟩))
  have hb : p.2.1 ∈ A := .inl (.inl (.inr ⟨p,hp,rfl⟩))
  have hc : p.2.2 ∈ A := .inl (.inr ⟨p,hp,rfl⟩)
  change ‖term n p‖ ≤ _
  rw [formula p n ((hB _ ha).trans_lt hnb) ((hB _ hb).trans_lt hnb)
    ((hB _ hc).trans_lt hnb), norm_mul, norm_mul]
  calc
    _ ≤ M * ((n : ℝ) ^ (p.1-p.2.2).re * 2) * ((n : ℝ) ^ (p.2.1-1).re * 2) := by
      gcongr
      · exact hM p hp
      · exact hr _ ha _ hc
      · exact hr _ hb _ (.inr rfl)
    _ = M * 4 * (n : ℝ) ^ ((p.1-p.2.2).re + (p.2.1-1).re) := by
      rw [Real.rpow_add (by positivity : (0 : ℝ) < n)]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn0)
      have h : (gap x).re ≤ (gap p).re := hmin hp
      simp only [gap, sub_re, one_re] at *
      linarith

namespace Endpoint

def S (p : P) := ∑' n, term n p

lemma sum_eq (a b c : ℂ) : gaussSeries a b c 1 = S (a,b,c) := by
  unfold gaussSeries ordinaryHypergeometric FormalMultilinearSeries.sum S
  apply tsum_congr
  intro n
  simp [ordinary_coeff, term]

lemma summ (a b c : ℂ) (hc : allowed c) (hg : 0 < (c-a-b).re) :
    Summable (gaussCoeff a b c) := by
  obtain ⟨v,hv,h⟩ := gaussEndpoint_normal {(a,b,c)} isCompact_singleton
    (by simpa using And.intro hc hg)
  exact hv.of_norm_bounded fun n => h n _ (mem_singleton _)

lemma limit (a b c : ℂ) (hc : allowed c) (hg : 0 < (c-a-b).re) :
    Tendsto (fun x : ℝ => gaussF a b c x) (𝓝[<] 1) (𝓝 (S (a,b,c))) := by
  have near : ∀ᶠ x : ℝ in 𝓝[<] 1, ‖(x : ℂ)‖ < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with x hx hx0
    rw [norm_real, Real.norm_of_nonneg (le_of_lt hx0)]
    exact hx
  have H := tendsto_tsum_of_dominated_convergence
    (f := fun x : ℝ => fun n => gaussCoeff a b c n * (x : ℂ)^n)
    (g := gaussCoeff a b c) (𝓕 := 𝓝[<] 1) (summ a b c hc hg).norm
    (fun n => by
      simpa using (tendsto_const_nhds (x := gaussCoeff a b c n)).mul
        ((continuous_ofReal.tendsto (1:ℝ)).mono_left
          (nhdsWithin_le_nhds (s := Iio 1)) |>.pow n))
    (by
      filter_upwards [near] with x hx n
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx.le))
  apply H.congr'
  filter_upwards [near] with x hx
  exact (gaussF_disk a b c x hc hx).tsum_eq

def U : Set P := {p | 0 < (gap p).re}
def L (_ : ℕ) : P →L[ℂ] ℂ :=
  (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
def D := parameterRegion U L (fun n => -(n : ℂ))

lemma ou : IsOpen U := isOpen_lt continuous_const (by unfold gap; fun_prop)

lemma lf : LocallyFinite fun n : ℕ => {p | L n p = -(n : ℂ)} := by
  intro p
  obtain ⟨m,hm⟩ := exists_nat_gt ‖p.2.2‖
  refine ⟨{q : P | ‖q.2.2‖ < m}, (isOpen_lt (by fun_prop) continuous_const).mem_nhds hm,
    (finite_Iio m).subset ?_⟩
  rintro n ⟨q,hq,hq'⟩
  change q.2.2 = -(n : ℂ) at hq
  change ‖q.2.2‖ < m at hq'
  simpa [hq] using hq'

lemma od : IsOpen D := by
  have h := lf.isClosed_iUnion fun i => isClosed_eq (L i).continuous continuous_const
  have e : D = U \ ⋃ i, {x | L i x = -(i : ℂ)} := by ext; simp [D, parameterRegion]
  rw [e]
  exact ou.sdiff h

lemma ds : DifferentiableOn ℂ S D := by
  intro p hp
  obtain ⟨R,hR,sub⟩ := nhds_basis_closedBall.mem_iff.mp (od.mem_nhds hp)
  obtain ⟨v,hv,h⟩ := gaussEndpoint_normal _ (isCompact_closedBall p R)
    (fun q hq => ⟨(sub hq).2, (sub hq).1⟩)
  let r := R/2
  have hr : 0 < r := half_pos hR
  have sm (x : P) (hx : x ∈ ball p r) : ball x r ⊆ closedBall p R := by
    apply Subset.trans _ ball_subset_closedBall
    apply ball_subset_ball'
    have := mem_ball.mp hx
    unfold r at *
    linarith
  have d (n : ℕ) (x : P) (hx : x ∈ ball p r) : DifferentiableAt ℂ (term n) x :=
    diff n x (sub (sm x hx (mem_ball_self hr))).2
  have bound (n : ℕ) (x : P) (hx : x ∈ ball p r) :
      ‖fderiv ℂ (term n) x‖ ≤ (v n + v n) / r := by
    apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ hr
    · exact fun y hy => (diff n y (sub (sm x hx hy)).2).differentiableWithinAt
    · intro y hy
      rw [mem_closedBall, dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add (h n y (sm x hx hy))
        (h n x (sm x hx (mem_ball_self hr))))
  have hs : Summable (fun n => term n p) := summ _ _ _ hp.2 hp.1
  exact (hasFDerivAt_tsum_of_isPreconnected (f := term) (f' := fun n => fderiv ℂ (term n))
    ((hv.add hv).div_const r) isOpen_ball (convex_ball p r).isPreconnected
    (fun n x hx => (d n x hx).hasFDerivAt) bound (mem_ball_self hr) hs
    (mem_ball_self hr)).differentiableAt.differentiableWithinAt

def value (p : P) := Gamma p.2.2 * Gamma (gap p) /
  (Gamma (p.2.2-p.1) * Gamma (p.2.2-p.2.1))

lemma dv : DifferentiableOn ℂ value D := by
  intro p hp
  have dc : DifferentiableAt ℂ (fun q : P => Gamma q.2.2) p :=
    (differentiableAt_Gamma p.2.2 hp.2).comp p
      (show DifferentiableAt ℂ (fun q : P => q.2.2) p by fun_prop)
  have dg : DifferentiableAt ℂ (fun q => Gamma (gap q)) p :=
    (differentiableAt_Gamma (gap p) (EulerIntegral.posAllowed hp.1)).comp p
      (show DifferentiableAt ℂ gap p by unfold gap; fun_prop)
  have di := differentiable_one_div_Gamma
  unfold value
  simp only [div_eq_mul_inv, mul_inv_rev]
  exact ((dc.mul dg).mul (((di.comp
    (show Differentiable ℂ (fun q : P => q.2.2-q.2.1) by fun_prop)) p).mul
    ((di.comp (show Differentiable ℂ (fun q : P => q.2.2-q.1) by fun_prop)) p))).differentiableWithinAt

lemma cv : Convex ℝ U := by
  intro p hp q hq a b ha hb hab
  change 0 < (gap p).re at hp
  change 0 < (gap q).re at hq
  change 0 < (gap (a • p + b • q)).re
  have e : gap (a • p + b • q) = a • gap p + b • gap q := by
    simp [gap, smul_sub]
    abel
  rw [e, add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]
  rcases ha.eq_or_lt with he|he
  · have : b = 1 := by linarith
    simpa [← he, this] using hq
  · exact add_pos_of_pos_of_nonneg (mul_pos he hp) (mul_nonneg hb hq.le)

lemma eval : EqOn S value D := by
  let V := U ∩ ({p : P | 0 < p.2.1.re} ∩ {p : P | p.2.1.re < p.2.2.re})
  refine (parameterIdentity U L (fun n => -(n : ℂ)) ou cv lf).2 S value ds dv V ?_ ?_ ?_ ?_
  · exact ou.inter ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) (by fun_prop)))
  · exact ⟨(0,1,2), by norm_num [V, U, gap]⟩
  · exact fun p hp => ⟨hp.1, EulerIntegral.posAllowed (hp.2.1.trans hp.2.2)⟩
  · rintro ⟨a,b,c⟩ ⟨hg,hb,hc⟩
    exact tendsto_nhds_unique (limit a b c (EulerIntegral.posAllowed (hb.trans hc)) hg)
      (gaussF_euler_limit a b c hb hc hg)

end Endpoint

theorem gaussEndpoint : Specs.gaussEndpoint := by
  intro a b c hc hg
  rw [sum_eq]
  have h := summ a b c hc hg
  exact ⟨h.norm, h.hasSum, limit a b c hc hg, Endpoint.eval
    (show (a,b,c) ∈ D from ⟨hg,hc⟩)⟩

end JointExpansions.AN14
