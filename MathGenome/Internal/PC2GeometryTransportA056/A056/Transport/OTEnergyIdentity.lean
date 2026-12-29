import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Transport.OTEnergyIdentity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTMixtureEstimates
import MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTGaussianEntropy
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

noncomputable section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
namespace A056.OT.Mixture
open private pot from MathGenome.Internal.PC2GeometryTransportA056.A056.Transport.OTOUExistence
set_option maxHeartbeats 800000
variable {n : ℕ} {μ : ProbabilityMeasure (E n)} {κ t c C : ℝ}

private def Bnd (K : ℝ) (x : E n) := K * (1 + ‖x‖ ^ 2)
private def G (c : ℝ) (x : E n) := Real.exp (-c * ‖x‖ ^ 2)

private lemma intB {K : ℝ} (hK : 1 ≤ K) (hc : 0 < c) (m : ℕ) :
    Integrable (fun x : E n => Bnd K x ^ m * G c x) volume := by
  have hp : 0 < c / 2 := by positivity
  have hi : Integrable (G (n := n) (c/2)) volume :=
    (integrableOn_univ.mp (by
      rw [IntegrableOn, Measure.restrict_univ]
      exact ⟨by unfold G; fun_prop, by
        rw [hasFiniteIntegral_iff_ofReal (f := G (n := n) (c/2)) (ae_of_all _ fun x => (Real.exp_pos _).le)]
        exact (gaussianMass_bounds n hp).2⟩))
  let A := (K / (c/2)) ^ m * m.factorial * Real.exp (c/2)
  refine (hi.const_mul A).mono' (by unfold Bnd G; fun_prop) (ae_of_all _ fun x => ?_)
  have hk : 0 < K := by linarith
  unfold Bnd G
  rw [Real.norm_of_nonneg (by positivity)]
  let z := c/2 * (1 + ‖x‖ ^ 2)
  have hz : z ^ m ≤ Real.exp z * m.factorial :=
    (div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)).mp
      (Real.pow_div_factorial_le_exp z (by unfold z; positivity) m)
  rw [show K * (1 + ‖x‖ ^ 2) = K / (c/2) * z by unfold z; field_simp, mul_pow]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by positivity))
    (Real.exp_pos _).le).trans_eq ?_
  unfold A
  rw [mul_assoc _ (Real.exp (c/2)), ← Real.exp_add,
    show c/2 + -(c/2) * ‖x‖ ^ 2 = z + -c * ‖x‖ ^ 2 by unfold z; ring, Real.exp_add]
  ring

private def phi (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  Real.log (rho μ κ t x) + ouPotential κ x + 1

private def dt (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  deriv (fun s => rho μ κ s x) t

private structure Bounds (μ : ProbabilityMeasure (E n)) (κ t K c : ℝ) : Prop where
  one : ∀ x : E n, 1 ≤ Bnd K x
  r : ∀ x, ‖rho μ κ t x‖ ≤ Bnd K x * G c x
  d : ∀ x, ‖fderiv ℝ (rho μ κ t) x‖ ≤ Bnd K x * G c x
  time : ∀ x, ‖dt μ κ t x‖ ≤ Bnd K x * G c x
  log : ∀ x, ‖Real.log (rho μ κ t x)‖ ≤ Bnd K x
  pot : ∀ x : E n, ‖ouPotential κ x‖ ≤ Bnd K x
  p : ∀ x, ‖phi μ κ t x‖ ≤ Bnd K x
  v : ∀ x, ‖velocity μ κ t x‖ ≤ Bnd K x
  dv : ∀ x, ‖fderiv ℝ (velocity μ κ t) x‖ ≤ Bnd K x

private lemma bounds (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) :
    ∃ K c : ℝ, 1 ≤ K ∧ 0 < c ∧ ∀ᶠ s in 𝓝 t, 0 < s ∧ Bounds μ κ s K c := by
  obtain ⟨c,C,hc,hC,H⟩ := estimates μ h hk (t/2) (2*t) (by linarith) (by linarith)
  let K := 2*C + |Real.log c| + κ + 1
  have p := abs_nonneg (Real.log c)
  refine ⟨K,c,by unfold K; linarith,hc,?_⟩
  filter_upwards [Icc_mem_nhds (show t/2 < t by linarith) (show t < 2*t by linarith)]
    with s hs
  have ps : 0 < s := by linarith [hs.1]
  have hl : LipschitzWith ⟨C,hC.le⟩ (velocity μ κ s) :=
    lipschitzWith_iff_norm_sub_le.mpr fun x => (H s hs x).2.2.2.2
  have bk (x : E n) :
      2*C*(1+‖x‖^2) + |Real.log c| + κ*‖x‖^2/2 + 1 ≤ Bnd K x := by
    unfold Bnd K
    nlinarith [mul_nonneg p (sq_nonneg ‖x‖), mul_nonneg hk (sq_nonneg ‖x‖)]
  have small (x : E n) : C*(1+‖x‖^2) ≤ Bnd K x := by
    linarith [bk x, mul_nonneg hk (sq_nonneg ‖x‖), mul_nonneg hC.le (sq_nonneg ‖x‖)]
  have up (x : E n) := (H s hs x).2.1.trans
    (mul_le_mul_of_nonneg_right (small x) (Real.exp_pos _).le)
  have logb (x : E n) :
      ‖Real.log (rho μ κ s x)‖ ≤ C*(1+‖x‖^2) + |Real.log c| := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have a := Real.log_le_log (by positivity) (H s hs x).1
      rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at a
      linarith [neg_le_abs (Real.log c)]
    · have a := (H s hs x).2.1.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg hc.le (sq_nonneg ‖x‖)])))
      linarith [Real.log_le_sub_one_of_pos (rho_pos h hk ps x),
        norm_nonneg (fderiv ℝ (rho μ κ s) x), norm_nonneg (fderiv ℝ (fderiv ℝ (rho μ κ s)) x),
        abs_nonneg (deriv (fun u => rho μ κ u x) s)]
  have pv (x : E n) : ‖ouPotential κ x‖ = κ*‖x‖^2/2 := Real.norm_of_nonneg (by unfold ouPotential; positivity)
  refine ⟨ps, ?_⟩
  constructor
  · intro x
    linarith [bk x, mul_nonneg hk (sq_nonneg ‖x‖), mul_nonneg hC.le (sq_nonneg ‖x‖)]
  · intro x
    rw [Real.norm_of_nonneg (rho_pos h hk ps x).le]
    exact le_trans (by apply le_add_of_le_of_nonneg _ (abs_nonneg _); exact
      le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)) (up x)
  · intro x
    exact le_trans (by apply le_add_of_le_of_nonneg _ (abs_nonneg _); exact
      le_add_of_le_of_nonneg (le_add_of_nonneg_left (rho_pos h hk ps x).le) (by positivity)) (up x)
  · intro x
    rw [Real.norm_eq_abs]
    have := rho_pos h hk ps x
    exact le_trans (le_add_of_nonneg_left (by positivity)) (up x)
  · intro x
    linarith [logb x,bk x,mul_nonneg hk (sq_nonneg ‖x‖),mul_nonneg hC.le (sq_nonneg ‖x‖)]
  · intro x
    linarith [pv x,bk x,mul_nonneg hC.le (sq_nonneg ‖x‖)]
  · intro x
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [norm_one, pv]
    linarith [logb x,bk x,mul_nonneg hC.le (sq_nonneg ‖x‖)]
  · intro x
    refine (H s hs x).2.2.2.1.trans ?_
    linarith [bk x,mul_nonneg hk (sq_nonneg ‖x‖),
      mul_le_mul_of_nonneg_left (show 1 + ‖x‖ ≤ 2*(1+‖x‖^2) by nlinarith [sq_nonneg (‖x‖-1)]) hC.le]
  · intro x
    exact (norm_fderiv_le_of_lipschitz ℝ hl).trans
      (show C ≤ Bnd K x by linarith [small x,mul_nonneg hC.le (sq_nonneg ‖x‖)])

variable {K : ℝ}
private def ent (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (x : E n) :=
  rho μ κ t x * (Real.log (rho μ κ t x) + ouPotential κ x)

private lemma energy_eq (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t)
    (hK : 1 ≤ K) (hc : 0 < c) (b : Bounds μ κ t K c) :
    Integrable (ent μ κ t) volume ∧
    freeEnergy (ouPotential κ) (ouFlow κ t μ) = ((∫ x, ent μ κ t x) : ℝ) := by
  have hr := (rho_diff h κ t).continuous
  have hp := fun x => (rho_pos h hk ht x).le
  have aux (f : E n → ℝ) (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ Bnd K x) :
      Integrable (fun x => rho μ κ t x * f x) volume := by
    refine (intB hK hc 2).mono' (hr.measurable.mul hf).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul (b.r x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (b.r x))).trans_eq
      (by ring)
  have hl := aux _ hr.measurable.log b.log
  have hv := aux _ (pot κ).continuous.measurable b.pot
  have he : ent μ κ t = fun x => rho μ κ t x * Real.log (rho μ κ t x) +
      rho μ κ t x * ouPotential κ x := funext fun x => mul_add _ _ _
  have hd := density h hk ht
  have ha : (ouFlow κ t μ : Measure (E n)) ≪ volume := hd ▸ withDensity_absolutelyContinuous _ _
  have hm := hr.measurable.ennreal_ofReal
  have hf : ∀ᵐ x ∂volume, ENNReal.ofReal (rho μ κ t x) < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hpot : Integrable (ouPotential κ) (ouFlow κ t μ : Measure (E n)) := by
    rw [hd, integrable_withDensity_iff_integrable_smul' hm hf]
    simpa only [ENNReal.toReal_ofReal (hp _), smul_eq_mul] using hv
  rw [he]
  refine ⟨hl.add hv, ?_⟩
  unfold freeEnergy entropy entropyAgainst potentialIntegral
  rw [if_pos ha, integral_real hpot, hd, integral_withDensity_eq_integral_toReal_smul hm hf,
    MeasureTheory.integral_add hl hv, EReal.coe_add]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]
  congr 1
  refine Eq.trans (integral_congr_ae ?_) (integral_real hl)
  filter_upwards [Measure.rnDeriv_withDensity volume hm] with x hx
  unfold entropyDensity
  rw [hd, hx, ENNReal.toReal_ofReal (hp x)]

private lemma time_ent (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    HasDerivAt (fun s => ent μ κ s x) (phi μ κ t x * dt μ κ t x) t := by
  have hd : DifferentiableAt ℝ (fun s => rho μ κ s x) t :=
    ((smooth_rho h hk).differentiableOn (by simp) (t,x) ⟨ht,trivial⟩ |>.differentiableAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht,trivial⟩)).comp (f := fun s : ℝ => (s,x)) t
      (differentiableAt_id.prodMk (differentiableAt_const x))
  have hp := (rho_pos h hk ht x).ne'
  have H := hd.hasDerivAt.fun_mul ((hd.hasDerivAt.log hp).add_const (ouPotential κ x))
  convert! H using 1
  unfold phi dt
  field_simp
  <;> ring

private def J (μ : ProbabilityMeasure (E n)) (κ t : ℝ) (u x : E n) :=
  ⟪rho μ κ t x • velocity μ κ t x, u⟫

private lemma vdiffer (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) :
    Differentiable ℝ (velocity μ κ t) := by
  rw [funext (vel h hk ht)]
  intro x
  unfold drift
  exact ((differentiableAt_id.sub (mean_diff h hk ht x)).const_smul (ouVariance κ t)⁻¹).sub
    (differentiableAt_id.const_smul κ)

private lemma pdiffer (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) :
    Differentiable ℝ (phi μ κ t) := by
  intro x
  exact (((rho_diff h κ t x).log (rho_pos h hk ht x).ne').add
    ((pot κ).differentiable (by simp) x)).add_const _

private lemma dp (x u : E n) :
    fderiv ℝ (phi μ κ t) x u = -⟪velocity μ κ t x,u⟫ := by
  unfold phi velocity
  rw [inner_neg_left, neg_neg, inner_gradient_left, fderiv_add_const]

private lemma dj (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x u : E n) :
    fderiv ℝ (J μ κ t u) x u =
    ⟪fderiv ℝ (fun z => rho μ κ t z • velocity μ κ t z) x u,u⟫ := by
  unfold J
  rw [fderiv_inner_apply ℝ ((rho_diff h κ t x).fun_smul (vdiffer h hk ht x))
    (differentiableAt_const u)]
  simp

private lemma dt_sum (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t) (x : E n) :
    dt μ κ t x = -∑ i, fderiv ℝ (J μ κ t (EuclideanSpace.basisFun (Fin n) ℝ i)) x
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  simp only [dj h hk ht, EuclideanSpace.basisFun_apply]
  exact eq_neg_of_add_eq_zero_left (continuity_eq h hk ht x)

private lemma mder (f : E n → ℝ) (u : E n) :
    Measurable (fun x => fderiv ℝ f x u) :=
  (ContinuousLinearMap.measurable_apply u).comp (measurable_fderiv ℝ f)

private lemma component (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t)
    (hK : 1 ≤ K) (hc : 0 < c) (b : Bounds μ κ t K c) (u : E n) (hu : ‖u‖ = 1) :
    let f := phi μ κ t
    let g := J μ κ t u
    Integrable (fun x => f x * fderiv ℝ g x u) volume ∧
    Integrable (fun x => fderiv ℝ f x u * g x) volume ∧
    (∫ x, f x * fderiv ℝ g x u) = -(∫ x, fderiv ℝ f x u * g x) := by
  intro f g
  have df : Differentiable ℝ f := pdiffer h hk ht
  have dg : Differentiable ℝ g := fun x =>
    ((rho_diff h κ t x).fun_smul (vdiffer h hk ht x)).inner ℝ (differentiableAt_const u)
  have bg (x : E n) : ‖g x‖ ≤ Bnd K x ^ 2 * G c x := by
    unfold g J
    refine (norm_inner_le_norm ..).trans ?_
    rw [hu,mul_one,norm_smul]
    exact (mul_le_mul (b.r x) (b.v x) (norm_nonneg _) ((norm_nonneg _).trans (b.r x))).trans_eq
      (by ring)
  have bd (x : E n) : ‖fderiv ℝ g x u‖ ≤ 2 * (Bnd K x ^ 2 * G c x) := by
    unfold g
    rw [dj h hk ht, ((rho_diff h κ t x).hasFDerivAt.fun_smul
      (vdiffer h hk ht x).hasFDerivAt).fderiv]
    refine (norm_inner_le_norm ..).trans ?_
    rw [hu,mul_one,ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, two_mul]
    refine (norm_add_le ..).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      have a := (fderiv ℝ (velocity μ κ t) x).le_opNorm u
      rw [hu,mul_one] at a
      exact (mul_le_mul (b.r x) (a.trans (b.dv x)) (norm_nonneg _) ((norm_nonneg _).trans (b.r x))).trans_eq
        (by ring)
    · rw [norm_smul]
      have a := (fderiv ℝ (rho μ κ t) x).le_opNorm u
      rw [hu,mul_one] at a
      exact (mul_le_mul (a.trans (b.d x)) (b.v x) (norm_nonneg _) ((norm_nonneg _).trans (b.d x))).trans_eq
        (by ring)
  have aux (q : E n → ℝ) (hm : Measurable q) (hq : ∀ x, ‖q x‖ ≤ Bnd K x) :
      Integrable (fun x => q x * g x) volume := by
    refine (intB hK hc 3).mono' (hm.mul dg.continuous.measurable).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul (hq x) (bg x) (norm_nonneg _) (zero_le_one.trans (b.one x))).trans_eq (by ring)
  have i₁ := aux (fun x => fderiv ℝ f x u) (mder f u) (fun x => by
    unfold f
    rw [dp,norm_neg]
    exact (norm_inner_le_norm ..).trans (by rw [hu,mul_one]; exact b.v x))
  have i₂ : Integrable (fun x => f x * fderiv ℝ g x u) volume := by
    refine ((intB hK hc 3).const_mul 2).mono'
      (df.continuous.measurable.mul (mder g u)).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_mul]
    exact (mul_le_mul (b.p x) (bd x) (norm_nonneg _) (zero_le_one.trans (b.one x))).trans_eq (by ring)
  exact ⟨i₂,i₁,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable i₁ i₂
    (aux f df.continuous.measurable b.p) (fun x _ => df x) (fun x _ => dg x)⟩

private lemma dissipation (h : BoundedLaw μ) (hk : 0 ≤ κ) (ht : 0 < t)
    (hK : 1 ≤ K) (hc : 0 < c) (b : Bounds μ κ t K c) :
    let D := fun x => ‖velocity μ κ t x‖ ^ 2 * rho μ κ t x
    Integrable D volume ∧ Integrable (fun x => phi μ κ t x * dt μ κ t x) volume ∧
    (∫ x, phi μ κ t x * dt μ κ t x) = -(∫ x, D x) := by
  intro D
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  let L := fun i x => phi μ κ t x * fderiv ℝ (J μ κ t (e i)) x (e i)
  let R := fun i x => fderiv ℝ (phi μ κ t) x (e i) * J μ κ t (e i) x
  have a (i : Fin n) := component h hk ht hK hc b (e i) (e.norm_eq_one i)
  have il (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (L i) volume := (a i).1
  have ir (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (R i) volume := (a i).2.1
  have el : (fun x => phi μ κ t x * dt μ κ t x) = fun x => -∑ i, L i x := by
    funext x
    rw [dt_sum h hk ht, mul_neg, Finset.mul_sum]
  have er : D = fun x => -∑ i, R i x := by
    funext x
    have aux (i : Fin n) : R i x =
        -(⟪velocity μ κ t x,e i⟫ * ⟪e i,velocity μ κ t x⟫ * rho μ κ t x) := by
      unfold R J
      rw [dp,real_inner_smul_left,real_inner_comm (e i)]
      ring
    simp_rw [aux]
    rw [Finset.sum_neg_distrib, neg_neg, ← Finset.sum_mul, e.sum_inner_mul_inner,
      real_inner_self_eq_norm_sq]
  rw [el,er]
  refine ⟨(integrable_finsetSum _ ir).neg,(integrable_finsetSum _ il).neg,?_⟩
  rw [integral_neg, integral_neg, integral_finsetSum _ il, integral_finsetSum _ ir]
  have hi (i : Fin n) : (∫ x, L i x) = -(∫ x, R i x) := (a i).2.2
  simp_rw [hi, Finset.sum_neg_distrib]

theorem energyIdentity : EnergyIdentity := by
  intro n μ h κ t hk ht F D
  obtain ⟨K,c,hK,hc,H⟩ := bounds h hk ht
  have b := H.self_of_nhds.2
  have he := energy_eq h hk ht hK hc b
  have hd := dissipation h hk ht hK hc b
  have eqD : D = fun x => ‖velocity μ κ t x‖ ^ 2 * rho μ κ t x := by
    funext x
    simp [D,velocity]
  have ef : F t = ((∫ x, ent μ κ t x) : ℝ) := he.2
  rw [eqD]
  refine ⟨by rw [ef]; simp,by rw [ef]; simp,hd.1,?_⟩
  rw [← hd.2.2]
  obtain ⟨s,hs,ho,hts⟩ := mem_nhds_iff.mp H
  have der := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u => ent μ κ u) (F' := fun u x => phi μ κ u x * dt μ κ u x)
    (ho.mem_nhds hts)
    (H.mono fun u hu => (energy_eq h hk hu.1 hK hc hu.2).1.aestronglyMeasurable)
    he.1 hd.2.1.aestronglyMeasurable
    (ae_of_all _ fun x u hu => by
      have bu : Bounds μ κ u K c := (hs hu).2
      rw [norm_mul]
      exact (mul_le_mul (bu.p x) (bu.time x) (norm_nonneg _)
        (zero_le_one.trans (bu.one x))).trans_eq (by ring))
    (intB hK hc 2)
    (ae_of_all _ fun x u hu => time_ent h hk (hs hu).1 x)
  apply der.2.congr_of_eventuallyEq
  filter_upwards [H] with u hu
  unfold F
  rw [(energy_eq h hk hu.1 hK hc hu.2).2, EReal.toReal_coe]

end A056.OT.Mixture
