import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.JacobiTheta
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_JACOBI_ELLIPTIC
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN14.C04_THETA_PRODUCT
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch22.EntireEllipticConstant

noncomputable section
open Complex Filter Set D12Complex.Ch22 D12Complex.TorusSurface
open Specs.D12Complex.Ch22.WeierstrassSeries (weierstrassP)
open Specs.D12Complex.Ch22.HalfPeriodValues (branchValue halfPeriod)
open Specs.JointExpansions.AN14.Legendre
open scoped Real Topology Classical
namespace JointExpansions.AN14
namespace ThetaBridge

lemma shift (x d : ℂ) : Tendsto (fun z => z + d) (𝓝[≠] x) (𝓝[≠] (x+d)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨(continuousAt_id.add continuousAt_const).continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact fun e => hz (add_right_cancel e)

lemma compareSquares {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v/u).im)
    {f Q r : ℂ → ℂ} (hf : Meromorphic f) (hq : Meromorphic Q)
    (hp : Periodic u v f) (h₁ : Function.Periodic (Q^2) u)
    (h₂ : Function.Periodic (Q^2) v)
    (ho : ∀ z, meromorphicOrderAt f z = meromorphicOrderAt (Q^2) z ∧
      meromorphicOrderAt (Q^2) z ≠ ⊤)
    (hr : Meromorphic r) (hs : ∀ z, r^2 =ᶠ[𝓝[≠] z] f)
    {a : ℂ} (ha : AnalyticAt ℂ r a) (hb : AnalyticAt ℂ Q a)
    (ha' : r a = 1) (hb' : Q a = 1) :
    ∀ z, r =ᶠ[𝓝[≠] z] Q := by
  let F := f / Q^2
  let G := toMeromorphicNFOn F univ
  have hm : MeromorphicOn F univ := fun z _ => (hf z).div ((hq z).pow 2)
  have he (z : ℂ) : G =ᶠ[𝓝[≠] z] F := hm.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ z)
  have hg (z : ℂ) : AnalyticAt ℂ G z := by
    apply (meromorphicNFOn_toMeromorphicNFOn F univ (mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
    rw [meromorphicOrderAt_congr (he z), show F = f / Q^2 from rfl,
      meromorphicOrderAt_div (hf z) ((hq z).pow 2), (ho z).1]
    lift meromorphicOrderAt (Q^2) z to ℤ using (ho z).2 with n
    simp
  have pg : Periodic u v G := by
    intro z d hd
    have pd : Function.Periodic (Q^2) d := by
      obtain ⟨i,j,rfl⟩ := (LatticeGeometry.mem_lattice _ _ _).mp hd
      simpa [zsmul_eq_mul] using (h₁.zsmul i).add_period (h₂.zsmul j)
    apply EventuallyEq.eq_of_nhds (x := z) (f := fun x => G (x+d)) (g := G)
    apply (((hg (z+d)).continuousAt.comp (f := fun x : ℂ => x+d) (continuousAt_id.add continuousAt_const)).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      (hg z).continuousAt).mp
    filter_upwards [(shift z d).eventually (he (z+d)), he z] with x h k
    change G (x+d) = G x
    change G (x+d) = F (x+d) at h
    rw [h, k, show F = f / Q^2 from rfl, Pi.div_apply, Pi.div_apply, hp x d hd, pd x]
  obtain ⟨c,hc⟩ := EntireEllipticConstant.entire_elliptic_constant u v hu hv G
    ⟨isOpen_univ, fun z _ => (hg z).differentiableAt⟩ pg
  have eq (z : ℂ) : r^2 =ᶠ[𝓝[≠] z] fun x => c * Q x ^ 2 := by
    filter_upwards [he z, hs z, (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      ((hq z).pow 2)).mp (ho z).2] with x hx hy hn
    rw [hy, ← hc x, hx]
    exact (div_mul_cancel₀ _ hn).symm
  have ec := ((ha.continuousAt.pow 2).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (continuousAt_const.mul (hb.continuousAt.pow 2))).mp (eq a)
  have cc : c = 1 := by simpa [ha', hb'] using ec.eq_of_nhds.symm
  subst c
  have ht : meromorphicOrderAt (r - Q) a = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    have hn : (r + Q) a ≠ 0 := by simp [ha', hb', one_add_one_eq_two]
    filter_upwards [eq a, ((ha.continuousAt.add hb.continuousAt).eventually_ne hn).filter_mono
      nhdsWithin_le_nhds] with x hx hy
    apply sub_eq_zero.mpr
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (show r x ^ 2 = Q x ^ 2 by simpa using hx)).resolve_right
      (fun e => hy (by simp [e]))
  intro z
  have hh : MeromorphicOn (r-Q) univ := fun x _ => (hr x).sub (hq x)
  exact (meromorphicOrderAt_eq_top_iff.mp (hh.meromorphicOrderAt_eq_top_of_isPreconnected
    isPreconnected_univ (mem_univ a) (mem_univ z) ht)).mono fun _ h => sub_eq_zero.mp h

lemma evenNonzero {τ c : ℂ} {f : ℂ → ℂ} (h : Specs.simpleClass τ c f)
    (e : ∀ z, f (-z) = f z) : f 0 ≠ 0 := by
  intro hz
  have he := deriv_comp_neg f 0
  rw [funext e, neg_zero] at he
  exact (h 0).2 hz (by linear_combination he / 2)

open scoped ComplexOrder in
lemma constants {τ : ℂ} (h : 0 < τ.im) (h' : τ.re = 0) :
    0 < theta2 τ 0 ∧ 0 < theta3 τ 0 ∧ 0 < theta4 τ 0 := by
  obtain ⟨_,h₂,h₃,h₄⟩ := thetaProductTheorem.2.2.2.2.2 τ h
  have q : 0 ≤ nome τ := by
    rw [nome, ← re_add_im (π * I * τ)]
    rw [show (↑π * I * τ).im = 0 by simp [h'], ofReal_zero, zero_mul, add_zero, ← ofReal_exp]
    exact Complex.zero_le_real.mpr (Real.exp_pos _).le
  have p (n : ℕ) (hn : n ≠ 0) : 0 ≤ 1 - nome τ ^ n := by
    apply sub_nonneg.mpr
    exact pow_le_one₀ q (by
      have a := nome_small h
      rw [Complex.le_def]
      exact ⟨(re_le_norm _).trans a.le, (Complex.nonneg_iff.mp q).2.symm⟩)
  refine ⟨lt_of_le_of_ne ?_ (evenNonzero h₂ (fun z => (theta_parity τ h z).2.1)).symm,
    lt_of_le_of_ne ?_ (evenNonzero h₃ (fun z => (theta_parity τ h z).2.2.1)).symm,
    lt_of_le_of_ne ?_ (evenNonzero h₄ (fun z => (theta_parity τ h z).2.2.2)).symm⟩
  · rw [theta2, zero_add, (theta1Product h).2, Complex.sin_pi_div_two, mul_one]
    have e : thetaX (π / 2) = -1 := by
      rw [thetaX, show 2 * I * (π / 2) = π * I by ring, exp_pi_mul_I]
    have qq : 0 ≤ quarterNome τ := by
      rw [quarterNome, ← re_add_im (π * I * τ / 4)]
      rw [show (↑π * I * τ / 4).im = 0 by simp [h'], ofReal_zero, zero_mul, add_zero, ← ofReal_exp]
      exact Complex.zero_le_real.mpr (Real.exp_pos _).le
    refine mul_nonneg (mul_nonneg (by norm_num) qq) (tprod_nonneg fun n => ?_)
    simp only [sineFactor, e, inv_neg, inv_one, mul_neg_one, sub_neg_eq_add]
    have b := add_nonneg (zero_le_one' ℂ) (pow_nonneg q (2*n+2))
    exact mul_nonneg (mul_nonneg (p _ (by omega)) b) b
  · apply HasProd.nonneg _ ((theta3Product h).hasProd (mem_univ 0))
    intro n
    simp only [tripleFactor, thetaX, mul_zero, exp_zero, inv_one, mul_one]
    have b := add_nonneg (zero_le_one' ℂ) (pow_nonneg q (2*n+1))
    exact mul_nonneg (mul_nonneg (p _ (by omega)) b) b
  · rw [theta4, zero_add]
    apply HasProd.nonneg _ ((theta3Product h).hasProd (mem_univ _))
    intro n
    have e : thetaX (π / 2) = -1 := by
      rw [thetaX, show 2 * I * (π / 2) = π * I by ring, exp_pi_mul_I]
    simp only [tripleFactor, e, inv_neg, inv_one, mul_neg_one, ← sub_eq_add_neg]
    exact mul_nonneg (mul_nonneg (p _ (by omega)) (p _ (by omega))) (p _ (by omega))

lemma scaledOrder {u v c : ℂ} (hu : u ≠ 0)
    {f : ℂ → ℂ} (hd : Differentiable ℂ f)
    (hc : Specs.simpleClass (v/u) (π / u * c) f) (z : ℂ) :
    meromorphicOrderAt (fun x => f (π / u * x)) z =
      if projection u v z = projection u v c then 1 else 0 := by
  let k : ℂ := π / u
  have hk : k ≠ 0 := div_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero) hu
  have he : f (k*z) = 0 ↔ projection u v z = projection u v c := by
    rw [(hc _).1, projection_eq_iff, LatticeGeometry.mem_lattice]
    have e₁ : k*u = π := div_mul_cancel₀ _ hu
    have e₂ : k*v = π * (v/u) := by unfold k; ring
    constructor
    · rintro ⟨i,j,he⟩
      refine ⟨i,j,mul_left_cancel₀ hk ?_⟩
      change k*z = k*c + _ + _ at he
      linear_combination -he + i * e₁ + j * e₂
    · rintro ⟨i,j,he⟩
      refine ⟨i,j,?_⟩
      change k*z = k*c + _ + _
      linear_combination -k * he + i * e₁ + j * e₂
  have ha : AnalyticAt ℂ (fun x => f (k*x)) z :=
    (hd.analyticAt _).comp (analyticAt_const.mul analyticAt_id)
  rw [ha.meromorphicOrderAt_eq]
  split
  next h =>
    have h₁ := he.mpr h
    have h₂ := (hc _).2 h₁
    have h₃ := (hd _).hasDerivAt.comp z ((hasDerivAt_id' z).const_mul k)
    rw [ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h₁
      (by simpa [Function.comp_def] using h₃.deriv.symm ▸ (show deriv f (k*z) * (k*1) ≠ 0 by
        exact mul_ne_zero h₂ (mul_ne_zero hk one_ne_zero)))]
    simp
  next h => rw [ha.analyticOrderAt_eq_zero.mpr (mt he.mp h)]; simp

lemma diffs {τ : ℂ} (h : 0 < τ.im) :
    Differentiable ℂ (theta1 τ) ∧ Differentiable ℂ (theta2 τ) ∧
    Differentiable ℂ (theta3 τ) ∧ Differentiable ℂ (theta4 τ) := by
  have h₃ : Differentiable ℂ (theta3 τ) := by
    rw [funext (theta3_jacobi τ)]
    exact (show Differentiable ℂ (fun z => jacobiTheta₂ z τ) from
      fun z => differentiableAt_jacobiTheta₂_fst z h).comp (by fun_prop)
  have h₄ : Differentiable ℂ (theta4 τ) := h₃.comp (differentiable_id.add_const _)
  have h₁ : Differentiable ℂ (theta1 τ) := by
    rw [funext (theta1_shifted τ)]
    fun_prop
  exact ⟨h₁, h₁.comp (differentiable_id.add_const _), h₃,h₄⟩

set_option maxHeartbeats 800000 in
lemma bridge {u v : ℂ} (hu : u ≠ 0) (hv : 0 < (v/u).im)
    {f r θ : ℂ → ℂ} {a c A s : ℂ}
    (hf : Meromorphic f) (hp : Periodic u v f)
    (ho : ∀ z, meromorphicOrderAt f z =
      if projection u v z = projection u v (v/2) then -2
      else if projection u v z = projection u v c then 2 else 0)
    (hne : projection u v (v/2) ≠ projection u v c)
    (hr : Meromorphic r) (hs : ∀ z, r^2 =ᶠ[𝓝[≠] z] f)
    (ha : AnalyticAt ℂ r a) (ha' : r a = 1)
    (hθ : Differentiable ℂ θ) (hc : Specs.simpleClass (v/u) (π / u * c) θ)
    (h₁ : ∀ x, θ (x + π) ^ 2 = θ x ^ 2)
    (h₂ : ∀ x, θ (x + π * (v/u)) = (-(nome (v/u))⁻¹ * exp (-2*I*x)) * (s * θ x))
    (hs' : s^2 = 1) (hA : A ≠ 0)
    (hb : A * (θ (π / u * a) / theta4 (v/u) (π / u * a)) = 1) :
    ∀ z, ∀ᶠ w in 𝓝[≠] z, r w ^ 2 = f w ∧
      r w = A * (θ (π / u * w) / theta4 (v/u) (π / u * w)) ∧ r (w + v) = s * r w := by
  let k : ℂ := π / u
  let τ := v/u
  let N := fun x => θ (k*x)
  let D := fun x => theta4 τ (k*x)
  let Q := (fun _ : ℂ => A) * (N / D)
  have d₄ := (diffs hv).2.2.2
  have dn : Differentiable ℂ N := hθ.comp (show Differentiable ℂ (fun x => k*x) by fun_prop)
  have dd : Differentiable ℂ D := d₄.comp (show Differentiable ℂ (fun x => k*x) by fun_prop)
  have mn : Meromorphic N := fun x => (dn.analyticAt x).meromorphicAt
  have md : Meromorphic D := fun x => (dd.analyticAt x).meromorphicAt
  have mq : Meromorphic Q := fun x => analyticAt_const.meromorphicAt.mul ((mn x).div (md x))
  have hd : Specs.simpleClass (v/u) (π / u * (v/2)) (theta4 (v/u)) := by
    rw [show (π:ℂ) / u * (v/2) = π * (v/u) / 2 by ring]
    exact (thetaProductTheorem.2.2.2.2.2 _ hv).2.2.2
  have ord (z : ℂ) : meromorphicOrderAt f z = meromorphicOrderAt (Q^2) z ∧
      meromorphicOrderAt (Q^2) z ≠ ⊤ := by
    have on' : meromorphicOrderAt N z = _ := scaledOrder hu hθ hc z
    have od : meromorphicOrderAt D z = _ := scaledOrder hu d₄ hd z
    rw [ho, meromorphicOrderAt_pow (mq z)]
    unfold Q
    rw [meromorphicOrderAt_mul analyticAt_const.meromorphicAt ((mn z).div (md z)),
      meromorphicOrderAt_const, meromorphicOrderAt_div (mn z) (md z), on', od]
    by_cases e : projection u v z = projection u v (v/2)
    · have neg : (2 : WithTop ℤ) * -1 = -2 := rfl
      norm_num [e,hne,hA,neg]
    by_cases g : projection u v z = projection u v c <;> norm_num [e,g,hA,hne.symm]
  have per : Function.Periodic (Q^2) u := by
    intro x
    change (A * (θ (k*(x+u)) / theta4 τ (k*(x+u))))^2 =
      (A * (θ (k*x) / theta4 τ (k*x)))^2
    rw [mul_add, show k*u = π from div_mul_cancel₀ _ hu,
      (theta_realPeriod τ hv _).2.2.2, mul_pow, div_pow, h₁, mul_pow, div_pow]
  have sign (x : ℂ) : Q (x+v) = s * Q x := by
    change A * (θ (k*(x+v)) / theta4 τ (k*(x+v))) = s * (A * (θ (k*x) / theta4 τ (k*x)))
    rw [mul_add, show k*v = π * (v/u) by unfold k; ring, h₂,
      (theta_tauPeriod τ hv _).2.2.2, neg_mul]
    unfold τ nome
    rw [mul_div_mul_left _ _ (neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (exp_ne_zero _))
      (exp_ne_zero _)))]
    ring
  have per' : Function.Periodic (Q^2) v := by
    intro x
    simp [sign, mul_pow, hs']
  have nz : D a ≠ 0 := by
    change A * (N a / D a) = 1 at hb
    intro h
    simp [h] at hb
  have qa : AnalyticAt ℂ Q a :=
    analyticAt_const.mul ((dn.analyticAt a).div (dd.analyticAt a) nz)
  have eq := compareSquares hu hv hf mq hp per per' ord hr hs ha qa ha' hb
  intro z
  filter_upwards [hs z, eq z, (shift z v).eventually (eq (z+v))] with x hx hy hz
  exact ⟨hx, hy, hz.trans ((sign x).trans (congrArg (s * ·) hy.symm))⟩

end ThetaBridge

open ThetaBridge
open scoped ComplexOrder in
lemma positiveReal {x : ℂ} (h : 0 < x) : ∃ t : ℝ, 0 < t ∧ x = t :=
  ⟨x.re, (Complex.pos_iff.mp h).1, Complex.ext rfl (Complex.pos_iff.mp h).2.symm⟩

set_option maxHeartbeats 1600000 in
open scoped ComplexOrder in
theorem jacobiTheta : _root_.Specs.JointExpansions.AN14.jacobiTheta := by
  intro m hm
  let a := K m
  let b := K (1-m)
  let u := 2 * (a : ℂ)
  let v := 2 * I * b
  let τ := v/u
  obtain ⟨ha,hb,_⟩ := rectangleNormalization.2 m hm
  change 0 < a at ha
  change 0 < b at hb
  have hu : u ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr ha.ne')
  have hv : 0 < (v/u).im := by
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], div_ofReal_im]
    simp [v]
    positivity
  have hτ : τ.re = 0 := by
    unfold τ
    rw [show u = ((2*a : ℝ) : ℂ) by simp [u], div_ofReal_re]
    simp [v]
  obtain ⟨p₂,p₃,p₄⟩ := constants hv hτ
  have t₂ : theta2 τ 0 ≠ 0 := p₂.ne'
  have t₃ : theta3 τ 0 ≠ 0 := p₃.ne'
  have t₄ : theta4 τ 0 ≠ 0 := p₄.ne'
  obtain ⟨S,C,D,⟨ms,rs,ss⟩,⟨mc,rc,sc⟩,⟨md,rd,sd⟩⟩ := jacobiElliptic.2.2 m hm
  obtain ⟨⟨fs,os⟩,⟨fc,oc⟩,⟨fd,od⟩⟩ := jacobiDivisors m hm
  obtain ⟨_,_,_,hz,hk,_⟩ := Jacobi.realInversion m hm.1 hm.2
  obtain ⟨d₁,d₂,d₃,_⟩ := diffs hv
  obtain ⟨z₁,z₂,z₃,_⟩ := thetaProductTheorem.2.2.2.2.2 τ hv
  have cl := HalfPeriodValues.classes u v hu hv
  let L := WeierstrassSeries.periodPair hu hv
  have per : Periodic u v (weierstrassP u v) := fun x l hl =>
    L.weierstrassP_add_coe x ⟨l,hl⟩
  have realP := theta_realPeriod τ hv
  have imagP := theta_tauPeriod τ hv
  refine ⟨positiveReal p₂, positiveReal p₃, positiveReal p₄,
    ⟨S,ms,rs,?_⟩,⟨C,mc,rc,?_⟩,⟨D,md,rd,?_⟩⟩
  · refine bridge hu hv (c := 0) fs ?_ ?_ ?_ ms ss (rs a).1 ?_ d₁ ?_ ?_ ?_
      (by norm_num) (div_ne_zero t₃ t₂) ?_
    · intro x l hl
      dsimp
      rw [per x l hl]
    · intro z
      rw [map_zero]
      exact os z
    · rw [map_zero]
      exact fun e => cl.2.1 1 ((HalfPeriodValues.projection_zero_iff _).mp e)
    · exact (rs a).2.trans ((congrArg ofReal hk.1).trans ofReal_one)
    · rw [mul_zero]
      exact z₁
    · intro x
      rw [(realP x).1, neg_sq]
    · intro x
      rw [(imagP x).1, one_mul]
      ring
    · have e : (π:ℂ) / u * a = π / 2 := by
        have hn := ofReal_ne_zero.mpr ha.ne'
        unfold u
        field_simp
      have e₁ : theta1 τ (π/2) = theta2 τ 0 := by simp [theta2]
      have e₄ : theta4 τ (π/2) = theta3 τ 0 := by
        rw [theta4, add_halves]
        simpa using (realP 0).2.2.1
      change theta3 τ 0 / theta2 τ 0 * (theta1 τ (π / u * a) / theta4 τ (π / u * a)) = 1
      rw [e,e₁,e₄]
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero t₂ t₃)]
  · refine bridge hu hv (c := halfPeriod u v 0) fc ?_ oc ?_ mc sc (rc 0).1 ?_ d₂ ?_ ?_ ?_
      (by norm_num) (div_ne_zero t₄ t₂) ?_
    · intro x l hl
      dsimp
      rw [per x l hl]
    · exact fun e => (by decide : (1 : Fin 3) ≠ 0) (cl.1 e)
    · exact (rc 0).2.trans ((congrArg ofReal hz.2.1).trans ofReal_one)
    · change Specs.simpleClass τ (π / u * (u / 2)) _
      rw [show (π:ℂ) / u * (u/2) = π/2 by field_simp]
      exact z₂
    · intro x
      rw [(realP x).2.1, neg_sq]
    · intro x
      rw [(imagP x).2.1]
      ring
    · rw [ofReal_zero, mul_zero]
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero t₂ t₄)]
  · refine bridge hu hv (c := halfPeriod u v 2) fd ?_ od ?_ md sd (rd 0).1 ?_ d₃ ?_ ?_ ?_
      (by norm_num) (div_ne_zero t₄ t₃) ?_
    · intro x l hl
      dsimp
      rw [per x l hl]
    · exact fun e => (by decide : (1 : Fin 3) ≠ 2) (cl.1 e)
    · exact (rd 0).2.trans ((congrArg ofReal hz.2.2).trans ofReal_one)
    · change Specs.simpleClass τ (π / u * ((u+v) / 2)) _
      rw [show (π:ℂ) / u * ((u+v)/2) = (π + π * τ)/2 by unfold τ; field_simp]
      exact z₃
    · intro x
      rw [(realP x).2.2.1]
    · intro x
      rw [(imagP x).2.2.1]
      ring
    · rw [ofReal_zero, mul_zero]
      rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero t₃ t₄)]

end JointExpansions.AN14
