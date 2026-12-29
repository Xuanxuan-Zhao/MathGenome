import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.C05_AIRY_ASYMPTOTICS
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.AiryGreen
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

noncomputable section
open scoped Real
open Complex
namespace JointExpansions.AN15.Airy.Green

private lemma realData (F : ℂ → ℂ) (f : ℝ → ℝ)
    (ode : ∀ z, deriv (deriv F) z = z * F z)
    (hf : ∀ (k : ℕ) (x : ℝ), (↑(iteratedDeriv k f x) : ℂ) = iteratedDeriv k F x ∧
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f x) x) (x : ℝ) :
    (↑(f x) : ℂ) = F x ∧ (↑(deriv f x) : ℂ) = deriv F x ∧
    HasDerivAt f (deriv f x) x ∧ HasDerivAt (deriv f) (x * f x) x := by
  have h := hf 0 x
  have j := hf 1 x
  have l := (hf 2 x).1
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, ode] at h j l
  refine ⟨h.1,j.1,h.2,?_⟩
  have eq : deriv (deriv f) x = x * f x := by
    apply ofReal_injective
    rw [l, ofReal_mul, h.1]
  rw [← eq]
  exact j.2

private def A := realData Ai AiReal canonicalAi.2 Ai_real_derivs
private def B := realData Bi BiReal canonicalBi.2 Bi_real_derivs

theorem identities : Expected.identities := by
  constructor
  · intro t
    constructor
    · unfold K
      ring
    · apply ofReal_injective
      simp only [Ks, ofReal_mul, ofReal_sub, (A t).1, (B t).1, (A t).2.1, (B t).2.1, ofReal_one]
      rw [mul_comm (deriv Bi _), asymptotics.2.2 t]
      have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      field_simp
  intro s t
  constructor
  · exact (((B s).2.2.1.mul_const (AiReal t)).sub
      ((A s).2.2.1.mul_const (BiReal t))).const_mul π
  · convert (((B s).2.2.2.mul_const (AiReal t)).sub
      ((A s).2.2.2.mul_const (BiReal t))).const_mul π using 1
    · rfl
    unfold K
    ring

private lemma mc : Continuous m := by
  unfold m
  exact (continuous_const.add continuous_id.abs).rpow_const (fun x => Or.inl (by simp; positivity))

private lemma halfMass {a : ℝ} (ha : 0 ≤ a) :
    (∫ t in (0:ℝ)..a, m t ^ 2) ≤ 2 * a ^ (1/2 : ℝ) := by
  have hr : (-1:ℝ) < -(1/2) := by norm_num
  refine (intervalIntegral.integral_mono_on_of_le_Ioo ha ((mc.pow 2).intervalIntegrable _ _)
    (intervalIntegral.intervalIntegrable_rpow' hr) ?_).trans ?_
  · intro t ht
    change m t ^ 2 ≤ _
    unfold m
    rw [← Real.rpow_mul_natCast (by positivity), show -(1/4:ℝ) * ↑(2:ℕ) = -(1/2) by norm_num]
    exact Real.rpow_le_rpow_of_nonpos ht.1 (by linarith [le_abs_self t]) (by norm_num)
  · rw [integral_rpow (Or.inl hr), show -(1/2:ℝ)+1 = 1/2 by norm_num,
        Real.zero_rpow (by norm_num : (1/2:ℝ) ≠ 0)]
    exact le_of_eq (by ring)

theorem mass : Expected.mass := by
  intro L U hl hu
  have hL := neg_pos.mpr hl
  refine ⟨2 * (-L) ^ (1/2 : ℝ) + 2 * U ^ (1/2 : ℝ), by positivity, ?_⟩
  intro h hh
  let d := h ^ (-(2/3) : ℝ)
  have hd : 0 < d := by unfold d; positivity
  have he : d ^ (1/2 : ℝ) = h ^ (-(1/3) : ℝ) := by
    unfold d
    rw [← Real.rpow_mul hh.le]
    norm_num
  have neg := intervalIntegral.integral_comp_neg (a := 0) (b := -L*d) (fun t => m t ^ 2)
  simp only [m, abs_neg, neg_mul, neg_neg, neg_zero] at neg
  rw [← neg_mul] at neg
  change (∫ t in (0:ℝ)..-L*d, m t ^ 2) = ∫ t in L*d..0, m t ^ 2 at neg
  have hi (a b : ℝ) : IntervalIntegrable (fun t => m t ^ 2) MeasureTheory.volume a b := (mc.pow 2).intervalIntegrable _ _
  rw [abs_of_nonneg (intervalIntegral.integral_nonneg
    (mul_le_mul_of_nonneg_right (hl.le.trans hu.le) hd.le) (fun t _ => sq_nonneg _)),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (L*d) 0) (hi 0 (U*d)), ← neg]
  have b := add_le_add (halfMass (a := -L*d) (by positivity)) (halfMass (a := U*d) (by positivity))
  rw [Real.mul_rpow (neg_nonneg.mpr hl.le) hd.le, Real.mul_rpow hu.le hd.le, he] at b
  exact b.trans_eq (by ring)

private lemma kernelBound {a b u v p q x y C : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hx : 0 < x) (hy : 0 < y) (hc : 0 < C)
    (ha : |a| ≤ C * p / x) (hb : |b| ≤ C * p * x)
    (hu : |u| ≤ C * q / y) (hv : |v| ≤ C * q * y) :
    (x ≤ y → |π * (b*u-a*v)| * (q/y) ≤ (2*π*C^2) * (p/x) * q^2) ∧
    (y ≤ x → |π * (b*u-a*v)| * (q*y) ≤ (2*π*C^2) * (p*x) * q^2) := by
  have H : |π * (b*u-a*v)| ≤ π * (C*p*x*(C*q/y) + C*p/x*(C*q*y)) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    gcongr
  constructor
  · intro h
    refine (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ q/y)).trans ?_
    field_simp
    nlinarith
  · intro h
    refine (mul_le_mul_of_nonneg_right H (by positivity : 0 ≤ q*y)).trans ?_
    field_simp
    nlinarith

private lemma mp (x : ℝ) : 0 < m x := by unfold m; positivity
private lemma np (x : ℝ) : 0 < n x := by unfold n; positivity
private lemma ep (x : ℝ) : 0 < E x := Real.exp_pos _

private def size (s : ℝ) :=
  max (|AiReal s| * E s / m s) (max (|deriv AiReal s| * E s / n s)
    (max (|BiReal s| / (m s * E s)) (|deriv BiReal s| / (n s * E s))))

private lemma size_cont : Continuous size := by
  have a : Continuous AiReal := continuous_iff_continuousAt.mpr fun x => (A x).2.2.1.continuousAt
  have b : Continuous BiReal := continuous_iff_continuousAt.mpr fun x => (B x).2.2.1.continuousAt
  have a' : Continuous (deriv AiReal) :=
    continuous_iff_continuousAt.mpr fun x => (A x).2.2.2.continuousAt
  have b' : Continuous (deriv BiReal) :=
    continuous_iff_continuousAt.mpr fun x => (B x).2.2.2.continuousAt
  have nc : Continuous n := by unfold n; fun_prop
  have ec : Continuous E := by unfold E; fun_prop
  exact ((a.abs.mul ec).div mc (fun x => (mp x).ne')).max
    (((a'.abs.mul ec).div nc (fun x => (np x).ne')).max
      ((b.abs.div (mc.mul ec) (fun x => mul_ne_zero (mp x).ne' (ep x).ne')).max
        (b'.abs.div (nc.mul ec) (fun x => mul_ne_zero (np x).ne' (ep x).ne'))))

private lemma comparePowers {r : ℝ} (hr : 1 ≤ r) :
    r ^ (-(1/4) : ℝ) ≤ 2 * m r ∧ r ^ (1/4 : ℝ) ≤ 2 * n r := by
  have h : 0 < r := by linarith
  have hn : n r ≤ 2 * r ^ (1/4 : ℝ) := by
    unfold n
    rw [abs_of_pos h]
    refine (Real.rpow_le_rpow (by positivity) (show 1+r ≤ 2*r by linarith)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
    rw [Real.mul_rpow (by norm_num) h.le]
    gcongr
    exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  unfold m n at *
  rw [abs_of_pos h] at hn ⊢
  rw [Real.rpow_neg h.le, Real.rpow_neg (by positivity : 0 ≤ 1+r)]
  constructor
  · field_simp
    simpa [mul_comm] using hn
  · exact (Real.rpow_le_rpow h.le (show r ≤ 1+r by linarith)
      (by norm_num : (0:ℝ) ≤ 1/4)).trans (by linarith [Real.rpow_pos_of_pos (by positivity : 0 < 1+r) (1/4)])

private lemma negBound {S q p w f D : ℝ} {z : ℂ} (hs : 0 < S) (hq : 0 < q)
    (hw : 0 < w) (hp : q*p = 1) (hc : p ≤ 2*w) (hd : 0 < D)
    (hz : ‖z‖ ≤ 1) (h : ‖(S:ℂ) * q * f - z‖ ≤ D) :
    |f| / w ≤ 2*(1+D)/S := by
  have hh := (norm_le_norm_sub_add ((S:ℂ)*q*f) z).trans (add_le_add h hz)
  rw [norm_mul, norm_mul, norm_real, norm_real, norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hq] at hh
  have k : 1 ≤ q*(2*w) := hp ▸ (show q*p ≤ q*(2*w) by gcongr)
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hh hw.le,
    mul_le_mul_of_nonneg_right k (show 0 ≤ S*|f| by positivity)]

private lemma posBound {S p w x f D : ℝ} {e : ℂ}
    (hs : 0 < S) (hp : 0 < p) (hw : 0 < w) (hx : 0 < x) (hd : 0 < D)
    (hc : p ≤ 2*w) (he : ‖e‖ ≤ D)
    (hf : |f| = p / S * x * ‖1 + e‖) :
    |f| / (w*x) ≤ 2*(1+D)/S := by
  rw [hf]
  have h : ‖1+e‖ ≤ 1+D := (norm_add_le _ _).trans (by rw [norm_one]; gcongr)
  field_simp
  nlinarith [mul_le_mul hc h (norm_nonneg _) (by positivity)]

set_option maxHeartbeats 1200000 in
private lemma tails : ∃ R C : ℝ, ∀ r : ℝ, R ≤ r → size (-r) ≤ C ∧ size r ≤ C := by
  obtain ⟨c,R,hc,_,ax⟩ := asymptotics.1 (π/3) (by positivity) (by linarith [Real.pi_pos])
  obtain ⟨b,T,hb,_,bx⟩ := asymptotics.2.1
  let S := Real.sqrt π
  let D := c+b
  have hs : 0 < S := by unfold S; positivity
  have hd : 0 < D := by unfold D; positivity
  refine ⟨max 1 (max R T), 2*(1+D)/S, ?_⟩
  intro r hr
  obtain ⟨h1,hh⟩ := max_le_iff.mp hr
  obtain ⟨hR,hT⟩ := max_le_iff.mp hh
  have h : 0 < r := by linarith
  have nr : ‖(r:ℂ)‖ = r := by rw [norm_real, Real.norm_eq_abs, abs_of_pos h]
  have ar := ax r (by rw [arg_ofReal_of_nonneg h.le, abs_zero]; linarith [Real.pi_pos])
    (nr.symm ▸ hR)
  rw [nr] at ar
  obtain ⟨e,d,he,hd',fa,ga⟩ := ar
  obtain ⟨i,j,k,l,u,v,hu,hv,fb,gb⟩ := bx r hT
  have small := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num : -(3/2:ℝ) ≤ 0)
  have cb : c*r^(-(3/2):ℝ) ≤ D := by unfold D; nlinarith
  have bb : b*r^(-(3/2):ℝ) ≤ D := by unfold D; nlinarith
  let P := r ^ (1/4 : ℝ)
  let Q := r ^ (-(1/4) : ℝ)
  let θ := 2*r^(3/2 : ℝ)/3 + π/4
  have pp : 0 < P := by unfold P; positivity
  have pq : 0 < Q := by unfold Q; positivity
  have eq : P*Q = 1 := by unfold P Q; rw [Real.rpow_neg h.le, mul_inv_cancel₀ pp.ne']
  obtain ⟨qm,pn⟩ := comparePowers h1
  have cp : (r:ℂ)^(1/4:ℂ) = ↑P := by unfold P; rw [ofReal_cpow h.le]; norm_num
  have cq : (r:ℂ)^(-(1/4):ℂ) = ↑Q := by unfold Q; rw [ofReal_cpow h.le]; norm_num
  have ct : 2*(r:ℂ)^(3/2:ℂ)/3 + π/4 = ↑θ := by
    unfold θ
    push_cast [ofReal_cpow h.le]
    <;> rfl
  constructor
  · have en : E (-r) = 1 := by
      unfold E
      rw [max_eq_right (by linarith : -r ≤ 0), Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0)]
      simp
    have mn : m (-r) = m r := by simp [m]
    have nn : n (-r) = n r := by simp [n]
    have sn : ‖sin (θ:ℂ)‖ ≤ 1 := by
      rw [← ofReal_sin, norm_real, Real.norm_eq_abs]
      exact Real.abs_sin_le_one _
    have cn : ‖cos (θ:ℂ)‖ ≤ 1 := by
      rw [← ofReal_cos, norm_real, Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    simp only [cp,cq,ct, ← ofReal_neg, ← (A (-r)).1, ← (A (-r)).2.1,
      ← (B (-r)).1, ← (B (-r)).2.1] at i j k l
    rw [← sub_neg_eq_add] at j
    have eq' : Q*P = 1 := by rw [mul_comm, eq]
    simp only [size,en,mn,nn,mul_one,max_le_iff]
    exact ⟨negBound hs pp (mp r) eq qm hd sn (i.trans bb),
      negBound hs pq (np r) eq' pn hd (by rw [norm_neg]; exact cn) (j.trans bb),
      negBound hs pp (mp r) eq qm hd cn (k.trans bb),
      negBound hs pq (np r) eq' pn hd sn (l.trans bb)⟩
  · have ce : exp (2*(r:ℂ)^(3/2:ℂ)/3) = ↑(E r) := by
      unfold E
      rw [max_eq_left h.le, ofReal_exp]
      push_cast [ofReal_cpow h.le]
      <;> rfl
    have ci : exp (-2*(r:ℂ)^(3/2:ℂ)/3) = ↑((E r)⁻¹) := by
      rw [neg_mul, neg_div, exp_neg, ce, ofReal_inv]
    rw [← (A r).1, cq, ci] at fa
    rw [← (A r).2.1, cp, ci] at ga
    rw [← (B r).1, cq, ce] at fb
    rw [← (B r).2.1, cp, ce] at gb
    replace fa := congrArg norm fa
    replace ga := congrArg norm ga
    replace fb := congrArg norm fb
    replace gb := congrArg norm gb
    have er := ep r
    have sp : 0 < Real.sqrt π := hs
    simp only [norm_mul, norm_div, norm_neg, norm_real, Real.norm_eq_abs,
      abs_of_pos pp, abs_of_pos pq, abs_of_pos er, abs_of_pos (inv_pos.mpr er),
      abs_of_pos sp, Complex.norm_ofNat] at fa ga fb gb
    have lower : 2*(1+D)/(2*S) ≤ 2*(1+D)/S := by gcongr; linarith
    have aa := posBound (show 0 < 2*S by positivity) pq (mp r) (inv_pos.mpr er) hd qm (he.trans cb) fa
    have ad := posBound (show 0 < 2*S by positivity) pp (np r) (inv_pos.mpr er) hd pn (hd'.trans cb) ga
    rw [div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div] at aa ad
    simp only [size,max_le_iff]
    exact ⟨aa.trans lower, ad.trans lower, posBound hs pq (mp r) er hd qm (hu.trans bb) fb,
      posBound hs pp (np r) er hd pn (hv.trans bb) gb⟩

private lemma E_mono : Monotone E := by
  intro s t h
  unfold E
  gcongr

theorem estimates : Expected.estimates := by
  obtain ⟨R,D,h⟩ := tails
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    size_cont.continuousOn
  let C := max 1 (max D M)
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have bound (x : ℝ) : |AiReal x| ≤ C*m x/E x ∧ |deriv AiReal x| ≤ C*n x/E x ∧
      |BiReal x| ≤ C*m x*E x ∧ |deriv BiReal x| ≤ C*n x*E x := by
    have z : size x ≤ C := by
      apply le_trans _ (le_max_right _ _)
      rcases le_total R x with hx|hx
      · exact le_max_of_le_left (h x hx).2
      rcases le_total (-R) x with hy|hy
      · exact le_max_of_le_right ((le_abs_self _).trans (hM x ⟨hy,hx⟩))
      · apply le_max_of_le_left
        simpa only [neg_neg] using (h (-x) (by linarith)).1
    simp only [size,max_le_iff,div_le_iff₀ (mp x), div_le_iff₀ (np x),
      div_le_iff₀ (mul_pos (mp x) (ep x)), div_le_iff₀ (mul_pos (np x) (ep x))] at z
    rw [le_div_iff₀ (ep x), le_div_iff₀ (ep x), mul_assoc C (m x), mul_assoc C (n x)]
    exact z
  refine ⟨2*π*C^2, by positivity, ?_⟩
  intro s t
  obtain ⟨a,b,c,d⟩ := bound s
  obtain ⟨u,_,v,_⟩ := bound t
  have f := kernelBound (mp s) (mp t) (ep s) (ep t) hc a c u v
  have g := kernelBound (np s) (mp t) (ep s) (ep t) hc b d u v
  exact ⟨fun l => ⟨f.1 (E_mono l), g.1 (E_mono l)⟩,
    fun l => ⟨f.2 (E_mono l), g.2 (E_mono l)⟩⟩

end JointExpansions.AN15.Airy.Green
