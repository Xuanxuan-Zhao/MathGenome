import Mathlib.Analysis.Complex.LocallyUniformLimit
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.BorelExtension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InverseContour
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InverseMonomials
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.D02_GEVREY_FLAT
import Batteries.Tactic.OpenPrivate

noncomputable section
open MeasureTheory Set Filter Complex
open scoped Real Topology Interval
namespace JointExpansions.AN15.Watson
open SectorSpec GevreySpec
open private decay ptNorm dirNorm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN15.InverseContour

variable {β η L R D C r₀ r : ℝ} {s : ℂ} {F : ℂ → ℂ} {a : ℕ → ℂ}
private abbrev S (β : ℝ) := openSector univ 0 β

private lemma polar (hb : β < π/2) (hs : s ∈ S β) : s ≠ 0 ∧ |s.arg| < β := by
  obtain ⟨t,_,ht,θ,hθ,rfl⟩ := hs
  change |θ - 0| < β at hθ
  rw [sub_zero] at hθ
  refine ⟨mul_ne_zero (ofReal_ne_zero.mpr ht.ne') (exp_ne_zero _), ?_⟩
  rw [polarPoint, mul_comm I, exp_mul_I, arg_mul_cos_add_sin_mul_I ht]
  · exact hθ
  · rw [abs_lt] at hθ
    constructor <;> linarith [Real.pi_pos]

private lemma ofArg (hs : s ≠ 0) (h : |s.arg| < β) : s ∈ S β :=
  ⟨‖s‖, trivial, norm_pos_iff.mpr hs, s.arg, by simpa using h, by
    rw [polarPoint, mul_comm I, norm_mul_exp_arg_mul_I]⟩

private lemma sectorOpen (hb : β < π/2) : IsOpen (S β) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨hn,ha⟩ := polar hb hz
  have hc := continuousAt_arg (mem_slitPlane_iff_arg.mpr
    ⟨ne_of_lt ((le_abs_self _).trans_lt (ha.trans (by linarith [Real.pi_pos]))), hn⟩)
  filter_upwards [hc.abs.eventually (gt_mem_nhds ha), eventually_ne_nhds hn] with w hw hw'
  exact ofArg hw' hw

private lemma subtract {f g : ℂ → ℂ} {x y : ℂ}
    (h : HasIntegral β L f x) (k : HasIntegral β L g y) (c : ℂ) :
    HasIntegral β L (fun w => f w - c * g w) (x - c*y) := by
  obtain ⟨hb,hb',hl,il,ia,iu,u,v,tu,tv,rfl⟩ := h
  obtain ⟨_,_,_,jl,ja,ju,p,q,tp,tq,rfl⟩ := k
  have er (θ) : rayForm θ (fun w => f w - c * g w) =
      fun t => rayForm θ f t - c * rayForm θ g t := by
    funext t; unfold rayForm; ring
  have ea : arcForm L (fun w => f w - c * g w) =
      fun t => arcForm L f t - c * arcForm L g t := by
    funext t; unfold arcForm; ring
  unfold HasIntegral
  simp only [er, ea]
  refine ⟨hb,hb',hl,fun R hR => (il R hR).sub ((jl R hR).const_mul c),
    ia.sub (ja.const_mul c),fun R hR => (iu R hR).sub ((ju R hR).const_mul c),
    u-c*p,v-c*q,?_,?_,?_⟩
  · apply (tu.sub (tp.const_mul c)).congr'
    filter_upwards [eventually_ge_atTop L] with R hR
    rw [intervalIntegral.integral_sub (il R hR) ((jl R hR).const_mul c),
      intervalIntegral.integral_const_mul]
  · apply (tv.sub (tq.const_mul c)).congr'
    filter_upwards [eventually_ge_atTop L] with R hR
    rw [intervalIntegral.integral_sub (iu R hR) ((ju R hR).const_mul c),
      intervalIntegral.integral_const_mul]
  · rw [intervalIntegral.integral_sub ia (ja.const_mul c), intervalIntegral.integral_const_mul]
    ring

private lemma rayBound {g : ℝ → ℂ} {A : ℝ} {N : ℕ}
    (hL : 0 < L) (hR : L ≤ R) (hA : 0 ≤ A) (hN : 1 ≤ N)
    (h : ∀ t ≥ L, ‖g t‖ ≤ A / t^(N+1)) :
    ‖∫ t in L..R, g t‖ ≤ A / L^N := by
  obtain _|n := N
  · omega
  have hn : (1 : ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast hN
  have hp (x) (hx : x ∈ [[L,R]]) : 0 < x := hL.trans_le ((uIcc_of_le hR ▸ hx : x ∈ Icc L R).1)
  have hi : IntervalIntegrable (fun t => A / t^(n+1+1)) volume L R :=
    ContinuousOn.intervalIntegrable (continuousOn_const.div (by fun_prop)
      (fun x hx => pow_ne_zero _ (hp x hx).ne'))
  refine (intervalIntegral.norm_integral_le_of_norm_le hR
    (.of_forall fun t ht => h t ht.1.le) hi).trans ?_
  have hd (x) (hx : x ∈ [[L,R]]) :
      HasDerivAt (fun t : ℝ => -(A / ↑(n+1 : ℕ)) / t^(n+1)) (A / x^(n+1+1)) x := by
    have hx' := hp x hx
    convert (hasDerivAt_const x (-(A / (↑(n+1 : ℕ) : ℝ)))).div
      ((hasDerivAt_id' x).pow (n+1)) (pow_ne_zero _ hx'.ne') using 1
    simp only [Pi.pow_apply, Nat.add_sub_cancel, zero_mul, zero_sub, mul_one, pow_succ]
    field_simp
    <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, neg_div, neg_div, sub_neg_eq_add]
  have hr := hL.trans_le hR
  exact (add_le_of_nonpos_left (neg_nonpos.mpr (by positivity))).trans
    (div_le_div_of_nonneg_right (div_le_self hA hn) (by positivity))

private abbrev terms (a : ℕ → ℂ) (s : ℂ) (n : ℕ) := a n / (n.factorial : ℂ) * s^n
private def remK (F : ℂ → ℂ) (a : ℕ → ℂ) (s : ℂ) (N : ℕ) (w : ℂ) :=
  exp (s*w) * (F (1/w) - ∑ n ∈ Finset.range N, a n * (1/w)^n) / w
private abbrev Z : ℂ := 2 * π * I

private lemma remainderInt (hb : β < π/2) (hs : s ∈ S β)
    (hi : HasIntegral β L (InverseSpec.kernel F s) (integral β L (InverseSpec.kernel F s)))
    (N : ℕ) :
    HasIntegral β L (remK F a s N)
      (integral β L (InverseSpec.kernel F s) - Z * ∑ n ∈ Finset.range N, terms a s n) := by
  induction N with
  | zero =>
    have e : remK F a s 0 = InverseSpec.kernel F s := by
      funext w; simp [remK, InverseSpec.kernel, InverseSpec.reciprocal, mul_div_assoc]
    simpa only [e, Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] using hi
  | succ n ih =>
    obtain ⟨hn,ha⟩ := polar hb hs
    have e := subtract ih (hasWatsonIntegral_monomial β L s n hi.1 hb hi.2.2.1 hn ha) (a n)
    convert e using 1
    · funext w
      simp only [remK, Finset.sum_range_succ, one_div, div_eq_mul_inv, mul_inv_rev, pow_succ, inv_pow]
      ring
    · rw [Finset.sum_range_succ]
      unfold terms Z
      ring

private def factor (β : ℝ) := ‖Z⁻¹‖ * (2 + 2 * angle β)

private lemma estimate (hb : β < π/2) (hs : s ∈ S β)
    (hi : HasIntegral β L (InverseSpec.kernel F s) (integral β L (InverseSpec.kernel F s)))
    (hr : 0 < r) (hr₀ : 0 < r₀) (hl : 1/r < L) (hl₀ : 1/r₀ < L)
    (hc : 0 < C) (hd : 0 < D)
    (hg : FlatSpec.Bound (closedSector (Iio r₀) 0 (angle β)) F a C D r)
    (N : ℕ) (hn : 1 ≤ N) :
    ‖InverseSpec.transform F β L s - ∑ n ∈ Finset.range N, terms a s n‖ ≤
      factor β * (C * D^N * (N.factorial : ℝ) / L^N) * Real.exp (L*‖s‖) := by
  let A := C * D^N * (N.factorial : ℝ)
  let E := Real.exp (L*‖s‖)
  have hA : 0 ≤ A := by unfold A; positivity
  have hL := hi.2.2.1
  have he : 1 ≤ E := Real.one_le_exp (by positivity)
  have hβ := hi.1
  have ha : 0 ≤ angle β := by unfold angle; positivity
  have bd (t : ℝ) (ht : L ≤ t) (θ : ℝ) (hθ : |θ| ≤ angle β) :
      ‖remK F a s N (point t θ)‖ ≤ Real.exp (s * point t θ).re * (A / t^(N+1)) := by
    have hp := hL.trans_le ht
    have inv {u : ℝ} (hu : 0 < u) (hu' : 1/u < L) : 1/t < u :=
      (div_lt_iff₀ hp).2 (by rw [mul_comm]; exact (div_lt_iff₀ hu).1 (hu'.trans_le ht))
    have eq : 1 / point t θ = polarPoint (1/t) (-θ) := by
      simp [point, direction, polarPoint, Complex.exp_neg, mul_comm]
    have hnorm : ‖1 / point t θ‖ = 1/t := by rw [norm_div, norm_one, ptNorm hp]
    have g := hg N hn (1 / point t θ) ⟨1/t, inv hr₀ hl₀, by positivity, -θ, by
      change |-θ - 0| ≤ _
      simpa using hθ, eq⟩ (by rw [hnorm]; positivity) (by rw [hnorm]; exact inv hr hl)
    rw [hnorm] at g
    rw [remK, norm_div, norm_mul, norm_exp, ptNorm hp]
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (Real.exp_pos _).le) hp.le).trans
    simp only [A, pow_succ, div_pow, one_pow, div_eq_mul_inv, mul_inv_rev]
    exact le_of_eq (by ring)
  have rayB (θ : ℝ) (ht : |θ| ≤ angle β) (hd' : (s * direction θ).re < 0)
      (M : ℝ) (hm : L ≤ M) :
      ‖∫ t in L..M, rayForm θ (remK F a s N) t‖ ≤ A / L^N := by
    apply rayBound hL hm hA hn
    intro t ht'
    rw [rayForm, norm_mul, dirNorm, mul_one]
    refine (bd t ht' θ ht).trans (mul_le_of_le_one_left
      (div_nonneg hA (pow_nonneg (hL.trans_le ht').le _)) (Real.exp_le_one_iff.mpr ?_))
    rw [point, mul_left_comm s, re_ofReal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (hL.trans_le ht').le hd'.le
  obtain ⟨lo,up⟩ := decay hb hs
  obtain ⟨_,_,_,_,_,_,u,v,tu,tv,eq⟩ := remainderInt (a := a) hb hs hi N
  have hu : ‖u‖ ≤ A / L^N := by
    apply le_of_tendsto tu.norm
    filter_upwards [eventually_ge_atTop L] with M hm
    rw [intervalIntegral.integral_symm, norm_neg]
    exact rayB _ (by simp [abs_of_nonneg ha]) lo M hm
  have hv : ‖v‖ ≤ A / L^N := by
    apply le_of_tendsto tv.norm
    filter_upwards [eventually_ge_atTop L] with M hm using rayB _ (abs_of_nonneg ha).le up M hm
  have arcB : ‖∫ θ in (-angle β)..angle β, arcForm L (remK F a s N) θ‖ ≤
      E * (A / L^N) * (2 * angle β) := by
    rw [show 2 * angle β = |angle β - -angle β| by
      rw [sub_neg_eq_add, abs_of_nonneg (add_nonneg ha ha), two_mul] ]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro θ hθ
    rw [uIoc_of_le (neg_le_self ha)] at hθ
    rw [arcForm, norm_mul, norm_mul I, norm_I, one_mul, ptNorm hL]
    refine (mul_le_mul_of_nonneg_right (bd L le_rfl θ (abs_le.mpr ⟨hθ.1.le,hθ.2⟩)) hL.le).trans ?_
    rw [pow_succ, mul_assoc, ← div_div, div_mul_cancel₀ _ hL.ne']
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact (re_le_norm _).trans (by rw [norm_mul, ptNorm hL, mul_comm])
  have hz : Z ≠ 0 := by unfold Z; exact mul_ne_zero (by exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  rw [InverseSpec.transform, show (2 * (π : ℂ) * I) = Z from rfl,
    ← inv_mul_cancel_left₀ hz (∑ n ∈ Finset.range N, terms a s n), ← mul_sub, eq, norm_mul]
  change _ ≤ ‖Z⁻¹‖ * (2 + 2 * angle β) * (A / L^N) * E
  rw [mul_assoc ‖Z⁻¹‖, mul_assoc ‖Z⁻¹‖]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add hu arcB)) hv).trans ?_)
  have hh := le_mul_of_one_le_left (div_nonneg hA (pow_nonneg hL.le N)) he
  linarith

private lemma near (hp : 0 < β) (hr : 0 < r₀) (ε : ℝ) (he : 0 < ε) :
    ∃ z ∈ closedSector (Iio r₀) 0 β, 0 < ‖z‖ ∧ ‖z‖ < ε := by
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr he)
  refine ⟨point t 0, ⟨t, (lt_min_iff.mp ht').1, ht, 0, by
    change |(0:ℝ) - 0| ≤ β
    simpa using hp.le, rfl⟩, ?_⟩
  rw [ptNorm ht]; exact ⟨ht,(lt_min_iff.mp ht').2⟩

private lemma summability (hp : 0 < β) (hr₀ : 0 < r₀) (hc : 0 < C) (hd : 0 < D)
    (hr : 0 < r) (hg : FlatSpec.Bound (closedSector (Iio r₀) 0 β) F a C D r) :
    ∀ᶠ s : ℂ in 𝓝 0, Summable (terms a s) := by
  have ha := gevreyCoeff _ F a C D r hc hd hr hg (near hp hr₀)
  have ev : ∀ᶠ s : ℂ in 𝓝 0, D * ‖s‖ < 1 :=
    (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simp)
  filter_upwards [ev] with s hs
  apply Summable.of_norm_bounded_eventually_nat
    ((summable_geometric_of_lt_one (by positivity) hs).mul_left C)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hf : 0 < (n.factorial : ℝ) := by positivity
  rw [terms, norm_mul, norm_div, norm_natCast, norm_pow, mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hf).mpr (ha n hn)) (by positivity)

open Metric

private lemma conn (β r : ℝ) : IsPreconnected (S β ∩ ball (0 : ℂ) r) := by
  have e : S β ∩ ball (0 : ℂ) r =
      (fun p : ℝ × ℝ => polarPoint p.1 p.2) '' (Ioo 0 r ×ˢ Ioo (-β) β) := by
    ext z
    constructor
    · rintro ⟨⟨t,_,ht,u,hu,rfl⟩,hz⟩
      rw [mem_ball, dist_zero_right] at hz
      change ‖point t u‖ < r at hz
      rw [ptNorm ht] at hz
      exact ⟨(t,u), ⟨⟨ht,hz⟩, abs_lt.mp (by simpa using hu : |u| < β)⟩, rfl⟩
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      refine ⟨⟨t,trivial,ht.1,u,by change |u-0| < β; rw [sub_zero]; exact abs_lt.mpr hu,rfl⟩,?_⟩
      rw [mem_ball, dist_zero_right]
      change ‖point t u‖ < r
      rw [ptNorm ht.1]; exact ht.2
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (by unfold polarPoint; fun_prop)

private structure Patch (F : ℂ → ℂ) (a : ℕ → ℂ) (r₀ β : ℝ) (B : ℂ → ℂ) : Prop where
  germ : ∀ᶠ s in 𝓝 (0 : ℂ), s ∈ S β → B s = borelGerm a s
  diff : ∀ s ∈ S β, DifferentiableAt ℂ B s
  growth : ∃ C K : ℝ, 0 < C ∧ 0 ≤ K ∧ ∀ s ∈ S β, ‖B s‖ ≤ C * Real.exp (K * ‖s‖)
  formula : ∃ R : ℝ, 1 / r₀ < R ∧ ∀ L ≥ R, ∀ s ∈ S β,
    HasIntegral β L (InverseSpec.kernel F s) (integral β L (InverseSpec.kernel F s)) ∧
    B s = InverseSpec.transform F β L s

private lemma makePatch (hη : 0 < η) (hη' : η < π/2) (hr₀ : 0 < r₀)
    (hf : ∀ z ∈ openSector (Iio r₀) 0 (angle η), DifferentiableAt ℂ F z)
    (hg : ∀ δ : ℝ, 0 < δ → δ < angle η →
      UniformGevreyOne (closedSector (Iio r₀) 0 δ) F a)
    (hp : 0 < β) (hb : β < η) :
    ∃ B, Patch F a r₀ β B ∧ ∀ᶠ s : ℂ in 𝓝 0, Summable (terms a s) := by
  have ha : 0 < angle β := by unfold angle; positivity
  obtain ⟨C,D,r,hc,hd,hr,g⟩ := hg _ ha (by unfold angle; linarith)
  obtain ⟨M,hm,H⟩ := inverseContour hη hη' hr₀ hf hg hp hb
  obtain ⟨R,hR⟩ := exists_gt (max M (1/r))
  rw [max_lt_iff] at hR
  have h₀ := hm.trans hR.1
  have hpos : 0 < R := lt_trans (by positivity) h₀
  have sm := summability ha hr₀ hc hd hr g
  let B := InverseSpec.transform F β R
  have Hest (s) (hs : s ∈ S β) (L) (hl : R ≤ L) (N : ℕ) (hn : 1 ≤ N) :
      ‖B s - ∑ n ∈ Finset.range N, terms a s n‖ ≤
        factor β * (C * D^N * (N.factorial : ℝ) / L^N) * Real.exp (L*‖s‖) := by
    have hl' := hR.1.le.trans hl
    unfold B
    rw [(H R hR.1.le s hs).2.2 L hl']
    exact estimate (hb.trans hη') hs (H L hl' s hs).1 hr hr₀ (hR.2.trans_le hl)
      (h₀.trans_le hl) hc hd g N hn
  have hfac : 0 ≤ factor β := by unfold factor; positivity
  refine ⟨B, ⟨?_, fun s hs => (H R hR.1.le s hs).2.1, ?_, ?_⟩, sm⟩
  · let k := 3 * D
    have hk : 0 < k := by unfold k; positivity
    have ev : ∀ᶠ s : ℂ in 𝓝 0, D/k * Real.exp (k * ‖s‖) < 1 :=
      (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by
        change D/k * Real.exp (k * ‖(0 : ℂ)‖) < 1
        simp only [norm_zero, mul_zero, Real.exp_zero, mul_one]
        rw [div_lt_iff₀ hk]; unfold k; linarith)
    filter_upwards [ev,sm] with s hq hsum
    intro hs
    have ht : Tendsto (fun N : ℕ => k * N) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hk).mpr tendsto_natCast_atTop_atTop
    have ht' := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).const_mul (factor β * C)
    rw [mul_zero] at ht'
    apply tendsto_nhds_unique _ hsum.hasSum.tendsto_sum_nat
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ ht'
    filter_upwards [ht.eventually (eventually_ge_atTop R), eventually_ge_atTop 1] with N hL hn
    rw [norm_sub_rev]
    refine (Hest s hs _ hL N hn).trans ?_
    have hN : 0 < (N : ℝ) := by exact_mod_cast hn
    have hnf : (N.factorial : ℝ) ≤ (N : ℝ)^N := by exact_mod_cast Nat.factorial_le_pow N
    calc
      _ ≤ factor β * (C * D^N * (N : ℝ)^N / (k * N)^N) * Real.exp (k*N*‖s‖) := by gcongr
      _ = _ := by
        rw [show k * N * ‖s‖ = N * (k * ‖s‖) by ring, Real.exp_nat_mul,
          mul_pow k, mul_pow (D/k), div_pow]
        field_simp
  · refine ⟨factor β * (C*D/R) + ‖a 0‖ + 1, R, by positivity, hpos.le, ?_⟩
    intro s hs
    have e := Hest s hs R le_rfl 1 le_rfl
    simp [terms] at e
    have he : 1 ≤ Real.exp (R*‖s‖) := Real.one_le_exp (by positivity)
    refine (norm_le_norm_sub_add (B s) (a 0)).trans ((add_le_add e
      (le_mul_of_one_le_right (norm_nonneg (a 0)) he)).trans ?_)
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · exact ⟨R,h₀,fun L hl s hs => ⟨(H L (hR.1.le.trans hl) s hs).1,
      (H R hR.1.le s hs).2.2 L (hR.1.le.trans hl)⟩⟩

private lemma identityDisk {B G : ℂ → ℂ} (hp : 0 < β) (hb : β < π/2) (hr : 0 < r)
    (hB : ∀ z ∈ S β, DifferentiableAt ℂ B z)
    (hG : DifferentiableOn ℂ G (S β ∩ ball 0 r))
    (he : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ S β → B z = G z) :
    EqOn B G (S β ∩ ball 0 r) := by
  have ho := (sectorOpen hb).inter (isOpen_ball (x := (0 : ℂ)) (ε := r))
  have hd : DifferentiableOn ℂ B (S β ∩ ball 0 r) :=
    fun z hz => (hB z hz.1).differentiableWithinAt
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨t,ht,htr⟩ := exists_between (lt_min hr hε)
  have hn : dist (point t 0) 0 = t := by rw [dist_zero_right, ptNorm ht]
  have hz : point t 0 ∈ S β ∩ ball 0 r :=
    ⟨⟨t,trivial,ht,0,by change |(0 : ℝ)-0| < β; simpa using hp,rfl⟩,
      mem_ball.mpr (hn.trans_lt (lt_min_iff.mp htr).1)⟩
  apply (hd.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd ho) (conn β r) hz
  filter_upwards [ho.mem_nhds hz, isOpen_ball.mem_nhds
    (mem_ball.mpr (hn.trans_lt (lt_min_iff.mp htr).2))] with z hz' hz''
  exact h hz'' hz'.1

private lemma germDisk (sm : ∀ᶠ s : ℂ in 𝓝 0, Summable (terms a s)) :
    ∃ r : ℝ, 0 < r ∧ DifferentiableOn ℂ (borelGerm a) (ball 0 r) := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp sm
  obtain ⟨t,ht,ht'⟩ := exists_between hε
  have hn : ‖(t : ℂ)‖ = t := by rw [norm_real, Real.norm_eq_abs, abs_of_pos ht]
  have H : Summable (terms a t) := h (by rw [dist_zero_right, hn]; exact ht')
  refine ⟨t,ht,Complex.differentiableOn_tsum_of_summable_norm
    (F := fun n z => terms a z n) H.norm (by intro n; unfold terms; fun_prop)
      isOpen_ball ?_⟩
  intro i w hw
  rw [mem_ball, dist_zero_right] at hw
  simp only [terms, norm_mul, norm_pow, hn]
  gcongr

private lemma subS {γ : ℝ} (h : β ≤ γ) : S β ⊆ S γ := by
  rintro _ ⟨t,ht,ht',u,hu,rfl⟩
  exact ⟨t,ht,ht',u,lt_of_lt_of_le hu h,rfl⟩

private lemma agree {γ : ℝ} {B G : ℂ → ℂ} (hp : 0 < β) (hb : β < π/2)
    (h : β ≤ γ) (p : Patch F a r₀ β B) (q : Patch F a r₀ γ G) :
    EqOn B G (S β) := by
  intro z hz
  have hr : 0 < ‖z‖ + 1 := by positivity
  refine identityDisk hp hb hr p.diff
    (fun w hw => (q.diff w (subS h hw.1)).differentiableWithinAt) ?_
    ⟨hz,by simp⟩
  filter_upwards [p.germ, q.germ] with w hw hw' using
    fun h' => (hw h').trans (hw' (subS h h')).symm

theorem borelExtension : InverseSpec.borelExtensionType := by
  classical
  intro η r₀ F a hη hη' hr hf hg
  let J := Ioo (0 : ℝ) η
  have patches (b : J) := makePatch hη hη' hr hf hg b.property.1 b.property.2
  choose P hP using patches
  obtain ⟨b,hb,hb'⟩ := exists_between hη
  have sm := (hP ⟨b,hb,hb'⟩).2
  obtain ⟨r,hpos,hG⟩ := germDisk sm
  have cover (z : ℂ) (hz : z ∈ S η) : ∃ b : J, z ∈ S b := by
    obtain ⟨hn,ha⟩ := polar hη' hz
    obtain ⟨u,hu,hu'⟩ := exists_between ha
    exact ⟨⟨u,(abs_nonneg _).trans_lt hu,hu'⟩,ofArg hn hu⟩
  let B := fun z => if h : z ∈ S η then P (cover z h).choose z else borelGerm a z
  have eq (u : J) (z) (hz : z ∈ S u) : B z = P u z := by
    have hz' := subS u.property.2.le hz
    dsimp only [B]
    rw [dif_pos hz']
    let v := (cover z hz').choose
    rcases le_total v.val u.val with h|h
    · exact agree v.property.1 (v.property.2.trans hη') h (hP v).1 (hP u).1
        (cover z hz').choose_spec
    · exact (agree u.property.1 (u.property.2.trans hη') h (hP u).1 (hP v).1 hz).symm
  refine ⟨B,?_,?_,?_,?_⟩
  · unfold GevreySpec.HasBorelGerm
    filter_upwards [sm, ball_mem_nhds (0 : ℂ) hpos] with z hsum hz
    have he : B z = borelGerm a z := by
      by_cases h : z ∈ S η
      · obtain ⟨u,hu⟩ := cover z h
        rw [eq u z hu]
        exact identityDisk u.property.1 (u.property.2.trans hη') hpos (hP u).1.diff
          (hG.mono inter_subset_right) (hP u).1.germ ⟨hu,hz⟩
      · exact dif_neg h
    rw [he]
    exact hsum.hasSum
  · intro z hz
    obtain ⟨u,hu⟩ := cover z hz
    apply ((hP u).1.diff z hu).congr_of_eventuallyEq
    filter_upwards [(sectorOpen (u.property.2.trans hη')).mem_nhds hu] with w hw using eq u w hw
  · intro γ hγ hγ'
    obtain ⟨u,hu,hu'⟩ := exists_between hγ'
    let v : J := ⟨u,hγ.trans_lt hu,hu'⟩
    obtain ⟨C,K,hC,hK,H⟩ := (hP v).1.growth
    refine ⟨C,K,hC,hK,?_⟩
    rintro _ ⟨t,ht,ht',θ,hθ,rfl⟩
    have hz : polarPoint t θ ∈ S v := ⟨t,ht,ht',θ,lt_of_le_of_lt hθ hu,rfl⟩
    change ‖B (polarPoint t θ)‖ ≤ C * Real.exp (K * ‖polarPoint t θ‖)
    rw [eq v _ hz]
    exact H _ hz
  · intro β hp hb
    let u : J := ⟨β,hp,hb⟩
    obtain ⟨R,hR,H⟩ := (hP u).1.formula
    exact ⟨R,hR,fun L hl z hz => ⟨(H L hl z hz).1,(eq u z hz).trans (H L hl z hz).2⟩⟩

end JointExpansions.AN15.Watson
