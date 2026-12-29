import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.CommutatorSymbols
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
open Filter Topology Set
open scoped ContDiff
namespace JointExpansions.AN19.CommutatorSymbols
open RealPrincipal.Geometry

/-- At the terminal point pull one inverse power out of the square root.
The resulting polynomial in the inverse variable times the flat exponential is smooth. -/
theorem terminal_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
      expNegInvGlue z.1 * Real.sqrt (z.2 ^ 2 + 2 / z.1 ^ 2)) := by
  have hf : ContDiff ℝ ∞ (fun x : ℝ => x⁻¹ * expNegInvGlue x) := by
    simpa using (expNegInvGlue.contDiff_polynomial_eval_inv_mul
      (n := ⊤) (Polynomial.X : Polynomial ℝ))
  have he : (fun z : ℝ × ℝ =>
      expNegInvGlue z.1 * Real.sqrt (z.2 ^ 2 + 2 / z.1 ^ 2)) =
      (fun z => (z.1⁻¹ * expNegInvGlue z.1) * Real.sqrt (z.1^2 * z.2^2 + 2)) := by
    funext z
    by_cases h : 0 < z.1
    · have eq : z.1^2 * z.2^2 + 2 = z.1^2 * (z.2^2 + 2/z.1^2) := by
        field_simp
      rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
      field_simp
    · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt h)]
  rw [he]
  exact (hf.comp contDiff_fst).mul
    ((((contDiff_fst.pow 2).mul (contDiff_snd.pow 2)).add contDiff_const).sqrt
      (by intro z; dsimp; positivity))

theorem terminal_div_smooth :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ =>
      expNegInvGlue z.1 / Real.sqrt (z.2 ^ 2 + 2 / z.1 ^ 2)) := by
  have he : (fun z : ℝ × ℝ =>
      expNegInvGlue z.1 / Real.sqrt (z.2 ^ 2 + 2 / z.1 ^ 2)) =
      (fun z => (z.1 * expNegInvGlue z.1) / Real.sqrt (z.1^2 * z.2^2 + 2)) := by
    funext z
    by_cases h : 0 < z.1
    · have eq : z.1^2 * z.2^2 + 2 = z.1^2 * (z.2^2 + 2/z.1^2) := by
        field_simp
      rw [eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
      field_simp
    · simp [expNegInvGlue.zero_of_nonpos (le_of_not_gt h)]
  rw [he]
  exact (contDiff_fst.mul (expNegInvGlue.contDiff.comp contDiff_fst)).div
    ((((contDiff_fst.pow 2).mul (contDiff_snd.pow 2)).add contDiff_const).sqrt
      (by intro z; dsimp; positivity)) (by intro z; dsimp; positivity)

def damping (s : ℝ) (N : ℕ) (C B : ℝ) := 1 + C + (|2*s| + 2*N)*B

theorem coefficient_lower {s C B c β ε r t : ℝ} {N : ℕ} {h : ℝ → ℝ}
    (hc : |c| ≤ C) (hb : |β| ≤ B) (he : 0 ≤ ε) (hr : 0 ≤ r)
    (ha : Antitone h) (hh : 0 ≤ h t) :
    1 ≤ coefficient s (damping s N C B) N ε r c β h t := by
  have hw : 0 ≤ 2*(N:ℝ)*ε*r/(1+ε*r) := by positivity
  have hu : 2*(N:ℝ)*ε*r/(1+ε*r) ≤ 2*N := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hx : |2*s - 2*N*ε*r/(1+ε*r)| ≤ |2*s| + 2*N :=
    (abs_sub _ _).trans (add_le_add_right ((abs_of_nonneg hw).le.trans hu) _)
  have hy := mul_le_mul hx hb (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hy
  have hd : 2*deriv h t / h t ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
      (by norm_num) ha.deriv_nonpos) hh
  unfold coefficient damping
  linarith [le_abs_self c, neg_le_abs c, (le_abs_self _).trans hy]

theorem regularizer_deriv {r : ℝ → ℝ} {x v ε : ℝ} (N : ℕ)
    (hr : HasDerivAt r v x) (hp : 0 < 1+ε*r x) :
    HasDerivAt (fun u => regularizer N ε (r u))
      (-(N:ℝ) * ε * v / (1+ε*r x) * regularizer N ε (r x)) x := by
  have h := ((hr.const_mul ε).const_add 1).pow N
  have hi := h.inv (by simpa using (pow_pos hp N).ne')
  unfold regularizer
  convert hi using 1
  dsimp
  cases N with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one, pow_succ]
    field_simp

theorem factor {w H : ℝ} (hp : w ≠ 0 → 1 ≤ H) :
    w^2 = w / Real.sqrt H * (w * Real.sqrt H) ∧
    (w * Real.sqrt H)^2 = w^2 * H := by
  by_cases hw : w = 0
  · simp [hw]
  have hH : 0 < H := lt_of_lt_of_le zero_lt_one (hp hw)
  constructor
  · field_simp
  · rw [mul_pow, Real.sq_sqrt hH.le]

def core (s L : ℝ) (N : ℕ) (ε r t p : ℝ) :=
  r^s * regularizer N ε r * Real.exp (-L*t/2) * p

set_option maxHeartbeats 800000 in
theorem core_deriv {r t p : ℝ → ℝ} {x v ε : ℝ} (s L : ℝ) (N : ℕ)
    (hr : HasDerivAt r v x) (ht : HasDerivAt t 1 x) (hp : HasDerivAt p 0 x)
    (h : 0 < r x) (he : 0 ≤ ε) :
    HasDerivAt (fun u => core s L N ε (r u) (t u) (p u))
      (core s L N ε (r x) (t x) (p x) *
      ((s - N*ε*r x/(1+ε*r x))*(v/r x) - L/2)) x := by
  have hd := (((hr.rpow_const (p := s) (.inl h.ne')).mul
    (regularizer_deriv N hr (ε := ε) (by positivity))).mul
    (((ht.const_mul (-L)).div_const 2).exp)).mul hp
  unfold core
  convert hd using 1
  dsimp
  rw [Real.rpow_sub_one h.ne']
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem square_deriv {f t : ℝ → ℝ} {x m c : ℝ} {i h : ℝ → ℝ}
    (hf : HasDerivAt f (f x * m) x) (ht : HasDerivAt t 1 x)
    (hi : DifferentiableAt ℝ i (t x)) (hh : DifferentiableAt ℝ h (t x)) :
    HasDerivAt (fun u => (f u * h (t u) * i (t u))^2)
      (c * (f x * h (t x) * i (t x))^2 -
      ((f x * h (t x) * i (t x))^2 * (c - 2*m - 2*deriv h (t x)/h (t x)) +
      -2 * (f x * h (t x))^2 * i (t x) * deriv i (t x))) x := by
  have hd := ((hf.mul (hh.hasDerivAt.comp x ht)).mul (hi.hasDerivAt.comp x ht)).pow 2
  convert hd using 1
  · rfl
  simp only [Pi.mul_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  by_cases h0 : h (t x) = 0
  · simp [h0]
  field_simp
  ring

variable {n : ℕ}

def weight (k : Cuts n) (s L : ℝ) (N : ℕ) (ε : ℝ) (F : Phase n → Box n)
    (z : Phase n) :=
  core s L N ε (radial z) (F z).1 (k.side (F z).2) * k.dec (F z).1

theorem along {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {z v : Phase n} {f : Phase n → D} (hf : DifferentiableAt ℝ f z) :
    HasDerivAt (fun u : ℝ => f (z + u • v)) (fderiv ℝ f z v) 0 := by
  have hd : HasDerivAt (fun u : ℝ => z + u • v) v 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have h : HasFDerivAt f (fderiv ℝ f z) (z + (0:ℝ) • v) := by
    simpa using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 hd

set_option maxHeartbeats 800000 in
/-- Differentiate on the affine line tangent to the Hamilton vector at z.
The incoming derivative is kept outside the square, including where the cutoff vanishes. -/
theorem commutator {k : Cuts n} {q a : Phase n → ℝ}
    {F : Phase n → Box n} {z : Phase n} {s L ε : ℝ} {N : ℕ} (c : ℝ)
    (hi : ContDiff ℝ ∞ k.inc) (hd : ContDiff ℝ ∞ k.dec) (hp : ContDiff ℝ ∞ k.side)
    (hz : z.2 ≠ 0) (he : 0 ≤ ε) (hf : DifferentiableAt ℝ F z)
    (hF : fderiv ℝ F z (principalHamiltonField q z) = (1,0))
    (ha : DifferentiableAt ℝ a z)
    (hg : ∀ᶠ w in 𝓝 z, a w = (weight k s L N ε F w * k.inc (F w).1)^2) :
    let w := weight k s L N ε F z;
    let t := (F z).1;
    -hamiltonAction q a z + c * a z =
      (w*k.inc t)^2 * coefficient s L N ε (radial z) c
        (hamiltonAction q radial z / radial z) k.dec t +
      -2*w^2*k.inc t*deriv k.inc t := by
  let v := principalHamiltonField q z
  let γ := fun u : ℝ => z + u • v
  have g0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ v 0 := by
    simpa [γ] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hbox : HasDerivAt (F ∘ γ) (1,0) 0 := hF ▸ along (v := v) hf
  have ht : HasDerivAt (fun u => (F (γ u)).1) 1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ (Trans n)).hasFDerivAt.comp_hasDerivAt 0 hbox
  have hy : HasDerivAt (fun u => (F (γ u)).2) 0 0 :=
    (ContinuousLinearMap.snd ℝ ℝ (Trans n)).hasFDerivAt.comp_hasDerivAt 0 hbox
  have hside : HasDerivAt (fun u => k.side (F (γ u)).2) 0 0 := by
    simpa only [map_zero, Function.comp_def] using
      ((hp.differentiable (by simp) (F (γ 0)).2).hasFDerivAt.comp_hasDerivAt 0 hy)
  have hr : DifferentiableAt ℝ radial z := differentiableAt_snd.norm ℝ hz
  have hrad : HasDerivAt (fun u => radial (γ u)) (hamiltonAction q radial z) 0 :=
    along hr
  have hcore := core_deriv s L N hrad ht hside (by rw [g0]; exact norm_pos_iff.mpr hz) he
  have hsq := square_deriv (c := c) hcore ht
    (hi.differentiable (by simp) _) (hd.differentiable (by simp) _)
  have hlocal : ∀ᶠ u in 𝓝 (0:ℝ), a (γ u) =
      (weight k s L N ε F (γ u) * k.inc (F (γ u)).1)^2 :=
    hγ.continuousAt.tendsto.eventually (by rw [g0]; exact hg)
  have hval := (along (v := v) ha).unique (hsq.congr_of_eventuallyEq hlocal)
  rw [g0] at hval
  change hamiltonAction q a z = _ at hval
  dsimp only
  rw [hval, hg.self_of_nhds]
  unfold coefficient weight
  ring

theorem rising {a b : ℝ} (hab : a < b) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Monotone g ∧
      (∀ t ≤ a, g t = 0) ∧ (∀ t ≥ b, g t = 1) ∧ ∀ t, g t ∈ Icc (0:ℝ) 1 := by
  have hp := sub_pos.mpr hab
  refine ⟨fun t => Real.smoothTransition ((t-a)/(b-a)),
    Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _),
    fun x y h => Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hp.le),
    fun t ht => Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hp.le),
    fun t ht => Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ hp).mpr (by linarith)),
    fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩⟩

theorem falling {a b : ℝ} (hab : a < b) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ Antitone h ∧
      (∀ t ≤ a, h t = 1) ∧ (∀ t < b, 0 < h t) ∧ (∀ t ≥ b, h t = 0) ∧
      ∀ᶠ t in 𝓝[<] b, h t = Real.exp (-1/(b-t)) := by
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨g, hg, gm, gl, gr, gb⟩ := rising ham
  let h := fun t => 1 - g t * (1 - expNegInvGlue (b-t))
  have hu (x : ℝ) : expNegInvGlue x ≤ 1 := by
    by_cases hx : x ≤ 0
    · simp [expNegInvGlue.zero_of_nonpos hx]
    simp [expNegInvGlue, hx, Real.exp_le_one_iff, (lt_of_not_ge hx).le]
  refine ⟨h, contDiff_const.sub (hg.mul (contDiff_const.sub
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)))), ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    exact sub_le_sub_left (mul_le_mul (gm hxy)
      (sub_le_sub_left (expNegInvGlue.monotone (sub_le_sub_left hxy b)) 1)
      (sub_nonneg.mpr (hu _)) (gb _).1) _
  · intro t ht
    simp [h, gl t ht]
  · intro t ht
    have h1 := mul_le_mul_of_nonneg_right (gb t).2 (sub_nonneg.mpr (hu (b-t)))
    unfold h
    linarith [expNegInvGlue.pos_of_pos (sub_pos.mpr ht)]
  · intro t ht
    simp [h, gr t (hmb.le.trans ht), expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht)]
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hmb), self_mem_nhdsWithin]
      with t ht htb
    have ht' : t < b := htb
    simp [h, gr t (le_of_lt ht), expNegInvGlue, ht'.not_ge, div_eq_mul_inv]

theorem choose_cuts {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (hv : IsOpen V) (huv : u ≤ v) (hs : ∀ t ∈ Icc u v, (t,y) ∈ V)
    (hi : IsOpen I) (hy : (u,y) ∈ I) :
    ∃ k : Cuts n, Good k V I u v y ∧ ∀ r ≥ (3:ℝ)/2, k.high r = 1 := by
  obtain ⟨A,B,ha,hb,hA,hB,hV⟩ := generalized_tube_lemma
    (isCompact_Icc (a := u) (b := v)) (isCompact_singleton (x := y)) hv
      (by rintro ⟨t,w⟩ ⟨ht,hw⟩; obtain rfl : w = y := hw; exact hs t ht)
  obtain ⟨D,E,hd,he,hD,hE,hI⟩ := generalized_tube_lemma
    (isCompact_singleton (x := u)) (isCompact_singleton (x := y)) hi
      (by simpa using hy)
  obtain ⟨l, hlu, hl⟩ := mem_nhdsLE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds ((ha.inter hd).mem_nhds
      (show u ∈ A ∩ D from ⟨hA ⟨le_rfl,huv⟩,hD rfl⟩)))
  obtain ⟨r, hvr, hr⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (nhdsWithin_le_nhds (ha.mem_nhds (show v ∈ A from hA ⟨huv,le_rfl⟩)))
  obtain ⟨a,hla,hau⟩ := exists_between hlu
  obtain ⟨b,hvb,hbr⟩ := exists_between hvr
  obtain ⟨δ,hδ,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hb.inter he).mem_nhds (show y ∈ B ∩ E from ⟨hB rfl,hE rfl⟩))
  let ψ : ContDiffBump y := ⟨δ/2,δ,half_pos hδ,half_lt_self hδ⟩
  have hψ : tsupport ⇑ψ ⊆ B ∩ E := by rw [ψ.tsupport_eq]; exact hball
  obtain ⟨i,hi',im,il,ir,_⟩ := rising hla
  obtain ⟨d,hd',dm,dl,dp,dr,df⟩ := falling hbr
  obtain ⟨g,hg,_,gl,gr,_⟩ := rising (show (1:ℝ) < 3/2 by norm_num)
  refine ⟨⟨i,d,ψ,g,l,a,b,r,Metric.ball y (δ/2)⟩, ?_, gr⟩
  refine ⟨hla,hau,hvb,hbr,Metric.isOpen_ball,Metric.mem_ball_self (half_pos hδ),
    fun _ hw => ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw),
    ψ.hasCompactSupport, ?_, ?_, ψ.contDiff,hi',hd',hg,im,dm,il,ir,dl,dp,dr,df,gl,
    fun x hx => gr x (le_trans (by norm_num : (3:ℝ)/2 ≤ 2) hx)⟩
  · rintro ⟨t,w⟩ ⟨⟨ht,ht'⟩,hw⟩
    refine hV ⟨?_,(hψ hw).1⟩
    rcases le_total t u with h|h
    · exact (hl ⟨ht,h⟩).1
    rcases le_total t v with h'|h'
    · exact hA ⟨h,h'⟩
    exact hr ⟨h',ht'⟩
  · rintro ⟨t,w⟩ ⟨⟨ht,ht'⟩,hw⟩
    exact hI ⟨(hl ⟨ht,le_trans ht' hau.le⟩).2,(hψ hw).2⟩

theorem elliptic_weight {ξ : E n} {s L T t H : ℝ} (hl : 0 < L)
    (ht : t ≤ T) (hh : 1 ≤ H) (hξ : 2 ≤ ‖ξ‖) :
    Real.exp (-L*T/2) / 2^|s| * rho ξ ^ s ≤
      |‖ξ‖ ^ s * Real.exp (-L*t/2) * Real.sqrt H| := by
  have hp : 0 < ‖ξ‖ := by linarith
  have hρ : ‖ξ‖ ≤ rho ξ := by
    unfold rho
    exact Real.le_sqrt_of_sq_le (by linarith)
  have hρ' : rho ξ ≤ 2*‖ξ‖ := by
    unfold rho
    exact (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hpow : rho ξ ^ s ≤ 2^|s| * ‖ξ‖^s := by
    rcases le_total 0 s with h|h
    · rw [abs_of_nonneg h, ← Real.mul_rpow (by norm_num) hp.le]
      exact Real.rpow_le_rpow (hp.le.trans hρ) hρ' h
    · exact (Real.rpow_le_rpow_of_nonpos hp hρ h).trans
        (le_mul_of_one_le_left (by positivity) (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  have hex : Real.exp (-L*T/2) ≤ Real.exp (-L*t/2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hs : 1 ≤ Real.sqrt H := Real.le_sqrt_of_sq_le (by linarith)
  apply le_trans _ (le_abs_self _)
  apply le_trans _ (le_mul_of_one_le_right (by positivity) hs)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  exact (mul_le_mul hex hpow (Real.rpow_nonneg (hp.le.trans hρ) _) (Real.exp_pos _).le).trans
    (by apply le_of_eq; ring)


theorem beta_bound {W : Set (Phase n)} {q : Phase n → ℝ} (ho : IsOpen W)
    (hq : RealHomogeneousOn W 1 q) {z : Phase n} (hz : z ∈ W)
    (hn : z.2 ≠ 0) (hproj : cosphereProjection z ∈ W) :
    |hamiltonAction q radial z / radial z| ≤ ‖fderiv ℝ q (cosphereProjection z)‖ := by
  let a := ‖z.2‖⁻¹
  let g := fun x : E n => (x,z.2)
  have ha : 0 < a := inv_pos.mpr (norm_pos_iff.mpr hn)
  have hd : DifferentiableAt ℝ (q ∘ g) z.1 :=
    ((hq.1.differentiableOn (by simp) z hz).differentiableAt
      (ho.mem_nhds hz)).comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have he : (fun x => q (x,a • z.2)) =ᶠ[𝓝 z.1] fun x => a * (q ∘ g) x := by
    have hg : Continuous g := continuous_id.prodMk continuous_const
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ho.mem_nhds
      (show g z.1 ∈ W from hz))] with x hx
    simpa [g] using hq.2 (g x) hx a ha
  have hscaled : fderiv ℝ (fun x => q (x,a • z.2)) z.1 =
      a • fderiv ℝ (q ∘ g) z.1 := he.fderiv_eq.trans (fderiv_const_mul hd a)
  have hnorm : ‖fderiv ℝ (fun x => q (x,a • z.2)) z.1‖ ≤
      ‖fderiv ℝ q (cosphereProjection z)‖ := by
    have hq' := (hq.1.differentiableOn (by simp) _ hproj).differentiableAt
      (ho.mem_nhds hproj)
    have hlin : HasFDerivAt (fun x : E n => (x,a • z.2))
        (ContinuousLinearMap.inl ℝ (E n) (E n)) z.1 :=
      (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
    rw [show fderiv ℝ (fun x => q (x,a • z.2)) z.1 = _ from
      (hq'.hasFDerivAt.comp z.1 hlin).fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _
        zero_le_one (fun x => by simp)))
  rw [hscaled, norm_smul, Real.norm_eq_abs, abs_of_pos ha] at hnorm
  have hn' : DifferentiableAt ℝ (fun ξ : E n => ‖ξ‖) z.2 :=
    differentiableAt_id.norm ℝ hn
  have hrad : fderiv ℝ radial z =
      (fderiv ℝ (fun ξ : E n => ‖ξ‖) z.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n)) :=
    (hn'.hasFDerivAt.comp z (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt).fderiv
  unfold hamiltonAction
  rw [hrad, ContinuousLinearMap.comp_apply, abs_div, radial, abs_norm, div_eq_inv_mul]
  apply le_trans _ hnorm
  apply mul_le_mul_of_nonneg_left _ ha.le
  change |fderiv ℝ (fun ξ : E n => ‖ξ‖) z.2 (-gradient (q ∘ g) z.1)| ≤ _
  rw [← Real.norm_eq_abs]
  apply le_trans (ContinuousLinearMap.le_of_opNorm_le _ (norm_fderiv_le_of_lipschitz ℝ
    (x₀ := z.2) lipschitzWith_one_norm) _)
  simp [gradient]

theorem tube_bounds {U : Set (E n)} {q c : Phase n → ℝ} {W : Set (Phase n)}
    {V K : Set (Box n)} {F : Phase n → Box n}
    (h : HamiltonFlowBox U q W V F) (hc : IsSymbol U 0 (fun z => (c z : ℂ)))
    (hk : IsCompact K) (hs : K ⊆ V) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ z ∈ W, F z ∈ K →
      |c z| ≤ C ∧ |hamiltonAction q radial z / radial z| ≤ B := by
  obtain ⟨⟨ho,hu,_⟩,hv,hq,_,_,_,_,G,hg,hgv,hgf⟩ := h
  have hGK := hk.image_of_continuousOn (hg.continuousOn.mono hs)
  have hGW : G '' K ⊆ W := by
    rintro _ ⟨v,hv',rfl⟩
    exact (hgv v (hs hv')).1
  obtain ⟨B,hB⟩ := hGK.exists_bound_of_continuousOn
    ((hq.1.continuousOn_fderiv_of_isOpen ho (by simp)).mono hGW)
  have hKU : Prod.fst '' (G '' K) ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hu (hGW hz)).1
  obtain ⟨C,hC,hc'⟩ := hc.2.2 _ hKU (hGK.image continuous_fst) 0 0
  refine ⟨C,max B 0,hC,le_max_right _ _,fun z hz hk' => ?_⟩
  have hmem : cosphereProjection z ∈ G '' K := ⟨F z,hk',hgf z hz⟩
  constructor
  · have hbase : z.1 ∈ Prod.fst '' (G '' K) := ⟨_,hmem,rfl⟩
    have hz0 : coords (0 : MI n) = [] := by
      unfold coords
      induction List.finRange n with
      | nil => rfl
      | cons i l ih => simp_all only [List.flatMap_cons,Pi.zero_apply,List.replicate_zero,List.nil_append]
    simpa [mixed,partials,hz0] using hc' z.1 hbase z.2
  · exact (beta_bound ho hq hz (hu hz).2 (hGW hmem)).trans
      ((hB _ hmem).trans (le_max_left _ _))

structure Data (n : ℕ) where
  W : Set (Phase n)
  F : Phase n → Box n
  q : Phase n → ℝ
  c : Phase n → ℝ
  k : Cuts n
  s : ℝ
  L : ℝ
  N : ℕ

namespace Data
variable (p : Data n)

def w (ε : ℝ) (z : Phase n) :=
  p.W.indicator (fun x => p.k.high (radial x) * weight p.k p.s p.L p.N ε p.F x) z

def H (ε : ℝ) (z : Phase n) :=
  coefficient p.s p.L p.N ε (radial z) (p.c z)
    (hamiltonAction p.q radial z / radial z) p.k.dec (p.F z).1

def a (ε : ℝ) (z : Phase n) := (p.w ε z * p.k.inc (p.F z).1)^2
def b (ε : ℝ) (z : Phase n) := p.w ε z * p.k.inc (p.F z).1 * Real.sqrt (p.H ε z)
def d (ε : ℝ) (z : Phase n) := p.w ε z * p.k.inc (p.F z).1 / Real.sqrt (p.H ε z)
def e (ε : ℝ) (z : Phase n) :=
  -2 * p.w ε z ^ 2 * p.k.inc (p.F z).1 * deriv p.k.inc (p.F z).1

def estimates : Prop :=
  Family (2*p.s) (2*p.N) p.a ∧ Family p.s p.N p.b ∧
  Family p.s p.N p.d ∧ Family (2*p.s) (2*p.N) p.e

theorem w_eq {z : Phase n} (ε : ℝ) (hz : z ∈ p.W) :
    p.w ε z = p.k.high (radial z) * radial z ^ p.s * regularizer p.N ε (radial z) *
      Real.exp (-p.L*(p.F z).1/2) * p.k.side (p.F z).2 * p.k.dec (p.F z).1 := by
  simp only [w,indicator_of_mem hz,weight,core,mul_assoc]

theorem support {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (hk : Good p.k V I u v y) {ε : ℝ} {z : Phase n}
    (hn : p.w ε z * p.k.inc (p.F z).1 ≠ 0) :
    z ∈ p.W ∧ p.F z ∈ Icc p.k.left p.k.right ×ˢ tsupport p.k.side ∧ 1 ≤ radial z := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,_,_,_,hr,_,hf,_⟩ := hk
  have hz : z ∈ p.W := by
    by_contra h
    simp [w,h] at hn
  rw [p.w_eq ε hz] at hn
  refine ⟨hz,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · by_contra! h
    simp [hl _ h.le] at hn
  · by_contra! h
    simp [hr _ h.le] at hn
  · apply subset_closure
    intro h
    simp [h] at hn
  · by_contra! h
    simp [hf _ h.le] at hn

end Data

def Data.control (p : Data n) : Prop :=
  ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ p.L = damping p.s p.N C B ∧
    ∀ z ∈ p.W, p.F z ∈ Icc p.k.left p.k.right ×ˢ tsupport p.k.side →
      |p.c z| ≤ C ∧ |hamiltonAction p.q radial z / radial z| ≤ B

/-- Intermediate reduction for the explicit witnesses. The final proof discharges
this condition via joint smoothness and the scaled derivative estimates below. -/
def FamilyProblem : Prop :=
  ∀ {n : ℕ} (p : Data n) {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n},
    HamiltonFlowBox U p.q p.W V p.F → IsSymbol U 0 (fun z => (p.c z : ℂ)) →
    Good p.k V I u v y → u ≤ v → p.control →
    (∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ p.W,
      p.F z ∈ Icc p.k.left p.k.right ×ˢ tsupport p.k.side ∧ 1 ≤ radial z →
        1 ≤ p.H ε z) → p.estimates

set_option maxHeartbeats 1500000 in
theorem construct_of_estimates (est : FamilyProblem) : Expected.construct := by
  intro n U q c W V I F u v y h hc huv hs hi hy s N
  obtain ⟨k,hk,hhi⟩ := choose_cuts h.2.1 huv hs hi hy
  have hkCopy := hk
  obtain ⟨hl,ha,hb,hr,ho,hy',hsmall,hcomp,hsub,_,hside,hinc,hdec,_,_,hanti,
    _,hstop,hstart,hpos,hzero,_,_,hhigh⟩ := hkCopy
  obtain ⟨C,B,hC,hB,htube⟩ := tube_bounds h hc
    (isCompact_Icc.prod (show IsCompact (tsupport k.side) from hcomp)) hsub
  let L := damping s N C B
  have hL : 0 < L := by unfold L damping; positivity
  let p : Data n := ⟨W,F,q,c,k,s,L,N⟩
  have hH : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ W,
      F z ∈ Icc k.left k.right ×ˢ tsupport k.side ∧ 1 ≤ radial z → 1 ≤ p.H ε z := by
    intro ε he z hz hz'
    obtain ⟨hcz,hβ⟩ := htube z hz hz'.1
    apply coefficient_lower hcz hβ he.1 (norm_nonneg _) hanti
    rcases lt_or_ge (F z).1 k.right with ht|ht
    · exact (hpos _ ht).le
    · exact (hzero _ ht).ge
  obtain ⟨fa,fb,fd,fe⟩ := est p h hc hk huv ⟨C,B,hC,hB,rfl,htube⟩ hH
  refine ⟨k,L,p.a,p.b,p.d,p.e,hk,hL,fa,fb,fd,fe,?_,?_⟩
  · intro ε he z
    have hfactor := factor (w := p.w ε z * k.inc (F z).1) (H := p.H ε z)
      (fun hn => let hh := p.support hk hn; hH ε he z hh.1 hh.2)
    refine ⟨?_,?_,hfactor.1⟩
    · intro hz
      have hw : p.w ε z = 0 := indicator_of_notMem hz _
      simp [Data.a,Data.b,Data.d,Data.e,hw]
    · intro hz
      dsimp only
      refine ⟨hH ε he z hz,?_,?_,?_,?_,?_⟩
      · unfold Data.a
        rw [p.w_eq ε hz]
      · unfold Data.b
        rw [p.w_eq ε hz]
        rfl
      · unfold Data.d
        rw [p.w_eq ε hz]
        rfl
      · unfold Data.e
        rw [p.w_eq ε hz]
      intro h2
      have hlocal : ∀ᶠ x in 𝓝 z, p.a ε x =
          (weight k s L N ε F x * k.inc (F x).1)^2 := by
        have hcont : Continuous (radial (n := n)) := continuous_snd.norm
        filter_upwards [h.1.1.mem_nhds hz, hcont.continuousAt.eventually
          (lt_mem_nhds (show (3:ℝ)/2 < radial z by linarith))] with x hx hx'
        simp only [Data.a, Data.w, p, indicator_of_mem hx, hhi _ (le_of_lt hx'),one_mul]
      have hdiff := (h.2.2.2.1.differentiableOn (by simp) z hz).differentiableAt
        (h.1.1.mem_nhds hz)
      have heq := commutator (s := s) (L := L) (N := N) (c z) hinc hdec hside
        (h.1.2.1 hz).2 he.1 hdiff (h.2.2.2.2.2.2.1 z hz)
        ((fa.1 ε he).differentiable (by simp) z) hlocal
      have hw : p.w ε z = weight k s L N ε F z := by
        simp only [Data.w,p,indicator_of_mem hz,hhigh _ h2,one_mul]
      unfold Data.e
      rw [show p.b ε z ^ 2 = _ from hfactor.2, hw]
      exact heq
  · refine ⟨Real.exp (-L*k.start/2) / 2^|s|, by positivity, ?_⟩
    intro z hz hz' h2
    have hmem : (F z).2 ∈ tsupport k.side := by
      apply subset_closure
      exact (hsmall _ hz'.2).trans_ne one_ne_zero
    have hp := hH 0 ⟨le_rfl,zero_le_one⟩ z hz
      ⟨⟨⟨(hl.trans hz'.1.1).le,(hz'.1.2.trans hr).le⟩,hmem⟩,by linarith⟩
    have hw : p.w 0 z = radial z ^ s * Real.exp (-L*(F z).1/2) := by
      rw [p.w_eq 0 hz]
      simp [p,regularizer,hhigh _ h2,hsmall _ hz'.2,hstart _ hz'.1.2.le]
    unfold Data.b
    rw [hw,show p.k.inc (p.F z).1 = 1 from hstop _ hz'.1.1.le,mul_one]
    exact elliptic_weight hL hz'.1.2.le hp h2

theorem smooth_phase_jet {a : ℝ → Phase n → ℝ} {z : ℝ × Phase n}
    (ha : ContDiffAt ℝ ∞ (Function.uncurry a) z) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun w : ℝ × Phase n => iteratedFDeriv ℝ j (a w.1) w.2) z := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ (Phase n) ℝ).symm.contDiff.contDiffAt.comp z ha
  | succ j ih =>
    let f := fun w : ℝ × Phase n => iteratedFDeriv ℝ j (a w.1)
    have hf : ContDiffAt ℝ ∞ (Function.uncurry f) (z,z.2) :=
      ih.comp (z,z.2) ((contDiffAt_fst.fst).prodMk contDiffAt_snd)
    have h := hf.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ
      (fun _ : Fin (j+1) => Phase n) ℝ).symm.contDiff.contDiffAt.comp z h

theorem smooth_limit {a : ℝ → Phase n → ℝ}
    (ha : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry a) (0,z)) (j : ℕ) :
    TendstoLocallyUniformly (fun ε => iteratedFDeriv ℝ j (a ε))
      (iteratedFDeriv ℝ j (a 0)) (𝓝[>] 0) := by
  rw [tendstoLocallyUniformly_iff_forall_tendsto]
  intro x
  have h := (smooth_phase_jet (ha x) j).continuousAt.tendsto
  have h1 : Tendsto (fun w : ℝ × Phase n => ((0:ℝ),w.2)) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x)
      (𝓝 (0,x)) := tendsto_const_nhds.prodMk_nhds tendsto_snd
  have h2 : Tendsto (fun w : ℝ × Phase n => w) (𝓝[>] (0:ℝ) ×ˢ 𝓝 x)
      (𝓝 (0,x)) := (tendsto_fst.mono_right nhdsWithin_le_nhds).prodMk_nhds tendsto_snd
  exact ((h.comp h1).prodMk_nhds (h.comp h2)).mono_right (nhds_le_uniformity _)

theorem terminal_eq {h : ℝ → ℝ} {b : ℝ}
    (hzero : ∀ t ≥ b, h t = 0)
    (hflat : ∀ᶠ t in 𝓝[<] b, h t = Real.exp (-1 / (b - t))) :
    ∀ᶠ t in 𝓝 b, h t = expNegInvGlue (b-t) ∧
      (t < b → - (2*deriv h t / h t) = 2/(b-t)^2) := by
  obtain ⟨a,hab,ha⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hflat
  filter_upwards [lt_mem_nhds hab] with t ht
  rcases lt_or_ge t b with ht'|ht'
  · have he : h =ᶠ[𝓝 t] (fun x => Real.exp (-1/(b-x))) :=
      Filter.eventually_of_mem (Ioo_mem_nhds ht ht') (fun _ hx => ha hx)
    have hd := ((hasDerivAt_const t (-1:ℝ)).div ((hasDerivAt_id' t).const_sub b) (sub_pos.mpr ht').ne').exp
    simp only [Pi.div_apply] at hd
    rw [he.deriv_eq, he.self_of_nhds,hd.deriv]
    constructor
    · simp [expNegInvGlue,ht'.not_ge,div_eq_mul_inv]
    · intro _
      field_simp
      ring
  · rw [hzero _ ht',expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr ht')]
    simp [ht'.not_gt]

theorem absorbed_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {g t : D → ℝ} {x : D} {h : ℝ → ℝ} {b : ℝ}
    (hg : ContDiffAt ℝ ∞ g x) (ht : ContDiffAt ℝ ∞ t x)
    (hh : ContDiff ℝ ∞ h) (hpos : ∀ r < b, 0 < h r) (hzero : ∀ r ≥ b, h r = 0)
    (hflat : ∀ᶠ r in 𝓝[<] b, h r = Real.exp (-1 / (b-r)))
    (hH : 1 ≤ g x - 2 * deriv h (t x) / h (t x)) :
    ContDiffAt ℝ ∞ (fun y => h (t y) * Real.sqrt (g y - 2 * deriv h (t y) / h (t y))) x ∧
    ContDiffAt ℝ ∞ (fun y => h (t y) / Real.sqrt (g y - 2 * deriv h (t y) / h (t y))) x := by
  rcases lt_trichotomy (t x) b with hl|he|hr
  · have hd := hh.contDiffAt.comp x ht
    have hd' := (ContDiff.deriv' (n := ∞) (by simpa using hh : ContDiff ℝ (∞+1) h)).contDiffAt.comp x ht
    have hne : g x - 2 * deriv h (t x) / h (t x) ≠ 0 := by linarith
    have hs := (hg.sub ((contDiffAt_const.mul hd').div hd (hpos _ hl).ne')).sqrt hne
    exact ⟨hd.mul hs,hd.div hs (Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one hH)).ne'⟩
  · have hp : 0 < g x := by
      rw [hzero _ he.ge,div_zero,sub_zero] at hH
      linarith
    have hz := (contDiffAt_const (c := b) |>.sub ht).prodMk (hg.sqrt hp.ne')
    have hev : ∀ᶠ y in 𝓝 x, h (t y) = expNegInvGlue (b-t y) ∧
        (t y < b → -(2 * deriv h (t y) / h (t y)) = 2/(b-t y)^2) :=
      ht.continuousAt.tendsto.eventually (by rw [he]; exact terminal_eq hzero hflat)
    constructor
    · apply (terminal_smooth.contDiffAt.comp x hz).congr_of_eventuallyEq
      filter_upwards [hev,hg.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
      dsimp
      by_cases l : t y < b
      · rw [sub_eq_add_neg,hy.2 l,hy.1,Real.sq_sqrt (le_of_lt hy')]
      · rw [← hy.1,hzero _ (le_of_not_gt l),zero_mul,zero_mul]
    · apply (terminal_div_smooth.contDiffAt.comp x hz).congr_of_eventuallyEq
      filter_upwards [hev,hg.continuousAt.eventually (lt_mem_nhds hp)] with y hy hy'
      dsimp
      by_cases l : t y < b
      · rw [sub_eq_add_neg,hy.2 l,hy.1,Real.sq_sqrt (le_of_lt hy')]
      · rw [← hy.1,hzero _ (le_of_not_gt l),zero_div,zero_div]
  · constructor
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hr)] with y hy
      rw [hzero _ hy.le,zero_mul]
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [ht.continuousAt.eventually (lt_mem_nhds hr)] with y hy
      rw [hzero _ hy.le,zero_div]

theorem smooth_hamilton_radial {q : Phase n → ℝ} {z : Phase n}
    (hq : ContDiffAt ℝ ∞ q z) (hn : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (hamiltonAction q radial) z := by
  have hx : ContDiffAt ℝ ∞ (fun w : Phase n => fderiv ℝ (fun x => q (x,w.2)) w.1) z :=
    ContDiffAt.fderiv (f := fun w : Phase n => fun x => q (x,w.2))
      (hq.comp (z,z.1) (contDiffAt_snd.prodMk contDiffAt_fst.snd)) contDiffAt_fst (by simp)
  have hξ : ContDiffAt ℝ ∞ (fun w : Phase n => fderiv ℝ (fun ξ => q (w.1,ξ)) w.2) z :=
    ContDiffAt.fderiv (f := fun w : Phase n => fun ξ => q (w.1,ξ))
      (hq.comp (z,z.2) (contDiffAt_fst.fst.prodMk contDiffAt_snd)) contDiffAt_snd (by simp)
  have hdual := (InnerProductSpace.toDual ℝ (E n)).symm.contDiff (n := ∞)
  have hv : ContDiffAt ℝ ∞ (principalHamiltonField q) z :=
    (hdual.contDiffAt.comp z hξ).prodMk (hdual.contDiffAt.comp z hx).neg
  have hr : ContDiffAt ℝ ∞ radial z := contDiffAt_snd.norm ℝ hn
  exact (hr.fderiv_right (by simp)).clm_apply hv

namespace Data
variable (p : Data n)

def active : Set (Phase n) :=
  {z | z ∈ p.W ∧ p.F z ∈ Icc p.k.left p.k.right ×ˢ tsupport p.k.side ∧ 1 ≤ radial z}

theorem inactive {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (h : HamiltonFlowBox U p.q p.W V p.F) (hk : Good p.k V I u v y)
    {z : Phase n} (hz : z ∉ p.active) :
    ∀ᶠ w in 𝓝 z, w ∉ p.active := by
  have hrad : Continuous (radial (n := n)) := continuous_snd.norm
  by_cases hr : radial z < 1
  · filter_upwards [hrad.continuousAt.eventually (gt_mem_nhds hr)] with w hw
    exact fun h' => hw.not_ge h'.2.2
  have hn : 0 < radial z := lt_of_lt_of_le zero_lt_one (le_of_not_gt hr)
  have hproj : ContinuousAt cosphereProjection z :=
    continuousAt_fst.prodMk ((hrad.continuousAt.inv₀ hn.ne').smul continuousAt_snd)
  let K := Icc p.k.left p.k.right ×ˢ tsupport p.k.side
  obtain ⟨_,_,_,_,_,_,_,hcomp,hsub,_⟩ := hk
  obtain ⟨⟨_,_,hcone⟩,_,_,_,_,hhom,_,G,hg,hgv,hgf⟩ := h
  have hc : IsCompact (G '' K) :=
    (isCompact_Icc.prod (show IsCompact (tsupport p.k.side) from hcomp)).image_of_continuousOn
      (hg.continuousOn.mono hsub)
  have hout : cosphereProjection z ∉ G '' K := by
    rintro ⟨w,hw,he⟩
    have hm := (hgv _ (hsub hw)).1
    have heq : ((G w).1, radial z • (G w).2) = z := by
      rw [he]
      simp [cosphereProjection,← show ‖z.2‖ = radial z from rfl,smul_inv_smul₀
        (show ‖z.2‖ ≠ 0 from hn.ne')]
    have hz' := hcone _ hm _ hn
    have hf := hhom _ hm _ hn
    rw [heq] at hz' hf
    exact hz ⟨hz',by rw [hf,(hgv _ (hsub hw)).2.2]; exact hw,le_of_not_gt hr⟩
  filter_upwards [hproj.eventually (hc.isClosed.isOpen_compl.mem_nhds hout)] with w hw
  exact fun h' => hw ⟨_,h'.2.1,hgf _ h'.1⟩

def smoothAt (x : ℝ × Phase n) : Prop :=
  ContDiffAt ℝ ∞ (Function.uncurry p.a) x ∧ ContDiffAt ℝ ∞ (Function.uncurry p.b) x ∧
  ContDiffAt ℝ ∞ (Function.uncurry p.d) x ∧ ContDiffAt ℝ ∞ (Function.uncurry p.e) x

set_option maxHeartbeats 1200000 in
theorem smooth_active {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (h : HamiltonFlowBox U p.q p.W V p.F) (hc : IsSymbol U 0 (fun z => (p.c z : ℂ)))
    (hk : Good p.k V I u v y) {x : ℝ × Phase n} (he : 0 ≤ x.1)
    (hz : x.2 ∈ p.W) (hH : 1 ≤ p.H x.1 x.2) : p.smoothAt x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hside,hinc,hdec,hhigh,_,_,_,_,_,hpos,hzero,hflat,_⟩ := hk
  have hn : x.2.2 ≠ 0 := (h.1.2.1 hz).2
  have hW := h.1.1.mem_nhds hz
  have hq := h.2.2.1.1.contDiffAt hW
  have hF := (h.2.2.2.1.contDiffAt hW).comp x contDiffAt_snd
  have hU : x.2 ∈ U ×ˢ (univ : Set (E n)) := ⟨(h.1.2.1 hz).1,trivial⟩
  have hc' : ContDiffAt ℝ ∞ p.c x.2 := by
    simpa [Function.comp_def] using Complex.reCLM.contDiff.contDiffAt.comp x.2
      (hc.2.1.contDiffAt ((hc.1.prod isOpen_univ).mem_nhds hU))
  let r := fun w : ℝ × Phase n => radial w.2
  let t := fun w : ℝ × Phase n => (p.F w.2).1
  have hr : ContDiffAt ℝ ∞ r x := contDiffAt_snd.snd.norm ℝ hn
  have ht : ContDiffAt ℝ ∞ t x := hF.fst
  have hp : 0 < r x := norm_pos_iff.mpr hn
  have hd : 0 < 1+x.1*r x := by positivity
  let g := fun w : ℝ × Phase n => p.L + p.c w.2 -
    (2*p.s - 2*p.N*w.1*r w/(1+w.1*r w))*(hamiltonAction p.q radial w.2 / r w)
  have hg : ContDiffAt ℝ ∞ g x :=
    (contDiffAt_const.add (hc'.comp x contDiffAt_snd)).sub
      ((contDiffAt_const.sub (((contDiffAt_const.mul contDiffAt_fst).mul hr).div
        (contDiffAt_const.add (contDiffAt_fst.mul hr)) hd.ne')).mul
        (((smooth_hamilton_radial hq hn).comp x contDiffAt_snd).div hr hp.ne'))
  obtain ⟨hb,hd'⟩ := absorbed_smooth hg ht hdec hpos hzero hflat hH
  let base := fun w : ℝ × Phase n => p.k.high (r w) *
    core p.s p.L p.N w.1 (r w) (t w) (p.k.side (p.F w.2).2)
  have hj : ContDiffAt ℝ ∞ (fun w => regularizer p.N w.1 (r w)) x :=
    ((contDiffAt_const.add (contDiffAt_fst.mul hr)).pow p.N).inv (pow_pos hd _).ne'
  have hbase : ContDiffAt ℝ ∞ base x :=
    (hhigh.contDiffAt.comp x hr).mul ((((hr.rpow_const_of_ne hp.ne').mul hj).mul
      ((contDiffAt_const.mul ht).div_const _).exp).mul (hside.contDiffAt.comp x hF.snd))
  have hw : Function.uncurry p.w =ᶠ[𝓝 x] fun w => base w * p.k.dec (t w) := by
    filter_upwards [continuousAt_snd.preimage_mem_nhds hW] with w hw
    simp only [Function.uncurry,Data.w,indicator_of_mem (show w.2 ∈ p.W from hw),
      weight,base,r,t,mul_assoc]
  have hws : ContDiffAt ℝ ∞ (Function.uncurry p.w) x :=
    (hbase.mul (hdec.contDiffAt.comp x ht)).congr_of_eventuallyEq hw
  have hi := hinc.contDiffAt.comp x ht
  have hi' := (ContDiff.deriv' (n := ∞) (by simpa using hinc :
    ContDiff ℝ (∞+1) p.k.inc)).contDiffAt.comp x ht
  refine ⟨(hws.mul hi).pow 2,?_,?_,((contDiffAt_const.mul (hws.pow 2)).mul hi).mul hi'⟩
  · apply ((hbase.mul hi).mul hb).congr_of_eventuallyEq
    filter_upwards [hw] with w hw'
    change p.w w.1 w.2 * p.k.inc (t w) * Real.sqrt (p.H w.1 w.2) =
      base w * p.k.inc (t w) * (p.k.dec (t w) * Real.sqrt (p.H w.1 w.2))
    change p.w w.1 w.2 = _ at hw'
    rw [hw']
    ring
  · apply ((hbase.mul hi).mul hd').congr_of_eventuallyEq
    filter_upwards [hw] with w hw'
    change p.w w.1 w.2 * p.k.inc (t w) / Real.sqrt (p.H w.1 w.2) =
      base w * p.k.inc (t w) * (p.k.dec (t w) / Real.sqrt (p.H w.1 w.2))
    change p.w w.1 w.2 = _ at hw'
    rw [hw']
    ring

theorem joint {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (h : HamiltonFlowBox U p.q p.W V p.F) (hc : IsSymbol U 0 (fun z => (p.c z : ℂ)))
    (hk : Good p.k V I u v y) {x : ℝ × Phase n} (he : 0 ≤ x.1)
    (hH : x.2 ∈ p.active → 1 ≤ p.H x.1 x.2) : p.smoothAt x := by
  by_cases hz : x.2 ∈ p.active
  · exact p.smooth_active h hc hk he hz.1 (hH hz)
  have hall : ∀ᶠ w : ℝ × Phase n in 𝓝 x,
      p.a w.1 w.2 = 0 ∧ p.b w.1 w.2 = 0 ∧ p.d w.1 w.2 = 0 ∧ p.e w.1 w.2 = 0 := by
    filter_upwards [continuousAt_snd.eventually (p.inactive h hk hz)] with w hw
    have hn : p.w w.1 w.2 * p.k.inc (p.F w.2).1 = 0 := by
      by_contra hn
      exact hw (p.support hk hn)
    rcases mul_eq_zero.mp hn with hl|hl <;> simp [a,b,d,e,hl]
  exact ⟨contDiffAt_const.congr_of_eventuallyEq (hall.mono fun _ hw => hw.1),
    contDiffAt_const.congr_of_eventuallyEq (hall.mono fun _ hw => hw.2.1),
    contDiffAt_const.congr_of_eventuallyEq (hall.mono fun _ hw => hw.2.2.1),
    contDiffAt_const.congr_of_eventuallyEq (hall.mono fun _ hw => hw.2.2.2)⟩

end Data

def Bounds (m gain : ℝ) (a : ℝ → Phase n → ℝ) : Prop :=
  (∀ α β : MI n, ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Icc (0:ℝ) 1, ∀ z : Phase n,
    ‖mixed α β (fun w => (a ε w : ℂ)) z‖ ≤ C * rho z.2 ^ (m - (∑ i, β i : ℕ))) ∧
  ∀ ε ∈ Ioc (0:ℝ) 1, symbolBounds univ (m-gain) (fun w => (a ε w : ℂ))

theorem family_of_bounds {a : ℝ → Phase n → ℝ} {m gain : ℝ}
    (hs : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z, ContDiffAt ℝ ∞ (Function.uncurry a) (ε,z))
    (hb : Bounds m gain a) : Family m gain a := by
  have hall : ∀ ε ∈ Icc (0:ℝ) 1, ContDiff ℝ ∞ (a ε) := by
    intro ε he
    exact contDiff_iff_contDiffAt.mpr fun z =>
      (hs ε he z).comp z (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨hall,hb.1,?_,smooth_limit (hs 0 ⟨le_rfl,zero_le_one⟩)⟩
  intro ε he
  exact ⟨isOpen_univ,(Complex.ofRealCLM.contDiff.comp
    (hall ε ⟨he.1.le,he.2⟩)).contDiffOn,hb.2 ε he⟩

def BoundsProblem : Prop :=
  ∀ {n : ℕ} (p : Data n) {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n},
    HamiltonFlowBox U p.q p.W V p.F → IsSymbol U 0 (fun z => (p.c z : ℂ)) →
    Good p.k V I u v y → u ≤ v → p.control →
    (∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ p.active, 1 ≤ p.H ε z) →
    Bounds (2*p.s) (2*p.N) p.a ∧ Bounds p.s p.N p.b ∧
    Bounds p.s p.N p.d ∧ Bounds (2*p.s) (2*p.N) p.e

theorem construct_of_bounds (hb : BoundsProblem) : Expected.construct := by
  apply construct_of_estimates
  intro n p U V I u v y h hc hk huv hcontrol hH
  have H : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ p.active, 1 ≤ p.H ε z :=
    fun ε he z hz => hH ε he z hz.1 hz.2
  have hj : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z, p.smoothAt (ε,z) :=
    fun ε he z => p.joint h hc hk he.1 (H ε he z)
  obtain ⟨ha,hb',hd,he⟩ := hb p h hc hk huv hcontrol H
  exact ⟨family_of_bounds (fun ε hε z => (hj ε hε z).1) ha,
    family_of_bounds (fun ε hε z => (hj ε hε z).2.1) hb',
    family_of_bounds (fun ε hε z => (hj ε hε z).2.2.1) hd,
    family_of_bounds (fun ε hε z => (hj ε hε z).2.2.2) he⟩


namespace Scaled
open Bookkeeping
open private word len compose splitMI zeroWord degAdd sm from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C01_02

variable {ι : Type} {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

structure Sample (ι : Type) (n : ℕ) where
  z : ι → Phase n
  R : ι → ℝ
  pos : ∀ i, 0 < R i

variable (S : Sample ι n)

def scaledD (d : ℕ) (v : Phase n) (X : ι → Phase n → D) (i : ι) (w : Phase n) :=
  S.R i ^ d • fderiv ℝ (X i) w v

def Step (v : Phase n) (d : ℕ) : Prop :=
  ∃ α β : MI n, degree α + degree β = 1 ∧ degree β = d ∧
    word α β = [v]

def Basic (X : ι → Phase n → D) :=
  (∀ i, ContDiffAt ℝ ∞ (X i) (S.z i)) ∧ ∃ M : ℝ, ∀ i, ‖X i (S.z i)‖ ≤ M

/-- The scale is frozen at each sample point. A frequency derivative is multiplied
by the scale, while a base derivative has weight one. -/
def Jet (X : ι → Phase n → D) : ℕ → Prop
  | 0 => Basic S X
  | k+1 => Basic S X ∧ ∀ v d, Step v d → Jet (scaledD S d v X) k

theorem Jet.basic {X : ι → Phase n → D} {k : ℕ} (h : Jet S X k) : Basic S X := by
  cases k with
  | zero => exact h
  | succ k => exact h.1

theorem Jet.mono {X : ι → Phase n → D} {k : ℕ} (h : Jet S X (k+1)) : Jet S X k := by
  induction k generalizing X with
  | zero => exact h.1
  | succ k ih => exact ⟨h.1,fun v d hd => ih (h.2 v d hd)⟩

theorem Jet.congr {X Y : ι → Phase n → D} {k : ℕ}
    (hx : Jet S X k) (he : ∀ i, Y i =ᶠ[𝓝 (S.z i)] X i) : Jet S Y k := by
  induction k generalizing X Y with
  | zero =>
    obtain ⟨hs,M,hM⟩ := Jet.basic S hx
    exact ⟨fun i => (hs i).congr_of_eventuallyEq (he i),M,
      fun i => by rw [(he i).self_of_nhds]; exact hM i⟩
  | succ k ih =>
    obtain ⟨hs,M,hM⟩ := Jet.basic S hx
    refine ⟨⟨fun i => (hs i).congr_of_eventuallyEq (he i),M,
      fun i => by rw [(he i).self_of_nhds]; exact hM i⟩,fun v d hd => ih (hx.2 v d hd) ?_⟩
    intro i
    filter_upwards [(he i).fderiv (𝕜 := ℝ)] with w hw
    simp [scaledD,hw]

theorem near_diff {x : G} {f : G → D} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
  ((h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)).mono
    (fun _ hy => hy.differentiableAt (by simp))

theorem Jet.prod {X : ι → Phase n → D} {Y : ι → Phase n → G} {k : ℕ}
    (hx : Jet S X k) (hy : Jet S Y k) :
    Jet S (fun i w => (X i w,Y i w)) k := by
  have hb {X : ι → Phase n → D} {Y : ι → Phase n → G}
      (hx : Basic S X) (hy : Basic S Y) : Basic S (fun i w => (X i w,Y i w)) := by
    obtain ⟨hs,M,hM⟩ := hx
    obtain ⟨ht,N,hN⟩ := hy
    exact ⟨fun i => (hs i).prodMk (ht i),max M N,fun i => max_le_max (hM i) (hN i)⟩
  induction k generalizing X Y with
  | zero => exact hb hx hy
  | succ k ih =>
    refine ⟨hb hx.1 hy.1,fun v d hd => Jet.congr S (ih (hx.2 v d hd) (hy.2 v d hd)) ?_⟩
    intro i
    filter_upwards [near_diff (hx.1.1 i),near_diff (hy.1.1 i)] with w hw hw'
    unfold scaledD
    rw [(hw.hasFDerivAt.prodMk hw'.hasFDerivAt).fderiv]
    rfl

theorem constant (g : ι → D) (h : ∃ M : ℝ, ∀ i, ‖g i‖ ≤ M) (k : ℕ) :
    Jet S (fun i _ => g i) k := by
  induction k generalizing g with
  | zero => exact ⟨fun _ => contDiffAt_const,h⟩
  | succ k ih =>
    refine ⟨⟨fun _ => contDiffAt_const,h⟩,fun v d _ => ?_⟩
    apply Jet.congr S (ih (fun _ => 0) ⟨0,fun _ => by simp⟩)
    intro i
    filter_upwards with w
    simp [scaledD]

theorem split {α β : MI n} (h : degree α + degree β ≠ 0) :
    ∃ a b r s : MI n, α = a+r ∧ β = b+s ∧ degree r + degree s = 1 := by
  by_cases hα : 0 < degree α
  · obtain ⟨a,r,ha,hr⟩ := splitMI α hα
    exact ⟨a,β,r,0,ha,by simp,by simp [hr,show degree (0 : MI n) = 0 by simp [degree]]⟩
  · obtain ⟨b,s,hb,hs⟩ := splitMI β (by omega)
    exact ⟨α,b,0,s,by simp,hb,by simp [hs,show degree (0 : MI n) = 0 by simp [degree]]⟩

set_option maxHeartbeats 800000 in
/-- Apply the chain rule recursively to a smooth profile evaluated on bounded jets.
At each step enlarge the input by one scaled derivative. Its values lie in a
compact ball, so a compact set of profile arguments suffices at every order. -/
theorem jet_bound [FiniteDimensional ℝ D] {k : ℕ} {X : ι → Phase n → D}
    (hx : Jet S X k) {K : Set D} (hk : IsCompact K) (hK : ∀ i, X i (S.z i) ∈ K)
    {f : D → ℂ} (hf : ∀ x ∈ K, ContDiffAt ℝ ∞ f x)
    {a : ι → Sym n} (ha : ∀ i, ContDiff ℝ ∞ (a i))
    {A : ι → ℝ} (he : ∀ i, a i =ᶠ[𝓝 (S.z i)] (fun w => A i • f (X i w)))
    (α β : MI n) (h : degree α + degree β ≤ k) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i, S.R i ^ degree β * ‖mixed α β (a i) (S.z i)‖ ≤ M * |A i| := by
  induction k generalizing D a A α β with
  | zero =>
    have hz : degree α + degree β = 0 := by omega
    · obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
        (f := f) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      refine ⟨max M 0,le_max_right _ _,fun i => ?_⟩
      rw [zeroWord α β hz,show degree β = 0 by omega,pow_zero,one_mul,
        (he i).self_of_nhds,norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM _ (hK i)).trans (le_max_left _ _)) (abs_nonneg _)
  | succ k ih =>
    by_cases hz : degree α + degree β = 0
    · obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
        (f := f) (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
      refine ⟨max M 0,le_max_right _ _,fun i => ?_⟩
      rw [zeroWord α β hz,show degree β = 0 by omega,pow_zero,one_mul,
        (he i).self_of_nhds,norm_smul,Real.norm_eq_abs,mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM _ (hK i)).trans (le_max_left _ _)) (abs_nonneg _)
    obtain ⟨a',b',r,s,rfl,rfl,hrs⟩ := split hz
    obtain ⟨v,hword⟩ := List.length_eq_one_iff.mp ((len r s).trans hrs)
    have hv (a : Sym n) : mixed r s a = fun w => fderiv ℝ a w v := by
      change partials (word r s) a = _
      rw [hword]
      rfl
    let Y := scaledD S (degree s) v X
    have hy : Jet S Y k := hx.2 v _ ⟨r,s,hrs,rfl,hword⟩
    obtain ⟨M,hM⟩ := (Jet.basic S hy).2
    let g := fun z : D × D => fderiv ℝ f z.1 z.2
    have hg : ∀ x ∈ K ×ˢ Metric.closedBall (0:D) M, ContDiffAt ℝ ∞ g x :=
      fun x hx => (((hf x.1 hx.1).fderiv_right (m := ∞) (by simp)).comp x
        contDiffAt_fst).clm_apply contDiffAt_snd
    have had : ∀ i, ContDiff ℝ ∞ (mixed r s (a i)) :=
      fun i => contDiffOn_univ.mp (sm isOpen_univ (ha i).contDiffOn (word r s))
    have he' : ∀ i, mixed r s (a i) =ᶠ[𝓝 (S.z i)]
        fun w => (A i / S.R i ^ degree s) • g (X i w,Y i w) := by
      intro i
      rw [hv]
      have hs := hx.1.1 i
      filter_upwards [(he i).fderiv (𝕜 := ℝ),near_diff hs,
        hs.continuousAt.eventually (near_diff (hf _ (hK i)))] with w hw hw' hw''
      rw [hw]
      change fderiv ℝ (A i • (f ∘ X i)) w v = _
      rw [fderiv_const_smul (hw''.comp w hw') (A i)]
      change (A i) • fderiv ℝ (f ∘ X i) w v = _
      rw [fderiv_comp w hw'' hw',ContinuousLinearMap.comp_apply]
      simp only [g,Y,scaledD,map_smul,smul_smul,div_mul_cancel₀ _
        (pow_pos (S.pos i) (degree s)).ne']
    rw [degAdd,degAdd] at h
    obtain ⟨C,hC,hc⟩ := ih (Jet.prod S (Jet.mono S hx) hy)
      (hk.prod (isCompact_closedBall _ M)) (fun i => ⟨hK i,by simpa using hM i⟩)
      hg had he' a' b' (by omega)
    refine ⟨C,hC,fun i => ?_⟩
    rw [← compose isOpen_univ (mem_univ _) (ha i).contDiffOn,degAdd,pow_add,
      mul_right_comm]
    have ht := hc i
    rw [abs_div,abs_of_pos (pow_pos (S.pos i) _),← mul_div_assoc,
      le_div_iff₀ (pow_pos (S.pos i) _)] at ht
    exact ht

theorem jet_symbol {U K : Set (E n)} (hK : IsCompact K) (hU : K ⊆ U)
    (hz : ∀ i, (S.z i).1 ∈ K) (hr : ∀ i, S.R i ≤ rho (S.z i).2)
    {a : Sym n} {l : ℕ} (ha : IsSymbol U (-(l:ℝ)) a) (k : ℕ) :
    Jet S (fun i w => S.R i ^ l • a w) k := by
  have basic {a : Sym n} {l : ℕ} (ha : IsSymbol U (-(l:ℝ)) a) :
      Basic S (fun i w => S.R i ^ l • a w) := by
    obtain ⟨M,hM,hc⟩ := ha.2.2 K hU hK 0 0
    refine ⟨fun i => (contDiffAt_const (c := S.R i ^ l)).smul (ha.2.1.contDiffAt
      ((ha.1.prod isOpen_univ).mem_nhds ⟨hU (hz i),trivial⟩)),M,fun i => ?_⟩
    have he := hc _ (hz i) (S.z i).2
    have hp := (S.pos i).trans_le (hr i)
    rw [zeroWord 0 0 (by simp [degree])] at he
    simp only [Pi.zero_apply,Finset.sum_const_zero,Nat.cast_zero,sub_zero,
      Real.rpow_neg hp.le,Real.rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (pow_pos hp _)] at he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (pow_pos (S.pos i) _),mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (S.pos i).le (hr i) l)
      (norm_nonneg _)).trans he
  induction k generalizing a l with
  | zero => exact basic ha
  | succ k ih =>
    refine ⟨basic ha,?_⟩
    rintro v d ⟨α,β,_,rfl,hword⟩
    have hm := (C01_02.symbol_rules ha).1 α β
    rw [show -(l:ℝ) - degree β = -((degree β + l : ℕ):ℝ) by push_cast; ring] at hm
    apply Jet.congr S (ih hm)
    intro i
    have hs := ha.2.1.contDiffAt ((ha.1.prod isOpen_univ).mem_nhds
      (show S.z i ∈ U ×ˢ univ from ⟨hU (hz i),trivial⟩))
    filter_upwards [near_diff hs] with w hw
    change S.R i ^ degree β • fderiv ℝ (S.R i ^ l • a) w v =
      S.R i ^ (degree β + l) • partials (word α β) a w
    rw [fderiv_const_smul hw,hword,pow_add, mul_smul]
    rfl

def normalize (R : ℝ) (z : Phase n) : Phase n := (z.1,R⁻¹ • z.2)

theorem jet_normalize (hb : ∃ M : ℝ, ∀ i, ‖normalize (S.R i) (S.z i)‖ ≤ M)
    (k : ℕ) : Jet S (fun i => normalize (S.R i)) k := by
  let L := fun i => (ContinuousLinearMap.fst ℝ (E n) (E n)).prod
    ((S.R i)⁻¹ • ContinuousLinearMap.snd ℝ (E n) (E n))
  have H : Basic S (fun i => normalize (S.R i)) :=
    ⟨fun i => (L i).contDiff.contDiffAt,hb⟩
  cases k with
  | zero => exact H
  | succ k =>
    refine ⟨H,?_⟩
    rintro v d ⟨α,β,h,rfl,hword⟩
    apply Jet.congr S (constant S (fun _ => v) ⟨‖v‖,fun _ => le_rfl⟩ k)
    intro i
    filter_upwards with w
    change S.R i ^ degree β • fderiv ℝ (L i) w v = v
    rw [(L i).hasFDerivAt.fderiv]
    have hl (γ : MI n) : (coords γ).length = degree γ := by
      simp [coords,List.length_flatMap,← List.sum_toFinset _ (List.nodup_finRange n),degree]
    have hm : v ∈ word α β := by simp [hword]
    unfold word at hm
    rcases List.mem_append.mp hm with hm|hm
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      have hα := List.length_pos_of_mem hu
      rw [hl] at hα
      simp [show degree β = 0 by omega,L]
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
      have hβ := List.length_pos_of_mem hu
      rw [hl] at hβ
      simp [show degree β = 1 by omega,L,smul_inv_smul₀ (S.pos i).ne']


theorem beta_normalize {W : Set (Phase n)} {q : Phase n → ℝ} (ho : IsOpen W)
    (hq : RealHomogeneousOn W 1 q) {z : Phase n} (hz : z ∈ W)
    (hn : z.2 ≠ 0) {R : ℝ} (hp : 0 < R) :
    hamiltonAction q radial (normalize R z) / radial (normalize R z) =
      hamiltonAction q radial z / radial z := by
  let a := R⁻¹
  let g := fun x : E n => (x,z.2)
  have ha : 0 < a := inv_pos.mpr hp
  have hd : DifferentiableAt ℝ (q ∘ g) z.1 :=
    ((hq.1.differentiableOn (by simp) z hz).differentiableAt
      (ho.mem_nhds hz)).comp z.1 (differentiableAt_id.prodMk (differentiableAt_const _))
  have he : (fun x => q (x,a • z.2)) =ᶠ[𝓝 z.1] fun x => a * (q ∘ g) x := by
    have hg : Continuous g := continuous_id.prodMk continuous_const
    filter_upwards [hg.continuousAt.preimage_mem_nhds (ho.mem_nhds
      (show g z.1 ∈ W from hz))] with x hx
    simpa [g] using hq.2 (g x) hx a ha
  have hscaled : fderiv ℝ (fun x => q (x,a • z.2)) z.1 =
      a • fderiv ℝ (q ∘ g) z.1 := he.fderiv_eq.trans (fderiv_const_mul hd a)
  have hgrad : gradient (fun x => q (x,a • z.2)) z.1 = a • gradient (q ∘ g) z.1 := by
    simp [gradient,hscaled]
  let f := fun x : E n => ‖x‖
  have hr (w : Phase n) (hw : w.2 ≠ 0) : hamiltonAction q radial w =
      fderiv ℝ f w.2 (-gradient (fun x => q (x,w.2)) w.1) := by
    have hf : DifferentiableAt ℝ f w.2 := differentiableAt_id.norm ℝ hw
    have hrad : fderiv ℝ radial w =
        (fderiv ℝ f w.2).comp (ContinuousLinearMap.snd ℝ (E n) (E n)) :=
      (hf.hasFDerivAt.comp w (ContinuousLinearMap.snd ℝ (E n) (E n)).hasFDerivAt).fderiv
    unfold hamiltonAction
    rw [hrad]
    rfl
  have hn' : a • z.2 ≠ 0 := smul_ne_zero ha.ne' hn
  have hnorm (v : E n) : fderiv ℝ f (a • z.2) (a • v) = a * fderiv ℝ f z.2 v := by
    have hf : DifferentiableAt ℝ f z.2 := differentiableAt_id.norm ℝ hn
    have hf' : DifferentiableAt ℝ f (a • z.2) := differentiableAt_id.norm ℝ hn'
    have h1 := hf'.hasFDerivAt.comp z.2 ((a • ContinuousLinearMap.id ℝ (E n)).hasFDerivAt)
    have h2 := hf.hasFDerivAt.const_smul a
    have heq : (f ∘ (fun x : E n => a • x)) = a • f := by
      funext x
      simp [f,norm_smul,abs_of_pos ha]
    rw [heq] at h1
    exact DFunLike.congr_fun (h1.unique h2) v
  rw [hr _ hn',hr _ hn]
  change fderiv ℝ f (a • z.2) (-gradient (fun x => q (x,a • z.2)) z.1) /
    ‖a • z.2‖ = fderiv ℝ f z.2 (-gradient (q ∘ g) z.1) / ‖z.2‖
  rw [hgrad,← smul_neg,hnorm,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_div_mul_left _ _ ha.ne']

inductive Part
  | a | b | d | e

def Part.eval (j : Part) (p : Data n) : ℝ → Phase n → ℝ :=
  match j with
  | .a => p.a
  | .b => p.b
  | .d => p.d
  | .e => p.e

def Part.order (j : Part) (s : ℝ) := match j with
  | .a | .e => 2*s
  | .b | .d => s

def Part.loss (j : Part) (N : ℕ) := match j with
  | .a | .e => 2*N
  | .b | .d => N

abbrev Param (n : ℕ) := (Phase n × ℂ) × ℝ × ℝ

variable (p : Data n)

def den (x : Param n) := 1 + x.2.2 * (radial x.1.1 - 1)
def time (x : Param n) := (p.F x.1.1).1
def raw (x : Param n) :=
  p.L + x.1.2.re - (2*p.s - 2*p.N*x.2.2*radial x.1.1/den x) *
    (hamiltonAction p.q radial x.1.1 / radial x.1.1)

def root (x : Param n) :=
  Real.sqrt (raw p x - 2*deriv p.k.dec (time p x) / p.k.dec (time p x))

def front (x : Param n) :=
  p.k.high (x.2.1 * radial x.1.1) * radial x.1.1 ^ p.s * ((den x)^p.N)⁻¹ *
    Real.exp (-p.L*time p x/2) * p.k.side (p.F x.1.1).2

def profile (j : Part) (x : Param n) :=
  let w := front p x * p.k.dec (time p x)
  let t := time p x
  match j with
  | .a => (w * p.k.inc t)^2
  | .b => w * p.k.inc t * root p x
  | .d => w * p.k.inc t / root p x
  | .e => -2 * w^2 * p.k.inc t * deriv p.k.inc t

set_option maxHeartbeats 900000 in
theorem profile_smooth {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}
    (h : HamiltonFlowBox U p.q p.W V p.F) (hk : Good p.k V I u v y)
    {x : Param n} (hz : x.1.1 ∈ p.W) (hr : radial x.1.1 = 1)
    (hp : 1 ≤ raw p x) (j : Part) : ContDiffAt ℝ ∞ (profile p j) x := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hside,hinc,hdec,hhigh,_,hanti,_,_,_,hpos,hzero,hflat,_⟩ := hk
  have hn : x.1.1.2 ≠ 0 := (h.1.2.1 hz).2
  have hW := h.1.1.mem_nhds hz
  have hq := h.2.2.1.1.contDiffAt hW
  have hF := (h.2.2.2.1.contDiffAt hW).comp x contDiffAt_fst.fst
  have ht : ContDiffAt ℝ ∞ (time p) x := hF.fst
  have hr' : ContDiffAt ℝ ∞ (fun w : Param n => radial w.1.1) x :=
    contDiffAt_fst.fst.snd.norm ℝ hn
  have hd : ContDiffAt ℝ ∞ den x :=
    contDiffAt_const.add (contDiffAt_snd.snd.mul (hr'.sub contDiffAt_const))
  have hne : den x ≠ 0 := by simp [den,hr]
  have hβ : ContDiffAt ℝ ∞ (fun w : Param n => hamiltonAction p.q radial w.1.1) x :=
    (smooth_hamilton_radial hq hn).comp x contDiffAt_fst.fst
  have hg : ContDiffAt ℝ ∞ (raw p) x :=
    (contDiffAt_const.add (Complex.reCLM.contDiff.contDiffAt.comp x contDiffAt_fst.snd)).sub
      ((contDiffAt_const.sub (((contDiffAt_const.mul contDiffAt_snd.snd).mul hr').div hd hne)).mul
        (hβ.div hr' (by simp [hr])))
  have hnon : 0 ≤ p.k.dec (time p x) := by
    rcases lt_or_ge (time p x) p.k.right with hl|hl
    · exact (hpos _ hl).le
    · exact (hzero _ hl).ge
  have hh : 1 ≤ raw p x - 2 * deriv p.k.dec (time p x) / p.k.dec (time p x) :=
    by
      have hn' : 2 * deriv p.k.dec (time p x) / p.k.dec (time p x) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hanti.deriv_nonpos) hnon
      linarith
  obtain ⟨hb,hd'⟩ := absorbed_smooth hg ht hdec hpos hzero hflat hh
  have hfront : ContDiffAt ℝ ∞ (front p) x :=
    ((((hhigh.contDiffAt.comp x (contDiffAt_snd.fst.mul hr')).mul
      (hr'.rpow_const_of_ne (by simp [hr]))).mul ((hd.pow p.N).inv (pow_ne_zero _ hne))).mul
      ((contDiffAt_const.mul ht).div_const _).exp).mul (hside.contDiffAt.comp x hF.snd)
  have hw := hfront.mul (hdec.contDiffAt.comp x ht)
  have hi := hinc.contDiffAt.comp x ht
  have hi' := (ContDiff.deriv' (n := ∞) (by simpa using hinc :
    ContDiff ℝ (∞+1) p.k.inc)).contDiffAt.comp x ht
  cases j with
  | a => exact (hw.mul hi).pow 2
  | e => exact ((contDiffAt_const.mul (hw.pow 2)).mul hi).mul hi'
  | b =>
    apply ((hfront.mul hi).mul hb).congr_of_eventuallyEq
    filter_upwards with w
    simp only [profile,root,Function.comp_apply]
    ring
  | d =>
    apply ((hfront.mul hi).mul hd').congr_of_eventuallyEq
    filter_upwards with w
    simp only [profile,root,Function.comp_apply]
    ring

def ratio (ε R : ℝ) := ε*R/(1+ε*R)

/-- At a sample with frequency R the phase coordinate is rescaled by R.
The order-zero symbol is retained without any homogeneity hypothesis.
Capping the radial cutoff parameter at four preserves its germ at unit frequency. -/
def input (ε R : ℝ) (z : Phase n) : Param n :=
  ((normalize R z,(p.c z : ℂ)),min R 4,ratio ε R)

def amp (j : Part) (ε R : ℝ) :=
  R ^ j.order p.s * regularizer (j.loss p.N) ε R

theorem radial_normalize {R : ℝ} (hr : 0 < R) (z : Phase n) :
    radial (normalize R z) = radial z / R := by
  simp [normalize,radial,norm_smul,abs_of_pos hr,div_eq_inv_mul]

theorem den_input {ε R : ℝ} (he : 0 ≤ ε) (hr : 0 < R) (z : Phase n) :
    den (input p ε R z) = (1 + ε*radial z)/(1+ε*R) := by
  simp only [den,input,ratio,radial_normalize hr]
  field_simp
  ring

theorem root_input {U : Set (E n)} {V : Set (Box n)}
    (h : HamiltonFlowBox U p.q p.W V p.F) {ε R : ℝ} (he : 0 ≤ ε) (hr : 0 < R)
    {z : Phase n} (hz : z ∈ p.W) :
    root p (input p ε R z) = Real.sqrt (p.H ε z) := by
  have hF : p.F (normalize R z) = p.F z := h.2.2.2.2.2.1 z hz _ (inv_pos.mpr hr)
  have hB := beta_normalize h.1.1 h.2.2.1 hz (h.1.2.1 hz).2 hr
  have ht : time p (input p ε R z) = (p.F z).1 := congrArg Prod.fst hF
  unfold root
  rw [ht]
  have h0 : 0 ≤ radial z := norm_nonneg _
  have hw : 2 * (p.N:ℝ) * ratio ε R * radial (normalize R z) / den (input p ε R z) =
      2*p.N*ε*radial z/(1+ε*radial z) := by
    rw [den_input p he hr,radial_normalize hr]
    unfold ratio
    field_simp
  unfold raw
  change Real.sqrt (p.L + (p.c z : ℂ).re -
    (2*p.s - 2*p.N*ratio ε R*radial (normalize R z)/den (input p ε R z)) *
      (hamiltonAction p.q radial (normalize R z) / radial (normalize R z)) - _) = _
  rw [hw,hB,Complex.ofReal_re]
  rfl

set_option maxHeartbeats 800000 in
/-- Factor the full radial weight and regularizer at the sample frequency out of
the germ. The remaining regularizer depends on εR through εR / (1 + εR). -/
theorem local_model {U : Set (E n)} {V : Set (Box n)}
    (h : HamiltonFlowBox U p.q p.W V p.F) (hh : ∀ r ≥ 2, p.k.high r = 1)
    {ε : ℝ} (he : 0 ≤ ε) {x : Phase n} (hx : x ∈ p.W) (j : Part) :
    (fun z => (j.eval p ε z : ℂ)) =ᶠ[𝓝 x]
      fun z => amp p j ε (radial x) • (profile p j (input p ε (radial x) z) : ℂ) := by
  let R := radial x
  have hr : 0 < R := norm_pos_iff.mpr (h.1.2.1 hx).2
  have hrad : Continuous (radial (n := n)) := continuous_snd.norm
  filter_upwards [h.1.1.mem_nhds hx,hrad.continuousAt.eventually
    (lt_mem_nhds (show R/2 < radial x from half_lt_self hr))] with z hz hnear
  have hn : R/2 < radial z := hnear
  have hz' : 0 < radial z := by linarith
  have hF : p.F (normalize R z) = p.F z := h.2.2.2.2.2.1 z hz _ (inv_pos.mpr hr)
  have ht : time p (input p ε R z) = (p.F z).1 := congrArg Prod.fst hF
  have hcut : p.k.high (min R 4 * radial (normalize R z)) = p.k.high (radial z) := by
    rw [radial_normalize hr]
    rcases le_total R 4 with hl|hl
    · rw [min_eq_left hl,mul_div_cancel₀ _ hr.ne']
    · rw [min_eq_right hl,hh _ (by change 2 ≤ _; rw [← mul_div_assoc,le_div_iff₀ hr]; linarith),
        hh _ (by linarith)]
  let A := R ^ p.s * regularizer p.N ε R
  have hw : p.w ε z = A * (front p (input p ε R z) * p.k.dec (time p (input p ε R z))) := by
    rw [p.w_eq ε hz]
    unfold front
    rw [ht,den_input p he hr]
    simp only [input,hcut,hF]
    simp only [radial_normalize hr,Real.div_rpow hz'.le hr.le,
      A,regularizer,div_pow]
    have hrp := Real.rpow_pos_of_pos hr p.s
    field_simp
  have hsq : R ^ (2*p.s) * regularizer (2*p.N) ε R = A^2 := by
    unfold A regularizer
    rw [mul_comm (2:ℝ),Real.rpow_mul hr.le,Real.rpow_two,mul_comm (2:ℕ),pow_mul,
      mul_pow,inv_pow]
  have hroot := root_input p h he hr hz
  change (j.eval p ε z : ℂ) = amp p j ε R • (profile p j (input p ε R z) : ℂ)
  rw [Complex.real_smul,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  cases j <;> simp only [Part.eval,Data.a,Data.b,Data.d,Data.e,hw,amp,Part.order,Part.loss,
    profile,hroot,ht,hsq] <;> unfold A <;> ring

structure Index where
  ε : ℝ
  z : Phase n
  he : ε ∈ Icc (0:ℝ) 1
  hz : z ∈ p.active

def sample : Sample (Index p) n :=
  ⟨Index.z,fun i => radial i.z,fun i => lt_of_lt_of_le zero_lt_one i.hz.2.2⟩

def X (i : Index p) := input p i.ε (radial i.z)

theorem ratio_mem {ε R : ℝ} (he : 0 ≤ ε) (hr : 0 < R) : ratio ε R ∈ Icc (0:ℝ) 1 := by
  unfold ratio
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

theorem input_jets {U : Set (E n)} (hc : IsSymbol U 0 (fun z => (p.c z : ℂ)))
    {K : Set (Phase n)} (hk : IsCompact K) (hu : K ⊆ puncturedChart U)
    (hz : ∀ i : Index p, cosphereProjection i.z ∈ K) (k : ℕ) :
    Jet (sample p) (X p) k := by
  have hbase : Prod.fst '' K ⊆ U := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hu hz).1
  have hr : ∀ i, (sample p).R i ≤ rho ((sample p).z i).2 := by
    intro i
    change ‖i.z.2‖ ≤ Real.sqrt (1+‖i.z.2‖^2)
    exact Real.le_sqrt_of_sq_le (by linarith)
  have h0 : Jet (sample p) (fun _ z => (p.c z : ℂ)) k := by
    have hj := jet_symbol (sample p) (hk.image continuous_fst) hbase
      (fun i => ⟨_,hz i,rfl⟩) hr (a := fun z => (p.c z : ℂ)) (l := 0) (by simpa using hc) k
    simpa using hj
  obtain ⟨M,hm⟩ := hk.exists_bound_of_continuousOn (f := id) continuousOn_id
  have h1 := jet_normalize (sample p) ⟨M,fun i => hm _ (hz i)⟩ k
  have h2 := constant (sample p) (fun i => min (radial i.z) 4)
    ⟨4,fun i => by
      have hp : 0 < radial i.z := (sample p).pos i
      rw [Real.norm_eq_abs,abs_of_pos (by positivity)]
      exact min_le_right _ _⟩ k
  have h3 := constant (sample p) (fun i => ratio i.ε (radial i.z))
    ⟨1,fun i => by
      have hp := ratio_mem i.he.1 (show 0 < radial i.z from (sample p).pos i)
      rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
      exact hp.2⟩ k
  exact Jet.prod _ (Jet.prod _ h1 h0) (Jet.prod _ h2 h3)

theorem raw_lower {C B : ℝ} (hl : p.L = damping p.s p.N C B)
    {x : Param n} (hc : ‖x.1.2‖ ≤ C) (ht : x.2.2 ∈ Icc (0:ℝ) 1)
    (hr : radial x.1.1 = 1) (hb : |hamiltonAction p.q radial x.1.1 / radial x.1.1| ≤ B) :
    1 ≤ raw p x := by
  have h1 := (Complex.abs_re_le_norm x.1.2).trans hc
  have h2 : 0 ≤ 2*(p.N:ℝ)*x.2.2 := mul_nonneg (by positivity) ht.1
  have h3 := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2*(p.N:ℝ) by positivity)
  have hx : |2*p.s - 2*p.N*x.2.2| ≤ |2*p.s| + 2*p.N :=
    (abs_sub _ _).trans (add_le_add_right (by rw [abs_of_nonneg h2]; simpa using h3) _)
  have hy := mul_le_mul hx hb (abs_nonneg _) (by positivity)
  rw [← abs_mul] at hy
  simp only [raw,hl,damping,den,hr,sub_self,mul_zero,add_zero,div_one,mul_one] at hy ⊢
  linarith [neg_le_abs x.1.2.re,(le_abs_self _).trans hy]

variable {U : Set (E n)} {V I : Set (Box n)} {u v : ℝ} {y : Trans n}

/-- On the normalized slice all four profiles use the same compact parameter set.
The lower bound for the smooth part of the coefficient holds on this entire set. -/
theorem sampled_bound (h : HamiltonFlowBox U p.q p.W V p.F)
    (hc : IsSymbol U 0 (fun z => (p.c z : ℂ))) (hk : Good p.k V I u v y)
    (ctrl : p.control) (hH : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ p.active, 1 ≤ p.H ε z)
    (j : Part) (α β : MI n) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i : Index p,
      radial i.z ^ degree β * ‖mixed α β (fun w => (j.eval p i.ε w : ℂ)) i.z‖ ≤
        M * |amp p j i.ε (radial i.z)| := by
  obtain ⟨C,B,_,_,hl,hbound⟩ := ctrl
  obtain ⟨G,hg,hgv,hgf⟩ := h.2.2.2.2.2.2.2
  let T := Icc p.k.left p.k.right ×ˢ tsupport p.k.side
  have hkc := hk
  obtain ⟨_,_,_,_,_,_,_,hcomp,hsub,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hhigh⟩ := hkc
  have hT : IsCompact T := isCompact_Icc.prod hcomp
  have hG := hT.image_of_continuousOn (hg.continuousOn.mono hsub)
  have hGW : G '' T ⊆ p.W := by
    rintro _ ⟨w,hw,rfl⟩
    exact (hgv _ (hsub hw)).1
  have hproj : ∀ i : Index p, cosphereProjection i.z ∈ G '' T :=
    fun i => ⟨_,i.hz.2.1,hgf _ i.hz.1⟩
  let K : Set (Param n) := ((G '' T) ×ˢ Metric.closedBall (0:ℂ) C) ×ˢ
    Icc (1:ℝ) 4 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K :=
    (hG.prod (isCompact_closedBall _ _)).prod (isCompact_Icc.prod isCompact_Icc)
  have hin : ∀ i : Index p, X p i i.z ∈ K := by
    intro i
    refine ⟨⟨hproj i,?_⟩,⟨le_min i.hz.2.2 (by norm_num),min_le_right _ _⟩,
      ratio_mem i.he.1 ((sample p).pos i)⟩
    change (p.c i.z : ℂ) ∈ Metric.closedBall (0:ℂ) C
    simpa using (hbound _ i.hz.1 i.hz.2.1).1
  have hs : ∀ x ∈ K, ContDiffAt ℝ ∞ (fun x => (profile p j x : ℂ)) x := by
    intro x hx
    obtain ⟨w,hw,he⟩ := hx.1.1
    have hz := hGW hx.1.1
    have hr : radial x.1.1 = 1 := by rw [← he]; exact (hgv _ (hsub hw)).2.1
    have hF : p.F x.1.1 ∈ T := by rw [← he,(hgv _ (hsub hw)).2.2]; exact hw
    have hp := raw_lower p hl (x := x) (by simpa using hx.1.2)
      hx.2.2 hr (hbound _ hz hF).2
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (profile_smooth p h hk hz hr hp j)
  have ha : ∀ i : Index p, ContDiff ℝ ∞ (fun z => (j.eval p i.ε z : ℂ)) := by
    intro i
    apply Complex.ofRealCLM.contDiff.comp
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hj : p.smoothAt (i.ε,z) := p.joint h hc hk i.he.1 (hH _ i.he z)
    have hu : ContDiffAt ℝ ∞ (Function.uncurry (j.eval p)) (i.ε,z) := by
      cases j
      · exact hj.1
      · exact hj.2.1
      · exact hj.2.2.1
      · exact hj.2.2.2
    exact hu.comp z (contDiffAt_const.prodMk contDiffAt_id)
  exact jet_bound (sample p) (input_jets p hc hG (hGW.trans h.1.2.1) hproj
    (degree α + degree β)) hK hin hs ha
      (A := fun i => amp p j i.ε (radial i.z))
      (fun i => local_model p h hhigh i.he.1 i.hz.1 j) α β le_rfl

theorem mixed_zero {a : Sym n} {z : Phase n} (ha : a =ᶠ[𝓝 z] fun _ => 0)
    (α β : MI n) : mixed α β a z = 0 := by
  suffices ∀ ds : List (Phase n), partials ds a =ᶠ[𝓝 z] fun _ => 0 from
    (this (word α β)).self_of_nhds
  intro ds
  induction ds with
  | nil => exact ha
  | cons v l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with w hw
    change fderiv ℝ (partials l a) w v = 0
    simp [hw]

theorem inactive_mixed (h : HamiltonFlowBox U p.q p.W V p.F)
    (hk : Good p.k V I u v y) {z : Phase n} (hz : z ∉ p.active)
    (ε : ℝ) (j : Part) (α β : MI n) :
    mixed α β (fun w => (j.eval p ε w : ℂ)) z = 0 := by
  apply mixed_zero
  filter_upwards [p.inactive h hk hz] with w hw
  have hn : p.w ε w * p.k.inc (p.F w).1 = 0 := by
    by_contra hn
    exact hw (p.support hk hn)
  rcases mul_eq_zero.mp hn with hl|hl <;> cases j <;>
    simp [Part.eval,Data.a,Data.b,Data.d,Data.e,hl]

theorem compare_weight {ξ : E n} (h : 1 ≤ ‖ξ‖) (t : ℝ) :
    ‖ξ‖ ^ t ≤ 2 ^ |t| * rho ξ ^ t := by
  have hp := lt_of_lt_of_le zero_lt_one h
  have hρ : ‖ξ‖ ≤ rho ξ := Real.le_sqrt_of_sq_le (by linarith)
  have hρ' : rho ξ ≤ 2*‖ξ‖ :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rcases le_total 0 t with ht|ht
  · exact (Real.rpow_le_rpow hp.le hρ ht).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (hp.le.trans hρ) _)
        (Real.one_le_rpow (by norm_num) (abs_nonneg _)))
  · have hw := Real.rpow_le_rpow_of_nonpos (hp.trans_le hρ) hρ' ht
    rw [Real.mul_rpow (by norm_num) hp.le] at hw
    rw [abs_of_nonpos ht, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
      le_inv_mul_iff₀ (by positivity)]
    exact hw

theorem fixed_reg {ε R : ℝ} (he : 0 < ε) (hr : 0 < R) (N : ℕ) :
    regularizer N ε R ≤ (ε ^ N)⁻¹ * R ^ (-(N:ℝ)) := by
  rw [Real.rpow_neg hr.le,Real.rpow_natCast,← mul_inv,← mul_pow]
  exact inv_anti₀ (pow_pos (mul_pos he hr) N) (pow_le_pow_left₀ (mul_pos he hr).le
    (by linarith : ε*R ≤ 1 + ε*R) N)

theorem convert_weight {ξ : E n} {ε M D m δ b : ℝ} {k N : ℕ}
    (h : 1 ≤ ‖ξ‖) (he : 0 ≤ ε) (hm : 0 ≤ M) (hd : 0 ≤ D)
    (hj : regularizer N ε ‖ξ‖ ≤ D * ‖ξ‖ ^ (-δ))
    (hb : ‖ξ‖ ^ k * b ≤ M * |‖ξ‖ ^ m * regularizer N ε ‖ξ‖|) :
    b ≤ M * D * 2 ^ |m-δ-k| * rho ξ ^ (m-δ-k) := by
  have hp := lt_of_lt_of_le zero_lt_one h
  have hjp : 0 ≤ regularizer N ε ‖ξ‖ := by unfold regularizer; positivity
  rw [abs_of_nonneg (by positivity)] at hb
  have hx := hb.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hp.le m)) hm)
  apply le_trans _ (show M * D * ‖ξ‖ ^ (m-δ-k) ≤ _ from by
    rw [mul_assoc (M*D)]
    exact mul_le_mul_of_nonneg_left (compare_weight h _) (mul_nonneg hm hd))
  rw [Real.rpow_sub hp,Real.rpow_natCast,← mul_div_assoc,le_div_iff₀ (pow_pos hp _),
    mul_comm b,sub_eq_add_neg,Real.rpow_add hp]
  exact hx.trans (by apply le_of_eq; ring)

theorem part_bounds (h : HamiltonFlowBox U p.q p.W V p.F)
    (hc : IsSymbol U 0 (fun z => (p.c z : ℂ))) (hk : Good p.k V I u v y)
    (ctrl : p.control) (hH : ∀ ε ∈ Icc (0:ℝ) 1, ∀ z ∈ p.active, 1 ≤ p.H ε z)
    (j : Part) : Bounds (j.order p.s) (j.loss p.N) (j.eval p) := by
  constructor
  · intro α β
    obtain ⟨M,hM,hm⟩ := sampled_bound p h hc hk ctrl hH j α β
    refine ⟨M * 2 ^ |j.order p.s - degree β|, by positivity, fun ε he z => ?_⟩
    by_cases hz : z ∈ p.active
    · have hj : regularizer (j.loss p.N) ε ‖z.2‖ ≤ 1 * ‖z.2‖ ^ (-(0:ℝ)) := by
        simp only [regularizer,neg_zero,Real.rpow_zero,mul_one]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_add_of_nonneg_right
          (mul_nonneg he.1 (norm_nonneg _))))
      have ht := convert_weight (m := j.order p.s) (k := degree β)
        (ξ := z.2) hz.2.2 he.1 hM zero_le_one hj
        (b := ‖mixed α β (fun w => (j.eval p ε w : ℂ)) z‖) (hm ⟨ε,z,he,hz⟩)
      simpa only [mul_one,sub_zero,degree] using ht
    · rw [inactive_mixed p h hk hz,norm_zero]
      unfold rho
      positivity
  · intro ε he α β
    obtain ⟨M,hM,hm⟩ := sampled_bound p h hc hk ctrl hH j α β
    have hp := he.1
    refine ⟨M * (ε ^ j.loss p.N)⁻¹ * 2 ^ |j.order p.s - j.loss p.N - degree β|,
      by positivity,fun x _ ξ => ?_⟩
    by_cases hz : (x,ξ) ∈ p.active
    · have hr : 1 ≤ ‖ξ‖ := hz.2.2
      exact convert_weight (k := degree β) hr hp.le hM (by positivity)
        (fixed_reg hp (lt_of_lt_of_le zero_lt_one hr) (j.loss p.N))
        (hm ⟨ε,(x,ξ),⟨hp.le,he.2⟩,hz⟩)
    · rw [inactive_mixed p h hk hz,norm_zero]
      unfold rho
      positivity

end Scaled

/-- AN19 C06-01, symbol construction and factorization before quantization. -/
theorem construct : Expected.construct := by
  apply construct_of_bounds
  intro n p U V I u v y h hc hk _ ctrl hH
  have hb := Scaled.part_bounds p h hc hk ctrl hH
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Scaled.Part.order,Scaled.Part.loss,Scaled.Part.eval] using hb .a
  · exact hb .b
  · exact hb .d
  · simpa [Scaled.Part.order,Scaled.Part.loss,Scaled.Part.eval] using hb .e

end JointExpansions.AN19.CommutatorSymbols
