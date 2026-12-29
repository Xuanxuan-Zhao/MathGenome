import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN15.GaussianCrossing
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Module

noncomputable section
open MeasureTheory Set Real Filter Topology
namespace AN15.Gaussian
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem erfcIdentity : ErfcIdentity := by
  intro L β h
  have hl : 0 < L := by linarith
  have hs : 0 < √(L/2) := by positivity
  have hw : weight L = fun x => exp (-((x * √(L/2))^2)) := by
    funext x
    unfold weight
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ L/2)]
    congr 1
    ring
  unfold mass erfc
  rw [hw, integral_comp_mul_right_Ioi (fun x => exp (-(x^2))) β hs, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [Real.sqrt_div pi_pos.le, Real.sqrt_div hl.le,
    show 2*L = L*2 by ring, Real.sqrt_mul hl.le]
  have hp := Real.sqrt_pos.2 pi_pos
  have hL := Real.sqrt_pos.2 hl
  field_simp
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

private def integrand (f : ℝ → E) (k : ℕ) (t u : ℝ) :=
  u^k • iteratedDeriv (k+1) f (u*t)
private def avg (f : ℝ → E) (k : ℕ) (t : ℝ) :=
  ∫ u in Ioc (0:ℝ) 1, integrand f k t u

variable {n k : ℕ} {f : ℝ → E}

omit [CompleteSpace E] in
private lemma icont (h : Regular n f) (hk : k+1 ≤ n) (t : ℝ) :
    Continuous (integrand f k t) := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp h.1).1 _ hk
  exact (continuous_id.pow k).smul (hc.comp (continuous_id.mul continuous_const))

omit [CompleteSpace E] in
private lemma ac (h : Regular n f) (hk : k+1 ≤ n) : Continuous (avg f k) := by
  have hc := (contDiff_nat_iff_iteratedDeriv.mp h.1).1 _ hk
  unfold avg
  simp_rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact (continuous_snd.pow k).smul (hc.comp (continuous_snd.mul continuous_fst))

omit [CompleteSpace E] in
private lemma ibound (h : Regular n f) (hk : k+1 ≤ n) (t u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) :
    ‖integrand f k t u‖ ≤ u^k * supNorm (iteratedDeriv (k+1) f) := by
  rw [integrand, norm_smul, Real.norm_of_nonneg (pow_nonneg hu.1.le _)]
  exact mul_le_mul_of_nonneg_left (le_ciSup (h.2 _ hk) (u*t)) (pow_nonneg hu.1.le _)

omit [CompleteSpace E] in
private lemma abound (h : Regular n f) (hk : k+1 ≤ n) (t : ℝ) :
    ‖avg f k t‖ ≤ supNorm (iteratedDeriv (k+1) f) / (k+1 : ℝ) := by
  have hc : Continuous (fun u : ℝ => u^k * supNorm (iteratedDeriv (k+1) f)) := by fun_prop
  refine (norm_integral_le_of_norm_le (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((ae_restrict_mem measurableSet_Ioc).mono (ibound h hk t))).trans ?_
  rw [integral_mul_const, ← intervalIntegral.integral_of_le zero_le_one, integral_pow,
    one_pow, zero_pow (Nat.succ_ne_zero k)]
  exact le_of_eq (by ring)

omit [CompleteSpace E] in
private lemma ad (h : Regular n f) (hk : k+2 ≤ n) (t : ℝ) :
    HasDerivAt (avg f k) (avg f (k+1) t) t := by
  have ha := icont h (show k+1 ≤ n by omega)
  have hb := icont h hk
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioc (0:ℝ) 1)) (F := integrand f k) (F' := integrand f (k+1))
    (bound := fun u => u^(k+1) * supNorm (iteratedDeriv (k+2) f))
    (univ_mem : univ ∈ 𝓝 t) (Eventually.of_forall fun x => (ha x).aestronglyMeasurable)
    ((ha t).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (hb t).aestronglyMeasurable ?_ ?_ ?_).2
  · exact (ae_restrict_mem measurableSet_Ioc).mono fun u hu x _ => ibound h hk x u hu
  · exact ((continuous_id.pow (k+1)).mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · refine Eventually.of_forall fun u x _ => ?_
    have hd := (contDiff_nat_iff_iteratedDeriv.mp h.1).2 (k+1) (by omega)
    have he := ((hd (u*x)).hasDerivAt.scomp x ((hasDerivAt_id' x).const_mul u)).const_smul (u^k)
    simpa only [integrand, Function.comp_def, Pi.smul_def, mul_one, smul_smul,
      ← pow_succ, ← iteratedDeriv_succ] using he

omit [CompleteSpace E] in
private lemma jets (h : Regular n f) (hk : k+1 ≤ n) :
    iteratedDeriv k (divided f) = avg f k := by
  induction k with
  | zero =>
    funext t
    simp [avg, integrand, divided, iteratedDeriv_succ]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    exact funext fun t => (ad h hk t).deriv

theorem division : Division := by
  intro E _ _ _ n f h
  have hb : Regular (n+1) (divided f) := by
    refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      rw [jets h (by omega)]
      exact ac h (by omega)
    · intro k hk
      rw [jets h (by omega)]
      exact fun t => (ad h (by omega) t).differentiableAt
    · intro k hk
      rw [jets h (by omega)]
      refine ⟨supNorm (iteratedDeriv (k+1) f) / (k+1 : ℝ), ?_⟩
      rintro _ ⟨t,rfl⟩
      exact abound h (by omega) t
  refine ⟨?_, hb, fun k hk t => congrFun (jets h (by omega : k+1 ≤ n+2)) t, ?_, ?_⟩
  · intro t
    have hd : Differentiable ℝ f := by
      simpa using (contDiff_nat_iff_iteratedDeriv.mp h.1).2 0 (by omega)
    have hc : Continuous (deriv f) := by
      simpa [iteratedDeriv_succ] using (contDiff_nat_iff_iteratedDeriv.mp h.1).1 1 (by omega)
    have he : (∫ u in (0:ℝ)..1, t • deriv f (u*t)) = f (1*t) - f (0*t) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => f (u*t))
      · intro u _
        simpa only [Function.comp_def, one_mul] using
          (hd (u*t)).hasDerivAt.scomp u ((hasDerivAt_id' u).mul_const t)
      · exact (continuous_const.smul (hc.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_of_le zero_le_one, integral_smul, one_mul, zero_mul] at he
    rw [divided, he, add_sub_cancel]
  · obtain ⟨hc,hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hb.1
    refine ⟨contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩, ?_⟩
    · intro k hk
      rw [← iteratedDeriv_succ']
      exact hc _ (by omega)
    · intro k hk
      rw [← iteratedDeriv_succ']
      exact hd _ (by omega)
    · intro k hk
      rw [← iteratedDeriv_succ']
      exact hb.2 _ (by omega)
  · intro k hk
    rw [← iteratedDeriv_succ', jets h (by omega)]
    apply ciSup_le
    intro t
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using
      abound h (show k+2 ≤ n+2 by omega) t

variable {L : ℝ}

omit [CompleteSpace E] in
private lemma pointBound (h : Regular n f) (t : ℝ) : ‖f t‖ ≤ supNorm f := by
  have hb : BddAbove (range fun x => ‖f x‖) := by simpa using h.2 0 (Nat.zero_le n)
  exact le_ciSup hb t

private lemma weight_eq (L : ℝ) : weight L = fun t => exp (-(L/2)*t^2) := by
  funext t
  unfold weight
  congr 1
  ring

private lemma wi (hl : 0 < L) : Integrable (weight L) := by
  rw [weight_eq]
  exact integrable_exp_neg_mul_sq (by positivity)

omit [CompleteSpace E] in
private lemma ti (hl : 0 < L) (h : Regular n f) (β : ℝ) :
    IntegrableOn (fun t => weight L t • f t) (Ioi β) :=
  ((wi hl).smul_bdd (supNorm f) h.1.continuous.aestronglyMeasurable
    (Eventually.of_forall (pointBound h))).integrableOn

omit [CompleteSpace E] in
private lemma estimate (h : Regular n f) (L t : ℝ) :
    ‖weight L t • f t‖ ≤ weight L t * supNorm f := by
  have hp : 0 ≤ weight L t := (exp_pos _).le
  rw [norm_smul, Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (pointBound h t) hp

omit [CompleteSpace E] in
private lemma decay (hl : 0 < L) (h : Regular n f) :
    Tendsto (fun t => weight L t • f t) atTop (𝓝 0) := by
  have ht : Tendsto (weight L) atTop (𝓝 0) := by
    rw [weight_eq]
    exact tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by linarith : -(L/2) < 0))
  apply squeeze_zero_norm (estimate h L)
  simpa using ht.mul_const (supNorm f)

private lemma wd (L t : ℝ) : HasDerivAt (weight L) (weight L t * (-L*t)) t := by
  convert (((((hasDerivAt_id' t).pow 2).const_mul (-L)).div_const 2).exp) using 1
  · rfl
  simp only [Pi.pow_apply, weight]
  norm_num
  ring

theorem step (hl : 0 < L) (h : Regular (n+2) f) (β : ℝ) :
    tail L β f = mass L β • f 0 + L⁻¹ • (weight L β • divided f β) +
      L⁻¹ • tail L β (deriv (divided f)) := by
  obtain ⟨he, hb, _, ha, _⟩ := division n f h
  have hd : Differentiable ℝ (divided f) := by
    simpa using (contDiff_nat_iff_iteratedDeriv.mp hb.1).2 0 (by omega)
  have hw : IntegrableOn (weight L) (Ioi β) := (wi hl).integrableOn
  have hi := (ti hl h β).sub (hw.smul_const (f 0))
  have hx : ∀ t ∈ Ici β, HasDerivAt (fun x => weight L x • divided f x)
      (weight L t • deriv (divided f) t - L • (weight L t • f t - weight L t • f 0)) t := by
    intro t _
    convert (wd L t).smul (hd t).hasDerivAt using 1
    rw [he t]
    module
  have eq := integral_Ioi_of_hasDerivAt_of_tendsto' hx
    ((ti hl ha β).sub (hi.smul L)) (decay hl hb)
  have hiL : IntegrableOn (fun t => L • (weight L t • f t - weight L t • f 0)) (Ioi β) := hi.smul L
  rw [integral_sub (ti hl ha β) hiL, integral_smul,
    integral_sub (ti hl h β) (hw.smul_const (f 0)), integral_smul_const] at eq
  have e := congrArg (fun v => L⁻¹ • v) eq
  simp only [smul_sub, inv_smul_smul₀ hl.ne', smul_zero] at e
  unfold tail mass
  linear_combination (norm := module) -e

theorem expansion : Expansion := by
  intro E _ _ _ N _ f h
  have reg : ∀ j ≤ N, Regular (2*(N-j)) (amplitude f j) := by
    intro j hj
    induction j with
    | zero => simpa [amplitude] using h
    | succ j ih =>
      have prev := ih (by omega)
      rw [show 2*(N-j) = 2*(N-(j+1))+2 by omega] at prev
      exact (division _ _ prev).2.2.2.1
  refine ⟨reg, ?_⟩
  intro L β hL
  have hl : 0 < L := by linarith
  refine ⟨ti hl h β, ?_, ?_⟩
  · suffices ∀ m ≤ N, tail L β f =
        mass L β • (∑ j ∈ Finset.range m, L⁻¹^j • amplitude f j 0) +
        weight L β • (∑ j ∈ Finset.range m, L⁻¹^(j+1) • divided (amplitude f j) β) +
        L⁻¹^m • tail L β (amplitude f m) from this N le_rfl
    intro m hm
    induction m with
    | zero => simp [amplitude]
    | succ m ih =>
      have prev := reg m (by omega)
      rw [show 2*(N-m) = 2*(N-(m+1))+2 by omega] at prev
      rw [ih (by omega), step hl prev β, Finset.sum_range_succ, Finset.sum_range_succ,
        show amplitude f (m+1) = deriv (divided (amplitude f m)) by rfl, pow_succ]
      module
  · have hn := reg N le_rfl
    have hb : ‖tail L β (amplitude f N)‖ ≤ mass L β * supNorm (amplitude f N) := by
      refine (norm_integral_le_of_norm_le ((wi hl).integrableOn.mul_const (supNorm (amplitude f N)))
        (Eventually.of_forall (estimate hn L))).trans ?_
      rw [integral_mul_const, mass]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ L⁻¹^N)]
    exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ L⁻¹^N)).trans (le_of_eq (by ring))

end AN15.Gaussian
