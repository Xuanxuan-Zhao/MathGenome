import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartIV
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

private lemma dsq : deriv (fun t : ℂ => t^2) = fun t => 2*t := by
  ext1 t
  simp

private lemma ddsq (u : ℂ) : deriv (fun t : ℂ => 2*t) u = 2 := by
  simp

private lemma ddinv {u : ℂ} (hu : u ≠ 0) :
    deriv (fun t : ℂ => -(t^2)⁻¹) u = 2/u^3 := by
  refine ((((hasDerivAt_id' u).pow 2).inv (by exact pow_ne_zero 2 hu)).neg.deriv).trans ?_
  norm_num
  field_simp

private lemma y0 (x : ℂ) : IV₀.Y x = fun t => t := rfl
private lemma ySq (x : ℂ) : IV₀Sq.Y x = fun t => t^2 := rfl
private lemma yInf (x : ℂ) : IVInf.Y x = fun t => t⁻¹ := by ext1 t; simp [Y]
attribute [local fun_prop] analyticAt_fst analyticAt_snd
private lemma reg0 (x u : ℂ) (hu : u ≠ 0) : IV₀.regular x u := by
  simp [regular, energy, EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.reference,
    EnergyRow.equation, ordinary, exceptional, base, y0, hu, deriv_id'']

private lemma regSq (x u : ℂ) (hu : u ≠ 0) : IV₀Sq.regular x u := by
  simp [regular, energy, EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.reference,
    EnergyRow.equation, ordinary, exceptional, base, ySq, hu]

private lemma regInf (x u : ℂ) (hu : u ≠ 0) : IVInf.regular x u := by
  simp [regular, energy, EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.reference,
    EnergyRow.equation, ordinary, exceptional, base, yInf, hu, deriv_inv]


private lemma dc (c : ℂ) : deriv (fun _ : ℂ => c) = fun _ => 0 := by ext1; simp

private lemma acc0 (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    u * IV₀.R p x u d =
      1/2*d^2 + 0*d + (3*u^4/2 + 4*x*u^3 + 2*(x^2-p.α)*u^2 + p.β) := by
  simp only [R, rhs, A, B, C, energy,
    EnergyRow.equation, Z, y0, dc, deriv_const, deriv_id'']
  field_simp
  ring

private lemma en0 (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    IV₀.scaledEnergy p x u d =
      1*d^2 + 0*d + (-u^4 - 4*x*u^3 - 4*(x^2-p.α)*u^2 + 2*p.β) := by
  simp only [scaledEnergy, k, EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, energy,
    EnergyRow.equation, Z, y0, deriv_const, deriv_id'']
  field_simp
  ring

private lemma acc1 (p : Parameters) (hb : p.β = 0) (x u d : ℂ) (hu : u ≠ 0) :
    u * IV₀Sq.R p x u d =
      0*d^2 + 0*d + (3*u^6/4 + 2*x*u^4 + (x^2-p.α)*u^2) := by
  simp only [R, rhs, A, B, C, energy,
    EnergyRow.equation, Z, ySq, dc, deriv_const, dsq, ddsq, hb]
  field_simp
  ring

private lemma en1 (p : Parameters) (hb : p.β = 0) (x u d : ℂ) (hu : u ≠ 0) :
    IV₀Sq.scaledEnergy p x u d =
      4*d^2 + 0*d + (-u^6 - 4*x*u^4 - 4*(x^2-p.α)*u^2) := by
  simp only [scaledEnergy, k, EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, energy,
    EnergyRow.equation, Z, ySq, deriv_const, dsq, hb]
  field_simp
  ring

private lemma acc2 (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    u * IVInf.R p x u d =
      3/2*d^2 + 0*d + (-3/2 - 4*x*u - 2*(x^2-p.α)*u^2 - p.β*u^4) := by
  simp only [R, rhs, A, B, C, energy,
    EnergyRow.equation, Z, yInf, dc, deriv_const, deriv_inv', ddinv hu]
  field_simp
  ring

private lemma en2 (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    IVInf.scaledEnergy p x u d =
      1*d^2 + (-4*u^2)*d + (-1 - 4*x*u - 4*(x^2-p.α)*u^2 + 2*p.β*u^4) := by
  simp only [scaledEnergy, k, EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, energy,
    EnergyRow.equation, Z, yInf, deriv_const, deriv_inv']
  field_simp
  ring

private lemma fx (p : Parameters) (s x u : ℂ) :
    deriv (fun t => IVInf.F p s t u) x = 2*s*u := by
  refine (((((hasDerivAt_id' x).const_mul (2*s)).mul_const u).const_add s).add_const
    ((2-2*s*p.α)*u^2)).deriv.trans ?_
  ring

private lemma fu (p : Parameters) (s x u : ℂ) :
    deriv (IVInf.F p s x) u = 2*s*x + (2-2*s*p.α)*(2*u) := by
  refine ((((hasDerivAt_id' u).const_mul (2*s*x)).const_add s).add
    (((hasDerivAt_id' u).pow 2).const_mul (2-2*s*p.α))).deriv.trans ?_
  norm_num

private lemma redInf (p : Parameters) (s a : ℂ) (hs : s^2 = 1) :
    IVInf.reductionAt p s a := by
  refine ⟨fun _ => 3/2, fun _ => 0,
    fun w => -3/2 - 4*w.1*w.2 - 2*(w.1^2-p.α)*w.2^2 - p.β*w.2^4,
    fun _ => -((2-2*s*p.α)^2)/2 - p.β, by fun_prop, by fun_prop, by fun_prop,
    by fun_prop, Eventually.of_forall (by intro; norm_num [k]), ?_⟩
  apply Eventually.of_forall
  rintro ⟨x,u⟩
  dsimp only
  intro hu
  refine ⟨regInf x u hu, fun d => acc2 p x u d hu, ?_⟩
  rw [acc2 p x u _ hu, fx, fu]
  simp only [k, F]
  linear_combination (3/2 + 4*x*u + 2*(x^2-p.α)*u^2) * hs

private lemma red0 (p : Parameters) (s a : ℂ) (hs : s^2 = -2*p.β) :
    IV₀.reductionAt p s a := by
  refine ⟨fun _ => 1/2, fun _ => 0,
    fun w => 3*w.2^4/2 + 4*w.1*w.2^3 + 2*(w.1^2-p.α)*w.2^2 + p.β,
    fun w => 3*w.2^2/2 + 4*w.1*w.2 + 2*(w.1^2-p.α), by fun_prop, by fun_prop,
    by fun_prop, by fun_prop, Eventually.of_forall (by intro; norm_num [k]), ?_⟩
  apply Eventually.of_forall
  rintro ⟨x,u⟩
  dsimp only
  intro hu
  refine ⟨reg0 x u hu, fun d => acc0 p x u d hu, ?_⟩
  rw [acc0 p x u _ hu, show IV₀.F p s = fun _ _ => s from rfl]
  simp only [k, deriv_const, hs]
  ring

private lemma redSq (p : Parameters) (hb : p.β = 0) (s a : ℂ) :
    IV₀Sq.reductionAt p s a := by
  refine ⟨fun _ => 0, fun _ => 0,
    fun w => 3*w.2^6/4 + 2*w.1*w.2^4 + (w.1^2-p.α)*w.2^2,
    fun w => 3*w.2^5/4 + 2*w.1*w.2^3 + (w.1^2-p.α)*w.2, by fun_prop, by fun_prop,
    by fun_prop, by fun_prop, Eventually.of_forall (by intro; norm_num [k]), ?_⟩
  apply Eventually.of_forall
  rintro ⟨x,u⟩
  dsimp only
  intro hu
  refine ⟨regSq x u hu, fun d => acc1 p hb x u d hu, ?_⟩
  rw [acc1 p hb x u _ hu, show IV₀Sq.F p s = fun _ _ => 0 from rfl]
  simp only [k, deriv_const]
  ring

private lemma energy0 (p : Parameters) (hb : p.β ≠ 0) (a : ℂ) : IV₀.energyAt p a := by
  refine ⟨fun _ => 1, fun _ => 0,
    fun w => -w.2^4 - 4*w.1*w.2^3 - 4*(w.1^2-p.α)*w.2^2 + 2*p.β,
    by fun_prop, by fun_prop, by fun_prop, one_ne_zero,
    Eventually.of_forall (fun w hu d => en0 p w.1 w.2 d hu), ?_⟩
  intro _
  constructor
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2*p.β) zero_lt_two
    refine ⟨s, hs, by simp [sign, hs], ?_⟩
    change s ≠ -s
    intro h
    have hz : s = 0 := by linear_combination h / 2
    simp [hz, hb] at hs
  · intro s hs
    change s^2 = -2*p.β at hs
    refine ⟨fun w => -w.2^3 - 4*w.1*w.2^2 - 4*(w.1^2-p.α)*w.2, by fun_prop, ?_⟩
    apply Eventually.of_forall
    rintro ⟨x,u⟩ hu
    rw [en0 p _ _ _ hu]
    simp only [F, k, hs]
    ring

private lemma energySq (p : Parameters) (hb : p.β = 0) (a : ℂ) : IV₀Sq.energyAt p a := by
  refine ⟨fun _ => 4, fun _ => 0,
    fun w => -w.2^6 - 4*w.1*w.2^4 - 4*(w.1^2-p.α)*w.2^2,
    by fun_prop, by fun_prop, by fun_prop, by norm_num,
    Eventually.of_forall (fun w hu d => en1 p hb w.1 w.2 d hu), by simp [k]⟩

private lemma energyInf (p : Parameters) (a : ℂ) : IVInf.energyAt p a := by
  refine ⟨fun _ => 1, fun w => -4*w.2^2,
    fun w => -1 - 4*w.1*w.2 - 4*(w.1^2-p.α)*w.2^2 + 2*p.β*w.2^4,
    by fun_prop, by fun_prop, by fun_prop, one_ne_zero,
    Eventually.of_forall (fun w hu d => en2 p w.1 w.2 d hu), ?_⟩
  intro _
  constructor
  · exact ⟨1, by norm_num [sign], by norm_num [sign], by norm_num [F]⟩
  · intro s hs
    change s^2 = 1 at hs
    let b := 2-2*s*p.α
    refine ⟨fun w => 4*s*w.1*b - 8*s*w.1 + (b^2-4*b+2*p.β)*w.2, by fun_prop, ?_⟩
    apply Eventually.of_forall
    rintro ⟨x,u⟩ hu
    rw [en2 p _ _ _ hu]
    simp only [F, k, b]
    linear_combination ((1+2*x*u)^2 - 4*p.α*u^2) * hs

/-- Pull the analytic local inverse in the second variable back to the product. -/
private lemma liftBranch (r : ChartRow) (f : ℂ → ℂ) (hy : ∀ x, r.Y x = f)
    (hr : ∀ x u, u ≠ 0 → r.regular x u)
    (x y u : ℂ) (U : Set ℂ) (hu : u ≠ 0) (hU : u ∈ U)
    (he : f u = y) (ha : AnalyticAt ℂ f u) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (x,y) ∧ g (x,y) ∈ U ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), r.regular z.1 (g z) ∧ r.Y z.1 (g z) = z.2 := by
  subst y
  have hd : deriv f u ≠ 0 := by simpa only [hy] using (hr x u hu).2.2
  let i := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hi : i (f u) = u := (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hg : AnalyticAt ℂ (i ∘ Prod.snd) (x,f u) :=
    AnalyticAt.comp (f := (Prod.snd : ℂ × ℂ → ℂ)) (x := (x, f u)) (ha.analyticAt_localInverse hd) analyticAt_snd
  refine ⟨i ∘ Prod.snd, hg, by simpa [hi], ?_⟩
  have ht : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (x,f u)) (𝓝 (f u)) :=
    continuous_snd.continuousAt
  filter_upwards [ht.eventually (ha.hasStrictDerivAt.eventually_right_inverse hd),
    hg.continuousAt.eventually_ne (show (i ∘ Prod.snd) (x,f u) ≠ 0 by simpa [hi])]
    with z hz hn
  exact ⟨hr _ _ hn, by rw [hy]; exact hz⟩

private lemma lift0 (a : ℂ) : IV₀.liftingAt a := by
  intro U hU
  have ht : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (a,0)) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ht hU] with w hw
  simp only [value, zero_add]
  intro hu _
  exact liftBranch IV₀ _ y0 reg0 _ _ w.2 U hu hw rfl (by fun_prop)

private lemma liftInf (a : ℂ) : IVInf.liftingAt a := by
  intro U hU
  have ht : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (a,0)) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ht hU] with w hw
  simp only [value]
  intro hu _
  exact liftBranch IVInf _ yInf regInf _ _ w.2 U hu hw rfl (by fun_prop (disch := assumption))

private lemma liftSq (a : ℂ) : IV₀Sq.liftingAt a := by
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto (Prod.snd : ℂ × ℂ → ℂ) (𝓝 (a,0)) (𝓝 0) := continuous_snd.continuousAt
  filter_upwards [ht (Metric.ball_mem_nhds 0 (pow_pos hε 2))] with w hw
  simp only [value, zero_add]
  intro hy _
  obtain ⟨u,he⟩ := IsAlgClosed.exists_pow_nat_eq w.2 zero_lt_two
  have hu : u ≠ 0 := by
    intro h
    exact hy (by rw [← he, h]; norm_num)
  refine liftBranch IV₀Sq _ ySq regSq _ _ u U hu (hsub ?_) he (by fun_prop)
  change w.2 ∈ Metric.ball (0 : ℂ) (ε^2) at hw
  rw [Metric.mem_ball, dist_zero_right, ← he, norm_pow] at hw
  rw [Metric.mem_ball, dist_zero_right]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le hw

theorem chartIV : IV₀.conditions ∧ IV₀Sq.conditions ∧ IVInf.conditions := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hb a _
    exact ⟨fun s hs => red0 p s a hs, energy0 p hb a, lift0 a⟩
  · intro p hb a _
    exact ⟨fun s _ => redSq p hb s a, energySq p hb a, liftSq a⟩
  · intro p _ a _
    exact ⟨fun s hs => redInf p s a hs, energyInf p a, liftInf a⟩

end JointExpansions.AN14.Painleve.ChartRow
