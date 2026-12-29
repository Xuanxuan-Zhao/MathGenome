import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartII
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow
namespace IIChart

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private lemma Yu (x : ℂ) : deriv (IIInf.Y x) = fun u => -(u^2)⁻¹ := by
  funext u
  change deriv (fun t : ℂ => 1/t) u = _
  simp only [one_div, deriv_inv]

private lemma Yuu (x u : ℂ) (hu : u ≠ 0) :
    deriv (deriv (IIInf.Y x)) u = 2 / u^3 := by
  rw [Yu]
  refine Eq.trans ((((hasDerivAt_id' u).pow 2).inv (pow_ne_zero 2 hu)).neg.deriv) ?_
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma reg (x u : ℂ) (hu : u ≠ 0) : IIInf.regular x u := by
  simp [regular, Yu, energy, EnergyRow.regular, EnergyRow.admissibleBase,
    EnergyRow.equation, base, ordinary, exceptional, EnergyRow.reference, Y, hu]

private lemma red (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    u * IIInf.R p x u d = 2*d^2 + 0*d + (-2-x*u^2-p.α*u^3) := by
  unfold R
  rw [Yuu x u hu, Yu]
  have h : deriv (fun _ : ℂ => 1/u) = fun _ => 0 := funext fun t => deriv_const t _

  simp only [energy, EnergyRow.equation, rhs, A, B, C, Y, h, deriv_const, zero_mul, zero_add]
  field_simp
  ring

private lemma scaled (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    IIInf.scaledEnergy p x u d = 1*d^2 + (-(u^3))*d + (-1-x*u^2-2*p.α*u^3) := by
  unfold scaledEnergy Z
  rw [Yu]
  simp only [energy, k, EnergyRow.equation, EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, Y, deriv_const]
  field_simp
  ring

private lemma Fx (p : Parameters) (s x u : ℂ) :
    deriv (fun t => IIInf.F p s t u) x = s*u^2/2 := by
  simp only [F]
  rw [((((((hasDerivAt_id' x).mul_const (u^2)).div_const 2).const_add 1).add_const
    (p.α*u^3)).const_mul s).add_const (u^3/2) |>.deriv]
  ring

private lemma Fu (p : Parameters) (s x u : ℂ) :
    deriv (IIInf.F p s x) u = s*(x*u + 3*p.α*u^2) + 3*u^2/2 := by
  change deriv (fun t => s*(1+x*t^2/2+p.α*t^3)+t^3/2) u = _
  have h := hasDerivAt_id' u
  refine Eq.trans ((((((h.pow 2).const_mul x).div_const 2).const_add 1).add
    ((h.pow 3).const_mul p.α)).const_mul s |>.add ((h.pow 3).div_const 2) |>.deriv) ?_
  ring

lemma reduction (p : Parameters) (s a : ℂ) (hs : IIInf.sign p s) :
    IIInf.reductionAt p s a := by
  refine ⟨fun _ => 2, fun _ => 0, fun w => -2-w.1*w.2^2-p.α*w.2^3,
    fun w => -(s*p.α+1/2)*(s*w.1/2+(s*p.α+1/2)*w.2),
    by fun_prop, by fun_prop, by fun_prop, by fun_prop, ?_, ?_⟩
  · exact Eventually.of_forall fun _ => ⟨by simp [k]; ring, rfl⟩
  refine Eventually.of_forall ?_
  rintro ⟨x,u⟩
  dsimp only
  intro hu
  refine ⟨reg x u hu, fun d => red p x u d hu, ?_⟩
  rw [red _ _ _ _ hu, Fx, Fu]
  simp only [F, k]
  rcases sq_eq_one_iff.mp (show s^2 = 1 from hs) with rfl | rfl <;> ring

lemma energyExpansion (p : Parameters) (a : ℂ) : IIInf.energyAt p a := by
  refine ⟨fun _ => 1, fun w => -(w.2^3), fun w => -1-w.1*w.2^2-2*p.α*w.2^3,
    by fun_prop, by fun_prop, by fun_prop, one_ne_zero,
    Eventually.of_forall fun w hu d => scaled p w.1 w.2 d hu, ?_⟩
  intro _
  refine ⟨⟨1, by simp [sign], by simp [sign], by norm_num [F]⟩, ?_⟩
  intro s hs
  refine ⟨fun w => (w.1/2+p.α*w.2)^2-w.2^2/4, by fun_prop, Eventually.of_forall ?_⟩
  rintro ⟨x,u⟩ hu
  rw [scaled _ _ _ _ hu]
  simp only [F, k]
  rcases sq_eq_one_iff.mp (show s^2 = 1 from hs) with rfl | rfl <;> ring

lemma liftInverse (a : ℂ) : IIInf.liftingAt a := by
  intro U hU
  have h : ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ∈ U :=
    continuous_snd.continuousAt.preimage_mem_nhds hU
  filter_upwards [h] with w hw
  dsimp only [value]
  intro hu _
  have hy : w.2⁻¹ ≠ 0 := inv_ne_zero hu
  refine ⟨fun z => z.2⁻¹, analyticAt_snd.inv hy, by simpa using hw, ?_⟩
  filter_upwards [(continuous_snd.continuousAt (x := (w.1,w.2⁻¹))).eventually_ne hy] with z hz
  exact ⟨reg _ _ (inv_ne_zero hz), by simp [Y]⟩

end IIChart

theorem chartII : IIInf.conditions := by
  intro p _ a _
  exact ⟨fun s hs => IIChart.reduction p s a hs, IIChart.energyExpansion p a,
    IIChart.liftInverse a⟩

end JointExpansions.AN14.Painleve.ChartRow
