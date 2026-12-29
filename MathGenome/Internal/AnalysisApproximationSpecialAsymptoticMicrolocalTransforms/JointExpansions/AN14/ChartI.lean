import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartI
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FieldSimp

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

private lemma yDeriv (x : ℂ) :
    deriv (IInf.Y x) = fun u => -2 * (u ^ (3 : ℕ))⁻¹ := by
  have he : IInf.Y x = fun u => u ^ (-2 : ℤ) := by
    ext1 u
    simp [Y, zpow_neg]
  rw [he, deriv_zpow']
  norm_num [zpow_neg]

private lemma ySecond (x u : ℂ) :
    deriv (deriv (IInf.Y x)) u = 6 / u^4 := by
  rw [yDeriv]
  have he : (fun v : ℂ => (v^3)⁻¹) = fun v => v ^ (-3 : ℤ) := by
    ext1 v
    simp [zpow_neg]
  rw [deriv_const_mul_field, he, deriv_zpow]
  norm_num [zpow_neg, div_eq_mul_inv]
  ring

private lemma regI (x u : ℂ) (hu : u ≠ 0) : IInf.regular x u := by
  simp [regular, yDeriv, energy, EnergyRow.regular, EnergyRow.admissibleBase,
    EnergyRow.equation, EnergyRow.reference, ordinary, exceptional, base, Y, hu]

private lemma reductionFormula (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    u * IInf.R p x u d = 3*d^2 + 0*d + (-3-x*u^4/2) := by
  unfold R
  rw [ySecond, yDeriv]
  simp [energy, EnergyRow.equation, rhs, A, B, C, Y]
  field_simp
  ring

private lemma energyFormula (p : Parameters) (x u d : ℂ) (hu : u ≠ 0) :
    IInf.scaledEnergy p x u d = 4*d^2 + (-2*u^5)*d + (-4-2*x*u^4) := by
  unfold scaledEnergy Z
  rw [yDeriv]
  simp [energy, EnergyRow.E, EnergyRow.m, EnergyRow.n, EnergyRow.c, EnergyRow.equation, Y, k]
  field_simp
  ring

private lemma fxI (p : Parameters) (s x u : ℂ) :
    deriv (fun t => IInf.F p s t u) x = s*u^4/4 := by
  unfold F
  simp only
  rw [deriv_add_const, deriv_const_mul_field, deriv_const_add, deriv_div_const,
    deriv_mul_const, deriv_id'']
  · ring
  · fun_prop

private lemma fuI (p : Parameters) (s x u : ℂ) :
    deriv (IInf.F p s x) u = s*x*u^3+5*u^4/4 := by
  change deriv (fun t : ℂ => s*(1+x*t^4/4)+t^5/4) u = _
  rw [deriv_fun_add, deriv_const_mul_field, deriv_const_add, deriv_div_const,
    deriv_const_mul_field, deriv_pow_field, deriv_div_const, deriv_pow_field]
  · norm_num
    ring
  all_goals fun_prop

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private lemma reduceI (p : Parameters) (a s : ℂ) (hs : IInf.sign p s) :
    IInf.reductionAt p s a := by
  refine ⟨fun _ => 3, fun _ => 0, fun w => -3-w.1*w.2^4/2,
    fun w => -w.2*(s*w.1+w.2)*(s*w.1+2*w.2)/16,
    analyticAt_const, analyticAt_const, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · exact Eventually.of_forall fun x => by norm_num [k]
  refine Eventually.of_forall fun ⟨x,u⟩ hu =>
    ⟨regI x u hu, fun d => reductionFormula p x u d hu, ?_⟩
  dsimp only
  rw [reductionFormula _ _ _ _ hu, fxI, fuI]
  change s^2 = 1 at hs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp only [F, k] <;> ring

private lemma scaledI (p : Parameters) (a : ℂ) : IInf.energyAt p a := by
  refine ⟨fun _ => 4, fun w => -2*w.2^5, fun w => -4-2*w.1*w.2^4,
    analyticAt_const, ?_, ?_, by norm_num,
    Eventually.of_forall fun w hu d => energyFormula p w.1 w.2 d hu, ?_⟩
  · fun_prop
  · fun_prop
  intro _
  refine ⟨⟨1, ?_, ?_, ?_⟩, ?_⟩
  · norm_num [sign]
  · norm_num [sign]
  · norm_num [F]
  intro s hs
  refine ⟨fun w => w.2^2*(w.1^2-w.2^2)/4, ?_, ?_⟩
  · fun_prop
  refine Eventually.of_forall fun w hu => ?_
  rw [energyFormula _ _ _ _ hu]
  change s^2 = 1 at hs
  rcases sq_eq_one_iff.mp hs with rfl | rfl <;> simp only [F, k] <;> ring

private lemma inverseI (x u : ℂ) (hu : u ≠ 0) :
    ∃ g : ℂ × ℂ → ℂ, AnalyticAt ℂ g (x,IInf.Y x u) ∧ g (x,IInf.Y x u) = u ∧
      ∀ᶠ z : ℂ × ℂ in 𝓝 (x,IInf.Y x u), IInf.regular z.1 (g z) ∧
        IInf.Y z.1 (g z) = z.2 := by
  have hy : AnalyticAt ℂ (IInf.Y x) u := by
    change AnalyticAt ℂ (fun t : ℂ => 1/t^2) u
    fun_prop (disch := simp [hu])
  have hd := (regI x u hu).2.2
  let r := hy.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r (IInf.Y x u) := hy.analyticAt_localInverse hd
  have he : r (IInf.Y x u) = u :=
    (hy.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  refine ⟨r ∘ Prod.snd, AnalyticAt.comp (f := Prod.snd) (x := (x, IInf.Y x u)) hr analyticAt_snd, he, ?_⟩
  have hn : ∀ᶠ t in 𝓝 (IInf.Y x u), r t ≠ 0 :=
    hr.continuousAt.eventually_ne (by rw [he]; exact hu)
  have ht : Tendsto Prod.snd (𝓝 (x,IInf.Y x u)) (𝓝 (IInf.Y x u)) :=
    continuous_snd.continuousAt
  filter_upwards [ht.eventually hn,
    ht.eventually (hy.hasStrictDerivAt.eventually_right_inverse hd)] with z hz h
  exact ⟨regI _ _ hz, h⟩

private lemma liftI (a : ℂ) : IInf.liftingAt a := by
  intro U hU
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have ht : Tendsto Prod.snd (𝓝 (a,(0 : ℂ))) (𝓝 (0 : ℂ)) := continuous_snd.continuousAt
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (pow_pos hε 2))] with w hw
  dsimp only [value]
  intro hw0 _
  -- Only the value of the root is used here. Analyticity comes from inverseI.
  let u : ℂ := w.2 ^ ((2 : ℂ)⁻¹)
  have hu : u^2 = w.2 := Complex.cpow_nat_inv_pow _ (by decide : 2 ≠ 0)
  have hn : u ≠ 0 := by
    intro h
    exact hw0 (by simp [← hu,h])
  have hsmall : u ∈ U := by
    apply hsub
    simp only [Metric.mem_ball, dist_zero_right] at hw ⊢
    rw [← hu, norm_pow] at hw
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hw
  rw [show w.2⁻¹ = IInf.Y w.1 u by simp [Y,hu]]
  obtain ⟨g,hg,he,hr⟩ := inverseI w.1 u hn
  exact ⟨g,hg,he.symm ▸ hsmall,hr⟩

theorem chartI : IInf.conditions := by
  intro p _ a _
  exact ⟨reduceI p a, scaledI p a, liftI a⟩

end JointExpansions.AN14.Painleve.ChartRow
