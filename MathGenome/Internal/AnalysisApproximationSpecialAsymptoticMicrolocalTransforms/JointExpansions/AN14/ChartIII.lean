import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartIII
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow

attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxHeartbeats 1000000

private lemma root (z : ℂ) : ∃ s : ℂ, s^2 = z :=
  ⟨_, Complex.cpow_nat_inv_pow z (by decide : 2 ≠ 0)⟩

private lemma branch (z : ℂ) (hz : z ≠ 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ ∀ᶠ t in 𝓝 z, (g t)^2 = t := by
  obtain ⟨s, rfl⟩ := root z
  have hs : s ≠ 0 := by rintro rfl; simp at hz
  have h : AnalyticAt ℂ (fun t : ℂ => t^2) s := by fun_prop
  have hd : deriv (fun t : ℂ => t^2) s ≠ 0 := by simp [hs]
  exact ⟨_, h.analyticAt_localInverse hd, h.hasStrictDerivAt.eventually_right_inverse hd⟩

private lemma dx (u x : ℂ) : deriv (fun t : ℂ => t*u) x = u := by
  simp
private lemma du (x u : ℂ) : deriv (fun t : ℂ => x*t) u = x := by
  simp
private lemma dsq (u : ℂ) : deriv (fun t : ℂ => t^2) u = 2*u := by
  simp
private lemma duSq (x u : ℂ) : deriv (fun t : ℂ => x*t^2) u = x*(2*u) := by
  rw [deriv_const_mul _ (by fun_prop), dsq]
private lemma dduSq (x u : ℂ) : deriv (fun t : ℂ => x*(2*t)) u = x*2 := by
  rw [deriv_const_mul _ (by fun_prop), du]

private lemma yl (x : ℂ) : III₀.Y x = fun u => x*u := rfl
private lemma ys (x : ℂ) : III₀Sq.Y x = fun u => x*u^2 := rfl
private lemma reg {x u : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) : III₀.regular x u := by
  simp [regular, energy, EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.equation,
    EnergyRow.reference, ordinary, exceptional, base, yl, hx, hu]
private lemma regSq {x u : ℂ} (hx : x ≠ 0) (hu : u ≠ 0) : III₀Sq.regular x u := by
  simp [regular, energy, EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.equation,
    EnergyRow.reference, ordinary, exceptional, base, ys, hx, hu]

private lemma near {a b : ℂ} (ha : a ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,b), w.1 ≠ 0 :=
  continuousAt_fst.eventually_ne ha

private lemma ratio {x y : ℂ} (hx : x ≠ 0) :
    AnalyticAt ℂ (fun w : ℂ × ℂ => w.2/w.1) (x,y) :=
  analyticAt_snd.div analyticAt_fst hx

private lemma lift {a : ℂ} (ha : a ≠ 0) : III₀.liftingAt a := by
  intro U hU
  have h := (ratio (y := 0) ha).continuousAt
  filter_upwards [near ha, h.preimage_mem_nhds (by simpa using hU)] with w hx hw
  simp only [value, zero_add]
  intro hy _
  refine ⟨_, ratio hx, hw, ?_⟩
  filter_upwards [near hx, continuousAt_snd.eventually_ne (x := (w.1,w.2)) hy] with z hz ht
  exact ⟨reg hz (div_ne_zero ht hz), mul_div_cancel₀ _ hz⟩

private lemma liftSq {a : ℂ} (ha : a ≠ 0) : III₀Sq.liftingAt a := by
  intro U hU
  obtain ⟨ε, he, hε⟩ := Metric.mem_nhds_iff.mp hU
  have h := (ratio (y := 0) ha).continuousAt
  have hb : Metric.ball (0 : ℂ) (ε^2) ∈ 𝓝 ((0 : ℂ)/a) := by
    rw [zero_div]; exact Metric.ball_mem_nhds _ (pow_pos he _)
  filter_upwards [near ha, h.preimage_mem_nhds hb] with w hx hw
  simp only [value, zero_add]
  intro hy _
  obtain ⟨g,hg,hs⟩ := branch _ (div_ne_zero hy hx)
  refine ⟨_, AnalyticAt.comp (f := fun z : ℂ × ℂ => z.2/z.1) (x := (w.1,w.2)) hg (ratio hx), hε ?_, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right, Function.comp_apply]
    rw [← sq_lt_sq₀ (norm_nonneg _) he.le, ← norm_pow, hs.self_of_nhds]
    simpa [Metric.mem_ball] using hw
  · filter_upwards [near hx, continuousAt_snd.eventually_ne (x := (w.1,w.2)) hy,
      (ratio (y := w.2) hx).continuousAt.eventually hs] with z hz ht heq
    change (g (z.2/z.1))^2 = z.2/z.1 at heq
    have hn : g (z.2/z.1) ≠ 0 := by
      intro h0
      exact div_ne_zero ht hz (by rw [← heq, h0]; simp)
    refine ⟨regSq hz hn, ?_⟩
    simp only [Y, Function.comp_apply, heq, mul_div_cancel₀ _ hz]

private lemma dquot (c : ℂ) {x : ℂ} (hx : x ≠ 0) :
    deriv (fun t : ℂ => c/t) x = -c/x^2 := by
  rw [deriv_const_div c (d := fun t : ℂ => t) differentiableAt_id hx, deriv_id'', mul_one]

private lemma red {p : Parameters} {s a : ℂ} (ha : a ≠ 0) (hd : p.δ ≠ 0)
    (hs : s^2 = -p.δ) : III₀.reductionAt p s a := by
  have hn : s ≠ 0 := by rintro rfl; simp [hd] at hs
  refine ⟨fun _ => 1, fun w => -w.2/w.1,
    fun w => (p.δ+p.β*w.2)/w.1^2 + p.α*w.2^3 + p.γ*w.1^2*w.2^4,
    fun w => p.α+p.γ*w.1^2*w.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · fun_prop
  · exact Eventually.of_forall fun x => by norm_num [k]
  filter_upwards [near ha] with w hx
  rcases w with ⟨x,u⟩
  change x ≠ 0 at hx
  dsimp only
  intro hu
  have hR (d : ℂ) : u*III₀.R p x u d = 1*d^2 + -u/x*d +
      ((p.δ+p.β*u)/x^2 + p.α*u^3 + p.γ*x^2*u^4) := by
    simp only [R, Z, rhs, A, B, C, energy, EnergyRow.equation, yl,
      show ∀ b : ℂ, deriv (fun t : ℂ => t*b) = fun _ => b from fun b => funext (dx b),
      show deriv (fun t : ℂ => x*t) = fun _ => x from funext (du x),
      deriv_const, deriv_id'']
    field_simp
    ring
  refine ⟨reg hx hu, hR, ?_⟩
  rw [hR]
  simp only [show III₀.F p s = fun t v => (s-p.β*v/s)/t from rfl, k,
    dquot _ hx, deriv_div_const, deriv_const_sub,
    du, show p.δ = -(s^2) by rw [hs, neg_neg]]
  field_simp
  ring

private lemma redSq {p : Parameters} {s a : ℂ} (ha : a ≠ 0) (hd : p.δ = 0)
    (hs : s^2 = -p.β/2) : III₀Sq.reductionAt p s a := by
  refine ⟨fun _ => 1, fun w => -w.2/w.1,
    fun w => p.β/(2*w.1^2) + p.α*w.2^4/2 + p.γ*w.1^2*w.2^6/2,
    fun w => p.α*w.2/2+p.γ*w.1^2*w.2^3/2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := norm_num)
  · exact Eventually.of_forall fun x => by norm_num [k]
  filter_upwards [near ha] with w hx
  rcases w with ⟨x,u⟩
  change x ≠ 0 at hx
  dsimp only
  intro hu
  have hR (d : ℂ) : u*III₀Sq.R p x u d = 1*d^2 + -u/x*d +
      (p.β/(2*x^2) + p.α*u^4/2 + p.γ*x^2*u^6/2) := by
    simp only [R, Z, rhs, A, B, C, energy, EnergyRow.equation, ys,
      show ∀ b : ℂ, deriv (fun t : ℂ => t*b) = fun _ => b from fun b => funext (dx b),
      show deriv (fun t : ℂ => x*t^2) = fun t => x*(2*t) from funext (duSq x),
      deriv_const, dsq, dduSq, hd]
    field_simp
    ring
  refine ⟨regSq hx hu, hR, ?_⟩
  rw [hR]
  simp only [show III₀Sq.F p s = fun t _ => s/t from rfl, k,
    dquot _ hx, deriv_const,
    show p.β = -2*s^2 by rw [hs]; ring]
  field_simp
  ring

private lemma en {p : Parameters} {a : ℂ} (ha : a ≠ 0) (hd : p.δ ≠ 0) :
    III₀.energyAt p a := by
  have poly (x u : ℂ) (hx : x ≠ 0) (hu : u ≠ 0) (d : ℂ) :
      III₀.scaledEnergy p x u d = x^2*d^2 + 0*d +
        (p.δ+2*p.β*u-u^2-2*p.α*x^2*u^3-p.γ*x^4*u^4) := by
    simp only [scaledEnergy, k, energy, EnergyRow.E, EnergyRow.m, EnergyRow.n,
      EnergyRow.c, EnergyRow.equation, Z, yl, dx, du]
    field_simp
    ring
  refine ⟨fun w => w.1^2, fun _ => 0,
    fun w => p.δ+2*p.β*w.2-w.2^2-2*p.α*w.1^2*w.2^3-p.γ*w.1^4*w.2^4,
    by fun_prop, by fun_prop, by fun_prop, pow_ne_zero _ ha, ?_, ?_⟩
  · filter_upwards [near ha] with w hx using poly _ _ hx
  intro _
  constructor
  · obtain ⟨s, hs⟩ := root (-p.δ)
    have hn : s ≠ 0 := by rintro rfl; simp [hd] at hs
    refine ⟨s, hs, by simpa [sign] using hs, ?_⟩
    simpa [F, div_left_inj' ha] using (neg_ne_self.mpr hn).symm
  intro s hs
  change s^2 = -p.δ at hs
  have hn : s ≠ 0 := by rintro rfl; simp [hd] at hs
  refine ⟨fun w => (p.β/s)^2-1-2*p.α*w.1^2*w.2-p.γ*w.1^4*w.2^2, by fun_prop, ?_⟩
  filter_upwards [near ha] with w hx hu
  rw [poly _ _ hx hu]
  simp only [F, k, show p.δ = -(s^2) by rw [hs, neg_neg]]
  field_simp
  ring

private lemma enSq {p : Parameters} {a : ℂ} (ha : a ≠ 0) (hd : p.δ = 0)
    (hb : p.β ≠ 0) : III₀Sq.energyAt p a := by
  have poly (x u : ℂ) (hx : x ≠ 0) (hu : u ≠ 0) (d : ℂ) :
      III₀Sq.scaledEnergy p x u d = 4*x^2*d^2 + 0*d +
        (2*p.β-u^2-2*p.α*x^2*u^4-p.γ*x^4*u^6) := by
    simp only [scaledEnergy, k, energy, EnergyRow.E, EnergyRow.m, EnergyRow.n,
      EnergyRow.c, EnergyRow.equation, Z, ys, dx, duSq, hd]
    field_simp
    ring
  refine ⟨fun w => 4*w.1^2, fun _ => 0,
    fun w => 2*p.β-w.2^2-2*p.α*w.1^2*w.2^4-p.γ*w.1^4*w.2^6,
    by fun_prop, by fun_prop, by fun_prop, by simp [ha], ?_, ?_⟩
  · filter_upwards [near ha] with w hx using poly _ _ hx
  intro _
  constructor
  · obtain ⟨s, hs⟩ := root (-p.β/2)
    have hn : s ≠ 0 := fun h => div_ne_zero (neg_ne_zero.mpr hb) (two_ne_zero : (2 : ℂ) ≠ 0) (by rw [← hs, h]; simp)
    refine ⟨s, hs, by simpa [sign] using hs, ?_⟩
    simpa [F, div_left_inj' ha] using (neg_ne_self.mpr hn).symm
  intro s hs
  change s^2 = -p.β/2 at hs
  refine ⟨fun w => -1-2*p.α*w.1^2*w.2^2-p.γ*w.1^4*w.2^4, by fun_prop, ?_⟩
  filter_upwards [near ha] with w hx hu
  rw [poly _ _ hx hu]
  simp only [F, k, show p.β = -2*s^2 by rw [hs]; ring]
  field_simp
  ring

theorem chartIII : III₀.conditions ∧ III₀Sq.conditions := by
  constructor
  · intro p hd a ha
    exact ⟨fun _ hs => red ha hd hs, en ha hd, lift ha⟩
  · intro p h a ha
    change p.δ = 0 ∧ p.β ≠ 0 at h
    exact ⟨fun _ hs => redSq ha h.1 hs, enSq ha h.1 h.2, liftSq ha⟩

end JointExpansions.AN14.Painleve.ChartRow
