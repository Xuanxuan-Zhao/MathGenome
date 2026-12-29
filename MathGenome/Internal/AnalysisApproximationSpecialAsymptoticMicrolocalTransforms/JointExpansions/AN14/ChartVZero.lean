import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.ChartVZero
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

noncomputable section
open Filter Topology
namespace JointExpansions.AN14.Painleve.ChartRow
set_option maxHeartbeats 1000000

private theorem regV {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h : y-1 ≠ 0) :
    EnergyRow.V₀.regular x y := by
  simp [EnergyRow.regular, EnergyRow.admissibleBase, EnergyRow.equation,
    EnergyRow.reference, ordinary, base, exceptional, hx, hy, sub_ne_zero.mp h]

private theorem nearV {a : ℂ} (ha : a ≠ 0) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.1 ≠ 0 ∧ w.2-1 ≠ 0 ∧ w.2^2-1 ≠ 0 := by
  exact (continuousAt_fst.eventually_ne ha).and
    (((continuousAt_snd.sub continuousAt_const).eventually_ne (by simp)).and
    (((continuousAt_snd.pow 2).sub continuousAt_const).eventually_ne (by simp)))

private theorem yV (x : ℂ) : V₀.Y x = fun u => u := rfl
private theorem ySq (x : ℂ) : V₀Sq.Y x = fun u => u^2 := rfl
private theorem fV (p : Parameters) (s x : ℂ) : V₀.F p s x = fun _ => s/x := rfl
private theorem fSq (p : Parameters) (s x : ℂ) : V₀Sq.F p s x = fun _ => 0 := rfl

attribute [local fun_prop] analyticAt_fst analyticAt_snd

private theorem redV (p : Parameters) {s a : ℂ} (ha : a ≠ 0)
    (hs : s^2 = -2*p.β) : V₀.reductionAt p s a := by
  refine ⟨fun w => 1/2 + w.2/(w.2-1), fun w => -w.2/w.1,
    fun w => (w.2-1)^2/w.1^2*(p.α*w.2^2+p.β) +
      p.γ*w.2^2/w.1 + p.δ*w.2^2*(w.2+1)/(w.2-1),
    fun w => p.β*(w.2-3)/(w.1^2*(w.2-1)) + p.α*(w.2-1)^2/w.1^2 +
      p.γ/w.1 + p.δ*(w.2+1)/(w.2-1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · fun_prop (disch := simp [ha])
  · simp [k]
  filter_upwards [nearV ha] with ⟨x,u⟩ h
  obtain ⟨hx,hu1,_⟩ : x ≠ 0 ∧ u-1 ≠ 0 ∧ u^2-1 ≠ 0 := h
  dsimp only
  intro hu
  refine ⟨⟨hu, regV hx hu hu1, by simp [yV]⟩, ?_, ?_⟩
  · intro d
    simp [R, Z, yV, rhs, A, B, C, energy, EnergyRow.equation]
    field_simp
  · simp [R, Z, yV, rhs, A, B, C, energy, EnergyRow.equation, fV, k, div_pow, hs]
    field_simp
    ring

private lemma sqDeriv : deriv (fun z : ℂ => z^2) = fun z => 2*z := by
  ext z : 1
  simp

private lemma sqSecond (u : ℂ) : deriv (fun z : ℂ => 2*z) u = 2 := by
  simp

private theorem redSq (p : Parameters) {s a : ℂ} (ha : a ≠ 0)
    (hp : p.β = 0) : V₀Sq.reductionAt p s a := by
  let D := fun w : ℂ × ℂ => (w.2^2-1)^2/w.1^2*p.α + p.γ/w.1 +
    p.δ*(w.2^2+1)/(w.2^2-1)
  have hd : AnalyticAt ℂ D (a,0) := by
    unfold D
    fun_prop (disch := simp [ha])
  refine ⟨fun w => 2*w.2^2/(w.2^2-1), fun w => -w.2/w.1,
    fun w => w.2^2/2*D w, fun w => w.2/2*D w, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop (disch := simp [ha])
  · fun_prop
  · fun_prop
  · simp [k]
  filter_upwards [nearV ha] with ⟨x,u⟩ h
  obtain ⟨hx,_,hu1⟩ : x ≠ 0 ∧ u-1 ≠ 0 ∧ u^2-1 ≠ 0 := h
  dsimp only
  intro hu
  refine ⟨⟨hu, regV hx (pow_ne_zero 2 hu) hu1, by simp [ySq, hu]⟩, ?_, ?_⟩
  · intro d
    simp [R, Z, ySq, rhs, A, B, C, energy, EnergyRow.equation, hp, D, sqDeriv, sqSecond]
    field_simp
    ring
  · simp [R, Z, ySq, rhs, A, B, C, energy, EnergyRow.equation, fSq, k, hp, D, sqDeriv]
    field_simp
    ring_nf
    simp

private def tailV (p : Parameters) (x y : ℂ) :=
  -2*p.α*y + 2*p.γ*x/(y-1) + 2*p.δ*x^2*y/(y-1)^2

private theorem enV (p : Parameters) {a : ℂ} (ha : a ≠ 0) (hp : p.β ≠ 0) :
    V₀.energyAt p a := by
  refine ⟨fun w => w.1^2/(w.2-1)^2, fun _ => 0,
    fun w => 2*p.β + w.2*tailV p w.1 w.2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop (disch := simp)
  · fun_prop
  · unfold tailV
    fun_prop (disch := simp)
  · simp [ha]
  · filter_upwards [nearV ha] with ⟨x,u⟩ h hu d
    have h1 : u-1 ≠ 0 := h.2.1
    change u ≠ 0 at hu
    simp [scaledEnergy, k, energy, EnergyRow.E, EnergyRow.m, EnergyRow.n,
      EnergyRow.c, EnergyRow.equation, Z, yV, tailV]
    field_simp
    ring
  intro _
  constructor
  · obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (-2*p.β) (show 0 < 2 by decide)
    have hn : s ≠ 0 := by
      intro e
      simp [e, hp] at hs
    refine ⟨s, hs, by simpa [sign] using hs, ?_⟩
    simp only [fV, ne_eq, div_left_inj' ha]
    intro e
    exact hn (by simpa using (eq_neg_iff_add_eq_zero.mp e))
  · intro s hs
    change s^2 = -2*p.β at hs
    refine ⟨fun w => 2*p.β*(w.2-2)/(w.2-1)^2 + tailV p w.1 w.2, ?_, ?_⟩
    · unfold tailV
      fun_prop (disch := simp)
    filter_upwards [nearV ha] with ⟨x,u⟩ h hu
    have h1 : u-1 ≠ 0 := h.2.1
    have hx : x ≠ 0 := h.1
    change u ≠ 0 at hu
    simp [scaledEnergy, k, energy, EnergyRow.E, EnergyRow.m, EnergyRow.n,
      EnergyRow.c, EnergyRow.equation, Z, yV, tailV, fV, div_pow, hs]
    field_simp
    ring_nf
    simp

private theorem enSq (p : Parameters) {a : ℂ} (ha : a ≠ 0) (hp : p.β = 0) :
    V₀Sq.energyAt p a := by
  refine ⟨fun w => 4*w.1^2/(w.2^2-1)^2, fun _ => 0,
    fun w => tailV p w.1 (w.2^2), ?_, ?_, ?_, ?_, ?_, by simp [k]⟩
  · fun_prop (disch := simp)
  · fun_prop
  · unfold tailV
    fun_prop (disch := simp)
  · simp [ha]
  filter_upwards [nearV ha] with ⟨x,u⟩ h hu d
  have h1 : u^2-1 ≠ 0 := h.2.2
  change u ≠ 0 at hu
  simp [scaledEnergy, k, energy, EnergyRow.E, EnergyRow.m, EnergyRow.n,
    EnergyRow.c, EnergyRow.equation, Z, ySq, tailV, hp]
  field_simp
  ring

private lemma nearOrd {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : y-1 ≠ 0) :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (x,y), z.1 ≠ 0 ∧ z.2 ≠ 0 ∧ z.2-1 ≠ 0 :=
  (continuousAt_fst.eventually_ne hx).and ((continuousAt_snd.eventually_ne hy).and
    ((continuousAt_snd.sub continuousAt_const).eventually_ne h1))

private theorem liftV {a : ℂ} (ha : a ≠ 0) : V₀.liftingAt a := by
  intro U hU
  have h : ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ∈ U := continuousAt_snd hU
  filter_upwards [nearV ha, h] with ⟨x,y⟩ he hyU
  simp only [value, zero_add]
  intro hy _
  refine ⟨Prod.snd, analyticAt_snd, hyU, ?_⟩
  filter_upwards [nearOrd (x := x) (y := y) he.1 hy he.2.1] with z hz
  exact ⟨⟨hz.2.1, regV hz.1 hz.2.1 hz.2.2, by simp [yV]⟩, rfl⟩

private theorem liftSq {a : ℂ} (ha : a ≠ 0) : V₀Sq.liftingAt a := by
  intro U hU
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have h : ∀ᶠ w : ℂ × ℂ in 𝓝 (a,0), w.2 ∈ Metric.ball (0 : ℂ) (ε^2) :=
    continuousAt_snd (Metric.ball_mem_nhds _ (pow_pos hε 2))
  filter_upwards [nearV ha, h] with ⟨x,y⟩ he hyU
  simp only [value, zero_add]
  intro hy _
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq y (show 0 < 2 by decide)
  have hu0 : u ≠ 0 := by
    intro e
    exact hy (by simp [← hu, e])
  have huU : u ∈ U := by
    apply hsub
    simp only [Metric.mem_ball, dist_zero_right] at hyU ⊢
    exact (sq_lt_sq₀ (norm_nonneg u) hε.le).mp (by rw [← norm_pow, hu]; exact hyU)
  let f := fun t : ℂ => t^2
  have hf : AnalyticAt ℂ f u := by unfold f; fun_prop
  have hn : deriv f u ≠ 0 := by simp [f, hu0]
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hn
  have hg : AnalyticAt ℂ g y := hu ▸ hf.analyticAt_localInverse hn
  have hgy : g y = u := by
    rw [← hu]
    exact HasStrictFDerivAt.localInverse_apply_image ..
  have hi : ∀ᶠ t in 𝓝 y, (g t)^2 = t := by
    rw [← hu]
    exact hf.hasStrictDerivAt.eventually_right_inverse hn
  refine ⟨fun z => g z.2, hg.comp analyticAt_snd, (by rw [hgy]; exact huU : g y ∈ U), ?_⟩
  have ht : Tendsto Prod.snd (𝓝 (x,y)) (𝓝 y) := continuousAt_snd
  filter_upwards [nearOrd (x := x) (y := y) he.1 hy he.2.1, ht.eventually hi] with z hz hgz
  change (g z.2)^2 = z.2 at hgz
  have hnz : g z.2 ≠ 0 := by
    intro e
    exact hz.2.1 (hgz.symm.trans (by simp [e]))
  refine ⟨⟨hnz, ?_, by simp [ySq, hnz]⟩, hgz⟩
  simp only [ySq, hgz]
  exact regV hz.1 hz.2.1 hz.2.2

theorem chartVZero : V₀.conditions ∧ V₀Sq.conditions := by
  constructor
  · intro p hp a ha
    exact ⟨fun _ hs => redV p ha hs, enV p ha hp, liftV ha⟩
  · intro p hp a ha
    exact ⟨fun _ _ => redSq p ha hp, enSq p ha hp, liftSq ha⟩

end JointExpansions.AN14.Painleve.ChartRow
