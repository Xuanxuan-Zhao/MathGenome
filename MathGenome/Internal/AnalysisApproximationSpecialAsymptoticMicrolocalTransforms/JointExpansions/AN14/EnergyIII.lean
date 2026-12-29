import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyIII
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow
attribute [local fun_prop] analyticAt_fst analyticAt_snd

namespace Third

variable (p : Parameters) (x y : ℂ)

theorem cubic (hy : y ≠ 0) :
    deriv (III.m x) y + 2 * A .III x y * III.m x y = 0 := by
  change deriv (fun t => x^2/t^2) y + 2 * (1/y) * (x^2/y^2) = 0
  rw [((hasDerivAt_const y (x^2)).fun_div ((hasDerivAt_id' y).fun_pow 2)
    (pow_ne_zero 2 hy)).deriv]
  norm_num
  field_simp
  ring

theorem mx : deriv (fun t => III.m t y) x = 2*x/y^2 := by
  change deriv (fun t => t^2/y^2) x = _
  rw [(((hasDerivAt_id' x).fun_pow 2).div_const (y^2)).deriv]
  norm_num

theorem cy (hx : x ≠ 0) (hy : y ≠ 0) :
    deriv (III.c p x) y + 2 * III.m x y * C .III p x y = 0 := by
  have h := hasDerivAt_id' y
  have h2 := h.fun_pow 2
  have hc := (((h.const_mul (-2*p.α*x)).sub (h2.const_mul (p.γ*x^2))).add
    ((hasDerivAt_const y (2*p.β*x)).div h hy)).add
    ((hasDerivAt_const y (p.δ*x^2)).div h2 (pow_ne_zero 2 hy))
  rw [show deriv (III.c p x) y = _ from hc.deriv]
  simp [m, equation, C]
  field_simp
  ring

theorem cx : deriv (fun t => III.c p t y) x =
    -2*p.α*y - 2*p.γ*x*y^2 + 2*p.β/y + 2*p.δ*x/y^2 := by
  have h := hasDerivAt_id' x
  have h2 := h.fun_pow 2
  have hc := ((((h.const_mul (-2*p.α)).mul_const y).sub
    ((h2.const_mul p.γ).mul_const (y^2))).add ((h.const_mul (2*p.β)).div_const y)).add
    ((h2.const_mul p.δ).div_const (y^2))
  rw [show deriv (fun t => III.c p t y) x = _ from hc.deriv]
  simp
  ring

theorem lzero (hx : x ≠ 0) (hy : y ≠ 0) : III₀.L x y = 0 := by
  have h := (hasDerivAt_const y (-2*x)).div (hasDerivAt_id' y) hy
  unfold L
  rw [show deriv (III₀.n x) y = _ from h.deriv,
    show deriv (fun t => III₀.m t y) x = _ from mx x y]
  simp [m,n,equation,A,B,hx,hy]
  field_simp
  ring

theorem lfull (hx : x ≠ 0) (hy : y ≠ 0) (h1 : y-1 ≠ 0) :
    III.L x y = -4*y/(x*(y-1)^2) := by
  have h := ((hasDerivAt_const y (-2*x)).div (hasDerivAt_id' y) hy).add
    ((hasDerivAt_const y (4*x)).div ((hasDerivAt_id' y).sub_const 1) h1)
  unfold L
  rw [show deriv (III.n x) y = _ from h.deriv, mx]
  simp [m,n,equation,A,B]
  field_simp
  ring

def prim (_x y : ℂ) := -8/(y-1) - 8/(y-1)^2
def coeff (x y : ℂ) := -4*y/(x*(y-1)^2)
def rest (p : Parameters) (x y : ℂ) :=
  -4*((p.α*y-p.β)*(y+1)+x*(p.γ*y^2-p.δ))/(y-1)^2

theorem dzero (hx : x ≠ 0) (hy : y ≠ 0) :
    III₀.PrimitiveAt p (fun _ _ => 0) x y := by
  have h := ((hasDerivAt_id' x).const_mul (-2 : ℂ)).div_const y
  have hc : deriv (III₀.c p x) y + 2 * III₀.m x y * C III₀.equation p x y = 0 :=
    cy p x y hx hy
  unfold PrimitiveAt D
  rw [show deriv (fun t => III₀.n t y) x = _ from h.deriv, lzero x y hx hy,
    add_assoc (_ + _) _ _, hc]
  simp [n, B, equation]
  convert hasDerivAt_const y (0 : ℂ) using 1
  field_simp
  ring

theorem dfull (hx : x ≠ 0) (hy : y ≠ 0) (h1 : y-1 ≠ 0) :
    III.PrimitiveAt p prim x y := by
  have h := (((hasDerivAt_id' x).const_mul (-2 : ℂ)).div_const y).add
    (((hasDerivAt_id' x).const_mul (4 : ℂ)).div_const (y-1))
  have t := (hasDerivAt_id' y).sub_const 1
  have hp := ((hasDerivAt_const y (-8 : ℂ)).div t h1).sub
    ((hasDerivAt_const y (8 : ℂ)).div (t.fun_pow 2) (pow_ne_zero 2 h1))
  unfold PrimitiveAt D
  rw [show deriv (fun t => III.n t y) x = _ from h.deriv, lfull x y hx hy h1,
    add_assoc (_ + _) _ _, show III.equation = Equation.III from rfl, cy p x y hx hy]
  convert hp using 1
  · rfl
  simp [n, B]
  field_simp
  ring

theorem rzero (hx : x ≠ 0) (hy : y ≠ 0) :
    III₀.R p x y = -4*p.α*y - 4*p.γ*x*y^2 := by
  unfold R
  rw [show deriv (fun t => III₀.c p t y) x = _ from cx p x y, lzero x y hx hy]
  simp [n,equation,C]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem rfull (hx : x ≠ 0) (hy : y ≠ 0) (h1 : y-1 ≠ 0) :
    III.R p x y = rest p x y := by
  unfold R
  rw [cx, lfull x y hx hy h1]
  simp [n,equation,C,c,rest]
  field_simp
  ring

private theorem invShift {w : ℂ} (hw : w ≠ 0) : w⁻¹-1 = (1-w)/w := by
  field_simp

theorem primCharts : Spec.chartsIII prim := by
  refine ⟨?_, fun _ w => -8*w/(1-w) - 8*w^2/(1-w)^2, ?_, ?_⟩
  · intro a b ha hb
    unfold prim
    fun_prop (disch := simp [sub_ne_zero.mpr hb])
  · intro a b ha hb
    fun_prop (disch := simp [sub_ne_zero.mpr (Ne.symm hb)])
  · intro a b ha hb h1
    unfold prim
    rw [invShift hb]
    have hn := sub_ne_zero.mpr (Ne.symm h1)
    field_simp

theorem coeffCharts : Spec.chartsIII coeff := by
  refine ⟨?_, fun a w => -4*w/(a*(1-w)^2), ?_, ?_⟩
  · intro a b ha hb
    unfold coeff
    fun_prop (disch := simp [ha, sub_ne_zero.mpr hb])
  · intro a b ha hb
    fun_prop (disch := simp [ha, sub_ne_zero.mpr (Ne.symm hb)])
  · intro a b ha hb h1
    unfold coeff
    rw [invShift hb]
    have hn := sub_ne_zero.mpr (Ne.symm h1)
    field_simp

theorem restCharts : Spec.chartsIII (rest p) := by
  refine ⟨?_, fun a w =>
    -4*((p.α-p.β*w)*(1+w)+a*(p.γ-p.δ*w^2))/(1-w)^2, ?_, ?_⟩
  · intro a b ha hb
    unfold rest
    fun_prop (disch := simp [sub_ne_zero.mpr hb])
  · intro a b ha hb
    fun_prop (disch := simp [sub_ne_zero.mpr (Ne.symm hb)])
  · intro a b ha hb h1
    unfold rest
    rw [invShift hb]
    have hn := sub_ne_zero.mpr (Ne.symm h1)
    field_simp

theorem forcingCharts : Spec.chartsIII (fun a b => rest p a b + coeff a b * prim a b) := by
  obtain ⟨hr, r, hr', er⟩ := restCharts p
  obtain ⟨hl, l, hl', el⟩ := coeffCharts
  obtain ⟨hp, u, hp', ep⟩ := primCharts
  refine ⟨fun a b ha hb => (hr a b ha hb).add ((hl a b ha hb).mul (hp a b ha hb)),
    fun a b => r a b + l a b * u a b,
    fun a b ha hb => (hr' a b ha hb).add ((hl' a b ha hb).mul (hp' a b ha hb)), ?_⟩
  intro a b ha hb h1
  simp only [er a b ha hb h1, el a b ha hb h1, ep a b ha hb h1]

end Third
open Third

theorem energyIII : Spec.energyIII := by
  intro p
  refine ⟨coeff, fun x y => rest p x y + coeff x y * prim x y,
    primCharts, coeffCharts, forcingCharts p, ?_⟩
  intro x y h
  simp [regular, admissibleBase, ordinary, base, equation, exceptional, reference] at h
  have hx : x ≠ 0 := by tauto
  have hy : y ≠ 0 := by tauto
  have h1 : y-1 ≠ 0 := sub_ne_zero.mpr (by tauto)
  refine ⟨cubic x y hy, dfull p x y hx hy h1, lfull x y hx hy h1, ?_⟩
  unfold J
  rw [rfull p x y hx hy h1, lfull x y hx hy h1]
  simp [coeff, prim]

theorem energyIII₀ : Spec.energyIII₀ := by
  intro p
  refine ⟨fun _ _ => 0, fun x y => -4*p.α*y - 4*p.γ*x*y^2, ?_, ?_⟩
  · intro z
    exact ⟨analyticAt_const, analyticAt_const, by fun_prop⟩
  intro x y h
  simp [regular, admissibleBase, ordinary, base, equation, exceptional, reference] at h
  have hx : x ≠ 0 := by tauto
  have hy : y ≠ 0 := by tauto
  refine ⟨cubic x y hy, dzero p x y hx hy, lzero x y hx hy, ?_⟩
  unfold J
  rw [rzero p x y hx hy]
  simp

end JointExpansions.AN14.Painleve.EnergyRow
