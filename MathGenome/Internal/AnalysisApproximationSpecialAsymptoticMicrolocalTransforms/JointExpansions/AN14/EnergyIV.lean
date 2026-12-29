import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyIV
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow

attribute [local fun_prop] analyticAt_fst analyticAt_snd
set_option maxHeartbeats 1200000

private theorem nz {e : EnergyRow} (he : e.equation = .IV) {x y : ℂ}
    (h : e.regular x y) : y ≠ 0 := by
  simpa [ordinary, he, base, exceptional] using h.2.1

private theorem shift {x y : ℂ} (h : IV.regular x y) : y+1 ≠ 0 := by
  exact fun hy => h.2.2 (congrArg some (eq_neg_of_add_eq_zero_left hy))

private theorem cubic {e : EnergyRow} (he : e.equation = .IV)
    (x y : ℂ) (h : e.regular x y) :
    deriv (e.m x) y + 2 * A e.equation x y * e.m x y = 0 := by
  have hy := nz he h
  change deriv (fun t => e.m x t) y + _ = _
  simp only [m, he, A, ((hasDerivAt_const y (1 : ℂ)).fun_div (hasDerivAt_id' y) hy).deriv]
  field_simp
  ring

private theorem cy {e : EnergyRow} (he : e.equation = .IV)
    (p : Parameters) (x y : ℂ) (hy : y ≠ 0) :
    deriv (e.c p x) y + 2 * e.m x y * C e.equation p x y = 0 := by
  have d := hasDerivAt_id' y
  have dc := ((((d.fun_pow 3).neg).fun_sub ((d.fun_pow 2).const_mul (4*x))).fun_sub
    (d.const_mul (4*(x^2-p.α)))).fun_add ((hasDerivAt_const y (2*p.β)).fun_div d hy)
  change deriv (fun t => e.c p x t) y + _ = _
  simp only [c, he, m, C]
  simp only [Pi.neg_apply] at dc
  rw [dc.deriv]
  norm_num
  field_simp
  ring

private theorem cx {e : EnergyRow} (he : e.equation = .IV)
    (p : Parameters) (x y : ℂ) :
    deriv (fun t => e.c p t y) x = -8*x*y-4*y^2 := by
  have d := hasDerivAt_id' x
  have dc := (((hasDerivAt_const x (-(y^3))).fun_sub
    ((d.const_mul 4).mul_const (y^2))).fun_sub
    ((((d.fun_pow 2).sub_const p.α).const_mul 4).mul_const y)).add_const (2*p.β/y)
  simp only [c, he, dc.deriv]
  norm_num
  ring

private theorem reducedD {e : EnergyRow} (he : e.equation = .IV)
    (p : Parameters) (x y : ℂ) (hy : y ≠ 0)
    (hn : deriv (fun t => e.n t y) x = 0) :
    e.D p x y = -(e.L x y * e.n x y) := by
  unfold D
  rw [hn, show B e.equation x y = 0 by rw [he]; rfl, mul_zero, zero_add,
    zero_add, cy he p x y hy, zero_sub]

private theorem fullL (x y : ℂ) (h : IV.regular x y) :
    IV.L x y = -2*(y-1)/(y+1)^2 := by
  have hy := nz rfl h
  have hs := shift h
  have dn := (hasDerivAt_const y (4 : ℂ)).fun_div ((hasDerivAt_id' y).add_const 1) hs
  unfold L
  rw [show deriv (IV.n x) y = _ from dn.deriv]
  simp only [m, equation, deriv_const, B, n, A]
  field_simp
  ring

private theorem infL (x y : ℂ) (h : IVInf.regular x y) :
    IVInf.L x y = -2/y := by
  have hy := nz rfl h
  have dn := (hasDerivAt_const y (4 : ℂ)).fun_div (hasDerivAt_id' y) hy
  unfold L
  rw [show deriv (IVInf.n x) y = _ from dn.deriv]
  simp only [m, equation, deriv_const, B, n, A]
  field_simp
  ring

private theorem zeroL (x y : ℂ) : IV₀.L x y = 0 := by
  unfold L
  rw [show deriv (IV₀.n x) y = 0 from deriv_const y (0 : ℂ)]
  simp [m, equation, B, n]

private theorem atZero : Spec.rowIVResult IV₀ id := by
  refine ⟨cubic rfl, fun p => ⟨fun _ _ => 0, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h
    unfold PrimitiveAt
    rw [reducedD (e := IV₀) rfl p x y (nz rfl h) (deriv_const x (0 : ℂ)), zeroL, zero_mul, neg_zero]
    exact hasDerivAt_const _ _
  · exact ⟨fun _ => 0, fun _ => analyticAt_const, fun _ _ _ => rfl⟩
  · exact ⟨fun _ => 0, fun _ => analyticAt_const, fun x y _ => (zeroL x y).symm⟩
  · refine ⟨fun z => -8*z.1*z.2-4*z.2^2, fun a => by fun_prop, ?_⟩
    intro x y _
    unfold J R
    rw [cx rfl, zeroL]
    simp [n]

private theorem atInfinity : Spec.rowIVResult IVInf (fun y => 1/y) := by
  refine ⟨cubic rfl, fun p => ⟨fun _ y => -8/y, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h
    have hy := nz rfl h
    unfold PrimitiveAt
    rw [reducedD (e := IVInf) rfl p x y hy (deriv_const x (4/y)), infL x y h]
    convert (hasDerivAt_const y (-8 : ℂ)).fun_div (hasDerivAt_id' y) hy using 1
    simp only [n]
    field_simp
    ring
  · refine ⟨fun z => -8*z.2, fun a => by fun_prop, ?_⟩
    intro x y _
    ring
  · refine ⟨fun z => -2*z.2, fun a => by fun_prop, ?_⟩
    intro x y h
    rw [infL x y h]
    ring
  · refine ⟨fun z => (8*p.β+16)*z.2^2, fun a => by fun_prop, ?_⟩
    intro x y h
    have hy := nz rfl h
    unfold J R
    rw [cx rfl, infL x y h]
    simp only [n, c, equation, C, deriv_const]
    field_simp
    ring

private theorem fullR (p : Parameters) (x y : ℂ) (h : IV.regular x y) :
    IV.R p x y = 4*(4*(x^2-p.α)*y+2*p.β+2*x*y*(y-1)-y^2)/(y+1)^2 := by
  have hy := nz rfl h
  have hs := shift h
  unfold R
  rw [cx rfl, fullL x y h]
  simp only [n, c, equation, C]
  field_simp
  ring

private theorem fullRow : Spec.rowIVResult IV (fun y => 1/(y+1)) := by
  refine ⟨cubic rfl, fun p => ⟨fun _ y => -8/(y+1)+8/(y+1)^2, ?_, ?_, ?_, ?_⟩⟩
  · intro x y h
    have hs := shift h
    have d := (hasDerivAt_id' y).add_const 1
    unfold PrimitiveAt
    rw [reducedD (e := IV) rfl p x y (nz rfl h) (deriv_const x (4/(y+1))), fullL x y h]
    convert ((hasDerivAt_const y (-8 : ℂ)).fun_div d hs).fun_add
      ((hasDerivAt_const y (8 : ℂ)).fun_div (d.fun_pow 2) (pow_ne_zero 2 hs)) using 1
    simp only [n]
    norm_num
    field_simp
    ring
  · refine ⟨fun z => -8*z.2+8*z.2^2, fun a => by fun_prop, ?_⟩
    intro x y h
    have hs := shift h
    field_simp
  · refine ⟨fun z => -2*(1-2*z.2)*z.2, fun a => by fun_prop, ?_⟩
    intro x y h
    have hs := shift h
    rw [fullL x y h]
    field_simp
    ring
  · -- In u = 1/(y+1), yu = 1-u and (y-1)u = 1-2u.
    refine ⟨fun z => 4*(4*(z.1^2-p.α)*(1-z.2)*z.2+2*p.β*z.2^2+
      2*z.1*(1-z.2)*(1-2*z.2)-(1-z.2)^2) +
      (-2*(1-2*z.2)*z.2)*(-8*z.2+8*z.2^2), fun a => by fun_prop, ?_⟩
    intro x y h
    have hs := shift h
    unfold J
    rw [fullR p x y h, fullL x y h, deriv_const]
    field_simp
    ring

theorem energyIV : Spec.energyIV := ⟨fullRow, atZero, atInfinity⟩

end JointExpansions.AN14.Painleve.EnergyRow
