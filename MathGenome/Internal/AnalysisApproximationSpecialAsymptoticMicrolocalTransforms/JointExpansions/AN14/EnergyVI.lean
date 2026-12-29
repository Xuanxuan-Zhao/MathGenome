import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.EnergyVI
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section
namespace JointExpansions.AN14.Painleve.EnergyRow
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
variable (k : ℂ) (p : Parameters) (x y : ℂ)

private lemma cubic (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) :
    deriv (VI₀.m x) y + 2 * A .VI x y * VI₀.m x y = 0 := by
  have hdy := ((hasDerivAt_const y (x ^ 2 * (x - 1) ^ 2 : ℂ)).div ((((hasDerivAt_const y (2 : ℂ)).mul
      (hasDerivAt_id' y)).mul ((hasDerivAt_id' y).sub (hasDerivAt_const y (1 : ℂ)))).mul ((hasDerivAt_id'
      y).sub (hasDerivAt_const y (x : ℂ)))) (by simp [*])).deriv
  simp only [m, equation, A]
  change deriv (fun y => x^2*(x-1)^2/(2*y*(y-1)*(y-x))) y + _ = 0
  erw [hdy]
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

-- In the full row all extended coefficients are polynomial in t = 1/(y-k).
private def lFull (k x t : ℂ) := ((x-k)*(1+k*t)*(1+(k-1)*t)-k*(k-1)*t*(1+(k-x)*t))/(x*(x-1))

private lemma evalLFull (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) (hk : y-k ≠ 0) :
    (VI k).L x y = lFull k x (1/(y-k)) := by
  have hdx := ((((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ))).pow
      2)).div ((hasDerivAt_const x (2 * y * (y - 1) : ℂ)).mul ((hasDerivAt_const x (y : ℂ)).sub
      (hasDerivAt_id' x))) (by simp [*])).deriv
  have hdy := ((hasDerivAt_const y (-(x * (x - 1) * (x - k)) : ℂ)).div (((hasDerivAt_id' y).sub
      (hasDerivAt_const y (k : ℂ))).mul ((hasDerivAt_id' y).sub (hasDerivAt_const y (x : ℂ)))) (by simp
      [*])).deriv
  simp only [L, m, n, equation, A, B, lFull]
  erw [hdx, hdy]
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private def fFull (k x t : ℂ) := -((1 - 2 * k) * x + k ^ 2) * t + k * (x - k) * (k - 1) * t ^ 2
private def pxFull (k t : ℂ) := -(1-2*k)*t+k*(k-1)*t^2

private lemma primitiveFull (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) (hk : y-k ≠
      0) :
    (VI k).PrimitiveAt p (fun x y => fFull k x (1/(y-k))) x y := by
  have hdx := ((((hasDerivAt_id' x).mul ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ)))).mul
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (k : ℂ)))).neg.div ((hasDerivAt_const x (y - k : ℂ)).mul
      ((hasDerivAt_const x (y : ℂ)).sub (hasDerivAt_id' x))) (by simp [*])).deriv
  have hdy := (((((hasDerivAt_const y (-p.α : ℂ)).mul (hasDerivAt_id' y)).add ((hasDerivAt_const y (p.β * x :
      ℂ)).div (hasDerivAt_id' y) (by simp [*]))).add ((hasDerivAt_const y (p.γ * (x - 1) : ℂ)).div
      ((hasDerivAt_id' y).sub (hasDerivAt_const y (1 : ℂ))) (by simp [*]))).add ((hasDerivAt_const y (p.δ * x
      * (x - 1) : ℂ)).div ((hasDerivAt_id' y).sub (hasDerivAt_const y (x : ℂ))) (by simp [*]))).deriv
  have hp := (((hasDerivAt_const y (-((1 - 2 * k) * x + k ^ 2) : ℂ)).mul ((hasDerivAt_const y (1 : ℂ)).div
      ((hasDerivAt_id' y).sub (hasDerivAt_const y (k : ℂ))) (by simp [*]))).add ((hasDerivAt_const y (k * (x -
      k) * (k - 1) : ℂ)).mul (((hasDerivAt_const y (1 : ℂ)).div ((hasDerivAt_id' y).sub (hasDerivAt_const y (k
      : ℂ))) (by simp [*])).pow 2)))
  unfold PrimitiveAt D
  rw [evalLFull k x y hx hw hy hu hv hk]
  simp only [n, c, m, B, C, equation, lFull]
  change HasDerivAt _ (_ + deriv (fun y => -p.α * y + p.β * x / y + p.γ * (x - 1) / (y - 1) + p.δ * x * (x -
      1) / (y - x)) y + _ - _) y
  erw [hdx, hdy]
  convert hp using 1 <;> try rfl
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private lemma partialFull (hk : y-k ≠ 0) :
    deriv (fun x => fFull k x (1/(y-k))) x = pxFull k (1/(y-k)) := by
  have hdx := (((((hasDerivAt_const x (1 - 2 * k : ℂ)).mul (hasDerivAt_id' x)).add (hasDerivAt_const x (k ^ 2
      : ℂ))).neg.mul (hasDerivAt_const x (1 / (y - k) : ℂ))).add ((((hasDerivAt_const x (k : ℂ)).mul
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (k : ℂ)))).mul (hasDerivAt_const x (k - 1 : ℂ))).mul
      (hasDerivAt_const x ((1 / (y - k)) ^ 2 : ℂ)))).deriv
  unfold fFull pxFull
  erw [hdx]

  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private def rFull (k x t : ℂ) :=
    p.α*k*(k*t+1)*(-2*k^2*t+2*k*t*x+2*k*t-2*k-2*t*x+x+1)/(x*(x-1))
    - p.β*t*(-2*k^2*t+2*k*t*x+2*k*t-2*k-2*t*x+x+1)/(x-1)
    - p.γ*t*(-2*k^2*t+2*k*t*x-2*k+x)/x
    + p.δ*t*(2*k^2*t-2*k*t+2*k-1)

private lemma evalRFull (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) (hk : y-k ≠ 0) :
    (VI k).R p x y = rFull p k x (1/(y-k)) := by
  have hdx := ((((hasDerivAt_const x (-p.α * y : ℂ)).add (((hasDerivAt_const x (p.β : ℂ)).mul (hasDerivAt_id'
      x)).div (hasDerivAt_const x (y : ℂ)) (by simp [*]))).add (((hasDerivAt_const x (p.γ : ℂ)).mul
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ)))).div (hasDerivAt_const x (y - 1 : ℂ)) (by simp
      [*]))).add ((((hasDerivAt_const x (p.δ : ℂ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).sub
      (hasDerivAt_const x (1 : ℂ)))).div ((hasDerivAt_const x (y : ℂ)).sub (hasDerivAt_id' x)) (by simp
      [*]))).deriv
  unfold R
  rw [evalLFull k x y hx hw hy hu hv hk]
  simp only [n, c, C, equation, lFull, rFull]
  erw [hdx]
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private def lZero (x y : ℂ) := -(1/(y-1)+(y+x-1)/(y-x))/(x-1)

private lemma evalLZero (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) :
    VI₀.L x y = lZero x y := by
  have hdx := ((((hasDerivAt_id' x).pow 2).mul (((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ))).pow
      2)).div ((hasDerivAt_const x (2 * y * (y - 1) : ℂ)).mul ((hasDerivAt_const x (y : ℂ)).sub
      (hasDerivAt_id' x))) (by simp [*])).deriv
  have hdy := ((hasDerivAt_const y (x ^ 2 * (x - 1) : ℂ)).div (((hasDerivAt_id' y).sub (hasDerivAt_const y (1
      : ℂ))).mul ((hasDerivAt_id' y).sub (hasDerivAt_const y (x : ℂ)))) (by simp [*])).deriv
  simp only [L, m, n, equation, A, B, lZero]
  erw [hdx, hdy]
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

-- Integrate the partial fractions of D using two logarithms based at 1.
-- Subtracting x normalizes the rational part at y = 0.
private def fZero (x y : ℂ) := x / (x - 1) * (Complex.log (1 - y) - Complex.log (1 - y / x)) + x ^ 2 / (x - 1)
      * (1 / (y - 1) - (2 * x - 1) / (y - x)) - x
private def pxZero (x y : ℂ) := -(Complex.log (1-y)-Complex.log (1-y/x))/(x-1)^2 - x/(x-1)*(y/x^2/(1-y/x)) +
      x*(x-2)/(x-1)^2*(1/(y-1)-(2*x-1)/(y-x)) + x^2/(x-1)*(-2/(y-x)-(2*x-1)/(y-x)^2)-1

private lemma primitiveZero (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) (hr : 1-y ∈
      Complex.slitPlane) (hs : 1-y/x ∈ Complex.slitPlane) :
    VI₀.PrimitiveAt p (fun x y => fZero x y) x y := by
  have hdx := ((((hasDerivAt_id' x).pow 2).mul ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ)))).div
      ((hasDerivAt_const x (y - 1 : ℂ)).mul ((hasDerivAt_const x (y : ℂ)).sub (hasDerivAt_id' x))) (by simp
      [*])).deriv
  have hdy := (((((hasDerivAt_const y (-p.α : ℂ)).mul (hasDerivAt_id' y)).add ((hasDerivAt_const y (p.β * x :
      ℂ)).div (hasDerivAt_id' y) (by simp [*]))).add ((hasDerivAt_const y (p.γ * (x - 1) : ℂ)).div
      ((hasDerivAt_id' y).sub (hasDerivAt_const y (1 : ℂ))) (by simp [*]))).add ((hasDerivAt_const y (p.δ * x
      * (x - 1) : ℂ)).div ((hasDerivAt_id' y).sub (hasDerivAt_const y (x : ℂ))) (by simp [*]))).deriv
  have hp := ((((hasDerivAt_const y (x / (x - 1) : ℂ)).mul ((((hasDerivAt_const y (1 : ℂ)).sub (hasDerivAt_id'
      y)).clog hr).sub (((hasDerivAt_const y (1 : ℂ)).sub ((hasDerivAt_id' y).div (hasDerivAt_const y (x : ℂ))
      (by simp [*]))).clog hs))).add ((hasDerivAt_const y (x ^ 2 / (x - 1) : ℂ)).mul (((hasDerivAt_const y (1
      : ℂ)).div ((hasDerivAt_id' y).sub (hasDerivAt_const y (1 : ℂ))) (by simp [*])).sub ((hasDerivAt_const y
      (2 * x - 1 : ℂ)).div ((hasDerivAt_id' y).sub (hasDerivAt_const y (x : ℂ))) (by simp [*]))))).sub
      (hasDerivAt_const y (x : ℂ)))
  unfold PrimitiveAt D
  rw [evalLZero x y hx hw hy hu hv]
  simp only [n, c, m, B, C, equation, lZero]
  change HasDerivAt _ (_ + deriv (fun y => -p.α * y + p.β * x / y + p.γ * (x - 1) / (y - 1) + p.δ * x * (x -
      1) / (y - x)) y + _ - _) y
  erw [hdx, hdy]
  have hn : 1-y/x ≠ 0 := Complex.slitPlane_ne_zero hs
  have hm : 1-y ≠ 0 := Complex.slitPlane_ne_zero hr
  have hxy : x-y ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.mpr hv
  convert hp using 1 <;> try rfl
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private lemma partialZero (hx : x ≠ 0) (hw : x-1 ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) (hr : 1-y ∈
      Complex.slitPlane) (hs : 1-y/x ∈ Complex.slitPlane) :
    deriv (fun x => fZero x y) x = pxZero x y := by
  have hdx := (((((hasDerivAt_id' x).div ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ))) (by simp
      [*])).mul (((hasDerivAt_const x (1 - y : ℂ)).clog hr).sub (((hasDerivAt_const x (1 : ℂ)).sub
      ((hasDerivAt_const x (y : ℂ)).div (hasDerivAt_id' x) (by simp [*]))).clog hs))).add ((((hasDerivAt_id'
      x).pow 2).div ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ))) (by simp [*])).mul
      ((hasDerivAt_const x (1 / (y - 1) : ℂ)).sub ((((hasDerivAt_const x (2 : ℂ)).mul (hasDerivAt_id' x)).sub
      (hasDerivAt_const x (1 : ℂ))).div ((hasDerivAt_const x (y : ℂ)).sub (hasDerivAt_id' x)) (by simp
      [*]))))).sub (hasDerivAt_id' x)).deriv
  unfold fZero pxZero
  erw [hdx]
  have hn : 1-y/x ≠ 0 := Complex.slitPlane_ne_zero hs
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring

private def rZero (x y : ℂ) :=
    -p.α*y*(2*x*y-3*x+1)/((x-1)*(y-x)*(y-1))
    - p.β*(x^2-3*x*y+2*x+y-1)/((x-1)*(y-x)*(y-1))
    - p.γ*(x*y+x-3*y^2+2*y-1)/((y-x)*(y-1)^2)
    - p.δ*(x^2-4*x*y^2+4*x*y-x+y^2-y)/((y-x)^2*(y-1))

private lemma evalRZero (hx : x ≠ 0) (hw : x-1 ≠ 0) (hy : y ≠ 0) (hu : y-1 ≠ 0) (hv : y-x ≠ 0) :
    VI₀.R p x y = rZero p x y := by
  have hdx := ((((hasDerivAt_const x (-p.α * y : ℂ)).add (((hasDerivAt_const x (p.β : ℂ)).mul (hasDerivAt_id'
      x)).div (hasDerivAt_const x (y : ℂ)) (by simp [*]))).add (((hasDerivAt_const x (p.γ : ℂ)).mul
      ((hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℂ)))).div (hasDerivAt_const x (y - 1 : ℂ)) (by simp
      [*]))).add ((((hasDerivAt_const x (p.δ : ℂ)).mul (hasDerivAt_id' x)).mul ((hasDerivAt_id' x).sub
      (hasDerivAt_const x (1 : ℂ)))).div ((hasDerivAt_const x (y : ℂ)).sub (hasDerivAt_id' x)) (by simp
      [*]))).deriv
  unfold R
  rw [evalLZero x y hx hw hy hu hv]
  simp only [n, c, C, equation, lZero, rZero]
  erw [hdx]
  simp only [show (2:ℕ)-1 = 1 from rfl, pow_one, Pi.mul_apply, Pi.div_apply, Pi.pow_apply, Pi.sub_apply,
      Pi.neg_apply, Pi.add_apply]
  field_simp
  ring


private lemma ordinaryVI (h : ordinary .VI x y) :
    x ≠ 0 ∧ x-1 ≠ 0 ∧ y ≠ 0 ∧ y-1 ≠ 0 ∧ y-x ≠ 0 := by
  simp [ordinary, base, exceptional] at h
  simp [sub_ne_zero, h]

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem energyVI : Spec.energyVI := by
  intro k p
  constructor
  · intro x y h
    obtain ⟨hx, hw, hy, hu, hv⟩ := ordinaryVI x y h.2.1
    exact cubic x y hy hu hv
  refine ⟨fun x y => fFull k x (1/(y-k)), fun z => fFull k z.1 z.2,
    fun z => lFull k z.1 z.2,
    fun z => rFull p k z.1 z.2 + lFull k z.1 z.2 * fFull k z.1 z.2 - pxFull k z.2,
    ?_, fun _ _ _ _ => rfl, ?_⟩
  · intro x t h
    have hx : x ≠ 0 := h.1.1
    have hw : x-1 ≠ 0 := sub_ne_zero.mpr h.1.2
    unfold fFull lFull rFull pxFull
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := simp [*])
  · intro x y h
    obtain ⟨hx, hw, hy, hu, hv⟩ := ordinaryVI x y h.2.1
    have hk := sub_ne_zero.mpr (show y ≠ k from fun e => h.2.2 (congrArg some e))
    have hl := evalLFull k x y hx hw hy hu hv hk
    refine ⟨primitiveFull k p x y hx hw hy hu hv hk, hl, ?_⟩
    unfold J
    rw [hl, evalRFull k p x y hx hw hy hu hv hk, partialFull k x y hk]

open Filter Topology

private def region : Set (ℂ × ℂ) :=
  {z | z.1 ≠ 0 ∧ z.1-1 ≠ 0 ∧ z.2-1 ≠ 0 ∧ z.2-z.1 ≠ 0 ∧
    1-z.2 ∈ Complex.slitPlane ∧ 1-z.2/z.1 ∈ Complex.slitPlane}

private lemma nearZero (hx : x ≠ 0) (hw : x-1 ≠ 0) : (x, (0:ℂ)) ∈ interior region := by
  rw [mem_interior_iff_mem_nhds]
  have h₁ : ContinuousAt (fun z : ℂ × ℂ => 1-z.2) (x,0) := by fun_prop
  have h₂ : ContinuousAt (fun z : ℂ × ℂ => 1-z.2/z.1) (x,0) := by fun_prop (disch := exact hx)
  have h₃ : ContinuousAt (fun z : ℂ × ℂ => z.2-z.1) (x,0) := by fun_prop
  have h₄ : ContinuousAt (fun z : ℂ × ℂ => z.1-1) (x,0) := by fun_prop
  have h₅ : ContinuousAt (fun z : ℂ × ℂ => z.2-1) (x,0) := by fun_prop
  filter_upwards [continuousAt_fst.eventually_ne hx, h₄.eventually_ne hw,
    h₅.eventually_ne (show (0:ℂ)-1 ≠ 0 by simp), h₃.eventually_ne (show (0:ℂ)-x ≠ 0 by simp [hx]),
    h₁.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp)),
    h₂.eventually (Complex.isOpen_slitPlane.eventually_mem (by simp))]
    with z a b c d e f using ⟨a,b,c,d,e,f⟩

theorem energyVIZero : Spec.energyVIZero := by
  intro p
  constructor
  · intro x y h
    obtain ⟨hx, hw, hy, hu, hv⟩ := ordinaryVI x y h.2.1
    exact cubic x y hy hu hv
  refine ⟨interior region, fZero, fun z => lZero z.1 z.2,
    fun z => rZero p z.1 z.2 + lZero z.1 z.2 * fZero z.1 z.2 - pxZero z.1 z.2,
    isOpen_interior, ?_, ?_, ?_⟩
  · intro x h
    have hx : x ≠ 0 := h.1.1
    have hw : x-1 ≠ 0 := sub_ne_zero.mpr h.1.2
    refine ⟨nearZero x hx hw, ?_⟩
    simp [fZero]
    field_simp
    ring
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hw,hu,hv,hr,hs⟩ := show (x,y) ∈ region from interior_subset hz
    have hn := Complex.slitPlane_ne_zero hs
    unfold fZero lZero rZero pxZero
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop (disch := first | assumption | simp [*])
  · intro x y hz h
    obtain ⟨hx,hw,hu,hv,hr,hs⟩ := show (x,y) ∈ region from interior_subset hz
    have hy := (ordinaryVI x y h.2.1).2.2.1
    have hl := evalLZero x y hx hw hy hu hv
    refine ⟨primitiveZero p x y hx hw hy hu hv hr hs, hl, ?_⟩
    unfold J
    rw [hl, evalRZero p x y hx hw hy hu hv, partialZero x y hx hw hu hv hr hs]

end JointExpansions.AN14.Painleve.EnergyRow
