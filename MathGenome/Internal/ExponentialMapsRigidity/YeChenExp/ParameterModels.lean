import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.ExpLaws
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.ParameterModels
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Algebra.GroupWithZero.Units.Equiv

noncomputable section

open Function Set

namespace YeChenExp

/-- The additive-parameter exponential family. -/
def additiveExp (c z : ℂ) : ℂ := Complex.exp z + c

/-- The exponential family with the parameter in the argument. -/
def scaledExp (param z : ℂ) : ℂ := Complex.exp (param * z)

/-- The exponential map from additive parameters to nonzero multiplicative parameters. -/
def expParameter (c : ℂ) : Parameter := ⟨Complex.exp c, Complex.exp_ne_zero c⟩

/-- Additive parameters for which the dynamical map has an attracting cycle. -/
def additiveHyperbolic (c : ℂ) : Prop :=
  ∃ (p : ℕ) (z : ℂ), (0 < p ∧ (additiveExp c)^[p] z = z) ∧
    ‖deriv ((additiveExp c)^[p]) z‖ < 1

theorem additiveExp_conjugacy (param : Parameter) (c : ℂ) (hc : Complex.exp c = (param : ℂ)) :
    Bijective (fun z => z + c) ∧ Semiconj (fun z => z + c) (f param) (additiveExp c) := by
  refine ⟨(Equiv.addRight c).bijective, fun z => ?_⟩
  change f param z + c = Complex.exp (z + c) + c
  rw [Complex.exp_add, hc, f, mul_comm]

theorem scaledExp_conjugacy (param : Parameter) :
    Bijective (fun z : ℂ => z / (param : ℂ)) ∧
      Semiconj (fun z : ℂ => z / (param : ℂ)) (f param) (scaledExp param) := by
  refine ⟨(Equiv.divRight₀ (param : ℂ) param.property).bijective, fun z => ?_⟩
  change ((param : ℂ) * Complex.exp z) / (param : ℂ) =
    Complex.exp ((param : ℂ) * (z / (param : ℂ)))
  rw [mul_div_cancel_left₀ _ param.property, ← mul_div_assoc,
    mul_div_cancel_left₀ _ param.property]

private theorem cycles_of_affine_conjugacy {param k : ℂ} {H g : ℂ → ℂ}
    (hH : Injective H) (hk : k ≠ 0) (hH' : ∀ z, HasDerivAt H k z)
    (hg : Differentiable ℂ g) (h : Semiconj H (f param) g) (p : ℕ) (z : ℂ) :
    (PeriodicPoint param p z ↔ 0 < p ∧ g^[p] (H z) = H z) ∧
    deriv (g^[p]) (H z) = multiplier param p z ∧
    (Attracting param p z ↔ (0 < p ∧ g^[p] (H z) = H z) ∧
      ‖deriv (g^[p]) (H z)‖ < 1) := by
  have hi := h.iterate_right p
  have hperiod : PeriodicPoint param p z ↔ 0 < p ∧ g^[p] (H z) = H z := by
    change (0 < p ∧ (f param)^[p] z = z) ↔ _
    rw [← hi z, hH.eq_iff]
  have hf' : HasDerivAt ((f param)^[p]) (multiplier param p z) z :=
    (hasDerivAt_iterate param p z).differentiableAt.hasDerivAt
  have hg' := ((hg.iterate p) (H z)).hasDerivAt
  have hmul : k * multiplier param p z = deriv (g^[p]) (H z) * k :=
    ((hH' _).comp z hf').unique (hi.comp_eq ▸ hg'.comp z (hH' z))
  have hderiv : deriv (g^[p]) (H z) = multiplier param p z := by
    rw [mul_comm k] at hmul
    exact mul_right_cancel₀ hk hmul.symm
  exact ⟨hperiod, hderiv, by rw [hderiv, ← hperiod]; rfl⟩

theorem additiveExp_cycles (param : Parameter) (c : ℂ) (hc : Complex.exp c = (param : ℂ))
    (p : ℕ) (z : ℂ) :
    (PeriodicPoint param p z ↔ 0 < p ∧ (additiveExp c)^[p] (z + c) = z + c) ∧
    deriv ((additiveExp c)^[p]) (z + c) = multiplier param p z ∧
    (Attracting param p z ↔
      (0 < p ∧ (additiveExp c)^[p] (z + c) = z + c) ∧
        ‖deriv ((additiveExp c)^[p]) (z + c)‖ < 1) := by
  obtain ⟨hbij, h⟩ := additiveExp_conjugacy param c hc
  exact cycles_of_affine_conjugacy hbij.injective one_ne_zero
    (fun w => (hasDerivAt_id w).add_const c)
    (fun w => ((Complex.hasDerivAt_exp w).add_const c).differentiableAt) h p z

theorem scaledExp_cycles (param : Parameter) (p : ℕ) (z : ℂ) :
    (PeriodicPoint param p z ↔ 0 < p ∧ (scaledExp param)^[p] (z / (param : ℂ)) = z / (param : ℂ)) ∧
    deriv ((scaledExp param)^[p]) (z / (param : ℂ)) = multiplier param p z ∧
    (Attracting param p z ↔
      (0 < p ∧ (scaledExp param)^[p] (z / (param : ℂ)) = z / (param : ℂ)) ∧
        ‖deriv ((scaledExp param)^[p]) (z / (param : ℂ))‖ < 1) := by
  obtain ⟨hbij, h⟩ := scaledExp_conjugacy param
  exact cycles_of_affine_conjugacy hbij.injective (inv_ne_zero param.property)
    (fun w => by
      rw [← one_div]
      exact (hasDerivAt_id w).div_const (param : ℂ))
    (fun w => ((Complex.hasDerivAt_exp _).comp w
      (hasDerivAt_const_mul (param : ℂ) (x := w))).differentiableAt) h p z

theorem expParameter_open_surjective : IsOpenMap expParameter ∧ Surjective expParameter := by
  refine ⟨Complex.isCoveringMap_exp.isOpenMap, fun param => ?_⟩
  exact ⟨Complex.log param, Subtype.ext (Complex.exp_log param.property)⟩

theorem additiveHyperbolic_iff (c : ℂ) :
    additiveHyperbolic c ↔ Hyperbolic (expParameter c) := by
  constructor
  · rintro ⟨p, w, hw⟩
    obtain ⟨z, rfl⟩ := (additiveExp_conjugacy (expParameter c) c rfl).1.surjective w
    exact ⟨p, z, (additiveExp_cycles (expParameter c) c rfl p z).2.2.mpr hw⟩
  · rintro ⟨p, z, hz⟩
    exact ⟨p, z + c, (additiveExp_cycles (expParameter c) c rfl p z).2.2.mp hz⟩

theorem dense_additiveHyperbolic_iff :
    Dense {c : ℂ | additiveHyperbolic c} ↔ Dense {param : Parameter | Hyperbolic param} := by
  have hopen : IsOpenQuotientMap expParameter :=
    ⟨expParameter_open_surjective.2, Complex.isCoveringMap_exp.continuous,
      expParameter_open_surjective.1⟩
  have hset : {c : ℂ | additiveHyperbolic c} =
      expParameter ⁻¹' {param : Parameter | Hyperbolic param} := Set.ext additiveHyperbolic_iff
  rw [hset, hopen.dense_preimage_iff]

end YeChenExp
