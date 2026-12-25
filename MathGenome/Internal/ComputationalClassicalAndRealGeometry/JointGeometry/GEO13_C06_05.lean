import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Comparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_C06_05
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace JointGeometry.GEO13

open Set Filter FirstOrder
open Specs.JointGeometry.GEO13_C06_05
open Specs.JointGeometry.GEO13_Comparison (ComparisonHypotheses)

universe u v w

theorem closed_bounded_lower_comparison : lowerComparisonStatement.{u,v,w} := by
  intro F _ _ _ _ E ho m A f g h
  obtain ⟨b, hb, a, hd, _, hp, hineq⟩ := definable_lower_comparison E ho h
  exact ⟨b, hb, a, hd, fun r hr => (hp r hr).1, hineq⟩

theorem closed_bounded_power_comparison : powerComparisonStatement.{u,v,w} :=
  definable_power_comparison

open private D dCongr dPull dAnd dLe dScalarSection
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Definability
open private dExistsScalar dOr dRingEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Choice
open private dCoordinateEq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Projections

attribute [local instance] realIsRealClosed

private theorem definableUnitInterval (E : Expansion.{0,v,w} ℝ) :
    Definable E coordinateUnitInterval :=
  dAnd (dScalarSection (dLe (.inr 0 : Fin 1 ⊕ Fin 1) (.inl 0)) 0)
    (dScalarSection (dLe (.inl 0 : Fin 1 ⊕ Fin 1) (.inr 0)) 1)

private theorem definableScalarRestriction {E : Expansion.{0,v,w} ℝ}
    {f : coordinateUnitInterval → ℝ} {R : ℝ → ℝ → Prop}
    (hR : D E (fun z : Fin 2 → ℝ => R (z 0) (z 1)))
    (hgraph : ∀ (x : coordinateUnitInterval) (y : ℝ), f x = y ↔ R (x.val 0) y) :
    DefinableMap E (fun x : coordinateUnitInterval => fun _ : Fin 1 => f x) := by
  let coords : Fin 2 → Fin 1 ⊕ Fin 1 := ![.inl 0, .inr 0]
  apply dCongr (dAnd (dPull (definableUnitInterval E) Sum.inl) (dPull hR coords))
  intro z
  change (∃ x : coordinateUnitInterval, z ∘ Sum.inl = x.val ∧
    z ∘ Sum.inr = fun _ => f x) ↔
      (z ∘ Sum.inl) ∈ coordinateUnitInterval ∧ R (z (.inl 0)) (z (.inr 0))
  constructor
  · rintro ⟨x, hx, hy⟩
    refine ⟨hx ▸ x.property, ?_⟩
    rw [show z (.inl 0) = x.val 0 from congrFun hx 0]
    exact (hgraph x _).mp (congrFun hy 0).symm
  · rintro ⟨hx, hy⟩
    refine ⟨⟨z ∘ Sum.inl, hx⟩, rfl, funext fun i => ?_⟩
    rw [Fin.eq_zero i]
    exact ((hgraph ⟨_, hx⟩ _).mpr hy).symm

set_option linter.style.haveILetI false in
private theorem definableFlatExponential {E : Expansion.{0,v,w} ℝ}
    (hexp : Definable E {z : Fin 2 → ℝ | Real.exp (z 0) = z 1}) :
    DefinableMap E (fun x : coordinateUnitInterval => fun _ : Fin 1 => flatExponential x) := by
  letI := Ring.compatibleRingOfRing ℝ
  have hzero (j : Fin 2) : D E (fun z => z j = 0) :=
    dScalarSection (dCoordinateEq (.inl j : Fin 2 ⊕ Fin 1) (.inr 0)) 0
  have hmul : D E (fun z : Fin 2 ⊕ Fin 1 → ℝ => z (.inl 0) * z (.inr 0) = -1) := by
    let t : Language.ring.Term (Fin 2 ⊕ Fin 1) :=
      Language.Term.var (.inl 0) * Language.Term.var (.inr 0)
    exact dRingEq (E := E) t (-1)
  let coords : Fin 2 → Fin 2 ⊕ Fin 1 := ![.inr 0, .inl 1]
  have hbranch : D E (fun z : Fin 2 → ℝ =>
      ∃ s : ℝ, z 0 * s = -1 ∧ Real.exp s = z 1) :=
    dExistsScalar (P := fun z s => z 0 * s = -1 ∧ Real.exp s = z 1)
      (dAnd hmul (dPull hexp coords))
  apply definableScalarRestriction
    (R := fun t y => (t = 0 ∧ y = 0) ∨ ∃ s : ℝ, t * s = -1 ∧ Real.exp s = y)
    (dOr (dAnd (hzero 0) (hzero 1)) hbranch)
  intro x y
  change (if x.val 0 = 0 then 0 else Real.exp (-1 / x.val 0)) = y ↔
    (x.val 0 = 0 ∧ y = 0) ∨ (∃ s : ℝ, x.val 0 * s = -1 ∧ Real.exp s = y)
  by_cases hx : x.val 0 = 0
  · simp [hx, eq_comm]
  · simp only [hx, ite_false, false_and, false_or]
    constructor
    · intro h
      refine ⟨-1 / x.val 0, ?_, h⟩
      rw [mul_comm, div_mul_cancel₀ _ hx]
    · rintro ⟨s, hs, he⟩
      have hquot : -1 / x.val 0 = s := (div_eq_iff hx).mpr (by simpa [mul_comm] using hs.symm)
      simpa only [hquot] using he

private theorem flatExponential_eq_glue (x : coordinateUnitInterval) :
    flatExponential x = expNegInvGlue (x.val 0) := by
  by_cases hx : x.val 0 = 0
  · simp [flatExponential, hx]
  · have hpos := lt_of_le_of_ne x.property.1 (Ne.symm hx)
    simp [flatExponential, expNegInvGlue, hx, hpos.not_ge, div_eq_mul_inv]

private theorem exponential_violates_power (N : ℕ) (C : ℝ) :
    ∃ x : coordinateUnitInterval, C * |flatExponential x| < |intervalCoordinate x| ^ N := by
  obtain ⟨s, hs, hC⟩ := ((eventually_gt_atTop (1 : ℝ)).and
    ((Real.tendsto_exp_div_pow_atTop N).eventually_gt_atTop C)).exists
  have hspos : 0 < s := zero_lt_one.trans hs
  have htpos : 0 < s⁻¹ := inv_pos.mpr hspos
  let x : coordinateUnitInterval :=
    ⟨fun _ => s⁻¹, htpos.le, inv_le_one_of_one_le₀ hs.le⟩
  refine ⟨x, ?_⟩
  have hf : flatExponential x = (Real.exp s)⁻¹ := by
    rw [flatExponential_eq_glue]
    change expNegInvGlue s⁻¹ = _
    simp [expNegInvGlue, htpos.not_ge, Real.exp_neg]
  rw [hf, abs_of_pos (inv_pos.mpr (Real.exp_pos s))]
  change C * (Real.exp s)⁻¹ < |s⁻¹| ^ N
  rw [abs_of_pos htpos, inv_pow, ← div_eq_mul_inv, ← one_div (s ^ N)]
  have hpow : 0 < s ^ N := pow_pos hspos _
  have hlt : C * s ^ N < Real.exp s := (lt_div_iff₀ hpow).mp hC
  exact (div_lt_div_iff₀ (Real.exp_pos s) hpow).mpr (by simpa using hlt)

theorem exponential_comparison_counterexample : exponentialCounterexampleStatement.{v,w} := by
  intro E _ hexp
  refine ⟨?_, exponential_violates_power⟩
  have htop : (inferInstance : TopologicalSpace ℝ) = Preorder.topology ℝ :=
    OrderTopology.topology_eq_generate_intervals
  have hclosed : IsClosed coordinateUnitInterval :=
    isClosed_Icc.preimage (continuous_apply 0)
  have hg : Continuous intervalCoordinate :=
    (continuous_apply 0).comp continuous_subtype_val
  have hf : Continuous flatExponential := by
    rw [show flatExponential = expNegInvGlue ∘ intervalCoordinate from
      funext flatExponential_eq_glue]
    exact (expNegInvGlue.contDiff (n := 0)).continuous.comp hg
  unfold ComparisonHypotheses
  rw [← htop]
  refine ⟨definableUnitInterval E, hclosed, ⟨fun _ => 0, le_rfl, zero_le_one⟩,
    ⟨1, ?_⟩, definableFlatExponential hexp,
    definableScalarRestriction (dCoordinateEq 0 1) (fun _ _ => Iff.rfl), hf, hg, ?_⟩
  · intro x hx i
    rw [Fin.eq_zero i, abs_of_nonneg hx.1]
    exact hx.2
  · intro x hx
    rw [flatExponential_eq_glue, expNegInvGlue.zero_iff_nonpos] at hx
    exact le_antisymm hx x.property.1

end JointGeometry.GEO13
