import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D03.U370.Main
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch19.Representation
import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch19.Uniqueness

/-! All declarations and helpers below belong to R057-D03-370. -/
noncomputable section
namespace NotesR057.D03.U370
open Specs.NotesR057.D03.U370
open Specs.SingleVariableAnalysis.Ch19.PeriodicSetup
open Specs.SingleVariableAnalysis.Ch19.Representation
open SingleVariableAnalysis SingleVariableAnalysis.Riemann
open scoped Real Classical

theorem integrabilityChanges : integrabilityChangePrinciple := fourier_finite_changes_integrable
theorem complexChanges : complexChangePrinciple := fourierCoeff_finite_changes
theorem realChanges : realChangePrinciple := fourierRealCoefficients_finite_changes

def spike : realType := spikeValue
def complexSpike : complexType := complexSpikeValue

theorem spike_periodic (c : ℝ) : Function.Periodic (spike c) (2 * π) := by
  intro x
  have e : (∃ k : ℤ, x + 2 * π = c + (k : ℝ) * (2 * π)) ↔
      ∃ k : ℤ, x = c + (k : ℝ) * (2 * π) := by
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k - 1, ?_⟩
      push_cast
      linarith
    · rintro ⟨k, rfl⟩
      refine ⟨k + 1, ?_⟩
      push_cast
      ring
  simp only [spike, spikeValue, e]

theorem spike_finite (c a b : ℝ) :
    {x | x ∈ Set.Icc a b ∧ spike c x ≠ 0}.Finite := by
  have hp : 0 < 2 * π := by positivity
  apply ((Set.finite_Icc ⌈(a-c)/(2*π)⌉ ⌊(b-c)/(2*π)⌋).image
    (fun k : ℤ => c + (k : ℝ) * (2 * π))).subset
  rintro x ⟨⟨ha, hb⟩, hx⟩
  have hex : ∃ k : ℤ, x = c + (k : ℝ) * (2 * π) := by
    by_contra hn
    exact hx (ite_eq_right hn)
  obtain ⟨k, rfl⟩ := hex
  exact ⟨k, ⟨Int.ceil_le.mpr ((div_le_iff₀ hp).mpr (by linarith)),
    Int.le_floor.mpr ((le_div_iff₀ hp).mpr (by linarith))⟩, rfl⟩

theorem complexSpike_finite (c a b : ℝ) :
    {x | x ∈ Set.Icc a b ∧ complexSpike c x ≠ 0}.Finite := by
  simpa only [complexSpike, complexSpikeValue, Complex.ofReal_eq_zero, spike, ne_eq]
    using spike_finite c a b

theorem complexSpike_integrable (c a b : ℝ) (hab : a ≤ b) :
    ComplexIntegrable (complexSpike c) a b := by
  have hs : {x | x ∈ Set.Icc a b ∧ (0 : ℂ) ≠ complexSpike c x}.Finite :=
    (complexSpike_finite c a b).subset fun _ h => ⟨h.1, Ne.symm h.2⟩
  have hz := (complex_zero_value hab).choose
  have hbound := ComplexIntegrable.norm_bound hz
  exact (complex_finite_changes (fun _ => 0) (complexSpike c) hbound
    (SingleVariableAnalysis.Fourier.norm_bound_of_finite_changes hbound hs) hs hz).choose

private theorem ordered : -π ≤ π := by linarith [Real.pi_pos]

private theorem zeroReal (f : ℝ → ℝ) (h : RealIntegrable f (-π) π)
    (e : f = fun _ => 0) : realIntegral f h = 0 := by
  subst f
  exact (real_zero_value ordered).choose_spec

private theorem zeroComplex (f : ℝ → ℂ) (h : ComplexIntegrable f (-π) π)
    (e : f = fun _ => 0) : complexIntegral f h = 0 := by
  subst f
  exact (complex_zero_value ordered).choose_spec

theorem periodicSpikeExample : spikeExample := by
  intro c
  have hr : periodicRealValue (spike c) :=
    ⟨spike_periodic c, (complexSpike_integrable c _ _ ordered).1⟩
  have hc : periodicComplexValue (complexSpike c) :=
    ⟨fun x => congrArg Complex.ofReal (hr.1 x), complexSpike_integrable c _ _ ordered⟩
  have oneR : spike c c = 1 := by
    simp [spike, spikeValue]
  have oneC : complexSpike c c = 1 := by
    change (spike c c : ℂ) = 1
    rw [oneR, Complex.ofReal_one]
  have zr : periodicRealValue (fun _ => 0) :=
    ⟨fun _ => rfl, (real_zero_value ordered).choose⟩
  have zc : periodicComplexValue (fun _ => 0) :=
    ⟨fun _ => rfl, (complex_zero_value ordered).choose⟩
  have hw := fourierCoeff_integrable _ hc.2
  have ha := fourierCosCoeff_integrable _ hr.2
  have hb := fourierSinCoeff_integrable _ hr.2
  have zw := fourierCoeff_integrable _ zc.2
  have za := fourierCosCoeff_integrable _ zr.2
  have zb := fourierSinCoeff_integrable _ zr.2
  have vanish : ∀ n : ℤ, coefficientValue (complexSpike c) n (hw n) = 0 := by
    intro n
    refine (complexChanges _ _ hc zc (complexSpike_finite c _ _) hw zw n).trans ?_
    exact (congrArg (fun z : ℂ => ((1 / (2 * π) : ℝ) : ℂ) * z)
      (zeroComplex _ (zw n) (by funext x; simp))).trans (mul_zero _)
  have realEq := realChanges _ _ hr zr (spike_finite c _ _) ha hb za zb
  have scale : ∀ (f : ℝ → ℝ) (h : RealIntegrable f (-π) π),
      f = (fun _ => 0) → (1 / π) * realIntegral f h = 0 := by
    intro f h e
    rw [zeroReal f h e, mul_zero]
  refine ⟨hr, hc, oneR, oneC, ?_, ?_, ?_, ?_, ?_, hr.2, hw, ha, hb, vanish,
    realEq.1.trans (scale _ zr.2 rfl), ?_⟩
  · exact fun e => one_ne_zero (oneR.symm.trans (congrFun e c))
  · exact fun e => one_ne_zero (oneC.symm.trans (congrFun e c))
  · intro h
    exact one_ne_zero (oneR.symm.trans
      (fourierCoeff_zero_implies_zero_real _ h hr.1 hw vanish c))
  · intro h
    exact one_ne_zero (oneC.symm.trans
      (fourierCoeff_zero_implies_zero _ h hc.1 hw vanish c))
  · intro a b hab
    have hi := complexSpike_integrable c a b hab
    exact ⟨spike_finite c a b, complexSpike_finite c a b, hi.1, hi⟩
  · intro n
    exact ⟨(realEq.2 n).1.trans (scale _ (za n) (by funext x; simp)),
      (realEq.2 n).2.trans (scale _ (zb n) (by funext x; simp))⟩

end NotesR057.D03.U370
