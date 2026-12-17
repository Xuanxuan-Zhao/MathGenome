import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.A3Independence
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.AEndpoint
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.ResidualMeans
import MathGenome.Internal.ShiftLimits.ShiftLimits.Laws.PrefixLimits

open Filter
open scoped Topology

namespace ArithmeticShiftLaws

open A3IndependenceSpec

/-- Estimate (L) with the circle extension. -/
theorem residualFactorization : residualFactorizationStatement :=
  AEndpoint.residualFactorization_iff.mpr ComplexShiftLimits.residualMeanFactorization

/-- The same-cutoff factorization with the arithmetic zero extension. -/
theorem residualMeanFactorization : residualMeanFactorizationStatement := by
  intro k N a h hN hh hp hd
  exact ComplexShiftLimits.residualMeanFactorization N a h hN.1 hN.2 hh hp hd

theorem residualMeanPowers : residualMeanPowersStatement := by
  intro k N a h e hN hh hp hd
  exact ComplexShiftLimits.residualMeanPowers N a h e hN.1 hN.2 hh hp hd

theorem residualPathMeanPowers : residualPathMeanPowersStatement := by
  intro k N a h e hN hh hp hd
  exact ComplexShiftLimits.residualPathMeanPowers N a h e hN.1 hN.2 hh hp hd

theorem residualShiftLimitAlongIid : residualShiftLimitAlongIidStatement := by
  intro a N default μ hp hd hlim
  let rows := fun j => CoreSpec.signedExtension default (fun n => a j n)
  let canonical := fun j =>
    ComplexShiftLimits.ShiftSpec.extend (fun n => a j (n : ℕ))
  have agree : ∀ j z, z ∈ Set.Icc (1 : ℤ) ((N j : ℕ) : ℤ) →
      rows j z = canonical j z := by
    intro j z hz
    have hpos : 0 < z := by have := hz.1; omega
    simp [rows, canonical, CoreSpec.signedExtension, ComplexShiftLimits.ShiftSpec.extend, hpos]
  have hcanonical :=
    (ShiftLimits.isShiftLimitAlong_iff_agree_on_prefix rows canonical N μ agree).mp hlim
  exact ComplexShiftLimits.residualShiftLimitIid a N μ hp hd hcanonical

theorem residualShiftLimitIid : residualShiftLimitIidStatement := by
  intro a N default μ hp hd hlim
  obtain ⟨φ, hφ, hsub⟩ := hlim
  obtain ⟨C, hC⟩ := hd
  exact residualShiftLimitAlongIid (a ∘ φ) (N ∘ φ) default μ
    (fun p hprime => (hp p hprime).comp hφ.tendsto_atTop)
    ⟨C, fun j => hC (φ j)⟩ hsub

end ArithmeticShiftLaws
