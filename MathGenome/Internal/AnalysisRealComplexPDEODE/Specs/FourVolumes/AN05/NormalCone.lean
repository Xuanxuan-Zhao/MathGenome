import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_SINGULAR
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_FINITE_QUOTIENT

noncomputable section
open Filter Topology
namespace FourVolumes.AN05

def quadricCone : Set (Cn 3) := {p | p 0 * p 1 = p 2 ^ 2}

def coneParam (w : Cn 2) : Cn 3 := ![w 0 ^ 2, w 1 ^ 2, w 0 * w 1]

def coneInvariant (u : Rn 2) : Prop :=
  u.val.compTendsto (fun w : Cn 2 => -w)
    (by simpa using (continuous_neg.tendsto (0 : Cn 2))) = u.val

namespace Expected

def coneInvariants : Prop :=
  ∃ S : OriginGerm 3, RepresentsGerm S quadricCone ∧
    ∃ φ : (Rn 3 ⧸ germVanishingIdeal S) →+* Rn 2, Function.Injective φ ∧
      (∀ f : Rn 3, (φ (Ideal.Quotient.mk _ f)).val =
        f.val.compTendsto coneParam (by
          have h : Continuous coneParam := by
            apply continuous_pi
            intro i
            fin_cases i <;> simp [coneParam] <;> fun_prop
          have e : coneParam 0 = 0 := by
            ext i
            fin_cases i <;> simp [coneParam]
          simpa only [e] using h.tendsto 0)) ∧
      Set.range φ = {u | coneInvariant u}

def coneRegularity : Prop :=
  IsAnalyticSubset Set.univ quadricCone ∧
  (¬ ∃ k, ReducedRegularAt quadricCone 0 k) ∧
  ∀ p ∈ quadricCone, p ≠ 0 → ReducedRegularAt quadricCone p 2

def coneNormal : Prop :=
  ∀ p ∈ quadricCone, ∃ S : AnalyticSetGerm p, RepresentsGerm S quadricCone ∧
    _root_.IsDomain (↥(germRing p) ⧸ germVanishingIdeal S) ∧
    IsIntegrallyClosed (↥(germRing p) ⧸ germVanishingIdeal S)

end Expected
end FourVolumes.AN05
