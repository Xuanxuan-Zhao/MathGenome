import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CReturnDef
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.L201

open Filter Set

namespace Specs.YeChenExp.L203

open Limits Scales LReturns
open CReturnDef (ReturnData returnStrip)

/-- Lemma 20.3. The nonelliptic chart, with the forward basis and time scale
from Lemma 20.1, satisfies the two-return conditions of Definition 4.1. -/
def return_chart_overlap_type : Prop :=
  ∀ {c μ U r d a}, LComponentData.LComponentData c μ U r d a →
    let A := returnComponent c U r d a
    ∀ (T : AddSubgroup (SignedTime U)),
      (T : Set (SignedTime U)) = signedReturnTimes c U r A →
    ∀ (J : Set ℝ) (P Q : ℂ → ℂ) (β : T →+ ℝ),
      (J = Ioo 0 Real.pi ∨ J = Ioi 0) →
      D12Complex.BiholomorphicPair (returnStrip J) A P Q →
      Function.Injective β →
      ¬ DiscreteTopology (Set.range β) →
      (∀ t : T, EqOn (Q ∘ LAut.toPlaneMap (returnAutomorphism c U r A t) ∘ P)
        (fun z => z + (β t : ℂ) * Complex.I) (returnStrip J)) →
    ∀ (basis : Module.Basis (Fin 2) ℤ T) (p q : ℕ → ℕ),
      (basis 0 : SignedTime U) ∈ positiveReturnTimes c U r A →
      (basis 1 : SignedTime U) ∈ positiveReturnTimes c U r A →
      signedOfNat U p = (basis 0 : SignedTime U) →
      signedOfNat U q = (basis 1 : SignedTime U) →
      0 < β (basis 0) → β (basis 1) < 0 →
      Asymp (freeFilter U) (fun n => (p n : ℝ)) (fun n => (q n : ℝ)) →
      ReturnData U.1 (Exp.f c) J (fun n z => (r n : ℂ) * P z) p q
        (β (basis 0)) (-β (basis 1))

end Specs.YeChenExp.L203
