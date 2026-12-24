import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CChainDef
import Mathlib.Order.Preorder.Chain

open Set

namespace Specs.YeChenExp.CChainClosure

open CChainDef (IsChainDomain IsFiniteDomainChain)
open Geometry (conformalRadius)

abbrev IsAdmissibleDomainChain_type :=
  ∀ {n : ℕ}, (Fin (n + 1) → Set ℂ) → Set (Set ℂ) → Prop

/-- Inclusion chains of domains between the endpoints, containing all specified domains. -/
def IsAdmissibleDomainChain : IsAdmissibleDomainChain_type :=
  fun {n} Ω C =>
    IsChain (· ⊆ ·) C ∧ (∀ i, Ω i ∈ C) ∧
      ∀ U ∈ C, IsChainDomain U ∧ Ω (Fin.last n) ⊆ U ∧ U ⊆ Ω 0

/-- The radii at zero of a maximal such chain form a closed subset of the real line. -/
def maximalDomainChain_radii_closed_type : Prop :=
  ∀ {n : ℕ} (Ω : Fin (n + 1) → Set ℂ) (C : Set (Set ℂ)),
    IsFiniteDomainChain Ω →
    Maximal (IsAdmissibleDomainChain Ω) C →
    IsClosed ((fun U => conformalRadius U 0) '' C)

end Specs.YeChenExp.CChainClosure
