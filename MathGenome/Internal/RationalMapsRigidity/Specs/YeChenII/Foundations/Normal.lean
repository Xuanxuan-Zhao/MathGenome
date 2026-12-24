import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.NormalDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.CompactConvergence
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch11.SphericalCompleteness
import Mathlib.Topology.ContinuousMap.Compact

open Set Filter
open scoped Topology

namespace YeChenII.NormalitySpec

open DiskSpec (S sphericalDist)
open LimitSpec GermSpec CompactConvergenceSpec

/-- The maps on the given domain in the compact-open function space. -/
def restrictedFamily {X : Type*} [TopologicalSpace X] (U : Set X)
    (family : Set (X → S)) : Set C(U, S) :=
  {g | ∃ f ∈ family, ∀ x : U, g x = f x}

/-- The spherical derivatives in the source units specified by the model
are uniformly bounded on each compact subset of the domain. -/
def LocallyBoundedSphericalDerivatives {M : Model} (U : Set M.Point)
    (family : Set (M.Point → S)) : Prop :=
  ∀ K : Set M.Point, IsCompact K → K ⊆ U →
    ∃ B : ℝ, ∀ f ∈ family, ∀ x ∈ K, derivativeNorm (N := .sphere) f x ≤ B

def normalOn_iff_sphericallyNormal_type : Prop :=
  ∀ {U : Set ℂ} {family : Set (ℂ → S)}, DiskSpec.IsDomain U →
    (∀ f ∈ family, DiskSpec.PlaneSphereHolomorphicOn U f) →
    (NormalSpec.NormalOn U family ↔
      D12Complex.SphericalCompleteness.SphericallyNormal U family)

def normalOn_iff_compactClosure_type : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] {U : Set X} {family : Set (X → S)}, IsOpen U →
    (∀ f ∈ family, ContinuousOn f U) →
    (NormalSpec.NormalOn U family ↔ IsCompact (closure (restrictedFamily U family)))

def normalOn_iff_locallyBoundedSphericalDerivatives_type : Prop :=
  ∀ {M : Model} {U : Set M.Point} {family : Set (M.Point → S)}, IsOpen U →
    (∀ f ∈ family, Holomorphic (M := M) (N := .sphere) U f) →
    (NormalSpec.NormalOn U family ↔ LocallyBoundedSphericalDerivatives U family)

def normalOn_of_locallyNormal_type : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] {U : Set X} {family : Set (X → S)}, IsOpen U →
    (∀ x ∈ U, ∃ V ⊆ U, x ∈ V ∧ NormalSpec.NormalOn V family) →
    NormalSpec.NormalOn U family

/-- Total representatives of the limit are unique up to equality on U. -/
def normalOn_ultralimit_type : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X]
    [SecondCountableTopology X] {U : Set X} {family : Set (X → S)}
    (u : FreeUltrafilter) (F : ℕ → X → S),
    NormalSpec.NormalOn U family → (∀ f ∈ family, ContinuousOn f U) →
    (∀ᶠ i in freeFilter u, F i ∈ family) →
    ∃ f : X → S, ContinuousOn f U ∧
      TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => U) F U f ∧
      ∀ g, TendstoLocallyUniformlyOn (freeFilter u) sphericalDist (fun _ => U) F U g →
        EqOn g f U

/-- Each fixed smaller open set can have its own exceptional indices. -/
def normalOn_varyingDomains_ultralimit_type : Prop :=
  ∀ {M : Model} {domains : ℕ → Set M.Point} {F : ℕ → M.Point → S}
    {U : Set M.Point} (u : FreeUltrafilter),
    IsOpen U → (∀ᶠ i in freeFilter u, Holomorphic (M := M) (N := .sphere) (domains i) (F i)) →
    EventuallyContainsCompacts (freeFilter u) domains U →
    (∀ V : Set M.Point, IsOpen V → IsCompact (closure V) → closure V ⊆ U →
      ∃ family : Set (M.Point → S), NormalSpec.NormalOn V family ∧
        (∀ f ∈ family, Holomorphic (M := M) (N := .sphere) V f) ∧
        (∀ᶠ i in freeFilter u, F i ∈ family)) →
    ∃ f : M.Point → S, Holomorphic (M := M) (N := .sphere) U f ∧
      HolomorphicConvergence (M := M) (N := .sphere) (freeFilter u) domains F U f ∧
      ∀ g, TendstoLocallyUniformlyOn (freeFilter u) sphericalDist domains F U g → EqOn g f U

end YeChenII.NormalitySpec
