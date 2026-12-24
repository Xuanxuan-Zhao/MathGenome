import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Coverdefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Geometry.Green
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Maps.Proper.Basic

open Set
open scoped ENNReal

noncomputable section

namespace YeChenII.BranchdefsSpec

open D12Complex (SphereCoordinate sphereCoordinate)
open DiskSpec (S SphereHolomorphicOn sphereSphericalDeriv)
open CoverdefsSpec (coveringRadius)
open DegreeDefsSpec (localDegree criticalSet)
open GreenSpec (sphereGreenExtended)

abbrev IsAnalyticJordanCurve_type := Set S → Prop

/-- The image of a circle embedding whose local parametrizations in spherical
coordinates are real analytic with nonzero tangent. -/
def IsAnalyticJordanCurve : IsAnalyticJordanCurve_type := fun C =>
  ∃ γ : AddCircle (1 : ℝ) → S, Continuous γ ∧ Function.Injective γ ∧
    range γ = C ∧
    ∀ t : ℝ, ∃ c : SphereCoordinate,
      γ (t : AddCircle (1 : ℝ)) ∈ (sphereCoordinate c).source ∧
      let f : ℝ → ℂ := fun s => sphereCoordinate c (γ (s : AddCircle (1 : ℝ)))
      AnalyticAt ℝ f t ∧ deriv f t ≠ 0

abbrev IsAnalyticBorderedDomain_type := Set S → Prop

/-- A spherical domain with a nonempty finite family of disjoint analytic
Jordan curves as its entire boundary. -/
def IsAnalyticBorderedDomain : IsAnalyticBorderedDomain_type := fun V =>
  IsOpen V ∧ IsConnected V ∧
    ∃ n : ℕ, 0 < n ∧ ∃ C : Fin n → Set S,
      (∀ i, IsAnalyticJordanCurve (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      frontier V = ⋃ i, C i

abbrev IsProperAnalyticBoundaryMap_type := Set S → Set S → (S → S) → Prop

/-- Properness is relative to the domain and codomain subtypes. The extension
may differ from the total representative of the map outside its source domain. -/
def IsProperAnalyticBoundaryMap : IsProperAnalyticBoundaryMap_type := fun V W p =>
  IsAnalyticBorderedDomain V ∧ IsAnalyticBorderedDomain W ∧ SphereHolomorphicOn V p ∧
    (∃ hp : MapsTo p V W, IsProperMap (fun x : V => (⟨p x, hp x.property⟩ : W))) ∧
    ∃ (U : Set S) (q : S → S), closure V ⊆ U ∧ SphereHolomorphicOn U q ∧
      EqOn q p V ∧ ∀ a ∈ frontier V, localDegree q a = 1

abbrev ramificationOrder_type := (S → S) → S → ℕ

/-- The local multiplicity in excess of one. -/
def ramificationOrder : ramificationOrder_type := fun p a =>
  localDegree p a - 1

abbrev totalRamification_type := Set S → (S → S) → ℕ

/-- Total branching. For maps in the proper analytic boundary class the
critical set is finite. -/
def totalRamification : totalRamification_type := fun V p =>
  ∑ᶠ a : criticalSet V p, ramificationOrder p a

abbrev weightedRamification_type := Set S → (S → S) → S → ℝ≥0∞

/-- Weighted ramification uses the Green kernel with pole at `x`, evaluated
at each critical point `a`. Only critical points contribute, with positive weights. -/
def weightedRamification : weightedRamification_type := fun V p x =>
  ∑ᶠ a : criticalSet V p, (ramificationOrder p a : ℝ≥0∞) * sphereGreenExtended V x a

abbrev hyperbolicDerivativeLoss_type := Set S → Set S → (S → S) → S → EReal

/-- The negative logarithm of the norm in the hyperbolic metrics, for points
of the source domain, with value +∞ at critical points. -/
def hyperbolicDerivativeLoss : hyperbolicDerivativeLoss_type := fun V W p x => by
  classical
  exact if x ∈ criticalSet V p then ⊤ else
    ((-Real.log (sphereSphericalDeriv p x * coveringRadius V x /
      coveringRadius W (p x))) : EReal)

end YeChenII.BranchdefsSpec
