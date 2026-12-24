import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.ComplexAnalysis.Specs.D12Complex.Ch10.TriplesCrossRatio
import Mathlib.Topology.CompactOpen
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Analytic.Basic

noncomputable section

namespace YeChenII.MobiusSpec

open D12Complex (SphereCoordinate sphereCoordinate PlaneSphereHolomorphicAt)
open D12Complex.Mobius
open DiskSpec

/-- An ordered triple with no repeated entries. -/
def MobiusTriple_type := Type
abbrev MobiusTriple : Type :=
  {t : S × S × S // t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2}

def tripleSeparation (ε : ℝ) (t : MobiusTriple) : Prop :=
  ε ≤ sphericalDist t.val.1 t.val.2.1 ∧
  ε ≤ sphericalDist t.val.1 t.val.2.2 ∧
  ε ≤ sphericalDist t.val.2.1 t.val.2.2

def mobiusNormalization_type := MobiusTriple → MobiusTriple → S → S
def mobiusNormalization : mobiusNormalization_type := fun t u =>
  mobiusMap (inverseCoefficients (normalizedCoefficients u.val.1 u.val.2.1 u.val.2.2) *
    normalizedCoefficients t.val.1 t.val.2.1 t.val.2.2)

def mobiusNormalization_unique_type : Prop :=
  ∀ t u : MobiusTriple,
    let F := mobiusNormalization t u
    IsMobiusTransformation F ∧ F t.val.1 = u.val.1 ∧
    F t.val.2.1 = u.val.2.1 ∧ F t.val.2.2 = u.val.2.2 ∧
    (∀ G : S → S, IsMobiusTransformation G →
      G t.val.1 = u.val.1 → G t.val.2.1 = u.val.2.1 → G t.val.2.2 = u.val.2.2 → G = F)

def mobiusNormalization_inverse_type : Prop :=
  ∀ t u : MobiusTriple,
    SphereBiholomorphicPair (mobiusNormalization t u) (mobiusNormalization u t)

def mobiusNormalization_continuous_type : Prop :=
  Continuous (fun v : (MobiusTriple × MobiusTriple) × S =>
    (mobiusNormalization v.1.1 v.1.2 v.2, mobiusNormalization v.1.2 v.1.1 v.2))

/-- Holomorphy in a complex parameter space, tested in a valid sphere chart. -/
def sphereAnalyticAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    (F : X → S) (a : X) : Prop :=
  ContinuousAt F a ∧ ∃ c : SphereCoordinate,
    F a ∈ (sphereCoordinate c).source ∧ AnalyticAt ℂ (fun z => sphereCoordinate c (F z)) a

/-- Joint holomorphic dependence for families on finite-dimensional complex parameter balls. -/
def mobiusNormalization_analytic_type : Prop :=
  ∀ (n : ℕ) (t u : (Fin n → ℂ) → MobiusTriple) (Z : (Fin n → ℂ) → S) (a : Fin n → ℂ),
    sphereAnalyticAt (fun z => (t z).val.1) a →
    sphereAnalyticAt (fun z => (t z).val.2.1) a →
    sphereAnalyticAt (fun z => (t z).val.2.2) a →
    sphereAnalyticAt (fun z => (u z).val.1) a →
    sphereAnalyticAt (fun z => (u z).val.2.1) a →
    sphereAnalyticAt (fun z => (u z).val.2.2) a →
    sphereAnalyticAt Z a →
    sphereAnalyticAt (fun z => mobiusNormalization (t z) (u z) (Z z)) a

/-- Holomorphic dependence on moving labels and evaluation point on a parameter disk. -/
def mobiusNormalization_holomorphic_type : Prop :=
  ∀ (t u : ℂ → MobiusTriple) (Z : ℂ → S) (a : ℂ),
    PlaneSphereHolomorphicAt (fun z => (t z).val.1) a →
    PlaneSphereHolomorphicAt (fun z => (t z).val.2.1) a →
    PlaneSphereHolomorphicAt (fun z => (t z).val.2.2) a →
    PlaneSphereHolomorphicAt (fun z => (u z).val.1) a →
    PlaneSphereHolomorphicAt (fun z => (u z).val.2.1) a →
    PlaneSphereHolomorphicAt (fun z => (u z).val.2.2) a →
    PlaneSphereHolomorphicAt Z a →
    PlaneSphereHolomorphicAt (fun z => mobiusNormalization (t z) (u z) (Z z)) a

def mobiusNormalization_compact_type : Prop :=
  ∀ ε : ℝ, 0 < ε →
    IsCompact {fg : C(S, S) × C(S, S) | ∃ t u : MobiusTriple,
      tripleSeparation ε t ∧ tripleSeparation ε u ∧
      (fg.1 : S → S) = mobiusNormalization t u ∧
      (fg.2 : S → S) = mobiusNormalization u t}

def mobiusNormalization_biLipschitz_type : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧
    ∀ t u : MobiusTriple, tripleSeparation ε t → tripleSeparation ε u →
    ∀ x y : S, sphericalDist x y / K ≤
      sphericalDist (mobiusNormalization t u x) (mobiusNormalization t u y) ∧
      sphericalDist (mobiusNormalization t u x) (mobiusNormalization t u y) ≤
        K * sphericalDist x y

/-- Chart bounds hold wherever the indicated charts are valid and their evaluation
coordinates are bounded. Swapping the two triples gives the same bounds for the inverse. -/
def mobiusNormalization_derivativeBounds_type : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ, 1 ≤ K ∧
    ∀ t u : MobiusTriple, tripleSeparation ε t → tripleSeparation ε u →
    ∀ (c d : SphereCoordinate) (x : S),
      x ∈ (sphereCoordinate c).source →
      mobiusNormalization t u x ∈ (sphereCoordinate d).source →
      ‖sphereCoordinate c x‖ ≤ R → ‖sphereCoordinate d (mobiusNormalization t u x)‖ ≤ R →
      let f := fun z => sphereCoordinate d (mobiusNormalization t u ((sphereCoordinate c).symm z))
      DifferentiableAt ℂ f (sphereCoordinate c x) ∧
        1 / K ≤ ‖deriv f (sphereCoordinate c x)‖ ∧
        ‖deriv f (sphereCoordinate c x)‖ ≤ K

/-- Coordinate order is changed by swapping a row or a column at a reciprocal chart. -/
def chartOrder : SphereCoordinate → Equiv.Perm (Fin 2)
  | .finite => Equiv.refl _
  | .reciprocal => Equiv.swap 0 1

def mobiusMap_chartFormula_type : Prop :=
  ∀ (M : Coefficients), Regular M → ∀ (c d : SphereCoordinate) (z : ℂ),
    let N := fun i j => M (chartOrder d i) (chartOrder c j)
    let w := mobiusMap M ((sphereCoordinate c).symm z)
    w ∈ (sphereCoordinate d).source ↔
      N 1 0 * z + N 1 1 ≠ 0 ∧
      sphereCoordinate d w = (N 0 0 * z + N 0 1) / (N 1 0 * z + N 1 1)

def mobiusMap_fixInfinity_type : Prop :=
  ∀ M : Coefficients, Regular M →
    (mobiusMap M sphereInfty = sphereInfty ↔
      ∃ a b : ℂ, a ≠ 0 ∧ ∀ z : ℂ, mobiusMap M (sphereFinite z) = sphereFinite (a * z + b))

end YeChenII.MobiusSpec
