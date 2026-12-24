import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClDivisor
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRootcover

noncomputable section

open Set Filter Topology D12Complex
open scoped unitInterval

namespace YeChenII.ClRootsSpec

open DiskSpec (S)
open ClParamdefsSpec ClRootcoverSpec RatdefsSpec RamSpec ClDivisorSpec DegreeDefsSpec

/-- The multiplicity assigned to each sphere point by a family of binary forms. -/
def rootWeight {n m : ℕ} (F : ParameterSpace n → BinaryForm m)
    (t : ParameterSpace n) (z : S) : ℕ :=
  binaryRootMultiplicity (F t) z

def rootRelation {n : ℕ} (w : ParameterSpace n → S → ℕ) : RootRelation n :=
  fun t z => 0 < w t z

/-- A root count includes the full multiplicity of every root in the set. -/
def rootCount (w : S → ℕ) (D : Set S) : ℕ := by
  classical
  exact ∑ᶠ z, if z ∈ D then w z else 0

def chartDisk (c : SphereCoordinate) (a : ℂ) (r : ℝ) : Set S :=
  (sphereCoordinate c).symm '' Metric.ball a r

/-- Counts in disks whose boundaries avoid the base divisor persist under
perturbation. Every open neighborhood of the base support eventually contains
the full nearby support. The eventual statements can be intersected for any
finite system of pairwise disjoint isolating disks. -/
def DivisorVariation {n : ℕ} (U : Set (ParameterSpace n))
    (w : ParameterSpace n → S → ℕ) : Prop :=
  (∀ t : U, {z : S | 0 < w t.val z}.Finite) ∧
  (∀ t₀ : U, ∀ (c : SphereCoordinate) (a : ℂ) (r : ℝ), 0 < r →
    Metric.closedBall a r ⊆ (sphereCoordinate c).target →
    (∀ v ∈ Metric.sphere a r, w t₀.val ((sphereCoordinate c).symm v) = 0) →
    ∀ᶠ t : U in 𝓝 t₀,
      (∀ v ∈ Metric.sphere a r, w t.val ((sphereCoordinate c).symm v) = 0) ∧
      rootCount (w t.val) (chartDisk c a r) = rootCount (w t₀.val) (chartDisk c a r)) ∧
  ∀ t₀ : U, ∀ O : Set S, IsOpen O → {z | 0 < w t₀.val z} ⊆ O →
    ∀ᶠ t : U in 𝓝 t₀, {z | 0 < w t.val z} ⊆ O

def LocalRoot {n : ℕ} {U : Set (ParameterSpace n)} (R : RootRelation n)
    (t₀ : U) (z₀ : S) : Prop :=
  ∃ (c : SphereCoordinate) (V : Set (ParameterSpace n)) (W : Set ℂ)
    (g : ParameterSpace n → ℂ),
    IsOpen V ∧ IsOpen W ∧ t₀.val ∈ V ∧ V ⊆ U ∧
    z₀ ∈ (sphereCoordinate c).source ∧ (sphereCoordinate c) z₀ ∈ W ∧
    W ⊆ (sphereCoordinate c).target ∧ g t₀.val = (sphereCoordinate c) z₀ ∧
    DifferentiableOn ℂ g V ∧ MapsTo g V W ∧
    ∀ t ∈ V, ∀ v ∈ W, R t ((sphereCoordinate c).symm v) ↔ v = g t

/-- Local branches at each individual simple root, coverings and paths on
open subsets of the simple locus, and holomorphic labels on included balls. -/
def DivisorContinuation {n : ℕ} (U : Set (ParameterSpace n))
    (w : ParameterSpace n → S → ℕ) : Prop :=
  (∀ (t : U) (z : S), w t.val z = 1 → LocalRoot (rootRelation w) t z) ∧
  (∀ V : Set (ParameterSpace n), IsOpen V → V ⊆ U →
    (∀ t ∈ V, ∀ z, 0 < w t z → w t z = 1) →
    let R := rootRelation w
    IsProperMap (projection (U := V) R) ∧ IsCoveringMap (projection (U := V) R) ∧
    (∀ t : V, ((projection R) ⁻¹' {t}).Finite) ∧
    Function.Surjective (projection (U := V) R) ∧
    (∀ (γ : C(I, V)) (z₀ : S), R (γ 0).val z₀ →
      ∃! g : C(I, S), g 0 = z₀ ∧ ∀ s, R (γ s).val (g s))) ∧
  ∀ (a : ParameterSpace n) (r : ℝ), Metric.ball a r ⊆ U →
    let V := Metric.ball a r
    let R := rootRelation w
    (∀ t ∈ V, ∀ z, 0 < w t z → w t z = 1) →
    ∀ t₀ : V,
      ∃! g : {z : S // R t₀.val z} → V → S,
        (∀ z, IsRootLabel R (g z) ∧ g z t₀ = z.val) ∧
        ∀ t : V, Function.Injective (fun z => g z t) ∧
          ∀ v : S, R t.val v → ∃ z, g z t = v

def normalizedPair {d : ℕ} (i : CoefficientIndex d) (t : ParameterSpace (2 * d + 1)) :
    HomogeneousPair d :=
  (pairCoefficients d).symm (normalizedCoefficients i t)

def criticalWeight {d : ℕ} (i : CoefficientIndex d) : ParameterSpace (2 * d + 1) → S → ℕ :=
  rootWeight (fun t => binaryJacobian (normalizedPair i t))

def fixedWeight {d : ℕ} (i : CoefficientIndex d) (k : ℕ) :
    ParameterSpace (2 * d + 1) → S → ℕ :=
  rootWeight (fun t => fixedPointForm (homogeneousIterate (normalizedPair i t) k))

def criticalRootVariation_type : Prop :=
  ∀ {d : ℕ} (hd : 2 ≤ d) (i : CoefficientIndex d),
    DivisorVariation (rationalChartDomain i) (criticalWeight i) ∧
    DivisorContinuation (rationalChartDomain i) (criticalWeight i) ∧
    ∀ (t : rationalChartDomain i) (z : S),
      criticalWeight i t.val z = localDegree (ratInCoefficientChart (by omega) i t).val z - 1

def fixedRootVariation_type : Prop :=
  ∀ {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (i : CoefficientIndex d),
    DivisorVariation (rationalChartDomain i) (fixedWeight i k) ∧
    DivisorContinuation (rationalChartDomain i) (fixedWeight i k) ∧
    ∀ (t : rationalChartDomain i) (z : S),
      let G := ratIterate (ratInCoefficientChart (by omega) i t) k
      (0 < fixedWeight i k t.val z ↔ G z = z) ∧
      (1 < fixedWeight i k t.val z ↔ G z = z ∧ fixedPointMultiplier G z = 1)


/-- The incidence projection on a full simple locus, including continuation
along parameter paths crossing coefficient charts. -/
def GlobalRootCover {X : Type*} [TopologicalSpace X] (R : X → S → Prop) : Prop :=
  let E : Set (X × S) := {p | R p.1 p.2}
  let π : E → X := fun p => p.val.1
  IsCoveringMap π ∧ (∀ x, (π ⁻¹' {x}).Finite) ∧ Function.Surjective π ∧
  ∀ (γ : C(I, X)) (z₀ : S), R (γ 0) z₀ →
    ∃! g : C(I, S), g 0 = z₀ ∧ ∀ s, R (γ s) (g s)

def simpleCriticalLocus (d : ℕ) : Set (Rat d) :=
  {f | ∀ z ∈ criticalSet univ f.val, localDegree f.val z = 2}

def simpleFixedLocus (d k : ℕ) : Set (Rat d) :=
  {f | ∀ z, ratIterate f k z = z → fixedPointMultiplier (ratIterate f k) z ≠ 1}

local instance (d : ℕ) : TopologicalSpace (Rat d) := ratTopology d

def criticalRootCover_type : Prop :=
  ∀ {d : ℕ}, 2 ≤ d → GlobalRootCover (X := simpleCriticalLocus d)
    (fun f z => z ∈ criticalSet univ f.val.val)

def fixedRootCover_type : Prop :=
  ∀ {d k : ℕ}, 2 ≤ d → 1 ≤ k → GlobalRootCover (X := simpleFixedLocus d k)
    (fun f z => ratIterate f.val k z = z)

end YeChenII.ClRootsSpec
