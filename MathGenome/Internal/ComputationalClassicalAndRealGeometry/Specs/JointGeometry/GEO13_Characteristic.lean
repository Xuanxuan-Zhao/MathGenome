import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Admissible
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_WhitneySum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_BordismGroup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Fundamental
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.AuxMetric
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Spin.Projectivization
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.RealProjectiveRing
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

namespace JointGeometry.Characteristic.Specs

noncomputable section

open Bundle
open SmoothManifolds (ModelKind)
open SmoothManifolds.ModelData (Euclidean)
open P202Specs.CupProduct (H)
open JointGeometry.Smooth (Manifold IsClosedManifold)
open JointGeometry.Flags.Specs (cupRing whitneyValue)
open JointGeometry.WhitneySum.Specs (Cohomology homogeneous cupCohomologyRing)
open _root_.Specs.Geo0702.Spin.Projectivization (MetricBundle)
open _root_.Specs.JointGeometry.GEO13_Fundamental (F₂ closedClassValue)
open _root_.Specs.JointGeometry.GEO13_BordismGroup (NValue classOfValue)
open _root_.Specs.JointGeometry.GEO13_Bordism (Representative onePiece emptyValue sumValue)
open MvPolynomial
open scoped BigOperators

universe u v

/-- Mathlib's monomial symmetric polynomial sums over degree-many
multisets of variable occurrences of the prescribed shape. Each exponent
vector occurs once, including when some positive exponents are equal. -/
def monomialSymmetric (ι : Type u) [Fintype ι] (lam : Multiset ℕ) : MvPolynomial ι F₂ :=
  by
    classical
    exact msymm ι F₂ (Nat.Partition.ofMultiset lam)

def elementarySubstitution (r : ℕ) : MvPolynomial (Fin r) F₂ →ₐ[F₂] MvPolynomial (Fin r) F₂ :=
  aeval (fun i : Fin r => esymm (Fin r) F₂ (i.val + 1))

/-- The expression in the elementary symmetric polynomials, with variable i denoting e_(i+1). -/
def elementaryExpression (r : ℕ) (lam : Multiset ℕ) : MvPolynomial (Fin r) F₂ :=
  by
    classical
    let p : symmetricSubalgebra (Fin r) F₂ :=
      ⟨msymm (Fin r) F₂ (Nat.Partition.ofMultiset lam),
        msymm_isSymmetric (Fin r) F₂ (Nat.Partition.ofMultiset lam)⟩
    exact (esymmAlgEquiv (Fin r) F₂ (Fintype.card_fin r)).symm p

def elementaryExpression_spec_type : Prop :=
  ∀ (r : ℕ) (lam : Multiset ℕ),
    elementarySubstitution r (elementaryExpression r lam) = monomialSymmetric (Fin r) lam ∧
      ∀ p, elementarySubstitution r p = monomialSymmetric (Fin r) lam →
        p = elementaryExpression r lam

/-- The elementary expression for r extra roots specializes along the zero section of
the extra elementary variables. -/
def zeroExtension_type : Prop :=
  ∀ (n k : ℕ) (lam : Multiset ℕ),
    (aeval fun i : Fin (n + k) =>
      if h : i.val < n then X (⟨i.val, h⟩ : Fin n) else 0) (elementaryExpression (n + k) lam) =
      elementaryExpression n lam

/-- Tuples of submultisets of lam with union, including multiplicities, equal to lam. -/
def subpartitionTuples (J : Type u) [Fintype J] (lam : Multiset ℕ) :
    Finset (J → {μ : Multiset ℕ // μ ≤ lam}) := by
  classical
  letI : Fintype {μ : Multiset ℕ // μ ≤ lam} :=
    Fintype.ofFinset lam.powerset.toFinset (fun _ => Multiset.mem_toFinset.trans Multiset.mem_powerset)
  exact Finset.univ.filter fun t => (∑ j, (t j).val) = lam

/-- Expansion in independent blocks of variables. The index set contains each
tuple of subpartitions exactly once. -/
def rootExpansion_type : Prop :=
  ∀ (J : Type u) [Fintype J] (ι : J → Type v) [∀ j, Fintype (ι j)] (lam : Multiset ℕ), 0 ∉ lam →
    monomialSymmetric (Sigma ι) lam =
      ∑ t ∈ subpartitionTuples J lam,
        ∏ j, rename (Sigma.mk j) (monomialSymmetric (ι j) (t j).val)

def powerSumRoots_type : Prop :=
  ∀ (ι : Type u) [Fintype ι] (e : ℕ), 0 < e →
    monomialSymmetric ι {e} = ∑ j : ι, X j ^ e

/-- The commutative ring uses the given mod-two singular cup product. -/
scoped instance characteristicCupRing (X : TopCat.{u}) : CommRing (Cohomology X) :=
  { cupCohomologyRing X with
    mul_comm := P202.Cohomology.RealProjectiveRing.modTwoCommutative X (cupRing.ring X) }

scoped instance characteristicCupAlgebra (X : TopCat.{u}) : Algebra F₂ (Cohomology X) :=
  letI := (cupRing.ring X).algebra
  inferInstanceAs (Algebra F₂ (Cohomology X))

/-- A monomial characteristic class of a positive-rank real bundle in total cohomology. -/
def bundleClass {Y : Type u} [TopologicalSpace Y] {I : Type v}
    {E : Y → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {d : ℕ} (lam : Nat.Partition d) : Cohomology (TopCat.of Y) :=
  (aeval fun i : Fin (m + 1) => homogeneous (i.val + 1) (whitneyValue B (i.val + 1)))
    (elementaryExpression (m + 1) lam.parts)

/-- In rank zero there are no elementary variables. This applies the same
elementary expression to the empty list of Whitney roots. -/
def zeroBundleClass (X : TopCat.{u}) {d : ℕ} (lam : Nat.Partition d) : Cohomology X :=
  (aeval (Fin.elim0 : Fin 0 → Cohomology X)) (elementaryExpression 0 lam.parts)

abbrev zeroBundleClass_type :=
  (X : TopCat.{u}) → {d : ℕ} → Nat.Partition d → Cohomology X

def zeroBundleClass_eq_type : Prop :=
  ∀ (X : TopCat.{u}) {d : ℕ} (lam : Nat.Partition d),
    zeroBundleClass X lam = if d = 0 then 1 else 0

/-- The degree of the monomial characteristic class is the weight of the partition. -/
def bundleDegree_type : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {I : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) {d : ℕ} (lam : Nat.Partition d),
    bundleClass B lam = homogeneous d (bundleClass B lam d)

/-- The full binary Whitney-sum formula, with each multiset split counted once. -/
def bundleSum_type : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {m n : ℕ} {E F : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun y => E y × F y))]
    {I J K : Type v}
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun y => E y × F y)),
    JointGeometry.WhitneySum.Specs.IsSumTopology (X := Y) (m := m) (n := n) (E := E) (F := F) →
    ∀ {d : ℕ} (lam : Nat.Partition d),
      bundleClass D lam =
        ∑ mu ∈ lam.parts.powerset.toFinset,
          bundleClass B (Nat.Partition.ofMultiset mu) *
            bundleClass C (Nat.Partition.ofMultiset (lam.parts - mu))

/-- In a positive degree the single-part class is the power sum. -/
def powerSum {Y : Type u} [TopologicalSpace Y] {I : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    (B : MetricBundle m I E) (e : ℕ) : Cohomology (TopCat.of Y) :=
  bundleClass B (Nat.Partition.indiscrete e)

/-- Additivity of the positive-degree power sums on real bundle sums. -/
def powerSumAdd_type : Prop :=
  ∀ {Y : Type u} [TopologicalSpace Y] {m n : ℕ} {E F : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [∀ y, AddCommGroup (F y)] [∀ y, Module ℝ (F y)]
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)]
    [TopologicalSpace (TotalSpace (Euclidean (n + 1)) F)]
    [TopologicalSpace (TotalSpace (Euclidean ((m + n + 1) + 1)) (fun y => E y × F y))]
    {I J K : Type v}
    (B : MetricBundle m I E) (C : MetricBundle n J F)
    (D : MetricBundle (m + n + 1) K (fun y => E y × F y)),
    JointGeometry.WhitneySum.Specs.IsSumTopology (X := Y) (m := m) (n := n) (E := E) (F := F) →
    ∀ (e : ℕ), 0 < e → powerSum D e = powerSum B e + powerSum C e

/-- Rank zero has the empty root list. Positive rank uses the underlying
metric bundle of the intrinsic smooth tangent bundle. -/
def tangentClass {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d a M) (lam : Nat.Partition d) : Cohomology (TopCat.of M) := by
  cases d with
  | zero => exact 1
  | succ m =>
    let T := P202.MetricData.tangentRealization S
    letI := T.space.topology
    let g := Classical.choice (Geo0702.exists_riemannianMetric S)
    exact bundleClass
      (Geo0702.Spin.Projectivization.underlyingMetricBundle T.space.bundle g).val lam

/-- Evaluation against the actual mod-two fundamental class. -/
def characteristicNumber {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d a M) (hS : IsClosedManifold S) (lam : Nat.Partition d) : F₂ :=
  JointGeometry.Homology.Specs.kronecker F₂ (TopCat.of M) (d : ℤ)
    (tangentClass S lam d) (closedClassValue S hS)

/-- Use the geometric quotient, with the same disjoint-union and empty-manifold
operations as its canonical vector-space structure. -/
def bordismFunctional_type : Prop :=
  ∀ (d : ℕ) (lam : Nat.Partition d) (G : AddCommGroup (NValue d)),
    letI := G
    ∀ [Module F₂ (NValue d)],
      classOfValue (emptyValue d) = 0 →
      (∀ A B : Representative d,
        classOfValue (sumValue A B) = classOfValue A + classOfValue B) →
      ∃ L : NValue d →ₗ[F₂] F₂,
        ∀ {a : ModelKind} {M : Type u} [TopologicalSpace M]
          (S : Manifold d a M) (hS : IsClosedManifold S) (A : Representative d),
          Nonempty ((onePiece S).Diffeomorph A.manifold) →
          L (classOfValue A) = characteristicNumber S hS lam

abbrev monomialSymmetric_type :=
  (ι : Type u) → [Fintype ι] → Multiset ℕ → MvPolynomial ι F₂

abbrev elementaryExpression_type := (r : ℕ) → Multiset ℕ → MvPolynomial (Fin r) F₂

abbrev bundleClass_type :=
  ∀ {Y : Type u} [TopologicalSpace Y] {I : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
    MetricBundle m I E → {d : ℕ} → Nat.Partition d → Cohomology (TopCat.of Y)

abbrev powerSum_type :=
  ∀ {Y : Type u} [TopologicalSpace Y] {I : Type v} {E : Y → Type u}
    [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)] {m : ℕ}
    [TopologicalSpace (TotalSpace (Euclidean (m + 1)) E)],
    MetricBundle m I E → ℕ → Cohomology (TopCat.of Y)

abbrev tangentClass_type :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M],
    Manifold d a M → Nat.Partition d → Cohomology (TopCat.of M)

abbrev characteristicNumber_type :=
  ∀ {d : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold d a M), IsClosedManifold S → Nat.Partition d → F₂

end

end JointGeometry.Characteristic.Specs
