import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry

noncomputable section
open scoped Manifold ContDiff ENat
open MeasureTheory Filter
namespace IndexGeometry.GEO12
open Geometry

/-- A parametrized hypersurface. The intrinsic metric is recorded with its
pullback identity. Neither injectivity of F nor orientability of N is needed. -/
structure Hypersurface (S N : Manifold) (g : RiemannianMetric N) where
  codim : N.dim = S.dim + 1
  F : S → N
  immersion : Immersion S N F
  induced : RiemannianMetric S
  pullback : ∀ x u v, induced.g x u v =
    g.g (F x) (mfderiv S.model N.model F x u) (mfderiv S.model N.model F x v)
  nu : ∀ x, Tangent N (F x)
  smoothNormal : ContMDiff S.model (N.model.prod 𝓘(ℝ, Model N)) ∞
    (fun x => (⟨F x, nu x⟩ : TangentBundle N.model N))
  unit : ∀ x, g.g (F x) (nu x) (nu x) = 1
  normal : ∀ x u, g.g (F x) (nu x) (mfderiv S.model N.model F x u) = 0

namespace Hypersurface
variable {S N : Manifold} {g : RiemannianMetric N} (A : Hypersurface S N g)

/-- Differentiate components in a fixed ambient chart and add the
Levi-Civita derivative of the field with frozen components. -/
def normalDerivative (x : S) (v : Tangent S x) : Tangent N (A.F x) :=
  let p := A.F x
  let e := extChartAt N.model p
  let c := fun y => components p (A.F y) (A.nu y)
  (mfderiv N.model 𝓘(ℝ, Model N) e p).inverse
      (mfderiv S.model 𝓘(ℝ, Model N) c x v) +
    leviCivita g (extend p (A.nu x)) p (mfderiv S.model N.model A.F x v)

def secondFundamental (x : S) (u v : Tangent S x) : ℝ :=
  g.g (A.F x) (A.normalDerivative x u) (mfderiv S.model N.model A.F x v)

def meanCurvature (x : S) := traceMetric A.induced x (A.secondFundamental x)
def minimal : Prop := ∀ x, A.meanCurvature x = 0

def squaredNorm (x : S) :=
  traceMetric A.induced x fun u v =>
    traceMetric A.induced x fun w z => A.secondFundamental x u w * A.secondFundamental x v z

def potential (x : S) := A.squaredNorm x + ricci g (A.F x) (A.nu x) (A.nu x)

def jacobi (f : S → ℝ) (x : S) :=
  laplacian A.induced f x + A.potential x * f x

/-- Integrate on the parameter manifold, counting all sheets. -/
def integrate (P : ChartPartition S) (f : S → ℝ) : ℝ :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt S.model a
    ∫ z in e '' P.piece i,
      let x := e.symm z
      let b := chartFrame a x
      let G : Matrix (Fin S.dim) (Fin S.dim) ℝ :=
        Matrix.of fun j k => A.induced.g x (b j) (b k)
      f x * Real.sqrt G.det

variable (P : ChartPartition S)

def area [CompactSpace S] := A.integrate P (fun _ => 1)

def Test (S : Manifold) := {f : S → ℝ // ScalarOn S Set.univ f ∧
  ∀ x ∈ S.model.boundary S, f x = 0}

/-- Polarized form. Its diagonal is the second variation at a minimal immersion. -/
def smoothQ [CompactSpace S] (f k : Test S) :=
  A.integrate P fun x =>
    A.induced.g x (gradient A.induced f.val x) (gradient A.induced k.val x) -
      A.potential x * f.val x * k.val x

def h1DistSq [CompactSpace S] (f k : Test S) :=
  let u := f.val - k.val
  A.integrate P fun x => u x ^ 2 +
    A.induced.g x (gradient A.induced u x) (gradient A.induced u x)

variable [CompactSpace S]

/-- Completion of smooth zero-boundary functions in the H¹ norm.
For empty boundary this starts with all smooth functions. -/
def Approximation := {u : ℕ → Test S // ∀ ε : ℝ, 0 < ε →
  ∃ m : ℕ, ∀ i ≥ m, ∀ j ≥ m, A.h1DistSq P (u i) (u j) < ε}

def sameLimit (u v : A.Approximation P) : Prop :=
  Tendsto (fun i => A.h1DistSq P (u.val i) (v.val i)) atTop (nhds 0)

def FormDomain := Quot (A.sameLimit P)

/-- Evaluate the continuous extension along representatives in the completion. -/
def formQ (u v : A.FormDomain P) : ℝ :=
  limUnder atTop (fun i : ℕ => A.smoothQ P ((Quot.out u).val i) ((Quot.out v).val i))

def stable : Prop := ∀ u, 0 ≤ A.formQ P u u

/-- The Gram matrix is strictly negative definite. This also rules out
linear dependence, so the tuple spans a negative space of dimension d. -/
def negativeFrame {d : ℕ} (u : Fin d → A.FormDomain P) : Prop :=
  ∀ c : Fin d → ℝ, c ≠ 0 →
    (∑ i, ∑ j, c i * c j * A.formQ P (u i) (u j)) < 0

/-- Supremum before the finiteness assertion of C04.03. -/
def morseIndex : ℕ∞ :=
  ⨆ (d : ℕ) (_ : ∃ u : Fin d → A.FormDomain P, A.negativeFrame P u), (d : ℕ∞)

end Hypersurface
end IndexGeometry.GEO12

namespace Specs.IndexGeometry.GEO12.Hypersurfaces
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Geometry
open _root_.IndexGeometry.GEO12.Hypersurface

def hypersurfaceType := (S N : Manifold) → RiemannianMetric N → Type
def hypersurfaceValue : hypersurfaceType := @Hypersurface
def normalDerivativeType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (x : S) → Tangent S x → Tangent N (A.F x)
def normalDerivativeValue : normalDerivativeType := @normalDerivative
def secondFundamentalType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (x : S) → Tangent S x → Tangent S x → ℝ
def secondFundamentalValue : secondFundamentalType := @secondFundamental
def meanCurvatureType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → S → ℝ
def meanCurvatureValue : meanCurvatureType := @meanCurvature
def minimalType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → Prop
def minimalValue : minimalType := @minimal
def squaredNormType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → S → ℝ
def squaredNormValue : squaredNormType := @squaredNorm
def potentialType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → S → ℝ
def potentialValue : potentialType := @potential
def jacobiType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (S → ℝ) → S → ℝ
def jacobiValue : jacobiType := @jacobi
def integrateType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → ChartPartition S → (S → ℝ) → ℝ
def integrateValue : integrateType := @integrate
def areaType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → ℝ
def areaValue : areaType := @area
def testFunctionsType := Manifold → Type
def testFunctionsValue : testFunctionsType := @Test
def smoothQType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → Test S → Test S → ℝ
def smoothQValue : smoothQType := @smoothQ
def h1DistSqType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → Test S → Test S → ℝ
def h1DistSqValue : h1DistSqType := @h1DistSq
def approximationType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → Type
def approximationValue : approximationType := @Approximation
def sameLimitType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → A.Approximation P → A.Approximation P → Prop
def sameLimitValue : sameLimitType := @sameLimit
def formDomainType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → Type
def formDomainValue : formDomainType := @FormDomain
def formQType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → A.FormDomain P → A.FormDomain P → ℝ
def formQValue : formQType := @formQ
def stableType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → Prop
def stableValue : stableType := @stable
def negativeFrameType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → {d : ℕ} → (Fin d → A.FormDomain P) → Prop
def negativeFrameValue : negativeFrameType := @negativeFrame
def morseIndexType := {S N : Manifold} → {g : RiemannianMetric N} → (A : Hypersurface S N g) → (P : ChartPartition S) → [CompactSpace S] → ℕ∞
def morseIndexValue : morseIndexType := @morseIndex
end Specs.IndexGeometry.GEO12.Hypersurfaces
