import MathGenome.Internal.FourierSobolev.Specs.P102.U4.BiLipschitzPullback
import MathGenome.Internal.FourierSobolev.Specs.P102.Trace.ExactTrace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Matrix.Normed
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Gauge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.WeakEmbedding
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.FaithfulUnitary

noncomputable section
open MeasureTheory TopologicalSpace P102.U4 P102.Sobolev
open scoped NNReal ENNReal ContDiff Matrix
namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
abbrev X := Space 4
abbrev I := Fin 4
abbrev Field (r : ℕ) (V : Type) := Fin r → Fin r → V
abbrev Coeff (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ) (k : ℕ) :=
  Field r (P102.U4.Sobolev ℂ Ω k p)
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r k : ℕ}

def value (a : Coeff Ω p r k) (x : X) : Mat r :=
  Matrix.of fun u v => sobolevUnderlying (a u v) x

def partialAt (a : Coeff Ω p r 1) (i : I) (x : X) : Mat r :=
  Matrix.of fun u v => sobolevDerivative (a u v) (firstIndex i) x

def strength (a : I → Coeff Ω p r 1) (i j : I) (x : X) : Mat r :=
  partialAt (a j) i x - partialAt (a i) j x +
    (value (a i) x * value (a j) x - value (a j) x * value (a i) x)

def Connection (G : StructureGroup r) (a : I → Coeff Ω p r 1) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i, value (a i) x ∈ G.lie

def GaugeMap (G : StructureGroup r) (g : Coeff Ω p r 2) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set X), value g x ∈ G.carrier

def Acts (a : I → Coeff Ω p r 1) (g : Coeff Ω p r 2) (b : I → Coeff Ω p r 1) : Prop :=
  ∀ᵐ x ∂volume.restrict (Ω : Set X), ∀ i,
    value (b i) x = (value g x)ᴴ * value (a i) x * value g x +
      (value g x)ᴴ * Matrix.of (fun u v =>
        sobolevDerivative (g u v) (⟨{i}, by simp⟩ : SobolevIndex 4 2) x)

def Test (Ω : Opens X) (G : StructureGroup r) (φ : X → Mat r) : Prop :=
  HasCompactSupport φ ∧ tsupport φ ⊆ (Ω : Set X) ∧
    (∀ x, φ x ∈ G.lie) ∧ ∀ u v, ContDiff ℝ ∞ (fun x => φ x u v)

def dTest (φ : X → Mat r) (i : I) (x : X) : Mat r :=
  Matrix.of fun u v => fderiv ℝ (fun y => φ y u v) x (EuclideanSpace.single i 1)

def covTest (a : I → Coeff Ω p r 1) (φ : X → Mat r) (i : I) (x : X) : Mat r :=
  dTest φ i x + (value (a i) x * φ x - φ x * value (a i) x)

/-- Coordinate metric, with inverse entries used in contractions. -/
abbrev MetricField := X → Matrix I I ℝ

def vanishes (Ω : Opens X) (f : X → ℝ) : Prop :=
  IntegrableOn f (Ω : Set X) ∧ (∫ x in (Ω : Set X), f x) = 0

def WeakCoulomb (G : StructureGroup r) (m : MetricField) (a : I → Coeff Ω p r 1) : Prop :=
  Connection G a ∧ ∀ φ, Test Ω G φ → vanishes Ω fun x =>
    Real.sqrt (m x).det * ∑ i, ∑ j, (m x)⁻¹ i j * G.inner (value (a i) x) (dTest φ j x)

def WeakYangMills (G : StructureGroup r) (m : MetricField) (a : I → Coeff Ω p r 1) : Prop :=
  Connection G a ∧ ∀ φ : I → X → Mat r, (∀ i, Test Ω G (φ i)) → vanishes Ω fun x =>
    Real.sqrt (m x).det / 2 * ∑ i, ∑ j, ∑ s, ∑ t,
      (m x)⁻¹ i s * (m x)⁻¹ j t * G.inner (strength a i j x)
        (covTest a (φ t) s x - covTest a (φ s) t x)
end IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces
def faithful : Prop := Specs.GeoEleven.D03.FaithfulUnitary.faithfulUnitaryType.{0,0}

def smoothCurvature : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 ≤ p → p < 4 → ∀ r : ℕ,
    ∃ F : (I → Coeff Ω p r 1) → I → I → Field r (DomainLp ℂ Ω p),
      ContDiff ℝ ∞ F ∧ ∀ a i j u v,
        (F a i j u v : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)]
          fun x => strength a i j x u v
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.Gauge
open scoped Manifold Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
/-- The equality is imposed on the differential image. The bilinear
extension on the rest of the matrix algebra need not be positive. -/
def faithfulPairing : Prop :=
  ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∃ n : ℕ, ∃ ρ : G →* Mat n,
      Function.Injective ρ ∧ (∀ g, Unitary (ρ g)) ∧
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Mat n) ∞ ρ ∧
      let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Mat n) ρ 1
      Function.Injective D ∧
      ∀ b : TangentSpace 𝓘(ℝ, E) (1 : G) →ₗ[ℝ] TangentSpace 𝓘(ℝ, E) (1 : G) →ₗ[ℝ] ℝ,
      ∃ B : Mat n →ₗ[ℝ] Mat n →ₗ[ℝ] ℝ, ∀ x y, B (D x) (D y) = b x y
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
def ConnectionType := {Ω : Opens X} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] → {r : ℕ} →
  StructureGroup r → (I → Coeff Ω p r 1) → Prop
def ConnectionValue : ConnectionType := @_root_.IndexGeometry.GEO12.GaugeSpaces.Connection
def GaugeMapType := {Ω : Opens X} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] → {r : ℕ} →
  StructureGroup r → Coeff Ω p r 2 → Prop
def GaugeMapValue : GaugeMapType := @_root_.IndexGeometry.GEO12.GaugeSpaces.GaugeMap
def ActsType := {Ω : Opens X} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] → {r : ℕ} →
  (I → Coeff Ω p r 1) → Coeff Ω p r 2 → (I → Coeff Ω p r 1) → Prop
def ActsValue : ActsType := @_root_.IndexGeometry.GEO12.GaugeSpaces.Acts
def WeakCoulombType := {Ω : Opens X} → {p : ℝ≥0∞} → [Fact (1 ≤ p)] → {r : ℕ} →
  StructureGroup r → MetricField → (I → Coeff Ω p r 1) → Prop
def WeakCoulombValue : WeakCoulombType := @_root_.IndexGeometry.GEO12.GaugeSpaces.WeakCoulomb
def WeakYangMillsType := WeakCoulombType
def WeakYangMillsValue : WeakYangMillsType := @_root_.IndexGeometry.GEO12.GaugeSpaces.WeakYangMills
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces
/-- Continuous representatives up to the boundary and continuous linear inclusion
in the essential supremum norm, for individual matrix entries. -/
def gaugeEmbedding : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∃ L : P102.U4.Sobolev ℂ Ω 2 p →L[ℂ] DomainLp ℂ Ω ⊤,
      Function.Injective L ∧ ∀ u,
      (L u : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)] sobolevUnderlying u ∧
      ∃ f : X → ℂ, ContinuousOn f (closure (Ω : Set X)) ∧
        sobolevUnderlying u =ᵐ[volume.restrict (Ω : Set X)] f ∧
        ∀ g : X → ℂ, ContinuousOn g (closure (Ω : Set X)) →
          sobolevUnderlying u =ᵐ[volume.restrict (Ω : Set X)] g →
          Set.EqOn g f (closure (Ω : Set X))

def gaugeMultiplication : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∃ B : P102.U4.Sobolev ℂ Ω 2 p →L[ℂ] P102.U4.Sobolev ℂ Ω 1 p →L[ℂ] P102.U4.Sobolev ℂ Ω 1 p,
      ∀ u v, sobolevUnderlying (B u v) =ᵐ[volume.restrict (Ω : Set X)]
        fun x => sobolevUnderlying u x * sobolevUnderlying v x

set_option synthInstance.maxSize 4096 in
def ambientAction : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 → ∀ r : ℕ,
    ∃ T : (I → Coeff Ω p r 1) × Coeff Ω p r 2 → (I → Coeff Ω p r 1),
      ContDiff ℝ ∞ T ∧ ∀ a g, Acts a g (T (a,g))
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces
/-- Scalar multiplication with the first weak jet of the product. -/
def secondOrderProduct : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    let V := P102.U4.Sobolev ℂ Ω 2 p
    let D := fun (u : V) (i : I) => sobolevDerivative u (⟨{i},by simp⟩ : SobolevIndex 4 2)
    let μ := volume.restrict (Ω : Set X)
    ∃ B : V →L[ℂ] V →L[ℂ] V, ∀ u v,
      (sobolevUnderlying (B u v) =ᵐ[μ] fun x => sobolevUnderlying u x * sobolevUnderlying v x) ∧
      ∀ i, D (B u v) i =ᵐ[μ] fun x =>
        D u i x * sobolevUnderlying v x + sobolevUnderlying u x * D v i x
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
set_option synthInstance.maxSize 4096 in
def gaugeComposition : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 → ∀ r : ℕ,
    ∃ M : Coeff Ω p r 2 × Coeff Ω p r 2 → Coeff Ω p r 2,
      ContDiff ℝ ∞ M ∧
      (∀ g h, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (M (g,h)) x = value g x * value h x) ∧
      ∀ (G : StructureGroup r) g h, GaugeMap G g → GaugeMap G h →
        GaugeMap G (M (g,h)) ∧ ∀ a b c, Acts a g b → Acts b h c → Acts a (M (g,h)) c
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
set_option synthInstance.maxSize 4096 in
def gaugeInverse : Prop :=
  ∀ (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℕ),
    ∃ J : Coeff Ω p r 2 → Coeff Ω p r 2,
      ContDiff ℝ ∞ J ∧ (∀ g, ∀ᵐ x ∂volume.restrict (Ω : Set X), value (J g) x = (value g x)ᴴ) ∧
      ∀ (G : StructureGroup r) g, GaugeMap G g →
        GaugeMap G (J g) ∧ ∀ᵐ x ∂volume.restrict (Ω : Set X),
          value (J g) x * value g x = 1 ∧ value g x * value (J g) x = 1
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
set_option synthInstance.maxSize 4096

def preserves : Prop :=
  ∀ {r : ℕ} {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] (G : StructureGroup r)
    (g : Coeff Ω p r 2) (a b : I → Coeff Ω p r 1),
    GaugeMap G g → Connection G a → Acts a g b → Connection G b

/-- Pointwise laws for the very same smooth ambient operations, restricted
to the Sobolev gauges and Lie-algebra valued connection forms. -/
def localGroupAction : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 → ∀ (r : ℕ) (G : StructureGroup r),
    let V := Coeff Ω p r 2
    let A := I → Coeff Ω p r 1
    let μ := volume.restrict (Ω : Set X)
    ∃ (one : V) (M : V × V → V) (J : V → V) (T : A × V → A),
      ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ T ∧
      (∀ᵐ x ∂μ, value one x = 1) ∧
      (∀ g h, ∀ᵐ x ∂μ, value (M (g,h)) x = value g x * value h x) ∧
      (∀ g, ∀ᵐ x ∂μ, value (J g) x = (value g x)ᴴ) ∧
      (∀ a g, Acts a g (T (a,g))) ∧
      GaugeMap G one ∧ (∀ a, T (a,one) = a) ∧
      (∀ g, M (one,g) = g ∧ M (g,one) = g) ∧
      (∀ g h k, M (M (g,h),k) = M (g,M (h,k))) ∧
      ∀ g, GaugeMap G g →
        GaugeMap G (J g) ∧ M (J g,g) = one ∧ M (g,J g) = one ∧
        (∀ a, Connection G a → Connection G (T (a,g))) ∧
        ∀ h, GaugeMap G h → GaugeMap G (M (g,h)) ∧ ∀ a, T (T (a,g),h) = T (a,M (g,h))
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.Gauge
open scoped Manifold Matrix.Norms.Operator
set_option backward.isDefEq.respectTransparency false in
/-- The invariant form is prescribed before choosing a representation.
Its matrix extension induces exactly that form under the differential. -/
def realize : Prop :=
  ∀ {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G] [LieGroup 𝓘(ℝ, E) ∞ G],
    ∀ b : E →ₗ[ℝ] E →ₗ[ℝ] ℝ,
    (∀ x y, b x y = b y x) → (∀ x, x ≠ 0 → 0 < b x x) →
    (∀ g : G, let Ad : E →L[ℝ] E :=
        mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (fun h : G => g * h * g⁻¹) 1
      ∀ x y, b (Ad x) (Ad y) = b x y) →
    ∃ n : ℕ, ∃ (H : StructureGroup n) (ρ : G →* Mat n),
      Function.Injective ρ ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Mat n) ∞ ρ ∧
      H.carrier = Set.range ρ ∧
      let D : E →L[ℝ] Mat n := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, Mat n) ρ 1
      Function.Injective D ∧ H.lie = LinearMap.range D.toLinearMap ∧
        ∀ x y, H.inner (D x) (D y) = b x y
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
open scoped Topology Matrix.Norms.Operator

def expLocalCriterion : Prop :=
  ∀ {r : ℕ} (G : StructureGroup r), ∀ᶠ x in 𝓝 (0 : Mat r),
    NormedSpace.exp x ∈ G.carrier ↔ x ∈ G.lie

set_option synthInstance.maxSize 4096 in
/-- The ambient local diffeomorphism restricts on a neighborhood of zero
to a chart for the group-valued Sobolev maps. -/
def exponentialChart : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 → ∀ (r : ℕ) (G : StructureGroup r),
    let V := Coeff Ω p r 2
    let μ := volume.restrict (Ω : Set X)
    ∃ E : OpenPartialHomeomorph V V, (0 : V) ∈ E.source ∧
      (∀ᵐ x ∂μ, value (E 0) x = 1) ∧ ContDiff ℝ ∞ E ∧
      (∀ᶠ y in 𝓝 (E 0), ContDiffAt ℝ ∞ E.symm y) ∧
      (∀ v, ∀ᵐ x ∂μ, value (E v) x = NormedSpace.exp (value v x)) ∧
      ∀ᶠ v in 𝓝 (0 : V), GaugeMap G (E v) ↔ ∀ᵐ x ∂μ, value v x ∈ G.lie
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces P102.Trace.Ordinary P102.Trace.Exact
set_option synthInstance.maxSize 4096 in
/-- Realize the fractional trace space as a complemented subspace via a
bounded linear lifting. A bulk contraction N may precede restriction. -/
def traceAction : Prop :=
  ∀ (e : GraphPieces.Ambient 3 ≃ₗᵢ[ℝ] X) (Ω : Opens X),
    P102.Sobolev.Geometry.IsLipschitzOpen (Extension.geometricOpen e Ω : Set (GraphPieces.Ambient 3)) →
    ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 → ∀ r : ℕ,
    let W := P102.U4.Sobolev ℂ Ω 1 p
    let D := BoundaryData ℂ Ω (1 - 1 / (p : ℝ≥0∞).toReal) p
    let A := I → Coeff Ω p r 1
    let V := Coeff Ω p r 2
    ∃ (T : W →L[ℂ] BoundaryLp ℂ Ω p) (P : W →L[ℂ] W) (C K : ℝ)
      (F : A × V → A), IsTrace T ∧ 0 ≤ C ∧ 0 ≤ K ∧
      (∀ u, ∃ g : D, g.val = T u ∧ dataNorm g ≤ C * ‖u‖ ∧ ‖P u‖ ≤ K * dataNorm g) ∧
      (∀ g : D, ∃ u, T u = g.val) ∧
      (∀ u, T (P u) = T u ∧ P (P u) = P u) ∧
      (∀ u v, P u = P v ↔ T u = T v) ∧
      ContDiff ℝ ∞ F ∧ (∀ a g, Acts a g (F (a,g))) ∧
      ∀ N : A →L[ℝ] W, ContDiff ℝ ∞ (fun z => P (N (F z))) ∧
        ContDiff ℝ ∞ (fun z => T (N (F z)))
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {G : StructureGroup r}

/-- Coordinates on a piece of a double intersection. The map c takes
coordinates in the second patch to coordinates in the first, and t is
the transition from the second frame to the first in second coordinates. -/
structure Overlap (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (G : StructureGroup r) where
  U : Opens X
  V : Opens X
  subU : U ≤ Ω
  subV : V ≤ Ω
  L : ℝ≥0
  K : ℝ≥0
  c : BiLipschitzChart U V L K
  t : Coeff V p r 1
  group : ∀ᵐ x ∂volume.restrict (V : Set X), value t x ∈ G.carrier

namespace Overlap
variable (d : Overlap Ω p G)
def intertwines (g h : Coeff Ω p r 2) : Prop :=
  ∀ᵐ x ∂volume.restrict (d.V : Set X),
    value g (d.c.toFun x) * value d.t x = value d.t x * value h x

def pull (a : I → X → Mat r) (j : I) (x : X) : Mat r :=
  ∑ i, (chartDerivative d.c x (coordinateVector 4 j) i) • a i (d.c.toFun x)

def compatible (a b : I → Coeff Ω p r 1) : Prop :=
  ∀ᵐ x ∂volume.restrict (d.V : Set X), ∀ j,
    value (b j) x = (value d.t x)ᴴ * d.pull (fun i => value (a i)) j x * value d.t x +
      (value d.t x)ᴴ * partialAt d.t j x
end Overlap
end IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
def overlapAction : Prop :=
  ∀ {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {G : StructureGroup r}
    (d : Overlap Ω p G) (a b a' b' : I → Coeff Ω p r 1) (g h : Coeff Ω p r 2),
    GaugeMap G g → GaugeMap G h → d.intertwines g h → d.compatible a b →
    Acts a g a' → Acts b h b' → d.compatible a' b'
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace IndexGeometry.GEO12.GaugeSpaces
open Gauge
open scoped Topology Matrix.Norms.Operator
set_option synthInstance.maxSize 4096
variable {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ} {G : StructureGroup r}
  (D : Fin n → Fin n → Set (Overlap Ω p G))

def Gauges (g : Fin n → Coeff Ω p r 2) : Prop :=
  (∀ i, GaugeMap G (g i)) ∧ ∀ i j, ∀ d ∈ D i j, d.intertwines (g i) (g j)

def Connections (a : Fin n → I → Coeff Ω p r 1) : Prop :=
  (∀ i, Connection G (a i)) ∧ ∀ i j, ∀ d ∈ D i j, d.compatible (a i) (a j)

/-- Smooth extensions of multiplication, inversion and the right action,
with the group and action laws on the compatible families. -/
def SmoothAction : Prop :=
  let V := Fin n → Coeff Ω p r 2
  let A := Fin n → I → Coeff Ω p r 1
  let μ := volume.restrict (Ω : Set X)
  ∃ (one : V) (M : V × V → V) (J : V → V) (T : A × V → A),
    ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ J ∧ ContDiff ℝ ∞ T ∧
    (∀ i, ∀ᵐ x ∂μ, value (one i) x = 1) ∧
    (∀ g h i, ∀ᵐ x ∂μ, value (M (g,h) i) x = value (g i) x * value (h i) x) ∧
    (∀ g i, ∀ᵐ x ∂μ, value (J g i) x = (value (g i) x)ᴴ) ∧
    (∀ a g i, Acts (a i) (g i) (T (a,g) i)) ∧
    Gauges D one ∧ (∀ a, T (a,one) = a) ∧
    (∀ g, M (one,g) = g ∧ M (g,one) = g) ∧
    (∀ g h k, M (M (g,h),k) = M (g,M (h,k))) ∧
    ∀ g, Gauges D g →
      Gauges D (J g) ∧ M (J g,g) = one ∧ M (g,J g) = one ∧
      (∀ a, Connections D a → Connections D (T (a,g))) ∧
      ∀ h, Gauges D h → Gauges D (M (g,h)) ∧ ∀ a, T (T (a,g),h) = T (a,M (g,h))

/-- Exponentiation and its smooth local inverse on the ambient space.
The two neighborhood equivalences restrict the maps to compatible gauges
and their closed real linear model. -/
def SmoothChart : Prop :=
  let V := Fin n → Coeff Ω p r 2
  let μ := volume.restrict (Ω : Set X)
  IsClosed {g | Gauges D g} ∧
  ∃ (S : Submodule ℝ V) (E L : V → V),
    IsClosed (S : Set V) ∧
    (∀ v, v ∈ S ↔ (∀ i, ∀ᵐ x ∂μ, value (v i) x ∈ G.lie) ∧
      ∀ i j, ∀ d ∈ D i j, d.intertwines (v i) (v j)) ∧
    ContDiff ℝ ∞ E ∧ (∀ᶠ g in 𝓝 (E 0), ContDiffAt ℝ ∞ L g) ∧
    (∀ i, ∀ᵐ x ∂μ, value (E 0 i) x = 1) ∧
    (∀ v i, ∀ᵐ x ∂μ, value (E v i) x = NormedSpace.exp (value (v i) x)) ∧
    (∀ᶠ v in 𝓝 (0 : V), L (E v) = v ∧ (Gauges D (E v) ↔ v ∈ S)) ∧
    (∀ᶠ g in 𝓝 (E 0), E (L g) = g ∧ (L g ∈ S ↔ Gauges D g))

def FamilyCurvature (Ω : Opens X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (r n : ℕ) : Prop :=
  ∃ F : (Fin n → I → Coeff Ω p r 1) → Fin n → I → I → Field r (DomainLp ℂ Ω p),
    ContDiff ℝ ∞ F ∧ ∀ a k i j u v, (F a k i j u v : X → ℂ) =ᵐ[volume.restrict (Ω : Set X)]
      fun x => strength (a k) i j x u v
end IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
open scoped Manifold
set_option synthInstance.maxSize 4096
def ballModel : Prop :=
  ∀ (c : X) (R : ℝ), 0 < R → ∀ (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    ∀ (r n : ℕ) (G : StructureGroup r),
    let Ω : Opens X := ⟨Metric.ball c R, Metric.isOpen_ball⟩
    ∀ D : Fin n → Fin n → Set (Overlap Ω p G),
      SmoothAction D ∧ SmoothChart D ∧ FamilyCurvature Ω p r n

/-- A finite smooth presentation of the given principal bundle. All the
overlap pieces use the given transitions, with their true first derivatives. -/
def bundleModel : Prop :=
  ∀ {M : Manifold}, Closed M → M.dim = 4 → ∀ {r : ℕ} {G : StructureGroup r}
    (B : Principal M G) (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))], 2 < p → p < 4 →
    let Ω : Opens X := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (n : ℕ) (frame : Fin n → M) (f : Fin n → X → M) (c : Fin n → M → X)
      (D : Fin n → Fin n → Set (Overlap Ω p G)),
      (∀ i, ∃ (U : Set X) (W : Set M), IsOpen U ∧ IsOpen W ∧ Metric.closedBall 0 1 ⊆ U ∧
        W ⊆ B.patch (frame i) ∧ Set.MapsTo (f i) U W ∧ Set.MapsTo (c i) W U ∧
        Set.LeftInvOn (c i) (f i) U ∧ Set.RightInvOn (c i) (f i) W ∧
        ContMDiffOn 𝓘(ℝ,X) M.model ∞ (f i) U ∧ ContMDiffOn M.model 𝓘(ℝ,X) ∞ (c i) W) ∧
      (∀ i, IsOpen (f i '' (Ω : Set X))) ∧ (∀ x : M, ∃ i, x ∈ f i '' (Ω : Set X)) ∧
      (∀ i j, (D i j).Countable ∧
        (∀ x, x ∈ (Ω : Set X) ∩ f j ⁻¹' (f i '' (Ω : Set X)) ↔ ∃ d ∈ D i j, x ∈ d.V) ∧
        ∀ d ∈ D i j, Set.EqOn d.c.toFun (c i ∘ f j) d.V ∧
          ∀ᵐ x ∂volume.restrict (d.V : Set X),
            value d.t x = B.t (frame i) (frame j) (f j x) ∧
            ∀ k u v, partialAt d.t k x u v =
              fderiv ℝ (fun y => B.t (frame i) (frame j) (f j y) u v) x (coordinateVector 4 k)) ∧
      (∀ A, PrincipalConnection B A →
        ∃ a : Fin n → I → Coeff Ω p r 1, Connections D a ∧ ∀ i k,
          ∀ᵐ x ∂volume.restrict (Ω : Set X),
            value (a i k) x = part (A (frame i)) (f i x)
              (mfderiv 𝓘(ℝ,X) M.model (f i) x (coordinateVector 4 k))) ∧
      (∀ a, Connections D a → ∀ i j, ∀ d ∈ D i j, ∀ u v : I,
        ∀ᵐ x ∂volume.restrict (d.V : Set X),
          strength (a j) u v x = (value d.t x)ᴴ *
            (∑ k, ∑ l, (chartDerivative d.c x (coordinateVector 4 u) k *
              chartDerivative d.c x (coordinateVector 4 v) l) •
                strength (a i) k l (d.c.toFun x)) * value d.t x) ∧
      SmoothAction D ∧ SmoothChart D ∧ FamilyCurvature Ω p r n
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces _root_.IndexGeometry.GEO12.Gauge
set_option synthInstance.maxSize 4096

def connectionModel : Prop :=
  ∀ {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r n : ℕ} {G : StructureGroup r}
    (D : Fin n → Fin n → Set (Overlap Ω p G)),
    IsClosed {a | Connections D a} ∧
    ∀ a b c : Fin n → I → Coeff Ω p r 1, ∀ s : ℝ,
      Connections D a → Connections D b → Connections D c → Connections D (s • (a-b) + c)

def strengthLie : Prop :=
  ∀ {Ω : Opens X} {p : ℝ≥0∞} [Fact (1 ≤ p)] {r : ℕ} {G : StructureGroup r}
    {a : I → Coeff Ω p r 1}, Connection G a → ∀ i j : I,
    ∀ᵐ x ∂volume.restrict (Ω : Set X), strength a i j x ∈ G.lie

def ballInclusion : Prop :=
  ∀ (c : X) (R : ℝ), 0 < R → ∀ (p : ℝ≥0)
    [Fact (1 ≤ (p : ℝ≥0∞))] [Fact (1 ≤ ((2*p : ℝ≥0) : ℝ≥0∞))], 2 ≤ p → p < 4 →
    HasSobolevInclusion ℂ (⟨Metric.ball c R, Metric.isOpen_ball⟩ : Opens X) p (2*p : ℝ≥0)
end Specs.IndexGeometry.GEO12.GaugeSpaces

namespace Specs.IndexGeometry.GEO12.GaugeSpaces
open _root_.IndexGeometry.GEO12.GaugeSpaces
set_option synthInstance.maxSize 4096
/-- For the trace of a normal component, contract in the bulk by a smooth
extension of the normal. This works for every smooth coefficient field
on a neighborhood of the closed ball. -/
def contraction : Prop :=
  ∀ {r : ℕ} (c : X) (R : ℝ), 0 < R → ∀ (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))],
    2 < q → q < 4 → ∀ (j k : Fin r) (U : Opens X), Metric.closedBall c R ⊆ U →
    ∀ ν : I → X → ℂ, (∀ i, ContDiffOn ℝ ∞ (ν i) (U : Set X)) →
    let V : Opens X := ⟨Metric.ball c R,Metric.isOpen_ball⟩
    ∃ N : (I → Coeff V q r 1) →L[ℝ] P102.U4.Sobolev ℂ V 1 q,
      ∀ a, ∀ᵐ x ∂volume.restrict (V : Set X),
        sobolevUnderlying (N a) x = ∑ i, ν i x * value (a i) x j k
end Specs.IndexGeometry.GEO12.GaugeSpaces
