import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Manifolds
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.ProdL2
import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.Fredholm

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
open scoped InnerProductSpace
variable {G : Type} [Group G]
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

abbrev Action (G E : Type) [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  G →* (E ≃ₗᵢ[ℂ] E)

def Intertwines (A : Action G E) (B : Action G F) (T : E →L[ℂ] F) : Prop :=
  ∀ g x, T (A g x) = B g (T x)

def weight (a : E ≃ₗᵢ[ℂ] E) (z : ℂ) : Submodule ℂ E :=
  (a.toContinuousLinearEquiv.toContinuousLinearMap - z • ContinuousLinearMap.id ℂ E).ker

instance weightComplete (a : E ≃ₗᵢ[ℂ] E) (z : ℂ) : CompleteSpace (weight a z) :=
  (ContinuousLinearMap.isClosed_ker _).completeSpace_coe

def multiplicity (T : E →L[ℂ] F) (a : E ≃ₗᵢ[ℂ] E) (z : ℂ) : ℤ :=
  Module.finrank ℂ (T.comp (weight a z).subtypeL).ker

def index (A : Action G E) (B : Action G F) (T : E →L[ℂ] F) (_ : IsFredholm T)
    (_ : Intertwines A B T) : G → ℂ → ℤ :=
  fun g z => multiplicity T (A g) z - multiplicity T.adjoint (B g) z

def pathInvariant : Prop :=
  ∀ (A : Action G E) (B : Action G F) {X : Type} [TopologicalSpace X] [PreconnectedSpace X]
    (T : X → E →L[ℂ] F), Continuous T → ∀ (h : ∀ x, IsFredholm (T x))
    (e : ∀ x, Intertwines A B (T x)) (x y : X),
    index A B (T x) (h x) (e x) = index A B (T y) (h y) (e y)

def compactInvariant : Prop :=
  ∀ (A : Action G E) (B : Action G F) (T K : E →L[ℂ] F)
    (h : IsFredholm T) (e : Intertwines A B T), Intertwines A B K →
    ExpandedFA.Compactness.IsCompactLinearMap K.toLinearMap →
    ∃ (h' : IsFredholm (T + K)) (e' : Intertwines A B (T + K)),
      index A B (T + K) h' e' = index A B T h e

def restriction : Prop :=
  ∀ (A : Action G E) (B : Action G F) (T : E →L[ℂ] F)
    (h : IsFredholm T) (e : Intertwines A B T) (H : Type) [Group H] (i : H →* G),
    ∃ e', index (A.comp i) (B.comp i) T h e' = index A B T h e ∘ i


variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

def sumAction (A : Action G E) (C : Action G H) : Action G (WithLp 2 (E × H)) where
  toFun g := LinearIsometryEquiv.withLpProdCongr 2 (A g) (C g)
  map_one' := by rw [map_one, map_one]; rfl
  map_mul' g h := by rw [map_mul, map_mul]; rfl

def sumMap (T : E →L[ℂ] F) (S : H →L[ℂ] K) :
    WithLp 2 (E × H) →L[ℂ] WithLp 2 (F × K) :=
  (WithLp.prodContinuousLinearEquiv 2 ℂ F K).symm.toContinuousLinearMap.comp
    ((T.prodMap S).comp (WithLp.prodContinuousLinearEquiv 2 ℂ E H).toContinuousLinearMap)

def additive : Prop :=
  ∀ (A : Action G E) (B : Action G F) (C : Action G H) (D : Action G K)
    (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (et : Intertwines A B T) (es : Intertwines C D S),
    ∃ h e, index (sumAction A C) (sumAction B D) (sumMap T S) h e =
      index A B T ht et + index C D S hs es

open ContinuousLinearMap hiding IsFredholm in
lemma Intertwines.adjoint {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (h : Intertwines A B T) : Intertwines B A T.adjoint := by
  intro g y
  apply ext_inner_right ℂ
  intro x
  obtain ⟨w,rfl⟩ := (A g).surjective x
  rw [adjoint_inner_left, h, (B g).inner_map_map, (A g).inner_map_map, adjoint_inner_left]

def kernelRep {A : Action G E} {B : Action G F} {T : E →L[ℂ] F}
    (h : Intertwines A B T) : Representation ℂ G T.ker where
  toFun g := (A g).toLinearEquiv.toLinearMap.restrict (p := T.ker) (q := T.ker) (by
    intro x hx
    change T x = 0 at hx
    change T (A g x) = 0
    rw [h, hx, map_zero])
  map_one' := by ext x; simp
  map_mul' g k := by ext x; simp

def characterFormula : Prop :=
  ∀ (A : Action G E) (B : Action G F) (T : E →L[ℂ] F) (hf : IsFredholm T)
    (h : Intertwines A B T) (g : G),
    (∑ᶠ z : ℂ, (index A B T hf h g z : ℂ) * z) =
      LinearMap.trace ℂ T.ker (kernelRep h g) -
      LinearMap.trace ℂ T.adjoint.ker (kernelRep h.adjoint g)

open MeasureTheory

def orbit (A : Action G E) (B : Action G F) (T : E →L[ℂ] F) (g : G) : E →L[ℂ] F :=
  (B g).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (T.comp (A g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap)

def averaging : Prop :=
  ∀ [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    (A : Action G E) (B : Action G F) (T : E →L[ℂ] F), Continuous (orbit A B T) →
    let P := ∫ g, orbit A B T g ∂μ
    Intertwines A B P ∧
      (∀ W : Submodule ℂ (E →L[ℂ] F), IsClosed (W : Set (E →L[ℂ] F)) →
        (∀ g, orbit A B T g - T ∈ W) → P - T ∈ W) ∧
      ((∀ g, ExpandedFA.Compactness.IsCompactLinearMap (orbit A B T g - T).toLinearMap) →
        ExpandedFA.Compactness.IsCompactLinearMap (P - T).toLinearMap ∧
        (IsFredholm T → IsFredholm P))

/-- Operator-level cutoff transfer, in the form of the two exterior
defect conditions used in D01.02. -/
def transfer : Prop :=
  ∀ (A : Action G E) (B : Action G F) (C : Action G H) (D : Action G K)
    (T : E →L[ℂ] F) (S : H →L[ℂ] K) (ht : IsFredholm T) (hs : IsFredholm S)
    (et : Intertwines A B T) (es : Intertwines C D S)
    (a : E →L[ℂ] H) (b : H →L[ℂ] E) (c : F →L[ℂ] K) (d : K →L[ℂ] F),
    Intertwines A C a → Intertwines C A b → Intertwines B D c → Intertwines D B d →
    S.comp a = c.comp T → T.comp b = d.comp S →
    (∀ x, T x = 0 → b (a x) = x) → (∀ y, S y = 0 → a (b y) = y) →
    (∀ x, x - d (c x) ∈ T.range) → (∀ y, y - c (d y) ∈ S.range) →
    index A B T ht et = index C D S hs es

def pathInvariantSpec : Prop :=
  ∀ (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F],
    pathInvariant (G := G) (E := E) (F := F)

def compactInvariantSpec : Prop :=
  ∀ (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F],
    compactInvariant (G := G) (E := E) (F := F)

def restrictionSpec : Prop :=
  ∀ (G E F : Type) [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F],
    restriction (G := G) (E := E) (F := F)

def additiveSpec : Prop :=
  ∀ {G : Type} [Group G] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    additive (G := G) (E := E) (F := F) (H := H) (K := K)

def characterFormulaSpec : Prop :=
  ∀ {G : Type} [Group G] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F],
    characterFormula (G := G) (E := E) (F := F)

def averagingSpec : Prop :=
  ∀ {G : Type} [Group G] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F],
    averaging (G := G) (E := E) (F := F)

def transferSpec : Prop :=
  ∀ {G : Type} [Group G] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    transfer (G := G) (E := E) (F := F) (H := H) (K := K)

end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open scoped _root_.Manifold ContDiff
open Set

/-- Smooth cutoff for a compact subset of an invariant open set.
The compact subset itself need not be invariant. -/
def cutoffSpec : Prop :=
  ∀ {D H G V L M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace L] (J : ModelWithCorners ℝ V L) [TopologicalSpace M]
    [ChartedSpace L M] [IsManifold J ∞ M] [BoundarylessManifold J M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MulAction G M] [ContMDiffSMul I J ∞ G M]
    (K U : Set M), IsCompact K → IsOpen U → K ⊆ U → (∀ g : G, ∀ x ∈ U, g • x ∈ U) →
    ∃ (χ : M → ℝ) (C : Set M), ContMDiff J 𝓘(ℝ,ℝ) ∞ χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ (g : G) x, χ (g • x) = χ x) ∧
      K ⊆ interior {x | χ x = 1} ∧ IsCompact C ∧ C ⊆ U ∧
      (∀ g : G, ∀ x ∈ C, g • x ∈ C) ∧ (∀ x ∉ C, χ x = 0)
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Set Topology Filter

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A finite separation of the two variables in the translation kernel. -/
def Separated (f : C(G,ℝ)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a b : ι → C(G,ℝ)),
    ∀ g h, f (g * h) = ∑ i, a i g * b i h

/-- Finite orbit approximants for strongly continuous Banach representations.
The same convolution formula can be evaluated in bundle coordinates. -/
def approximationSpec : Prop :=
  ∀ {G E ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : G →* (E →L[ℂ] E)) (x : E), Continuous (fun g => R g x) →
    ∀ ε : ℝ, 0 < ε → ∃ p : C(G,ℝ), Separated p ∧ (∀ g, 0 ≤ p g) ∧
      (∫ g, p g ∂ν) = 1 ∧
      let y := ∫ g, p g • R g x ∂ν
      ‖y - x‖ < ε ∧ ∃ P : Submodule ℂ E, FiniteDimensional ℂ P ∧ y ∈ P ∧
        ∀ g, ∀ u ∈ P, R g u ∈ P
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open Set
open scoped _root_.Manifold ContDiff

/-- Projected bundle in a finite trivialization. A(g,x) transports from
g⁻¹ x to x after projection. The cocycle includes the idempotent A(1,x). -/
def generatorsSpec : Prop :=
  ∀ {D H G V L M F ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace L] (J : ModelWithCorners ℝ V L) [TopologicalSpace M]
    [ChartedSpace L M] [IsManifold J ∞ M] [BoundarylessManifold J M]
    [MulAction G M] [ContMDiffSMul I J ∞ G M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (A : G × M → F →L[ℂ] F), ContMDiff (I.prod J) 𝓘(ℝ,F →L[ℂ] F) ∞ A →
    (∀ g h x v, A (g,x) (A (h,g⁻¹ • x) v) = A (g*h,x) v) →
    ∀ K : Set M, IsCompact K → ∀ ε : ℝ, 0 < ε →
    ∃ (B : M → F →L[ℂ] F) (P : Submodule ℂ (M → F)),
      ContMDiff J 𝓘(ℝ,F →L[ℂ] F) ∞ B ∧ (∀ x ∈ K, ‖B x - A (1,x)‖ < ε) ∧
      FiniteDimensional ℂ P ∧ (∀ v, (fun x => B x v) ∈ P) ∧
      (∀ s ∈ P, ContMDiff J 𝓘(ℝ,F) ∞ s ∧ ∀ x, A (1,x) (s x) = s x) ∧
      (∀ g, ∀ s ∈ P, (fun x => A (g,x) (s (g⁻¹ • x))) ∈ P) ∧
      ∀ x ∈ K, ∀ w, A (1,x) w = w → ∃ v, B x v = w
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open Set
open scoped _root_.Manifold ContDiff

/-- Projected bundle in a finite trivialization. A(g,x) transports from
g⁻¹ x to x after projection. The cocycle includes the idempotent A(1,x). -/
def splittingSpec : Prop :=
  ∀ {D H G V L M F ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G]
    [Group G] [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G]
    [Fintype ι] (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace L] (J : ModelWithCorners ℝ V L) [TopologicalSpace M]
    [ChartedSpace L M] [IsManifold J ∞ M] [BoundarylessManifold J M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [MulAction G M] [ContMDiffSMul I J ∞ G M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (A : G × M → F →L[ℂ] F), ContMDiff (I.prod J) 𝓘(ℝ,F →L[ℂ] F) ∞ A →
    (∀ g h x v, A (g,x) (A (h,g⁻¹ • x) v) = A (g*h,x) v) →
    ∀ K : Set M, IsCompact K →
    ∃ (P : Submodule ℂ (M → F)) (j : M → F →ₗ[ℂ] (M → F)) (U : Set M),
      FiniteDimensional ℂ P ∧
      (∀ s ∈ P, ContMDiff J 𝓘(ℝ,F) ∞ s ∧ ∀ x, A (1,x) (s x) = s x) ∧
      (∀ g, ∀ s ∈ P, (fun x => A (g,x) (s (g⁻¹ • x))) ∈ P) ∧
      (∀ x v, j x v ∈ P) ∧ (∀ v y, ContMDiff J 𝓘(ℝ,F) ∞ (fun x => j x v y)) ∧
      (∀ g x v y, j x (A (g,x) v) y = A (g,y) (j (g⁻¹ • x) v (g⁻¹ • y))) ∧
      IsOpen U ∧ K ⊆ U ∧ (∀ g : G, ∀ x ∈ U, g • x ∈ U) ∧
      ∀ x ∈ U, ∀ v, j x v x = A (1,x) v
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory
/-- Haar projection on bounded operators for jointly continuous unitary actions.
The integral is taken after evaluation on a vector. -/
def strongAverageSpec : Prop :=
  ∀ {G E F : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : Action G E) (B : Action G F),
    Continuous (fun p : G × E => A p.1 p.2) →
    Continuous (fun p : G × F => B p.1 p.2) →
    ∃ R : (E →L[ℂ] F) →L[ℂ] (E →L[ℂ] F), ‖R‖ ≤ 1 ∧
    ∀ T, (∀ x, R T x = ∫ g, orbit A B T g x ∂ν) ∧ Intertwines A B (R T) ∧
      (Intertwines A B T → R T = T) ∧
      ((∀ g, ExpandedFA.Compactness.IsCompactLinearMap (orbit A B T g - T).toLinearMap) →
        ExpandedFA.Compactness.IsCompactLinearMap (R T - T).toLinearMap ∧
        (IsFredholm T → IsFredholm (R T)))

/-- A continuous family of lifts with invariant class modulo compact
operators admits continuous equivariant lifts. Endpoint choices can be
prescribed up to compact error without affecting the index. -/
def liftPathSpec : Prop :=
  ∀ {G E F X : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [TopologicalSpace X] [PreconnectedSpace X]
    (A : Action G E) (B : Action G F),
    Continuous (fun p : G × E => A p.1 p.2) →
    Continuous (fun p : G × F => B p.1 p.2) →
    ∀ T : X → E →L[ℂ] F, Continuous T → (∀ x, IsFredholm (T x)) →
    (∀ x g, ExpandedFA.Compactness.IsCompactLinearMap (orbit A B (T x) g - T x).toLinearMap) →
    ∃ S : X → E →L[ℂ] F, Continuous S ∧
      (∀ x, IsFredholm (S x) ∧ Intertwines A B (S x) ∧
        ExpandedFA.Compactness.IsCompactLinearMap (S x - T x).toLinearMap) ∧
      ∀ x y (U V : E →L[ℂ] F) (hu : IsFredholm U) (hv : IsFredholm V)
        (eu : Intertwines A B U) (ev : Intertwines A B V),
        ExpandedFA.Compactness.IsCompactLinearMap (U - T x).toLinearMap →
        ExpandedFA.Compactness.IsCompactLinearMap (V - T y).toLinearMap →
        index A B U hu eu = index A B V hv ev
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open Filter Topology Set
open scoped _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M]

/-- Transport from the fiber at g⁻¹x to that at x. The action identities
are tested on arbitrary fields to avoid dependent casts. -/
structure BundleAction (I : ModelWithCorners ℝ D H) (E : SmoothBundle M ℂ) where
  act : ∀ g : G, ∀ x : M, E.fiber (g⁻¹ • x) →ₗ[ℂ] E.fiber x
  unit : ∀ (s : ∀ x, E.fiber x) x, act 1 x (s _) = s x
  mul : ∀ (s : ∀ x, E.fiber x) (g h : G) x,
    act g x (act h _ (s _)) = act (g*h) x (s _)
  regular : ∀ a b v (g : G) x, x ∈ E.patch a → g⁻¹ • x ∈ E.patch b →
    ContMDiffAt (I.prod M.model) 𝓘(ℝ,Fin E.rank → ℂ) ∞
      (fun p : G × M => E.coord a p.2
        (act p.1 p.2 ((E.coord b _).symm v))) (g,x)

structure Presentation {I : ModelWithCorners ℝ D H} {E : SmoothBundle M ℂ}
    (a : BundleAction (G := G) I E) (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F] where
  i : ∀ x, E.fiber x →ₗ[ℂ] F
  r : ∀ x, F →ₗ[ℂ] E.fiber x
  left : ∀ x v, r x (i x v) = v
  embed : ∀ b v x, x ∈ E.patch b → ContMDiffAt M.model 𝓘(ℝ,F) ∞
    (fun y => i y ((E.coord b y).symm v)) x
  retract : ∀ b v x, x ∈ E.patch b → ContMDiffAt M.model 𝓘(ℝ,Fin E.rank → ℂ) ∞
    (fun y => E.coord b y (r y v)) x
  smooth : ∀ v, ContMDiff (I.prod M.model) 𝓘(ℝ,F) ∞
    (fun p : G × M => i p.2 (a.act p.1 p.2 (r _ v)))

/-- An equivariant direct summand of a constant smooth representation bundle. -/
def bundleSpec : Prop :=
  ∀ {D H G ι : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [Fintype ι]
    (ρ : G → Matrix ι ι ℝ), (∀ i j, Continuous (fun g => ρ g i j)) →
    (∀ g h, ρ (g*h) = ρ g * ρ h) → Function.Injective ρ →
    ∀ {M : Manifold}, Closed M → ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    (E : SmoothBundle M ℂ) (a : BundleAction (G := G) I E),
    ∃ (n : ℕ) (R : Representation ℂ G (Fin n → ℂ))
      (i : ∀ x, E.fiber x →ₗ[ℂ] (Fin n → ℂ)) (r : ∀ x, (Fin n → ℂ) →ₗ[ℂ] E.fiber x),
      (∀ x v, r x (i x v) = v) ∧
      (∀ g x v, i x (a.act g x v) = R g (i (g⁻¹ • x) v)) ∧
      (∀ g x v, r x (R g v) = a.act g x (r (g⁻¹ • x) v)) ∧
      (∀ v, ContMDiff I 𝓘(ℝ,Fin n → ℂ) ∞ (fun g => R g v)) ∧
      (∀ b v x, x ∈ E.patch b → ContMDiffAt M.model 𝓘(ℝ,Fin n → ℂ) ∞
        (fun y => i y ((E.coord b y).symm v)) x) ∧
      (∀ b v x, x ∈ E.patch b → ContMDiffAt M.model 𝓘(ℝ,Fin E.rank → ℂ) ∞
        (fun y => E.coord b y (r y v)) x)
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace

/-- An equivalent Hilbert realization of a continuous action. -/
structure UnitaryModel {G E : Type} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] (R : G →* (E →L[ℂ] E)) where
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  e : E ≃L[ℂ] V
  u : Action G V
  continuous : Continuous (fun p : G × V => u p.1 p.2)
  eq : ∀ g x, u g (e x) = e (R g x)

attribute [instance] UnitaryModel.group UnitaryModel.ip UnitaryModel.complete

def unitarizeSpec : Prop :=
  ∀ {G E : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (R : G →* (E →L[ℂ] E)), Continuous (fun p : G × E => R p.1 p.2) →
    Nonempty (UnitaryModel R)
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ D H}
    {E : SmoothBundle M ℂ}

/-- Hilbert completion of smooth sections with a continuous unitary lift. -/
structure SectionModel (a : BundleAction (G := G) I E) where
  V : Type
  [group : NormedAddCommGroup V]
  [ip : InnerProductSpace ℂ V]
  [complete : CompleteSpace V]
  inc : E.sections →ₗ[ℂ] V
  inj : Function.Injective inc
  dense : DenseRange inc
  u : Action G V
  continuous : Continuous (fun p : G × V => u p.1 p.2)
  carries : ∀ g s, ∃ t : E.sections, (∀ x, t.val x = a.act g x (s.val _)) ∧
    u g (inc s) = inc t

attribute [instance] SectionModel.group SectionModel.ip SectionModel.complete

def completionSpec : Prop :=
  ∀ {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    (I : ModelWithCorners ℝ D H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [ν.IsHaarMeasure]
    [IsProbabilityMeasure ν] [ν.InnerRegularCompactLTTop]
    {M : Manifold}, Closed M → ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (E : SmoothBundle M ℂ) (a : BundleAction (G := G) I E),
    ∃ (X : SectionModel a) (n : ℕ) (i : ∀ x, E.fiber x →ₗ[ℂ] EuclideanSpace ℂ (Fin n)),
      (∀ x, Function.Injective (i x)) ∧
      (∀ b v x, x ∈ E.patch b → ContMDiffAt M.model 𝓘(ℝ,EuclideanSpace ℂ (Fin n)) ∞
        (fun y => i y ((E.coord b y).symm v)) x) ∧
      ∀ s t : E.sections, ⟪X.inc s, X.inc t⟫_ℂ =
        ∫ g, ∫ x, ⟪i x (a.act g⁻¹ x (s.val _)), i x (a.act g⁻¹ x (t.val _))⟫_ℂ ∂μ ∂ν
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open MeasureTheory Filter Topology Set ExpandedFA.Fredholm
open scoped InnerProductSpace _root_.Manifold ContDiff

variable {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ D H}
    {E : SmoothBundle M ℂ}
variable {F : SmoothBundle M ℂ} {a : BundleAction (G := G) I E}
    {b : BundleAction (G := G) I F}

def Dominates (X X' : SectionModel a) : Prop :=
  ∃ C : ℝ, ∀ s, ‖X'.inc s‖ ≤ C * ‖X.inc s‖

def Commutes (a : BundleAction (G := G) I E) (b : BundleAction (G := G) I F)
    (P : E.sections →ₗ[ℂ] F.sections) : Prop :=
  ∀ g (s t : E.sections), (∀ x, t.val x = a.act g x (s.val _)) →
    ∀ x, (P t).val x = b.act g x ((P s).val _)

structure Realization (X : SectionModel a) (Y : SectionModel b)
    (P : E.sections →ₗ[ℂ] F.sections) where
  T : X.V →L[ℂ] Y.V
  agrees : ∀ s, T (X.inc s) = Y.inc (P s)
  fredholm : IsFredholm T

def realizationSpec : Prop :=
  ∀ {D H G : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace H]
    {I : ModelWithCorners ℝ D H} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {E F : SmoothBundle M ℂ}
    {a : BundleAction (G := G) I E} {b : BundleAction (G := G) I F}
    (X X' : SectionModel a) (Y Y' : SectionModel b) (P : E.sections →ₗ[ℂ] F.sections),
    Dominates X X' → Dominates X' X → Dominates Y Y' → Dominates Y' Y →
    Commutes a b P → ∀ (R : Realization X Y P) (S : Realization X' Y' P),
    ∃ e f, index X.u Y.u R.T R.fredholm e = index X'.u Y'.u S.T S.fredholm f
end IndexGeometry.GEO12.Equivariant
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
def excisionSpec : Prop :=
  ∀ {G : Type} [Group G] {E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {H K : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K],
    ∀ (A : Action G E) (B : Action G F) (C : Action G H) (D : Action G K)
      (T : E →L[ℂ] F), Intertwines A B T →
      ∀ (u : IsFredholm (sumMap T (ContinuousLinearMap.id ℂ H)))
        (v : IsFredholm (sumMap T (ContinuousLinearMap.id ℂ K))),
      ∃ e f, index (sumAction A C) (sumAction B C) _ u e =
        index (sumAction A D) (sumAction B D) _ v f
end IndexGeometry.GEO12.Equivariant
