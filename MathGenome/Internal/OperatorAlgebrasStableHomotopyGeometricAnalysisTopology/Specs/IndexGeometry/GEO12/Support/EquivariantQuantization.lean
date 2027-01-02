import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantSobolev
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ExcisionGluing
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Quantize
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.SMul

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm MeasureTheory Psi.Summand
open scoped _root_.Manifold ContDiff
set_option maxHeartbeats 1200000
variable {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace H] [TopologicalSpace G] [ChartedSpace H G] [Group G]
    {M : Manifold} [MulAction G M] {I : ModelWithCorners ℝ L H}
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}

def backMap (I : ModelWithCorners ℝ L H) [ContMDiffSMul I M.model ∞ G M] (g : G) :
    D01_02.Inclusion M M :=
  let f : M ≃ₘ^∞⟮M.model,M.model⟯ M := Diffeomorph.smul I M.model ∞ g⁻¹
  ⟨f, f.contMDiff, f.toHomeomorph.isOpenEmbedding,
    fun x => (f.mfderivToContinuousLinearEquiv (by simp) x).bijective⟩

def moveFiber (D : Psi.Summand M) {x y : M} (h : x = y) : D.fiber x →ₗ[ℂ] D.fiber y :=
  h ▸ (LinearMap.id : D.fiber x →ₗ[ℂ] D.fiber x)

def inverseAct (a : SummandAction (G := G) I D) (g : G) (x : M) :
    D.fiber x →ₗ[ℂ] D.fiber (g⁻¹ • x) :=
  (a.act g⁻¹ (g⁻¹ • x)).comp (moveFiber D (by simp))

def symbolOrbit [ContMDiffSMul I M.model ∞ G M]
    (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (σ : D.Symb T) (g : G) : D.Symb T :=
  fun x ξ => (b.act g x).comp ((σ _ (Excision.push (backMap I g) x ξ)).comp (inverseAct a g x))

def InvariantSymbol [ContMDiffSMul I M.model ∞ G M]
    (a : SummandAction (G := G) I D) (b : SummandAction (G := G) I T)
    (σ : D.Symb T) : Prop :=
  ∀ g x ξ, ξ ≠ 0 → symbolOrbit a b σ g x ξ = σ x ξ

def SupportedIn (P : D.Op T) (K : Set M) : Prop :=
  ∀ s, sectionSupport (P s).val ⊆ K ∧ (Disjoint (sectionSupport s.val) K → P s = 0)

variable (X : InvariantSpace ν a) (Y : InvariantSpace ν b)
abbrev HilbOp := X.unitary.V →L[ℂ] Y.unitary.V
def Realizes (P : D.Op T) (A : HilbOp X Y) : Prop :=
  ∀ s, A (X.embed s) = Y.embed (P s)
def Quantization (σ : D.Symb T) (A : HilbOp X Y) : Prop :=
  ∃ P : D.Op T, Principal 0 P σ ∧ Realizes X Y P A
def SymbolInvertible (σ : D.Symb T) : Prop :=
  ∀ x ξ, ξ ≠ 0 → Function.Bijective (σ x ξ)
def Averaged [MeasurableSpace G] (μ : Measure G) (P : D.Op T) (A : HilbOp X Y)
    (σ : D.Symb T) (B : HilbOp X Y) : Prop :=
  (∀ v, B v = ∫ g, orbit X.unitary.u Y.unitary.u A g v ∂μ) ∧
  Intertwines X.unitary.u Y.unitary.u B ∧
  ∃ Q : D.Op T, Principal 0 Q σ ∧ Realizes X Y Q B ∧
    (∀ g s, Q (X.rep g s) = Y.rep g (Q s)) ∧
    ∀ K : Set M, IsCompact K → (∀ g : G, ∀ x ∈ K, g • x ∈ K) →
      SupportedIn P K → SupportedIn Q K

namespace Spec
def covariance : Prop := 
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (P : D.Op T) (σ : D.Symb T),
    Principal 0 P σ → ∀ g, Principal 0 ((Y.rep g).comp (P.comp (X.rep g⁻¹))) (symbolOrbit a b σ g)

def compactDifference : Prop := 
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) {σ : D.Symb T} {A B : HilbOp X Y},
    Quantization X Y σ A → Quantization X Y σ B → IsCompactOperator (A-B)

def averageQuantization : Prop := strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : D.Symb T),
    InvariantSymbol a b σ → Psi.HomogeneousSymbol 0 (extendSym σ) →
    (∃ A, Quantization X Y σ A) ∧
    (∀ (P : D.Op T) (A : HilbOp X Y), Principal 0 P σ → Realizes X Y P A →
      ∃ B, Averaged X Y μ P A σ B ∧ IsCompactOperator (B-A) ∧
        (SymbolInvertible σ → IsFredholm B)) ∧
    ∀ K : Set M, IsCompact K → (∀ g : G, ∀ x ∈ K, g • x ∈ K) →
    ∀ f : M → ℂ, ScalarOn M Set.univ f → tsupport f ⊆ K →
    (∀ x ξ, ξ ≠ 0 → σ x ξ ≠ 0 → f x = 1) →
    ∃ P A B, Principal 0 P σ ∧ Realizes X Y P A ∧ SupportedIn P K ∧ Averaged X Y μ P A σ B

def averageHomotopy : Prop := strongAverageSpec → pathInvariantSpec → compactInvariantSpec →
  ∀ {L H G : Type} [NormedAddCommGroup L] [NormedSpace ℝ L] [TopologicalSpace H]
    (I : ModelWithCorners ℝ L H) [TopologicalSpace G] [ChartedSpace H G] [Group G]
    [CompactSpace G] [IsTopologicalGroup G] [LieGroup I ∞ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] {M : Manifold}, Closed M →
    ∀ [MulAction G M] [ContMDiffSMul I M.model ∞ G M]
    {D T : Psi.Summand M} {d : PositiveDensity M} {ν : Sobolev.DensityMeasure d}
    {a : SummandAction (G := G) I D} {b : SummandAction (G := G) I T}
    (X : InvariantSpace ν a) (Y : InvariantSpace ν b) (σ : ℝ → D.Symb T),
    Psi.SmoothPath 0 (fun t => extendSym (σ t)) →
    (∀ t ∈ Set.Icc (0:ℝ) 1, InvariantSymbol a b (σ t)) →
    ∃ P : ℝ → D.Op T, ∃ A B : ℝ → HilbOp X Y,
      ContinuousOn A (Set.Icc 0 1) ∧ ContinuousOn B (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0:ℝ) 1, Principal 0 (P t) (σ t) ∧ Realizes X Y (P t) (A t) ∧
        Averaged X Y μ (P t) (A t) (σ t) (B t) ∧
        (SymbolInvertible (σ t) → IsFredholm (B t))) ∧
      ((∀ t ∈ Set.Icc (0:ℝ) 1, SymbolInvertible (σ t)) →
        ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ U V : HilbOp X Y,
        Quantization X Y (σ x) U → Quantization X Y (σ y) V →
        ∀ (eu : Intertwines X.unitary.u Y.unitary.u U) (ev : Intertwines X.unitary.u Y.unitary.u V),
        ∃ (hu : IsFredholm U) (hv : IsFredholm V),
          index X.unitary.u Y.unitary.u U hu eu = index X.unitary.u Y.unitary.u V hv ev)

end Spec
end IndexGeometry.GEO12.Equivariant
