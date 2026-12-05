import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.CompactRightRegular
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Groups.ConvolutionData

open MeasureTheory
open scoped Topology

namespace AN06.Groups

universe u

variable {G : Type u} [TopologicalSpace G] [Group G]

/-- A continuous matrix coefficient of the chosen irreducible representative. -/
noncomputable def compactMatrixCoefficient (i : CoefficientIndex G) : C(G, ℂ) :=
  ⟨matrixCoefficient i, (continuous_apply i.2.2).comp
    ((continuous_apply i.2.1).comp i.1.representation.continuous.subtype_val)⟩

variable [IsTopologicalGroup G] [T2Space G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The pointwise integral formula for the smoothing operator on Haar classes. -/
def IsCompactSmoothing (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ)) : Prop :=
  ∀ (f : CompactL2 G) (x : G), T f x = ∫ y, k (x * y⁻¹) * f y ∂compactHaarMeasure G

/-- Restrict the action to a right-invariant subspace. -/
def compactRightActionOn (ρ : UnitaryRepresentation G (CompactL2 G))
    (S : Submodule ℂ (CompactL2 G))
    (hS : ρ.IsInvariant S) (a : G) (v : S) : S :=
  ⟨ρ a v, hS a v v.property⟩

namespace CompactContinuousSmoothingSpecs

variable (G)

/-- Each continuous kernel defines a unique bounded complex-linear smoothing operator. -/
def smoothingExistsProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (k : C(G, ℂ)), ∃! T : CompactL2 G →L[ℂ] C(G, ℂ), IsCompactSmoothing k T

def smoothingConvolutionProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ)), IsCompactSmoothing k T →
    ∀ (f : CompactL2 G) (x : G),
      Integrable (fun y => k (x * y⁻¹) * f y) (compactHaarMeasure G) ∧
      Integrable (fun y => k y * f (y⁻¹ * x)) (compactHaarMeasure G) ∧
      T f x = Specs.AN06.Groups.ConvolutionData.convolutionValue (compactHaarMeasure G) k f x

def smoothingNormProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ)), IsCompactSmoothing k T →
    ‖T‖ ≤ ‖compactContinuousToLp G 2 k‖

def smoothingIntertwinesProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ)), IsCompactSmoothing k T →
    ∀ (ρ : UnitaryRepresentation G (CompactL2 G)), IsRightRegular ρ →
    ∀ (a : G) (f : CompactL2 G), T (ρ a f) = rightTranslateContinuous a (T f)

/-- The kernel can be supported in any prescribed open identity neighborhood. -/
def smoothingApproximationProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (f : C(G, ℂ)) (ε : ℝ), 0 < ε →
    ∀ U : Set G, IsOpen U → (1 : G) ∈ U →
    ∃ k : C(G, ℝ),
      (∀ x, 0 ≤ k x) ∧ (∀ x, k x⁻¹ = k x) ∧ tsupport k ⊆ U ∧
      (∫ y, k y ∂compactHaarMeasure G) = 1 ∧
      ∃ T : CompactL2 G →L[ℂ] C(G, ℂ),
        IsCompactSmoothing (⟨fun y => (k y : ℂ), Complex.continuous_ofReal.comp k.continuous⟩) T ∧
        ‖T (compactContinuousToLp G 2 f) - f‖ ≤ ε

/-- On an irreducible subspace, smoothing either vanishes or induces an intertwining
isomorphism to the invariant image. The image is in the finite span of the chosen
matrix coefficients. -/
def smoothingIrreducibleImageProp : Prop :=
  ∀ (G : Type u) [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (k : C(G, ℂ)) (T : CompactL2 G →L[ℂ] C(G, ℂ)), IsCompactSmoothing k T →
    ∀ (ρ : UnitaryRepresentation G (CompactL2 G)), IsRightRegular ρ →
    ∀ (S : Submodule ℂ (CompactL2 G)) [FiniteDimensional ℂ S] (hS : ρ.IsInvariant S),
      IsIrreducible (compactRightActionOn ρ S hS) →
      let V := S.map T.toLinearMap
      (∀ a : G, ∀ h ∈ V, rightTranslateContinuous a h ∈ V) ∧
      (V = ⊥ ∨ ∃ U : S ≃L[ℂ] V,
        (∀ v : S, (U v : C(G, ℂ)) = T v) ∧
        (∀ (a : G) (v : S),
          (U (compactRightActionOn ρ S hS a v) : C(G, ℂ)) =
            rightTranslateContinuous a (U v : C(G, ℂ)))) ∧
      V ≤ Submodule.span ℂ (Set.range (compactMatrixCoefficient (G := G)))

end CompactContinuousSmoothingSpecs
end AN06.Groups
