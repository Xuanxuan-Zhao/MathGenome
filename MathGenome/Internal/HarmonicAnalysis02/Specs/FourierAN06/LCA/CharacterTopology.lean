import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.LCA.FourierData
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! The weak-* topology of the nonzero characters of the LCA group algebra. -/

open Filter MeasureTheory Topology

namespace Specs.FourierAN06.LCA

open _root_.Specs.ExpandedFA.BanachAlgebra.GroupAlgebraCharacters (L1)

universe u v

section DualTopology

variable {G : Type u} [CommGroup G] [TopologicalSpace G]

/-- The compact-open dual has the structure of a locally compact Hausdorff
topological group with its pointwise commutative multiplication. -/
def pontryaginDualTopologyProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G],
    LocallyCompactSpace (PontryaginDual G) ∧ T2Space (PontryaginDual G) ∧
      IsTopologicalGroup (PontryaginDual G)

/-- Convergence in the compact-open topology is uniform on every compact set. -/
def tendstoPontryaginDualProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G]
    {ι : Type v} {l : Filter ι} {χ : ι → PontryaginDual G} {χ₀ : PontryaginDual G},
    Tendsto χ l (𝓝 χ₀) ↔
      ∀ K : Set G, IsCompact K → TendstoUniformlyOn (fun i x => χ i x) (fun x => χ₀ x) l K

end DualTopology

variable {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The underlying set of the character space. The subtype topology comes
from the weak dual and the product tested here is convolution. -/
def convolutionCharacterSetValue (μ : Measure G) [μ.IsMulLeftInvariant] :
    Set (WeakDual ℂ (L1 μ)) :=
  {Λ | Λ ≠ 0 ∧ ∀ f g : L1 μ, Λ (l1ConvolutionValue μ f g) = Λ f * Λ g}

/-- The compact character space includes the zero functional. -/
def convolutionCharactersWithZeroProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    IsCompact (insert 0 (convolutionCharacterSetValue μ)) ∧
      T2Space ↥(insert 0 (convolutionCharacterSetValue μ))

/-- Fourier evaluation is the homeomorphism from the Pontryagin dual to the
nonzero weak-* character space. -/
def fourierCharacterHomeomorphProp : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular],
    ∃ e : PontryaginDual G ≃ₜ ↥(convolutionCharacterSetValue μ),
      ∀ χ f, (e χ).val f = fourierValue μ f χ

end Specs.FourierAN06.LCA
