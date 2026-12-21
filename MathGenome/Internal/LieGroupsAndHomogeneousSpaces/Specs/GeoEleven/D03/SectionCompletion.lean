import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.BundleSectionSpace
import Mathlib.MeasureTheory.Function.ContinuousMapDense

open Set MeasureTheory Topology Function
open scoped Manifold ContDiff

namespace Specs.GeoEleven.D03.SectionCompletion

open BundleSectionSpace

variable {B W : Type*} [TopologicalSpace B] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
  {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I)

/-- Sections continuous in the unitary bundle coordinates. -/
def continuousSections : Submodule ℂ (∀ b, F b) where
  carrier := {s | ∀ i, Continuous (fun b : (A.chart i).domain => (A.chart i).coord b (s b))}
  zero_mem' i := by simpa only [Pi.zero_apply, map_zero] using (continuous_const :
    Continuous (fun _ : (A.chart i).domain => (0 : W)))
  add_mem' {s t} hs ht i := by
    change Continuous (fun b : (A.chart i).domain => (A.chart i).coord b (s b + t b))
    simp only [map_add]
    exact (hs i).add (ht i)
  smul_mem' a s hs i := by
    change Continuous (fun b : (A.chart i).domain => (A.chart i).coord b (a • s b))
    simp only [map_smul]
    exact (hs i).const_smul a

variable [MeasurableSpace B] (ν : Measure B) {ι : Type*} [Fintype ι] (P : Partition A ι)

/-- The canonical dense linear embedding, with its section integral norm. -/
def Completion : Prop :=
  CompleteSpace (L2 A ν P) ∧
  ∃ j : continuousSections A →ₗ[ℂ] L2 A ν P,
    Injective j ∧ DenseRange j ∧
    ∀ s, Represents (j s) s.val ∧
      ‖j s‖ ^ 2 = ∫ b, (fiberNorm (m := m) s.val b) ^ 2 ∂ν

def sectionCompletionType : Prop :=
  ∀ {B W : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [SecondCountableTopology W] [CompleteSpace W]
    {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I)
    (ν : Measure B) [IsFiniteMeasure ν] [ν.WeaklyRegular] [ν.IsOpenPosMeasure]
    {ι : Type*} [Fintype ι] (P : Partition A ι),
    Completion A ν P

open _root_.AN06.Groups
open AssociatedBundle EquivariantBundles HomogeneousHermitian

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

def homogeneousSectionCompletionType : Prop :=
  ∀ {D G W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ, D) ∞ G] [LieGroup 𝓘(ℝ, D) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : UnitaryRepresentation H W),
    letI := topologicalGroup_of_lieGroup (G := G) 𝓘(ℝ, D) ∞
    letI := CosetPrincipal.rightMulAction H
    letI := unitaryAction σ
    let Q := Total H G W
    ∀ (μ : Measure G) [μ.IsHaarMeasure] [IsProbabilityMeasure μ],
    let ν := μ.map (proj H)
    letI : SecondCountableTopology W := (stdOrthonormalBasis ℂ W).repr.toHomeomorph.secondCountableTopology
    letI : CompleteSpace W := FiniteDimensional.complete ℂ W
    ∃ (hover : BundleCharts.RightActionOverValue H (proj H)),
      let β : Q → G ⧸ H := base (proj H) hover
      ∃ A : ∀ b, AddCommGroup (Fiber β b),
      letI := A
      ∃ M : ∀ b, Module ℂ (Fiber β b),
      letI := M
      ∃ (m : ∀ b, Fiber β b → Fiber β b → ℂ)
        (C : Atlas W m (LocalLift H)),
        (∀ i, ∃ h : (C.chart i).domain = i.domain,
          ∀ (b : (C.chart i).domain) (w : W),
            (((C.chart i).coord b).symm w).val =
              mk (H := H) (i.lift ⟨b, h ▸ b.property⟩) w) ∧
        IsProbabilityMeasure ν ∧
        ∃ (n : ℕ) (P : Partition C (Fin n)),
          chartTestType C ν P ∧ sectionSpaceType C ν P ∧ Completion C ν P

end Specs.GeoEleven.D03.SectionCompletion
