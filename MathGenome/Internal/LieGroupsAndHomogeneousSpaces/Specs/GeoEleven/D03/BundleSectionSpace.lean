import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HomogeneousHermitian
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.WeilProbability
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Complete

open Set MeasureTheory Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace Specs.GeoEleven.D03.BundleSectionSpace

variable {B W : Type*} [TopologicalSpace B] [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
  {m : ∀ b, F b → F b → ℂ}

/-- Local unitary coordinates. The fiber pairing uses the source's convention,
linear in the first variable. -/
structure Chart (m : ∀ b, F b → F b → ℂ) where
  domain : Opens B
  coord : ∀ b : domain, F b ≃ₗ[ℂ] W
  pairing : ∀ b : domain, ∀ v w : F b, inner ℂ (coord b w) (coord b v) = m b v w

variable (W) in
structure Atlas (m : ∀ b, F b → F b → ℂ) (I : Type*) where
  chart : I → Chart (W := W) m
  cover : ∀ b, ∃ i, b ∈ (chart i).domain
  continuous_transition : ∀ i j,
    Continuous (fun p : ((chart i).domain ∩ (chart j).domain : Set B) × W =>
      (chart j).coord ⟨p.1, p.1.property.2⟩
        (((chart i).coord ⟨p.1, p.1.property.1⟩).symm p.2))

variable {I : Type*} (A : Atlas W m I)

structure Partition (ι : Type*) where
  piece : ι → Set B
  index : ι → I
  subset : ∀ i, piece i ⊆ (A.chart (index i)).domain
  measurable : ∀ [MeasurableSpace B] [BorelSpace B], ∀ i, MeasurableSet (piece i)
  disjoint : Pairwise (Disjoint on piece)
  cover : ⋃ i, piece i = univ

noncomputable def Chart.read (c : Chart (W := W) m) (s : ∀ b, F b) (b : B) : W :=
  open Classical in if hb : b ∈ c.domain then c.coord ⟨b, hb⟩ (s b) else 0

variable [MeasurableSpace B] (ν : Measure B)

def MeasurableSection (s : ∀ b, F b) : Prop :=
  ∀ i, AEStronglyMeasurable ((A.chart i).read s) (ν.restrict (A.chart i).domain)

noncomputable def fiberNorm (s : ∀ b, F b) (b : B) : ℝ :=
  Real.sqrt (m b (s b) (s b)).re

def SquareIntegrable (s : ∀ b, F b) : Prop :=
  MeasurableSection A ν s ∧ Integrable (fun b => (fiberNorm (m := m) s b) ^ 2) ν

variable {ι : Type*} [Fintype ι] (P : Partition A ι)

/-- Restriction to a piece uses the original measure restricted to that Borel set.
The finite Hilbert sum is a coordinate realization of the section quotient. -/
abbrev L2 (_P : Partition A ι) := PiLp 2 (fun i : ι => Lp W 2 (ν.restrict (_P.piece i)))

variable {A ν P} in
def Represents (x : L2 A ν P) (s : ∀ b, F b) : Prop :=
  ∀ i, (x i : B → W) =ᵐ[ν.restrict (P.piece i)] (A.chart (P.index i)).read s

def finitePartitionType (A : Atlas W m I) [CompactSpace B] [BorelSpace B] : Prop :=
  ∃ n : ℕ, Nonempty (Partition A (Fin n))

def chartTestType [BorelSpace B] [SecondCountableTopology W] : Prop :=
  ∀ s : ∀ b, F b, MeasurableSection A ν s ↔
    ∀ i, AEStronglyMeasurable ((A.chart (P.index i)).read s) (ν.restrict (P.piece i))

def sectionSpaceType [BorelSpace B] [SecondCountableTopology W] [CompleteSpace W] : Prop :=
  CompleteSpace (L2 A ν P) ∧
  (∀ s, SquareIntegrable A ν s ↔ ∃ x : L2 A ν P, Represents x s) ∧
  (∀ x : L2 A ν P, ∃ s, SquareIntegrable A ν s ∧ Represents x s) ∧
  (∀ (x y : L2 A ν P) s t, Represents x s → Represents y t →
    (x = y ↔ ∀ᵐ b ∂ν, s b = t b) ∧
    Integrable (fun b => m b (s b) (t b)) ν ∧
    inner ℂ y x = ∫ b, m b (s b) (t b) ∂ν ∧
    ‖x‖ ^ 2 = ∫ b, (fiberNorm (m := m) s b) ^ 2 ∂ν) ∧
  (∀ (x y : L2 A ν P) s t, Represents x s → Represents y t →
    Represents (x + y) (s + t)) ∧
  (∀ (x : L2 A ν P) s, Represents x s → ∀ a : ℂ, Represents (a • x) (a • s))

def finitePartitionStatement : Prop :=
  ∀ {B W : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I) [CompactSpace B],
    finitePartitionType A

def chartTestStatement : Prop :=
  ∀ {B W : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I) (ν : Measure B) {ι : Type*}
    [Fintype ι] (P : Partition A ι) [SecondCountableTopology W],
    chartTestType A ν P

def sectionSpaceStatement : Prop :=
  ∀ {B W : Type*} [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    {F : B → Type*} [∀ b, AddCommGroup (F b)] [∀ b, Module ℂ (F b)]
    {m : ∀ b, F b → F b → ℂ} {I : Type*} (A : Atlas W m I) (ν : Measure B) {ι : Type*}
    [Fintype ι] (P : Partition A ι) [SecondCountableTopology W] [CompleteSpace W],
    sectionSpaceType A ν P

open _root_.AN06.Groups
open Specs.GeoEleven.AssociatedBundle Specs.GeoEleven.EquivariantBundles
open Specs.GeoEleven.D03.HomogeneousHermitian

/-- The geometric atlas uses the frames from all continuous local lifts
of the coset projection. -/
structure LocalLift {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) where
  domain : Opens (G ⧸ H)
  lift : domain → G
  continuous_lift : Continuous lift
  over : ∀ b, proj H (lift b) = b.val

local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : MeasurableSpace X :=
  borel X
local instance (priority := 10000) {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩

/-- Application to the actual associated bundle with its Haar quotient measure.
The atlas coordinates are characterized in the original quotient. -/
def homogeneousSectionSpaceType : Prop :=
  ∀ {D G W : Type*}
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G] [CompactSpace G]
    [ChartedSpace D G] [IsManifold 𝓘(ℝ, D) ∞ G] [LieGroup 𝓘(ℝ, D) ∞ G]
    (H : Subgroup G), IsClosed (H : Set G) →
    ∀ [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
      (σ : UnitaryRepresentation H W),
    letI := CosetPrincipal.rightMulAction H
    letI := unitaryAction σ
    let Q := Total H G W
    ∀ (μ : Measure G) [IsProbabilityMeasure μ],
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
        ∃ (n : ℕ) (P : Partition C (Fin n)), chartTestType C ν P ∧ sectionSpaceType C ν P

end Specs.GeoEleven.D03.BundleSectionSpace
