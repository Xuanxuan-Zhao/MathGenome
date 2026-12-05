import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothAtlases

/-! Independent specifications for the parametrization construction in GEO-06 C01.02. -/
namespace Specs.Geo06.CompatibleParametrizations

open Set TopologicalSpace
open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData (Euclidean ModelSpace)
open Specs.Geo06.ManifoldModels (HasLocalContDiffExtensionAtValue MixedModelChartValue)
open Specs.Geo06.SmoothAtlases
open scoped ENat

universe u v

/-- The parameter domains are relatively open in their respective ordinary models.
The target is a set of points carrying no topology at this stage. -/
structure ParametrizationCover (n : ℕ) (ι : Type v) (M : Type u) where
  kind : ι → ModelKind
  domain : ∀ i, Set (ModelSpace n (kind i))
  open_domain : ∀ i, IsOpen (domain i)
  param : ∀ i, domain i → M
  injective : ∀ i, Function.Injective (param i)
  cover : ∀ x : M, ∃ i, x ∈ range (param i)

variable {n : ℕ} {ι : Type v} {M : Type u}

def ParametrizationCoverType := ℕ → Type v → Type u → Type (max u v)
def ParametrizationCoverValue : ParametrizationCoverType.{u, v} := ParametrizationCover

/-- The first parameter's inverse image of the overlap of the two images. -/
def overlap (p : ParametrizationCover n ι M) (i j : ι) : Set (p.domain i) :=
  p.param i ⁻¹' range (p.param j)

/-- The transition uses the inverse of the second given injection on its image. -/
noncomputable def transition (p : ParametrizationCover n ι M) (i j : ι)
    (x : overlap p i j) : p.domain j :=
  (Equiv.ofInjective (p.param j) (p.injective j)).symm ⟨p.param i x, x.property⟩

def HasOpenOverlaps (p : ParametrizationCover n ι M) : Prop :=
  ∀ i j, IsOpen (overlap p i j)

/-- Ordered pairs impose the local ambient smoothness condition in both directions. -/
def HasSmoothOverlaps (p : ParametrizationCover n ι M) : Prop :=
  ∀ i j (x : overlap p i j),
    HasLocalContDiffExtensionAtValue (⊤ : ℕ∞)
      (fun y : overlap p i j => y.val.val.val)
      (fun y => (transition p i j y).val.val) x

def parametrizationBasis (p : ParametrizationCover n ι M) : Set (Set M) :=
  {U | ∃ (i : ι) (V : Set (p.domain i)), IsOpen V ∧ U = p.param i '' V}

def parametrizationTopology (p : ParametrizationCover n ι M) : TopologicalSpace M :=
  generateFrom (parametrizationBasis p)

def CountableParametrizationSubcover (p : ParametrizationCover n ι M) : Prop :=
  ∃ B : Set ι, B.Countable ∧ ∀ x : M, ∃ i ∈ B, x ∈ range (p.param i)

/-- The ordinary model charts representing the given parametrizations, specified
by their domains and their inverse maps on the entire parameter domains. -/
def parametrizationCharts (p : ParametrizationCover n ι M) :
    letI : TopologicalSpace M := parametrizationTopology p
    Set (MixedModelChartValue n M) :=
  letI : TopologicalSpace M := parametrizationTopology p
  ⋃ i : ι, (fun c : OpenPartialHomeomorph M (ModelSpace n (p.kind i)) =>
    (⟨p.kind i, c⟩ : MixedModelChartValue n M)) ''
      {c | c.source = range (p.param i) ∧ c.target = p.domain i ∧
        ∀ x : p.domain i, c.symm x.val = p.param i x}

def parametrizationBasisType := type_of% @parametrizationBasis
def parametrizationBasisValue : parametrizationBasisType.{u, v} := @parametrizationBasis
def parametrizationTopologyType := type_of% @parametrizationTopology
def parametrizationTopologyValue : parametrizationTopologyType.{u, v} := @parametrizationTopology
def parametrizationChartsType := type_of% @parametrizationCharts
def parametrizationChartsValue : parametrizationChartsType.{u, v} := @parametrizationCharts

def isTopologicalBasis_parametrizationBasisType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p →
      @IsTopologicalBasis M (parametrizationTopology p) (parametrizationBasis p)

def isOpen_parametrizationTopology_iffType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p → ∀ U : Set M,
      @IsOpen M (parametrizationTopology p) U ↔ ∀ i, IsOpen (p.param i ⁻¹' U)

def parametrization_homeomorphType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p →
    letI : TopologicalSpace M := parametrizationTopology p
    ∀ i, IsOpen (range (p.param i)) ∧
      ∃ e : p.domain i ≃ₜ range (p.param i), ∀ x, (e x).val = p.param i x

/-- A common topological coordinate space for ChartedSpaceCore is the disjoint
union of the parameter domains. Each model chart keeps its own domain and kind
when the ordinary smooth atlas is formed. -/
def parametrizationAtlasOfCoverType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p →
    ∃ C : ChartedSpaceCore (Σ i, p.domain i) M,
      C.toTopologicalSpace = parametrizationTopology p ∧
      ∃ charts : ι → PartialEquiv M (Σ i, p.domain i),
        C.atlas = range charts ∧
        ∀ i, (charts i).source = range (p.param i) ∧
          (charts i).target = range (Sigma.mk i) ∧
          ∀ x : p.domain i, (charts i).symm ⟨i, x⟩ = p.param i x

def secondCountable_parametrizationTopologyType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p → CountableParametrizationSubcover p →
      @SecondCountableTopology M (parametrizationTopology p)

def exists_smoothManifold_from_parametrizationsType :=
  ∀ {n : ℕ} {ι : Type v} {M : Type u} (p : ParametrizationCover n ι M),
    HasOpenOverlaps p → HasSmoothOverlaps p →
    letI : TopologicalSpace M := parametrizationTopology p
    T2Space M → SecondCountableTopology M →
      IsMixedContDiffAtlasValue (⊤ : ℕ∞) (parametrizationCharts p) ∧
      ∃ S : MixedSmoothManifoldValue n M,
        S.smoothStructure.val = mixedMaximalExtensionValue (⊤ : ℕ∞) (parametrizationCharts p)

end Specs.Geo06.CompatibleParametrizations
