import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CW

open P202.Cellular Set
universe u
namespace JointTopology.RelativeCWAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)

abbrev Label := Σ n, (R.layer n).Index

def chart (c : R.Label) (x : Disk c.1) : X := ((R.layer c.1).disk c.2 x).val

def cell (c : R.Label) : Set X := range (R.chart c ∘ interiorInclusion c.1)

def part (S : Set R.Label) : Set X := A ∪ ⋃ c ∈ S, R.cell c

def stable (S : Set R.Label) : Prop :=
  ∀ c ∈ S, ∀ x : Sphere c.1, R.chart c (boundaryInclusion c.1 x) ∈ R.part S

def hits (K : Set X) : Set R.Label := {c | (K ∩ R.cell c).Nonempty}

def compactSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    (K : Set X), IsCompact K → (R.hits K).Finite ∧
    ∃ S : Set R.Label, S.Finite ∧ R.stable S ∧ R.hits K ⊆ S ∧ K ⊆ R.part S

/-- Closed sets in the induced topology are tested on the base and retained disks. -/
def topologySpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    (S : Set R.Label), R.stable S → ∀ F : Set X, F ⊆ R.part S →
    (IsClosed ((Subtype.val : R.part S → X) ⁻¹' F) ↔
      IsClosed ((Subtype.val : A → X) ⁻¹' F) ∧ ∀ c ∈ S, IsClosed (R.chart c ⁻¹' F))

/-- A cell can be taken last when its deletion preserves all attaching dependencies.
All closed coordinate subsets of the disk contained in its interior are allowed. -/
def lastSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    (S : Set R.Label), R.stable S → ∀ c ∈ S, R.stable (S \ {c}) →
    IsOpen ((Subtype.val : R.part S → X) ⁻¹' R.cell c) ∧
    ∀ B : Set (Disk c.1), IsClosed B → B ⊆ range (interiorInclusion c.1) →
      IsClosed ((Subtype.val : R.part S → X) ⁻¹' (R.chart c '' B))

end JointTopology.RelativeCWAttachment

namespace JointTopology

/-- A relative attachment presented by characteristic maps. The old space at
each step has the final topology from the base and all earlier disks, including
at limit stages. Simultaneous cells may have the same predecessors. -/
structure StagedAttachment (X : Type u) [TopologicalSpace X] (A : Set X) where
  Label : Type u
  dim : Label → ℕ
  before : Label → Label → Prop
  wf : WellFounded before
  chart : ∀ c, C(Disk (dim c), X)
  fresh : ∀ c x, chart c (interiorInclusion _ x) ∉ A
  distinct : ∀ c d x y, chart c (interiorInclusion _ x) =
    chart d (interiorInclusion _ y) → c = d
  inj : ∀ c, Function.Injective (chart c ∘ interiorInclusion (dim c))
  cover : ∀ x : X, x ∈ A ∨ ∃ c, x ∈ range (chart c ∘ interiorInclusion (dim c))
  prior : Label → Set X
  prior_eq : ∀ c, prior c = A ∪ ⋃ d, ⋃ (_ : before d c),
    range (chart d ∘ interiorInclusion (dim d))
  boundary : ∀ c x, chart c (boundaryInclusion _ x) ∈ prior c
  prior_weak : ∀ c (F : Set X), IsClosed ((Subtype.val : A → X) ⁻¹' F) →
    (∀ d, before d c → IsClosed (chart d ⁻¹' F)) →
    IsClosed ((Subtype.val : prior c → X) ⁻¹' F)
  weak : ∀ F : Set X, IsClosed ((Subtype.val : A → X) ⁻¹' F) →
    (∀ c, IsClosed (chart c ⁻¹' F)) → IsClosed F

end JointTopology

namespace JointTopology.StagedAttachment
variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)

def cell (c : R.Label) : Set X := range (R.chart c ∘ interiorInclusion (R.dim c))

def part (S : Set R.Label) : Set X := A ∪ ⋃ c ∈ S, R.cell c

def stable (S : Set R.Label) : Prop :=
  ∀ c ∈ S, ∀ x : Sphere (R.dim c), R.chart c (boundaryInclusion (R.dim c) x) ∈ R.part S

def hits (K : Set X) : Set R.Label := {c | (K ∩ R.cell c).Nonempty}

def compactSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    (K : Set X), IsCompact K → (R.hits K).Finite ∧
    ∃ S : Set R.Label, S.Finite ∧ R.stable S ∧ R.hits K ⊆ S ∧ K ⊆ R.part S

/-- Closed sets in the induced topology are tested on the base and retained disks. -/
def topologySpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    (S : Set R.Label), R.stable S → ∀ F : Set X, F ⊆ R.part S →
    (IsClosed ((Subtype.val : R.part S → X) ⁻¹' F) ↔
      IsClosed ((Subtype.val : A → X) ⁻¹' F) ∧ ∀ c ∈ S, IsClosed (R.chart c ⁻¹' F))

/-- Take any maximal cell in attachment order.
All closed coordinate subsets of the disk contained in its interior are allowed. -/
def lastSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    (S : Set R.Label), R.stable S → ∀ c ∈ S, (∀ d ∈ S, ¬ R.before c d) →
    IsOpen ((Subtype.val : R.part S → X) ⁻¹' R.cell c) ∧
    ∀ B : Set (Disk (R.dim c)), IsClosed B → B ⊆ range (interiorInclusion (R.dim c)) →
      IsClosed ((Subtype.val : R.part S → X) ⁻¹' (R.chart c '' B))

end JointTopology.StagedAttachment
