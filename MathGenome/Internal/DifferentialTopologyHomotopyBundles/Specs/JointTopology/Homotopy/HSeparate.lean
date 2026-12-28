import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRelCompact
import Mathlib.Topology.UnitInterval

noncomputable section
open Set P202.Cellular
open scoped unitInterval
universe u
namespace JointTopology.RelativeCWAttachment

variable {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)

/-- The base A is retained in full. Only finitely many relative cells are needed. -/
def finiteDomainSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    {P : Type} [TopologicalSpace P] [CompactSpace P] (f : P × I → X), Continuous f →
    ∃ S : Set R.Label, S.Finite ∧ R.stable S ∧ range f ⊆ R.part S

def footprint {P : Type} (f : P × I → X) (x : X) : Set P :=
  {a | ∃ s, f (a,s) = x}

/-- Horizontal parameters include the homotopy parameter when present.
Use the coordinate inclusion for a cube, with one more real coordinate
for the cylinder. S is any current finite relative subcomplex, c the
chosen last T-cell, B the retained W-cells. A last cell can be deleted
without breaking stability. The pointwise support condition preserves
every union of cells and fixes A, hence gives source-pair homotopies on
both ends, fixes all prescribed faces and keeps the top face in T. -/
def separationSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : RelativeCWAttachment X A)
    (S : Set R.Label), S.Finite → R.stable S →
    ∀ (c : R.Label) (B : Set R.Label), c ∈ S → c ∉ B → B ⊆ S →
    R.stable (S \ {c}) → (∀ b ∈ B, R.stable (S \ {b})) →
    ∀ (n : ℕ), (∀ b ∈ B, n + 2 < c.1 + b.1) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      (e : P → Fin n → ℝ), Continuous e → Function.Injective e →
    ∀ f : P × I → X, Continuous f → range f ⊆ R.part S →
    ∃ (H : I × P × I → X) (q : X) (p : B → X),
      Continuous H ∧ (∀ x, H (0,x) = f x) ∧ range H ⊆ R.part S ∧
      (∀ t x, H (t,x) = f x ∨ ∃ d ∈ insert c B, f x ∈ R.cell d ∧ H (t,x) ∈ R.cell d) ∧
      q ∈ R.cell c ∧ (∀ b, p b ∈ R.cell b.val) ∧
      IsCompact (footprint (fun x => H (1,x)) q) ∧
      IsCompact (⋃ b, footprint (fun x => H (1,x)) (p b)) ∧
      Disjoint (footprint (fun x => H (1,x)) q)
        (⋃ b, footprint (fun x => H (1,x)) (p b))

end JointTopology.RelativeCWAttachment

namespace JointTopology.StagedAttachment

/-- The base A is retained in full. Only finitely many relative cells are needed. -/
def finiteDomainSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    {P : Type} [TopologicalSpace P] [CompactSpace P] (f : P × I → X), Continuous f →
    ∃ S : Set R.Label, S.Finite ∧ R.stable S ∧ range f ⊆ R.part S

/-- Horizontal parameters include the homotopy parameter when present.
Use the coordinate inclusion for a cube, with one more real coordinate
for the cylinder. S is any current finite relative subcomplex, c the
chosen last T-cell, B the retained W-cells. A last cell can be deleted
without breaking stability. The pointwise support condition preserves
every union of cells and fixes A, hence gives source-pair homotopies on
both ends, fixes all prescribed faces and keeps the top face in T. -/
def separationSpec : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {A : Set X} (R : StagedAttachment X A)
    (S : Set R.Label), S.Finite → R.stable S →
    ∀ (c : R.Label) (B : Set R.Label), c ∈ S → c ∉ B → B ⊆ S →
    R.stable (S \ {c}) → (∀ b ∈ B, R.stable (S \ {b})) →
    ∀ (n : ℕ), (∀ b ∈ B, n + 2 < R.dim c + R.dim b) →
    ∀ {P : Type} [TopologicalSpace P] [CompactSpace P]
      (e : P → Fin n → ℝ), Continuous e → Function.Injective e →
    ∀ f : P × I → X, Continuous f → range f ⊆ R.part S →
    ∃ (H : I × P × I → X) (q : X) (p : B → X),
      Continuous H ∧ (∀ x, H (0,x) = f x) ∧ range H ⊆ R.part S ∧
      (∀ t x, H (t,x) = f x ∨ ∃ d ∈ insert c B, f x ∈ R.cell d ∧ H (t,x) ∈ R.cell d) ∧
      q ∈ R.cell c ∧ (∀ b, p b ∈ R.cell b.val) ∧
      IsCompact (RelativeCWAttachment.footprint (fun x => H (1,x)) q) ∧
      IsCompact (⋃ b, RelativeCWAttachment.footprint (fun x => H (1,x)) (p b)) ∧
      Disjoint (RelativeCWAttachment.footprint (fun x => H (1,x)) q)
        (⋃ b, RelativeCWAttachment.footprint (fun x => H (1,x)) (p b))

end JointTopology.StagedAttachment
