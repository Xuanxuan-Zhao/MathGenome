import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Smooth
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! TOP-02-01, Chapter 5, local Whitney move (2351–2372).
The chart points from product coordinates into the ambient manifold.
Only the two marked pieces are specified, even if more branches visit the chart. -/
namespace JointTopology.DWhitneyChart.Model
open SmoothManifolds SmoothManifolds.ModelData Set Filter Topology
noncomputable section
universe u v

abbrev Plane := ℝ × ℝ
abbrev NormalBlock (m : ℕ) := EuclideanSpace ℝ (Fin (m - 1))
abbrev ProductSpace (m : ℕ) := Plane × NormalBlock m × NormalBlock m

def times : Set ℝ := Ioo (-2) 2

def disk (m : ℕ) : Set (NormalBlock m) := Metric.closedBall 0 1

def alpha (t : ℝ) : Plane := (t, 0)
def beta (g : ℝ → ℝ) (t : ℝ) : Plane := (t, g t)

def region (g : ℝ → ℝ) (a b : ℝ) : Set Plane :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ Icc (g p.1) 0}

/-- No condition on the extension of g outside the parameter interval. -/
def IsProfile (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  -1 < a ∧ a < b ∧ b < 1 ∧ ContDiffOn ℝ (⊤ : ℕ∞) g times ∧
  g a = 0 ∧ g b = 0 ∧ deriv g a ≠ 0 ∧ deriv g b ≠ 0 ∧
  (∀ t ∈ Ioo a b, g t < 0) ∧
  (∀ t ∈ times, t < a ∨ b < t → 0 < g t)

/-- Arbitrary regular planar boundary arcs with transverse ends.
The parameter runs from the same first corner to the same last corner on each arc. -/
def IsBigon (D : Set Plane) (A B : ℝ → Plane) (a b : ℝ) : Prop :=
  a ∈ times ∧ b ∈ times ∧ a < b ∧
  Nonempty (D ≃ₜ ↥(Metric.closedBall (0 : Plane) 1)) ∧
  frontier D = A '' Icc a b ∪ B '' Icc a b ∧
  (∀ C ∈ ({A, B} : Set (ℝ → Plane)), ContDiffOn ℝ (⊤ : ℕ∞) C times ∧
    InjOn C times ∧ ∀ t ∈ times, deriv C t ≠ 0) ∧
  (∀ t ∈ Ioo a b, A t ∉ B '' Icc a b) ∧
  ∀ t ∈ ({a, b} : Set ℝ), A t = B t ∧
    (deriv A t).1 * (deriv B t).2 - (deriv A t).2 * (deriv B t).1 ≠ 0

/-- Compatibility in both directions with every overlapping atlas chart.
The inverse transition uses the ambient extension convention for model spaces. -/
def IsSmoothChart {n : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Manifold n k N) (e : OpenPartialHomeomorph E N) : Prop :=
  ∀ c ∈ T.smoothStructure.val, ∀ x ∈ e.source, e x ∈ c.source →
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y => (c (e y)).val) x ∧
    HasLocalContDiffExtensionAt (⊤ : ℕ∞) (fun z : ModelSpace n k => z.val)
      (fun z => e.symm (c.symm z)) (c (e x))

def leftSheet {m : ℕ} (A : ℝ → Plane) : Set (ProductSpace m) :=
  (A '' times) ×ˢ (disk m ×ˢ {0})

def rightSheet {m : ℕ} (B : ℝ → Plane) : Set (ProductSpace m) :=
  (B '' times) ×ˢ ({0} ×ˢ disk m)

variable {m : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]

/-- Common framing of the two specified sheet pieces P and Q along a planar disk.
U is the planar part of the chart, which can extend beyond the indicated product. -/
def HasFraming (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U D : Set Plane)
    (A B : ℝ → Plane) (P Q : Set N) : Prop :=
  0 < m ∧ IsBoundaryless T ∧ IsSmoothChart T e ∧ IsOpen U ∧
  U ×ˢ (disk m ×ˢ disk m) ⊆ e.source ∧
  A '' times ⊆ U ∧ B '' times ⊆ U ∧ D ⊆ U ∧
  P = e '' leftSheet A ∧ Q = e '' rightSheet B

def IsProductFramedDisk (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U D : Set Plane)
    (A B : ℝ → Plane) (a b : ℝ) (P Q : Set N) : Prop :=
  IsBigon D A B a b ∧ HasFraming T e U D A B P Q

/-- The graph presentation specifies the entire bigon explicitly.
The strip is on the positive side of the horizontal arc. -/
def IsLocalModel (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U : Set Plane)
    (g : ℝ → ℝ) (a b : ℝ) (P Q : Set N) : Prop :=
  IsProfile g a b ∧ HasFraming T e U (region g a b) alpha (beta g) P Q ∧
  ∃ h : ℝ, 0 < h ∧ Icc a b ×ˢ Icc 0 h ⊆ U

variable {j : ModelKind} {M : Type u} [TopologicalSpace M]

/-- L and R mark the branches in the source, including distinct lifts of
each crossing. The immersion restricts to embeddings of the two pieces. -/
def HasMarkedSheets (S : Manifold m j M) (T : Manifold (2*m) k N)
    (f : M → N) (L R : Set M)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U : Set Plane)
    (g : ℝ → ℝ) (a b : ℝ) : Prop :=
  IsBoundaryless S ∧ IsSmoothImmersion S T f ∧ Disjoint L R ∧
  Topology.IsEmbedding (L.domRestrict f) ∧ Topology.IsEmbedding (R.domRestrict f) ∧
  IsLocalModel T e U g a b (f '' L) (f '' R)

/-- Additional hypothesis of 5.4. Exclusion concerns all preimages,
and is required only near the central copy of the closed disk. -/
def NoOtherBranches (f : M → N) (L R : Set M)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (D : Set Plane) : Prop :=
  ∃ W : Set N, IsOpen W ∧ e '' (D ×ˢ {(0, 0)}) ⊆ W ∧ f ⁻¹' W ⊆ L ∪ R

namespace Contracts

set_option linter.unusedVariables false
set_option linter.checkUnivs false

def timesType :=
  Set ℝ

def timesValue : timesType := @times

def diskType :=
  ∀ (m : ℕ), Set (NormalBlock m)

def diskValue : diskType := @disk

def alphaType :=
  ∀ (t : ℝ), Plane

def alphaValue : alphaType := @alpha

def betaType :=
  ∀ (g : ℝ → ℝ) (t : ℝ), Plane

def betaValue : betaType := @beta

def regionType :=
  ∀ (g : ℝ → ℝ) (a b : ℝ), Set Plane

def regionValue : regionType := @region

def IsProfileType :=
  ∀ (g : ℝ → ℝ) (a b : ℝ), Prop

def IsProfileValue : IsProfileType := @IsProfile

def IsBigonType :=
  ∀ (D : Set Plane) (A B : ℝ → Plane) (a b : ℝ), Prop

def IsBigonValue : IsBigonType := @IsBigon

def IsSmoothChartType :=
  ∀ {n : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Manifold n k N) (e : OpenPartialHomeomorph E N), Prop

def IsSmoothChartValue : IsSmoothChartType := @IsSmoothChart

def leftSheetType :=
  ∀ {m : ℕ} (A : ℝ → Plane), Set (ProductSpace m)

def leftSheetValue : leftSheetType := @leftSheet

def rightSheetType :=
  ∀ {m : ℕ} (B : ℝ → Plane), Set (ProductSpace m)

def rightSheetValue : rightSheetType := @rightSheet

def HasFramingType :=
  ∀ {m : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U D : Set Plane)
    (A B : ℝ → Plane) (P Q : Set N), Prop

def HasFramingValue : HasFramingType := @HasFraming

def IsProductFramedDiskType :=
  ∀ {m : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U D : Set Plane)
    (A B : ℝ → Plane) (a b : ℝ) (P Q : Set N), Prop

def IsProductFramedDiskValue : IsProductFramedDiskType := @IsProductFramedDisk

def IsLocalModelType :=
  ∀ {m : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    (T : Manifold (2*m) k N)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U : Set Plane)
    (g : ℝ → ℝ) (a b : ℝ) (P Q : Set N), Prop

def IsLocalModelValue : IsLocalModelType := @IsLocalModel

def HasMarkedSheetsType :=
  ∀ {m : ℕ} {k : ModelKind} {N : Type v} [TopologicalSpace N]
    {j : ModelKind} {M : Type u} [TopologicalSpace M]
    (S : Manifold m j M) (T : Manifold (2*m) k N)
    (f : M → N) (L R : Set M)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (U : Set Plane)
    (g : ℝ → ℝ) (a b : ℝ), Prop

def HasMarkedSheetsValue : HasMarkedSheetsType := @HasMarkedSheets

def NoOtherBranchesType :=
  ∀ {m : ℕ} {N : Type v} [TopologicalSpace N] {M : Type u}
    (f : M → N) (L R : Set M)
    (e : OpenPartialHomeomorph (ProductSpace m) N) (D : Set Plane), Prop

def NoOtherBranchesValue : NoOtherBranchesType := @NoOtherBranches

end Contracts
end
end JointTopology.DWhitneyChart.Model
