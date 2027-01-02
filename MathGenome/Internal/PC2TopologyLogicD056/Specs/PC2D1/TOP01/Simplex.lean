import MathGenome.Internal.PointSetTopology.D10Topology.Ch17.BarycentricSubdivision
import Mathlib.Analysis.Convex.Intrinsic

noncomputable section
open D10Topology.Ch17
open scoped Classical

namespace Specs.PC2D1.TOP01

abbrev Point (n : ℕ) := Euclidean (n + 1)
abbrev Cell (n : ℕ) := Finset (Point n)
abbrev ComplexIn (n : ℕ) := GeometricComplex (n + 1)

abbrev deltaType := (n : ℕ) → Set (Point n)
def deltaValue : deltaType := fun n => simplexHull (standardAffineSimplex n)

def mem_delta : Prop := ∀ (n : ℕ) (t : Point n),
  t ∈ deltaValue n ↔ (∀ i, 0 ≤ t i) ∧ ∑ i, t i = 1

abbrev originalFaceType := {n : ℕ} → Finset (Fin (n + 1)) → Set (Point n)
def originalFaceValue : originalFaceType := fun {n} I =>
  simplexFace (standardAffineSimplex n) I

/-- Only nonempty faces have a barycenter. -/
abbrev barycenterType := {n : ℕ} → (s : Cell n) → s.Nonempty → Point n
def barycenterValue : barycenterType := fun s _ => Subdivision.faceMean s

/-- Independence, closure under faces, the empty cell and geometric
intersection along shared vertices are fields of GeometricComplex. -/
abbrev TriangulatesType := {n : ℕ} → ComplexIn n → Set (Point n) → Prop
def TriangulatesValue : TriangulatesType := fun K A =>
  complexSupport K = A ∧
  ∀ s ∈ K.cells, ∀ t ∈ K.cells, s ≠ t →
    Disjoint (intrinsicInterior ℝ (cellHull s)) (intrinsicInterior ℝ (cellHull t))

abbrev IsTriangulationType := {n : ℕ} → ComplexIn n → Prop
def IsTriangulationValue : IsTriangulationType := fun {n} K =>
  TriangulatesValue K (deltaValue n)

/-- A vertex test suffices since the original face is convex. -/
abbrev restrictFaceType := {n : ℕ} → ComplexIn n → Finset (Fin (n + 1)) → ComplexIn n
def restrictFaceValue : restrictFaceType := fun {n} K I =>
  { cells := K.cells.filter (fun s => (s : Set (Point n)) ⊆ originalFaceValue I)
    empty_mem := by simp [K.empty_mem]
    independent := by
      intro s hs
      exact K.independent s (Finset.mem_filter.mp hs).1
    face_closed := by
      intro s hs t ht
      obtain ⟨hs, hI⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨K.face_closed s hs t ht, fun _ hx => hI (ht hx)⟩
    inter_eq := by
      intro s hs t ht
      exact K.inter_eq s (Finset.mem_filter.mp hs).1 t (Finset.mem_filter.mp ht).1 }

abbrev FaceCompatibleType := {n : ℕ} → ComplexIn n → Prop
def FaceCompatibleValue : FaceCompatibleType := fun K =>
  IsTriangulationValue K ∧ ∀ I, TriangulatesValue (restrictFaceValue K I) (originalFaceValue I)

abbrev meshType := {n : ℕ} → ComplexIn n → ℝ
def meshValue : meshType := fun K => D10Topology.Ch17.mesh K

def empty_diameter : Prop := ∀ n : ℕ, cellDiameter (∅ : Cell n) = 0

abbrev topCellsType := {n : ℕ} → ComplexIn n → Finset (Cell n)
def topCellsValue : topCellsType := fun {n} K => K.cells.filter (fun s => s.card = n + 1)

abbrev LabelingType := {n : ℕ} → ComplexIn n → Type
abbrev LabelingValue : LabelingType := fun {n} K =>
  {v : Point n // v ∈ vertices K} → Fin (n + 1)

abbrev PositiveLabelsType := {n : ℕ} → (K : ComplexIn n) → LabelingValue K → Prop
def PositiveLabelsValue : PositiveLabelsType := fun K l =>
  ∀ v : {v // v ∈ vertices K}, 0 < v.val (l v)

abbrev cellLabelsType := {n : ℕ} → (K : ComplexIn n) → LabelingValue K →
  (s : Cell n) → s ∈ K.cells → Finset (Fin (n + 1))
def cellLabelsValue : cellLabelsType := fun {n} K l s hs =>
  s.attach.image fun v : s => l ⟨v.val, by
    change v.val ∈ K.cells.biUnion id
    exact Finset.mem_biUnion.mpr ⟨s, hs, v.property⟩⟩

abbrev FullyLabeledType := {n : ℕ} → (K : ComplexIn n) → LabelingValue K → Cell n → Prop
def FullyLabeledValue : FullyLabeledType := fun {n} K l s =>
  ∃ hs : s ∈ K.cells, s.card = n + 1 ∧ cellLabelsValue K l s hs = Finset.univ

abbrev fullyLabeledCellsType := {n : ℕ} → (K : ComplexIn n) → LabelingValue K → Finset (Cell n)
def fullyLabeledCellsValue : fullyLabeledCellsType := fun K l =>
  K.cells.filter (FullyLabeledValue K l)

end Specs.PC2D1.TOP01
