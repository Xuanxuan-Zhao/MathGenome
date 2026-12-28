import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND07.D02_02
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND07.GenericPoints

universe u
namespace JointFoundations.FND07
open TopologicalSpace Frames PointTopology
open Specs.JointFoundations.FND07.PointTopology (pointTopology)

variable {X : Type u} [TopologicalSpace X]

def neighborhoodPoint (x : X) : Point (Opens X) :=
  Specs.JointFoundations.FND07.neighborhoodPoint x

theorem neighborhoodBijective (X : Type u) [TopologicalSpace X] :
    Function.Bijective (neighborhoodPoint (X := X)) ↔ IsSober X := by
  obtain ⟨e, he, _⟩ := closedPointEquiv X
  let c : X → {C : Set X // IsIrreducibleClosed C} :=
    fun x => ⟨closure {x}, isClosed_closure, isIrreducible_singleton.closure⟩
  have eval (x : X) : neighborhoodPoint x = e (c x) := by
    apply FrameHom.ext
    intro U
    apply propext
    change x ∈ U ↔ e (c x) U
    rw [he]
    change x ∈ U ↔ (closure {x} ∩ (U : Set X)).Nonempty
    rw [closure_inter_open_nonempty_iff U.isOpen]
    simp
  have fiber (C : {C : Set X // IsIrreducibleClosed C}) :
      (∃! x, neighborhoodPoint x = e C) ↔ ∃! x : X, closure {x} = C.val := by
    apply existsUnique_congr
    intro x
    rw [eval, e.injective.eq_iff]
    exact Subtype.ext_iff
  rw [Function.bijective_iff_existsUnique]
  constructor
  · exact fun h C hC => (fiber ⟨C, hC⟩).mp (h _)
  · intro h p
    obtain ⟨C, rfl⟩ := e.surjective p
    exact (fiber C).mpr (h C.val C.property)

theorem neighborhoodHomeomorph (X : Type u) [TopologicalSpace X] :
    letI := pointTopology (Opens X)
    IsHomeomorph (neighborhoodPoint (X := X)) ↔ IsSober X := by
  let _ := pointTopology (Opens X)
  rw [← neighborhoodBijective]
  refine ⟨fun h => h.bijective, fun h => ⟨?_, ?_, h⟩⟩
  · apply continuous_def.mpr
    intro V hv
    obtain ⟨U, rfl⟩ := (sigmaOpen V).mp hv
    exact U.isOpen
  · intro U hu
    let V : Opens X := ⟨U, hu⟩
    change IsOpen (neighborhoodPoint '' (neighborhoodPoint ⁻¹' sigma V))
    rw [Set.image_preimage_eq _ h.2]
    exact (sigmaOpen _).mpr ⟨V, rfl⟩

theorem pointsSober (L : Type u) [Order.Frame L] :
    letI := pointTopology L
    IsSober (Point L) := by
  let _ := pointTopology L
  obtain ⟨f, surj, hf⟩ := sigmaSurjection L
  apply (neighborhoodBijective (Point L)).mp
  have mem (p : Point L) (a : L) : neighborhoodPoint p (f a) ↔ p a := by
    change p ∈ (f a : Set (Point L)) ↔ p a
    rw [hf]
    rfl
  constructor
  · intro p q h
    apply FrameHom.ext
    intro a
    apply propext
    rw [← mem p, ← mem q, h]
  · intro G
    refine ⟨G.comp f, FrameHom.ext fun U => ?_⟩
    obtain ⟨a, rfl⟩ := surj U
    exact propext (mem (G.comp f) a)

theorem opensSpatial (X : Type u) [TopologicalSpace X] : Spatial (Opens X) := by
  intro U V h
  apply Opens.ext
  exact Set.ext fun x => Set.ext_iff.mp h (neighborhoodPoint x)

end JointFoundations.FND07
