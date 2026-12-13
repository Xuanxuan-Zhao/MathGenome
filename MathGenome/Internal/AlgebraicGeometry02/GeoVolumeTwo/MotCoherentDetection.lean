import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentDetection
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentGluing
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCoherentHigher
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentConeTools

import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentGluing
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.MotCoherentHigher
open CategoryTheory
universe u

namespace GeoVolumeTwo.MotCoherentDetection
open Mot MotSite Mot.Motivic Mot.Relations SSet Components
open MotMappingCore.Pointwise

private lemma goodOfEvaluations {k : Type u} [Field k] (M : Model k) (D : Components.Family k)
    (weak : ∀ (E : TestArrow M D) (X : Site k),
      Mot.WeakEquivalence (Filtered.action (atStage E.edge (node X))))
    {s t : Vertex (P k)} (e : Edge s t)
    (hs : Local (maps M.empty ∪ maps M.squares) s)
    (ht : Local (maps M.empty ∪ maps M.squares) t)
    (hg : ∀ X x, Inverts {e.edge} (Components.restrict x ≫ D X x)) :
    Good e.edge := by
  obtain ⟨U, rfl⟩ := MotFiltered.namedSurjective s
  obtain ⟨V, rfl⟩ := MotFiltered.namedSurjective t
  let E : TestArrow M D := ⟨U, V, e, hs, ht, hg⟩
  have := MotMappingCore.spaces.{u}.1
  apply MotMappingCore.Pointwise.detect
  intro j
  obtain ⟨X, rfl⟩ := nodes j
  exact Evaluation.goodOfWeak (atStage E.edge (node X)) (weak E X)

/-- Assemble coherent Nisnevich detection using the same colimit functors
for the component and higher homotopy tests. -/
theorem detection_conditional
    (components : Expected.componentSurjectivity.{u})
    (higher : Expected.higher.{u}) : Expected.detection.{u} := by
  intro k _ M D hD a hs ht hg
  have surj := components k M D hD
  exact goodOfEvaluations M D (higher k M D hD surj) (Edge.mk' a) hs ht hg

end GeoVolumeTwo.MotCoherentDetection

universe v8_closure_b3c17c27400034ee_u0
theorem _root_.«GeoVolumeTwo».«MotCoherentDetection».«detection» : _root_.«GeoVolumeTwo».«MotCoherentDetection».«Expected».«detection».{v8_closure_b3c17c27400034ee_u0} :=
  @_root_.«GeoVolumeTwo».«MotCoherentDetection».«detection_conditional».{v8_closure_b3c17c27400034ee_u0} (@_root_.«GeoVolumeTwo».«MotCoherentDetection».«componentSurjectivity».{v8_closure_b3c17c27400034ee_u0}) (@_root_.«GeoVolumeTwo».«MotCoherentDetection».«higher».{v8_closure_b3c17c27400034ee_u0})
