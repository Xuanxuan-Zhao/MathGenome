import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotCorr
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.AlgebraicGeometry.Geometrically.Connected

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open SchemeFoundations.ChowCycleSpecs
open Specs.SchemeFoundations.ChowFirstChernAction (cycleClass)
open scoped TensorProduct AlgebraicGeometry
universe u
noncomputable section
namespace GeoVolumeTwo.MOT01
open MotProduct MotCorr
variable {k : Type u} [Field k]

abbrev pt (k : Type u) [Field k] (h : ClassicallyProjective (𝟙 (Spec (.of k))))
    (d : PureDimensional (Spec (.of k)) 0) : Variety k :=
  ⟨_, 𝟙 _, inferInstance, h, inferInstance, inferInstance, 0, d⟩

abbrev forward {X Y : Variety k} (f : Mor X Y) : X.space ⟶ pair X Y :=
  pullback.lift (𝟙 _) f.val (by rw [Category.id_comp, f.property])

def IsGraph {X Y : Variety k} (f : Mor X Y) {m n : ℤ} (a : Arrow X Y m n) : Prop :=
  ∃ _ : IsClosedImmersion (forward f),
    HEq a ((1 : ℚ) ⊗ₜ[ℤ] cycleClass _ (closedCycle X.dim (forward f)))

/-- The inverse matrix equations for the three summands. The middle
inclusion and projection are both represented by the complement e. -/
def Decomposition (D : Operations k) {C S : Variety k}
    (r : Arrow C S 0 0) (i : Arrow S C 0 0)
    (s : Arrow C S 0 (-1)) (j : Arrow S C (-1) 0) : Prop :=
  let a := D.comp r i
  let b := D.comp s j
  let Δ := D.trans (ident C) 0
  let e := Δ - a - b
  D.comp i r = D.trans (ident S) 0 ∧ D.comp j s = D.trans (ident S) (-1) ∧
  D.comp i s = 0 ∧ D.comp j r = 0 ∧
  D.comp a a = a ∧ D.comp b b = b ∧ D.comp a b = 0 ∧ D.comp b a = 0 ∧
  D.comp e e = e ∧ D.comp i e = 0 ∧ D.comp j e = 0 ∧
  D.comp e r = 0 ∧ D.comp e s = 0 ∧ a + e + b = Δ ∧
  (Nonempty (Over.mk C.p ≅ projectiveSpace (Spec (.of k)) 1) → e = 0)

def Curves (D : Operations k) : Prop :=
  ∃ h d, let S := pt k h d
         ∀ (C : Variety k), C.dim = 1 → GeometricallyConnected C.p →
           ∀ (c : Mor S C),
             let p : Mor C S := ⟨C.p, Category.comp_id _⟩
             ∃ (s : Arrow C S 0 (-1)) (j : Arrow S C (-1) 0),
               IsGraph p s ∧ IsGraph c j ∧
               D.comp (D.trans c 0) (D.trans p 0) = D.trans (seq p c) 0 ∧
               IsGraph (seq p c) (D.comp s j) ∧
               Decomposition D (D.trans c 0) (D.trans p 0) s j
end GeoVolumeTwo.MOT01

namespace Specs.GeoVolumeTwo.MOT01
open _root_.GeoVolumeTwo _root_.GeoVolumeTwo.MotProduct _root_.GeoVolumeTwo.MotCorr
def statement : Prop :=
  ∃ M : Family.{u}, Good M ∧ ∀ (k : Type u) [Field k],
    ∃ (P : Products k) (D : Operations k), Formula D P M ∧ GraphFormula D ∧
      _root_.GeoVolumeTwo.MotCorr.Laws D ∧ Completion D ∧ _root_.GeoVolumeTwo.MOT01.Curves D
end Specs.GeoVolumeTwo.MOT01
