import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines
import Mathlib.CategoryTheory.Groupoid
import Mathlib.Topology.Sheaves.Functors

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
noncomputable section
namespace GeoVolumeTwo

variable {X Y : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (h : i.ker ^ 2 = ⊥)

/-- The closed embedding identifies the two spaces since the square of its
ideal has full vanishing locus. -/
def thickeningHomeomorph (h : i.ker ^ 2 = ⊥) : X ≃ₜ Y :=
  i.isClosedEmbedding.isEmbedding.toHomeomorphOfSurjective (by
    rw [← Set.range_eq_univ, ← i.isClosedEmbedding.isClosed_range.closure_eq,
      ← i.support_ker, ← i.ker.support_pow 2 (by decide), h]
    simp)

/-- The additive kernel of O_Y → i_* O_X transported back to X. -/
def thickeningIdeal (h : i.ker ^ 2 = ⊥) : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u} :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u}
    (TopCat.isoOfHomeo (thickeningHomeomorph i h)).inv).obj
      (kernel (C := Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u})
        ((sheafCompose _ (forget₂ RingCat AddCommGrpCat.{u})).map
        i.toRingCatSheafHom))

structure MarkedLineLift (i : X ⟶ Y) [IsClosedImmersion i] (_h : i.ker ^ 2 = ⊥)
    (L : LineBundle X) where
  line : LineBundle Y
  marking : (modulePullback i).obj line.val ≅ L.val

namespace MarkedLineLift
variable {i h} {L : LineBundle X}

abbrev Arrow (A B : MarkedLineLift i h L) :=
  { e : A.line.val ≅ B.line.val //
    (modulePullback i).map e.hom ≫ B.marking.hom = A.marking.hom }

instance groupoid : Groupoid (MarkedLineLift i h L) where
  Hom := Arrow
  id A := ⟨Iso.refl _, by simp⟩
  comp f g := ⟨f.val ≪≫ g.val, by
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc, g.property, f.property]⟩
  inv f := ⟨f.val.symm, by
    apply (cancel_epi ((modulePullback i).map f.val.hom)).mp
    rw [← Category.assoc, ← Functor.map_comp, f.property]
    simp⟩
  id_comp f := by apply Subtype.ext; apply Iso.ext; simp
  comp_id f := by apply Subtype.ext; apply Iso.ext; simp
  assoc f g k := by apply Subtype.ext; apply Iso.ext; simp
  inv_comp f := by apply Subtype.ext; apply Iso.ext; simp
  comp_inv f := by apply Subtype.ext; apply Iso.ext; simp

end MarkedLineLift
end GeoVolumeTwo

namespace Specs.GeoVolumeTwo.MarkedLines
open _root_.GeoVolumeTwo

def thickeningHomeomorphType := ∀ {X Y : Scheme.{u}} (i : X ⟶ Y)
  [IsClosedImmersion i], i.ker ^ 2 = ⊥ → (X ≃ₜ Y)

def thickeningIdealType := ∀ {X Y : Scheme.{u}} (i : X ⟶ Y)
  [IsClosedImmersion i], i.ker ^ 2 = ⊥ → Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}

def MarkedLineLiftType := ∀ {X Y : Scheme.{u}} (i : X ⟶ Y)
  [IsClosedImmersion i], i.ker ^ 2 = ⊥ → LineBundle X → Type (u+1)

def markedLineLiftValue : MarkedLineLiftType.{u} := @MarkedLineLift.{u}

def groupoidType := ∀ {X Y : Scheme.{u}} {i : X ⟶ Y}
  [IsClosedImmersion i] {h : i.ker ^ 2 = ⊥} {L : LineBundle X},
  Groupoid.{u} (MarkedLineLift i h L)

end Specs.GeoVolumeTwo.MarkedLines
