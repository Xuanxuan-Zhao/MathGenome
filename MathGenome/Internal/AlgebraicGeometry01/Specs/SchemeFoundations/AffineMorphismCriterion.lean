import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeSpectrum
import Mathlib.AlgebraicGeometry.Morphisms.Affine

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

universe u

namespace Specs.SchemeFoundations.AffineMorphismCriterion

open QuasiCoherentAffineTest RelativeSpectrum

/-- Affineness can be checked on one affine open cover of the target. -/
def affine_local_test : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S),
    (IsAffineHom f ↔ ∀ U : S.Opens, IsAffineOpen U → IsAffineOpen (f ⁻¹ᵁ U)) ∧
    (IsAffineHom f ↔
      ∃ (I : Type u) (U : I → S.Opens), IsOpenCover U ∧
        ∀ i, IsAffineOpen (U i) ∧ IsAffineOpen (f ⁻¹ᵁ U i))

/-- The direct image of the structure sheaf, with the algebra structure induced by the morphism. -/
def affine_pushforward_quasiCoherent : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsAffineHom f →
    IsQCAlgebra (testAlgebra (Over.mk f))

/-- The comparison obtained from the identity of the pushed-forward algebra is an
isomorphism over the base. -/
def affine_reconstruction : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsAffineHom f →
    ∀ hB : IsQCAlgebra (testAlgebra (Over.mk f)),
      let B : QCAlgebra S := ⟨testAlgebra (Over.mk f), hB⟩
      let P := relativeSpectrum S B
      Nonempty ((tests B.obj).RepresentableBy P) ∧
        ∀ r : (tests B.obj).RepresentableBy P,
          IsIso ((r.homEquiv (X := Over.mk f)).symm (𝟙 B.obj))

set_option backward.isDefEq.respectTransparency false in
/-- The component of the chart identification on a section ring is pullback along the
chart map, expressed in the coordinates of its spectrum. -/
noncomputable def chartSectionsMap {S : Scheme.{u}} {B : AlgebraSheaf S} {P : Over S}
    (G : Gluing B P) (U : S.affineOpens) :
    (algebraSections (testAlgebra P) U.1).right ⟶ (algebraSections B U.1).right :=
  (G.ι.app U).appLE (P.hom ⁻¹ᵁ U.1) ⊤ (by
    rw [← Scheme.Hom.comp_preimage, ← (G.isPullback U).w]
    rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]; simp) ≫ (Scheme.ΓSpecIso _).hom

/-- The relative spectrum is affine, and its direct image algebra is identified with the
original algebra by the section maps from its affine charts. -/
def relative_spectrum_affine : Prop :=
  ∀ (S : Scheme.{u}) (B : QCAlgebra S),
    let P := relativeSpectrum S B
    IsAffineHom P.hom ∧
      ∀ G : Gluing B.obj P,
        ∃! e : testAlgebra P ≅ B.obj,
          ∀ U : S.affineOpens, e.hom.right.hom.app (op U.1) = chartSectionsMap G U

def affine_restrict : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsAffineHom f →
    ∀ U : S.Opens, IsAffineHom (f ∣_ U)

def affine_comp : Prop :=
  ∀ {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S),
    IsAffineHom f → IsAffineHom g → IsAffineHom (f ≫ g)

end Specs.SchemeFoundations.AffineMorphismCriterion
