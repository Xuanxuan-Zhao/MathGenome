import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.GroupData
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.SmoothFactorial
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.FiniteNorm
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.CartierDivisorRestrictionSequences
import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open SchemeFoundations.DivisorSpecs SchemeFoundations.LineBundleSpecs Opposite
open Specs.SchemeFoundations.RepresentableProjectivePoints (pullSection)
open Specs.SchemeFoundations.CartierDivisorRestrictionSequences (RepresentsEffective)
open GeoVolumeTwo (SchemeOverRing schemeDimension)
open MonObj GrpObj
open scoped CategoryTheory.Obj
open Specs.GeoVolumeTwo.FiniteNorm
universe u
noncomputable section
namespace Specs.GeoVolumeTwo.GroupBoundary
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] (G : SchemeOverRing k) [GrpObj G]

abbrev Point (X : SchemeOverRing k) := 𝟙_ (SchemeOverRing k) ⟶ X
abbrev space (k : Type u) [Field k] (r : ℕ) : SchemeOverRing k :=
  Over.mk (Spec.map (CommRingCat.ofHom (MvPolynomial.C : k →+* MvPolynomial (Fin r) k)))

structure Chart (r : ℕ) where
  a : Γ((space k r).left, ⊤)
  W : SchemeOverRing k
  j : W ⟶ G
  embedding : IsOpenImmersion j.left
  affine : IsAffine W.left
  inhabited : Nonempty W.left
  q : W ⟶ Over.mk (((space k r).left.basicOpen a).ι ≫ (space k r).hom)
  finite : FiniteFree q.left
  etale : Etale q.left
  onto : Surjective q.left

variable {G} {r : ℕ} (C : Chart G r)
abbrev Chart.V : SchemeOverRing k :=
  Over.mk (((space k r).left.basicOpen C.a).ι ≫ (space k r).hom)
abbrev Chart.p := Limits.pullback.snd C.q.left (snd G C.V).left
def Chart.translate : Limits.pullback C.q.left (snd G C.V).left ⟶ G.left :=
  let T := Over.mk (C.p ≫ (G ⊗ C.V).hom)
  let g : T ⟶ G := Over.homMk (C.p ≫ (fst G C.V).left) (by rw [Category.assoc, Over.w]; rfl)
  let w : T ⟶ C.W := Over.homMk (Limits.pullback.fst _ _) (by
    change _ = C.p ≫ (G ⊗ C.V).hom
    rw [← Over.w C.q, ← Category.assoc, Limits.pullback.condition, Category.assoc, Over.w])
  (g * (w ≫ C.j)).left

def sliceMap (G : SchemeOverRing k) {V : SchemeOverRing k} (v : Point V) :=
  (lift (𝟙 G) (toUnit G ≫ v)).left

def rightTranslate {G : SchemeOverRing k} [GrpObj G] (w : Point G) :=
  ((𝟙 G) * (toUnit G ≫ w)).left

structure Boundary (G : SchemeOverRing k) [IsIntegral G.left] where
  U : G.left.Opens
  affine : IsAffineOpen U
  inhabited : Nonempty U
  I : EffectiveCartier G.left
  support : (I.val.support : Set G.left) = (U : Set G.left)ᶜ
  D : CartierDiv G.left
  represents : RepresentsEffective I D
  line : IsLineBundle (associatedModule D)
  s : FractionalSection D ⊤
  one : ∀ x, fractionalValue s x = 1

variable [IsIntegral G.left] (B : Boundary G)
abbrev Boundary.sectionOne := (toAssociatedModule B.D).app (op (⊤ : G.left.Opens)) B.s
abbrev moved := (Scheme.Modules.pullback C.translate).obj (associatedModule B.D)
abbrev movedSection := pullSection C.translate (M := associatedModule B.D) (V := ⊤) B.sectionOne

def locus (h : IsLineBundle (moved C B)) (N : Norm C.p ⟨_, h⟩)
    (v : Point C.V) : G.left.Opens :=
  sliceMap G v ⁻¹ᵁ nonvanishing (M := N.line.val) (U := ⊤) (N.normSection (movedSection C B))

def family : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (G : SchemeOverRing k) [GrpObj G]
    [Smooth G.hom] [IsProper G.hom] [ConnectedSpace G.left]
    (r : ℕ), 0 < r → schemeDimension G.left = r →
    ∃ (_ : IsIntegral G.left) (B : Boundary G) (C : Chart G r)
      (_ : FiniteFree C.p) (h : IsLineBundle (moved C B)) (N : Norm C.p ⟨_, h⟩),
      (∀ v : Point C.V, IsAffineOpen (locus C B h N v) ∧
        ∀ x : G.left, x ∈ locus C B h N v ↔
          ∀ w : Point C.W, w ≫ C.q = v → rightTranslate (w ≫ C.j) x ∈ B.U) ∧
      (⨆ v : Point C.V, locus C B h N v) = ⊤
end Specs.GeoVolumeTwo.GroupBoundary
