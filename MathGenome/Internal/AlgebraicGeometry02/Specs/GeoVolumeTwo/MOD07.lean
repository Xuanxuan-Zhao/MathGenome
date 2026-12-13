import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.Algebra.Torsor.Defs
import Mathlib.CategoryTheory.IsomorphismClasses
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ArtinLift
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ZCoh

open AlgebraicGeometry CategoryTheory GeoVolumeTwo GeoVolumeTwo.Deformations
universe u
namespace Specs.GeoVolumeTwo.MOD07

def proper : Prop :=
  ∀ {k : Type u} [Field k] {B : ArtinBase k}
    {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom] (D : Deformation X B),
      IsProper D.space.hom

end Specs.GeoVolumeTwo.MOD07

noncomputable section
namespace GeoVolumeTwo.MOD07
open Deformations ArtinLift SchemeFoundations.DerivedSchemeSections
open scoped TensorProduct
variable {k : Type u} [Field k] (X : SchemeOverRing k)
attribute [local instance] sectionAlgebra

/-- Identify an O-module with derivations on all opens, including the
module action and restriction maps. -/
def IdentifiesTangent (F : X.left.Modules)
    (E : ∀ U : X.left.Opens, ((sections U ⋙ baseScalars X.hom U).obj F) ≃ₗ[k]
      tangentSections X U) : Prop :=
    (∀ (U V : X.left.Opens) (h : V ≤ U) (s : (sections U).obj F),
      E V ((sectionsRestriction h).app F s) = restrictTangent X h (E U s)) ∧
    ∀ (U : X.left.Opens) (f : Γ(X.left,U)) (s : (sections U).obj F)
      (V : Set.Iic U) (x : Γ(X.left,V.val)),
      (E U (f • s)).val V x = restrictSection X V.property f * (E U s).val V x

def RepresentsTangent (F : X.left.Modules) : Prop :=
  ∃ E, IdentifiesTangent X F E

variable {A B : ArtinBase k}

abbrev tangentH (F : X.left.Modules) (e : SmallExtension A B) (q : ℕ) :=
  ((baseCohomology X.hom ⊤ q).obj F) ⊗[k] coeff e

end GeoVolumeTwo.MOD07

namespace GeoVolumeTwo.MOD07.Reduction
open Deformations ArtinLift Topology
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] (D : Deformation X B)

def point : X.left ⟶ D.space.left := D.marking.inv.left ≫ projection D.space (closedPoint B)

instance closed_point : IsClosedImmersion (closedPoint B) :=
  IsClosedImmersion.spec_of_surjective _ fun x => ⟨algebraMap k _ x,B.residue.commutes x⟩

instance point_closed : IsClosedImmersion (point D) := by
  unfold point projection
  infer_instance

lemma point_homeomorph : IsHomeomorph (point D) := by
  have h : Surjective (closedPoint B) := by
    constructor
    intro x
    have := Ring.KrullDimLE.subsingleton_primeSpectrum B.ring
    exact ⟨(⟨⊥,inferInstance⟩ : PrimeSpectrum k),@Subsingleton.elim (PrimeSpectrum B.ring) _ _ _⟩
  have : Surjective (point D) := by
    unfold point projection
    infer_instance
  exact isHomeomorph_iff_isEmbedding_surjective.mpr ⟨(point D).isEmbedding,(point D).surjective⟩

def thickOpen : X.left.Opens ≃o D.space.left.Opens where
  toFun V := ⟨point D '' V,(point_homeomorph D).isOpenMap _ V.isOpen⟩
  invFun V := point D ⁻¹ᵁ V
  left_inv _ := TopologicalSpace.Opens.ext
    (Set.preimage_image_eq _ (point_homeomorph D).injective)
  right_inv _ := TopologicalSpace.Opens.ext
    (Set.image_preimage_eq _ (point_homeomorph D).surjective)
  map_rel_iff' := Set.image_subset_image_iff (point_homeomorph D).injective

lemma thick_preimage (U : X.left.Opens) : point D ⁻¹ᵁ thickOpen D U = U :=
  (thickOpen D).symm_apply_apply U

abbrev oldRing (W : X.left.affineOpens) := Γ(D.space.left,thickOpen D W.val)

def oldReduction (W : X.left.affineOpens) : oldRing D W →+* Γ(X.left,W.val) :=
  ((point D).appLE _ _ (thick_preimage D W.val).ge).hom

variable {D} {e : SmallExtension A B}

/-- A chart of a smooth lift with the given marked reduction over one
open of the special fibre. The kernel equality cuts out the base change. -/
structure Piece (e : SmallExtension A B) (D : Deformation X B) (U : X.left.Opens) where
  Y : SchemeOverRing A.ring
  smooth : Smooth Y.hom
  Z : Scheme.{u}
  j : Z ⟶ D.space.left
  [opened : IsOpenImmersion j]
  range : j.opensRange = thickOpen D U
  i : Z ⟶ Y.left
  [closed : IsClosedImmersion i]
  w : i ≫ Y.hom = j ≫ D.space.hom ≫ inclusion e
  ker : i.ker = (inclusion e).ker.comap Y.hom
  homeo : IsHomeomorph i

attribute [instance] Piece.opened Piece.closed Piece.smooth
namespace Piece
variable {U : X.left.Opens} (P : Piece e D U) {V W : X.left.affineOpens}

def region (W : X.left.affineOpens) : P.Y.left.Opens :=
  ⟨P.i '' (P.j ⁻¹ᵁ thickOpen D W.val : P.Z.Opens),P.homeo.isOpenMap _ (TopologicalSpace.Opens.isOpen _)⟩

lemma mono (a : W.val ≤ V.val) : P.region W ≤ P.region V :=
  Set.image_mono (fun x hx => (thickOpen D).monotone a (show P.j x ∈ thickOpen D W.val from hx))

lemma pre (W : X.left.affineOpens) :
    P.i ⁻¹ᵁ P.region W = P.j ⁻¹ᵁ thickOpen D W.val :=
  TopologicalSpace.Opens.ext (Set.preimage_image_eq _ P.homeo.injective)

lemma leRange (h : W.val ≤ U) : thickOpen D W.val ≤ P.j.opensRange := by
  rw [P.range]; exact (thickOpen D).monotone h

def reduce (h : W.val ≤ U) : Γ(P.Y.left,P.region W) ⟶ oldRing D W :=
  have := P.j.isIso_app _ (P.leRange h)
  P.i.appLE _ _ (P.pre W).ge ≫ inv (P.j.app (thickOpen D W.val))

def res (a : W.val ≤ V.val) :=
  P.Y.left.presheaf.map (homOfLE (P.mono a)).op

end Piece
end GeoVolumeTwo.MOD07.Reduction

namespace GeoVolumeTwo.MOD07.Compare
open scoped TensorProduct
variable {k : Type u} [Field k] {N : Type u} [AddCommGroup N] [Module k N] {n : ℕ}

def tensorCoords (M : Type u) [AddCommGroup M] [Module k M] (b : Module.Basis (Fin n) k N) :
    M ⊗[k] N ≃ₗ[k] (Fin n → M) :=
  TensorProduct.equivFinsuppOfBasisRight (M := M) b ≪≫ₗ
    Finsupp.linearEquivFunOnFinite k _ (Fin n)

end GeoVolumeTwo.MOD07.Compare

namespace GeoVolumeTwo.MOD07
open Reduction Deformations ArtinLift SchemeFoundations.DerivedSchemeSections
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open Specs.SchemeFoundations.AffineCoverCohomology
open scoped TensorProduct
attribute [local instance] sectionAlgebra
variable {k : Type u} [Field k] {A B : ArtinBase k} {X : SchemeOverRing k}
  [Smooth X.hom] [IsProper X.hom] {e : SmallExtension A B} {D : Deformation X B}
  {J : Type u} [LinearOrder J] {U : J → X.left.Opens}

abbrev PieceRing {V : X.left.Opens} (P : Piece e D V) (W : X.left.affineOpens) :=
  Γ(P.Y.left,P.region W)

def baseMap {V : X.left.Opens} (P : Piece e D V) (W : X.left.affineOpens) :
    A.ring →+* PieceRing P W := chartMap (B := A) P.Y (P.region W)

/-- Marked pair identifications, including their restrictions to affine
subopens of the overlap. There is no cocycle condition here. -/
structure Overlaps (P : ∀ i, Piece e D (U i)) where
  pair : ∀ {i j}, i < j → ∀ (W : X.left.affineOpens), W.val ≤ U i → W.val ≤ U j →
    PieceRing (P i) W ≃+* PieceRing (P j) W
  over : ∀ {i j} (a : i < j) W hi hj r,
    pair a W hi hj (baseMap (P i) W r) = baseMap (P j) W r
  marked : ∀ {i j} (a : i < j) W hi hj x,
    (P j).reduce hj (pair a W hi hj x) = (P i).reduce hi x
  restrict : ∀ {i j} (a : i < j) {V W : X.left.affineOpens} (h : W.val ≤ V.val)
    (hi : V.val ≤ U i) (hj : V.val ≤ U j) x,
    (P j).res h (pair a V hi hj x) = pair a W (h.trans hi) (h.trans hj) ((P i).res h x)

abbrev SectionsEquiv (X : SchemeOverRing k) (F : X.left.Modules) :=
  ∀ W : X.left.Opens, ((sections W ⋙ baseScalars X.hom W).obj F) ≃ₗ[k] tangentSections X W

variable {F : X.left.Modules} (E : SectionsEquiv X F)
  {n : ℕ} (b : Module.Basis (Fin n) k (coeff e))

/-- On each triple, the composite minus the direct identification is the
derivation given by the indicated sections in kernel coordinates. Its value
is independent of the lifts of the coefficient functions. -/
def TripleDefects [X.left.IsSeparated] (ha : ∀ i, IsAffineOpen (U i))
    (P : ∀ i, Piece e D (U i)) (p : Overlaps P)
    (z : Fin n → term U (coefficientPresheaf (X := X) F) 2) : Prop :=
  ∀ t : Fin 3 ↪o J,
    let i := t 0
    let j := t 1
    let l := t 2
    let a := t.strictMono (show (0 : Fin 3) < 1 by decide)
    let c := t.strictMono (show (1 : Fin 3) < 2 by decide)
    let W : X.left.affineOpens := ⟨_,((ha i).inf (ha j)).inf (ha l)⟩
    let hi : W.val ≤ U i := inf_le_left.trans inf_le_left
    let hj : W.val ≤ U j := inf_le_left.trans inf_le_right
    let hl : W.val ≤ U l := inf_le_right
    let h : W.val ≤ tupleOpen U t := by
      apply le_iInf
      intro r
      fin_cases r
      · exact hi
      · exact hj
      · exact hl
    ∀ (x : PieceRing (P i) W) (y : Fin n → PieceRing (P l) W),
      (∀ r, oldReduction D W ((P l).reduce hl (y r)) =
        (E (tupleOpen U t) (z r t)).val ⟨W.val,h⟩ (oldReduction D W ((P i).reduce hi x))) →
      p.pair c W hj hl (p.pair a W hi hj x) =
        p.pair (a.trans c) W hi hl x + ∑ r, baseMap (P l) W (b r).val * y r

attribute [local instance] HasDerivedCategory.standard

/-- One class represents every choice. The ordered Čech comparison is
required to come from the two resolution augmentations. The homology
inclusion in opcycles checks the class of the displayed cocycle. -/
def RepresentsObstruction (F : X.left.Modules) (e : SmallExtension A B)
    (D : Deformation X B) (o : tangentH X F e 2) : Prop :=
  ∃ (_ : X.left.IsSeparated) (E : SectionsEquiv X F),
    IdentifiesTangent X F E ∧
    ∀ {J : Type u} [LinearOrder J] [Fintype J] (U : J → X.left.Opens),
    ∀ (ha : ∀ i, IsAffineOpen (U i)), iSup U = ⊤ →
      ∃ α : ∀ q : ℕ, (baseCohomology X.hom ⊤ q).obj F ≅ ((orderedCechValue X.hom U).obj F).homology q,
        (∀ R : InjectiveResolution F, IsResolutionComparison X.hom U R α) ∧
        Nonempty (∀ i, Piece e D (U i)) ∧
        ∀ P : ∀ i, Piece e D (U i), Nonempty (Overlaps P) ∧
          ∀ (p : Overlaps P) {n : ℕ} (b : Module.Basis (Fin n) k (coeff e)),
            let C := (orderedCechValue X.hom U).obj F
            ∃ z : Fin n → term U (coefficientPresheaf (X := X) F) 2,
              TripleDefects E b ha P p z ∧
              ∀ r, C.d 2 3 (z r) = 0 ∧
                C.homologyι 2 ((α 2).hom (Compare.tensorCoords _ b o r)) = C.pOpcycles 2 (z r)

end GeoVolumeTwo.MOD07

namespace Specs.GeoVolumeTwo.MOD07
open _root_.GeoVolumeTwo.MOD07 _root_.GeoVolumeTwo.Deformations

def tangent : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k), (tangentPresheaf X).IsSheaf

def tangent_exists : Prop :=
  ∀ {k : Type u} [Field k] (X : SchemeOverRing k) [Smooth X.hom],
    ∃ F : X.left.Modules, RepresentsTangent X F ∧ F.IsQuasicoherent

def classificationAt {k : Type u} [Field k] {X : SchemeOverRing k}
    [Smooth X.hom] [IsProper X.hom] (F : X.left.Modules)
    {A B : ArtinBase k} (e : SmallExtension A B) (D : Deformation X B)
    (o : tangentH X F e 2) : Prop :=
  (o = 0 ↔ Nonempty (Lift e D)) ∧
  (∀ l : Lift e D, IsProper l.family.space.hom) ∧
  (∃ diff : Lift e D → Lift e D → tangentH X F e 1,
    (∀ l, Function.Surjective (diff l)) ∧
    (∀ l m, diff l m = 0 ↔ Nonempty (l ⟶ m)) ∧
    (∀ l m n, diff l n = diff l m + diff m n) ∧
    (o = 0 → ∃ t : AddTorsor (tangentH X F e 1) (Quotient (isIsomorphicSetoid (Lift e D))),
      ∀ l m, t.vsub (Quotient.mk _ m) (Quotient.mk _ l) = diff l m)) ∧
  ∀ l : Lift e D, ∃ a : (l ⟶ l) ≃ tangentH X F e 0,
    ∀ f g, a (f ≫ g) = a f + a g

def classification {k : Type u} [Field k] {X : SchemeOverRing k}
    [Smooth X.hom] [IsProper X.hom] (F : X.left.Modules)
    {A B : ArtinBase k} (e : SmallExtension A B) (D : Deformation X B) : Prop :=
  ∃ o : tangentH X F e 2, RepresentsObstruction F e D o ∧ classificationAt F e D o

/-- The difference function presents a simply transitive action on
isomorphism classes. Endomorphisms in the marked groupoid are invertible. -/
def smallExtensions : Prop :=
  ∀ {k : Type u} [Field k] {X : SchemeOverRing k} [Smooth X.hom] [IsProper X.hom],
    ∃ F : X.left.Modules, RepresentsTangent X F ∧ F.IsQuasicoherent ∧
    ∀ {A B : ArtinBase k} (e : SmallExtension A B) (D : Deformation X B),
      classification F e D

end Specs.GeoVolumeTwo.MOD07
