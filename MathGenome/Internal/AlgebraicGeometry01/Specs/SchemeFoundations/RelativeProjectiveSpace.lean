import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProj
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeSpectrum
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveDehomogenization
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.HomogeneousChartOverlaps
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.GluedAffineLines
import Mathlib.AlgebraicGeometry.AffineSpace
import MathGenome.Internal.LinearAlgebraicGroups.Specs.LinearAlgebraicGroups.Flag.ProjectiveSpaces

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MvPolynomial HomogeneousLocalization
open Specs.SchemeFoundations

universe u

namespace Specs.SchemeFoundations.RelativeProjectiveSpace

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Polynomial sections for the graded direct sum, with coefficient restriction. -/
def polynomialSections (S : Scheme.{u}) (n : ℕ) : S.Opensᵒᵖ ⥤ CommRingCat.{u} where
  obj U := CommRingCat.of (MvPolynomial (Fin (n + 1)) (S.presheaf.obj U))
  map f := CommRingCat.ofHom (MvPolynomial.map (S.presheaf.map f).hom)
  map_id U := by
    rw [S.presheaf.map_id]
    exact CommRingCat.hom_ext (RingHom.ext MvPolynomial.map_id)
  map_comp f g := by
    rw [S.presheaf.map_comp]
    exact CommRingCat.hom_ext (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).symm)

/-- The constants in the polynomial sections. -/
def polynomialScalars (S : Scheme.{u}) (n : ℕ) : S.presheaf ⟶ polynomialSections S n where
  app _ := CommRingCat.ofHom MvPolynomial.C
  naturality _ _ _ := CommRingCat.hom_ext (MvPolynomial.map_comp_C _).symm

/-- Degree sheaves with their section identifications in the coefficient presheaf. -/
structure PolynomialPieces (S : Scheme.{u}) (n : ℕ) where
  degree : ℕ → S.Modules
  qc (d : ℕ) : (degree d).IsQuasicoherent
  sections (U : S.Opens) (d : ℕ) :
    Γ(degree d, U) ≃ₗ[Γ(S, U)] homogeneousSubmodule (Fin (n + 1)) Γ(S, U) d
  restrict {U V : S.Opens} (h : V ≤ U) (d : ℕ) (s : Γ(degree d, U)) :
    (sections V d ((degree d).presheaf.map (homOfLE h).op s) : MvPolynomial (Fin (n + 1)) Γ(S, V)) =
      MvPolynomial.map (S.presheaf.map (homOfLE h).op).hom (sections U d s : MvPolynomial (Fin (n + 1)) Γ(S, U))

/-- The standard homogeneous pieces with scalars supplied by the constants map. -/
def sectionGrading (R : Type u) [CommRing R] (n : ℕ) (d : ℕ) :
    letI : Module R (MvPolynomial (Fin (n + 1)) R) :=
      @Algebra.toModule R _ _ _ (C : R →+* MvPolynomial (Fin (n + 1)) R).toAlgebra
    Submodule R (MvPolynomial (Fin (n + 1)) R) := by
  let H := (homogeneousSubmodule (Fin (n + 1)) R d).toAddSubmonoid
  letI : Module R (MvPolynomial (Fin (n + 1)) R) :=
    @Algebra.toModule R _ _ _ (C : R →+* MvPolynomial (Fin (n + 1)) R).toAlgebra
  exact {
    __ := H
    smul_mem' := fun a x hx => by
      change IsHomogeneous (C a * x) d
      simpa only [Nat.zero_add] using (isHomogeneous_C _ a).mul hx }

set_option backward.isDefEq.respectTransparency false

open RelativeProj.QCGradedAlgebra

/-- The graded polynomial algebra, formed with the indicated degree sheaves. -/
def PolynomialPieces.algebra {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n) :
    RelativeProj.QCGradedAlgebra S where
  sections := polynomialSections S n
  scalar := polynomialScalars S n
  grading U := sectionGrading Γ(S, U) n
  graded U := { MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := Γ(S, U)) with }
  degree := D.degree
  qc := D.qc
  degreeSections U d := {
    __ := (D.sections U d).toEquiv
    map_add' := (D.sections U d).map_add
    map_smul' := fun a s => by
      apply Subtype.ext
      change (D.sections U d (a • s) : MvPolynomial (Fin (n + 1)) Γ(S, U)) =
        C a * (D.sections U d s : MvPolynomial (Fin (n + 1)) Γ(S, U))
      rw [LinearEquiv.map_smul, Submodule.coe_smul, Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  map_mem {U} {V} h {d} {x} hx :=
    MvPolynomial.IsHomogeneous.map (show x.IsHomogeneous d from hx)
      (S.presheaf.map (homOfLE h).op).hom
  degreeSections_res := D.restrict
  zero_bijective U := by
    change Function.Bijective (fun a : Γ(S, U) ↦
      (⟨C a, isHomogeneous_C _ _⟩ : sectionGrading Γ(S, U) n 0))
    refine ⟨fun a b h ↦ C_injective _ _ (congrArg Subtype.val h), fun p ↦ ?_⟩
    have hp : (p : MvPolynomial (Fin (n + 1)) Γ(S, U)).IsHomogeneous 0 := p.property
    exact ⟨_, Subtype.ext (totalDegree_eq_zero_iff_eq_C.mp
      ((totalDegree_zero_iff_isHomogeneous _).mpr hp)).symm⟩

def ProjectiveSpaceType := ∀ S : Scheme.{u}, ℕ → Over S

/-- Relative Proj of the polynomial algebra. The existence statement for the
degree sheaves supplies the witness used by this definition. -/
def projectiveSpace : ProjectiveSpaceType.{u} := by
  classical
  exact fun S n => if h : Nonempty (PolynomialPieces S n) then
    RelativeProj.relativeProj S (Classical.choice h).algebra
  else Over.mk (𝟙 S)

/-- The polynomial algebra sheaf, represented over the base by Mathlib's
affine space with its universally specified coordinate functions. -/
def polynomialSheaf (S : Scheme.{u}) (ι : Type u) : QuasiCoherentAffineTest.AlgebraSheaf S :=
  RelativeSpectrum.testAlgebra (Over.mk (AffineSpace ι S ↘ S))

def AffineSpaceType := ∀ (S : Scheme.{u}), Type u → Over S

/-- Relative spectrum of the polynomial algebra sheaf. -/
def affineSpace : AffineSpaceType.{u} := by
  classical
  exact fun S ι => if h : QuasiCoherentAffineTest.IsQCAlgebra (polynomialSheaf S ι) then
    RelativeSpectrum.relativeSpectrum S ⟨polynomialSheaf S ι, h⟩
  else Over.mk (𝟙 S)

def PolynomialPiecesStatement : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ), Nonempty (PolynomialPieces S n)

def PolynomialSheafStatement : Prop :=
  ∀ (S : Scheme.{u}) (ι : Type u), QuasiCoherentAffineTest.IsQCAlgebra (polynomialSheaf S ι)

abbrev CoordinateIndices {n : ℕ} (i : Fin (n + 1)) := {j : Fin (n + 1) // j ≠ i}

abbrev grading (A : Type u) [CommRing A] (n : ℕ) := homogeneousSubmodule (Fin (n + 1)) A

/-- The full affine polynomial Proj over its coefficient ring. -/
def affineProj (A : CommRingCat.{u}) (n : ℕ) : Over (Spec A) :=
  Over.mk (ProjAffineBaseChange.structureMap (grading A n))

/-- The affine spectrum of the polynomial algebra, with its scalar map. -/
def affinePolynomialSpec (A : CommRingCat.{u}) (ι : Type u) : Over (Spec A) :=
  Over.mk (Spec.map (CommRingCat.ofHom (C : A →+* MvPolynomial ι A)))

/-- On each affine base open the polynomial sheaf is associated to the
polynomial algebra with its usual inclusion of constants. -/
def PolynomialSheafAffineStatement : Prop :=
  ∀ (S : Scheme.{u}) (ι : Type u) (U : S.affineOpens),
    Nonempty (AssociatedAffineSheaves.algebraSheaf Γ(S, U.1)
        (Under.mk (CommRingCat.ofHom (C : Γ(S, U.1) →+* MvPolynomial ι Γ(S, U.1)))) ≅
      QuasiCoherentAffineTest.algebraOnAffine (polynomialSheaf S ι) U.2)

/-- The relative spectrum model agrees over the base with affine space carrying
the universal coordinate functions. -/
def AffineModelStatement : Prop :=
  ∀ (S : Scheme.{u}) (ι : Type u),
    Nonempty (affineSpace S ι ≅ Over.mk (AffineSpace ι S ↘ S))

def AffineSpecializationStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (ι : Type u),
    Nonempty (affineSpace (Spec A) ι ≅ affinePolynomialSpec A ι)

def ProjectiveSpecializationStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ),
    Nonempty (projectiveSpace (Spec A) n ≅ affineProj A n)

def FieldModelStatement : Prop :=
  ∀ (k : Type u) [Field k] (n : ℕ),
    Nonempty (projectiveSpace (Spec (CommRingCat.of k)) n ≅
      LinearAlgebraicGroups.Specs.ProjectiveSpaces.coordinateProjectiveSpace k
        (ULift.{u} (Fin (n + 1))))

/-- The same-degree homogeneous fractions, including the ratio with itself. -/
def ratio (A : Type u) [CommRing A] {n : ℕ} (i k : Fin (n + 1)) :
    ProjectiveDehomogenization.DegreeZero A i :=
  Away.mk (grading A n) (isHomogeneous_X A i) 1 (X k) (isHomogeneous_X A k)

/-- Compatibility of the Laurent grading with the ordinary homogeneous fraction
grading, and of the zero-degree polynomial model with the actual fractions. -/
def LaurentGradingStatement : Prop :=
  ∀ (A : Type u) [CommRing A] {n : ℕ} (i : Fin (n + 1)),
    Function.Bijective (ProjectiveDehomogenization.toLaurent A i) ∧
    (∀ z x, x ∈ HomogeneousAffineChartPoints.piece (grading A n) (X i) 1 z ↔
      ∃ q : ProjectiveDehomogenization.Coordinates A i,
        ProjectiveDehomogenization.toLaurent A i x = LaurentPolynomial.C q * LaurentPolynomial.T z) ∧
    (∀ (H : MvPolynomial (Fin (n + 1)) A) (d m : ℕ), H.IsHomogeneous d →
      ProjectiveDehomogenization.toLaurent A i (ProjectiveDehomogenization.fraction A i H m) =
        LaurentPolynomial.C (ProjectiveDehomogenization.dehomogenize A i H) *
          LaurentPolynomial.T ((d : ℤ) - m)) ∧
    (∃ E : ProjectiveDehomogenization.Coordinates A i ≃+*
        HomogeneousAffineChartPoints.zeroPart (grading A n) (X i) 1,
      ∀ q, (E q : Localization.Away (X i : MvPolynomial (Fin (n + 1)) A)) =
        (ProjectiveDehomogenization.ratios A i q).val) ∧
    (∀ j : CoordinateIndices i, ProjectiveDehomogenization.ratios A i (X j) = ratio A i j)

/-- The canonical map from an affine ratio chart into the polynomial Proj. -/
def affineChartInclusion (A : Type u) [CommRing A] {n : ℕ} (i : Fin (n + 1)) :
    Spec (CommRingCat.of (ProjectiveDehomogenization.DegreeZero A i)) ⟶
      Proj (grading A n) :=
  Proj.awayι (grading A n) (X i) (isHomogeneous_X A i) Nat.one_pos

abbrev chartRing {S : Scheme.{u}} (B : RelativeProj.QCGradedAlgebra S)
    (U : S.Opens) (x : B.ring U) : CommRingCat.{u} :=
  CommRingCat.of (Away (B.grading U) x)

/-- A standard affine chart on the inverse image of an affine open of the base. -/
def localChartInclusion {S : Scheme.{u}} {n : ℕ} {D : PolynomialPieces S n}
    {P : Over S} (G : RelativeProj.Gluing D.algebra P)
    (U : S.affineOpens) (i : Fin (n + 1)) :
    Spec (chartRing D.algebra U.1 (X i)) ⟶ P.left :=
  letI := D.algebra.graded U.1
  Proj.awayι (D.algebra.grading U.1) (X i) (isHomogeneous_X _ i) Nat.one_pos ≫ G.ι.app U

def localRatio {S : Scheme.{u}} {n : ℕ} (D : PolynomialPieces S n)
    (U : S.affineOpens) (i k : Fin (n + 1)) : Away (D.algebra.grading U.1) (X i) :=
  Away.mk (D.algebra.grading U.1) (isHomogeneous_X _ i) 1 (X k) (isHomogeneous_X _ k)

/-- Normalize global charts by their inverse images and coordinate functions on
every affine base chart of the polynomial relative Proj. -/
structure StandardCharts (S : Scheme.{u}) (n : ℕ) where
  pieces : Nonempty (PolynomialPieces S n)
  gluing : RelativeProj.Gluing (Classical.choice pieces).algebra
    (projectiveSpace S n)
  opens : Fin (n + 1) → (projectiveSpace S n).left.Opens
  cover : iSup opens = ⊤
  affineIso (i : Fin (n + 1)) : (opens i).toScheme ≅ (affineSpace S (ULift.{u} (CoordinateIndices i))).left
  over (i : Fin (n + 1)) :
    (affineIso i).hom ≫ (affineSpace S (ULift.{u} (CoordinateIndices i))).hom =
      (opens i).ι ≫ (projectiveSpace S n).hom
  coord (i k : Fin (n + 1)) : Γ((projectiveSpace S n).left, opens i)
  self (i : Fin (n + 1)) : coord i i = 1
  affineCoordinates (i : Fin (n + 1)) :
    ∃ e : (affineSpace S (ULift.{u} (CoordinateIndices i))).left ≅ AffineSpace (ULift.{u} (CoordinateIndices i)) S,
      e.hom ≫ AffineSpace (ULift.{u} (CoordinateIndices i)) S ↘ S =
        (affineSpace S (ULift.{u} (CoordinateIndices i))).hom ∧
      ∀ k : CoordinateIndices i,
        (opens i).topIso.hom (((affineIso i).hom ≫ e.hom).appTop (AffineSpace.coord S (ULift.up k))) =
          coord i k
  localOpen (U : S.affineOpens) (i : Fin (n + 1)) :
    letI := (Classical.choice pieces).algebra.graded U.1
    gluing.ι.app U ⁻¹ᵁ (opens i) = Proj.basicOpen ((Classical.choice pieces).algebra.grading U.1) (X i)
  localCoord (U : S.affineOpens) (i k : Fin (n + 1)) :
    ∃ h : ⊤ ≤ (localChartInclusion gluing U i) ⁻¹ᵁ (opens i),
      (localChartInclusion gluing U i).appLE (opens i) ⊤ h (coord i k) =
        (Scheme.ΓSpecIso (chartRing (Classical.choice pieces).algebra U.1 (X i))).inv
          (localRatio (Classical.choice pieces) U i k)
  overlapUnit (i j : Fin (n + 1)) :
    IsUnit ((projectiveSpace S n).left.presheaf.map (homOfLE inf_le_left).op (coord i j) :
      Γ((projectiveSpace S n).left, opens i ⊓ opens j))
  overlap (i j k : Fin (n + 1)) :
    (projectiveSpace S n).left.presheaf.map
        (homOfLE (inf_le_right : opens i ⊓ opens j ≤ opens j)).op (coord j k) *
      (projectiveSpace S n).left.presheaf.map (homOfLE inf_le_left).op (coord i j) =
      (projectiveSpace S n).left.presheaf.map (homOfLE inf_le_left).op (coord i k)

def StandardChartsStatement : Prop :=
  ∀ (S : Scheme.{u}) (n : ℕ), Nonempty (StandardCharts S n)

def StandardChartDimensionStatement : Prop :=
  ∀ {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n) (i : Fin (n + 1)),
    Nonempty (Over.mk ((C.opens i).ι ≫ (projectiveSpace S n).hom) ≅
      affineSpace S (ULift.{u} (Fin n)))

/-- Each overlap is the unit locus of the corresponding ratio on the first chart. -/
def StandardChartOverlapOpenStatement : Prop :=
  ∀ {S : Scheme.{u}} {n : ℕ} (C : StandardCharts S n) (i j : Fin (n + 1)),
    (projectiveSpace S n).left.basicOpen (C.coord i j) = C.opens i ⊓ C.opens j

/-- On the common basic open of the two line charts, the coordinates are reciprocal. -/
def ProjectiveLineReciprocalStatement : Prop :=
  ∀ (S : Scheme.{u}) (C : StandardCharts S 1),
    let X := (projectiveSpace S 1).left
    X.presheaf.map
        (homOfLE (inf_le_right : C.opens 0 ⊓ C.opens 1 ≤ C.opens 1)).op (C.coord 1 0) *
      X.presheaf.map
        (homOfLE (inf_le_left : C.opens 0 ⊓ C.opens 1 ≤ C.opens 0)).op (C.coord 0 1) = 1

/-- Pullback along an arbitrary base morphism, compatible with the comparison of
the polynomial graded algebra and with the opens and their ratio functions. -/
def BaseChangeStatement : Prop :=
  ∀ {S T : Scheme.{u}} (f : T ⟶ S) (n : ℕ)
    (C : StandardCharts S n) (D : StandardCharts T n),
    ∃ (a : RelativeProj.SectionMap f (Classical.choice C.pieces).algebra
        (Classical.choice D.pieces).algebra)
      (g : (projectiveSpace T n).left ⟶ (projectiveSpace S n).left),
      (∀ U x, a.app U x = MvPolynomial.map (σ := Fin (n + 1)) (f.app U).hom x) ∧
      a.IsDegreewisePullback ∧ a.IsAffineTensor ∧
      RelativeProj.IsComparison a C.gluing D.gluing g ∧
      IsPullback g (projectiveSpace T n).hom (projectiveSpace S n).hom f ∧
      ∀ i, ∃ h : D.opens i = g ⁻¹ᵁ C.opens i,
        ∀ k, g.appLE (C.opens i) (D.opens i) h.le (C.coord i k) = D.coord i k

abbrev lineIndex (b : Bool) : Fin 2 := if b then 1 else 0

/-- Comparison with both affine-line embeddings in the inversion gluing. -/
def ProjectiveLineStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : StandardCharts (Spec (CommRingCat.of k)) 1),
    ∃ e : GluedAffineLines.projectiveLineModel k ≅
        (projectiveSpace (Spec (CommRingCat.of k)) 1).left,
      ∀ b : Bool, ∃ a : GluedAffineLines.affineLine k ≅ (C.opens (lineIndex b)).toScheme,
        a.hom ≫ (C.opens (lineIndex b)).ι = GluedAffineLines.chart k .inversion b ≫ e.hom ∧
        a.hom ≫ (C.opens (lineIndex b)).ι ≫ (projectiveSpace (Spec (CommRingCat.of k)) 1).hom =
          Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* Polynomial k)) ∧
        a.hom.appTop ((C.opens (lineIndex b)).topIso.inv
          (C.coord (lineIndex b) (lineIndex (!b)))) = (Scheme.ΓSpecIso _).inv Polynomial.X

end

end Specs.SchemeFoundations.RelativeProjectiveSpace
