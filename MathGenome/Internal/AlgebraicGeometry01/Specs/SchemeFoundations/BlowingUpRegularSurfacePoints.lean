import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupUniversalProperty
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjTwistingLine
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ExceptionalPointConormal
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.RingTheory.Ideal.IsPrimary
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! The point calculation of SUR-A02 and the normalized conormal comparison
used in SUR05. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open IsLocalRing
open scoped AlgebraicGeometry

universe u

namespace Specs.SchemeFoundations.BlowingUpRegularSurfacePoints

open BlowupOfIdeal ClosedSubschemes
open _root_.SchemeFoundations.DivisorSpecs (IsEffectiveCartier)
open _root_.SchemeFoundations.LineBundleSpecs (sectionMap)
open ProjTwistingLine (restrictRing restrictModule)

noncomputable section

variable (A : Type u) [CommRing A]

abbrev base : Scheme.{u} := Spec (CommRingCat.of A)

variable [IsLocalRing A]

/-- The maximal ideal on the affine local scheme. -/
def center : (base A).IdealSheafData := affineIdeal _ (maximalIdeal A)

abbrev Z : Scheme.{u} := (blowup (base A) (center A)).left

abbrev π : Z A ⟶ base A := (blowup (base A) (center A)).hom

def exceptionalIdeal : (Z A).IdealSheafData := imageIdeal (center A) (π A)

abbrev E : Scheme.{u} := (exceptionalIdeal A).subscheme

abbrev eι : E A ⟶ Z A := (exceptionalIdeal A).subschemeι

abbrev k : Type u := ResidueField A

abbrev residueBase : Scheme.{u} := Spec (CommRingCat.of (k A))

abbrev residueι : residueBase A ⟶ base A := quotientImmersion (CommRingCat.of A) (maximalIdeal A)

/-- A system of two parameters, given by its generating family. For a
regular local ring of dimension two such a family is minimal. -/
def IsParameterPair (a : Bool → A) : Prop :=
  Ideal.span (Set.range a) = maximalIdeal A

abbrev B (a : Bool → A) (b : Bool) :=
  chartAlgebra (maximalIdeal A) (a b)

def relation (a : Bool → A) (b : Bool) : Polynomial A :=
  Polynomial.C (a b) * Polynomial.X - Polynomial.C (a (!b))

def parameterRatio (a : Bool → A) (b : Bool) :
    Localization.Away (a b) :=
  IsLocalization.mk' _ (a (!b)) ⟨a b, Submonoid.mem_powers _⟩

def equation (a : Bool → A) (b : Bool) : B A a b :=
  algebraMap A (B A a b) (a b)

abbrev quotientChart (a : Bool → A) (b : Bool) :=
  B A a b ⧸ Ideal.span {equation A a b}

def ChartPresentationStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (a : Bool → A), IsParameterPair A a → ∀ b : Bool,
    ∃ e : (Polynomial A ⧸ Ideal.span {relation A a b}) ≃ₐ[A] B A a b,
      (e (Ideal.Quotient.mk _ Polynomial.X) : Localization.Away (a b)) =
        parameterRatio A a b

/-- The two affine maps into the fixed blowup, with their ratios and equations. -/
structure PointCharts (a : Bool → A) where
  immersion (b : Bool) : Spec (CommRingCat.of (B A a b)) ⟶ Z A
  isOpen (b : Bool) : IsOpenImmersion (immersion b)
  cover : ∀ z : Z A, ∃ b, z ∈ Set.range (immersion b)
  over (b : Bool) : immersion b ≫ π A =
    Spec.map (CommRingCat.ofHom (algebraMap A (B A a b)))
  ratio (b : Bool) : B A a b
  ratio_val (b : Bool) : (ratio b : Localization.Away (a b)) = parameterRatio A a b
  exceptional (b : Bool) : (imageIdeal (exceptionalIdeal A) (immersion b)).ideal
      ⟨⊤, isAffineOpen_top _⟩ =
    (Ideal.span {equation A a b}).map
      (Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv.hom

attribute [instance] PointCharts.isOpen

abbrev PointCharts.opens {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A} (C : PointCharts A a) (b : Bool) :=
  (C.immersion b).opensRange

def PointCharts.coordinate {A : Type u} [CommRing A] [IsLocalRing A] {a : Bool → A} (C : PointCharts A a) (b : Bool) :
    Γ(Z A, C.opens b) :=
  restrictRing (le_of_eq (C.immersion b).image_top_eq_opensRange.symm)
    (((C.immersion b).appIso ⊤).inv
      ((Scheme.ΓSpecIso (CommRingCat.of (B A a b))).inv (C.ratio b)))

def PointChartsStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (a : Bool → A), IsParameterPair A a →
    ∃ C : PointCharts A a,
      (∀ b, (Z A).basicOpen (C.coordinate b) = C.opens b ⊓ C.opens (!b)) ∧
      (∀ b, restrictRing (W := C.opens b) (V := C.opens b ⊓ C.opens (!b)) inf_le_left
        (C.coordinate b) *
        restrictRing (W := C.opens (!b)) (V := C.opens b ⊓ C.opens (!b)) inf_le_right
          (C.coordinate (!b)) = 1)

abbrev P : Scheme.{u} :=
  (RelativeProjectiveSpace.projectiveSpace (residueBase A) 1).left

abbrev pπ : P A ⟶ residueBase A :=
  (RelativeProjectiveSpace.projectiveSpace (residueBase A) 1).hom

abbrev lineIndex := RelativeProjectiveSpace.lineIndex

/-- The exceptional charts are the actual quotient charts and are matched
to the two standard charts of the same canonical projective line. -/
structure ExceptionalComparison {a : Bool → A} (C : PointCharts A a) where
  projectiveCharts : RelativeProjectiveSpace.StandardCharts (residueBase A) 1
  baseMap : E A ⟶ residueBase A
  fiber : IsPullback (eι A) baseMap (π A) (residueι A)
  iso : E A ≅ P A
  over : iso.hom ≫ pπ A = baseMap
  reduction (b : Bool) : quotientChart A a b ≃+* Polynomial (k A)
  reduction_const (b : Bool) (r : A) :
    reduction b (Ideal.Quotient.mk _ (algebraMap A (B A a b) r)) =
      Polynomial.C (residue A r)
  reduction_ratio (b : Bool) :
    reduction b (Ideal.Quotient.mk _ (C.ratio b)) = Polynomial.X
  immersion (b : Bool) : Spec (CommRingCat.of (Polynomial (k A))) ⟶ E A
  immersion_z (b : Bool) :
    immersion b ≫ eι A =
      Spec.map (CommRingCat.ofHom (reduction b).toRingHom) ≫
        quotientImmersion (CommRingCat.of (B A a b)) (Ideal.span {equation A a b}) ≫ C.immersion b
  isOpen (b : Bool) : IsOpenImmersion (immersion b)
  exceptionalOpen (b : Bool) :
    letI := isOpen b
    (immersion b).opensRange = eι A ⁻¹ᵁ C.opens b
  projectiveOpen (b : Bool) :
    letI := isOpen b
    (immersion b ≫ iso.hom).opensRange = projectiveCharts.opens (lineIndex b)
  projectiveCoordinate (b : Bool) :
    (immersion b ≫ iso.hom).appLE (projectiveCharts.opens (lineIndex b)) ⊤
        (by
          rw [← projectiveOpen b]
          exact fun z _ => ⟨z, rfl⟩)
        (projectiveCharts.coord (lineIndex b) (lineIndex (!b))) =
      (Scheme.ΓSpecIso (CommRingCat.of (Polynomial (k A)))).inv Polynomial.X

attribute [instance] ExceptionalComparison.isOpen

def ExceptionalStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (a : Bool → A), IsParameterPair A a →
    ∀ C : PointCharts A a,
      IsEffectiveCartier (exceptionalIdeal A) ∧ Nonempty (ExceptionalComparison A C)

/-- The actual ideal, as a presheaf of modules inside the structure sheaf. -/
abbrev exceptionalPresheaf : (PresheafOfModules.unit (Z A).ringCatSheaf.obj).Submodule :=
  ExceptionalPointConormal.idealPresheaf (exceptionalIdeal A)

/-- The pullback of the exceptional ideal to its zero scheme is the
conormal module J/J². -/
abbrev conormal (h : Presheaf.IsSheaf (Opens.grothendieckTopology (Z A))
    (exceptionalPresheaf A).toPresheafOfModules.presheaf) : (E A).Modules :=
  ExceptionalPointConormal.conormal (exceptionalIdeal A) h

abbrev centerSections (Y : Scheme.{u}) (f : Y ⟶ base A) (r : A) : Γ(Y, ⊤) :=
  f.appTop ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)

/-- A pullback morphism is applied to a section via the pullback-pushforward
adjunction. This also specifies frame compatibility under an isomorphism. -/
abbrev pullSection {Y T : Scheme.{u}} {f : T ⟶ Y} {M : Y.Modules} {N : T.Modules}
    (m : (Scheme.Modules.pullback f).obj M ⟶ N)
    {U : Y.Opens} (s : Γ(M, U)) : Γ(N, f ⁻¹ᵁ U) :=
  ExceptionalPointConormal.pullSection m s

def ConormalStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (a : Bool → A), IsParameterPair A a →
    ∀ C : PointCharts A a,
    ∃ (D : ExceptionalComparison A C)
      (h : Presheaf.IsSheaf (Opens.grothendieckTopology (Z A))
          (exceptionalPresheaf A).toPresheafOfModules.presheaf)
      (ha : ∀ b : Bool, centerSections A _ (π A) (a b) ∈
        idealSections (exceptionalIdeal A) ⊤),
    let Q := Classical.choice D.projectiveCharts.pieces
    ∃ (eqProj : P A = ProjTwistingLine.X Q.algebra)
      (G : RelativeProj.Gluing Q.algebra
        (RelativeProj.relativeProj (residueBase A) Q.algebra))
      (_ : ProjTwistingLine.gluingModel Q.algebra = some G)
      (F : ProjTwistingLine.TwistingData G (ProjTwistingLine.twisting (residueBase A) Q.algebra)),
      let i := D.iso.hom ≫ eqToHom eqProj
      ∃ (φ : (Scheme.Modules.pullback i).obj
          (ProjTwistingLine.twisting (residueBase A) Q.algebra) ≅ conormal A h),
      let U : (residueBase A).affineOpens := ⟨⊤, isAffineOpen_top _⟩
      ∀ b : Bool,
        let f : ProjTwistingLine.LocalDegreeOne Q.algebra U :=
          ⟨MvPolynomial.X (lineIndex b), MvPolynomial.isHomogeneous_X _ _⟩
        let V := ProjTwistingLine.standardOpen G U f
        ∃ _hv : i ⁻¹ᵁ V = (D.immersion b).opensRange,
          ∃ hw : i ⁻¹ᵁ V ≤ eι A ⁻¹ᵁ (⊤ : (Z A).Opens),
            let s : Γ((⟨(exceptionalPresheaf A).toPresheafOfModules, h⟩ : (Z A).Modules),
                (⊤ : (Z A).Opens)) := ⟨centerSections A _ (π A) (a b), ha b⟩
            let frame := restrictModule hw (pullSection (𝟙 (conormal A h)) s)
            IsIso (sectionMap frame) ∧
            pullSection φ.hom (restrictModule (ProjTwistingLine.standardOpen_le G U f)
              (F.sections U f)) = frame

/-- Regularity here is the usual condition on every local ring of the scheme. -/
def IsRegularScheme (Y : Scheme.{u}) : Prop :=
  ∀ z : Y, IsRegularLocalRing (Y.presheaf.stalk z)

def LocalSurfaceStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 →
    IsIntegral (Z A) ∧ IsNoetherian (Z A) ∧ IsRegularScheme (Z A) ∧
      topologicalKrullDim (Z A) = 2

/-- The order at the closed point is the largest power of the maximal
ideal containing the given ideal. -/
def HasOrder (I : Ideal A) (d : ℕ) : Prop :=
  I ≤ maximalIdeal A ^ d ∧ ¬ I ≤ maximalIdeal A ^ (d + 1)

def extendedIdeal (I : Ideal A) : (Z A).IdealSheafData :=
  imageIdeal (affineIdeal (CommRingCat.of A) I) (π A)

/-- Division by an effective Cartier factor, expressed intrinsically as
the largest ordinary ideal whose product lies in the extended ideal. -/
def weakTransform (I : Ideal A) (d : ℕ) : (Z A).IdealSheafData :=
  ⨆ K : {K : (Z A).IdealSheafData // exceptionalIdeal A ^ d * K ≤ extendedIdeal A I},
    (K : (Z A).IdealSheafData)

def WeakTransformStatement : Prop :=
  ∀ (A : Type u) [CommRing A] [IsRegularLocalRing A],
    ringKrullDim A = 2 → ∀ (I : Ideal A), I.IsPrimary → I.radical = maximalIdeal A →
    (∃ d : ℕ, 0 < d ∧ HasOrder A I d) ∧
    ∀ (d : ℕ), 0 < d → HasOrder A I d →
    let K := weakTransform A I d
    exceptionalIdeal A ^ d * K = extendedIdeal A I ∧
      (K.support : Set (Z A)).Finite ∧
      ∀ z ∈ (K.support : Set (Z A)), z ∈ (exceptionalIdeal A).support ∧ IsClosed ({z} : Set (Z A))

/-- The reduced point ideal is the kernel of the map from its residue field. -/
abbrev pointIdeal (Y : Scheme.{u}) (p : Y) : Y.IdealSheafData :=
  (Y.fromSpecResidueField p).ker

def GlobalSurfaceStatement : Prop :=
  ∀ (Y : Scheme.{u}) [IsIntegral Y] [IsNoetherian Y], IsRegularScheme Y →
    topologicalKrullDim Y = 2 → ∀ p : Y, IsClosed ({p} : Set Y) →
    let Z := (blowup Y (pointIdeal Y p)).left
    (ringKrullDim (Y.presheaf.stalk p) = 2 →
      IsIntegral Z ∧ IsNoetherian Z ∧ IsRegularScheme Z ∧ topologicalKrullDim Z = 2) ∧
    (ringKrullDim (Y.presheaf.stalk p) = 1 →
      IsEffectiveCartier (pointIdeal Y p) ∧ IsIso (blowup Y (pointIdeal Y p)).hom)

end

end Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
