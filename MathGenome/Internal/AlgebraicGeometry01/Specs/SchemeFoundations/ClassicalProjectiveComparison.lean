import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalProjectiveCharts
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjHomogeneousQuotients
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.Topology.JacobsonSpace

/-! Classical closed sets and reduced closed subschemes of projective space (CMP05). -/

namespace Specs.SchemeFoundations.ClassicalProjectiveComparison

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open MvPolynomial HomogeneousLocalization
open ClassicalProjectiveSets ClassicalProjectiveCharts
open ProjHomogeneousQuotients

universe u

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] {n : ℕ}

local instance : TopologicalSpace (Point k n) := zariskiTopology k n

abbrev grading (k : Type u) [Field k] (n : ℕ) := homogeneousSubmodule (Fin (n + 1)) k

abbrev ambient (k : Type u) [Field k] (n : ℕ) : Scheme.{u} := Proj (grading k n)

abbrev quotientProj (J : ProjectiveIdeal k n) : Scheme.{u} := Proj (quotientPiece J)

def ProjectiveSubschemeType :=
  ∀ {k : Type u} [Field k] {n : ℕ}, Set (Point k n) → Scheme.{u}

/-- The actual Proj of the homogeneous coordinate quotient by the vanishing ideal. -/
def projectiveSubscheme : ProjectiveSubschemeType.{u} :=
  fun W => quotientProj (vanishingIdeal W)

def InclusionType :=
  ∀ {k : Type u} [Field k] {n : ℕ} (W : Set (Point k n)),
    projectiveSubscheme W ⟶ ambient k n

def inclusion : InclusionType.{u} := fun W => quotientMapValue (vanishingIdeal W)

abbrev AmbientHomeomorphism (k : Type u) [Field k] (n : ℕ) :=
  Point k n ≃ₜ closedPoints (ambient k n)

/-- A classical point determines the homogeneous prime of its homogeneous equations. -/
def IsAmbientIdentification (e : AmbientHomeomorphism k n) : Prop :=
  ∀ (p : Point k n) {d : ℕ} (H : ProjectiveDehomogenization.PolynomialRing k n),
    H.IsHomogeneous d → (H ∈ (e p).1.asHomogeneousIdeal ↔ eval p.rep H = 0)

def AmbientComparison : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (n : ℕ),
    ∃ e : AmbientHomeomorphism k n, IsAmbientIdentification e

def SubschemeProperties : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (W : Set (Point k n)), IsClosed W →
    zeroLocus (vanishingIdeal W) = W ∧
      IsClosedImmersion (inclusion W) ∧ AlgebraicGeometry.IsReduced (projectiveSubscheme W)

/-- The polynomial presentation by the coordinates (X_j/X_i) followed by the graded quotient. -/
def chartPresentation (J : ProjectiveIdeal k n) (i : Fin (n + 1)) :
    ProjectiveDehomogenization.Coordinates k i →+*
      Away (quotientPiece J) (quotientHom J (X i)) :=
  (Away.map (quotientHom J) (X i)).comp (ProjectiveDehomogenization.ratios k i).toRingHom

def ChartComparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (W : Set (Point k n)) (_ : IsClosed W) (i : Fin (n + 1)),
    let J := vanishingIdeal W
    (chartIdeal i J).IsRadical ∧
      ∃ e : (ProjectiveDehomogenization.Coordinates k i ⧸ chartIdeal i J) ≃+*
          Away (quotientPiece J) (quotientHom J (X i)),
        e.toRingHom.comp (Ideal.Quotient.mk (chartIdeal i J)) = chartPresentation J i ∧
        ∃ (c : Spec (CommRingCat.of (ProjectiveDehomogenization.Coordinates k i ⧸ chartIdeal i J)) ≅
            (quotientMapValue J ⁻¹ᵁ Proj.basicOpen (grading k n) (X i)).toScheme)
          (q : ProjectiveDehomogenization.DegreeZero k i →+*
            (ProjectiveDehomogenization.Coordinates k i ⧸ chartIdeal i J)),
          q.comp (ProjectiveDehomogenization.ratios k i).toRingHom = Ideal.Quotient.mk (chartIdeal i J) ∧
          c.hom ≫ (quotientMapValue J ⁻¹ᵁ Proj.basicOpen (grading k n) (X i)).ι ≫
              quotientMapValue J =
            Spec.map (CommRingCat.ofHom q) ≫ Proj.awayι (grading k n) (X i)
              (isHomogeneous_X k i) Nat.one_pos

abbrev ClosedPointHomeomorphism (J : ProjectiveIdeal k n) :=
  Points J ≃ₜ closedPoints (quotientProj J)

def classicalOpen {J : ProjectiveIdeal k n} (e : ClosedPointHomeomorphism J)
    (U : (quotientProj J).Opens) : Opens (Points J) :=
  Opens.comap ⟨fun p => (e p).1, continuous_subtype_val.comp e.continuous⟩ U

abbrev LocalRingAt {J : ProjectiveIdeal k n} (x : ProjectiveSpectrum (quotientPiece J)) :=
  AtPrime (quotientPiece J) x.asHomogeneousIdeal.toIdeal

/-- View a section of the actual Proj structure sheaf as its locally fractional function. -/
def sectionAt {J : ProjectiveIdeal k n} {U : (quotientProj J).Opens}
    (s : Γ(quotientProj J, U)) (x : U) : LocalRingAt (x : quotientProj J) :=
  s.val x

/-- The local fraction represented by homogeneous polynomials after the quotient. -/
def fractionAt {J : ProjectiveIdeal k n} (x : quotientProj J) {d : ℕ}
    {a b : ProjectiveDehomogenization.PolynomialRing k n}
    (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d)
    (hn : quotientHom J b ∉ x.asHomogeneousIdeal) : LocalRingAt x :=
  HomogeneousLocalization.mk ⟨d, ⟨quotientHom J a, (quotientHom J).map_mem ha⟩,
    ⟨quotientHom J b, (quotientHom J).map_mem hb⟩,
    (show quotientHom J b ∉ x.asHomogeneousIdeal.toIdeal from hn)⟩

/-- The induced map on opens is intersection with closed points, and sections identify by
evaluation with the projective regular-function sheaf, compatibly with every restriction. -/
structure SheafComparison (J : ProjectiveIdeal k n) (e : ClosedPointHomeomorphism J) where
  opens : (quotientProj J).Opens ≃o Opens (Points J)
  opens_eq : ∀ U, opens U = classicalOpen e U
  sections : ∀ U, Γ(quotientProj J, U) ≃+* regularFunctions (classicalOpen e U)
  restriction : ∀ {U V} (h : V ≤ U) (s : Γ(quotientProj J, U)),
    sections V ((quotientProj J).presheaf.map (homOfLE h).op s) =
      ClassicalProjectiveCharts.restrict (show classicalOpen e V ≤ classicalOpen e U from
        fun _ hx => h hx) (sections U s)
  evaluate : ∀ {U} (s : Γ(quotientProj J, U)) (p : classicalOpen e U)
    {d : ℕ} {a b : ProjectiveDehomogenization.PolynomialRing k n}
    (ha : a.IsHomogeneous d) (hb : b.IsHomogeneous d)
    (hn : quotientHom J b ∉ (e p.1).1.asHomogeneousIdeal),
    sectionAt s ⟨(e p.1).1, p.2⟩ = fractionAt (e p.1).1 ha hb hn →
      eval p.1.1.rep b ≠ 0 ∧ (sections U s).val p = eval p.1.1.rep a / eval p.1.1.rep b

/-- The comparison uses the actual inclusion into projective space on closed points. -/
def ClassicalComparison : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (E : AmbientHomeomorphism k n), IsAmbientIdentification E →
    ∀ (W : Set (Point k n)) (_ : IsClosed W),
      let J := vanishingIdeal W
      ∃ e : ClosedPointHomeomorphism J,
        (∀ p : Points J, quotientMapValue J (e p).1 = (E p.1).1) ∧
        Nonempty (SheafComparison J e)

/-- The closed-point image of a reduced closed subscheme reconstructs it
up to unique isomorphism over the ambient projective space. -/
def Reconstruction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    (E : AmbientHomeomorphism k n), IsAmbientIdentification E →
    ∀ {X : Scheme.{u}} (i : X ⟶ ambient k n) [IsClosedImmersion i] [AlgebraicGeometry.IsReduced X],
      ∃ W : Closeds (Point k n),
        (∀ p : Point k n, p ∈ W ↔ (E p).1 ∈ i '' closedPoints X) ∧
        ∃! iso : X ≅ projectiveSubscheme (W : Set (Point k n)),
          iso.hom ≫ inclusion (W : Set (Point k n)) = i

end

end Specs.SchemeFoundations.ClassicalProjectiveComparison
