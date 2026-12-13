import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Divisors
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Local
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Curves
import Mathlib.AlgebraicGeometry.Birational.RationalMap
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.RingTheory.Kaehler.Basic

open AlgebraicGeometry CategoryTheory Order
open SchemeFoundations.DivisorSpecs (HasEquation functionFieldPullback)
universe u
noncomputable section
namespace GeoVolumeTwo.Birational
variable {k : Type u} [Field k] {X Y S : Scheme.{u}}

abbrev QDiv (T : Scheme.{u}) : Type u := AlgebraicCycle.weilDivisors T ℚ
def QDivType := Scheme.{u} → Type u

def CartierMultiple [IsIntegral X] [IsLocallyNoetherian X]
    (D : QDiv X) (m : ℕ) (A : CartierDiv X) : Prop :=
  0 < m ∧ ∀ (U : X.Opens) (a : X.functionFieldˣ), HasEquation A U a →
    ∀ x : U, coheight x.val = 1 → (m : ℚ) * D.val x.val = Scheme.ord a.val x.val

def CartierMultipleType := ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X],
  QDiv X → ℕ → CartierDiv X → Prop

def IsQCartier [IsIntegral X] [IsLocallyNoetherian X] (D : QDiv X) : Prop :=
  ∃ m A, CartierMultiple D m A

def IsQCartierType := ∀ {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X], QDiv X → Prop

/-- Graph of rational pullback. The equations of mD are pulled back before division. -/
def IsQPullback [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsDominant f] (D : QDiv Y) (E : QDiv X) : Prop :=
  ∃ m A, CartierMultiple D m A ∧
    ∀ (U : Y.Opens) (a : Y.functionFieldˣ), HasEquation A U a →
      ∀ x : X, f x ∈ U → coheight x = 1 →
        E.val x = (Scheme.ord (functionFieldPullback f a.val) x : ℚ) / m

def IsQPullbackType := ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
  [IsLocallyNoetherian X] [IsLocallyNoetherian Y] (f : X ⟶ Y) [IsDominant f],
  QDiv Y → QDiv X → Prop

def IsQAmple [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ S) (D : QDiv X) : Prop :=
  ∃ m A, CartierMultiple D m A ∧
    ∃ h, IsRelativelyAmple f ⟨associatedModule A, h⟩

def IsQAmpleType := ∀ {X S : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X],
  (X ⟶ S) → QDiv X → Prop

def IsQNef [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) (f : X ⟶ S) (D : QDiv X) : Prop :=
  ∃ m A, CartierMultiple D m A ∧
    ∀ (C : Scheme.{u}) (i : C ⟶ X), IsClosedImmersion i → IsIntegralCurve (i ≫ p) →
      IsProper (i ≫ p) → (Set.range (i ≫ f).base).Subsingleton →
        ∃ h, 0 ≤ (lineBundleDegree (i ≫ p)
          ⟨(modulePullback i).obj (associatedModule A), h⟩ : ℚ) / m

def IsQNefType := ∀ {k : Type u} [Field k] {X S : Scheme.{u}} [IsIntegral X]
  [IsLocallyNoetherian X], (X ⟶ Spec (.of k)) → (X ⟶ S) → QDiv X → Prop

def strictClosure (f : X ⟶ Y) (U : Y.Opens) (Z : Set Y) : Set X :=
  closure (f ⁻¹' ((U : Set Y) ∩ Z))

def strictClosureType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → Y.Opens → Set Y → Set X

/-- Take closures prime by prime, retaining coefficients and discarding primes
which miss the open. No exceptional prime is added. -/
def IsStrictTransform (f : X ⟶ Y) (U : Y.Opens) (D : QDiv Y) (E : QDiv X) : Prop :=
  Dense (U : Set Y) ∧ Dense (↑(f ⁻¹ᵁ U) : Set X) ∧ IsIso (f ∣_ U) ∧
  ∀ x : X, ∀ b : ℚ, b ≠ 0 → (E.val x = b ↔ ∃ y ∈ U, D.val y = b ∧
    closure {x} = strictClosure f U (closure {y}) )

def IsStrictTransformType := ∀ {X Y : Scheme.{u}},
  (X ⟶ Y) → Y.Opens → QDiv Y → QDiv X → Prop

def EtaleFrame (p : X ⟶ Spec (.of k)) (U : X.affineOpens) {n : ℕ}
    (t : Fin n → Γ(X, U.1)) : Prop :=
  letI : Algebra k Γ(X, U.1) :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ U.1 le_top).hom.toAlgebra
  (MvPolynomial.aeval (R := k) t).toRingHom.Etale

/-- Present a rational volume form as a dt₁ ∧ ... ∧ dtₙ. At each prime divisor
compare in the exterior power over the generic field with a regular coordinate
frame. This works also on varieties smooth in codimension one over imperfect k. -/
def FormDivisor [IsIntegral X] [IsLocallyNoetherian X]
    (p : X ⟶ Spec (.of k)) (n : ℕ) (a : X.functionField) (t : Fin n → X.functionField)
    (D : QDiv X) : Prop :=
  letI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI : Algebra k X.functionField :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appLE ⊤ ⊤ le_top ≫ X.germToFunctionField ⊤).hom.toAlgebra
  let wedge := fun v : Fin n → X.functionField =>
    exteriorPower.ιMulti X.functionField n (fun j => KaehlerDifferential.D k X.functionField (v j))
  schemeDimension X = n ∧ a • wedge t ≠ 0 ∧
    ∀ x : X, coheight x = 1 →
      ∃ (U : X.affineOpens) (hx : x ∈ U.1) (v : Fin n → Γ(X, U.1)),
        EtaleFrame p U v ∧
        letI : Nonempty U.1 := ⟨⟨x, hx⟩⟩
        ∃ b : X.functionField, b ≠ 0 ∧
          a • wedge t = b • wedge (fun j => X.germToFunctionField U.1 (v j)) ∧
          D.val x = Scheme.ord b x

def FormDivisorType := ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [IsLocallyNoetherian X], (X ⟶ Spec (.of k)) → (n : ℕ) → X.functionField →
  (Fin n → X.functionField) → QDiv X → Prop

def IsCanonical [IsIntegral X] [IsLocallyNoetherian X] (p : X ⟶ Spec (.of k))
    (D : QDiv X) : Prop :=
  ∃ n a t, FormDivisor p n a t D

def IsCanonicalType := ∀ {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
  [IsLocallyNoetherian X], (X ⟶ Spec (.of k)) → QDiv X → Prop

def CompatibleCanonical [IsIntegral X] [IsIntegral Y] [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) [IsDominant f]
    (D : QDiv Y) (E : QDiv X) : Prop :=
  ∃ n a t, FormDivisor p n a t D ∧
    FormDivisor (f ≫ p) n (functionFieldPullback f a) (fun j => functionFieldPullback f (t j)) E

def CompatibleCanonicalType := ∀ {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X]
  [IsIntegral Y] [IsLocallyNoetherian X] [IsLocallyNoetherian Y],
  (Y ⟶ Spec (.of k)) → (f : X ⟶ Y) → [IsDominant f] → QDiv Y → QDiv X → Prop

/-- Integral clopen components, with their induced scheme structures. -/
def IsComponent (U : X.Opens) : Prop := IsClosed (U : Set X) ∧ IsIntegral U.toScheme

def CenterComponent (I : X.IdealSheafData) (U : X.Opens) : Prop :=
  IsComponent U ∧ (I.support : Set X) ⊆ U

def CenterComponentType := ∀ {X : Scheme.{u}}, X.IdealSheafData → X.Opens → Prop

def RestrictsTo (D : QDiv X) (U : X.Opens) (A : QDiv U.toScheme) : Prop :=
  ∀ x : U.toScheme, A.val x = D.val (U.ι x)

def ComponentCanonical (p : X ⟶ Spec (.of k)) (D : QDiv X) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsClosed (U : Set X) ∧
    ∃ (_ : IsIntegral U.toScheme) (_ : IsLocallyNoetherian U.toScheme) (A : QDiv U.toScheme),
      RestrictsTo D U A ∧ IsCanonical (U.ι ≫ p) A

def ComponentCanonicalType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (.of k)) → QDiv X → Prop

def ComponentCompatible (p : Y ⟶ Spec (.of k)) (f : X ⟶ Y) (D : QDiv Y) (E : QDiv X) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ IsClosed (U : Set Y) ∧
    ∃ (_ : IsIntegral U.toScheme) (_ : IsLocallyNoetherian U.toScheme)
      (_ : IsIntegral (f ⁻¹ᵁ U).toScheme) (_ : IsLocallyNoetherian (f ⁻¹ᵁ U).toScheme)
      (_ : IsDominant (f ∣_ U)) (A : QDiv U.toScheme) (B : QDiv (f ⁻¹ᵁ U).toScheme),
      RestrictsTo D U A ∧ RestrictsTo E (f ⁻¹ᵁ U) B ∧ CompatibleCanonical (U.ι ≫ p) (f ∣_ U) A B

def ComponentCompatibleType := ∀ {k : Type u} [Field k] {X Y : Scheme.{u}},
  (Y ⟶ Spec (.of k)) → (X ⟶ Y) → QDiv Y → QDiv X → Prop

def ComponentPullback (f : X ⟶ Y) (D : QDiv Y) (E : QDiv X) : Prop :=
  ∀ y : Y, ∃ U : Y.Opens, y ∈ U ∧ IsClosed (U : Set Y) ∧
    ∃ (_ : IsIntegral U.toScheme) (_ : IsLocallyNoetherian U.toScheme)
      (_ : IsIntegral (f ⁻¹ᵁ U).toScheme) (_ : IsLocallyNoetherian (f ⁻¹ᵁ U).toScheme)
      (_ : IsDominant (f ∣_ U)) (A : QDiv U.toScheme) (B : QDiv (f ⁻¹ᵁ U).toScheme),
      RestrictsTo D U A ∧ RestrictsTo E (f ⁻¹ᵁ U) B ∧ IsQPullback (f ∣_ U) A B

def ComponentPullbackType := ∀ {X Y : Scheme.{u}}, (X ⟶ Y) → QDiv Y → QDiv X → Prop

/-- On an étale chart each prime of the support meeting the chart is a distinct
coordinate hyperplane. The coefficients may be arbitrary nonzero rationals. -/
def BoundaryCoordinates (D : QDiv X) (U : X.affineOpens) {n : ℕ}
    (t : Fin n → Γ(X, U.1)) : Prop :=
  ∃ j : {y : X // y ∈ U.1 ∧ D.val y ≠ 0} ↪ Fin n,
    ∀ y, ∀ x ∈ U.1, x ∈ closure ({y.val} : Set X) ↔ x ∈ X.zeroLocus {t (j y)}

def IsSNC (p : X ⟶ Spec (.of k)) (D : QDiv X) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (n : ℕ) (t : Fin n → Γ(X, U.1)),
    x ∈ U.1 ∧ EtaleFrame p U t ∧ BoundaryCoordinates D U t

def IsSNCType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (.of k)) → QDiv X → Prop

/-- The center uses a subset of the same coordinates, possibly overlapping the
boundary coordinates. Its ideal is specified scheme-theoretically. -/
def CoordinateCrossings (p : X ⟶ Spec (.of k)) (D : QDiv X)
    (I : X.IdealSheafData) (c : ℕ) : Prop :=
  IsSNC p D ∧ ∀ x ∈ I.support, ∃ (U : X.affineOpens) (n : ℕ) (t : Fin n → Γ(X, U.1))
    (j : Fin c ↪ Fin n), x ∈ U.1 ∧ EtaleFrame p U t ∧ BoundaryCoordinates D U t ∧
      I.ideal U = Ideal.span (Set.range (fun i => t (j i)))

def CoordinateCrossingsType := ∀ {k : Type u} [Field k] {X : Scheme.{u}},
  (X ⟶ Spec (.of k)) → QDiv X → X.IdealSheafData → ℕ → Prop

def NormalVariety (p : X ⟶ Spec (.of k)) : Prop :=
  IsIntegral X ∧ Specs.SchemeFoundations.NormalSchemes.isNormal X ∧
    LocallyOfFiniteType p ∧ QuasiCompact p ∧ IsSeparated p

/-- Witness smallness by a dense isomorphism locus missing no divisors upstairs. -/
def SmallContraction (f : X ⟶ S) (U : S.Opens) : Prop :=
  ClassicallyProjective f ∧ ¬ IsIso f ∧ Dense (U : Set S) ∧ Dense (↑(f ⁻¹ᵁ U) : Set X) ∧
    IsIso (f ∣_ U) ∧ ∀ x : X, coheight x = 1 → f x ∈ U

def SmallContractionType := ∀ {X S : Scheme.{u}}, (X ⟶ S) → S.Opens → Prop

/-- The map is the actual rational map represented by the two restrictions.
Both signs are computed with a common rational volume form from the base. -/
def IsSmallCanonicalFlip (p : S ⟶ Spec (.of k)) (f : X ⟶ S) (g : Y ⟶ S)
    (φ : X.RationalMap Y) : Prop :=
  NormalVariety p ∧ NormalVariety (f ≫ p) ∧ NormalVariety (g ≫ p) ∧
  ∃ U : S.Opens, SmallContraction f U ∧ SmallContraction g U ∧
    ∃ (h : Dense (↑(f ⁻¹ᵁ U) : Set X)) (_ : IsIso (g ∣_ U)),
      φ = (Scheme.PartialMap.mk (f ⁻¹ᵁ U) h
        ((f ∣_ U) ≫ inv (g ∣_ U) ≫ (g ⁻¹ᵁ U).ι)).toRationalMap ∧
      ∃ (_ : IsIntegral S) (_ : IsIntegral X) (_ : IsIntegral Y)
        (_ : IsLocallyNoetherian S) (_ : IsLocallyNoetherian X) (_ : IsLocallyNoetherian Y)
        (_ : IsDominant f) (_ : IsDominant g)
        (n : ℕ) (a : S.functionField) (t : Fin n → S.functionField)
        (K : QDiv S) (A : QDiv X) (B : QDiv Y),
        FormDivisor p n a t K ∧
        FormDivisor (f ≫ p) n (functionFieldPullback f a) (fun j => functionFieldPullback f (t j)) A ∧
        FormDivisor (g ≫ p) n (functionFieldPullback g a) (fun j => functionFieldPullback g (t j)) B ∧
        IsQAmple f (-A) ∧ IsQAmple g B

def IsSmallCanonicalFlipType := ∀ {k : Type u} [Field k] {X Y S : Scheme.{u}},
  (S ⟶ Spec (.of k)) → (X ⟶ S) → (Y ⟶ S) → X.RationalMap Y → Prop

end GeoVolumeTwo.Birational
