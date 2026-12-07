import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.AffineCoverCohomology
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProjectiveTwistSheaves
import Mathlib.LinearAlgebra.PerfectPairing.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open LinearAlgebraicGroups.Cohomology.ArithmeticProjectiveFiniteness
open LinearAlgebraicGroups.Specs.OrderedCechComparison
open SchemeFoundations.LineBundleSpecs
open Specs.SchemeFoundations.AffineCoverCohomology
open Specs.SchemeFoundations.DerivedSchemeSections
open _root_.SchemeFoundations.DerivedSchemeSections
open Specs.SchemeFoundations.ProjectiveTwistSheaves
open scoped AlgebraicGeometry TensorProduct

noncomputable section

universe u

attribute [local instance] Classical.propDecidable

namespace Specs.SchemeFoundations.ProjectiveTwistCohomology

abbrev Index (n : ℕ) := Fin (n + 1)
abbrev Exponent (n : ℕ) (d : ℤ) := LaurentExponents (Index n) d

/-- In dimension zero the one coordinate is invertible on the entire scheme. -/
abbrev Lower (n : ℕ) (d : ℤ) := {a : Exponent n d // n = 0 ∨ ∀ i, 0 ≤ a.val i}
abbrev Upper (n : ℕ) (d : ℤ) := {a : Exponent n d // n = 0 ∨ ∀ i, a.val i < 0}

def traceDegree (n : ℕ) : ℤ := -((n + 1 : ℕ) : ℤ)

def traceExponent (n : ℕ) : Upper n (traceDegree n) :=
  ⟨⟨fun _ => -1, by simp [traceDegree, Index]⟩, Or.inr (fun _ => by change (-1 : ℤ) < 0; decide)⟩

def complementaryExponent {n : ℕ} {d : ℤ} (a : Lower n d) :
    Upper n (traceDegree n - d) :=
  ⟨⟨fun i => -1 - a.val.val i, by
    rw [Finset.sum_sub_distrib, a.val.property]
    simp [traceDegree, Index]⟩,
    a.property.imp_right (fun h i => by change -1 - a.val.val i < 0; have := h i; omega)⟩

def zeroExponent (d : ℤ) : Exponent 0 d := ⟨fun _ => d, by simp [Index]⟩

abbrev J (n : ℕ) := ULift.{u} (Index n)

abbrev LaurentComplex (A : CommRingCat.{u}) (n : ℕ) (d : ℤ) :=
  (ChartModules.twist (A := A) (I := Index n) d).complex

/-- Coefficients in one intersection of the ordered Laurent complex. -/
def laurentCoefficient (A : CommRingCat.{u}) (n : ℕ) (d : ℤ) (q : ℕ)
    (x : (LaurentComplex A n d).X q) (t : Fin (q + 1) ↪o J.{u} n)
    (a : Exponent n d) : A :=
  ((ChartModules.sectionEquiv (ChartModules.twist (A := A) d) q t (x t)).val :
    LaurentPolynomial A (Index n)).coeff a.val

/-- The computation in the ordered Laurent model, including the representatives
that fix the bases and the sign in top degree. -/
structure LaurentCalculation (A : CommRingCat.{u}) (n : ℕ) (d : ℤ) where
  lower : (LaurentComplex A n d).homology 0 ≃ₗ[A] (Lower n d →₀ A)
  upper : (LaurentComplex A n d).homology n ≃ₗ[A] (Upper n d →₀ A)
  lower_coeff (z : (LaurentComplex A n d).cycles 0)
      (t : Fin 1 ↪o J.{u} n) (a : Lower n d) :
    lower ((LaurentComplex A n d).homologyπ 0 z) a =
      laurentCoefficient A n d 0 ((LaurentComplex A n d).iCycles 0 z) t a.val
  upper_coeff (z : (LaurentComplex A n d).cycles n)
      (t : Fin (n + 1) ↪o J.{u} n) (a : Upper n d) :
    upper ((LaurentComplex A n d).homologyπ n z) a =
      laurentCoefficient A n d n ((LaurentComplex A n d).iCycles n z) t a.val
  upper_representative (f : Upper n d →₀ A) :
    ∃ z : (LaurentComplex A n d).cycles n,
      upper ((LaurentComplex A n d).homologyπ n z) = f ∧
      ∀ (t : Fin (n + 1) ↪o J.{u} n) (a : Exponent n d),
        laurentCoefficient A n d n ((LaurentComplex A n d).iCycles n z) t a =
          if h : n = 0 ∨ ∀ i, a.val i < 0 then f ⟨a, h⟩ else 0
  vanishes (q : ℕ) (h0 : q ≠ 0) (hn : q ≠ n) :
    IsZero ((LaurentComplex A n d).homology q)

def LaurentStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ) (d : ℤ), Nonempty (LaurentCalculation A n d)

variable {A : CommRingCat.{u}} {n : ℕ} {p : Pieces A n}

abbrev Cover (G : Gluing p) (i : J.{u} n) := chart G {i.down}

abbrev GeometricComplex (G : Gluing p) (d : ℤ) :=
  (orderedCechValue (Model p).hom (Cover G)).obj (modelTwist p d)

abbrev H (p : Pieces A n) (d : ℤ) (q : ℕ) :=
  (baseCohomologyValue (Model p).hom ⊤ q).obj (modelTwist p d)

abbrev GlobalSections (p : Pieces A n) (d : ℤ) :=
  (sectionsFunctor (Over.mk (Model p).hom)).obj (modelTwist p d)

/-- The degree-zero derived unit, with scalars identified by the affine-cover interface. -/
def sectionUnit (p : Pieces A n) (d : ℤ) : GlobalSections p d ⟶ H p d 0 :=
  (sectionsFunctor (Over.mk (Model p).hom)).toRightDerivedZero.app (modelTwist p d) ≫
    (sectionCohomologyIso (Model p).hom 0).hom.app (modelTwist p d)

set_option backward.isDefEq.respectTransparency false in
/-- Multiplication by a global section as a morphism of sheaves. -/
def multiplyBySection {d e : ℤ} {G : Gluing p} {C : ChartCoordinates G} {D}
    (T : TwistCoordinates C D) (s : GlobalSections p d) :
    modelTwist p e ⟶ modelTwist p (d + e) :=
  let f : tensorPresheaf (modelTwist p d) (modelTwist p e) ⟶ (modelTwist p (d + e)).val :=
    tensorToSheaf _ _ ≫ (T.mulIso d e).hom.val
  let S := globalSectionFamily (modelTwist p d) s
  let app (U : (P p).Opensᵒᵖ) :
      Γ(modelTwist p e, U.unop) →ₗ[Γ(P p, U.unop)] Γ(modelTwist p (d + e), U.unop) :=
    (show tensorPresheaf (modelTwist p d) (modelTwist p e) |>.obj U →ₗ[Γ(P p, U.unop)]
      Γ(modelTwist p (d + e), U.unop) from (f.app U).hom).comp
        ((TensorProduct.mk Γ(P p, U.unop) Γ(modelTwist p d, U.unop)
          Γ(modelTwist p e, U.unop)) (S.val U))
  ⟨{ app := fun U => ModuleCat.ofHom (app U)
     naturality := by
       intro U V g
       ext x
       change f.app V (S.val V ⊗ₜ[Γ(P p, V.unop)] (modelTwist p e).val.map g x) =
         (modelTwist p (d + e)).val.map g (f.app U (S.val U ⊗ₜ[Γ(P p, U.unop)] x))
       erw [← PresheafOfModules.naturality_apply f g]
       change _ = f.app V (((modelTwist p d).val.map g (S.val U)) ⊗ₜ[Γ(P p, V.unop)]
         ((modelTwist p e).val.map g x))
       erw [show (modelTwist p d).val.map g (S.val U) = S.val V from S.property g] }⟩

/-- The endpoint cup product is the induced map of multiplication by a global section. -/
def traceAction {d e : ℤ} {G : Gluing p} {C : ChartCoordinates G} {D}
    (T : TwistCoordinates C D) (s : GlobalSections p d) (h : d + e = traceDegree n) :
    H p e n ⟶ H p (traceDegree n) n :=
  (baseCohomologyValue (Model p).hom ⊤ n).map
    (multiplyBySection T s ≫ eqToHom (congrArg (modelTwist p) h))

/-- The geometric Čech comparison has the chart coordinate maps as its components. -/
def ChartComparison {G : Gluing p} {C : ChartCoordinates G} {D} (T : TwistCoordinates C D)
    (w : ∀ q (t : Fin (q + 1) ↪o J.{u} n), tupleOpen (Cover G) t = chart G (ChartModules.tupleIndices t))
    (e : ∀ d, GeometricComplex G d ≅ LaurentComplex A n d) : Prop :=
  ∀ d q (x : (GeometricComplex G d).X q) (t : Fin (q + 1) ↪o J.{u} n),
    ChartModules.sectionEquiv (ChartModules.twist (A := A) d) q t ((e d).hom.f q x t) =
      (T.sections d (Finset.card_pos.mp (by rw [ChartModules.card_tupleIndices]; omega))).toLinearMap
        (ProjTwistingLine.restrictModule (w q t).ge (x t))

/-- The two bases fix the coordinates used for trace. In the interior both
cohomology groups of the pairing vanish. -/
def TracePairing {G : Gluing p} {C : ChartCoordinates G} {D} (T : TwistCoordinates C D)
    (lower : ∀ d, H p d 0 ≃ₗ[A] (Lower n d →₀ A))
    (upper : ∀ d, H p d n ≃ₗ[A] (Upper n d →₀ A)) : Prop :=
  let τ : H p (traceDegree n) n →ₗ[A] A :=
    (Finsupp.lapply (traceExponent n)).comp (upper (traceDegree n)).toLinearMap
  ∃ B : ∀ d q r, q + r = n → H p d q →ₗ[A] H p (traceDegree n - d) r →ₗ[A] A,
    (∀ d q r h, (B d q r h).IsPerfPair) ∧
    (∀ d (s : GlobalSections p d) (y : H p (traceDegree n - d) n),
      B d 0 n (Nat.zero_add n) (sectionUnit p d s) y =
        τ (traceAction T s (by omega : d + (traceDegree n - d) = traceDegree n) y)) ∧
    (∀ d (x : H p d n) (s : GlobalSections p (traceDegree n - d)),
      B d n 0 (Nat.add_zero n) x (sectionUnit p _ s) =
        τ (traceAction T s (by omega : (traceDegree n - d) + d = traceDegree n) x)) ∧
    (∀ d (a : Lower n d) (b : Upper n (traceDegree n - d)),
      B d 0 n (Nat.zero_add n) ((lower d).symm (Finsupp.single a 1))
        ((upper _).symm (Finsupp.single b 1)) =
          if b = complementaryExponent a then 1 else 0)

/-- The calculation on the actual polynomial projective space and its signed twists. -/
structure ProjectiveComparison (A : CommRingCat.{u}) (n : ℕ) where
  p : Pieces A n
  G : Gluing p
  D : ProjTwistingLine.TwistingData G (ProjTwistingLine.twisting (Spec A) (polynomialAlgebra p))
  C : ChartCoordinates G
  T : TwistCoordinates C D
  actual_twist : ∀ d, twist A n d =
    cast (congrArg (fun Y : Over (Spec A) => Y.left.Modules) (model_eq A n p).symm)
      (modelTwist p d)
  intersections (q : ℕ) (t : Fin (q + 1) ↪o J.{u} n) :
    tupleOpen (Cover G) t = chart G (ChartModules.tupleIndices t)
  chartIso (d : ℤ) : GeometricComplex G d ≅ LaurentComplex A n d
  chartIso_spec : ChartComparison T intersections chartIso
  descent (F : (P p).Modules) : F.IsQuasicoherent → ∀ q : ℕ,
    (baseCohomologyValue (Model p).hom ⊤ q).obj F ≅
      ((orderedCechValue (Model p).hom (Cover G)).obj F).homology q
  quasicoherent (d : ℤ) : (modelTwist p d).IsQuasicoherent
  laurent (d : ℤ) : LaurentCalculation A n d
  descent_natural {F F' : (P p).Modules} (hF : F.IsQuasicoherent) (hF' : F'.IsQuasicoherent)
      (f : F ⟶ F') (q : ℕ) :
    (baseCohomologyValue (Model p).hom ⊤ q).map f ≫ (descent F' hF' q).hom =
      (descent F hF q).hom ≫ homologyMap ((orderedCechValue (Model p).hom (Cover G)).map f) q
  descent_resolution (F : (P p).Modules) (hF : F.IsQuasicoherent) (I : InjectiveResolution F) :
    IsResolutionComparison (Model p).hom (Cover G) I (descent F hF)
  vanishes (q : ℕ) (d : ℤ) : q ≠ 0 → q ≠ n → IsZero (H p d q)

def ProjectiveComparison.cohomologyIso (M : ProjectiveComparison A n) (d : ℤ) (q : ℕ) :
    H M.p d q ≅ (LaurentComplex A n d).homology q :=
  M.descent _ (M.quasicoherent d) q ≪≫ (homologyFunctor _ _ q).mapIso (M.chartIso d)

def ProjectiveComparison.lower (M : ProjectiveComparison A n) (d : ℤ) :
    H M.p d 0 ≃ₗ[A] (Lower n d →₀ A) :=
  (M.cohomologyIso d 0).toLinearEquiv.trans (M.laurent d).lower

def ProjectiveComparison.upper (M : ProjectiveComparison A n) (d : ℤ) :
    H M.p d n ≃ₗ[A] (Upper n d →₀ A) :=
  (M.cohomologyIso d n).toLinearEquiv.trans (M.laurent d).upper

def ProjectiveComparisonStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ), Nonempty (ProjectiveComparison A n)

def ProjectiveStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (n : ℕ), ∃ M : ProjectiveComparison A n,
    TracePairing M.T M.lower M.upper

/-- On the one-chart projective space every signed twist is trivial and
the section represented by the single degree-`d` monomial is a basis. -/
def DimensionZeroStatement : Prop :=
  ∀ (A : CommRingCat.{u}) (M : ProjectiveComparison A 0) (d : ℤ),
    Nonempty (modelTwist M.p d ≅ unit (P M.p)) ∧
    ∃ e : H M.p d 0 ≃ₗ[A] A,
      e ((M.lower d).symm (Finsupp.single ⟨zeroExponent d, Or.inl rfl⟩ 1)) = 1

end Specs.SchemeFoundations.ProjectiveTwistCohomology
