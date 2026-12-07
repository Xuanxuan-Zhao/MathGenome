import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ClassicalAffineSets
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalLocalizationGluing
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Topology.Sheaves.Sheaf

open CategoryTheory Opposite TopologicalSpace
open Specs.SchemeFoundations.ClassicalAffineSets AlgebraicSet

noncomputable section

namespace Specs.SchemeFoundations.ClassicalRegularSheaf

universe u

variable {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}

/-- The presheaf of local-fraction functions with the given pointwise operations and restrictions. -/
def regularPresheaf (Z : AlgebraicSet k n) :
    TopCat.Presheaf (CommAlgCat.{u} k) (TopCat.of Z.Points) where
  obj U := CommAlgCat.of k (regularFunctions U.unop)
  map i := CommAlgCat.ofHom (restrict (leOfHom i.unop))
  map_id _ := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun _ => rfl
  map_comp _ _ := by
    apply CommAlgCat.hom_ext
    exact AlgHom.ext fun _ => rfl

private theorem regularOnOpen {U : Opens Z.Points} (a b : Z.CoordinateRing)
    (hb : ∀ x : U, eval x.val b ≠ 0) :
    IsRegular U (fun x => eval x.val a / eval x.val b) :=
  fun x => ⟨U, le_rfl, x.property, a, b, fun y => ⟨hb y, rfl⟩⟩

/-- Evaluation of coordinate functions on an open subset. -/
def coordinateEvaluation (U : Opens Z.Points) : Z.CoordinateRing →ₐ[k] regularFunctions U where
  toFun a := ⟨fun x => eval x.val a, by
    change IsRegular U (fun x => eval x.val a)
    simpa using regularOnOpen (U := U) a 1 (fun _ => by simp)⟩
  map_one' := Subtype.ext (funext fun _ => map_one _)
  map_zero' := Subtype.ext (funext fun _ => map_zero _)
  map_mul' _ _ := Subtype.ext (funext fun _ => map_mul _ _ _)
  map_add' _ _ := Subtype.ext (funext fun _ => map_add _ _ _)
  commutes' c := Subtype.ext (funext fun x => (eval x.val).commutes c)

private theorem coordinateEvaluation_isUnit (f : Z.CoordinateRing) :
    IsUnit (coordinateEvaluation (distinguishedOpen f) f) := by
  let U := distinguishedOpen f
  let g : regularFunctions U :=
    ⟨fun x => eval x.val 1 / eval x.val f, by
      change IsRegular U (fun x => eval x.val 1 / eval x.val f)
      exact regularOnOpen 1 f (fun x => x.property)⟩
  refine isUnit_iff_exists_inv.mpr ⟨g, Subtype.ext (funext fun x => ?_)⟩
  change eval x.val f * (eval x.val 1 / eval x.val f) = 1
  have hx : eval x.val f ≠ 0 := x.property
  rw [map_one, one_div, mul_inv_cancel₀ hx]

/-- The canonical map from the localization, defined by the universal property. -/
def fractionEvaluation (f : Z.CoordinateRing) :
    Localization.Away f →ₐ[k] regularFunctions (distinguishedOpen f) :=
  IsLocalization.Away.liftAlgHom f (f := coordinateEvaluation (distinguishedOpen f))
    (coordinateEvaluation_isUnit f)

open _root_.SchemeFoundations.PrincipalLocalizationGluing

def RegularPresheafType :=
  ∀ {k : Type u} [Field k] {n : ℕ} (Z : AlgebraicSet k n),
    TopCat.Presheaf (CommAlgCat.{u} k) (TopCat.of Z.Points)

def CoordinateEvaluationType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (U : Opens Z.Points),
    Z.CoordinateRing →ₐ[k] regularFunctions U

def FractionEvaluationType :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n} (f : Z.CoordinateRing),
    Localization.Away f →ₐ[k] regularFunctions (distinguishedOpen f)

def RegularIsSheaf : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (Z : AlgebraicSet k n),
    (regularPresheaf Z).IsSheaf

def FractionEvaluationApply : Prop :=
  ∀ {k : Type u} [Field k] {n : ℕ} {Z : AlgebraicSet k n}
    (f a : Z.CoordinateRing) (m : ℕ) (x : distinguishedOpen f),
    (fractionEvaluation f (IsLocalization.mk' (Localization.Away f) a
      (Submonoid.pow f m))).val x = eval x.val a / eval x.val f ^ m

def PrincipalOpenEquivalence : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {Z : AlgebraicSet k n}
    (f : Z.CoordinateRing),
    ∃ e : Localization.Away f ≃ₐ[k] regularFunctions (distinguishedOpen f),
      e.toAlgHom = fractionEvaluation f

def PrincipalRestriction : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} {Z : AlgebraicSet k n}
    {f g : Z.CoordinateRing} (h : distinguishedOpen g ≤ distinguishedOpen f),
    ∃ hSpec : PrimeSpectrum.basicOpen g ≤ PrimeSpectrum.basicOpen f,
      (fractionEvaluation g).comp ((ringRes hSpec).restrictScalars k) =
        (restrict h).comp (fractionEvaluation f)

def GlobalEvaluationEquivalence : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ} (Z : AlgebraicSet k n),
    ∃ e : Z.CoordinateRing ≃ₐ[k] regularFunctions (⊤ : Opens Z.Points),
      e.toAlgHom = coordinateEvaluation ⊤

end Specs.SchemeFoundations.ClassicalRegularSheaf
