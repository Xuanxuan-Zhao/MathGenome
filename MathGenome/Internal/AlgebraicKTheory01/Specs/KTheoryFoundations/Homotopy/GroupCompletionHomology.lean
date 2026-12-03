import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.PontryaginHomologyProducts
import Mathlib.CategoryTheory.Category.Pointed
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.Algebra.Group.Submonoid.Operations

/-! Integral homology localization for coherently commutative monoidal spaces.
A reduced special Γ-space (covariant on finite pointed sets) presents such a
space. Restriction along the simplicial circle gives its associative bar. -/

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial DirectSum Topology Classical

universe u

namespace KTheoryFoundations.GroupCompletionHomologySpec

open ReducedBarSpec

/-- The category of finite pointed sets and basepoint-preserving maps. -/
abbrev FinitePointed :=
  ObjectProperty.FullSubcategory (fun A : Pointed.{0} ↦ Finite A)

/-- The non-basepoint simplices of Δ[1]/∂Δ[1] are the surjections to [1]. -/
abbrev CircleEdge (n : SimplexCategory) :=
  { f : n ⟶ ⦋1⦌ // Function.Surjective f.toOrderHom }

/-- Both constant maps are identified with `none`. -/
def circleLevel (n : SimplexCategory) : FinitePointed :=
  ⟨Pointed.of (none : Option (CircleEdge n)), by
    change Finite (Option (CircleEdge n))
    infer_instance⟩

private def circleRestriction {m n : SimplexCategory} (f : m ⟶ n) :
    Option (CircleEdge n) → Option (CircleEdge m) := fun x ↦
  match x with
  | .none => none
  | .some g => if h : Function.Surjective (f ≫ g.val).toOrderHom
      then some ⟨f ≫ g.val, h⟩ else none

/-- The simplicial circle as a diagram of finite pointed sets. -/
def circle : SimplexCategoryᵒᵖ ⥤ FinitePointed where
  obj n := circleLevel n.unop
  map f := ObjectProperty.homMk ⟨circleRestriction f.unop, rfl⟩
  map_id n := by
    apply ObjectProperty.hom_ext
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some g =>
      change circleRestriction (𝟙 n.unop) (some g) = some g
      simp [circleRestriction, g.property]
  map_comp {n m l} f g := by
    apply ObjectProperty.hom_ext
    apply Pointed.Hom.ext
    funext x
    cases x with
    | none => rfl
    | some a =>
      change circleRestriction (g.unop ≫ f.unop) (some a) =
        circleRestriction g.unop (circleRestriction f.unop (some a))
      by_cases h : Function.Surjective (f.unop ≫ a.val).toOrderHom
      · simp only [circleRestriction, dite_eq_left h, Category.assoc]
      · have h' : ¬Function.Surjective ((g.unop ≫ f.unop) ≫ a.val).toOrderHom := by
          intro H
          apply h
          rw [Category.assoc] at H
          exact Function.Surjective.of_comp (g := g.unop.toOrderHom) H
        simp only [circleRestriction, dite_eq_right h, dite_eq_right h']

/-- The one non-basepoint of the circle in degree one. -/
def circleGenerator : CircleEdge ⦋1⦌ := ⟨𝟙 _, Function.surjective_id⟩

/-- The map selecting a single labelled non-basepoint. -/
def selectPoint {A : FinitePointed} (x : A.obj) (hx : x ≠ A.obj.point) :
    A ⟶ circleLevel ⦋1⦌ :=
  ObjectProperty.homMk
    ⟨fun y ↦ if y = x then some circleGenerator else none, by
      change (if A.obj.point = x then some circleGenerator else none) = none
      exact ite_eq_right (Ne.symm hx)⟩

/-- The Segal map associated to an enumeration of the non-basepoints. -/
def gammaSegalMap (G : FinitePointed ⥤ SSet.{u}) {A : FinitePointed} {n : ℕ}
    (e : A.obj ≃ Option (Fin n)) (he : e A.obj.point = none) :
    G.obj A ⟶ DerivedBarSegalComparisonSpec.simplicialPower (G.obj (circleLevel ⦋1⦌)) n :=
  let p (i : Fin n) := selectPoint (e.symm (some i)) (by
    intro h
    have := congrArg e h
    simp [he] at this)
  { app := fun k ↦ ↾fun a i ↦ (G.map (p i)).app k a
    naturality := by
      intro k l f
      ext a
      funext i
      exact congrArg (fun h ↦ h a) ((G.map (p i)).naturality f) }

/-- A reduced special Γ-space in simplicial sets, with no group-like or
countability condition. -/
structure CommutativeMonoidalSpace where
  diagram : FinitePointed ⥤ SSet.{u}
  reduced : ∀ k, Unique ((diagram.obj (circleLevel ⦋0⦌)).obj k)
  special : ∀ (A : FinitePointed) (n : ℕ) (e : A.obj ≃ Option (Fin n))
    (he : e A.obj.point = none),
    TopologyModelSpec.IsWeakEquivalence (SSet.toTop.map (gammaSegalMap diagram e he)).hom

/-- The underlying reduced bar uses exactly the shared realization and edge unit. -/
def bar (M : CommutativeMonoidalSpace.{u}) : ReducedSimplicialBar.{u} where
  rows := circle ⋙ M.diagram
  zeroUnique := M.reduced

abbrev monoidSpace (M : CommutativeMonoidalSpace.{u}) : TopCat.{u} :=
  PontryaginHomologySpec.monoidSpace (bar M)

abbrev completedSpace (M : CommutativeMonoidalSpace.{u}) : TopCat.{u} :=
  PontryaginHomologySpec.completedSpace (bar M)

/-- The actual map sending an element to its realized bar edge. -/
def completion (M : CommutativeMonoidalSpace.{u}) : monoidSpace M ⟶ completedSpace M :=
  letI : CompactlyGeneratedSpace (monoidSpace M) :=
    kification_cg (SSet.toTop.obj ((bar M).rows.obj (op ⦋1⦌)))
  @TopCat.ofHom _ _ (monoidSpace M).str (completedSpace M).str
    (completionUnit (realizedRows (bar M)))

abbrev productInput (M : CommutativeMonoidalSpace.{u}) :=
  PontryaginHomologySpec.productInput (bar M)

abbrev productOutput (M : CommutativeMonoidalSpace.{u}) :=
  PontryaginHomologySpec.productOutput (bar M)

abbrev loopProduct (M : CommutativeMonoidalSpace.{u}) :=
  PontryaginHomologySpec.loopProduct (bar M)

abbrev H := PontryaginHomologySpec.H.{u}

abbrev Hmap {X Y : TopCat.{u}} := @PontryaginHomologySpec.Hmap X Y

abbrev cross {X Y : TopCat.{u}} := @PontryaginHomologySpec.cross X Y

abbrev pointClass := PontryaginHomologySpec.pointClass.{u}

abbrev IsSourcePontryagin (M : CommutativeMonoidalSpace.{u}) :=
  PontryaginHomologySpec.IsSourcePontryagin (bar M)

abbrev IsLoopPontryagin (M : CommutativeMonoidalSpace.{u}) :=
  PontryaginHomologySpec.IsLoopPontryagin (bar M)

/-- The multiplicative set of degree-zero classes is generated by the
classes of points, that is, by the generators from path components. -/
def componentDenominators (M : CommutativeMonoidalSpace.{u})
    [DirectSum.GRing (H (monoidSpace M))] : Submonoid (⨁ n : ℕ, H (monoidSpace M) n) :=
  Submonoid.closure (Set.range fun x : monoidSpace M ↦
    DirectSum.of (H (monoidSpace M)) 0 (pointClass (monoidSpace M) x))

/-- Central localization of a ring, which may be graded commutative with
signs. Fractions use right denominators. -/
structure IsCentralLocalization {R S : Type u} [Ring R] [Ring S]
    (D : Submonoid R) (f : R →+* S) : Prop where
  central : ∀ (d : D) (a : R), (d : R) * a = a * d
  map_units : ∀ d : D, IsUnit (f d)
  fractions : ∀ b : S, ∃ (a : R) (d : D), b * f d = f a
  eq_clearing : ∀ {a b : R}, f a = f b → ∃ d : D, (d : R) * a = d * b

/-- The homology map induced by the bar-edge unit is a graded Pontryagin-ring
localization at the degree-zero classes of the components. -/
def groupCompletionHomology : Prop :=
  ∀ M : CommutativeMonoidalSpace.{u},
    ∃ (r : DirectSum.GRing (H (monoidSpace M)))
      (s : DirectSum.GRing (H (completedSpace M))),
      IsSourcePontryagin M r ∧ IsLoopPontryagin M s ∧
      letI := r
      letI := s
      ∃ f : (⨁ n : ℕ, H (monoidSpace M) n) →+* (⨁ n : ℕ, H (completedSpace M) n),
        (∀ (n : ℕ) (a : H (monoidSpace M) n),
          f (DirectSum.of (H (monoidSpace M)) n a) =
            DirectSum.of (H (completedSpace M)) n (Hmap (completion M) n a)) ∧
        IsCentralLocalization (componentDenominators M) f

end KTheoryFoundations.GroupCompletionHomologySpec
