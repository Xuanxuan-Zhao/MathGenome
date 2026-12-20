import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Spin.TotalComparison
import Mathlib.Algebra.Field.ZMod
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Cohomology.RealProjectiveRing

set_option maxHeartbeats 650000

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex ComplexShape
open P202Specs.CupProduct (H Cochain NaturalCohomologyRing CohomologyRing hPullback cup cocycleValue)
open P202Specs.CohomologyPairs (ordinaryCochains)
open P202Specs.RealProjectiveRing (cupPower)
open P202Specs.SmallChainHomology (OpenCover)
open P202Specs.AlexanderWhitney (interval intervalInclusion)
open Geo0702.CoverComplex.Spec (AbsolutePair C Grid LocalSimplex Subordinate Tuple intersection
  supported mapSimplex map_supported horizontal vertical)

namespace Specs.Geo0702.Spin.ProjectiveGridOperator

universe u z w

abbrev F₂ := ZMod 2

def inverseImageCover {X Y : TopCat.{u}} {α : Type z} (f : X ⟶ Y)
    (U : OpenCover Y α) : OpenCover X α where
  sets i := f ⁻¹' U.sets i
  isOpen i := (U.isOpen i).preimage f.hom.continuous
  covers t := U.covers (f t)

def inverseImageSubordinate {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
    (f : X ⟶ Y) (U : OpenCover Y α) :
    Subordinate (P := AbsolutePair X) (Q := AbsolutePair Y) (inverseImageCover f U) U where
  map := ⟨f, Set.mapsTo_empty _ _⟩
  index := id
  mapsTo _ := fun _ hx => hx

def intersection_inverseImage_type : Prop :=
  ∀ {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
      (f : X ⟶ Y) (U : OpenCover Y α) (p : ℕ) (t : Tuple α p),
    intersection (P := AbsolutePair X) (inverseImageCover f U) t =
      f ⁻¹' intersection (P := AbsolutePair Y) U t

abbrev Cycle (X : TopCat.{u}) (j : ℕ) := (ordinaryCochains F₂ F₂ X).cycles (j : ℤ)

theorem class_surjective (X : TopCat.{u}) (j : ℕ) :
    Function.Surjective ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ)) :=
  (ModuleCat.epi_iff_surjective _).mp inferInstance

def powerRepresentative {X : TopCat.{u}} (C : CohomologyRing F₂ X)
    (x : H F₂ X 1) (j : ℕ) : Cycle X j :=
  (class_surjective X j (cupPower C x j)).choose

def powerRepresentative_class_type : Prop :=
  ∀ {X : TopCat.{u}} (R : CohomologyRing F₂ X) (x : H F₂ X 1) (j : ℕ),
    (ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) (powerRepresentative R x j) =
      cupPower R x j

def cochainComponent {X Y : TopCat.{u}} (f : X ⟶ Y) (q j : ℕ)
    (b : Cochain F₂ X j) : Cochain F₂ Y q →ₗ[F₂] Cochain F₂ X (q+j) :=
  ((cup F₂ X q j).flip b).comp (P202Specs.CupProduct.pullback F₂ f q)

def cochainComponent_represents_type : Prop :=
  ∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (μ : NaturalCohomologyRing.{0,u} F₂)
      (q j : ℕ) (a : Cycle Y q) (b : Cycle X j),
    ∃ c : Cycle X (q+j),
      cocycleValue F₂ X (q+j) c =
        cochainComponent f q j (cocycleValue F₂ X j b) (cocycleValue F₂ Y q a) ∧
      (ordinaryCochains F₂ F₂ X).homologyπ ((q+j : ℕ) : ℤ) c =
        (μ.ring X).product q j
          (hPullback F₂ f q ((ordinaryCochains F₂ F₂ Y).homologyπ (q : ℤ) a))
          ((ordinaryCochains F₂ F₂ X).homologyπ (j : ℤ) b)

section CoverGrid

variable {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]

abbrev Cell (U : OpenCover X α) (p q : ℕ) := C F₂ (AbsolutePair X) U p q

abbrev CoverGrid := Grid (ModuleCat.{w} F₂)

/-- The frozen cover-grid coordinates, with both differentials in those coordinates. -/
structure Coordinates (U : OpenCover X α) (K : CoverGrid.{max u z}) where
  cell : ∀ p q, (K.X p).X q ≅ ModuleCat.of F₂ (Cell U p q)
  horizontal : ∀ p q, (cell p q).hom ≫ ModuleCat.ofHom (Geo0702.CoverComplex.Spec.horizontal (P := AbsolutePair X) F₂ U p q) =
    (K.d p (p+1)).f q ≫ (cell (p+1) q).hom
  vertical : ∀ p q, (cell p q).hom ≫ ModuleCat.ofHom (Geo0702.CoverComplex.Spec.vertical (P := AbsolutePair X) F₂ U p q) =
    (K.X p).d q (q+1) ≫ (cell p (q+1)).hom

abbrev shift (j : ℕ) (K : CoverGrid.{w}) : CoverGrid.{w} :=
  (((embeddingUp'Add (1 : ℕ) j).extendFunctor (ModuleCat.{w} F₂)).mapHomologicalComplex
    (up ℕ)).obj K

abbrev shiftSum (K : CoverGrid.{w}) (r : ℕ) : CoverGrid.{w} :=
  ∏ᶜ fun j : Fin r => shift j.val K

/-- Pull back the front face to the source coordinate with the very same tuple. -/
def front {f : X ⟶ Y} {U : OpenCover Y α} {p q j : ℕ} (t : Tuple α p)
    (s : LocalSimplex (AbsolutePair X) (intersection (inverseImageCover f U) t) (q+j)) :
    LocalSimplex (AbsolutePair Y) (intersection U t) q :=
  ⟨mapSimplex f (interval s.val 0 q (by omega)), by
    apply map_supported f
      (S := intersection (P := AbsolutePair X) (inverseImageCover f U) t)
    · intro x hx
      exact Set.mem_iInter.mpr fun k => Set.mem_iInter.mp hx k
    · rintro _ ⟨x, rfl⟩
      exact s.property ⟨(SimplexCategory.toTop₀.map (intervalInclusion 0 q (q+j) (by omega))) x, rfl⟩⟩

/-- A single shifted morphism in simplex-value coordinates. -/
def ComponentModel {f : X ⟶ Y} {U : OpenCover Y α}
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K) (eX : Coordinates (inverseImageCover f U) L)
    (j : ℕ) (b : Cycle X j) (g : shift j K ⟶ L) : Prop :=
  (∀ p n, n < j → (g.f p).f n = 0) ∧
  (∀ (p q : ℕ) (a : Cell U p q) (t : Tuple α p)
      (s : LocalSimplex (AbsolutePair X) (intersection (inverseImageCover f U) t) (q+j)),
    let e := (K.X p).extendXIso (embeddingUp'Add (1 : ℕ) j) (i := q) (i' := q+j) rfl
    (((eY.cell p q).inv ≫ e.inv ≫ (g.f p).f (q+j) ≫ (eX.cell p (q+j)).hom) a t).val s =
      (a t).val (front t s) *
        cocycleValue F₂ X j b (Finsupp.single (interval s.val q j (by omega)) 1))

/-- The finite sum from the product of shifts for any prescribed cocycles. -/
def GridModel {f : X ⟶ Y} {U : OpenCover Y α}
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K) (eX : Coordinates (inverseImageCover f U) L)
    {r : ℕ} (b : ∀ j : Fin r, Cycle X j.val) (g : shiftSum K r ⟶ L) : Prop :=
  ∃ h : ∀ j : Fin r, shift j.val K ⟶ L,
    (∀ j, ComponentModel eY eX j.val (b j) (h j)) ∧
    g = ∑ j : Fin r, Pi.π _ j ≫ h j

/-- The model for the projective operator uses actual cycle representatives
of the powers of the input degree-one class. -/
def ProjectiveGridModel {f : X ⟶ Y} {U : OpenCover Y α}
    {K L : CoverGrid.{max u z}} (eY : Coordinates U K) (eX : Coordinates (inverseImageCover f U) L)
    (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1)
    {r : ℕ} (g : shiftSum K r ⟶ L) : Prop :=
  ∃ b : ∀ j : Fin r, Cycle X j.val,
    (∀ j, (ordinaryCochains F₂ F₂ X).homologyπ (j.val : ℤ) (b j) =
      cupPower (μ.ring X) x j.val) ∧ GridModel eY eX b g

def gridOperator_type : Prop :=
  ∀ {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
      (f : X ⟶ Y) (U : OpenCover Y α),
    ∃ (K L : CoverGrid.{max u z}) (eY : Coordinates U K) (eX : Coordinates (inverseImageCover f U) L),
      ∀ (r : ℕ) (b : ∀ j : Fin r, Cycle X j.val),
        ∃ g : shiftSum K r ⟶ L, GridModel eY eX b g

def projectiveGridOperator_type : Prop :=
  ∀ {X Y : TopCat.{u}} {α : Type z} [LinearOrder α]
      (f : X ⟶ Y) (U : OpenCover Y α),
    ∃ (K L : CoverGrid.{max u z}) (eY : Coordinates U K) (eX : Coordinates (inverseImageCover f U) L),
      ∀ (μ : NaturalCohomologyRing.{0,u} F₂) (x : H F₂ X 1) (r : ℕ),
        ∃ g : shiftSum K r ⟶ L, ProjectiveGridModel eY eX μ x g

end CoverGrid

def inverseImageCover_type := type_of% @inverseImageCover.{u,z}
def inverseImageSubordinate_type := type_of% @inverseImageSubordinate.{u,z}
def powerRepresentative_type := type_of% @powerRepresentative.{u}
def cochainComponent_type := type_of% @cochainComponent.{u}

end Specs.Geo0702.Spin.ProjectiveGridOperator
