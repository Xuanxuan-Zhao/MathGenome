import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowupUniversalProperty
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.Topology.KrullDimension

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open Specs.SchemeFoundations.BlowupOfIdeal (blowup imageIdeal)
open SchemeFoundations.DivisorSpecs (IsEffectiveCartier)

universe u

namespace Specs.SchemeFoundations.SmoothSurfaceComponents

noncomputable section

/-- The ideal of the closed point with its residue-field scheme structure. -/
abbrev pointIdeal {X : Scheme.{u}} (p : X) : X.IdealSheafData :=
  (X.fromSpecResidueField p).ker

abbrev pointBlowup {X : Scheme.{u}} (p : X) : Over X :=
  blowup X (pointIdeal p)

abbrev exceptional {X : Scheme.{u}} (p : X) :
    (pointBlowup p).left.IdealSheafData :=
  imageIdeal (pointIdeal p) (pointBlowup p).hom

/-- The actual inclusions of a family of opens as a coproduct over the base. -/
def OpenCoproduct {ι : Type u} {X S : Scheme.{u}} (U : ι → X.Opens) (f : X ⟶ S) : Prop :=
  Nonempty (IsColimit (Over.liftCocone (Cofan.mk X fun i => (U i).ι) f))

/-- A clopen partition by integral schemes. Infinitude allows further closed-point
blowups, since a point blowup is an isomorphism over the complement of its center. -/
structure IntegralPartition {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens) : Prop where
  cover : ⨆ i, U i = ⊤
  disjoint : Pairwise (fun i j => Disjoint (U i) (U j))
  closed : ∀ i, IsClosed (U i : Set X)
  integral : ∀ i, IsIntegral (U i).toScheme
  infinite : ∀ i, Infinite ↥((U i).toScheme)

def SmoothComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [Smooth f],
    (∀ C : irreducibleComponents X, topologicalKrullDim ↥C.1 = 2) →
    ∃ U : irreducibleComponents X → X.Opens,
      (∀ C, (U C : Set X) = C.1) ∧ IntegralPartition U ∧
      (∀ C, Smooth ((U C).ι ≫ f)) ∧ OpenCoproduct U f

def FiniteComponentsStatement : Prop :=
  ∀ (X : Scheme.{u}) [IsNoetherian X], Finite (irreducibleComponents X)

/-- A finite-type scheme over a field has finitely many irreducible components. -/
def FiniteTypeComponentsStatement : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [LocallyOfFiniteType f] [QuasiCompact f], Finite (irreducibleComponents X)

/-- Over an integral scheme a blowup with proper center is integral and dominant. -/
def IntegralBlowupStatement : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (_h : I.support ≠ ⊤),
    IsIntegral (blowup X I).left ∧ IsDominant (blowup X I).hom

/-- The restricted blowup over an arbitrary open is the blowup of the restricted
ideal. The comparison identifies the exceptional ideal as a subsheaf. -/
def OpenBlowupComparisonStatement : Prop :=
  ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.Opens),
    let π := (blowup X I).hom
    let J := imageIdeal I U.ι
    let β := (blowup U.toScheme J).hom
    ∃ e : (blowup U.toScheme J).left ≅ (π ⁻¹ᵁ U).toScheme,
      e.hom ≫ (π ∣_ U) = β ∧
      (imageIdeal I π).comap (e.hom ≫ (π ⁻¹ᵁ U).ι) =
        imageIdeal J β

/-- The coproduct of the actual restrictions of a point blowup. The restriction
over the unique component containing the center is the point blowup of that
component. The other restrictions are identified with their bases by their
projections and have the empty exceptional divisor. -/
structure PointComparison {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens)
    (p : X) (hp : IsClosed ({p} : Set X)) : Prop where
  partition : IntegralPartition (fun i => (pointBlowup p).hom ⁻¹ᵁ U i)
  coproduct : OpenCoproduct (fun i => (pointBlowup p).hom ⁻¹ᵁ U i) (pointBlowup p).hom
  center : ∃! i, p ∈ U i
  cartier : IsEffectiveCartier (exceptional p)
  affected : ∀ i (h : p ∈ U i),
    let π := (pointBlowup p).hom
    let q : (U i).toScheme := ⟨p, h⟩
    ∃ e : (pointBlowup q).left ≅ (π ⁻¹ᵁ U i).toScheme,
      e.hom ≫ (π ∣_ U i) = (pointBlowup q).hom ∧
      (exceptional p).comap (e.hom ≫ (π ⁻¹ᵁ U i).ι) = exceptional q
  unaffected : ∀ i, p ∉ U i →
    let π := (pointBlowup p).hom
    (pointIdeal p).comap (U i).ι = ⊤ ∧ IsIso (π ∣_ U i) ∧
      (exceptional p).comap (π ⁻¹ᵁ U i).ι = ⊤
  dominant : ∀ i, IsDominant ((pointBlowup p).hom ∣_ U i)

def PointBlowupComponentsStatement : Prop :=
  ∀ {ι : Type u} {X : Scheme.{u}} (U : ι → X.Opens),
    IntegralPartition U → ∀ p (hp : IsClosed ({p} : Set X)), PointComparison U p hp

/-- Finite sequences whose successors are the actual point blowups. The final
scheme is indexed by the sequence, including the zero-step sequence. -/
inductive PointSequence : Scheme.{u} → Scheme.{u} → Type (u + 1)
  | nil (X : Scheme.{u}) : PointSequence X X
  | cons {X Z : Scheme.{u}} (p : X) (hp : IsClosed ({p} : Set X))
      (tail : PointSequence (pointBlowup p).left Z) : PointSequence X Z

def PointSequence.map {X Z : Scheme.{u}} : PointSequence X Z → (Z ⟶ X)
  | .nil X => 𝟙 X
  | .cons p _ tail => tail.map ≫ (pointBlowup p).hom

/-- Every square restricts the preceding component by inverse image. -/
def PointSequence.Componentwise {ι : Type u} {X Z : Scheme.{u}} :
    PointSequence X Z → (ι → X.Opens) → Prop
  | .nil _, U => IntegralPartition U
  | .cons p hp tail, U =>
    PointComparison U p hp ∧ tail.Componentwise (fun i => (pointBlowup p).hom ⁻¹ᵁ U i)

def PointBlowupSequenceStatement : Prop :=
  ∀ {ι : Type u} {X Z S : Scheme.{u}} (s : PointSequence X Z)
    (U : ι → X.Opens) (f : X ⟶ S), IntegralPartition U →
    s.Componentwise U ∧ IntegralPartition (fun i => s.map ⁻¹ᵁ U i) ∧
      OpenCoproduct (fun i => s.map ⁻¹ᵁ U i) (s.map ≫ f) ∧
      (∀ i, IsDominant (s.map ∣_ U i))

end

end Specs.SchemeFoundations.SmoothSurfaceComponents
