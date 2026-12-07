import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.ProperPushforwardOnChow
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RelativeProjectiveSpace

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace SchemeFoundations.Specs.RationalEquivalenceByFibres

open ChowCycleSpecs DivisorSpecs
open Specs.ProperPushforwardOnChow (noetherianOfFiniteType chowAddCommGroup)

noncomputable section

abbrev lineMap (k : Type u) [Field k] :
    ( _root_.Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace
      (Spec (.of k)) 1).left ⟶ Spec (.of k) :=
  (_root_.Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).hom

abbrev Line (k : Type u) [Field k] :=
  (_root_.Specs.SchemeFoundations.RelativeProjectiveSpace.projectiveSpace (Spec (.of k)) 1).left

/-- A rational endpoint is a section of the line over the given field. -/
structure Endpoint (k : Type u) [Field k] where
  sectionMap : Spec (.of k) ⟶ Line k
  overBase : sectionMap ≫ lineMap k = 𝟙 _

def Endpoint.point {k : Type u} [Field k] (a : Endpoint k) : Line k :=
  a.sectionMap (IsLocalRing.closedPoint k)

/-- A component of a horizontal cycle on the product. Finite integral combinations
of these components represent arbitrary horizontal cycles. -/
structure HorizontalComponent {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (r : ℤ) where
  scheme : Scheme.{u}
  ι : scheme ⟶ pullback p (lineMap k)
  closed : IsClosedImmersion ι
  integral : IsIntegral scheme
  dimension : HasDimension (topologicalKrullDim scheme) (r + 1)
  dominant : IsDominant (ι ≫ pullback.snd p (lineMap k))

abbrev HorizontalComponent.parameter {k : Type u} [Field k] {P : Scheme.{u}}
    {p : P ⟶ Spec (.of k)} {r : ℤ} (A : HorizontalComponent p r) :
    A.scheme ⟶ Line k :=
  A.ι ≫ pullback.snd _ _

abbrev HorizontalComponent.projection {k : Type u} [Field k] {P : Scheme.{u}}
    {p : P ⟶ Spec (.of k)} {r : ℤ} (A : HorizontalComponent p r) :
    A.scheme ⟶ P :=
  A.ι ≫ pullback.fst _ _

/-- The cycle of a scheme-theoretic fibre on the source. The multiplicity
at a generic point of the fibre is the length of its local ring. -/
def fibreCycle {A T : Scheme.{u}} (q : A ⟶ T) (a : T) (r : ℤ) :
    Cycles A r := by
  classical
  let s := genericPointsIn (q ⁻¹' {a})
  let coeff : CyclePoint A r → ℤ := fun x ↦
    if h : x.1 ∈ s then
      let y := (q.fiberHomeo a).symm ⟨x.1, Set.mem_of_mem_of_subset h (by
        rintro _ ⟨z, _, rfl⟩
        exact z.property)⟩
      ((Module.length ((q.fiber a).presheaf.stalk y)
        ((q.fiber a).presheaf.stalk y)).toNat : ℤ)
    else 0
  exact if hs : s.Finite then
    Finsupp.ofSupportFinite coeff ((hs.preimage Subtype.val_injective.injOn).subset
      (fun _ hx ↦ by by_contra h; exact hx (dite_eq_right h)))
  else 0

abbrev fibreCycleType :=
  ∀ {A T : Scheme.{u}}, (A ⟶ T) → T → (r : ℤ) → Cycles A r

/-- The fibre difference of a horizontal component, projected to the base.
The formula uses the cycle pushforward on generators for the first projection. -/
def projectedDifference {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (r : ℤ) (a b : Endpoint k)
    (A : HorizontalComponent p r) : Cycles P r :=
  (Finsupp.liftAddHom (fun x ↦ zmultiplesHom _ (pushGenerator A.projection x)))
    (fibreCycle A.parameter a.point r - fibreCycle A.parameter b.point r)

def projectedDifferenceType :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) (r : ℤ), Endpoint k → Endpoint k →
      HorizontalComponent p r → Cycles P r

/-- The projected difference vanishes in the Chow group for every finite
linear combination of horizontal components. -/
def horizontalDifferenceZeroType : Prop :=
  ∀ {k : Type u} [Field k] {P : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (r : ℤ) (a b : Endpoint k), a.point ≠ b.point →
    letI : IsNoetherian P := noetherianOfFiniteType p
    ∀ c : HorizontalComponent p r →₀ ℤ,
      QuotientAddGroup.mk' (RationalEquivalence P r)
        (c.sum (fun A m ↦ m • projectedDifference p r a b A)) = (0 : Chow P r)

/-- Each principal generator is a projected fibre difference, with the
zero relation represented by the zero horizontal cycle. -/
def principalIsFibreDifferenceType : Prop :=
  ∀ {k : Type u} [Field k] {P Z : Scheme.{u}}
    (p : P ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (i : Z ⟶ P) [IsClosedImmersion i] [IsIntegral Z] (r : ℤ),
    HasDimension (topologicalKrullDim Z) (r + 1) →
    letI : IsNoetherian P := noetherianOfFiniteType p
    letI : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ p)
    ∀ D ∈ PrincipalWeil Z,
      principalImage r i D = 0 ∨
        ∃ (a b : Endpoint k) (_ : a.point ≠ b.point) (A : HorizontalComponent p r),
          principalImage r i D = projectedDifference p r a b A

end

end SchemeFoundations.Specs.RationalEquivalenceByFibres
