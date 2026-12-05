import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSheetExactSequences
import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientedCoverManifold

/-! The two point restrictions, the kernel of the local projection, and its
tautological generator in the orientation system. -/

open CategoryTheory HomologicalComplex
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.OrientationSheetExactSequences
open Top03Specs.OrientationSignSystem (projection negGenerator)
open Top03Specs.OrientedCoverManifold (IsSignedSheet sheetProjection LiftsGenerator)

universe u

noncomputable section

namespace Top03Specs.TwistedLocalGenerator

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

abbrev deleted (x : M) : Set M := (localPair M x).subspace
abbrev lift (x : M) (g : IntegralFiber A x) : IntegralCover A := ⟨x, g⟩

abbrev CoverLocal (A : Manifold n M) (x : M) :=
  relativeHomology ℤ ℤ (coverPair A (deleted x)) (n : ℤ)

abbrev TwistedLocal (A : Manifold n M) (x : M) :=
  Top03Specs.LocalSingular.relativeHomology (localPair M x) (orientation A) (n : ℤ)

abbrev LiftLocal (x : M) (g : IntegralFiber A x) :=
  LocalGroup ℤ (IntegralCover A) (lift (A := A) x g) n

/-- The actual pair map to the deleted-point pair at a specified lift. -/
def restrictionPair (x : M) (g : IntegralFiber A x) :
    coverPair A (deleted x) ⟶ localPair (IntegralCover A) (lift (A := A) x g) :=
  pointMap (K := projection A ⁻¹' ({x} : Set M))
    (x := lift (A := A) x g) (show projection A (lift (A := A) x g) ∈ ({x} : Set M) from rfl)

abbrev restrict (x : M) (g : IntegralFiber A x) :
    CoverLocal A x →ₗ[ℤ] LiftLocal (A := A) x g :=
  ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (restrictionPair x g)).hom

/-- Both lifts are deleted in the domain, so projection is a map of pairs. -/
def projectionPair (hp : Continuous (projection A)) (x : M) :
    coverPair A (deleted x) ⟶ localPair M x :=
  ⟨TopCat.ofHom ⟨projection A, hp⟩, fun _ h => h⟩

abbrev project (hp : Continuous (projection A)) (x : M) :
    CoverLocal A x →ₗ[ℤ] LocalGroup ℤ M x n :=
  ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (projectionPair hp x)).hom

abbrev inject {D : AbsoluteData A} {x : M} (R : RelativeData D (deleted x)) :
    TwistedLocal A x →ₗ[ℤ] CoverLocal A x :=
  (homologyMap R.maps.i (n : ℤ)).hom

/-- The deleted-point comparison agrees with the actual arrow from
a signed sheet to the base, after excision into the cover. -/
def IsLocalComparison (hp : Continuous (projection A)) (x : M) (g : IntegralFiber A x)
    (c : LiftLocal (A := A) x g ≃ₗ[ℤ] LocalGroup ℤ M x n) : Prop :=
  ∀ (B : CoordinateBall A) (b : SupportedGroup ℤ M B.closed n),
    IsGenerator ℤ b → ∀ e, IsSignedSheet B b e →
    ∀ (hi : Set.InjOn (projection A) e.source) (hz : lift (A := A) x g ∈ e.source),
      let z : e.source := ⟨lift (A := A) x g, hz⟩
      ∀ a, c (((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
        (openLocalInclusion e.source z)).hom a) = sheetProjection A e.source hp hi z a

/-- Coordinates on the cover group in a chosen ordering of the two lifts. -/
structure Coordinates (hp : Continuous (projection A)) (x : M) (g : IntegralFiber A x) where
  split : CoverLocal A x ≃ₗ[ℤ] (LiftLocal (A := A) x g × LiftLocal (A := A) x (negGenerator g))
  positive : LiftLocal (A := A) x g ≃ₗ[ℤ] LocalGroup ℤ M x n
  negative : LiftLocal (A := A) x (negGenerator g) ≃ₗ[ℤ] LocalGroup ℤ M x n
  restricts : ∀ v, split v = (restrict (A := A) x g v, restrict (A := A) x (negGenerator g) v)
  positiveComparison : IsLocalComparison hp x g positive
  negativeComparison : IsLocalComparison hp x (negGenerator g) negative
  projects : ∀ v, project hp x v = positive (split v).1 + negative (split v).2

def Coordinates.sum {hp : Continuous (projection A)} {x : M} {g : IntegralFiber A x}
    (C : Coordinates hp x g) :
    (LiftLocal (A := A) x g × LiftLocal (A := A) x (negGenerator g)) →ₗ[ℤ] LocalGroup ℤ M x n where
  toFun v := C.positive v.1 + C.negative v.2
  map_add' a b := by
    change C.positive (a.1 + b.1) + C.negative (a.2 + b.2) = _
    rw [map_add, map_add]
    abel
  map_smul' r v := by
    change C.positive (r • v.1) + C.negative (r • v.2) = _
    simp only [RingHom.id_apply, map_zsmul]
    exact (zsmul_add (C.positive v.1) (C.negative v.2) r).symm.trans
      (int_smul_eq_zsmul (LocalGroup ℤ M x n).isModule r _).symm

/-- The kernel identification is given by the actual homology map of the
relative signed injection, expressed in the two deleted-point coordinates. -/
structure KernelCoordinates {D : AbsoluteData A} {x : M} {g : IntegralFiber A x}
    (R : RelativeData D (deleted x)) (C : Coordinates D.projectionContinuous x g) where
  equiv : TwistedLocal A x ≃ₗ[ℤ] LinearMap.ker C.sum
  injects : ∀ v, (equiv v).val = C.split (inject R v)

/-- The intrinsic normalization, expressed without an ordering of the lifts. -/
def IsCanonical {D : AbsoluteData A} {x : M} (R : RelativeData D (deleted x))
    (o : LocalChoice ℤ n (IntegralCover A)) (v : TwistedLocal A x) : Prop :=
  ∀ g : IntegralFiber A x, restrict (A := A) x g (inject R v) = o (lift (A := A) x g)

namespace Expected

def coordinates : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] [ConnectedSpace M]
    (A : Manifold n M) (hp : Continuous (projection A)) (x : M) (g : IntegralFiber A x),
      Nonempty (Coordinates hp x g)

/-- The projection in the frozen relative sequence is the ordinary map of
deleted-point pairs. -/
def relativeProjection : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (x : M) (R : RelativeData D (deleted x)),
    R.maps.p = relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ)
      (projectionPair D.projectionContinuous x)

def kernel : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) (x : M) (R : RelativeData D (deleted x))
    (g : IntegralFiber A x) (C : Coordinates D.projectionContinuous x g),
    Nonempty (KernelCoordinates R C)

def generator : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}
    (D : AbsoluteData A) {x : M} (R : RelativeData D (deleted x))
    {A' : Manifold n (IntegralCover A)} (o : Orientation ℤ A'),
    LiftsGenerator A D.projectionContinuous o.val →
    ∀ (g : IntegralFiber A x) (C : Coordinates D.projectionContinuous x g)
      (K : KernelCoordinates R C),
    (∃! v, IsCanonical R o.val v) ∧
    ∀ v, IsCanonical R o.val v →
      IsGenerator ℤ v ∧ IsGenerator ℤ (K.equiv v) ∧
      (C.positive (K.equiv v).val.1, C.negative (K.equiv v).val.2) = (g.val, -g.val)

end Expected
end Top03Specs.TwistedLocalGenerator
