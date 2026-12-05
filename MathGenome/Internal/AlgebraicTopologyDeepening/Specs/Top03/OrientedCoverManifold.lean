import MathGenome.Internal.AlgebraicTopologyDeepening.Specs.Top03.OrientationSignSystem

/-! The closed manifold and ordinary orientation on the signed local-homology cover. -/

open CategoryTheory
open P202Specs.LocalOrientation P202Specs.RelativeSingularChains
open Top03Specs.OrientationSignSystem (projection sheetSwap)

universe u

noncomputable section

namespace Top03Specs.OrientedCoverManifold

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {A : Manifold n M}

/-- An inverse branch of the projection on the sheet of a signed ball class. -/
def IsSignedSheet (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n)
    (e : OpenPartialHomeomorph (IntegralCover A) M) : Prop :=
  e.source = basicSheet B g ∧ e.target = B.interior ∧
    ∀ z ∈ e.source, e z = projection A z

/-- Lift the base coordinate chart along the signed projection sheet. -/
def liftedAtlas (A : Manifold n M) : Set (Chart n (IntegralCover A)) :=
  {c | ∃ (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n),
    IsGenerator ℤ g ∧ ∃ e, IsSignedSheet B g e ∧ c = e.trans B.chart}

/-- A map taking the complement of a point into the complement of its image
induces the indicated morphism of local pairs. -/
def pointPairMap {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (h : ∀ y, f y = f x → y = x) :
    localPair X x ⟶ localPair Y (f x) :=
  ⟨TopCat.ofHom f, fun y hy he => hy (h y he)⟩

/-- The actual homology map of the projection on a signed sheet, followed by
inclusion of the base neighborhood into the base local pair. The full
projection sends other lifts of the deleted point to that point, so the
domain of this pair map is the sheet. -/
def sheetProjectionPair (A : Manifold n M) (U : Set (IntegralCover A))
    (hp : Continuous (projection A)) (hU : Set.InjOn (projection A) U) (z : U) :
    localPair U z ⟶ localPair M z.val.1 :=
  pointPairMap (⟨fun w : U => projection A w.val,
    hp.comp continuous_subtype_val⟩ : C(U, M)) z
    (fun w he => Subtype.ext (hU w.property z.property he))

def sheetProjection (A : Manifold n M) (U : Set (IntegralCover A))
    (hp : Continuous (projection A)) (hU : Set.InjOn (projection A) U) (z : U) :
    LocalGroup ℤ U z n →ₗ[ℤ] LocalGroup ℤ M z.val.1 n :=
  ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (sheetProjectionPair A U hp hU z)).hom

/-- The action of the actual sheet involution on the deleted-point pairs. -/
def swapLocal (A : Manifold n M) (hs : Continuous (sheetSwap A))
    (hi : Function.Injective (sheetSwap A)) (z : IntegralCover A) :
    LocalGroup ℤ (IntegralCover A) z n →ₗ[ℤ]
      LocalGroup ℤ (IntegralCover A) (sheetSwap A z) n :=
  ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
    (pointPairMap ⟨sheetSwap A, hs⟩ z (fun _ he => hi he))).hom

/-- Comparing an upstairs class with the signed base generator via the two
actual maps out of a sheet local group. -/
def LiftsGenerator (A : Manifold n M) (hp : Continuous (projection A))
    (o : LocalChoice ℤ n (IntegralCover A)) : Prop :=
  ∀ (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n),
    IsGenerator ℤ g → ∀ e, IsSignedSheet B g e →
    ∀ (h : Set.InjOn (projection A) e.source) (z : e.source),
      ∃ a : LocalGroup ℤ e.source z n,
        ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
          (openLocalInclusion e.source z)).hom a = o z.val ∧
        sheetProjection A e.source hp h z a = z.val.2.val

def projectionContinuous : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    Continuous (projection A)

def signedSheets : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (B : CoordinateBall A) (g : SupportedGroup ℤ M B.closed n),
    IsGenerator ℤ g → ∃ e, IsSignedSheet B g e

def compact : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [CompactSpace M] (A : Manifold n M),
    CompactSpace (IntegralCover A)

def manifold : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M),
    ∃! A' : Manifold n (IntegralCover A), A'.atlas = liftedAtlas A

/-- In each signed sheet both arrows in the local-homology comparison are
isomorphisms. The right arrow is the sheet homeomorphism followed by base excision. -/
def localComparison : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (hp : Continuous (projection A)) (B : CoordinateBall A)
    (g : SupportedGroup ℤ M B.closed n) (e : OpenPartialHomeomorph (IntegralCover A) M),
    IsSignedSheet B g e → ∀ (h : Set.InjOn (projection A) e.source) (z : e.source),
      IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (openLocalInclusion e.source z)) ∧
      IsIso ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map
        (sheetProjectionPair A e.source hp h z))

/-- The unique ordinary orientation determined on every signed sheet by
the base generator labeling the point. -/
def orientation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (hp : Continuous (projection A)) (A' : Manifold n (IntegralCover A)),
    A'.atlas = liftedAtlas A →
    ∃! o : Orientation ℤ A', LiftsGenerator A hp o.val

def reversesOrientation : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (A : Manifold n M)
    (hp : Continuous (projection A)) (A' : Manifold n (IntegralCover A))
    (o : Orientation ℤ A'), LiftsGenerator A hp o.val →
    ∃ (hs : Continuous (sheetSwap A)) (hi : Function.Injective (sheetSwap A)),
      ∀ z, swapLocal A hs hi z (o.val z) = -(o.val (sheetSwap A z))

end Top03Specs.OrientedCoverManifold
