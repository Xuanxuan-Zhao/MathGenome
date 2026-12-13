import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.BettiDual
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Cycles

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
open P202Specs P202Specs.RelativeSingularChains P202Specs.CohomologyPairs
open GeoVolumeTwo.Analytification
open SchemeFoundations.ChowCycleSpecs
open SchemeFoundations.Specs.ProperPushforwardOnChow (LiftsProperPush)
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations quotientPull)

namespace GeoVolumeTwo.Betti.Rational
open Fundamental Dual

variable {X Y : Variety}

abbrev support (X : Variety) (x : X.left) : Variety :=
  Over.mk (reducedClosureι x ≫ X.hom)

abbrev inclusion (X : Variety) (x : X.left) : support X x ⟶ X :=
  Over.homMk (reducedClosureι x)

def degree (n : ℕ) (r : ℤ) : ℤ := (2*n : ℕ) - 2*r

abbrev ClassMap (X : Variety) [IsNoetherian X.left] (n : ℕ) (r : ℤ) :=
  ChowQ X.left r →ₗ[ℚ] Co (full X) (degree n r)

def ofCycle (X : Variety) [IsNoetherian X.left] (r : ℤ) (c : Cycles X.left r) :
    ChowQ X.left r :=
  (1 : ℚ) ⊗ₜ[ℤ] (QuotientAddGroup.mk' (RationalEquivalence X.left r) c : Chow X.left r)

/-- On each integral subvariety take the complex orientation class of its
reduced closure and push into X. Negative dimensions have no generators. -/
def RepresentsClass [IsNoetherian X.left] {M : Model X (full X)} {n : ℕ}
    (D : PD M n) (r : ℤ) (cl : ClassMap X n r) : Prop :=
  ∀ x : CyclePoint X.left r,
    ∃ (T : Model (support X x.val) (full (support X x.val)))
      (i : full (support X x.val) ⟶ full X) (z : H (full (support X x.val)) (2*r.toNat : ℕ)),
      (∀ t, T.incl t = t) ∧ (∀ t, i.map t = Analytification.push (inclusion X x.val) t) ∧
      Positive T r.toNat z ∧
      D.atDegree (2*r) (cl (ofCycle X r (Finsupp.single x 1))) =
        shift (full X) (show ((2*r.toNat : ℕ) : ℤ) = 2*r by
          have := x.property.1
          omega) (Betti.push i (2*r.toNat : ℕ) z)

def descent : Prop :=
  ∀ (X : Variety) [IsNoetherian X.left] (n : ℕ), projective X →
    SmoothOfRelativeDimension n X.hom → ∀ (M : Model X (full X)), (∀ t, M.incl t = t) →
    ∀ (D : PD M n) (r : ℤ), ∃! cl, RepresentsClass D r cl

def proper : Prop :=
  ∀ (X Y : Variety) [IsNoetherian X.left] [IsNoetherian Y.left] (n m : ℕ),
    projective X → projective Y → SmoothOfRelativeDimension n X.hom →
    SmoothOfRelativeDimension m Y.hom →
    ∀ (M : Model X (full X)) (N : Model Y (full Y)), (∀ t, M.incl t = t) →
    (∀ t, N.incl t = t) → ∀ (D : PD M n) (E : PD N m)
    (f : X ⟶ Y) [IsProper f.left] (F : full X ⟶ full Y),
    (∀ t, F.map t = Analytification.push f t) →
    ∀ (r : ℤ) (a : ClassMap X n r) (b : ClassMap Y m r),
    RepresentsClass D r a → RepresentsClass E r b →
    ∀ (g : Chow X.left r →+ Chow Y.left r), LiftsProperPush f.left r g →
    ∀ c, E.atDegree (2*r) (b (rationalMap g c)) = Betti.push F (2*r) (D.atDegree (2*r) (a c))

def projection : Prop :=
  ∀ (X Y Z : Variety) [IsNoetherian X.left] [IsNoetherian Z.left] (n m : ℕ),
    projective X → projective Y → projective Z → SmoothOfRelativeDimension n X.hom →
    SmoothOfRelativeDimension m Y.hom → SmoothOfRelativeDimension (n+m) Z.hom →
    ∀ (p : Z ⟶ X) (q : Z ⟶ Y), IsPullback p.left q.left X.hom Y.hom →
    ∀ (M : Model X (full X)) (N : Model Z (full Z)), (∀ t, M.incl t = t) →
    (∀ t, N.incl t = t) → ∀ (D : PD M n) (E : PD N (n+m))
    (P : full Z ⟶ full X), (∀ t, P.map t = Analytification.push p t) →
    ∀ [Flat p.left] (e : PureRelativeDimension p.left m)
      (r : ℤ) (h : PreservesRelations p.left r m e)
      (a : ClassMap X n r) (b : ClassMap Z (n+m) (r+m)),
    RepresentsClass D r a → RepresentsClass E (r+m) b →
    ∀ c, HEq (b (rationalMap (quotientPull p.left r m e h) c))
      (((ordinaryCohomologyFunctor ℚ ℚ (degree n r)).map P.map.op).hom (a c))

end GeoVolumeTwo.Betti.Rational
