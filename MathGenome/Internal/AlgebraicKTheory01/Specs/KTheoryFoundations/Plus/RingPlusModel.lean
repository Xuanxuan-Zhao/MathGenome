import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Plus.PlusExtension
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.AbsoluteKOne
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.HigherHomotopy

/-! C06 for the common based CW plus pair used in the ring comparisons. -/

noncomputable section

open CategoryTheory
open P202Specs.Topology P202Specs.SingularChains
open scoped MonoidAlgebra

namespace KTheoryFoundations.RingPlusModelSpec

open CoverSpec CoverHomologySpec GroupClassifyingSpec TopologyModelSpec
open PlusCellModelSpec PlusExtensionSpec

universe u v

/-- The positive group in degree `n + 1`, based at the original vertex. -/
abbrev plusK {R : Type u} [Ring R] (X : PlusPair R) (n : ℕ) :=
  HigherPi (n + 1) X.space X.point

abbrev PlusKType := ∀ {R : Type u} [Ring R], PlusPair R → ℕ → Type u

/-- The action on the cover space given by its labelled deck transformations. -/
def deckSpaceAction {Y E : TopCat.{u}} (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) : D →* End E where
  toFun q := End.of (TopCat.ofHom ⟨(a q).val, (a q).val.continuous⟩)
  map_one' := by rw [map_one]; rfl
  map_mul' q r := by rw [map_mul]; rfl

/-- Absolute integral singular chains of a cover with their left deck action. -/
def absoluteCoverChains {Y E : TopCat.{u}} (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) :=
  representedComplex ((Functor.mapEnd E (ordinaryFunctor ℤ ℤ)).comp (deckSpaceAction p a))

/-- The lift of the downstairs map to the pullback cover induces the inclusion
map on chains with coefficients pulled back from the target. -/
def pullbackChainMap {X Y E : TopCat.{u}} (f : C(X, Y)) (p : C(E, Y))
    {D : Type u} [Group D] (a : D →* deck p) :
    absoluteCoverChains (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p) ((pullbackDeck f p).comp a) ⟶
      absoluteCoverChains p a :=
  representedChainMap ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom (pullbackLift f p)))
    (fun q => by
      change (ordinaryFunctor ℤ ℤ).map (deckSpaceAction (E := TopCat.of (CoverPullback f p)) (pullbackProjection f p)
          ((pullbackDeck f p).comp a) q).asHom ≫ _ =
        _ ≫ (ordinaryFunctor ℤ ℤ).map (deckSpaceAction p a q).asHom
      rw [← Functor.map_comp, ← Functor.map_comp]
      rfl)

/-- The homology map induced by the ring plus inclusion with the coefficient
system associated to a right module over the quotient group ring. -/
def inclusionHomology {R : Type u} [Ring R] (X : PlusPair R) :=
  letI := X.normal
  fun (M : Type v) [AddCommGroup M] [Module ℤ[Q R]ᵐᵒᵖ M] (n : ℤ) =>
    let p := X.universalPlus.projection.map
    let a := (X.piPlus.trans X.universalPlus.deckEquiv).toMonoidHom
    HomologicalComplex.homologyMap
      (((rightTensor ℤ[Q R] M).mapHomologicalComplex (ComplexShape.down ℤ)).map
        (pullbackChainMap X.incl p a)) n

/-- The ring plus model exists. Its fundamental group is the elementary
quotient via the original inclusion, and that inclusion preserves homology
for every right module over the quotient group ring. -/
def ringPlusModel : Prop :=
  plusPairExists.{u} ∧
  ∀ (R : Type u) [Ring R] (X : PlusPair R),
    letI := X.normal
    PathConnectedSpace X.space ∧
    (∀ g : G R, X.basedIncl.induced (sourcePiOne X.piBG g) =
      X.piPlus (QuotientGroup.mk' (P R) g)) ∧
    (∃ e : plusK X 0 ≃* Specs.AbsoluteKOne.KOne R,
      ∀ g : G R, e ((higherPiOneEquiv X.point).symm
        (X.basedIncl.induced (sourcePiOne X.piBG g))) = Specs.AbsoluteKOne.of g) ∧
    ∀ (M : Type v) [AddCommGroup M] [Module ℤ[Q R]ᵐᵒᵖ M] (n : ℤ),
      IsIso (inclusionHomology X M n)

end KTheoryFoundations.RingPlusModelSpec
