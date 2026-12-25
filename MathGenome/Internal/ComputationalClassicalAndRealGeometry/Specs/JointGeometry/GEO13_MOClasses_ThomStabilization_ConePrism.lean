import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

noncomputable section

namespace JointGeometry.MOClasses.ThomStabilization.ConePrism.Specs

open CategoryTheory HomologicalComplex
open JointGeometry.CohomologyRing.Specs (F₂)
open JointGeometry.Homology.Specs (Pair relativeKronecker relativeHomologyFunctor)
open JointGeometry.MOClasses.Specs (pointPair pointPairToReduced)
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs (pullback)
open Geo0702.Cohomology.Spec (Relative)
open P202Specs.SingularChains (Chains)
open P202Specs.RelativeSingularChains (ordinary)
open P202Specs.ChainLES (cycleClass)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202Specs.RelativeFundamentalClass.Box (fullBoundary)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (prismChain)
open scoped unitInterval

abbrev prismPair (P : Pair.{0}) : Pair.{0} :=
  boundaryPair (I × P.space) (fullBoundary P.subspace)

def prismPairMap {A Y : BasedSpace.{0}} {P : Pair.{0}} (f : P ⟶ pointPair A)
    (g : BasedMap (suspension A) Y) : prismPair P ⟶ pointPair Y :=
  ⟨TopCat.ofHom ⟨fun z => g (suspMk A (unitInterval.symm z.1) (f.map z.2)),
    g.hom.continuous.comp ((continuous_suspMk A).comp
      ((unitInterval.symmHomeomorph.continuous.comp continuous_fst).prodMk
        (f.map.hom.continuous.comp continuous_snd)))⟩, by
    intro z hz
    change g (suspMk A (unitInterval.symm z.1) (f.map z.2)) ∈ ({Y.point} : Set Y)
    rw [Set.mem_singleton_iff, ← g.point_eq]
    apply congrArg g
    apply suspMk_eq_point
    rcases hz with ht | ht | hx
    · exact Or.inr (Or.inl (ht ▸ unitInterval.symm_zero))
    · exact Or.inl (ht ▸ unitInterval.symm_one)
    · exact Or.inr (Or.inr (f.mapsTo hx))⟩

/-- The evaluation tests use ordinary relative cycles of the actual closed
prism pair. -/
def PrismTests {A Y : BasedSpace.{0}} {P : Pair.{0}} (f : P ⟶ pointPair A)
    (g : BasedMap (suspension A) Y) (k : ℕ) (a : Relative F₂ (pointPair A) k)
    (b : Relative F₂ (pointPair Y) (k + 1 : ℤ)) : Prop :=
  ∀ (c : Chains F₂ P.space k)
    (hc : (ordinary F₂ F₂ P).d (k : ℤ) ((ComplexShape.down ℤ).next (k : ℤ))
      (quotientChain F₂ P k c) = 0),
    let T := prismPair P
    let w := quotientChain F₂ T (k + 1) (prismChain F₂ k c)
    ∃ (hw : (ordinary F₂ F₂ T).d ((k : ℤ) + 1) k w = 0),
      relativeKronecker F₂ (pointPair Y) (k + 1 : ℤ) b
        ((relativeHomologyFunctor F₂ (k + 1 : ℤ)).map (prismPairMap f g)
          (cycleClass (ordinary F₂ F₂ T) k (by simp) w hw)) =
      relativeKronecker F₂ (pointPair A) k a
        ((relativeHomologyFunctor F₂ k).map f
          (cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
            (quotientChain F₂ P k c) hc))

def pullback_eq_suspension_of_prisms : Prop :=
  ∀ (D : JointGeometry.EM.Specs.Family.{0}) (X : BasedCW.{0}) {Y : BasedSpace.{0}}
    (g : BasedMap (suspension X.toBasedSpace) Y) (k : ℕ) {P : Pair.{0}}
    (f : P ⟶ pointPair X.toBasedSpace),
    IsIso ((relativeHomologyFunctor F₂ k).map f) →
    ∀ (a : Relative F₂ (pointPair X.toBasedSpace) k)
      (b : Relative F₂ (pointPair Y) (k + 1 : ℤ)),
      PrismTests f g k a b →
      pullback F₂ (k + 1 : ℤ) g (pointPairToReduced Y (k + 1 : ℤ) b) =
        (D.suspensionIso X k).hom (pointPairToReduced X.toBasedSpace k a)

end JointGeometry.MOClasses.ThomStabilization.ConePrism.Specs
