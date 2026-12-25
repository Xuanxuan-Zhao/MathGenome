import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_EulerBundle
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Duality.RelativeFundamentalClass

noncomputable section

open CategoryTheory
open scoped unitInterval
open Geo0702.Cohomology.Spec (Relative productSubspaces relativeExterior relativeEval)
open JointGeometry.ThomIso.Specs (F₂)
open JointGeometry.EulerBundle.Specs (realPair relativeProduct IsLineGenerator)
open P202Specs.SingularChains (Chains)
open P202Specs.RelativeSingularChains (Pair ordinary)
open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.ChainLES (cycleClass)

namespace JointGeometry.MOClasses.ThomStabilization.PrismProduct.Specs

abbrev prismPair (P : Pair.{0}) : Pair.{0} :=
  boundaryPair (I × P.space) (P202Specs.RelativeFundamentalClass.Box.fullBoundary P.subspace)

theorem productOpen (Q : Pair.{0}) (hQ : IsOpen Q.subspace) :
    (productSubspaces Q realPair).IsOpen :=
  ⟨hQ.preimage continuous_fst,
    (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ULift ℝ)))).preimage
      continuous_snd⟩

/-- The prism parameter is reflected before mapping the interval to the real line. -/
def reflectedPrismMap {P Q : Pair.{0}} (i : P ⟶ Q) :
    prismPair P ⟶ (productSubspaces Q realPair).unionPair where
  map := TopCat.ofHom ⟨fun z => (i.map z.2, ULift.up (2 * (unitInterval.symm z.1 : ℝ) - 1)),
    (i.map.hom.continuous.comp continuous_snd).prodMk
      (continuous_uliftUp.comp
        ((continuous_const.mul
          (continuous_subtype_val.comp (unitInterval.symmHomeomorph.continuous.comp
            continuous_fst))).sub continuous_const))⟩
  mapsTo := by
    intro z hz
    change _ ∨ (ULift.up (2 * (unitInterval.symm z.1 : ℝ) - 1) : ULift ℝ) ≠ 0
    rcases hz with hz | hz | hz
    · right
      rw [hz, unitInterval.symm_zero]
      intro h
      have he := congrArg ULift.down h
      change (2 * (1 : ℝ) - 1) = 0 at he
      norm_num at he
    · right
      rw [hz, unitInterval.symm_one]
      intro h
      have he := congrArg ULift.down h
      change (2 * (0 : ℝ) - 1) = 0 at he
      norm_num at he
    · exact Or.inl (i.mapsTo hz)

abbrev quotientPrism (P : Pair.{0}) (k : ℕ) (c : Chains F₂ P.space k) :=
  quotientChain F₂ (prismPair P) (k + 1)
    (P202Specs.RelativeFundamentalClass.PrismLiftGeneric.prismChain F₂ k c)

def evaluateOnReflectedPrism_type : Prop :=
  ∀ {P Q : Pair.{0}} (i : P ⟶ Q) (hQ : IsOpen Q.subspace) (k : ℕ)
    (a : Relative F₂ Q k) (l : Relative F₂ realPair 1), IsLineGenerator l →
    ∀ (c : Chains F₂ P.space k)
      (hc : (ordinary F₂ F₂ P).d (k : ℤ) ((ComplexShape.down ℤ).next (k : ℤ))
        (quotientChain F₂ P k c) = 0)
      (hp : (ordinary F₂ F₂ (prismPair P)).d ((k + 1 : ℕ) : ℤ) (k : ℤ)
        (quotientPrism P k c) = 0),
    relativeEval F₂ (productSubspaces Q realPair).unionPair ((k + 1 : ℕ) : ℤ)
      (relativeExterior F₂ relativeProduct (productOpen Q hQ) k 1 a l)
      ((JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map
        (reflectedPrismMap i)
        (cycleClass (ordinary F₂ F₂ (prismPair P)) (k : ℤ) (by simp)
          (quotientPrism P k c) hp)) =
    relativeEval F₂ Q (k : ℤ) a
      ((JointGeometry.Homology.Specs.relativeHomologyFunctor F₂ (k : ℤ)).map i
        (cycleClass (ordinary F₂ F₂ P) ((ComplexShape.down ℤ).next (k : ℤ)) rfl
          (quotientChain F₂ P k c) hc))

end JointGeometry.MOClasses.ThomStabilization.PrismProduct.Specs
