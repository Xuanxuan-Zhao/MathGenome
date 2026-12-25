import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension_DiskGeometry
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOClasses_ThomStabilization_PrismProduct

noncomputable section

open CategoryTheory Opposite
open scoped unitInterval
open JointGeometry.UniversalBundle JointGeometry.MO.Specs
open JointGeometry.MOClasses.Specs (base pointPair pointPairToReduced)
open JointGeometry.Homology.Specs (relativeCohomologyFunctor relativeHomologyFunctor relativeKronecker)
open JointGeometry.MOCoalgebra.Specs (StableModel degreeCast)
open JointGeometry.MOCoalgebra.DiskGeometry.Specs
open JointGeometry.ThomIso.Specs (F₂)
open Geo0702.Cohomology.Spec (Relative)
open P202Specs.CupProduct (H hPullback)
open P202Specs.SingularChains (Chains)
open P202Specs.RelativeSingularChains (ordinary)
open P202Specs.RelativeFundamentalClass.PrismLift (quotientChain)
open P202Specs.RelativeFundamentalClass.PrismLiftGeneric (prismChain)
open P202Specs.ChainLES (cycleClass)

namespace JointGeometry.MOCoalgebra.AtlasPrismProduct.Specs

/-- Reflect the interval coordinate, interchanging the two end faces. -/
def reflectCylinder (n : ℕ) : diskCylinderPair n ⟶ diskCylinderPair n where
  map := TopCat.ofHom ⟨fun p => (unitInterval.symm p.1, p.2),
    (unitInterval.symmHomeomorph.continuous.comp continuous_fst).prodMk continuous_snd⟩
  mapsTo := by
    intro p hp
    change p.1 = 0 ∨ p.1 = 1 ∨ universalOnSphere n p.2 at hp
    change unitInterval.symm p.1 = 0 ∨ unitInterval.symm p.1 = 1 ∨ universalOnSphere n p.2
    rcases hp with h | h | h
    · exact Or.inr (Or.inl (h ▸ unitInterval.symm_zero))
    · exact Or.inl (h ▸ unitInterval.symm_one)
    · exact Or.inr (Or.inr h)

def evaluateStabilizedThomPrism_type : Prop :=
  ∀ {lift} {pairMap}, StabilizationFormula lift → PairMapFormula lift pairMap →
  ∀ (W : StableModel) (n d : ℕ) (f : C(BO n, BO (n + 1))),
    JointGeometry.BO.Specs.IsStabilization f →
    ∀ (a : H F₂ (base (n + 1)) d),
    let k := n + d
    let u := W.thom n d (hPullback F₂ (TopCat.ofHom f) d a)
    let v := degreeCast (thomStage (n + 1))
      (by dsimp [k]; omega : ((n + 1 : ℕ) : ℤ) + (d : ℤ) = ((k + 1 : ℕ) : ℤ))
      (W.thom (n + 1) d a)
    ∀ (uRel : Relative F₂ (pointPair (thomStage n)) (k : ℤ))
      (vRel : Relative F₂ (pointPair (thomStage (n + 1))) ((k + 1 : ℕ) : ℤ)),
      pointPairToReduced (thomStage n) (k : ℤ) uRel =
        degreeCast (thomStage n) (Nat.cast_add n d).symm u →
      pointPairToReduced (thomStage (n + 1)) ((k + 1 : ℕ) : ℤ) vRel = v →
    ∀ (c : Chains F₂ (universalDiskPair n).space k)
      (hc : (ordinary F₂ F₂ (universalDiskPair n)).d (k : ℤ)
        ((ComplexShape.down ℤ).next (k : ℤ)) (quotientChain F₂ (universalDiskPair n) k c) = 0)
      (hp : (ordinary F₂ F₂ (diskCylinderPair n)).d ((k + 1 : ℕ) : ℤ) (k : ℤ)
        (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) = 0),
    let x := cycleClass (ordinary F₂ F₂ (universalDiskPair n))
      ((ComplexShape.down ℤ).next (k : ℤ)) rfl (quotientChain F₂ (universalDiskPair n) k c) hc
    let z := cycleClass (ordinary F₂ F₂ (diskCylinderPair n)) (k : ℤ) (by simp)
      (quotientChain F₂ (diskCylinderPair n) (k + 1) (prismChain F₂ k c)) hp
    relativeKronecker F₂ (diskCylinderPair n) ((k + 1 : ℕ) : ℤ)
      ((relativeCohomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map
        (pairMap n ≫ universalDiskCollapse (n + 1)).op vRel)
      ((relativeHomologyFunctor F₂ ((k + 1 : ℕ) : ℤ)).map (reflectCylinder n) z) =
    relativeKronecker F₂ (universalDiskPair n) (k : ℤ)
      ((relativeCohomologyFunctor F₂ (k : ℤ)).map (universalDiskCollapse n).op uRel) x

end JointGeometry.MOCoalgebra.AtlasPrismProduct.Specs
