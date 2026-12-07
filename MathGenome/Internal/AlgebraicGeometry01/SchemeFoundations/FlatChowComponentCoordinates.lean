import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.FlatChowComponentCoordinates
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts
import MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOnChow
import Batteries.Tactic.OpenPrivate

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace SchemeFoundations.FlatChowComponentCoordinates

open ChowCycleSpecs
open Specs.SchemeFoundations.FlatChowComponentCoordinates
open Specs.SchemeFoundations.FlatPullbackOnChow (PreservesRelations)

open private ambientFlatPull_of_components chowDecomposition_flatPull
  pureRelativeDimension_openImmersion from MathGenome.Internal.AlgebraicGeometry01.SchemeFoundations.FlatPullbackOfChowProducts

theorem componentFlat : componentFlatType.{u} := by
  intro k _ X Y p q ι κ EX EY f _ t g hfac i
  let := EX.isOpen i
  let := EY.isOpen (t i)
  have square : IsPullback (𝟙 (EX.scheme i)) (g i)
      (EX.inclusion i ≫ f) (EY.inclusion (t i)) :=
    .of_horiz_isIso_mono ⟨by simpa only [Category.id_comp] using (hfac i).symm⟩
  exact MorphismProperty.of_isPullback (P := @Flat) square inferInstance

theorem assembleFlatPull : assembleFlatPullType.{u} := by
  intro k _ X Y _ _ p q _ _ ι κ _ _ EX EY f _ _ t g hg e hd he hfac F hF
  apply ambientFlatPull_of_components EX EY f t g hg e hd he hfac
  intro i j b
  exact hF i j (b (t i))

theorem ambientFlatPull_apply : ambientFlatPull_applyType.{u} := by
  intro k _ X Y _ _ p q _ _ ι κ _ _ EX EY f _ _ t g hg e hd he hfac F hF
    t' g' e' hd' G hfac' hG
  classical
  have indices : t' = t := by
    funext i
    let := EX.integral i
    let x : EX.scheme i := Nonempty.some inferInstance
    have hpoint := congrArg (fun h : EX.scheme i ⟶ Y => h x) ((hfac' i).trans (hfac i).symm)
    change EY.inclusion (t' i) (g' i x) = EY.inclusion (t i) (g i x) at hpoint
    by_contra hne
    exact Set.disjoint_left.mp (EY.disjoint hne) ⟨g' i x, rfl⟩ ⟨g i x, hpoint.symm⟩
  subst t'
  have shifts : e' = e := by
    funext i
    have h := hd i
    have h' := hd' i
    omega
  subst e'
  have hA := assembleFlatPull EX EY f t g hg e hd he hfac F hF
  obtain ⟨_, DY, _, hDY, hc, hr, hA, _⟩ := hA
  obtain ⟨_, DY', _, hDY', hc', hr', hG, _⟩ := hG
  intro j b i
  let (a : κ) := EY.noetherian a
  let (a : κ) := EY.isOpen a
  let (a : κ) := EY.isClosed a
  let a := t i
  let r : ℤ := (EY.dim a : ℤ) - j
  let v : Chow Y r := (DY r).symm (Pi.single a (b a))
  have hv : b a = DY r v a := by
    simp [v]
  have hrel : PreservesRelations (EY.inclusion a) r 0
      (pureRelativeDimension_openImmersion (EY.inclusion a)) :=
    FlatPullbackOnChow.preservesRelations q (EY.inclusion a) 0
      (pureRelativeDimension_openImmersion (EY.inclusion a)) r
  have hw : b a = DY' r v a := hv.trans
    ((chowDecomposition_flatPull EY DY hDY a r v hrel).symm.trans
      (chowDecomposition_flatPull EY DY' hDY' a r v hrel))
  exact (hG i j b v hw).trans (hA i j b v hv).symm

end SchemeFoundations.FlatChowComponentCoordinates
