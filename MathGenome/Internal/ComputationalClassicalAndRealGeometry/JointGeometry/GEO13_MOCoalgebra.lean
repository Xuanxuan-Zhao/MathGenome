import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_FiniteComparison
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_CoalgebraLaws
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_MOCoalgebra_ActionCompatibility

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_ActionCompatibility
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_BlockNormalization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_CoalgebraLaws
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_MOCoalgebra_UniversalSuspension
noncomputable section

open CategoryTheory Opposite

namespace JointGeometry.MOCoalgebra

open JointGeometry.MOCoalgebra.Specs
open Spectra.Specs (BasedSpace BasedCW BasedMap suspension suspMap)
open MO.Specs (thomStage)
open EMSpaces.Specs (F₂)
open MOClasses.Specs (evaluate)
open SpaceCofibers.Specs (pullback)

private theorem pullback_comp {X Y Z : BasedSpace.{0}}
    (f : BasedMap X Y) (g : BasedMap Y Z) (k : ℤ) :
    pullback F₂ k (g.comp f) = pullback F₂ k g ≫ pullback F₂ k f :=
  (Homology.Specs.reducedCohomologyFunctor F₂ k).map_comp
    (TopCat.ofHom g.hom).op (TopCat.ofHom f.hom).op

private theorem suspension_of_basedCW (W : StableModel) (C : BasedCW.{0})
    {X : BasedSpace.{0}} (h : C.toBasedSpace = X) (k : ℤ) :
    ∃ s, IsSuspension W X k s := by
  subst X
  exact ⟨(W.D.suspensionIso C k).toLinearEquiv, C, rfl, fun _ => rfl⟩

private theorem suspension_pullback (W : StableModel) {X Y : BasedSpace.{0}} (k : ℤ)
    (f : BasedMap X Y)
    {a : Reduced X k ≃ₗ[F₂] Reduced (suspension X) (k + 1)}
    {b : Reduced Y k ≃ₗ[F₂] Reduced (suspension Y) (k + 1)}
    (ha : IsSuspension W X k a) (hb : IsSuspension W Y k b) (x : Reduced Y k) :
    a (pullback F₂ k f x) = pullback F₂ (k + 1) (suspMap f) (b x) := by
  obtain ⟨C, hC, hA⟩ := ha
  obtain ⟨D, hD, hB⟩ := hb
  subst X
  subst Y
  rw [show a (pullback F₂ k f x) = (W.D.suspensionIso C k).hom (pullback F₂ k f x)
    from hA _, show b x = (W.D.suspensionIso D k).hom x from hB x]
  exact congrArg (fun g => g x) (W.D.natural (X := C) (Y := D) f k)

private theorem cast_pullback {X Y : BasedSpace.{0}} (f : BasedMap X Y)
    {p q : ℤ} (h : p = q) (x : Reduced Y p) :
    cast (congrArg (fun k : ℤ => (Reduced X k : Type)) h) (pullback F₂ p f x) =
      pullback F₂ q f (degreeCast Y h x) := by
  cases h
  rfl

/-- Pull the normalized suspension diagram back along the finite Thom inclusions. -/
private theorem finiteRestrictions (W : StableModel) (hUniversal : UniversalSuspensionNatural W) :
    Nonempty (Restrictions W) := by
  refine ⟨{
    finite := finiteInclusion
    finite_eq := finiteInclusion_spec
    ambient := ambientInclusion
    ambient_eq := ambientInclusion_spec
    structureMap := finiteStructure
    structure_eq := finiteStructure_spec
    r := restrictLinear W
    evaluation := restrictLinear_apply W
    ambientNatural := restrictLinear_ambient W
    suspensionNatural := ?_ }⟩
  intro n N q
  let k := (n : ℤ) + q
  obtain ⟨C, hC, _⟩ := finiteBasedCW n N
  obtain ⟨a, ha⟩ := suspension_of_basedCW W C hC k
  obtain ⟨b, hb, hStep⟩ := hUniversal n q
  refine ⟨a, ha, ?_⟩
  intro x
  let u := W.b n q (evaluate W.E (EM.Specs.spectrum W.D) n q x)
  let v := W.b (n + 1) q (evaluate W.E (EM.Specs.spectrum W.D) (n + 1) q x)
  have hDegree : ((n + 1 : ℕ) : ℤ) + q = k + 1 := by dsimp [k]; omega
  change a (pullback F₂ k (finiteInclusion n N) u) =
    pullback F₂ (k + 1) (finiteStructure n N)
      (cast (congrArg (fun d : ℤ => (Reduced (T (n + 1) (1 + N)) d : Type)) hDegree)
        (pullback F₂ _ (finiteInclusion (n + 1) (1 + N)) v))
  rw [suspension_pullback W k (finiteInclusion n N) ha hb, hStep x, cast_pullback]
  have hComp := congrArg (fun f => pullback F₂ (k + 1) f) (finiteStructure_natural W n N)
  rw [pullback_comp, pullback_comp] at hComp
  exact (congrArg (fun f => f (degreeCast (thomStage (n + 1)) hDegree v)) hComp).symm

private theorem stableComparisons (hStage : Expected.stableStageModel) :
    ∃ (W : StableModel) (r : Restrictions W) (e : ExteriorProducts),
      InStableRange r e ∧ DetectsTensors r e ∧
      ∀ x : Grade W 0, ∃ t : F₂, x = t • W.u := by
  obtain ⟨W, hUniversal, hEvaluate, hSpan⟩ := hStage
  obtain ⟨r⟩ := finiteRestrictions W hUniversal
  obtain ⟨e, hExterior⟩ := exteriorProducts
  have hRange := stableRange_of_evaluations r e hExterior hEvaluate
  exact ⟨W, r, e, hRange, detectsTensors hRange, hSpan⟩

theorem stableSmashKunneth_conditional (hStage : Expected.stableStageModel) :
    Expected.stableSmashKunneth := by
  obtain ⟨W, r, e, hRange, hDetect, _⟩ := stableComparisons hStage
  exact ⟨W, r, e, hRange, hDetect⟩

theorem blockCoproduct_conditional (hStage : Expected.stableStageModel)
    (hDiagonal : Expected.normalizedBlockDiagonal)
    (hCoalgebra : Expected.blockCoalgebraLaws)
    (hAction : Expected.blockCompatibleAction) : Expected.blockCoproduct := by
  obtain ⟨W, r, e, hRange, hDetect, hSpan⟩ := stableComparisons hStage
  obtain ⟨β, Δ, hNormalization⟩ := hDiagonal W r e hRange
  obtain ⟨C, v, hv, hComul, hCounitZero, hCounitPos, hCounitU, hComulU⟩ :=
    hCoalgebra W r e β Δ hNormalization hRange hSpan
  refine ⟨W, r, e, β, Δ, C, v, hRange, hDetect, hv, hNormalization, ?_, hComul,
    hCounitZero, hCounitPos, hSpan, hCounitU, hComulU,
    hAction W r e β Δ C.comul hNormalization hRange hComul⟩
  intro q x
  refine ⟨Δ q x, hNormalization q x, ?_⟩
  intro y hy
  exact hDetect q y (Δ q x) fun n m N L =>
    (hy n m N L).trans (hNormalization q x n m N L).symm

end JointGeometry.MOCoalgebra

theorem _root_.«JointGeometry».«MOCoalgebra».«blockCoproduct» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«blockCoproduct» :=
  @_root_.«JointGeometry».«MOCoalgebra».«blockCoproduct_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«stableStageModel») (@_root_.«JointGeometry».«MOCoalgebra».«normalizedBlockDiagonal») (@_root_.«JointGeometry».«MOCoalgebra».«blockCoalgebraLaws») (@_root_.«JointGeometry».«MOCoalgebra».«blockCompatibleAction»)
theorem _root_.«JointGeometry».«MOCoalgebra».«stableSmashKunneth» : _root_.«JointGeometry».«MOCoalgebra».«Specs».«Expected».«stableSmashKunneth» :=
  @_root_.«JointGeometry».«MOCoalgebra».«stableSmashKunneth_conditional» (@_root_.«JointGeometry».«MOCoalgebra».«stableStageModel»)
