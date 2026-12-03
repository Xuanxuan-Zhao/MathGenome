import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.ProjectiveThreeModels
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ModuleSize
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.QuillenWaldhausenComparison
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead

import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Plus.RingQuillenComparison
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Topology

universe u

namespace KTheoryFoundations.ProjectiveThreeModels

open Specs.ProjectiveThreeModels
open Specs.RingQuillenComparison (ProjectiveModel ProductComparison discreteKZero)
open FreeStabilizationSpec (Projectives zeroPoint)
open PlusExtensionSpec (PlusPair)
open TopologyModelSpec P202Specs.Topology
open P202.Topology (componentMap_comp componentMap_id higherComponents
  higherInduced_comp higherPointedEquivalence homotopyInverse_comp)
open private loopEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.ModuleSize

private theorem realizesFiniteProjectives {R : Type u} [Ring R]
    [HasFiniteBiproducts (Projectives R)] (A : ProjectiveModel R) :
    RealizesFiniteProjectives A := by
  obtain ⟨e, _, k, A', B, hA', hB, hF, hG, _⟩ :=
    (ModuleSize.projectiveModels.{u,0,u,u}).2 R
  let := e
  let := k
  have same (S : ShortComplex (Projectives R)) :
      A.exact.IsConflation S ↔ A'.IsConflation S :=
    (A.ambient S).trans (hA' S).2.symm
  obtain ⟨addF, exactF⟩ := hF
  obtain ⟨addG, exactG⟩ := hG
  refine ⟨e, k, B, hB, ⟨addF, ?_⟩, ⟨addG, ?_⟩, ?_⟩
  · exact fun {S} h => exactF ((same S).mp h)
  · exact fun {_} h => (same _).mpr (exactG h)
  · exact ⟨ModuleSize.exactEquivalenceComparison _ _ _⟩

private theorem forwardInverse {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) : HasHomotopyInverse e.forward.map :=
  ⟨e.backward.map, ⟨e.left.toHomotopy⟩, ⟨e.right.toHomotopy⟩⟩

/-- A homotopy equivalence induces an equivalence of path components. -/
private def componentEquiv {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (hf : HasHomotopyInverse f) : PiZero X ≃ PiZero Y := by
  let g := hf.choose
  obtain ⟨hl, hr⟩ := hf.choose_spec
  exact
    { toFun := componentMap f
      invFun := componentMap g
      left_inv := fun a => by
        change (componentMap g ∘ componentMap f) a = a
        rw [← componentMap_comp, higherComponents.2 X X _ _ hl, componentMap_id]
        rfl
      right_inv := fun a => by
        change (componentMap f ∘ componentMap g) a = a
        rw [← componentMap_comp, higherComponents.2 Y Y _ _ hr, componentMap_id]
        rfl }

private def productComponents {D X : Type u} [TopologicalSpace D] [DiscreteTopology D]
    [TopologicalSpace X] [PathConnectedSpace X] (x : X) : D ≃ PiZero (D × X) where
  toFun k := ZerothHomotopy.mk (k, x)
  invFun := ZerothHomotopy.lift Prod.fst fun _ _ p => by
    have h := (inferInstance : PreconnectedSpace unitInterval).constant
      (continuous_fst.comp p.continuous) (x := 0) (y := 1)
    simpa only [Function.comp_apply, p.source, p.target] using h
  left_inv _ := rfl
  right_inv a := by
    obtain ⟨⟨k, z⟩, rfl⟩ := ZerothHomotopy.mk_surjective a
    exact ZerothHomotopy.sound ((Path.refl k).prod (PathConnectedSpace.somePath x z))

private def loopGroups {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) (n : ℕ) :
    HigherPi (n + 1) X x ≃* HigherPi (n + 1) Y y :=
  (higherPointedEquivalence n X Y x y e).choose

private theorem loopGroups_forward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) (n : ℕ) :
    (loopGroups e n).toMonoidHom = higherInduced n e.forward :=
  MonoidHom.ext (higherPointedEquivalence n X Y x y e).choose_spec.1

private theorem loopGroups_backward {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (e : BasedHomotopyEquiv x y) (n : ℕ) :
    (loopGroups e n).symm.toMonoidHom = higherInduced n e.backward :=
  MonoidHom.ext (higherPointedEquivalence n X Y x y e).choose_spec.2

private def compare {R : Type u} [Ring R] [HasFiniteBiproducts (Projectives R)]
    {A : ProjectiveModel R} {P : PlusPair R} {f : BasedMap P.point (zeroPoint R)}
    {W : Waldhausen.WaldhausenStructure (Projectives R)}
    (p : ProductComparison A P f)
    (bq : BasedHomotopyEquiv (Waldhausen.SConstructionSpec.realizedBasepoint W)
      (Specs.C04.zeroVertex A.exact)) : Comparison A P f W := by
  let e : BasedHomotopyEquiv (Waldhausen.SConstructionSpec.KBasepoint W)
      (Specs.C04.KBasepoint A.exact) := loopEquivalence bq
  let eInv : BasedHomotopyEquiv (Specs.C04.KBasepoint A.exact)
      (Waldhausen.SConstructionSpec.KBasepoint W) :=
    ⟨e.backward, e.forward, e.right, e.left⟩
  letI : DiscreteTopology (discreteKZero R) := discreteTopology_bot _
  letI : PathConnectedSpace P.space := P.connected
  let q := (productComponents (D := discreteKZero R) P.point).trans
    (componentEquiv p.product p.product_inverse)
  refine
    { realization := realizesFiniteProjectives A
      delooped := bq
      looped := e
      looped_forward := rfl
      looped_backward := rfl
      quillenPlus := p
      waldhausenProduct_inverse := homotopyInverse_comp _ _ p.product_inverse (forwardInverse eInv)
      waldhausenZero_slice := (ContinuousMap.Homotopic.refl e.backward.map).comp p.zero_slice
      quillenComponents := q
      quillenComponents_formula := ?_
      waldhausenComponents := q.trans (componentEquiv e.backward.map (forwardInverse eInv))
      waldhausenComponents_formula := fun _ => rfl
      sToQ := loopGroups e
      sToQ_formula := loopGroups_forward e
      plusToS := fun n => (p.group n).trans (loopGroups e n).symm
      plusToS_formula := ?_
      groups_agree := ?_ }
  · intro k z
    change ZerothHomotopy.mk (p.product (k, P.point)) = ZerothHomotopy.mk (p.product (k, z))
    let path : Path (X := discreteKZero R × P.space) (k, P.point) (k, z) :=
      (Path.refl (X := discreteKZero R) k).prod (PathConnectedSpace.somePath P.point z)
    exact ZerothHomotopy.sound (path.map p.product.continuous)
  · intro n
    change (loopGroups e n).symm.toMonoidHom.comp (p.group n).toMonoidHom = _
    rw [loopGroups_backward, p.group_formula, higherInduced_comp]
  · intro n
    ext a
    exact (loopGroups e n).apply_symm_apply _

/-- C09 for projective right modules, conditional on the full ring plus comparison. -/
theorem projectiveThreeModels_conditional
    (ringComparison : Specs.RingQuillenComparison.ringQuillenComparison.{u}) :
    projectiveThreeModels.{u} := by
  obtain ⟨A, P, _, f, p, _, _⟩ := ringComparison
  obtain ⟨M, hSpectrum, _, _, _, H, _, _, _⟩ := QuillenWaldhausen.comparisonWithQ.{u}
  refine ⟨M, hSpectrum, ?_⟩
  intro R _
  let h : HasFiniteBiproducts (Projectives R) := inferInstance
  let W := QuillenWaldhausen.exactWaldhausen (A R).exact
  have hW := QuillenWaldhausen.exactWaldhausen_models (A R).exact
  exact ⟨h, A R, P R, f R, W, hW, ⟨compare (p R) (H _ W hW).equivalence⟩⟩

end KTheoryFoundations.ProjectiveThreeModels

universe v8_closure_2ce14e79e89c7f05_u0
theorem _root_.«KTheoryFoundations».«ProjectiveThreeModels».«projectiveThreeModels» : _root_.«KTheoryFoundations».«Specs».«ProjectiveThreeModels».«projectiveThreeModels».{v8_closure_2ce14e79e89c7f05_u0} :=
  @_root_.«KTheoryFoundations».«ProjectiveThreeModels».«projectiveThreeModels_conditional».{v8_closure_2ce14e79e89c7f05_u0} (@_root_.«KTheoryFoundations».«RingQuillenComparison».«ringQuillenComparison».{v8_closure_2ce14e79e89c7f05_u0})
