import MathGenome.Internal.RiemannianGeometry01.Geo0701.FreeLoops
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LoopClassTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.FundamentalGroupoid
import Mathlib.Topology.Algebra.Module.LocallyConvex

namespace Geo0701.LoopClassTransport

open FreeLoops P202Specs.Topology
open scoped unitInterval

universe u

variable {M : Type u} [TopologicalSpace M]

private abbrev ClosedPathHomotopy (α β : Loop M) :=
  ContinuousMap.HomotopyWith α.2.toContinuousMap β.2.toContinuousMap
    (fun f => f 0 = f 1)

private theorem freelyHomotopic_iff (α β : Loop M) :
    freelyHomotopic α β ↔ Nonempty (ClosedPathHomotopy α β) := by
  constructor
  · rintro ⟨H, h0, h1, hclosed⟩
    exact ⟨{ toHomotopy := ⟨H, h0, h1⟩, prop' := hclosed }⟩
  · rintro ⟨H⟩
    exact ⟨H.toHomotopy.toContinuousMap, H.toHomotopy.apply_zero,
      H.toHomotopy.apply_one, H.prop⟩

theorem freelyHomotopicEquivalence : Specs.freelyHomotopicEquivalenceType.{u} := by
  intro M _
  constructor
  · intro α
    exact (freelyHomotopic_iff α α).2
      ⟨ContinuousMap.HomotopyWith.refl _ (α.2.source.trans α.2.target.symm)⟩
  · intro α β h
    obtain ⟨H⟩ := (freelyHomotopic_iff α β).1 h
    exact (freelyHomotopic_iff β α).2 ⟨H.symm⟩
  · intro α β γ h k
    obtain ⟨H⟩ := (freelyHomotopic_iff α β).1 h
    obtain ⟨K⟩ := (freelyHomotopic_iff β γ).1 k
    exact (freelyHomotopic_iff α γ).2 ⟨H.trans K⟩

theorem nontrivial_iff_of_freelyHomotopic : Specs.nontrivial_iff_of_freelyHomotopicType.{u} := by
  intro M _ α β h
  have equiv := freelyHomotopicEquivalence (M := M)
  constructor
  · rintro hα ⟨x, hx⟩
    exact hα ⟨x, equiv.trans h hx⟩
  · rintro hβ ⟨x, hx⟩
    exact hβ ⟨x, equiv.trans (equiv.symm h) hx⟩

theorem loopClass_eq_changeBasepoint : Specs.loopClass_eq_changeBasepointType.{u} := by
  intro M _ α β H h0 h1 hclosed d hd
  let F : α.2.toContinuousMap.Homotopy β.2.toContinuousMap := ⟨H, h0, h1⟩
  -- Both vertical sides of the square are the same trace, with endpoints
  -- expressed here using the based paths' source and target equalities.
  have hleft :
      (F.evalAt 0).cast α.2.source.symm β.2.source.symm = d := by
    ext t
    exact (hd t).symm
  have hright :
      (F.evalAt 1).cast α.2.target.symm β.2.target.symm = d := by
    ext t
    exact (hclosed t).symm.trans (hd t).symm
  have hboundary : (α.2.trans d).Homotopic (d.trans β.2) := by
    obtain ⟨K⟩ := Path.Homotopic.map_trans_evalAt F Path.id
    refine ⟨(K.pathCast α.2.source.symm β.2.target.symm).cast ?_ ?_⟩
    · rw [Path.cast_trans _ _ _ α.2.target.symm _, hright]
      ext t
      simp only [Path.trans_apply, Path.cast_coe]
      rfl
    · rw [Path.cast_trans _ _ _ β.2.source.symm _, hleft]
      ext t
      simp only [Path.trans_apply, Path.cast_coe]
      rfl
  apply P202.Topology.pathClass_injective
  rw [P202.Topology.changeBasepoint_pathClass, P202.Topology.pathClass_loopClass,
    P202.Topology.pathClass_loopClass]
  let a := Path.Homotopic.Quotient.mk α.2
  let b := Path.Homotopic.Quotient.mk β.2
  let c := Path.Homotopic.Quotient.mk d
  change a = (c.trans b).trans c.symm
  have h : a.trans c = c.trans b := by
    simpa only [a, b, c, ← Path.Homotopic.Quotient.mk_trans] using
      (P202.Topology.classEquality M _ _ _ _).2 hboundary
  calc
    a = (a.trans c).trans c.symm := by simp [Path.Homotopic.Quotient.trans_assoc]
    _ = (c.trans b).trans c.symm := by rw [h]

theorem freelyHomotopic_constant_iff : Specs.freelyHomotopic_constant_iffType.{u} := by
  intro M _ α
  constructor
  · rintro ⟨x, H, h0, h1, hclosed⟩
    let d : Path α.1 x :=
      { toFun := fun s => H (s, 0)
        continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
        source' := (h0 0).trans α.2.source
        target' := h1 0 }
    calc
      loopClass α.2 = changeBasepoint d (loopClass (Path.refl x)) :=
        loopClass_eq_changeBasepoint (α := α) (β := constant x) H h0 h1 hclosed d (fun _ => rfl)
      _ = 1 := (changeBasepoint d).map_one
  · intro h
    have hclass := congrArg (pathClass (x := α.1)) h
    obtain ⟨K⟩ := (P202.Topology.classEquality M α.1 α.1 α.2 (Path.refl α.1)).1 hclass
    refine ⟨α.1, K.toHomotopy.toContinuousMap, K.apply_zero, K.apply_one, fun s => ?_⟩
    change K (s, 0) = K (s, 1)
    simp

theorem exists_nontrivial_of_not_simplyConnected :
    Specs.exists_nontrivial_of_not_simplyConnectedType.{u} := by
  classical
  intro n M _ _ S h
  let A := S.topologicalManifold
  let : ChartedSpace (SmoothManifolds.ModelData.ModelSpace n .euclidean) M :=
    { atlas := A.atlas
      chartAt := fun x => (A.covers x).choose
      mem_chart_source := fun x => (A.covers x).choose_spec.2
      chart_mem_atlas := fun x => (A.covers x).choose_spec.1 }
  let : LocallyPathConnectedSpace (SmoothManifolds.ModelData.ModelSpace n .euclidean) :=
    IsOpen.locallyPathConnectedSpace isOpen_univ
  let : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace
    (SmoothManifolds.ModelData.ModelSpace n .euclidean) M
  by_contra hn
  apply h
  refine simply_connected_iff_loops_nullhomotopic.mpr
    ⟨PathConnectedSpace.of_locallyPathConnectedSpace, fun x p => ?_⟩
  let α : Loop M := ⟨x, p⟩
  have hfree : ∃ y : M, freelyHomotopic α (constant y) := by
    by_contra hα
    exact hn ⟨α, hα⟩
  have hp := (freelyHomotopic_constant_iff α).1 hfree
  exact (P202.Topology.classEquality M x x p (Path.refl x)).1
    (congrArg (pathClass (x := x)) hp)

end Geo0701.LoopClassTransport
