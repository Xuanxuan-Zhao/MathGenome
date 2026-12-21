import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.UniversalCover
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverLoops

open scoped ContDiff Manifold unitInterval
open Function

namespace GeoEleven.D02

section Endpoints

variable {C G : Type*} [Group C] [Group G]
  [TopologicalSpace C] [TopologicalSpace G]
  {f : C →* G} (hf : IsCoveringMap f)

private def identityFiber (f : C →* G) : f ⁻¹' ({1} : Set G) :=
  ⟨1, f.map_one⟩

private noncomputable def loopEndpoint (a : Path.Homotopic.Quotient (1 : G) 1) :
    f.ker :=
  ⟨hf.monodromy a (identityFiber f), (hf.monodromy a (identityFiber f)).property⟩

set_option backward.isDefEq.respectTransparency false in
private theorem loopEndpoint_bijective [SimplyConnectedSpace C] :
    Bijective (loopEndpoint hf) := by
  constructor
  · intro a b hab
    let e := identityFiber f
    have h : hf.monodromy a e = hf.monodromy b e :=
      Subtype.ext (congrArg Subtype.val hab)
    -- Equal endpoints let us compare both lifts in the same path quotient.
    let A := hf.liftPathQuotient a e
    let B := (hf.liftPathQuotient b e).cast rfl (congrArg Subtype.val h)
    have hmA := hf.map_liftPathQuotient a e
    have hmB := hf.map_liftPathQuotient b e
    have hm : A.map ⟨f, hf.continuous⟩ = B.map ⟨f, hf.continuous⟩ :=
      congrArg (fun q => q.map ⟨f, hf.continuous⟩) (Subsingleton.elim A B)
    dsimp only [A, B] at hm
    rw [Path.Homotopic.Quotient.map_cast, hmA, hmB] at hm
    simpa only [Path.Homotopic.Quotient.cast_cast, Path.Homotopic.Quotient.cast_rfl_rfl] using
      congrArg (fun q => q.cast e.property.symm (hf.monodromy a e).property.symm) hm
  · intro k
    let A : Path (1 : C) k := PathConnectedSpace.somePath (1 : C) (k : C)
    let a : Path (1 : G) 1 := (A.map hf.continuous).cast f.map_one.symm k.property.symm
    refine ⟨.mk a, Subtype.ext ?_⟩
    exact (hf.monodromy_eq_apply_one (γ := a) (e := identityFiber f)
      (Γ := A.toContinuousMap) rfl A.source).trans A.target

/-- Left translation by a kernel point changes the starting point of a lift. -/
private theorem monodromy_left_translate [IsTopologicalGroup C]
    (a : Path.Homotopic.Quotient (1 : G) 1) (k : f ⁻¹' ({1} : Set G)) :
    (hf.monodromy a k : C) = (k : C) * loopEndpoint hf a := by
  obtain ⟨a⟩ := a
  let L := hf.liftPath a 1 (a.source.trans f.map_one.symm)
  let T : C(unitInterval, C) := ⟨fun t => (k : C) * L t, continuous_const.mul L.continuous⟩
  have hproj : f ∘ T = a := by
    funext t
    change f ((k : C) * L t) = a t
    rw [map_mul, show f (k : C) = 1 from k.property, one_mul]
    exact congrFun (hf.liftPath_lifts a 1 (a.source.trans f.map_one.symm)) t
  have hstart : T 0 = k := by
    change (k : C) * L 0 = (k : C)
    rw [show L 0 = 1 from hf.liftPath_zero .., mul_one]
  exact hf.monodromy_eq_apply_one hproj hstart

/-- Lifting loops induces a group isomorphism in either multiplication convention. -/
theorem loopEndpointEquivalences : GeoElevenSpecs.D02.Expected.loopEndpointEquivalences := by
  intro C G _ _ _ _ _ _ f hf hc
  let classes : Pi1 G (1 : G) ≃ Path.Homotopic.Quotient (1 : G) 1 :=
    { toFun := P202Specs.Topology.pathClass
      invFun := P202Specs.Topology.ofClass
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let endpoint : Pi1 G (1 : G) ≃* f.ker :=
    { classes.trans (Equiv.ofBijective (loopEndpoint hf) (loopEndpoint_bijective hf)) with
      map_mul' := fun a b => by
        apply Subtype.ext
        change (hf.monodromy
          ((P202Specs.Topology.pathClass a).trans (P202Specs.Topology.pathClass b))
          (identityFiber f) : C) = _
        rw [hf.monodromy_trans_apply, monodromy_left_translate]
        rfl }
  let endpointMathlib : FundamentalGroup G (1 : G) ≃* f.ker :=
    { MulOpposite.opEquiv.trans endpoint.toEquiv with
      map_mul' := fun a b => by
        change endpoint (MulOpposite.op (a * b)) =
          endpoint (MulOpposite.op a) * endpoint (MulOpposite.op b)
        rw [MulOpposite.op_mul, map_mul]
        apply Subtype.ext
        exact (Subgroup.mem_center_iff.mp (hc (endpoint (MulOpposite.op a)).property)) _ }
  refine ⟨endpoint, endpointMathlib, fun _ => rfl, ?_⟩
  intro a
  exact hf.coe_monodromy_mk a (identityFiber f)

end Endpoints

/-- The lifted Lie group law is unique and its covering kernel is identified by loop lifting. -/
theorem universalCoverLieGroupWithLoops :
    GeoElevenSpecs.D02.Expected.universalCoverLieGroupWithLoops := by
  intro E G C _ _ _ _ _ _ _ _ _ _ _ _ p e h
  obtain ⟨hT, hCount, law, charts, hlaw, hm, hLie, f, hf, hlocal, hd, hc, -⟩ :=
    exists_universalCoverLieGroup (E := E) p e h
  let := law
  let := charts
  let : IsTopologicalGroup C := hlaw.1
  let : SimplyConnectedSpace C := h.2
  have hcover : IsCoveringMap f := hf ▸ h.1.1
  refine ⟨hT, hCount, law, charts, hlaw, ⟨hm, hLie, f, hcover, hf, hlocal, hd, hc, ?_⟩, ?_⟩
  · exact loopEndpointEquivalences f hcover hc
  · intro law' charts' hlaw' hlocal'
    exact unique_universalCoverLieGroup p e h law law' charts charts' hlaw hlaw'
      hlocal hlocal'

end GeoEleven.D02
