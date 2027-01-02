import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Covering
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HCellCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BHigherCover
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDeckAction
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations
import Mathlib.Analysis.Convex.Contractible

noncomputable section
namespace IndexGeometry.TOP08.Covering
open JointTopology JointTopology.Homotopy P202.Cellular P202Specs.Topology
open P202.Topology Set Topology CoveringSpec
open scoped unitInterval
universe u v w
set_option maxHeartbeats 800000

theorem universal : CoveringSpec.universal.{u,v} := HCover.universalCover
theorem deck : CoveringSpec.deck.{u} := Surgery.SDeckAction.universalDeck
theorem lift : CoveringSpec.lift.{u,v,w} := coveringLiftCriterion
theorem higher : CoveringSpec.higher.{u,v} := Bundles.BHigherCover.higher
theorem liftedCells : CoveringSpec.liftedCells.{u,v} := HCellCover.liftedStructure
theorem orbit : CoveringSpec.orbit.{u} := HCellCover.deckOrbit
theorem twoCell : CoveringSpec.twoCell.{u} := attachedTwoCell
theorem higherCell : CoveringSpec.higherCell.{u} := attachedHigherCell

private theorem canonical_of_local {X : Type u} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [PathConnectedSpace X]
    (hs : SemilocallySimplyConnected X) (b : X) : canonical b :=
  ⟨(universal.{u,u} X hs b).2.1, deck hs b⟩

theorem cw : CoveringSpec.cw.{u} := by
  intro X _ _ _
  obtain ⟨hl,hp,hs⟩ := HCellCover.localConditions X
  exact ⟨hl,hp,hs,canonical_of_local hs⟩

theorem manifold : CoveringSpec.manifold.{u,v,w} := by
  intro E _ _ H _ M X _ _ _
  have emb := M.isClosedEmbedding.isEmbedding
  have : LocallyPathConnectedSpace H := by
    apply LocallyPathConnectedSpace.of_bases
      (fun z => emb.isInducing.basis_nhds (Metric.nhds_basis_ball (x := M z)))
    intro z r hr
    rw [emb.isInducing.isPathConnected_iff]
    change IsPathConnected (M '' (M ⁻¹' Metric.ball (M z) r))
    rw [image_preimage_eq_inter_range]
    exact ((convex_ball _ _).inter M.convex_range).isPathConnected
      ⟨M z, Metric.mem_ball_self hr, mem_range_self z⟩
  have : LocallyPathConnectedSpace X := ChartedSpace.locallyPathConnectedSpace H X
  have : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  have hs : SemilocallySimplyConnected X := by
    intro x
    let e := chartAt H x
    have hx : x ∈ e.source := mem_chart_source H x
    obtain ⟨r,hr,hsub⟩ := (emb.isInducing.basis_nhds
      (Metric.nhds_basis_ball (x := M (e x)))).mem_iff.mp
        (e.open_target.mem_nhds (e.map_source hx))
    let V := M ⁻¹' Metric.ball (M (e x)) r
    have hv : V ⊆ e.symm.source := hsub
    have hsc : IsSimplyConnected V := by
      rw [← emb.isSimplyConnected_image, image_preimage_eq_inter_range]
      have := ((convex_ball (M (e x)) r).inter M.convex_range).contractibleSpace
        ⟨M (e x), Metric.mem_ball_self hr, mem_range_self _⟩
      exact inferInstanceAs (SimplyConnectedSpace _)
    have := hsc.simplyConnectedSpace
    have hU := e.symm.homeomorphOfImageSubsetSource hv (rfl : e.symm '' V = e.symm '' V)
    have hsU : IsSimplyConnected (e.symm '' V) := hU.symm.toHomotopyEquiv.simplyConnectedSpace
    refine ⟨_, e.symm.isOpen_image_of_subset_source (Metric.isOpen_ball.preimage M.continuous) hv,
      ⟨e x, Metric.mem_ball_self hr, e.left_inv hx⟩, ?_⟩
    intro a ha
    obtain ⟨F,_⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.mp hsU).2 x a ha
    exact congrArg ofClass (Path.Homotopic.Quotient.eq.mpr ⟨F⟩)
  exact ⟨inferInstance,inferInstance,hs,canonical_of_local hs⟩

theorem restriction : CoveringSpec.restriction.{u,v} := by
  intro X E _ _ _ p hp A _ a i hi
  let R := p ⁻¹' A
  let q := A.restrictPreimage p
  have hq := (covering_to_library hp).restrictPreimage A
  have sq : Function.Surjective q := by
    intro b
    obtain ⟨e,he⟩ := hp.1 b.val
    exact ⟨⟨e,show p e ∈ A from he.symm ▸ b.property⟩,Subtype.ext he⟩
  have cq := (coveringBridge _ _ q).mpr ⟨hq,sq⟩
  refine ⟨cq,?_⟩
  obtain ⟨e,he⟩ := sq a
  have pe : p e.val = a.val := congrArg Subtype.val he
  have conn : ∀ y : R, q y = a → Joined e y := by
    intro y hy
    have py : p y.val = a.val := congrArg Subtype.val hy
    have : PathConnectedSpace X := Function.Surjective.pathConnectedSpace hp.1
      (covering_to_library hp).continuous
    obtain ⟨g,hg⟩ := monodromyTransitive E X p hp a.val ⟨e.val,pe⟩ ⟨y.val,py⟩
    obtain ⟨b,rfl⟩ := hi.2 g
    obtain ⟨l,rfl⟩ := loopClass_surjective b
    rw [inducedFormula _ _ _ _ i l] at hg
    obtain ⟨L,⟨hL,h0⟩,_⟩ := pathLifting _ _ q cq l.toContinuousMap e
      (he.trans l.source.symm)
    have hend := monodromyEndpointFormula E X p hp a.val ⟨e.val,pe⟩
      ((l.map i.map.continuous).cast i.point.symm i.point.symm)
      ⟨fun t => (L t).val,continuous_subtype_val.comp L.continuous⟩
      (fun t => congrArg Subtype.val (hL t)) (congrArg Subtype.val h0)
    rw [hg] at hend
    exact ⟨⟨L,h0,Subtype.ext hend.symm⟩⟩
  have join : ∀ y : R, Joined e y := by
    intro y
    obtain ⟨z,hz⟩ := hq.comp_subtypeVal_pathComponent_surjective y a
    exact (conn z.val hz).trans (Joined.symm z.property)
  have pc : PathConnectedSpace R := ⟨⟨e⟩,fun x y => (join x).symm.trans (join y)⟩
  let Q : PointedMap R A e a := ⟨⟨q,hq.continuous⟩,he⟩
  let j : PointedMap R E e e.val := ⟨⟨Subtype.val,continuous_subtype_val⟩,rfl⟩
  let P : PointedMap E X e.val a.val := ⟨⟨p,(covering_to_library hp).continuous⟩,pe⟩
  have eq : i.comp Q = P.comp j := rfl
  have tr : ∀ g : Pi1 R e, g = 1 := by
    intro g
    apply coveringInducedInjective _ _ _ _ Q cq
    apply hi.1
    change (i.induced.comp Q.induced) g = (i.induced.comp Q.induced) 1
    rw [← induced_comp,eq,induced_comp,MonoidHom.comp_apply,MonoidHom.comp_apply]
    exact congrArg P.induced (Subsingleton.elim _ _)
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨pc,fun y l => ?_⟩
  have hl : loopClass l = 1 := by
    apply (changeBasepoint (PathConnectedSpace.somePath e y)).injective
    rw [map_one]
    exact tr _
  exact Path.Homotopic.Quotient.eq.mp (congrArg pathClass hl)

variable {X : Type u} {Y : Type v} {E : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace E]

theorem pullCovering (f : C(X,Y)) {p : E → Y} (hp : Covering p) :
    Covering (fun z : Pull f p => z.val.1) := by
  let q : Pull f p → X := fun z => z.val.1
  have hc : Continuous q := continuous_fst.comp continuous_subtype_val
  apply (coveringBridge _ _ q).mpr
  refine ⟨?_,fun x => ?_⟩
  · intro x
    let D := p ⁻¹' {f x}
    obtain ⟨hd,U,hx,hu,_,H,hH⟩ := (covering_to_library hp) (f x)
    let V := f ⁻¹' U
    have hv : IsOpen V := hu.preimage f.continuous
    apply IsEvenlyCovered.to_isEvenlyCovered_preimage («I» := ↥D)
    refine ⟨hd,V,hx,hv,hv.preimage hc,?_⟩
    let a : (q ⁻¹' V) → V := fun z => ⟨z.val.val.1,z.property⟩
    let b : (q ⁻¹' V) → (p ⁻¹' U) := fun z =>
      ⟨z.val.val.2,show p z.val.val.2 ∈ U from z.val.property ▸
        (show f z.val.val.1 ∈ U from z.property)⟩
    let c : V → U := fun x => ⟨f x.val,x.property⟩
    let d : V × D → (p ⁻¹' U) := fun z => H.symm (c z.1,z.2)
    have hd' (z : V × D) : H (d z) = (c z.1,z.2) := H.apply_symm_apply _
    have he (z : V × D) : f z.1.val = p (d z).val := by
      rw [← hH,hd']
    let k : V × D → (q ⁻¹' V) := fun z => ⟨⟨(z.1.val,(d z).val),he z⟩,z.1.property⟩
    have ha : Continuous a := by unfold a; fun_prop
    have hb : Continuous b := by unfold b; fun_prop
    have hcd : Continuous d := by unfold d c; fun_prop
    refine ⟨{ toFun := fun z => (a z,(H (b z)).2)
              invFun := k
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := by fun_prop
              continuous_invFun := by unfold k; fun_prop },fun _ => rfl⟩
    · intro z
      have hh : (c (a z),(H (b z)).2) = H (b z) := by
        refine Prod.ext (Subtype.ext ?_) rfl
        exact z.val.property.trans (hH (b z)).symm
      apply Subtype.ext
      apply Subtype.ext
      refine Prod.ext rfl ?_
      change (H.symm (c (a z),(H (b z)).2)).val = (b z).val
      rw [hh,H.symm_apply_apply]
    · intro z
      refine Prod.ext rfl ?_
      change (H (d z)).2 = z.2
      exact congrArg Prod.snd (hd' z)
  · obtain ⟨e,he⟩ := hp.1 (f x)
    exact ⟨⟨(x,e),he.symm⟩,rfl⟩

/-- Lift both inverse homotopies independently. Reversing one lift
corrects the discrepancy between the two tracks over the base. -/
theorem pullEquivalence (f : ContinuousMap.HomotopyEquiv X Y)
    {p : E → Y} (hp : Covering p) :
    ∃ F : ContinuousMap.HomotopyEquiv (Pull f.toFun p) E, ∀ z, F z = z.val.2 := by
  let P := Pull f.toFun p
  let q : C(P,X) := ⟨fun z => z.val.1,continuous_fst.comp continuous_subtype_val⟩
  let k : C(P,E) := ⟨fun z => z.val.2,continuous_snd.comp continuous_subtype_val⟩
  have h := covering_to_library hp
  have hq := covering_to_library (pullCovering f.toFun hp)
  obtain ⟨A⟩ := f.left_inv.symm
  obtain ⟨B⟩ := f.right_inv.symm
  let U : C(I × P,X) := ⟨fun z => A (z.1,q z.2),by fun_prop⟩
  have u0 (z : P) : U (0,z) = q z := A.apply_zero _
  let R := hq.liftHomotopy U (.id P) u0
  have r0 (z : P) : R (0,z) = z := hq.liftHomotopy_zero U (.id P) u0 z
  let r : C(P,P) := ⟨fun z => R (1,z),by fun_prop⟩
  have hr : (ContinuousMap.id P).Homotopic r := ⟨⟨R,r0,fun _ => rfl⟩⟩
  have rq (z : P) : q (r z) = f.invFun (p (k z)) := by
    have hz : f (q z) = p (k z) := z.property
    rw [← hz]
    exact (congrFun (hq.liftHomotopy_lifts U (.id P) u0) (1,z)).trans (A.apply_one _)
  let V : C(I × E,Y) := ⟨fun z => B (z.1,p z.2),
    B.continuous.comp (continuous_fst.prodMk (h.continuous.comp continuous_snd))⟩
  have v0 (e : E) : V (0,e) = p e := B.apply_zero _
  let S := h.liftHomotopy V (.id E) v0
  have s0 (e : E) : S (0,e) = e := h.liftHomotopy_zero V (.id E) v0 e
  have hs (t : I) (e : E) : p (S (t,e)) = B (t,p e) :=
    congrFun (h.liftHomotopy_lifts V (.id E) v0) (t,e)
  let G : C(E,P) := ⟨fun e => ⟨(f.invFun (p e),S (1,e)),
    ((hs 1 e).trans (B.apply_one _)).symm⟩,
    ((f.invFun.continuous.comp h.continuous).prodMk
      (S.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  have hkG : (ContinuousMap.id E).Homotopic (k.comp G) := ⟨⟨S,s0,fun _ => rfl⟩⟩
  let W : C(I × P,Y) := ⟨fun z => B.symm (z.1,p (k z.2)),
    B.symm.continuous.comp (continuous_fst.prodMk
      (h.continuous.comp (k.continuous.comp continuous_snd)))⟩
  have w0 (z : P) : W (0,z) = p (k (r z)) := by
    refine (B.symm.apply_zero _).trans ?_
    exact (congrArg f.toFun (rq z).symm).trans (r z).property
  let T := h.liftHomotopy W (k.comp r) w0
  have t0 (z : P) : T (0,z) = k (r z) := h.liftHomotopy_zero W (k.comp r) w0 z
  have ht (t : I) (z : P) : p (T (t,z)) = B.symm (t,p (k z)) :=
    congrFun (h.liftHomotopy_lifts W (k.comp r) w0) (t,z)
  let L : C(P,E) := ⟨fun z => T (1,z),by fun_prop⟩
  have hL : (k.comp r).Homotopic L := ⟨⟨T,t0,fun _ => rfl⟩⟩
  have eq : G.comp L = r := by
    apply ContinuousMap.ext
    intro z
    have pl : p (L z) = p (k z) := (ht 1 z).trans (B.symm.apply_one _)
    have uniq : (fun t : I => S (t,L z)) = fun t : I => T (σ t,z) := by
      apply h.eq_of_comp_eq (by fun_prop) (by fun_prop) _ 0
      · simp only [unitInterval.symm_zero,s0]; rfl
      · funext t
        simp only [Function.comp_apply,hs,ht,ContinuousMap.Homotopy.symm_apply,
          unitInterval.symm_symm,pl]
    apply Subtype.ext
    refine Prod.ext ((congrArg f.invFun pl).trans (rq z).symm) ?_
    change S (1,L z) = k (r z)
    rw [congrFun uniq 1,unitInterval.symm_one,t0]
  have hkl : k.Homotopic L := ((ContinuousMap.Homotopic.refl k).comp hr).trans hL
  have hGk := (ContinuousMap.Homotopic.refl G).comp hkl
  rw [eq] at hGk
  exact ⟨⟨k,G,hGk.trans hr.symm,hkG.symm⟩,fun _ => rfl⟩

theorem transport : CoveringSpec.transport.{u,v,w} := by
  intro X Y E _ _ _ f p hp
  exact ⟨pullCovering f.toFun hp,pullEquivalence f hp⟩

/-- For a pair comparison, the same projection on total spaces induces
the comparison equivalence on the full lifted subspaces. -/
theorem pullPair (f : ContinuousMap.HomotopyEquiv X Y)
    {p : E → Y} (hp : Covering p) (A : Set X) (B : Set Y)
    (g : ContinuousMap.HomotopyEquiv A B) (hg : ∀ x : A, (g x).val = f x.val) :
    let q : Pull f.toFun p → X := fun z => z.val.1
    ∃ (F : ContinuousMap.HomotopyEquiv (Pull f.toFun p) E)
      (G : ContinuousMap.HomotopyEquiv (q ⁻¹' A : Set _) (p ⁻¹' B : Set _)),
      (∀ z, F z = z.val.2) ∧ ∀ z, (G z).val = F z.val := by
  intro q
  let r := B.restrictPreimage p
  have hr : Covering r := by
    refine (coveringBridge _ _ r).mpr ⟨(covering_to_library hp).restrictPreimage B,?_⟩
    intro y
    obtain ⟨e,he⟩ := hp.1 y.val
    exact ⟨⟨e,show p e ∈ B from he.symm ▸ y.property⟩,Subtype.ext he⟩
  have comm (z : q ⁻¹' A) : (g ⟨q z.val,z.property⟩).val = p z.val.val.2 :=
    (hg _).trans z.val.property
  let e : (q ⁻¹' A) ≃ₜ Pull g.toFun r :=
    { toFun := fun z => ⟨(⟨q z.val,z.property⟩,
        ⟨z.val.val.2,show p z.val.val.2 ∈ B from
          (comm z) ▸ (g ⟨q z.val,z.property⟩).property⟩),Subtype.ext (comm z)⟩
      invFun := fun z => ⟨⟨(z.val.1.val,z.val.2.val),
        (hg z.val.1).symm.trans (congrArg Subtype.val z.property)⟩,z.val.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by unfold q; fun_prop
      continuous_invFun := by fun_prop }
  obtain ⟨F,hF⟩ := pullEquivalence f hp
  obtain ⟨G,hG⟩ := pullEquivalence g hr
  exact ⟨F,e.toHomotopyEquiv.trans G,hF,fun z =>
    (congrArg Subtype.val (hG (e z))).trans (hF z.val).symm⟩

end IndexGeometry.TOP08.Covering
