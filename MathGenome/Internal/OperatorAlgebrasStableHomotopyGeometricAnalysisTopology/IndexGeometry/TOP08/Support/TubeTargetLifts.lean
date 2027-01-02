import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.TubeTargetLifts
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DeckChains

noncomputable section
namespace IndexGeometry.TOP08.TubeTarget.Lifts
open JointTopology.Homotopy HCover.Spec P202.Cellular P202Specs.Topology
open DeckSpec P202.Topology
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private lemma related {f : C(Y,X)} {b : X} {y z : Space f b}
    (h : y.val.1 = z.val.1) : ∃ g, move g y = z := by
  obtain ⟨g,hg,_⟩ := HCover.simplyTransitive y.val.2 z.val.2
    (y.property.symm.trans ((congrArg f h).trans z.property))
  exact ⟨g,Subtype.ext (Prod.ext h hg)⟩

private lemma free {f : C(Y,X)} {b : X} {y : Space f b} {g : Pi1 X b}
    (h : move g y = y) : g = 1 :=
  (HCover.simplyTransitive y.val.2 y.val.2 rfl).unique
    (congrArg (fun z : Space f b => z.val.2) h) (HCover.prepend_one _)

variable [CWStructure X] [CWStructure Y] [ConnectedSpace X] [ConnectedSpace Y]

private theorem pullIso (r : C(Y,X)) (c : Y) (hr : Function.Bijective (inducedAt r c)) :
    ∃ e : IdSpace c ≃ₜ Space r (r c), (∀ z, (e z).val.1 = z.val.1) ∧
      ∀ g z, e (move g z) = move (inducedAt r c g) (e z) := by
  obtain ⟨F,hF,hm,_⟩ := DeckChains.pathLift r c
  have p := Covering.pullCovering (ContinuousMap.id Y) (((Covering.cw Y).2.2.2 c).2.1.1)
  have q := Covering.pullCovering r (((Covering.cw X).2.2.2 (r c)).2.1.1)
  have hl : IsLocalHomeomorph (projection r (r c) ∘ F) := by
    rw [show projection r (r c) ∘ F = projection (.id Y) c from funext hF]
    exact (covering_to_library p).isLocalHomeomorph
  have hf := hl.of_comp (covering_to_library q).isLocalHomeomorph F.continuous
  refine ⟨hf.toHomeomorphOfBijective ?_, hF, hm⟩
  constructor
  · intro y z h
    obtain ⟨g,rfl⟩ := related (y := y) (z := z) ((hF y).symm.trans
      ((congrArg (projection r (r c)) h).trans (hF z)))
    rw [hm] at h
    have hg := hr.1 ((free h.symm).trans (map_one (inducedAt r c)).symm)
    rw [hg, DeckChains.move_one]
  · intro z
    obtain ⟨y,hy⟩ := p.1 z.val.1
    obtain ⟨g,hg⟩ := related (y := F y) (z := z) ((hF y).trans hy)
    obtain ⟨a,rfl⟩ := hr.2 g
    exact ⟨move a y, (hm a y).trans hg⟩

private theorem liftSection (i : C(X,Y)) (r : C(Y,X)) (c : Y)
    (hi : ∀ x, r (i x) = x) (hr : Function.Bijective (inducedAt r c)) :
    Nonempty (Data i r c) := by
  obtain ⟨e,he,hm⟩ := pullIso r c hr
  let d := MulEquiv.ofBijective (inducedAt r c) hr
  let u : C(IdSpace (r c), Space r (r c)) :=
    ⟨fun z => ⟨(i z.val.1,z.val.2),(hi _).trans z.property⟩,
      ((i.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  let v : C(Space r (r c), IdSpace (r c)) :=
    ⟨fun z => ⟨(r z.val.1,z.val.2),z.property⟩,
      ((r.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  refine ⟨⟨d.symm,rfl,⟨e.symm ∘ u,e.symm.continuous.comp u.continuous⟩,
    ⟨v ∘ e,v.continuous.comp e.continuous⟩,
    ?_,?_,?_,?_,?_,?_⟩⟩
  · intro z
    change (e.symm (u z)).val.1 = (u z).val.1
    rw [← he (e.symm (u z)), e.apply_symm_apply]
  · intro z
    exact congrArg r (he z)
  · intro g z
    apply e.injective
    change e (e.symm (u (move g z))) = e (move (d.symm g) (e.symm (u z)))
    rw [hm,e.apply_symm_apply,e.apply_symm_apply]
    change u (move g z) = move (d (d.symm g)) (u z)
    rw [d.apply_symm_apply]
    rfl
  · intro g z
    change v (e (move g z)) = move (d g) (v (e z))
    rw [hm]
    rfl
  · intro z
    change v (e (e.symm (u z))) = z
    rw [e.apply_symm_apply]
    exact Subtype.ext (Prod.ext (hi _) rfl)
  · rintro y ⟨x,hx⟩
    apply e.injective
    change e (e.symm (u (v (e y)))) = e y
    rw [e.apply_symm_apply]
    refine Subtype.ext (Prod.ext ?_ rfl)
    change i (r (e y).val.1) = (e y).val.1
    change i x = y.val.1 at hx
    rw [he,← hx,hi]

open P202.Topology.MappingCylinder in
theorem exists_data : statement := by
  intro X _ _ _ _ m _ x f _ _ _ hf _
  letI := MappingCylinder.Cells.cwStructure f hf
  have : ConnectedSpace (MappingCylinder.Space f) := by
    refine connectedSpace_iff_connectedComponent.mpr ⟨top f x,Set.eq_univ_of_forall fun z => ?_⟩
    have ht : top f (retract f z) ∈ connectedComponent (top f x) :=
      (top f).continuous.mapsTo_connectedComponent x (by simp)
    rw [connectedComponent_eq ht]
    let p : C(unitInterval,MappingCylinder.Space f) := ⟨fun t => slide f (t,z),by fun_prop⟩
    have h := p.continuous.mapsTo_connectedComponent 1
      (show (0 : unitInterval) ∈ connectedComponent (1 : unitInterval) by simp)
    rw [show p 1 = top f (retract f z) from (slide f).apply_one z,
        show p 0 = z from (slide f).apply_zero z] at h
    exact h
  intro c
  apply liftSection _ _ _ (retract_top f)
  have h : ⇑(homotopyEquivPi1 (retractEquivalence f) c) = ⇑(inducedAt (retract f) c) :=
    funext (homotopyEquivPi1_apply (retractEquivalence f) c)
  rw [← h]
  exact (homotopyEquivPi1 (retractEquivalence f) c).bijective

end IndexGeometry.TOP08.TubeTarget.Lifts
