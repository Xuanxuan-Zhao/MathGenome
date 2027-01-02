import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Result3_5
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HCobordism
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_8
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Subdivision

noncomputable section
namespace IndexGeometry.TOP08
open P202Specs.Topology P202.Topology JointTopology.Homotopy LiftedTest

abbrev HasMarkedTorsion : MarkedSpec.TorsionType := @MarkedSpec.torsion
abbrev IsSCobordism : MarkedSpec.SType := @MarkedSpec.isS

set_option maxHeartbeats 800000

theorem incomingEnds {B : IncomingManifold} (C : MarkedCobordism B) :
    Subdivision.Ends C.W (Set.range C.incoming.incl) := by
  have := B.closed.1
  obtain ⟨U,hU,e⟩ := C.incoming.face
  refine ⟨e.trans_le Set.inter_subset_right,
    (isCompact_range C.incoming.embedding.2.continuous).isClosed.preimage continuous_subtype_val, ?_⟩
  rw [e, Set.preimage_inter, Subtype.coe_preimage_self, Set.inter_univ]
  exact hU.preimage continuous_subtype_val

private theorem piOneBij {X : Type} [TopologicalSpace X] {A : Set X}
    (a : A) (f : ContinuousMap.HomotopyEquiv A X) (hf : f.toFun = inc A) :
    Function.Bijective (C1_4.Spec.incl a).induced := by
  have w := equivWeak f
  rw [hf] at w
  apply (Function.Bijective.of_comp_iff _ (higherPiOneEquiv a).bijective).mp
  rw [← show ⇑(higherPiOneEquiv a.val) ∘ ⇑(higherInduced 0 (C1_4.Spec.incl a)) =
    ⇑(C1_4.Spec.incl a).induced ∘ ⇑(higherPiOneEquiv a) from
      funext (higherPiOneNaturality _ _ _ _ _)]
  exact (higherPiOneEquiv a.val).bijective.comp (w.2 0 a)

/-- Apply the lifted test to the image of the marked boundary, using
the smooth triangulation as a CW pair model. -/
theorem markedLiftedAcyclic : MarkedSpec.acyclic := by
  intro B C E _ _ p hp
  let A := Set.range C.val.incoming.incl
  let j : B.M ≃ₜ A := C.val.incoming.embedding.2.toHomeomorph
  obtain ⟨e,he⟩ := C.property.1
  let f := j.symm.toHomotopyEquiv.trans e
  have hf : f.toFun = inc A := by
    ext x
    exact (he (j.symm x)).trans (congrArg Subtype.val (j.apply_symm_apply x))
  have := B.connected
  have := (Covering.manifold B.M.model B.M).2.1
  have : PathConnectedSpace A := j.pathConnectedSpace
  let a : A := Classical.arbitrary A
  have : PathConnectedSpace C.val.W := pathConnectedSpace_iff_zerothHomotopy.mpr
    ⟨⟨ZerothHomotopy.mk a.val⟩, (equivWeak f).1.2.subsingleton⟩
  have model : LiftedTestSpec.cwPairType A := by
    have := C.val.compact
    obtain ⟨P⟩ := Subdivision.existence C.val.W A (incomingEnds C.val)
    let := P.cw
    exact ⟨C.val.W, inferInstance, P.cw, P.sub, .refl _,
      (Homeomorph.setCongr P.carrier).toHomotopyEquiv, fun _ => rfl⟩
  apply (liftedTest A model a (piOneBij a f hf) p hp).mp
  change HasHomotopyInverse (inc A)
  rw [← hf]
  exact ⟨f.invFun, f.left_inv, f.right_inv⟩

end IndexGeometry.TOP08
