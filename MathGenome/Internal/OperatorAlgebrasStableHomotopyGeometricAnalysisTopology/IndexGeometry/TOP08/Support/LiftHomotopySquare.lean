import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LiftHomotopySquare
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LiftRealization

noncomputable section
namespace IndexGeometry.TOP08.SimpleMaps
open P202.Cellular P202Specs.Topology JointTopology.Homotopy DeckSpec Transport
universe u

private theorem emptyCells {X : Type u} [TopologicalSpace X] [CWStructure X]
    (A : Subcomplex X) (h : A.carrier = ∅) : A.cells = fun _ => ∅ := by
  funext n
  apply Set.eq_empty_of_forall_notMem
  intro c hc
  let z : OpenDisk n := ⟨0, Metric.mem_ball_self zero_lt_one⟩
  have hx : interiorMap X n c z ∈ A.carrier :=
    Set.mem_iUnion₂.mpr ⟨n,⟨c,hc⟩,z,rfl⟩
  rw [h] at hx
  exact hx

private theorem sameEmpty {X : Type u} [TopologicalSpace X] [CWStructure X]
    {A B : Subcomplex X} (h : A.carrier = ∅) (k : B.carrier = ∅) : A = B := by
  have e := (emptyCells A h).trans (emptyCells B k).symm
  cases A
  cases B
  cases e
  rfl

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
theorem liftHomotopySquare : LiftHomotopySquare.{u} := by
  intro X Y _ _ _ _ _ _ _ _ f g hf hg H b C D U V a d ha hd
  obtain ⟨H⟩ := H
  obtain ⟨A,B,hA,hB,ω,l,k,W,T,P,Q,e,j,m,⟨⟨F,hF,Fval,hm⟩,_⟩,ha⟩ := ha
  obtain ⟨A',B',hA',hB',η,l',k',W',T',P',Q',e',j',m',⟨⟨L,hL,Lval,hm'⟩,_⟩,hd⟩ := hd
  obtain rfl := sameEmpty hA hA'
  obtain rfl := sameEmpty hB hB'
  have hp := ((Covering.cw Y).2.2.2 b).2.1.1
  have ra := @realizeEntries X Y Y _ _ _ _ _ _ _ b W T _ _ _ _ _ _ _ _ _ _ e j a m F hF hm ha
  have rd := realizeEntries e' j' d m' L hL hm' hd
  obtain ⟨F₀,G,_,_,K,h₀,h₁,_,he⟩ :=
    @DeckChains.homotopyLift X Y Y _ _ _ _ _ f.toFun g.toFun hf hg (ContinuousMap.id Y) b A B H hp
      (by intro t x hx; rw [hA] at hx; contradiction) W T ω l k P Q
  let : CWStructure (DeckSpec.Space ((ContinuousMap.id Y).comp f.toFun) b) := W
  let endMap : C(DeckSpec.Space f.toFun b, IdSpace b) := by
    letI : CWStructure (IdSpace b) := T
    exact G.map
  have eqG (r : Pi1 Y b) (x : DeckSpec.Space f.toFun b) :
      endMap (move r x) = move r (endMap x) := by
    let : CWStructure (IdSpace b) := T
    have h := he r 1 x
    erw [P.acts,Q.acts,K.homotopy.apply_one,K.homotopy.apply_one] at h
    exact h
  -- Retain the source point and transport its lift along the track.
  let R : Over f.toFun g.toFun b b (MonoidHom.id _) :=
    ⟨⟨fun x => ⟨(x.val.1,(endMap x).val.2),(h₁ x).symm.trans (endMap x).property⟩,
      (continuous_subtype_val.fst.prodMk
        (continuous_subtype_val.comp endMap.continuous).snd).subtype_mk _⟩,
      fun _ => rfl, by
        intro r x
        apply Subtype.ext
        exact Prod.ext rfl (congrArg (fun y : IdSpace b => y.val.2) (eqG r x))⟩
  let S : Over (ContinuousMap.id Y) (ContinuousMap.id Y) b b (MonoidHom.id _) :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ _ => rfl⟩
  obtain ⟨r,hr,mr⟩ := overMonomial e e' R hp
  -- The two structures T and T' on the same space must be supplied separately.
  obtain ⟨s,hs,ms⟩ := @overMonomial Y Y _ _ _ _ _ b T T' _ _ _ _ _ _ _ _ _ j j' S hp
  refine ⟨r,s,mr,ms,realizeHomotopy e j'
    (@realizeComp X Y Y _ _ _ _ _ _ _ b W T _ _ _ _ _ _ _ _ _ _ e j
      Y _ _ _ T' _ _ _ _ _ j' _ _ _ _ _ _ ra hs)
    (realizeComp e e' j' hr rd) ⟨⟨K.homotopy.toContinuousMap,?_,?_⟩,?_⟩ ?_⟩
  · intro x
    exact (K.homotopy.apply_zero x).trans (Subtype.ext ((h₀ x).trans (Fval x).symm))
  · intro x
    apply (K.homotopy.apply_one x).trans
    change endMap x = L.map (R.map x)
    apply Subtype.ext
    rw [Lval]
    exact Prod.ext (h₁ x) rfl
  · intro t x
    have hx := x.property
    change x.val ∈ P.B.carrier at hx
    rw [P.carrier] at hx
    change x.val.val.1 ∈ A.carrier at hx
    rw [hA] at hx
    contradiction
  · intro r t x
    have h := he r t x
    rw [Q'.acts]
    let : CWStructure (IdSpace b) := T
    rw [Q.acts] at h
    exact h

end IndexGeometry.TOP08.SimpleMaps
