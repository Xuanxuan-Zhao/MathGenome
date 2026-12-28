import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_A4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SSourceStage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C8_A2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STubeShrink
import Batteries.Tactic.OpenPrivate

namespace JointTopology.SourceTubes
open Whitney Control ControlOver AmbientTubes TubeData SmoothManifolds ModelData
  DifferentRank SourceStage TubeEndpoint
open private onTube center from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDifferentRank
noncomputable section
set_option maxHeartbeats 2000000
universe u v r b t
variable {n m : ℕ} {k l : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold n k M} {R : Manifold m l N}
  {X : Set M} {Y : Set N} {ι : Type v} {κ : Type r}
  {A B : Stratum S}

private theorem rad (U : StratumTube.{u,u,0} A) {x : M} (h : x ∈ U.tube.domain) :
    radius U x = U.tube.rho ⟨x,h⟩ := by simp [radius,h]

private def keeps (U : StratumTube.{u,u,0} A) (same : Prop) (x y : M) :=
  retract U y = retract U x ∧ (same → radius U y = radius U x)

private theorem shrink (U : StratumTube.{u,u,0} A) (C : Set M)
    (hc : A.carrier ⊆ interior C) :
    ∃ V : StratumTube.{u,u,0} A, ∀ x ∈ V.tube.domain,
      x ∈ C ∧ x ∈ U.tube.domain ∧ retract V x = retract U x ∧ radius V x = radius U x := by
  obtain ⟨q,_,sub,old,e⟩ := STubeShrink.tubeShrink U.tube (interior C)
    isOpen_interior (by rw [Subtype.range_val]; exact hc)
  let V : StratumTube.{u,u,0} A := { U with tube := q }
  refine ⟨V,fun x hx => ⟨interior_subset (sub hx),old hx,?_,?_⟩⟩
  · rw [onTube V hx,onTube U (old hx)]
    exact congrArg Bundle.TotalSpace.proj (e ⟨x,hx⟩ (old hx))
  · rw [rad V hx,rad U (old hx)]
    exact congrArg (normSq U.metric) (e ⟨x,hx⟩ (old hx))

private theorem constraintEq {U : StratumTube.{u,u,0} A} {same : Prop}
    {O : Set M} {L : LocalMap.{u,u} S} {x y : M}
    (h : Constraint U same O L) (p : Preserved L x y) : keeps U same x y := by
  by_cases s : same
  · obtain ⟨_,_,_,_,rfl⟩ := h.1 s
    obtain ⟨_,_,e⟩ := p
    exact ⟨congrArg Prod.fst e.symm,fun _ => congrArg Prod.snd e.symm⟩
  obtain ⟨_,_,rfl⟩ := h.2 s
  obtain ⟨_,_,e⟩ := p
  exact ⟨e.symm,fun a => (s a).elim⟩

private def over (g : M → N) {Q : Stratum R} (T : StratumTube.{u,b,t} Q)
    (U : StratumTube.{u,u,0} A) :=
  Set.MapsTo g U.tube.domain T.tube.domain ∧
    ∀ x ∈ U.tube.domain, g (retract U x).val = (retract T (g x)).val

private theorem build {Q : Stratum R} (g : M → N) (T : StratumTube.{u,b,t} Q)
    (maps : ∀ x : B.carrier, g x.val ∈ Q.carrier)
    {J : Type v} (P : TubeProblem.{u,u,u,u,u,v} B.smooth S Subtype.val J)
    (h : ∃ ho hf, P.H = localMap S Q.smooth Q.noBoundary
      (g ⁻¹' T.tube.domain) ho (retract T ∘ g) hf) :
    ∃ V : StratumTube.{u,u,0} B, over g T V ∧
      ∀ i x, x ∈ V.tube.domain → x ∈ P.C i →
        Preserved (P.constraint i) x (retract V x).val := by
  obtain ⟨I,F,add,modF,top,bun,met,q,sol⟩ := TubeAssembly.assembly P
  let V : StratumTube.{u,u,0} B := { rank := n - B.dim, index := I, E := F, group := add, moduleFiber := modF, topology := top, bundle := bun, metric := met, tube := q }
  have main (x) (hx : x ∈ V.tube.domain) :
      g x ∈ T.tube.domain ∧ g (retract V x).val = (retract T (g x)).val := by
    have eq := (sol ⟨x,hx⟩).1
    obtain ⟨_,_,he⟩ := h
    rw [he] at eq
    obtain ⟨inT,_,e⟩ := eq
    rw [onTube V hx]
    let y := q.pi ⟨x,hx⟩
    change retract T (g x) = retract T (g y.val) at e
    rw [(center T ⟨_,maps y⟩).2] at e
    exact ⟨inT,congrArg Subtype.val e.symm⟩
  refine ⟨V,⟨fun x hx => (main x hx).1,fun x hx => (main x hx).2⟩,?_⟩
  intro i x hx hc
  rw [onTube V hx]
  exact (sol ⟨x,hx⟩).2 i hc

theorem sourceTubes : statement.{u,v,r,b,t} := by
  classical
  intro n m k l M N _ _ S R X Y ι κ _ _ D E g hg G closed _ wh _ sm sub af T comm
  let V := fun i => allTubes E T (G.star i)
  let dim := fun i => (D.piece i).dim
  let low := fun d : ℕ => {i | dim i < d}
  have agree (i) (x : (D.piece i).carrier) : (G.restr i x).val = g x.val :=
    G.agrees i x
  have partialExists (d : ℕ) :
      ∃ U : ∀ i : low d, StratumTube.{u,u,0} (D.piece i),
        (∀ i : low d, over g (V i) (U i)) ∧
        ∀ i j : low d, Incident X (D.piece i) (D.piece j) →
          ∀ x, x ∈ (U i).tube.domain → x ∈ (U j).tube.domain →
          (retract (U j) x).val ∈ (U i).tube.domain →
          keeps (U i) (G.star i = G.star j) x (retract (U j) x).val := by
    induction d with
    | zero =>
      have no (i : low 0) : False := Nat.not_lt_zero _ i.property
      exact ⟨fun i => (no i).elim,fun i => (no i).elim,fun i => (no i).elim⟩
    | succ d ih =>
      obtain ⟨U,old,proj⟩ := ih
      obtain ⟨O,C,buf,_,_,_,problems⟩ :=
        SourceStage.stage D E g G.star G.restr closed wh sm agree G.smooth sub af T comm
          d (low d) (fun _ => Iff.rfl) U (fun i => (old i).1) (fun i => (old i).2) proj
      -- Each new stratum uses the same buffers, chosen before any old tube is restricted.
      have extend (j : low (d+1)) :
          ∃ W : StratumTube.{u,u,0} (D.piece j), over g (V j) W ∧
            (∀ h : dim j < d, ∀ x ∈ W.tube.domain,
              let i : low d := ⟨j,h⟩
              x ∈ C i ∧ x ∈ (U i).tube.domain ∧ retract W x = retract (U i) x ∧
                radius W x = radius (U i) x) ∧
            (dim j = d → ∀ i : low d, Incident X (D.piece i) (D.piece j) →
              ∀ x ∈ W.tube.domain, x ∈ C i →
                keeps (U i) (G.star i = G.star j) x (retract W x).val) := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (show dim j < d+1 from j.property)) with lt|eq
        · let i : low d := ⟨j,lt⟩
          obtain ⟨W,e⟩ := shrink (U i) (C i) (buf i).2.2.1
          refine ⟨W,⟨fun x hx => (old i).1 (e x hx).2.1,?_⟩,fun _ => e,
            fun eq => (lt.ne eq).elim⟩
          intro x hx
          rw [(e x hx).2.2.1]
          exact (old i).2 x (e x hx).2.1
        obtain ⟨P,hP,hc⟩ := problems j eq
        obtain ⟨W,hw,p⟩ := build (B := D.piece j) g (V j)
          (fun x => by rw [← agree j x]; exact (G.restr j x).property) P hP
        refine ⟨W,hw,fun h => (h.ne eq).elim,?_⟩
        intro _ i ij x hx cx
        apply constraintEq (hc ⟨i,ij⟩).2
        exact p ⟨i,ij⟩ x hx (by rw [(hc ⟨i,ij⟩).1]; exact cx)
      choose W hw shr fresh using extend
      refine ⟨W,hw,?_⟩
      intro i j ij x hi hj hy
      have lt : dim i < d := lt_of_lt_of_le (D.frontier _ _ ij).2
        (Nat.le_of_lt_succ j.property)
      let a : low d := ⟨i,lt⟩
      obtain ⟨cx,ox,px,rx⟩ := shr i lt x hi
      obtain ⟨_,oy,py,ry⟩ := shr i lt _ hy
      unfold keeps
      rw [py,px,ry,rx]
      by_cases jl : dim j < d
      · obtain ⟨_,oj,pj,_⟩ := shr j jl x hj
        rw [pj] at oy ⊢
        exact proj a ⟨j,jl⟩ ij x ox oj oy
      exact fresh j (le_antisymm (Nat.le_of_lt_succ j.property) (le_of_not_gt jl)) a ij x hj cx
  obtain ⟨d,hd⟩ := (Set.finite_range dim).bddAbove
  let idx : ι → low (d+1) := fun i => ⟨i,Nat.lt_succ_of_le (hd (Set.mem_range_self i))⟩
  obtain ⟨W,hw,p⟩ := partialExists (d+1)
  let U : FullSystem.{u,v,u,0} D := fun i _ => W (idx i)
  have hfirst (i) (x : M) (h : x ∈ (W (idx i)).tube.domain)
      (q : g x ∈ (V i).tube.domain) :
      g ((W (idx i)).tube.pi ⟨x,h⟩).val = ((V i).tube.pi ⟨_,q⟩).val := by
    rw [← onTube _ h,← onTube _ q]
    exact (hw (idx i)).2 x h
  have pair (i j) (ij : Incident X (D.piece i) (D.piece j))
      (x : M) (ha : x ∈ (W (idx i)).tube.domain) (hb : x ∈ (W (idx j)).tube.domain)
      (h : ((W (idx j)).tube.pi ⟨x,hb⟩).val ∈ (W (idx i)).tube.domain) :
      (W (idx i)).tube.pi ⟨_,h⟩ = (W (idx i)).tube.pi ⟨x,ha⟩ ∧
        (G.star i = G.star j →
          (W (idx i)).tube.rho ⟨_,h⟩ = (W (idx i)).tube.rho ⟨x,ha⟩) := by
    have e := p (idx i) (idx j) ij x ha hb
    rw [onTube _ hb] at e
    rw [← onTube _ h,← onTube _ ha,← rad _ h,← rad _ ha]
    exact e h
  exact ⟨U,fun i => (hw (idx i)).1,
    ⟨hfirst,fun i _ j _ ij x ha hb h => (pair i j ij x ha hb h).1,
      fun i j ij eq x ha hb h => (pair i j ij x ha hb h).2 eq⟩,
    fun i x => hfirst i x.val,fun i j ij x => pair i j ij x.val⟩
end
end JointTopology.SourceTubes
