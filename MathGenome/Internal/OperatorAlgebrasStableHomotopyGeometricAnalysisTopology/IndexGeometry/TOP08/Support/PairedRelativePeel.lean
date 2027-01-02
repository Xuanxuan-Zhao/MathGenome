import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedRelativePeel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair

namespace IndexGeometry.TOP08.PairedRelativePeel
open JointTopology Set LowerBatchPair
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.ReorderData.Lower

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {d k q : ℕ} {A L M N : HandleData.Closed.{0} d}
  {I : Cobordism A L} {V : Cobordism L M} {D : Cobordism L N} {C : Cobordism A N}
  {b : Framing M k q}

/-- Use the actual square pushout so the entire left inclusion survives.
The rounding chart factors through the right inclusion away from the seam. -/
private theorem liftRelative {Z : Cobordism A M} (J : Join I V Z) (Q : Join I D C)
    (T : Step V.outgoing D.outgoing b) (H : Square T J Q)
    (base : T.glue.old ∘ V.incoming.map = D.incoming.map)
    (away : ∀ p, T.glue.rounding.chart p ∉ range D.incoming.map)
    (seam : ∀ u, matchesAt (charts Z.W.smooth) (charts C.W.smooth)
      H.P.old (J.i (I.outgoing.map u))) :
    ∃ R : Step Z.outgoing C.outgoing b, R.endMap = T.endMap ∧
      (∀ x, R.glue.old (J.i x) = Q.i x) ∧
      Disjoint (range Q.i) (range R.glue.rounding.chart) := by
  have foot : framed Z.W (Z.outgoing.map ∘ b.a) := by
    refine ⟨b.dim, ?_, (faceEmbedding Z.outgoing).comp b.emb, ?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (Z.outgoing.incl (b.a z)).property
    · intro z n s f x hx
      exact (b.smooth z n s f x hx).trans
        (facePlots Z.outgoing _ n s (b.a ∘ f) x (congrArg b.a hx))
  let G : Attachment Z.W C.W (Z.outgoing.map ∘ b.a) :=
    { toPushout := H.P
      foot := foot
      rounding := H.rounding base away
      original := H.original base away seam
      glue := H.patch base away
      added := by
        intro p hp off
        rw [H.block] at hp ⊢
        intro n s f x hx
        have outside := fun hz => hp (H.zone base away (T.glue.block p) hz)
        exact (T.glue.added p outside off n s f x hx).trans
          (Q.jp _ n s (T.glue.block ∘ f) x rfl) }
  refine ⟨⟨G,T.endMap,?_,?_⟩,rfl,H.left,?_⟩
  · intro x
    change C.outgoing.map _ = H.P.old _
    rw [Q.top, Function.comp_apply, T.oldEnd, ← H.right]
    exact congrArg H.P.old (congrFun J.top x.val).symm
  · intro p
    change C.outgoing.map _ = H.P.block _
    rw [Q.top, H.block, Function.comp_apply, Function.comp_apply, T.newEnd]
  · change Disjoint (range Q.i) (range (Q.j ∘ T.glue.rounding.chart))
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx⟩ ⟨p,rfl⟩
    obtain ⟨u,_,hu⟩ := (Q.meet x _).mp hx
    exact away p ⟨u,hu⟩

/-- Pull the collar through a step localized off the common level. -/
theorem peelJoin (S : Step V.outgoing D.outgoing b)
    (base : S.glue.old ∘ V.incoming.map = D.incoming.map) (Q : Join I D C) :
    ∃ (Z : Cobordism A M) (J : Join I V Z) (R : Step Z.outgoing C.outgoing b),
      R.endMap = S.endMap ∧ (∀ x, R.glue.old (J.i x) = Q.i x) ∧
      Disjoint (range Q.i) (range R.glue.rounding.chart) ∧
      Disjoint (range J.i) (range Z.outgoing.map) := by
  let := V.compact
  let := L.closed.1
  have miss : Disjoint (range V.incoming.map) (range (V.outgoing.map ∘ b.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ ⟨w,hw⟩
    exact separateEnds V u ⟨b.a w,hw⟩
  obtain ⟨T,_,e,_,_,chart,dis,fixed,_⟩ := ReorderData.Mixed.smallMixed S _
    (isCompact_range (faceEmbedding V.incoming).continuous) miss
  have bottom : T.glue.old ∘ V.incoming.map = D.incoming.map := by
    funext u
    exact (fixed _ (V.incoming.incl u).property (separateEnds V u)).trans (congrFun base u)
  have away (p) : T.glue.rounding.chart p ∉ range D.incoming.map := by
    rw [← bottom, range_comp]
    exact Set.disjoint_right.mp dis (chart (mem_range_self p))
  obtain ⟨r,le,agree⟩ := pullCollar (C := V) (D := D) Q.r T.glue.old bottom
    (fun u => (regularStep T (V.incoming.incl u).property (separateEnds V u)).1)
  obtain ⟨Z,J,el,er⟩ := joinAt I V Q.l r
  subst r
  obtain ⟨H⟩ := squareExists T J Q bottom
  obtain ⟨R,eq,left,clean⟩ := liftRelative J Q T H bottom away (H.seamMatches el le agree)
  refine ⟨Z,J,R,eq.trans e,left,clean,?_⟩
  rw [J.top]
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx⟩ ⟨y,rfl⟩
  obtain ⟨u,_,hu⟩ := (J.meet x _).mp hx
  exact separateEnds V u ⟨y,hu.symm⟩

theorem peel : PairedRelativePeelSpec.statement := by
  intro d k q _ _ _ A L M N I V D C b S base i j h
  obtain ⟨a,b',ip,jp,bot,top,meet,sur,l,r,s,prod,neg,pos⟩ := h
  let Q : Join I D C := ⟨i,j,a,b',ip,jp,bot,top,meet,sur,l,r,s,prod,neg,pos⟩
  obtain ⟨Z,J,R,e,left,clean,off⟩ := peelJoin (V := V) S base Q
  exact ⟨Z,J.i,J.j,R,⟨J.left,J.right,J.ip,J.jp,J.bot,J.top,J.meet,J.sur,
    J.l,J.r,J.seam,J.prod,J.neg,J.pos⟩,e,left,clean,off⟩

end IndexGeometry.TOP08.PairedRelativePeel
