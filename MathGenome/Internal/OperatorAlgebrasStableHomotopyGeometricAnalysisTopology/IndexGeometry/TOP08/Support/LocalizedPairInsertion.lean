import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LocalizedPairInsertion
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SingleCrossing

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MarkedStabilization
open JointTopology HandleData SurgeryData Set Topology Filter SmoothManifolds
open JointTopology.ReorderData.Upper PairedLowerLinks PairedLowerSpec
open P202Specs.SpheresDisks
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
variable {d k q n : ℕ} {L M N : HandleData.Closed.{0} d}
  {W Y : Body.{0} (d+1)} {F : Face W L} {G : Face Y M}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

private theorem beyond {a : Framing L k q} (R : Replacement a M)
    (z : Rim k q) {U : Set L.X} (o : IsOpen U) (hz : a.a (rim z) ∈ U) :
    ∃ x ∈ U, x ∉ range a.a := by
  let b : SurgeryData.complement a := ⟨a.a (rim z),by
    rintro ⟨p,hp,he⟩
    rw [a.emb.injective he] at hp
    exact (ne_of_lt hp) z.2.property⟩
  obtain ⟨V,ov,hv⟩ := R.kept.isInducing.isOpen_iff.mp
    (o.preimage (continuous_subtype_val (p := fun x => x ∈ SurgeryData.complement a)))
  let I := Ioo (-R.width) R.width
  let t : I := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have h : R.seam (z,t) ∈ V := by
    rw [R.center _ rfl,← (R.meet b (rim z.swap)).mpr ⟨z,rfl,rfl⟩]
    change b ∈ R.keep ⁻¹' V
    rw [hv]
    exact hz
  have op : IsOpen ((fun u : I => R.seam (z,u)) ⁻¹' V) :=
    ov.preimage (R.product.1.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨ε,hε,sub⟩ := Metric.isOpen_iff.mp op t h
  obtain ⟨s,hs,lt⟩ := exists_between (lt_min hε R.pos)
  let u : I := ⟨s,(neg_lt_zero.mpr R.pos).trans hs,(lt_min_iff.mp lt).2⟩
  have mem : R.seam (z,u) ∈ V := sub (show u ∈ Metric.ball t ε by
    change dist s (0 : ℝ) < ε
    rw [Real.dist_eq,sub_zero,abs_of_pos hs]
    exact (lt_min_iff.mp lt).1)
  obtain ⟨x,hx⟩ := (R.sides (z,u)).1.mpr hs.le
  refine ⟨x.val,?_,(offFoot R x).mp ?_⟩
  · change x ∈ Subtype.val ⁻¹' U
    rw [← hv]
    exact show R.keep x ∈ V from hx.symm ▸ mem
  · rw [hx]
    exact fun e => hs.not_ge ((R.sides _).2.mp e)

def exterior (ms : List (Mark L Y k q)) : Set L.X :=
  {x | ∀ m ∈ ms, x ∉ range m.1.a}

theorem openExterior (ms : List (Mark L Y k q)) : IsOpen (exterior ms) := by
  have eq : exterior ms = ⋂ m : {m // m ∈ ms}, (range m.val.1.a)ᶜ := by
    ext x
    exact ⟨fun h => mem_iInter.mpr fun m => h _ m.property,
      fun h m hm => mem_iInter.mp h ⟨m,hm⟩⟩
  rw [eq]
  let _ : Finite {m // m ∈ ms} := ms.finite_toSet
  exact isOpen_iInter_of_finite fun m => (closedFoot _).isOpen_compl

theorem exteriorNonempty (batch : Batch F k q G f ms)
    (hl : Nonempty L.X) (z : Rim k q) : (exterior ms).Nonempty := by
  cases batch with
  | start => exact ⟨hl.some,by simp [exterior]⟩
  | @add X N H g ls prev Y M G a b step tr apart loc =>
    obtain ⟨_,_,T,_⟩ := JointTopology.Surgery.trace a
    obtain ⟨y,hy,miss⟩ := beyond T.step.endMap z (openExterior ls)
      (fun m hm => Set.disjoint_left.mp (apart m hm) (mem_range_self _))
    refine ⟨y,?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact miss
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
    exact hy v hv


/-- A product chart with its entire image inside the specified open set. -/
theorem chartIn (hd : 5 ≤ d) {U : Set L.X} (op : IsOpen U) (ne : U.Nonempty) :
    ∃ c : V 2 × V (d+1-2-1) → L.X, openProduct (ambient id) (charts L.smooth) c ∧
      range c ⊆ U := by
  let Z := Models.space L.toBody (by omega)
  let hd0 : 0 < d := by omega
  obtain ⟨x,hx⟩ := ne
  let p : Z := x
  let e := Charts.coord p
  let a : V d ≃L[ℝ] ModelData.Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,ModelData.Euclidean])
  let b : (V 2 × V (d+1-2-1)) ≃L[ℝ] V d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [V,Module.finrank_prod]; omega)
  have nh : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) := by
    apply inter_mem (mem_interior_iff_mem_nhds.mp
      (Z.model.isInteriorPoint_iff.mp (Foot.interiorPoint (Models.closed L hd0) p)))
    apply (continuousAt_extChartAt_symm (I := Z.model) p).preimage_mem_nhds
    apply op.mem_nhds
    change e.symm (e p) ∈ U
    rw [e.left_inv (mem_extChartAt_source _)]
    exact hx
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (a.continuousAt.preimage_mem_nhds
    (show e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (a (a.symm (e p))) by rw [a.apply_symm_apply]; exact nh))
  refine ⟨_, Charts.ballChart p a (a.symm (e p)) r hr (fun _ h => (sub h).1) b,?_⟩
  rintro _ ⟨y,rfl⟩
  apply (show ∀ v ∈ Metric.ball (a.symm (e p)) r, e.symm (a v) ∈ U from fun v h => (sub h).2)
  rw [← OpenPartialHomeomorph.univBall_target _ hr]
  exact (OpenPartialHomeomorph.univBall _ r).map_source
    (by simp [OpenPartialHomeomorph.univBall_source])

/-- Attach a framed handle to a marked cobordism, keeping its incoming face. -/
theorem attachStep {A : HandleData.Closed.{0} d} (C : Cobordism A L)
    (a : Framing L k q) :
    ∃ (M : HandleData.Closed.{0} d) (D : Cobordism A M) (S : Step C.outgoing D.outgoing a),
      S.glue.old ∘ C.incoming.map = D.incoming.map := by
  obtain ⟨M,D,col,I,_,c,_,S,_,tc,_,es,_⟩ := LowerBatchPair.paired a
  obtain ⟨l,_,_⟩ := DCollar.disjoint C.outgoing C.incoming C.separate.symm
  obtain ⟨Z,J,_,_⟩ := LowerBatchPair.joinAt C D l col.left
  obtain ⟨_,G,T,_,bot⟩ := J.peel (V := I) S es
  obtain ⟨g,hg,eg,fix⟩ := G.absorb c tc
  let := C.compact
  obtain ⟨B,old,_⟩ := ReorderData.Lower.changeSource (F := C.outgoing) T g hg eg
  exact ⟨M,Z,B,by rw [old,Function.comp_assoc,fix,bot]⟩


open ReorderData.Lower (layerEnds cutFace)

theorem cutBody {A : HandleData.Closed.{0} d} {I : Cobordism A L} {D : Cobordism A M}
    (P : HandleLayer I.outgoing D.outgoing k q)
    (bottom : P.old ∘ I.incoming.map = D.incoming.map) :
    ∃ (B : Face P.cut A) (_hc : CompactSpace P.cut.X),
      B.map = P.beforeStrip ∘ I.incoming.map ∧
      Disjoint (range B.incl) (range P.outgoing.incl) ∧
      range B.incl ∪ range P.outgoing.incl = univ := by
  let first : HandleLayer I.outgoing P.outgoing k q :=
    ⟨P.dim,P.cut,P.outgoing,P.beforeStrip,P.marks,P.handles,id,.skip⟩
  let last : HandleLayer P.outgoing D.outgoing k q :=
    ⟨P.dim,P.cut,P.outgoing,id,[],.start _ id (identityDiffeo _) rfl,P.afterStrip,P.extension⟩
  let := I.compact
  obtain ⟨B,eq,dj,cov⟩ := cutFace (C := I) (D := D) (layerEnds first) (layerEnds last) bottom
  exact ⟨B,batchCompact P.handles,eq,dj,cov⟩

open LowerFramedMeridians
theorem roundOver {q : ℕ} (hd : 5 ≤ d) (hq : 2 + q = d+1)
    {ms : List (Mark L Y 2 q)} (P : Batch F 2 q G f ms) {O : Set M.X}
    (op : IsOpen O) (ne : O.Nonempty)
    (above : ∀ y ∈ O, ∃ x ∈ exterior ms, G.map y = f (F.map x)) :
    ∃ (a : Framing L 2 q) (b : Framing M 2 q) (r : HandleData.Sphere q)
      (e : C(disk 2,M.X)) (R : RoundFoot b r e),
      (∀ m ∈ ms, Disjoint (range a.a) (range m.1.a)) ∧
      G.map ∘ b.a = f ∘ F.map ∘ a.a ∧
      (range R.chart ⊆ O) ∧
      ∀ z, ∃ y ∈ exterior ms, G.map (R.chart z) = f (F.map y) := by
  obtain ⟨U,o,hU⟩ := (faceEmbedding G).isInducing.isOpen_iff.mp op
  have ct := (ReorderData.Lower.batchContinuous P).comp (faceEmbedding F).continuous
  let A := exterior ms ∩ (f ∘ F.map) ⁻¹' U
  have na : A.Nonempty := by
    obtain ⟨y,hy⟩ := ne
    obtain ⟨x,hx,eq⟩ := above y hy
    refine ⟨x,hx,?_⟩
    change f (F.map x) ∈ U
    rw [← eq]
    exact show y ∈ G.map ⁻¹' U from hU.symm ▸ hy
  obtain ⟨c,hc,sub⟩ := chartIn (L := L) hd ((openExterior ms).inter (o.preimage ct)) na
  have eqq : d+1-2 = q := by omega
  subst q
  obtain ⟨l,h,eq⟩ := pushBatch P c hc (fun m hm x => (sub (mem_range_self x)).1 m hm)
  obtain ⟨b,r,e,R,ec⟩ := Polar.round (L := M) (q := d+1-2) (by omega) hq l h
  let a := Polar.framing (L := L) R.split hq c hc
  refine ⟨a,b,r,e,R,fun m hm => Set.disjoint_left.mpr ?_,?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact (sub (mem_range_self _)).1 m hm
  · funext z
    rw [Function.comp_apply,R.wallEq,ec,eq]
    rfl
  · rintro _ ⟨z,rfl⟩
    rw [ec,← hU,mem_preimage,eq]
    exact (sub (mem_range_self z)).2
  · rw [ec]
    intro z
    exact ⟨c z,(sub (mem_range_self z)).1,eq z⟩


theorem roundInBatch {q : ℕ} (hd : 5 ≤ d) (hq : 2 + q = d+1)
    {ms : List (Mark L Y 2 q)} (P : Batch F 2 q G f ms) (hl : Nonempty L.X) :
    ∃ (a : Framing L 2 q) (b : Framing M 2 q) (r : HandleData.Sphere q)
      (e : C(disk 2,M.X)) (R : RoundFoot b r e),
      (∀ m ∈ ms, Disjoint (range a.a) (range m.1.a)) ∧
      G.map ∘ b.a = f ∘ F.map ∘ a.a ∧
      ∀ z, ∃ y ∈ exterior ms, G.map (R.chart z) = f (F.map y) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨s⟩ := Cancellation.StepCompare.RimAlignment.rimPoint (k := 2)
  obtain ⟨w⟩ := Cancellation.StepCompare.RimAlignment.rimPoint (k := q)
  obtain ⟨c,hc,sub⟩ := chartIn (L := L) hd (openExterior ms) (exteriorNonempty P hl (s,w))
  have eqq : d+1-2 = q := by omega
  subst q
  obtain ⟨l,h,eq⟩ := pushBatch P c hc (fun m hm x => sub (mem_range_self x) m hm)
  obtain ⟨b,r,e,R,ec⟩ := Polar.round (L := M) (q := d+1-2) (by omega) hq l h
  let a := Polar.framing (L := L) R.split hq c hc
  refine ⟨a,b,r,e,R,fun m hm => Set.disjoint_left.mpr ?_,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact sub (mem_range_self _) m hm
  · funext z
    rw [Function.comp_apply,R.wallEq,ec,eq]
    rfl
  · rw [ec]
    intro z
    exact ⟨c z,sub (mem_range_self z),eq z⟩


open private consLabels from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LowerBatchPair

/-- Add a last mark to an arbitrary batch. The new rounding is localized
away from all previous blocks before forming the enlarged batch. -/
theorem extendBatch {A : HandleData.Closed.{0} d} {D : Cobordism A M}
    {f : W.X → D.W.X} {ms : List (Mark L D.W k q)}
    (P : Batch F k q D.outgoing f ms) (i : Fin n ≃ {m // m ∈ ms})
    (a : Framing L k q) (b : Framing M k q)
    (ap : ∀ m ∈ ms, Disjoint (range a.a) (range m.1.a))
    (tr : D.outgoing.map ∘ b.a = f ∘ F.map ∘ a.a) (w : Wall k q) :
    ∃ (B : HandleData.Closed.{0} d) (Z : Cobordism A B) (S : Step D.outgoing Z.outgoing b)
      (ms' : List (Mark L Z.W k q)) (_ : Batch F k q Z.outgoing (S.glue.old ∘ f) ms')
      (j : Fin (n+1) ≃ {m // m ∈ ms'}),
      S.glue.old ∘ D.incoming.map = Z.incoming.map ∧
      (j (Fin.last n)).val = (a,S.glue.block) ∧
      ∀ x : Fin n, (j x.castSucc).val = ((i x).val.1,S.glue.old ∘ (i x).val.2) := by
  obtain ⟨B,Z,T,bot⟩ := attachStep D b
  let := D.compact
  let := LowerFramedMeridians.Thick.compactD k
  let := LowerFramedMeridians.Thick.compactD q
  let K := ⋃ m : {m // m ∈ ms}, range m.val.2
  let _ : Finite {m // m ∈ ms} := Finite.of_equiv _ i
  have cp : IsCompact K := isCompact_iUnion fun m =>
    isCompact_range (batchMark P m.val m.property).1.continuous
  have away : Disjoint K (range (D.outgoing.map ∘ b.a)) := by
    rw [tr]
    apply Set.disjoint_left.mpr
    intro x hx
    obtain ⟨m,u,rfl⟩ := mem_iUnion.mp hx
    rintro ⟨z,hz⟩
    exact blockMissesFoot P _ m.property a (ap _ m.property) z u hz
  obtain ⟨S,J,_,_,_,cover,miss,fix,_⟩ := ReorderData.Mixed.smallMixed T K cp away
  have loc (m) (hm : m ∈ ms) :
      Disjoint (range (S.glue.old ∘ m.2)) S.glue.rounding.zone := by
    refine miss.mono ?_ (Subset.trans (image_subset_range _ _) cover)
    rintro _ ⟨u,rfl⟩
    exact ⟨_,mem_iUnion.mpr ⟨⟨m,hm⟩,mem_range_self u⟩,rfl⟩
  let push := fun m : Mark L D.W k q => (m.1,S.glue.old ∘ m.2)
  have inj : Function.Injective push := by
    intro m m' he
    have eq := congrArg Prod.fst he
    exact Prod.ext eq (funext fun z => S.glue.oldEmb.injective (congrFun (congrArg Prod.snd he) z))
  have fresh (m) (hm : m ∈ ms) : (a,S.glue.block) ≠ push m := by
    intro e
    exact Set.disjoint_left.mp (ap m hm) (mem_range_self w)
      ⟨w,congrArg (fun h : Framing L k q => h.a w) (congrArg Prod.fst e).symm⟩
  obtain ⟨l,zero,succ⟩ := consLabels i _ push inj fresh
  refine ⟨B,Z,S,_,.add P a b S tr ap loc,(finRotate _).trans l,?_,?_,?_⟩
  · rw [← bot]
    exact funext fun x => fix _ (D.incoming.incl x).property (ReorderData.Lower.separateEnds D x)
  · rw [Equiv.trans_apply,finRotate_last,zero]
  · intro x
    have h : finRotate (n+1) x.castSucc = x.succ := finRotate_of_lt x.isLt
    rw [Equiv.trans_apply,h,succ]


open LowerFramedMeridians LowerFramedMeridians.Thick
open ReorderData.Lower (oneStep)
open JointTopology.Incidence

section
open LowerFramedMeridians.Change

/-- The cap correction preserves the belt and is transverse to it on
the center disk. Its second component can vary along this disk. -/
theorem normalCorrection (m : Move q) :
    (∀ x : V 2, (m.g (x,0)).1 = 0 ↔ x = 0) ∧
    Function.Surjective (fderiv ℝ (fun x : V 2 => (m.g (x,0)).1) 0) := by
  have vert (y : V (q-1)) : m.g (0,y) = (0,y) := m.off _ (by simp [region])
  have orig : m.g 0 = 0 := vert 0
  constructor
  · intro x
    constructor
    · intro h
      have eq : (x,(0 : V (q-1))) = (0,(m.g (x,0)).2) :=
        m.g.injective (by rw [vert]; exact Prod.ext h rfl)
      exact congrArg Prod.fst eq
    · rintro rfl
      exact congrArg Prod.fst orig
  let D := fderiv ℝ m.g 0
  have hd : HasFDerivAt m.g D 0 :=
    (m.smooth.differentiable (by simp) 0).hasFDerivAt
  have inj : Function.Injective D := by
    have hi := (m.inverse.differentiable (by simp) (m.g 0)).hasFDerivAt.comp 0 hd
    have e := hi.unique (show HasFDerivAt (m.g.symm ∘ m.g)
      (ContinuousLinearMap.id ℝ (E q)) 0 by
        rw [show m.g.symm ∘ m.g = id from funext m.g.symm_apply_apply]
        exact hasFDerivAt_id 0)
    exact Function.LeftInverse.injective (f := D) (g := fderiv ℝ m.g.symm (m.g 0))
      (fun x => DFunLike.congr_fun e x)
  have fix (y : V (q-1)) : D (0,y) = (0,y) := by
    let v := ContinuousLinearMap.inr ℝ (V 2) (V (q-1))
    have h : HasFDerivAt (m.g ∘ v) (D.comp v) 0 :=
      (show HasFDerivAt m.g D (v 0) by rw [map_zero]; exact hd).comp 0 v.hasFDerivAt
    rw [show m.g ∘ v = ⇑v from funext vert] at h
    exact DFunLike.congr_fun (h.unique v.hasFDerivAt) y
  let u := ContinuousLinearMap.inl ℝ (V 2) (V (q-1))
  have h : HasFDerivAt (m.g ∘ u) (D.comp u) 0 :=
    (show HasFDerivAt m.g D (u 0) by rw [map_zero]; exact hd).comp 0 u.hasFDerivAt
  rw [show fderiv ℝ (fun x : V 2 => (m.g (x,0)).1) 0 = _ from h.fst.fderiv]
  apply LinearMap.injective_iff_surjective.mp
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  change (D (x,0)).1 = 0 at hx
  have eq : (x,(0 : V (q-1))) = (0,(D (x,0)).2) :=
    inj (by rw [fix]; exact Prod.ext hx rfl)
  exact congrArg Prod.fst eq

end
open private JointTopology.Surgery.projectionChart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
section
open LowerFramedMeridians.Change LowerFramedMeridians.Param
open JointTopology.Surgery.TraceCharts JointTopology.Surgery.TraceCharts.Prepared

variable {J : PairedLowerSpec.Double}

theorem capChart (c : Caps J) :
    ∃ b : Crossing.Coordinates 2, Crossing.Chart b ∧
      (asSurface (b.symm 0) = J.inside (diskModel.symm ⟨0,by simp⟩)) ∧
      ∀ᶠ u in 𝓝 (0 : V 2), ∃ x : disk 2, asSurface (b.symm u) = J.inside x ∧ x.val = u := by
  obtain ⟨w⟩ := fold c
  let U := {s : HandleData.Sphere 3 | 0 < w.t (asSurface s)}
  have op : IsOpen U := isOpen_lt continuous_const (w.t.continuous.comp asSurface.continuous)
  let r (s : U) := (w.x (asSurface s.val)).val
  have sideEq (s : U) : ‖r s‖ < 1 ∧ J.inside (w.x (asSurface s.val)) = asSurface s.val := by
    have h : 0 < w.t (asSurface s.val) := s.property
    have le : ‖r s‖ ≤ 1 := (diskModel _).property
    unfold r at *
    rcases foldSide w (asSurface s.val) with h'|h'
    · linarith [h'.1]
    exact ⟨by linarith [h'.1],h'.2⟩
  let B := {x : V 2 | ‖x‖ < 1}
  have ob : IsOpen B := isOpen_lt continuous_id.norm continuous_const
  let j : B → disk 2 := fun x => diskModel.symm ⟨x.val,le_of_lt x.property⟩
  have cj : Continuous j := diskModel.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  let g : B → U := fun x => ⟨asSurface.symm (J.inside (j x)),by
    change 0 < w.t _
    rw [asSurface.apply_symm_apply,w.pos]
    exact sub_pos.mpr x.property⟩
  have cr : Continuous r := by unfold r; fun_prop
  let e : U ≃ₜ B :=
    { toFun := fun s => ⟨r s,(sideEq s).1⟩
      invFun := g
      left_inv := fun s => Subtype.ext (by
        change asSurface.symm (J.inside (w.x (asSurface s.val))) = s.val
        rw [(sideEq s).2,asSurface.symm_apply_apply])
      right_inv := fun x => Subtype.ext (by
        change (w.x (asSurface (asSurface.symm (J.inside (j x))))).val = x.val
        rw [asSurface.apply_symm_apply,w.right]; rfl)
      continuous_toFun := cr.subtype_mk _
      continuous_invFun := (asSurface.symm.continuous.comp (J.right.continuous.comp cj)).subtype_mk _ }
  have he : IsOpenEmbedding r := ob.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hr : openProduct (ambient (fun t : U => t.val.val)) (ambient id) r := by
    refine ⟨he,?_⟩
    intro _ m s f z _
    have eq : (fun y => coords (asSurface (f y).val)) = c.g ∘ (r ∘ f) :=
      funext fun y => (congrArg coords (sideEq (f y)).2.symm).trans (newCoord c _)
    have aux (h : ContinuousAt (r ∘ f) z) :=
      ((rawSphere (z := z) (fun y => (f y).val)).trans (by
        rw [eq]; exact (interior c.smoothRight _ h (sideEq (f z)).1).symm :
        Good z (fun y => coords (asSurface (f y).val)) ↔ Good z (r ∘ f)))
    constructor
    · intro h
      have hf : ContinuousAt f z := IsInducing.subtypeVal.continuousAt_iff.mpr
        (IsInducing.subtypeVal.continuousAt_iff.mpr (germContinuous
          (show Good z (fun y => (f y).val.val) from h)))
      exact (aux (cr.continuousAt.comp hf)).mp h
    · intro h
      exact (aux (germContinuous (show Good z (r ∘ f) from h))).mpr h
  let o : B := ⟨0,by simp [B]⟩
  have hz : r (g o) = 0 := congrArg Subtype.val (e.apply_symm_apply o)
  obtain ⟨b,hb,h0,loc⟩ := JointTopology.Surgery.projectionChart op r hr (g o) hz
  refine ⟨b,hb,?_,?_⟩
  · rw [h0]; exact asSurface.apply_symm_apply _
  filter_upwards [loc] with u hu
  obtain ⟨s,hs,es⟩ := hu
  rw [hs]
  exact ⟨_,(sideEq s).2.symm,es⟩
theorem smoothCorrection {t : C(CylinderDisk q,M.X)} {b : Band q → M.X}
    (c : Caps J) (H : Compatible t J b) (emb : IsEmbedding t) :
    ∃ (f : Correction J q) (N : Move q), f.right = (side N).map ∧
      ∀ z, matchesAt (wallPlots 3 (q-1)) (charts M.smooth) (evaluate t f) z := by
  obtain ⟨f,A,N,ha,hn,hjoin⟩ := joined c t H.l H.r
  obtain ⟨w⟩ := fold c
  refine ⟨f,N,hn,?_⟩
  intro _ m s p z _
  suffices criterion : ContinuousAt p z → (wallPlots 3 (q-1) s p z ↔ charts M.smooth s (evaluate t f ∘ p) z) by
    constructor
    · intro h
      have hp := germContinuous (show Good z (fun y => ((p y).1.val,(p y).2.val)) from h)
      exact (criterion ((IsInducing.subtypeVal.continuousAt_iff.mpr hp.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr hp.snd))).mp h
    · intro h
      let := LowerFramedMeridians.surfaceCompact
      let := compactD (q-1)
      have t2 : T2Space (Surface 2) := asSurface.symm.isEmbedding.t2Space
      have he : IsEmbedding (evaluate t f) := emb.comp
        ((f.map.continuous.isClosedEmbedding f.inj).isEmbedding.comp
          (asSurface.prodCongr (Homeomorph.refl _)).isEmbedding)
      exact (criterion (he.isInducing.continuousAt_iff.mpr h.1)).mpr h
  intro hp
  have ct : ContinuousAt (w.t ∘ test p) z :=
    w.t.continuous.continuousAt.comp (asSurface.continuous.continuousAt.comp hp.fst)
  by_cases hz : w.t (test p z) = 0
  · exact atSeam c w H hjoin p hp hz
  have le (y : s) : ‖(w.x (test p y)).val‖ ≤ 1 := (diskModel _).property
  have lt : ‖(w.x (test p z)).val‖ < 1 := (le z).lt_of_ne (by
    intro eq
    apply hz
    rcases foldSide w (test p z) with h|h <;> linarith [h.1])
  rcases lt_or_gt_of_ne hz with h|h
  · refine atCap w J.outside c.f c.smoothLeft (oldCoord c) H.old
      (M := A) (fun v => by rw [f.old,ha]) p hp lt ?_
    filter_upwards [ct.eventually (gt_mem_nhds h)] with y hy
    change w.t (test p y) < 0 at hy
    rcases foldSide w (test p y) with hh|hh
    · exact hh.2
    linarith [hh.1,le y]
  · refine atCap w J.inside c.g c.smoothRight (newCoord c) H.face
      (M := N) (fun v => by rw [f.face,hn]) p hp lt ?_
    filter_upwards [ct.eventually (lt_mem_nhds h)] with y hy
    change 0 < w.t (test p y) at hy
    rcases foldSide w (test p y) with hh|hh
    · linarith [hh.1,le y]
    exact hh.2


theorem meridianCrossing {a : Framing L 2 (q+1)}
    {r : HandleData.Sphere (q+1)} {e : C(disk 2,L.X)}
    (R : RoundFoot a r e) (S : Replacement a M) (c : Caps J)
    (t : C(CylinderDisk (q+1),M.X))
    (ho : ∀ x z, t (J.outside x,z) = S.keep (kept R x z))
    (hi : ∀ x z, t (J.inside x,z) = S.insert (pole R z,diskModel x))
    (f : Correction J (q+1)) (N : Move (q+1)) (hn : f.right = (side N).map)
    (b : Framing M 3 q) (hb : b.a = evaluate t f) :
    SingleCrossing.TransverseOnce S b := by
  obtain ⟨u,hu,center,loc⟩ := capChart c
  obtain ⟨unique,sur⟩ := normalCorrection N
  let p (x : disk 2) : Wall (q+1) 2 :=
    let y := f.right (x,zero (q+1))
    (pole R y.2,diskModel y.1)
  have co (x : disk 2) : (p x).2.val = (N.g (x.val,0)).1 := by
    unfold p
    rw [hn]
    change (N.g (x.val,lateral (zero (q+1)))).1 = _
    simp [Thick.lateral,zero]
  have dz : Crossing.disk (0 : V q) = zero (q+1) := by
    apply Subtype.ext
    simp [Crossing.disk,zero]
  have image (s : HandleData.Sphere 3) (x : disk 2) (hx : asSurface s = J.inside x) :
      b.a (s,Crossing.disk 0) = S.insert (p x) := by
    rw [hb,evaluate,hx,dz]
    change t (f.map (LowerFramedMeridians.liftSide J.inside (x,zero (q+1)))) = _
    rw [f.face]
    exact hi _ _
  refine ⟨u,hu,?_,fun x => (N.g (x,0)).1,?_,sur⟩
  · intro s
    constructor
    · rintro ⟨y,hy,ey⟩
      have zy : y.2.val = 0 := hy.1
      rcases J.cover (asSurface s) with ⟨x,hx⟩|⟨x,hx⟩
      · rw [hb,evaluate,← hx,dz] at ey
        change S.insert y = t (f.map (LowerFramedMeridians.liftSide J.outside (x,zero (q+1)))) at ey
        rw [f.old,LowerFramedMeridians.liftSide,ho] at ey
        obtain ⟨v,_,rfl⟩ := (S.meet _ _).mp ey.symm
        have h : ‖v.1.val‖ = 1 := v.1.property
        change v.1.val = 0 at zy
        simp [zy] at h
      · have eq := S.inserted.injective (ey.trans (image s x hx.symm))
        rw [eq,co] at zy
        apply asSurface.injective
        rw [center,← hx]
        exact congrArg J.inside (Subtype.ext ((unique _).mp zy))
    · rintro rfl
      rw [image _ _ center]
      let o : disk 2 := diskModel.symm ⟨0,by simp⟩
      have eq : (p o).2.val = 0 := (co o).trans ((unique o.val).mpr rfl)
      exact ⟨p o,⟨eq,(p o).1.property⟩,rfl⟩
  · filter_upwards [loc] with x hx
    obtain ⟨z,hz,rfl⟩ := hx
    exact ⟨p z,(image _ z hz).symm,(co z).symm⟩


end
theorem meridian (hd : 5 ≤ d) {a : Framing L 2 (d+1-2)} (S : Step F G a)
    {e : C(disk 2,L.X)} {r : HandleData.Sphere (d+1-2)} (R : RoundFoot a r e) :
    ∃ H : Meridian S e r, ∀ y ∈ range H.b.a ∪ range H.motion,
      G.map y ∈ range S.glue.block ∪ range (S.glue.old ∘ F.map ∘ R.chart) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hm
  subst d
  let q := m+5+1-2
  let P := oneStep S
  let lo : Fin 1 ≃ {v // v ∈ P.marks} :=
    { toFun := fun _ => ⟨(a,S.glue.block),List.mem_singleton_self _⟩
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun v => Subtype.ext (List.mem_singleton.mp v.property).symm }
  let B := fun _ : Fin 1 => QuadraticTransport.exchanged S.endMap
  have dis : Pairwise (fun _ _ : Fin 1 => Disjoint (range R.chart) (range R.chart)) :=
    fun i j h => (h (Subsingleton.elim i j)).elim
  let Ts := fun i : Fin 1 => Classical.choice (tubes P lo (fun _ => r) (fun _ => e) (fun _ => R) dis B
    (fun _ z => S.newEnd z) i)
  let T := Ts 0
  have ti : Function.Injective T.t := by
    intro x y h
    have same := simultaneous P lo (fun _ => r) (fun _ => e) (fun _ => R) dis
      Ts
    exact congrArg Prod.snd (same (a₁ := (0,x)) (a₂ := (0,y)) h)
  let := LowerFramedMeridians.surfaceCompact
  let := compactD (q-1)
  have : T2Space M.X := M.smooth.topologicalManifold.hausdorff
  have emb := (T.t.continuous.isClosedEmbedding ti).isEmbedding
  have ho (x z) : T.t (T.J.outside x,z) = S.endMap.keep (kept R x z) := by
    apply (faceEmbedding G).injective
    exact (T.old x z).trans (S.oldEnd (kept R x z)).symm
  have hi (x z) : T.t (T.J.inside x,z) = S.endMap.insert (pole R z,diskModel x) := by
    apply (faceEmbedding G).injective
    exact (T.face x z).trans (S.newEnd (pole R z,diskModel x)).symm
  obtain ⟨compatible⟩ := LowerFramedMeridians.Local.compatible (J := T.J) R S.endMap T.t ho hi
  obtain ⟨g,N,hn,hg⟩ := smoothCorrection T.caps compatible emb
  have : T2Space (Surface 2) := asSurface.symm.isEmbedding.t2Space
  let b : Framing M 3 (m+5-2) := ⟨by omega,fun p => T.t (g.map (asSurface p.1,p.2)),
    emb.comp ((g.map.continuous.isClosedEmbedding g.inj).isEmbedding.comp
      (asSurface.prodCongr (Homeomorph.refl _)).isEmbedding),hg⟩
  obtain ⟨h,h0,h1⟩ := motion T.caps g
  let J : MatrixPairedTrace.Link.Double 2 :=
    ⟨T.J.outside,T.J.inside,T.J.left,T.J.right,T.J.cover,T.J.meet⟩
  have support (p : CylinderDisk q) : G.map (T.t p) ∈
      range S.glue.block ∪ range (S.glue.old ∘ F.map ∘ R.chart) := by
    obtain ⟨x,z⟩ := p
    rcases T.J.cover x with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact Or.inr ⟨(radius z • u.val,lateral z),(T.old u z).symm⟩
    · exact Or.inl ⟨(diskModel u,SHemisphere.edge (pole R z)),(T.face u z).symm⟩
  refine ⟨⟨J,⟨fun x => T.t (x,zero q),by fun_prop⟩,b,
    fun _ => meridianCrossing (q := m+3) R S.endMap T.caps T.t ho hi g N hn b rfl,T.t.comp h,?_,?_,?_,?_⟩,?_⟩
  · exact fun x => congrArg T.t (h0 x)
  · exact fun x => congrArg T.t (h1 x)
  · intro x
    exact (T.old x (zero q)).trans (by rw [outerZero]; rfl)
  · intro x
    exact (T.face x (zero q)).trans (by rw [poleZero]; rfl)
  · rintro y (⟨w,rfl⟩ | ⟨w,rfl⟩)
    · exact support (g.map (asSurface w.1,w.2))
    · exact support (h w)

theorem localPairOver {C : Cobordism L N} (hd : 5 ≤ d) (T : TwoLayer C 2)
    (i : Fin n ≃ {m // m ∈ T.lower.marks}) {O : Set T.middle.X}
    (op : IsOpen O) (ne : O.Nonempty)
    (above : ∀ y ∈ O, ∃ x ∈ exterior T.lower.marks,
      T.lower.outgoing.map y = T.lower.beforeStrip (T.initial.outgoing.map x)) :
    ∃ P : LocalPair T i, range P.roundFoot.chart ⊆ O ∧
      ∀ y ∈ range P.link.b.a ∪ range P.link.motion,
        P.D.outgoing.map y ∈ range P.S.glue.block ∪
          range (P.S.glue.old ∘ T.lower.outgoing.map ∘ P.roundFoot.chart) := by
  obtain ⟨I,cp,bot,sep,cov⟩ := cutBody T.lower T.lowerBase
  let A : Cobordism L T.middle := ⟨T.lower.cut,cp,I,T.lower.outgoing,sep,cov⟩
  obtain ⟨a,b,r,e,R,ap,tr,sub,old⟩ := roundOver hd T.lower.dim T.lower.handles op ne above
  have : NeZero (d+1-2) := ⟨by omega⟩
  obtain ⟨s⟩ := Cancellation.StepCompare.RimAlignment.rimPoint (k := 2)
  obtain ⟨M,D,S,ms,P,j,low,last,prev⟩ :=
    extendBatch (D := A) T.lower.handles i a b ap tr (rim (s,r))
  obtain ⟨K,sup⟩ := meridian hd S R
  obtain ⟨B,Z,U,up⟩ := attachStep D K.b
  refine ⟨⟨I,cp,bot,sep,cov,M,D,b,S,low,ms,P,j,congrArg Prod.snd last,
    prev,e,r,R,K,?_,?_,B,Z,U,up⟩,sub,sup⟩
  · intro x
    rw [R.diskEq]
    obtain ⟨y,_,hy⟩ := old (x.val,0)
    exact ⟨_,hy.symm⟩
  · rintro y hy m hm ⟨p,hp⟩
    rcases sup y hy with ⟨v,hv⟩ | ⟨z,hz⟩
    · obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp (hp.trans hv.symm)
      exact blockMissesFoot T.lower.handles m hm a (ap m hm) w p
        ((congrFun tr w).symm.trans hw)
    · obtain ⟨x,hx,he⟩ := old z
      have h : T.lower.beforeStrip (T.initial.outgoing.map x) = m.2 p :=
        he.symm.trans (S.glue.oldEmb.injective (hz.trans hp.symm))
      obtain ⟨w,hw,_⟩ := (batchMeet T.lower.handles m hm _ _).mp h
      exact hx m hm ⟨w,(faceEmbedding T.initial.outgoing).injective hw⟩


theorem localPair {C : Cobordism L N} (hd : 5 ≤ d) (T : TwoLayer C 2)
    (hl : Nonempty L.X) (i : Fin n ≃ {m // m ∈ T.lower.marks}) :
    Nonempty (LocalPair T i) := by
  obtain ⟨I,cp,bot,sep,cov⟩ := cutBody T.lower T.lowerBase
  let A : Cobordism L T.middle := ⟨T.lower.cut,cp,I,T.lower.outgoing,sep,cov⟩
  have ne : Nonempty T.initialLevel.X := by
    obtain ⟨v,_⟩ := T.cylinder.top ▸
      (show T.cylinder.j (hl.some,1) ∈ range (fun x => T.cylinder.j (x,1)) from mem_range_self hl.some)
    exact ⟨v⟩
  obtain ⟨a,b,r,e,R,ap,tr,old⟩ := roundInBatch hd T.lower.dim T.lower.handles ne
  have : NeZero (d+1-2) := ⟨by omega⟩
  obtain ⟨s⟩ := Cancellation.StepCompare.RimAlignment.rimPoint (k := 2)
  obtain ⟨M,D,S,ms,P,j,low,last,prev⟩ :=
    extendBatch (D := A) T.lower.handles i a b ap tr (rim (s,r))
  obtain ⟨K,sup⟩ := meridian hd S R
  obtain ⟨B,Z,U,up⟩ := attachStep D K.b
  refine ⟨I,cp,bot,sep,cov,M,D,b,S,low,ms,P,j,congrArg Prod.snd last,
    prev,e,r,R,K,?_,?_,B,Z,U,up⟩
  · intro x
    rw [R.diskEq]
    obtain ⟨y,_,hy⟩ := old (x.val,0)
    exact ⟨_,hy.symm⟩
  · rintro y hy m hm ⟨p,hp⟩
    rcases sup y hy with ⟨v,hv⟩ | ⟨z,hz⟩
    · obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp (hp.trans hv.symm)
      exact blockMissesFoot T.lower.handles m hm a (ap m hm) w p
        ((congrFun tr w).symm.trans hw)
    · obtain ⟨x,hx,he⟩ := old z
      have h : T.lower.beforeStrip (T.initial.outgoing.map x) = m.2 p :=
        he.symm.trans (S.glue.oldEmb.injective (hz.trans hp.symm))
      obtain ⟨w,hw,_⟩ := (batchMeet T.lower.handles m hm _ _).mp h
      exact hx m hm ⟨w,(faceEmbedding T.initial.outgoing).injective hw⟩


variable {C : Cobordism L N} {T : TwoLayer C 2} {i : Fin n ≃ {m // m ∈ T.lower.marks}}


def LocalPair.cutBody (P : LocalPair T i) : Cobordism L T.middle :=
  ⟨T.lower.cut,P.compact,P.bottom,T.lower.outgoing,P.sep,P.cov⟩

theorem LocalPair.cancel (hd : 5 ≤ d) (P : LocalPair T i) (c : Collared P.cutBody) :
    ∃ (G : P.top.W.X → T.lower.cut.X) (g : P.topLevel.X → T.middle.X),
      IsDiffeomorphism P.top.W.smooth T.lower.cut.smooth G ∧
      IsDiffeomorphism P.topLevel.smooth T.middle.smooth g ∧
      G ∘ P.top.outgoing.map = T.lower.outgoing.map ∘ g ∧
      SingleCrossing.CarriesFeet P.topLevel T.middle g ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ x (s : Ico (0:ℝ) c.left.width), s.val < ε →
        G (P.U.glue.old (P.S.glue.old (c.left.j (x,s)))) = c.left.j (x,s) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hm
  subst d
  exact SingleCrossing.cancel (C := P.cutBody) (D := P.D) (E := P.top) (q := m+3)
    c P.S P.U P.base P.upperBase (P.link.cross rfl)

open private JointTopology.Surgery.emptyBatch JointTopology.Surgery.absorbLayer
  JointTopology.Surgery.outIff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
open ReorderData.Lower (diffeoProduct composeDiffeo retargetStep)

/-- A relative diffeomorphism also transports a final attachment when
the parametrizations of the outgoing faces differ. -/
theorem carryLast {A B : HandleData.Closed.{0} d} {D : Cobordism A B}
    {C : Cobordism A N} {a : Framing L k q} (S : Step F D.outgoing a)
    {g : D.W.X → C.W.X} (hg : IsDiffeomorphism D.W.smooth C.W.smooth g)
    (base : g ∘ D.incoming.map = C.incoming.map) :
    ∃ U : Step F C.outgoing a, U.glue.old = g ∘ S.glue.old := by
  obtain ⟨op,sur⟩ := diffeoProduct (Y := D.W) (Z := C.W) hg
  have ran : range C.outgoing.map = range (g ∘ D.outgoing.map) := by
    ext y
    obtain ⟨x,rfl⟩ := sur y
    rw [range_comp,op.1.injective.mem_set_image,JointTopology.Surgery.outIff,
      JointTopology.Surgery.outIff,ReorderData.Lower.regularBoundary
        (ReorderData.Lower.regularDiffeo (W := D.W) (Y := C.W) hg x),
      ← base,range_comp,op.1.injective.mem_set_image]
  obtain ⟨e,he,se,ee⟩ := startPatch (F := D.outgoing) (G := C.outgoing) hg ran
  have mem (x) : (g ∘ D.outgoing.map) x ∈ range C.outgoing.map :=
    ⟨_,congrFun ee x⟩
  obtain ⟨J,hJ,_,_⟩ := completeFace C.incoming (A := B) (g ∘ D.outgoing.map)
    (op.1.isEmbedding.comp (faceEmbedding D.outgoing))
    (fun x => ((JointTopology.Surgery.outIff C _).mp (mem x)).1)
    (fun x n s p z hz => (CollarMotion.facePlots D.outgoing x n s p z hz).trans
      (op.2 _ n s (D.outgoing.map ∘ p) z rfl))
    (fun x => ((JointTopology.Surgery.outIff C _).mp (mem x)).2)
    (fun y h hy => ran ▸ (JointTopology.Surgery.outIff C y).mpr ⟨h,hy⟩)
  obtain ⟨T,old,_,_⟩ := retargetStep (J := J) S hg hJ.symm
  let R := T.endMap
  have quot : IsQuotientMap (Sum.elim (e ∘ R.keep) (e ∘ R.insert)) := by
    rw [show Sum.elim (e ∘ R.keep) (e ∘ R.insert) = e ∘ Sum.elim R.keep R.insert by
      funext z; cases z <;> rfl]
    exact (he.1.isOpenMap.isQuotientMap he.1.continuous se).comp R.quotientMap
  have oi : openProduct (charts B.smooth) (charts B.smooth) id :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨Q,hk,hi⟩ := replacementFromPatch (a := a) R (e ∘ R.keep) (e ∘ R.insert)
    (he.1.isEmbedding.comp R.kept) (he.1.isEmbedding.comp R.inserted)
    (fun x n s p z hz => (R.keepSmooth x n s p z hz).trans (he.2 _ n s (R.keep ∘ p) z rfl))
    (fun x p => he.1.injective.eq_iff.trans (R.meet x p)) quot oi he (fun p => ⟨_,rfl,rfl⟩)
  have eq := ee.trans hJ.symm
  refine ⟨⟨T.glue,Q,?_,?_⟩,old⟩
  · intro x
    rw [hk]; exact (congrFun eq _).trans (T.oldEnd x)
  · intro x
    rw [hi]; exact (congrFun eq _).trans (T.newEnd x)


theorem LocalPair.relative (hd : 5 ≤ d) (P : LocalPair T i) :
    ∃ g, IsDiffeomorphism P.top.W.smooth T.lower.cut.smooth g ∧
      g ∘ P.top.incoming.map = P.bottom.map := by
  obtain ⟨l,r,_⟩ := DCollar.disjoint P.bottom T.lower.outgoing P.sep
  obtain ⟨g,_,hg,_,_,_,_,pos,eq⟩ := P.cancel hd ⟨l,r⟩
  refine ⟨g,hg,funext fun x => ?_⟩
  have h := eq x ⟨0,le_rfl,l.pos⟩ pos
  change g (P.U.glue.old (P.S.glue.old (l.j (x,_)))) = l.j (x,_) at h
  have e : P.S.glue.old (P.bottom.map x) = P.D.incoming.map x := congrFun P.base x
  have u : P.U.glue.old (P.D.incoming.map x) = P.top.incoming.map x := congrFun P.upperBase x
  rw [l.base,e,u] at h
  exact h

theorem LocalPair.restore (hd : 5 ≤ d) (P : LocalPair T i) :
    ∃ U : Step P.D.outgoing T.intermediate.outgoing P.link.b,
      U.glue.old ∘ P.D.incoming.map = T.intermediate.incoming.map := by
  obtain ⟨g,hg,bg⟩ := P.relative hd
  obtain ⟨f,hf,_,bf⟩ := JointTopology.Surgery.absorbLayer
    (I := T.initial) (C := T.intermediate) T.lower T.lowerBase
  have fg := composeDiffeo (W := P.top.W) (Y := T.lower.cut) (Z := T.intermediate.W) hg hf
  have ba : (f ∘ g) ∘ P.top.incoming.map = T.intermediate.incoming.map := by
    rw [Function.comp_assoc,bg,P.bottomMap,← Function.comp_assoc f,bf]
  obtain ⟨U,old⟩ := carryLast (D := P.top) (C := T.intermediate) P.U fg ba
  exact ⟨U,by rw [old,Function.comp_assoc _ P.U.glue.old,P.upperBase,ba]⟩


/-- The part of the restoration equation needed on the old upper walls. -/
def LocalPair.agrees (P : LocalPair T i)
    (U : Step P.D.outgoing T.intermediate.outgoing P.link.b) : Prop :=
  ∀ m ∈ T.upper.marks, ∀ z,
    T.intermediate.outgoing.map (m.1.a z) =
      U.glue.old (P.S.glue.old (T.lower.outgoing.map (m.1.a z)))

theorem localizedFeet (hd : 5 ≤ d) (T : TwoLayer C 2)
    (i : Fin n ≃ {m // m ∈ T.lower.marks}) (O : Set T.middle.X)
    (op : IsOpen O) (ne : O.Nonempty)
    (away : ∀ m ∈ T.upper.marks, Disjoint O (range m.1.a))
    (above : ∀ y ∈ O, ∃ x ∈ exterior T.lower.marks,
      T.lower.outgoing.map y = T.lower.beforeStrip (T.initial.outgoing.map x)) :
    ∃ P : LocalPair T i, range P.roundFoot.chart ⊆ O ∧
      (∀ y ∈ range P.link.b.a ∪ range P.link.motion,
        P.D.outgoing.map y ∈ range P.S.glue.block ∪
          range (P.S.glue.old ∘ T.lower.outgoing.map ∘ P.roundFoot.chart)) ∧
      ∀ U : Step P.D.outgoing T.intermediate.outgoing P.link.b,
        U.glue.old ∘ P.D.incoming.map = T.intermediate.incoming.map →
        P.agrees U → Nonempty (LiftedFeet P) := by
  classical
  obtain ⟨P,sub,sup⟩ := localPairOver hd T i op ne above
  refine ⟨P,sub,sup,?_⟩
  intro U base agrees
  let u := oldOpen P.S.endMap
  have foot : range P.foot.a ⊆ O := by
    rintro _ ⟨z,rfl⟩
    rw [P.roundFoot.wallEq]
    exact sub (mem_range_self _)
  let φ := fun a : Framing T.middle 3 (d-2) =>
    if h : range a.a ⊆ u.src then pushFraming a u.smooth h else P.link.b
  have eq (m) (hm : m ∈ T.upper.marks) (z) :
      P.D.outgoing.map ((φ m.1).a z) = P.S.glue.old (T.lower.outgoing.map (m.1.a z)) := by
    have h : range m.1.a ⊆ u.src := fun _ hy hx => Set.disjoint_left.mp (away m hm) (foot hx) hy
    dsimp only [φ]
    rw [dite_eq_left h]
    exact oldCoords P.S ⟨_,h (mem_range_self z)⟩
  refine ⟨U,base,φ,?_,?_⟩
  · intro m hm
    constructor
    · funext z
      exact (agrees m hm z).trans (congrArg U.glue.old (eq m hm z).symm)
    · apply Set.disjoint_left.mpr
      rintro _ ⟨z,rfl⟩ hy
      have h := sup _ (Or.inl hy)
      rw [eq m hm z] at h
      apply Set.disjoint_left.mp (away m hm) _ (mem_range_self z)
      rcases h with ⟨v,hv⟩ | ⟨x,hx⟩
      · obtain ⟨w,hw,_⟩ := (P.S.glue.meet _ _).mp hv.symm
        exact foot ⟨w,(faceEmbedding T.lower.outgoing).injective hw⟩
      · exact sub ⟨x,(faceEmbedding T.lower.outgoing).injective (P.S.glue.oldEmb.injective hx)⟩
  · intro m hm
    let c : Surface 2 × unitInterval → Wall 3 (d-2) :=
      fun x => (⟨x.1.val.val,x.1.property⟩,⟨0,by simp⟩)
    have hc : Continuous c :=
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk continuous_const
    exact ⟨⟨fun x => P.D.outgoing.map ((φ m.1).a (c x)),
      (faceEmbedding P.D.outgoing).continuous.comp ((φ m.1).emb.continuous.comp hc)⟩,
      fun x => eq m hm _,fun _ => rfl⟩


theorem LocalPair.restoreOnWalls (P : LocalPair T i)
    (g : P.top.W.X → T.lower.cut.X)
    (hg : IsDiffeomorphism P.top.W.smooth T.lower.cut.smooth g)
    (bg : g ∘ P.top.incoming.map = P.bottom.map)
    (fix : ∀ m ∈ T.upper.marks, ∀ z,
      g (P.U.glue.old (P.S.glue.old (T.lower.outgoing.map (m.1.a z)))) =
        T.lower.outgoing.map (m.1.a z)) :
    ∃ U : Step P.D.outgoing T.intermediate.outgoing P.link.b,
      U.glue.old ∘ P.D.incoming.map = T.intermediate.incoming.map ∧ P.agrees U := by
  obtain ⟨f,hf,tf,bf⟩ := JointTopology.Surgery.absorbLayer
    (I := T.initial) (C := T.intermediate) T.lower T.lowerBase
  have fg := composeDiffeo (W := P.top.W) (Y := T.lower.cut) (Z := T.intermediate.W) hg hf
  have ba : (f ∘ g) ∘ P.top.incoming.map = T.intermediate.incoming.map := by
    rw [Function.comp_assoc,bg,P.bottomMap,← Function.comp_assoc f,bf]
  obtain ⟨U,old⟩ := carryLast (D := P.top) (C := T.intermediate) P.U fg ba
  refine ⟨U,by rw [old,Function.comp_assoc _ P.U.glue.old,P.upperBase,ba],?_⟩
  intro m hm z
  rw [old,Function.comp_apply,Function.comp_apply,fix m hm z]
  exact (congrFun tf _).symm

theorem insertEmpty (hd : 5 ≤ d) (T : TwoLayer C 2) (hl : Nonempty L.X)
    (i : Fin n ≃ {m // m ∈ T.lower.marks}) (empty : T.upper.marks = []) :
    ∃ P : LocalPair T i, Nonempty (LiftedFeet P) := by
  obtain ⟨P⟩ := localPair hd T hl i
  obtain ⟨U,base⟩ := P.restore hd
  exact ⟨P,⟨U,base,fun _ => P.link.b,by simp [empty],by simp [empty]⟩⟩

end IndexGeometry.TOP08.MarkedStabilization

namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData LayerData Set MarkedStabilization

/-- Sufficient relative form of cancellation for a pair supported in a chart. -/
def exteriorCancellation : Prop :=
  ∀ {d : ℕ} {A L M N : HandleData.Closed.{0} d}, 5 ≤ d →
    ∀ {B : Cobordism A L} {D : Cobordism A M} {E : Cobordism A N}
      {a : Framing L 2 (d+1-2)} (S : Step B.outgoing D.outgoing a)
      {b : Framing M 3 (d-2)} (U : Step D.outgoing E.outgoing b),
      S.glue.old ∘ B.incoming.map = D.incoming.map →
      U.glue.old ∘ D.incoming.map = E.incoming.map →
      (∀ h : d+1-2 = d-2+1, crosses S.endMap b h) →
      ∀ K : Set L.X, IsCompact K → Disjoint K (range a.a) →
      Disjoint ((S.glue.old ∘ B.outgoing.map) '' K) (range (D.outgoing.map ∘ b.a)) →
      ∃ g, IsDiffeomorphism E.W.smooth B.W.smooth g ∧
        g ∘ E.incoming.map = B.incoming.map ∧
        ∀ y ∈ K, g (U.glue.old (S.glue.old (B.outgoing.map y))) = B.outgoing.map y

theorem insertOfExterior (cancel : exteriorCancellation) : insertType := by
  intro d L N C hd T _ n i O op ne away above
  obtain ⟨P,sub,sup,build⟩ := localizedFeet hd T i O op ne away above
  let := T.middle.closed.1
  have foot : Disjoint Oᶜ (range P.foot.a) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨z,rfl⟩
    apply hy
    rw [P.roundFoot.wallEq]
    exact sub (mem_range_self _)
  have miss : Disjoint ((P.S.glue.old ∘ T.lower.outgoing.map) '' Oᶜ)
      (range (P.D.outgoing.map ∘ P.link.b.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    have h := sup (P.link.b.a z) (Or.inl (mem_range_self z))
    change P.D.outgoing.map (P.link.b.a z) = P.S.glue.old (T.lower.outgoing.map y) at hz
    rw [hz] at h
    rcases h with ⟨v,hv⟩ | ⟨x,hx⟩
    · obtain ⟨w,hw,_⟩ := (P.S.glue.meet _ _).mp hv.symm
      exact Set.disjoint_left.mp foot hy
        ⟨w,(LowerFramedMeridians.faceEmbedding T.lower.outgoing).injective hw⟩
    · exact hy (sub ⟨x,(LowerFramedMeridians.faceEmbedding T.lower.outgoing).injective
        (P.S.glue.oldEmb.injective hx)⟩)
  obtain ⟨g,hg,bg,fix⟩ := cancel hd (B := P.cutBody) (D := P.D) (E := P.top)
    P.S P.U P.base P.upperBase P.link.cross Oᶜ op.isClosed_compl.isCompact foot miss
  obtain ⟨U,base,agree⟩ := P.restoreOnWalls g hg bg fun m hm z =>
    fix _ (fun h => Set.disjoint_left.mp (away m hm) h (mem_range_self z))
  exact ⟨P,build U base agree⟩

end IndexGeometry.TOP08.LocalizedPairInsertion

namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData Cancellation FlowCollar SignedModel Set Filter Topology
open CancelData (Width)
open SignedChart (Frame)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M P : HandleData.Closed.{0} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P}
    {a : Framing L k (q+1)} {N : Framing M (k+1) q}
    {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}

/-- The second rounding can be chosen after the first comparison. -/
def thinner (p : Prepared S.endMap N) (w : Width) (hw : w.val ≤ p.w'.val) :
    Prepared S.endMap N :=
  { p with w' := w, thin := hw.trans_lt p.thin, labelRoom := by linarith [p.labelRoom] }

variable (m : SignedModel S p) (w : Width) (hw : w.val ≤ p.w'.val)
include hw in
lemma smallerPatch :
    LocalField.patch (k := k) (q := q) p.w w p.δ ⊆ LocalField.patch p.w p.w' p.δ := by
  rintro x ⟨hx,h|⟨hy,hz⟩⟩
  · exact ⟨hx,.inl h⟩
  exact ⟨hx,.inr ⟨hy,(neg_le_neg hw).trans hz⟩⟩

def smallerFrame : Frame m.S₀ m.D₁ m.h (thinner p w hw) where
  decode := m.atlas.decode
  e := m.atlas.e
  valid := m.atlas.valid
  covers := m.atlas.covers
  main := m.atlas.main
  i := m.i
  chosen := m.main
  same := m.atlas.same
  height := m.atlas.height
  first := m.first
  flat := m.flat
  patch := (smallerPatch w hw).trans m.patch
  U := m.atlas.U
  opened := m.atlas.opened
  contains := (smallerPatch w hw).trans m.atlas.contains
  apart := fun j x hx hy => m.atlas.apart m.i j x hx hy m.main
  vertical := m.atlas.vertical

def smallerModel : SignedModel S (thinner p w hw) where
  Z := m.Z
  S₀ := m.S₀
  h := m.h
  D₁ := m.D₁
  D₂ := (smallerFrame m w hw).enlarged
  sub := subset_union_left
  below_eq := (smallerFrame m w hw).lower
  atlas := (smallerFrame m w hw).atlas
  compact := (smallerFrame m w hw).compact (by
    have eq : CollarExit.added m.D₁ m.h = CollarExit.added m.D₂ m.h ∩ m.D₁ :=
      Set.ext fun _ => ⟨fun h => ⟨⟨m.sub h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
    rw [eq]
    exact m.compact.inter_right m.closed_first)
  R₁ := m.R₁
  ground := m.ground
  outgoing := m.outgoing
  incoming := m.incoming
  embedding := m.embedding
  flat := m.flat
  i := m.i
  main := m.main
  first := m.first
  diff := (smallerFrame m w hw).onlyMain
  patch := (smallerFrame m w hw).patch
  slices := (smallerFrame m w hw).slices
  wall := m.wall

/-- Bound the two normal coordinates away from their simultaneous zero
on the part of a compact set seen in the first side of the rim chart. -/
theorem rimClearance [SmoothChoice p] (W : Window m) {K : Set D.W.X}
    (cp : IsCompact K) (miss : Disjoint K (range (D.outgoing.map ∘ N.a))) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ supportBox p W.η, m.rimPatch.put v ∈ m.D₁ →
      m.R₁.upper.put (m.rimPatch.put v) ∈ K → r ≤ max |v.2.2.1| |v.2.2.2| := by
  let := D.W.smooth.topologicalManifold.hausdorff
  let B := supportBox p W.η ∩ {v : NormalRay.Pair k q | 0 ≤ v.2.2.1}
  have cb : IsCompact B := (compact_box p W.η).inter_right
    (isClosed_le continuous_const continuous_snd.snd.fst)
  have hv : B ⊆ m.rimPatch.V := inter_subset_left.trans W.fits
  have hm : MapsTo m.rimPatch.put B m.D₁ := fun _ h => (m.first_normal (hv h)).mpr h.2
  let J := B ∩ (m.R₁.upper.put ∘ m.rimPatch.put) ⁻¹' K
  have cj : IsCompact J := by
    let := isCompact_iff_compactSpace.mp cb
    have ct := (m.R₁.upper.cont.comp (m.rimPatch.inv.mono hv) hm).domRestrict
    have hc := (cp.isClosed.preimage ct).isCompact.image continuous_subtype_val
    convert hc using 1
    ext v
    exact ⟨fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩,by rintro ⟨u,hu,rfl⟩; exact ⟨u.property,hu⟩⟩
  let f := fun v : NormalRay.Pair k q => max |v.2.2.1| |v.2.2.2|
  have pos (v) (h : v ∈ J) : 0 < f v := by
    by_contra! h0
    obtain ⟨h1,h2⟩ := max_le_iff.mp h0
    have hu := m.rimPatch.back (hv h.1)
    have mem : m.rimPatch.put v ∈ range m.block := by
      rw [m.block_range _ hu.1]
      refine ⟨hu.2.1.le,?_⟩
      change (m.rimPatch.read (m.rimPatch.put v)).2.2.1 ≤ 0 ∧
        0 ≤ (m.rimPatch.read (m.rimPatch.put v)).2.2.2
      rw [m.rimPatch.right (hv h.1)]
      exact ⟨(le_abs_self _).trans h1,neg_nonpos.mp ((neg_le_abs _).trans h2)⟩
    obtain ⟨z,hz⟩ := mem
    obtain ⟨u,he,_⟩ := (m.sharp_meet _ z).mp ⟨_,hm h.1,rfl,hz.symm⟩
    exact disjoint_left.mp miss h.2 ⟨u,he⟩
  have sub (v) (h : v ∈ supportBox p W.η) (h' : m.rimPatch.put v ∈ m.D₁)
      (h'' : m.R₁.upper.put (m.rimPatch.put v) ∈ K) : v ∈ J :=
    ⟨⟨h,(m.first_normal (W.fits h)).mp h'⟩,h''⟩
  by_cases ne : J.Nonempty
  · obtain ⟨v,hv,lo⟩ := cj.exists_isMinOn ne (show Continuous f by unfold f; fun_prop).continuousOn
    exact ⟨_,pos v hv,fun y h h' h'' => lo (sub y h h' h'')⟩
  exact ⟨1,one_pos,fun y h h' h'' => (ne ⟨y,sub y h h' h''⟩).elim⟩

theorem installAway (c : Collared C) (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {K : Set D.W.X} (cp : IsCompact K) (miss : Disjoint K (range (D.outgoing.map ∘ N.a))) :
    ∃ (P : HandleData.Closed.{0} d) (E : Cobordism A P) (T : Step D.outgoing E.outgoing N)
      (w : Width) (hw : w.val ≤ p.w'.val) (I : Enlarged (smallerModel m w hw) E),
        T.glue.old ∘ D.incoming.map = E.incoming.map ∧ EqOn T.glue.old I.j K := by
  obtain ⟨B⟩ := chooseSmooth smoothBalls c hS p
  let : SmoothChoice p := B
  obtain ⟨W⟩ := m.window
  obtain ⟨r,hr,lo⟩ := rimClearance m W cp miss
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hr (lt_min W.pos p.w'.property))
  obtain ⟨tr,te,tw⟩ := (lt_min_iff.mp ht').imp_right lt_min_iff.mp
  let w : Width := ⟨t,ht⟩
  have hw : w.val ≤ p.w'.val := tw.le
  let p' := thinner p w hw
  let m' := smallerModel m w hw
  let : SmoothChoice p' := ⟨B.ball,B.U,B.W,B.same,B.openU,B.openW,B.memU,B.memW,B.forward,B.backward⟩
  obtain ⟨W'⟩ := m'.window
  obtain ⟨P,E,⟨I⟩⟩ := enlargeBody c S hS p' m'
  obtain ⟨T,eq⟩ := completeStep (W'.marked I hS)
  refine ⟨P,E,T,w,hw,I,?_,?_⟩
  · rw [eq,← I.incoming]
    exact funext fun x => (m'.installed_incoming I W'.pos W'.fits hS x).eq_of_nhds.symm
  rw [eq]
  intro x hx
  change (W'.pushed I).old x = I.j x
  by_cases h : x ∈ range m'.footChart
  · obtain ⟨z,rfl⟩ := h
    refine (W'.old_fixed I z ?_).trans (I.agree _ z.property).symm
    rintro ⟨v,hv,he⟩
    obtain ⟨ha,hb,l,u,l',u'⟩ := hv
    have short : W'.η < t := W'.short
    have sub : v ∈ supportBox p W.η :=
      ⟨ha,hb,(neg_le_neg hw).trans l,u.trans (short.trans te).le,
        (neg_le_neg hw).trans l',u'.trans (short.trans te).le⟩
    change m.rimPatch.put v = z.val at he
    have hit := lo v sub (he.symm ▸ z.property) (by rw [he]; exact hx)
    exact hit.not_gt (max_lt ((abs_le.mpr ⟨l,u.trans short.le⟩).trans_lt tr)
      ((abs_le.mpr ⟨l',u'.trans short.le⟩).trans_lt tr))
  exact m'.moved_off I _ h


/-- If an original boundary point is still on the boundary after
enlargement then its forward exit time is zero. -/
theorem absorbFixed (I : Enlarged m E)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ g, IsDiffeomorphism E.W.smooth C.W.smooth g ∧
      g ∘ E.incoming.map = C.incoming.map ∧
      ∀ y : L.X, I.j (m.R₁.old (C.outgoing.map y)) ∈ boundary E.W.smooth →
        g (I.j (m.R₁.old (C.outgoing.map y))) = C.outgoing.map y := by
  obtain ⟨B,V,en⟩ := m.atlas.enlargement (by linarith [p.cut,p.small])
    (by linarith [p.thin,p.w'.property]) m.compact
  obtain ⟨T⟩ := tubeExists en
  let R := I.toInclusion.realize
  let J := R.extension T
  have base (y : L.X) : J.inner.j y 0 = C.outgoing.map y :=
    (R.base_eq T y).trans (m.ground y)
  obtain ⟨f,ρ,⟨sf,g,sg,left,right⟩,eq,_,_,_,_,formula⟩ :=
    CollarExit.glue (n := d+1) L C.W E.W J
  refine ⟨g,⟨sg,f,sf,right,left⟩,funext fun x => ?_,?_⟩
  · have off : C.incoming.map x ∈ J.U := by
      intro hit
      obtain ⟨y,t,ht,e⟩ := R.oldCover T hit
      have hb : (R.inner T).j y t ∈ boundary C.W.smooth := e ▸ (C.incoming.incl x).property
      have et : t = 0 := ((R.inner T).face y t
        ⟨(Realization.half_lt T).trans_le ht.1,ht.2⟩).mp hb
      subst t
      exact disjoint_left.mp C.separate (mem_range_self x)
        ⟨y,Subtype.ext ((base y).symm.trans e.symm)⟩
    have h : f (C.incoming.map x) = E.incoming.map x := by
      rw [eq off]
      change I.j (m.R₁.old (C.incoming.map x)) = _
      rw [(m.incoming x).eq_of_nhds,show S.glue.old (C.incoming.map x) = D.incoming.map x from congrFun hS x]
      exact congrFun I.incoming x
    rw [Function.comp_apply,← h,left]
  intro y hy
  have ht : (0 : ℝ) ∈ Ioc (-J.d) 0 := ⟨neg_lt_zero.mpr J.pos,le_rfl⟩
  have he : I.j (m.R₁.old (C.outgoing.map y)) = J.full.j y 0 := by
    rw [← base]
    exact R.along T y 0 ht
  have hz : 0 = J.len y :=
    (J.full.face y 0 ⟨ht.1,J.nonneg y⟩).mp (he ▸ hy)
  have hf : f (C.outgoing.map y) = J.full.j y 0 := by
    rw [← base,(formula y).2 0 ht,← hz,zero_mul,add_zero]
  rw [he,← hf,left]

open ReorderData.Upper (oldOpen oldCoords)
open MarkedStabilization

/-- Restore a prepared second step directly onto the original body,
keeping every exterior point where the first comparison was marked. -/
theorem restorePrepared (c : Collared C)
    (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {K : Set L.X} (cp : IsCompact K) (off : Disjoint K (range a.a))
    (miss : Disjoint ((S.glue.old ∘ C.outgoing.map) '' K) (range (D.outgoing.map ∘ N.a)))
    (mark : ∀ y ∈ K, m.R₁.old (C.outgoing.map y) = S.glue.old (C.outgoing.map y)) :
    ∃ U : Step D.outgoing C.outgoing N, U.glue.old ∘ D.incoming.map = C.incoming.map ∧
      ∀ y ∈ K, U.glue.old (S.glue.old (C.outgoing.map y)) = C.outgoing.map y := by
  have ct := S.glue.oldEmb.continuous.comp (LowerFramedMeridians.faceEmbedding C.outgoing).continuous
  obtain ⟨P,E,T,w,hw,I,hT,fix⟩ := installAway m c hS (cp.image ct) miss
  obtain ⟨g,hg,bg,keep⟩ := absorbFixed (smallerModel m w hw) I hS
  obtain ⟨U,old⟩ := carryLast (D := E) (C := C) T hg bg
  refine ⟨U,by rw [old,Function.comp_assoc,hT,bg],?_⟩
  intro y hy
  have same : T.glue.old (S.glue.old (C.outgoing.map y)) =
      I.j (m.R₁.old (C.outgoing.map y)) := by
    rw [mark y hy]
    exact fix (mem_image_of_mem _ hy)
  rw [old,Function.comp_apply,same]
  apply keep y
  change I.j (m.R₁.old (C.outgoing.map y)) ∈ _
  rw [← same]
  let x : (oldOpen S.endMap).src := ⟨y,disjoint_left.mp off hy⟩
  have ex : D.outgoing.map ((oldOpen S.endMap).map x) = S.glue.old (C.outgoing.map y) :=
    oldCoords S x
  have ho : (oldOpen S.endMap).map x ∈ (oldOpen T.endMap).src := by
    rintro ⟨z,hz⟩
    exact disjoint_left.mp miss (mem_image_of_mem _ hy) ⟨z,(congrArg D.outgoing.map hz).trans ex⟩
  rw [← ex,← show E.outgoing.map ((oldOpen T.endMap).map ⟨_,ho⟩) =
    T.glue.old (D.outgoing.map ((oldOpen S.endMap).map x)) from oldCoords T ⟨_,ho⟩]
  exact (E.outgoing.incl _).property

end IndexGeometry.TOP08.LocalizedPairInsertion

namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData Cancellation FlowCollar SignedModel Set Filter Topology
open CancelData (Width)
open SignedChart (Frame)
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 3000000
variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M P : HandleData.Closed.{0} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P}
    {a : Framing L k (q+1)} {N : Framing M (k+1) q}
    {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}

section
open SignedChart PlaneChart Atlas Domain FramedFilling
open CancelData (Y)
variable {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {c : Collared C}

/-- Preserve the full zero-section formula when assembling the two regions. -/
theorem groundComparison (T : Comparison G c) (marked : T.Marked)
    (base : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ m : SignedModel S p, ∀ x, m.R₁.old (C.outgoing.map x) = T.put (zero G x) := by
  obtain ⟨H,F,g,R,ad,lift,g0,low,start,bound,cp⟩ := ambientLower G c.right
  obtain ⟨U,eq⟩ := T.upper ad
  have added : EqOn U.put T.put (CollarExit.added (first G) (height G)) :=
    fun _ hz => eq hz.1
  let r : Realization H (first G) (height G) L C.W D.W :=
    { ground := g
      lower := R
      upper := U
      old := T.extend
      inj := T.extend_inj
      lowerBoundary := bound
      upperBoundary := fun z h => (eq h) ▸ T.face z h
      unchanged := T.unchanged low eq
      cover := by rw [added.image_eq]; exact T.cover
      same := fun z hz => (T.same low hz).trans (eq hz.1).symm
      meet := fun z hz h => T.meet hz ((eq hz) ▸ h) }
  have fromChart (x : w.main) (h : G.chart x ∈ first G) :
      r.upper.put (F.lift x.val) = T.put (G.chart x) :=
    (congrArg U.put (lift x)).trans (eq h)
  have out := (added.mono (inter_subset_left (t := frontier (first G)))).image_eq.trans
    (T.outgoing base)
  have init : ∀ x, T.extend =ᶠ[𝓝 (C.incoming.map x)] S.glue.old := by
    intro x
    apply EventuallyEq.trans _ (T.fixed x)
    exact (T.opened.eventually_mem (T.away x)).mono fun _ h => T.at_old h
  have emb : IsOpenEmbedding ((first G).domRestrict U.put) := by
    convert T.embedding using 1
    exact funext fun x => eq x.property
  have patch (x : CancelData.Point k q) (hh : 0 ≤ x.2.1) (hy : Y x ≤ 3)
      (hz : ‖x.2.2‖ ≤ p.δ.val) : x ∈ w.main :=
    w.patchMain ⟨hh,.inr ⟨hy,(neg_nonpos.mpr p.w'.property.le).trans
      (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hz 2))⟩⟩
  refine ⟨SignedChart.assemble F r cp start out init emb ?_ ?_,?_⟩
  · intro x hz hy hh hl y ha
    let u : w.main := ⟨x,patch x (neg_nonpos.mp ((height_bound _ _ _).trans hh.le)) hy hz⟩
    exact (fromChart u ((first_chart G u).mpr hh.ge)).trans (marked.axis u hz hy hh hl y ha)
  · intro b hl hz
    let v := FramedFilling.flat p.T p.ρ b
    have hv : v ∈ range (FramedFilling.flat p.T p.ρ) := mem_range_self _
    rw [p.old.2.2.1] at hv
    let u : w.main := ⟨(v.1,0,v.2),patch _ le_rfl (by simpa only [Y,add_zero] using hv.2.1.le) hz⟩
    exact (fromChart u (.inl (height_chart G u).le)).trans (marked.disk b hl hz u rfl)
  · intro x
    change T.extend _ = _
    rw [← start x, g0]
    have h : height G (zero G x) = 0 := height_old G _
    exact T.same low ⟨.inl h.le,h.le⟩

end
section
open SignedChart PlaneChart Atlas Domain FramedFilling Radial
variable {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {c : Collared C} {e : Width}

/-- Width adjustment and assembly leave the presentation unchanged off the plane. -/
theorem groundPresentation (U : Presentation G c e) (le : e.val ≤ p.w.val)
    (base : S.glue.old ∘ C.incoming.map = D.incoming.map) :
    ∃ m : SignedModel S p, ∀ x ∉ range B.put,
      m.R₁.old (C.outgoing.map x) = U.put (zero G x) := by
  obtain ⟨r⟩ := RimCoordinates.reduce w e le
  let f := U.put ∘ r.globalMap G
  have img : f '' first G = collarBlock c U.push := by
    rw [← U.image,show f = U.put ∘ r.globalMap G from rfl,image_comp]
    congr 1
    ext z
    obtain ⟨t,rfl⟩ := (r.globalMap G).surjective z
    exact (r.globalMap G).injective.mem_set_image.trans (r.region_iff G t).symm
  have emb : IsOpenEmbedding ((first G).domRestrict f) :=
    U.product.1.comp (r.restrict G).isOpenEmbedding
  let T : Comparison G c := {
    put := f
    embedding := emb
    test := fun {n} s g z =>
      (r.test G).trans (U.product.2 _ n s (r.restrict G ∘ g) z rfl)
    face := FaceTest.first_face G (Y := D.W) emb
    V := Deep.outside c
    opened := Deep.opened c
    away := Deep.away c
    old := U.push.old
    inj := U.push.oldEmb.injective.injOn
    continuous := U.push.oldEmb.continuous.continuousOn
    smooth := U.smooth
    fixed := U.fixed
    oldCover := Deep.covers c
    newCover := by rw [img]; exact collarBlock_cover c U.push
    overlap := fun t h => (U.overlap t ((Deep.depth c t).mp h)).trans
      (congrArg U.put (Deep.fixed c r G t h).symm)
    separate := fun x _ h => (collarBlock_old c U.push x).mp (img ▸ h)
    outer := Deep.outer c base _ U.push.oldEmb U.fixed }
  have chart (x : w.main) : T.put (G.chart x) = U.put (G.chart (r.localMap x)) :=
    congrArg U.put (r.global_chart G x)
  have mark : T.Marked := by
    constructor
    · intro x hz hy hh hl y ha
      have small : ‖x.val.2.2‖ < 1/3 := hz.trans_lt (by linarith [p.δ.property.2])
      rw [chart]
      refine U.axis (r.localMap x) ?_ (r.inner x.val hy) ((r.face x.val).mp hh)
        ((r.longitude x.val).trans_le hl) y ((r.axial small y).mpr ha)
      exact (congrArg norm (r.label x.val small).1).trans_le hz
    · intro b hl hz x hx
      have tail : p.w.val ≤ |-x.val.2.1 - CancelData.P x.val| := by
        obtain ⟨i,hi,_⟩ := p.old.2.2.2
        apply le_trans _ (le_abs_self _)
        apply le_trans (b := p.σ) (by linarith [p.cut,p.w.property])
        rw [hx]
        simpa only [FramedFilling.flat,longitude,(hi b).2.2] using hl.le
      rw [chart,show r.localMap x = x from Subtype.ext (r.tail x.val tail)]
      exact U.disk b hl hz x hx
  obtain ⟨m,hm⟩ := groundComparison T mark base
  refine ⟨m,fun x hx => (hm x).trans (congrArg U.put (r.global_outside G ?_))⟩
  rintro ⟨y,hy⟩
  obtain ⟨v,hv,_⟩ := (G.meet _ _).mp hy.symm
  exact hx ⟨(w.pair v).1,congrArg Prod.fst hv⟩
end

end IndexGeometry.TOP08.LocalizedPairInsertion


namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData Cancellation SignedChart PlaneChart Atlas Seam
open Set Filter Topology SmoothManifolds Domain
open CancelData (Point Width H)
open scoped ContDiff
open private JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.extendHeight
  JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.half
  JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.globalize
  JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.plotChange
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCancelFirstWall

variable {d k q : ℕ} [NeZero k] [NeZero q] {A L M : HandleData.Closed.{0} d}
  {a : Framing L k (q+1)} {N : Framing M (k+1) q}
  {C : Cobordism A L} {D : Cobordism A M}
  {S : Step C.outgoing D.outgoing a} {p : Prepared S.endMap N}
  {B : PlaneChart p} {w : B.WidthChoice} {G : UnionSpace w.transition}
  {e : Width} {c : Collared C}

/-- The positive half of the repair has no effect on the entire closed lower side. -/
theorem relativeWall (R : Relative S p G c e) (h : WallRepair R) :
    ∃ P : Presentation G c e, EqOn P.put R.put {z | height G z ≤ 0} := by
  obtain ⟨ax,di,K,V,g,ck,flat,op,bnd,sub,inside,dg,maps,inj,fixed,neg,pos,
    stat,good,F,above,below,atK⟩ := h
  obtain ⟨t,dt,dt',small,side,fix,loc⟩ := JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.extendHeight Patching.extend_faces
    ck flat op sub dg inj fixed neg pos
  let W := tsupport (fun x => t x - x)
  have compact : IsCompact W :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_tsupport _,bnd.subset small⟩
  have free (x) (hx : x ∉ W) : t x = x :=
    Classical.byContradiction fun ne => hx (subset_tsupport _ (sub_ne_zero.mpr ne))
  have stay (x) (hx : x.2.1 = 0) : t x = x := by
    by_cases hx' : x ∈ W
    · exact fix _ (fixed x (small hx') hx)
    exact free x hx'
  let u := JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.half t side stay
  have up (x : Point k q) (hx : 0 < x.2.1) : u x = t x := by
    change (if x.2.1 ≤ 0 then x else t x) = _
    rw [ite_eq_right hx.not_ge]
  have down (x : Point k q) (hx : x.2.1 ≤ 0) : u x = x := by
    change (if x.2.1 ≤ 0 then x else t x) = _
    rw [ite_eq_left hx]
  have still (x) (hx : t x = x) : u x = x :=
    (le_or_gt x.2.1 0).elim (down x) fun h => (up x h).trans hx
  have room := small.trans (subset_closure.trans inside)
  obtain ⟨J,chart,out⟩ := JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.globalize G u compact (room.trans inter_subset_left)
    (fun x hx => still x (free x hx))
  have unchanged (x : w.main) (hx : u x.val = x.val) : J (G.chart x) = G.chart x := by
    obtain ⟨y,hy,ey⟩ := chart x
    exact hy.trans (congrArg G.chart (Subtype.ext (ey.trans hx)))
  have low (z) (hz : height G z ≤ 0) : J z = z := by
    by_cases hz' : z ∈ range G.chart
    · obtain ⟨x,rfl⟩ := hz'
      exact unchanged x (down _ ((height_chart G x).symm.trans_le hz))
    exact (out _ (fun h => hz' (image_subset_range _ _ h))).eq_of_nhds
  have outer (z) (hz : z ∉ region G e) : J z = z := by
    refine (out z ?_).eq_of_nhds
    rintro ⟨x,hx,rfl⟩
    exact hz ((region_chart G e x).mpr (room hx).2.le)
  have inv (z) : z ∈ region G e ↔ J z ∈ region G e := by
    by_cases h : J z ∈ region G e
    · by_cases hz : z ∈ region G e
      · exact iff_of_true hz h
      rw [outer z hz]
    have eq := J.injective (outer _ h)
    rw [eq]

  let j := J.subtype inv
  let f := R.put ∘ J
  have emb : IsOpenEmbedding ((region G e).domRestrict f) := R.emb.comp j.isOpenEmbedding
  have keep : EqOn f R.put {z | height G z ≤ 0} := fun z hz => congrArg R.put (low z hz)
  refine ⟨⟨R.push,R.fixed,R.smooth,f,⟨emb,?_⟩,?_,?_,?_,?_⟩,keep⟩
  case refine_2 =>
    have eq : J '' region G e = region G e := by
      ext z
      obtain ⟨x,rfl⟩ := J.surjective z
      exact J.injective.mem_set_image.trans (inv x)
    unfold f
    rw [image_comp,eq,R.image]
  case refine_3 =>
    intro x hx
    apply (R.overlap x hx).trans
    apply Eq.symm
    apply keep
    change height G _ ≤ 0
    rw [inward,height_old]
    exact mul_nonpos_of_nonpos_of_nonneg (scale_neg c.right (w := w)).le x.2.property.1
  case refine_4 =>
    intro x hz hy hh hl y ha
    have off : x.val ∉ W := fun h => (room h).2.ne' hh
    exact (congrArg R.put (unchanged x (still _ (free _ off)))).trans (ax x hz hy hh hl y ha)
  case refine_5 =>
    intro b hl hz x hx
    exact (keep (show height G (G.chart x) ≤ 0 by rw [height_chart,hx])).trans
      (di b hl hz x hx)
  intro z n s a₀ b hb
  by_cases cont : ContinuousAt a₀ b
  swap
  · exact iff_of_false (fun h => cont (IsInducing.subtypeVal.continuousAt_iff.mpr h.1))
      (fun h => cont (emb.isInducing.continuousAt_iff.mpr h.1))
  have cv : ContinuousAt (Subtype.val ∘ a₀) b := continuous_subtype_val.continuousAt.comp cont
  have useMap (l : G.Z → D.W.X)
      (test : matchesAt (fun s g t => plots G s (Subtype.val ∘ g) t)
        (charts D.W.smooth) ((region G e).domRestrict l) z)
      (same : l =ᶠ[𝓝 z.val] f) :
      plots G s (Subtype.val ∘ a₀) b ↔ charts D.W.smooth s ((region G e).domRestrict f ∘ a₀) b := by
    rw [← hb] at same
    exact (test n s a₀ b hb).trans (DGlue.chartsCongr _ (cv.eventually same))
  by_cases hk : z.val ∈ G.chart '' {x : w.main | x.val ∈ K}
  · obtain ⟨x,hx,he⟩ := hk
    obtain ⟨_,hz,test⟩ := atK _ hx
    have eq : (⟨G.chart x,hz⟩ : region G e) = z := Subtype.ext he
    rw [eq] at test
    apply useMap F test
    rw [← he,← G.chartOpen.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      ((op.eventually_mem (sub hx)).and (loc _ hx))] with y hy
    by_cases hp : 0 < y.val.2.1
    · obtain ⟨v,hv,ev⟩ := chart y
      have eqv := ev.trans ((up _ hp).trans hy.2)
      rw [above y hy.1 hp (maps hy.1).1,show f = R.put ∘ J from rfl,Function.comp_apply,hv,
        show v = ⟨g y.val,(maps hy.1).1⟩ from Subtype.ext eqv]
    rw [below _ (by rw [G.chartOpen.injective.mem_set_image]; exact fun a => hp a.2)]
    exact (keep (show height G (G.chart y) ≤ 0 by rw [height_chart]; exact le_of_not_gt hp)).symm
  by_cases h : z.val ∈ G.chart '' {x : w.main | x.val ∈ W}
  swap
  · exact useMap _ (good z hk) ((out z.val h).symm.fun_comp R.put)
  obtain ⟨x,hx,he⟩ := h
  by_cases hp : 0 < x.val.2.1
  · have translate (y : w.main) (hy : 0 < y.val.2.1) :
        ∃ v : w.main, J (G.chart y) = G.chart v ∧ v.val = t y.val := by
      obtain ⟨v,hv,ev⟩ := chart y
      exact ⟨v,hv,ev.trans (up _ hy)⟩
    have avoid : (j z).val ∉ G.chart '' {y : w.main | y.val ∈ K} := by
      rintro ⟨y,hy,ey⟩
      obtain ⟨v,hv,ev⟩ := translate x hp
      change G.chart y = J z.val at ey
      rw [← he,hv] at ey
      have eq := (congrArg Subtype.val (G.chartOpen.injective ey)).trans ev
      exact hp.not_ge ((side _).mpr (by rw [← eq]; exact (show y.val.2.1 = 0 from flat hy).le))
    have ex : (Subtype.val ∘ a₀) b = G.chart x := by rw [Function.comp_apply,hb,he]
    exact (JointTopology.Cancellation.SignedChart.PlaneChart.Atlas.Seam.Wall.plotChange G
      dt dt' translate cv x ex hp).trans (good (j z) avoid n s (j ∘ a₀) b (congrArg j hb))
  apply useMap _ (good z hk)
  rw [← he,← G.chartOpen.map_nhds_eq]
  apply eventually_map.mpr
  have fixedNear : ∀ᶠ y in 𝓝 x, u y.val = y.val := by
    rcases (le_of_not_gt hp).lt_or_eq with h|h
    · filter_upwards [continuous_subtype_val.snd.fst.continuousAt.eventually
        (gt_mem_nhds h)] with y hy using down _ (le_of_lt hy)
    filter_upwards [continuous_subtype_val.continuousAt.eventually
      (stat _ (small hx) h fun a => hk ⟨x,a,he⟩)] with y hy using still _ (fix _ hy)
  exact fixedNear.mono fun y hy => congrArg R.put (unchanged y hy).symm

open Repair Repair.Squeeze Repair.Plate
open ReorderData.Lower JointTopology.Surgery.TraceCharts JointTopology.Surgery.TraceCharts.Prepared

/-- Extend a squeeze, remembering the unchanged base outside its slot. -/
theorem slotMotion (G : UnionSpace w.transition) {U : Set (V k × V q)} (i : U → L.X)
    (oi : openProduct (ambient Subtype.val) (charts L.smooth) i)
    (m : Motion U (w.ε/2)) :
    ∃ T : G.Z ≃ₜ G.Z, openProduct (plots G) (plots G) T ∧
      (∀ u, T (slot G i u) = slot G i (realMove m u)) ∧
      (∀ z, height G (T z) = height G z) ∧
      (∀ z, height G z < -(w.ε/2) → T z = z) ∧
      ∀ y ∉ range i, T (basePt G y) = basePt G y := by
  obtain ⟨K,hK,fix⟩ := localized m
  have germ : GermPlots (plots G) := fun h => ⟨h.1, fun e => (show_plots e).mp h⟩
  obtain ⟨T,o,atSlot,off⟩ := extendMotion germ (slot_test G i oi) _ (move_test m) hK fix
  refine ⟨T,o,atSlot,?_,?_,?_⟩
  · intro z
    by_cases hz : z ∈ range (slot G i)
    · obtain ⟨u,rfl⟩ := hz
      rw [atSlot,slot_height,slot_height]
      exact m.level u.val
    rw [off z hz]
  · intro z hz
    apply off
    rintro ⟨u,rfl⟩
    exact (u.property.2.1.not_gt ((slot_height G i u).symm.trans_lt hz))
  · intro y hy
    apply off
    rintro ⟨u,hu⟩
    exact hy ⟨⟨u.val.1,u.property.1⟩,congrArg Prod.fst (G.oldOpen.injective hu)⟩

open Marking RimCoordinates
def Exterior (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
    (B : PlaneChart p) (K : Set L.X) : Prop :=
  Disjoint K (range B.put) ∧
    ∀ y ∈ K, ∀ z ∈ range p.j ∪ range p.N.a,
      S.glue.old (C.outgoing.map y) ≠ D.outgoing.map z

theorem tuneExterior (X : Far.Aligned S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {K : Set L.X} (clear : Exterior S p B K)
    (old : ∀ y ∈ K, X.R.put (basePt G y) = S.glue.old (C.outgoing.map y)) :
    ∃ T : Tuning G X.e, (∀ y ∈ K, T.E (basePt G y) = basePt G y) ∧
      ∀ x ∈ coreSet p X.e, ∀ hx : x ∈ B.U, ∀ hy : x ∈ cap p X.e,
        X.R.put (T.E (basePt G (B.put ⟨x,hx⟩))) = D.outgoing.map (want X ⟨x,hy⟩) := by
  obtain ⟨j,oj,agree,mark⟩ := combined X hi
  let i := Plate.first B X.e
  have away (y) (h : y ∈ K) : y ∉ range j := by
    rintro ⟨x,rfl⟩
    rcases x.property.2 with hx|hx
    · exact disjoint_left.mp clear.1 h ⟨⟨_,x.property.1⟩,(agree x hx.le).symm⟩
    refine clear.2 _ h (want X ⟨x.val,hx⟩) ?_ ((old _ h).symm.trans (mark x hx))
    unfold want whole
    split
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩
  obtain ⟨m,press⟩ := squeezed (B:=B) X.le (half_pos w.pos)
  have oi := first_chart B X.e
  obtain ⟨F,oF,actF,levelF,deepF,offF⟩ := slotMotion G i oi m
  obtain ⟨J,oJ,actJ,levelJ,deepJ,offJ⟩ := slotMotion G j oj m
  let E := F.trans J.symm
  have rule (z v) : E z = v ↔ F z = J v := J.symm_apply_eq
  have smooth : openProduct (plots G) (plots G) E := by
    refine ⟨E.isOpenEmbedding,fun z n s f x hx => ?_⟩
    have eq : J ∘ E ∘ f = F ∘ f := funext fun y => J.apply_symm_apply _
    have h := oJ.2 _ n s (E ∘ f) x rfl
    rw [eq] at h
    exact (oF.2 z n s f x hx).trans h.symm
  have transport (u : Window (patchSet B X.e) (w.ε/2))
      (hu : gap (realMove m u).val.1 ≤ 2*X.e.val) :
      E (slot G i u) = slot G j u := by
    rw [rule,actF,actJ]
    exact congrArg G.old (Prod.ext (agree ⟨(realMove m u).val.1,(realMove m u).property.1⟩ hu).symm rfl)
  have bound (x) (hx : x ∈ coreSet p X.e) :
      gap (realMove m (onBase w ⟨x,contained X.le hx⟩)).val.1 < 2*X.e.val :=
    (press x hx).trans (by linarith [X.e.property])
  have near (x : B.U) (hx : gap x.val ≤ X.e.val) :
      ⇑E =ᶠ[𝓝 (basePt G (B.put x))] id := by
    let v := onBase w (⟨x.val,contained (B:=B) X.le (.inl hx)⟩ : patchSet B X.e)
    change ⇑E =ᶠ[𝓝 (slot G i v)] id
    rw [← (slot_test G i oi).1.map_nhds_eq]
    have cont : Continuous (fun t : Window (patchSet B X.e) (w.ε/2) => gap t.val.1) :=
      gap_cont.comp continuous_subtype_val.fst
    have lt : gap v.val.1 < 2*X.e.val := hx.trans_lt (by linarith [X.e.property])
    apply eventually_map.mpr
    filter_upwards [cont.continuousAt.eventually (gt_mem_nhds lt),
      (cont.comp (realMove m).continuous).continuousAt.eventually
        (gt_mem_nhds (bound x.val (.inl hx)))] with u hu hv
    exact (transport u (le_of_lt hv)).trans
      (congrArg G.old (Prod.ext (agree ⟨u.val.1,u.property.1⟩ (le_of_lt hu)) rfl))
  refine ⟨⟨E,smooth,?_,?_,near⟩,?_,?_⟩
  · intro z
    exact (levelJ (E z)).symm.trans ((congrArg (height G) ((rule z (E z)).mp rfl).symm).trans
      (levelF z))
  · exact fun z h => (rule _ _).mpr ((deepF z h).trans (deepJ z h).symm)
  · intro y hy
    apply (rule _ _).mpr
    rw [offJ y (away y hy)]
    apply offF
    rintro ⟨x,rfl⟩
    exact disjoint_left.mp clear.1 hy ⟨⟨_,x.property.1⟩,rfl⟩
  · intro x hx hb hc
    let v : patchSet B X.e := ⟨x,contained X.le hx⟩
    exact (congrArg X.R.put (transport (onBase w v) (bound x hx).le)).trans (mark v hc)

open FirstChart
open CancelData (P Y)

theorem presentAligned (X : Far.Aligned S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {K : Set L.X} (clear : Exterior S p B K)
    (old : ∀ y ∈ K, X.R.put (basePt G y) = S.glue.old (C.outgoing.map y)) :
    ∃ U : Presentation G c X.e, ∀ y ∈ K,
      U.put (zero G y) = S.glue.old (C.outgoing.map y) := by
  obtain ⟨T,fix,marked⟩ := tuneExterior X hi clear old
  have size : 2*X.e.val < X.r := by linarith [X.hr,X.e.property]
  suffices hr : WallRepair (T.correct X.R X.h size) by
    obtain ⟨U,hU⟩ := relativeWall _ hr
    refine ⟨U,fun y hy => ?_⟩
    have h0 : height G (basePt G y) = 0 := height_old G _
    apply (hU (show height G (basePt G y) ≤ 0 from h0.le)).trans
    change X.R.put (T.cut (basePt G y)) = _
    rw [Tuning.cut,ite_eq_left h0.le,fix y hy,old y hy]
  apply T.finish X.R X.h size X.ok X.le
  intro x y eq
  have hh : H p.r X.e x.val = 0 := eq.symm ▸ y.property.2.2
  have nonneg : 0 ≤ x.val.2.1 := neg_nonpos.mp ((height_bound _ _ _).trans hh.le)
  by_cases small : ell x.val ≤ X.e.val
  · have same : T.cut (G.chart x) = G.chart x := by
      rcases nonneg.eq_or_lt with h|h
      · exact (T.cut_stationary x h.symm (by unfold ell at small; linarith)).eq_of_nhds
      rw [Tuning.cut,ite_eq_right (h.trans_eq (height_chart G x).symm).not_ge]
    rw [same]
    apply Far.covered X x y eq
    rw [← eq]
    linarith [X.e.property]
  have flat : x.val.2.1 = 0 := by
    have gt := not_le.mp small
    unfold H CancelData.M at hh
    rw [((p.r X.e.val X.e.property).choose_spec.2.2.2.2 _ _).2.2.1
      (gt.le.trans (le_abs_self _))] at hh
    unfold ell at gt
    rw [max_eq_left (by linarith [X.e.property])] at hh
    exact neg_eq_zero.mp hh
  let u := horizontal x.val
  have val : ground u = x.val := Prod.ext rfl (Prod.ext flat.symm rfl)
  have hx : u ∈ B.U := x.property.2.resolve_left (by rw [flat];exact w.pos.not_gt)
  have large : X.e.val < gap u := by rw [← at_gap,val];exact not_le.mp small
  have hy : Y (ground u) ≤ 3 := by rw [val,eq]; exact y.property.2.1
  have hs : ‖u.1‖^2 ≤ 3 := by simpa only [Y,Plate.ground,add_zero] using hy
  have hz : ‖u.2‖ ≤ p.δ.val := by
    change ‖x.val.2.2‖ ≤ _
    rw [eq]; exact y.property.1
  have hc : u ∈ cap p X.e := by
    refine ⟨hz.trans_lt p.margin,hs.lt_of_ne ?_,large⟩
    intro he
    rw [express,he] at large
    nlinarith [norm_nonneg u.2,hz.trans_lt (p.margin.trans p.rhoSmall),X.e.property]
  have eg : basePt G (B.put ⟨u,hx⟩) = G.chart x :=
    (base_eq G _).trans (congrArg G.chart (Subtype.ext val))
  rw [Tuning.cut,ite_eq_left ((height_chart G x).trans flat).le,← eg]
  apply (marked u (.inr ⟨hs,hz⟩) hx hc).trans
  exact congrArg D.outgoing.map (congrArg (whole X.le) (Subtype.ext (val.trans eq)))

open StepCompare.RimAlignment Edge Far FramedExpansion JointTopology.Surgery.Remark RimData

lemma baseOutside {y : L.X} (hy : y ∉ range B.put) :
    basePt G y ∉ range G.chart := by
  rintro ⟨x,hx⟩
  obtain ⟨v,h,_⟩ := (G.meet _ _).mp hx.symm
  exact hy ⟨(w.pair v).1,congrArg Prod.fst h⟩

lemma baseSeparate (R : Relative S p G c e) {y : L.X} (hy : y ∉ range B.put)
    (x : region G e) (hx : x.val ∈ range G.chart) :
    R.put (basePt G y) ≠ R.put x.val := by
  intro eq
  have hz : basePt G y ∈ region G e :=
    .inl (show height G (basePt G y) = 0 from height_old G _).le
  have ex := R.emb.injective (a₁ := ⟨_,hz⟩) (a₂ := x) eq
  exact baseOutside hy ((congrArg Subtype.val ex).symm ▸ hx)

attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

theorem adjustFree (X : ComparisonData S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {b : ℝ} (hb : Band S p X.r b) (hh : ∀ x : Slice S b, X.e.val < high p (arc hb.1 x)) :
    ∃ Q : EndAdjustment S, (∀ v : Wall (q+1) k, X.r/2 ≤ high p (free v) →
      Q.E (X.R.put (handleIn S p G (free v))) = D.outgoing.map (S.endMap.insert v)) ∧
      ∀ y ∉ range B.put, ∀ z ∉ range S.endMap.insert,
        X.R.put (basePt G y) = D.outgoing.map z → Q.E (D.outgoing.map z) = D.outgoing.map z := by
  obtain ⟨i,oi,ei⟩ := free_trace X.R hi X.h X.ready (arc hb.1) (arc_emb S hb.1)
    (arc_test hb.1) hh (arc_open S hb.1)
  obtain ⟨v,ev,ov⟩ := insert_trace S (arc hb.1) (arc_emb S hb.1)
    (arc_test hb.1) (arc_away hb.1) (arc_open S hb.1)
  obtain ⟨t,_,lt,same⟩ := free_agreement X
  obtain ⟨s,hs,hs'⟩ := exists_between (max_lt lt hb.2.1)
  have farArc (u : Slice S b) (hu : u.2.val < -s) : i u = (S.endMap.insert ∘ v) u := by
    apply (CollarMotion.faceEmbedding D.outgoing).injective
    rw [ei,← ev]
    apply same
    intro a ha ha'
    have ea := S.glue.rounding.rightProduct.1.injective (ha.trans (ev u))
    rw [ea] at ha'
    have lo : -t < u.2.val := (abs_lt.mp ha'.1).1
    exact (not_lt_of_ge (neg_le_neg (le_of_lt (max_lt_iff.mp hs).1))) (lo.trans hu)
  obtain ⟨Q,move,off⟩ := Shift.stretch S hi oi ov (neg_lt_neg hs') (r:=-2*b)
    (by linarith [(max_lt_iff.mp hs).2]) (by linarith [hb.1]) farArc
  refine ⟨Q,?_,?_⟩
  · intro a ha
    by_cases hx : free a ∈ range (arc (S:=S) hb.1)
    · obtain ⟨u,hu⟩ := hx
      have le : u.2.val ≤ -2*b := by
        by_contra! h
        have lt' := hb.2.2 (ray hb.1 u) h.le rfl
        exact lt'.not_ge (show X.r/2 ≤ high p (arc hb.1 u) by rw [hu]; exact ha)
      have va : v u = a := free_emb.injective ((ev u).trans hu)
      simpa only [ei,hu,Function.comp_apply,va] using move u le
    have already : X.R.put (handleIn S p G (free a)) = D.outgoing.map (S.endMap.insert a) := by
      apply same
      intro u hu _
      have edge : u.2.val.2 = 0 := (S.glue.rounding.rightFree u).mp
        (hu.symm ▸ (show free a ∈ freeFace k (q+1) from a.1.property))
      have lo : u.2.val.1 < -2*b :=
        lt_of_not_ge fun h => (hb.2.2 _ h edge).not_ge (hu.symm ▸ ha)
      exact hx ((arc_range hb.1 _).mpr ⟨⟨u,show u.2.val.1 < -b by linarith [hb.1],hu⟩,a.1.property⟩)
    rw [already]
    apply off
    · rintro ⟨u,h⟩
      have eq := (ei u).symm.trans ((congrArg D.outgoing.map h).trans already.symm)
      have inj := X.R.emb.injective (a₁:=⟨_,in_region G X.e (arc hb.1 u)⟩)
        (a₂:=⟨_,in_region G X.e (free a)⟩) eq
      exact hx ⟨u,(handle_closed S p G).injective (congrArg Subtype.val inj)⟩
    · rintro ⟨u,h⟩
      exact hx ⟨u,(ev u).symm.trans (congrArg free (S.endMap.inserted.injective h))⟩
  · intro y hy z hz h
    apply off
    · rintro ⟨u,rfl⟩
      exact baseSeparate X.R hy ⟨_,in_region G X.e (arc hb.1 u)⟩ ⟨_,rfl⟩ (h.trans (ei u))
    · rintro ⟨u,rfl⟩
      exact hz ⟨v u,rfl⟩

theorem alignedPresentation (X : ComparisonData S p G c)
    (hi : S.glue.old ∘ C.incoming.map = D.incoming.map)
    {K : Set L.X} (clear : Exterior S p B K) (off : Disjoint K (range a.a))
    (old : ∀ y ∈ K, X.R.put (basePt G y) = S.glue.old (C.outgoing.map y))
    {b : ℝ} (hb : Band S p X.r b) (hs : X.r < p.σ)
    (hh : ∀ x : Slice S b, X.e.val < high p (arc hb.1 x))
    (lim : ∀ z : HandleData.Sphere (q+1), p.D z.val * X.e.val ≤ p.σ) :
    ∃ U : Presentation G c X.e, ∀ y ∈ K,
      U.put (zero G y) = S.glue.old (C.outgoing.map y) := by
  obtain ⟨q₀,hq,still⟩ := adjustFree X hi hb hh
  let R := q₀.adjust X.R
  have ok := q₀.ready X.R X.h X.ready
  have matchLeft (x : Strip k q X.r) (hx : x.2.val ≤ 0) (lo : x.2.val < -(X.r/2)) :
      R.put (handleIn S p G (free (freeAt p x hx))) =
        D.outgoing.map (S.endMap.insert (freeAt p x hx)) := by
    apply hq
    have hm : clk p (includeWall p.hb (freeAt p x hx)) = x.2.val := Edge.time p hs.le x
    rw [Far.clock] at hm
    linarith
  obtain ⟨q₁,onStrip,stay⟩ := match_across R hi X.h X.small hs.le ok matchLeft
  have far (v : Wall (q+1) k) (hv : X.r ≤ high p (free v)) :
      (q₁.adjust R).put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v) := by
    have eq : R.put (handleIn S p G (free v)) = D.outgoing.map (S.endMap.insert v) :=
      hq v (by linarith [X.small,X.e.property])
    change q₁.E (R.put _) = _
    rw [eq]
    apply stay
    · intro x h
      let u := onTube p X.h.small X.small x
      have same := R.emb.injective (a₁:=⟨_,in_region G X.e (free v)⟩)
        (a₂:=modelTube G X.h u) (eq.trans h)
      have eh := congrArg (height G ∘ Subtype.val) same
      change height G (handleIn S p G (free v)) = height G (modelTube G X.h u).val at eh
      rw [h_in,modelTube,height_chart] at eh
      have bound : |-u.val.2.1| < X.r := u.property.1.1
      linarith [(abs_lt.mp bound).1]
    · intro x h
      have ex := p.full.1.injective (h.trans (p.extendsFree v).symm)
      have tm : clk p (extCoord p hs.le x) = x.2.val := Edge.time p hs.le x
      rw [ex,Far.clock] at tm
      linarith [x.2.property.1]
  let Z : Far.Aligned S p G c :=
    ⟨X.e,X.r,X.h,X.small,hs.le,X.le,q₁.adjust R,q₁.ready R X.h ok,lim,far,onStrip⟩
  apply presentAligned Z hi clear
  intro y hy
  let u : SurgeryData.complement a := ⟨y,fun h => disjoint_left.mp off hy (image_subset_range _ _ h)⟩
  let z := S.endMap.keep u
  have eq : S.glue.old (C.outgoing.map y) = D.outgoing.map z := (S.oldEnd u).symm
  have freeZ (v) : p.j v ≠ z := by
    rintro h
    exact clear.2 y hy z (.inl ⟨v,h⟩) eq
  have hz : z ∉ range S.endMap.insert := by
    rintro ⟨v,h⟩
    exact freeZ _ ((p.extendsFree v).trans h)
  have avoid := disjoint_left.mp clear.1 hy
  have firstEq : R.put (basePt G y) = D.outgoing.map z := by
    have h := (old y hy).trans eq
    exact (congrArg q₀.E h).trans (still y avoid z hz h)
  change q₁.E (R.put (basePt G y)) = _
  rw [firstEq,eq]
  apply stay z _ (fun x => freeZ _)
  intro x h
  exact baseSeparate R avoid (modelTube G X.h (onTube p X.h.small X.small x))
    ⟨_,rfl⟩ (firstEq.trans h)

open Sides
set_option maxHeartbeats 2500000

/-- Fit the two rim coordinates while keeping the old map off the original
rounding chart. This tracks the support on the old side as well as the block. -/
theorem fitSupported (G : UnionSpace w.transition) (c : Collared C)
    {r : ℝ} (h : Room w r) (hf : Foot S p B) (hr : 0 < r) :
    ∃ (t : ℝ) (ht : Room w t) (le : t ≤ S.glue.rounding.radius)
      (J : Pushout C.W D.W (C.outgoing.map ∘ a.a)), 0 < t ∧ t ≤ r ∧
      Fitted (S:=S) J G c ht le ∧
      ∀ x, S.glue.old x ∉ range S.glue.rounding.chart → J.old x = S.glue.old x := by
  let R := S.glue.rounding
  let := C.W.smooth.topologicalManifold.hausdorff
  let := C.compact
  obtain ⟨V,op,center,bottom,away⟩ := safeOpen (N:=a) c S.glue
  obtain ⟨b,hb,depth⟩ := small_left S c
  let U := V ∩ {x : Left S.glue | ‖x.2.val‖ < b}
  have opened : IsOpen U := op.inter (isOpen_lt continuous_snd.subtype_val.norm continuous_const)
  have mid (x : Left S.glue) (hx : x.2.val = (0,0)) : x ∈ U := by
    refine ⟨center x hx,show ‖x.2.val‖ < b from ?_⟩
    simpa only [show x.2.val = 0 from hx,norm_zero] using
      (show ‖(0 : Plane)‖ < b by rwa [norm_zero])
  obtain ⟨u,v,K,H₀,ck,ku,su,ch,sv,du,dv,join,nearL,nearR⟩ :=
    build_changes G c h hf hr U opened mid
  obtain ⟨F,dF,atL,outL⟩ := extendPatch R.leftProduct (fun h => h.1)
    CollarComparison.charts_congr u du ck su
  obtain ⟨T,dT,atR,outR⟩ := extendPatch R.rightProduct StepCompare.RimAlignment.handleContinuous StepCompare.RimAlignment.handleCongr v dv ch sv
  have kv : K ⊆ V := ku.trans inter_subset_left
  obtain ⟨ρ,fl,fr⟩ := recoverWall S.glue u v join F T atL atR
    (fun z hz => (outL _ fun mem => away z hz (image_mono kv mem)).eq_of_nhds)
    (fun z hz => (outR _ fun mem => hz (image_subset_range _ _ mem)).eq_of_nhds)
  obtain ⟨Q,qo,qt⟩ := StepCompare.quotientComparison S.glue.toPushout S.glue.toPushout
    F.symm T.symm ρ.symm
    (fun z => F.symm_apply_eq.mpr (by rw [fl,ρ.apply_symm_apply]))
    (fun z => T.symm_apply_eq.mpr (by rw [fr,ρ.apply_symm_apply]))
  let J := transportPush S.glue.toPushout Q
  have old : J.old = S.glue.old ∘ F.symm := funext qo
  have block : J.block = S.glue.block ∘ T.symm := funext qt
  have outside (x) (hx : x ∉ R.left '' K) : J.old =ᶠ[𝓝 x] S.glue.old := by
    rw [old]
    exact (inv_fix F x (outL x hx)).fun_comp S.glue.old
  have positive := R.pos.trans R.small
  have zero : ((0,0) : Plane) ∈ square R.radius := by simpa [square] using positive
  obtain ⟨a₁,ha₁,left⟩ := uniformSquare (k:=k) (q:=q+1)
    (S:=leftHalf R.radius) ⟨zero,le_rfl⟩ nearL
  obtain ⟨a₂,ha₂,right⟩ := uniformSquare (k:=k) (q:=q+1)
    (S:=quadrant R.radius) ⟨zero,le_rfl,le_rfl⟩ nearR
  let t := min (min r R.radius) (min a₁ a₂)
  have ht : 0 < t := lt_min (lt_min hr positive) (lt_min ha₁ ha₂)
  have tr : t ≤ r := (min_le_left _ _).trans (min_le_left _ _)
  have le : t ≤ R.radius := (min_le_left _ _).trans (min_le_right _ _)
  have lt₁ : t ≤ a₁ := (min_le_right _ _).trans (min_le_left _ _)
  have lt₂ : t ≤ a₂ := (min_le_right _ _).trans (min_le_right _ _)
  have ht' : Room w t :=
    ⟨tr.trans_lt h.small,fun x hx => h.inside _ (square_mono tr hx),tr.trans_lt h.shallow⟩
  refine ⟨t,ht',le,J,ht,tr,?_,fun x hx => (outside x ?_).eq_of_nhds⟩
  swap
  · exact fun hx' => hx ((old_range R x).mpr (image_subset_range _ _ hx'))
  constructor
  · exact fun x => outside _ fun mem => bottom x (image_mono kv mem)
  · intro x hx
    apply outside
    rintro ⟨z,hz,rfl⟩
    exact (depth z hx).not_ge (ku hz).2.le
  · rw [old]
    intro x n s f z hz
    exact (inv_match F dF x n s f z hz).trans
      (StepCompare.old_preserves S.glue _ n s (F.symm ∘ f) z (congrArg F.symm hz))
  · rw [block]
    intro x n s f z hz
    exact (inv_match T dT x n s f z hz).trans
      (StepCompare.block_preserves S.glue _ n s (T.symm ∘ f) z (congrArg T.symm hz))
  · refine ⟨H₀,ch,fun x hx => ?_⟩
    rw [block,Function.comp_apply]
    exact congrArg S.glue.block (T.symm_apply_eq.mpr (outR x hx).eq_of_nhds.symm)
  intro e
  have normal := fun z y => (view_facts ht' (show angle t ⊆ angle t from Subset.rfl) (z,y)).1
  constructor
  · intro x z y eq
    have hy := (lower_range S p G c _).mp ⟨x,eq⟩
    unfold rawModel modelTube at hy
    rw [height_chart] at hy
    have sign : 0 ≤ y.val.1 := by rw [← normal z y]; exact neg_nonneg.mpr hy
    let l₀ : leftHalf R.radius := ⟨y.val,square_mono le y.property.1,sign⟩
    let l₁ : leftHalf r := ⟨y.val,square_mono tr y.property.1,sign⟩
    have hx := (lower_closed S p G c).injective (eq.trans (l_eq G c h (z,l₁)).symm)
    have eqF : F (R.left (z,l₀)) = c.right.j x := by
      rw [hx,atL]
      exact left (z,l₀) (square_mono lt₁ y.property.1) l₁ rfl
    rw [old,Function.comp_apply,F.symm_apply_eq.mpr eqF.symm]
    exact R.oldChart (z,l₀)
  · intro x z y eq
    have hx : handlePoint S p x = view p (z,y) := congrArg Subtype.val (G.chartOpen.injective eq)
    have hy := handle_mem S p x
    rw [hx] at hy
    have sign : y.val.1 ≤ 0 ∧ 0 ≤ y.val.2 := by
      rw [← normal z y]
      exact ⟨neg_nonpos.mpr hy.1,hy.2⟩
    let v₀ : quadrant R.radius := ⟨y.val,square_mono le y.property.1,sign⟩
    let v₁ : quadrant r := ⟨y.val,square_mono tr y.property.1,sign⟩
    have xx := (handle_closed S p G).injective (eq.trans (m_eq G h (z,v₁)).symm)
    have eqT : T (R.right (z,v₀)) = x := by
      rw [xx,atR]
      exact right (z,v₀) (square_mono lt₂ y.property.1) v₁ rfl
    rw [block,Function.comp_apply,T.symm_apply_eq.mpr eqT.symm]
    exact R.blockChart (z,v₀)

/-- Build the relative presentation with the width chosen after the rim
has been fitted. The original rounding and both extension charts miss K. -/
theorem supportedPresentation (c : Collared C) (S : Step C.outgoing D.outgoing a)
    (base : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (p : Prepared S.endMap N) (K : Set L.X)
    (off : Disjoint K (range a.a))
    (rnd : Disjoint ((S.glue.old ∘ C.outgoing.map) '' K) (range S.glue.rounding.chart))
    (B : PlaneChart p) (clear : Exterior S p B K) (foot : Foot S p B)
    (w : B.WidthChoice) (G : UnionSpace w.transition) :
    ∃ e : Width, e.val ≤ p.w.val ∧ ∃ U : Presentation G c e, ∀ x ∈ K,
      U.put (zero G x) = S.glue.old (C.outgoing.map x) := by
  have pos : 0 < p.σ := by linarith [p.w.property,p.cut]
  obtain ⟨r,hr,small,h⟩ := room w _ (lt_min (S.glue.rounding.pos.trans S.glue.rounding.small) pos)
  obtain ⟨t,ht,le,J,pt,tr,fit,fix⟩ := fitSupported G c h foot hr
  obtain ⟨b,hb⟩ := Far.narrow p pt
  obtain ⟨l,hl⟩ := Far.limit p
  obtain ⟨m,hm⟩ := Far.buffer p hb.1
  let bound : Width := ⟨min l.val m.val,lt_min l.property m.property⟩
  obtain ⟨e,z,s,T,lt,ew,et,st,supp,within,inc,deep⟩ :=
    narrower bound G c ht pt le J fit
  obtain ⟨R,push,ready,left,right,tubeEq⟩ :=
    compare_tuned T G c ht et st le J (fit.bare e) inc deep foot fit.old fit.block
  let X : ComparisonData S p G c :=
    ⟨e,t,z,s,ht,le,ew,et,st,tr.trans_lt (lt_min_iff.mp small).1,supp,within,
      J,fit,T,R,push,ready,left,right,tubeEq⟩
  refine ⟨e,ew,alignedPresentation X base clear off ?_ hb
    (tr.trans_lt (lt_min_iff.mp small).2) ?_ ?_⟩
  · intro y hy
    let v : CollarDom c.right := (y,⟨0,le_rfl,c.right.pos⟩)
    have hv : inward G c.right v = basePt G y :=
      congrArg G.old (Prod.ext rfl (Subtype.ext (mul_zero _)))
    have no : S.glue.old (C.outgoing.map y) ∉ range S.glue.rounding.chart :=
      disjoint_left.mp rnd (mem_image_of_mem _ hy)
    have sep : inward G c.right v ∉ range (Subtype.val ∘ modelTube (e:=e) G ht) := by
      rw [hv]
      rintro ⟨u,hu⟩
      exact baseOutside (G:=G) (disjoint_left.mp clear.1 hy) ⟨_,hu⟩
    change R.put _ = _
    rw [← hv,left v sep,show c.right.j v = C.outgoing.map y from c.right.base y,fix _ no]
    exact (T.off _ no).eq_of_nhds
  · exact fun x => (lt.trans_le (min_le_right _ _)).trans_le (hm x)
  · intro y
    have el : e.val ≤ l.val := lt.le.trans (min_le_left _ _)
    exact (mul_le_mul_of_nonneg_left el (by linarith [p.large y.val])).trans (hl y)

end IndexGeometry.TOP08.LocalizedPairInsertion

namespace IndexGeometry.TOP08.LocalizedPairInsertion
open JointTopology HandleData SurgeryData Cancellation Set Filter Topology AttachTransport
open JointTopology.Surgery.CollarLift
set_option maxHeartbeats 2200000
variable {d k q : ℕ} {A L M P : HandleData.Closed.{0} d}
    {C : Cobordism A L} {D : Cobordism A M} {E : Cobordism A P}
    {a : Framing L k (q+1)} {F N U : Framing M (k+1) q} {K : Set M.X}

/-- A change of the upper framing usable backwards, on the very same
target body. Only the old map on the designated exterior must agree. -/
def Pullback (K : Set M.X) (F N : Framing M (k+1) q) : Prop :=
  Disjoint K (range N.a) ∧
  ∀ {A P : HandleData.Closed.{0} d} {D : Cobordism A M} {E : Cobordism A P}
    (T : Step D.outgoing E.outgoing N), T.glue.old ∘ D.incoming.map = E.incoming.map →
    ∃ S : Step D.outgoing E.outgoing F, S.glue.old ∘ D.incoming.map = E.incoming.map ∧
      ∀ x ∈ K, S.glue.old (D.outgoing.map x) = T.glue.old (D.outgoing.map x)

theorem Pullback.trans (h : Pullback K F N) (h' : Pullback K N U) : Pullback K F U := by
  refine ⟨h'.1,?_⟩
  intro A P D E T ht
  obtain ⟨S,hs,es⟩ := h'.2 T ht
  obtain ⟨R,hr,er⟩ := h.2 S hs
  exact ⟨R,hr,fun x hx => (er x hx).trans (es x hx)⟩

theorem pullMotion (off : Disjoint K (range F.a)) {H : unitInterval × M.X → M.X}
    (hH : IsAmbientIsotopy M.smooth H) (fixed : ∀ x ∈ K, H (1,x) = x)
    (R : Change (k+1) q) (rel : ∀ p, H (1,F.a p) = N.a (R.foot p)) :
    Pullback K F N := by
  obtain ⟨e,ee,hs⟩ := endMap hH
  have mark x : e (F.a x) = N.a (R.foot x) := (ee _).trans (rel x)
  have stays x (hx : x ∈ K) : e x = x := (ee x).trans (fixed _ hx)
  constructor
  · apply disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := R.foot.surjective z
    exact disjoint_left.mp off hx ⟨w,e.injective ((mark w).trans (stays _ hx).symm)⟩
  intro A P D E T ht
  obtain ⟨l,r,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  let c : Collared D := ⟨l,r⟩
  let := D.compact
  obtain ⟨f,χ,b,δ,hχ,hδ,_,hr,h1,h0,hj,hout,ε,hε,hfix⟩ :=
    JointTopology.Surgery.CollarLift.lift c hH
  obtain ⟨G,hG,hp⟩ := lift_homeo c.right.product hH hχ f hj
    (off_collar c hH hr h0 hj hout)
  have top (x) : G (D.outgoing.map x) = D.outgoing.map (e x) := by
    have t := hj x ⟨0,le_rfl,c.right.pos⟩
    rw [c.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,c.right.base] at t
    rw [hG,ee]; exact t
  have inv (x) : G.symm (D.outgoing.map x) = D.outgoing.map (e.symm x) :=
    G.symm_apply_eq.mpr (by rw [top,e.apply_symm_apply])
  have rev (z) : e.symm (N.a z) = F.a ((inverseChange R).foot z) :=
    e.symm_apply_eq.mpr (by rw [mark]; exact congrArg N.a (R.foot.apply_symm_apply z).symm)
  obtain ⟨S,eq,_⟩ := JointTopology.Surgery.Remark.step (inverseChange R) e.symm
    (a := N) (b := F) rev hs.inv G.symm hp.inv (smooth_equiv hp.inv).2 inv T
  refine ⟨S,?_,?_⟩
  · rw [← ht,eq]
    funext x
    have h := hfix x ⟨0,le_rfl,c.left.pos⟩ hε
    rw [c.left.base] at h
    exact congrArg T.glue.old (show G (D.incoming.map x) = D.incoming.map x by rw [hG]; exact h)
  intro x hx
  rw [eq,Function.comp_apply,Homeomorph.symm_symm,top,stays _ hx]

theorem pullPath (closed : IsClosed K)
    (B : unitInterval → Framing M (k+1) q) (hb : Isotopy B)
    (miss : ∀ t z, (B t).a z ∉ K) (R : Change (k+1) q)
    (rel : ∀ z, (B 1).a z = N.a (R.foot z)) : Pullback K (B 0) N := by
  obtain ⟨H,V,hH,_,sub,fix,he⟩ := JointTopology.Surgery.extendAttachment B hb Kᶜ
    closed.isOpen_compl miss
  refine pullMotion (disjoint_left.mpr ?_) hH (fun x hx => fix 1 x fun h => sub h hx)
    R (fun z => (he _ z).trans (rel z))
  rintro _ h ⟨z,rfl⟩
  exact miss _ z h



set_option synthInstance.maxHeartbeats 250000
open Crossing FramedPolar JointTopology.Surgery.CrossingProof

/-- Restrict the isotopy to a framed wall and re-extend it with support
away from a prescribed closed set. -/
theorem localMotion {i j : ℕ} (B : Framing M i j)
    {H : unitInterval × M.X → M.X} (hH : IsAmbientIsotopy M.smooth H)
    (closed : IsClosed K) (off : ∀ t z, H (t,B.a z) ∉ K) :
    ∃ G, IsAmbientIsotopy M.smooth G ∧ (∀ x ∈ K, G (1,x) = x) ∧
      ∀ t z, G (t,B.a z) = H (t,B.a z) := by
  choose A eq using fun t => BallTube.carry (hH.2.1 t) B
  have path : Isotopy A := by
    intro n s f x hf
    have h : Germ x (fun y => ((f y).1.val,(f y).2.1.val,(f y).2.2.val)) := hf
    have base := (B.smooth _ n s (Prod.snd ∘ f) x rfl).mp h.snd
    have move := (variableTime hH (τ := fun y => (f y).1) h.fst base.1).mp base
    simp only [eq,Function.comp_apply]
    exact move
  have he (t z) : (A t).a z = H (t,B.a z) := congrFun (eq t) z
  obtain ⟨G,V,hG,_,sub,fix,same⟩ := JointTopology.Surgery.extendAttachment A path Kᶜ
    closed.isOpen_compl (fun t z => by rw [he]; exact off t z)
  refine ⟨G,hG,fun x hx => fix 1 x fun h => sub h hx,fun t z => ?_⟩
  have hx := same t z
  rw [he,hH.2.2,he] at hx
  exact hx

theorem pullRadial (closed : IsClosed K) (off : Disjoint K (range F.a))
    {r : ℝ} (hr : RadialPath F (fun _ => r))
    {H : unitInterval × M.X → M.X} (hH : IsAmbientIsotopy M.smooth H)
    (fixed : ∀ x ∈ K, H (1,x) = x)
    (R : Change (k+1) q) (hR : ∀ p, (R.foot p).2 = p.2)
    (hn : ∀ p, N.a p = H (1,F.a ((R.foot p).1,disk (r • p.2.val)))) :
    Pullback K F N := by
  obtain ⟨B,hB,h0,he⟩ := hr
  have path : Pullback K F (B 1) := by
    rw [← h0]
    refine pullPath closed B hB ?_ (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun _ => rfl)
    intro t z h
    obtain ⟨y,_,hy⟩ := he t z
    exact disjoint_left.mp off h ⟨_,hy.symm⟩
  apply path.trans
  apply pullMotion path.1 hH fixed (inverseChange R)
  intro z
  obtain ⟨y,hy,hz⟩ := he 1 z
  simp only [show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add] at hy
  have hd : disk (r • z.2.val) = y := by rw [← hy,disk,dite_eq_left y.property]
  have ez := hR (R.foot.symm z)
  rw [Homeomorph.apply_symm_apply] at ez
  rw [hz,hn]
  change _ = H (1,F.a ((R.foot (R.foot.symm z)).1,disk (r • (R.foot.symm z).2.val)))
  rw [Homeomorph.apply_symm_apply,← ez,hd]

theorem angularPreimage (J : Replacement a M) {j : Coordinates q}
    {H : unitInterval × M.X → M.X} (h : Angular J j H)
    (x : Disk k) (hx : ‖x.val‖ < 1) (y : HandleData.Sphere (q+1)) :
    ∃ z, H (1,J.insert z) = J.insert (y,x) := by
  let := L.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  have cl := ReorderData.Upper.closedFoot
    (show Framing M (q+1) k from ⟨by have := a.dim; omega,J.insert,J.inserted,J.insertSmooth⟩)
  have co : IsClosed (SurgeryData.complement a) := (JointTopology.Surgery.open_foot a).isClosed_compl
  let := isCompact_iff_compactSpace.mp co.isCompact
  have ck := (isCompact_range J.kept.continuous).isClosed
  obtain ⟨e,he,_⟩ := endMap h.1
  let v := fun t : unitInterval => (⟨t.val • x.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans hx.le⟩ : Disk k)
  let g := fun t => e.symm (J.insert (y,v t))
  have ct : Continuous g := e.symm.continuous.comp
    (J.inserted.continuous.comp (continuous_const.prodMk (show Continuous v by exact (continuous_subtype_val.smul continuous_const).subtype_mk _)))
  have eq : g ⁻¹' range J.insert = g ⁻¹' (range J.keep)ᶜ := by
    ext t
    constructor
    · rintro ⟨⟨z,u⟩,hz⟩ ⟨b,hb⟩
      obtain ⟨w,_,hw⟩ := (J.meet b _).mp (hb.trans hz.symm)
      obtain ⟨l,hl⟩ := h.2.1 1 z u
      have e₁ : e (J.insert (z,u)) = J.insert (y,v t) :=
        (congrArg e hz).trans (e.apply_symm_apply _)
      rw [he,hl] at e₁
      have eu : u = v t := congrArg Prod.snd (J.inserted.injective e₁)
      have en : ‖u.val‖ = 1 := by
        rw [show u = (rim w.swap).2 from congrArg Prod.snd hw]
        exact w.1.property
      rw [eu] at en
      exact (show ‖(v t).val‖ < 1 by
        change ‖t.val • x.val‖ < 1
        rw [norm_smul,Real.norm_of_nonneg t.property.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hx).ne en
    · intro ho
      obtain ⟨u,hu⟩ := J.quotientMap.surjective (g t)
      cases u with
      | inl b => exact (ho ⟨b,hu⟩).elim
      | inr z => exact ⟨z,hu⟩
  have op : IsOpen (g ⁻¹' range J.insert) := eq.symm ▸ ck.isOpen_compl.preimage ct
  have start : (0 : unitInterval) ∈ g ⁻¹' range J.insert := by
    refine ⟨(y,disk 0),e.eq_symm_apply.mpr ?_⟩
    rw [he,JointTopology.Surgery.Normalize.fixedBelt J h]
    exact congrArg J.insert (Prod.ext rfl (Subtype.ext (by simp [v,disk])))
  have all := IsClopen.eq_univ ⟨cl.preimage ct,op⟩ ⟨_,start⟩
  obtain ⟨z,hz⟩ := all.symm.subset (mem_univ (1 : unitInterval))
  have ev : v 1 = x := Subtype.ext (by simp [v])
  exact ⟨z,by rw [← he,e.eq_symm_apply.mp hz,ev]⟩

/-- Angular normalization only needs the prescribed motion on the
inserted face. Off that face we can use a new isotopy extension. -/
theorem normalizeAway [NeZero k] [NeZero q] (J : Replacement a M)
    (cross : SingleCrossing J F) (closed : IsClosed K)
    (free : Disjoint K (range J.insert)) (off : Disjoint K (range F.a)) :
    ∃ (N : Framing M (k+1) q) (e : Coordinates k) (j : Coordinates q) (r b : ℝ),
      Pullback K F N ∧ Chart e ∧ Chart j ∧ 0 < r ∧ ProductPatch J N e j r b := by
  obtain ⟨c,b,hc,hb,h0,hi,X,A,hX,hA⟩ := cross
  have hx : X 0 = 0 := by
    obtain ⟨y,x,eq,ex⟩ := hX.self_of_nhds
    rw [← ex,show x = disk 0 from congrArg Prod.snd (J.inserted.injective (eq.symm.trans h0))]
    exact disk_zero
  have he : ∀ᶠ u in 𝓝 (0 : V k), ∃ y, F.a (c.symm u,disk 0) = J.insert (y,disk (X u)) := by
    filter_upwards [hX] with u hu
    obtain ⟨y,x,eq,ex⟩ := hu
    exact ⟨y,by rw [← ex,show disk x.val = x by simp [disk,x.property]]; exact eq⟩
  obtain ⟨e,j,r,t,R,H,B,ce,_,cj,_,hr,_,path,ext,ang,_,hb',patch,_⟩ :=
    JointTopology.Surgery.crossingNormalize J F NeZero.one_le NeZero.one_le c b hc hb X hx he h0 hi ⟨A,hA⟩
  let I : Framing M (q+1) k := ⟨by have := a.dim; omega,J.insert,J.inserted,J.insertSmooth⟩
  obtain ⟨G,hG,fix,same⟩ := localMotion I ang.1 closed (by
    rintro u ⟨y,x⟩ hu
    obtain ⟨z,hz⟩ := ang.2.1 u y x
    exact disjoint_left.mp free hu ⟨(z,x),hz.symm⟩)
  obtain ⟨N,hn,_⟩ := JointTopology.Surgery.Normalize.transport F path hG (R 1) (ext.2.2.1 1)
  refine ⟨N,e,j,r,t,pullRadial closed off path hG fix _ (ext.2.2.1 1) hn,ce,cj,hr,
    patch.1,patch.2.1,patch.2.2.1,?_⟩
  intro x hx
  obtain ⟨tx,px⟩ := patch.2.2.2 x hx
  refine ⟨tx,fun w z y => ?_⟩
  rw [← px,hn,hb']
  let u := F.a (((R 1).foot (w,z)).1,disk (r • z.val))
  obtain ⟨v,hv⟩ := angularPreimage J ang x (hx.trans_lt patch.2.1) y
  have gv : G (1,J.insert v) = J.insert (y,x) := (same 1 v).trans hv
  have gi := (hG.2.1 1).2.choose_spec.2.1.injective
  have hi := (ang.1.2.1 1).2.choose_spec.2.1.injective
  exact ⟨fun h => (congrArg (fun l => H (1,l)) (gi (h.trans gv.symm))).trans hv,
    fun h => (congrArg (fun l => G (1,l)) (hi (h.trans hv.symm))).trans gv⟩

theorem pullShrink (closed : IsClosed K) (off : Disjoint K (range F.a))
    {ρ : ℝ} (pos : 0 < ρ) (le : ρ ≤ 1) (R : Change (k+1) q)
    (eq : ∀ z, ∃ v : Disk q, v.val = ρ • z.2.val ∧ N.a (R.foot z) = F.a (z.1,v)) :
    Pullback K F N := by
  obtain ⟨B,hB,h0,he⟩ := JointTopology.Surgery.shrinkAttachment F ρ pos le
  rw [← h0]
  apply pullPath closed B hB _ R
  · intro z
    obtain ⟨v,hv,hN⟩ := eq z
    obtain ⟨w,hw,hF⟩ := he 1 z
    have same : w = v := Subtype.ext (by rw [hw,hv]; simp)
    rw [hF,hN,same]
  intro t z h
  obtain ⟨v,_,hv⟩ := he t z
  exact disjoint_left.mp off h ⟨_,hv.symm⟩

section
open ChartRescale FirstChart FramedExpansion Metric
open scoped ContDiff
attribute [local instance] JointTopology.Surgery.Radial.sphereCompact JointTopology.Surgery.Radial.ballCompact

/-- Relabel small normal disks. Both the radial shrink and the subsequent
deformation take place inside the starting footprint. -/
theorem pullDeformation (closed : IsClosed K) (off : Disjoint K (range F.a))
    {J : V q → V q} (hd : Deformation J 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : ℝ, 0 < ρ → ρ < r →
      ∃ N : Framing M (k+1) q, Pullback K F N ∧
        ∀ p, ∃ z : Disk q, z.val = J (ρ • p.2.val) ∧ N.a p = F.a (p.1,z) := by
  obtain ⟨Q,r,H,_,hr,lt,localH,ends,_⟩ := hd
  refine ⟨r,hr,?_⟩
  intro ρ pos small
  let x (v : Disk q) := ρ • v.val
  have inside (v) : x v ∈ ball (0 : V q) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg pos.le]
    exact (mul_le_of_le_one_right pos.le v.property).trans_lt small
  let time (t : unitInterval) : ℝ := 1-t.val
  have ht (t) : time t ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩
  let b (t : unitInterval) (v : Disk q) : Disk q :=
    ⟨H (time t,x v),by
      have h := ((localH _ (ht t)).2.2 _ (inside v)).1
      rw [mem_ball,dist_zero_right] at h; exact h.le⟩
  have smooth t v := ((localH _ (ht t)).2.2 _ (inside v)).2
  have emb (t) : IsEmbedding (b t) := by
    have ci : Continuous (b t) := by
      apply IsInducing.subtypeVal.continuous_iff.mpr
      exact continuous_iff_continuousAt.mpr fun v =>
        (smooth t v).1.self_of_nhds.continuousAt.comp (f := fun u => (time t,x u))
          (by unfold x; fun_prop)
    apply (ci.isClosedEmbedding _).isEmbedding
    exact fun v u h => Subtype.ext (smul_right_injective _ pos.ne'
      ((localH _ (ht t)).2.1 (inside v) (inside u) (congrArg Subtype.val h)))
  obtain ⟨B,hB,eq⟩ := varyLabels F b (by
    intro n s z t v ht' hv
    exact onLocal ((ht'.map (fun a => 1-a) (contDiff_const.sub contDiff_id)).pair
      (hv.map (fun u => ρ • u) ((contDiff_const (c := ρ)).smul contDiff_id))) H
      (smooth (t z) (v z)).1) emb (by
    intro t n s z v hv hb
    have cont : ContinuousAt (x ∘ v) z :=
      (continuousAt_const (y := ρ)).smul (continuousAt_subtype_val.comp hv)
    have e := smooth t (v z)
    have g := recoverGerm cont (fun u => H (time t,u))
      (((continuousAt_const.prodMk continuousAt_id).eventually e.1).mono
        fun u hu => hu.comp u (contDiffAt_const.prodMk contDiffAt_id)) e.2.1 hb
    exact (g.map (fun u => ρ⁻¹ • u) ((contDiff_const (c := ρ⁻¹)).smul contDiff_id)).replace
      (Eventually.of_forall fun _ => inv_smul_smul₀ pos.ne' _))
  have first : Pullback K F (B 0) := by
    apply pullShrink closed off pos (small.trans lt).le (rotate _ Q.symm)
    intro z
    refine ⟨b 0 ((rotate (k+1) Q.symm).foot z).2,?_,eq _ _⟩
    change H (time 0,x _) = _
    rw [show time 0 = 1 by simp [time],(ends _ (inside _)).2]
    change Q (ρ • Q.symm z.2.val) = _
    simp
  refine ⟨B 1,first.trans (pullPath closed B hB ?_ (rotate _ (LinearIsometryEquiv.refl ℝ _))
    (fun _ => rfl)),?_⟩
  · intro t z h
    exact disjoint_left.mp off h ⟨_,(eq t z).symm⟩
  intro z
  refine ⟨b 1 z.2,?_,eq _ _⟩
  change H (time 1,x _) = _
  rw [show time 1 = 0 by simp [time],(ends _ (inside _)).1]

theorem centralAway [NeZero k] [NeZero q] (J : Replacement a M)
    (cross : SingleCrossing J F) (closed : IsClosed K)
    (free : Disjoint K (range J.insert)) (off : Disjoint K (range F.a)) :
    ∃ (U : Framing M (k+1) q) (e : Coordinates k) (C : Axes q) (ρ b : ℝ),
      Pullback K F U ∧ Chart e ∧ 0 < ρ ∧ ρ < 1/4 ∧ 0 < b ∧ 2*b < 1 ∧
      (∀ x : Disk k, ‖x.val‖ ≤ 2*b → x.val ∈ e.target) ∧ Central J U e C ρ b := by
  obtain ⟨N,e,j,r,b,tr,ce,cj,hr,hb,h2,_,patch⟩ := normalizeAway J cross closed free off
  obtain ⟨C,hC⟩ := orient (j.symm 0) (-1) (by norm_num)
  let south (u : V q) := (-Real.sqrt (1-‖u‖^2),u)
  have pos : ∀ u ∈ ball (0 : V q) 1, 0 < 1-‖u‖^2 := by
    intro u h
    rw [mem_ball,dist_zero_right] at h
    nlinarith [norm_nonneg u]
  have smooth : NearSmooth south := ⟨_,isOpen_ball,mem_ball_self one_pos,
    (((contDiffOn_const.sub (contDiffOn_id.norm_sq ℝ)).sqrt
      (fun u hu => (pos u hu).ne')).neg).prodMk contDiffOn_id⟩
  have unit : ∀ᶠ u in 𝓝 (0 : V q), energy (south u) = 1 ∧ (south u).2 = u :=
    Eventually.mono (p := fun u => u ∈ ball (0 : V q) 1) (ball_mem_nhds _ one_pos) fun u hu =>
      ⟨by simp [south,energy,Real.sq_sqrt (pos u hu).le],rfl⟩
  obtain ⟨f,_,near,_,defm,_⟩ := transition cj C south Prod.snd smooth contDiffAt_snd
    (by simp [south,hC]) unit r hr
  obtain ⟨s,hs,loc⟩ := nhds_basis_ball.mem_iff.mp near
  obtain ⟨t,ht,path⟩ := pullDeformation closed tr.1 (defm 1 one_pos)
  obtain ⟨ρ,hρ,lim⟩ := exists_between (lt_min ht (lt_min hs (by norm_num : (0:ℝ) < 1/4)))
  obtain ⟨ht',hs',hm⟩ := (lt_min_iff.mp lim).imp_right lt_min_iff.mp
  obtain ⟨U,mv,expr⟩ := path ρ hρ ht'
  refine ⟨U,e,C,ρ,b,tr.trans mv,ce,hρ,hm,hb,h2,fun x hx => (patch x hx).1,?_⟩
  intro w z x hx y
  obtain ⟨u,hu,eq⟩ := expr (w,z)
  have hz : ρ • z.val ∈ ball (0 : V q) s := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg hρ.le]
    exact (mul_le_of_le_one_right hρ.le z.property).trans_lt hs'
  rw [eq,(patch x hx).2,hu]
  exact and_congr_right fun _ => ⟨fun h => h.symm ▸ (loc hz).2,
    fun h => Subtype.ext (C.split.injective (h.trans (loc hz).2.symm))⟩

end
open MarkedStabilization
open ReorderData.Upper (oldOpen oldCoords)
variable [NeZero k] [NeZero q]


open SignedChart PlaneChart RimData FramedFilling

omit [NeZero k] [NeZero q] in
/-- Choose the cutoff strictly before any exterior point in an extended
free chart. This choice precedes the choice of the two rounding widths. -/
theorem chartClearance (J : Replacement a M) {b : ℝ} (hb : 1 < b)
    {j : Wide (q+1) k b → M.X} (hj : Full M j)
    (extendsFree : ∀ v, j (includeWall hb v) = J.insert v)
    (cp : IsCompact K) (off : Disjoint K (range J.insert)) :
    ∃ r : ℝ, 0 < r ∧ ∀ v, j v ∈ K → r ≤ ‖v.2.val‖^2 - 1 := by
  let := M.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V (q+1)) 1
  let : CompactSpace {x : V k // ‖x‖ ≤ b} := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) b
  have compact := (cp.isClosed.preimage hj.1.continuous).isCompact
  by_cases ne : (j ⁻¹' K).Nonempty
  · obtain ⟨v,hv,lo⟩ := compact.exists_isMinOn ne
      (show Continuous (fun z : Wide (q+1) k b => ‖z.2.val‖^2 - 1) by fun_prop).continuousOn
    have gt : 1 < ‖v.2.val‖ := by
      by_contra! le
      let u : Wall (q+1) k := (v.1,⟨v.2.val,le⟩)
      exact disjoint_left.mp off hv ⟨u,(extendsFree u).symm⟩
    exact ⟨‖v.2.val‖^2 - 1,by nlinarith,fun _ h => lo h⟩
  exact ⟨1,one_pos,fun y h => (ne ⟨y,h⟩).elim⟩

theorem supportedPlane (S : Step C.outgoing D.outgoing a) (p : Prepared S.endMap N)
    (Y : Set L.X) (off : Disjoint Y (range a.a))
    (clear : ∀ v, D.outgoing.map (p.j v) ∈ (S.glue.old ∘ C.outgoing.map) '' Y →
      p.σ ≤ ‖v.2.val‖^2 - 1)
    (outside : Disjoint ((S.glue.old ∘ C.outgoing.map) '' Y) (range (D.outgoing.map ∘ p.N.a))) :
    ∃ B : PlaneChart p, Disjoint Y (range B.put) ∧
    (∀ v : Wall k (q+1), let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) ∧
    (∀ b : band p.T p.ρ, ∃ y : B.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : SurgeryData.complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val) := by
  obtain ⟨R,wall⟩ := rimChart S p
  obtain ⟨i,hi,hp⟩ := p.old.2.2.2
  let B : PlaneChart p :=
    ⟨Annulus.area p,Annulus.areaOpen,R.combined i,R.combined_product i hi hp,Annulus.area_room⟩
  refine ⟨B,disjoint_left.mpr ?_,?_,fun b =>
    ⟨Annulus.right b,rfl,i b,R.onRight i hi b,(hi b).1⟩⟩
  · rintro _ hy ⟨z,rfl⟩
    let t : SurgeryData.complement a := ⟨B.put z,by
      rintro ⟨v,_,hv⟩
      exact disjoint_left.mp off hy ⟨v,hv⟩⟩
    have hit : D.outgoing.map (S.endMap.keep t) ∈ (S.glue.old ∘ C.outgoing.map) '' Y :=
      ⟨_,hy,(S.oldEnd t).symm⟩
    rcases Annulus.sides (p := p) z with ⟨x,hx⟩ | ⟨b,hb⟩
    · obtain ⟨v,hv,hl⟩ := R.bound x t ((R.onLeft i x).symm.trans (congrArg B.put hx))
      rw [hv] at hit
      have gap := clear v hit
      have pos : 0 < p.σ := by linarith [p.cut,p.w.property]
      unfold FramedExpansion.long at hl
      nlinarith [p.large v.1.val]
    · have he : t = i b := Subtype.ext ((congrArg B.put hb).symm.trans (R.onRight i hi b))
      rw [he,(hi b).1] at hit
      exact disjoint_left.mp outside hit ⟨b.val,rfl⟩
  intro v
  obtain ⟨x,hx,he⟩ := wall v
  exact ⟨Annulus.left x,hx,(R.onLeft i x).trans he⟩


section
open FirstChart FramedExpansion Radial
open CancelData (Radius Width)
open scoped ContDiff

omit [NeZero q] in
theorem freeChart (J : Replacement a M) (cp : IsCompact K)
    (off : Disjoint K (range J.insert)) :
    ∃ (b : ℝ) (hb : 1 < b) (j : Wide (q+1) k b → M.X), Full M j ∧
      (∀ v, j (includeWall hb v) = J.insert v) ∧ ∀ v, j v ∉ K := by
  let I : Framing M (q+1) k := ⟨by have := a.dim; omega,J.insert,J.inserted,J.insertSmooth⟩
  obtain ⟨c,hc,f,hf,eq⟩ := JointTopology.Surgery.extend (NeZero.pos k) I
  obtain ⟨r,hr,lo⟩ := chartClearance J hc hf eq cp off
  obtain ⟨b,hb,lim⟩ := exists_between (lt_min hc (show 1 < Real.sqrt (r+1) by
    rw [Real.lt_sqrt (by norm_num)]; linarith))
  obtain ⟨bc,br⟩ := lt_min_iff.mp lim
  let g : {x : V k // ‖x‖ ≤ b} → {x : V k // ‖x‖ ≤ c} :=
    fun v => ⟨v.val,v.property.trans bc.le⟩
  have emb : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let i : Wide (q+1) k b → Wide (q+1) k c := Prod.map id g
  refine ⟨b,hb,f ∘ i,⟨hf.1.comp (IsEmbedding.id.prodMap emb),fun _ n s u x _ =>
    hf.2 _ n s (i ∘ u) x rfl⟩,eq,?_⟩
  intro v h
  have bound : r ≤ ‖v.2.val‖^2 - 1 := lo (i v) h
  nlinarith [v.2.property,norm_nonneg v.2.val,Real.sq_sqrt (show 0 ≤ r+1 by linarith)]

theorem expandAway (J : Replacement a M) (closed : IsClosed K)
    {m b : ℝ} {g : FramedExpansion.E (q+1) k → ℝ}
    (hg : Valid g m b) (hm : 0 < m) (hm1 : m < 1)
    (hb : 1 < b) {j : Wide (q+1) k b → M.X} (hj : Full M j)
    (hj0 : ∀ p, j (includeWall hb p) = J.insert p) (away : ∀ v, j v ∉ K) :
    ∃ H, IsAmbientIsotopy M.smooth H ∧ (∀ y ∈ K, H (1,y) = y) ∧
      ∀ y : HandleData.Sphere (q+1), ∀ x : V k, ‖x‖ ≤ m →
        ∃ v : Wide (q+1) k b, v.1 = y ∧ v.2.val = g (y.val,x) • x ∧
          H (1,J.insert (y,disk x)) = j v := by
  obtain ⟨G,hG,move⟩ := FramedExpansion.ambient J hg hm hm1 hb hj hj0
  let I : Framing M (q+1) k := ⟨by have := a.dim; omega,J.insert,J.inserted,J.insertSmooth⟩
  obtain ⟨A,_,_,hs⟩ := JointTopology.Surgery.shrinkAttachment I m hm hm1.le
  have coord (y) (v : Disk k) : (A 1).a (y,v) = J.insert (y,disk (m • v.val)) := by
    obtain ⟨z,hz,he⟩ := hs 1 (y,v)
    change z.val = (1-(1 : ℝ)+1*m) • v.val at hz
    simp only [sub_self,one_mul,zero_add] at hz
    rw [he,← hz,disk,dite_eq_left z.property]
  have clear (t) (u : Wall (q+1) k) : G (t,(A 1).a u) ∉ K := by
    obtain ⟨y,v⟩ := u
    have h : ‖m • v.val‖ ≤ m := by
      rw [norm_smul,Real.norm_of_nonneg hm.le]
      exact mul_le_of_le_one_right hm.le v.property
    obtain ⟨w,_,_,_,hw⟩ := move y _ h t
    rw [coord,hw]
    exact away w
  obtain ⟨H,hH,fix,eq⟩ := localMotion (A 1) hG closed clear
  refine ⟨H,hH,fix,?_⟩
  intro y x hx
  let u : Disk k := ⟨m⁻¹ • x,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hm,mul_one]; exact hx⟩
  have e := eq 1 (y,u)
  rw [coord,show m • u.val = x from smul_inv_smul₀ hm.ne' x] at e
  obtain ⟨v,hy,hv,_,h⟩ := move y x hx 1
  exact ⟨v,hy,by simpa using hv,e.trans h⟩

end
/-- The larger family of disks used before the final radial restriction
must also miss the designated compact set. -/
def prepareAway : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {L M : HandleData.Closed.{0} d}
    {a : Framing L k (q+1)} (J : Replacement a M) {F : Framing M (k+1) q},
    SingleCrossing J F → ∀ K : Set M.X, IsCompact K →
      Disjoint K (range J.insert) → Disjoint K (range F.a) →
      ∃ N : Framing M (k+1) q, Pullback K F N ∧
        ∃ p : Prepared J N, Disjoint K (range p.N.a) ∧
          ∀ v, p.j v ∉ K


section
open FirstChart FramedExpansion Radial
open CancelData (Width Radius)
open scoped ContDiff
set_option maxHeartbeats 5000000

/-- Construct the full preparation using a free chart whose entire image
misses K. In particular the angular and radial extensions may be chosen
independently of the old attachments. -/
theorem prepareSupported : prepareAway := by
  intro d k q _ _ L M a J F cross K cp free off
  let := M.smooth.topologicalManifold.hausdorff
  have closed := cp.isClosed
  obtain ⟨G,e,C,ρ,h,tr,ce,hρ,hu,hh,h2,inside,cen⟩ :=
    centralAway J cross closed free off
  obtain ⟨b,hb,j,hj,hj0,away⟩ := freeChart J cp free
  obtain ⟨R,hR,foot,hf,hfe,_⟩ := FirstChart.collarChart a C
  obtain ⟨σ,hσ,lim⟩ := exists_between (show (0:ℝ) < min (1/4) (min (R^2-1) (b^2-1)) by
    exact lt_min (by norm_num) (lt_min (by nlinarith) (by nlinarith)))
  obtain ⟨hs,hfR,hjb⟩ := (lt_min_iff.mp lim).imp_right lt_min_iff.mp
  let w : Width := ⟨σ/16,by positivity⟩
  let r := SCancelModel.rounding
  have hw : 8*w.val < σ := by change 8*(σ/16) < σ; linarith
  have hws : w.val < σ := by linarith [w.property]
  obtain ⟨rad,ang,l,hl,shape,balls⟩ := FramedPolar.fill (q := q) e ce r w σ hws hs
  obtain ⟨s,pos,sl⟩ := exists_between (lt_min hh hl)
  obtain ⟨sh,small⟩ := lt_min_iff.mp sl
  obtain ⟨f,g,hfg⟩ := balls s pos small
  let T : Balls k q r w := ⟨f,g,fun z hz => (hfg z hz).1,fun z hz => (hfg z hz).2.1⟩
  let A : FramedExpansion.Data k q :=
    ⟨r,w,σ,hws,hs,ang,s,pos,fun z hz =>
      canonical (hws.trans hs) hz (shape z hz).1 (shape z hz).2.1,
      fun z hz => (shape z hz).2.2⟩
  obtain ⟨m,sm,hm,hg⟩ := A.margin C hb hjb sh
  obtain ⟨H,hH,fix,move⟩ := expandAway J closed hg (pos.trans sm) (hm.trans h2) hb hj hj0 away
  obtain ⟨N,_,hn⟩ := moveFrame G hH
  have pull : Pullback K G N :=
    pullMotion tr.1 hH fix (rotate _ (LinearIsometryEquiv.refl ℝ _)) (fun z => (hn z).symm)
  let D := depth ∘ FramedExpansion.Data.label C
  have large (y) : 1 < D y := depth_bound _
  have smooth : ContDiff ℝ ∞ D := contDiff_iff_contDiffAt.mpr fun y =>
    (depth_smooth (FramedExpansion.Data.label C y) (clip_lt _)).comp y (FramedExpansion.Data.label_smooth C).contDiffAt
  have cut (y : HandleData.Sphere (q+1)) (x : V k) (hx : ‖x‖ = s) :
      long D y (A.g C (y.val,x) • x) = σ :=
    (A.long_eq C y x).trans (A.cut _ (clip_lt _) x hx)
  let n := min m l
  have sn : s < n := lt_min sm small
  have nm : n ≤ m := min_le_left _ _
  have nl : n ≤ l := min_le_right _ _
  have patch (z : Disk q) (x : V k) (hx : ‖x‖ ≤ n) :
      let Z := ρ • z.val
      let u := (e.symm x,z)
      ∃ v : Wide (q+1) k b, N.a u = j v ∧ ‖v.2.val‖ < b ∧
        C.split v.1.val = (-Real.sqrt (1-‖Z‖^2),Z) ∧
        D v.1.val = 3 - Real.sqrt (1-‖Z‖^2) ∧
        (∃ t : ℝ, 0 < t ∧ v.2.val = t • x ∧ ∃ u' : ℝ, 0 < u' ∧ (edge T ρ u).1 = u' • x) ∧
        long D v.1 v.2.val = longitude Z (edge T ρ u) ∧
        (‖x‖ = s → longitude Z (edge T ρ u) = σ) := by
    intro Z u
    have hz : ‖Z‖ ≤ 1/4 := labelBound hρ hu z
    have h3 : ‖Z‖ < 1/3 := by linarith
    obtain ⟨y,ey⟩ := angular C Z hz
    have dx : (disk x).val = x := by simp [disk,(hx.trans nm).trans (hm.trans h2).le]
    have ex : G.a u = J.insert (y,disk x) :=
      (cen _ _ _ (by rw [dx]; exact (hx.trans nm).trans hm.le) y).mpr ⟨by rw [dx],ey⟩
    obtain ⟨v,vy,vx,ev⟩ := move y x (hx.trans nm)
    have lab : FramedExpansion.Data.label C y.val = Z := by
      rw [FramedExpansion.Data.label,ey]; exact clip_small Z hz
    have eq : edge T ρ u = A.pt (Z,x) := by
      have et := (hfg Z h3).2.2.2.1 x (hx.trans nl)
      change T.toBall Z (e.symm x).val = _
      rw [show T.toBall Z (e.symm x).val = _ from et]
      rw [uniqueRadius (hws.trans hs) h3 (shape Z h3).1 _ (north_sq _)]
      rfl
    have el : long D v.1 v.2.val = longitude Z (edge T ρ u) := by
      rw [vy,vx,eq]
      exact (A.long_eq C y x).trans (by rw [lab]; rfl)
    obtain ⟨_,hp,_,bound⟩ := hg y x (hx.trans nm)
    refine ⟨v,(hn _).trans ((congrArg (fun l => H (1,l)) ex).trans ev),
      vx.symm ▸ bound,vy.symm ▸ ey,?_,⟨_,hp,vx,?_⟩,el,fun t => by rw [← el,vy,vx,cut y x t]⟩
    · rw [vy]; unfold D; rw [Function.comp_apply,lab]; rfl
    · have ht : 0 < A.t Z := (hfg Z h3).2.2.1
      have hr : 0 < A.R (Z,x) := ((graph r w Z (hws.trans hs) h3).2 _ (north_sq _)).1
      refine ⟨A.R (Z,x) * ((2/(1+‖A.t Z • x‖^2))*A.t Z),by positivity,?_⟩
      rw [eq,mul_smul,mul_smul]
      rfl
  have split (z : Wall (k+1) q) :
      (longitude (ρ • z.2.val) (edge T ρ z) ≤ σ ↔ ∃ x, ‖x‖ ≤ s ∧ z.1 = e.symm x) ∧
      (σ < longitude (ρ • z.2.val) (edge T ρ z) →
        N.a z ∈ range J.keep ∧ ∀ v, N.a z = j v → σ < long D v.1 v.2.val) := by
    have hz : ‖ρ • z.2.val‖ < 1/3 := by linarith [labelBound hρ hu z.2]
    have test := edgePolar T hz pos (shape _ hz).1 (shape _ hz).2.1 e
      (fun x hx => (hfg _ hz).2.2.2.1 x (hx.trans small.le)) z.1
    refine ⟨test,fun high => ?_⟩
    rw [hn]
    apply FramedExpansion.exclude J G cen pos sh h2 hσ hb hj hj0 large (g := A.g C)
      hH _ z (fun h => high.not_ge (test.mpr h))
    intro y x hx
    have h := hg y x (hx.trans sm.le)
    exact ⟨h.1.self_of_nhds.continuousAt.comp (f := fun u => (y.val,u))
      (continuousAt_const.prodMk continuousAt_id),h.2.1,move y x (hx.trans sm.le),cut y x⟩
  have old : oldChart J N T ρ := by
    apply FramedFilling.install T (hws.trans hs) hρ hu
    rintro z ⟨u,eu⟩
    have eq : N.a z.val = j (includeWall hb u) := eu.symm.trans (hj0 _).symm
    have neg : long D (includeWall hb u).1 (includeWall hb u).2.val ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ D u.1.val by linarith [large u.1.val])
        (sub_nonpos.mpr (pow_le_one₀ (norm_nonneg _) u.2.property))
    rcases le_or_gt (longitude (ρ • z.val.2.val) (edge T ρ z.val)) σ with h|h
    · obtain ⟨x,hx,ex⟩ := (split z.val).1.mp h
      obtain ⟨v,hv,_,_,_,_,el,_⟩ := patch z.val.2 x (hx.trans sn.le)
      have ep : z.val = (e.symm x,z.val.2) := Prod.ext ex rfl
      rw [← ep] at hv el
      rw [← hj.1.injective (hv.symm.trans eq),el] at neg
      exact (w.property.trans z.property.2).not_ge neg
    exact (hσ.trans (((split z.val).2 h).2 _ eq)).not_ge neg
  let δ : Radius := ⟨ρ/2,by constructor <;> linarith⟩
  have hd : δ.val < ρ := half_lt_self hρ
  obtain ⟨U,_,eq⟩ := shrinkFrame hρ N δ hd
  have last : Pullback K N U := by
    apply pullShrink closed pull.1 (div_pos δ.property.1 hρ) ((div_lt_one hρ).mpr hd).le
      (rotate _ (LinearIsometryEquiv.refl ℝ _))
    intro z
    obtain ⟨v,_,hv,he⟩ := eq z
    refine ⟨v,?_,he⟩
    apply smul_right_injective (V q) hρ.ne'
    rw [show (fun x : V q => ρ • x) v.val = δ.val • z.2.val from hv]; dsimp; rw [smul_smul,mul_div_cancel₀ _ hρ.ne']
  let w' : Width := ⟨δ.val^2/8,by have := δ.property.1; positivity⟩
  have thin : w'.val < δ.val^2/4 := by change δ.val^2/8 < _; nlinarith [δ.property.1]
  have room : δ.val^2 + 2*w'.val < ρ^2 := by
    change (ρ/2)^2 + 2*((ρ/2)^2/8) < ρ^2
    nlinarith
  refine ⟨U,tr.trans (pull.trans last),⟨C,e,ce,R,hR,foot,hf,hfe,b,hb,j,hj,hj0,r,σ,w,hw,hs,
    hfR,hjb,ρ,hu,δ,hd,w',thin,room,T,N,old,eq,D,smooth,large,s,n,pos,sn,nm.trans_lt
      (hm.trans h2),fun x hx => inside x (hx.trans (nm.trans hm.le)),patch,split⟩,
    pull.1,away⟩

end
/-- The first comparison only has to preserve the exterior away
from its entire rim chart and the enlarged second footprint. -/
def compareAway : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : HandleData.Closed.{0} d}
    {C : Cobordism A L} {D : Cobordism A M}
    {a : Framing L k (q+1)} {N : Framing M (k+1) q},
    Collared C → ∀ S : Step C.outgoing D.outgoing a,
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ (p : Prepared S.endMap N) (K : Set L.X), IsCompact K →
    Disjoint K (range a.a) →
    Disjoint ((S.glue.old ∘ C.outgoing.map) '' K) (range S.glue.rounding.chart) →
    ∀ B : PlaneChart p, Exterior S p B K →
    (∀ v : Wall k (q+1), let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) →
    (∀ b : band p.T p.ρ, ∃ y : B.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : SurgeryData.complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val) →
    ∃ m : SignedModel S p, ∀ y ∈ K, m.R₁.old (C.outgoing.map y) = S.glue.old (C.outgoing.map y)

def presentationAway : Prop :=
  ∀ {d k q : ℕ} [NeZero k] [NeZero q] {A L M : HandleData.Closed.{0} d}
    {C : Cobordism A L} {D : Cobordism A M}
    {a : Framing L k (q+1)} {N : Framing M (k+1) q},
    Collared C → ∀ S : Step C.outgoing D.outgoing a,
    S.glue.old ∘ C.incoming.map = D.incoming.map →
    ∀ (p : Prepared S.endMap N) (K : Set L.X), IsCompact K →
    Disjoint K (range a.a) →
    Disjoint ((S.glue.old ∘ C.outgoing.map) '' K) (range S.glue.rounding.chart) →
    ∀ B : PlaneChart p, Exterior S p B K →
    (∀ v : Wall k (q+1), let x := FirstChart.block p.axes (v.1.val,v.2.val)
      ∃ y : B.U, y.val = (x.1,x.2.2) ∧ B.put y = a.a v) →
    (∀ b : band p.T p.ρ, ∃ y : B.U, y.val = FramedFilling.flat p.T p.ρ b ∧
      ∃ t : SurgeryData.complement a, B.put y = t.val ∧ S.endMap.keep t = p.N.a b.val) →
    ∀ (w : B.WidthChoice) (G : UnionSpace w.transition),
    ∃ (c : Collared C) (e : CancelData.Width), e.val ≤ p.w.val ∧
      ∃ U : Atlas.Presentation G c e, ∀ x ∈ K,
        U.put (Domain.zero G x) = S.glue.old (C.outgoing.map x)

theorem compareOfPresentation (present : presentationAway) : compareAway := by
  intro d k q _ _ A L M C D a N c S base p K cp off rnd B clear foot disk
  obtain ⟨w⟩ := B.widthExists
  obtain ⟨G⟩ := w.glued
  obtain ⟨c',e,le,U,fix⟩ := present c S base p K cp off rnd B clear foot disk w G
  obtain ⟨m,hm⟩ := groundPresentation U le base
  exact ⟨m,fun x hx => (hm x (disjoint_left.mp clear.1 hx)).trans (fix x hx)⟩

theorem presentAway : presentationAway := by
  intro d k q _ _ A L M C D a N c S base p K _ off rnd B clear foot _ w G
  exact ⟨c,supportedPresentation c S base p K off rnd B clear foot w G⟩

theorem restoreAway (prep : prepareAway) (cmp : compareAway)
    (S : Step C.outgoing D.outgoing a) (hS : S.glue.old ∘ C.incoming.map = D.incoming.map)
    (cross : SingleCrossing S.endMap F)
    {Y : Set L.X} (cp : IsCompact Y) (off : Disjoint Y (range a.a))
    (miss : Disjoint ((S.glue.old ∘ C.outgoing.map) '' Y) (range (D.outgoing.map ∘ F.a))) :
    ∃ U : Step D.outgoing C.outgoing F, U.glue.old ∘ D.incoming.map = C.incoming.map ∧
      ∀ y ∈ Y, U.glue.old (S.glue.old (C.outgoing.map y)) = C.outgoing.map y := by
  let := C.compact
  have emb := LowerFramedMeridians.faceEmbedding C.outgoing
  have apart : Disjoint (C.outgoing.map '' Y) (range (C.outgoing.map ∘ a.a)) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    exact disjoint_left.mp off hy ⟨z,emb.injective hz⟩
  obtain ⟨R,J,eq,_,_,sub,dj,fix,_⟩ := ReorderData.Mixed.smallMixed S _
    (cp.image emb.continuous) apart
  have same (y) (hy : y ∈ Y) : R.glue.old (C.outgoing.map y) = S.glue.old (C.outgoing.map y) :=
    ReorderData.Lower.smallOff (S := S) (T := R) eq (mem_range_self y)
      (disjoint_left.mp apart (mem_image_of_mem _ hy))
  have hR : R.glue.old ∘ C.incoming.map = D.incoming.map := by
    rw [← hS]
    exact funext fun x => fix _ (C.incoming.incl x).property (ReorderData.Lower.separateEnds C x)
  let B := (R.glue.old ∘ C.outgoing.map) '' Y
  let K := D.outgoing.map ⁻¹' B
  have ck : IsCompact K := by
    let := M.closed.1
    let := D.W.smooth.topologicalManifold.hausdorff
    exact ((cp.image (R.glue.oldEmb.continuous.comp emb.continuous)).isClosed.preimage
      (LowerFramedMeridians.faceEmbedding D.outgoing).continuous).isCompact
  have no : Disjoint K (range R.endMap.insert) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,he⟩ ⟨z,rfl⟩
    obtain ⟨v,hv,_⟩ := (R.glue.meet _ _).mp (he.trans (R.newEnd z))
    exact disjoint_left.mp off hy ⟨v,emb.injective hv⟩
  have free : Disjoint K (range F.a) := by
    apply disjoint_left.mpr
    rintro _ ⟨y,hy,he⟩ ⟨z,rfl⟩
    exact disjoint_left.mp miss (mem_image_of_mem _ hy) ⟨z,he.symm.trans (same y hy)⟩
  obtain ⟨N,pull,p,avoid,clear⟩ := prep R.endMap (eq.symm ▸ cross) K ck no free
  have away (H : Framing M (k+1) q) (h : Disjoint K (range H.a)) :
      Disjoint B (range (D.outgoing.map ∘ H.a)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    exact disjoint_left.mp h hx (mem_range_self z)
  obtain ⟨l,r,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  let c : Collared C := ⟨l,r⟩
  have chart : Disjoint B (range R.glue.rounding.chart) := by
    unfold B
    rw [image_comp]
    exact dj.mono_right sub
  obtain ⟨Z,dz,wall,disk⟩ := supportedPlane R p Y off
    (fun v hv => (clear v hv).elim) (away _ avoid)
  have ext : Exterior R p Z Y := by
    refine ⟨dz,?_⟩
    intro y hy z hz he
    have mem : z ∈ K := ⟨y,hy,he⟩
    rcases hz with ⟨v,rfl⟩ | hv
    · exact clear v mem
    exact disjoint_left.mp avoid mem hv
  obtain ⟨m,mark⟩ := cmp c R hR p Y cp off chart Z ext wall disk
  obtain ⟨T,base,agree⟩ := restorePrepared m c hR cp off (away _ pull.1) mark
  obtain ⟨U,base',agree'⟩ := pull.2 T base
  refine ⟨U,base',fun y hy => ?_⟩
  let z : (oldOpen R.endMap).src := ⟨y,disjoint_left.mp off hy⟩
  have ex : D.outgoing.map ((oldOpen R.endMap).map z) = R.glue.old (C.outgoing.map y) :=
    oldCoords R z
  have mem : (oldOpen R.endMap).map z ∈ K := ⟨y,hy,ex.symm⟩
  have h := agree' _ mem
  rw [ex] at h
  rw [← same y hy,h,agree y hy]

open private JointTopology.Surgery.absorbLayer from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
theorem insertOfComparison (cmp : compareAway) : insertType := by
  intro d L N C hd T _ n i O op ne away above
  obtain ⟨P,sub,sup,build⟩ := localizedFeet hd T i O op ne away above
  let := T.middle.closed.1
  have foot : Disjoint Oᶜ (range P.foot.a) := by
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨z,rfl⟩
    apply hy
    rw [P.roundFoot.wallEq]
    exact sub (mem_range_self _)
  have miss : Disjoint ((P.S.glue.old ∘ T.lower.outgoing.map) '' Oᶜ)
      (range (P.D.outgoing.map ∘ P.link.b.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    have h := sup (P.link.b.a z) (Or.inl (mem_range_self z))
    change P.D.outgoing.map (P.link.b.a z) = P.S.glue.old (T.lower.outgoing.map y) at hz
    rw [hz] at h
    rcases h with ⟨v,hv⟩ | ⟨x,hx⟩
    · obtain ⟨w,hw,_⟩ := (P.S.glue.meet _ _).mp hv.symm
      exact Set.disjoint_left.mp foot hy
        ⟨w,(LowerFramedMeridians.faceEmbedding T.lower.outgoing).injective hw⟩
    · exact hy (sub ⟨x,(LowerFramedMeridians.faceEmbedding T.lower.outgoing).injective
        (P.S.glue.oldEmb.injective hx)⟩)
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm] at hb
  subst d
  obtain ⟨U,up,fix⟩ := restoreAway (C := P.cutBody) (D := P.D) (q := b+3)
    (F := P.link.b) prepareSupported cmp P.S P.base (SingleCrossing.bridge (P.link.cross rfl))
    op.isClosed_compl.isCompact foot miss
  obtain ⟨f,hf,tf,bf⟩ := JointTopology.Surgery.absorbLayer
    (I := T.initial) (C := T.intermediate) T.lower T.lowerBase
  obtain ⟨R,old⟩ := carryLast (D := P.cutBody) (C := T.intermediate) U hf
    (show f ∘ P.bottom.map = T.intermediate.incoming.map by
      rw [P.bottomMap,← Function.comp_assoc,bf])
  refine ⟨P,build R ?_ ?_⟩
  · rw [old,Function.comp_assoc,up]
    change f ∘ P.bottom.map = _
    rw [P.bottomMap,← Function.comp_assoc,bf]
  intro m hm z
  have hy : m.1.a z ∈ Oᶜ := fun h => disjoint_left.mp (away m hm) h (mem_range_self z)
  rw [old,Function.comp_apply]
  exact ((congrFun tf _).symm.trans (congrArg f (fix _ hy).symm))

/-- Insert the cancelling pair and lift all the original upper feet. -/
theorem insert : insertType :=
  insertOfComparison (compareOfPresentation presentAway)

end IndexGeometry.TOP08.LocalizedPairInsertion



