import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryRegularLevels
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.STraceLocal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_1
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps
import Mathlib.Data.List.Forall2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SMixedLowerSwap
import Mathlib.Topology.Separation.Regular

noncomputable section
namespace JointTopology.ReorderData.Mixed
open HandleData SurgeryData Set Topology
universe u
variable {d k q r t : ℕ} {L M N : Closed.{u} d} {W Y Z : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face Z N}
  {f : W.X → Y.X} {ms : List (Mark L Y k q)}

private theorem compactHandle (k q : ℕ) : CompactSpace (Handle k q) := by
  have hd (n : ℕ) : CompactSpace (Disk n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1
  let := hd k
  let := hd q
  exact inferInstanceAs (CompactSpace (Disk k × Disk q))

/-- Track the accumulated blocks as a single compact set whose pullback to
the original level is contained in the union of the attaching regions. -/
theorem compactBlocks (p : Batch F k q G f ms) :
    IsEmbedding f ∧ ∃ K : Set Y.X, IsCompact K ∧ Kᶜ ⊆ range f ∧
      (∀ m ∈ ms, range m.2 ⊆ K) ∧
      ∀ x, f (F.map x) ∈ K → ∃ m ∈ ms, x ∈ range m.1.a := by
  induction p with
  | start G f hf hG =>
    obtain ⟨cf,g,cg,inv,sur⟩ := hf
    have ef : IsEmbedding f := IsEmbedding.of_comp
      (continuous_iff_continuousAt.mpr fun x => (cf x).1)
      (show Continuous g from continuous_iff_continuousAt.mpr fun y => (cg y).1)
      (by rw [inv.id]; exact IsEmbedding.id)
    exact ⟨ef, ∅, isCompact_empty, by rw [sur.surjective.range_eq]; exact subset_univ _,
      by simp, by simp⟩
  | @add X A H g ls prev Y M G a b step transport apart loc ih =>
    obtain ⟨inj,K,ck,cover,sub,back⟩ := ih
    let := compactHandle k q
    refine ⟨step.glue.oldEmb.comp inj,
      range step.glue.block ∪ step.glue.old '' K,
      (isCompact_range step.glue.blockEmb.continuous).union
        (ck.image step.glue.oldEmb.continuous), ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨z,rfl⟩ := step.glue.quotientMap.surjective y
      cases z with
      | inr z => exact False.elim (hy (Or.inl (mem_range_self z)))
      | inl z =>
        obtain ⟨x,rfl⟩ := cover (a := z) (fun hz => hy (Or.inr ⟨z,hz,rfl⟩))
        exact ⟨x,rfl⟩
    · intro m hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact subset_union_left
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hm
      rintro _ ⟨z,rfl⟩
      exact Or.inr ⟨_,sub n hn (mem_range_self z),rfl⟩
    · intro x hx
      rcases hx with ⟨z,hz⟩ | ⟨y,hy,ey⟩
      · obtain ⟨w,hw,_⟩ := (step.glue.meet _ _).mp hz.symm
        have eq := inj.injective ((congrFun transport w).symm.trans hw)
        exact ⟨_,List.mem_cons_self,w,F.embedding.2.1 (Subtype.ext eq)⟩
      · have eq : y = g (F.map x) := step.glue.oldEmb.injective ey
        obtain ⟨n,hn,mem⟩ := back x (eq ▸ hy)
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_map_of_mem hn),mem⟩

/-- Separate the complete blocks, including the parts below the marked
level. The interiors are available for subsequent localization. -/
theorem separateMixedBlocks [CompactSpace Z.X] (p : Batch F k q G f ms)
    {c : Framing M r t} (V : Step G J c) (b : Framing L r t)
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a)
    (avoid : ∀ l : Fin ms.length, Disjoint (range b.a) (range (ms.get l).1.a)) :
    ∃ K U : Set Z.X, IsClosed K ∧ IsClosed U ∧ Disjoint K U ∧
      (∀ l : Fin ms.length, range (V.glue.old ∘ (ms.get l).2) ⊆ interior K) ∧
      range V.glue.block ⊆ interior U := by
  let := Z.smooth.topologicalManifold.hausdorff
  let := compactHandle r t
  obtain ⟨_,B,cb,_,sub,back⟩ := compactBlocks p
  have dis : Disjoint (V.glue.old '' B) (range V.glue.block) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    obtain ⟨w,hw,_⟩ := (V.glue.meet _ _).mp hz.symm
    have eq : f (F.map (b.a w)) = y := (congrFun lift w).symm.trans hw
    obtain ⟨m,hm,mem⟩ := back (b.a w) (eq.symm ▸ hy)
    obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hm
    exact Set.disjoint_left.mp (avoid l) (mem_range_self w) mem
  have cl := (cb.image V.glue.oldEmb.continuous).isClosed
  have cu := (isCompact_range V.glue.blockEmb.continuous).isClosed
  obtain ⟨D,od,sd,cd⟩ := normal_exists_closure_subset cl cu.isOpen_compl
    (Set.disjoint_left.mp dis)
  obtain ⟨A,oa,sa,ca⟩ := normal_exists_closure_subset cu isClosed_closure.isOpen_compl
    (fun _ hx hy => cd hy hx)
  refine ⟨closure D,closure A,isClosed_closure,isClosed_closure,
    Set.disjoint_right.mpr ca,?_,sa.trans (interior_maximal subset_closure oa)⟩
  intro l
  rintro _ ⟨z,rfl⟩
  exact interior_maximal subset_closure od (sd
    ⟨_,sub _ (List.get_mem ms l) (mem_range_self z),rfl⟩)

/-- Chart points over a square in the original angle. No assertion is
made that the rounding homeomorphism is fixed beyond this square. -/
def seamPoints {a : Wall k q → W.X} (A : Attachment W Y a) (δ : ℝ) : Set Y.X :=
  {y | ∃ (z : Rim k q) (v : angle A.rounding.radius),
    v.val ∈ square δ ∧ A.rounding.chart (z,A.rounding.change v) = y}

theorem seamPoints_mono {a : Wall k q → W.X} (A : Attachment W Y a)
    {δ ε : ℝ} (h : δ ≤ ε) : seamPoints A δ ⊆ seamPoints A ε := by
  rintro _ ⟨z,v,hv,rfl⟩
  exact ⟨z,v,⟨hv.1.trans_le h,hv.2.trans_le h⟩,rfl⟩

theorem localizeSeam {a : Wall k q → W.X} (A : Attachment W Y a)
    {O : Set Y.X} (op : IsOpen O) (sub : range A.block ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ seamPoints A δ ⊆ O := by
  have hc (n : ℕ) : CompactSpace (HandleData.Sphere n) := by
    apply isCompact_iff_compactSpace.mp
    simpa [Metric.sphere] using! isCompact_sphere (0 : V n) 1
  let := hc k
  let := hc q
  let R := A.rounding
  have h : 0 < R.radius := R.pos.trans R.small
  let v : angle R.radius := ⟨(0,0),⟨by simpa using h,by simpa using h⟩,Or.inl le_rfl⟩
  let g : Rim k q × angle R.radius → Y.X := fun p => R.chart (p.1,R.change p.2)
  have cg : Continuous g := R.product.1.continuous.comp
    (continuous_fst.prodMk (R.change.continuous.comp continuous_snd))
  have center : (univ : Set (Rim k q)) ×ˢ {v} ⊆ g ⁻¹' O := by
    rintro ⟨z,w⟩ ⟨_,hw⟩
    obtain rfl : w = v := hw
    let u : quadrant R.radius := ⟨(0,0),v.property.1,le_rfl,le_rfl⟩
    exact sub ⟨_,R.blockChart (z,u)⟩
  obtain ⟨D,B,_,ob,hd,hb,box⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (op.preimage cg) center
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp (ob.mem_nhds (hb (mem_singleton v)))
  refine ⟨δ,pos,?_⟩
  rintro _ ⟨z,w,hw,rfl⟩
  apply box (a := (z,w))
  refine ⟨hd (mem_univ z),ball ?_⟩
  change dist w.val ((0,0) : Plane) < δ
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  simpa [square] using hw

/-- Transport small seam neighborhoods through all later quotient maps. -/
def batchSeams {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (p : Batch F k q G f ms) (δ : ℝ) : Set Y.X :=
  match p with
  | .start _ _ _ _ => ∅
  | .add prev _ _ step _ _ _ =>
    step.glue.old '' batchSeams prev δ ∪ seamPoints step.glue δ

theorem localizeBatch (p : Batch F k q G f ms) {O : Set Y.X} (op : IsOpen O)
    (sub : ∀ m ∈ ms, range m.2 ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ≤ δ, batchSeams p ε ⊆ O := by
  induction p with
  | start => exact ⟨1,one_pos,fun _ _ => empty_subset _⟩
  | add prev a b step transport apart loc ih =>
    obtain ⟨δ,pos,hδ⟩ := localizeSeam step.glue op (sub _ List.mem_cons_self)
    obtain ⟨η,po,hη⟩ := ih (op.preimage step.glue.oldEmb.continuous) (by
      intro m hm
      rintro _ ⟨z,rfl⟩
      exact sub _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)) (mem_range_self z))
    refine ⟨min δ η,lt_min pos po,fun ε he => ?_⟩
    rw [batchSeams]
    refine union_subset ?_ ((seamPoints_mono _ (le_min_iff.mp he).1).trans hδ)
    rintro _ ⟨x,hx,rfl⟩
    exact hη ε (le_min_iff.mp he).2 hx

/-- A single radius works simultaneously on both sides of the exchange,
including all transported lower seams. -/
theorem mixedNeighborhoods [CompactSpace Z.X] (p : Batch F k q G f ms)
    {c : Framing M r t} (V : Step G J c) (b : Framing L r t)
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a)
    (avoid : ∀ l : Fin ms.length, Disjoint (range b.a) (range (ms.get l).1.a)) :
    ∃ (K U : Set Z.X) (δ : ℝ), IsClosed K ∧ IsClosed U ∧ Disjoint K U ∧
      (∀ l : Fin ms.length, range (V.glue.old ∘ (ms.get l).2) ⊆ interior K) ∧
      range V.glue.block ⊆ interior U ∧ 0 < δ ∧
      ∀ ε ≤ δ, V.glue.old '' batchSeams p ε ⊆ interior K ∧
        seamPoints V.glue ε ⊆ interior U := by
  obtain ⟨K,U,ck,cu,dis,lo,hi⟩ := separateMixedBlocks p V b lift avoid
  obtain ⟨δ,pos,hδ⟩ := localizeSeam V.glue isOpen_interior hi
  obtain ⟨η,po,hη⟩ := localizeBatch p (isOpen_interior.preimage V.glue.oldEmb.continuous)
    (O := V.glue.old ⁻¹' interior K) (by
      intro m hm
      obtain ⟨l,rfl⟩ := List.mem_iff_get.mp hm
      rintro _ ⟨z,rfl⟩
      exact lo l (mem_range_self z))
  refine ⟨K,U,min δ η,ck,cu,dis,lo,hi,lt_min pos po,fun ε he =>
    ⟨?_,(seamPoints_mono _ (le_min_iff.mp he).1).trans hδ⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact hη ε (le_min_iff.mp he).2 hx

/-- Local exchange data along a batch. At each stage only the last lower
attachment is exchanged with the next upper operation. The base case
absorbs the change of coordinates in Batch.start. -/
def Squares (b : Framing L r t)
    {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (p : Batch F k q G f ms)
    {Z : Body.{u} (d+1)} {N : Closed.{u} d} {J : Face Z N}
    {c : Framing M r t} (V : Step G J c) : Prop :=
  match p with
  | .start _ g _ _ => ∃ T : Step F J b, T.glue.old = V.glue.old ∘ g
  | @Batch.add _ _ _ _ _ _ X A H g ls prev _ _ _ _ a P _ _ _ =>
    ∃ (Z' : Body.{u} (d+1)) (N' : Closed.{u} d) (J' : Face Z' N')
      (c' : Framing A r t) (V' : Step H J' c')
      (a' : Framing N' k q) (Q : Step J' J a'),
      J'.map ∘ a'.a = V'.glue.old ∘ H.map ∘ a.a ∧
      Q.glue.old ∘ V'.glue.old = V.glue.old ∘ P.glue.old ∧
      Q.glue.block = V.glue.old ∘ P.glue.block ∧
      Q.glue.rounding.zone ⊆ V.glue.old '' P.glue.rounding.zone ∧
      Squares b prev V'

variable {B : Closed.{u} d} {U : Body.{u} (d+1)} {E : Face U B}
  {b : Framing L r t} {c : Framing M r t}

private theorem passFoot (T : Step F E b) (a : Framing L k q)
    (ha : Disjoint (range b.a) (range a.a)) :
    ∃ a' : Framing B k q, E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a := by
  let g : Wall k q → SurgeryData.complement b := fun x =>
    ⟨a.a x,by
      rintro ⟨y,_,hy⟩
      exact Set.disjoint_right.mp ha (mem_range_self x) ⟨y,hy⟩⟩
  have eg : IsEmbedding g := (IsEmbedding.subtypeVal.of_comp_iff (f := g)).mp a.emb
  refine ⟨⟨a.dim,T.endMap.keep ∘ g,T.endMap.kept.comp eg,?_⟩,funext fun x => T.oldEnd (g x)⟩
  intro z n s u x hx
  exact (a.smooth z n s u x hx).trans (T.endMap.keepSmooth _ n s (g ∘ u) x rfl)

/-- The simultaneous marking comparisons needed when appending another
lower operation to an already exchanged prefix. -/
def Exchanged (b : Framing L r t) (p : Batch F k q G f ms) (V : Step G J c) : Prop :=
  ∃ (U : Body.{u} (d+1)) (B : Closed.{u} d) (E : Face U B) (T : Step F E b)
    (g : U.X → Z.X) (ns : List (Mark B Z k q)) (p' : Batch E k q J g ns),
    g ∘ T.glue.old = V.glue.old ∘ f ∧
    List.Forall₂ (fun m n =>
      E.map ∘ n.1.a = T.glue.old ∘ F.map ∘ m.1.a ∧
      n.2 = V.glue.old ∘ m.2 ∧
      m.2 '' freeFace k q ⊆ range G.map) ms ns ∧
    ∀ (a : Framing L k q) (a' : Framing B k q),
      E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a →
      zone p' a' ⊆ V.glue.old '' zone p a

private theorem framing_eq {a a' : Framing L k q} (h : a.a = a'.a) : a = a' := by
  cases a
  cases a'
  congr

set_option maxHeartbeats 1200000 in
theorem exchangeBatch (p : Batch F k q G f ms) (V : Step G J c)
    (avoid : ∀ m ∈ ms, Disjoint (range b.a) (range m.1.a))
    (sq : Squares b p V) : Exchanged b p V := by
  induction p generalizing Z N with
  | start G f hf hG =>
    rw [Squares] at sq
    obtain ⟨T,ht⟩ := sq
    have h : IsSmooth Z.smooth Z.smooth id :=
      SmoothManifolds.manifoldContDiff_id _ _ Z.smooth.smoothStructure.property.1
    refine ⟨Z,N,J,T,id,[],.start J id ⟨h,id,h,fun _ => rfl,fun _ => rfl⟩ rfl,
      ht,.nil,fun _ _ _ => empty_subset _⟩
  | @add X A H g ls prev Y M G a a₀ P tr apart loc ih =>
    rw [Squares] at sq
    obtain ⟨Z',N',J',c',V',a',Q,qt,base,block,small,rest⟩ := sq
    obtain ⟨U,B,E,T,h,ns,p',old,rel,zones⟩ :=
      ih V' (fun m hm => avoid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))) rest
    obtain ⟨a₁,eq⟩ := passFoot T a (avoid _ List.mem_cons_self)
    have inj : Function.Injective (T.glue.old ∘ F.map) :=
      T.glue.oldEmb.injective.comp (Subtype.val_injective.comp F.embedding.2.1)
    have trans : J'.map ∘ a'.a = h ∘ E.map ∘ a₁.a := by
      rw [qt,tr,eq,← Function.comp_assoc h,old]
      rfl
    have props (n : Mark B Z' k q) (hn : n ∈ ns) :
        Disjoint (range a₁.a) (range n.1.a) ∧
        Disjoint (range (Q.glue.old ∘ n.2)) Q.glue.rounding.zone := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hn
      have hi : i.val < ls.length := rel.length_eq.symm ▸ i.isLt
      obtain ⟨foot,bl,_⟩ := rel.get hi i.isLt
      have mem := List.get_mem ls ⟨i.val,hi⟩
      constructor
      · apply Set.disjoint_left.mpr
        rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
        have e := (congrFun foot y).symm.trans ((congrArg E.map hy).trans (congrFun eq x))
        exact Set.disjoint_left.mp (apart _ mem) (mem_range_self x) ⟨y,inj e⟩
      · apply Set.disjoint_left.mpr
        rintro _ ⟨x,rfl⟩ hx
        obtain ⟨y,hy,ey⟩ := small hx
        rw [bl,← Function.comp_assoc,base] at ey
        exact Set.disjoint_left.mp (loc _ mem) (mem_range_self x)
          (by rw [V.glue.oldEmb.injective ey] at hy; exact hy)
    refine ⟨U,B,E,T,_,_,.add p' a₁ a' Q trans (fun n hn => (props n hn).1)
      (fun n hn => (props n hn).2),?_,?_,?_⟩
    · rw [Function.comp_assoc,old,← Function.comp_assoc,base]
      rfl
    · refine .cons ⟨eq,block,?_⟩ ?_
      · rintro _ ⟨z,hz,rfl⟩
        exact ⟨_,P.newEnd (⟨z.2.val,hz⟩,z.1)⟩
      rw [List.forall₂_map_left_iff,List.forall₂_map_right_iff]
      refine List.forall₂_of_length_eq_of_get rel.length_eq ?_
      intro i hi hj
      obtain ⟨foot,bl,surv⟩ := rel.get hi hj
      refine ⟨foot,?_,?_⟩
      · change Q.glue.old ∘ (ns.get _).2 = _
        rw [bl,← Function.comp_assoc,base]
        rfl
      · rintro _ ⟨z,hz,rfl⟩
        obtain ⟨x,hx⟩ := surv ⟨z,hz,rfl⟩
        have keep : x ∈ SurgeryData.complement a₀ := by
          rintro ⟨w,_,rfl⟩
          obtain ⟨_,K,_,_,sub,back⟩ := compactBlocks prev
          have eqw : g (F.map (a.a w)) = (ls.get ⟨i,hi⟩).2 z :=
            (congrFun tr w).symm.trans hx
          obtain ⟨m,hm,hw⟩ := back (a.a w) (eqw.symm ▸
            sub _ (List.get_mem ls ⟨i,hi⟩) (mem_range_self z))
          exact Set.disjoint_left.mp (apart _ hm) (mem_range_self w) hw
        exact ⟨_,(P.oldEnd ⟨x,keep⟩).trans (congrArg P.glue.old hx)⟩
    · intro l l' el
      rw [zone,zone]
      rintro _ (⟨y,hy,rfl⟩ | ⟨he,hz⟩)
      · obtain ⟨x,hx,rfl⟩ := zones l l' el hy
        exact ⟨_,Or.inl ⟨x,hx,rfl⟩,(congrFun base x).symm⟩
      · subst l'
        have e : a = l := framing_eq (funext fun x =>
          inj (congrFun (eq.symm.trans el) x))
        obtain ⟨x,hx,rfl⟩ := small hz
        exact ⟨x,Or.inr ⟨e,hx⟩,rfl⟩

/-- Specialize the exchanged batch to the two labelled layers. -/
theorem finishExchange :
  ∀ {d k : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}, 1 ≤ k → k < d →
  ∀ (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower),
  let H := P.lower
  let F := P.initial.outgoing
  let I := {j : Index H // j ≠ i}
  let q := d+1-k
  (∃ j : Index H, j ≠ i) →
  let c := (P.upper.marks.get (m.partner i)).1
  ∀ (N : Closed.{u} d) (D : Cobordism A N) (_L : Collared D)
    (Supper : Step P.intermediate.outgoing D.outgoing c),
    Supper.glue.old ∘ P.intermediate.incoming.map = D.incoming.map →
    Disjoint (closure Supper.glue.rounding.zone) (range D.incoming.map) →
  ∀ (e : PatchMap P.middle N), e.src = (range c.a)ᶜ →
    (∀ x : e.src, D.outgoing.map (e.map x) =
      Supper.glue.old (P.intermediate.outgoing.map x.val)) →
  ∀ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
    (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
    (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
    (α : I ≃ Fin ms.length),
    let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
    (f ∘ S.glue.old ∘ P.initial.incoming.map = H.beforeStrip ∘ P.initial.incoming.map ∧
    (∀ j : I, E.map ∘ (ms.get (α j)).1.a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a) ∧
    (∀ j : I, ∀ y : P.middle.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      H.outgoing.map y = (ms.get (α j)).2 z) ∧
    ∀ j : I, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val) →
  ∀ (V : Step H.outgoing D.outgoing c),
    V.glue.old ∘ H.beforeStrip ∘ P.initial.incoming.map = D.incoming.map →
    (∀ x : e.src, D.outgoing.map (e.map x) = V.glue.old (H.outgoing.map x.val)) →
  ∀ (b : Framing X (k+1) (d-k)),
    H.outgoing.map ∘ c.a = f ∘ E.map ∘ b.a →
    (∀ l : Fin ms.length, Disjoint (range b.a) (range (ms.get l).1.a)) →
  Exchanged b p V →
  ∃ (Y : Body.{u} (d+1)) (B₁ : Closed.{u} d) (G : Face Y B₁)
    (T : Step E G b) (H₁ : HandleLayer G D.outgoing k q) (β : I ≃ Index H₁),
    H₁.old ∘ T.glue.old ∘ S.glue.old ∘ P.initial.incoming.map = D.incoming.map ∧
    (∀ j, G.map ∘ (H₁.marks.get (β j)).1.a =
      T.glue.old ∘ E.map ∘ (ms.get (α j)).1.a) ∧
    (∀ j, ∀ z ∈ freeFace k q, ∃ x : e.src,
      H.outgoing.map x.val = (H.marks.get j.val).2 z ∧
      H₁.outgoing.map (e.map x) = (H₁.marks.get (β j)).2 z) ∧
    ∀ j (x : e.src), e.map x ∈ collarSet H₁ (β j) →
      x.val ∈ faceSet H j.val ∪ collarSet H j.val := by
  intro d k A B C hk hd P m i H F I q many c N D L Supper base dis e src eco
    U X E S f ms p α R split V vb coord b lift avoid ex
  obtain ⟨initial,_,faces,collars⟩ := split
  obtain ⟨Y,B₁,G,T,g,ns,p',old,rel,zones⟩ := ex
  let H₁ : HandleLayer G D.outgoing k q := ⟨H.dim,D.W,D.outgoing,g,ns,p',id,.skip⟩
  let β : I ≃ Index H₁ := α.trans (finCongr rel.length_eq)
  have labels (j : I) :
      G.map ∘ (ns.get (β j)).1.a = T.glue.old ∘ E.map ∘ (ms.get (α j)).1.a ∧
      (ns.get (β j)).2 = V.glue.old ∘ (ms.get (α j)).2 ∧
      (ms.get (α j)).2 '' freeFace k q ⊆ range H.outgoing.map :=
    rel.get (α j).isLt (β j).isLt
  refine ⟨Y,B₁,G,T,H₁,β,?_,fun j => (labels j).1,?_,?_⟩
  · funext a
    exact (congrFun old (S.glue.old (P.initial.incoming.map a))).trans
      ((congrArg V.glue.old (congrFun initial a)).trans (congrFun vb a))
  · intro j z hz
    obtain ⟨y,hy⟩ := (labels j).2.2 ⟨z,hz,rfl⟩
    have orig := (faces j y z hz).mpr hy
    have inside : y ∈ e.src := by
      rw [src]
      intro hc
      exact Set.disjoint_left.mp (m.apart i j.val j.property) hc (Or.inl ⟨z,hz,orig.symm⟩)
    refine ⟨⟨y,inside⟩,orig,?_⟩
    change D.outgoing.map (e.map ⟨y,inside⟩) = (ns.get (β j)).2 z
    rw [coord,(labels j).2.1]
    exact congrArg V.glue.old hy
  · intro j x hx
    have mem := zones _ _ (labels j).1 hx
    change D.outgoing.map (e.map x) ∈ V.glue.old '' zone p (ms.get (α j)).1 at mem
    rw [coord] at mem
    obtain ⟨y,hy,ey⟩ := mem
    rw [V.glue.oldEmb.injective ey] at hy
    exact collars j hy

/-- Recover the framing just before the last lower step. The whole wall,
including its rim, lies on the kept side. -/
theorem precedingFoot {a : Framing L k q} (P : Step F G a)
    (u : Wall r t → L.X) (c : Framing M r t)
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ u)
    (miss : Disjoint (range u) (range a.a)) :
    ∃ c₀ : Framing L r t, c₀.a = u := by
  let l : Wall r t → SurgeryData.complement a := fun w => ⟨u w,by
    rintro ⟨z,_,hz⟩
    exact Set.disjoint_left.mp miss (mem_range_self w) ⟨z,hz⟩⟩
  have eq : P.endMap.keep ∘ l = c.a := by
    funext w
    apply G.embedding.2.1
    apply Subtype.ext
    exact (P.oldEnd (l w)).trans (congrFun lift w).symm
  have el : IsEmbedding l := P.endMap.kept.of_comp_iff.mp (by rw [eq]; exact c.emb)
  refine ⟨⟨c.dim,u,IsEmbedding.subtypeVal.comp el,?_⟩,rfl⟩
  intro z n s h x hx
  have hc := c.smooth z n s h x hx
  rw [← eq, Function.comp_assoc] at hc
  exact hc.trans (P.endMap.keepSmooth _ n s (l ∘ h) x rfl).symm

/-- Lift through the final attachment even if the common starting face
is separated from it by a nonempty prefix. -/
theorem liftPastLast {a : Framing L k q} {a₀ : Framing M k q}
    (prev : Batch F k q G f ms) (P : Step G J a₀)
    (tr : G.map ∘ a₀.a = f ∘ F.map ∘ a.a)
    (b : Framing L r t) (c : Framing N r t)
    (lift : J.map ∘ c.a = P.glue.old ∘ f ∘ F.map ∘ b.a)
    (miss : Disjoint (range b.a) (range a.a)) :
    ∃ c₀ : Framing M r t, G.map ∘ c₀.a = f ∘ F.map ∘ b.a ∧
      Disjoint (range c₀.a) (range a₀.a) := by
  have inj : Function.Injective (f ∘ F.map) :=
    (compactBlocks prev).1.injective.comp (Subtype.val_injective.comp F.embedding.2.1)
  have dis : Disjoint (range (f ∘ F.map ∘ b.a)) (range (G.map ∘ a₀.a)) := by
    rw [tr]
    apply Set.disjoint_left.mpr
    rintro _ ⟨w,rfl⟩ ⟨z,hz⟩
    exact Set.disjoint_left.mp miss (mem_range_self w) ⟨z,inj hz⟩
  have kept (w) : (f ∘ F.map ∘ b.a) w ∈ range G.map := by
    obtain ⟨s,hs⟩ := P.endMap.quotientMap.surjective (c.a w)
    cases s with
    | inl y =>
      change P.endMap.keep y = c.a w at hs
      exact ⟨y.val,P.glue.oldEmb.injective ((P.oldEnd y).symm.trans
        ((congrArg J.map hs).trans (congrFun lift w)))⟩
    | inr y =>
      change P.endMap.insert y = c.a w at hs
      have hh := (congrFun lift w).symm.trans
        ((congrArg J.map hs.symm).trans (P.newEnd y))
      obtain ⟨z,hz,_⟩ := (P.glue.meet _ _).mp hh
      exact False.elim (Set.disjoint_left.mp dis (mem_range_self w) ⟨z,hz⟩)
  choose u hu using kept
  have eq : G.map ∘ u = f ∘ F.map ∘ b.a := funext hu
  have avoid : Disjoint (range u) (range a₀.a) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨w,rfl⟩ ⟨z,hz⟩
    exact Set.disjoint_left.mp dis (mem_range_self w)
      ⟨z,(congrArg G.map hz).trans (hu w)⟩
  obtain ⟨c₀,hc⟩ := precedingFoot P u c (by rw [eq]; exact lift) avoid
  exact ⟨c₀,by rw [hc,eq],by rw [hc]; exact avoid⟩

/-- Compactness also descends through an attachment. Only the closed
wall in the new block lies over the old summand. -/
theorem compactSource [CompactSpace Y.X] {a : Wall k q → W.X}
    (P : Pushout W Y a) : CompactSpace W.X := by
  have cl : IsClosed (range P.old) := by
    apply ((isQuotientMap_iff_isClosed.mp P.quotientMap).2 _).mpr
    rw [isClosed_sum_iff]
    constructor
    · change IsClosed (P.old ⁻¹' range P.old)
      rw [preimage_range]
      exact isClosed_univ
    · change IsClosed (P.block ⁻¹' range P.old)
      have eq : P.block ⁻¹' range P.old = {x | ‖x.1.val‖ = 1} := by
        ext x
        constructor
        · rintro ⟨y,hy⟩
          obtain ⟨w,_,rfl⟩ := (P.meet _ _).mp hy
          exact w.1.property
        · intro hx
          let w : Wall k q := (⟨x.1.val,hx⟩,x.2)
          exact ⟨_,(P.meet _ _).mpr ⟨w,rfl,rfl⟩⟩
      rw [eq]
      exact isClosed_eq continuous_fst.subtype_val.norm continuous_const
  constructor
  rw [P.oldEmb.isCompact_iff,image_univ]
  exact cl.isCompact

/-- Full region needed by the attachment exchange, including the chart
outside the open zone. -/
def region {a : Wall k q → W.X} (P : Attachment W Y a) : Set Y.X :=
  range P.block ∪ range P.rounding.chart

def batchRegion {Y : Body.{u} (d+1)} {M : Closed.{u} d} {G : Face Y M}
    {f ms} (p : Batch F k q G f ms) : Set Y.X :=
  match p with
  | .start _ _ _ _ => ∅
  | .add prev _ _ P _ _ _ => P.glue.old '' batchRegion prev ∪ region P.glue

/-- Separation descends to the preceding body by pulling back both
closed sets through the reordered last lower operation. -/
theorem pullSeparation {X R : Body.{u} (d+1)} {A D : Closed.{u} d}
    {H : Face X A} {I : Face R D} {g ls} (p : Batch F k q H g ls)
    {a : Framing A k q} (P : Step H G a) (V : Step G J c)
    {c' : Framing A r t} (V' : Step H I c') {a' : Framing D k q} (Q : Step I J a')
    (comm : Q.glue.old ∘ V'.glue.old = V.glue.old ∘ P.glue.old)
    {K O : Set Z.X} (ck : IsClosed K) (co : IsClosed O) (dis : Disjoint K O)
    (lo : V.glue.old '' (P.glue.old '' batchRegion p) ⊆ K)
    (hi : Q.glue.old '' region V'.glue ⊆ O) :
    ∃ K' O' : Set R.X, IsClosed K' ∧ IsClosed O' ∧ Disjoint K' O' ∧
      V'.glue.old '' batchRegion p ⊆ K' ∧ region V'.glue ⊆ O' := by
  refine ⟨Q.glue.old ⁻¹' K,Q.glue.old ⁻¹' O,ck.preimage Q.glue.oldEmb.continuous,
    co.preimage Q.glue.oldEmb.continuous,dis.preimage _,?_,fun x hx => hi ⟨x,hx,rfl⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  exact lo ⟨_,⟨x,hx,rfl⟩,(congrFun comm x).symm⟩

/-- Precomposing the old branch of a quotient with any homeomorphism
preserves the quotient topology. -/
private theorem sumReindex {X Y Z : Type u} {D : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace D]
    {j : Y → Z} {l : D → Z} (q : IsQuotientMap (Sum.elim j l)) (e : X ≃ₜ Y) :
    IsQuotientMap (Sum.elim (j ∘ e) l) := by
  have eq : Sum.elim (j ∘ e) l = Sum.elim j l ∘ (e.sumCongr (Homeomorph.refl D)) := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact q.comp (Homeomorph.isQuotientMap _)

/-- Reparametrize the kept piece by the full level homeomorphism. Both
the inserted face and the signed seam retain their coordinates. -/
theorem reindexReplacement (R : Replacement c N) (e : L.X ≃ₜ M.X)
    (he : ∀ z, matchesAt (charts L.smooth) (charts M.smooth) e z)
    (foot : e ∘ b.a = c.a) :
    ∃ S : Replacement b N, S.insert = R.insert ∧
      ∀ x, ∃ y : SurgeryData.complement c, e x.val = y.val ∧ S.keep x = R.keep y := by
  have eq : SurgeryData.complement b = e ⁻¹' SurgeryData.complement c := by
    unfold SurgeryData.complement
    rw [← foot,image_comp,preimage_compl,preimage_image_eq _ e.injective]
  let i : SurgeryData.complement b ≃ₜ SurgeryData.complement c := e.sets eq
  have ran : range (R.keep ∘ i) = range R.keep := by
    rw [range_comp,i.surjective.range_eq,image_univ]
  let S : Replacement b N := {
    keep := R.keep ∘ i
    insert := R.insert
    kept := R.kept.comp i.isEmbedding
    inserted := R.inserted
    keepSmooth := by
      intro z n s p x _
      exact (he _ n s (Subtype.val ∘ p) x rfl).trans (R.keepSmooth _ n s (i ∘ p) x rfl)
    insertSmooth := R.insertSmooth
    meet := by
      intro x y
      rw [Function.comp_apply,R.meet]
      change (∃ z : Rim r t, e x.val = c.a (rim z) ∧ y = rim z.swap) ↔ _
      simp only [← foot,Function.comp_apply,e.injective.eq_iff]
    quotientMap := sumReindex R.quotientMap i
    width := R.width
    pos := R.pos
    seam := R.seam
    product := R.product
    center := R.center
    sides := fun p => by rw [ran]; exact R.sides p }
  exact ⟨S,rfl,fun x => ⟨i x,rfl,rfl⟩⟩

open private push from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

private theorem subTest {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {m n : ℕ} {a b : SmoothManifolds.ModelKind} {S : Manifold n a X} {R : Manifold m b Y}
    {j : X → Y} (h : C3_1.Param S R j) (emb : IsEmbedding j) :
    ∀ z, matchesAt (charts S) (charts R) j z := by
  intro z k s p x _
  refine ⟨DGlue.smoothPlots h.sm,?_⟩
  intro hq
  have cp := emb.isInducing.continuousAt_iff.mpr hq.1
  obtain ⟨v,hv,hx⟩ := R.smoothStructure.property.1.1 (j (p x))
  refine ⟨cp,fun a ha hy => ?_⟩
  exact push cp (i := fun t => (v (j t)).val) (hq.2 v hv hx)
    (SmoothManifolds.SubmanifoldRestrictions.immersion_coordinate_recovery
      S R j h.sm h.imm (p x) a v ha hv hy hx)

private theorem faceTest (F : Face W L) :
    IsEmbedding F.map ∧ ∀ z, matchesAt (charts L.smooth) (charts W.smooth) F.map z := by
  have := L.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have h := C3_1.faceParam F
  have emb := (continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj
  exact ⟨emb.isEmbedding,subTest h emb.isEmbedding⟩

/-- In Batch.start the two faces only have equal ranges after applying
the body map. Recover the smooth change of level parameters. -/
theorem levelParameters (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (rangeEq : range G.map = range (f ∘ F.map))
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a) :
    ∃ e : L.X ≃ₜ M.X, G.map ∘ e = f ∘ F.map ∧ e ∘ b.a = c.a ∧
      ∀ z, matchesAt (charts L.smooth) (charts M.smooth) e z := by
  obtain ⟨i,si⟩ := faceTest F
  obtain ⟨j,sj⟩ := faceTest G
  have h := (compactBlocks (Batch.start (k := r) (q := t) G f hf rangeEq)).1.comp i
  let e := h.toHomeomorph.trans ((Homeomorph.setCongr rangeEq.symm).trans j.toHomeomorph.symm)
  have eq : G.map ∘ e = f ∘ F.map := by
    funext x
    exact congrArg Subtype.val (j.toHomeomorph.apply_symm_apply
      (Homeomorph.setCongr rangeEq.symm (h.toHomeomorph x)))
  refine ⟨e,eq,funext fun z => j.injective
    ((congrFun eq (b.a z)).trans (congrFun lift z).symm),?_⟩
  intro z n s p x hx
  have a := (si z n s p x hx).trans (DGlue.diffeoPlots hf _ _)
  have d := sj _ n s (e ∘ p) x rfl
  rw [← Function.comp_assoc,eq] at d
  exact a.trans d.symm

/-- Pull an open chart back along the inverse body identification. -/
private theorem inverseChart {X : Type*} [TopologicalSpace X] {P : Plots X}
    {l : X → Y.X} (e : W.X ≃ₜ Y.X)
    (hf : IsDiffeomorphism W.smooth Y.smooth e)
    (hl : openProduct P (charts Y.smooth) l) :
    openProduct P (charts W.smooth) (e.symm ∘ l) := by
  refine ⟨e.symm.isOpenEmbedding.comp hl.1,?_⟩
  intro z n s p x hx
  have h := DGlue.diffeoPlots hf ((e.symm ∘ l) ∘ p) x
  rw [show e ∘ (e.symm ∘ l) ∘ p = l ∘ p from funext fun t => e.apply_symm_apply _] at h
  exact (hl.2 z n s p x hx).trans h.symm

set_option maxHeartbeats 800000 in
/-- Reparametrize the old summand and its marked level simultaneously,
allowing independent choices of the two closed level objects. -/
theorem rebaseMixed (V : Step G J c) (b : Framing L r t)
    (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (rangeEq : range G.map = range (f ∘ F.map))
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a) :
    ∃ T : Step F J b, T.glue.old = V.glue.old ∘ f ∧
      T.glue.block = V.glue.block ∧ T.glue.rounding.zone = V.glue.rounding.zone ∧
      T.endMap.insert = V.endMap.insert := by
  obtain ⟨e,eq,foot,smooth⟩ := levelParameters hf rangeEq lift
  obtain ⟨R,insert,keep⟩ := reindexReplacement V.endMap e smooth foot
  obtain ⟨g,hg,inv,sur⟩ := hf.2
  let h : W.X ≃ₜ Y.X :=
    ⟨⟨f,g,inv,sur⟩,continuous_iff_continuousAt.mpr (fun x => (hf.1 x).1),
      continuous_iff_continuousAt.mpr (fun x => (hg x).1)⟩
  have bd (x : W.X) : h x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth :=
    SmoothManifolds.diffeomorph_boundary_iff W.smooth Y.smooth ⟨h.toEquiv,hf.1,hg⟩ x
  let Q : Pushout W Z (F.map ∘ b.a) := {
    old := V.glue.old ∘ h
    block := V.glue.block
    oldEmb := V.glue.oldEmb.comp h.isEmbedding
    blockEmb := V.glue.blockEmb
    meet := by
      intro x z
      rw [Function.comp_apply,V.glue.meet,lift]
      change (∃ w, f (F.map (b.a w)) = f x ∧ wall w = z) ↔ _
      simp only [inv.injective.eq_iff,Function.comp_apply]
    quotientMap := sumReindex V.glue.quotientMap h }
  let C := V.glue.rounding
  let D : Rounding Q := {
    radius := C.radius
    support := C.support
    pos := C.pos
    small := C.small
    graph := C.graph
    smooth := C.smooth
    domain := C.domain
    shape := C.shape
    change := C.change
    fixed := C.fixed
    chart := C.chart
    product := C.product
    left := h.symm ∘ C.left
    right := C.right
    leftProduct := inverseChart h hf C.leftProduct
    rightProduct := C.rightProduct
    leftFace := by
      intro p
      rw [← bd,Function.comp_apply,h.apply_symm_apply]
      exact C.leftFace p
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := by
      intro p
      exact (congrArg V.glue.old (h.apply_symm_apply (C.left p))).trans (C.oldChart p)
    blockChart := C.blockChart }
  have frame : framed W (F.map ∘ b.a) := by
    obtain ⟨i,j⟩ := faceTest F
    refine ⟨b.dim,?_,i.comp b.emb,?_⟩
    · rintro _ ⟨x,rfl⟩
      exact (F.incl _).property
    · intro z n s p x hx
      exact (b.smooth z n s p x hx).trans (j _ n s (b.a ∘ p) x rfl)
  let A : Attachment W Z (F.map ∘ b.a) := {
    toPushout := Q
    foot := frame
    rounding := D
    original := by
      intro x outside miss n s p z hz
      have skip : f x ∉ range (G.map ∘ c.a) := by
        rw [lift,range_comp]
        rintro ⟨y,hy,ev⟩
        exact miss (inv.injective ev ▸ hy)
      exact (DGlue.diffeoPlots hf p z).trans (V.glue.original _ outside skip n s
        (f ∘ p) z (congrArg f hz))
    added := V.glue.added
    glue := by
      intro w hw
      have hw' : V.glue.old ((G.map ∘ c.a) w) ∉ C.zone := by rw [congrFun lift w]; exact hw
      obtain ⟨O,δ,op,mem,pos,inside,j,l,m,hj,hl,hm,zero,parts⟩ := V.glue.glue w hw'
      refine ⟨O,δ,op,mem,pos,inside,j,h.symm ∘ l,m,hj,inverseChart h hf hl,hm,?_,?_⟩
      · intro p hp
        have el := (zero p hp).1
        change l p = (G.map ∘ c.a) p.1.val at el
        rw [lift] at el
        exact ⟨(congrArg h.symm el).trans (h.symm_apply_apply _),(zero p hp).2⟩
      · intro p t ht
        have et := parts p t ht
        exact ⟨et.1.trans (congrArg V.glue.old (h.apply_symm_apply (l p)).symm),et.2⟩ }
  refine ⟨⟨A,R,?_,?_⟩,rfl,rfl,rfl,insert⟩
  · intro x
    obtain ⟨y,hy,ey⟩ := keep x
    rw [ey,V.oldEnd,← hy]
    exact congrArg V.glue.old (congrFun eq x.val)
  · intro p
    rw [insert]
    exact V.newEnd p

open Filter SmoothManifolds

/-- Smoothness of plots at one point propagates to nearby points of a
continuous map. Use a single extension of the inverse-chart test. -/
private theorem forwardNear (W Y : Body.{u} (d+1)) (f : W.X → Y.X) (x : W.X)
    (cf : ∀ᶠ y in 𝓝 x, ContinuousAt f y)
    (atx : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → W.X) (z : s),
      p z = x → charts W.smooth s p z → charts Y.smooth s (f ∘ p) z) :
    ∀ᶠ y in 𝓝 x, ∀ n (s : Set (ModelData.Euclidean n)) (p : s → W.X) (z : s),
      p z = y → charts W.smooth s p z → charts Y.smooth s (f ∘ p) z := by
  obtain ⟨e,he,hx⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨j,hj,hfx⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  have test : charts W.smooth (ModelData.modelSet (d+1) W.kind) e.symm (e x) := by
    have ht := e.map_source hx
    apply (DGlue.testChart W.smooth he _ _ _ (e.map_target ht)).mpr
    refine ⟨e.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,
      contDiff_id.contDiffOn,?_⟩
    filter_upwards [e.open_target.eventually_mem ht] with v hv
    exact congrArg Subtype.val (e.right_inv hv).symm
  have image := atx _ _ _ _ (e.left_inv hx) test
  obtain ⟨O,op,mem,g,sm,eg⟩ := image.2 j hj (by simp only [Function.comp_apply,e.left_inv hx]; exact hfx)
  have eq : ∀ᶠ y in 𝓝 x, g (e y).val = (j (f y)).val := by
    filter_upwards [(e.continuousAt hx).eventually eg,e.open_source.eventually_mem hx] with y hy ey
    exact hy.trans (congrArg (fun u => (j (f u)).val) (e.left_inv ey))
  filter_upwards [cf,e.open_source.eventually_mem hx,
    cf.self_of_nhds.eventually (j.open_source.eventually_mem hfx),
    (continuous_subtype_val.continuousAt.comp (e.continuousAt hx)).eventually
      (op.eventually_mem mem),eventually_eventually_nhds.mpr eq] with y cy ey jy oy near
  intro n s p z hz hp
  apply (DGlue.testChart Y.smooth hj _ _ _ (by rw [Function.comp_apply,hz]; exact jy)).mpr
  have cp : ContinuousAt f (p z) := hz.symm ▸ cy
  obtain ⟨U,uo,zu,h,dh,eh⟩ := hp.2 e he (hz.symm ▸ ey)
  have ho : h z.val ∈ O := by
    rw [show h z.val = (e (p z)).val from eh.eq_of_nhds,hz]
    exact oy
  refine ⟨cp.comp hp.1,U ∩ h ⁻¹' O,dh.continuousOn.isOpen_inter_preimage uo op,
    ⟨zu,ho⟩,g ∘ h,sm.comp (dh.mono inter_subset_left) (fun _ ht => ht.2),?_⟩
  have np : Tendsto p (𝓝 z) (𝓝 y) := hz ▸ hp.1
  filter_upwards [eh,np.eventually near] with w hw hfw
  exact (congrArg g hw).trans hfw

/-- The plot isomorphism locus is open where the image contains a
neighborhood. This works at boundary points as well. -/
theorem matchesNear (W Y : Body.{u} (d+1)) {f : W.X → Y.X} (x : W.X)
    (emb : IsEmbedding f) (ran : range f ∈ 𝓝 (f x))
    (hx : matchesAt (charts W.smooth) (charts Y.smooth) f x) :
    ∀ᶠ y in 𝓝 x, matchesAt (charts W.smooth) (charts Y.smooth) f y := by
  let : Nonempty W.X := ⟨x⟩
  let g := Function.invFun f
  have inv : Function.LeftInverse g f := Function.leftInverse_invFun emb.injective
  have right : f ∘ g =ᶠ[𝓝 (f x)] id := by
    filter_upwards [ran] with y hy
    obtain ⟨u,rfl⟩ := hy
    exact congrArg f (inv u)
  have cg : ∀ᶠ y in 𝓝 (f x), ContinuousAt g y := by
    filter_upwards [eventually_eventually_nhds.mpr right] with y hy
    change f ∘ g =ᶠ[𝓝 y] id at hy
    exact emb.isInducing.continuousAt_iff.mpr (continuousAt_id.congr hy.symm)
  have fw := forwardNear W Y f x (Eventually.of_forall fun _ => emb.continuous.continuousAt)
    (fun n s p z hz => (hx n s p z hz).mp)
  have bw := forwardNear Y W g (f x) cg (by
    intro n s p z hz hp
    apply (hx n s (g ∘ p) z (by rw [Function.comp_apply,hz,inv x])).mpr
    have np : Tendsto p (𝓝 z) (𝓝 (f x)) := hz ▸ hp.1
    exact (DGlue.chartsCongr Y.smooth (right.comp_tendsto np)).mpr hp)
  filter_upwards [fw,emb.continuous.continuousAt.eventually bw] with y hy by'
  intro n s p z hz
  refine ⟨hy n s p z hz,fun hp => ?_⟩
  have h := by' n s (f ∘ p) z (congrArg f hz) hp
  rwa [← Function.comp_assoc,inv.id,Function.id_comp] at h


/-- Pointwise avoidance of the recorded open zones suffices for an
ambient smooth neighborhood of each untouched point of the old level. -/
theorem untouchedNear (p : Batch F k q G f ms) (x : L.X)
    (miss : ∀ m ∈ ms, x ∉ range m.1.a)
    (off : ∀ m ∈ ms, f (F.map x) ∉ zone p m.1) :
    range f ∈ 𝓝 (f (F.map x)) ∧
    ∀ᶠ w in 𝓝 (F.map x), matchesAt (charts W.smooth) (charts Y.smooth) f w := by
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨emb,K,ck,cover,sub,back⟩ := compactBlocks p
  have out : f (F.map x) ∈ Kᶜ := by
    intro h
    obtain ⟨m,hm,hx⟩ := back x h
    exact miss m hm hx
  have ran := mem_of_superset (ck.isClosed.isOpen_compl.mem_nhds out) cover
  refine ⟨ran,matchesNear W Y _ emb ran ?_⟩
  clear ran out back cover sub ck K emb this
  induction p with
  | start G f hf hG =>
    intro n s u z _
    exact DGlue.diffeoPlots hf u z
  | @add X A H g ls prev Y M G a a₀ P tr apart loc ih =>
    have prevReg := ih
      (fun m hm => miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))
      (fun m hm h => off _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))
        (Or.inl ⟨_,h,rfl⟩))
    have avoid : g (F.map x) ∉ range (H.map ∘ a₀.a) := by
      rintro ⟨z,hz⟩
      have eq := (compactBlocks prev).1.injective ((congrFun tr z).symm.trans hz)
      exact miss _ List.mem_cons_self ⟨z,F.embedding.2.1 (Subtype.ext eq)⟩
    have reg := P.glue.original _ (fun h => off _ List.mem_cons_self (Or.inr ⟨rfl,h⟩)) avoid
    intro n s u z hz
    exact (prevReg n s u z hz).trans (reg n s (g ∘ u) z (congrArg g hz))

/-- A single open part of the ambient body works for the whole upper
framing, even for a foot meeting the frontier of a modified collar. -/
theorem ambientPatch (p : Batch F k q G f ms) (b : Framing L r t) (c : Framing M r t)
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a)
    (avoid : ∀ i : Fin ms.length, Disjoint (range b.a) (range (ms.get i).1.a))
    (off : ∀ i : Fin ms.length, Disjoint (range (G.map ∘ c.a)) (zone p (ms.get i).1)) :
    ∃ O : Set W.X, IsOpen O ∧ range (F.map ∘ b.a) ⊆ O ∧
      openProduct (fun s h y => charts W.smooth s (Subtype.val ∘ h) y)
        (charts Y.smooth) (f ∘ (Subtype.val : O → W.X)) ∧
      ∀ m ∈ ms, Disjoint (f '' O) (range m.2) := by
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨emb,K,ck,cover,sub,back⟩ := compactBlocks p
  let S := {w | matchesAt (charts W.smooth) (charts Y.smooth) f w}
  let O := interior S ∩ f ⁻¹' Kᶜ
  have op : IsOpen O := isOpen_interior.inter (ck.isClosed.isOpen_compl.preimage emb.continuous)
  refine ⟨O,op,?_,⟨⟨emb.comp IsEmbedding.subtypeVal,?_⟩,?_⟩,?_⟩
  · rintro _ ⟨w,rfl⟩
    have miss (m) (hm : m ∈ ms) : b.a w ∉ range m.1.a := by
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
      exact Set.disjoint_left.mp (avoid i) (mem_range_self w)
    have reg := untouchedNear p (b.a w) miss (by
      intro m hm
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
      exact Set.disjoint_left.mp (off i) ⟨w,congrFun lift w⟩)
    refine ⟨mem_interior_iff_mem_nhds.mpr reg.2,?_⟩
    intro h
    obtain ⟨m,hm,hw⟩ := back _ h
    exact miss m hm hw
  · rw [range_comp,Subtype.range_coe]
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    have h : range f ∈ 𝓝 (f y) :=
      mem_of_superset (ck.isClosed.isOpen_compl.mem_nhds hy.2) cover
    rw [← emb.map_nhds_of_mem _ h]
    exact image_mem_map (op.mem_nhds hy)
  · intro z n s u x hx
    have hz : z.val ∈ S := interior_subset z.property.1
    exact hz n s (Subtype.val ∘ u) x (congrArg Subtype.val hx)
  · intro m hm
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    exact hx.2 (sub m hm hy)

/-- The complement of the ambient patch can be enclosed, along with all
residual blocks, away from the complete upper block. Thus every old point
in the closed upper neighborhood admits smooth pullback to the start. -/
theorem separatePatch [CompactSpace Z.X] (p : Batch F k q G f ms)
    (V : Step G J c) (b : Framing L r t)
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a)
    (avoid : ∀ i : Fin ms.length, Disjoint (range b.a) (range (ms.get i).1.a))
    (off : ∀ i : Fin ms.length, Disjoint (range (G.map ∘ c.a)) (zone p (ms.get i).1)) :
    ∃ (O : Set W.X) (K U : Set Z.X) (δ : ℝ),
      IsOpen O ∧ range (F.map ∘ b.a) ⊆ O ∧
      openProduct (fun s h y => charts W.smooth s (Subtype.val ∘ h) y)
        (charts Y.smooth) (f ∘ (Subtype.val : O → W.X)) ∧
      IsClosed K ∧ IsClosed U ∧ Disjoint K U ∧
      (∀ m ∈ ms, range (V.glue.old ∘ m.2) ⊆ interior K) ∧
      V.glue.old '' (f '' O)ᶜ ⊆ interior K ∧ V.glue.old ⁻¹' U ⊆ f '' O ∧
      range V.glue.block ⊆ interior U ∧ 0 < δ ∧
      V.glue.old '' batchSeams p δ ⊆ interior K ∧ seamPoints V.glue δ ⊆ interior U := by
  let := compactSource V.glue.toPushout
  let := Z.smooth.topologicalManifold.hausdorff
  let := compactHandle r t
  obtain ⟨O,op,feet,reg,away⟩ := ambientPatch p b c lift avoid off
  have fo : IsOpen (f '' O) := by
    simpa only [range_comp,Subtype.range_coe] using reg.1.isOpen_range
  have ck := (fo.isClosed_compl.isCompact.image V.glue.oldEmb.continuous).isClosed
  have cu := (isCompact_range V.glue.blockEmb.continuous).isClosed
  have dis : V.glue.old '' (f '' O)ᶜ ⊆ (range V.glue.block)ᶜ := by
    rintro _ ⟨y,hy,rfl⟩ ⟨z,hz⟩
    obtain ⟨w,hw,_⟩ := (V.glue.meet _ _).mp hz.symm
    exact hy ⟨_,feet (mem_range_self w),(congrFun lift w).symm.trans hw⟩
  obtain ⟨D,od,sd,cd⟩ := normal_exists_closure_subset ck cu.isOpen_compl dis
  obtain ⟨A,oa,sa,ca⟩ := normal_exists_closure_subset cu isClosed_closure.isOpen_compl
    (fun _ hx hy => cd hy hx)
  have lo := sd.trans (interior_maximal subset_closure od)
  have hi := sa.trans (interior_maximal subset_closure oa)
  have below (m) (hm : m ∈ ms) : range m.2 ⊆ V.glue.old ⁻¹' interior (closure D) :=
    fun y hy => lo ⟨y,Set.disjoint_right.mp (away m hm) hy,rfl⟩
  obtain ⟨ε,he,s⟩ := localizeBatch p (isOpen_interior.preimage V.glue.oldEmb.continuous) below
  obtain ⟨η,hh,t⟩ := localizeSeam V.glue isOpen_interior hi
  refine ⟨O,closure D,closure A,min ε η,op,feet,reg,isClosed_closure,isClosed_closure,
    Set.disjoint_right.mpr ca,?_,lo,?_,hi,lt_min he hh,?_,
    (seamPoints_mono _ (min_le_right _ _)).trans t⟩
  · intro m hm
    rintro _ ⟨x,rfl⟩
    exact below m hm (mem_range_self x)
  · intro y hy
    by_contra h
    exact ca hy (interior_subset (lo ⟨y,h,rfl⟩))
  · rintro _ ⟨x,hx,rfl⟩
    exact s _ (min_le_left _ _) hx

/-- Matching and the fifth split comparison give precisely the ambient
zone avoidance used in separatePatch. -/
theorem splitAvoidance {A D : Closed.{u} d} {C : Cobordism A D}
    (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower)
    {X : Closed.{u} d} {U : Body.{u} (d+1)} {E : Face U X}
    {f ms} (p : Batch E k (d+1-k) P.lower.outgoing f ms)
    (α : {j : Index P.lower // j ≠ i} ≃ Fin ms.length)
    (incl : ∀ j, P.lower.outgoing.map ⁻¹' zone p (ms.get (α j)).1 ⊆
      faceSet P.lower j.val ∪ collarSet P.lower j.val) :
    ∀ l : Fin ms.length, Disjoint
      (range (P.lower.outgoing.map ∘ (P.upper.marks.get (m.partner i)).1.a))
      (zone p (ms.get l).1) := by
  intro l
  obtain ⟨j,rfl⟩ := α.surjective l
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ hw
  exact Set.disjoint_left.mp (m.apart i j.val j.property) (mem_range_self w) (incl j hw)

section Last
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {a : Framing L k q} {a' : Framing B k q}

/-- The complement of the interior of one foot pulls back through
the other operation without changing the radial inequalities. -/
private theorem keepOutside (P : Step F G a) (b : Framing L r t) (c : Framing M r t)
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (x : SurgeryData.complement a) :
    P.endMap.keep x ∈ SurgeryData.complement c ↔ x.val ∈ SurgeryData.complement b := by
  have eq (w) : c.a w = P.endMap.keep x ↔ b.a w = x.val := by
    rw [← (faceTest G).1.injective.eq_iff,P.oldEnd,show G.map (c.a w) = P.glue.old (F.map (b.a w)) from congrFun lift w]
    exact P.glue.oldEmb.injective.eq_iff.trans (faceTest F).1.injective.eq_iff
  simp only [SurgeryData.complement,mem_compl_iff,mem_image,eq]

private theorem insertedOutside (P : Step F G a) (b : Framing L r t) (c : Framing M r t)
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (miss : Disjoint (range b.a) (range a.a)) :
    Disjoint (range c.a) (range P.endMap.insert) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨w,rfl⟩ ⟨z,h⟩
  have e := (congrFun lift w).symm.trans ((congrArg G.map h.symm).trans (P.newEnd z))
  obtain ⟨y,hy,_⟩ := (P.glue.meet _ _).mp e
  exact Set.disjoint_left.mp miss (mem_range_self w) ⟨y,(faceTest F).1.injective hy⟩

private theorem inKept {x : L.X} (h : x ∉ range a.a) : x ∈ SurgeryData.complement a :=
  fun ⟨z,_,hz⟩ => h ⟨z,hz⟩

/-- The old boundary after the reversed pair consists of the common
kept piece and the entire inserted face of the upper handle. -/
theorem finalKeptRange (P : Step F G a) (V : Step G J c) (T : Step F E b)
    (Q : Attachment U Z (E.map ∘ a'.a))
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (foot : E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a)
    (miss : Disjoint (range b.a) (range a.a))
    (old : Q.old ∘ T.glue.old = V.glue.old ∘ P.glue.old)
    (up : Q.old ∘ T.glue.block = V.glue.block) :
    ∀ y : Z.X, (∃ x : SurgeryData.complement a', Q.old (E.map x.val) = y) ↔
      (∃ z, V.glue.block (free z) = y) ∨
      ∃ x : SurgeryData.complement c, x.val ∈ range P.endMap.keep ∧
        V.glue.old (G.map x.val) = y := by
  have common (x : SurgeryData.complement a) (z : SurgeryData.complement b)
      (eq : x.val = z.val) :
      Q.old (E.map (T.endMap.keep z)) = V.glue.old (G.map (P.endMap.keep x)) := by
    rw [T.oldEnd,P.oldEnd,eq]
    exact congrFun old _
  intro y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨s,hs⟩ := T.endMap.quotientMap.surjective x.val
    cases s with
    | inr w =>
      change T.endMap.insert w = x.val at hs
      exact Or.inl ⟨w,(congrFun up (free w)).symm.trans
        (congrArg Q.old ((T.newEnd w).symm.trans (congrArg E.map hs)))⟩
    | inl z =>
      change T.endMap.keep z = x.val at hs
      have ha := (keepOutside T a a' foot z).mp (hs.symm ▸ x.property)
      let w : SurgeryData.complement a := ⟨z.val,ha⟩
      have hc := (keepOutside P b c lift w).mpr z.property
      exact Or.inr ⟨⟨_,hc⟩,mem_range_self w,(common w z rfl).symm.trans
        (congrArg (Q.old ∘ E.map) hs)⟩
  · rintro (⟨z,rfl⟩|⟨x,⟨w,hw⟩,rfl⟩)
    · have ha := inKept (a := a') (Set.disjoint_right.mp
        (insertedOutside T a a' foot miss.symm) (mem_range_self z))
      exact ⟨⟨_,ha⟩,(congrArg Q.old (T.newEnd z)).trans (congrFun up (free z))⟩
    · have hb := (keepOutside P b c lift w).mp (hw.symm ▸ x.property)
      let z : SurgeryData.complement b := ⟨w.val,hb⟩
      have ha := (keepOutside T a a' foot z).mpr w.property
      exact ⟨⟨_,ha⟩,(common w z rfl).trans (congrArg (V.glue.old ∘ G.map) hw)⟩

private theorem keptOpen {D : Type*} [TopologicalSpace D]
    (R : Replacement c N) (j : D → SurgeryData.complement c)
    (hj : IsOpenEmbedding (Subtype.val ∘ j))
    (off : ∀ x, (j x).val ∉ range c.a) :
    IsOpenEmbedding (R.keep ∘ j) := by
  refine ⟨R.kept.comp (IsEmbedding.subtypeVal.of_comp_iff.mp hj.isEmbedding),?_⟩
  rw [← R.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
  constructor
  · change IsOpen (R.keep ⁻¹' range (R.keep ∘ j))
    rw [range_comp,preimage_image_eq _ R.kept.injective]
    have eq : range j = Subtype.val ⁻¹' range (Subtype.val ∘ j) := by
      rw [range_comp,preimage_image_eq _ Subtype.val_injective]
    rw [eq]
    exact hj.isOpen_range.preimage continuous_subtype_val
  · change IsOpen (R.insert ⁻¹' range (R.keep ∘ j))
    rw [eq_empty_of_forall_notMem (s := R.insert ⁻¹' range (R.keep ∘ j)) (by
      rintro w ⟨z,hz⟩
      obtain ⟨u,hu,_⟩ := (R.meet _ _).mp hz
      exact off z ⟨_,hu.symm⟩)]
    exact isOpen_empty

private abbrev Strip (k q : ℕ) (δ : ℝ) := Rim k q × Ioo (-δ) δ

private theorem insideSeam (P : Replacement a M)
    {O : Set M.X} (op : IsOpen O) (inside : range P.insert ⊆ O) :
    ∃ (δ : ℝ) (f : Strip k q δ → Strip k q P.width),
      0 < δ ∧ IsOpenEmbedding f ∧ (∀ p, P.seam (f p) ∈ O) ∧
      ∀ p, (f p).1 = p.1 ∧ (f p).2.val = p.2.val := by
  let o : Ioo (-P.width) P.width := ⟨0,neg_lt_zero.mpr P.pos,P.pos⟩
  have h : (univ : Set (Rim k q)) ×ˢ {o} ⊆ P.seam ⁻¹' O := by
    rintro ⟨z,s⟩ ⟨_,hs⟩
    obtain rfl : s = o := hs
    exact inside ⟨_,(P.center (z,o) rfl).symm⟩
  obtain ⟨_,I,_,io,all,zero,sub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (op.preimage P.product.1.continuous) h
  obtain ⟨ε,he,ball⟩ := Metric.mem_nhds_iff.mp (io.mem_nhds (zero (mem_singleton o)))
  let δ := min ε P.width
  have inc : Ioo (-δ) δ ⊆ Ioo (-P.width) P.width :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let f : Strip k q δ → Strip k q P.width := Prod.map id (Set.inclusion inc)
  have of' : IsOpenEmbedding f := IsOpenEmbedding.id.prodMap
    (IsOpenEmbedding.inclusion inc (isOpen_Ioo.preimage continuous_subtype_val))
  have away (p : Strip k q δ) : P.seam (f p) ∈ O := by
    apply sub (a := f p)
    refine ⟨all (mem_univ _),ball ?_⟩
    change dist p.2.val (0:ℝ) < ε
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr p.2.property).trans_le (min_le_left _ _)
  exact ⟨δ,f,lt_min he P.pos,of',away,fun _ => ⟨rfl,rfl⟩⟩

/-- Move a short signed seam of the lower operation through the upper
kept piece. Track both sides before passage to the new marking. -/
theorem passSeam (P : Replacement a M) (V : Replacement c N)
    (miss : Disjoint (range c.a) (range P.insert)) :
    ∃ (δ : ℝ) (j : Strip k q δ → SurgeryData.complement c), 0 < δ ∧
      openProduct (ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)))
        (charts N.smooth) (V.keep ∘ j) ∧
      (∀ p, (j p).val ∉ range c.a) ∧
      (∀ p, p.2.val = 0 → (j p).val = P.insert (rim p.1.swap)) ∧
      ∀ p, ((j p).val ∈ range P.keep ↔ 0 ≤ p.2.val) ∧
        ((j p).val ∈ range P.insert ↔ p.2.val ≤ 0) := by
  have := M.smooth.topologicalManifold.hausdorff
  have op := (isCompact_range c.emb.continuous).isClosed.isOpen_compl
  obtain ⟨δ,f,pos,of',away,eq⟩ := insideSeam P op (fun _ h => Set.disjoint_right.mp miss h)
  let j : Strip k q δ → SurgeryData.complement c := fun p => ⟨_,inKept (away p)⟩
  refine ⟨δ,j,pos,⟨keptOpen V j (P.product.1.comp of') away,?_⟩,
    away,?_,?_⟩
  · intro z n s l x _
    have h := P.product.2 _ n s (f ∘ l) x rfl
    simp only [ambient,Function.comp_def,show ∀ p, (f p).1 = p.1 from fun p => (eq p).1,
      show ∀ p, (f p).2.val = p.2.val from fun p => (eq p).2] at h
    exact h.trans (V.keepSmooth _ n s (j ∘ l) x rfl)
  · intro p hp
    exact (P.center (f p) ((eq p).2.trans hp)).trans
      (congrArg (fun z => P.insert (rim z.swap)) (eq p).1)
  · intro p
    have h := P.sides (f p)
    rw [(eq p).2] at h
    exact h

/-- At the upper block the last lower attachment is unchanged. Everywhere
else the kept plot can be read through both orders of the two surgeries. -/
private theorem finalKeptPlots (P : Step F G a) (V : Step G J c) (T : Step F E b)
    (Q : Attachment U Z (E.map ∘ a'.a))
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (foot : E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a)
    (miss : Disjoint (range b.a) (range a.a))
    (old : Q.old ∘ T.glue.old = V.glue.old ∘ P.glue.old)
    (up : Q.old ∘ T.glue.block = V.glue.block)
    (outside : Disjoint (range V.glue.block) Q.rounding.zone)
    (keep : SurgeryData.complement a' → N.X)
    (coord : ∀ x, J.map (keep x) = Q.old (E.map x.val))
    (emb : IsEmbedding keep) (z : SurgeryData.complement a') :
    matchesAt (fun s h t => charts B.smooth s (Subtype.val ∘ h) t)
      (charts N.smooth) keep z := by
  classical
  intro n s p x hx
  subst z
  by_cases ins : (p x).val ∈ range T.endMap.insert
  · obtain ⟨w,hw⟩ := ins
    have off : Q.old (E.map (p x).val) ∉ Q.rounding.zone :=
      Set.disjoint_left.mp outside ⟨free w,(congrFun up _).symm.trans
        (congrArg Q.old ((T.newEnd w).symm.trans (congrArg E.map hw)))⟩
    have no : E.map (p x).val ∉ range (E.map ∘ a'.a) := by
      rintro ⟨u,hu⟩
      exact Set.disjoint_left.mp (insertedOutside T a a' foot miss.symm)
        (mem_range_self u) ⟨w,hw.trans ((faceTest E).1.injective hu).symm⟩
    have i := (faceTest E).2 _ n s (Subtype.val ∘ p) x rfl
    have j := (faceTest J).2 _ n s (keep ∘ p) x rfl
    rw [show J.map ∘ keep ∘ p = Q.old ∘ E.map ∘ Subtype.val ∘ p from
      funext fun t => coord (p t)] at j
    exact (i.trans (Q.original _ off no n s _ x rfl)).trans j.symm
  have := B.smooth.topologicalManifold.hausdorff
  have test (cp : ContinuousAt p x) :
      charts B.smooth s (Subtype.val ∘ p) x ↔ charts N.smooth s (keep ∘ p) x := by
    have away : ∀ᶠ y in 𝓝 x, (p y).val ∉ range T.endMap.insert :=
      (continuous_subtype_val.continuousAt.comp cp).eventually
        ((isCompact_range T.endMap.inserted.continuous).isClosed.isOpen_compl.eventually_mem ins)
    have ex (y : s) : ∃ w : SurgeryData.complement b, w.val ∈ SurgeryData.complement a ∧
        ((p y).val ∉ range T.endMap.insert → T.endMap.keep w = (p y).val) := by
      let t := if (p y).val ∈ range T.endMap.insert then x else y
      have ht : (p t).val ∉ range T.endMap.insert := by unfold t; split <;> assumption
      obtain ⟨v,hv⟩ := T.endMap.quotientMap.surjective (p t).val
      cases v with
      | inr v => exact (ht ⟨v,hv⟩).elim
      | inl w =>
        change T.endMap.keep w = (p t).val at hv
        exact ⟨w,(keepOutside T a a' foot w).mp (hv.symm ▸ (p t).property),
          fun h => by simpa [t,h] using hv⟩
    choose w ha hw using ex
    let l : s → SurgeryData.complement a := fun y => ⟨(w y).val,ha y⟩
    let m : s → SurgeryData.complement c := fun y => ⟨P.endMap.keep (l y),
      (keepOutside P b c lift _).mpr (w y).property⟩
    have left : T.endMap.keep ∘ w =ᶠ[𝓝 x] Subtype.val ∘ p := away.mono hw
    have right : V.endMap.keep ∘ m =ᶠ[𝓝 x] keep ∘ p := by
      filter_upwards [away] with y hy
      apply (faceTest J).1.injective
      change J.map (V.endMap.keep (m y)) = J.map (keep (p y))
      rw [V.oldEnd,coord,← hw y hy,T.oldEnd]
      change V.glue.old (G.map (P.endMap.keep (l y))) = _
      rw [P.oldEnd]
      exact (congrFun old _).symm
    exact (DGlue.chartsCongr B.smooth left).symm.trans
      ((T.endMap.keepSmooth _ n s w x rfl).symm.trans
        ((P.endMap.keepSmooth _ n s l x rfl).trans
          ((V.endMap.keepSmooth _ n s m x rfl).trans (DGlue.chartsCongr N.smooth right))))
  exact ⟨fun h => (test (IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h.1)).mp h,
    fun h => (test (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

set_option maxHeartbeats 1400000 in
/-- Complete a mixed square at the *given* outgoing face. The lower
attachment supplied by a body exchange needs no a priori replacement
structure. Its signed seam is inherited from the original lower step. -/
theorem completeMixedLast (P : Step F G a) (V : Step G J c) (T : Step F E b)
    (Q : Attachment U Z (E.map ∘ a'.a))
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (foot : E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a)
    (miss : Disjoint (range b.a) (range a.a))
    (old : Q.old ∘ T.glue.old = V.glue.old ∘ P.glue.old)
    (up : Q.old ∘ T.glue.block = V.glue.block)
    (low : Q.block = V.glue.old ∘ P.glue.block)
    (outside : Disjoint (range V.glue.block) Q.rounding.zone) :
    ∃ S : Step E J a', S.glue = Q := by
  have ran := finalKeptRange P V T Q lift foot miss old up
  have existsKeep (x : SurgeryData.complement a') :
      ∃ y, J.map y = Q.old (E.map x.val) := by
    rcases (ran _).mp ⟨x,rfl⟩ with ⟨z,hz⟩|⟨w,_,hw⟩
    · exact ⟨_,(V.newEnd z).trans hz⟩
    · exact ⟨_,(V.oldEnd w).trans hw⟩
  choose keep coord using existsKeep
  have je := (faceTest J).1
  have ek : IsEmbedding keep := by
    apply je.of_comp_iff.mp
    rw [show J.map ∘ keep = Q.old ∘ E.map ∘ Subtype.val from funext coord]
    exact Q.oldEmb.comp ((faceTest E).1.comp IsEmbedding.subtypeVal)
  have dis := insertedOutside P b c lift miss
  let l : Wall q k → SurgeryData.complement c := fun z =>
    ⟨_,inKept (Set.disjoint_right.mp dis (mem_range_self z))⟩
  let insert := V.endMap.keep ∘ l
  have newEnd (z) : J.map (insert z) = Q.block (free z) := by
    rw [low,Function.comp_apply]
    exact (V.oldEnd (l z)).trans (congrArg V.glue.old (P.newEnd z))
  have ek' : IsEmbedding insert :=
    V.endMap.kept.comp (IsEmbedding.subtypeVal.of_comp_iff (f := l) |>.mp P.endMap.inserted)
  have covered (y) : y ∈ range keep ↔ y ∈ range V.endMap.insert ∨
      ∃ w : SurgeryData.complement c, w.val ∈ range P.endMap.keep ∧ V.endMap.keep w = y := by
    have eq : y ∈ range keep ↔ ∃ x : SurgeryData.complement a', Q.old (E.map x.val) = J.map y := by
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨x,(coord x).symm⟩
      · rintro ⟨x,hx⟩
        exact ⟨x,je.injective ((coord x).trans hx)⟩
    rw [eq,ran]
    constructor
    · rintro (⟨z,hz⟩|⟨x,hx,ex⟩)
      · exact Or.inl ⟨z,je.injective ((V.newEnd z).trans hz)⟩
      · exact Or.inr ⟨x,hx,je.injective ((V.oldEnd x).trans ex)⟩
    · rintro (⟨z,rfl⟩|⟨x,hx,rfl⟩)
      · exact Or.inl ⟨z,(V.newEnd z).symm⟩
      · exact Or.inr ⟨x,hx,(V.oldEnd x).symm⟩
  have quot : IsQuotientMap (Sum.elim keep insert) := by
    have := B.closed.1
    have := N.smooth.topologicalManifold.hausdorff
    have : CompactSpace (SurgeryData.complement a') :=
      isCompact_iff_compactSpace.mp (Surgery.open_foot a').isClosed_compl.isCompact
    refine IsQuotientMap.of_surjective_continuous ?_ (ek.continuous.sumElim ek'.continuous)
    intro y
    by_cases hy : y ∈ range keep
    · obtain ⟨x,rfl⟩ := hy
      exact ⟨.inl x,rfl⟩
    rw [covered] at hy
    obtain ⟨w,rfl⟩ := V.endMap.quotientMap.surjective y
    cases w with
    | inr z => exact (hy (Or.inl ⟨z,rfl⟩)).elim
    | inl x =>
      obtain ⟨z,hz⟩ := P.endMap.quotientMap.surjective x.val
      cases z with
      | inl t => exact (hy (Or.inr ⟨x,⟨t,hz⟩,rfl⟩)).elim
      | inr t => exact ⟨.inr t,congrArg V.endMap.keep (show l t = x from Subtype.ext hz)⟩
  obtain ⟨δ,j,pos,prod,off,center,sides⟩ := passSeam P.endMap V.endMap dis
  let R : Replacement a' N := {
    keep := keep
    insert := insert
    kept := ek
    inserted := ek'
    keepSmooth := finalKeptPlots P V T Q lift foot miss old up outside keep coord ek
    insertSmooth := fun z n s p x hx =>
      (P.endMap.insertSmooth z n s p x hx).trans (V.endMap.keepSmooth _ n s (l ∘ p) x rfl)
    meet := by
      intro x y
      rw [← je.injective.eq_iff,coord,newEnd,Q.meet]
      constructor
      · rintro ⟨w,hw,h⟩
        have eq : rim (w.1,y.1) = w := Prod.ext rfl
          (Subtype.ext (congrArg (fun t : Handle k q => t.2.val) h).symm)
        refine ⟨(w.1,y.1),?_,Prod.ext rfl ?_⟩
        · rw [eq]
          exact ((faceTest E).1.injective hw).symm
        · exact Subtype.ext (congrArg (fun t : Handle k q => t.1.val) h).symm
      · rintro ⟨w,hw,rfl⟩
        exact ⟨rim w,congrArg E.map hw.symm,rfl⟩
    quotientMap := quot
    width := δ
    pos := pos
    seam := V.endMap.keep ∘ j
    product := prod
    center := fun p hp => congrArg V.endMap.keep
      (show j p = l (rim p.1.swap) from Subtype.ext (center p hp))
    sides := by
      intro p
      rw [Function.comp_apply,covered,← (sides p).1,← (sides p).2]
      constructor
      · constructor
        · rintro (⟨z,hz⟩|⟨w,hw,he⟩)
          · obtain ⟨u,hu,_⟩ := (V.endMap.meet _ _).mp hz.symm
            exact (off p ⟨_,hu.symm⟩).elim
          · rwa [← V.endMap.kept.injective he]
        · exact fun h => Or.inr ⟨j p,h,rfl⟩
      · constructor
        · rintro ⟨z,hz⟩
          exact ⟨z,congrArg Subtype.val (show l z = j p from V.endMap.kept.injective hz)⟩
        · rintro ⟨z,hz⟩
          exact ⟨z,congrArg V.endMap.keep (show l z = j p from Subtype.ext hz)⟩ }
  exact ⟨⟨Q,R,coord,newEnd⟩,rfl⟩


/-- The final foot is determined by the first operation. Rewriting the
wall map does not change any block, chart or recorded support. -/
theorem finishAdjacent (P : Step F G a) (V : Step G J c) (T : Step F E b)
    (Q : Attachment U Z (T.glue.old ∘ F.map ∘ a.a))
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (miss : Disjoint (range b.a) (range a.a))
    (old : Q.old ∘ T.glue.old = V.glue.old ∘ P.glue.old)
    (up : Q.old ∘ T.glue.block = V.glue.block)
    (low : Q.block = V.glue.old ∘ P.glue.block)
    (outside : Disjoint (range V.glue.block) Q.rounding.zone) :
    ∃ (a' : Framing B k q) (S : Step E J a'),
      E.map ∘ a'.a = T.glue.old ∘ F.map ∘ a.a ∧
      S.glue.old = Q.old ∧ S.glue.block = Q.block ∧
      S.glue.rounding.zone = Q.rounding.zone := by
  obtain ⟨a',foot⟩ := passFoot T a miss
  generalize he : T.glue.old ∘ F.map ∘ a.a = u at Q
  have hu := foot.trans he
  clear he
  subst u
  obtain ⟨S,hS⟩ := completeMixedLast P V T Q lift foot miss old up low outside
  exact ⟨a',S,rfl,by rw [hS],by rw [hS],by rw [hS]⟩

end Last

section Intermediate
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {a : Framing L k q}

/-- On the regular part of an open embedding the intrinsic boundaries
correspond. Restrict both bodies to open submanifolds and use invariance
under a diffeomorphism there. -/
private theorem boundaryOnPatch (W Y : Body.{u} (d+1)) {f : W.X → Y.X}
    (emb : IsEmbedding f) {O : Set W.X} (op : IsOpen O) (im : IsOpen (f '' O))
    (reg : ∀ w ∈ O, matchesAt (charts W.smooth) (charts Y.smooth) f w) :
    ∀ w ∈ O, f w ∈ boundary Y.smooth ↔ w ∈ boundary W.smooth := by
  obtain ⟨S,i,bd⟩ := BoundaryRegularLevels.open_subset_embedding_boundary W.smooth O op
  obtain ⟨R,j,cd⟩ := BoundaryRegularLevels.open_subset_embedding_boundary Y.smooth (f '' O) im
  let h : O ≃ₜ (f '' O) :=
    (emb.comp (IsEmbedding.subtypeVal (p := fun x => x ∈ O))).toHomeomorph.trans
      (Homeomorph.setCongr (by rw [range_comp,Subtype.range_coe]))
  have plots (z) : matchesAt (charts S) (charts R) h z := by
    intro n s p x hx
    have l := subTest (C3_1.paramEmb i) IsEmbedding.subtypeVal _ n s p x rfl
    have r := subTest (C3_1.paramEmb j) IsEmbedding.subtypeVal _ n s (h ∘ p) x rfl
    exact (l.trans (reg _ (p x).property n s _ x rfl)).trans r.symm
  have back (z) : matchesAt (charts R) (charts S) h.symm z := by
    intro n s p x _
    have q := plots _ n s (h.symm ∘ p) x rfl
    rw [show h ∘ h.symm ∘ p = p from funext fun _ => h.apply_symm_apply _] at q
    exact q.symm
  intro w hw
  have e := diffeomorph_boundary_iff S R
    ⟨h.toEquiv,DGlue.smoothOfMatches h.continuous plots,
      DGlue.smoothOfMatches h.symm.continuous back⟩ ⟨w,hw⟩
  rw [bd,cd] at e
  exact e

/-- Pointwise form for an embedding which is open near one point. -/
private theorem nearBoundary (W Y : Body.{u} (d+1)) {f : W.X → Y.X}
    (emb : IsEmbedding f) (w : W.X) (ran : range f ∈ 𝓝 (f w))
    (reg : matchesAt (charts W.smooth) (charts Y.smooth) f w) :
    ∀ᶠ v in 𝓝 w, f v ∈ boundary Y.smooth ↔ v ∈ boundary W.smooth := by
  obtain ⟨O,sub,op,mem⟩ := mem_nhds_iff.mp (matchesNear W Y w emb ran reg)
  let A := O ∩ f ⁻¹' interior (range f)
  have oa : IsOpen A := op.inter (isOpen_interior.preimage emb.continuous)
  have ia : IsOpen (f '' A) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨x,hx,rfl⟩
    have h : range f ∈ 𝓝 (f x) := mem_interior_iff_mem_nhds.mp hx.2
    rw [← emb.map_nhds_of_mem _ h]
    exact image_mem_map (oa.mem_nhds hx)
  exact (oa.eventually_mem ⟨mem,mem_interior_iff_mem_nhds.mpr ran⟩).mono
    (boundaryOnPatch W Y emb oa ia (fun _ hx => sub hx.1))

private theorem oldNear {u : Wall k q → W.X} (P : Attachment W Y u) {x : W.X}
    (no : P.old x ∉ range P.block) : range P.old ∈ 𝓝 (P.old x) := by
  let := compactHandle k q
  have := Y.smooth.topologicalManifold.hausdorff
  filter_upwards [(isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds no]
    with z hz
  obtain ⟨t,rfl⟩ := P.quotientMap.surjective z
  cases t with
  | inl y => exact mem_range_self y
  | inr p => exact (hz (mem_range_self p)).elim

private theorem oldPlots {u : Wall k q → W.X} (P : Attachment W Y u) {x : W.X}
    (no : P.old x ∉ range P.block) (off : P.old x ∉ P.rounding.zone) :
    matchesAt (charts W.smooth) (charts Y.smooth) P.old x := by
  apply P.original _ off
  rintro ⟨z,rfl⟩
  exact no ⟨_,((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩

private theorem faceNear (F : Face W L) {x : W.X} (h : x ∈ range F.map) :
    ∀ᶠ y in 𝓝 x, y ∈ boundary W.smooth → y ∈ range F.map := by
  obtain ⟨z,rfl⟩ := h
  obtain ⟨D,od,eq⟩ := IsInducing.subtypeVal.isOpen_iff.mp F.components.isOpen
  have mem : F.map z ∈ D := show F.incl z ∈ Subtype.val ⁻¹' D by rw [eq]; exact mem_range_self _
  filter_upwards [od.mem_nhds mem] with y hy hb
  have sub : (⟨y,hb⟩ : boundary W.smooth) ∈ range F.incl := eq ▸
    (show (⟨y,hb⟩ : boundary W.smooth) ∈ Subtype.val ⁻¹' D from hy)
  obtain ⟨v,hv⟩ := sub
  exact ⟨v,congrArg Subtype.val hv⟩

def outgoingSet (T : Attachment W U (F.map ∘ b.a)) : Set U.X :=
  (T.old ∘ F.map) '' SurgeryData.complement b ∪ range (T.block ∘ free)

private theorem keptInMiddle (P : Step F G a) (V : Step G J c)
    (T : Attachment W U (F.map ∘ b.a)) (Q : Attachment U Z (T.old ∘ F.map ∘ a.a))
    (lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a)
    (old : Q.old ∘ T.old = V.glue.old ∘ P.glue.old)
    (up : Q.old ∘ T.block = V.glue.block)
    {y : U.X} (away : Q.old y ∉ range (V.glue.old ∘ P.glue.block)) :
    y ∈ outgoingSet T ↔ Q.old y ∈ range J.map := by
  constructor
  · rintro (⟨x,hx,rfl⟩|⟨z,rfl⟩)
    · have ha : x ∉ range a.a := by
        rintro ⟨w,rfl⟩
        exact away ⟨wall w, (congrArg V.glue.old
          ((P.glue.meet _ _).mpr ⟨w,rfl,rfl⟩).symm).trans (congrFun old _).symm⟩
      let l : SurgeryData.complement a := ⟨_,inKept ha⟩
      let v : SurgeryData.complement c := ⟨_,(keepOutside P b c lift l).mpr hx⟩
      exact ⟨_,(V.oldEnd v).trans ((congrArg V.glue.old (P.oldEnd l)).trans
        (congrFun old _).symm)⟩
    · exact ⟨_,(V.newEnd z).trans (congrFun up _).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨v,rfl⟩ := V.endMap.quotientMap.surjective x
    cases v with
    | inr z =>
      exact Or.inr ⟨z,Q.oldEmb.injective ((congrFun up _).trans ((V.newEnd z).symm.trans hx))⟩
    | inl w =>
      have hw := (V.oldEnd w).symm.trans hx
      obtain ⟨v,hv⟩ := P.endMap.quotientMap.surjective w.val
      cases v with
      | inr z =>
        exact (away ⟨free z,(congrArg V.glue.old ((P.newEnd z).symm.trans
          (congrArg G.map hv))).trans hw⟩).elim
      | inl l =>
        change P.endMap.keep l = w.val at hv
        have hl := (keepOutside P b c lift l).mp (hv.symm ▸ w.property)
        exact Or.inl ⟨_,hl,Q.oldEmb.injective ((congrFun old _).trans ((congrArg V.glue.old
          ((P.oldEnd l).symm.trans (congrArg G.map hv))).trans hw))⟩

private theorem recognizeFace (U : Body.{u} (d+1)) (S : Set U.X) (cp : IsCompact S)
    (bd : S ⊆ boundary U.smooth)
    (near : ∀ x ∈ S, ∀ᶠ y in 𝓝 x, y ∈ boundary U.smooth → y ∈ S) :
    ∃ (B : Closed.{u} d) (E : Face U B), range E.map = S := by
  have := U.smooth.topologicalManifold.hausdorff
  let R := (Subtype.val : boundary U.smooth → U.X) ⁻¹' S
  have op : IsOpen R := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [continuous_subtype_val.continuousAt.eventually (near x.val hx)]
      with y hy
    exact hy y.property
  have cl : IsClosed R := cp.isClosed.preimage continuous_subtype_val
  have cr : CompactSpace R := by
    apply isCompact_iff_compactSpace.mp
    rw [IsEmbedding.subtypeVal.isCompact_iff,image_preimage_eq_of_subset]
    · exact cp
    · exact bd.trans (by rw [Subtype.range_coe])
  obtain ⟨A,hA,_⟩ := DCollar.full U
  obtain ⟨D,emb,hd⟩ := BoundaryRegularLevels.open_subset_embedding_boundary A R op
  let B : Closed.{u} d := ⟨⟨R,.euclidean,D⟩,cr,intrinsicBoundary_euclidean D⟩
  let E : Face U B := ⟨Subtype.val,A,hA,emb,by rw [Subtype.range_coe]; exact ⟨cl,op⟩⟩
  refine ⟨B,E,?_⟩
  ext y
  exact ⟨by rintro ⟨z,rfl⟩; exact z.property,fun hy => ⟨⟨⟨y,bd hy⟩,hy⟩,rfl⟩⟩

/-- Geometry needed to recover the marked upper step from a square of
body attachments. K is the closed region occupied by the lower change. -/
structure MiddleData (P : Step F G a) (V : Step G J c)
    (T : Attachment W U (F.map ∘ b.a)) (Q : Attachment U Z (T.old ∘ F.map ∘ a.a))
    (K : Set Z.X) : Prop where
  lift : G.map ∘ c.a = P.glue.old ∘ F.map ∘ b.a
  old : Q.old ∘ T.old = V.glue.old ∘ P.glue.old
  up : Q.old ∘ T.block = V.glue.block
  low : Q.block = V.glue.old ∘ P.glue.block
  closed : IsClosed K
  lower : V.glue.old '' region P.glue ⊆ K
  zone : Q.rounding.zone ⊆ K
  upper : Disjoint (Q.old '' region T) K

variable {P : Step F G a} {V : Step G J c}
  {T : Attachment W U (F.map ∘ b.a)} {Q : Attachment U Z (T.old ∘ F.map ∘ a.a)}
  {K : Set Z.X}

private theorem MiddleData.notBlock (H : MiddleData P V T Q K)
    {y : Z.X} (hy : y ∉ K) : y ∉ range Q.block := by
  rw [H.low]
  rintro ⟨z,rfl⟩
  exact hy (H.lower ⟨_,Or.inl (mem_range_self z),rfl⟩)

private theorem MiddleData.patch (H : MiddleData P V T Q K)
    {y : U.X} (hy : Q.old y ∉ K) :
    y ∈ outgoingSet T ↔ Q.old y ∈ range J.map :=
  keptInMiddle P V T Q H.lift H.old H.up (by rw [← H.low]; exact H.notBlock hy)

private theorem MiddleData.regular (H : MiddleData P V T Q K)
    {y : U.X} (hy : Q.old y ∉ K) :
    matchesAt (charts U.smooth) (charts Z.smooth) Q.old y :=
  oldPlots Q (H.notBlock hy) (fun h => hy (H.zone h))

private theorem MiddleData.clear (H : MiddleData P V T Q K) {y : U.X}
    (hy : y ∈ region T) : Q.old y ∉ K :=
  Set.disjoint_left.mp H.upper ⟨y,hy,rfl⟩

private theorem zoneInside {u : Wall k q → W.X} (A : Attachment W Y u) :
    A.rounding.zone ⊆ region A := by
  rintro _ ⟨z,_,rfl⟩
  exact Or.inr (mem_range_self z)

theorem MiddleData.face (H : MiddleData P V T Q K) :
    ∃ (B : Closed.{u} d) (E : Face U B), range E.map = outgoingSet T := by
  have := L.closed.1
  have := U.smooth.topologicalManifold.hausdorff
  have cp : IsCompact (outgoingSet T) := by
    have cf : Continuous (@free r t) := by unfold free wall; fun_prop
    exact ((Surgery.open_foot b).isClosed_compl.isCompact.image
      (T.oldEmb.continuous.comp (faceTest F).1.continuous)).union
      (isCompact_range (T.blockEmb.continuous.comp cf))
  have localBd (x : U.X) (hx : x ∈ outgoingSet T) :
      x ∈ boundary U.smooth ∧
      ∀ᶠ y in 𝓝 x, y ∈ boundary U.smooth → y ∈ outgoingSet T := by
    by_cases hk : Q.old x ∉ K
    · have corr := nearBoundary U Z Q.oldEmb x (oldNear Q (H.notBlock hk)) (H.regular hk)
      have hit := (H.patch hk).mp hx
      refine ⟨corr.self_of_nhds.mp ?_,?_⟩
      · obtain ⟨z,hz⟩ := hit
        rw [← hz]
        exact (J.incl z).property
      · have ct := Q.oldEmb.continuous.continuousAt (x := x)
        filter_upwards [corr,ct.eventually (faceNear J hit),
          ct.eventually (H.closed.isOpen_compl.eventually_mem hk)] with y hy hj ho hb
        exact (H.patch ho).mpr (hj (hy.mpr hb))
    have off : x ∉ region T := fun h => hk (H.clear h)
    rcases hx with ⟨z,_,rfl⟩|⟨z,rfl⟩
    · have nb : T.old (F.map z) ∉ range T.block := fun h => off (Or.inl h)
      have ran := oldNear T nb
      have corr := nearBoundary W U T.oldEmb _ ran (oldPlots T nb (fun h => off (zoneInside T h)))
      refine ⟨corr.self_of_nhds.mpr (F.incl z).property,?_⟩
      change ∀ᶠ y in 𝓝 (T.old (F.map z)), _
      rw [← T.oldEmb.map_nhds_of_mem _ ran,eventually_map]
      let := compactHandle r t
      have n := (isCompact_range T.blockEmb.continuous).isClosed.isOpen_compl.eventually_mem nb
      filter_upwards [corr,faceNear F (mem_range_self z),
        T.oldEmb.continuous.continuousAt.eventually n] with w hw fw nw hb
      obtain ⟨v,hv⟩ := fw (hw.mp hb)
      refine Or.inl ⟨v,inKept ?_,congrArg T.old hv⟩
      rintro ⟨l,hl⟩
      exact nw ⟨_,((T.meet _ _).mpr ⟨l,(congrArg F.map hl).trans hv,rfl⟩).symm⟩
    · exact (off (Or.inl (mem_range_self (free z)))).elim
  exact recognizeFace U _ cp (fun x hx => (localBd x hx).1) (fun x hx => (localBd x hx).2)

private theorem MiddleData.lowerAway (H : MiddleData P V T Q K)
    {x : L.X} (hx : Q.old (T.old (F.map x)) ∉ K) :
    P.glue.old (F.map x) ∉ region P.glue :=
  fun h => hx (H.lower ⟨_,h,(congrFun H.old _).symm⟩)

private theorem MiddleData.keepIff (H : MiddleData P V T Q K)
    {y : U.X} {z : N.X} (eq : Q.old y = J.map z) (out : Q.old y ∉ K) :
    y ∈ (T.old ∘ F.map) '' SurgeryData.complement b ↔ z ∈ range V.endMap.keep := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    have ha : x ∉ range a.a := by
      rintro ⟨w,rfl⟩
      exact H.lowerAway out (Or.inl ⟨_,((P.glue.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩)
    let v : SurgeryData.complement a := ⟨_,inKept ha⟩
    let u : SurgeryData.complement c := ⟨_,(keepOutside P b c H.lift v).mpr hx⟩
    exact ⟨u,(faceTest J).1.injective ((V.oldEnd u).trans
      ((congrArg V.glue.old (P.oldEnd v)).trans ((congrFun H.old _).symm.trans eq)))⟩
  · rintro ⟨u,rfl⟩
    have he := eq.trans (V.oldEnd u)
    obtain ⟨v,hv⟩ := P.endMap.quotientMap.surjective u.val
    cases v with
    | inr t =>
      exact (out (H.lower ⟨_,Or.inl (mem_range_self (free t)),(congrArg V.glue.old
        ((P.newEnd t).symm.trans (congrArg G.map hv))).trans he.symm⟩)).elim
    | inl t =>
      change P.endMap.keep t = u.val at hv
      have ht := (keepOutside P b c H.lift t).mp (hv.symm ▸ u.property)
      exact ⟨_,ht,Q.oldEmb.injective ((congrFun H.old _).trans
        ((congrArg V.glue.old ((P.oldEnd t).symm.trans (congrArg G.map hv))).trans he.symm))⟩

private theorem MiddleData.kept (H : MiddleData P V T Q K)
    (keep : SurgeryData.complement b → B.X)
    (ek : ∀ x, E.map (keep x) = T.old (F.map x.val)) (emb : IsEmbedding keep)
    (z : SurgeryData.complement b) :
    matchesAt (fun s p x => charts L.smooth s (Subtype.val ∘ p) x)
      (charts B.smooth) keep z := by
  classical
  intro n s p x hx
  subst z
  have ep := (faceTest E).2 _ n s (keep ∘ p) x rfl
  rw [show E.map ∘ keep ∘ p = T.old ∘ F.map ∘ Subtype.val ∘ p from
    funext fun t => ek (p t)] at ep
  have fp := (faceTest F).2 _ n s (Subtype.val ∘ p) x rfl
  by_cases h : T.old (F.map (p x).val) ∈ region T
  · have out := H.clear h
    have away := H.lowerAway out
    have rq := H.regular out
    have := L.smooth.topologicalManifold.hausdorff
    have miss : (p x).val ∉ range a.a := by
      rintro ⟨w,hw⟩
      exact away (Or.inl ⟨_,((P.glue.meet _ _).mpr ⟨w,congrArg F.map hw,rfl⟩).symm⟩)
    have test (cp : ContinuousAt p x) :
        charts L.smooth s (Subtype.val ∘ p) x ↔ charts B.smooth s (keep ∘ p) x := by
      let l : s → SurgeryData.complement a := fun y =>
        if hy : (p y).val ∈ SurgeryData.complement a then ⟨_,hy⟩ else ⟨_,inKept miss⟩
      have el : Subtype.val ∘ l =ᶠ[𝓝 x] Subtype.val ∘ p := by
        filter_upwards [(continuous_subtype_val.continuousAt.comp cp).eventually
          ((isCompact_range a.emb.continuous).isClosed.isOpen_compl.eventually_mem miss)] with y hy
        change (l y).val = (p y).val
        unfold l
        split
        · rfl
        · exact False.elim (by apply ‹(p y).val ∉ SurgeryData.complement a›; exact inKept hy)
      have near : ∀ y, (l y).val ∈ SurgeryData.complement b := by
        intro y
        unfold l
        split
        · exact (p y).property
        · exact (p x).property
      let g : s → SurgeryData.complement c := fun y =>
        ⟨_,(keepOutside P b c H.lift (l y)).mpr (near y)⟩
      have face := (faceTest J).2 _ n s (V.endMap.keep ∘ g) x rfl
      have eq : J.map ∘ V.endMap.keep ∘ g =ᶠ[𝓝 x]
          Q.old ∘ T.old ∘ F.map ∘ Subtype.val ∘ p := by
        filter_upwards [el] with y hy
        exact (V.oldEnd (g y)).trans ((congrArg V.glue.old (P.oldEnd (l y))).trans
          ((congrFun H.old _).symm.trans (congrArg (Q.old ∘ T.old ∘ F.map) hy)))
      exact (DGlue.chartsCongr L.smooth el).symm.trans
        ((P.endMap.keepSmooth _ n s l x rfl).trans
          ((V.endMap.keepSmooth _ n s g x rfl).trans (face.trans
            ((DGlue.chartsCongr Z.smooth eq).trans
              ((rq n s _ x rfl).symm.trans ep.symm)))))
    exact ⟨fun h => (test (IsEmbedding.subtypeVal.isInducing.continuousAt_iff.mpr h.1)).mp h,
      fun h => (test (emb.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  · have reg := oldPlots T (x := F.map (p x).val) (fun m => h (Or.inl m))
      (fun m => h (zoneInside T m))
    exact fp.trans ((reg n s _ x rfl).trans ep.symm)


private theorem MiddleData.read (H : MiddleData P V T Q K)
    (ran : range E.map = outgoingSet T) {X : Type*} [TopologicalSpace X]
    {S : Plots X} (l : X → N.X) (op : openProduct S (charts N.smooth) l)
    (off : ∀ p, J.map (l p) ∉ K) :
    ∃ j : X → B.X, openProduct S (charts B.smooth) j ∧
      ∀ p, Q.old (E.map (j p)) = J.map (l p) := by
  have ex (p) : ∃ y, Q.old (E.map y) = J.map (l p) := by
    obtain ⟨v,hv⟩ := Q.quotientMap.surjective (J.map (l p))
    cases v with
    | inr z => exact (H.notBlock (off p) ⟨z,hv⟩).elim
    | inl u =>
      change Q.old u = J.map (l p) at hv
      have h : Q.old u ∉ K := fun h => off p (hv ▸ h)
      have hu : u ∈ range E.map := by
        rw [ran,H.patch h,hv]
        exact mem_range_self _
      obtain ⟨y,rfl⟩ := hu
      exact ⟨y,hv⟩
  choose j hj using ex
  have e := Q.oldEmb.comp (faceTest E).1
  have eq : (Q.old ∘ E.map) ∘ j = J.map ∘ l := funext hj
  refine ⟨j,⟨⟨e.of_comp_iff.mp (by rw [eq]; exact (faceTest J).1.comp op.1.isEmbedding),
    ?_⟩,?_⟩,hj⟩
  · obtain ⟨D,od,d⟩ := (faceTest J).1.isInducing.isOpen_iff.mp op.1.isOpen_range
    have im : range j = (Q.old ∘ E.map) ⁻¹' (D ∩ Kᶜ) := by
      ext y
      constructor
      · rintro ⟨p,rfl⟩
        change Q.old (E.map (j p)) ∈ D ∩ Kᶜ
        rw [hj]
        exact ⟨show l p ∈ J.map ⁻¹' D by rw [d]; exact mem_range_self p,off p⟩
      · rintro ⟨hd,hk⟩
        obtain ⟨z,hz⟩ := (H.patch hk).mp (ran ▸ mem_range_self y)
        have hy : z ∈ range l := by
          rw [← d]
          change J.map z ∈ D
          rw [hz]
          exact hd
        obtain ⟨w,rfl⟩ := hy
        exact ⟨_,e.injective ((hj w).trans hz)⟩
    rw [im]
    exact (od.inter H.closed.isOpen_compl).preimage e.continuous
  · intro z n s p x hx
    have ok : Q.old (E.map (j (p x))) ∉ K := by rw [hj]; exact off _
    have h := ((faceTest E).2 _ n s (j ∘ p) x rfl).trans
      (H.regular ok n s (E.map ∘ j ∘ p) x rfl)
    rw [show Q.old ∘ E.map ∘ j ∘ p = J.map ∘ l ∘ p from funext fun w => hj (p w)] at h
    exact (op.2 z n s p x hx).trans (((faceTest J).2 _ n s (l ∘ p) x rfl).trans h.symm)

set_option maxHeartbeats 1400000 in
/-- Recover the upper Step on the intermediate body. Near the inserted
handle the regular part of Q reads the signed seam directly from V. -/
theorem MiddleData.first (H : MiddleData P V T Q K) :
    ∃ (B : Closed.{u} d) (E : Face U B) (S : Step F E b), S.glue = T := by
  obtain ⟨B,E,ran⟩ := H.face
  have old (x : SurgeryData.complement b) : T.old (F.map x.val) ∈ range E.map := by
    rw [ran]
    exact Or.inl ⟨x.val,x.property,rfl⟩
  have new (z : Wall t r) : T.block (free z) ∈ range E.map := by
    rw [ran]
    exact Or.inr (mem_range_self z)
  choose keep ek using old
  choose insert ei using new
  have e := (faceTest E).1
  have kept : IsEmbedding keep := by
    apply e.of_comp_iff.mp
    rw [show E.map ∘ keep = T.old ∘ F.map ∘ Subtype.val from funext ek]
    exact T.oldEmb.comp ((faceTest F).1.comp IsEmbedding.subtypeVal)
  have ins (z) : Q.old (E.map (insert z)) = J.map (V.endMap.insert z) := by
    rw [ei,V.newEnd]
    exact congrFun H.up _
  have top (z) : J.map (V.endMap.insert z) ∉ K := by
    rw [← ins,ei]
    exact H.clear (Or.inl (mem_range_self _))
  have inserted : IsEmbedding insert := by
    apply (Q.oldEmb.comp e).of_comp_iff.mp
    rw [show (Q.old ∘ E.map) ∘ insert = J.map ∘ V.endMap.insert from funext ins]
    exact (faceTest J).1.comp V.endMap.inserted
  have quot : IsQuotientMap (Sum.elim keep insert) := by
    have := L.closed.1
    have := B.smooth.topologicalManifold.hausdorff
    have : CompactSpace (SurgeryData.complement b) :=
      isCompact_iff_compactSpace.mp (Surgery.open_foot b).isClosed_compl.isCompact
    refine IsQuotientMap.of_surjective_continuous ?_ (kept.continuous.sumElim inserted.continuous)
    intro y
    have h : E.map y ∈ outgoingSet T := ran ▸ mem_range_self y
    rcases h with ⟨x,hx,ex⟩|⟨z,hz⟩
    · exact ⟨.inl ⟨x,hx⟩,e.injective ((ek _).trans ex)⟩
    · exact ⟨.inr z,e.injective ((ei z).trans hz)⟩
  obtain ⟨δ,f,pos,of',away,ef⟩ := insideSeam V.endMap
    (H.closed.isOpen_compl.preimage (faceTest J).1.continuous)
    (by rintro _ ⟨z,rfl⟩; exact top z)
  have op : openProduct (ambient (fun p : Strip r t δ => (p.1.1.val,p.1.2.val,p.2.val)))
      (charts N.smooth) (V.endMap.seam ∘ f) := by
    refine ⟨V.endMap.product.1.comp of',?_⟩
    intro z n s l x _
    have h := V.endMap.product.2 _ n s (f ∘ l) x rfl
    simp only [ambient,Function.comp_def,show ∀ p, (f p).1 = p.1 from fun p => (ef p).1,
      show ∀ p, (f p).2.val = p.2.val from fun p => (ef p).2] at h
    exact h
  obtain ⟨j,prod,hj⟩ := H.read ran _ op away
  have inj := (Q.oldEmb.comp e).injective
  let R : Replacement b B := {
    keep := keep
    insert := insert
    kept := kept
    inserted := inserted
    keepSmooth := H.kept keep ek kept
    insertSmooth := by
      intro z n s p x hx
      have ok : Q.old (E.map (insert (p x))) ∉ K := by rw [ins]; exact top _
      have h := ((faceTest E).2 _ n s (insert ∘ p) x rfl).trans
        (H.regular ok n s (E.map ∘ insert ∘ p) x rfl)
      rw [show Q.old ∘ E.map ∘ insert ∘ p = J.map ∘ V.endMap.insert ∘ p from
        funext fun y => ins (p y)] at h
      exact (V.endMap.insertSmooth z n s p x hx).trans
        (((faceTest J).2 _ n s (V.endMap.insert ∘ p) x rfl).trans h.symm)
    meet := by
      intro x y
      rw [← e.injective.eq_iff,ek,ei,T.meet]
      constructor
      · rintro ⟨w,hw,h⟩
        have eq : rim (w.1,y.1) = w := Prod.ext rfl
          (Subtype.ext (congrArg (fun u : Handle r t => u.2.val) h).symm)
        refine ⟨(w.1,y.1),?_,Prod.ext rfl ?_⟩
        · rw [eq]
          exact ((faceTest F).1.injective hw).symm
        · exact Subtype.ext (congrArg (fun u : Handle r t => u.1.val) h).symm
      · rintro ⟨w,hw,rfl⟩
        exact ⟨rim w,congrArg F.map hw.symm,rfl⟩
    quotientMap := quot
    width := δ
    pos := pos
    seam := j
    product := prod
    center := by
      intro p hp
      have h := V.endMap.center (f p) ((ef p).2.trans hp)
      rw [(ef p).1] at h
      exact inj ((hj p).trans ((congrArg J.map h).trans (ins _).symm))
    sides := by
      intro p
      have h := V.endMap.sides (f p)
      rw [(ef p).2] at h
      have out : Q.old (E.map (j p)) ∉ K := by rw [hj]; exact away p
      rw [← h.1,← h.2]
      refine ⟨Iff.trans ?_ (H.keepIff (hj p) out),?_⟩
      · constructor
        · rintro ⟨x,hx⟩
          exact ⟨_,x.property,(ek x).symm.trans (congrArg E.map hx)⟩
        · rintro ⟨x,hx,hx'⟩
          exact ⟨⟨x,hx⟩,e.injective ((ek _).trans hx')⟩
      · constructor
        · rintro ⟨z,hz⟩
          exact ⟨z,(faceTest J).1.injective ((ins z).symm.trans
            ((congrArg (Q.old ∘ E.map) hz).trans (hj p)))⟩
        · rintro ⟨z,hz⟩
          exact ⟨z,inj ((ins z).trans ((congrArg J.map hz).trans (hj p).symm))⟩ }
  exact ⟨B,E,⟨T,R,ek,ei⟩,rfl⟩

end Intermediate

/-- For separated charts it suffices to exchange a single pair of steps.
The initial diffeomorphism is absorbed by rebaseMixed. -/
theorem squaresOfSeparated [CompactSpace Z.X] [Nonempty (Wall r t)]
    (b : Framing L r t)
    (p : Batch F k q G f ms) (V : Step G J c)
    (lift : G.map ∘ c.a = f ∘ F.map ∘ b.a)
    (avoid : ∀ m ∈ ms, Disjoint (range b.a) (range m.1.a))
    (sep : ∃ K O : Set Z.X, IsClosed K ∧ IsClosed O ∧ Disjoint K O ∧
      V.glue.old '' batchRegion p ⊆ K ∧ region V.glue ⊆ O) : Squares b p V := by
  induction p generalizing Z N with
  | start G f hf hG =>
    rw [Squares]
    obtain ⟨T,eq,_⟩ := rebaseMixed V b hf hG lift
    exact ⟨T,eq⟩
  | @add X A H g ls prev Y M G a a₀ P tr apart loc ih =>
    have cy := compactSource V.glue.toPushout
    have cx := compactSource P.glue.toPushout
    obtain ⟨c₀,eq,miss⟩ := liftPastLast prev P tr b _ lift (avoid _ List.mem_cons_self)
    have nx : Nonempty X.X := Nonempty.map (H.map ∘ c₀.a) inferInstance
    obtain ⟨K,O,ck,co,dis,lo,hi⟩ := sep
    rw [batchRegion,image_union,union_subset_iff] at lo
    have foot : G.map ∘ c.a = P.glue.old ∘ H.map ∘ c₀.a := by rw [eq]; exact lift
    have framedFoot : framed X (H.map ∘ c₀.a) := by
      refine ⟨c₀.dim,?_,(Lower.faceEmbedding H).comp c₀.emb,?_⟩
      · rintro _ ⟨z,rfl⟩
        exact (H.incl _).property
      · intro z n s h x hx
        exact (c₀.smooth z n s h x hx).trans
          (Lower.facePlots H _ n s _ x (congrArg c₀.a hx))
    obtain ⟨A,ea⟩ : ∃ A : Attachment Y Z (P.glue.old ∘ H.map ∘ c₀.a),
        A.old = V.glue.old ∧ A.block = V.glue.block ∧ region A = region V.glue := by
      rw [← foot]
      exact ⟨V.glue,rfl,rfl,rfl⟩
    rw [← ea.1] at lo
    rw [← ea.2.2] at hi
    obtain ⟨R,T,A₁,_,comm,up,block,small,_,_,track⟩ :=
      Lower.separatedSquare P.glue A framedFoot ck co dis
        (by rintro _ ⟨z,rfl⟩; exact lo.2 ⟨_,Or.inl (mem_range_self z),rfl⟩)
        (subset_union_left.trans hi)
        (fun p => lo.2 ⟨_,Or.inr (mem_range_self p),rfl⟩)
        (fun p => hi (Or.inr (mem_range_self p)))
    have root : A₁.old '' region T ⊆ O := by
      rintro _ ⟨_,(⟨z,rfl⟩|⟨z,rfl⟩),rfl⟩
      · rw [show A₁.old (T.block z) = A.block z from congrFun up _]
        exact hi (Or.inl (mem_range_self z))
      · exact track z
    rw [ea.1] at comm block small lo
    rw [ea.2.1] at up
    rw [ea.2.2] at hi
    replace small : A₁.rounding.zone ⊆ V.glue.old '' P.glue.rounding.zone := small.le
    have zone : A₁.rounding.zone ⊆ K := by
      refine small.trans ?_
      rintro _ ⟨y,⟨w,_,rfl⟩,rfl⟩
      exact lo.2 ⟨_,Or.inr (mem_range_self w),rfl⟩
    have mid : MiddleData P V T A₁ K :=
      ⟨foot,comm,up,block,ck,lo.2,zone,dis.symm.mono_left root⟩
    obtain ⟨D,I,V',eqT⟩ := mid.first
    subst T
    have out := dis.symm.mono (subset_union_left.trans hi) zone
    obtain ⟨a',Q,qt,e₁,e₂,e₃⟩ := finishAdjacent P V V' A₁ foot miss comm up block out
    rw [← e₁] at comm root
    rw [← e₂] at block
    rw [← e₃] at small
    have cr := compactSource Q.glue.toPushout
    have sep' := pullSeparation prev P V V' Q comm ck co dis lo.1 root
    rw [Squares]
    refine ⟨R,D,I,c₀,V',a',Q,qt,comm,block,small,?_⟩
    exact ih V' eq (fun m hm => avoid _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm))) sep'

open Lower
open private piece leftApart rightApart leftIff rightIff freeEmb freeTest combine
  from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SPanelTrace

/- Correct both panels on the outgoing level. The upper handle can have
index d, so use the two piecewise actions directly, including for q = 1. -/
set_option maxHeartbeats 1400000 in
theorem correctMixed {a : Framing L k q} (S : Step F G a) {r δ : ℝ}
    (m : PanelMotion k q S.glue.rounding.radius r δ) (path : PanelPath m) :
    Corrected S m := by
  let R := S.glue.rounding
  obtain ⟨l,h,tl,th,l0,h0,l1,h1,⟨ε,b,he,_,hb,fix⟩,sl,sh⟩ := path
  have op (V : Set M.X) : IsOpen (S.endMap.keep ⁻¹' V) →
      IsOpen (S.endMap.insert ⁻¹' V) → IsOpen V := by
    intro h₁ h₂
    rw [← S.endMap.quotientMap.isCoinducing.isOpen_preimage,isOpen_sum_iff]
    exact ⟨h₁,h₂⟩
  let i := fun x : SurgeryData.complement a => F.map x.val
  have si : ∀ c, matchesAt (fun s f z => charts L.smooth s (Subtype.val ∘ f) z)
      (charts W.smooth) i c :=
    fun _ n s f z _ => facePlots F _ n s (Subtype.val ∘ f) z rfl
  have lc : IsClosed (R.left ⁻¹' range i) := by
    have eq : R.left ⁻¹' range i =
        {p | p.2.val.1 = 0} ∩ {p | p.2.val.2 ≤ 0} := Set.ext (leftIff S)
    rw [eq]
    exact (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_le (by fun_prop) continuous_const)
  have rc : IsClosed (R.right ⁻¹' range free) := by
    rw [show R.right ⁻¹' range free = {p | p.2.val.2 = 0} from Set.ext (rightIff S)]
    exact isClosed_eq (by fun_prop) continuous_const
  obtain ⟨φ,moveL,stayL,fixR⟩ := piece (Compression.left R.radius) R.leftProduct
    ((faceEmbedding F).comp IsEmbedding.subtypeVal) S.endMap.kept si S.endMap.keepSmooth
    op (leftApart S) lc l tl l0 m.l l1 he hb (fun t => (fix t).1) (by
      intro t x
      obtain ⟨_,c,hc,eq⟩ := sl t x
      change R.left (l t x) ∈ range i ↔ R.left x ∈ range i
      rw [leftIff S,leftIff S,eq]
      change c * x.2.val.1 = 0 ∧ c * x.2.val.2 ≤ 0 ↔ _
      have hv : c * x.2.val.2 ≤ 0 ↔ x.2.val.2 ≤ 0 := by
        simpa using (show c * x.2.val.2 ≤ c * 0 ↔ _ from mul_le_mul_iff_right₀ hc)
      simp only [mul_eq_zero,hc.ne',false_or,hv])
  obtain ⟨ψ,moveR,stayR,fixL⟩ := piece (Compression.right R.radius) R.rightProduct
    freeEmb S.endMap.inserted freeTest S.endMap.insertSmooth
    (fun V u v => op V v u) (rightApart S) rc h th h0 m.h h1 he hb (fun t => (fix t).2) (by
      intro t x
      obtain ⟨_,c,hc,eq⟩ := sh t x
      rw [rightIff S,rightIff S,eq]
      change c * x.2.val.2 = 0 ↔ _
      simp [hc.ne'])
  obtain ⟨u,su,onG,away⟩ := extendLevelPath G (combine φ ψ)
  have keep (x : SurgeryData.complement a) : u (S.glue.old (F.map (Subtype.val x))) =
      G.map (ψ.act 1 (φ.act 1 (S.endMap.keep x))) := by
    rw [← S.oldEnd,onG]
    rfl
  have ins (x) : u (S.glue.block (free x)) =
      G.map (ψ.act 1 (S.endMap.insert x)) := by
    rw [← S.newEnd,onG]
    exact congrArg (G.map ∘ ψ.act 1) (fixR _)
  refine ⟨u,su,?_,?_,?_,?_,?_⟩
  · intro x p hp
    obtain ⟨y,hy,ey⟩ := moveL x p hp
    change F.map y.val = _ at hy
    rw [← hy,keep,ey,fixL,S.oldEnd,hp]
  · intro x hx
    rw [keep,stayL x hx,fixL,S.oldEnd]
  · intro x p hp
    obtain ⟨y,hy,ey⟩ := moveR x p hp
    rw [← hy,ins,ey,S.newEnd,hp]
  · intro x hx
    rw [ins,stayR x hx,S.newEnd]
  · intro x hx miss
    obtain ⟨reg,out⟩ := regularStep S hx miss
    exact away _ ((regularBoundary reg).mpr hx) out

theorem smallMixed [CompactSpace W.X] {a : Framing L k q} (S : Step F G a) :
    SmallStep S := by
  apply smallOfCompressible S
  apply compressOfPanels S
  apply moveByPanels (@wallInRight) S
  intro r δ hr hi hd hs
  obtain ⟨m,path⟩ := panelMotionExists (k := k) (q := q) hd (hs.trans hr) hi
  exact ⟨m,correctMixed S m path⟩

theorem shrinkMixed [CompactSpace W.X] (p : Batch F k q G f ms) : CanShrink p := by
  induction p with
  | start => trivial
  | add p a e S tr ap loc ih =>
    let := batchCompact p
    exact ⟨ih,smallMixed S⟩

theorem region_eq (p : Batch F k q G f ms) : batchRegion p = footprint p := by
  induction p with
  | start => rfl
  | add p a e S tr ap loc ih =>
    rw [batchRegion,footprint,ih,region,union_assoc]

end JointTopology.ReorderData.Mixed

namespace JointTopology.Surgery
open ReorderData ReorderData.Mixed ReorderData.Lower HandleData SurgeryData Set
universe u

set_option maxHeartbeats 2400000 in
theorem mixedLowerSwap : mixedLowerSwapType.{u} := by
  intro d k A B C hk hd P m i H F I q many c N D L Supper base dis e src eco
    U X E S f ms p α R split V vb _ _ coord b lift avoid
  let := P.initial.compact
  let := compactStep S
  let := batchCompact p
  let := D.compact
  let := D.W.smooth.topologicalManifold.hausdorff
  let := X.closed.1
  have miss (n) (hn : n ∈ ms) : Disjoint (range b.a) (range n.1.a) := by
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn
    exact avoid j
  obtain ⟨g,ns,p',len,_,apart,agree,ends,marks,zones⟩ :=
    reserveBatch p (shrinkMixed p) (range b.a) (closedFoot b).isCompact miss
  let γ := α.trans (finCongr len)
  have foot (j : I) : (ns.get (γ j)).1 = (ms.get (α j)).1 := (marks (α j)).1
  have lift' : H.outgoing.map ∘ c.a = g ∘ E.map ∘ b.a :=
    lift.trans (funext fun z => (agree (mem_range_self z)).symm)
  have avoid' (l : Fin ns.length) : Disjoint (range b.a) (range (ns.get l).1.a) := by
    obtain ⟨j,rfl⟩ := γ.surjective l
    rw [foot]
    exact avoid _
  have cp : IsCompact (closure (footprint p')) := isClosed_closure.isCompact
  have clear : Disjoint (closure (footprint p')) (range (H.outgoing.map ∘ c.a)) := by
    rw [lift']
    exact apart.mono_right (by rintro _ ⟨z,rfl⟩; exact ⟨_,mem_range_self z,rfl⟩)
  obtain ⟨V',O,eq,co,block,chart,sep,fix,_⟩ := smallMixed V _ cp clear
  let w : Wall (k+1) (d-k) :=
    (⟨PiLp.single 2 (0 : Fin (k+1)) (1 : ℝ),by rw [PiLp.norm_single]; simp⟩,⟨0,by simp⟩)
  let : Nonempty (Wall (k+1) (d-k)) := ⟨w⟩
  have sq := squaresOfSeparated b p' V' lift'
    (by intro n hn; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn; exact avoid' j)
    ⟨_,O,(cp.image V'.glue.oldEmb.continuous).isClosed,co,sep,
      by rw [region_eq]; exact image_mono subset_closure,union_subset block chart⟩
  have ex := exchangeBatch p' V'
    (by intro n hn; obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hn; exact avoid' j) sq
  have init : g ∘ S.glue.old ∘ P.initial.incoming.map =
      H.beforeStrip ∘ P.initial.incoming.map := by
    funext x
    have hx := (P.initial.incoming.incl x).property
    obtain ⟨reg,out⟩ := regularStep S hx (separateEnds P.initial x)
    exact (ends _ ((regularBoundary reg).mpr hx) out).trans (congrFun split.1 x)
  have base' : V'.glue.old ∘ H.beforeStrip ∘ P.initial.incoming.map = D.incoming.map := by
    funext x
    have hx := (P.initial.incoming.incl x).property
    obtain ⟨reg,out⟩ := regularBatch H.handles hx (separateEnds P.initial x)
    exact (fix _ ((regularBoundary reg).mpr hx) out).trans (congrFun vb x)
  have coord' (x : e.src) :
      D.outgoing.map (e.map x) = V'.glue.old (H.outgoing.map x.val) := by
    rw [coord]
    symm
    apply smallOff eq (mem_range_self _)
    rintro ⟨z,hz⟩
    have hx : x.val ∉ range c.a := (Set.ext_iff.mp src x.val).mp x.property
    exact hx ⟨z,(faceEmbedding H.outgoing).injective hz⟩
  obtain ⟨Y,B₁,G,T,H₁,β,h₁,h₂,h₃,h₄⟩ :=
    finishExchange hk hd P m i many N D L Supper base dis e src eco U X E S g ns p' γ
      ⟨init,by intro j; rw [foot]; exact split.2.2.1 j,
        by
          intro j y z hz
          have hz' : (ns.get (γ j)).2 z = (ms.get (α j)).2 z := (marks (α j)).2 hz
          rw [hz']
          exact split.2.2.2.1 j y z hz,
        by
          intro j y hy
          change H.outgoing.map y ∈ zone p' (ns.get (γ j)).1 at hy
          rw [foot] at hy
          exact split.2.2.2.2 j (zones _ hy)⟩ V' base' coord' b lift' avoid' ex
  refine ⟨Y,B₁,G,T,H₁,β,h₁,?_,h₃,h₄⟩
  intro j
  rw [← foot j]
  exact h₂ j

end JointTopology.Surgery
