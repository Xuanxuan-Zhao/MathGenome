import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedLowerLinks
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedCrossSigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.PairedUpperGlue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.HomotopyExtension
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SEndLift
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.BasicFundamentalGroups
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.MatrixPairedTrace
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_9

/-!
For the realization direction of TOP08 3.A1, start with the standard
two-handle trace. Compute the class of each linking sphere using the
relative homology of its two disks. Perform the based band sums on this
trace's cover before attaching the three-handles. Carry those rows to
the full cover, and use the same lifts and orientations to identify the
crossings in the reversed presentation.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.MatrixPairedTrace
open MatrixDualSpec
open IndexGeometry.TOP08.Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

variable {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
  {D : Type} [TopologicalSpace D] {M : Space} {T : TwoLayer C k} {p : D → C.W.X}

theorem extensionInjective {W Y : Body (d+1)} {F : Face W L} {G : Face Y L}
    {s} (e : Extension F G s) : Function.Injective s := by
  cases e with
  | skip => exact Function.injective_id
  | strip _ t _ _ => exact t.oldEmb.2.1

/-- The actual marked lower block determines the belt coordinate uniquely. -/
theorem beltPoint (F : Side T p n M) (i j : Fin n) (x : F.pts i j) :
    ∃! r : belt k (d+1-k), T.lower.outgoing.map (F.att i x.val) = (F.lo j).val.2 r.val := by
  obtain ⟨z,hz,eq⟩ := x.property
  refine ⟨⟨z,hz⟩,eq.symm,fun r hr => Subtype.ext ?_⟩
  exact ((LayerRetract.batchMotion T.lower.handles).1.2.1 _ (F.lo j).property).1.injective
    (hr.symm.trans eq.symm)

/-- Transport through the strip identifies the sheet at the attaching
sphere with the sheet at the cut, including for a nonempty strip. -/
theorem crossingSheets [ConnectedSpace D] (hp : regularCover p) (hk : 1 ≤ k)
    (F : Side T p n M) (i j : Fin n) (f : Surface k → E k)
    (normal : ∀ x r, T.lower.outgoing.map (F.att i x) = (F.lo j).val.2 r → f x = r.1.val)
    (α : ∀ x : F.pts i j, Chart k x.val) (tr : ∀ x, BeltCount.transverse (α x) f) :
    (F.pts i j).Finite ∧ ∀ x : F.pts i j, ∀ r : belt k (d+1-k),
      T.lower.outgoing.map (F.att i x.val) = (F.lo j).val.2 r.val →
      ∃! g : deckGroup p, F.liftA i x.val = g.val (F.b j r) := by
  obtain ⟨_,_,h,_⟩ := Handles.stages T hp
  obtain ⟨_,_,_,_,m,_,_,_,entries⟩ :=
    Incidence.intersectionMatrix.2.2 T hk hp h F.l F.hl F.o F.ho
  let := m
  have ha := Incidence.intersectionMatrix.2.1 T (F.hi i) (F.u i) (F.pu i)
  obtain ⟨_,K,hK,vert,py,readout⟩ := entries (F.u i) (F.w i) (F.hw i) (F.att i) ha
  obtain ⟨fin,uniq,_⟩ := (readout (F.lo j)).2 f normal α tr
  refine ⟨fin,?_⟩
  intro x r hr
  let γ := fun t : unitInterval =>
    (K (t,⟨((F.u i).map x.val.val).val,(F.u i).mapsTo x.val.property⟩)).val
  have ct : Continuous γ :=
    continuous_subtype_val.comp (hK.1.comp (continuous_id.prodMk continuous_const))
  have start : γ 0 = F.liftA i x.val := by
    unfold γ
    rw [hK.2.1]
    rfl
  have tag (g : deckGroup p) : γ 1 = g.val (F.l (F.lo j) r.val) ↔
      F.liftA i x.val = g.val (F.b j r) := by
    rw [F.strip j r _ hr γ ct (vert x.val) g,start]
  obtain ⟨g,⟨z,hz,eq⟩,unique⟩ := uniq x
  have hproj : (T.upper.old ∘ T.lower.afterStrip) ((F.lo j).val.2 z) =
      (T.upper.old ∘ T.lower.afterStrip) ((F.lo j).val.2 r.val) := by
    calc
      _ = p (g.val (F.l (F.lo j) z)) :=
        ((g.property _).trans (congrFun (F.hl _).2 z)).symm
      _ = p (γ 1) := congrArg p eq
      _ = _ := (py x.val).trans (congrArg _ hr)
  have inj := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.injective
  have hz' := ((LayerRetract.batchMotion T.lower.handles).1.2.1 _ (F.lo j).property).1.injective
  have hstrip : Function.Injective T.lower.afterStrip := extensionInjective T.lower.extension
  have ez : z = r.val := hz' (hstrip (inj hproj))
  subst z
  exact ⟨g,(tag g).mp eq.symm,fun b hb => unique b ⟨_,r.property,((tag b).mpr hb).symm⟩⟩

/-- Matching the zero sections on the common level already determines
the bijection of the two crossing sets. -/
theorem exchangePoints {T₂ : TwoLayer C 2} {U : TwoLayer (DualData.turn C) (d-2)}
    (F : Side T₂ p n M) (B : Side U p n M) (i j : Fin n)
    (X : Cross F i j) (Y : Cross B j i)
    (ab : Surface 2 ≃ₜ belt (d-2) (d+1-(d-2)))
    (ba : Surface (d-2) ≃ₜ belt 2 (d+1-2))
    (faceA : ∀ x, U.lower.outgoing.map (B.level.symm (F.level (F.att i x))) =
      (B.lo i).val.2 (ab x).val)
    (faceB : ∀ y, T₂.lower.outgoing.map (F.level.symm (B.level (B.att j y))) =
      (F.lo j).val.2 (ba y).val) :
    ∃ e : F.pts i j ≃ B.pts j i, ∀ x,
      Y.r (e x) = ab x.val ∧ X.r x = ba (e x).val ∧
      F.level (F.att i x.val) = B.level (B.att j (e x).val) := by
  have front (x : F.pts i j) :
      F.level (F.att i x.val) = B.level (B.att j (ba.symm (X.r x))) := by
    have h := faceB (ba.symm (X.r x))
    rw [ba.apply_symm_apply] at h
    apply F.level.symm.injective
    rw [F.level.symm_apply_apply]
    exact (Subtype.val_injective.comp T₂.lower.outgoing.embedding.2.1) ((X.point x).trans h.symm)
  have back (y : B.pts j i) :
      B.level (B.att j y.val) = F.level (F.att i (ab.symm (Y.r y))) := by
    have h := faceA (ab.symm (Y.r y))
    rw [ab.apply_symm_apply] at h
    apply B.level.symm.injective
    rw [B.level.symm_apply_apply]
    exact (Subtype.val_injective.comp U.lower.outgoing.embedding.2.1) ((Y.point y).trans h.symm)
  have atA (x : F.pts i j) :
      U.lower.outgoing.map (B.att j (ba.symm (X.r x))) = (B.lo i).val.2 (ab x.val).val := by
    have h := faceA x.val
    rw [front x,B.level.symm_apply_apply] at h
    exact h
  have atB (y : B.pts j i) :
      T₂.lower.outgoing.map (F.att i (ab.symm (Y.r y))) = (F.lo j).val.2 (ba y.val).val := by
    have h := faceB y.val
    rw [back y,F.level.symm_apply_apply] at h
    exact h
  let f : F.pts i j → B.pts j i := fun x =>
    ⟨ba.symm (X.r x),_,(ab x.val).property,(atA x).symm⟩
  let g : B.pts j i → F.pts i j := fun y =>
    ⟨ab.symm (Y.r y),_,(ba y.val).property,(atB y).symm⟩
  have hf (x) : Y.r (f x) = ab x.val := (Y.unique (f x) _ (atA x)).symm
  have hg (y) : X.r (g y) = ba y.val := (X.unique (g y) _ (atB y)).symm
  have l : Function.LeftInverse g f := fun x => Subtype.ext
    ((congrArg ab.symm (hf x)).trans (ab.symm_apply_apply _))
  have r : Function.RightInverse g f := fun y => Subtype.ext
    ((congrArg ba.symm (hg y)).trans (ba.symm_apply_apply _))
  exact ⟨⟨f,g,l,r⟩,fun x => ⟨hf x,(ba.apply_symm_apply _).symm,front x⟩⟩

theorem incidenceOfRows {T₂ : TwoLayer C 2} (F : Side T₂ p n M)
    {A : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))} (h : F.rows A) :
    MatrixRealizeSpec.incidence T₂ p A := by
  obtain ⟨e,c,z,hc,hz,row⟩ := h
  refine ⟨F.lo,F.hi,e,c,F.u,z,F.w,fun i => ⟨(hz i).1,F.hw i⟩,?_,F.pu,row⟩
  intro j x
  rw [hc]
  exact congrFun (F.hl _).2 _

theorem blockOrder (dim : M.dim = d) (hd : 2 ≤ d) :
    ∃ (slots : Fin 2 ⊕ Fin (d-2) ≃ Fin M.dim) (perm : Equiv.Perm (Fin M.dim)),
      (∀ a, (slots (.inl a)).val = a.val ∧ (perm (slots (.inl a))).val = d-2+a.val) ∧
      (∀ b, (slots (.inr b)).val = 2+b.val ∧ (perm (slots (.inr b))).val = b.val) := by
  let slots : Fin 2 ⊕ Fin (d-2) ≃ Fin M.dim :=
    finSumFinEquiv.trans (finCongr (by omega))
  let rev : Fin 2 ⊕ Fin (d-2) ≃ Fin M.dim :=
    (Equiv.sumComm _ _).trans (finSumFinEquiv.trans (finCongr (by omega)))
  refine ⟨slots,slots.symm.trans rev,?_,?_⟩
  · intro a
    rw [Equiv.trans_apply slots.symm rev,slots.symm_apply_apply]
    exact ⟨rfl,rfl⟩
  · intro b
    rw [Equiv.trans_apply slots.symm rev,slots.symm_apply_apply]
    exact ⟨rfl,rfl⟩

/-- Supply only the normal-coordinate computation and the orientation
test. The deck labels and the finite set of marked belt hits are derived. -/
def makeCross [ConnectedSpace D] (hp : regularCover p) (hk : 1 ≤ k)
    (F : Side T p n M) (i j : Fin n) (f : Surface k → E k)
    (normal : ∀ x r, T.lower.outgoing.map (F.att i x) = (F.lo j).val.2 r → f x = r.1.val)
    (α : ∀ x : F.pts i j, Chart k x.val) (tr : ∀ x, BeltCount.transverse (α x) f)
    (ε : F.pts i j → ℤˣ)
    (signs : ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
      (x : F.pts i j) (s t : ℤˣ) (R : E k ≃L[ℝ] E k),
      let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) (F.w i))
      Signed ℤ (BeltCount.standard k) t (F.o (F.lo j)) →
      Signed ℤ (α x) s (restrictPoint ℤ (mem_univ x.val) k v) →
      Germ (f ∘ (α x).e) R →
      s = 1 ∧ t.val * LinearSignSpec.sign R = (ε x).val) : Cross F i j := by
  let pts := beltPoint F i j
  let tags := crossingSheets hp hk F i j f normal α tr
  let lab := fun x => tags.2 x (pts x).choose (pts x).choose_spec.1
  exact ⟨f,normal,α,tr,tags.1,fun x => (pts x).choose,fun x => (pts x).choose_spec.1,
    fun x => (pts x).choose_spec.2,fun x => (lab x).choose,
    fun x g => ⟨(lab x).choose_spec.2 g,fun h => h.symm ▸ (lab x).choose_spec.1⟩,ε,signs⟩

theorem levelCoords {X Y : Body (d+1)} {F : Face X L} {G : Face Y L}
    {s} (e : Extension F G s) :
    Continuous (fun z : L.X × unitInterval => Cocore.level e z.1 z.2) ∧
    (∀ x, Cocore.level e x 0 = s (F.map x)) ∧
    ∀ x, Cocore.level e x 1 = G.map x := by
  cases e with
  | skip =>
    have c : Continuous F.map := continuous_subtype_val.comp
      (continuous_iff_continuousAt.mpr fun x => (F.embedding.1 x).1)
    exact ⟨c.comp continuous_fst,fun _ => rfl,fun _ => rfl⟩
  | strip _ t h u =>
    exact ⟨t.stripEmb.continuous,fun x => (t.bottom x).trans (congrArg t.old (h x)),u⟩

/-- Carry a lift of a marked block to the actual middle level. The
endpoint comparison holds for every lift of every reverse vertical. -/
theorem liftBelt (hp : regularCover p) (T : TwoLayer C k)
    (m : {m // m ∈ T.lower.marks}) (l : Handle k (d+1-k) → D)
    (cl : Continuous l) (pl : p ∘ l = (T.upper.old ∘ T.lower.afterStrip) ∘ m.val.2) :
    ∃ b : belt k (d+1-k) → D, Continuous b ∧
      ∀ (r : belt k (d+1-k)) a, T.lower.outgoing.map a = m.val.2 r.val →
      p (b r) = T.upper.old (T.intermediate.outgoing.map a) ∧
      ∀ γ : unitInterval → D, Continuous γ →
      (∀ t, p (γ t) = T.upper.old (Cocore.level T.lower.extension a (unitInterval.symm t))) →
      ∀ g : deckGroup p, γ 1 = g.val (l r.val) ↔ γ 0 = g.val (b r) := by
  obtain ⟨tube,ht⟩ := Handles.Position.tubeExists T.lower.handles m
  let level : belt k (d+1-k) → T.middle.X := fun r =>
    tube.i (⟨r.val.2.val,r.property.2⟩,r.val.1)
  have clevel : Continuous level := tube.emb.continuous.comp
    (((continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).subtype_mk
      (fun r : belt k (d+1-k) => r.property.2)).prodMk (continuous_fst.comp continuous_subtype_val))
  have atLevel (r) : T.lower.outgoing.map (level r) = m.val.2 r.val :=
    ht (⟨r.val.2.val,r.property.2⟩,r.val.1)
  obtain ⟨ct,bot,top⟩ := levelCoords T.lower.extension
  have cu := (LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous
  let H : C(belt k (d+1-k) × unitInterval,C.W.X) :=
    ⟨fun z => T.upper.old (Cocore.level T.lower.extension (level z.1) z.2),
      cu.comp (ct.comp ((clevel.comp continuous_fst).prodMk continuous_snd))⟩
  let v : C(belt k (d+1-k),D) := ⟨l ∘ Subtype.val,cl.comp continuous_subtype_val⟩
  have start (r) : p (v r) = H (r,0) := by
    change p (l r.val) = T.upper.old (Cocore.level T.lower.extension (level r) 0)
    rw [bot,atLevel]
    exact congrFun pl _
  obtain ⟨K,⟨proj,zero⟩,_⟩ := HCover.homotopyLifting D C.W.X _ p hp.1 H v start
  refine ⟨fun r => K (r,1),K.continuous.comp (continuous_id.prodMk continuous_const),?_⟩
  intro r a ha
  have eq : a = level r :=
    (Subtype.val_injective.comp T.lower.outgoing.embedding.2.1) (ha.trans (atLevel r).symm)
  subst a
  constructor
  · rw [proj]
    exact congrArg T.upper.old (top _)
  intro γ cγ hγ g
  let δ : unitInterval → D := fun t => g.val (K (r,unitInterval.symm t))
  have cd : Continuous δ := g.val.continuous.comp
    (K.continuous.comp (continuous_const.prodMk (by fun_prop)))
  have same : p ∘ γ = p ∘ δ := by
    funext t
    exact (hγ t).trans ((g.property _).trans (proj (r,unitInterval.symm t))).symm
  have unique := (P202.Topology.covering_to_library hp.1).eq_of_comp_eq cγ cd same
  have e1 : δ 1 = g.val (l r.val) := by
    unfold δ
    rw [unitInterval.symm_one,zero]
    rfl
  have e0 : δ 0 = g.val (K (r,1)) := by simp [δ]
  rw [← e1,← e0]
  exact ⟨fun h => congrFun (unique 1 h) 0,fun h => congrFun (unique 0 h) 1⟩

/-- A prescribed continuous boundary lift determines a lift of the
whole marked upper core, by translating a reference lift once. -/
theorem upperLift [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C k)
    (m : {m // m ∈ blocks T.upper}) [ConnectedSpace (Surface k)]
    (a : Surface k → D) (ca : Continuous a)
    (pa : ∀ x, p (a x) = T.upper.old (T.intermediate.outgoing.map
      (m.val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))) :
    ∃ u : diskPair (k+1) ⟶ liftedPair p (range id) (range T.upper.old),
      (∀ x, p (u.map x).val = m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x))) ∧
      ∀ x : Surface k, (u.map x.val).val = a x := by
  obtain ⟨_,up,_⟩ := Handles.stages T hp
  obtain ⟨l,hl⟩ := up.2.1
  obtain ⟨o,ho⟩ := Handles.orientation (k+1)
  have calcUp := (up.2.2 l hl).2 (fun _ => o) (fun _ => ho)
  have disks : ∃ c : {m // m ∈ blocks T.upper} → (diskPair (k+1) ⟶
      liftedPair p (range id) (id '' range T.upper.old)), ∀ i x,
      ((c i).map x).val = l i (axis (k+1) (d-k) (OneLayer.coord (k+1) x)) := by
    obtain ⟨_,c,_,hc,_⟩ := calcUp
    exact ⟨c,hc⟩
  rw [image_id] at disks
  obtain ⟨c,hc⟩ := disks
  have pc (x) : p ((c m).map x).val =
      m.val.2 (axis (k+1) (d-k) (OneLayer.coord (k+1) x)) := by
    rw [hc]
    exact congrFun (hl m).2 _
  have proj := Incidence.intersectionMatrix.2.1 T m (c m) pc
  let x₀ : Surface k := Classical.arbitrary _
  obtain ⟨g,hg⟩ := hp.2 _ _ ((proj x₀).trans (pa x₀).symm)
  let u := c m ≫ (pairAction p (range id) (range T.upper.old) g).asHom
  refine ⟨u,fun x => (g.property _).trans (pc x),?_⟩
  let b : Surface k → D := fun x => g.val (((c m).map x.val).val)
  have cb : Continuous b := g.val.continuous.comp (continuous_subtype_val.comp
    ((c m).map.hom.continuous.comp continuous_subtype_val))
  have eq : p ∘ b = p ∘ a := funext fun x =>
    (g.property _).trans ((proj x).trans (pa x).symm)
  exact congrFun ((P202.Topology.covering_to_library hp.1).eq_of_comp_eq cb ca eq x₀ hg)

theorem surfaceConnected (hk : 1 ≤ k) : ConnectedSpace (Surface k) := by
  have h : 1 < Module.finrank ℝ (V (k+1)) := by rw [finrank_euclideanSpace_fin]; omega
  let : ConnectedSpace (P202.Cellular.Sphere (k+1)) :=
    isConnected_iff_connectedSpace.mp
      (isConnected_sphere (Module.one_lt_rank_of_one_lt_finrank h) (0 : V (k+1)) zero_le_one)
  exact (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).connectedSpace_iff.mpr inferInstance

/-- The lower lifts can be fixed first, independently on each side.
The upper disks then realise any prescribed continuous lifts of their
attaching spheres, in particular the transported opposite belts. -/
theorem sideLifts [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C k) (hk : 1 ≤ k)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    (level : T.middle.X ≃ₜ M)
    (l : {m // m ∈ T.lower.marks} → Handle k (d+1-k) → D)
    (hl : ∀ i, Continuous (l i) ∧ p ∘ l i = (T.upper.old ∘ T.lower.afterStrip) ∘ i.val.2)
    (o : {m // m ∈ T.lower.marks} → H (punctured k) k) (ho : ∀ i, IsGenerator ℤ (o i))
    (w : Fin n → H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : ∀ i, IsGenerator ℤ (w i)) :
    ∃ b : Fin n → belt k (d+1-k) → D, (∀ j, Continuous (b j)) ∧
      (∀ j (r : belt k (d+1-k)) a, T.lower.outgoing.map a = (lo j).val.2 r.val →
        p (b j r) = T.upper.old (T.intermediate.outgoing.map a)) ∧
      ∀ a : Fin n → Surface k → D, (∀ i, Continuous (a i)) →
      (∀ i x, p (a i x) = T.upper.old (T.intermediate.outgoing.map
        ((hi i).val.1.a (⟨x.val.val,x.property⟩,⟨0,by simp⟩)))) →
      ∃ F : Side T p n M, F.lo = lo ∧ F.hi = hi ∧ F.level = level ∧
        F.l = l ∧ F.o = o ∧ F.w = w ∧ F.b = b ∧ F.liftA = a := by
  choose b cb lift using fun j =>
    liftBelt hp T (lo j) (l (lo j)) (hl _).1 (hl _).2
  refine ⟨b,cb,fun j r x h => (lift j r x h).1,?_⟩
  intro a ca pa
  let := surfaceConnected hk
  choose u pu bu using fun i => upperLift hp T (hi i) (a i) (ca i) (pa i)
  exact ⟨⟨lo,hi,l,hl,o,ho,u,pu,w,hw,level,b,cb,fun j r x h => (lift j r x h).2⟩,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,funext fun i => funext (bu i)⟩

/-- Translate the lower blocks and their transported belts together,
leaving all upper lifts and orientations unchanged. -/
def translateLower (F : Side T p n M) (g : Fin n → deckGroup p) : Side T p n M :=
  { F with
    l := fun m => (g (F.lo.symm m)).val ∘ F.l m
    hl := fun m => ⟨(g _).val.continuous.comp (F.hl m).1,
      funext fun z => ((g _).property _).trans (congrFun (F.hl m).2 z)⟩
    b := fun j => (g j).val ∘ F.b j
    hb := fun j => (g j).val.continuous.comp (F.hb j)
    strip := by
      intro j r a h γ cγ path u
      rw [F.lo.symm_apply_apply]
      exact F.strip j r a h γ cγ path (u * g j) }

/-- A chosen forward lift fixes the reverse lower lift up to a unique
deck translation when the cover is connected. Only existence is needed. -/
theorem alignLower (hp : regularCover p) (F : Side T p n M)
    {s : ℕ} (hs : 1 ≤ s) (e : Fin n → Surface s ≃ₜ belt k (d+1-k))
    (a : Fin n → Surface s → D) (ca : ∀ i, Continuous (a i))
    (proj : ∀ i x, p (F.b i (e i x)) = p (a i x)) :
    ∃ g : Fin n → deckGroup p, ∀ i x, (translateLower F g).b i (e i x) = a i x := by
  let := surfaceConnected hs
  let x₀ : Surface s := Classical.arbitrary _
  choose g hg using fun i => hp.2 _ _ (proj i x₀)
  refine ⟨g,?_⟩
  intro i
  have ct := (g i).val.continuous.comp ((F.hb i).comp (e i).continuous)
  have eq : p ∘ ((g i).val ∘ (F.b i ∘ e i)) = p ∘ a i :=
    funext fun x => ((g i).property _).trans (proj i x)
  exact congrFun ((P202.Topology.covering_to_library hp.1).eq_of_comp_eq ct (ca i) eq x₀ (hg i))

end IndexGeometry.TOP08.MatrixPairedTrace

namespace IndexGeometry.TOP08.MatrixPairedTrace
open JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

namespace Link
open P202.Homology.CellLocalization P202Specs.SingularChains
open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

variable {k : ℕ} {Q : Pair.{0}}

/-- An individual characteristic disk induces the relative isomorphism.
Use a radial collar of the equator for excision. -/
theorem diskIso {f : diskPair k ⟶ Q} (a : DiskCopies.Attachment f) :
    IsIso (pushH k f) := by
  let W : Set (disk k) := {x | 1/2 < ‖x.val‖}
  apply DiskCopies.attachmentIso a _ W _ _ k
  · exact isClosed_eq continuous_subtype_val.norm continuous_const
  · exact isOpen_lt continuous_const continuous_subtype_val.norm
  refine ⟨?_,outerDiskDeformation k,outerDiskDeformation_zero k,
    outerDiskDeformation_one k,outerDiskDeformation_fixed k⟩
  intro x hx
  change ‖x.val‖ = 1 at hx
  change 1/2 < ‖x.val‖
  rw [hx]
  norm_num

/-- Use the same boundary orientation as the upper disk differential. -/
theorem relativeGenerator (hk : 1 ≤ k)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (A : Set (Surface k)) [Nonempty A] [ContractibleSpace A] :
    IsGenerator ℤ (homologyMap (projection HandleBoundary.K
      (⟨TopCat.of (Surface k),A⟩ : Pair)) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)) := by
  let P := diskPair (k+1)
  let : Nonempty P.space := ⟨⟨0,by simp⟩⟩
  let : ContractibleSpace P.space := Singular.diskContractible _
  have zero (r : ℕ) (hr : 0 < r) : Limits.IsZero (homology ℤ ℤ P.space r) :=
    (P202.SingularDegreeZero.reducedPositiveIso ℤ ℤ P.space r hr).isZero_iff.mp
      (P202.PrismHomotopy.contractible ℤ ℤ P.space r)
  let δ := connecting e (↑(k+1 : ℕ)) k (by simp)
  have : IsIso δ := (shortExact_of_degreewise_shortExact _ e).isIso_δ
    (↑(k+1 : ℕ)) k (by simp) (zero _ (by omega)) (zero _ hk)
  let R : Pair := ⟨TopCat.of (Surface k),A⟩
  let : Nonempty R.sub := inferInstanceAs (Nonempty A)
  let : ContractibleSpace R.sub := inferInstanceAs (ContractibleSpace A)
  have := P202.AlexanderDuality.contractibleSubspace_projection_isIso ℤ R k hk
  exact (gen_iff ℤ (homologyMap (projection HandleBoundary.K R) k) _).mpr
    ((gen_iff ℤ δ w).mpr hw)

/-- A sphere given by two closed disks with the equatorial identification. -/
structure Double (k : ℕ) where
  outside : disk k → Surface k
  inside : disk k → Surface k
  left : Topology.IsEmbedding outside
  right : Topology.IsEmbedding inside
  cover : ∀ x, x ∈ range outside ∨ x ∈ range inside
  meet : ∀ y, inside y ∈ range outside ↔ y ∈ (diskPair k).subspace

namespace Double
variable (J : Double k)
def rel : Pair := ⟨TopCat.of (Surface k),range J.outside⟩
def freeDisk : diskPair k ⟶ J.rel :=
  ⟨TopCat.ofHom ⟨J.inside,J.right.continuous⟩,fun x => (J.meet x).mpr⟩
def forget : supportedPair (Surface k) univ ⟶ J.rel :=
  ⟨𝟙 _,fun x h => False.elim (h (mem_univ x))⟩

theorem attached : DiskCopies.Attachment J.freeDisk := by
  let : CompactSpace (disk k) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : T2Space (Surface k) := (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).isEmbedding.t2Space
  let : T2Space J.rel.space := inferInstanceAs (T2Space (Surface k))
  let : CompactSpace (diskPair k).space := inferInstanceAs (CompactSpace (disk k))
  have closed : IsClosed (range J.outside) := (isCompact_range J.left.continuous).isClosed
  let : CompactSpace J.rel.sub := isCompact_iff_compactSpace.mp (isCompact_range J.left.continuous)
  refine ⟨closed,?_,J.meet,J.right.injective.injOn⟩
  let f := Sum.elim (Subtype.val : J.rel.sub → J.rel.space) J.freeDisk.map
  have c : Continuous f := continuous_sum_dom.mpr ⟨continuous_subtype_val,J.right.continuous⟩
  have sur : Function.Surjective f := by
    intro x
    rcases J.cover x with h | ⟨y,hy⟩
    · exact ⟨.inl ⟨x,h⟩,rfl⟩
    · exact ⟨.inr y,hy⟩
  exact c.isClosedMap.isQuotientMap c sur

theorem generator (hk : 1 ≤ k)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w) :
    ∃ z : H (diskPair k) k, IsGenerator ℤ z ∧
      pushH k J.freeDisk z = pushH k J.forget (absoluteToSupported ℤ (Surface k) k
        (connecting e (↑(k+1 : ℕ)) k (by simp) w)) := by
  let : Nonempty (disk k) := ⟨⟨0,by simp⟩⟩
  let : ContractibleSpace (disk k) := Singular.diskContractible _
  let : Nonempty (range J.outside) := ⟨_,mem_range_self (Classical.arbitrary _)⟩
  let : ContractibleSpace (range J.outside) := J.left.toHomeomorph.symm.contractibleSpace
  have h := relativeGenerator hk e w hw (range J.outside)
  let v := absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)
  have hv : IsGenerator ℤ (pushH k J.forget v) := by
    unfold v
    rw [pushAbsolute,show J.forget.map = 𝟙 _ from rfl,HandleBoundary.K.map_id,Category.id_comp]
    exact h
  have := diskIso J.attached
  let L := (asIso (pushH k J.freeDisk)).toLinearEquiv
  exact ⟨_,DiskCopies.pullGenerator L _ hv,L.apply_symm_apply _⟩

/-- Compute the image of the linking sphere. Only the free disk moves,
and the entire rim stays in the relative subspace. -/
theorem image (hk : 1 ≤ k)
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (t : supportedPair (Surface k) univ ⟶ Q) (c : diskPair k ⟶ Q)
    (old : ∀ x, t.map (J.outside x) ∈ Q.subspace)
    (motion : C(unitInterval × disk k,Q.space))
    (start : ∀ x, motion (0,x) = t.map (J.inside x))
    (finish : ∀ x, motion (1,x) = c.map x)
    (rim : ∀ s x, x ∈ (diskPair k).subspace → motion (s,x) ∈ Q.subspace) :
    ∃ z : H (diskPair k) k, IsGenerator ℤ z ∧
      pushH k t (absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)) =
        pushH k c z := by
  obtain ⟨z,hz,eq⟩ := J.generator hk e w hw
  let r : J.rel ⟶ Q := ⟨t.map,by rintro _ ⟨x,rfl⟩; exact old x⟩
  let hom : P202Specs.PrismHomotopy.PairHomotopy (J.freeDisk ≫ r) c :=
    ⟨⟨motion,start,finish⟩,fun s x => rim s _ x.property⟩
  have same := (JointTopology.Singular.relativeHomology_conditional ℤ ℤ hom (k : ℤ)).1
  refine ⟨z,hz,?_⟩
  change pushH k (J.forget ≫ r) _ = _
  rw [← pushTwice,← eq,pushTwice]
  exact congrArg (fun u : H (diskPair k) k ⟶ H Q k => u z) same

/-- Fix the lift at the prescribed core before calculating the linking class. -/
theorem lifted (hk : 2 ≤ k)
    {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}
    (hp : regularCover p) {V A : Set Y}
    (c : diskPair k ⟶ liftedPair p V A)
    (t : C(Surface k,Y)) (ht : ∀ x, t x ∈ V)
    (old : ∀ x, t (J.outside x) ∈ A)
    (H₀ : C(unitInterval × disk k,Y)) (inV : ∀ z, H₀ z ∈ V)
    (start : ∀ x, H₀ (0,x) = t (J.inside x))
    (finish : ∀ x, H₀ (1,x) = p (c.map x).val)
    (rim : ∀ s x, x ∈ (diskPair k).subspace → H₀ (s,x) ∈ A) :
    ∃ b : supportedPair (Surface k) univ ⟶ liftedPair p V A,
      (∀ x, p (b.map x).val = t x) ∧
      ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w →
      ∃ z : H (diskPair k) k, IsGenerator ℤ z ∧
        pushH k b (absoluteToSupported ℤ (Surface k) k (connecting e (↑(k+1 : ℕ)) k (by simp) w)) =
          pushH k c z := by
  let d := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  let : SimplyConnectedSpace (P202.Cellular.Sphere (k+1)) :=
    (P202.Topology.spheresSimplyConnected k hk).2
  let : SimplyConnectedSpace (Surface k) := d.toHomotopyEquiv.simplyConnectedSpace
  let : LocallyPathConnectedSpace (P202.Cellular.Sphere (k+1)) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _
  let : LocallyPathConnectedSpace (Surface k) := d.symm.locallyPathConnectedSpace
  let : Nonempty (disk k) := ⟨⟨0,by simp⟩⟩
  let : ContractibleSpace (disk k) := Singular.diskContractible _
  let F : C(disk k × unitInterval,Y) :=
    ⟨fun z => H₀ (unitInterval.symm z.2,z.1),H₀.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_snd).prodMk continuous_fst)⟩
  let a : C(disk k,E) := ⟨fun x => (c.map x).val,continuous_subtype_val.comp c.map.hom.continuous⟩
  have a0 (x) : p (a x) = F (x,0) := by
    change _ = H₀ (unitInterval.symm 0,x)
    rw [unitInterval.symm_zero,finish]
    rfl
  obtain ⟨L,⟨pL,L0⟩,_⟩ := HCover.homotopyLifting E Y (disk k) p hp.1 F a a0
  have L1 (x) : p (L (x,1)) = t (J.inside x) := by
    rw [pL]
    change H₀ (unitInterval.symm 1,x) = _
    rw [unitInterval.symm_one,start]
  let x₀ : disk k := Classical.arbitrary _
  have cover := P202.Topology.covering_to_library hp.1
  obtain ⟨B,⟨base,proj⟩,_⟩ :=
    cover.existsUnique_continuousMap_lifts t (J.inside x₀) (L (x₀,1)) (L1 x₀)
  have agree : B ∘ J.inside = fun x => L (x,1) :=
    cover.eq_of_comp_eq (B.continuous.comp J.right.continuous)
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (funext fun x => (congrFun proj _).trans (L1 x).symm) x₀ base
  let b : supportedPair (Surface k) univ ⟶ liftedPair p V A :=
    ⟨TopCat.ofHom ⟨fun x => ⟨B x,show p (B x) ∈ V from
      by rw [show p (B x) = t x from congrFun proj x]; exact ht x⟩,B.continuous.subtype_mk _⟩,fun x hx => (hx (mem_univ x)).elim⟩
  refine ⟨b,congrFun proj,?_⟩
  intro e w hw
  have eq (s x) : p (L (x,unitInterval.symm s)) = H₀ (s,x) := by
    rw [pL]
    exact congrArg H₀ (Prod.ext (unitInterval.symm_symm s) rfl)
  let motion : C(unitInterval × disk k,(liftedPair p V A).space) :=
    ⟨fun z => ⟨L (z.2,unitInterval.symm z.1),show p _ ∈ V from
      (eq z.1 z.2).symm ▸ inV z⟩,(L.continuous.comp (continuous_snd.prodMk
        (unitInterval.continuous_symm.comp continuous_fst))).subtype_mk _⟩
  apply J.image (by omega) e w hw b c _ motion
  · intro x
    apply Subtype.ext
    change L (x,unitInterval.symm 0) = B (J.inside x)
    rw [unitInterval.symm_zero]
    exact (congrFun agree x).symm
  · intro x
    apply Subtype.ext
    change L (x,unitInterval.symm 1) = _
    rw [unitInterval.symm_one,L0]
    rfl
  · intro s x hx
    change p (L (x,unitInterval.symm s)) ∈ A
    rw [eq]
    exact rim s x hx
  · intro x
    change p (B (J.outside x)) ∈ A
    rw [show p (B (J.outside x)) = t (J.outside x) from congrFun proj _]
    exact old x

def param (k : ℕ) : supportedPair (Surface k) univ ⟶ BandSpec.spherePair k :=
  ⟨TopCat.ofHom ⟨P202.SpheresDisks.diskBoundaryHomeomorph (k+1),
    (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).continuous⟩,
    fun x hx => (hx (mem_univ x)).elim⟩

/-- Move the entire sphere from the cut through the product extension.
The exterior disk need only be in the old part at the initial cut. -/
theorem transport {Y E : Type} [TopologicalSpace Y] [TopologicalSpace E] {p : E → Y}
    (hp : regularCover p) {V A : Set Y}
    (b : supportedPair (Surface k) univ ⟶ liftedPair p V A)
    (f : C(Surface k × unitInterval,Y)) (hf : ∀ z, f z ∈ V)
    (h0 : ∀ x, p (b.map x).val = f (x,0)) :
    ∃ a : BandSpec.spherePair k ⟶ liftedPair p V A,
      (∀ x : Surface k, p (a.map (P202.SpheresDisks.diskBoundaryHomeomorph (k+1) x)).val =
        f (x,1)) ∧
      ∀ v : H (supportedPair (Surface k) univ) k,
      pushH k a (pushH k (param k) v) = pushH k b v := by
  let d := P202.SpheresDisks.diskBoundaryHomeomorph (k+1)
  let b₀ : C(Surface k,E) :=
    ⟨fun x => (b.map x).val,continuous_subtype_val.comp b.map.hom.continuous⟩
  obtain ⟨l,⟨hl,start⟩,_⟩ := HCover.homotopyLifting E Y _ p hp.1 f b₀ h0
  let L : C(Surface k × unitInterval,fullLift p V) :=
    ⟨fun z => ⟨l z,show p (l z) ∈ V from (hl z).symm ▸ hf z⟩,l.continuous.subtype_mk _⟩
  let a : BandSpec.spherePair k ⟶ liftedPair p V A :=
    ⟨TopCat.ofHom ⟨fun y => L (d.symm y,1),
      L.continuous.comp (d.symm.continuous.prodMk continuous_const)⟩,fun _ h => False.elim h⟩
  let u : supportedPair (Surface k) univ ⟶ BandSpec.spherePair k :=
    param k
  have endpt (x : Surface k) : L (x,1) = a.map (d x) := by
    change _ = L (d.symm (d x),1)
    rw [d.symm_apply_apply]
  let h : P202Specs.PrismHomotopy.PairHomotopy b (u ≫ a) :=
    ⟨⟨⟨L ∘ Prod.swap,L.continuous.comp continuous_swap⟩,
      fun x => Subtype.ext (start x),endpt⟩,fun _ x => (x.property (mem_univ x.val)).elim⟩
  refine ⟨a,fun x => ?_,fun v => ?_⟩
  · change p (a.map (d x)).val = _
    rw [← endpt]
    exact hl _
  · rw [pushTwice]
    exact congrArg (fun m : H (supportedPair (Surface k) univ) k ⟶ H (liftedPair p V A) k =>
      m v) (JointTopology.Singular.relativeHomology_conditional ℤ ℤ h (k : ℤ)).1.symm

theorem extensionContinuous {d : ℕ} {L : HandleData.Closed.{0} d}
    {X Y : Body (d+1)} {F : Face X L} {G : Face Y L}
    {s} (e : Extension F G s) : Continuous s := by
  cases e with
  | skip => exact continuous_id
  | strip _ t _ _ => exact continuous_iff_continuousAt.mpr fun x => (t.oldEmb.1 x).1

variable {d q : ℕ} {L N : HandleData.Closed.{0} d}
    {X Y : Body (d+1)} {F : Face X L} {G : Face Y N}

set_option synthInstance.maxHeartbeats 160000 in
/-- A free disk over any fixed normal coordinate moves to the marked
core. Every intermediate rim lies on the original attaching wall. -/
theorem freeMotion (P : HandleLayer F G k q) (m : {m // m ∈ P.marks})
    (r : HandleData.Disk q) :
    ∃ h : C(unitInterval × disk k,P.cut.X),
      (∀ x, h (0,x) = m.val.2 (OneLayer.coord k x,r)) ∧
      (∀ x, h (1,x) = m.val.2 (axis k q (OneLayer.coord k x))) ∧
      ∀ s x, x ∈ (diskPair k).subspace → h (s,x) ∈ range P.beforeStrip := by
  have mark := ((LayerRetract.batchMotion P.handles).1.2.1 m.val m.property)
  let a : unitInterval → HandleData.Disk q := fun s =>
    ⟨(1-s.val) • r.val,by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr s.property.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.property.1)).trans r.property⟩
  have ca : Continuous a := by unfold a; fun_prop
  have cc : Continuous (OneLayer.coord k) :=
    continuous_subtype_val.subtype_mk (fun x => (OneLayer.coord k x).property)
  let h : C(unitInterval × disk k,P.cut.X) :=
    ⟨fun z => m.val.2 (OneLayer.coord k z.2,a z.1),
      mark.1.continuous.comp ((cc.comp continuous_snd).prodMk (ca.comp continuous_fst))⟩
  refine ⟨h,?_,?_,?_⟩
  · intro x
    exact congrArg m.val.2 (Prod.ext rfl (Subtype.ext (by simp [a])))
  · intro x
    exact congrArg m.val.2 (Prod.ext rfl (Subtype.ext (by simp [a,axis])))
  intro s x hx
  let z : Wall k q := (⟨x.val,hx⟩,a s)
  exact ⟨F.map (m.val.1.a z),(mark.2 _ _).mpr ⟨z,rfl,rfl⟩⟩

/-- The lifted linking class for a single marked handle in a batch.
Taking j to be the identity computes the class before the next layer
has been built. Taking j to be the inclusion computes it in the body. -/
theorem linkingGenerator (hk : 2 ≤ k)
    (P : HandleLayer F G k q) (m : {m // m ∈ P.marks})
    (r : HandleData.Disk q) (t : C(Surface k,N.X))
    (old : ∀ x, P.outgoing.map (t (J.outside x)) ∈ range P.beforeStrip)
    (free : ∀ x, P.outgoing.map (t (J.inside x)) = m.val.2 (OneLayer.coord k x,r))
    {Z E : Type} [TopologicalSpace Z] [TopologicalSpace E] {p : E → Z}
    (hp : regularCover p) (j : Y.X → Z) (cj : Continuous j)
    (c : diskPair k ⟶ liftedPair p (range j) ((j ∘ P.afterStrip) '' range P.beforeStrip))
    (pc : ∀ x, p (c.map x).val =
      j (P.afterStrip (m.val.2 (axis k q (OneLayer.coord k x))))) :
    ∃ a : BandSpec.spherePair k ⟶ liftedPair p (range j) ((j ∘ P.afterStrip) '' range P.beforeStrip),
      (∀ x : Surface k, p (a.map ((param k).map x)).val = j (G.map (t x))) ∧
      ∀ (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
        (w : H (diskPair (k+1)) (↑(k+1 : ℕ))), IsGenerator ℤ w →
      ∃ z : H (diskPair k) k, IsGenerator ℤ z ∧
        pushH k a (pushH k (param k) (absoluteToSupported ℤ (Surface k) k
          (connecting e (↑(k+1 : ℕ)) k (by simp) w))) = pushH k c z := by
  have co : Continuous P.outgoing.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (P.outgoing.embedding.1 x).1)
  have cs := cj.comp (extensionContinuous P.extension)
  let cut : C(Surface k,Z) :=
    ⟨(j ∘ P.afterStrip) ∘ P.outgoing.map ∘ t,cs.comp (co.comp t.continuous)⟩
  obtain ⟨h,h₀,h₁,hr⟩ := freeMotion P m r
  let motion : C(unitInterval × disk k,Z) :=
    ⟨(j ∘ P.afterStrip) ∘ h,cs.comp h.continuous⟩
  have start (x) : motion (0,x) = cut (J.inside x) :=
    congrArg (j ∘ P.afterStrip) ((h₀ x).trans (free x).symm)
  have finish (x) : motion (1,x) = p (c.map x).val :=
    (congrArg (j ∘ P.afterStrip) (h₁ x)).trans (pc x).symm
  obtain ⟨b,pb,hb⟩ := J.lifted hk hp c cut (fun x => ⟨_,rfl⟩)
    (fun x => ⟨_,old x,rfl⟩) motion (fun z => ⟨_,rfl⟩) start finish
    (fun s x hx => ⟨_,hr s x hx,rfl⟩)
  obtain ⟨ct,bot,top⟩ := levelCoords P.extension
  let f : C(Surface k × unitInterval,Z) :=
    ⟨fun z => j (Cocore.level P.extension (t z.1) z.2),
      cj.comp (ct.comp ((t.continuous.comp continuous_fst).prodMk continuous_snd))⟩
  obtain ⟨a,pa,ha⟩ := transport hp b f (fun z => ⟨_,rfl⟩)
    (fun x => (pb x).trans (congrArg j (bot (t x)).symm))
  refine ⟨a,fun x => (pa x).trans (congrArg j (top (t x))),?_⟩
  intro e w hw
  obtain ⟨z,hz,eq⟩ := hb e w hw
  exact ⟨z,hz,(ha _).trans eq⟩

def diskCoords (k : ℕ) : disk k ≃ₜ HandleData.Disk k where
  toFun := OneLayer.coord k
  invFun := OneLayer.uncoord k
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk (fun x => (OneLayer.coord k x).property)
  continuous_invFun := continuous_subtype_val.subtype_mk (fun x => (OneLayer.uncoord k x).property)

theorem disjointBlocks (P : HandleLayer F G k q) {m u : {m // m ∈ P.marks}}
    (hne : m ≠ u) : Disjoint (range m.val.2) (range u.val.2) := by
  let : Std.Symm (fun a b : Mark L P.cut k q =>
      Disjoint (range a.2) (range b.2)) := ⟨fun _ _ h => h.symm⟩
  exact (LayerRetract.batchMotion P.handles).1.2.2.forall m.property u.property
    (fun e => hne (Subtype.ext e))

end Double
end Link
end IndexGeometry.TOP08.MatrixPairedTrace

namespace IndexGeometry.TOP08.MatrixPairedTrace
open JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

namespace CoverMap
open SubgroupCover P202.Topology.SubgroupCoverConstruction
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X}

def send (f : C(X,Y)) (q : HCover.Spec.Total x) : HCover.Spec.Total (f x) :=
  mkClass ⊥ (q.2.out.map f)

lemma send_mk (f : C(X,Y)) {z : X} (a : PathClass x z) :
    send f (mkClass ⊥ a) = mkClass ⊥ (a.map f) := by
  have e : (Quotient.mk (classSetoid x ⊥ z) a).out = a :=
    HCover.class_injective (congrArg (Sigma.mk z) (Quotient.out_eq _))
  unfold send
  change mkClass ⊥ ((Quotient.mk (classSetoid x ⊥ z) a).out.map f) = _
  rw [e]

lemma mapTrans (f : C(X,Y)) {z w : X} (a : PathClass x z) (b : PathClass z w) :
    (a.trans b).map f = (a.map f).trans (b.map f) := by
  induction a using Quotient.inductionOn with
  | _ a =>
    induction b using Quotient.inductionOn with
    | _ b => exact congrArg Path.Homotopic.Quotient.mk (a.map_trans b f.continuous)

lemma equivariant (f : C(X,Y)) (g : Pi1 X x) (q : HCover.Spec.Total x) :
    send f (HCover.Spec.prepend g q) =
      HCover.Spec.prepend ((show PointedMap X Y x (f x) from ⟨f,rfl⟩).induced g)
        (send f q) := by
  obtain ⟨⟨z,a⟩,rfl⟩ := (HCover.identification x).2 q
  change send f (HCover.Spec.prepend g (mkClass ⊥ a)) =
    HCover.Spec.prepend _ (send f (mkClass ⊥ a))
  rw [HCover.prependClass,send_mk,send_mk,HCover.prependClass,mapTrans,
    P202.Topology.induced_pathClass]
  rw [Path.Homotopic.Quotient.cast_rfl_rfl]

lemma continuous [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
    (f : C(X,Y)) : Continuous (send (x := x) f) := by
  apply continuous_generateFrom_iff.mpr
  rintro _ ⟨z,a,U,hU,hz,rfl⟩
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨⟨v,b⟩,rfl⟩ := (HCover.identification x).2 q
  change send f (mkClass ⊥ b) ∈ sheet ⊥ a U at hq
  rw [send_mk] at hq
  have hv : v ∈ f ⁻¹' U := sheet_endpoint_mem ⊥ a hq
  obtain ⟨W,hw,sub,hW⟩ := neighborhoodBasis X hs v (f ⁻¹' U) (hU.1.preimage f.continuous) hv
  apply Filter.mem_of_superset ((sheet_isOpen ⊥ b hW hw).mem_nhds (center_mem_sheet ⊥ b hw))
  intro p hp
  obtain ⟨η,hη,eq⟩ := hp
  change send f p ∈ sheet ⊥ a U
  rw [← sheet_recenter ⊥ a (b.map f) hq]
  refine ⟨η.map f.continuous,fun t => sub (hη t),?_⟩
  rw [Path.Homotopic.Quotient.mk_map,← mapTrans,← send_mk,eq]

abbrev proj (x : X) : HCover.Spec.Total x → X := endpoint ⊥

/-- The canonical comparison is defined even when f does not induce
an isomorphism on fundamental groups. -/
def liftPair [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
    (x : X) (f : C(X,Y)) (A : Set X) (B : Set Y) (h : MapsTo f A B) :
    liftedPair (proj x) (range id) A ⟶ liftedPair (proj (f x)) (range f) B :=
  ⟨TopCat.ofHom ⟨fun q => ⟨send f q.val,⟨q.val.1,rfl⟩⟩,
    ((continuous hs f).comp continuous_subtype_val).subtype_mk _⟩,
    fun _ ha => h ha⟩

variable {G : Type} [Group G]

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem transportAction {E D : Type} [TopologicalSpace E] [TopologicalSpace D]
    {p : E → X} {q : D → Y} {V A : Set X} {W B : Set Y}
    (u : liftedPair p V A ⟶ liftedPair q W B)
    (σ : G →* deckGroup p) (τ : G →* deckGroup q)
    (comm : ∀ g, (pairAction p V A (σ g)).asHom ≫ u =
        u ≫ (pairAction q W B (τ g)).asHom)
    (k : ℤ) (r : MonoidAlgebra ℤ G) (z : H (liftedPair p V A) k) :
    pushH k u ((rep (action p (MonoidHom.id _) V A) k).asAlgebraHom
      (MonoidAlgebra.mapDomainRingHom ℤ σ r) z) =
      (rep (action q (MonoidHom.id _) W B) k).asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ τ r) (pushH k u z) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | single g n =>
    have single {T : Type} [Group T] (ρ : G →* T) :
        MonoidAlgebra.mapDomainRingHom ℤ ρ (MonoidAlgebra.single g n) =
          MonoidAlgebra.single (ρ g) n := MonoidAlgebra.mapDomain_single
    have eval {B T : Type} [TopologicalSpace T] (b : T → B) (S U : Set B)
        (y : H (liftedPair b S U) k) (h : deckGroup b) :
        (rep (action b (MonoidHom.id _) S U) k).asAlgebraHom
          (MonoidAlgebra.single h n) y =
          n • pushH k (pairAction b S U h).asHom y := by
      let ev : MonoidAlgebra ℤ (deckGroup b) →+ H (liftedPair b S U) k := {
        toFun := fun r => (rep (action b (MonoidHom.id _) S U) k).asAlgebraHom r y
        map_zero' := by rw [map_zero]; rfl
        map_add' := by intro r s; rw [map_add]; rfl }
      change ev _ = _
      rw [show MonoidAlgebra.single h n = n • MonoidAlgebra.single h (1 : ℤ) from by
        rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one],map_zsmul]
      change n • (rep (action b (MonoidHom.id _) S U) k).asAlgebraHom
        (MonoidAlgebra.single h 1) y = _
      rw [Representation.asAlgebraHom_single_one]
      rfl
    rw [single,single,eval,eval,map_zsmul,pushTwice,pushTwice,comm]

/-- Transport a based row made on the intermediate cover to the final
cover using the actual pointed inclusion. -/
theorem transportRow [LocallyPathConnectedSpace X] (hs : SemilocallySimplyConnected X)
    {M : Type} [TopologicalSpace M] {b : M} (i : PointedMap M X b x)
    (f : C(X,Y)) (A : Set X) (B : Set Y) (h : MapsTo f A B)
    (e : Pi1 X x ≃* deckGroup (proj x))
    (e' : Pi1 Y (f x) ≃* deckGroup (proj (f x)))
    (he : ∀ g q, (e g).val q = HCover.Spec.prepend g q)
    (he' : ∀ g q, (e' g).val q = HCover.Spec.prepend g q)
    {n : ℕ} (R : Fin n → MonoidAlgebra ℤ (Pi1 M b)) (k : ℤ)
    (z : Fin n → H (liftedPair (proj x) (range id) A) k)
    (w : H (liftedPair (proj x) (range id) A) k)
    (row : w = ∑ j, (rep (action (proj x) (MonoidHom.id _) (range id) A) k).asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced) (R j)) (z j)) :
    let u := liftPair hs x f A B h
    let t : PointedMap X Y x (f x) := ⟨f,rfl⟩
    pushH k u w = ∑ j, (rep (action (proj (f x)) (MonoidHom.id _) (range f) B) k).asAlgebraHom
      (MonoidAlgebra.mapDomainRingHom ℤ (e'.toMonoidHom.comp (t.comp i).induced) (R j))
        (pushH k u (z j)) := by
  intro u t
  rw [row,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply transportAction
  intro g
  apply PairMap.ext
  apply ConcreteCategory.hom_ext
  intro y
  apply Subtype.ext
  change send f ((e (i.induced g)).val y.val) =
    (e' ((t.comp i).induced g)).val (send f y.val)
  rw [he,he',P202.Topology.induced_comp,MonoidHom.comp_apply]
  exact equivariant f _ _

end CoverMap
open MatrixDualSpec BandSpec IndexGeometry.TOP08.Geometry
open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2

variable {d n k : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    {D : Type} [TopologicalSpace D] {M : Space} {p : D → C.W.X}

/-- Extend each prescribed lower disk lift to its entire marked block. -/
theorem extendCores [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C k)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks})
    (c : Fin n → (diskPair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (pc : ∀ j x, p ((c j).map x).val = T.upper.old (T.lower.afterStrip
      ((lo j).val.2 (axis k (d+1-k) (OneLayer.coord k x))))) :
    ∃ l : {m // m ∈ T.lower.marks} → Handle k (d+1-k) → D,
      (∀ i, Continuous (l i) ∧ p ∘ l i = (T.upper.old ∘ T.lower.afterStrip) ∘ i.val.2) ∧
      ∀ j x, ((c j).map x).val = l (lo j) (axis k (d+1-k) (OneLayer.coord k x)) := by
  obtain ⟨low,_⟩ := Handles.stages T hp
  obtain ⟨l,hl⟩ := low.2.1
  let a : disk k → Handle k (d+1-k) := axis k (d+1-k) ∘ OneLayer.coord k
  have ca : Continuous a :=
    (Link.Double.diskCoords k).continuous.prodMk continuous_const
  let x₀ : disk k := ⟨0,by simp⟩
  have atCenter (j) : p (l (lo j) (a x₀)) = p ((c j).map x₀).val :=
    (congrFun (hl _).2 _).trans (pc j x₀).symm
  choose g hg using fun j => hp.2 _ _ (atCenter j)
  let l' := fun i => (g (lo.symm i)).val ∘ l i
  have h (i) : Continuous (l' i) ∧ p ∘ l' i = (T.upper.old ∘ T.lower.afterStrip) ∘ i.val.2 :=
    ⟨(g _).val.continuous.comp (hl i).1,
      funext fun x => ((g _).property _).trans (congrFun (hl i).2 _)⟩
  refine ⟨l',h,?_⟩
  intro j
  let : Nonempty (diskPair k).space := ⟨x₀⟩
  let : ContractibleSpace (diskPair k).space := Singular.diskContractible _
  let : PreconnectedSpace (diskPair k).space := inferInstance
  let : PreconnectedSpace (disk k) := inferInstanceAs (PreconnectedSpace (diskPair k).space)
  have ct : Continuous (fun x : disk k => ((c j).map x).val) :=
    continuous_subtype_val.comp (c j).map.hom.continuous
  exact congrFun ((P202.Topology.covering_to_library hp.1).eq_of_comp_eq ct
    ((h (lo j)).1.comp ca) (funext fun x => (pc j x).trans (congrFun (h _).2 (a x)).symm)
    x₀ (by simp only [l',Function.comp_apply,lo.symm_apply_apply]; exact (hg j).symm))

theorem rowsOfBoundary [ConnectedSpace D] (hp : regularCover p) (T : TwoLayer C k)
    (hk : 1 ≤ k) (level : T.middle.X ≃ₜ M)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    (c : Fin n → (diskPair k ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (pc : ∀ j x, p ((c j).map x).val = T.upper.old (T.lower.afterStrip
      ((lo j).val.2 (axis k (d+1-k) (OneLayer.coord k x)))))
    (a : Fin n → (supportedPair (Surface k) univ ⟶ liftedPair p (range T.upper.old) (bottom T)))
    (pa : ∀ i (x : Surface k), p ((a i).map x).val =
      T.upper.old (T.intermediate.outgoing.map ((hi i).val.1.a
        (⟨x.val.val,x.property⟩,⟨0,by simp⟩))))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (z : Fin n → H (diskPair k) k) (hz : ∀ j, IsGenerator ℤ (z j))
    (e : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p)))
    (row : ∀ i, pushH k (a i) (absoluteToSupported ℤ (Surface k) k
      (connecting e (↑(k+1 : ℕ)) k (by simp) w)) =
      ∑ j, (rep (action p (MonoidHom.id _) (range T.upper.old) (bottom T)) k).asAlgebraHom
        (R i j) (pushH k (c j) (z j))) :
    ∃ F : Side T p n M, F.lo = lo ∧ F.hi = hi ∧ F.level = level ∧ F.rows R ∧
      ∀ j (r : belt k (d+1-k)) x, T.lower.outgoing.map x = (F.lo j).val.2 r.val →
        p (F.b j r) = T.upper.old (T.intermediate.outgoing.map x) := by
  obtain ⟨l,hl,cl⟩ := extendCores hp T lo c pc
  let o := fun i => pushH k (intoLocal k) (z (lo.symm i))
  have iso : IsIso (pushH k (intoLocal k)) := by
    have := DiskProduct.diskToLocal ℤ k
    exact (quasiIsoAt_iff_isIso_homologyMap _ (k : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal k)) (k : ℤ))
  have ho (i) : IsGenerator ℤ (o i) := (gen_iff ℤ (pushH k (intoLocal k)) _).mpr (hz _)
  obtain ⟨b,_,pb,upper⟩ := sideLifts hp T hk lo hi level l hl o ho (fun _ => w) (fun _ => hw)
  obtain ⟨F,flo,fhi,flv,fl,fo,fw,fb,fa⟩ :=
    upper (fun i x => ((a i).map x).val)
      (fun i => continuous_subtype_val.comp (a i).map.hom.continuous) pa
  refine ⟨F,flo,fhi,flv,?_,by rw [fb,flo]; exact pb⟩
  obtain ⟨_,_,h,_⟩ := Handles.stages T hp
  refine ⟨h,c,z,by rw [fl,flo]; exact cl,?_,?_⟩
  · intro j
    exact ⟨hz j,by rw [fo,flo]; simp only [o,lo.symm_apply_apply]⟩
  intro δ i
  have eq : sphereMap (bottom T) (F.u i) = a i := by
    apply PairMap.ext
    apply ConcreteCategory.hom_ext
    exact fun x => Subtype.ext (congrFun (congrFun fa i) x)
  have sub : bottom T ⊆ range T.upper.old := by
    rintro _ ⟨x,_,rfl⟩
    exact ⟨_,rfl⟩
  obtain ⟨_,hδ⟩ := connectingDisk sub h (F.u i) w
  rw [eq] at hδ
  rw [fw]
  exact hδ.trans (row i)

open CoverMap

def upperInclusion (T : TwoLayer C k) : C(T.intermediate.W.X,C.W.X) :=
  ⟨T.upper.old,(LayerRetract.layerMotion T.upper (.inl T.intermediate.compact)).1.1.continuous⟩

abbrev intermediateBottom (T : TwoLayer C k) :=
  T.lower.afterStrip '' range T.lower.beforeStrip

/-- Rows can be specified entirely downstairs at the time the upper
feet are chosen. No inverse of the inclusion on fundamental groups is
needed. The upper disk lift is fixed by the transported based sphere. -/
theorem rowsFromIntermediate (T : TwoLayer C k) (hk : 1 ≤ k)
    (level : T.middle.X ≃ₜ M)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks T.upper})
    {B : Type} [TopologicalSpace B] {x : B} {y : T.intermediate.W.X}
    (i : PointedMap B T.intermediate.W.X x y)
    [ConnectedSpace (HCover.Spec.Total (T.upper.old y))]
    (hp : regularCover (proj (T.upper.old y)))
    (e : Pi1 T.intermediate.W.X y ≃* deckGroup (proj y))
    (e' : Pi1 C.W.X (T.upper.old y) ≃* deckGroup (proj (T.upper.old y)))
    (he : ∀ g q, (e g).val q = HCover.Spec.prepend g q)
    (he' : ∀ g q, (e' g).val q = HCover.Spec.prepend g q)
    (c : Fin n → (diskPair k ⟶ liftedPair (proj y) (range id) (intermediateBottom T)))
    (pc : ∀ j x, proj y ((c j).map x).val = T.lower.afterStrip
      ((lo j).val.2 (axis k (d+1-k) (OneLayer.coord k x))))
    (a : Fin n → (BandSpec.spherePair k ⟶ liftedPair (proj y) (range id) (intermediateBottom T)))
    (pa : ∀ j (u : Surface k), proj y ((a j).map ((Link.Double.param k).map u)).val =
      T.intermediate.outgoing.map ((hi j).val.1.a (⟨u.val.val,u.property⟩,⟨0,by simp⟩)))
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (z : Fin n → H (diskPair k) k) (hz : ∀ j, IsGenerator ℤ (z j))
    (δ : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 B x)))
    (row : ∀ h, pushH k (a h) (pushH k (Link.Double.param k)
        (absoluteToSupported ℤ (Surface k) k (connecting δ (↑(k+1 : ℕ)) k (by simp) w))) =
      ∑ j, (rep (action (proj y) (MonoidHom.id _) (range id) (intermediateBottom T)) k).asAlgebraHom
        (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced) (R h j))
        (pushH k (c j) (z j))) :
    let t : PointedMap T.intermediate.W.X C.W.X y (T.upper.old y) := ⟨upperInclusion T,rfl⟩
    ∃ F : Side T (proj (T.upper.old y)) n M, F.lo = lo ∧ F.hi = hi ∧ F.level = level ∧
      F.rows (R.map (MonoidAlgebra.mapDomainRingHom ℤ (e'.toMonoidHom.comp (t.comp i).induced))) ∧
      ∀ j (r : belt k (d+1-k)) x, T.lower.outgoing.map x = (F.lo j).val.2 r.val →
        proj (T.upper.old y) (F.b j r) = T.upper.old (T.intermediate.outgoing.map x) := by
  intro t
  obtain ⟨loc,hs⟩ := JointTopology.Surgery.SEndLift.manifoldGood T.intermediate.W.smooth
  have inc : MapsTo (upperInclusion T) (intermediateBottom T) (bottom T) := by
    rintro _ ⟨u,hu,rfl⟩
    exact ⟨u,hu,rfl⟩
  let v := liftPair hs y (upperInclusion T) _ _ inc
  refine rowsOfBoundary hp T hk level lo hi (fun j => c j ≫ v)
    (fun j x => congrArg T.upper.old (pc j x))
    (fun j => Link.Double.param k ≫ a j ≫ v)
    (fun j x => congrArg T.upper.old (pa j x)) w hw z hz δ _ ?_
  intro h
  have eq := transportRow hs i (upperInclusion T) _ _ inc e e' he he' (R h) k
    (fun j => pushH k (c j) (z j)) _ (row h)
  dsimp only at eq
  simp_rw [pushTwice,Category.assoc] at eq
  exact eq

end IndexGeometry.TOP08.MatrixPairedTrace

namespace IndexGeometry.TOP08.MatrixPairedTrace
open MatrixDualSpec
open IndexGeometry.TOP08.Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

namespace Access
variable {X I : Type} [TopologicalSpace X]

/-- A separation of the old stage extends by adjoining to each side every
closed piece meeting that side. Connected attaching sets make the two
enlargements disjoint, and local finiteness supplies the closed unions. -/
theorem removePieces {B A : Set X} (hb : IsConnected B) (ha : IsClosed A)
    (ab : A ⊆ B) (C : I → Set X)
    (closed : ∀ s : Set I, IsClosed (⋃ i ∈ s, C i))
    (sep : _root_.Pairwise fun i j => Disjoint (C i) (C j))
    (meet : ∀ i, IsConnected (A ∩ C i))
    (cover : ∀ x ∈ B, x ∈ A ∨ ∃ i, x ∈ C i) : IsConnected A := by
  classical
  constructor
  · obtain ⟨x,h⟩ := hb.nonempty
    rcases cover x h with hx | ⟨i,_⟩
    · exact ⟨x,hx⟩
    · exact (meet i).nonempty.mono inter_subset_left
  rw [isPreconnected_closed_iff]
  intro U V hu hv h eu ev
  let grow (s : Set X) := A ∩ s ∪ ⋃ i ∈ {i | (A ∩ C i ∩ s).Nonempty}, C i
  have cg (s : Set X) (hs : IsClosed s) : IsClosed (grow s) :=
    (ha.inter hs).union (closed _)
  have mem {s : Set X} {i : I} {x : X} (hx : x ∈ C i) (hs : x ∈ grow s) :
      (A ∩ C i ∩ s).Nonempty := by
    rcases hs with hs | hs
    · exact ⟨x,⟨hs.1,hx⟩,hs.2⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp hs
    obtain ⟨hj,hx'⟩ := mem_iUnion.mp hj
    by_cases e : i = j
    · exact e.symm ▸ (show (A ∩ C j ∩ s).Nonempty from hj)
    exact (disjoint_left.mp (sep e) hx hx').elim
  have all : B ⊆ grow U ∪ grow V := by
    intro x hx
    rcases cover x hx with ax | ⟨i,hi⟩
    · rcases h ax with u|v
      · exact .inl (.inl ⟨ax,u⟩)
      · exact .inr (.inl ⟨ax,v⟩)
    obtain ⟨y,hy⟩ := (meet i).nonempty
    rcases h hy.1 with u|v
    · exact .inl (.inr (mem_iUnion₂.mpr ⟨i,⟨y,hy,u⟩,hi⟩))
    · exact .inr (.inr (mem_iUnion₂.mpr ⟨i,⟨y,hy,v⟩,hi⟩))
  obtain ⟨x,hx,u,v⟩ := isPreconnected_closed_iff.mp hb.isPreconnected _ _
    (cg U hu) (cg V hv) all (eu.mono fun _ h => ⟨ab h.1,.inl h⟩)
      (ev.mono fun _ h => ⟨ab h.1,.inl h⟩)
  by_cases ex : ∃ i, x ∈ C i
  · obtain ⟨i,hi⟩ := ex
    obtain ⟨y,hy,hy'⟩ := isPreconnected_closed_iff.mp (meet i).isPreconnected U V hu hv
      (inter_subset_left.trans h) (mem hi u) (mem hi v)
    exact ⟨y,hy.1,hy'⟩
  have no (s : Set X) (m : x ∈ grow s) : x ∈ A ∩ s := by
    rcases m with h|h
    · exact h
    obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h
    exact (ex ⟨i,hi⟩).elim
  exact ⟨x,(no U u).1,(no U u).2,(no V v).2⟩

variable {d k q : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body (d+1)} {F : Face W L} {G : Face Y N}
  {E : Type} [TopologicalSpace E]

theorem wallConnected (hk : 2 ≤ k) (q : ℕ) : ConnectedSpace (Wall k q) := by
  have : ConnectedSpace (HandleData.Sphere k) := by
    apply isConnected_iff_connectedSpace.mp
    simpa [Metric.sphere] using! isConnected_sphere
      (Module.one_lt_rank_of_one_lt_finrank (by simp; omega : 1 < Module.finrank ℝ (V k)))
      (0 : V k) (show (0:ℝ) ≤ 1 by norm_num)
  have cv : Convex ℝ {x : V q | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using convex_closedBall (0 : V q) (1 : ℝ)
  let : ContractibleSpace (HandleData.Disk q) := cv.contractibleSpace ⟨0,by simp⟩
  unfold Wall
  infer_instance

theorem retract {A : Set X} {H} (h : CoreData.Strong A H)
    {p : E → X} (hp : regularCover p) [ConnectedSpace E] :
    IsConnected (fullLift p A) := by
  obtain ⟨_,K,_,_,⟨c,_,toA,fix⟩,_⟩ := LayerLift.motion hp (.id (X := X)) h
  let φ (x : E) : fullLift p (range (@id X)) := ⟨x,⟨_,rfl⟩⟩
  let r (x : E) := (K (1,φ x)).val
  have cr : Continuous r := continuous_subtype_val.comp
    (c.comp (continuous_const.prodMk (continuous_id.subtype_mk _)))
  have eq : range r = fullLift p A := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (show p (r y) ∈ A by simpa using toA (φ y))
    · intro hx
      exact ⟨x,congrArg Subtype.val (fix 1 (φ x) ⟨_,hx,rfl⟩)⟩
  rw [← eq]
  exact isConnected_range cr

theorem stripEmbedding (P : HandleLayer F G k q) : Topology.IsEmbedding P.afterStrip := by
    suffices ∀ {U : Body (d+1)} {J : Face U N} {s : U.X → Y.X},
        Extension J G s → Topology.IsEmbedding s from this P.extension
    intro U J s ext
    cases ext with
    | skip => exact .id
    | strip _ t _ _ =>
      obtain ⟨e,he⟩ := t.oldEmb.2.2.2
      rw [show t.old = Subtype.val ∘ e from (funext he).symm]
      exact Topology.IsEmbedding.subtypeVal.comp e.isEmbedding

/-- In the full cover the lifted copies over different sheets are disjoint.
Their intersections with the old stage are the images of whole walls. -/
theorem oldConnected (P : HandleLayer F G k q) (hk : 2 ≤ k) (hc : CompactSpace W.X)
    [ConnectedSpace E] {p : E → Y.X} (hp : regularCover p) :
    IsConnected (fullLift p (range P.old)) := by
  classical
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨hm,⟨H,hH⟩,_⟩ := LayerRetract.layerMotion P (.inl hc)
  have cut := retract hH hp
  have emb := stripEmbedding P
  let I := {m // m ∈ P.marks}
  let b (i : I) := P.afterStrip ∘ i.val.2
  obtain ⟨mark,cover,_⟩ := LayerRetract.batchMotion P.handles
  have parts (i : I) := LayerLift.copies hp
    (emb.comp (mark.2.1 _ i.property).1.isEmbedding)
  choose l cl pl using fun i => (parts i).1
  have cp (i) := (parts i).2 (l i) (cl i) (pl i)
  let a (i : I) (g : deckGroup p) := g.val ∘ l i
  have pr (i g x) : p (a i g x) = b i x := (g.property _).trans (congrFun (pl i) x)
  let C (u : I × deckGroup p) := range (a u.1 u.2)
  apply removePieces cut (hm.1.isClosed_range.preimage
    (P202.Topology.covering_to_library hp.1).continuous) _ C
  · intro s
    let : Finite I := P.marks.finite_toSet.to_subtype
    have eq : (⋃ u ∈ s, C u) = ⋃ i : I, ⋃ g : {g // (i,g) ∈ s}, range (a i g.val) := by
      ext x
      simp only [mem_iUnion,Subtype.exists,Prod.exists,C]
    rw [eq]
    exact isClosed_iUnion_of_finite fun i =>
      ((cp i).2.2.2.1.comp_injective Subtype.val_injective).isClosed_iUnion
        fun g => ((cp i).2.1 g.val).isClosed_range
  · rintro ⟨i,g⟩ ⟨j,h⟩ ne
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,e⟩
    change a j h y = a i g x at e
    have eq := (pr j h y).symm.trans ((congrArg p e).trans (pr i g x))
    by_cases hij : i = j
    · subst j
      obtain ⟨_,_,uniq⟩ := (cp i).2.2.1 (a i g x) ⟨x,(pr i g x).symm⟩
      exact ne (Prod.ext rfl ((uniq g ⟨x,rfl⟩).trans (uniq h ⟨y,e⟩).symm))
    exact disjoint_left.mp (Link.Double.disjointBlocks P hij) ⟨x,rfl⟩ ⟨y,emb.injective eq⟩
  · rintro ⟨i,g⟩
    have eq : fullLift p (range P.old) ∩ C (i,g) = range (a i g ∘ wall) := by
      ext y
      constructor
      · rintro ⟨⟨x,hx⟩,u,rfl⟩
        obtain ⟨z,_,rfl⟩ := (mark.2.1 _ i.property).2 x u |>.mp
          (emb.injective (hx.trans (pr i g u)))
        exact ⟨z,rfl⟩
      · rintro ⟨z,rfl⟩
        exact ⟨⟨F.map (i.val.1.a z),(congrArg P.afterStrip
          (((mark.2.1 _ i.property).2 _ _).mpr ⟨z,rfl,rfl⟩)).trans (pr i g _).symm⟩,_,rfl⟩
    change IsConnected (fullLift p (range P.old) ∩ C (i,g))
    rw [eq]
    let := wallConnected hk q
    exact isConnected_range (((cp i).2.1 g).continuous.comp (by unfold wall; fun_prop))
  · rintro y ⟨x,hx⟩
    rcases cover x with ⟨w,rfl⟩|⟨m,hm,u,rfl⟩
    · exact .inl ⟨w,hx⟩
    obtain ⟨g,hg,_⟩ := (cp ⟨m,hm⟩).2.2.1 y ⟨u,hx⟩
    exact .inr ⟨(⟨m,hm⟩,g),hg⟩
  · rintro y ⟨x,hx⟩
    exact ⟨P.beforeStrip x,hx⟩

open scoped Topology in
theorem localPaths [LocallyPathConnectedSpace X] {p : E → X}
    (hp : IsLocalHomeomorph p) : LocallyPathConnectedSpace E := by
  constructor
  intro x
  rw [Filter.hasBasis_self]
  intro s hs
  obtain ⟨e,hx,_⟩ := hp x
  obtain ⟨t,⟨ht,pt⟩,ts⟩ := (path_connected_basis (e x)).mem_iff.mp
    (Filter.inter_mem (e.image_mem_nhds hx (Filter.inter_mem hs (e.open_source.mem_nhds hx))) (e.open_target.mem_nhds (e.map_source hx)))
  refine ⟨e.symm '' t,?_,pt.image' (e.continuousOn_symm.mono (ts.trans inter_subset_right)),?_⟩
  · simpa [e.left_inv hx] using e.symm.image_mem_nhds (e.map_source hx) ht
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨z,⟨hz,zsrc⟩,eq⟩ := (ts hy).1
    rw [← eq,e.left_inv zsrc]
    exact hz

theorem cylinderMotion {C : Cobordism L N} (T : Cylinder C) :
    ∃ H, CoreData.Strong (range C.incoming.map) H := by
  let e := T.product.1.1.isEmbedding.toHomeomorphOfSurjective T.product.2
  let H (z : unitInterval × C.W.X) :=
    e ((e.symm z.2).1,unitInterval.symm z.1 * (e.symm z.2).2)
  have bot (x : L.X) : e (x,0) = C.incoming.map x := T.base x
  refine ⟨H,by unfold H; fun_prop,?_,?_,?_⟩
  · intro x
    simp [H]
  · intro x
    exact ⟨(e.symm x).1,by simp [H,bot]⟩
  · rintro t _ ⟨x,rfl⟩
    rw [← bot]
    simp [H]

/-- Access to all translates on the initial level of a cylinder and one
layer. Apply this to the reversed presentation of the intermediate body. -/
theorem accessible {C : Cobordism L N} {N' : HandleData.Closed.{0} d} {G' : Face Y N'}
    (T : Cylinder C) (P : HandleLayer C.outgoing G' k q) (hk : 2 ≤ k)
    [ConnectedSpace E] {p : E → Y.X} (hp : regularCover p) :
    PathConnectedSpace (fullLift p (range (P.old ∘ C.incoming.map))) := by
  let j := P.old ∘ C.incoming.map
  have hj := (LayerRetract.layerMotion P (.inl C.compact)).1.1.isEmbedding
  have em : Topology.IsEmbedding j := by
    have eq : j = P.old ∘ T.j ∘ (fun x => (x,0)) :=
      funext fun x => congrArg P.old (T.base x).symm
    rw [eq]
    exact hj.comp (T.product.1.1.isEmbedding.comp (by
      exact Topology.IsEmbedding.of_comp (continuous_id.prodMk continuous_const)
        continuous_fst .id))
  have pc := oldConnected P hk C.compact hp
  have : ConnectedSpace (fullLift p (range P.old)) := isConnected_iff_connectedSpace.mp pc
  obtain ⟨H,hH⟩ := cylinderMotion T
  obtain ⟨_,K,_,_,⟨c,_,toA,fix⟩,_⟩ := LayerLift.motion hp hj hH
  let r (x : fullLift p (range P.old)) := (K (1,x)).val
  have cr : Continuous r := continuous_subtype_val.comp (c.comp (continuous_const.prodMk continuous_id))
  have eq : range r = fullLift p (range j) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨_,⟨z,rfl⟩,hz⟩ := toA y
      exact ⟨z,hz⟩
    · rintro ⟨y,hy⟩
      let u : fullLift p (range P.old) := ⟨x,⟨_,hy⟩⟩
      exact ⟨u,congrArg Subtype.val (fix 1 u ⟨_,⟨y,rfl⟩,hy⟩)⟩
  have : ConnectedSpace (fullLift p (range j)) :=
    isConnected_iff_connectedSpace.mp (eq ▸ isConnected_range cr)
  have : LocallyPathConnectedSpace L.X :=
    (JointTopology.Surgery.SEndLift.manifoldGood L.smooth).1
  have : LocallyPathConnectedSpace (range j) := em.toHomeomorph.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace (fullLift p (range j)) :=
    localPaths (((P202.Topology.covering_to_library hp.1).restrictPreimage (range j)).isLocalHomeomorph)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Connectedness in the forward direction does not require a reverse
presentation. Each block meets the old body, and the product extension
retracts to the cut. -/
theorem forward {M : HandleData.Closed.{0} d} {C : Cobordism L M} [ConnectedSpace L.X] (T : Cylinder C)
    (P : HandleLayer C.outgoing G k q) (hk : 2 ≤ k) : ConnectedSpace Y.X := by
  have : ConnectedSpace C.W.X := T.product.2.connectedSpace T.product.1.1.continuous
  obtain ⟨mark,cover,_⟩ := LayerRetract.batchMotion P.handles
  have old := isConnected_range mark.1.continuous
  obtain ⟨x,hx⟩ := old.nonempty
  have disk (s : ℕ) : ConnectedSpace (HandleData.Disk s) := by
    have cv : Convex ℝ {z : V s | ‖z‖ ≤ 1} := by
      simpa [Metric.closedBall] using convex_closedBall (0 : V s) (1 : ℝ)
    exact isConnected_iff_connectedSpace.mp (cv.isConnected ⟨0,by simp⟩)
  have : ConnectedSpace (Handle k q) := by
    have := disk k
    have := disk q
    unfold Handle
    infer_instance
  have : ConnectedSpace P.cut.X := by
    apply connectedSpace_iff_univ.mpr
    refine ⟨⟨x,trivial⟩,isPreconnected_of_forall x ?_⟩
    intro y _
    rcases cover y with hy | ⟨m,hm,hy⟩
    · exact ⟨_,subset_univ _,hx,hy,old.isPreconnected⟩
    have := wallConnected hk q
    let z : Wall k q := Classical.arbitrary _
    have h := mark.2.1 m hm
    have both : (range P.beforeStrip ∩ range m.2).Nonempty :=
      ⟨m.2 (wall z),⟨C.outgoing.map (m.1.a z),(h.2 _ _).mpr ⟨z,rfl,rfl⟩⟩,_,rfl⟩
    exact ⟨_,subset_univ _,.inl hx,.inr hy,old.isPreconnected.union' both
      (isConnected_range h.1.continuous).isPreconnected⟩
  obtain ⟨_,⟨H,c,h0,h1,_⟩,_⟩ := LayerRetract.layerMotion P (.inl C.compact)
  have cut := isConnected_range (stripEmbedding P).continuous
  obtain ⟨u,hu⟩ := cut.nonempty
  apply connectedSpace_iff_univ.mpr
  refine ⟨⟨u,trivial⟩,isPreconnected_of_forall u ?_⟩
  intro y _
  have path := isConnected_range (show Continuous (fun t => H (t,y)) from
    c.comp (continuous_id.prodMk continuous_const))
  have both : (range P.afterStrip ∩ range (fun t => H (t,y))).Nonempty := ⟨_,h1 y,1,rfl⟩
  exact ⟨_,subset_univ _,.inl hu,.inr ⟨0,h0 y⟩,cut.isPreconnected.union' both path.isPreconnected⟩

theorem canonical {M : HandleData.Closed.{0} d} {C : Cobordism L M} [ConnectedSpace L.X] (T : Cylinder C)
    (P : HandleLayer C.outgoing G k q) (hk : 2 ≤ k) (x : L.X) :
    CoveringSpec.canonical (P.old (C.incoming.map x)) := by
  have := forward T P hk
  exact Handles.covers Y _

end Access

open IndexGeometry.TOP08.Surgery
open private constant_zero from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Bands
namespace Slide
variable {M : Geometry.Space} {k r n : ℕ} {Y E : Type} [TopologicalSpace Y]
  [TopologicalSpace E] {p : E → Y}

set_option synthInstance.maxHeartbeats 160000 in
theorem nullLift (hk : 1 ≤ k) (hp : regularCover p) (A : Set Y)
    (f : C(M,Y)) (b : M) (H : C(unitInterval × S k,M))
    (h : ∀ x, H (0,x) = b) :
    ∃ a : BandSpec.spherePair k ⟶ liftedPair p (range id) A,
      (∀ x : S k, p (a.map x).val = f (H (1,x))) ∧ pushH k a = 0 := by
  obtain ⟨u,hu⟩ := hp.1.1 (f b)
  let w : fullLift p (range id) := ⟨u,⟨_,rfl⟩⟩
  let a : BandSpec.spherePair k ⟶ liftedPair p (range id) A :=
    ⟨TopCat.ofHom (.const _ w),fun _ h => False.elim h⟩
  obtain ⟨c,l,pl,ends,push⟩ := Bands.liftMotion (M := M) hp (V := range id) f (fun _ _ => ⟨_,rfl⟩)
    H a (fun x => hu.trans (congrArg f (h x).symm))
  have : IsEmpty (BandSpec.spherePair k).sub := ⟨fun x => x.property⟩
  refine ⟨c,fun x => ?_,push.trans (constant_zero a w (fun _ => rfl) _ (by omega))⟩
  rw [← (ends x).2,pl]

open scoped Classical in
set_option synthInstance.maxHeartbeats 200000 in
/-- Lift each homotopy to the smooth target and perform the full set of
band slides starting from null spheres. -/
theorem realize (hk : 1 ≤ k) (hr : 1 ≤ r) (cl : ClosedSpace M)
    (orient : Nonempty (GEO12.Orientation M)) (dim : 5 ≤ M.dim)
    (T A : Fin n → Datum M k r)
    (sep : Pairwise fun i j => Disjoint (range (Sum.elim T A i).a) (range (Sum.elim T A j).a))
    (x : S k) (hp : regularCover p) (D : Set Y)
    (f : C(M,Y)) (emb : Topology.IsEmbedding f) [PathConnectedSpace (fullLift p (range f))]
    (aux : ∀ j, ∃ (b : M) (H : C(unitInterval × S k,M)),
      (∀ u, H (0,u) = b) ∧ ∀ u, H (1,u) = core (A j) u)
    (t : Fin n → (BandSpec.spherePair k ⟶ liftedPair p (range id) D))
    (motion : ∀ j, ∃ H : C(unitInterval × S k,M),
      (∀ u : S k, p ((t j).map u).val = f (H (0,u))) ∧ ∀ u, H (1,u) = core (T j) u)
    (R : Fin n → Fin n → RingOf (deckGroup p)) :
    ∃ (B : Fin n → Datum M k r) (a : Fin n → (BandSpec.spherePair k ⟶ liftedPair p (range id) D)),
      (Pairwise fun i j => Disjoint (range (B i).a) (range (B j).a)) ∧
      (∀ j (u : S k), p ((a j).map u).val = f (core (B j) u)) ∧
      ∀ h (z : H (BandSpec.spherePair k) k), pushH k (a h) z =
        ∑ j, (rep (action p (MonoidHom.id _) (range id) D) k).asAlgebraHom
          (R h j) (pushH k (t j) z) := by
  have hf : range f ⊆ range (@id Y) := fun _ _ => ⟨_,rfl⟩
  choose b U h0 h1 using aux
  choose a ha za using fun j => nullLift hk hp D f (b j) (U j) (h0 j)
  choose G g0 g1 using motion
  choose s l hl ends eq using fun j =>
    Bands.liftMotion (M := M) hp f hf (G j) (t j) (g0 j)
  obtain ⟨B,hB,rows⟩ := Bands.weightedRows cl orient dim hk hr T A
    (Empty.elim : Empty → Datum M k r) (by
      intro _ i j ne
      rcases i with i | (i | i) <;> rcases j with j | (j | j) <;> try cases (show Empty from by assumption)
      · exact sep (i := .inl i) (j := .inl j) (by simpa using ne)
      · exact sep (i := .inl i) (j := .inr j) (by simp)
      · exact sep (i := .inr i) (j := .inl j) (by simp)
      · exact sep (i := .inr i) (j := .inr j) (by simpa using ne))
    (fun _ => x) (fun _ => x) hp _ _ f hf emb a s
    (fun j u => (ha j u).trans (congrArg f (h1 j u)))
    (fun j u => by rw [← (ends j u).2,hl,g1]) R
  choose c hc _ total using rows
  refine ⟨B,c,fun i j ne => hB (i := .inr (.inl i)) (j := .inr (.inl j))
    (by simpa using ne),hc,fun h z => ?_⟩
  have hz : (show H (liftedPair p (range id) D) k from pushH k (a h) z) = 0 := by
    rw [za]
    rfl
  rw [total,hz,zero_add]
  simp only [eq]

end Slide

namespace Slide
variable {d n k q r : ℕ} {L N : HandleData.Closed.{0} d}
  {W Y : Body (d+1)} {F : Face W L} {G : Face Y N}
  {E : Type} [TopologicalSpace E] [ConnectedSpace E] {p : E → Y.X}
  {M : Geometry.Space}

abbrev base (P : HandleLayer F G k q) := P.afterStrip '' range P.beforeStrip

theorem coreLift (P : HandleLayer F G k q) (m : {m // m ∈ P.marks}) (hp : regularCover p) :
    ∃ c : diskPair k ⟶ liftedPair p (range id) (base P),
      ∀ x, p (c.map x).val = P.afterStrip (m.val.2 (axis k q (OneLayer.coord k x))) := by
  let := Y.smooth.topologicalManifold.hausdorff
  have mark := (LayerRetract.batchMotion P.handles).1.2.1 m.val m.property
  obtain ⟨l,cl,pl⟩ := (LayerLift.copies hp
    ((Access.stripEmbedding P).comp mark.1.isEmbedding)).1
  let a := axis k q ∘ OneLayer.coord k
  have ca : Continuous a := (Link.Double.diskCoords k).continuous.prodMk continuous_const
  let b : C(disk k,fullLift p (range id)) := ⟨fun x => ⟨l (a x),⟨_,rfl⟩⟩,
    (cl.comp ca).subtype_mk _⟩
  refine ⟨⟨TopCat.ofHom b,?_⟩,fun x => congrFun pl (a x)⟩
  intro x hx
  let z : Wall k q := (⟨x.val,hx⟩,⟨0,by simp⟩)
  exact ⟨_,⟨F.map (m.val.1.a z),(mark.2 _ _).mpr ⟨z,rfl,rfl⟩⟩,(congrFun pl (a x)).symm⟩

set_option synthInstance.maxHeartbeats 220000 in
/-- Attach weighted bands before constructing the second layer. The reverse
description of the lower trace guarantees accessibility on every sheet. -/
theorem fromLinks (P : HandleLayer F G k q) (hk : 2 ≤ k)
    {L' N' : HandleData.Closed.{0} d} {C : Cobordism N L'} {G' : Face Y N'}
    (cyl : Cylinder C) (rev : HandleLayer C.outgoing G' q k) (hq : 2 ≤ q)
    (agree : range (rev.old ∘ C.incoming.map) = range G.map)
    (lo : Fin n ≃ {m // m ∈ P.marks}) (J : Fin n → Link.Double k)
    (v : Fin n → HandleData.Disk q) (t : Fin n → C(Surface k,N.X))
    (old : ∀ i x, P.outgoing.map (t i ((J i).outside x)) ∈ range P.beforeStrip)
    (free : ∀ i x, P.outgoing.map (t i ((J i).inside x)) =
      (lo i).val.2 (OneLayer.coord k x,v i))
    (hr : 1 ≤ r) (cl : ClosedSpace M) (orient : Nonempty (GEO12.Orientation M))
    (dim : 5 ≤ M.dim) (level : M ≃ₜ N.X) (T A : Fin n → Datum M k r)
    (sep : _root_.Pairwise fun i j => Disjoint (range (Sum.elim T A i).a) (range (Sum.elim T A j).a))
    (aux : ∀ j, ∃ (b : M) (H : C(unitInterval × S k,M)),
      (∀ u, H (0,u) = b) ∧ ∀ u, H (1,u) = core (A j) u)
    (motion : ∀ j, ∃ H : C(unitInterval × S k,M),
      (∀ u : Surface k, level (H (0,(Link.Double.param k).map u)) = t j u) ∧
      ∀ u, H (1,u) = core (T j) u)
    (x : S k) (hp : regularCover p)
    (w : H (diskPair (k+1)) (↑(k+1 : ℕ))) (hw : IsGenerator ℤ w)
    (δ : DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1))))
    (R : Fin n → Fin n → RingOf (deckGroup p)) :
    ∃ (B : Fin n → Datum M k r) (c : Fin n → (diskPair k ⟶ liftedPair p (range id) (base P)))
      (a : Fin n → (BandSpec.spherePair k ⟶ liftedPair p (range id) (base P)))
      (z : Fin n → H (diskPair k) k),
      (_root_.Pairwise fun i j => Disjoint (range (B i).a) (range (B j).a)) ∧
      (∀ j x, p ((c j).map x).val = P.afterStrip ((lo j).val.2 (axis k q (OneLayer.coord k x)))) ∧
      (∀ j (u : S k), p ((a j).map u).val = G.map (level (core (B j) u))) ∧
      (∀ j, IsGenerator ℤ (z j)) ∧
      ∀ h, pushH k (a h) (pushH k (Link.Double.param k)
        (absoluteToSupported ℤ (Surface k) k (connecting δ (↑(k+1 : ℕ)) k (by simp) w))) =
        ∑ j, (rep (action p (MonoidHom.id _) (range id) (base P)) k).asAlgebraHom
          (R h j) (pushH k (c j) (z j)) := by
  have em : Topology.IsEmbedding G.map := by
    obtain ⟨e,he⟩ := G.embedding.2.2.2
    unfold Face.map
    rw [show G.incl = Subtype.val ∘ e from (funext he).symm]
    exact Topology.IsEmbedding.subtypeVal.comp (Topology.IsEmbedding.subtypeVal.comp e.isEmbedding)
  let f : C(M,Y.X) := ⟨G.map ∘ level,em.continuous.comp level.continuous⟩
  have : PathConnectedSpace (fullLift p (range f)) := by
    have eq : range f = range G.map := level.surjective.range_comp G.map
    rw [eq,← agree]
    exact Access.accessible cyl rev hq hp
  choose c pc using fun i => coreLift P (lo i) hp
  choose b pb gen using fun i => (J i).linkingGenerator hk P (lo i) (v i) (t i)
    (old i) (free i) hp id continuous_id (c i) (pc i)
  choose z hz eq using fun j => gen j δ w hw
  obtain ⟨B,a,disj,pa,rows⟩ := realize (by omega : 1 ≤ k) hr cl orient dim T A sep x hp
    (base P) f (em.comp level.isEmbedding) aux b (by
      intro j
      obtain ⟨H,h0,h1⟩ := motion j
      refine ⟨H,fun u => ?_,h1⟩
      obtain ⟨s,rfl⟩ := (P202.SpheresDisks.diskBoundaryHomeomorph (k+1)).surjective u
      exact (pb j s).trans (congrArg G.map (h0 s).symm)) R
  refine ⟨B,c,a,z,disj,pc,pa,hz,fun h => ?_⟩
  rw [rows]
  exact Finset.sum_congr rfl fun j _ => congrArg _ (eq j)

end Slide
end IndexGeometry.TOP08.MatrixPairedTrace

namespace IndexGeometry.TOP08.MatrixPairedTrace
open MatrixDualSpec
open IndexGeometry.TOP08.Geometry BandSpec JointTopology CategoryTheory HomologicalComplex Set
open JointTopology.HandleData JointTopology.SurgeryData JointTopology.LayerData
open JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open JointTopology.Surgery.SDeckAction.Spec JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.Homotopy
open JointTopology.LocalDegree JointTopology.ChartSignSpec

variable {d n : ℕ} {L N : HandleData.Closed.{0} d} {C : Cobordism L N}
    {D : Type} [TopologicalSpace D] {M : Space} {p : D → C.W.X}
    {T : TwoLayer C 2} {U : TwoLayer (DualData.turn C) (d-2)}

/-- Once the forward rows have been obtained, leave the forward side fixed.
Use its belt functions as the reverse upper boundaries, then move the reverse
lower blocks to the sheets of the already chosen forward upper disks. -/
theorem reverseLifts [ConnectedSpace D] (hp : regularCover p) (hd : 5 ≤ d)
    (F : Side T p n M)
    (lo : Fin n ≃ {m // m ∈ U.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks U.upper})
    (level : U.middle.X ≃ₜ M)
    (o : {m // m ∈ U.lower.marks} → H (punctured (d-2)) (d-2 : ℕ))
    (ho : ∀ i, IsGenerator ℤ (o i))
    (w : Fin n → H (diskPair (d-2+1)) (↑(d-2+1 : ℕ))) (hw : ∀ i, IsGenerator ℤ (w i))
    (ab : Fin n → Surface 2 ≃ₜ belt (d-2) (d+1-(d-2)))
    (ba : Fin n → Surface (d-2) ≃ₜ belt 2 (d+1-2))
    (faceA : ∀ i x, U.lower.outgoing.map (level.symm (F.level (F.att i x))) =
      (lo i).val.2 (ab i x).val)
    (faceB : ∀ j (y : Surface (d-2)), T.lower.outgoing.map (F.level.symm
      (level ((hi j).val.1.a (⟨y.val.val,y.property⟩,⟨0,by simp⟩)))) =
      (F.lo j).val.2 (ba j y).val)
    (projF : ∀ j (r : belt 2 (d+1-2)) a, T.lower.outgoing.map a = (F.lo j).val.2 r.val →
        p (F.b j r) = T.upper.old (T.intermediate.outgoing.map a))
    (common : ∀ x : M, T.upper.old (T.intermediate.outgoing.map (F.level.symm x)) =
        U.upper.old (U.intermediate.outgoing.map (level.symm x))) :
    ∃ B : Side U p n M, B.lo = lo ∧ B.hi = hi ∧ B.level = level ∧ B.o = o ∧ B.w = w ∧
      (∀ i x, F.liftA i x = B.b i (ab i x)) ∧
      ∀ j y, B.liftA j y = F.b j (ba j y) := by
  obtain ⟨low,_⟩ := Handles.stages (C := DualData.turn C) U hp
  obtain ⟨l,hl⟩ := low.2.1
  obtain ⟨b,cb,pb,finish⟩ := sideLifts (C := DualData.turn C) (p := p) hp U (by omega)
    lo hi level l hl o ho w hw
  obtain ⟨B,blo,bhi,blevel,_,bo,bw,bb,blift⟩ := finish (fun j => F.b j ∘ ba j)
    (fun j => (F.hb j).comp (ba j).continuous) (by
      intro j y
      rw [Function.comp_apply,projF j _ _ (faceB j y),common,level.symm_apply_apply])
  have cont (i) : Continuous (F.liftA i) :=
    continuous_subtype_val.comp ((F.u i).map.hom.continuous.comp continuous_subtype_val)
  have eq (i) (x : Surface 2) : p (B.b i (ab i x)) = p (F.liftA i x) := by
    rw [bb,pb i _ _ (faceA i x),← common,F.level.symm_apply_apply]
    exact (Incidence.intersectionMatrix.2.1 T (F.hi i) (F.u i) (F.pu i) x).symm
  obtain ⟨g,hg⟩ := alignLower (C := DualData.turn C) (p := p) hp B (by decide : 1 ≤ 2)
    ab F.liftA cont eq
  exact ⟨translateLower B g,blo,bhi,blevel,bo,bw,fun i x => (hg i x).symm,
    fun j y => congrFun (congrFun blift j) y⟩

set_option synthInstance.maxHeartbeats 200000 in
/-- The same exterior disks as in the link construction also fill the
attaching circles. Extend the radial motion in the normal disk from the
boundary and then include the resulting filling into the initial body. -/
theorem fillsOfLinks (T : TwoLayer C 2)
    (lo : Fin n ≃ {m // m ∈ T.lower.marks})
    (r : Fin n → HandleData.Sphere (d+1-2))
    (a : Fin n → disk 2 → T.initialLevel.X) (ha : ∀ i, Continuous (a i))
    (boundary : ∀ i (x : disk 2) (h : ‖x.val‖ = 1),
      a i x = (lo i).val.1.a (rim (⟨x.val,h⟩,r i))) :
    MatrixPairedSpec.fills T := by
  let q := d+1-2
  intro u hu
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hu
  obtain ⟨i,hi⟩ := lo.surjective ⟨m,hm⟩
  rw [← show (lo i).val = m from congrArg Subtype.val hi]
  let ray (t : unitInterval) : HandleData.Disk q :=
    ⟨(1-t.val) • (r i).val,by
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
        (r i).property,mul_one]
      exact sub_le_self _ t.property.1⟩
  let w (z : P202.Cellular.Sphere 2) : HandleData.Sphere 2 :=
    ⟨z.val,mem_sphere_zero_iff_norm.mp z.property⟩
  let b : C(P202.Cellular.Sphere 2 × unitInterval,T.initialLevel.X) :=
    ⟨fun z => (lo i).val.1.a (w z.1,ray z.2),(lo i).val.1.emb.continuous.comp
      (by unfold ray w; fun_prop)⟩
  obtain ⟨h,_,endpt⟩ := P202.Topology.HomotopyExtension.diskHomotopyExtension 2
    ⟨a i,ha i⟩ b (by
      intro z
      refine Eq.trans ?_ (boundary i (P202.Cellular.boundaryInclusion 2 z) (w z).property).symm
      exact congrArg (lo i).val.1.a (Prod.ext rfl (Subtype.ext (by simp [ray,rim]))))
  let F := T.initial.outgoing
  have cf : Continuous F.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (F.embedding.1 x).1)
  refine ⟨⟨fun x => F.map (h (x,1)),cf.comp
    (h.continuous.comp (continuous_id.prodMk continuous_const))⟩,?_⟩
  intro z
  change T.lower.old (F.map (h (P202.Cellular.boundaryInclusion 2 z,1))) = _
  rw [endpt]
  have e : ray 1 = ⟨0,by simp⟩ := Subtype.ext (by simp [ray])
  have meet := (LayerRetract.batchMotion T.lower.handles).1.2.1 _ (lo i).property
  apply congrArg T.lower.afterStrip
  apply (meet.2 _ _).mpr
  exact ⟨(w z,ray 1),rfl,Prod.ext rfl e⟩

open PairedSignSpec

section Crossings
variable {k l : ℕ} {V : TwoLayer C k}

/-- A point at the marked belt on the cut is an intersection on the
smooth level. Use the parametrization of the opposite attaching sphere
to recover its parameter. -/
theorem hitRange (F : Side V p n M) (i j : Fin n) (b : Surface l → M)
    (ba : Surface l ≃ₜ belt k (d+1-k))
    (face : ∀ y, V.lower.outgoing.map (F.level.symm (b y)) = (F.lo j).val.2 (ba y).val)
    (x : F.pts i j) : (F.level ∘ F.att i) x.val ∈ range b := by
  obtain ⟨r,hr,_⟩ := beltPoint F i j x
  refine ⟨ba.symm r,?_⟩
  apply F.level.symm.injective
  rw [Function.comp_apply,F.level.symm_apply_apply]
  apply Subtype.val_injective.comp V.lower.outgoing.embedding.2.1
  have h := face (ba.symm r)
  rw [ba.apply_symm_apply] at h
  exact h.trans hr.symm

/-- Restrict the oriented charts to the actual marked points. Finiteness
and the deck labels use the transported belt lifts of this very side. -/
def crossAt [ConnectedSpace D] (hp : regularCover p) (hk : 1 ≤ k)
    (F : Side V p n M) (i j : Fin n) (b : Surface l → M)
    (ba : Surface l ≃ₜ belt k (d+1-k))
    (face : ∀ y, V.lower.outgoing.map (F.level.symm (b y)) = (F.lo j).val.2 (ba y).val)
    (f : Surface k → E k)
    (normal : ∀ x r, V.lower.outgoing.map (F.att i x) = (F.lo j).val.2 r → f x = r.1.val)
    (X : OrientedCharts (F.level ∘ F.att i) b f (F.w i) (F.o (F.lo j))) : Cross F i j :=
  let h := hitRange F i j b ba face
  makeCross hp hk F i j f normal (fun x => X.α x.val (h x))
    (fun x => X.trans x.val (h x)) (fun x => X.ε x.val (h x))
    (fun e x => X.oriented e x.val (h x))

end Crossings

set_option maxHeartbeats 3200000 in
/-- Keep the forward basis, calibrate the complementary generators on
the common oriented level, and match both lifts and signs pointwise. -/
theorem exchangeOfTransverse [ConnectedSpace D] (hp : regularCover p) (hd : 5 ≤ d)
    (dim : M.dim = d) (cl : ClosedSpace M) (O : GEO12.Orientation M) (F : Side T p n M)
    (lo : Fin n ≃ {m // m ∈ U.lower.marks}) (hi : Fin n ≃ {m // m ∈ blocks U.upper})
    (level : U.middle.X ≃ₜ M)
    (ab : Fin n → Surface 2 ≃ₜ belt (d-2) (d+1-(d-2)))
    (ba : Fin n → Surface (d-2) ≃ₜ belt 2 (d+1-2))
    (faceA : ∀ i x, U.lower.outgoing.map (level.symm (F.level (F.att i x))) =
      (lo i).val.2 (ab i x).val)
    (faceB : ∀ j y, T.lower.outgoing.map (F.level.symm
      (level (PairedUpperSpec.att (hi j).val.1 y))) = (F.lo j).val.2 (ba j y).val)
    (projF : ∀ j (r : belt 2 (d+1-2)) a, T.lower.outgoing.map a = (F.lo j).val.2 r.val →
        p (F.b j r) = T.upper.old (T.intermediate.outgoing.map a))
    (common : ∀ x : M, T.upper.old (T.intermediate.outgoing.map (F.level.symm x)) =
        U.upper.old (U.intermediate.outgoing.map (level.symm x)))
    (f : Fin n → Fin n → Surface 2 → E 2)
    (g : Fin n → Fin n → Surface (d-2) → E (d-2))
    (nf : ∀ i j x r, T.lower.outgoing.map (F.att i x) = (F.lo j).val.2 r → f i j x = r.1.val)
    (ng : ∀ j i y r, U.lower.outgoing.map (PairedUpperSpec.att (hi j).val.1 y) =
      (lo i).val.2 r → g j i y = r.1.val)
    (tr : TransversePair (d := d) (fun i => F.level ∘ F.att i)
      (fun j => level ∘ PairedUpperSpec.att (hi j).val.1) f g) :
    ∃ B : Side U p n M, Nonempty (Exchange F B) := by
  obtain ⟨slots,perm,first,second⟩ := blockOrder dim (by omega)
  obtain ⟨v,t,hv,ht,charts⟩ := PairedCrossSigns.orient hd dim cl O _ _ f g tr
    slots perm first second F.w (fun j => F.o (F.lo j)) F.hw (fun j => F.ho _)
  obtain ⟨B,blo,bhi,blv,bo,bw,la,lb⟩ := reverseLifts (U := U) hp hd F lo hi level
    (fun m => t (lo.symm m)) (fun m => ht _) v hv ab ba faceA faceB projF common
  have bor : (fun i => B.o (B.lo i)) = t := by
    funext i
    simp only [bo,blo,lo.symm_apply_apply]
  subst lo hi level v t
  obtain ⟨X,Y,s,frame⟩ := charts
  let front (i j : Fin n) := crossAt hp (by decide : 1 ≤ 2) F i j
    (B.level ∘ B.att j) (ba j) (faceB j) (f i j) (nf i j) (X i j)
  let back (j i : Fin n) := crossAt (C := DualData.turn C) (p := p) hp (by omega : 1 ≤ d-2)
    B j i (F.level ∘ F.att i) (ab i) (faceA i) (g j i) (ng j i) (Y j i)
  choose swap hs using fun i j => exchangePoints F B i j (front i j) (back j i)
    (ab i) (ba j) (faceA i) (faceB j)
  choose r ha hb pos neg using fun i j (x : F.pts i j) =>
    frame i j x.val (swap i j x).val (hs i j x).2.2
  exact ⟨B,⟨⟨front,back,ab,ba,faceA,faceB,la,lb,swap,
    fun i j x => (hs i j x).1,fun i j x => (hs i j x).2.1,fun i j x => (hs i j x).2.2,
    O,perm,slots,first,second,r,ha,hb,s,pos,neg⟩⟩⟩

open PairedLowerSpec (LowerData)
open PairedUpperSpec (Data)
open CoverMap (proj)

section Assembly
variable {B : IncomingManifold} {P : LowerData B n} {hd : 5 ≤ B.M.dim}
  {b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3)}

/-- On the glued presentation the level is the marked outgoing manifold
of the first trace. Its orientation is used for the two comparisons. -/
theorem matchRows (Q : Data P hd b) [ConnectedSpace D] {p : D → Q.C.W.X}
    (hp : regularCover p) (F : Side Q.toBodyData.T p n P.M)
    (flo : F.lo = P.lo) (fhi : F.hi = Q.hi) (flv : F.level = P.level.symm)
    {R : Matrix (Fin n) (Fin n) (RingOf (deckGroup p))} (rows : F.rows R)
    (pb : ∀ j (r : belt 2 (B.M.dim+1-2)) a,
      P.P.outgoing.map a = (F.lo j).val.2 r.val →
      p (F.b j r) = Q.upper.old (P.C.outgoing.map a)) :
    MatrixRealizeSpec.incidence Q.toBodyData.T p R ∧ Matched Q.toBodyData.T Q.U p R := by
  refine ⟨incidenceOfRows F rows,P.M,F,?_⟩
  have ex : ∃ G : Side Q.U p n P.M, Nonempty (Exchange F G) := by
    refine exchangeOfTransverse (U := Q.U) hp hd P.dim P.D.closed₁ P.D.orientation₁ F
      Q.loR Q.hiR Q.level Q.ab Q.ba ?_ ?_ pb ?_ Q.front Q.back ?_ Q.normalR ?_
    · unfold Side.att
      rw [flv,fhi]
      exact Q.faceA
    · rw [flv,flo]
      exact Q.faceB
    · rw [flv]
      exact Q.common
    · unfold Side.att
      rw [fhi,flo]
      exact Q.normalF
    · unfold Side.att
      rw [flv,fhi]
      exact Q.transverse
  obtain ⟨G,hG⟩ := ex
  exact ⟨G,rows,hG⟩

/-- The transverse adjustment of the upper family comes with a motion of
each parametrized attaching sphere. Lift it starting on the chosen sheet,
so its homology class is unchanged on the intermediate cover. -/
theorem positionLifts (Q : Data P hd b) {p : D → P.C.W.X} (hp : regularCover p)
    (a : Fin n → (BandSpec.spherePair 2 ⟶ liftedPair p (range id) (Slide.base P.P)))
    (pa : ∀ j (u : Surgery.S 2), p ((a j).map u).val =
      P.C.outgoing.map (P.level (Surgery.core (b j) u))) :
    ∃ c : Fin n → (BandSpec.spherePair 2 ⟶ liftedPair p (range id) (Slide.base P.P)),
      (∀ j (u : Surface 2), p ((c j).map ((Link.Double.param 2).map u)).val =
        P.C.outgoing.map (PairedUpperSpec.att (Q.hi j).val.1 u)) ∧
      ∀ j, pushH (↑(2 : ℕ)) (c j) = pushH (↑(2 : ℕ)) (a j) := by
  have cont : Continuous P.C.outgoing.map := continuous_subtype_val.comp
    (continuous_iff_continuousAt.mpr fun x => (P.C.outgoing.embedding.1 x).1)
  let f : C(P.M,P.C.W.X) := ⟨P.C.outgoing.map ∘ P.level,cont.comp P.level.continuous⟩
  choose H start finish using Q.motion
  choose c l hl ends eq using fun j => Bands.liftMotion (M := P.M) (V := range id) hp f
    (fun _ _ => ⟨_,rfl⟩) (H j) (a j) (fun u => by rw [start]; exact pa j u)
  refine ⟨c,?_,eq⟩
  intro j u
  rw [← (ends j _).2,hl]
  change P.C.outgoing.map (P.level (H j (1,P202.SpheresDisks.diskBoundaryHomeomorph 3 u))) = _
  rw [finish,P.level.apply_symm_apply]

/-- State the cover calculation as a function of the whole incoming map,
so that replacing the map by its equal marked version transports the
basepoint, both deck groups and the induced homomorphism together. -/
def basedIncidence {X : Type} [TopologicalSpace X] {x : X}
    (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 X x)))
    (T : TwoLayer C 2) (U : TwoLayer (DualData.turn C) (d-2)) (j : C(X,C.W.X)) : Prop :=
  let y := j x
  let i : PointedMap X C.W.X x y := ⟨j,rfl⟩
  ConnectedSpace (HCover.Spec.Total y) → regularCover (proj y) →
  ∀ e : Pi1 C.W.X y ≃* deckGroup (proj y), (∀ g q, (e g).val q = HCover.Spec.prepend g q) →
  let A := R.map (MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced))
  MatrixRealizeSpec.incidence T (proj y) A ∧ Matched T U (proj y) A

/-- Use the two parametrized hemispheres from the standard lower links. -/
def hemispheres (P : LowerData B n) (i : Fin n) : Link.Double 2 :=
  ⟨(P.J i).outside,(P.J i).inside,(P.J i).left,(P.J i).right,(P.J i).cover,(P.J i).meet⟩

set_option maxHeartbeats 3400000 in
set_option synthInstance.maxHeartbeats 240000 in
/-- The coefficients are chosen on the cover of the first trace. The
upper attachments are independent of the choice of deck identification
on the finished trace. -/
theorem attachWeighted (P : LowerData B n) (hd : 5 ≤ B.M.dim)
    (x : B.M) (R : Matrix (Fin n) (Fin n) (RingOf (Pi1 B.M x)))
    (j : C(B.M,P.C.W.X)) (hc : CoveringSpec.canonical (j x)) :
    ∃ (b : Fin n → Surgery.Datum P.M 2 (B.M.dim-3)) (Q : Data P hd b),
      basedIncidence R Q.toBodyData.T Q.U ((upperInclusion Q.toBodyData.T).comp j) := by
  let i : PointedMap B.M P.C.W.X x (j x) := ⟨j,rfl⟩
  obtain ⟨sc,hp,e,he⟩ := hc
  obtain ⟨w,hw⟩ := PairedCrossSigns.diskGenerator 2
  obtain ⟨les,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
  let δ := les (diskPair 3)
  let base : Surgery.S 2 := ⟨EuclideanSpace.single 0 1,mem_sphere_zero_iff_norm.mpr (by simp)⟩
  have old (a : Fin n) (u : disk 2) :
      P.P.outgoing.map (P.t a ((hemispheres P a).outside u)) ∈ range P.P.beforeStrip :=
    ⟨_,(P.old a u).symm⟩
  have dim : 5 ≤ P.M.dim := P.dim.symm ▸ hd
  obtain ⟨b,c,a,z,dis,pc,pa,hz,row⟩ := Slide.fromLinks (M := P.M) (p := proj (j x))
    P.P (by decide) P.reverseCylinder P.rev (by omega) (congrArg range P.reverseBase)
    P.lo (hemispheres P) (fun a => SHemisphere.edge (P.r a)) P.t old P.freeEq
    (by omega : 1 ≤ B.M.dim-3) P.D.closed₁ ⟨P.D.orientation₁⟩ dim P.level
    P.T P.A P.sep P.aux P.motion base hp w hw δ
    (fun a b => MonoidAlgebra.mapDomainRingHom ℤ (e.toMonoidHom.comp i.induced) (R a b))
  obtain ⟨Q⟩ := PairedUpperGlue.attach P hd b dis
  obtain ⟨a',pa',eq⟩ := positionLifts Q hp a pa
  refine ⟨b,Q,?_⟩
  intro conn hp' e' he'
  have : ConnectedSpace (HCover.Spec.Total (Q.toBodyData.T.upper.old (j x))) := conn
  obtain ⟨F,flo,fhi,flv,rows,pb⟩ := rowsFromIntermediate Q.toBodyData.T (by decide)
    (M := P.M) P.level.symm P.lo Q.hi i hp' e e' he he' c pc a' pa' w hw z hz δ R
    (fun h => by erw [eq h]; exact row h)
  exact matchRows Q hp' F flo fhi flv rows pb

end Assembly

/-- Positive-rank realization with a paired reverse presentation. The
unit hypothesis enters the end-equivalence test in the parent. -/
theorem build : MatrixPairedSpec.statement := by
  intro B hd x n hn R _
  obtain ⟨P⟩ := PairedLowerLinks.construct B hd n hn
  let j : C(B.M,P.C.W.X) := ⟨P.C.incoming.map ∘ P.a,by
    rw [← P.incoming]
    exact P.f.continuous.comp P.D.incoming.embedding.2.continuous⟩
  have : ConnectedSpace P.L.X := P.a.connectedSpace_iff.mp B.connected
  have hc := Access.canonical P.cylinder P.P le_rfl (P.a x)
  rw [show P.P.old (P.initial.incoming.map (P.a x)) = j x from congrFun P.lowerBase _] at hc
  obtain ⟨b,Q,h⟩ := attachWeighted P hd x R j hc
  refine ⟨Q.D,P.L,Q.Z,Q.C,Q.toBodyData.T,Q.U,P.a,Q.endLevel,Q.f,
    P.smoothA,Q.smoothB,Q.smoothF,Q.incoming,Q.outgoing,?_,?_⟩
  · exact fillsOfLinks Q.toBodyData.T P.lo P.r (fun i => P.exterior i)
      (fun i => (P.exterior i).continuous) P.boundary
  let f : C(B.M,Q.C.W.X) :=
    ⟨Q.f ∘ Q.D.incoming.incl,Q.f.continuous.comp Q.D.incoming.embedding.2.continuous⟩
  have eq : f = (upperInclusion Q.toBodyData.T).comp j := by
    apply ContinuousMap.ext
    intro u
    exact (congrFun Q.incoming u).trans (congrFun Q.base (P.a u)).symm
  change basedIncidence R Q.toBodyData.T Q.U f
  rw [eq]
  exact h

end IndexGeometry.TOP08.MatrixPairedTrace
