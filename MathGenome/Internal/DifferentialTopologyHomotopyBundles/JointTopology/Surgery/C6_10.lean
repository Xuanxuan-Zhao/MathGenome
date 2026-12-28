import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SReorder
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_A1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_10

noncomputable section
namespace JointTopology.Surgery
open HandleData SurgeryData ReorderData Cancellation Crossing Set Filter Topology
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d} {C : Cobordism A B}
  {W Y : Body.{u} (d+1)} {F : Face W L} {G : Face Y M}

private theorem centered (z : Sphere (k+1)) :
    ∃ b : Coordinates k, Chart b ∧ b.symm 0 = z := by
  obtain ⟨c,hz,test⟩ := TraceCharts.Prepared.sphereCoord z
  change Coordinates k at c
  change ∀ {m} {s : Set (SmoothManifolds.ModelData.Euclidean m)} (f : s → Sphere (k+1)) (x : s),
    ContinuousAt f x → f x ∈ c.source → (ambient Subtype.val s f x ↔ ambient c s f x) at test
  let t := Homeomorph.addRight (-c z)
  let b : Coordinates k := c.trans t.toOpenPartialHomeomorph
  have src : z ∈ b.source := ⟨hz,mem_univ _⟩
  have zero : b z = 0 := add_neg_cancel _
  refine ⟨b,⟨zero ▸ b.map_source src,?_⟩,zero ▸ b.left_inv src⟩
  intro m s f x hf hx
  refine (test f x hf hx.1).trans ?_
  constructor
  · rintro ⟨U,o,h,g,hg,e⟩
    exact ⟨U,o,h,fun y => g y + -c z,hg.add contDiffOn_const,
      e.mono fun _ eq => congrArg (· + -c z) eq⟩
  · rintro ⟨U,o,h,g,hg,e⟩
    refine ⟨U,o,h,fun y => g y - -c z,hg.sub contDiffOn_const,?_⟩
    filter_upwards [e] with y eq
    change g y.val = c (f y) + -c z at eq
    exact (congrArg (· - -c z) eq).trans (add_sub_cancel_right _ _)

/-- Use the projection itself for coordinates on the upper sphere. -/
private theorem projectionChart {U : Set (Sphere (k+1))} (o : IsOpen U)
    (r : U → V k) (hr : openProduct (ambient (fun t : U => t.val.val)) (ambient id) r)
    (z : U) (hz : r z = 0) :
    ∃ c : Coordinates k, Chart c ∧ c.symm 0 = z.val ∧
      ∀ᶠ u in 𝓝 (0 : V k), ∃ t : U, c.symm u = t.val ∧ r t = u := by
  have : Nonempty U := ⟨z⟩
  let e := hr.1.toOpenPartialHomeomorph r
  let c := e.lift_openEmbedding o.isOpenEmbedding_subtypeVal
  have h : z.val ∈ c.source := ⟨z,mem_univ _,rfl⟩
  have ec (t : U) : c t.val = r t :=
    e.lift_openEmbedding_apply o.isOpenEmbedding_subtypeVal
  have hc := (ec z).trans hz
  have ht : (0 : V k) ∈ c.target := hc ▸ c.map_source h
  refine ⟨c,⟨ht,?_⟩,hc ▸ c.left_inv h,?_⟩
  · intro m s f x hf hx
    have hU : f x ∈ U := by obtain ⟨w,_,hw⟩ := hx; exact hw ▸ w.property
    classical
    let g : s → U := fun y => if hy : f y ∈ U then ⟨f y,hy⟩ else z
    have eq : ∀ᶠ y in 𝓝 x, (g y).val = f y := by
      filter_upwards [hf.eventually (o.eventually_mem hU)] with y hy
      simp [g,hy]
    have er : ∀ᶠ y in 𝓝 x, r (g y) = c (f y) :=
      eq.mono fun y hy => (ec (g y)).symm.trans (congrArg c hy)
    have test := hr.2 (g x) m s g x rfl
    constructor
    · rintro ⟨V,ov,hv,l,hl,el⟩
      obtain ⟨D,od,hd,p,hp,ep⟩ := test.mp ⟨V,ov,hv,l,hl,
        el.trans (eq.mono fun _ hy => congrArg Subtype.val hy.symm)⟩
      exact ⟨D,od,hd,p,hp,ep.trans er⟩
    · rintro ⟨V,ov,hv,l,hl,el⟩
      obtain ⟨D,od,hd,p,hp,ep⟩ := test.mpr ⟨V,ov,hv,l,hl,el.trans (er.mono fun _ h => h.symm)⟩
      exact ⟨D,od,hd,p,hp,ep.trans (eq.mono fun _ hy => congrArg Subtype.val hy)⟩
  · filter_upwards [c.open_target.eventually_mem ht] with u hu
    obtain ⟨t,_,he⟩ := c.map_target hu
    exact ⟨t,he.symm,(ec t).symm.trans ((congrArg c he).trans (c.right_inv hu))⟩

private theorem singleCrossing {a : Framing L k (q+1)}
    {R : Replacement a M} {b : Framing M (k+1) q}
    (h : Lower.levelCrossing R b) : SingleCrossing R b := by
  obtain ⟨s,hs,U,o,hu,p,hp,hr⟩ := h
  let z : U := ⟨s,hu⟩
  have dz : disk (0 : V k) = ⟨0,by simp⟩ := by simp [disk]
  have dq : disk (0 : V q) = ⟨0,by simp⟩ := by simp [disk]
  have zero : (p z).2.val = 0 := by
    obtain ⟨w,hw,ew⟩ := (hs s).mpr rfl
    have he : w = p z := R.inserted.injective (ew.trans (hp z).symm)
    subst w
    exact hw.1
  obtain ⟨c,hc,cs,localEq⟩ := projectionChart o _ hr z zero
  obtain ⟨j,hj,js⟩ := centered (p z).1
  refine ⟨c,j,hc,hj,?_,?_,id,ContinuousLinearEquiv.refl ℝ (V k),?_,hasFDerivAt_id _⟩
  · rw [cs,js,dz,dq,← show R.insert (p z) = b.a (z.val,⟨0,by simp⟩) from hp z]
    exact congrArg R.insert (Prod.ext rfl (Subtype.ext zero))
  · rw [cs,dq]
    ext y
    constructor
    · rintro ⟨⟨⟨t,v⟩,hv,rfl⟩,hy⟩
      have eq : v = ⟨0,by simp⟩ := Subtype.ext hv
      subst v
      rw [(hs t).mp hy]
      rfl
    · rintro (rfl : y = _)
      exact ⟨⟨_,rfl,rfl⟩,(hs s).mpr rfl⟩
  · filter_upwards [localEq] with u hu'
    obtain ⟨t,ht,he⟩ := hu'
    rw [ht,dq]
    exact ⟨(p t).1,(p t).2,(hp t).symm,he⟩

private theorem emptyBatch {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (p : Batch F k q G f ms) (h : ms.length = 0) :
    IsDiffeomorphism W.smooth Y.smooth f ∧ range G.map = range (f ∘ F.map) := by
  cases p with
  | start _ _ hf he => exact ⟨hf,he⟩
  | add => simp at h

private theorem oneBatch {f : W.X → Y.X} {ms : List (Mark L Y k q)}
    (p : Batch F k q G f ms) (i : Fin ms.length) (h : ms.length = 1) :
    ∃ S : Step F G (ms.get i).1, S.glue.old = f ∧ S.glue.block = (ms.get i).2 := by
  cases p with
  | start => exact Fin.elim0 i
  | @add X N H g ls prev Y M G a b S tr _ _ =>
    simp at h
    subst ls
    obtain ⟨hg,he⟩ := emptyBatch prev rfl
    obtain ⟨T,old,block,_⟩ := Upper.pullStart (F := F) (a := a) S hg he tr
    have hi : i = ⟨0,by simp⟩ := Fin.ext (by change i.val = 0; have hlt : i.val < 1 := i.isLt; omega)
    subst i
    exact ⟨T,old,block⟩

private theorem outIff (C : Cobordism A B) (x : C.W.X) :
    x ∈ range C.outgoing.map ↔ x ∈ boundary C.W.smooth ∧ x ∉ range C.incoming.map := by
  constructor
  · rintro ⟨b,rfl⟩
    refine ⟨(C.outgoing.incl b).property,?_⟩
    rintro ⟨a,ha⟩
    exact disjoint_left.mp C.separate (mem_range_self a) ⟨b,Subtype.ext ha.symm⟩
  · rintro ⟨hx,hn⟩
    have mem : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
      C.cover.symm ▸ mem_univ _
    rcases mem with ⟨a,ha⟩|⟨b,hb⟩
    · exact (hn ⟨a,congrArg Subtype.val ha⟩).elim
    · exact ⟨b,congrArg Subtype.val hb⟩

private theorem carryCylinder {I : Cobordism A L} (c : Cylinder I)
    {f : I.W.X → C.W.X} (hf : IsDiffeomorphism I.W.smooth C.W.smooth f)
    (base : f ∘ I.incoming.map = C.incoming.map) : Nonempty (Cylinder C) := by
  obtain ⟨op,sur⟩ := Lower.diffeoProduct (Y := I.W) (Z := C.W) hf
  refine ⟨⟨f ∘ c.j,⟨⟨op.1.comp c.product.1.1,?_⟩,sur.comp c.product.2⟩,?_,?_⟩⟩
  · intro z n s g x h
    exact (c.product.1.2 z n s g x h).trans (op.2 _ n s (c.j ∘ g) x (congrArg c.j h))
  · intro a
    exact (congrArg f (c.base a)).trans (congrFun base a)
  · change range (f ∘ fun a => c.j (a,1)) = _
    rw [range_comp,c.top]
    ext y
    obtain ⟨x,rfl⟩ := sur y
    rw [op.1.injective.mem_set_image,outIff,outIff,
      Lower.regularBoundary (Lower.regularDiffeo (W := I.W) (Y := C.W) hf x),
      ← base,range_comp,op.1.injective.mem_set_image]

private theorem absorbLayer {I : Cobordism A L} (H : HandleLayer I.outgoing C.outgoing k q)
    (base : H.old ∘ I.incoming.map = C.incoming.map) :
    ∃ g, IsDiffeomorphism H.cut.smooth C.W.smooth g ∧
      g ∘ H.outgoing.map = C.outgoing.map ∧
      (g ∘ H.beforeStrip) ∘ I.incoming.map = C.incoming.map := by
  let := I.compact
  let := Strip.cutCompact H.handles
  obtain ⟨g,hg,top,fixed⟩ := Strip.absorb Strip.signedExistence H.extension
  refine ⟨g,hg,top,?_⟩
  funext a
  have e := congrFun base a
  refine (fixed _ ?_).trans e
  change (H.old ∘ I.incoming.map) a ∈ boundary C.W.smooth
  rw [e]
  exact (C.incoming.incl a).property

private theorem emptyLayer {I : Cobordism A L} (c : Cylinder I)
    (H : HandleLayer I.outgoing C.outgoing k q)
    (base : H.old ∘ I.incoming.map = C.incoming.map) (h : H.marks.length = 0) :
    Nonempty (Cylinder C) := by
  obtain ⟨g,hg,_,eq⟩ := absorbLayer H base
  exact carryCylinder c (Lower.composeDiffeo (W := I.W) (Y := H.cut) (Z := C.W)
    (emptyBatch H.handles h).1 hg) eq

private theorem oneLayer {I : Cobordism A L} (H : HandleLayer I.outgoing C.outgoing k q)
    (base : H.old ∘ I.incoming.map = C.incoming.map) (i : Index H) (h : H.marks.length = 1) :
    ∃ S : Step I.outgoing C.outgoing (H.marks.get i).1,
      S.glue.old ∘ I.incoming.map = C.incoming.map ∧
      ∀ y z, H.outgoing.map y = (H.marks.get i).2 z ↔ C.outgoing.map y = S.glue.block z := by
  obtain ⟨g,hg,top,eq⟩ := absorbLayer H base
  obtain ⟨T,old,block⟩ := oneBatch H.handles i h
  obtain ⟨S,os,bs,_⟩ := Lower.retargetStep T hg top
  refine ⟨S,by rw [os,old,eq],?_⟩
  intro y z
  rw [bs,block,← top,Function.comp_apply,Function.comp_apply]
  exact (Lower.diffeoProduct (Y := H.cut) (Z := C.W) hg).1.1.injective.eq_iff.symm

private theorem cancelSteps (cancel : cancellationType.{u}) [NeZero k] [NeZero q] {r : ℕ} (dim : r = q+1)
    {I : Cobordism A L} {D : Cobordism A M} (c : Cylinder I)
    (H : HandleLayer I.outgoing D.outgoing k r)
    (K : HandleLayer D.outgoing C.outgoing (k+1) q)
    (lb : H.old ∘ I.incoming.map = D.incoming.map)
    (ub : K.old ∘ D.incoming.map = C.incoming.map)
    (m : Matching H K) (i : Index H) (one : H.marks.length = 1) :
    Nonempty (Cylinder C) := by
  subst r
  have card := Fintype.card_congr m.partner
  simp only [Index,Fintype.card_fin] at card
  obtain ⟨S,hs,block⟩ := oneLayer H lb i one
  obtain ⟨T,ht,_⟩ := oneLayer K ub (m.partner i) (card.symm.trans one)
  have cross := Lower.toLevelCrossing (R := S.endMap)
    (c := (K.marks.get (m.partner i)).1) (m.cross i) (by
      intro t p
      rw [block,← S.newEnd,(Lower.faceInj D.outgoing).eq_iff])
  obtain ⟨l,r,_⟩ := DCollar.disjoint I.incoming I.outgoing I.separate
  obtain ⟨f,_,hf,_,_,ε,pos,rel⟩ := cancel ⟨l,r⟩ _ _ S T hs ht (singleCrossing cross)
  have base : f ∘ C.incoming.map = I.incoming.map := by
    funext x
    have eq := rel x ⟨0,le_rfl,l.pos⟩ pos
    rw [l.base,show S.glue.old (I.incoming.map x) = _ from congrFun hs x,
      show T.glue.old (D.incoming.map x) = _ from congrFun ht x] at eq
    exact eq
  obtain ⟨h,g,hg,left,right⟩ := hf
  exact carryCylinder (C := C) c (f := g) ⟨hg,f,h,right,left⟩
    (funext fun x => (congrArg g (congrFun base x).symm).trans (left _))

private theorem singlePair (cancel : cancellationType.{u}) (hk : 1 ≤ k) (hd : k < d)
    (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower)
    (only : ∀ j : Index P.lower, j = i) : Nonempty (Cylinder C) := by
  have one : P.lower.marks.length = 1 := by
    have a := i.isLt
    by_contra h
    have hi := only ⟨0,by omega⟩
    have hj := only ⟨1,by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val (hi.trans hj.symm))
  have : NeZero k := ⟨by omega⟩
  have : NeZero (d-k) := ⟨by omega⟩
  exact cancelSteps cancel (q := d-k) (by omega) P.cylinder P.lower P.upper P.lowerBase P.upperBase m i one

private theorem compareBase (P : TwoLayer C k) {m : Matching P.lower P.upper}
    {i : Index P.lower} (R : Reordered P m i) :
    R.compare ∘ R.finalBody.incoming.map = C.incoming.map := by
  obtain ⟨δ,pos,eq⟩ := R.relative
  funext a
  have e := eq a ⟨0,le_rfl,R.first.collars.left.pos⟩ ⟨0,le_rfl,P.collars.left.pos⟩ rfl pos
  rw [Collar.base,Collar.base,show R.lowerRest.old (R.pairBody.incoming.map a) = _
    from congrFun R.baseLower a,show R.upperRest.old (R.intermediate.incoming.map a) = _
    from congrFun R.baseUpper a] at e
  exact e

theorem reducedProduct_conditional (cancel : cancellationType.{u}) : reducedProductType.{u} := by
  intro d k A B C hk hd P m
  generalize len : P.lower.marks.length = n
  induction n using Nat.strong_induction_on generalizing C with
  | h n ih =>
    by_cases hn : n = 0
    · have card := Fintype.card_congr m.partner
      simp only [Index,Fintype.card_fin] at card
      obtain ⟨c⟩ := emptyLayer P.cylinder P.lower P.lowerBase (len.trans hn)
      exact emptyLayer c P.upper P.upperBase (card.symm.trans (len.trans hn))
    let i : Index P.lower := ⟨0,by omega⟩
    obtain ⟨R⟩ := reorder hk hd P m i
    obtain ⟨c⟩ := singlePair cancel hk hd R.first R.single R.chosen R.only
    -- The cancelled body now serves as the initial cylinder. All residual
    -- marks, including the product coordinates on the seams, stay unchanged.
    obtain ⟨l,germ⟩ := Lower.pairCollars c R.lowerRest R.upperRest R.baseLower R.baseUpper
    obtain ⟨_,r,_⟩ := DCollar.disjoint R.finalBody.incoming R.finalBody.outgoing R.finalBody.separate
    let Q : TwoLayer R.finalBody k := {
      collars := ⟨l,r⟩
      initialLevel := R.endPair
      middle := R.middle
      initial := R.pairBody
      cylinder := c
      intermediate := R.intermediate
      lower := R.lowerRest
      upper := R.upperRest
      lowerBase := R.baseLower
      upperBase := R.baseUpper
      incomingGerm := germ }
    have small : Q.lower.marks.length < n := by
      have lt := Fintype.card_lt_of_injective_not_surjective
        (Subtype.val : {j : Index P.lower // j ≠ i} → Index P.lower)
        Subtype.val_injective (by rintro sur; obtain ⟨j,hj⟩ := sur i; exact j.property hj)
      rw [Fintype.card_congr R.labels] at lt
      simp only [Index,Fintype.card_fin] at lt
      exact lt.trans_eq len
    obtain ⟨p⟩ := ih _ small Q R.rest rfl
    exact carryCylinder p R.diffeo (compareBase P R)

end JointTopology.Surgery

section
universe manual_level0
theorem _root_.«JointTopology».«Surgery».«reducedProduct» : _root_.«JointTopology».«Surgery».«reducedProductType».{manual_level0} :=
  @_root_.«JointTopology».«Surgery».«reducedProduct_conditional».{manual_level0} (@_root_.«JointTopology».«Cancellation».«cancel».{manual_level0})
end
