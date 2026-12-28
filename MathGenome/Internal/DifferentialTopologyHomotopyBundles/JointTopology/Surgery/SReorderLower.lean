import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SIsolateLower
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SMixedLowerSwap

/-! # Transport of markings at a single upper cut

In the proof of TOP02-6.10 (paper.tex 5099–5121), the omitted lower
handles are first recorded at the level immediately after the chosen
lower step. After the upper step commutes past them, the two records
must still use the same parameters. Block coordinates use the outgoing
face at the marked cut, before its regular extension. The given upper
step starts at the far end of that extension.
-/

noncomputable section
namespace JointTopology.ReorderData.LowerAssembly

open HandleData SurgeryData Set
universe u

variable {d k q : ℕ} {A B M X N : Closed.{u} d}
  {W U Y Z : Body.{u} (d+1)}
  {F : Face W A} {E : Face U X} {G : Face Y B} {J : Face Z M}

/-- The labels identify the entire omitted free faces, including the
rims. On their complement we can therefore use the original patch.
The stronger disjointness including the residual collars also passes
through the labels. -/
theorem residualRegion (H : HandleLayer F J k q) (i : Index H)
    (R : HandleLayer E H.outgoing k q)
    (α : {j : Index H // j ≠ i} ≃ Index R)
    (blocks : ∀ j, ∀ y : M.X, ∀ z ∈ freeFace k q,
      H.outgoing.map y = (H.marks.get j.val).2 z ↔
      R.outgoing.map y = (R.marks.get (α j)).2 z)
    (zones : ∀ j, collarSet R (α j) ⊆ faceSet H j.val ∪ collarSet H j.val)
    {r : ℕ} (c : Framing M (k+1) r)
    (apart : ∀ j, j ≠ i → Disjoint (range c.a) (faceSet H j ∪ collarSet H j)) :
    (∀ j, faceSet R (α j) = faceSet H j.val) ∧
    {y | ∀ l : Index R, y ∉ faceSet R l} = patch H i ∧
    range c.a ⊆ patch H i ∧
    (∀ l, Disjoint (range c.a) (faceSet R l ∪ collarSet R l)) := by
  have same (j) : faceSet R (α j) = faceSet H j.val := by
    ext y
    constructor
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,((blocks j y z hz).mpr he.symm).symm⟩
    · rintro ⟨z,hz,he⟩
      exact ⟨z,hz,((blocks j y z hz).mp he.symm).symm⟩
  refine ⟨same,?_,?_,?_⟩
  · ext y
    constructor
    · intro hy j hj
      exact same ⟨j,hj⟩ ▸ hy (α ⟨j,hj⟩)
    · intro hy l
      obtain ⟨j,rfl⟩ := α.surjective l
      rw [same]
      exact hy j.val j.property
  · intro y hy j hj hm
    exact disjoint_left.mp (apart j hj) hy (.inl hm)
  · intro l
    obtain ⟨j,rfl⟩ := α.surjective l
    rw [same]
    exact (apart j.val j.property).mono_right (union_subset subset_union_left (zones j))

/-- Read a marking equation through a patch with the given old
coordinates. The patch can be any open restriction containing the
foot. The target face embedding identifies the parameters pointwise. -/
theorem readFoot {r t : ℕ} {a : Framing A r t} (S : Step F E a)
    (v : PatchMap A X)
    (coord : ∀ x : v.src, E.map (v.map x) = S.glue.old (F.map x.val))
    (l : Framing A k q) (l' : Framing X k q)
    (sub : range l.a ⊆ v.src)
    (mark : E.map ∘ l'.a = S.glue.old ∘ F.map ∘ l.a) :
    Carries v l.a l'.a := by
  intro z
  have hz := sub (mem_range_self z)
  refine ⟨hz,E.embedding.2.1 (Subtype.ext ?_)⟩
  exact (coord ⟨_,hz⟩).trans (congrFun mark z).symm

/-- Both stages of transport, with the same index on the original
level and the residual level. The avoidance statement about the
second attachment comes in the opposite order to the one for the first. -/
theorem readBothFeet {a : Framing A k q} {r : ℕ} {b : Framing X (k+1) r}
    (S : Step F E a) (T : Step E G b)
    (l : Framing A k q) (l' : Framing X k q) (l'' : Framing B k q)
    (mark : E.map ∘ l'.a = S.glue.old ∘ F.map ∘ l.a)
    (next : G.map ∘ l''.a = T.glue.old ∘ E.map ∘ l'.a)
    (apart : Disjoint (range l.a) (range a.a))
    (avoid : Disjoint (range b.a) (range l'.a))
    (v : PatchMap A X) (w : PatchMap X B)
    (hv : v.src = (range a.a)ᶜ) (hw : w.src = (range b.a)ᶜ)
    (cv : ∀ x : v.src, E.map (v.map x) = S.glue.old (F.map x.val))
    (cw : ∀ x : w.src, G.map (w.map x) = T.glue.old (E.map x.val)) :
    Carries v l.a l'.a ∧ Carries w l'.a l''.a := by
  refine ⟨readFoot S v cv l l' ?_ mark, readFoot T w cw l' l'' ?_ next⟩
  · rw [hv]
    exact fun _ hy => disjoint_left.mp apart hy
  · rw [hw]
    exact fun _ hy => disjoint_left.mp avoid.symm hy

/-- Restrict the composite of the two kept patches to a neighborhood
of all omitted feet whose closure still misses both attachments. -/
theorem pairPatch (H : HandleLayer F J k q) (i : Index H)
    (S : Step F E (H.marks.get i).1)
    {r : ℕ} {b : Framing X (k+1) r} (T : Step E G b)
    (l : {j : Index H // j ≠ i} → Framing X k q)
    (l' : {j : Index H // j ≠ i} → Framing B k q)
    (before : ∀ j, E.map ∘ (l j).a =
      S.glue.old ∘ F.map ∘ (H.marks.get j.val).1.a)
    (after : ∀ j, G.map ∘ (l' j).a = T.glue.old ∘ E.map ∘ (l j).a)
    (avoid : ∀ j, Disjoint (range b.a) (range (l j).a)) :
    ∃ v : PatchMap A B,
      (∀ x ∈ closure v.src, x ∉ range (H.marks.get i).1.a ∧
        S.glue.old (F.map x) ∉ range (E.map ∘ b.a)) ∧
      (∀ x : v.src, G.map (v.map x) = T.glue.old (S.glue.old (F.map x.val))) ∧
      ∀ j, Carries v (H.marks.get j.val).1.a (l' j).a := by
  let v := Lower.composePatch (Lower.oldOpen S.endMap) (Lower.oldOpen T.endMap)
  have carries (j : {j : Index H // j ≠ i}) :
      Carries v (H.marks.get j.val).1.a (l' j).a := by
    obtain ⟨h₁,h₂⟩ := readBothFeet S T _ _ _ (before j) (after j)
      (Lower.feetDisjoint H _ _ j.property) (avoid j)
      (Lower.oldOpen S.endMap) (Lower.oldOpen T.endMap) rfl rfl
      (Lower.oldCoords S) (Lower.oldCoords T)
    exact Lower.carriesCompose h₁ h₂
  let := A.closed.1
  let := A.smooth.topologicalManifold.hausdorff
  let K := ⋃ j : {j : Index H // j ≠ i}, range (H.marks.get j.val).1.a
  have cl : IsClosed K := isClosed_iUnion_of_finite fun _ => Lower.closedFoot _
  have sub : K ⊆ v.src := by
    intro x hx
    obtain ⟨j,z,rfl⟩ := mem_iUnion.mp hx
    exact (carries j z).choose
  obtain ⟨O,op,inc,small⟩ := normal_exists_closure_subset cl v.op sub
  let a : O → v.src := fun x => ⟨x.val,small (subset_closure x.property)⟩
  have oa : Topology.IsOpenEmbedding a :=
    (v.op.isOpenEmbedding_subtypeVal.of_comp_iff a).mp op.isOpenEmbedding_subtypeVal
  refine ⟨⟨O,op,v.map ∘ a,v.smooth.1.comp oa,?_⟩,?_,fun x => Lower.composedCoords S T (a x),?_⟩
  · intro _ n s p t _
    exact v.smooth.2 _ n s (a ∘ p) t rfl
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := small hx
    refine ⟨y.property,?_⟩
    rintro ⟨z,hz⟩
    exact hy ⟨z,Lower.faceInj E (hz.trans (Lower.oldCoords S y).symm)⟩
  · intro j z
    have h : (H.marks.get j.val).1.a z ∈ O := inc (mem_iUnion.mpr ⟨j,mem_range_self z⟩)
    obtain ⟨_,hz⟩ := carries j z
    exact ⟨h,hz⟩

/-- The rim stays in its recorded rounding zone through later attachments. -/
theorem batchRimZone {f : W.X → Z.X} {ms : List (Mark A Z k q)}
    (p : Batch F k q J f ms) (m : Mark A Z k q) (hm : m ∈ ms) (z : Rim k q) :
    m.2 (wall (rim z)) ∈ zone p m.1 := by
  induction p with
  | start => simp at hm
  | add p a b S _ _ _ ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inr ⟨rfl,mem_of_mem_nhds (Lower.rimZone S z)⟩
    obtain ⟨m,hprev,rfl⟩ := List.mem_map.mp hm
    exact .inl ⟨_,ih m hprev,rfl⟩

/-- An old foot can be visible at the outgoing level only on its rim.
Consequently an old point visible off the collars misses every foot. -/
private theorem liftOffCollars {f : W.X → Z.X} {ms : List (Mark A Z k q)}
    (p : Batch F k q J f ms) (x : A.X) (y : M.X)
    (h : J.map y = f (F.map x))
    (outside : ∀ m ∈ ms, J.map y ∉ zone p m.1) :
    ∀ m ∈ ms, x ∉ range m.1.a := by
  rintro m hm ⟨t,rfl⟩
  let z : Rim k q := (t.1,⟨t.2.val,Lower.visible p m hm y t h⟩)
  apply outside m hm
  rw [h,← (Lower.batchMark p m hm).2 t]
  exact batchRimZone p m hm z

/-- Isolate the chosen lower step and transport the upper step to the
marked cut. Any lift of the whole upper framing with the stated coordinates
can now be exchanged with the remaining lower batch. -/
theorem atCut {C : Cobordism A B} (hk : 1 ≤ k) (hd : k < d)
    (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower)
    (more : ∃ j : Index P.lower, j ≠ i)
    (D : Cobordism A N) (L : Collared D)
    (upper : Step P.intermediate.outgoing D.outgoing (P.upper.marks.get (m.partner i)).1)
    (base : upper.glue.old ∘ P.intermediate.incoming.map = D.incoming.map)
    (away : Disjoint (closure upper.glue.rounding.zone) (range D.incoming.map))
    (e : PatchMap P.middle N)
    (es : e.src = (range (P.upper.marks.get (m.partner i)).1.a)ᶜ)
    (ec : ∀ x : e.src, D.outgoing.map (e.map x) =
      upper.glue.old (P.intermediate.outgoing.map x.val)) :
    let H := P.lower
    let c := (P.upper.marks.get (m.partner i)).1
    let F := P.initial.outgoing
    let I := {j : Index H // j ≠ i}
    let q := d+1-k
    CompactSpace H.cut.X ∧
    ∃ (g : H.cut.X → P.intermediate.W.X),
      IsDiffeomorphism H.cut.smooth P.intermediate.W.smooth g ∧
      g ∘ H.outgoing.map = P.intermediate.outgoing.map ∧
    ∃ (U : Body.{u} (d+1)) (X : Closed.{u} d) (E : Face U X)
      (S : Step F E (H.marks.get i).1) (f : U.X → H.cut.X)
      (ms : List (Mark X H.cut k q)) (p : Batch E k q H.outgoing f ms)
      (α : I ≃ Fin ms.length),
      let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
      (∀ y : P.middle.X, ∀ w : Wall q k,
        H.outgoing.map y = (H.marks.get i).2 (free w) ↔
        H.outgoing.map y = f (S.glue.block (free w))) ∧
      (∀ j, faceSet R (α j) = faceSet H j.val) ∧
      (∀ l : Index R, ∃ j : Index H, j ≠ i ∧ faceSet R l ⊆ faceSet H j) ∧
      {y | ∀ l : Index R, y ∉ faceSet R l} = patch H i ∧
      range c.a ⊆ patch H i ∧
      (∀ l, Disjoint (range c.a) (faceSet R l ∪ collarSet R l)) ∧
      ∀ b : Framing X (k+1) (d-k),
        H.outgoing.map ∘ c.a = f ∘ E.map ∘ b.a →
      ∃ (Y : Body.{u} (d+1)) (B₁ : Closed.{u} d) (G : Face Y B₁)
        (T : Step E G b) (H₁ : HandleLayer G D.outgoing k q) (β : I ≃ Index H₁),
        H₁.old ∘ T.glue.old ∘ S.glue.old ∘ P.initial.incoming.map = D.incoming.map ∧
        (∃ oldPatch : PatchMap P.initialLevel B₁,
          (∀ x ∈ closure oldPatch.src, x ∉ range (H.marks.get i).1.a ∧
            S.glue.old (F.map x) ∉ range (E.map ∘ b.a)) ∧
          (∀ x : oldPatch.src, G.map (oldPatch.map x) =
            T.glue.old (S.glue.old (F.map x.val))) ∧
          ∀ j, Carries oldPatch (H.marks.get j.val).1.a (H₁.marks.get (β j)).1.a) ∧
        (∀ (v : PatchMap P.initialLevel X) (w : PatchMap X B₁),
          v.src = (range (H.marks.get i).1.a)ᶜ → w.src = (range b.a)ᶜ →
          (∀ x : v.src, E.map (v.map x) = S.glue.old (F.map x.val)) →
          (∀ x : w.src, G.map (w.map x) = T.glue.old (E.map x.val)) →
          ∀ j,
            Carries v (H.marks.get j.val).1.a (ms.get (α j)).1.a ∧
            Carries w (ms.get (α j)).1.a (H₁.marks.get (β j)).1.a) ∧
        (∀ j, ∀ z ∈ freeFace k q, ∃ x : e.src,
          H.outgoing.map x.val = (H.marks.get j.val).2 z ∧
          H₁.outgoing.map (e.map x) = (H₁.marks.get (β j)).2 z) ∧
        ∀ j (x : e.src), e.map x ∈ collarSet H₁ (β j) →
          x.val ∈ faceSet H j.val ∪ collarSet H j.val := by
  intro H c F I q
  obtain ⟨compact,g,hg,top,bottom⟩ := Surgery.absorbLowerStrip hk hd P m i
  obtain ⟨U,X,E,S,f,ms,p,α,h⟩ := Surgery.isolateLower hk hd P m i more
  let R : HandleLayer E H.outgoing k q := ⟨H.dim,H.cut,H.outgoing,f,ms,p,id,.skip⟩
  obtain ⟨same,region,sub,disj⟩ :=
    residualRegion H i R α h.2.2.2.1 h.2.2.2.2 c (m.apart i)
  have omitted (l : Index R) : ∃ j : Index H, j ≠ i ∧ faceSet R l ⊆ faceSet H j := by
    obtain ⟨j,rfl⟩ := α.surjective l
    exact ⟨j.val,j.property,(same j).subset⟩
  refine ⟨compact,g,hg,top,U,X,E,S,f,ms,p,α,h.2.1,same,omitted,region,sub,disj,?_⟩
  intro b carry
  have avoid (l : Fin ms.length) : Disjoint (range b.a) (range (ms.get l).1.a) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z,rfl⟩ hx
    refine liftOffCollars p (b.a z) (c.a z) (congrFun carry z) ?_ _ (List.get_mem ms l) hx
    intro m' hm' hin
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hm'
    exact disjoint_left.mp (disj j) (mem_range_self z) (.inr hin)
  let := compact
  obtain ⟨V,old,_,zoneEq,endEq⟩ :=
    Lower.changeSource (F := H.outgoing) upper g hg top
  have vb : V.glue.old ∘ H.beforeStrip ∘ P.initial.incoming.map = D.incoming.map := by
    rw [old,Function.comp_assoc,bottom,base]
  have vc (x : e.src) : D.outgoing.map (e.map x) = V.glue.old (H.outgoing.map x.val) := by
    rw [old,Function.comp_apply]
    exact (ec x).trans (congrArg upper.glue.old (congrFun top x.val).symm)
  obtain ⟨Y,B₁,G,T,H₁,β,base₁,next,blocks,zones⟩ :=
    Surgery.mixedLowerSwap hk hd P m i more N D L upper base away e es ec U X E S f ms p α h
      V vb zoneEq endEq vc b carry avoid
  refine ⟨Y,B₁,G,T,H₁,β,base₁,?_,?_,blocks,zones⟩
  · exact pairPatch H i S T (fun j => (ms.get (α j)).1)
      (fun j => (H₁.marks.get (β j)).1) h.2.2.1 next (fun j => avoid (α j))
  · intro v w hv hw cv cw j
    exact readBothFeet S T _ _ _ (h.2.2.1 j) (next j) (Lower.feetDisjoint H _ _ j.property)
      (avoid (α j)) v w hv hw cv cw

end JointTopology.ReorderData.LowerAssembly

namespace JointTopology.Surgery
open HandleData SurgeryData ReorderData
universe u

/-- Perform the chosen matched pair first at the supplied upper cut.
The strip comparison fixes the incoming marking and takes the marked
cut face to the far end in the same parameters. The exchange then lands
in D itself, so only the incoming collar germ needs alignment. -/
theorem reorderLower : ReorderData.lowerType.{u} := by
  intro d k A B C hk hd P m i c N D L upper base away e es ec
  by_cases only : ∀ j : Index P.lower, j = i
  · exact Lower.singletonCut P m i only D L upper base e
  have more : ∃ j : Index P.lower, j ≠ i := not_forall.mp only
  obtain ⟨_,_,_,_,U,X,E,S,f,ms,p,_,selected,_,omitted,_,sub,_,exchange⟩ :=
    LowerAssembly.atCut hk hd P m i more D L upper base away e es ec
  -- Both layers in splitLevels end at the far face of the same strip.
  -- Their block coordinates and free faces are read at its near face.
  let R : HandleLayer E P.intermediate.outgoing k (d+1-k) :=
    ⟨P.lower.dim,P.lower.cut,P.lower.outgoing,f,ms,p,P.lower.afterStrip,P.lower.extension⟩
  -- Lift the whole framing through the untouched part of the residual layer.
  obtain ⟨common,b,src,block,car,lift,_⟩ :=
    Lower.splitLevels P.lower i S R omitted selected c sub
  obtain ⟨Y,B₁,G,T,H₁,β,total,_,read,blocks,zones⟩ := exchange b lift
  -- Read both transports in the kept coordinates used by assembleCut.
  refine Lower.assembleCut P m i D L e S T common src block car (D' := D) H₁ total β
    ?_ blocks zones id (Lower.identityDiffeo D.W) rfl rfl
  intro j
  have h := read (Lower.oldOpen S.endMap) (Lower.oldOpen T.endMap) rfl rfl
    (Lower.oldCoords S) (Lower.oldCoords T) j
  exact Lower.carriesCompose h.1 h.2

end JointTopology.Surgery
