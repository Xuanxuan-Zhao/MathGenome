import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerTransport
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerFramedBands

noncomputable section
namespace IndexGeometry.TOP08.LayerTransport
open JointTopology HandleData MorseData SideMorse TestSphere LayerPosition LayerFramedBands
open Set Filter Topology SideMorse.Batching SideMorse.Simultaneous.Avoidance
open JointTopology.ReorderData.Lower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R}
  {W U Z : Window J q (r+1)} {F : Sheet R (r+2) q} {b : ℝ}

def combine (I N : Isotopy J b) : Isotopy J b where
  move p := N.move (I.move p,p.2)
  start x := by rw [I.start,N.start]
  smooth := by
    let h := (liftIso I).trans (liftIso N)
    exact ⟨h.bijective,h.isEmbedding,fun z n s f x hx =>
      (I.smooth.2.2 z n s f x hx).trans (N.smooth.2.2 _ n s (liftIso I ∘ f) x rfl)⟩
  fixed := by
    obtain ⟨a,ha⟩ := I.fixed
    obtain ⟨c,hc⟩ := N.fixed
    refine ⟨min a c,fun p hp x hx t => ?_⟩
    obtain ⟨u,v⟩ := lt_min_iff.mp hp
    rw [ha p u x hx t,hc p v x hx t]

lemma transit (h : Thinned W U) (k : Thinned U Z) : Thinned W Z := by
  obtain ⟨a,b,c,d,e,f,g,l,I,i,hi⟩ := h
  obtain ⟨a',b',c',d',e',f',g',l',rest⟩ := k
  rw [a] at rest
  obtain ⟨N,j,hj⟩ := rest
  refine ⟨a'.trans a,b'.trans b,c'.trans c,d'.trans d,e'.trans e,f'.trans f,g'.trans g,
    l'.trans l,combine I N,i.trans j,?_⟩
  intro w
  obtain ⟨u,v,t⟩ := hi w
  obtain ⟨u',v',t'⟩ := hj (i w)
  refine ⟨u'.trans u,v'.trans v,fun p => ?_⟩
  obtain ⟨x,hx,m⟩ := t p
  obtain ⟨y,hy,n⟩ := t' p
  exact ⟨x,hx,by change (N.move (I.move (x,1),1)).val = _
                 rw [show I.move (x,1) = y from Subtype.ext (m.trans hy.symm)]
                 exact n⟩

def outside (U : Window J q (r+1)) := {x : level J.h U.b | ∃ y, U.upper x.val y}

lemma passage (U : Window J q (r+1)) :
    ∃ j : outside U → level J.h U.c,
      openProduct (fun s p x => plotsOn R _ s (Subtype.val ∘ p) x) (plotsOn R _) j ∧
      ∀ x, U.upper x.val.val (j x).val := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (r+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (q+1)) := Surgery.Radial.ballCompact
  choose f hf using fun x : outside U => (show ∃ y, U.upper x.val.val y from x.property)
  let j : outside U → level J.h U.c := fun x => ⟨_,(layerLevels U.high _ _ (hf x)).2⟩
  let P : Plots (outside U) := fun s p x => plotsOn R _ s (Subtype.val ∘ p) x
  have emb := (throughEmbedded P U.high (f := fun x : outside U => x.val.val)
    (y := f) hf).mp ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,
      by rintro _ ⟨x,rfl⟩; exact x.val.property,fun _ _ _ _ _ _ => Iff.rfl⟩
  refine ⟨j,⟨⟨IsEmbedding.subtypeVal.of_comp_iff.mp emb.1,?_⟩,emb.2.2⟩,hf⟩
  let K := ⋃ G ∈ U.nextFaces, range G
  have ck : IsClosed K := (Longitude.finiteWalls U.high).2.isClosed_biUnion
    fun G h => (isCompact_range ((layerMarkings U.high).2 G h).1.continuous).isClosed
  have eq : range j = Subtype.val ⁻¹' Kᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ m
      obtain ⟨G,hG,p,hp⟩ := mem_iUnion₂.mp m
      exact (freeOutside U.high G hG p).2 ⟨_,by rw [hp]; exact hf x⟩
    intro h
    obtain ⟨x,hx⟩ := (freeCover U.high _ y.property).resolve_right
      (fun ⟨G,hG,p⟩ => h (mem_iUnion₂.mpr ⟨G,hG,p⟩))
    let z : outside U := ⟨⟨x,(layerLevels U.high _ _ hx).1⟩,_,hx⟩
    exact ⟨z,Subtype.ext ((layerUnique U.high).1 _ _ _ (hf z) hx)⟩
  rw [eq]
  exact ck.isOpen_compl.preimage continuous_subtype_val

/-- Restrict the whole track to the exterior and extend on the far side. -/
lemma liftMotion (U : Window J q (r+1)) (I : Isotopy J U.b)
    {K : Set R.W.X} (ck : IsCompact K) (sub : K ⊆ level J.h U.b)
    (avoid : ∀ w ∈ U.nextFeet, ∀ p, w p ∉ K)
    (fix : ∀ x : level J.h U.b, x.val ∉ K → ∀ t, I.move (x,t) = x) :
    ∃ N : Isotopy J U.c, ∀ (x : level J.h U.b) (y : level J.h U.c),
      U.upper x.val y.val → ∀ t, U.upper (I.move (x,t)).val (N.move (y,t)).val := by
  let := R.W.smooth.topologicalManifold.hausdorff
  obtain ⟨j,op,along⟩ := passage U
  have inside (x : level J.h U.b) (hx : x.val ∈ K) : x ∈ outside U := by
    apply footCover U.high _ x.property
    rintro w hw ⟨p,hp⟩
    exact avoid w hw p (hp.symm ▸ hx)
  have inv (x : level J.h U.b) (t) : x ∈ outside U ↔ I.move (x,t) ∈ outside U := by
    by_cases h : x.val ∈ K
    · refine iff_of_true (inside x h) (inside _ ?_)
      by_contra e
      have eq : I.move (x,t) = x := congrArg Prod.fst ((liftIso I).injective
        (show liftIso I (I.move (x,t),t) = liftIso I (x,t) from Prod.ext (fix _ e t) rfl))
      exact e (eq.symm ▸ h)
    rw [fix x h t]
  let X := ↥(outside U) × unitInterval
  let i : X → Track J U.b := Prod.map Subtype.val id
  let a : X → X := fun p => (⟨I.move (i p),(inv _ _).mp p.1.property⟩,p.2)
  have ei : IsEmbedding i := IsEmbedding.subtypeVal.prodMap IsEmbedding.id
  have ea : IsEmbedding a := ei.of_comp_iff.mp ((liftIso I).isEmbedding.comp ei)
  have sur : Function.Surjective a := by
    rintro ⟨x,t⟩
    let y := (reverseIso I).move (x.val,t)
    have e : I.move (y,t) = x.val := redoIso I _ _
    exact ⟨(⟨y,(inv y t).mpr (e.symm ▸ x.property)⟩,t),Prod.ext (Subtype.ext e) rfl⟩
  let A := ea.toHomeomorphOfSurjective sur
  let P : Plots X := fun s p x => trackPlots J U.b s (i ∘ p) x
  have sm : openProduct P P A :=
    ⟨A.isOpenEmbedding,fun _ n s p x _ => I.smooth.2.2 _ n s (i ∘ p) x rfl⟩
  let k : X → Track J U.c := Prod.map j id
  have pk : openProduct P (trackPlots J U.c) k :=
    ⟨op.1.prodMap IsOpenEmbedding.id,fun _ n s p x _ =>
      and_congr (op.2 _ n s (Prod.fst ∘ p) x rfl) Iff.rfl⟩
  let L := {x : outside U | x.val.val ∈ K}
  have cl : IsCompact L := by
    rw [IsInducing.subtypeVal.isCompact_iff, IsInducing.subtypeVal.isCompact_iff]
    convert ck using 1
    ext x
    constructor
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
      exact hz
    intro h
    let z : level J.h U.b := ⟨x,sub h⟩
    exact ⟨z,⟨⟨z,inside z h⟩,h,rfl⟩,rfl⟩
  have fixed (p : X) (hp : p ∉ L ×ˢ (univ : Set unitInterval)) : A p = p :=
    Prod.ext (Subtype.ext (fix p.1.val (fun h => hp ⟨h,mem_univ _⟩) p.2)) rfl
  obtain ⟨e,he,onK,off⟩ := extendMotion (trackGerms J U.c) pk A sm
    (cl.prod isCompact_univ) fixed
  have time (p) : (e p).2 = p.2 := by
    by_cases h : p ∈ range k
    · obtain ⟨z,rfl⟩ := h
      rw [onK]; rfl
    rw [off _ h]
  have start (x) : e (x,0) = (x,0) := by
    by_cases h : (x,(0:unitInterval)) ∈ range k
    · obtain ⟨⟨z,t⟩,h⟩ := h
      have et : t = 0 := congrArg Prod.snd h
      subst t
      rw [← h,onK]
      exact congrArg k (Prod.ext (Subtype.ext (I.start z.val)) rfl)
    exact off _ h
  have support : ∀ x : level J.h U.c, ∀ t, x.val ∉ (Subtype.val ∘ j) '' L →
      e (x,t) = (x,t) := by
    intro x t hx
    by_cases h : (x,t) ∈ range k
    · obtain ⟨p,hp⟩ := h
      rw [← hp,onK,fixed p (fun m => hx ⟨p.1,m.1,congrArg (fun z => z.1.val) hp⟩)]
    exact off _ h
  let M : Motion J U.c := ⟨e,he.2,time,start,
    ⟨_,cl.image (continuous_subtype_val.comp op.1.continuous),support⟩⟩
  refine ⟨M.isotopy,fun x y h t => ?_⟩
  let z : outside U := ⟨x,_,h⟩
  have ey : y = j z := Subtype.ext ((layerUnique U.high).1 _ _ _ h (along z))
  rw [ey]
  change U.upper _ (e (k (z,t))).1.val
  rw [onK]
  exact along (A (z,t)).1

/-- Shrink relative to the entire old sheet. The final chart is changed
by the very same height-preserving diffeomorphism as the upper graph. -/
lemma refineSpan (S : Spanning W F) {K : Set R.W.X} (ck : IsCompact K)
    (dis : Disjoint K (Axes W)) :
    ∃ Z : Window J q (r+1), Thinned W Z ∧ Z.lower = W.lower ∧
      Charted Z S.early ∧ ∀ w ∈ Z.nextFeet, ∀ p, w p ∉ K := by
  let := R.W.smooth.topologicalManifold.hausdorff
  let : CompactSpace (HandleData.Sphere (q+1)) := Surgery.Radial.sphereCompact
  let : CompactSpace (Disk (r+1)) := Surgery.Radial.ballCompact
  let U := S.U
  rcases layerSize U.high with ⟨_,empty,_⟩|⟨pos,dim⟩
  · exact ⟨U,S.thin,S.lower,S.coreChart,by simp [empty]⟩
  have low : Batch J q 0 U.b U.n U.lower := by
    rcases layerBatch U.low with ⟨h,_,_⟩|L
    · rcases layerSize U.low with ⟨_,_,e⟩|⟨p,_⟩
      · exact (show U.faces.Nonempty from ⟨F,S.chosen⟩).ne_empty e |>.elim
      exact (p.ne' h).elim
    exact L
  have high : Batch J (q+1) U.b U.c U.m U.upper :=
    (layerBatch U.high).resolve_left (fun h => pos.ne' h.1)
  obtain ⟨s,i,⟨P⟩⟩ := Shrink.endPiece low
  obtain ⟨t,l,⟨Q⟩⟩ := Simultaneous.firstPiece high
  obtain ⟨D⟩ := Batching.Band.existsBand P Q
  have hb : U.b ∈ Ioo (0:ℝ) 1 :=
    ⟨low.increasing,Q.interval.2.1.trans_le Q.interval.2.2⟩
  obtain ⟨_,_,⟨band⟩⟩ := bandExists J hb (fun x hx => D.reg x
    (show J.h x ∈ Icc D.l D.r by rw [show J.h x = U.b from hx]; exact Ioo_subset_Icc_self D.mid))
  have miss (w) (hw : w ∈ U.nextFeet) (s) : axis w s ∉ K := by
    obtain ⟨_,_,_,_,_,_,_,_,_,e,h⟩ := S.thin
    obtain ⟨f,hf⟩ := e.surjective ⟨w,hw⟩
    have eq : axis w = axis f.val := (congrArg (fun z => axis z.val) hf).symm.trans (h f).1
    rw [eq]
    exact fun m => disjoint_left.mp dis m (mem_iUnion₂.mpr ⟨_,f.property,mem_range_self _⟩)
  have sep (w) (hw : w ∈ U.nextFeet) : Disjoint (range w) (range S.early) := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p,rfl⟩ ⟨v,hv⟩
    exact (footOutside U.high w hw p).2 ⟨_,hv ▸ S.carried v⟩
  have marks := (layerMarkings U.high).1
  obtain ⟨fin,apart⟩ := footFacts U.high
  obtain ⟨M,fix,fit⟩ := Shrink.family band dim ck.isClosed U.nextFeet fin marks apart miss
    (range S.early) (isCompact_range S.marked.1.continuous).isClosed sep
  let e := D.iso M.isotopy
  obtain ⟨g,B,L,agree⟩ := Shrink.changeLayer D M.isotopy U.high
  let f : Sheet R (q+1) (r+1) → Sheet R (q+1) (r+1) := fun w => e ∘ w
  have inj : Function.Injective f := fun w v h => funext fun p => e.injective (congrFun h p)
  let Z : Window J q (r+1) := { U with upper := g, nextFeet := f '' U.nextFeet, nextFaces := B, high := L }
  have act (w) (hw : w ∈ U.nextFeet) (p) :
      f w p ∈ range w ∧ f w p ∉ K ∧ (p.2 = Crossing.disk 0 → f w p = w p) := by
    let x : level J.h U.b := ⟨w p,(marks w hw).2.1 (mem_range_self p)⟩
    have eq : f w p = (M.e (x,1)).1.val := D.atTop M.isotopy x
    rw [eq]
    exact fit w hw p x rfl
  have thin : Thinned U Z := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,M.isotopy,Equiv.Set.image f U.nextFeet inj,
      fun w => ⟨funext fun s => (act _ w.property (s,Crossing.disk 0)).2.2 rfl,?_,?_⟩⟩
    · rintro _ ⟨p,rfl⟩
      exact (act _ w.property p).1
    intro p
    exact ⟨⟨_,(marks _ w.property).2.1 (mem_range_self p)⟩,rfl,(D.atTop M.isotopy _).symm⟩
  refine ⟨Z,transit S.thin thin,S.lower,?_,?_⟩
  · have same (v) : e (S.early v) = S.early v := by
      let x : level J.h U.b := ⟨_,S.marked.2.1 (mem_range_self v)⟩
      exact (D.atTop M.isotopy x).trans
        (congrArg (fun p => p.1.val) (fix x (mem_range_self v)))
    have moved : Through Z.upper S.early (e ∘ S.late) := by
      intro v
      exact (same v) ▸ (agree _ _).mpr (S.carried v)
    obtain ⟨φ,A,o,h⟩ := S.trivial
    let u : level J.h U.c ≃ₜ level J.h U.c := e.subtype (by
      intro x
      change J.h x = U.c ↔ J.h (e x) = U.c
      rw [show J.h (e x) = J.h x from D.height M.isotopy x])
    refine ⟨u ∘ φ,⟨u.isOpenEmbedding.comp o.1,?_⟩,fun s => ?_⟩
    · exact D.matchAct M.isotopy (j := Subtype.val ∘ φ) o.2
    have eq : axis S.late s = (φ (s.val,0)).val := by simpa [axis] using h.self_of_nhds s
    change Z.upper _ (e (φ (s.val,0)).val)
    rw [← eq]
    exact moved (s,Crossing.disk 0)
  rintro _ ⟨w,hw,rfl⟩ p
  exact (act w hw p).2.1

lemma moveChart {A T : Sheet R (q+1) (r+1)} (ch : Charted Z A)
    (I : Isotopy J Z.b) (act : Act I A T)
    {K : Set R.W.X} (ck : IsCompact K) (sub : K ⊆ level J.h Z.b)
    (avoid : ∀ w ∈ Z.nextFeet, ∀ p, w p ∉ K)
    (fix : ∀ x : level J.h Z.b, x.val ∉ K → ∀ t, I.move (x,t) = x) :
    Charted Z T := by
  obtain ⟨N,hN⟩ := liftMotion Z I ck sub avoid fix
  obtain ⟨g,hg,eg⟩ := N.carries 1
  obtain ⟨φ,o,h⟩ := ch
  refine ⟨g ∘ φ,⟨g.isOpenEmbedding.comp o.1,?_⟩,fun s => ?_⟩
  · intro z n u p x m
    exact (o.2 z n u p x m).trans (hg.1 _ n u (φ ∘ p) x rfl)
  obtain ⟨x,hx,ex⟩ := act (s,Crossing.disk 0)
  change Z.upper (T (s,Crossing.disk 0)) (g (φ (s.val,0))).val
  rw [← ex,eg]
  apply hN
  rw [hx]
  exact h s

theorem transport : transportType := by
  intro d q r R J W _ _ _ _ _ _ F chosen S I supp T act _ once misses
  obtain ⟨K,ck,sub,dis,fix⟩ := supp
  obtain ⟨Z,thin,lo,c,avoid⟩ := refineSpan S ck dis
  have h : ∃ N : Isotopy J Z.b, Act N S.early T ∧
      ∀ x : level J.h Z.b, x.val ∉ K → ∀ t, N.move (x,t) = x := by
    rw [thin.1]
    exact ⟨I,act,fix⟩
  obtain ⟨N,a,f⟩ := h
  have moved := moveChart c N a ck (by rw [thin.1]; exact sub) avoid f
  obtain ⟨B,_,eq⟩ := framedOfChart chosen thin lo moved
  refine ⟨B.U,B.thin,B.lower,
    ⟨B.early,B.late,B.marked,B.carried,B.framed,B.chosen,?_,?_,B.trivial⟩,eq⟩
  · unfold Cross
    rw [eq]
    exact once
  rw [eq,B.thin.2.2.2.2.2.1]
  exact misses

end IndexGeometry.TOP08.LayerTransport
