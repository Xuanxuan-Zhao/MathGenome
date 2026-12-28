import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DSurfaceSum
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DBands
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DAnnulus
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.SurfaceSum
open HandleData GlueData Cap Bands SmoothManifolds ModelData Set Topology DGlue
open private recoverPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap
universe u
variable {X Y : Body.{u} 2} {C D : Input.{u} 1}

lemma reverseChange (h : Unchanged X Y) : Unchanged Y X := by
  obtain ⟨_,hf⟩ := h
  obtain ⟨g,hg,_⟩ := CapComparison.inv hf
  exact ⟨g,hg⟩

lemma replaceStep {s : Set X.X} (prev : Generated X) (h : Replace X Y s) : Generated Y := by
  obtain ⟨C,D,P,Q,e,he,_,rep,back,_⟩ := h
  have old : Generated (resultBody P) := prev.change ⟨e,he⟩
  apply Generated.change _ (reverseChange back)
  by_cases same : ∀ x y, P.space.j y ∈ connectedComponent (P.space.j x)
  · obtain ⟨t,sum⟩ := Annulus.same D C P Q rep same
    exact Generated.selfTube (P := P) (Q := Q) old sum
  · push Not at same
    exact Generated.tube (P := P) (Q := Q) old (Annulus.distinct D C P Q rep same)

lemma bandStep (P : Joined C) (Q : Joined D) {a : Wall 1 1 → C.M.X}
    (hc : Caps C) (hd : Caps D) (A : Attachment C.M D.M a)
    (prev : Generated (resultBody P)) : Generated (resultBody Q) := by
  have h := Bands.effect C D P Q a hc hd A
  split at h
  · split at h
    · exact prev.change h
    · exact prev.crosscap h
  · exact replaceStep prev h

/- After temporarily filling every boundary circle the whole family has a finite sum expression. -/
def Capped (W : Body.{u} 2) : Prop :=
  ∃ (C : Input.{u} 1) (P : Joined C), C.M = W ∧ Caps C ∧ Generated (resultBody P)

lemma Capped.transport (h : Capped X) (e : Unchanged X Y) : Capped Y := by
  obtain ⟨C,P,rfl,hc,g⟩ := h
  obtain ⟨f,hf⟩ := e
  obtain ⟨j,rfl⟩ := CapComparison.homeo hf
  have := C.cm
  obtain ⟨D,rfl,full,disks,⟨Q⟩⟩ := Cap.cap Y (j.compactSpace)
  exact ⟨D,Q,rfl,⟨full,disks⟩,g.change (compareFullCaps C D P Q hc ⟨full,disks⟩ ⟨j,hf⟩)⟩

lemma Capped.band (h : Capped X) (cy : CompactSpace Y.X)
    {a : Wall 1 1 → X.X} (A : Attachment X Y a) : Capped Y := by
  obtain ⟨C,P,rfl,hc,g⟩ := h
  obtain ⟨D,rfl,full,disks,⟨Q⟩⟩ := Cap.cap Y cy
  exact ⟨D,Q,rfl,⟨full,disks⟩,bandStep P Q hc ⟨full,disks⟩ A g⟩

lemma Capped.start (h : IsEmpty X.X) : Capped X := by
  obtain ⟨C,rfl,full,disks,⟨P⟩⟩ := Cap.cap X (by infer_instance)
  have n := Bands.Stages.emptyRight P ⟨full,disks⟩ h
  refine ⟨C,P,rfl,⟨full,disks⟩,.empty _ ⟨fun y => ?_⟩⟩
  obtain ⟨x,_⟩ := P.space.quotient.surjective y
  exact isEmptyElim x

lemma Capped.finish (h : Capped X) (closed : IsBoundaryless X.smooth) : Generated X := by
  obtain ⟨C,P,rfl,⟨full,n,d,hp,hb⟩,g⟩ := h
  obtain ⟨e,_⟩ := Bands.Stages.rimCoordinates P (n := n) ⟨d,hp,hb⟩ full
  have empty (y : C.N.X) : False :=
    Set.notMem_empty _ (closed.subset (e ((d.symm y).1,1)).property)
  have sur : Function.Surjective P.space.i := by
    intro z
    obtain ⟨x,hx⟩ := P.space.quotient.surjective z
    cases x with
    | inl x => exact ⟨x,hx⟩
    | inr y => exact (empty y).elim
  let H := P.space.left.toHomeomorph.trans (Homeomorph.setCongr (range_eq_univ.mpr sur))
  let F := H.trans (Homeomorph.Set.univ _)
  apply g.change
  refine ⟨F.symm,smoothOfMatches F.symm.continuous ?_,F,P.left.1,
    F.apply_symm_apply,F.symm_apply_apply⟩
  intro _ m s p x _
  have eq : P.space.i ∘ (F.symm ∘ p) = p := funext fun z => F.apply_symm_apply _
  exact ⟨fun h => recoverPlot P.space.left P.left (eq.symm ▸ h),fun h => by
    rw [← eq]
    exact smoothPlots P.left.1 h⟩

open Bands.Crosscap
/- Allow an empty old family, including the case where an old surface has no cap disks. -/
lemma atlasRight {n : ℕ} (W V : Body.{u} (n+1)) [Nonempty V.X] :
    Nonempty (SumAtlas W V) := by
  cases isEmpty_or_nonempty W.X with
  | inr h => exact sumAtlas W V
  | inl h =>
    have := W.smooth.topologicalManifold.hausdorff
    have := V.smooth.topologicalManifold.hausdorff
    have := W.smooth.topologicalManifold.secondCountable
    have := V.smooth.topologicalManifold.secondCountable
    let i : V.X → W.X ⊕ V.X := Sum.inr
    have oi : IsOpenEmbedding i := .inr
    let g := (oi.toOpenPartialHomeomorph i).symm
    have gi (x) : g (i x) = x := oi.toOpenPartialHomeomorph_left_inv i
    let B := i '' boundary V.smooth
    let P : Plots (W.X ⊕ V.X) := fun s f x => ContinuousAt f x ∧ charts V.smooth s (g ∘ f) x
    have bd (x) : i x ∈ B ↔ x ∈ boundary V.smooth := oi.injective.mem_set_image
    let A := {c : HalfChart n (W.X ⊕ V.X) | Tests P c ∧
      (∀ y ∈ c.source, y ∈ B ↔ (c y).val ∈ BoundaryData.modelFace (n+1) .halfSpace) ∧
      CopiesAt V i c}
    have cov : AtlasData.IsAtlas A := by
      rintro (x|y)
      · exact isEmptyElim x
      obtain ⟨c,hy,_,t,f,m⟩ := piece (W := V) (P := P) oi
        (fun _ _ _ h => h.1) (fun _ _ _ _ _ hf => and_iff_right hf) bd y
      exact ⟨c,⟨t,f,m⟩,hy⟩
    obtain ⟨S,_,eq,test⟩ := assemble P B cov (fun _ hc => hc.1) (fun _ hc => hc.2.1)
      (by
        rintro c hc d hd (x|y) hx
        · exact isEmptyElim x
        exact transition oi hc.2.2 hd.2.2 ((bd y).mp hx))
    refine ⟨S,⟨.inl,fun x => isEmptyElim x⟩,⟨oi,?_⟩,fun x => isEmptyElim x,?_⟩
    · intro _ d s f z _
      refine Iff.trans ?_ (test s (i ∘ f) z).symm
      change _ ↔ ContinuousAt (i ∘ f) z ∧ charts V.smooth s (g ∘ i ∘ f) z
      rw [show g ∘ i ∘ f = f from funext fun _ => gi _]
      exact ⟨fun a => ⟨oi.continuous.continuousAt.comp a.1,a⟩,And.right⟩
    · rw [eq]
      exact bd

lemma sumDisks {W V : Body.{u} 2} (B : SumAtlas W V) {n m : ℕ}
    (h : Disks W n) (k : Disks V m) : Disks B.body (n+m) := by
  obtain ⟨d,p,b⟩ := h
  obtain ⟨e,q,c⟩ := k
  let labels : Fin (n+m) ≃ₜ Fin n ⊕ Fin m :=
    ⟨finSumFinEquiv.symm,continuous_of_discreteTopology,continuous_of_discreteTopology⟩
  let split := Homeomorph.sumProdDistrib (X := Fin n) (Y := Fin m) (Z := Disk 2)
  let φ := split.trans (d.sumCongr e)
  have single (i : Fin n ⊕ Fin m) (z : Disk 2) :
      matchesAt (ambient Subtype.val) (charts B.S) (fun x => φ (i,x)) z ∧
      (φ (i,z) ∈ boundary B.S ↔ ‖z.val‖ = 1) := by
    cases i with
    | inl j => exact ⟨fun a s f x hx => (p j z a s f x hx).trans
        (B.l.2 _ a s (fun y => d (j,f y)) x rfl),(B.bl _).trans (b j z)⟩
    | inr j => exact ⟨fun a s f x hx => (q j z a s f x hx).trans
        (B.r.2 _ a s (fun y => e (j,f y)) x rfl),(B.br _).trans (c j z)⟩
  exact ⟨(labels.prodCongr (Homeomorph.refl _)).trans φ,
    fun i z => (single (labels i) z).1,fun i z => (single (labels i) z).2⟩

set_option maxHeartbeats 1000000 in
lemma sumCaps {C I : Input.{u} 1} (P : Joined C) (Q : Joined I) (c : Caps C)
    (i : Full I) (d : Disks I.N 1) (T : SumAtlas C.M I.M) :
    ∃ (D : Input.{u} 1) (R : Joined D) (e : P.space.Y ⊕ Q.space.Y ≃ₜ R.space.Y),
      D.M = T.body ∧ Caps D ∧
      openProduct (charts P.smooth) (charts R.smooth) (e ∘ Sum.inl) ∧
      openProduct (charts Q.smooth) (charts R.smooth) (e ∘ Sum.inr) := by
  obtain ⟨hc,n,dn⟩ := c
  have := baseNonempty i d
  have := disksNonempty d
  have : Nonempty (resultBody Q).X := Nonempty.map Q.space.j (disksNonempty d)
  obtain ⟨A⟩ := atlasRight C.A.toBody I.A.toBody
  obtain ⟨B⟩ := atlasRight C.N I.N
  obtain ⟨Z⟩ := atlasRight (resultBody P) (resultBody Q)
  let L := joinCollars (A := C.A) (B := I.A) A T C.L I.L
  let J := joinCollars (A := C.A) (B := I.A) A B (rightCollar C) (rightCollar I)
  let strip := both (seamCut P (r := L.width) (t := J.width) (min_le_left _ _) (min_le_left _ _))
    (seamCut Q (min_le_right _ _) (min_le_right _ _))
  have := C.cm
  have := I.cm
  have := C.cn
  have := I.cn
  have mid (x y) : Sum.map P.space.i Q.space.i x = Sum.map P.space.j Q.space.j y ↔
      ∃ z, Sum.map C.F.map I.F.map z = x ∧
        Sum.map (C.G.map ∘ C.h) (I.G.map ∘ I.h) z = y := by
    cases x <;> cases y <;> simp [Sum.exists,P.space.meet,Q.space.meet]
  have onto (z) : z ∈ range (Sum.map P.space.i Q.space.i) ∨
      z ∈ range (Sum.map P.space.j Q.space.j) := by
    cases z with
    | inl x => simpa [mem_range,Sum.exists] using allSides P.space x
    | inr y => simpa [mem_range,Sum.exists] using allSides Q.space y
  obtain ⟨D,R,e,full,dm,dn',de,_⟩ := present (sumBase (A := C.A) (B := I.A) A)
    T.body B.body Z.body (inferInstanceAs (CompactSpace (C.M.X ⊕ I.M.X)))
    (inferInstanceAs (CompactSpace (C.N.X ⊕ I.N.X))) (Z.closed P.closed Q.closed)
    L J (sumRange T hc.1 i.1) (sumRange B (rightRange hc) (rightRange i)) _ _
    (sumEmb T Z P.space.left Q.space.left P.left Q.left)
    (sumEmb B Z P.space.right Q.space.right P.right Q.right) mid onto strip
    (bothProduct A Z (seamCutProd P _ _) (seamCutProd Q _ _)) (by
      rintro ⟨x|y,t⟩ h
      · exact congrArg Sum.inl (P.space.minus (x,inclusion (Ioo_subset_Ioo
          (neg_le_neg (show L.width ≤ C.L.width from min_le_left _ _))
          (show J.width ≤ C.R.width from min_le_left _ _)) t) h)
      · exact congrArg Sum.inr (Q.space.minus (y,inclusion (Ioo_subset_Ioo
          (neg_le_neg (show L.width ≤ I.L.width from min_le_right _ _))
          (show J.width ≤ I.R.width from min_le_right _ _)) t) h)) (by
      rintro ⟨x|y,t⟩ h
      · exact congrArg Sum.inl (P.space.plus (x,inclusion (Ioo_subset_Ioo
          (neg_le_neg (show L.width ≤ C.L.width from min_le_left _ _))
          (show J.width ≤ C.R.width from min_le_left _ _)) t) h)
      · exact congrArg Sum.inr (Q.space.plus (y,inclusion (Ioo_subset_Ioo
          (neg_le_neg (show L.width ≤ I.L.width from min_le_right _ _))
          (show J.width ≤ I.R.width from min_le_right _ _)) t) h))
  have oe : openProduct (charts Z.S) (charts R.smooth) e :=
    ⟨e.isOpenEmbedding,fun _ _ _ _ _ _ => diffeoPlots de _ _⟩
  refine ⟨D,R,e,dm,⟨full,n+1,?_⟩,prodComp Z.l oe,prodComp Z.r oe⟩
  rw [dn']
  exact sumDisks B dn d

open Bands.SingleCollar C3_1

lemma faceCollar {W : Body.{u} 2} {A : Closed.{u} 1} (F : Face W A) :
    Nonempty (Collar A.smooth W F.map) := by
  obtain ⟨S,hs,L,_⟩ := DCollar.full W
  have co : Continuous F.incl :=
    IsInducing.subtypeVal.continuous_iff.mpr (CapComparison.faceEmb F).continuous
  have := A.closed.1
  have incl := ((boundaryParam (W := W) hs).lift (f := F.incl) (faceParam F) co).embedding
  obtain ⟨J,_⟩ := DCollar.restrict L A.toBody F.incl incl F.components.2
  exact ⟨J⟩

lemma annulusDisk {W : Body.{u} 2} (cw : CompactSpace W.X) (t : Tube W) :
    ∃ (I : Input.{u} 1) (Z : Space I) (k : ModelKind) (T : Manifold 2 k Z.Y),
      I.M = W ∧ PartialCap I Z T ∧ Disks ⟨_,_,T⟩ 1 := by
  obtain ⟨N,cn,dn,⟨d⟩⟩ := ballExists.{u}
  obtain ⟨B,a,G,hG⟩ := baseExists d cn
  obtain ⟨F,hF⟩ := rimFace t a
  obtain ⟨L⟩ := faceCollar F
  obtain ⟨R⟩ := faceCollar G
  let I : Input 1 := ⟨W,N,cw,cn,B,B,F,G,L,R,id,Crosscap.reflDiff _⟩
  have full : range I.G.map = boundary I.N.smooth := by
    change range G.map = boundary N.smooth
    refine Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact (G.incl x).property) ?_
    intro y hy
    obtain ⟨p,rfl⟩ := d.e.surjective y
    exact ⟨_,hG ⟨p.val,(d.edge p).mp hy⟩⟩
  obtain ⟨Z⟩ := DGlue.topology I
  obtain ⟨k,T,l,r,_,_,s,b,_⟩ := DGlue.glue I Z
  rw [full,sdiff_self,image_empty,union_empty] at b
  have partialCap : PartialCap I Z T := ⟨⟨1,dn⟩,full,l,r,s,b⟩
  refine ⟨I,Z,k,T,rfl,partialCap,filledDisk t cw I Z T partialCap
    (Homeomorph.refl _) (Crosscap.reflDiff _) ?_⟩
  change range F.map = id '' _
  rw [image_id,hF,range_comp,a.e.symm.surjective.range_eq,image_univ]

lemma diskBoundary {W : Body.{u} 2} (hw : Disks W 1) :
    IsConnected (boundary W.smooth) := by
  obtain ⟨e,p,b⟩ := hw
  let f := fun z : HandleData.Sphere 2 => e (0,unitPt z)
  have cf : Continuous f := e.continuous.comp (continuous_const.prodMk
    (continuous_subtype_val.subtype_mk _))
  have eq : boundary W.smooth = range f := by
    ext y
    obtain ⟨⟨i,z⟩,rfl⟩ := e.surjective y
    fin_cases i
    rw [b]
    constructor
    · exact fun h => ⟨⟨z.val,h⟩,rfl⟩
    · rintro ⟨x,hx⟩
      have hz : unitPt x = z := congrArg Prod.snd (e.injective hx)
      rw [← hz]
      exact x.property
  have := SingleCollar.circleConnected
  rw [eq]
  exact isConnected_range cf

/- Cap the annulus in two stages. The first filling makes a disk and the full filling is round. -/
lemma sphereCap (ann : ∀ {C : Input.{u} 1} (P : Joined C), Caps C → Annuli C.M 1 →
    Disks C.N 2 ∧ RoundSphere (resultBody P)) :
    ∃ (I : Input.{u} 1) (Q : Joined I),
      Full I ∧ Disks I.M 1 ∧ Disks I.N 1 ∧ RoundSphere (resultBody Q) := by
  obtain ⟨N,cn,_,⟨d⟩⟩ := ballExists.{u}
  obtain ⟨B,a,_⟩ := baseExists d cn
  obtain ⟨tube⟩ := Crosscap.tubeExists B
  obtain ⟨e,m,b⟩ := tube.cylinder ⟨a.e,a.plots⟩
  have := B.closed.1
  have cw : CompactSpace tube.body.X := inferInstanceAs (CompactSpace (B.X × unitInterval))
  obtain ⟨I,Z,k,T,eq,pi,di⟩ := annulusDisk cw ⟨e,m,b⟩
  obtain ⟨C,cm,fc,dc,⟨P⟩⟩ := Cap.cap tube.body cw
  have an : Annuli C.M 1 := by
    rw [cm]
    exact ⟨(Homeomorph.uniqueProd (Fin 1) _).trans e,fun _ => m,fun _ => b⟩
  have hc : Caps C := ⟨fc,dc⟩
  obtain ⟨D,Q,dm,hd,change⟩ := capInStages C P hc I Z T (eq.trans cm.symm) pi
  have disk : Disks D.M 1 := dm.symm ▸ di
  exact ⟨D,Q,hd.1,disk,oneOfConnected D Q hd (diskBoundary disk),
    (modelAlong change).1 (ann P hc an).2⟩

open private pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCap

lemma chartPiece {W Y : Body.{u} 2} {Z : Type u} [TopologicalSpace Z]
    {i : Z → W.X} {P : Plots Z} (hi : openProduct P (charts W.smooth) i)
    {F : W.X ≃ₜ Y.X} (m : ∀ z, matchesAt P (charts Y.smooth) (F ∘ i) z)
    (z : Z) : matchesAt (charts W.smooth) (charts Y.smooth) F (i z) := by
  intro d s p x eq
  by_cases hp : ContinuousAt p x
  · obtain ⟨q,e⟩ := pullLocal hp (hi.1.isOpen_range.mem_nhds (eq.symm ▸ mem_range_self z))
    exact (chartsCongr W.smooth e).symm.trans ((hi.2 _ d s q x rfl).symm.trans
      ((m _ d s q x rfl).trans (chartsCongr Y.smooth (e.fun_comp F))))
  · exact iff_of_false (fun h => hp h.1)
      (fun h => hp (F.isEmbedding.isInducing.continuousAt_iff.mpr h.1))

def point : Disk 0 := ⟨0,by simp⟩

lemma noSphere (z : HandleData.Sphere 0) : False := by
  have h := z.property
  rw [Subsingleton.elim z.val (0 : V 0),norm_zero] at h
  exact zero_ne_one h

lemma rightDisk (p : Disk 2) :
    matchesAt (ambient Subtype.val) (handlePlots 0 2) (fun x => (point,x)) p := by
  intro d s f x _
  constructor
  · rintro ⟨U,o,h,g,c,e⟩
    exact ⟨U,o,h,fun y => ((0 : V 0),g y),contDiffOn_const.prodMk c,
      e.mono fun y hy => Prod.ext rfl hy⟩
  · rintro ⟨U,o,h,g,c,e⟩
    exact ⟨U,o,h,fun y => (g y).2,c.snd,e.mono fun y hy => congrArg Prod.snd hy⟩

lemma zeroSplit {X V Y : Body.{u} 2} {a : Wall 0 2 → X.X} (A : Attachment X Y a)
    (cx : CompactSpace X.X) (cv : CompactSpace V.X) (d : Disks V 1)
    (T : SumAtlas X V) : Unchanged T.body Y := by
  obtain ⟨e,p,_⟩ := d
  let b := (Homeomorph.uniqueProd (Fin 1) (Disk 2)).symm.trans e
  let j := fun x => (point,b.symm x)
  let F := Sum.elim A.old (A.block ∘ j)
  have meet (x y) : A.old x ≠ A.block y := by
    intro h
    obtain ⟨z,_⟩ := (A.meet _ _).mp h
    exact noSphere z.1
  have inj : Function.Injective F := by
    rintro (x|x) (y|y) h
    · exact congrArg Sum.inl (A.oldEmb.injective h)
    · exact (meet _ _ h).elim
    · exact (meet _ _ h.symm).elim
    · exact congrArg Sum.inr (b.symm.injective (congrArg (fun t : Handle 0 2 => t.2) (A.blockEmb.injective h)))
  have sur : Function.Surjective F := by
    intro y
    obtain ⟨x,rfl⟩ := A.quotientMap.surjective y
    cases x with
    | inl z => exact ⟨.inl z,rfl⟩
    | inr z => exact ⟨.inr (b z.2),congrArg A.block
        (Prod.ext (Subsingleton.elim _ _) (b.symm_apply_apply _))⟩
  have co : Continuous F := A.oldEmb.continuous.sumElim
    (A.blockEmb.continuous.comp (continuous_const.prodMk b.symm.continuous))
  have := Y.smooth.topologicalManifold.hausdorff
  let H := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective F ⟨inj,sur⟩) co
  have outside (y) : y ∉ A.rounding.zone := by
    rintro ⟨z,_,_⟩
    exact noSphere z.1.1
  have m : ∀ x, matchesAt (charts T.S) (charts Y.smooth) H x := by
    rintro (x|x)
    · exact chartPiece (W := T.body) (Y := Y) (F := H) T.l
        (fun z => A.original z (outside _) (by rintro ⟨y,_⟩; exact noSphere y.1)) x
    · apply chartPiece (W := T.body) (Y := Y) (F := H) T.r _ x
      intro z k s f w _
      have u := p 0 _ k s (b.symm ∘ f) w rfl
      change _ ↔ charts V.smooth s (b ∘ b.symm ∘ f) w at u
      rw [show b ∘ b.symm ∘ f = f from funext fun _ => b.apply_symm_apply _] at u
      exact u.symm.trans ((rightDisk _ k s (b.symm ∘ f) w rfl).trans
        (A.added _ (outside _) (by rintro ⟨y,_⟩; exact noSphere y.1) k s (j ∘ f) w rfl))
  refine ⟨H,smoothOfMatches H.continuous m,H.symm,smoothOfMatches H.symm.continuous ?_,
    H.symm_apply_apply,H.apply_symm_apply⟩
  intro _ k s f x _
  have step := m _ k s (H.symm ∘ f) x rfl
  rw [show H ∘ H.symm ∘ f = f from funext fun _ => H.apply_symm_apply _] at step
  exact step.symm
def IndexStep (k q : ℕ) : Prop :=
  ∀ {X Y : Body.{u} 2} {a : Wall k q → X.X}, Attachment X Y a →
    CompactSpace Y.X → Capped X → Capped Y

lemma birthStep : IndexStep.{u} 0 2 := by
  rintro X Y a A _ ⟨C,P,rfl,hc,g⟩
  obtain ⟨I,Q,hi,dm,dn,e,me⟩ := sphereCap cappedAnnulus
  have := disksNonempty dm
  obtain ⟨T⟩ := atlasRight C.M I.M
  obtain ⟨D,R,F,hD,hd,left,right⟩ := sumCaps P Q hc hi dn T
  have s : Generated (resultBody R) :=
    Generated.birth g (((Homeomorph.refl _).sumCongr e).trans F) left
      (prodComp (f := ⇑e) (g := F ∘ Sum.inr) ⟨e.isOpenEmbedding,me⟩ right)
  have h : Capped T.body := ⟨D,R,hD,hd,s⟩
  exact h.transport (zeroSplit A C.cm I.cm dm T)

open private negPlot from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
section Fill
variable {W Y N : Body.{u} 2} {B : Closed.{u} 1} {r : ℝ}
abbrev HalfTime' (r : ℝ) := Ico (0:ℝ) r
abbrev Times (r : ℝ) := Ioo (-r) r

lemma liftHalf {i : W.X → Y.X} (hi : IsEmbedding i)
    (mi : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) i x)
    {q : B.X × Times r → Y.X}
    (hq : openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts Y.smooth) q)
    (t : HalfTime' r → Times r) (et : IsEmbedding t)
    (mt : ∀ z, matchesAt (ambient Subtype.val) (ambient Subtype.val) t z)
    (side : ∀ z, q z ∈ range i ↔ z.2 ∈ range t) :
    ∃ f : B.X × HalfTime' r → W.X,
      openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts W.smooth) f ∧
      ∀ z, i (f z) = q (z.1,t z.2) := by
  let k := Prod.map (id : B.X → B.X) t
  choose f hf using fun z : B.X × HalfTime' r => (side (k z)).mpr ⟨z.2,rfl⟩
  have eq : i ∘ f = q ∘ k := funext hf
  have emb := hi.of_comp_iff.mp (show IsEmbedding (i ∘ f) by
    rw [eq]; exact hq.1.isEmbedding.comp (IsEmbedding.id.prodMap et))
  refine ⟨f,⟨⟨emb,?_⟩,?_⟩,hf⟩
  · have ran : range f = i ⁻¹' range q := by
      ext x
      constructor
      · rintro ⟨z,rfl⟩; exact ⟨_,(hf z).symm⟩
      · rintro ⟨⟨a,s⟩,h⟩
        obtain ⟨u,hu⟩ := (side (a,s)).mp ⟨x,h.symm⟩
        change t u = s at hu
        subst s
        exact ⟨(a,u),hi.injective ((hf _).trans h)⟩
    rw [ran]
    exact hq.1.isOpen_range.preimage hi.continuous
  · intro _ d s g x _
    have test := mi _ d s (f ∘ g) x rfl
    rw [← Function.comp_assoc,eq,Function.comp_assoc] at test
    exact (and_congr_right fun _ => mt _ d s (Prod.snd ∘ g) x rfl).trans
      ((hq.2 _ d s (k ∘ g) x rfl).trans test.symm)

/- Cut a signed product into the collars required by the partial capping theorem. -/
set_option maxHeartbeats 1000000 in
lemma fillFromSeam (cw : CompactSpace W.X) (cy : CompactSpace Y.X)
    (cn : CompactSpace N.X) (disk : Disks N 1) (G : Face N B)
    (full : range G.map = boundary N.smooth)
    {i : W.X → Y.X} {j : N.X → Y.X} (hi : IsEmbedding i) (hj : IsEmbedding j)
    (mi : ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) i x)
    (mj : ∀ x, matchesAt (charts N.smooth) (charts Y.smooth) j x)
    (cover : ∀ z, z ∈ range i ∨ z ∈ range j)
    (u : B.X → W.X) (bu : range u ⊆ boundary W.smooth)
    (meet : ∀ x y, i x = j y ↔ ∃ a, u a = x ∧ G.map a = y)
    (edge : boundary Y.smooth = i '' (boundary W.smooth \ range u))
    (hr : 0 < r) (q : B.X × Times r → Y.X)
    (hq : openProduct (pair (charts B.smooth) (ambient Subtype.val)) (charts Y.smooth) q)
    (base : ∀ x, q (x,⟨0,neg_lt_zero.mpr hr,hr⟩) = i (u x))
    (left : ∀ z, q z ∈ range i ↔ z.2.val ≤ 0)
    (right : ∀ z, q z ∈ range j ↔ 0 ≤ z.2.val)
    (clean : ∀ z, q z ∉ boundary Y.smooth) (prev : Capped W) : Capped Y := by
  have si := embeddingOfMatches hi (smoothOfMatches hi.continuous mi) mi
  have sj := embeddingOfMatches hj (smoothOfMatches hj.continuous mj) mj
  have eq : i ∘ u = j ∘ G.map := funext fun x => (meet _ _).mpr ⟨x,rfl,rfl⟩
  have cu : Continuous u := hi.isInducing.continuous_iff.mpr
    (by rw [eq]; exact hj.continuous.comp (CapComparison.faceEmb G).continuous)
  have pu := (paramEmb si).lift (f := u) (by rw [eq]; exact (faceParam G).comp (paramEmb sj)) cu
  have := B.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have cl : IsClopen (Subtype.val ⁻¹' range u : Set (boundary W.smooth)) := by
    refine ⟨(isCompact_range cu).isClosed.preimage continuous_subtype_val,?_⟩
    have e : (Subtype.val ⁻¹' range u : Set (boundary W.smooth)) =
        (i ∘ Subtype.val) ⁻¹' (boundary Y.smooth)ᶜ := by
      ext x
      change x.val ∈ range u ↔ i x.val ∉ boundary Y.smooth
      rw [edge,hi.injective.mem_set_image,mem_sdiff,and_iff_right x.property,not_not]
    rw [e]
    exact (isClosed_intrinsicBoundary Y.smooth).isOpen_compl.preimage
      (hi.continuous.comp continuous_subtype_val)
  obtain ⟨F,hF⟩ := Bands.Stages.unionFace (W := W) (B := B) pu bu cl
  subst u
  let l : HalfTime' r → Times r := fun t =>
    ⟨-t.val,neg_lt_neg t.property.2,(neg_nonpos.mpr t.property.1).trans_lt hr⟩
  let p : HalfTime' r → Times r := fun t =>
    ⟨t.val,(neg_lt_zero.mpr hr).trans_le t.property.1,t.property.2⟩
  have el : IsEmbedding l := IsEmbedding.subtypeVal.of_comp_iff.mp
    ((Homeomorph.neg ℝ).isEmbedding.comp IsEmbedding.subtypeVal)
  have ep : IsEmbedding p := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  obtain ⟨L,ml,leq⟩ := liftHalf (W := W) (Y := Y) (B := B) hi mi hq l el
    (fun _ _ _ f x _ => negPlot Subtype.val f x) (by
      intro z
      rw [left]
      constructor
      · exact fun h => ⟨⟨-z.2.val,neg_nonneg.mpr h,by linarith [z.2.property.1]⟩,
          Subtype.ext (neg_neg _)⟩
      · rintro ⟨s,h⟩; rw [← h]; exact neg_nonpos.mpr s.property.1)
  obtain ⟨R,mr,req⟩ := liftHalf (W := N) (Y := Y) (B := B) hj mj hq p ep
    (fun _ _ _ _ _ _ => Iff.rfl) (by
      intro z
      rw [right]
      constructor
      · exact fun h => ⟨⟨_,h,z.2.property.2⟩,rfl⟩
      · rintro ⟨s,h⟩; rw [← h]; exact s.property.1)
  have lb (x) : L (x,⟨0,le_rfl,hr⟩) = F.map x := by
    apply hi.injective
    rw [leq,← base]
    exact congrArg q (Prod.ext rfl (Subtype.ext neg_zero))
  have rb (x) : R (x,⟨0,le_rfl,hr⟩) = G.map x :=
    hj.injective ((req _).trans ((base x).trans (congrFun eq x)))
  have li (z) : L z ∈ boundary W.smooth ↔ z.2.val = 0 := by
    constructor
    · intro hz
      have mem : L z ∈ range F.map := by
        by_contra h
        exact clean _ (edge.symm.subset ⟨L z,⟨hz,h⟩,leq z⟩)
      obtain ⟨x,hx⟩ := mem
      have e := ml.1.injective ((lb x).trans hx)
      exact (congrArg (fun t : B.X × HalfTime' r => t.2.val) e).symm
    · intro h
      rw [show z = (z.1,⟨0,le_rfl,hr⟩) from Prod.ext rfl (Subtype.ext h),lb]
      exact (F.incl _).property
  have ri (z) : R z ∈ boundary N.smooth ↔ z.2.val = 0 := by
    rw [← full]
    constructor
    · rintro ⟨x,hx⟩
      have e := mr.1.injective ((rb x).trans hx)
      exact (congrArg (fun t : B.X × HalfTime' r => t.2.val) e).symm
    · intro h
      exact ⟨z.1,(rb _).symm.trans (congrArg R (Prod.ext rfl (Subtype.ext h.symm)))⟩
  let I : Input.{u} 1 := ⟨W,N,cw,cn,B,B,F,G,⟨r,hr,L,lb,li,ml⟩,
    ⟨r,hr,R,rb,ri,mr⟩,id,Crosscap.reflDiff _⟩
  have := Y.smooth.topologicalManifold.hausdorff
  have sur : Function.Surjective (Sum.elim i j) := by
    intro z
    rcases cover z with ⟨x,hx⟩|⟨y,hy⟩
    · exact ⟨Sum.inl x,hx⟩
    · exact ⟨Sum.inr y,hy⟩
  let Z : Space I := {
    Y := Y.X
    compact := cy
    hausdorff := inferInstance
    countable := Y.smooth.topologicalManifold.secondCountable
    i := i
    j := j
    left := hi
    right := hj
    meet := meet
    quotient := (hi.continuous.sumElim hj.continuous).isClosedMap.isQuotientMap (hi.continuous.sumElim hj.continuous) sur
    seam := q
    patch := hq.1
    minus := by
      intro z h
      refine Eq.trans ?_ (leq (z.1,⟨-z.2.val,neg_nonneg.mpr h,by linarith [z.2.property.1]⟩)).symm
      exact congrArg q (Prod.ext rfl (Subtype.ext (neg_neg _).symm))
    plus := fun z h => (req (z.1,⟨_,h,z.2.property.2⟩)).symm }
  have pc : PartialCap I Z Y.smooth := ⟨⟨1,disk⟩,full,si,sj,hq,edge⟩
  obtain ⟨D,P,rfl,hD,g⟩ := prev
  obtain ⟨E,Q,em,he,change⟩ := capInStages D P hD I Z Y.smooth rfl pc
  exact ⟨E,Q,em,he,g.change change⟩
end Fill

namespace Maximum
open SmoothHandle SmoothHandle.Gluing HandleBlock MorseData
set_option maxHeartbeats 1000000
variable {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold 2 a M} {f : M → ℝ} {p : M} {ε d : ℝ}
  {L : LocalModel S f p 2 0} {C : Cut L ε}
  (I : SmoothHandle.Input L ε d) (D : SmoothHandle.Stages L ε C)
  (H : Attached L ε D)

lemma off (C : Cut L ε) (x : M) : x ∉ zone L ε C.s := by
  intro h
  have lt := (abs_lt.mp h.2.2).1
  change -C.s < ‖(L.e x).2‖^2 - ε/4 at lt
  rw [Subsingleton.elim (L.e x).2 (0 : V 0),norm_zero] at lt
  linarith [C.small,C.thin]

lemma oldEq (x) : D.W.i (H.step.old x) = D.A.i x :=
  (H.original x (off C _)).1

lemma newEq (x) : D.W.i (H.step.block x) = attach L ε x :=
  H.added x (off C _)

include I in
lemma sourceInside : L.e.source ⊆ C.Y := by
  intro x hx
  apply C.larger
  by_cases h : f x ≤ f p - ε
  · exact Or.inl h
  refine Or.inr ((HandleBlock.range_iff I.pos I.block.fits hx).mpr ⟨?_,?_⟩)
  · rw [Subsingleton.elim (L.e x).2 (0 : V 0),norm_zero]
    linarith [I.pos]
  · linarith [L.form x hx]

include I in
lemma clean (closed : IsBoundaryless S) (y : D.W.body.X) (hy : D.W.i y ∈ L.e.source) :
    y ∉ boundary D.W.body.smooth := by
  intro b
  have m := D.W.face.subset (mem_image_of_mem D.W.i b)
  rw [closed,inter_empty,empty_union] at m
  exact m.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (L.e.open_source.mem_nhds hy) (sourceInside (C := C) I)))

/- At index two the rounding zone is empty. Compactness gives one width around the entire attaching circle. -/
include I in
lemma wholeWindow (C : Cut L ε) : ∃ W : Window C, W.U = univ := by
  let G : Wall 2 0 × ℝ → HandleBlock.Space 2 0 :=
    fun z => scale ε ((1+z.2) • z.1.1.val,z.1.2.val)
  have cg : Continuous G := (scaleSmooth I.pos).continuous.comp (by fun_prop)
  have : CompactSpace (HandleData.Sphere 2) :=
    isCompact_iff_compactSpace.mp (by simpa [Metric.sphere] using! isCompact_sphere (0 : V 2) 1)
  have := diskCompact 0
  have sub : (univ : Set (Wall 2 0)) ×ˢ ({0} : Set ℝ) ⊆ G ⁻¹' L.e.target := by
    rintro ⟨z,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t
    change scale ε ((1+0:ℝ) • z.1.val,z.2.val) ∈ L.e.target
    rw [add_zero,one_smul]
    exact I.block.fits (inside I.pos (wall z))
  obtain ⟨A,B,_,op,ha,hb,fit⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (L.e.open_target.preimage cg) sub
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (op.mem_nhds (hb (mem_singleton 0)))
  refine ⟨⟨univ,min r (1/2),isOpen_univ,by positivity,min_lt_of_right_lt (by norm_num),
    ?_,?_,fun _ _ _ _ h => off C _ (supportSub C h)⟩,rfl⟩
  · intro z _
    rw [Subsingleton.elim z.2.val (0 : V 0),norm_zero]
    exact zero_lt_one
  · intro z hz t ht
    change (z,t) ∈ G ⁻¹' L.e.target
    exact @fit (z,t) (show (z,t) ∈ A ×ˢ B from ⟨ha hz,br (by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]; exact (lt_min_iff.mp ht).1)⟩)

lemma oldTest (x) :
    matchesAt (charts D.A.body.smooth) (charts D.W.body.smooth) H.step.old x := by
  intro k s g z _
  have eq : D.W.i ∘ H.step.old ∘ g = D.A.i ∘ g := funext fun _ => oldEq D H _
  rw [D.W.induced _ k s _ z rfl,eq]
  exact D.A.induced _ k s g z rfl

include I in
lemma edges (closed : IsBoundaryless S) :
    boundary D.W.body.smooth =
      H.step.old '' (boundary D.A.body.smooth \ range H.foot) := by
  let U := (range H.foot)ᶜ
  have := D.W.body.smooth.topologicalManifold.hausdorff
  have c : IsClosed (range H.step.block) := by
    have := diskCompact 2
    have := diskCompact 0
    exact (isCompact_range H.step.blockEmb.continuous).isClosed
  have eq : H.step.old '' U = (range H.step.block)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨z,hz⟩
      obtain ⟨w,hw,_⟩ := (H.step.meet _ _).mp hz.symm
      exact hx ⟨w,hw⟩
    · intro hy
      obtain ⟨x,hx⟩ := H.step.quotientMap.surjective y
      cases x with
      | inr z => exact (hy ⟨z,hx⟩).elim
      | inl x =>
        change H.step.old x = y at hx
        refine ⟨x,?_,hx⟩
        rintro ⟨w,rfl⟩
        exact hy ⟨wall w,((H.step.meet _ _).mpr ⟨w,rfl,rfl⟩).symm.trans hx⟩
  have o : IsOpen (H.step.old '' U) := eq.symm ▸ c.isOpen_compl
  have ou : IsOpen U := by
    simpa only [H.step.oldEmb.injective.preimage_image] using o.preimage H.step.oldEmb.continuous
  have test := fun x (hx : x ∈ U) => SingleCollar.open_boundary
    (W := D.A.body) (Y := D.W.body) H.step.oldEmb ou o (fun z _ => oldTest D H z) hx
  ext y
  constructor
  · intro hy
    have out : y ∈ H.step.old '' U := by
      rw [eq]
      rintro ⟨z,rfl⟩
      exact clean I D closed _ (by rw [newEq]; exact member I.pos I.block.fits _) hy
    obtain ⟨x,hx,rfl⟩ := out
    exact ⟨x,⟨(test x hx).mp hy,hx⟩,rfl⟩
  · rintro ⟨x,⟨hx,hu⟩,rfl⟩
    exact (test _ hu).mpr hx

variable {B : Closed.{u} 1} {N : Body.{u} 2}

def dir (a : Base B) (x : B.X) : Wall 2 0 := (a.e.symm x,point)

lemma dirSur (a : Base B) : Function.Surjective (dir a) := by
  intro z
  exact ⟨a.e z.1,Prod.ext (a.e.symm_apply_apply _) (Subsingleton.elim _ _)⟩

def fromDisk (b : Ball N) (y : N.X) : Handle 2 0 := (b.e.symm y,point)

lemma diskSur (b : Ball N) : Function.Surjective (fromDisk b) := by
  intro z
  exact ⟨b.e z.1,Prod.ext (b.e.symm_apply_apply _) (Subsingleton.elim _ _)⟩

lemma diskEmb (b : Ball N) : IsEmbedding (fromDisk b) := by
  have h : Continuous (fromDisk b) := b.e.symm.continuous.prodMk continuous_const
  exact IsEmbedding.of_comp h continuous_fst b.e.symm.isEmbedding

include I in
lemma diskTest (b : Ball N) (y) : matchesAt (charts N.smooth) (charts D.W.body.smooth)
    (H.step.block ∘ fromDisk b) y := by
  intro k s g z _
  have e := b.plots _ k s (b.e.symm ∘ g) z rfl
  rw [show b.e ∘ b.e.symm ∘ g = g from funext fun _ => b.e.apply_symm_apply _] at e
  have aux : ambient Subtype.val s (b.e.symm ∘ g) z ↔ ambient (incl ∘ fromDisk b) s g z := by
    constructor
    · rintro ⟨U,o,h,G,c,m⟩
      exact ⟨U,o,h,fun w => (G w,(0 : V 0)),c.prodMk contDiffOn_const,
        m.mono fun _ he => Prod.ext he rfl⟩
    · rintro ⟨U,o,h,G,c,m⟩
      exact ⟨U,o,h,fun w => (G w).1,c.fst,m.mono fun _ he => congrArg Prod.fst he⟩
  have eq : D.W.i ∘ (H.step.block ∘ fromDisk b) ∘ g =
      attach L ε ∘ fromDisk b ∘ g := funext fun _ => newEq D H _
  rw [D.W.induced _ k s _ z rfl,eq]
  exact e.symm.trans (aux.trans (blockTest I))

def labels (a : Base B) (W : Window C) (hu : W.U = univ) : B.X ≃ₜ W.U where
  toFun x := ⟨dir a x,hu.symm ▸ mem_univ _⟩
  invFun z := a.e z.val.1
  left_inv x := a.e.apply_symm_apply x
  right_inv z := Subtype.ext (Prod.ext (a.e.symm_apply_apply z.val.1) (Subsingleton.elim _ _))
  continuous_toFun := (a.e.symm.continuous.prodMk continuous_const).subtype_mk _
  continuous_invFun := a.e.continuous.comp continuous_subtype_val.fst

lemma timesTest (a : Base B) (W : Window C) (hu : W.U = univ) :
    openProduct (pair (charts B.smooth) (ambient Subtype.val)) (ambient bandIncl)
      (Prod.map (labels a W hu) (id : Times W.r → _)) := by
  refine ⟨(labels a W hu).isOpenEmbedding.prodMap IsOpenEmbedding.id,?_⟩
  intro _ k s g z _
  refine (and_congr_left' (a.test _ k s (Prod.fst ∘ g) z rfl)).trans ?_
  constructor
  · rintro ⟨⟨U,o,h,G,c,m⟩,V',o',h',F,d',m'⟩
    refine ⟨U ∩ V',o.inter o',⟨h,h'⟩,fun w => (G w,(0 : V 0),F w),
      (c.mono inter_subset_left).prodMk (contDiffOn_const.prodMk (d'.mono inter_subset_right)),?_⟩
    exact (m.and m').mono fun _ e => Prod.ext e.1 (Prod.ext rfl e.2)
  · rintro ⟨U,o,h,G,c,m⟩
    exact ⟨⟨U,o,h,fun w => (G w).1,c.fst,m.mono fun _ he => congrArg Prod.fst he⟩,
      ⟨U,o,h,fun w => (G w).2.2,c.snd.snd,m.mono fun _ he =>
        congrArg (fun w : Rad 2 0 => w.2.2) he⟩⟩

/- The maximum is a genuine disk filling. Reverse radial time so the old piece lies on the negative side of the seam. -/
include I H in
lemma fill (closed : IsBoundaryless S) (cy : CompactSpace D.W.body.X)
    (prev : Capped D.A.body) : Capped D.W.body := by
  obtain ⟨N,cn,dn,⟨b⟩⟩ := ballExists.{u}
  obtain ⟨B,a,G,hG⟩ := baseExists b cn
  have full : range G.map = boundary N.smooth := by
    refine Set.Subset.antisymm (by rintro _ ⟨x,rfl⟩; exact (G.incl x).property) ?_
    intro y hy
    obtain ⟨z,rfl⟩ := b.e.surjective y
    exact ⟨_,hG ⟨z.val,(b.edge z).mp hy⟩⟩
  have cw : CompactSpace D.A.body.X := by
    obtain ⟨E,_,h,_⟩ := prev
    rw [← h]
    exact E.cm
  let j := H.step.block ∘ fromDisk b
  let u := H.foot ∘ dir a
  have ur : range u = range H.foot := by
    rw [show u = _ from rfl,range_comp,(dirSur a).range_eq,image_univ]
  have joint (x) : fromDisk b (G.map x) = wall (dir a x) := by
    obtain ⟨z,rfl⟩ := a.e.surjective x
    simp [fromDisk,hG,dir,wall,unitPt]
  have meet (x y) : H.step.old x = j y ↔ ∃ z, u z = x ∧ G.map z = y := by
    rw [show j y = H.step.block (fromDisk b y) from rfl,H.step.meet]
    constructor
    · rintro ⟨w,rfl,hw⟩
      obtain ⟨z,rfl⟩ := dirSur a w
      exact ⟨z,rfl,(diskEmb b).injective ((joint z).trans hw)⟩
    · rintro ⟨z,rfl,rfl⟩
      exact ⟨dir a z,rfl,(joint z).symm⟩
  have cov (y) : y ∈ range H.step.old ∨ y ∈ range j := by
    obtain ⟨x,rfl⟩ := H.step.quotientMap.surjective y
    cases x with
    | inl x => exact Or.inl ⟨x,rfl⟩
    | inr x =>
      obtain ⟨z,rfl⟩ := diskSur b x
      exact Or.inr ⟨z,rfl⟩
  obtain ⟨W,hw⟩ := wholeWindow I C
  obtain ⟨g,hg,eg⟩ := bandChart I W (dom D.W) (-1) (.inr rfl) (Ioo (-W.r) W.r)
    (fun _ h => abs_lt.mpr h) (by
      intro w h t ht
      have mem : Gluing.ray L ε w t ∈ C.Y :=
        sourceInside (C := C) I (L.e.map_target (W.fits w h t ht))
      change _ ∈ range D.W.i ↔ _
      rw [D.W.image,neg_one_mul]
      exact iff_of_true mem (abs_lt.mp (by rw [abs_neg]; exact ht)))
  let q := g ∘ Prod.map (labels a W hw) (id : Times W.r → _)
  have eq (z : B.X × Times W.r) : D.W.i (q z) = Gluing.ray L ε (dir a z.1) (-z.2.val) := by
    simpa only [neg_one_mul,id_eq] using! eg (labels a W hw z.1,z.2)
  have near (z : B.X × Times W.r) : |-z.2.val| < W.r := by
    rw [abs_neg]; exact abs_lt.mpr z.2.property
  refine fillFromSeam (W := D.A.body) (Y := D.W.body) cw cy cn dn G full H.step.oldEmb
    (H.step.blockEmb.comp (diskEmb b)) (oldTest D H) (diskTest I D H b) cov u
    (by rw [ur]; exact H.step.foot.2.1) meet (by rw [ur]; exact edges I D H closed)
    W.pos q (Crosscap.prodComp (timesTest a W hw) hg) ?_ ?_ ?_ ?_ prev
  · intro x
    apply D.W.emb.injective
    rw [eq,oldEq]
    change Gluing.ray L ε (dir a x) (-0) = D.A.i (H.foot (dir a x))
    rw [neg_zero,rayZero,H.wallMap]
  · intro z
    have h := (raySides I W (dir a z.1) (hw.symm ▸ mem_univ _) _ (near z)).1
    rw [← eq,← D.A.image,neg_nonneg] at h
    rw [← h,← show D.W.i ∘ H.step.old = D.A.i from funext (oldEq D H),range_comp,
      D.W.emb.injective.mem_set_image]
  · intro z
    have h := (raySides I W (dir a z.1) (hw.symm ▸ mem_univ _) _ (near z)).2
    rw [← eq,neg_nonpos] at h
    have ran : range j = range H.step.block := by
      unfold j
      rw [range_comp,(diskSur b).range_eq,image_univ]
    rw [ran,← h,← show D.W.i ∘ H.step.block = attach L ε from funext (newEq D H),range_comp,
      D.W.emb.injective.mem_set_image]
  · intro z
    apply clean I D closed
    rw [eq]
    exact L.e.map_target (W.fits _ (hw.symm ▸ mem_univ _) _ (near z))

end Maximum

open Filter MorseData MorseFilter SmoothHandle Decomposition
set_option maxHeartbeats 700000

lemma criticalStep {k q : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : Manifold 2 a M} {f : M → ℝ} {p : M} {ε d : ℝ}
    {L : HandleBlock.LocalModel S f p k q} {C : Cut L ε}
    (I : SmoothHandle.Input L ε d) (T : SmoothHandle.Stages L ε C)
    (H : Attached L ε T) (closed : IsBoundaryless S) (cy : CompactSpace T.W.body.X)
    (prev : Capped T.A.body) : Capped T.W.body := by
  have dim := I.dim
  have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases this with rfl | rfl | rfl
  · have : q = 2 := by omega
    subst q
    exact birthStep H.step cy prev
  · have : q = 1 := by omega
    subst q
    exact prev.band cy H.step
  · have : q = 0 := by omega
    subst q
    exact Maximum.fill I T H closed cy prev

section
variable {a : ModelKind} {M : Type u} [TopologicalSpace M] [CompactSpace M]
  {S : Manifold 2 a M} {f : M → ℝ} {l b : ℝ}

lemma regularStep (closed : IsBoundaryless S) (hf : IsSmoothReal S f)
    (lt : l < b) (free : ∀ x ∈ slab f l b, ¬ IsCritical S f x)
    (D : Domain S (sublevel f l)) (E : Domain S (sublevel f b))
    (h : Capped D.body) : Capped E.body := by
  obtain ⟨e,_,he⟩ := (RegularSlab.interior S f l b (by rw [closed]; simp) lt hf
    (isClosed_Icc.preimage (HandleBlock.scalarCont hf)).isCompact free).2
    (by rw [closed]; simp) univ isOpen_univ (subset_univ _)
  obtain ⟨g,hg,_⟩ := renameStage D E e he
  exact h.transport ⟨g,hg⟩

/- Induct through the finite Morse filtration. The current regular level may precede the next recorded slab because the handle chart can require a smaller radius. -/
lemma cappedFiltration
    (closed : IsBoundaryless S) (hm : IsMorse S f)
    {L : List (M × ℕ)} {bound : M → ℝ} (st : Steps S f bound b l L)
    (E : Domain S (sublevel f b)) {t : ℝ} (D : Domain S (sublevel f t))
    (h : Capped D.body) (tl : t ≤ l)
    (gap : ∀ x ∈ slab f t l, ¬ IsCritical S f x) : Capped E.body := by
  have cf := HandleBlock.scalarCont hm.1
  induction st generalizing t with
  | finish lt _ _ free =>
    apply regularStep closed hm.1 (tl.trans_lt lt) _ D E h
    intro x hx
    exact (le_total (f x) _).elim (fun a => gap x ⟨hx.1,a⟩) (fun a => free x ⟨a,hx.2⟩)
  | @next l p k r tail pos _ gl ub _ _ free crit idx only _ ih =>
    have cp : IsCompact (slab f (f p - r) (f p + r)) := (isClosed_Icc.preimage cf).isCompact
    have reg : ∀ x ∈ slab f (f p - r) (f p + r),
        x ∉ boundary S ∧ (IsCritical S f x → x = p) :=
      fun x hx => ⟨by rw [closed]; simp,only x hx⟩
    obtain ⟨q,dim,model,ev⟩ := HandleBlock.construct S f p r hm.1 (hm.2 p crit) idx pos cp reg
    obtain ⟨ε,ep,er,block,shell,seam,field,_,_⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioi 0) ev).exists
    change 0 < ε at ep
    have I : SmoothHandle.Input model ε r := ⟨dim,hm.1,ep,er,cp,reg,block,shell,seam,field⟩
    obtain ⟨C,T,H,_,F,hF,_⟩ := SmoothHandle.construct model ε r I
    have before : Capped T.A.body := by
      apply regularStep closed hm.1 (by linarith) _ D T.A h
      intro x hx bad
      have lo : f p - r ≤ f x := by
        by_contra! small
        rcases le_total (f x) l with left|right
        · exact gap x ⟨hx.1,left⟩ bad
        · exact free x ⟨right,small.le⟩ bad
      have eq := only x ⟨lo,hx.2.trans (by linarith)⟩ bad
      rw [eq] at hx
      linarith [show f p ≤ f p - ε from hx.2]
    have comp : CompactSpace T.W.body.X := by
      have : CompactSpace (sublevel f (f p + ε)) :=
        isCompact_iff_compactSpace.mp (isClosed_Iic.preimage cf).isCompact
      obtain ⟨j,rfl⟩ := CapComparison.homeo hF
      exact ((coord T.T).symm.trans j.symm).compactSpace
    have after := criticalStep I T H closed comp before
    apply ih T.T (after.transport ⟨F,hF⟩) (by linarith)
    intro x hx bad
    have eq := only x ⟨le_trans (by linarith) hx.1,hx.2⟩ bad
    rw [eq] at hx
    linarith [show f p + ε ≤ f p from hx.1]
end

theorem decomposition :
    decompositionType.{u} := by
  intro W _
  have := W.closed.1
  obtain ⟨_,dense,separate⟩ := Differential.morseGeneric W.smooth W.closed.2
  let := Separation.scalarSmoothTopology W.smooth
  let zero : MorseOpen.Functions W.smooth := ⟨fun _ => 0,scalarContDiff_const _ _ _⟩
  obtain ⟨f,_,mf⟩ := mem_closure_iff_nhds.mp (dense zero) univ univ_mem
  obtain ⟨g,_,mg,injective,_⟩ := (separate f mf).2 univ univ_mem
  obtain ⟨l,b,lower,upper,_,fil⟩ := closedFiltration W g.val mg ⟨(separate g mg).1,injective⟩
  obtain ⟨L,_,_,st⟩ := fil.2.2 (fun _ => 1) (fun _ _ => one_pos)
  obtain ⟨D⟩ : Nonempty (Domain W.smooth (sublevel g.val l)) := by
    rw [lower]
    exact Domains.domain (by simp) (by simp)
  have start : Capped D.body := Capped.start ⟨fun x =>
    Set.notMem_empty _ (lower.subset (D.image.subset (mem_range_self x)))⟩
  let E : Domain W.smooth (sublevel g.val b) :=
    ⟨W.toBody,id,IsEmbedding.id,by rw [range_id,upper],fun _ _ _ _ _ _ => Iff.rfl,
      by rw [upper]; simp⟩
  have last := cappedFiltration W.closed.2 mg st E D start le_rfl
    (fun x hx => False.elim (Set.notMem_empty x (lower.subset hx.2)))
  exact last.finish W.closed.2

end JointTopology.SurfaceSum
