import Mathlib.Data.List.FinRange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import Mathlib.Data.List.Forall2
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderUpper
import Mathlib.Topology.Connected.Clopen
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCompressOld
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCompressCollar

/-! Factoring the upper layer in the reordering of TOP02-6.10.

First cut a batch at its chronological first handle, absorbing the starting
diffeomorphism. To make an arbitrary label first, localize each rounding
and exchange adjacent attachments using smooth charts on the same quotient.
The final regular extension stays in place. The last section constructs
the required localization using the two compatible collar motions.
-/

noncomputable section
open private diskCompact compactSphere from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCompressCollar
open JointTopology.CollarMotion (leftOutgoing faceInj faceEmbedding smoothPlot facePlots
  insertedRim compactComplement)

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M A D : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem closedFoot (a : Framing L k q) : IsClosed (range a.a) := by
  let := L.smooth.topologicalManifold.hausdorff
  let := diskCompact q
  let := compactSphere k
  exact (isCompact_range a.emb.continuous).isClosed

theorem offFoot {a : Framing L k q} (R : Replacement a M)
    (x : SurgeryData.complement a) : R.keep x ∉ range R.insert ↔ x.val ∉ range a.a := by
  rw [not_iff_not]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (R.meet x p).mp hp.symm
    exact ⟨_,hz.symm⟩
  · rintro ⟨p,hp⟩
    have e : ‖p.2.val‖ = 1 :=
      le_antisymm p.2.property (le_of_not_gt fun h => x.property ⟨p,h,hp⟩)
    let z : Rim k q := (p.1,⟨p.2.val,e⟩)
    exact ⟨_,((R.meet x _).mpr ⟨z,hp.symm,rfl⟩).symm⟩

abbrev patchPlots (D : Closed.{u} d) (U : Set D.X) : Plots U :=
  fun s f x => charts D.smooth s (Subtype.val ∘ f) x
/-- Push a full framing, including its boundary, through a smooth open patch. -/
def pushFraming (b : Framing M k q) {U : Set M.X} {l : U → D.X}
    (hl : openProduct (patchPlots M U) (charts D.smooth) l)
    (h : range b.a ⊆ U) : Framing D k q where
  dim := b.dim
  a := l ∘ fun t => ⟨b.a t,h (mem_range_self t)⟩
  emb := hl.1.isEmbedding.comp (IsEmbedding.subtypeVal.of_comp_iff.mp b.emb)
  smooth := by
    intro t n s p x hx
    let g : Wall k q → U := fun z => ⟨b.a z,h (mem_range_self _)⟩
    exact (b.smooth t n s p x hx).trans (hl.2 _ n s (g ∘ p) x rfl)

/-- The old open part of the replacement is a smooth patch. -/
def oldOpen {a : Framing L k q} (R : Replacement a M) : PatchMap L M := by
  let U := (range a.a)ᶜ
  let g : U → SurgeryData.complement a := fun x => ⟨x.val,by
    rintro ⟨z,_,hz⟩
    exact x.property ⟨z,hz⟩⟩
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  refine ⟨U,(closedFoot a).isOpen_compl,R.keep ∘ g,⟨R.kept.comp hg,?_⟩,?_⟩
  · have hr : range (R.keep ∘ g) = (range R.insert)ᶜ := by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact (offFoot R (g y)).mpr y.property
      · intro hx
        obtain ⟨v,hv⟩ := R.quotientMap.surjective x
        cases v with
        | inr p => exact False.elim (hx ⟨p,hv⟩)
        | inl p =>
          change R.keep p = x at hv
          subst x
          exact ⟨⟨p.val,(offFoot R p).mp hx⟩,rfl⟩
    rw [hr]
    let := M.smooth.topologicalManifold.hausdorff
    let := diskCompact k
    let := compactSphere q
    exact (isCompact_range R.inserted.continuous).isClosed.isOpen_compl
  · intro z n s p x hx
    exact R.keepSmooth _ n s (g ∘ p) x rfl

theorem oldCoords {a : Framing L k q} (S : Step F G a)
    (x : (oldOpen S.endMap).src) :
    G.map ((oldOpen S.endMap).map x) = S.glue.old (F.map x.val) := by
  exact S.oldEnd ⟨x.val,by
    rintro ⟨t,_,ht⟩
    exact x.property ⟨t,ht⟩⟩

section Separation
variable {C : Cobordism A L} {a : Framing L k q}

theorem incomingSeparate (C : Cobordism A L) (x : A.X) (y : L.X) :
    C.incoming.map x ≠ C.outgoing.map y := fun h =>
  Set.disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext h.symm⟩

theorem awayPoint (S : Step F G a) {x : W.X} (hx : x ∈ boundary W.smooth)
    (hn : x ∉ range F.map) : S.glue.old x ∉ closure S.glue.rounding.zone := by
  let R := S.glue.rounding
  let := Y.smooth.topologicalManifold.hausdorff
  let := compactSphere k
  let := compactSphere q
  let := diskCompact k
  let := diskCompact q
  let B := Rim k q × Icc (0:ℝ) R.support × Icc (-R.support) R.support
  let l : B → Rim k q × leftHalf R.radius := fun p =>
    (p.1,⟨(p.2.1.val,p.2.2.val),⟨by
      rw [abs_of_nonneg p.2.1.property.1]
      exact p.2.1.property.2.trans_lt R.small,
      (abs_le.mpr p.2.2.property).trans_lt R.small⟩,p.2.1.property.1⟩)
  let j := S.glue.old ∘ R.left ∘ l
  have hc : Continuous l := by unfold l; fun_prop
  have hj : IsClosed (range j) := (isCompact_range (S.glue.oldEmb.continuous.comp
    (R.leftProduct.1.continuous.comp hc))).isClosed
  have sub : R.zone ⊆ range j ∪ range S.glue.block := by
    rintro _ ⟨p,hp,rfl⟩
    let t := R.change.symm p.2
    change t.val ∈ square R.support at hp
    by_cases h : 0 ≤ t.val.1
    · let b : B := (p.1,⟨t.val.1,h,(le_abs_self _).trans hp.1.le⟩,
        ⟨t.val.2,abs_le.mp hp.2.le⟩)
      refine .inl ⟨b,?_⟩
      change S.glue.old (R.left (l b)) = _
      rw [R.oldChart]
      change R.chart (p.1,R.change (R.change.symm p.2)) = R.chart p
      rw [Homeomorph.apply_symm_apply]
    · let b : Rim k q × quadrant R.radius :=
        (p.1,⟨t.val,t.property.1,le_of_not_ge h,t.property.2.resolve_left h⟩)
      refine .inr ⟨R.right b,?_⟩
      rw [R.blockChart]
      change R.chart (p.1,R.change (R.change.symm p.2)) = R.chart p
      rw [Homeomorph.apply_symm_apply]
  have hcl := closure_minimal sub (hj.union (isCompact_range S.glue.blockEmb.continuous).isClosed)
  intro h
  rcases hcl h with ⟨b,hb⟩|⟨z,hz⟩
  · have he : R.left (l b) = x := S.glue.oldEmb.injective hb
    exact hn (he ▸ leftOutgoing S (l b) (he.symm ▸ hx))
  · obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp hz.symm
    exact hn ⟨_,hw⟩

theorem awayIncoming (S : Step C.outgoing G a) :
    Disjoint (closure S.glue.rounding.zone) (range (S.glue.old ∘ C.incoming.map)) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨x,rfl⟩
  exact awayPoint S (C.incoming.incl x).property
    (by rintro ⟨y,hy⟩; exact incomingSeparate C x y hy.symm) h
end Separation
open SmoothManifolds

/-- The initial reparametrization of a batch induces a genuine smooth
equivalence on the two marked levels, with arbitrary boundary charts. -/
theorem startPatch (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (hr : range G.map = range (f ∘ F.map)) :
    ∃ e : L.X → M.X, openProduct (charts L.smooth) (charts M.smooth) e ∧
      Function.Surjective e ∧ G.map ∘ e = f ∘ F.map := by
  obtain ⟨hs,g,hg,hl,hu⟩ := hf
  have eq : ∀ x, ∃ y, G.map y = f (F.map x) :=
    fun x => show f (F.map x) ∈ range G.map by rw [hr]; exact mem_range_self x
  choose e he using eq
  have c : Continuous f := continuous_iff_continuousAt.mpr fun x => (hs x).1
  have ce : Continuous e := (faceEmbedding G).continuous_iff.mpr
    (by rw [show G.map ∘ e = f ∘ F.map from funext he]
        exact c.comp (faceEmbedding F).continuous)
  have ie : Function.Injective e := fun x y h => faceInj F
    (hl.injective ((he x).symm.trans ((congrArg G.map h).trans (he y))))
  have se : Function.Surjective e := by
    intro y
    obtain ⟨x,hx⟩ := (show G.map y ∈ range (f ∘ F.map) by rw [← hr]; exact mem_range_self y)
    exact ⟨x,faceInj G ((he x).trans hx)⟩
  let := L.closed.1
  let := M.smooth.topologicalManifold.hausdorff
  refine ⟨e,⟨⟨(ce.isClosedEmbedding ie).isEmbedding,by rw [se.range_eq]; exact isOpen_univ⟩,
    ?_⟩,se,funext he⟩
  intro z l s p x hx
  rw [facePlots F _ l s p x rfl,facePlots G _ l s (e ∘ p) x rfl,
    ← Function.comp_assoc G.map,show G.map ∘ e = f ∘ F.map from funext he]
  constructor
  · exact smoothPlot (A := W) (B := Y) hs
  · intro h
    have h' := smoothPlot (A := Y) (B := W) hg h
    rwa [← Function.comp_assoc g,← Function.comp_assoc g,hl.id,Function.id_comp] at h'


theorem rebaseQuotient {X Y Z T : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace T] {i : Y → T} {j : Z → T}
    (h : IsQuotientMap (Sum.elim i j)) {e : X → Y} (he : IsEmbedding e)
    (hs : Function.Surjective e) : IsQuotientMap (Sum.elim (i ∘ e) j) := by
  let u := (isHomeomorph_iff_isEmbedding_surjective.mpr ⟨he,hs⟩).homeomorph e
  let v := u.sumCongr (Homeomorph.refl Z)
  rw [show Sum.elim (i ∘ e) j = Sum.elim i j ∘ v by funext p; cases p <;> rfl]
  exact h.comp v.isQuotientMap

section Start
variable {X : Body.{u} (d+1)} {N : Closed.{u} d} {J : Face X N}
  {a : Framing L k q} {b : Framing M k q}

theorem pullReplacement (S : Step G J b)
    {e : L.X → M.X} (he : openProduct (charts L.smooth) (charts M.smooth) e)
    (hs : Function.Surjective e) (eq : e ∘ a.a = b.a) :
    ∃ R : Replacement a N, R.insert = S.endMap.insert ∧
      ∀ x, J.map (R.keep x) = S.glue.old (G.map (e x.val)) := by
  let T := S.endMap
  have iffC (x : L.X) : e x ∈ SurgeryData.complement b ↔ x ∈ SurgeryData.complement a := by
    unfold SurgeryData.complement
    rw [← eq]
    simp only [mem_compl_iff,mem_image,Function.comp_apply,he.1.injective.eq_iff]
  let g : SurgeryData.complement a → SurgeryData.complement b :=
    fun x => ⟨e x.val,(iffC _).mpr x.property⟩
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.of_comp_iff.mp
    (he.1.isEmbedding.comp IsEmbedding.subtypeVal)
  have sg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hs y.val
    exact ⟨⟨x,(iffC x).mp (hx.symm ▸ y.property)⟩,Subtype.ext hx⟩
  have hr : range (T.keep ∘ g) = range T.keep := by rw [range_comp,sg.range_eq,image_univ]
  refine ⟨⟨T.keep ∘ g,T.insert,T.kept.comp hg,T.inserted,?_,T.insertSmooth,?_,
    rebaseQuotient T.quotientMap hg sg,T.width,T.pos,T.seam,T.product,T.center,?_⟩,rfl,
    fun x => S.oldEnd (g x)⟩
  · intro z n s p x hx
    exact (he.2 _ n s (Subtype.val ∘ p) x rfl).trans (T.keepSmooth _ n s (g ∘ p) x rfl)
  · intro x y
    rw [Function.comp_apply,T.meet]
    simp only [g,← eq,Function.comp_apply,he.1.injective.eq_iff]
  · intro p
    rw [hr]
    exact T.sides p

theorem diffeoPlots (hf : IsDiffeomorphism W.smooth Y.smooth f) (x : W.X) :
    matchesAt (charts W.smooth) (charts Y.smooth) f x := by
  obtain ⟨hs,g,hg,hl,_⟩ := hf
  intro l s p z hz
  constructor
  · exact smoothPlot (A := W) (B := Y) hs
  · intro h
    have h' := smoothPlot (A := Y) (B := W) hg h
    rwa [← Function.comp_assoc g,hl.id,Function.id_comp] at h'

theorem pullProduct {T : Type*} [TopologicalSpace T] {p : Plots T} {l : T → Y.X}
    (hl : openProduct p (charts Y.smooth) l)
    (e : Y.X ≃ₜ W.X) (he : IsDiffeomorphism Y.smooth W.smooth e) :
    openProduct p (charts W.smooth) (e ∘ l) := by
  refine ⟨e.isOpenEmbedding.comp hl.1,?_⟩
  intro z n s r x hx
  exact (hl.2 z n s r x hx).trans (diffeoPlots (W := Y) (Y := W) he _ n s (l ∘ r) x rfl)

open SmoothManifolds.AtlasData SmoothManifolds.MapData SmoothManifolds.BoundaryData in
theorem pullAttachment (P : Attachment Y X (G.map ∘ b.a))
    (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (eq : G.map ∘ b.a = f ∘ F.map ∘ a.a) :
    ∃ Q : Attachment W X (F.map ∘ a.a), Q.old = P.old ∘ f ∧
      Q.block = P.block ∧ Q.rounding.zone = P.rounding.zone ∧
      ∀ p, f (Q.rounding.left p) ∈ range P.rounding.left := by
  have hplots := diffeoPlots (W := W) (Y := Y) hf
  obtain ⟨hs,g,hg,hl,hr⟩ := hf
  let e : Y.X ≃ₜ W.X := ⟨⟨g,f,hr,hl⟩,continuous_iff_continuousAt.mpr fun z => (hg z).1,
    continuous_iff_continuousAt.mpr fun z => (hs z).1⟩
  have he : IsDiffeomorphism Y.smooth W.smooth e := ⟨hg,f,hs,hr,hl⟩
  let di : SmoothManifolds.Diffeomorph Y.smooth.smoothStructure.val W.smooth.smoothStructure.val :=
    ⟨e.toEquiv,hg,hs⟩
  have meet (x z) : P.old (f x) = P.block z ↔ ∃ w, (F.map ∘ a.a) w = x ∧ wall w = z := by
    rw [P.meet,eq]
    simp only [Function.comp_apply,hl.injective.eq_iff]
  let Q : Pushout W X (F.map ∘ a.a) :=
    ⟨P.old ∘ f,P.block,P.oldEmb.comp e.symm.isEmbedding,P.blockEmb,meet,
      rebaseQuotient P.quotientMap e.symm.isEmbedding e.symm.surjective⟩
  let R := P.rounding
  let R' : Rounding Q := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := R.chart
    product := R.product
    left := e ∘ R.left
    right := R.right
    leftProduct := pullProduct (W := W) (Y := Y) R.leftProduct e he
    rightProduct := R.rightProduct
    leftFace := fun p => (diffeomorph_boundary_iff Y.smooth W.smooth di (R.left p)).trans
      (R.leftFace p)
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => (congrArg P.old (hr (R.left p))).trans (R.oldChart p)
    blockChart := R.blockChart }
  have foot : framed W (F.map ∘ a.a) := by
    refine ⟨a.dim,?_,(faceEmbedding F).comp a.emb,?_⟩
    · rintro _ ⟨w,rfl⟩
      exact (F.incl _).property
    · intro z n s r x hx
      exact (a.smooth z n s r x hx).trans (facePlots F _ n s (a.a ∘ r) x rfl)
  refine ⟨⟨Q,foot,R',?_,P.added,?_⟩,rfl,rfl,rfl,fun p => ⟨p,(hr (R.left p)).symm⟩⟩
  · intro x hx hn n s p z hz
    have h : f x ∉ range (G.map ∘ b.a) := by
      rw [eq]
      rintro ⟨w,hw⟩
      exact hn ⟨w,hl.injective hw⟩
    exact (hplots x n s p z hz).trans (P.original _ hx h n s (f ∘ p) z (congrArg f hz))
  · intro z hz
    have h : P.old ((G.map ∘ b.a) z) ∉ R.zone := by rw [congrFun eq z]; exact hz
    obtain ⟨U,r,oU,zu,pos,sub,j,l,t,hj,hl',ht,zero,side⟩ := P.glue z h
    refine ⟨U,r,oU,zu,pos,sub,j,e ∘ l,t,hj,pullProduct (W := W) (Y := Y) hl' e he,ht,?_,?_⟩
    · intro p hp
      refine ⟨?_,(zero p hp).2⟩
      exact (congrArg g ((zero p hp).1.trans (congrFun eq _))).trans (hl _)
    · intro p t' ht'
      exact ⟨(side p t' ht').1.trans (congrArg P.old (hr (l p))).symm,(side p t' ht').2⟩

/-- Remove a nontrivial starting diffeomorphism without changing any
of the subsequent body, block or rounding coordinates. -/
theorem pullStart (S : Step G J b)
    (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (hG : range G.map = range (f ∘ F.map))
    (eq : G.map ∘ b.a = f ∘ F.map ∘ a.a) :
    ∃ T : Step F J a, T.glue.old = S.glue.old ∘ f ∧
      T.glue.block = S.glue.block ∧ T.glue.rounding.zone = S.glue.rounding.zone := by
  obtain ⟨e,he,hs,h⟩ := startPatch (F := F) (G := G) hf hG
  have ea : e ∘ a.a = b.a := by
    funext w
    exact faceInj G ((congrFun h (a.a w)).trans (congrFun eq w).symm)
  obtain ⟨R,ri,rk⟩ := pullReplacement S he hs ea
  obtain ⟨Q,qo,qb,qz,_⟩ := pullAttachment (F := F) (G := G) S.glue hf eq
  refine ⟨⟨Q,R,?_,?_⟩,qo,qb,qz⟩
  · intro x
    rw [rk,qo]
    exact congrArg S.glue.old (congrFun h x.val)
  · intro p
    rw [ri,qb,S.newEnd]
end Start
theorem identityDiffeo (W : Body.{u} d) : IsDiffeomorphism W.smooth W.smooth id := by
  have h : IsSmooth W.smooth W.smooth id :=
    SmoothManifolds.manifoldContDiff_id _ _ W.smooth.smoothStructure.property.1
  exact ⟨h,id,h,fun _ => rfl,fun _ => rfl⟩


private theorem paired {α β : Type*} {r : α → β → Prop} {s : List α} {t : List β}
    (h : List.Forall₂ r s t) {y : β} (hy : y ∈ t) : ∃ x ∈ s, r x y := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hy
  have hi : i.val < s.length := h.length_eq.symm ▸ i.isLt
  exact ⟨_,List.get_mem s ⟨i.val,hi⟩,h.get hi i.isLt⟩

def corresponding {N : Closed.{u} d} (e : PatchMap L N)
    (m : Mark L Y k q) (n : Mark N Y k q) : Prop :=
  Carries e m.1.a n.1.a ∧ m.2 = n.2

/-- Split off the first chronological attachment. The tail keeps the
same cut, including the exact block parametrizations. -/
theorem peel (b : Batch F k q G f ms) :
    (ms = [] ∧ IsDiffeomorphism W.smooth Y.smooth f ∧ range G.map = range (f ∘ F.map)) ∨
    ∃ (N : Closed.{u} d) (X : Body.{u} (d+1)) (J : Face X N)
      (a : Framing L k q) (S : Step F J a)
      (g : X.X → Y.X) (s : List (Mark L Y k q)) (t : List (Mark N Y k q)),
      Nonempty (Batch J k q G g t) ∧ f = g ∘ S.glue.old ∧
      ms = s ++ [(a,g ∘ S.glue.block)] ∧
      List.Forall₂ (corresponding (oldOpen S.endMap)) s t := by
  induction b with
  | start G f hf hG => exact .inl ⟨rfl,hf,hG⟩
  | @add U V H h ls prev Y M G c w step transport apart loc ih =>
    right
    rcases ih with ⟨rfl,hf,hG⟩|⟨N,X,J,a,S,g,s,t,⟨rest⟩,rfl,rfl,rel⟩
    · obtain ⟨T,ho,hb,_⟩ := pullStart (F := F) step hf hG transport
      exact ⟨M,Y,G,c,T,id,[],[],⟨.start G id (identityDiffeo Y) rfl⟩,
        ho.symm,by simp [hb],.nil⟩
    · let e := oldOpen S.endMap
      have sub : range c.a ⊆ e.src := by
        intro x hx
        exact Set.disjoint_left.mp (apart (a,g ∘ S.glue.block) (by simp)) hx
      let c' := pushFraming c e.smooth sub
      have tr : H.map ∘ w.a = g ∘ J.map ∘ c'.a := by
        funext z
        exact (congrFun transport z).trans
          (congrArg g (oldCoords S ⟨c.a z,sub (mem_range_self z)⟩)).symm
      have ap (n) (hn : n ∈ t) : Disjoint (range c'.a) (range n.1.a) := by
        obtain ⟨m,hm,car,_⟩ := paired rel hn
        apply Set.disjoint_left.mpr
        rintro _ ⟨p,rfl⟩ ⟨z,hz⟩
        obtain ⟨hz',ez⟩ := car z
        have he := e.smooth.1.injective (show e.map ⟨m.1.a z,hz'⟩ =
          e.map ⟨c.a p,sub (mem_range_self p)⟩ from ez.trans hz)
        exact Set.disjoint_left.mp (apart m (List.mem_append_left _ hm))
          (mem_range_self p) ⟨z,congrArg Subtype.val he⟩
      have lo (n) (hn : n ∈ t) :
          Disjoint (range (step.glue.old ∘ n.2)) step.glue.rounding.zone := by
        obtain ⟨m,hm,_,eq⟩ := paired rel hn
        rw [← eq]
        exact loc m (List.mem_append_left _ hm)
      refine ⟨N,X,J,a,S,step.glue.old ∘ g,
        (c,step.glue.block) :: s.map (fun m => (m.1,step.glue.old ∘ m.2)),
        _,⟨.add rest c' w step tr ap lo⟩,rfl,?_,.cons ⟨fun z =>
          ⟨sub (mem_range_self z),rfl⟩,rfl⟩ ?_⟩
      · rw [List.map_append]; rfl
      · apply List.forall₂_map_left_iff.mpr
        apply List.forall₂_map_right_iff.mpr
        exact rel.imp fun m n h => ⟨h.1,congrArg (step.glue.old ∘ ·) h.2⟩

private theorem omitLast {α β : Type*} {s l : List α} {t : List β}
    {a : α} {r : α → β → Prop} (hl : l = s ++ [a]) (h : List.Forall₂ r s t)
    (i : Fin l.length) (hi : i.val + 1 = l.length) :
    l.get i = a ∧ ∃ u : {j : Fin l.length // j ≠ i} ≃ Fin t.length,
      ∀ j, r (l.get j.val) (t.get (u j)) := by
  subst l
  simp only [List.length_append,List.length_cons,List.length_nil,
    Nat.succ.injEq] at hi
  have len := h.length_eq
  have lt (j : {j : Fin (s ++ [a]).length // j ≠ i}) : j.val.val < s.length := by
    have hj := j.val.isLt
    simp only [List.length_append,List.length_cons,List.length_nil] at hj
    have ne : j.val.val ≠ i.val := fun e => j.property (Fin.ext e)
    omega
  let u : {j : Fin (s ++ [a]).length // j ≠ i} ≃ Fin t.length :=
    ⟨fun j => ⟨j.val.val,(lt j).trans_eq len⟩,
      fun z => ⟨⟨z.val,by simp; omega⟩,fun eq => by
        have e : z.val = i.val := congrArg Fin.val eq
        omega⟩,fun j => rfl,fun z => rfl⟩
  constructor
  · rw [List.get_eq_getElem,List.getElem_append_right (by omega)]
    simp [hi]
  · refine ⟨u,fun j => ?_⟩
    rw [List.get_eq_getElem,List.getElem_append_left (lt j)]
    exact h.get (lt j) (u j).isLt

/-- The first handle can be isolated on the actual input body. This
keeps any regular strip and allows a zero length list of residual marks. -/
theorem splitFirst (H : HandleLayer F G k q) (i : Index H)
    (hi : i.val + 1 = H.marks.length) :
    ∃ (N : Closed.{u} d) (X : Body.{u} (d+1)) (J : Face X N)
      (S : Step F J (H.marks.get i).1) (K : HandleLayer J G k q)
      (u : {j : Index H // j ≠ i} ≃ Index K),
      H.old = K.old ∘ S.glue.old ∧
      (∀ j, Carries (oldOpen S.endMap) (H.marks.get j.val).1.a
        (K.marks.get (u j)).1.a) ∧
      (∀ p, H.afterStrip ((H.marks.get i).2 p) = K.old (S.glue.block p)) ∧
      ∀ j p, H.afterStrip ((H.marks.get j.val).2 p) =
        K.afterStrip ((K.marks.get (u j)).2 p) := by
  rcases peel H.handles with ⟨h,_⟩|⟨N,X,J,a,S,g,s,t,⟨rest⟩,hg,hm,rel⟩
  · have h0 : H.marks.length = 0 := by rw [h]; rfl
    omega
  obtain ⟨eq,u,hu⟩ := omitLast hm rel i hi
  have ea : (H.marks.get i).1 = a := congrArg Prod.fst eq
  subst a
  let K : HandleLayer J G k q := ⟨H.dim,H.cut,H.outgoing,g,t,rest,H.afterStrip,H.extension⟩
  refine ⟨N,X,J,S,K,u,?_,fun j => (hu j).1,?_,?_⟩
  · unfold HandleLayer.old
    rw [hg]
    rfl
  · intro p
    exact congrArg H.afterStrip (congrFun (congrArg Prod.snd eq) p)
  · intro j p
    exact congrArg H.afterStrip (congrFun (hu j).2 p)
open Filter
section RoundingTransfer
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- The old summand contains an open neighborhood of every old
point off the closed attaching region. -/
theorem oldNeighborhood (P : Pushout U V a) (x : U.X) (hx : x ∉ range a) :
    range P.old ∈ 𝓝 (P.old x) := by
  let := diskCompact k
  let := diskCompact q
  let := V.smooth.topologicalManifold.hausdorff
  have h : P.old x ∉ range P.block := by
    rintro ⟨p,hp⟩
    obtain ⟨z,hz,_⟩ := (P.meet _ _).mp hp.symm
    exact hx ⟨z,hz⟩
  apply mem_of_superset ((isCompact_range P.blockEmb.continuous).isClosed.isOpen_compl.mem_nhds h)
  intro y hy
  obtain ⟨v,hv⟩ := P.quotientMap.surjective y
  cases v with
  | inl t => exact ⟨t,hv⟩
  | inr p => exact (hy ⟨p,hv⟩).elim

/-- Transport a whole product chart through the unaffected part
of an attachment. Both directions of the smooth plot test survive. -/
theorem carryProduct (P : Attachment U V a)
    {X : Type*} [TopologicalSpace X] {p : Plots X} {j : X → U.X}
    (hj : openProduct p (charts U.smooth) j)
    (away : ∀ x, j x ∉ range a ∧ P.old (j x) ∉ P.rounding.zone) :
    openProduct p (charts V.smooth) (P.old ∘ j) := by
  refine ⟨⟨P.oldEmb.comp hj.1.isEmbedding,?_⟩,?_⟩
  · rw [range_comp]
    obtain ⟨A,ha,e⟩ := P.oldEmb.isInducing.image_eq_isOpen_inter_range hj.1.isOpen_range
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    have h : P.old (j x) ∈ A ∩ range P.old := e ▸
      (show P.old (j x) ∈ P.old '' range j from ⟨_,mem_range_self _,rfl⟩)
    rw [e]
    exact inter_mem (ha.mem_nhds h.1) (oldNeighborhood P.toPushout _ (away x).1)
  · intro y d s f x hx
    exact (hj.2 y d s f x hx).trans
      (P.original _ (away y).2 (away y).1 d s (j ∘ f) x (congrArg j hx))

/-- A common plot test determines transition germs even for charts
whose images are half spaces. Test the inverse chart on its entire
model set as a Euclidean subset. -/
theorem transitionPlots {X : Type*} [TopologicalSpace X] {p : Plots X}
    {i j : ModelKind} {c : ModelData.ModelChart n i X}
    {d : ModelData.ModelChart n j X} (hc : DGlue.Tests p c) (hd : DGlue.Tests p d)
    {x : X} (cx : x ∈ c.source) (dx : x ∈ d.source) :
    MapData.ChartContDiffAt (⊤ : ℕ∞) c d id x := by
  have hz := c.map_source cx
  have eq := c.left_inv cx
  have h : p (ModelData.modelSet n i) c.symm (c x) := by
    apply (hc _ _ _ (c.map_target hz)).mpr
    refine ⟨c.symm.continuousAt hz,univ,isOpen_univ,mem_univ _,id,contDiff_id.contDiffOn,?_⟩
    filter_upwards [c.open_target.eventually_mem hz] with t ht
    exact congrArg Subtype.val (c.right_inv ht).symm
  have hdx : c.symm (c x) ∈ d.source := eq.symm ▸ dx
  obtain ⟨O,hO,ho,g,hg,eg⟩ := ((hd _ _ _ hdx).mp h).2
  refine ⟨O,hO,ho,g,hg,?_⟩
  filter_upwards [(c.continuousAt cx).eventually eg,c.open_source.eventually_mem cx] with y hy he
  exact hy.trans (congrArg (fun z => (d z).val) (c.left_inv he))

theorem openTests {X : Type*} [TopologicalSpace X] [Nonempty X] {p : Plots X}
    {j : X → U.X} (hj : openProduct p (charts U.smooth) j)
    {c : ModelData.ModelChart n U.kind U.X} (hc : c ∈ U.smooth.smoothStructure.val) :
    DGlue.Tests p ((hj.1.toOpenPartialHomeomorph j).trans c) := by
  intro m s f x hx
  refine (hj.2 _ m s f x rfl).trans ?_
  exact (DGlue.testChart U.smooth hc s (j ∘ f) x hx.2).trans
    (and_congr hj.1.isInducing.continuousAt_iff.symm Iff.rfl)

theorem sameBoundary {X : Type*} [TopologicalSpace X] {p : Plots X}
    {j : X → U.X} {l : X → V.X} (hj : openProduct p (charts U.smooth) j)
    (hl : openProduct p (charts V.smooth) l) (x : X) :
    j x ∈ boundary U.smooth ↔ l x ∈ boundary V.smooth := by
  let : Nonempty X := ⟨x⟩
  obtain ⟨c,hc,hx⟩ := U.smooth.smoothStructure.property.1.1 (j x)
  obtain ⟨d,hd,hy⟩ := V.smooth.smoothStructure.property.1.1 (l x)
  let c' := (hj.1.toOpenPartialHomeomorph j).trans c
  let d' := (hl.1.toOpenPartialHomeomorph l).trans d
  have hx' : x ∈ c'.source := ⟨mem_univ _,hx⟩
  have hy' : x ∈ d'.source := ⟨mem_univ _,hy⟩
  have tc : DGlue.Tests p c' := openTests hj hc
  have td : DGlue.Tests p d' := openTests hl hd
  exact (intrinsicBoundary_iff_chart U.smooth c hc _ hx).trans
    ((modelFace_chart_independent c' d' x hx' hy'
      (transitionPlots tc td hx' hy') (transitionPlots td tc hy' hx')).trans
        (intrinsicBoundary_iff_chart V.smooth d hd _ hy).symm)
end RoundingTransfer

/-- The body inclusion is a plot equivalence on a neighborhood. -/
def Regular (W Y : Body.{u} (d+1)) (f : W.X → Y.X) (x : W.X) : Prop :=
  range f ∈ 𝓝 (f x) ∧ ∀ᶠ z in 𝓝 x, matchesAt (charts W.smooth) (charts Y.smooth) f z

theorem regularComp {X : Body.{u} (d+1)} {g : Y.X → X.X} {x : W.X}
    (hf : IsEmbedding f) (hg : IsEmbedding g) (a : Regular W Y f x)
    (b : Regular Y X g (f x)) : Regular W X (g ∘ f) x := by
  constructor
  · rw [range_comp]
    have h := hg.isInducing.image_mem_nhdsWithin a.1
    rwa [nhdsWithin_eq_nhds.mpr b.1] at h
  · filter_upwards [a.2,(hf.continuous.continuousAt (x := x)).eventually b.2] with z hz h
    intro n s p t ht
    exact (hz n s p t ht).trans (h n s (f ∘ p) t (congrArg f ht))

theorem regularBoundary {x : W.X} (hf : IsEmbedding f) (a : Regular W Y f x) :
    x ∈ boundary W.smooth ↔ f x ∈ boundary Y.smooth := by
  obtain ⟨U,hU,op,hx⟩ := mem_nhds_iff.mp a.2
  let D := U ∩ f ⁻¹' interior (range f)
  have od : IsOpen D := op.inter (isOpen_interior.preimage hf.continuous)
  have oi : IsOpen (f '' D) := by
    obtain ⟨A,ha,e⟩ := hf.isInducing.image_eq_isOpen_inter_range od
    have eq : f '' D = A ∩ interior (range f) := by
      refine Set.Subset.antisymm ?_ (by rw [e]; exact fun z hz => ⟨hz.1,interior_subset hz.2⟩)
      rintro _ ⟨z,hz,rfl⟩
      exact ⟨(show f z ∈ A ∩ range f by rw [← e]; exact ⟨_,hz,rfl⟩).1,hz.2⟩
    rw [eq]
    exact ha.inter isOpen_interior
  let p : Plots D := fun s g t => charts W.smooth s (Subtype.val ∘ g) t
  have a₁ : openProduct p (charts W.smooth) Subtype.val :=
    ⟨od.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  have a₂ : openProduct p (charts Y.smooth) (f ∘ Subtype.val) := by
    refine ⟨⟨hf.comp IsEmbedding.subtypeVal,by rw [range_comp,Subtype.range_val]; exact oi⟩,?_⟩
    intro z n s g t ht
    exact hU z.property.1 n s (Subtype.val ∘ g) t (congrArg Subtype.val ht)
  exact sameBoundary (U := W) (V := Y) a₁ a₂ ⟨x,hx,mem_interior_iff_mem_nhds.mpr a.1⟩

theorem batchRegular (b : Batch F k q G f ms) {x : W.X}
    (hx : x ∈ boundary W.smooth) (hn : x ∉ range F.map) :
    IsEmbedding f ∧ Regular W Y f x ∧ f x ∉ range G.map := by
  induction b with
  | @start Y M G f hf hr =>
    have h := diffeoPlots (W := W) (Y := Y) hf
    obtain ⟨hs,g,hg,hl,hu⟩ := hf
    let e : W.X ≃ₜ Y.X := ⟨⟨f,g,hl,hu⟩,continuous_iff_continuousAt.mpr fun z => (hs z).1,
      continuous_iff_continuousAt.mpr fun z => (hg z).1⟩
    refine ⟨e.isEmbedding,⟨by rw [hu.surjective.range_eq]; exact univ_mem,
      Eventually.of_forall h⟩,?_⟩
    rw [hr]
    rintro ⟨y,hy⟩
    exact hn ⟨y,hl.injective hy⟩
  | @add U V H g ls prev Y M G c w step transport apart loc ih =>
    obtain ⟨eg,rg,off⟩ := ih
    have bd := (regularBoundary (W := W) (Y := U) eg rg).mp hx
    have ha : g x ∉ range (H.map ∘ w.a) := by
      rintro ⟨t,ht⟩
      exact off ⟨_,ht⟩
    have rs : Regular U Y step.glue.old (g x) := by
      refine ⟨oldNeighborhood step.glue.toPushout _ ha,?_⟩
      have cl : IsClosed (range (H.map ∘ w.a)) := by
        rw [range_comp]
        let := V.closed.1
        let := U.smooth.topologicalManifold.hausdorff
        exact ((closedFoot w).isCompact.image (faceEmbedding H).continuous).isClosed
      filter_upwards [cl.isOpen_compl.mem_nhds ha,
        (isClosed_closure.isOpen_compl.preimage step.glue.oldEmb.continuous).mem_nhds
          (show g x ∈ step.glue.old ⁻¹' (closure step.glue.rounding.zone)ᶜ from
            awayPoint step bd off)] with z hz hw
      exact step.glue.original z (fun h => hw (subset_closure h)) hz
    refine ⟨step.glue.oldEmb.comp eg,regularComp eg step.glue.oldEmb rg rs,?_⟩
    rintro ⟨y,hy⟩
    obtain ⟨v,rfl⟩ := step.endMap.quotientMap.surjective y
    cases v with
    | inl p =>
      exact off ⟨_,step.glue.oldEmb.injective ((step.oldEnd p).symm.trans hy)⟩
    | inr p =>
      obtain ⟨z,hz,_⟩ := (step.glue.meet _ _).mp (hy.symm.trans (step.newEnd p))
      exact ha ⟨z,hz⟩

theorem embeddingPlots {m n : ℕ} {W : Body.{u} m} {Y : Body.{u} n} {g : W.X → Y.X} (h : IsSmoothEmbedding W.smooth Y.smooth g) :
    IsEmbedding g ∧ ∀ x, matchesAt (charts W.smooth) (charts Y.smooth) g x := by
  obtain ⟨e,he⟩ := h.2.2.2
  have eg : IsEmbedding g := by
    rw [show g = Subtype.val ∘ e from funext fun t => (he t).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨eg,?_⟩
  intro z l s p x hx
  constructor
  · exact smoothPlot (A := W) (B := Y) h.1
  intro hp
  have cp : ContinuousAt p x := eg.isInducing.continuousAt_iff.mpr hp.1
  refine ⟨cp,?_⟩
  intro c hc hx'
  obtain ⟨b,hb,hy⟩ := Y.smooth.smoothStructure.property.1.1 (g (p x))
  have r := TransversePreimage.immersion_coordinate_retraction _ _ _ h.1 (p x)
    (h.2.2.1 (p x)) c b hc hb hx' hy
  exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
    (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (g (p y))).val) x
      from hp.2 b hb hy)

theorem stripRegular {G : Face Y L} (E : Extension F G f) {x : W.X}
    (hn : x ∉ range F.map) : IsEmbedding f ∧ Regular W Y f x := by
  cases E with
  | skip =>
    exact ⟨IsEmbedding.id,by rw [range_id]; exact univ_mem,
      Eventually.of_forall fun _ _ _ _ _ _ => Iff.rfl⟩
  | @strip Y G s bottom top =>
    obtain ⟨he,hp⟩ := embeddingPlots (W := W) (Y := Y) s.oldEmb
    refine ⟨he,?_,Eventually.of_forall hp⟩
    let := L.closed.1
    let := Y.smooth.topologicalManifold.hausdorff
    have h : s.old x ∉ range s.strip := by
      rintro ⟨⟨y,t⟩,hy⟩
      have ht : t = 0 := (s.meet (y,t)).mp ⟨x,hy.symm⟩
      subst t
      exact hn ⟨y,(bottom y).symm.trans (he.injective ((s.bottom y).symm.trans hy))⟩
    apply mem_of_superset ((isCompact_range s.stripEmb.continuous).isClosed.isOpen_compl.mem_nhds h)
    intro y hy
    exact Or.resolve_left (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial) hy

theorem layerRegular (H : HandleLayer F G k q) {x : W.X}
    (hx : x ∈ boundary W.smooth) (hn : x ∉ range F.map) :
    IsEmbedding H.old ∧ Regular W Y H.old x := by
  obtain ⟨e,r,n⟩ := batchRegular H.handles hx hn
  obtain ⟨e',r'⟩ := stripRegular H.extension n
  exact ⟨e'.comp e,regularComp e e' r r'⟩

theorem pullCollar {i : A.X → W.X} {j : A.X → Y.X}
    (J : Collar A.smooth Y j) (hf : IsEmbedding f)
    (hi : f ∘ i = j) (h : ∀ x, Regular W Y f (i x)) :
    ∃ K : Collar A.smooth W i, ∃ δ : ℝ, 0 < δ ∧
      ∀ a (s : Ico (0:ℝ) K.width) (t : Ico (0:ℝ) J.width),
        s.val = t.val → s.val < δ → f (K.j (a,s)) = J.j (a,t) := by
  let := A.closed.1
  let U := {x | Regular W Y f x}
  have sub : range j ⊆ interior (f '' U) := by
    rintro _ ⟨a,rfl⟩
    rw [← congrFun hi a]
    apply mem_interior_iff_mem_nhds.mpr
    have hu : U ∈ 𝓝 (i a) := by
      have ho : IsOpen (f ⁻¹' interior (range f)) := isOpen_interior.preimage hf.continuous
      have h₁ : i a ∈ f ⁻¹' interior (range f) := mem_interior_iff_mem_nhds.mpr (h a).1
      filter_upwards [ho.mem_nhds h₁,(h a).2.eventually_nhds] with z hz hm
      exact ⟨mem_interior_iff_mem_nhds.mp hz,hm⟩
    have H := hf.isInducing.image_mem_nhdsWithin hu
    rwa [nhdsWithin_eq_nhds.mpr (h a).1] at H
  obtain ⟨b,hb,sh⟩ := DCollar.shorten (X := A.toBody) J isOpen_interior sub
  obtain ⟨T,_,ht,et⟩ := sh b hb le_rfl
  have hh (p) : ∃ z, Regular W Y f z ∧ f z = T.j p :=
    show T.j p ∈ f '' U from interior_subset (ht (mem_range_self p))
  choose g hg eq using hh
  have ge : IsEmbedding g := hf.of_comp_iff.mp
    (by rw [show f ∘ g = T.j from funext eq]; exact T.product.1.isEmbedding)
  have go : IsOpen (range g) := by
    have e : range g = f ⁻¹' range T.j := by
      rw [← show f ∘ g = T.j from funext eq,range_comp,preimage_image_eq _ hf.injective]
    rw [e]
    exact T.product.1.isOpen_range.preimage hf.continuous
  have prod : openProduct (pair (charts A.smooth) (ambient Subtype.val))
      (charts W.smooth) g := by
    refine ⟨⟨ge,go⟩,?_⟩
    intro z n s p x hx
    refine (T.product.2 z n s p x hx).trans ?_
    rw [← show f ∘ g = T.j from funext eq]
    exact ((hg z).2.self_of_nhds n s (g ∘ p) x (congrArg g hx)).symm
  let K : Collar A.smooth W i := {
    width := T.width
    pos := T.pos
    j := g
    base := fun a => hf.injective ((eq _).trans ((T.base a).trans (congrFun hi a).symm))
    inward := fun p => (regularBoundary hf (hg p)).trans (by rw [eq]; exact T.inward p)
    product := prod }
  refine ⟨K,b,hb,?_⟩
  intro a s t hst _
  obtain ⟨q,hq,he⟩ := et (a,s)
  have qt : q = t := Subtype.ext (hq.trans hst)
  subst q
  exact (eq (a,s)).trans he

/-- A residual layer can use the prescribed final collar germ, even
when the layer ends in a regular strip. -/
theorem relativeLayer {C : Cobordism A L} {B : Cobordism A M}
    (H : HandleLayer C.outgoing B.outgoing k q) (J : Collared B)
    (base : H.old ∘ C.incoming.map = B.incoming.map) :
    ∃ K : Collared C, ∃ δ : ℝ, 0 < δ ∧
      ∀ a (s : Ico (0:ℝ) K.left.width) (t : Ico (0:ℝ) J.left.width),
        s.val = t.val → s.val < δ → H.old (K.left.j (a,s)) = J.left.j (a,t) := by
  obtain ⟨l,r,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  have reg (a : A.X) : IsEmbedding H.old ∧ Regular C.W B.W H.old (C.incoming.map a) :=
    layerRegular H (C.incoming.incl a).property
      (by rintro ⟨y,hy⟩; exact incomingSeparate C a y hy.symm)
  rcases isEmpty_or_nonempty A.X with he | ha
  · exact ⟨⟨l,r⟩,1,one_pos,fun a => (he.false a).elim⟩
  obtain ⟨l',δ,hδ,h⟩ := pullCollar (W := C.W) (Y := B.W) (A := A)
    J.left (reg (Classical.choice ha)).1 base fun z => (reg z).2
  exact ⟨⟨l',r⟩,δ,hδ,h⟩

theorem layerOff (H : HandleLayer F G k q) {x : W.X}
    (hx : x ∈ boundary W.smooth) (hn : x ∉ range F.map) : H.old x ∉ range G.map := by
  obtain ⟨_,_,off⟩ := batchRegular H.handles hx hn
  suffices ∀ {Z : Body.{u} (d+1)} {T : Face Z M} {g},
      Extension H.outgoing T g → g (H.beforeStrip x) ∉ range T.map from this H.extension
  intro Z T g E
  cases E with
  | skip => exact off
  | strip _ s bottom top =>
    rintro ⟨y,hy⟩
    exact one_ne_zero ((s.meet (y,1)).mp ⟨_,((top y).trans hy).symm⟩)

theorem stepRegular {a : Framing L k q} (S : Step F G a) {x : W.X}
    (hx : x ∈ boundary W.smooth) (hn : x ∉ range F.map) :
    Regular W Y S.glue.old x ∧ S.glue.old x ∉ range G.map := by
  let b := Batch.start (F := F) (k := k) (q := q) F id (identityDiffeo W) rfl
  let t := Batch.add b a a S rfl (by simp) (by simp)
  exact (batchRegular t hx hn).2

theorem completeFace (G : Face Y M) (i : A.X → Y.X)
    (hi : IsEmbedding i) (bd : ∀ x, i x ∈ boundary Y.smooth)
    (pl : ∀ x, matchesAt (charts A.smooth) (charts Y.smooth) i x)
    (off : ∀ x, i x ∉ range G.map)
    (cov : ∀ z ∈ boundary Y.smooth, z ∉ range G.map → z ∈ range i) :
    ∃ I : Face Y A, I.map = i ∧ Disjoint (range I.incl) (range G.incl) ∧
      range I.incl ∪ range G.incl = univ := by
  let j : A.X → boundary Y.smooth := fun x => ⟨i x,bd x⟩
  have hj : IsEmbedding j := IsEmbedding.subtypeVal.of_comp_iff.mp hi
  have he : range j = (range G.incl)ᶜ := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩ ⟨y,hy⟩
      exact off x ⟨y,congrArg Subtype.val hy⟩
    · intro hz
      obtain ⟨x,hx⟩ := cov z.val z.property (by
        rintro ⟨y,hy⟩
        exact hz ⟨y,Subtype.ext hy⟩)
      exact ⟨x,Subtype.ext hx⟩
  let B : Body.{u} d := ⟨boundary Y.smooth,.euclidean,G.natural⟩
  have hv := (embeddingPlots (W := B) (Y := Y)
    (TransversePreimage.natural_boundary_embedding Y.smooth G.natural G.induced)).2
  have h (z) : matchesAt (charts A.smooth) (charts G.natural) j z := by
    intro n s p t ht
    exact (pl z n s p t ht).trans (hv _ n s (j ∘ p) t rfl).symm
  have emb := DGlue.embeddingOfMatches hj (DGlue.smoothOfMatches hj.continuous h) h
  refine ⟨⟨j,G.natural,G.induced,emb,he.symm ▸ G.components.compl⟩,rfl,?_⟩
  change Disjoint (range j) _ ∧ range j ∪ _ = _
  rw [he]
  simp
  exact Set.disjoint_left.mpr fun _ h => h

theorem cutIncoming {C : Cobordism A L} {B : Cobordism A D}
    {a : Framing L k q} (S : Step C.outgoing G a)
    (K : HandleLayer G B.outgoing k q)
    (base : K.old ∘ S.glue.old ∘ C.incoming.map = B.incoming.map) :
    ∃ I : Face Y A, I.map = S.glue.old ∘ C.incoming.map ∧
      Disjoint (range I.incl) (range G.incl) ∧ range I.incl ∪ range G.incl = univ := by
  have reg (x : A.X) := stepRegular S (x := C.incoming.map x) (C.incoming.incl x).property
    (by rintro ⟨y,hy⟩; exact incomingSeparate C x y hy.symm)
  apply completeFace G _ (S.glue.oldEmb.comp (faceEmbedding C.incoming)) _ _
    (fun x => (reg x).2)
  · intro z hz hn
    obtain ⟨he,hr⟩ := layerRegular K hz hn
    have h := (regularBoundary he hr).mp hz
    have hv : (⟨K.old z,h⟩ : boundary B.W.smooth) ∈
        range B.incoming.incl ∪ range B.outgoing.incl := by rw [B.cover]; trivial
    rcases hv with ⟨x,hx⟩|⟨y,hy⟩
    · exact ⟨x,he.injective ((congrFun base x).trans (congrArg Subtype.val hx))⟩
    · exact (layerOff K hz hn ⟨y,congrArg Subtype.val hy⟩).elim
  · intro x
    exact (regularBoundary S.glue.oldEmb (reg x).1).mp (C.incoming.incl x).property
  · intro x n s p z hz
    exact (facePlots C.incoming x n s p z hz).trans
      ((reg x).1.2.self_of_nhds n s (C.incoming.map ∘ p) z (congrArg C.incoming.map hz))

theorem compactStep {C : Cobordism A L} {a : Framing L k q} (S : Step C.outgoing G a) :
    CompactSpace Y.X := by
  let := C.compact
  let := diskCompact k
  let := diskCompact q
  rw [← isCompact_univ_iff,← S.glue.quotientMap.surjective.range_eq]
  exact isCompact_range S.glue.quotientMap.continuous

theorem restrictPartner {α β : Type*} (e : α ≃ β) (i : α) :
    ∃ r : {j // j ≠ i} ≃ {j // j ≠ e i}, ∀ j, (r j).val = e j.val := by
  refine ⟨⟨fun j => ⟨e j.val,e.injective.ne j.property⟩,
    fun z => ⟨e.symm z.val,fun h => z.property ((e.apply_symm_apply _).symm.trans
      (congrArg e h))⟩,fun j => Subtype.ext (e.symm_apply_apply _),
    fun z => Subtype.ext (e.apply_symm_apply _)⟩,fun _ => rfl⟩

/-- Full cut conclusion for an upper handle already first chronologically. -/
theorem firstUpper {B : Closed.{u} d} {C : Cobordism A B}
    (P : TwoLayer C k) (m : Matching P.lower P.upper) (i : Index P.lower)
    (hi : (m.partner i).val + 1 = P.upper.marks.length) :
  let c := (P.upper.marks.get (m.partner i)).1
  let I := {j : Index P.lower // j ≠ i}
  ∃ (N : Closed.{u} d) (D : Cobordism A N) (L : Collared D)
    (S : Step P.intermediate.outgoing D.outgoing c) (e : PatchMap P.middle N),
    S.glue.old ∘ P.intermediate.incoming.map = D.incoming.map ∧
    Disjoint (closure S.glue.rounding.zone) (range D.incoming.map) ∧
    e.src = (range c.a)ᶜ ∧
    (∀ x : e.src, D.outgoing.map (e.map x) =
      S.glue.old (P.intermediate.outgoing.map x.val)) ∧
    ∃ (F : Cobordism A B) (H : HandleLayer D.outgoing F.outgoing (k+1) (d-k))
      (u : I ≃ Index H) (f : F.W.X → C.W.X),
      H.old ∘ D.incoming.map = F.incoming.map ∧
      (∀ j : I, Carries e (P.upper.marks.get (m.partner j.val)).1.a
        (H.marks.get (u j)).1.a) ∧
      IsDiffeomorphism F.W.smooth C.W.smooth f ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) L.left.width)
        (t : Ico (0:ℝ) P.collars.left.width), s.val = t.val → s.val < δ →
        f (H.old (L.left.j (a,s))) = P.collars.left.j (a,t) := by
  obtain ⟨N,X,J,S,K,u,ho,hc,_⟩ := splitFirst P.upper (m.partner i) hi
  have base : K.old ∘ S.glue.old ∘ P.intermediate.incoming.map = C.incoming.map :=
    (congrArg (· ∘ P.intermediate.incoming.map) ho.symm).trans P.upperBase
  obtain ⟨I,hI,sep,cov⟩ := cutIncoming S K base
  let D : Cobordism A N := ⟨X,compactStep S,I,J,sep,cov⟩
  have hb : K.old ∘ D.incoming.map = C.incoming.map :=
    (congrArg (K.old ∘ ·) hI).trans base
  obtain ⟨L,r,hr,rel⟩ := relativeLayer (C := D) (B := C) K P.collars hb
  obtain ⟨v,hv⟩ := restrictPartner m.partner i
  refine ⟨N,D,L,S,oldOpen S.endMap,hI.symm,?_,rfl,oldCoords S,C,K,v.trans u,id,
    hb,?_,identityDiffeo C.W,r,hr,rel⟩
  · change Disjoint _ (range I.map)
    rw [hI]
    exact awayIncoming S
  · intro j
    have ht := hc (v j)
    rw [hv j] at ht
    exact ht

/-- In every nonempty matched presentation there is a pair to which
the cut construction applies without any commutations in the upper layer. -/
theorem someUpper {B : Closed.{u} d} {C : Cobordism A B}
    (P : TwoLayer C k) (m : Matching P.lower P.upper) (h : Nonempty (Index P.lower)) :
    ∃ i : Index P.lower,
  let c := (P.upper.marks.get (m.partner i)).1
  let I := {j : Index P.lower // j ≠ i}
  ∃ (N : Closed.{u} d) (D : Cobordism A N) (L : Collared D)
    (S : Step P.intermediate.outgoing D.outgoing c) (e : PatchMap P.middle N),
    S.glue.old ∘ P.intermediate.incoming.map = D.incoming.map ∧
    Disjoint (closure S.glue.rounding.zone) (range D.incoming.map) ∧
    e.src = (range c.a)ᶜ ∧
    (∀ x : e.src, D.outgoing.map (e.map x) =
      S.glue.old (P.intermediate.outgoing.map x.val)) ∧
    ∃ (F : Cobordism A B) (H : HandleLayer D.outgoing F.outgoing (k+1) (d-k))
      (u : I ≃ Index H) (f : F.W.X → C.W.X),
      H.old ∘ D.incoming.map = F.incoming.map ∧
      (∀ j : I, Carries e (P.upper.marks.get (m.partner j.val)).1.a
        (H.marks.get (u j)).1.a) ∧
      IsDiffeomorphism F.W.smooth C.W.smooth f ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ a (s : Ico (0:ℝ) L.left.width)
        (t : Ico (0:ℝ) P.collars.left.width), s.val = t.val → s.val < δ →
        f (H.old (L.left.j (a,s))) = P.collars.left.j (a,t) := by
  obtain ⟨j⟩ := h
  have hj := (m.partner j).isLt
  let z : Index P.upper := ⟨P.upper.marks.length - 1,by omega⟩
  refine ⟨m.partner.symm z,firstUpper P m _ ?_⟩
  rw [m.partner.apply_symm_apply]
  change P.upper.marks.length - 1 + 1 = P.upper.marks.length
  omega

end JointTopology.ReorderData.Upper

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M N : Closed.{u} d} {W Y X : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {J : Face X N} {f : W.X → Y.X}
  {ms : List (Mark L Y k q)}

theorem batchMark (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms) :
    IsEmbedding m.2 ∧ ∀ z, m.2 (wall z) = f (F.map (m.1.a z)) := by
  induction b with
  | start => simp at hm
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨step.glue.blockEmb,fun z => ?_⟩
      exact ((step.glue.meet _ _).mpr ⟨z,congrFun transport z,rfl⟩).symm
    · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
      obtain ⟨e,h⟩ := ih m hmem
      exact ⟨step.glue.oldEmb.comp e,fun z => congrArg step.glue.old (h z)⟩

theorem batchInj (b : Batch F k q G f ms) : Function.Injective f := by
  induction b with
  | start G f hf hG =>
    obtain ⟨_,g,_,h,_⟩ := hf
    exact h.injective
  | add _ _ _ step _ _ _ ih => exact step.glue.oldEmb.injective.comp ih

theorem batchMeet (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (x : W.X) (p : Handle k q) :
    f x = m.2 p ↔ ∃ z, F.map (m.1.a z) = x ∧ wall z = p := by
  constructor
  · induction b with
    | start => simp at hm
    | @add X N H g ls prev Y M G a c step transport apart loc ih =>
      intro he
      rcases List.mem_cons.mp hm with rfl | hm
      · obtain ⟨z,hz,hp⟩ := (step.glue.meet _ _).mp he
        exact ⟨z,batchInj prev ((congrFun transport z).symm.trans hz),hp⟩
      · obtain ⟨m,hmem,rfl⟩ := List.mem_map.mp hm
        exact ih m hmem (step.glue.oldEmb.injective he)
  · rintro ⟨z,rfl,rfl⟩
    exact ((batchMark b m hm).2 z).symm

theorem oldSurvives (b : Batch F k q G f ms) (y : L.X)
    (h : ∀ m ∈ ms, y ∈ SurgeryData.complement m.1) :
    f (F.map y) ∈ range G.map := by
  induction b with
  | start G f hf hG =>
    rw [hG]
    exact mem_range_self y
  | @add X N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨x,hx⟩ := ih (fun m hm =>
      h _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)))
    have hc : x ∈ SurgeryData.complement c := by
      rintro ⟨z,hz,rfl⟩
      exact h _ List.mem_cons_self ⟨z,hz,faceInj F (batchInj prev
        ((congrFun transport z).symm.trans hx))⟩
    exact ⟨step.endMap.keep ⟨x,hc⟩,(step.oldEnd _).trans (congrArg step.glue.old hx)⟩

theorem blockMissesFoot (b : Batch F k q G f ms) (m : Mark L Y k q) (hm : m ∈ ms)
    (a : Framing L k q) (ha : Disjoint (range a.a) (range m.1.a)) (z : Wall k q)
    (p : Handle k q) : f (F.map (a.a z)) ≠ m.2 p := by
  intro he
  obtain ⟨t,ht,_⟩ := (batchMeet b m hm _ _).mp he
  exact Set.disjoint_left.mp ha (mem_range_self z) ⟨t,faceInj F ht⟩

theorem pushBatch (b : Batch F k q G f ms)
    {X : Type u} [TopologicalSpace X] {P : Plots X} (e : X → L.X)
    (he : openProduct P (charts L.smooth) e)
    (miss : ∀ m ∈ ms, ∀ x, e x ∉ range m.1.a) :
    ∃ l : X → M.X, openProduct P (charts M.smooth) l ∧
      ∀ x, G.map (l x) = f (F.map (e x)) := by
  induction b with
  | start G f hf hr =>
    obtain ⟨g,hg,_,eq⟩ := startPatch hf hr
    refine ⟨g ∘ e,⟨hg.1.comp he.1,?_⟩,fun x => congrFun eq (e x)⟩
    intro z n s p x hx
    exact (he.2 z n s p x hx).trans (hg.2 _ n s (e ∘ p) x rfl)
  | @add B N H g ls prev Y M G a c step transport apart loc ih =>
    obtain ⟨l,hl,eq⟩ := ih (fun m hm x =>
      miss _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hm)) x)
    let u := oldOpen step.endMap
    have hu (x) : l x ∈ u.src := by
      rintro ⟨t,ht⟩
      apply miss _ List.mem_cons_self x
      exact ⟨t,faceInj F (batchInj prev ((congrFun transport t).symm.trans
        ((congrArg H.map ht).trans (eq x))))⟩
    let j := fun x => (⟨l x,hu x⟩ : u.src)
    have hj : IsOpenEmbedding j :=
      (u.op.isOpenEmbedding_subtypeVal.of_comp_iff j).mp hl.1
    refine ⟨u.map ∘ j,⟨u.smooth.1.comp hj,?_⟩,fun x =>
      (oldCoords step (j x)).trans (congrArg step.glue.old (eq x))⟩
    intro z n s p x hx
    exact (hl.2 z n s p x hx).trans (u.smooth.2 _ n s (j ∘ p) x rfl)

/-- Coordinates on the boundary which another attachment may still use. -/
def unused (F : Face W L) (s : List (Framing L k q)) : Set W.X :=
  {x | x ∈ boundary W.smooth ∧ ∀ a ∈ s, x ∉ range (F.map ∘ a.a)}

def separate (a : Framing L k q) (s : List (Framing L k q)) : Prop :=
  ∀ c ∈ s, Disjoint (range a.a) (range c.a)

theorem unused_cons {x : W.X} {a : Framing L k q} {s : List (Framing L k q)} :
    x ∈ unused F (a :: s) ↔ x ∈ unused F s ∧ x ∉ range (F.map ∘ a.a) :=
  ⟨fun h => ⟨⟨h.1,fun c hc => h.2 c (List.mem_cons_of_mem _ hc)⟩,h.2 _ List.mem_cons_self⟩,
   fun h => ⟨h.1.1,fun c hc => by
     rcases List.mem_cons.mp hc with rfl | hc
     · exact h.2
     · exact h.1.2 c hc⟩⟩

theorem separate.unusedFoot {a : Framing L k q} {s : List (Framing L k q)}
    (h : separate a s) (F : Face W L) (z) : F.map (a.a z) ∈ unused F s := by
  refine ⟨(F.incl _).property,?_⟩
  rintro c hc ⟨t,ht⟩
  exact Set.disjoint_left.mp (h c hc) (mem_range_self z) ⟨t,faceInj F ht⟩

theorem unusedBoundary (b : Batch F k q G f ms) {x : W.X}
    (hx : x ∈ unused F (ms.map Prod.fst)) : f x ∈ boundary Y.smooth := by
  by_cases h : x ∈ range F.map
  · obtain ⟨y,rfl⟩ := h
    obtain ⟨z,hz⟩ := oldSurvives b y (by
      rintro m hm ⟨p,_,rfl⟩
      exact hx.2 _ (List.mem_map_of_mem hm) ⟨p,rfl⟩)
    rw [← hz]
    exact (G.incl z).property
  · obtain ⟨e,r,_⟩ := batchRegular b hx.1 h
    exact (regularBoundary e r).mp hx.1

theorem liftFoot (b : Batch F k q G f ms) (a : Framing L k q)
    (h : separate a (ms.map Prod.fst)) :
    ∃ c : Framing M k q, G.map ∘ c.a = f ∘ F.map ∘ a.a := by
  let U := {x | ∀ m ∈ ms, x ∉ range m.1.a}
  have op : IsOpen U := by
    rw [show U = ⋂ i : Fin ms.length, (range (ms.get i).1.a)ᶜ by
      ext x
      simp only [U,mem_ofPred_eq,mem_iInter,mem_compl_iff]
      constructor
      · exact fun t i => t _ (List.get_mem _ i)
      · intro t m hm
        obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
        exact t i]
    exact isOpen_iInter_of_finite fun i => (closedFoot _).isOpen_compl
  have hu : range a.a ⊆ U := fun _ hx m hm =>
    Set.disjoint_left.mp (h _ (List.mem_map_of_mem hm)) hx
  have hp : openProduct (patchPlots L U) (charts L.smooth) Subtype.val :=
    ⟨op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨l,hl,eq⟩ := pushBatch b Subtype.val hp (fun m hm x => x.property m hm)
  exact ⟨pushFraming a hl hu,funext fun z => eq ⟨_,hu (mem_range_self z)⟩⟩

/-- Realization only specifies the boundary that survives the list.
It does not prescribe the maps on the interiors of rounded regions. -/
def Realized (F : Face W L) (G : Face Y M) (f : W.X → Y.X)
    (s : List (Framing L k q)) : Prop :=
  ∃ g ms, Nonempty (Batch F k q G g ms) ∧ ms.map Prod.fst = s ∧ EqOn g f (unused F s)

variable {s t : List (Framing L k q)} {a : Framing L k q}

theorem realizedBatch (b : Batch F k q G f ms) : Realized F G f (ms.map Prod.fst) :=
  ⟨f,ms,⟨b⟩,rfl,fun _ _ => rfl⟩

theorem Realized.change {g : W.X → Y.X} (r : Realized F G f s)
    (eq : EqOn f g (unused F s)) : Realized F G g s := by
  obtain ⟨h,l,b,e,p⟩ := r
  exact ⟨h,l,b,e,p.trans eq⟩

theorem Realized.detach (r : Realized F G f (a :: s)) :
    ∃ (X : Body.{u} (d+1)) (N : Closed.{u} d) (J : Face X N)
      (g : W.X → X.X) (ls : List (Mark L X k q))
      (c : Framing N k q) (S : Step J G c),
      Nonempty (Batch F k q J g ls) ∧ ls.map Prod.fst = s ∧ separate a s ∧
      J.map ∘ c.a = g ∘ F.map ∘ a.a ∧ EqOn (S.glue.old ∘ g) f (unused F (a :: s)) := by
  obtain ⟨h,l,⟨b⟩,e,p⟩ := r
  cases b with
  | start => simp at e
  | @add U V H g ls prev Y M G c w step tr ap loc =>
    simp only [List.map_cons,List.map_map,Function.comp_def,List.cons.injEq] at e
    obtain ⟨rfl,rfl⟩ := e
    refine ⟨U,V,H,g,ls,w,step,⟨prev⟩,rfl,?_,tr,p⟩
    intro z hz
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
    exact ap m hm

/-- Local geometric problem for a single step. The compact set can
include blocks of earlier handles, but is disjoint from this foot. -/
def Localize (d k q : ℕ) : Prop :=
  ∀ {W Y : Body.{u} (d+1)} {L M : Closed.{u} d} {F : Face W L} {G : Face Y M}
    {a : Framing L k q} (S : Step F G a) (K : Set W.X), CompactSpace W.X → IsCompact K →
    Disjoint K (range (F.map ∘ a.a)) → ∃ T : Step F G a,
      Disjoint (T.glue.old '' K) T.glue.rounding.zone ∧
      EqOn T.glue.old S.glue.old (unused F [a])

/-- Local geometric problem for two steps. The returned steps may
change both blocks. Only surviving boundary coordinates must agree. -/
def Exchange (d k q : ℕ) : Prop :=
  ∀ {U V T : Body.{u} (d+1)} {A B C : Closed.{u} d}
    {I : Face U A} {J : Face V B} {K : Face T C}
    {a b : Framing A k q} {b' : Framing B k q}
    (P : Step I J a) (Q : Step J K b'),
    CompactSpace U.X → Disjoint (range a.a) (range b.a) →
    J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a →
    ∃ (Y : Body.{u} (d+1)) (M : Closed.{u} d) (G : Face Y M)
      (S : Step I G b) (a' : Framing M k q) (R : Step G K a'),
      G.map ∘ a'.a = S.glue.old ∘ I.map ∘ a.a ∧
      EqOn (R.glue.old ∘ S.glue.old) (Q.glue.old ∘ P.glue.old) (unused I [a,b])

theorem batchCompact [CompactSpace W.X] (b : Batch F k q G f ms) : CompactSpace Y.X := by
  induction b with
  | start G f hf hG =>
    obtain ⟨hs,g,hg,hl,hu⟩ := hf
    rw [← isCompact_univ_iff,← hu.surjective.range_eq]
    exact isCompact_range (continuous_iff_continuousAt.mpr fun z => (hs z).1)
  | add _ _ _ step _ _ _ ih =>
    let := diskCompact k
    let := diskCompact q
    rw [← isCompact_univ_iff,← step.glue.quotientMap.surjective.range_eq]
    exact isCompact_range step.glue.quotientMap.continuous

theorem Realized.attach [CompactSpace W.X] (loc : Localize.{u} d k q)
    (r : Realized F G f s) (ap : separate a s)
    {c : Framing M k q} (S : Step G J c)
    (tr : G.map ∘ c.a = f ∘ F.map ∘ a.a) :
    Realized F J (S.glue.old ∘ f) (a :: s) := by
  obtain ⟨g,l,⟨b⟩,rfl,eq⟩ := r
  have tg : G.map ∘ c.a = g ∘ F.map ∘ a.a :=
    funext fun z => (congrFun tr z).trans (eq (ap.unusedFoot F z)).symm
  have hl (m) (hm : m ∈ l) := ap _ (List.mem_map_of_mem hm)
  let K := ⋃ i : Fin l.length, range (l.get i).2
  have ck : IsCompact K := by
    let := diskCompact k
    let := diskCompact q
    exact isCompact_iUnion fun i =>
      isCompact_range (batchMark b _ (List.get_mem _ i)).1.continuous
  have dk : Disjoint K (range (G.map ∘ c.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ h ⟨z,rfl⟩
    obtain ⟨i,p,hp⟩ := mem_iUnion.mp h
    exact blockMissesFoot b _ (List.get_mem _ i) a (hl _ (List.get_mem _ i)) z p
      ((congrFun tg z).symm.trans hp.symm)
  obtain ⟨T,away,old⟩ := loc S K (batchCompact b) ck dk
  have free (m) (hm : m ∈ l) :
      Disjoint (range (T.glue.old ∘ m.2)) T.glue.rounding.zone := by
    apply away.mono_left
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hm
    rintro _ ⟨p,rfl⟩
    exact ⟨_,mem_iUnion.mpr ⟨i,mem_range_self p⟩,rfl⟩
  refine ⟨_,_,⟨.add b a c T tg hl free⟩,by simp [Function.comp_def],?_⟩
  intro x hx
  obtain ⟨hs,hn⟩ := unused_cons.mp hx
  have hu : g x ∈ unused G [c] := by
    refine ⟨unusedBoundary b hs,?_⟩
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    rintro ⟨p,hp⟩
    exact hn ⟨p,batchInj b ((congrFun tg p).symm.trans hp)⟩
  exact (old hu).trans (congrArg S.glue.old (eq hs))

/-- Transport disjointness through the batch inclusion. -/
theorem disjointLift (p : Batch F k q G f ms)
    {a b : Framing L k q} {c e : Framing M k q}
    (hc : G.map ∘ c.a = f ∘ F.map ∘ a.a)
    (he : G.map ∘ e.a = f ∘ F.map ∘ b.a)
    (h : Disjoint (range a.a) (range b.a)) :
    Disjoint (range c.a) (range e.a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
  exact Set.disjoint_left.mp h (mem_range_self z)
    ⟨w,faceInj F (batchInj p ((congrFun he w).symm.trans
      ((congrArg G.map hw).trans (congrFun hc z))))⟩

theorem Realized.swap [CompactSpace W.X] (loc : Localize.{u} d k q)
    (ex : Exchange.{u} d k q) {b : Framing L k q}
    (r : Realized F G f (b :: a :: s)) : Realized F G f (a :: b :: s) := by
  obtain ⟨V,B,H,g,ls,b',Q,⟨p⟩,el,ab,tb,eq⟩ := r.detach
  have r₁ : Realized F H g (a :: s) := el ▸ realizedBatch p
  obtain ⟨U,A,I,h,l,c,P,⟨p₀⟩,rfl,aa,ta,ep⟩ := r₁.detach
  have ba := ab a List.mem_cons_self
  have bs : separate b (l.map Prod.fst) :=
    fun w hw => ab w (List.mem_cons_of_mem _ hw)
  obtain ⟨e,te⟩ := liftFoot p₀ b bs
  have tr : H.map ∘ b'.a = P.glue.old ∘ I.map ∘ e.a := by
    funext z
    exact (congrFun tb z).trans ((ep (ab.unusedFoot F z)).symm.trans
      (congrArg P.glue.old (congrFun te z).symm))
  obtain ⟨Z,D,K,S,c',R,tc,es⟩ :=
    ex P Q (batchCompact p₀) (disjointLift p₀ ta te ba.symm) tr
  have as : separate a (b :: l.map Prod.fst) := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ba.symm
    · exact aa _ hw
  have t' : K.map ∘ c'.a = (S.glue.old ∘ h) ∘ F.map ∘ a.a :=
    funext fun z => (congrFun tc z).trans (congrArg S.glue.old (congrFun ta z))
  apply (((realizedBatch p₀).attach loc bs S te).attach loc as R t').change
  intro x hx
  obtain ⟨hb,hna⟩ := unused_cons.mp hx
  obtain ⟨hs,hnb⟩ := unused_cons.mp hb
  have ha := unused_cons.mpr (And.intro hs hna)
  have hu : h x ∈ unused I [c,e] := by
    refine ⟨unusedBoundary p₀ hs,?_⟩
    rintro z hz ⟨w,hw⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hna ⟨w,batchInj p₀ ((congrFun ta w).symm.trans hw)⟩
    · obtain rfl := List.mem_singleton.mp hz
      exact hnb ⟨w,batchInj p₀ ((congrFun te w).symm.trans hw)⟩
  exact (es hu).trans ((congrArg Q.glue.old (ep ha)).trans (eq (unused_cons.mpr ⟨ha,hnb⟩)))

theorem unusedPerm (F : Face W L) (p : s.Perm t) : unused F s = unused F t := by
  ext x
  simp only [unused,mem_ofPred_eq,p.mem_iff]

theorem Realized.permute [CompactSpace W.X] (loc : Localize.{u} d k q)
    (ex : Exchange.{u} d k q) (p : s.Perm t) (h : Realized F G f s) :
    Realized F G f t := by
  induction p generalizing Y M with
  | nil => exact h
  | swap => exact h.swap loc ex
  | trans _ _ ih jh => exact jh (ih h)
  | @cons a s t p ih =>
    obtain ⟨U,A,H,g,l,c,S,⟨b⟩,el,ap,tr,eq⟩ := h.detach
    have r : Realized F H g s := el ▸ realizedBatch b
    have at' : separate a t := fun w hw => ap w (p.mem_iff.mpr hw)
    apply ((ih r).attach loc at' S tr).change
    rwa [← unusedPerm F (p.cons a)]

private theorem recoverLabels {α β γ : Type*} (l : List (α × β)) (t : List (α × γ))
    (σ : Equiv.Perm (Fin l.length))
    (eq : t.map Prod.fst = List.ofFn ((fun j : Fin l.length => (l.get j).1) ∘ σ)) :
    ∃ u : Fin l.length ≃ Fin t.length,
      (∀ j, (u j).val = (σ.symm j).val) ∧
      ∀ j, (t.get (u j)).1 = (l.get j).1 := by
  have len : l.length = t.length := by
    simpa only [List.length_map,List.length_ofFn] using (congrArg List.length eq).symm
  let u := σ.symm.trans (finCongr len)
  refine ⟨u,fun j => rfl,?_⟩
  intro j
  have h : (σ.symm j).val < (t.map Prod.fst).length := by
    rw [List.length_map,← len]
    exact (σ.symm j).isLt
  have H := List.getElem_of_eq eq h
  rw [List.getElem_map,List.getElem_ofFn] at H
  exact H.trans (congrArg (fun z => (l.get z).1) (σ.apply_symm_apply j))

theorem moveFirst {A : Closed.{u} d} {C : Cobordism A L}
    (loc : Localize.{u} d k q) (ex : Exchange.{u} d k q)
    (H : HandleLayer C.outgoing G k q) (i : Index H) :
    ∃ (K : HandleLayer C.outgoing G k q) (v : Index H ≃ Index K),
      (v i).val + 1 = K.marks.length ∧
      (∀ j, (K.marks.get (v j)).1 = (H.marks.get j).1) ∧
      K.old ∘ C.incoming.map = H.old ∘ C.incoming.map := by
  let := C.compact
  let z : Index H := ⟨H.marks.length - 1,by have := i.isLt; omega⟩
  let σ := Equiv.swap z i
  let a := fun j : Index H => (H.marks.get j).1
  have hp : (H.marks.map Prod.fst).Perm (List.ofFn (a ∘ σ)) := by
    have he : List.ofFn a = H.marks.map Prod.fst :=
      List.ofFn_getElem_eq_map H.marks Prod.fst
    exact he ▸ (σ.ofFn_comp_perm a).symm
  obtain ⟨g,t,⟨b⟩,ht,eq⟩ := (realizedBatch H.handles).permute loc ex hp
  obtain ⟨v,hv,marks⟩ := recoverLabels H.marks t σ ht
  let K : HandleLayer C.outgoing G k q :=
    ⟨H.dim,H.cut,H.outgoing,g,t,b,H.afterStrip,H.extension⟩
  refine ⟨K,v,?_,marks,?_⟩
  · have len := congrArg List.length ht
    simp only [List.length_map,List.length_ofFn] at len
    change (v i).val + 1 = t.length
    rw [hv,len]
    have h : σ.symm i = z := by simp [σ]
    rw [h]
    change H.marks.length - 1 + 1 = H.marks.length
    have := i.isLt
    omega
  · funext x
    apply congrArg H.afterStrip
    apply eq
    refine ⟨(C.incoming.incl x).property,?_⟩
    rintro c hc ⟨w,hw⟩
    exact incomingSeparate C x _ hw.symm

/-- Assemble the cut from localization and adjacent exchange. -/
theorem reorderOfLocal
    (localize : ∀ {d k : ℕ}, 1 ≤ k → k < d → Localize.{u} d (k+1) (d-k))
    (exchange : ∀ {d k : ℕ}, 1 ≤ k → k < d → Exchange.{u} d (k+1) (d-k)) :
    reorderUpperType.{u} := by
  intro d k A B C hk hd P m i
  obtain ⟨H,v,first,marks,old⟩ :=
    moveFirst (localize hk hd) (exchange hk hd) P.upper (m.partner i)
  obtain ⟨N,X,J,S,K,u,ho,hc,_⟩ := splitFirst H (v (m.partner i)) first
  have base : K.old ∘ S.glue.old ∘ P.intermediate.incoming.map = C.incoming.map :=
    (congrArg (· ∘ P.intermediate.incoming.map) ho.symm).trans (old.trans P.upperBase)
  obtain ⟨I,hI,sep,cov⟩ := cutIncoming S K base
  let D : Cobordism A N := ⟨X,compactStep S,I,J,sep,cov⟩
  have hb : K.old ∘ D.incoming.map = C.incoming.map :=
    (congrArg (K.old ∘ ·) hI).trans base
  obtain ⟨L,r,hr,rel⟩ := relativeLayer (C := D) (B := C) K P.collars hb
  obtain ⟨w,hw⟩ := restrictPartner (m.partner.trans v) i
  dsimp only
  rw [← marks (m.partner i)]
  refine ⟨N,D,L,S,oldOpen S.endMap,hI.symm,?_,rfl,oldCoords S,C,K,w.trans u,id,
    hb,?_,identityDiffeo C.W,r,hr,rel⟩
  · change Disjoint _ (range I.map)
    rw [hI]
    exact awayIncoming S
  · intro j
    have ht := hc (w j)
    rw [hw j,Equiv.trans_apply,marks (m.partner j.val)] at ht
    exact ht

end JointTopology.ReorderData.Upper

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {a : Framing L k q}

section Restrict
variable {n : ℕ} {U V : Body.{u} n} {c : Wall k q → U.X} {P : Pushout U V c}

theorem squareOpen (r : ℝ) : IsOpen (square r) :=
  (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

theorem squareMono {r t : ℝ} (h : r ≤ t) : square r ⊆ square t :=
  fun _ p => ⟨p.1.trans_le h,p.2.trans_le h⟩

/-- Compactness gives a smaller square containing the support *and*
its image, even when the specified homeomorphism is only continuous. -/
theorem buffer (R : Rounding P) :
    ∃ r, R.support < r ∧ r < R.radius ∧
      ∀ p : angle R.radius, (R.change p).val ∈ square r ↔ p.val ∈ square r := by
  let A : Set Plane := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have ca : IsCompact A := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  let := isCompact_iff_compactSpace.mp ca
  let j : A → angle R.radius := fun p => ⟨p.val,
    ⟨(abs_le.mpr p.property.1.1).trans_lt R.small,
    (abs_le.mpr p.property.1.2).trans_lt R.small⟩,p.property.2⟩
  let g : A → ℝ := fun p =>
    max |(R.change (j p)).val.1| |(R.change (j p)).val.2|
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have cg : Continuous g := by unfold g; fun_prop
  have h0 := R.pos.le
  let z : A := ⟨(0,0),⟨⟨neg_nonpos.mpr h0,h0⟩,⟨neg_nonpos.mpr h0,h0⟩⟩,.inl le_rfl⟩
  obtain ⟨w,_,hw⟩ := isCompact_univ.exists_isMaxOn ⟨z,mem_univ z⟩ cg.continuousOn
  have hw' : g w < R.radius := by
    have h := (R.change (j w)).property
    have hv : ∀ z : Plane, z ∈ R.domain → z ∈ square R.radius := by
      intro z hz; rw [R.shape] at hz; exact hz.1
    have hw₁ := hv _ h
    exact max_lt hw₁.1 hw₁.2
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt R.small hw')
  obtain ⟨sr,wr⟩ := max_lt_iff.mp hr
  refine ⟨r,sr,hr',fun p => ?_⟩
  by_cases h : p.val ∈ square R.support
  · let y : A := ⟨p.val,⟨abs_le.mp h.1.le,abs_le.mp h.2.le⟩,p.property.2⟩
    have hy : g y ≤ g w := hw (mem_univ y)
    exact iff_of_true (max_lt_iff.mp (hy.trans_lt wr)) (squareMono sr.le h)
  · rw [R.fixed p h]

private theorem restrictProduct {D E : Set Plane} {r : ℝ} (i : D ⊆ E)
    (h : ∀ z : E, z.val ∈ square r → z.val ∈ D) (hr : D ⊆ square r)
    {X : Type*} [TopologicalSpace X] {p : Plots X}
    {f : Rim k q × E → X} (hf : openProduct (seamPlots k q E) p f) :
    openProduct (seamPlots k q D) p (f ∘ Prod.map id (Set.inclusion i)) := by
  have he : IsOpenEmbedding (Set.inclusion i) := by
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal,?_⟩
    rw [show range (Set.inclusion i) = Subtype.val ⁻¹' square r by
      ext x
      constructor
      · rintro ⟨y,rfl⟩
        exact hr y.property
      · intro hx
        exact ⟨⟨x.val,h x hx⟩,rfl⟩]
    exact (squareOpen r).preimage continuous_subtype_val
  refine ⟨hf.1.comp (IsOpenEmbedding.id.prodMap he),?_⟩
  intro z m s l x hx
  exact hf.2 _ m s ((Prod.map id (Set.inclusion i)) ∘ l) x rfl

theorem narrow (R : Rounding P) :
    ∃ (D : Rounding P) (r : ℝ), r < R.radius ∧ D.zone = R.zone ∧
      ∀ p, ∃ t, D.left p = R.left t ∧ t.2.val ∈ square r := by
  obtain ⟨r,sr,hr,h⟩ := buffer R
  let B := R.domain ∩ square r
  have ia : angle r ⊆ angle R.radius := fun _ p => ⟨squareMono hr.le p.1,p.2⟩
  have il : leftHalf r ⊆ leftHalf R.radius := fun _ p => ⟨squareMono hr.le p.1,p.2⟩
  have iq : quadrant r ⊆ quadrant R.radius := fun _ p => ⟨squareMono hr.le p.1,p.2⟩
  have ib : B ⊆ R.domain := inter_subset_left
  let e : angle r ≃ₜ B := {
    toFun := fun p => ⟨(R.change (inclusion ia p)).val,(R.change _).property,
      (h _).mpr p.property.1⟩
    invFun := fun p => ⟨(R.change.symm (inclusion ib p)).val,
      (h _).mp (by rw [Homeomorph.apply_symm_apply]; exact p.property.2),
      (R.change.symm _).property.2⟩
    left_inv := fun p => Subtype.ext (congrArg (Subtype.val : angle R.radius → Plane) (R.change.symm_apply_apply (inclusion ia p)))
    right_inv := fun p => Subtype.ext (congrArg (Subtype.val : R.domain → Plane) (R.change.apply_symm_apply (inclusion ib p)))
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  let D : Rounding P := {
    radius := r
    support := R.support
    pos := R.pos
    small := sr
    graph := R.graph
    smooth := R.smooth
    domain := B
    shape := by
      unfold B
      rw [R.shape]
      exact Set.ext fun p => ⟨fun z => ⟨z.2,z.1.2⟩,fun z => ⟨⟨squareMono hr.le z.1,z.2⟩,z.1⟩⟩
    change := e
    fixed := fun p hp => R.fixed (inclusion ia p) hp
    chart := R.chart ∘ Prod.map id (inclusion ib)
    product := restrictProduct (r := r) ib (fun z hz => ⟨z.property,hz⟩) inter_subset_right R.product
    left := R.left ∘ Prod.map id (inclusion il)
    right := R.right ∘ Prod.map id (inclusion iq)
    leftProduct := restrictProduct (r := r) il (fun z hz => ⟨hz,z.property.2⟩)
      (fun _ z => z.1) R.leftProduct
    rightProduct := restrictProduct (r := r) iq (fun z hz => ⟨hz,z.property.2⟩)
      (fun _ z => z.1) R.rightProduct
    leftFace := fun p => R.leftFace (Prod.map id (inclusion il) p)
    rightWall := fun p => R.rightWall (Prod.map id (inclusion iq) p)
    rightFree := fun p => R.rightFree (Prod.map id (inclusion iq) p)
    center := fun p => R.center (Prod.map id (inclusion iq) p)
    oldChart := fun p => R.oldChart (Prod.map id (inclusion il) p)
    blockChart := fun p => R.blockChart (Prod.map id (inclusion iq) p) }
  refine ⟨D,r,hr,?_,fun p => ⟨Prod.map id (inclusion il) p,rfl,p.2.property.1⟩⟩
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨Prod.map id (inclusion ib) p,hp,rfl⟩
  · rintro ⟨p,hp,rfl⟩
    have hsq := (h (R.change.symm p.2)).mpr (squareMono sr.le hp)
    rw [Homeomorph.apply_symm_apply] at hsq
    exact ⟨(p.1,⟨p.2.val,p.2.property,hsq⟩),hp,rfl⟩
end Restrict

theorem postAttachment (P : Attachment W Y (F.map ∘ a.a))
    (e : Y.X ≃ₜ Y.X) (he : IsDiffeomorphism Y.smooth Y.smooth e) :
    ∃ Q : Attachment W Y (F.map ∘ a.a),
      Q.old = e ∘ P.old ∧ Q.block = e ∘ P.block ∧ Q.rounding.zone = e '' P.rounding.zone ∧
      range Q.rounding.left = range P.rounding.left := by
  let Q : Pushout W Y (F.map ∘ a.a) :=
    ⟨e ∘ P.old,e ∘ P.block,e.isEmbedding.comp P.oldEmb,e.isEmbedding.comp P.blockEmb,
      fun x p => e.injective.eq_iff.trans (P.meet x p),by
        rw [show Sum.elim (e ∘ P.old) (e ∘ P.block) = e ∘ Sum.elim P.old P.block by
          funext x; cases x <;> rfl]
        exact e.isQuotientMap.comp P.quotientMap⟩
  let R := P.rounding
  let T : Rounding Q := {
    radius := R.radius
    support := R.support
    pos := R.pos
    small := R.small
    graph := R.graph
    smooth := R.smooth
    domain := R.domain
    shape := R.shape
    change := R.change
    fixed := R.fixed
    chart := e ∘ R.chart
    product := pullProduct (Y := Y) (W := Y) R.product e he
    left := R.left
    right := R.right
    leftProduct := R.leftProduct
    rightProduct := R.rightProduct
    leftFace := R.leftFace
    rightWall := R.rightWall
    rightFree := R.rightFree
    center := R.center
    oldChart := fun p => congrArg e (R.oldChart p)
    blockChart := fun p => congrArg e (R.blockChart p) }
  have zone : T.zone = e '' P.rounding.zone := by unfold Rounding.zone; rw [image_image]; rfl
  have off (x) (hx : e x ∉ T.zone) : x ∉ P.rounding.zone :=
    fun h => hx (zone.symm ▸ mem_image_of_mem _ h)
  have pl := diffeoPlots (W := Y) (Y := Y) he
  refine ⟨⟨Q,P.foot,T,?_,?_,?_⟩,rfl,rfl,zone,rfl⟩
  · intro x hx ha n s p z hz
    exact (P.original x (off _ hx) ha n s p z hz).trans (pl _ n s (P.old ∘ p) z rfl)
  · intro x hx ha n s p z hz
    exact (P.added x (off _ hx) ha n s p z hz).trans (pl _ n s (P.block ∘ p) z rfl)
  · intro x hx
    obtain ⟨U,r,oU,zu,pos,sub,j,l,t,hj,hl,ht,zero,side⟩ := P.glue x (off _ hx)
    refine ⟨U,r,oU,zu,pos,sub,e ∘ j,l,t,pullProduct (W := Y) (Y := Y) hj e he,
      hl,ht,zero,?_⟩
    intro p z hz
    exact ⟨congrArg e (side p z hz).1,fun s hs => congrArg e ((side p z hz).2 s hs)⟩

/-- The localization property, expressed entirely on the two
given smooth bodies. Expand the old coordinates near the foot. On the
surviving boundary undo this expansion by an ambient diffeomorphism. -/
def Squeeze (d k q : ℕ) : Prop :=
  ∀ {W Y : Body.{u} (d+1)} {L M : Closed.{u} d} {F : Face W L} {G : Face Y M}
    {a : Framing L k q} (S : Step F G a) (K : Set W.X), CompactSpace W.X →
    IsCompact K → Disjoint K (range (F.map ∘ a.a)) →
    ∀ r : ℝ, r < S.glue.rounding.radius →
    ∃ (f : W.X → W.X) (e : Y.X ≃ₜ Y.X),
      IsDiffeomorphism W.smooth W.smooth f ∧ IsDiffeomorphism Y.smooth Y.smooth e ∧
      (∀ z, f (F.map (a.a z)) = F.map (a.a z)) ∧
      (∀ p, e (S.glue.block p) = S.glue.block p) ∧
      (∀ x ∈ boundary W.smooth, e (S.glue.old (f x)) = S.glue.old x) ∧
      ∀ x ∈ K, ∀ t, t.2.val ∈ square r → f x ≠ S.glue.rounding.left t

theorem smallChart (squeeze : Squeeze.{u} d k q) [CompactSpace W.X]
    (S : Step F G a) {K : Set W.X} (ck : IsCompact K)
    (dk : Disjoint K (range (F.map ∘ a.a))) :
    ∃ T : Step F G a, T.endMap = S.endMap ∧ T.glue.block = S.glue.block ∧
      EqOn T.glue.old S.glue.old (boundary W.smooth) ∧
      Disjoint K (range T.glue.rounding.left) := by
  obtain ⟨R,r,hr,hz,hl⟩ := narrow S.glue.rounding
  let P : Attachment W Y (F.map ∘ a.a) :=
    ⟨S.glue.toPushout,S.glue.foot,R,
      fun x hx => S.glue.original x (by rwa [← hz]),
      fun x hx => S.glue.added x (by rwa [← hz]),
      fun z hx => S.glue.glue z (by rwa [← hz])⟩
  obtain ⟨f,e,hf,he,foot,block,base,miss⟩ := squeeze S K inferInstance ck dk r hr
  obtain ⟨Q,qo,qb,_,ql⟩ := pullAttachment (F := F) (G := F) (a := a) (b := a)
    P hf (funext fun z => (foot z).symm)
  obtain ⟨U,uo,ub,_,ul⟩ := postAttachment (F := F) (a := a) Q e he
  have same : U.block = S.glue.block := by
    rw [ub,qb]
    exact funext block
  have old : EqOn U.old S.glue.old (boundary W.smooth) := by
    rw [uo,qo]
    exact fun x hx => base x hx
  refine ⟨⟨U,S.endMap,?_,?_⟩,rfl,same,old,?_⟩
  · intro x
    exact (S.oldEnd x).trans (old (F.incl x.val).property).symm
  · intro z
    rw [same,S.newEnd]
  · change Disjoint K (range U.rounding.left)
    rw [ul]
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨p,rfl⟩
    obtain ⟨v,hv⟩ := ql p
    obtain ⟨t,ht,hs⟩ := hl v
    exact miss _ hx t hs (hv.symm.trans ht)

theorem chartCover (S : Step F G a) : range S.glue.rounding.chart ⊆
    S.glue.old '' range S.glue.rounding.left ∪ range S.glue.block := by
  rintro _ ⟨p,rfl⟩
  let R := S.glue.rounding
  let t := R.change.symm p.2
  by_cases h : 0 ≤ t.val.1
  · let b : Rim k q × leftHalf R.radius := (p.1,⟨t.val,t.property.1,h⟩)
    refine .inl ⟨_,mem_range_self b,?_⟩
    rw [R.oldChart]
    exact congrArg (fun v => R.chart (p.1,v)) (R.change.apply_symm_apply p.2)
  · let b : Rim k q × quadrant R.radius :=
      (p.1,⟨t.val,t.property.1,le_of_not_ge h,t.property.2.resolve_left h⟩)
    refine .inr ⟨R.right b,?_⟩
    rw [R.blockChart]
    exact congrArg (fun v => R.chart (p.1,v)) (R.change.apply_symm_apply p.2)

theorem avoidChart (S : Step F G a) {K : Set W.X}
    (dk : Disjoint K (range (F.map ∘ a.a)))
    (dl : Disjoint K (range S.glue.rounding.left)) :
    Disjoint (S.glue.old '' K) (range S.glue.rounding.chart) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ hc
  rcases chartCover S hc with ⟨y,hy,he⟩|⟨p,hp⟩
  · exact Set.disjoint_left.mp dl hx (S.glue.oldEmb.injective he ▸ hy)
  · obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp hp.symm
    exact Set.disjoint_left.mp dk hx ⟨w,hw⟩

theorem localizeOfSqueeze (sq : Squeeze.{u} d k q) : Localize.{u} d k q := by
  intro W Y L M F G a S K cw ck dk
  obtain ⟨T,_,_,ho,hl⟩ := smallChart sq S ck dk
  exact ⟨T,(avoidChart T dk hl).mono_right (image_subset_range _ _),
    fun x hx => ho hx.1⟩

/-- Localize the chart in a compact region containing the whole new
block and missing the image of the prescribed compact set. -/
theorem localContainer (sq : Squeeze.{u} d k q) [CompactSpace W.X]
    (S : Step F G a) {K : Set W.X} (ck : IsCompact K)
    (dk : Disjoint K (range (F.map ∘ a.a))) :
    ∃ (T : Step F G a) (B : Set Y.X), IsCompact B ∧
      range T.glue.block ∪ range T.glue.rounding.chart ⊆ B ∧
      EqOn T.glue.old S.glue.old (boundary W.smooth) ∧
      Disjoint B (T.glue.old '' K) := by
  let := W.smooth.topologicalManifold.hausdorff
  let := Y.smooth.topologicalManifold.hausdorff
  let := L.closed.1
  let := diskCompact k
  let := diskCompact q
  have cf : IsClosed (range (F.map ∘ a.a)) := by
    rw [range_comp]
    exact ((closedFoot a).isCompact.image (faceEmbedding F).continuous).isClosed
  obtain ⟨O,op,sub,cl⟩ := ck.exists_isOpen_closure_subset
    (cf.isOpen_compl.mem_nhdsSet.mpr dk.subset_compl_right)
  obtain ⟨T,_,_,ho,hl⟩ := smallChart sq S isClosed_closure.isCompact
    (Set.disjoint_left.mpr fun _ h => cl h)
  let B := range T.glue.block ∪ T.glue.old '' Oᶜ
  have h : range T.glue.block ∪ range T.glue.rounding.chart ⊆ B := by
    rintro y (hy | hy)
    · exact .inl hy
    rcases chartCover T hy with ⟨x,hx,rfl⟩|hb
    · exact .inr ⟨x,fun hv => Set.disjoint_left.mp hl (subset_closure hv) hx,rfl⟩
    · exact .inl hb
  refine ⟨T,B,(isCompact_range T.glue.blockEmb.continuous).union
    (op.isClosed_compl.isCompact.image T.glue.oldEmb.continuous),h,ho,?_⟩
  apply Set.disjoint_left.mpr
  rintro _ hy ⟨x,hx,rfl⟩
  rcases hy with ⟨p,hp⟩|⟨y,hy,he⟩
  · obtain ⟨w,hw,_⟩ := (T.glue.meet _ _).mp hp.symm
    exact Set.disjoint_left.mp dk hx ⟨w,hw⟩
  · exact hy (T.glue.oldEmb.injective he |>.symm ▸ sub hx)
def SeparatedExchange (d k q : ℕ) : Prop :=
  ∀ {U V T : Body.{u} (d+1)} {A B C : Closed.{u} d}
    {I : Face U A} {J : Face V B} {K : Face T C}
    {a b : Framing A k q} {b' : Framing B k q}
    (P : Step I J a) (Q : Step J K b'),
    CompactSpace U.X → Disjoint (range a.a) (range b.a) →
    J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a →
    ∀ (E D : Set T.X), IsClosed E → IsClosed D → Disjoint E D →
    Q.glue.old '' (range P.glue.block ∪ range P.glue.rounding.chart) ⊆ E →
    range Q.glue.block ∪ range Q.glue.rounding.chart ⊆ D →
    ∃ (Y : Body.{u} (d+1)) (M : Closed.{u} d) (G : Face Y M)
      (S : Step I G b) (a' : Framing M k q) (R : Step G K a'),
      G.map ∘ a'.a = S.glue.old ∘ I.map ∘ a.a ∧
      EqOn (R.glue.old ∘ S.glue.old) (Q.glue.old ∘ P.glue.old) (unused I [a,b])

theorem exchangeOfSqueeze (sq : Squeeze.{u} d k q)
    (sep : SeparatedExchange.{u} d k q) : Exchange.{u} d k q := by
  intro U V T A B C I J K a b b' P Q cu ab tr
  let := T.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  have cb : IsCompact (range (I.map ∘ b.a)) := by
    rw [range_comp]
    exact (closedFoot b).isCompact.image (faceEmbedding I).continuous
  have dis : Disjoint (range (I.map ∘ b.a)) (range (I.map ∘ a.a)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
    exact Set.disjoint_left.mp ab.symm (mem_range_self z) ⟨w,faceInj I hw⟩
  obtain ⟨P',E,ce,pe,eq,dE⟩ := localContainer sq P cb dis
  have tr' : J.map ∘ b'.a = P'.glue.old ∘ I.map ∘ b.a :=
    funext fun z => (congrFun tr z).trans (eq (I.incl (b.a z)).property).symm
  have db : Disjoint E (range (J.map ∘ b'.a)) := by
    rw [tr',range_comp]
    exact dE
  let p := Batch.start (F := I) (k := k) (q := q) I id (identityDiffeo U) rfl
  let := batchCompact (Batch.add p a a P' rfl (by simp) (by simp))
  obtain ⟨Q',D,cd,qd,eq',dD⟩ := localContainer sq Q ce db
  obtain ⟨Y,M,G,S,a',R,ta,h⟩ := sep P' Q' cu ab tr' (Q'.glue.old '' E) D
    (ce.image Q'.glue.oldEmb.continuous).isClosed cd.isClosed dD.symm (image_mono pe) qd
  refine ⟨Y,M,G,S,a',R,ta,?_⟩
  intro x hx
  have hx' := unused_cons.mp hx
  have bd : P'.glue.old x ∈ boundary V.smooth := by
    apply unusedBoundary (Batch.add p a a P' rfl (by simp) (by simp)) (x := x)
    exact unused_cons.mpr ⟨⟨hx.1,by simp⟩,hx'.2⟩
  exact (h hx).trans ((eq' bd).trans (congrArg Q.glue.old (eq hx.1)))

end JointTopology.ReorderData.Upper

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology SmoothManifolds Filter
universe u
variable {k q : ℕ}
section Swap
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- The identical marked quotient can be formed in the other order.
Given the first new pushout, the last pushout has the original final
body and the original block maps. This part is purely topological. -/
theorem swapPushout (P : Pushout U V a) (Q : Pushout V T (P.old ∘ b))
    (S : Pushout U B b) [CompactSpace B.X] :
    ∃ R : Pushout B T (S.old ∘ a), R.old ∘ S.old = Q.old ∘ P.old ∧
      R.old ∘ S.block = Q.block ∧ R.block = Q.old ∘ P.block := by
  let j := Q.old ∘ P.old
  let i := Q.old ∘ P.block
  let g := Sum.elim j Q.block
  let s := Sum.elim S.old S.block
  have ej := Q.oldEmb.comp P.oldEmb
  have ei := Q.oldEmb.comp P.blockEmb
  have mix (x t) : S.old x = S.block t ↔ j x = Q.block t := by
    rw [S.meet,show j x = Q.old (P.old x) from rfl,Q.meet]
    simp only [Function.comp_apply,P.oldEmb.injective.eq_iff]
  have eq : ∀ x y, s x = s y ↔ g x = g y := by
    rintro (x|x) (y|y)
    · exact S.oldEmb.injective.eq_iff.trans ej.injective.eq_iff.symm
    · exact mix x y
    · exact eq_comm.trans ((mix y x).trans eq_comm)
    · exact S.blockEmb.injective.eq_iff.trans Q.blockEmb.injective.eq_iff.symm
  have hs : IsQuotientMap s := S.quotientMap
  have cg : Continuous g := continuous_sum_dom.mpr ⟨ej.continuous,Q.blockEmb.continuous⟩
  let e := g ∘ Function.surjInv hs.surjective
  have comm : e ∘ s = g := funext fun x =>
    (eq _ _).mp (Function.rightInverse_surjInv hs.surjective (s x))
  have ce : Continuous e := hs.continuous_iff.mpr (comm.symm ▸ cg)
  have inj : Function.Injective e := by
    intro x y hxy
    obtain ⟨p,rfl⟩ := hs.surjective x
    obtain ⟨z,rfl⟩ := hs.surjective y
    exact (eq p z).mpr ((congrFun comm p).symm.trans (hxy.trans (congrFun comm z)))
  have eo (x) : e (S.old x) = Q.old (P.old x) := congrFun comm (.inl x)
  have eb (p) : e (S.block p) = Q.block p := congrFun comm (.inr p)
  have meet (x p) : e x = i p ↔ ∃ z, S.old (a z) = x ∧ wall z = p := by
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := S.quotientMap.surjective x
      cases v with
      | inl y =>
        change S.old y = x at hv
        subst x
        obtain ⟨z,hz,hp⟩ := (P.meet y p).mp (Q.oldEmb.injective ((eo y).symm.trans hx))
        exact ⟨z,congrArg S.old hz,hp⟩
      | inr t =>
        change S.block t = x at hv
        subst x
        obtain ⟨w,hw,ht⟩ := (Q.meet (P.block p) t).mp (hx.symm.trans (eb t))
        obtain ⟨z,hz,hp⟩ := (P.meet (b w) p).mp hw
        exact ⟨z,(S.meet _ _).mpr ⟨w,hz.symm,ht⟩,hp⟩
    · rintro ⟨z,rfl,rfl⟩
      exact (eo _).trans (congrArg Q.old ((P.meet _ _).mpr ⟨z,rfl,rfl⟩))
  have sur : Function.Surjective (Sum.elim e i) := by
    intro y
    obtain ⟨v,hv⟩ := Q.quotientMap.surjective y
    cases v with
    | inr p => exact ⟨.inl (S.block p),(eb p).trans hv⟩
    | inl x =>
      obtain ⟨u,hu⟩ := P.quotientMap.surjective x
      cases u with
      | inl z => exact ⟨.inl (S.old z),(eo z).trans ((congrArg Q.old hu).trans hv)⟩
      | inr p => exact ⟨.inr p,(congrArg Q.old hu).trans hv⟩
  let := diskCompact k
  let := diskCompact q
  let := T.smooth.topologicalManifold.hausdorff
  have quot := IsQuotientMap.of_surjective_continuous sur
    (continuous_sum_dom.mpr ⟨ce,ei.continuous⟩)
  exact ⟨⟨e,i,(ce.isClosedEmbedding inj).isEmbedding,ei,meet,quot⟩,funext eo,funext eb,rfl⟩

theorem swapDisjoint (P : Pushout U V a) (Q : Pushout V T (P.old ∘ b))
    (hab : Disjoint (range a) (range b)) :
    Disjoint (range (Q.old ∘ P.block)) (range Q.block) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨t,h⟩
  obtain ⟨w,hw,_⟩ := (Q.meet _ _).mp h.symm
  obtain ⟨z,hz,_⟩ := (P.meet (b w) p).mp hw
  exact Set.disjoint_left.mp hab ⟨z,hz⟩ (mem_range_self w)

end Swap
variable {d : ℕ} {X : Type u} [TopologicalSpace X]

/-- Smooth plots determine the boundary as well as the transition
germs, so a cover by local half-space tests suffices. -/
theorem assembleLocal [T2Space X] [SecondCountableTopology X] (P : Plots X)
    (cover : ∀ x : X, ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c) :
    ∃ S : Manifold (d+1) .halfSpace X,
      ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s),
        charts S s p x ↔ P s p x := by
  let A := {c : DGlue.HalfChart d X | DGlue.Tests P c}
  let B := {x | ∃ c ∈ A, x ∈ c.source ∧
    (c x).val ∈ BoundaryData.modelFace (d+1) .halfSpace}
  have cov : AtlasData.IsAtlas A := by
    intro x
    obtain ⟨c,hx,hc⟩ := cover x
    exact ⟨c,hc,hx⟩
  have marks : ∀ c ∈ A, ∀ x ∈ c.source,
      x ∈ B ↔ (c x).val ∈ BoundaryData.modelFace (d+1) .halfSpace := by
    intro c hc x hx
    refine ⟨?_,fun h => ⟨c,hc,hx,h⟩⟩
    rintro ⟨e,he,hy,h⟩
    exact (modelFace_chart_independent e c x hy hx
      (transitionPlots he hc hy hx) (transitionPlots hc he hx hy)).mp h
  obtain ⟨S,_,_,hs⟩ := DGlue.assemble P B cov (fun _ h => h) marks
    (fun _ hc _ he _ _ hx hy => transitionPlots hc he hx hy)
  exact ⟨S,hs⟩

theorem openPart {Y : Type u} [TopologicalSpace Y] [Nonempty X]
    {i : X → Y} (hi : IsEmbedding i) {O : Set X} (ho : IsOpen O)
    (op : IsOpen (i '' O)) :
    ∃ r : OpenPartialHomeomorph X Y, ⇑r = i ∧ r.source = O ∧ r.target = i '' O := by
  have hmap : IsOpenMap (O.domRestrict i) := by
    intro t ht
    obtain ⟨A,hA,eq⟩ := hi.isInducing.image_eq_isOpen_inter_range
      (ho.isOpenMap_subtype_val _ ht)
    change IsOpen ((i ∘ Subtype.val) '' t)
    rw [image_comp]
    have sub : i '' (Subtype.val '' t) ⊆ i '' O :=
      image_mono (by rintro _ ⟨x,_,rfl⟩; exact x.property)
    rw [eq] at sub ⊢
    rw [show A ∩ range i = A ∩ i '' O from le_antisymm
      (subset_inter inter_subset_left sub) (inter_subset_inter_right _ (image_subset_range _ _))]
    exact hA.inter op
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict
    (hi.injective.injOn.toPartialEquiv i O) hi.continuous.continuousOn hmap ho,rfl,rfl,rfl⟩

variable {U T : Body.{u} (d+1)}

theorem localTest (P : Plots X) (U : Body.{u} (d+1)) (r : OpenPartialHomeomorph X U.X)
    (h : ∀ {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s),
      p x ∈ r.source → (P s p x ↔ ContinuousAt p x ∧ charts U.smooth s (r ∘ p) x))
    (x : X) (hx : x ∈ r.source) :
    ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c := by
  obtain ⟨c,hc,tc,_⟩ := DGlue.standard U.smooth (r x)
  refine ⟨r.trans c,⟨hx,hc⟩,?_⟩
  intro n s p y hy
  exact (h s p y hy.1).trans (and_congr_right fun hp =>
    (tc s (r ∘ p) y hy.2).trans (and_iff_right ((r.continuousAt hy.1).comp hp)))

/-- Smooth the intermediate subspace by charts from the old body via i
and charts of the final body via e. Only the overlap needs a comparison. -/
theorem subbodyAtlas [T2Space X] [SecondCountableTopology X] [Nonempty X] [Nonempty U.X]
    {i : U.X → X} {e : X → T.X} (hi : IsEmbedding i) (he : IsEmbedding e)
    {O : Set U.X} {D : Set X} (ho : IsOpen O) (hd : IsOpen D)
    (hoi : IsOpen (i '' O)) (hde : IsOpen (e '' D))
    (cover : ∀ y, y ∈ i '' O ∨ y ∈ D)
    (agree : ∀ z ∈ O, i z ∈ D → matchesAt (charts U.smooth) (charts T.smooth) (e ∘ i) z) :
    ∃ S : Manifold (d+1) .halfSpace X,
      (∀ z ∈ O, matchesAt (charts U.smooth) (charts S) i z) ∧
      (∀ y ∈ D, matchesAt (charts S) (charts T.smooth) e y) := by
  obtain ⟨a,ea,sa,ta⟩ := openPart hi ho hoi
  obtain ⟨b,eb,sb,_⟩ := openPart he hd hde
  let P : Plots X := fun s p x =>
    ContinuousAt p x ∧ (p x ∈ a.target → charts U.smooth s (a.symm ∘ p) x) ∧
      (p x ∈ D → charts T.smooth s (e ∘ p) x)
  have both {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (ha : p x ∈ a.target) (hb : p x ∈ D) (hp : ContinuousAt p x) :
      charts U.smooth s (a.symm ∘ p) x ↔ charts T.smooth s (e ∘ p) x := by
    have eq (y) (hy : y ∈ a.target) : i (a.symm y) = y := by rw [← ea]; exact a.right_inv hy
    have h := agree (a.symm (p x)) (sa ▸ a.map_target ha) (by rwa [eq _ ha])
    refine (h n s (a.symm ∘ p) x rfl).trans (DGlue.chartsCongr T.smooth ?_)
    filter_upwards [hp.eventually (a.open_target.eventually_mem ha)] with y hy
    exact congrArg e (eq _ hy)
  have l {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (ha : p x ∈ a.target) : P s p x ↔ ContinuousAt p x ∧ charts U.smooth s (a.symm ∘ p) x :=
    ⟨fun h => ⟨h.1,h.2.1 ha⟩,fun h => ⟨h.1,fun _ => h.2,fun hb => (both s p x ha hb h.1).mp h.2⟩⟩
  have r {n : ℕ} (s : Set (ModelData.Euclidean n)) (p : s → X) (x : s)
      (hb : p x ∈ D) : P s p x ↔ charts T.smooth s (e ∘ p) x :=
    ⟨fun h => h.2.2 hb,fun h =>
      have hp := he.isInducing.continuousAt_iff.mpr h.1
      ⟨hp,fun ha => (both s p x ha hb hp).mpr h,fun _ => h⟩⟩
  have cov (x : X) : ∃ c : DGlue.HalfChart d X, x ∈ c.source ∧ DGlue.Tests P c := by
    rcases cover x with hx|hx
    · exact localTest P U a.symm l x (ta.symm ▸ hx : x ∈ a.target)
    · refine localTest P T b ?_ x (sb.symm ▸ hx)
      intro n s p y hy
      rw [eb]
      exact (r s p y (sb ▸ hy)).trans
        ⟨fun h => ⟨he.isInducing.continuousAt_iff.mpr h.1,h⟩,fun h => h.2⟩
  obtain ⟨S,hs⟩ := assembleLocal P cov
  refine ⟨S,?_,fun y hy n s p x hx => (hs s p x).trans (r s p x (hx.symm ▸ hy))⟩
  intro z hz n s p x hx
  have ha : p x ∈ a.source := by rwa [sa,hx]
  have ht : (i ∘ p) x ∈ a.target := by rw [← ea]; exact a.map_source ha
  change charts U.smooth s p x ↔ charts S s (i ∘ p) x
  rw [hs,l _ _ _ ht]
  by_cases hp : ContinuousAt p x
  case neg => exact iff_of_false (fun h => hp h.1) (fun h => hp (hi.isInducing.continuousAt_iff.mpr h.1))
  have eq : a.symm ∘ (i ∘ p) =ᶠ[𝓝 x] p := by
    rw [← ea]
    filter_upwards [hp.eventually (a.open_source.eventually_mem ha)] with y hy
    exact a.left_inv hy
  rw [DGlue.chartsCongr U.smooth eq]
  exact ⟨fun h => ⟨hi.continuous.continuousAt.comp h.1,h⟩,fun h => h.2⟩

section Intermediate
variable {h r : ℕ} {V B : Body.{u} (d+1)}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Cut out the first block while retaining its attaching wall.
Separated closed neighborhoods of the two modifications let the
two smooth structures cover the resulting intermediate space. -/
theorem intermediateBody [CompactSpace U.X] [Nonempty U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    {K J : Set T.X} (ck : IsClosed K) (cj : IsClosed J) (dis : Disjoint K J)
    (pk : range (Q.old ∘ P.block) ⊆ K) (qj : range Q.block ⊆ J)
    (pz : Q.old '' P.rounding.zone ⊆ K) (qz : Q.rounding.zone ⊆ J) :
    ∃ (B : Body.{u} (d+1)) (S : Pushout U B b) (R : Pushout B T (S.old ∘ a)),
      CompactSpace B.X ∧ R.old ∘ S.old = Q.old ∘ P.old ∧ R.old ∘ S.block = Q.block ∧
      R.block = Q.old ∘ P.block ∧
      (∀ z, Q.old (P.old z) ∉ J → matchesAt (charts U.smooth) (charts B.smooth) S.old z) ∧
      (∀ x, R.old x ∉ K → matchesAt (charts B.smooth) (charts T.smooth) R.old x) := by
  let := T.smooth.topologicalManifold.hausdorff
  let := T.smooth.topologicalManifold.secondCountable
  let := diskCompact h
  let := diskCompact r
  let j := Q.old ∘ P.old
  have hj : IsEmbedding j := Q.oldEmb.comp P.oldEmb
  let E := range j ∪ range Q.block
  let e : E → T.X := Subtype.val
  let i : U.X → E := fun z => ⟨j z,.inl (mem_range_self z)⟩
  let g : Handle h r → E := fun p => ⟨Q.block p,.inr (mem_range_self p)⟩
  have he : IsEmbedding e := IsEmbedding.subtypeVal
  have hi : IsEmbedding i := he.of_comp_iff.mp hj
  have hg : IsEmbedding g := he.of_comp_iff.mp Q.blockEmb
  let : Nonempty E := Nonempty.map i inferInstance
  have compact : IsCompact E :=
    (isCompact_range hj.continuous).union (isCompact_range Q.blockEmb.continuous)
  let : CompactSpace E := isCompact_iff_compactSpace.mp compact
  let O := j ⁻¹' Jᶜ
  let D := e ⁻¹' Kᶜ
  have hO : IsOpen O := cj.isOpen_compl.preimage hj.continuous
  have hD : IsOpen D := ck.isOpen_compl.preimage he.continuous
  have oi : i '' O = e ⁻¹' Jᶜ := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      obtain ⟨z,hz⟩ := Or.resolve_right x.property (fun h => hx (qj h))
      exact ⟨z,show j z ∉ J by rw [hz]; exact hx,Subtype.ext hz⟩
  have de : e '' D = Kᶜ := by
    apply image_preimage_eq_of_subset
    intro t ht
    have hm : t ∈ E := by
      obtain ⟨y,hy⟩ := Q.quotientMap.surjective t
      cases y with
      | inr p => exact .inr ⟨p,hy⟩
      | inl y =>
        obtain ⟨x,hx⟩ := P.quotientMap.surjective y
        cases x with
        | inl z => exact .inl ⟨z,(congrArg Q.old hx).trans hy⟩
        | inr p => exact (ht (pk ⟨p,(congrArg Q.old hx).trans hy⟩)).elim
    exact ⟨⟨t,hm⟩,rfl⟩
  have cov (x : E) : x ∈ i '' O ∨ x ∈ D := by
    rw [oi]
    exact or_iff_not_imp_right.mpr fun hn =>
      Set.disjoint_left.mp dis (not_not.mp (show ¬ e x ∉ K from hn))
  have agree (z : U.X) (hz : z ∈ O) (hd : i z ∈ D) :
      matchesAt (charts U.smooth) (charts T.smooth) (e ∘ i) z := by
    have ha : z ∉ range a := by
      rintro ⟨w,rfl⟩
      exact hd (pk ⟨wall w,congrArg Q.old ((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩)
    have hb : P.old z ∉ range (P.old ∘ b) := by
      rintro ⟨w,hw⟩
      exact hz (qj ⟨wall w,((Q.meet _ _).mpr ⟨w,hw,rfl⟩).symm⟩)
    intro n s p x hx
    exact (P.original z (fun h => hd (pz ⟨_,h,rfl⟩)) ha n s p x hx).trans
      (Q.original _ (fun h => hz (qz h)) hb n s (P.old ∘ p) x (congrArg P.old hx))
  obtain ⟨A,l,t⟩ := subbodyAtlas (U := U) (T := T) hi he hO hD
    (oi.symm ▸ cj.isOpen_compl.preimage he.continuous) (de.symm ▸ ck.isOpen_compl) cov agree
  let B : Body.{u} (d+1) := ⟨E,.halfSpace,A⟩
  have meet (z p) : i z = g p ↔ ∃ w, b w = z ∧ wall w = p := by
    rw [← he.injective.eq_iff]
    change Q.old (P.old z) = Q.block p ↔ _
    rw [Q.meet]
    simp only [Function.comp_apply,P.oldEmb.injective.eq_iff]
  have sur : Function.Surjective (Sum.elim i g) := by
    intro x
    rcases x.property with ⟨z,hz⟩|⟨p,hp⟩
    · exact ⟨.inl z,Subtype.ext hz⟩
    · exact ⟨.inr p,Subtype.ext hp⟩
  let S : Pushout U B b := ⟨i,g,hi,hg,meet,IsQuotientMap.of_surjective_continuous sur
    (continuous_sum_dom.mpr ⟨hi.continuous,hg.continuous⟩)⟩
  let : CompactSpace B.X := isCompact_iff_compactSpace.mp compact
  obtain ⟨R,base,eb,block⟩ := swapPushout P.toPushout Q.toPushout S
  refine ⟨B,S,R,inferInstance,base,eb,block,l,?_⟩
  have eq : R.old = e := by
    funext x
    obtain ⟨y,rfl⟩ := sur x
    cases y with
    | inl z => exact congrFun base z
    | inr p => exact congrFun eb p
  rw [eq]
  exact t

end Intermediate

section Lift
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Recover a product chart before attachment from an open chart in
the final body which misses the entire new block. -/
theorem liftProduct (P : Pushout U V a)
    {Z : Type*} [TopologicalSpace Z] {p : Plots Z} {j : Z → V.X}
    (hj : openProduct p (charts V.smooth) j)
    (miss : ∀ z, j z ∉ range P.block)
    (agree : ∀ x, P.old x ∈ range j → matchesAt (charts U.smooth) (charts V.smooth) P.old x) :
    ∃ l : Z → U.X, openProduct p (charts U.smooth) l ∧ P.old ∘ l = j := by
  have h (z) : j z ∈ range P.old := by
    obtain ⟨x,hx⟩ := P.quotientMap.surjective (j z)
    cases x with
    | inl y => exact ⟨y,hx⟩
    | inr y => exact (miss z ⟨y,hx⟩).elim
  choose l hl using h
  have eq : P.old ∘ l = j := funext hl
  refine ⟨l,⟨⟨P.oldEmb.of_comp_iff.mp (eq.symm ▸ hj.1.isEmbedding),?_⟩,?_⟩,eq⟩
  · have e : range l = P.old ⁻¹' range j := by
      rw [← eq,range_comp,preimage_image_eq _ P.oldEmb.injective]
    rw [e]
    exact hj.1.isOpen_range.preimage P.oldEmb.continuous
  · intro z m s g t ht
    refine (hj.2 z m s g t ht).trans ?_
    rw [← eq]
    exact (agree _ ⟨z,(hl z).symm⟩ m s (l ∘ g) t (congrArg l ht)).symm

theorem pullRounding (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {E D : Set T.X} (dis : Disjoint E D)
    (pe : Q.old '' (range P.block ∪ range P.rounding.chart) ⊆ E)
    (qd : range Q.block ∪ range Q.rounding.chart ⊆ D)
    (regular : ∀ x, R.old x ∉ E → matchesAt (charts B.smooth) (charts T.smooth) R.old x) :
    ∃ C : Rounding S, C.zone = R.old ⁻¹' Q.rounding.zone := by
  let A := Q.rounding
  have left (p) : Q.old (A.left p) ∈ D :=
    qd (.inr ⟨_,(A.oldChart p).symm⟩)
  have chart (p) : A.chart p ∈ D := qd (.inr (mem_range_self p))
  obtain ⟨l,hl,el⟩ := liftProduct P.toPushout A.leftProduct
    (fun p h => Set.disjoint_left.mp dis (pe ⟨_,.inl h,rfl⟩) (left p)) (by
      rintro x ⟨p,hp⟩
      have off : P.old x ∉ range P.block ∪ range P.rounding.chart :=
        fun h => Set.disjoint_left.mp dis (pe ⟨_,h,rfl⟩) (hp ▸ left p)
      apply P.original
      · exact fun h => off (.inr (image_subset_range _ _ h))
      · rintro ⟨z,rfl⟩
        exact off (.inl ⟨_,((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩))
  obtain ⟨j,hj,ej⟩ := liftProduct R A.product (by
      intro p
      rw [block]
      rintro ⟨z,hz⟩
      exact Set.disjoint_left.mp dis (pe ⟨_,.inl (mem_range_self z),hz⟩) (chart p))
    (by
      rintro x ⟨p,hp⟩
      exact regular x (fun h => Set.disjoint_left.mp dis h (hp ▸ chart p)))
  let C : Rounding S := {
    radius := A.radius
    support := A.support
    pos := A.pos
    small := A.small
    graph := A.graph
    smooth := A.smooth
    domain := A.domain
    shape := A.shape
    change := A.change
    fixed := A.fixed
    chart := j
    product := hj
    left := l
    right := A.right
    leftProduct := hl
    rightProduct := A.rightProduct
    leftFace := fun p => (sameBoundary hl A.leftProduct p).trans (A.leftFace p)
    rightWall := A.rightWall
    rightFree := A.rightFree
    center := A.center
    oldChart := fun p => R.oldEmb.injective ((congrFun base _).trans
      ((congrArg Q.old (congrFun el p)).trans ((A.oldChart p).trans (congrFun ej _).symm)))
    blockChart := fun p => R.oldEmb.injective ((congrFun eb (A.right p)).trans
      ((A.blockChart p).trans (congrFun ej _).symm)) }
  have hz : R.old '' C.zone = Q.rounding.zone := by
    unfold Rounding.zone
    rw [image_image]
    change (R.old ∘ j) '' _ = _
    rw [ej]
  exact ⟨C,by rw [← hz,preimage_image_eq _ R.oldEmb.injective]⟩

end Lift
section RoundingTransfer
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}
theorem swapRounding (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (block : R.block = Q.old ∘ P.block)
    (left : ∀ p, P.rounding.left p ∉ range b ∧
      S.old (P.rounding.left p) ∉ S.rounding.zone)
    (chart : ∀ p, P.rounding.chart p ∉ range (P.old ∘ b) ∧
      Q.old (P.rounding.chart p) ∉ Q.rounding.zone) :
    ∃ D : Rounding R, D.zone = Q.old '' P.rounding.zone ∧
      Disjoint D.zone Q.rounding.zone := by
  let C := P.rounding
  let D : Rounding R := {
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
    chart := Q.old ∘ C.chart
    product := carryProduct Q C.product chart
    left := S.old ∘ C.left
    right := C.right
    leftProduct := carryProduct S C.leftProduct left
    rightProduct := C.rightProduct
    leftFace := fun p => (sameBoundary (carryProduct S C.leftProduct left) C.leftProduct p).trans (C.leftFace p)
    rightWall := C.rightWall
    rightFree := C.rightFree
    center := C.center
    oldChart := fun p => (congrFun base _).trans (congrArg Q.old (C.oldChart p))
    blockChart := fun p => (congrFun block _).trans (congrArg Q.old (C.blockChart p)) }
  refine ⟨D,?_,?_⟩
  · unfold Rounding.zone
    rw [image_image]
    rfl
  · apply Set.disjoint_left.mpr
    rintro _ ⟨p,_,rfl⟩
    exact (chart p).2

end RoundingTransfer

section SignedTransfer
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- One-sided bands are open relative to the half interval. -/
theorem heightInclusion {w t : ℝ} (ht : t ≤ w) :
    IsOpenEmbedding (fun x : Ico (0:ℝ) t =>
      (⟨x.val,x.property.1,x.property.2.trans_le ht⟩ : Ico (0:ℝ) w)) := by
  let f := fun x : Ico (0:ℝ) t => (⟨x.val,x.property.1,x.property.2.trans_le ht⟩ :
    Ico (0:ℝ) w)
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  have eq : range f = Subtype.val ⁻¹' Iio t := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property.2
    · intro h
      exact ⟨⟨x.val,x.property.1,h⟩,rfl⟩
  exact ⟨ef,eq.symm ▸ isOpen_Iio.preimage continuous_subtype_val⟩

/-- Shrink a signed collar at a wall point so that both its old
half and the signed chart stay inside the indicated regular loci. -/
theorem swapSigned (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (block : R.block = Q.old ∘ P.block)
    (z : Wall k q) (hz : P.old (a z) ∉ P.rounding.zone)
    (hs : ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone)
    (hq : ∀ᶠ y in 𝓝 (P.old (a z)), y ∉ range (P.old ∘ b) ∧ Q.old y ∉ Q.rounding.zone) :
    signedPatch R z := by
  obtain ⟨A,w,op,ha,hw,inside,j,l,g,hj,hl,hg,center,sides⟩ := P.glue z hz
  let u : A := ⟨z,ha⟩
  let t : Ico (0:ℝ) w := ⟨0,le_rfl,hw⟩
  let o : Ioo (-w) w := ⟨0,neg_lt_zero.mpr hw,hw⟩
  have a0 : l (u,t) = a z := (center (u,t) rfl).1
  have b0 : j (u,o) = P.old (a z) := (sides (u,t) o rfl).1.trans (congrArg P.old a0)
  rw [← a0] at hs
  rw [← b0] at hq
  obtain ⟨A₁,I,op₁,hu₁,oi,ht,h₁⟩ := mem_nhds_prod_iff'.mp
    ((hl.1.continuous.continuousAt (x := (u,t))).eventually hs)
  obtain ⟨A₂,J,op₂,hu₂,oj,ho,h₂⟩ := mem_nhds_prod_iff'.mp
    ((hj.1.continuous.continuousAt (x := (u,o))).eventually hq)
  obtain ⟨δ,hδ,hI⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds ht)
  obtain ⟨ε,hε,hJ⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds ho)
  let D := Subtype.val '' (A₁ ∩ A₂)
  have od : IsOpen D := op.isOpenEmbedding_subtypeVal.isOpenMap _ (op₁.inter op₂)
  have sub : D ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i : D → A := fun x => ⟨x.val,sub x.property⟩
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.restrict (show MapsTo id D A from sub) od
  have im (x : D) : i x ∈ A₁ ∩ A₂ := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [show i x = y from Subtype.ext he.symm]
    exact hy
  let v := min w (min δ ε)
  have hv : 0 < v := lt_min hw (lt_min hδ hε)
  have vw : v ≤ w := min_le_left _ _
  let pos : Ico (0:ℝ) v → Ico (0:ℝ) w := fun x =>
    ⟨x.val,x.property.1,x.property.2.trans_le vw⟩
  let full : Ioo (-v) v → Ioo (-w) w := fun x =>
    ⟨x.val,Ioo_subset_Ioo (neg_le_neg vw) vw x.property⟩
  have ofull : IsOpenEmbedding full := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-v) v) (Ioo (-w) w) from Ioo_subset_Ioo (neg_le_neg vw) vw)
    isOpen_Ioo
  let p := Prod.map i pos
  let f := Prod.map i full
  have ep : IsOpenEmbedding p := hi.prodMap (heightInclusion vw)
  have ef : IsOpenEmbedding f := hi.prodMap ofull
  have il (x : D × Ico (0:ℝ) v) : p x ∈ A₁ ×ˢ I := by
    refine ⟨(im x.1).1,hI ?_⟩
    change dist x.2.val 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.property.1]
    exact x.2.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ij (x : Band D v) : f x ∈ A₂ ×ˢ J := by
    refine ⟨(im x.1).2,hJ ?_⟩
    change dist x.2.val 0 < ε
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr x.2.property).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨D,v,od,⟨u,⟨hu₁,hu₂⟩,rfl⟩,hv,sub.trans inside,
    Q.old ∘ (j ∘ f), S.old ∘ (l ∘ p),g ∘ p,
    carryProduct Q ⟨hj.1.comp ef,?_⟩ (fun x => h₂ (ij x)),
    carryProduct S ⟨hl.1.comp ep,?_⟩ (fun x => h₁ (il x)),
    ⟨hg.1.comp ep,?_⟩,?_,?_⟩
  · intro y n s v x _
    exact hj.2 _ n s (f ∘ v) x rfl
  · intro y n s v x _
    exact hl.2 _ n s (p ∘ v) x rfl
  · intro y n s v x _
    exact hg.2 _ n s (p ∘ v) x rfl
  · intro x he
    exact ⟨congrArg S.old (center (p x) he).1,(center (p x) he).2⟩
  · intro x y he
    have hxy := sides (p x) (full y) he
    exact ⟨(congrArg Q.old hxy.1).trans (congrFun base _).symm,
      fun t ht => (congrArg Q.old (hxy.2 (full t) ht)).trans (congrFun block _).symm⟩

end SignedTransfer


section SignedLift
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

theorem shrinkSigned (P : Pushout U V a) (z : Wall k q) (hz : signedPatch P z)
    {L : Set U.X} {H : Set V.X} (hs : L ∈ 𝓝 (a z)) (hq : H ∈ 𝓝 (P.old (a z))) :
  ∃ (O : Set (Wall k q)) (r : ℝ), IsOpen O ∧ z ∈ O ∧ 0 < r ∧
    O ⊆ {p | ‖p.2.val‖ < 1} ∧
    ∃ (j : Band O r → V.X)
      (l : O × Ico (0 : ℝ) r → U.X) (h : O × Ico (0 : ℝ) r → Handle k q),
      openProduct (bandPlots O r) (charts V.smooth) j ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (charts U.smooth) l ∧
      openProduct (ambient (fun p => (p.1.val.1.val, p.1.val.2.val, p.2.val)))
        (handlePlots k q) h ∧
      (∀ x, l x ∈ L) ∧ (∀ x, j x ∈ H) ∧
      (∀ p, p.2.val = 0 → l p = a p.1.val ∧ h p = wall p.1.val) ∧
      ∀ p t, p.2.val = t.val → j (p.1,t) = P.old (l p) ∧
        ∀ s, s.val = -t.val → j (p.1,s) = P.block (h p) := by
  obtain ⟨A,w,op,ha,hw,inside,j,l,g,hj,hl,hg,center,sides⟩ := hz
  let u : A := ⟨z,ha⟩
  let t : Ico (0:ℝ) w := ⟨0,le_rfl,hw⟩
  let o : Ioo (-w) w := ⟨0,neg_lt_zero.mpr hw,hw⟩
  have a0 : l (u,t) = a z := (center (u,t) rfl).1
  have b0 : j (u,o) = P.old (a z) := (sides (u,t) o rfl).1.trans (congrArg P.old a0)
  rw [← a0] at hs
  rw [← b0] at hq
  obtain ⟨A₁,I,op₁,hu₁,oi,ht,h₁⟩ := mem_nhds_prod_iff'.mp
    ((hl.1.continuous.continuousAt (x := (u,t))).eventually hs)
  obtain ⟨A₂,J,op₂,hu₂,oj,ho,h₂⟩ := mem_nhds_prod_iff'.mp
    ((hj.1.continuous.continuousAt (x := (u,o))).eventually hq)
  obtain ⟨δ,hδ,hI⟩ := Metric.mem_nhds_iff.mp (oi.mem_nhds ht)
  obtain ⟨ε,hε,hJ⟩ := Metric.mem_nhds_iff.mp (oj.mem_nhds ho)
  let D := Subtype.val '' (A₁ ∩ A₂)
  have od : IsOpen D := op.isOpenEmbedding_subtypeVal.isOpenMap _ (op₁.inter op₂)
  have sub : D ⊆ A := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i : D → A := fun x => ⟨x.val,sub x.property⟩
  have hi : IsOpenEmbedding i := IsOpenEmbedding.id.restrict (show MapsTo id D A from sub) od
  have im (x : D) : i x ∈ A₁ ∩ A₂ := by
    obtain ⟨y,hy,he⟩ := x.property
    rw [show i x = y from Subtype.ext he.symm]
    exact hy
  let v := min w (min δ ε)
  have hv : 0 < v := lt_min hw (lt_min hδ hε)
  have vw : v ≤ w := min_le_left _ _
  let pos : Ico (0:ℝ) v → Ico (0:ℝ) w := fun x =>
    ⟨x.val,x.property.1,x.property.2.trans_le vw⟩
  let full : Ioo (-v) v → Ioo (-w) w := fun x =>
    ⟨x.val,Ioo_subset_Ioo (neg_le_neg vw) vw x.property⟩
  have ofull : IsOpenEmbedding full := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-v) v) (Ioo (-w) w) from Ioo_subset_Ioo (neg_le_neg vw) vw)
    isOpen_Ioo
  let p := Prod.map i pos
  let f := Prod.map i full
  have ep : IsOpenEmbedding p := hi.prodMap (heightInclusion vw)
  have ef : IsOpenEmbedding f := hi.prodMap ofull
  have il (x : D × Ico (0:ℝ) v) : p x ∈ A₁ ×ˢ I := by
    refine ⟨(im x.1).1,hI ?_⟩
    change dist x.2.val 0 < δ
    rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.property.1]
    exact x.2.property.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have ij (x : Band D v) : f x ∈ A₂ ×ˢ J := by
    refine ⟨(im x.1).2,hJ ?_⟩
    change dist x.2.val 0 < ε
    rw [Real.dist_eq,sub_zero]
    exact (abs_lt.mpr x.2.property).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨D,v,od,⟨u,⟨hu₁,hu₂⟩,rfl⟩,hv,sub.trans inside,
    j ∘ f,l ∘ p,g ∘ p,⟨hj.1.comp ef,?_⟩,⟨hl.1.comp ep,?_⟩,⟨hg.1.comp ep,?_⟩,
    fun x => h₁ (il x),fun x => h₂ (ij x),fun x he => center (p x) he,?_⟩
  · intro y n s v x _
    exact hj.2 _ n s (f ∘ v) x rfl
  · intro y n s v x _
    exact hl.2 _ n s (p ∘ v) x rfl
  · intro y n s v x _
    exact hg.2 _ n s (p ∘ v) x rfl
  · intro x y he
    have hxy := sides (p x) (full y) he
    exact ⟨hxy.1,fun t ht => hxy.2 (full t) ht⟩

theorem pullSigned (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {E D : Set T.X} (ce : IsClosed E) (dis : Disjoint E D)
    (pe : Q.old '' (range P.block ∪ range P.rounding.chart) ⊆ E)
    (qd : range Q.block ∪ range Q.rounding.chart ⊆ D)
    (regular : ∀ x, R.old x ∉ E → matchesAt (charts B.smooth) (charts T.smooth) R.old x)
    (z : Wall h r) (hz : Q.old (P.old (b z)) ∉ Q.rounding.zone) :
    signedPatch S z := by
  have away : Q.old (P.old (b z)) ∈ Eᶜ :=
    fun h => Set.disjoint_left.mp dis h (qd (.inl
      ⟨wall z,((Q.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩))
  obtain ⟨A,w,op,ha,hw,inside,j,l,g,hj,hl,hg,ll,jj,center,sides⟩ :=
    shrinkSigned Q.toPushout z (Q.glue z hz)
      ((ce.isOpen_compl.preimage Q.oldEmb.continuous).mem_nhds away)
      (ce.isOpen_compl.mem_nhds away)
  obtain ⟨l',hl',el⟩ := liftProduct P.toPushout hl
    (fun p h => ll p (pe ⟨_,.inl h,rfl⟩)) (by
      rintro x ⟨p,hp⟩
      have off : P.old x ∉ range P.block ∪ range P.rounding.chart := by
        rw [← hp]
        exact fun h => ll p (pe ⟨_,h,rfl⟩)
      apply P.original
      · exact fun h => off (.inr (image_subset_range _ _ h))
      · rintro ⟨v,rfl⟩
        exact off (.inl ⟨_,((P.meet _ _).mpr ⟨v,rfl,rfl⟩).symm⟩))
  obtain ⟨j',hj',ej⟩ := liftProduct R hj (by
      intro p
      rw [block]
      rintro ⟨v,hv⟩
      exact jj p (pe ⟨_,.inl (mem_range_self v),hv⟩))
    (by
      rintro x ⟨p,hp⟩
      exact regular x (by rw [← hp]; exact jj p))
  refine ⟨A,w,op,ha,hw,inside,j',l',g,hj',hl',hg,?_,?_⟩
  · intro x hx
    exact ⟨P.oldEmb.injective ((congrFun el x).trans (center x hx).1),(center x hx).2⟩
  · intro x y he
    have hxy := sides x y he
    refine ⟨R.oldEmb.injective ((congrFun ej _).trans (hxy.1.trans ?_)),?_⟩
    · exact (congrArg Q.old (congrFun el x).symm).trans (congrFun base _).symm
    · intro t ht
      exact R.oldEmb.injective ((congrFun ej _).trans ((hxy.2 t ht).trans (congrFun eb _).symm))

end SignedLift
section SmoothSquare
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

/-- Cancel a marked parametrization locally. The parameter space may
have a boundary or corners and only the germ of its image is used. -/
theorem cancelChart {X : Type*} [TopologicalSpace X] {p : Plots X}
    {j : X → B.X} {e : B.X → T.X} {z : X}
    (hj : IsEmbedding j) (he : IsEmbedding e)
    (near : range j ∈ 𝓝 (j z))
    (left : matchesAt p (charts B.smooth) j z)
    (right : matchesAt p (charts T.smooth) (e ∘ j) z) :
    matchesAt (charts B.smooth) (charts T.smooth) e (j z) := by
  intro d s f x hx
  by_cases h : ContinuousAt f x
  · let : Nonempty X := ⟨z⟩
    let g := Function.invFun j ∘ f
    have eg : j ∘ g =ᶠ[𝓝 x] f := by
      have nh : range j ∈ 𝓝 (f x) := hx.symm ▸ near
      filter_upwards [h.preimage_mem_nhds nh] with t ht
      exact Function.invFun_eq ht
    have hg : g x = z := hj.injective (eg.eq_of_nhds.trans hx)
    exact (DGlue.chartsCongr B.smooth eg).symm.trans
      (((left d s g x hg).symm.trans (right d s g x hg)).trans
        (DGlue.chartsCongr T.smooth (eg.fun_comp e)))
  · exact iff_of_false (fun hp => h hp.1)
      (fun hp => h (he.isInducing.continuousAt_iff.mpr hp.1))

end SmoothSquare

section SmoothSwap
variable {n h r : ℕ} {U V T B : Body.{u} n}
  {a : Wall k q → U.X} {b : Wall h r → U.X}

theorem carryFramed (S : Attachment U B b) (ha : framed U a)
    (hs : ∀ z, ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone) :
    framed B (S.old ∘ a) := by
  refine ⟨ha.1,?_,S.oldEmb.comp ha.2.2.1,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨O,sub,op,hz⟩ := mem_nhds_iff.mp (hs z)
    let p : Plots O := fun s f x => charts U.smooth s (Subtype.val ∘ f) x
    have hj : openProduct p (charts U.smooth) Subtype.val :=
      ⟨op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
    exact (sameBoundary hj (carryProduct S hj (fun x => sub x.property)) ⟨a z,hz⟩).mp
      (ha.2.1 (mem_range_self z))
  · intro z d s f x hx
    have h := (hs z).self_of_nhds
    exact (ha.2.2.2 z d s f x hx).trans
      (S.original _ h.2 h.1 d s (a ∘ f) x (congrArg a hx))


theorem buildFirstAttachment (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Pushout U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {E D : Set T.X} (ce : IsClosed E) (dis : Disjoint E D)
    (pe : Q.old '' (range P.block ∪ range P.rounding.chart) ⊆ E)
    (qd : range Q.block ∪ range Q.rounding.chart ⊆ D)
    (left : ∀ z, Q.old (P.old z) ∉ D → matchesAt (charts U.smooth) (charts B.smooth) S.old z)
    (right : ∀ x, R.old x ∉ E → matchesAt (charts B.smooth) (charts T.smooth) R.old x)
    (hb : framed U b) :
    ∃ A : Attachment U B b, A.toPushout = S ∧ A.rounding.zone = R.old ⁻¹' Q.rounding.zone := by
  obtain ⟨C,zone⟩ := pullRounding P Q S R base eb block dis pe qd right
  refine ⟨⟨S,hb,C,?_,?_,?_⟩,rfl,zone⟩
  · intro x hx hn
    by_cases hd : Q.old (P.old x) ∈ D
    case neg => exact left x hd
    have he : R.old (S.old x) = Q.old (P.old x) := congrFun base x
    have off : P.old x ∉ range P.block ∪ range P.rounding.chart :=
      fun h => Set.disjoint_left.mp dis (pe ⟨_,h,rfl⟩) hd
    have ha : x ∉ range a := by
      rintro ⟨w,rfl⟩
      exact off (.inl ⟨wall w,((P.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩)
    have ht : P.old x ∉ range (P.old ∘ b) := by
      rintro ⟨w,hw⟩
      exact hn ⟨w,P.oldEmb.injective hw⟩
    rw [zone,mem_preimage,he] at hx
    have hr := right (S.old x) (by rw [he]; exact fun h => Set.disjoint_left.mp dis h hd)
    intro m s p z hz
    refine (P.original x (fun h => off (.inr (image_subset_range _ _ h))) ha m s p z hz).trans ?_
    refine (Q.original _ hx ht m s (P.old ∘ p) z (congrArg P.old hz)).trans ?_
    have h := hr m s (S.old ∘ p) z (congrArg S.old hz)
    rw [← Function.comp_assoc,base] at h
    exact h.symm
  · intro p hp hw
    have he : R.old (S.block p) = Q.block p := congrFun eb p
    rw [zone,mem_preimage,he] at hp
    have hr := right (S.block p) (by
      rw [he]
      exact fun h => Set.disjoint_left.mp dis h (qd (.inl (mem_range_self p))))
    intro m s g z hz
    have h := hr m s (S.block ∘ g) z (congrArg S.block hz)
    rw [← Function.comp_assoc,eb] at h
    exact (Q.added p hp hw m s g z hz).trans h.symm
  · intro z hz
    rw [zone,mem_preimage,show R.old (S.old (b z)) = Q.old (P.old (b z)) from congrFun base _] at hz
    exact pullSigned P Q S R base eb block ce dis pe qd right z hz

theorem buildSecondAttachment (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b))
    (S : Attachment U B b) (R : Pushout B T (S.old ∘ a))
    (base : R.old ∘ S.old = Q.old ∘ P.old) (eb : R.old ∘ S.block = Q.block)
    (block : R.block = Q.old ∘ P.block)
    {E D : Set T.X} (cd : IsClosed D) (dis : Disjoint E D)
    (pe : Q.old '' (range P.block ∪ range P.rounding.chart) ⊆ E)
    (qd : range Q.block ∪ range Q.rounding.chart ⊆ D)
    (zone : S.rounding.zone = R.old ⁻¹' Q.rounding.zone)
    (right : ∀ x, R.old x ∉ E → matchesAt (charts B.smooth) (charts T.smooth) R.old x) :
    ∃ A : Attachment B T (S.old ∘ a), A.toPushout = R ∧
      A.rounding.zone = Q.old '' P.rounding.zone := by
  have good (x : V.X) (h : Q.old x ∉ D) :
      x ∉ range (P.old ∘ b) ∧ Q.old x ∉ Q.rounding.zone := by
    refine ⟨?_,fun hy => h (qd (.inr (image_subset_range _ _ hy)))⟩
    rintro ⟨w,hw⟩
    exact h (qd (.inl ⟨_,((Q.meet _ _).mpr ⟨w,hw,rfl⟩).symm⟩))
  have good' (x : U.X) (h : Q.old (P.old x) ∉ D) :
      x ∉ range b ∧ S.old x ∉ S.rounding.zone := by
    rw [zone,mem_preimage,show R.old (S.old x) = Q.old (P.old x) from congrFun base _]
    exact ⟨fun ⟨w,hw⟩ => (good _ h).1 ⟨w,congrArg P.old hw⟩,(good _ h).2⟩
  have clear (x) (hx : x ∈ range P.block ∪ range P.rounding.chart) : Q.old x ∉ D :=
    Set.disjoint_left.mp dis (pe ⟨_,hx,rfl⟩)
  have along (z) : Q.old (P.old (a z)) ∉ D :=
    clear _ (.inl ⟨_,((P.meet _ _).mpr ⟨z,rfl,rfl⟩).symm⟩)
  have hs (z) : ∀ᶠ x in 𝓝 (a z), x ∉ range b ∧ S.old x ∉ S.rounding.zone :=
    ((Q.oldEmb.continuous.comp P.oldEmb.continuous).continuousAt.eventually
      (cd.isOpen_compl.eventually_mem (along z))).mono good'
  have hq (z) : ∀ᶠ y in 𝓝 (P.old (a z)), y ∉ range (P.old ∘ b) ∧ Q.old y ∉ Q.rounding.zone :=
    (Q.oldEmb.continuous.continuousAt.eventually
      (cd.isOpen_compl.eventually_mem (along z))).mono good
  obtain ⟨C,eq,_⟩ := swapRounding P Q S R base block
    (fun p => good' _ (clear _ (.inr ⟨_,(P.rounding.oldChart p).symm⟩)))
    (fun p => good _ (clear _ (.inr (mem_range_self p))))
  refine ⟨⟨R,carryFramed S P.foot hs,C,?_,?_,?_⟩,rfl,eq⟩
  · intro x hx ha
    by_cases hd : R.old x ∈ E
    case neg => exact right _ hd
    have hn := Set.disjoint_left.mp dis hd
    obtain ⟨y,rfl⟩ : x ∈ range S.old := by
      obtain ⟨v,hv⟩ := S.quotientMap.surjective x
      cases v with
      | inl y => exact ⟨y,hv⟩
      | inr p => exact (hn (qd (.inl ⟨p,(congrFun eb p).symm.trans (congrArg R.old hv)⟩))).elim
    have he : R.old (S.old y) = Q.old (P.old y) := congrFun base y
    rw [he] at hn
    rw [eq,he] at hx
    obtain ⟨hy,hz⟩ := good' y hn
    refine cancelChart S.oldEmb R.oldEmb (oldNeighborhood S.toPushout y hy)
      (S.original y hz hy) ?_
    rw [base]
    have hp : P.old y ∉ P.rounding.zone := fun h => hx ⟨_,h,rfl⟩
    have hpa : y ∉ range a := by
      rintro ⟨w,rfl⟩
      exact ha (mem_range_self w)
    intro m s p z h
    exact (P.original _ hp hpa m s p z h).trans
      (Q.original _ (good _ hn).2 (good _ hn).1 m s (P.old ∘ p) z (congrArg P.old h))
  · intro p hp hw
    rw [eq,block] at hp
    rw [block]
    have h := good _ (clear _ (.inl (mem_range_self p)))
    intro m s g z hz
    exact (P.added p (fun H => hp ⟨_,H,rfl⟩) hw m s g z hz).trans
      (Q.original _ h.2 h.1 m s (P.block ∘ g) z (congrArg P.block hz))
  · intro z hz
    rw [eq] at hz
    exact swapSigned P Q S R base block z (fun hm => hz ⟨_,hm,(congrFun base _).symm⟩)
      (hs z) (hq z)

end SmoothSwap

section BodySquare
variable {V : Body.{u} (d+1)} {a b : Wall k q → U.X}

/-- Reverse the attachments on the bodies, preserving both block maps
and the full common quotient. The disjoint closed sets are available
after applying localContainer in chronological order. -/
theorem smoothSquare [CompactSpace U.X] [Nonempty U.X]
    (P : Attachment U V a) (Q : Attachment V T (P.old ∘ b)) (hb : framed U b)
    {E D : Set T.X} (ce : IsClosed E) (cd : IsClosed D) (dis : Disjoint E D)
    (pe : Q.old '' (range P.block ∪ range P.rounding.chart) ⊆ E)
    (qd : range Q.block ∪ range Q.rounding.chart ⊆ D) :
    ∃ (B : Body.{u} (d+1)) (S : Attachment U B b) (R : Attachment B T (S.old ∘ a)),
      CompactSpace B.X ∧ R.old ∘ S.old = Q.old ∘ P.old ∧ R.old ∘ S.block = Q.block ∧
      R.block = Q.old ∘ P.block ∧ S.rounding.zone = R.old ⁻¹' Q.rounding.zone ∧
      R.rounding.zone = Q.old '' P.rounding.zone ∧
      (∀ z, Q.old (P.old z) ∉ D → matchesAt (charts U.smooth) (charts B.smooth) S.old z) ∧
      (∀ x, R.old x ∉ E → matchesAt (charts B.smooth) (charts T.smooth) R.old x) := by
  obtain ⟨B,S,R,co,base,eb,block,left,right⟩ :=
    intermediateBody P Q ce cd dis
      (by rintro _ ⟨p,rfl⟩; exact pe ⟨_,.inl (mem_range_self p),rfl⟩)
      (fun _ h => qd (.inl h))
      (image_mono (fun _ h => .inr (image_subset_range _ _ h)) |>.trans pe)
      (fun _ h => qd (.inr (image_subset_range _ _ h)))
  obtain ⟨S',es,zs⟩ := buildFirstAttachment P Q S R base eb block ce dis pe qd left right hb
  subst S
  obtain ⟨R',er,zr⟩ := buildSecondAttachment P Q S' R base eb block cd dis pe qd zs right
  subst R
  exact ⟨B,S',R',co,base,eb,block,zs,zr,left,right⟩

end BodySquare
end JointTopology.ReorderData.Upper

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology SmoothManifolds Filter
universe u
variable {d k q : ℕ} {U V T Y : Body.{u} (d+1)} {A B C : Closed.{u} d}
    {I : Face U A} {J : Face V B} {K : Face T C}
    {a b : Framing A k q} {b' : Framing B k q}

private theorem renameFoot {f g : Wall k q → V.X} (P : Attachment V T f) (e : f = g) :
    ∃ Q : Attachment V T g, Q.old = P.old ∧ Q.block = P.block ∧
      range Q.rounding.chart = range P.rounding.chart := by
  subst g
  exact ⟨P,rfl,rfl,rfl⟩

theorem smoothStepSquare [CompactSpace U.X] (hk : 0 < k)
    (P : Step I J a) (Q : Step J K b')
    (tr : J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a)
    {E D : Set T.X} (ce : IsClosed E) (cd : IsClosed D) (dis : Disjoint E D)
    (pe : Q.glue.old '' (range P.glue.block ∪ range P.glue.rounding.chart) ⊆ E)
    (qd : range Q.glue.block ∪ range Q.glue.rounding.chart ⊆ D) :
    ∃ (Y : Body.{u} (d+1)) (S : Attachment U Y (I.map ∘ b.a))
      (R : Attachment Y T (S.old ∘ I.map ∘ a.a)),
      CompactSpace Y.X ∧ R.old ∘ S.old = Q.glue.old ∘ P.glue.old ∧
      R.old ∘ S.block = Q.glue.block ∧ R.block = Q.glue.old ∘ P.glue.block ∧
      (∀ z, Q.glue.old (P.glue.old z) ∉ D → Regular U Y S.old z) ∧
      (∀ x, R.old x ∉ E → Regular Y T R.old x) := by
  let v : HandleData.V k := PiLp.single 2 ⟨0,hk⟩ (1:ℝ)
  have hv : ‖v‖ = 1 := by simp [v]
  let : Nonempty U.X := ⟨I.map (a.a (⟨v,hv⟩,⟨0,by simp⟩))⟩
  have hb : framed U (I.map ∘ b.a) := by
    refine ⟨b.dim,?_,(faceEmbedding I).comp b.emb,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact (I.incl _).property
    · intro z n s p x hx
      exact (b.smooth z n s p x hx).trans (facePlots I _ n s (b.a ∘ p) x rfl)
  obtain ⟨Q',qo,qb,qc⟩ := renameFoot Q.glue tr
  obtain ⟨Y,S,R,cy,base,eb,block,_,_,left,right⟩ :=
    smoothSquare P.glue Q' hb ce cd dis (by rw [qo]; exact pe) (by rw [qb,qc]; exact qd)
  rw [qo] at base block left
  rw [qb] at eb
  refine ⟨Y,S,R,cy,base,eb,block,?_,?_⟩
  · intro z hz
    have off : z ∉ range (I.map ∘ b.a) := by
      rintro ⟨w,rfl⟩
      exact hz (qd (.inl ⟨wall w,((Q.glue.meet _ _).mpr ⟨w,congrFun tr w,rfl⟩).symm⟩))
    refine ⟨oldNeighborhood S.toPushout z off,?_⟩
    exact ((Q.glue.oldEmb.continuous.comp P.glue.oldEmb.continuous).continuousAt.eventually
      (cd.isOpen_compl.eventually_mem hz)).mono left
  · intro x hx
    have off : x ∉ range (S.old ∘ I.map ∘ a.a) := by
      rintro ⟨w,rfl⟩
      apply hx
      exact pe ⟨_,.inl ⟨wall w,((P.glue.meet _ _).mpr ⟨w,rfl,rfl⟩).symm⟩,
        (congrFun base _).symm⟩
    exact ⟨oldNeighborhood R.toPushout x off,
      (R.oldEmb.continuous.continuousAt.eventually (ce.isOpen_compl.eventually_mem hx)).mono right⟩
abbrev SeamStrip (k q : ℕ) (w : ℝ) := Rim k q × Ioo (-w) w
abbrev seamTest (k q : ℕ) (w : ℝ) : Plots (SeamStrip k q w) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val))

theorem shortSeam {a : Framing A k q} (R : Replacement a B)
    (U : Set B.X) (op : IsOpen U) (sub : range R.insert ⊆ U) :
    ∃ (w : ℝ) (j : SeamStrip k q w → B.X), 0 < w ∧
      openProduct (seamTest k q w) (charts B.smooth) j ∧
      range j ⊆ U ∧
      (∀ p, p.2.val = 0 → j p = R.insert (rim p.1.swap)) ∧
      ∀ p, (j p ∈ range R.keep ↔ 0 ≤ p.2.val) ∧
        (j p ∈ range R.insert ↔ p.2.val ≤ 0) := by
  let := compactSphere k
  let := compactSphere q
  let z : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have h : (univ : Set (Rim k q)) ×ˢ ({z} : Set _) ⊆ R.seam ⁻¹' U := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    obtain rfl : t = z := ht
    exact sub ⟨_,(R.center (p,z) rfl).symm⟩
  obtain ⟨A,B,_,bo,ha,hb,hab⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage R.product.1.continuous) h
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds (hb (mem_singleton z)))
  let w := min δ R.width
  have incl : Ioo (-w) w ⊆ Ioo (-R.width) R.width :=
    Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
  let g : Ioo (-w) w → Ioo (-R.width) R.width := fun t => ⟨t.val,incl t.property⟩
  have hg : IsOpenEmbedding g := IsOpenEmbedding.id.restrict
    (show MapsTo id (Ioo (-w) w) (Ioo (-R.width) R.width) from incl) isOpen_Ioo
  let f := Prod.map (id : Rim k q → Rim k q) g
  refine ⟨w,R.seam ∘ f,lt_min hδ R.pos,⟨R.product.1.comp (IsOpenEmbedding.id.prodMap hg),?_⟩,
    ?_,fun p => R.center (f p), fun p => R.sides (f p)⟩
  · intro y n s p x _
    exact R.product.2 _ n s (f ∘ p) x rfl
  · rintro _ ⟨⟨p,t⟩,rfl⟩
    have ht : dist (g t) z < δ := by
      change dist t.val (0:ℝ) < δ
      rw [Real.dist_eq,sub_zero]
      exact lt_of_lt_of_le (abs_lt.mpr t.property) (min_le_left _ _)
    exact hab (show f (p,t) ∈ A ×ˢ B from ⟨ha (mem_univ p),hd ht⟩)

theorem keepOrInsert {a : Framing A k q} (R : Replacement a B) (y : B.X)
    (h : y ∉ range R.insert) : y ∈ range R.keep := by
  obtain ⟨p,hp⟩ := R.quotientMap.surjective y
  cases p with
  | inl x => exact ⟨x,hp⟩
  | inr z => exact (h ⟨z,hp⟩).elim

/-- Transfer the signed seam through a common open patch containing
the whole inserted face. The kept region can change away from it. -/
theorem replacementFromPatch {M N : Closed.{u} d} {c : Framing N k q}
    (R : Replacement c M)
    (keep : SurgeryData.complement a → B.X) (insert : Wall q k → B.X)
    (hk : IsEmbedding keep) (hi : IsEmbedding insert)
    (hs : ∀ x, matchesAt (patchPlots A (SurgeryData.complement a)) (charts B.smooth) keep x)
    (meet : ∀ x p, keep x = insert p ↔ ∃ z : Rim k q,
      x.val = a.a (rim z) ∧ p = rim z.swap)
    (quot : IsQuotientMap (Sum.elim keep insert))
    {X : Type u} [TopologicalSpace X] {H : Plots X} {g : X → M.X} {l : X → B.X}
    (hg : openProduct H (charts M.smooth) g) (hl : openProduct H (charts B.smooth) l)
    (agree : ∀ p, ∃ x, g x = R.insert p ∧ l x = insert p) :
    ∃ S : Replacement a B, S.keep = keep ∧ S.insert = insert := by
  have rimI (p) : insert p ∈ range keep ↔ ∃ z : Rim k q, p = rim z.swap := by
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨z,_,hz⟩ := (meet _ _).mp hx
      exact ⟨z,hz⟩
    · rintro ⟨z,rfl⟩
      have h : a.a (rim z) ∈ SurgeryData.complement a := by
        rintro ⟨y,hy,he⟩
        obtain rfl := a.emb.injective he
        exact ne_of_lt hy z.2.property
      exact ⟨⟨_,h⟩,(meet _ _).mpr ⟨z,rfl,rfl⟩⟩
  have cover (y) (h : y ∉ range insert) : y ∈ range keep := by
    obtain ⟨v,hv⟩ := quot.surjective y
    cases v with
    | inl p => exact ⟨p,hv⟩
    | inr p => exact (h ⟨p,hv⟩).elim
  choose f hf hf' using agree
  have sub : range R.insert ⊆ range g := by
    rintro _ ⟨p,rfl⟩
    exact ⟨f p,hf p⟩
  obtain ⟨w,j,hw,hj,hsub,center,sides⟩ := shortSeam R _ hg.1.isOpen_range sub
  have ex (p) : ∃ x, g x = j p := hsub (mem_range_self p)
  choose z hz using ex
  have hz' : IsOpenEmbedding z :=
    (hg.1.of_comp_iff z).mp (by rw [show g ∘ z = j from funext hz]; exact hj.1)
  have ins (x) (p) : l x = insert p ↔ g x = R.insert p := by
    rw [← hf' p,← hf p,hl.1.injective.eq_iff,hg.1.injective.eq_iff]
  have ki (x) : l x ∈ range keep ↔ g x ∈ range R.keep := by
    by_cases h : g x ∈ range R.insert
    · obtain ⟨p,hp⟩ := h
      rw [(ins x p).mpr hp.symm,← hp,rimI,insertedRim R]
    · have h' : l x ∉ range insert := by
        rintro ⟨p,hp⟩
        exact h ⟨p,((ins x p).mp hp.symm).symm⟩
      exact iff_of_true (cover _ h') (keepOrInsert R _ h)
  have ii (x) : l x ∈ range insert ↔ g x ∈ range R.insert := by
    constructor
    · rintro ⟨p,hp⟩
      exact ⟨p,((ins x p).mp hp.symm).symm⟩
    · rintro ⟨p,hp⟩
      exact ⟨p,((ins x p).mpr hp.symm).symm⟩
  refine ⟨{
    keep := keep
    insert := insert
    kept := hk
    inserted := hi
    keepSmooth := hs
    insertSmooth := ?_
    meet := meet
    quotientMap := quot
    width := w
    pos := hw
    seam := l ∘ z
    product := ⟨hl.1.comp hz',?_⟩
    center := fun p hp => (ins _ _).mpr ((hz p).trans (center p hp))
    sides := fun p => ⟨(ki _).trans (by rw [hz]; exact (sides p).1),
      (ii _).trans (by rw [hz]; exact (sides p).2)⟩ },rfl,rfl⟩
  · intro y n s p x h
    have eq := (hg.2 _ n s (f ∘ p) x rfl).symm.trans (hl.2 _ n s (f ∘ p) x rfl)
    rw [← Function.comp_assoc,← Function.comp_assoc l,
      show g ∘ f = R.insert from funext hf,show l ∘ f = insert from funext hf'] at eq
    exact (R.insertSmooth y n s p x h).trans eq
  · intro y n s p x h
    have eq := (hg.2 _ n s (z ∘ p) x rfl).symm.trans (hl.2 _ n s (z ∘ p) x rfl)
    rw [← Function.comp_assoc g,show g ∘ z = j from funext hz] at eq
    exact (hj.2 y n s p x h).trans eq

def retained (I : Face U A) {a : Framing A k q} (S : Attachment U V (I.map ∘ a.a)) :
    SurgeryData.complement a → V.X := S.old ∘ I.map ∘ Subtype.val

def outgoingSet (I : Face U A) {a : Framing A k q} (S : Attachment U V (I.map ∘ a.a)) :
    Set V.X := range (retained I S) ∪ range (S.block ∘ free)

theorem stepRange (P : Step I J a) : range J.map = outgoingSet I P.glue := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨v,rfl⟩ := P.endMap.quotientMap.surjective y
    cases v with
    | inl p => exact .inl ⟨p,(P.oldEnd p).symm⟩
    | inr p => exact .inr ⟨p,(P.newEnd p).symm⟩
  · rintro (⟨p,rfl⟩|⟨p,rfl⟩)
    · exact ⟨_,P.oldEnd p⟩
    · exact ⟨_,P.newEnd p⟩

theorem keepPlots (P : Step I J a) (z) :
    matchesAt (patchPlots A (SurgeryData.complement a)) (charts V.smooth)
      (retained I P.glue) z := by
  intro n s p x hx
  have h := facePlots J _ n s (P.endMap.keep ∘ p) x rfl
  rw [← Function.comp_assoc,show J.map ∘ P.endMap.keep = retained I P.glue from
    funext P.oldEnd] at h
  exact (P.endMap.keepSmooth z n s p x hx).trans h

theorem markedStep [CompactSpace (SurgeryData.complement a)]
    (S : Attachment U V (I.map ∘ a.a))
    (out : range J.map = outgoingSet I S)
    (hs : ∀ x, matchesAt (patchPlots A (SurgeryData.complement a)) (charts V.smooth)
      (retained I S) x)
    {M N : Closed.{u} d} {c : Framing N k q} (R : Replacement c M)
    {X : Type u} [TopologicalSpace X] {H : Plots X} {g : X → M.X} {l : X → B.X}
    (hg : openProduct H (charts M.smooth) g) (hl : openProduct H (charts B.smooth) l)
    (agree : ∀ p, ∃ x, g x = R.insert p ∧ J.map (l x) = S.block (free p)) :
    ∃ P : Step I J a, P.glue = S := by
  have h (x) : ∃ y, J.map y = retained I S x := by
    change retained I S x ∈ range J.map
    rw [out]
    exact .inl (mem_range_self x)
  choose keep hk using h
  have t (p) : ∃ y, J.map y = S.block (free p) := by
    change S.block (free p) ∈ range J.map
    rw [out]
    exact .inr (mem_range_self p)
  choose insert hi using t
  have ek : J.map ∘ keep = retained I S := funext hk
  have ei : J.map ∘ insert = S.block ∘ free := funext hi
  have bk : IsEmbedding keep := (faceEmbedding J).of_comp_iff.mp (by
    rw [ek]
    exact S.oldEmb.comp ((faceEmbedding I).comp IsEmbedding.subtypeVal))
  let := compactSphere q
  let := diskCompact k
  let := B.smooth.topologicalManifold.hausdorff
  have bi : IsEmbedding insert := (faceEmbedding J).of_comp_iff.mp (by
    rw [ei]
    apply S.blockEmb.comp
    have hc : Continuous (@free k q) := by unfold free wall; fun_prop
    exact (hc.isClosedEmbedding (fun p p' h => Prod.ext
      (Subtype.ext (congrArg (fun z : Handle k q => z.2.val) h)) (congrArg Prod.fst h))).isEmbedding)
  have sm (z) : matchesAt (patchPlots A (SurgeryData.complement a)) (charts B.smooth) keep z := by
    intro n s p x hx
    have hz := facePlots J _ n s (keep ∘ p) x rfl
    rw [← Function.comp_assoc,ek] at hz
    exact (hs z n s p x hx).trans hz.symm
  have meet (x p) : keep x = insert p ↔ ∃ z : Rim k q,
      x.val = a.a (rim z) ∧ p = rim z.swap := by
    rw [← (faceInj J).eq_iff,hk,hi]
    change S.old (I.map x.val) = S.block (free p) ↔ _
    rw [S.meet]
    constructor
    · rintro ⟨w,hw,he⟩
      let z : Rim k q := (w.1,p.1)
      have hz : w = rim z := Prod.ext rfl
        (Subtype.ext (congrArg (fun v : Handle k q => v.2.val) he))
      exact ⟨z,(faceInj I hw).symm.trans (congrArg a.a hz),Prod.ext rfl (congrArg Prod.fst he.symm)⟩
    · rintro ⟨z,he,rfl⟩
      exact ⟨rim z,congrArg I.map he.symm,rfl⟩
  have sur : Function.Surjective (Sum.elim keep insert) := by
    intro y
    have hy : J.map y ∈ outgoingSet I S := out ▸ mem_range_self y
    rcases hy with ⟨x,hx⟩|⟨p,hp⟩
    · exact ⟨.inl x,faceInj J ((hk x).trans hx)⟩
    · exact ⟨.inr p,faceInj J ((hi p).trans hp)⟩
  have quot := IsQuotientMap.of_surjective_continuous sur
    (continuous_sum_dom.mpr ⟨bk.continuous,bi.continuous⟩)
  obtain ⟨T,e₁,e₂⟩ := replacementFromPatch R keep insert bk bi sm meet quot hg hl (by
    intro p
    obtain ⟨x,hx,hy⟩ := agree p
    exact ⟨x,hx,faceInj J (hy.trans (hi p).symm)⟩)
  exact ⟨⟨S,T,by rw [e₁]; exact hk,by rw [e₂]; exact hi⟩,rfl⟩

theorem openBoundaryFace {H : Set Y.X} (hc : IsCompact H)
    (hb : H ⊆ boundary Y.smooth)
    (ho : IsOpen ((Subtype.val : boundary Y.smooth → Y.X) ⁻¹' H)) :
    ∃ (M : Closed.{u} d) (G : Face Y M), range G.map = H := by
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨B,hB,nb,_⟩ := DCoordinates.boundary.{u,u} Y.smooth
  let O := (Subtype.val : boundary Y.smooth → Y.X) ⁻¹' H
  obtain ⟨S,hs,bd⟩ := BoundaryRegularLevels.open_subset_embedding_boundary B O ho
  have eq : (Subtype.val : O → boundary Y.smooth) '' univ = O := by simp
  have cs : CompactSpace O := by
    rw [← isCompact_univ_iff,IsEmbedding.subtypeVal.isCompact_iff,eq,
      IsEmbedding.subtypeVal.isCompact_iff]
    unfold O
    rw [image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hb)]
    exact hc
  have empty : boundary S = ∅ := bd.trans (by
    apply Set.eq_empty_of_forall_notMem
    exact fun _ hx => nb.subset hx)
  let M : Closed.{u} d := ⟨⟨O,.euclidean,S⟩,cs,empty⟩
  let G : Face Y M := ⟨Subtype.val,B,hB,hs,by
    change IsClopen (range (Subtype.val : O → boundary Y.smooth))
    rw [Subtype.range_val]
    exact ⟨hc.isClosed.preimage continuous_subtype_val,ho⟩⟩
  refine ⟨M,G,?_⟩
  change range (Subtype.val ∘ (Subtype.val : O → boundary Y.smooth)) = H
  rw [range_comp,Subtype.range_val]
  exact image_preimage_eq_of_subset (by rw [Subtype.range_val]; exact hb)

def removed (I : Face U A) (a : Framing A k q) : Set U.X :=
  (I.map ∘ a.a) '' {z | ‖z.2.val‖ < 1}

theorem oldMember (S : Attachment U V (I.map ∘ a.a)) (x : U.X) :
    S.old x ∈ outgoingSet I S ↔ x ∈ range I.map ∧ x ∉ removed I a := by
  constructor
  · rintro (⟨y,hy⟩|⟨p,hp⟩)
    · have e : I.map y.val = x := S.oldEmb.injective hy
      subst x
      refine ⟨mem_range_self _,?_⟩
      rintro ⟨z,hz,he⟩
      exact y.property ⟨z,hz,faceInj I he⟩
    · obtain ⟨w,hw,hf⟩ := (S.meet _ _).mp hp.symm
      refine ⟨⟨_,hw⟩,?_⟩
      rintro ⟨z,hz,he⟩
      have e := a.emb.injective (faceInj I (he.trans hw.symm))
      subst z
      exact ne_of_lt hz ((congrArg (fun t : Handle k q => ‖t.2.val‖) hf).trans p.1.property)
  · rintro ⟨⟨y,rfl⟩,hn⟩
    have h : y ∈ SurgeryData.complement a := by
      rintro ⟨z,hz,he⟩
      exact hn ⟨z,hz,congrArg I.map he⟩
    exact .inl ⟨⟨y,h⟩,rfl⟩

theorem oldFace (P : Step I J a) (x : U.X) :
    P.glue.old x ∈ range J.map ↔ x ∈ range I.map ∧ x ∉ removed I a := by
  rw [stepRange P]
  exact oldMember P.glue x

/-- Plot equivalence on retained points, allowing germs which meet the rim. -/
theorem oldBodyPlots (P : Step I J a) {n : ℕ} {s : Set (ModelData.Euclidean n)}
    (p : s → U.X) (x : s) (h : ∀ᶠ z in 𝓝 x, P.glue.old (p z) ∈ range J.map) :
    charts U.smooth s p x ↔ charts V.smooth s (P.glue.old ∘ p) x := by
  classical
  let g := fun z => if P.glue.old (p z) ∈ range J.map then z else x
  have eg : g =ᶠ[𝓝 x] id := h.mono fun z hz => ite_eq_left hz
  have ex (z) : ∃ y : SurgeryData.complement a, I.map y.val = p (g z) := by
    have hy : P.glue.old (p (g z)) ∈ range J.map := by
      unfold g
      split
      · assumption
      · exact h.self_of_nhds
    obtain ⟨⟨y,ey⟩,hn⟩ := (oldFace P _).mp hy
    refine ⟨⟨y,?_⟩,ey⟩
    rintro ⟨w,hw,he⟩
    exact hn ⟨w,hw,(congrArg I.map he).trans ey⟩
  choose y ey using ex
  have e : I.map ∘ Subtype.val ∘ y =ᶠ[𝓝 x] p :=
    (Filter.EventuallyEq.of_eq (show I.map ∘ Subtype.val ∘ y = p ∘ g from funext ey)).trans
      (eg.fun_comp p)
  exact (DGlue.chartsCongr U.smooth e).symm.trans
    (((facePlots I _ n s (Subtype.val ∘ y) x rfl).symm.trans (keepPlots P _ n s y x rfl)).trans
      (DGlue.chartsCongr V.smooth (e.fun_comp P.glue.old)))

theorem removedTransport (P : Step I J a) (tr : J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a)
    (x : U.X) : P.glue.old x ∈ removed J b' ↔ x ∈ removed I b := by
  unfold removed
  rw [tr,image_comp]
  constructor
  · rintro ⟨z,hz,he⟩
    exact P.glue.oldEmb.injective he ▸ hz
  · exact fun h => ⟨x,h,rfl⟩

theorem removedBlock (P : Step I J a) (tr : J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a)
    (ab : Disjoint (range a.a) (range b.a)) (p : Handle k q) :
    P.glue.block p ∉ removed J b' := by
  rintro ⟨w,_,hw⟩
  obtain ⟨z,hz,_⟩ := (P.glue.meet _ _).mp ((congrFun tr w).symm.trans hw)
  exact Set.disjoint_left.mp ab.symm (mem_range_self w) ⟨z,faceInj I hz⟩

theorem imageOpenRegular {f : U.X → V.X} (hf : IsEmbedding f)
    {O : Set U.X} (ho : IsOpen O) (reg : ∀ x ∈ O, Regular U V f x) :
    IsOpen (f '' O) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  have h := hf.isInducing.image_mem_nhdsWithin (ho.mem_nhds hx)
  rwa [nhdsWithin_eq_nhds.mpr (reg x hx).1] at h

theorem regularFacePatch {f : U.X → V.X} (hf : IsEmbedding f)
    {O : Set U.X} (ho : IsOpen O) (reg : ∀ x ∈ O, Regular U V f x)
    (both : ∀ x ∈ O, x ∈ range I.map ↔ f x ∈ range J.map) :
    ∃ l : (I.map ⁻¹' O) → B.X, openProduct (patchPlots A (I.map ⁻¹' O)) (charts B.smooth) l ∧
      ∀ x, J.map (l x) = f (I.map x.val) := by
  have h (x : I.map ⁻¹' O) : f (I.map x.val) ∈ range J.map :=
    (both _ x.property).mp (mem_range_self x.val)
  choose l hl using h
  have eq : J.map ∘ l = f ∘ I.map ∘ Subtype.val := funext hl
  have el : IsEmbedding l := (faceEmbedding J).of_comp_iff.mp (by
    rw [eq]
    exact hf.comp ((faceEmbedding I).comp IsEmbedding.subtypeVal))
  have ol : range l = J.map ⁻¹' (f '' O) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,x.property,(hl _).symm⟩
    · rintro ⟨z,hz,he⟩
      obtain ⟨x,rfl⟩ := (both z hz).mpr ⟨y,he.symm⟩
      exact ⟨⟨x,hz⟩,faceInj J ((hl _).trans he)⟩
  refine ⟨l,⟨⟨el,ol.symm ▸ (imageOpenRegular hf ho reg).preimage
    (faceEmbedding J).continuous⟩,?_⟩,hl⟩
  intro z n s p x hx
  have h₁ := facePlots I _ n s (Subtype.val ∘ p) x rfl
  have h₂ := (reg _ z.property).2.self_of_nhds n s (I.map ∘ Subtype.val ∘ p) x
    (congrArg (I.map ∘ Subtype.val) hx)
  have h₃ := facePlots J _ n s (l ∘ p) x rfl
  rw [← Function.comp_assoc,eq] at h₃
  exact (h₁.trans h₂).trans h₃.symm

theorem faceOpenNear (I : Face U A) {x : U.X} (hx : x ∈ range I.map) :
    ∀ᶠ z in 𝓝 x, z ∈ boundary U.smooth → z ∈ range I.map := by
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨O,op,h⟩ := isOpen_induced_iff.mp I.components.2
  have hy : I.map y ∈ O :=
    show I.incl y ∈ Subtype.val ⁻¹' O by rw [h]; exact mem_range_self y
  filter_upwards [op.eventually_mem hy] with z hz hb
  obtain ⟨t,ht⟩ := (show (⟨z,hb⟩ : boundary U.smooth) ∈ range I.incl by rw [← h]; exact hz)
  exact ⟨t,congrArg Subtype.val ht⟩

theorem blockMember (S : Attachment U V (I.map ∘ a.a)) (p) :
    S.block p ∈ outgoingSet I S ↔ p ∈ range free := by
  constructor
  · rintro (⟨x,hx⟩|⟨z,hz⟩)
    · obtain ⟨w,hw,rfl⟩ := (S.meet _ _).mp hx
      have he : ‖w.2.val‖ = 1 := le_antisymm w.2.property (le_of_not_gt fun h =>
        x.property ⟨w,h,faceInj I hw⟩)
      exact ⟨(⟨w.2.val,he⟩,⟨w.1.val,w.1.property.le⟩),rfl⟩
    · exact ⟨z,S.blockEmb.injective hz⟩
  · rintro ⟨z,rfl⟩
    exact .inr ⟨z,rfl⟩

section ExchangeLevels
variable (P : Step I J a) (Q : Step J K b')
    (S : Attachment U Y (I.map ∘ b.a)) (R : Attachment Y T (S.old ∘ I.map ∘ a.a))
    {E D : Set T.X}
    (tr : J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a)
    (base : R.old ∘ S.old = Q.glue.old ∘ P.glue.old)
    (eb : R.old ∘ S.block = Q.glue.block)
    (pe : Q.glue.old '' (range P.glue.block ∪ range P.glue.rounding.chart) ⊆ E)
    (qd : range Q.glue.block ∪ range Q.glue.rounding.chart ⊆ D)

include tr base eb pe in
theorem rightPatch (y : Y.X) (hy : R.old y ∉ E) :
    y ∈ outgoingSet I S ↔ R.old y ∈ range K.map := by
  obtain ⟨z,rfl⟩ := S.quotientMap.surjective y
  cases z with
  | inr p =>
    change S.block p ∈ outgoingSet I S ↔ R.old (S.block p) ∈ range K.map
    rw [show R.old (S.block p) = Q.glue.block p from congrFun eb p,
      stepRange Q,blockMember,blockMember]
  | inl x =>
    have he : R.old (S.old x) = Q.glue.old (P.glue.old x) := congrFun base x
    have off : x ∉ removed I a := by
      rintro ⟨w,_,hw⟩
      exact hy (pe ⟨_,.inl ⟨_,((P.glue.meet _ _).mpr ⟨w,hw,rfl⟩).symm⟩,he.symm⟩)
    change S.old x ∈ _ ↔ R.old (S.old x) ∈ _
    rw [oldMember,he,oldFace Q,oldFace P,removedTransport P tr]
    simp only [off,not_false_eq_true,and_true]

include tr base qd in
theorem leftPatch (x : U.X) (hx : R.old (S.old x) ∉ D) :
    x ∈ range I.map ↔ S.old x ∈ outgoingSet I S := by
  have off : x ∉ removed I b := by
    rintro ⟨w,_,hw⟩
    exact hx (qd (.inl ⟨wall w,((Q.glue.meet _ _).mpr
      ⟨w,(congrFun tr w).trans (congrArg P.glue.old hw),rfl⟩).symm.trans
        (congrFun base x).symm⟩))
  rw [oldMember]
  exact (and_iff_left off).symm

variable (ce : IsClosed E) (cd : IsClosed D) (dis : Disjoint E D)
    (left : ∀ z, R.old (S.old z) ∉ D → Regular U Y S.old z)
    (right : ∀ y, R.old y ∉ E → Regular Y T R.old y)

include eb qd in
theorem oldOfOff (y : Y.X) (hy : R.old y ∉ D) : y ∈ range S.old := by
  obtain ⟨z,rfl⟩ := S.quotientMap.surjective y
  cases z with
  | inr p => exact False.elim (hy (qd (.inl ⟨p,(congrFun eb p).symm⟩)))
  | inl x => exact mem_range_self x

include tr base eb pe qd ce cd dis left right in
theorem middleFace [CompactSpace (SurgeryData.complement b)] :
    ∃ (M : Closed.{u} d) (G : Face Y M), range G.map = outgoingSet I S := by
  have h (y : Y.X) (hy : y ∈ outgoingSet I S) :
      y ∈ boundary Y.smooth ∧
      ∀ᶠ z in 𝓝 y, z ∈ boundary Y.smooth → z ∈ outgoingSet I S := by
    by_cases e : R.old y ∈ E
    · have dy := Set.disjoint_left.mp dis e
      obtain ⟨x,rfl⟩ := oldOfOff Q S R eb qd y dy
      have ix := (leftPatch P Q S R tr base qd x dy).mpr hy
      constructor
      · apply (regularBoundary S.oldEmb (left x dy)).mp
        obtain ⟨t,rfl⟩ := ix
        exact (I.incl t).property
      · have hd : ∀ᶠ w in 𝓝 x, R.old (S.old w) ∉ D :=
          (R.oldEmb.continuous.comp S.oldEmb.continuous).continuousAt.eventually
            (cd.isOpen_compl.eventually_mem dy)
        have hn := S.oldEmb.isInducing.image_mem_nhdsWithin
          ((faceOpenNear I ix).and hd)
        rw [nhdsWithin_eq_nhds.mpr (left x dy).1] at hn
        filter_upwards [hn] with z hz
        obtain ⟨w,⟨hw,dw⟩,rfl⟩ := hz
        intro hb
        exact (leftPatch P Q S R tr base qd w dw).mp
          (hw ((regularBoundary S.oldEmb (left w dw)).mpr hb))
    · have ky := (rightPatch P Q S R tr base eb pe y e).mp hy
      constructor
      · apply (regularBoundary R.oldEmb (right y e)).mpr
        obtain ⟨t,ht⟩ := ky
        rw [← ht]
        exact (K.incl t).property
      · filter_upwards [R.oldEmb.continuous.continuousAt.eventually
          ((faceOpenNear K ky).and (ce.isOpen_compl.eventually_mem e))] with z hz hb
        exact (rightPatch P Q S R tr base eb pe z hz.2).mpr
          (hz.1 ((regularBoundary R.oldEmb (right z hz.2)).mp hb))
  apply openBoundaryFace _ (fun y hy => (h y hy).1)
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [continuous_subtype_val.continuousAt.eventually (h y.val hy).2] with z hz
    exact hz z.property
  · let := compactSphere q
    let := diskCompact k
    have hc : Continuous (@free k q) := by unfold free wall; fun_prop
    exact (isCompact_range (S.oldEmb.continuous.comp
      ((faceEmbedding I).continuous.comp continuous_subtype_val))).union
      (isCompact_range (S.blockEmb.continuous.comp hc))

theorem twoOldPlots {n : ℕ} {s : Set (ModelData.Euclidean n)}
    (p : s → U.X) (x : s)
    (h : ∀ᶠ z in 𝓝 x, Q.glue.old (P.glue.old (p z)) ∈ range K.map) :
    charts U.smooth s p x ↔ charts T.smooth s (Q.glue.old ∘ P.glue.old ∘ p) x :=
  (oldBodyPlots P p x (h.mono fun _ hz => ((oldFace Q _).mp hz).1)).trans
    (oldBodyPlots Q _ x h)

include tr base eb pe ce dis left right in
theorem firstKeep (w) : matchesAt (patchPlots A (SurgeryData.complement b))
    (charts Y.smooth) (retained I S) w := by
  intro n s p x _
  let f := I.map ∘ Subtype.val ∘ p
  refine (facePlots I _ n s (Subtype.val ∘ p) x rfl).trans ?_
  change charts U.smooth s f x ↔ charts Y.smooth s (S.old ∘ f) x
  by_cases e : R.old (S.old (f x)) ∈ E
  · exact (left _ (Set.disjoint_left.mp dis e)).2.self_of_nhds n s f x rfl
  by_cases hc : ContinuousAt f x
  · have hz : ∀ᶠ z in 𝓝 x, R.old (S.old (f z)) ∉ E :=
      ((R.oldEmb.continuous.comp S.oldEmb.continuous).continuousAt.comp hc).eventually
        (ce.isOpen_compl.eventually_mem e)
    have hk : ∀ᶠ z in 𝓝 x, Q.glue.old (P.glue.old (f z)) ∈ range K.map := by
      filter_upwards [hz] with z he
      rw [← show R.old (S.old (f z)) = Q.glue.old (P.glue.old (f z)) from congrFun base _]
      exact (rightPatch P Q S R tr base eb pe _ he).mp (.inl (mem_range_self (p z)))
    refine (twoOldPlots P Q f x hk).trans ?_
    rw [← Function.comp_assoc,← base]
    exact ((right _ e).2.self_of_nhds n s (S.old ∘ f) x rfl).symm
  exact iff_of_false (fun h => hc h.1)
    (fun h => hc (S.oldEmb.isInducing.continuousAt_iff.mpr h.1))

include tr base eb pe qd ce cd dis left right in
theorem firstStep [CompactSpace (SurgeryData.complement b)] :
    ∃ (M : Closed.{u} d) (G : Face Y M) (L : Step I G b), L.glue = S := by
  obtain ⟨M,G,out⟩ := middleFace P Q S R tr base eb pe qd ce cd dis left right
  have op := ce.isOpen_compl.preimage R.oldEmb.continuous
  obtain ⟨g,hg,eq⟩ := regularFacePatch (I := G) (J := K) R.oldEmb op right
    (fun z hz => out.symm ▸ rightPatch P Q S R tr base eb pe z hz)
  have hl : openProduct (patchPlots M (G.map ⁻¹' (R.old ⁻¹' Eᶜ))) (charts M.smooth)
      Subtype.val := ⟨(op.preimage (faceEmbedding G).continuous).isOpenEmbedding_subtypeVal,
        fun _ _ _ _ _ _ => Iff.rfl⟩
  refine ⟨M,G,?_⟩
  apply markedStep S out (firstKeep P Q S R tr base eb pe ce dis left right) Q.endMap hg hl
  intro p
  obtain ⟨x,hx⟩ := (show S.block (free p) ∈ range G.map by rw [out]; exact .inr ⟨p,rfl⟩)
  have e : R.old (G.map x) = Q.glue.block (free p) := (congrArg R.old hx).trans (congrFun eb _)
  have h : R.old (G.map x) ∉ E := Set.disjoint_right.mp dis (qd (.inl ⟨_,e.symm⟩))
  exact ⟨⟨x,h⟩,faceInj K ((eq _).trans (e.trans (Q.newEnd p).symm)),hx⟩

end ExchangeLevels

section FinalLevel
variable {M : Closed.{u} d} {G : Face Y M} {a' : Framing M k q}
    (P : Step I J a) (Q : Step J K b') (L : Step I G b)
    (H : Attachment Y T (G.map ∘ a'.a))
    (ab : Disjoint (range a.a) (range b.a))
    (tr : J.map ∘ b'.a = P.glue.old ∘ I.map ∘ b.a)
    (ta : G.map ∘ a'.a = L.glue.old ∘ I.map ∘ a.a)
    (base : H.old ∘ L.glue.old = Q.glue.old ∘ P.glue.old)
    (eb : H.old ∘ L.glue.block = Q.glue.block)
    (ea : H.block = Q.glue.old ∘ P.glue.block)

include ab tr ta base eb ea in
theorem finalRange : range K.map = outgoingSet G H := by
  ext t
  obtain ⟨z,rfl⟩ := H.quotientMap.surjective t
  cases z with
  | inr p =>
    change H.block p ∈ range K.map ↔ H.block p ∈ outgoingSet G H
    rw [blockMember,ea,Function.comp_apply,oldFace Q,and_iff_left (removedBlock P tr ab p),
      stepRange P,blockMember]
  | inl y =>
    change H.old y ∈ range K.map ↔ H.old y ∈ outgoingSet G H
    rw [oldMember]
    obtain ⟨w,rfl⟩ := L.glue.quotientMap.surjective y
    cases w with
    | inl x =>
      change H.old (L.glue.old x) ∈ _ ↔ L.glue.old x ∈ _ ∧ L.glue.old x ∉ _
      rw [show H.old (L.glue.old x) = Q.glue.old (P.glue.old x) from congrFun base x,
        oldFace Q,oldFace P,oldFace L,removedTransport P tr,removedTransport L ta]
      tauto
    | inr p =>
      change H.old (L.glue.block p) ∈ _ ↔ L.glue.block p ∈ _ ∧ L.glue.block p ∉ _
      rw [show H.old (L.glue.block p) = Q.glue.block p from congrFun eb p,
        and_iff_left (removedBlock L ta ab.symm p),stepRange Q,stepRange L,blockMember,blockMember]

include base in
theorem lastKeep (out : range K.map = outgoingSet G H)
    (reg : ∀ y, Regular Y T H.old y ∨ ∃ x, L.glue.old x = y ∧ Regular U Y L.glue.old x)
    (w) : matchesAt (patchPlots M (SurgeryData.complement a'))
      (charts T.smooth) (retained G H) w := by
  classical
  intro n s p z _
  let f := G.map ∘ Subtype.val ∘ p
  refine (facePlots G _ n s (Subtype.val ∘ p) z rfl).trans ?_
  change charts Y.smooth s f z ↔ charts T.smooth s (H.old ∘ f) z
  rcases reg (f z) with h|⟨x,hx,h⟩
  · exact h.2.self_of_nhds n s f z rfl
  by_cases hc : ContinuousAt f z
  case neg =>
    exact iff_of_false (fun h => hc h.1)
      (fun h => hc (H.oldEmb.isInducing.continuousAt_iff.mpr h.1))
  let : Nonempty U.X := ⟨x⟩
  let g := Function.invFun L.glue.old ∘ f
  have e : L.glue.old ∘ g =ᶠ[𝓝 z] f := by
    have hr : range L.glue.old ∈ 𝓝 (f z) := hx ▸ h.1
    filter_upwards [hc.preimage_mem_nhds hr] with w hw
    exact Function.invFun_eq hw
  have hg : g z = x := L.glue.oldEmb.injective (e.self_of_nhds.trans hx.symm)
  have eq : Q.glue.old ∘ P.glue.old ∘ g =ᶠ[𝓝 z] H.old ∘ f := by
    rw [← Function.comp_assoc,← base]
    exact e.fun_comp H.old
  have hk : ∀ᶠ t in 𝓝 z, Q.glue.old (P.glue.old (g t)) ∈ range K.map := by
    filter_upwards [eq] with t ht
    rw [out]
    exact .inl ⟨p t, ht.symm⟩
  exact (DGlue.chartsCongr Y.smooth e).symm.trans
    ((h.2.self_of_nhds n s g z hg).symm.trans
      ((twoOldPlots P Q g z hk).trans (DGlue.chartsCongr T.smooth eq)))

include ab tr ta base eb ea in
theorem lastStep [CompactSpace (SurgeryData.complement a')]
    (reg : ∀ y, Regular Y T H.old y ∨ ∃ x, L.glue.old x = y ∧ Regular U Y L.glue.old x) :
    ∃ Z : Step G K a', Z.glue = H := by
  have out := finalRange P Q L H ab tr ta base eb ea
  let l := oldOpen Q.endMap
  have hg : openProduct (patchPlots B l.src) (charts B.smooth) Subtype.val :=
    ⟨l.op.isOpenEmbedding_subtypeVal,fun _ _ _ _ _ _ => Iff.rfl⟩
  apply markedStep H out (lastKeep P Q L H base out reg) P.endMap hg l.smooth
  intro p
  have hp : P.endMap.insert p ∈ l.src := by
    rintro ⟨w,hw⟩
    have he := (congrFun tr w).symm.trans ((congrArg J.map hw).trans (P.newEnd p))
    obtain ⟨z,hz,_⟩ := (P.glue.meet _ _).mp he
    exact Set.disjoint_left.mp ab.symm (mem_range_self w) ⟨z,faceInj I hz⟩
  refine ⟨⟨_,hp⟩,rfl,?_⟩
  exact (oldCoords Q _).trans ((congrArg Q.glue.old (P.newEnd p)).trans (congrFun ea _).symm)

end FinalLevel

private theorem compactComplement_iff_open (a : Framing A k q) :
    CompactSpace (SurgeryData.complement a) ↔
      IsOpen (a.a '' {p | ‖p.2.val‖ < 1}) := by
  let := A.smooth.topologicalManifold.hausdorff
  let := A.closed.1
  rw [← isCompact_iff_compactSpace]
  exact ⟨fun h => isClosed_compl_iff.mp h.isClosed,fun h => h.isClosed_compl.isCompact⟩

/-- The open patch carries the image of the interior of the framed foot.
Thus compactness of the retained piece transfers in both directions. -/
theorem compactComplement_iff {e : PatchMap A B} {c : Framing A k q} {c' : Framing B k q}
    (he : Carries e c.a c'.a) :
    CompactSpace (SurgeryData.complement c) ↔ CompactSpace (SurgeryData.complement c') := by
  choose h eq using he
  let f : Wall k q → e.src := fun z => ⟨c.a z,h z⟩
  have hl : c.a = Subtype.val ∘ f := rfl
  have hr : c'.a = e.map ∘ f := (funext eq).symm
  rw [compactComplement_iff_open,compactComplement_iff_open,hl,hr,image_comp,image_comp,
    ← e.op.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen,
    ← e.smooth.1.isOpen_iff_image_isOpen]

theorem separatedExchange (hk : 0 < k) :
    SeparatedExchange.{u} d k q := by
  intro U V T A B C I J K a b b' P Q cu ab tr E D ce cd dis pe qd
  obtain ⟨Y,S,R,_,base,eb,ea,lr,right⟩ := smoothStepSquare hk P Q tr ce cd dis pe qd
  have left (x) (hx : R.old (S.old x) ∉ D) : Regular U Y S.old x :=
    lr x (fun h => hx ((congrFun base x).symm ▸ h : (R.old ∘ S.old) x ∈ D))
  have carryB : Carries (oldOpen P.endMap) b.a b'.a := by
    intro z
    have hz : b.a z ∈ (oldOpen P.endMap).src :=
      Set.disjoint_left.mp ab.symm (mem_range_self z)
    exact ⟨hz,faceInj J ((oldCoords P ⟨_,hz⟩).trans (congrFun tr z).symm)⟩
  let := (compactComplement_iff carryB).mpr (compactComplement Q.endMap)
  obtain ⟨M,G,L,eq⟩ := firstStep P Q S R tr base eb pe qd ce cd dis left right
  have ha : range a.a ⊆ (oldOpen L.endMap).src := fun _ h => Set.disjoint_left.mp ab h
  let a' := pushFraming a (oldOpen L.endMap).smooth ha
  have ta : G.map ∘ a'.a = L.glue.old ∘ I.map ∘ a.a :=
    funext fun z => oldCoords L ⟨_,ha (mem_range_self z)⟩
  have tb := ta
  rw [eq] at tb
  obtain ⟨H,ho,hb,_⟩ := renameFoot R tb.symm
  have base' : H.old ∘ L.glue.old = Q.glue.old ∘ P.glue.old := by rw [ho,eq,base]
  have eb' : H.old ∘ L.glue.block = Q.glue.block := by rw [ho,eq,eb]
  have carryA : Carries (oldOpen L.endMap) a.a a'.a :=
    fun z => ⟨ha (mem_range_self z),rfl⟩
  let := (compactComplement_iff carryA).mp (compactComplement P.endMap)
  have reg (y) : Regular Y T H.old y ∨ ∃ x, L.glue.old x = y ∧ Regular U Y L.glue.old x := by
    rw [ho,eq]
    by_cases e : R.old y ∈ E
    · have dy := Set.disjoint_left.mp dis e
      obtain ⟨x,rfl⟩ := oldOfOff Q S R eb qd y dy
      exact .inr ⟨x,rfl,left x dy⟩
    exact .inl (right y e)
  obtain ⟨Z,hz⟩ := lastStep P Q L H ab tr ta base' eb' (hb.trans ea) reg
  exact ⟨Y,M,G,L,a',Z,ta,fun x _ => congrFun (by rw [hz]; exact base' :
    Z.glue.old ∘ L.glue.old = Q.glue.old ∘ P.glue.old) x⟩

theorem reorderOfSqueeze
    (sq : ∀ {d k : ℕ}, 1 ≤ k → k < d → Squeeze.{u} d (k+1) (d-k)) :
    reorderUpperType.{u} :=
  reorderOfLocal (fun hk hd => localizeOfSqueeze (sq hk hd))
    (fun hk hd => exchangeOfSqueeze (sq hk hd) (separatedExchange (Nat.succ_pos _)))

end JointTopology.ReorderData.Upper

namespace JointTopology.ReorderData.Upper
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {a : Framing L k q}

theorem positiveEdge (S : Step F G a) (p : Rim k q × leftHalf S.glue.rounding.radius)
    (h : p.2.val.1 = 0) (v : 0 ≤ p.2.val.2) :
    S.glue.rounding.left p ∈ range (F.map ∘ a.a) := by
  let R := S.glue.rounding
  let t : Rim k q × quadrant R.radius :=
    (p.1,⟨p.2.val,p.2.property.1,le_of_eq h,v⟩)
  have e : S.glue.old (R.left p) = S.glue.block (R.right t) := by
    rw [R.oldChart,R.blockChart]
  obtain ⟨z,hz,_⟩ := (S.glue.meet _ _).mp e
  exact ⟨z,hz⟩

/-- A uniform strip around the positive boundary edge misses the obstacle. -/
theorem edgeStrip (S : Step F G a) {K : Set W.X} (ck : IsCompact K)
    (dk : Disjoint K (range (F.map ∘ a.a))) {r : ℝ}
    (hr : r < S.glue.rounding.radius) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p : Rim k q × leftHalf S.glue.rounding.radius,
      p.2.val ∈ square r → p.2.val.1 < δ → -δ < p.2.val.2 →
      S.glue.rounding.left p ∉ K := by
  let R := S.glue.rounding
  let := W.smooth.topologicalManifold.hausdorff
  let := compactSphere k
  let := compactSphere q
  let B := Rim k q × Icc (0:ℝ) r × Icc (-r) r
  let l : B → Rim k q × leftHalf R.radius := fun p =>
    (p.1,⟨(p.2.1.val,p.2.2.val),⟨by
      rw [abs_of_nonneg p.2.1.property.1]
      exact p.2.1.property.2.trans_lt hr,
      (abs_le.mpr p.2.2.property).trans_lt hr⟩,p.2.1.property.1⟩)
  have hc : Continuous l := by unfold l; fun_prop
  let H := (R.left ∘ l) ⁻¹' K
  have ch : IsCompact H :=
    (ck.isClosed.preimage (R.leftProduct.1.continuous.comp hc)).isCompact
  let f : B → ℝ := fun p => max p.2.1.val (-p.2.2.val)
  have hm : ∃ δ : ℝ, 0 < δ ∧ ∀ p ∈ H, δ ≤ f p := by
    by_cases h : H.Nonempty
    · obtain ⟨p,hp,lo⟩ := ch.exists_isMinOn h (show Continuous f by unfold f; fun_prop).continuousOn
      refine ⟨f p,?_,fun _ hy => lo hy⟩
      by_contra! he
      obtain ⟨h₁,h₂⟩ := max_le_iff.mp he
      exact Set.disjoint_left.mp dk hp (positiveEdge S (l p)
        (le_antisymm h₁ p.2.1.property.1) (neg_nonpos.mp h₂))
    exact ⟨1,one_pos,fun y hy => False.elim (h ⟨y,hy⟩)⟩
  obtain ⟨δ,pos,hδ⟩ := hm
  refine ⟨δ,pos,fun p hp hu hv hk => ?_⟩
  let t : B := (p.1,⟨p.2.val.1,p.2.property.2,(le_abs_self _).trans hp.1.le⟩,
    ⟨p.2.val.2,abs_le.mp hp.2.le⟩)
  exact (not_lt_of_ge (hδ t hk)) (max_lt hu (show -p.2.val.2 < δ by linarith))

/-- Compress the chart into an obstacle-free strip in the old body, then
undo the effect on its surviving boundary using a collar in the new body.
The two motions use inverse scalar functions at height zero. -/
theorem squeeze (hk : 0 < k) (hq : 0 < q) : Squeeze.{u} d k q := by
  intro W Y L M F G a S K cw ck dk r hr
  let R := S.glue.rounding
  -- Enlarge the test square slightly so the compression radius is positive.
  obtain ⟨s,hs,hsR⟩ := exists_between (max_lt (R.pos.trans R.small) hr)
  obtain ⟨sp,rs⟩ := max_lt_iff.mp hs
  obtain ⟨δ,hδ,clear⟩ := edgeStrip S ck dk hsR
  obtain ⟨ε,hε,hεδ⟩ := exists_between (lt_min hδ sp)
  obtain ⟨εδ,εs⟩ := lt_min_iff.mp hεδ
  obtain ⟨l,h,g,j,f,hl,lh,hR,dg,dj,motion,_,df,fix,move,compress⟩ :=
    Surgery.compressOld hk hq S cw ε s hε εs hsR
  obtain ⟨apart,e,de,block,off,act⟩ := Surgery.compressCollar hk hq S cw l h hl lh hR
    g j dg dj (fun t => (motion t).1) (fun t => (motion t).2.1)
    (fun t => (motion t).2.2.2.1) (fun t => (motion t).2.2.1)
    (fun t x h => ((motion t).2.2.2.2 x h).1)
    (fun t x h => ((motion t).2.2.2.2 x h).2)
  refine ⟨f,e,df,de,?_,block,?_,?_⟩
  · intro z
    exact fix _ (F.incl (a.a z)).property
      (Set.disjoint_left.mp apart.symm (mem_range_self z))
  · intro x hx
    by_cases hit : x ∈ range (CollarMotion.edge S)
    · obtain ⟨⟨z,⟨v,hv⟩⟩,rfl⟩ := hit
      obtain ⟨hw,hwf⟩ := move z v hv
      obtain ⟨_,he⟩ := act z _ hw
      refine (congrArg (e ∘ S.glue.old) hwf).trans (he.trans ?_)
      apply congrArg S.glue.old
      apply congrArg R.left
      refine Prod.ext rfl (Subtype.ext (Prod.ext rfl ?_))
      change -g (0, - -j (0,-v)) = v
      rw [neg_neg,(motion 0).2.2.2.1,neg_neg]
    · have outside : ¬ ∃ z v hv, CollarMotion.edge S (z,⟨v,hv⟩) = x :=
        fun ⟨z,v,hv,hx⟩ => hit ⟨(z,⟨v,hv⟩),hx⟩
      rw [fix x hx outside]
      exact off x hx outside
  · intro x hx t ht he
    obtain ⟨p,hp,hu,hv,eq⟩ := compress t (squareMono rs.le ht)
    have inj : Function.Injective f := df.2.choose_spec.2.1.injective
    have ep : R.left p = x := inj (eq.trans he.symm)
    exact clear p hp (hu.trans εδ) ((neg_lt_neg εδ).trans hv) (ep.symm ▸ hx)

end JointTopology.ReorderData.Upper

namespace JointTopology.Surgery
universe u

/-- Isolate the chosen upper handle on the original intermediate cobordism.
The residual layer includes the given final strip, if present. -/
theorem reorderUpper : ReorderData.reorderUpperType.{u} :=
  ReorderData.Upper.reorderOfSqueeze
    (fun _ hd => ReorderData.Upper.squeeze (Nat.succ_pos _) (Nat.sub_pos_of_lt hd))

end JointTopology.Surgery
