import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DRound
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderCapGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderMixedProfile
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SCollarCompare
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Applications.InvarianceDomain

import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderCapGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderMixedProfile
/-!
Relative comparisons for the handle presentations in TOP02-5.8-A1
(paper.tex lines 2748–2775 and 2800–2826).

The incoming marking must agree on a strip. The lemma `Germs.promote`
uses collar comparison to get this from pointwise agreement on the
incoming face. The layer proof constructs the diffeomorphism by moving
the cut inside the strip. For attachments, the last theorem isolates the
two remaining comparisons as explicit hypotheses.
-/

noncomputable section
namespace JointTopology.Reorder.Germs
open HandleData SmoothManifolds Set Filter Topology
universe u
variable {d k q : ℕ} {A L : Closed.{u} d} {W Y Z : Body.{u} (d+1)}

/-- In equal positive dimensions an injective continuous map can take only
boundary points to the boundary. We need no smoothness across roundings. -/
theorem localBoundary {f : W.X → Y.X} {V : Set W.X} (hv : IsOpen V) (cf : ContinuousOn f V) (hf : InjOn f V)
    {x : W.X} (xv : x ∈ V) (hx : f x ∈ boundary Y.smooth) : x ∈ boundary W.smooth := by
  obtain ⟨c,hc,cx⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨e,he,ex⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  have hx' := (mem_modelFace_iff_not_mem_interior _).mp
    ((intrinsicBoundary_iff_chart Y.smooth e he _ ex).mp hx)
  apply (intrinsicBoundary_iff_chart W.smooth c hc _ cx).mpr
  apply (mem_modelFace_iff_not_mem_interior _).mpr
  intro hi
  have ho := c.symm.continuousOn.isOpen_inter_preimage c.open_target
    (cf.isOpen_inter_preimage hv e.open_source)
  obtain ⟨T,hT,h⟩ := isOpen_induced_iff.mp ho
  let U := T ∩ interior (modelSet (d+1) W.kind)
  have hu : IsOpen U := hT.inter isOpen_interior
  let j : U → ModelSpace (d+1) W.kind := fun y => ⟨y.val,interior_subset y.property.2⟩
  have hj (y : U) : j y ∈ c.target ∧ c.symm (j y) ∈ V ∧ f (c.symm (j y)) ∈ e.source := by
    have ht : j y ∈ Subtype.val ⁻¹' T := y.property.1
    rw [h] at ht
    exact ht
  let g : U → Euclidean (d+1) := fun y => (e (f (c.symm (j y)))).val
  have cg : Continuous g := by
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    exact continuous_subtype_val.comp (e.continuousOn.comp_continuous
      (cf.comp_continuous (c.symm.continuousOn.comp_continuous cj (fun y => (hj y).1)) (fun y => (hj y).2.1)) (fun y => (hj y).2.2))
  have ig : Function.Injective g := by
    intro a b hab
    have eq := c.symm.injOn (hj a).1 (hj b).1
      (hf (hj a).2.1 (hj b).2.1 (e.injOn (hj a).2.2 (hj b).2.2 (Subtype.ext hab)))
    exact Subtype.ext (congrArg (fun z : ModelSpace (d+1) W.kind => z.val) eq)
  let E := (EuclideanSpace.equiv (Fin (d+1)) ℝ).toHomeomorph.symm
  have op := (P202.InvarianceDomain.isOpenMap_injection d _ (E.isOpenMap _ hu)
    (E ∘ g ∘ (E.image U).symm) (E.continuous.comp (cg.comp (E.image U).symm.continuous))
    (E.injective.comp (ig.comp (E.image U).symm.injective))).isOpen_range
  apply hx'
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((op.preimage E.continuous).mem_nhds ?_) ?_
  · have ht : c x ∈ Subtype.val ⁻¹' T := by
      rw [h]
      exact ⟨c.map_source cx,by rwa [c.left_inv cx],show f (c.symm (c x)) ∈ e.source by rwa [c.left_inv cx]⟩
    let y : U := ⟨(c x).val,ht,hi⟩
    refine ⟨E.image U y,?_⟩
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
    change E (e (f (c.symm (c x)))).val = _
    rw [c.left_inv cx]
  · rintro z ⟨w,hw⟩
    rw [← E.injective hw]
    exact (e _).property

structure Patch (W Y : Body.{u} (d+1)) (f : W.X → Y.X) (U : Set W.X) : Prop where
  emb : IsEmbedding f
  src : IsOpen U
  tgt : IsOpen (f '' U)
  plots : ∀ x ∈ U, matchesAt (charts W.smooth) (charts Y.smooth) f x

variable {f : W.X → Y.X} {U : Set W.X}

lemma Patch.boundary_iff (h : Patch W Y f U) {x} (hx : x ∈ U) :
    f x ∈ boundary Y.smooth ↔ x ∈ boundary W.smooth := by
  refine ⟨localBoundary (W := W) (Y := Y) isOpen_univ h.emb.continuous.continuousOn
    h.emb.injective.injOn (mem_univ x),?_⟩
  let : Nonempty W.X := ⟨x⟩
  let g := Function.invFun f
  have hl : Function.LeftInverse g f := Function.leftInverse_invFun h.emb.injective
  have hr : EqOn (f ∘ g) id (f '' U) := by
    rintro _ ⟨z,_,rfl⟩
    exact congrArg f (hl z)
  have cg : ContinuousOn g (f '' U) := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    rw [h.emb.toIsInducing.continuousAt_iff]
    exact continuousAt_id.congr (hr.eventuallyEq_of_mem (h.tgt.mem_nhds hy)).symm
  have ig : InjOn g (f '' U) := fun a ha b hb e =>
    (hr ha).symm.trans ((congrArg f e).trans (hr hb))
  intro hb
  apply localBoundary (W := Y) (Y := W) h.tgt cg ig (mem_image_of_mem f hx)
  rwa [hl x]

def Patch.collar (h : Patch W Y f U) {i : A.X → W.X} (c : Collar A.smooth W i)
    (hc : range c.j ⊆ U) : Collar A.smooth Y (f ∘ i) where
  width := c.width
  pos := c.pos
  j := f ∘ c.j
  base x := congrArg f (c.base x)
  inward p := (h.boundary_iff (hc (mem_range_self p))).trans (c.inward p)
  product := by
    refine ⟨⟨h.emb.comp c.product.1.toIsEmbedding,?_⟩,?_⟩
    · rw [range_comp]
      obtain ⟨V,hV,e⟩ := h.emb.toIsInducing.isOpen_iff.mp c.product.1.isOpen_range
      have eq : f '' range c.j = V ∩ f '' U := by
        ext y
        constructor
        · rintro ⟨x,hx,rfl⟩
          exact ⟨show x ∈ f ⁻¹' V by rwa [e],mem_image_of_mem f (hc hx)⟩
        · rintro ⟨hy,x,hx,rfl⟩
          exact mem_image_of_mem f (by rw [← e]; exact hy)
      rw [eq]
      exact hV.inter h.tgt
    · intro p n s g x eg
      exact (c.product.2 p n s g x eg).trans
        (h.plots _ (hc (mem_range_self p)) n s (c.j ∘ g) x (congrArg c.j eg))

lemma compose {g : Y.X → Z.X} (hf : IsDiffeomorphism W.smooth Y.smooth f)
    (hg : IsDiffeomorphism Y.smooth Z.smooth g) :
    IsDiffeomorphism W.smooth Z.smooth (g ∘ f) := by
  obtain ⟨a,i,b,l,r⟩ := hf
  obtain ⟨c,j,e,m,n⟩ := hg
  exact ⟨manifoldContDiff_comp _ _ _ _ Y.smooth.smoothStructure.property.1.1 f g a c,
    i ∘ j, manifoldContDiff_comp _ _ _ _ Y.smooth.smoothStructure.property.1.1 j i e b,
    m.comp l, n.comp r⟩

lemma Patch.post (h : Patch W Y f U) {e : Y.X → Z.X}
    (he : IsDiffeomorphism Y.smooth Z.smooth e) : Patch W Z (e ∘ f) U := by
  obtain ⟨i,b,l,r⟩ := he.2
  let E : Y.X ≃ₜ Z.X := ⟨⟨e,i,l,r⟩,continuous_iff_continuousAt.mpr fun x => (he.1 x).1,
    continuous_iff_continuousAt.mpr fun x => (b x).1⟩
  refine ⟨E.isEmbedding.comp h.emb,h.src,?_,?_⟩
  · rw [image_comp]
    exact E.isOpenMap _ h.tgt
  · intro y hy n s g x eg
    exact (h.plots y hy n s g x eg).trans (DGlue.diffeoPlots he (f ∘ g) x)

/-- Promote agreement on the incoming face to agreement on a whole open strip. -/
theorem promote (C : Cobordism A L) {j : C.W.X → Y.X} {l : C.W.X → Z.X}
    {V T : Set C.W.X} (hj : Patch C.W Y j V) (hl : Patch C.W Z l T)
    (hv : range C.incoming.map ⊆ V) (ht : range C.incoming.map ⊆ T)
    {e : Y.X → Z.X} (he : IsDiffeomorphism Y.smooth Z.smooth e)
    (eq : EqOn (e ∘ j) l (range C.incoming.map)) :
    ∃ g, IsDiffeomorphism Y.smooth Z.smooth g ∧
      ∃ O, IsOpen O ∧ range C.incoming.map ⊆ O ∧ EqOn (g ∘ j) l O := by
  let : CompactSpace A.X := A.closed.1
  obtain ⟨c,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  obtain ⟨b,hb,sh⟩ := DCollar.shorten (X := A.toBody) c
    (hj.src.inter hl.src) (subset_inter hv ht)
  obtain ⟨k,_,hk,_⟩ := sh b hb le_rfl
  let s := (hj.post he).collar (A := A) k (hk.trans inter_subset_left)
  let t := hl.collar (A := A) k (hk.trans inter_subset_right)
  let s' : Collar A.smooth Z (l ∘ C.incoming.map) :=
    { s with base := fun x => (s.base x).trans (eq (mem_range_self x)) }
  obtain ⟨F,r,hF,_,_,hr,_,_,hm⟩ := CollarComparison.compareCollars s' t univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  let D := {p : A.X × Ico (0:ℝ) k.width | p.2.val < r}
  have ho : IsOpen D := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  refine ⟨F ∘ e,compose (W := Y) (Y := Z) (Z := Z) he hF,k.j '' D,
    k.product.1.isOpenMap _ ho,?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,k.pos⟩),hr,k.base x⟩
  · rintro _ ⟨⟨x,y⟩,hy,rfl⟩
    exact hm x (mem_univ x) y y rfl hy

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

variable (C : Cobordism A L) {a : Wall k q → C.W.X}

/-- The whole old-side chart misses the incoming components. -/
lemma leftAway (s : Attachment C.W Y a)
    (ha : Disjoint (range C.incoming.map) (range a))
    (p : Rim k q × leftHalf s.rounding.radius) :
    s.rounding.left p ∉ range C.incoming.map := by
  let R := s.rounding
  rintro ⟨x,hx⟩
  have hp : R.left p ∈ boundary C.W.smooth := hx ▸ (C.incoming.incl x).property
  have h0 : p.2.val.1 = 0 := (R.leftFace p).mp hp
  have hr : 0 < R.radius := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let side : I → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩)
  let path : I → boundary C.W.smooth := fun t =>
    ⟨R.left (side t),(R.leftFace _).mpr rfl⟩
  have hc : Continuous path :=
    (R.leftProduct.1.continuous.comp (show Continuous side by unfold side; fun_prop)).subtype_mk _
  let t : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  have et : side t = p := Prod.ext rfl (Subtype.ext (Prod.ext h0.symm rfl))
  have ht : path t ∈ range C.incoming.incl := by
    refine ⟨x,Subtype.ext ?_⟩
    change C.incoming.map x = R.left (side t)
    rw [et]
    exact hx
  have hall := (C.incoming.components.preimage hc).eq_univ ⟨t,ht⟩
  let z : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  obtain ⟨v,hv⟩ := (show z ∈ path ⁻¹' range C.incoming.incl by rw [hall]; exact mem_univ _)
  let r : Rim k q × quadrant R.radius :=
    (p.1,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩)
  have e : s.old (R.left (side z)) = s.block (R.right r) :=
    (R.oldChart (side z)).trans (R.blockChart r).symm
  obtain ⟨w,hw,_⟩ := (s.meet _ _).mp e
  exact (disjoint_left.mp ha) (a := R.left (side z))
    ⟨v,congrArg Subtype.val hv⟩ ⟨w,hw⟩

lemma oldPatch (s : Attachment C.W Y a)
    (ha : Disjoint (range C.incoming.map) (range a)) :
    ∃ U, range C.incoming.map ⊆ U ∧ Patch C.W Y s.old U := by
  let : T2Space C.W.X := C.W.smooth.topologicalManifold.hausdorff
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let R := s.rounding
  let D := Icc (0:ℝ) R.support ×ˢ Icc (-R.support) R.support
  let : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
  let inc : D → leftHalf R.radius := fun p =>
    ⟨p.val,⟨by rw [abs_of_nonneg p.property.1.1]; exact p.property.1.2.trans_lt R.small,
      (abs_le.mpr p.property.2).trans_lt R.small⟩,p.property.1.1⟩
  let g : Rim k q × D → C.W.X := fun p => R.left (p.1,inc p.2)
  have cg : Continuous g :=
    R.leftProduct.1.continuous.comp (show Continuous (fun p : Rim k q × D => (p.1,inc p.2))
      by unfold inc; fun_prop)
  let U := (range a ∪ range g)ᶜ
  have ho : IsOpen U := ((isCompact_range s.foot.2.2.1.continuous).isClosed.union
    (isCompact_range cg).isClosed).isOpen_compl
  refine ⟨U,?_,s.oldEmb,ho,?_,?_⟩
  · intro x hx h
    rcases h with h|⟨p,rfl⟩
    · exact disjoint_left.mp ha hx h
    · exact leftAway C s ha (p.1,inc p.2) hx
  · obtain ⟨V,hv,ev⟩ := s.oldEmb.toIsInducing.isOpen_iff.mp ho
    have eq : s.old '' U = V \ range s.block := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        refine ⟨show x ∈ s.old ⁻¹' V by rwa [ev],?_⟩
        rintro ⟨p,hp⟩
        obtain ⟨z,hz,_⟩ := (s.meet _ _).mp hp.symm
        exact hx (Or.inl ⟨z,hz⟩)
      · rintro ⟨hy,hn⟩
        obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
        · exact mem_image_of_mem s.old (show x ∈ U by rw [← ev]; exact hy)
        · exact (hn (mem_range_self p)).elim
    rw [eq]
    exact hv.sdiff (isCompact_range s.blockEmb.continuous).isClosed
  · intro x hx
    apply s.original x _ (fun h => hx (Or.inl h))
    rintro ⟨⟨v,y⟩,hm,he⟩
    let p := R.change.symm y
    have hs : p.val ∈ square R.support := hm
    have hy : R.chart (v,R.change p) = s.old x := by
      rw [show R.change p = y from R.change.apply_symm_apply _]; exact he
    by_cases h : 0 ≤ p.val.1
    · let w : D := ⟨p.val,⟨h,(le_abs_self _).trans hs.1.le⟩,abs_le.mp hs.2.le⟩
      exact hx (Or.inr ⟨(v,w),s.oldEmb.injective ((R.oldChart (v,inc w)).trans hy)⟩)
    · let z : Rim k q × quadrant R.radius :=
        (v,⟨p.val,p.property.1,le_of_not_ge h,p.property.2.resolve_left h⟩)
      obtain ⟨w,hw,_⟩ := (s.meet x (R.right z)).mp (hy.symm.trans (R.blockChart z).symm)
      exact hx (Or.inl ⟨w,hw⟩)

theorem compareOfFace (s : Attachment C.W Y a) (t : Attachment C.W Z a)
    (ha : Disjoint (range C.incoming.map) (range a))
    {e : Y.X → Z.X} (he : IsDiffeomorphism Y.smooth Z.smooth e)
    (eq : EqOn (e ∘ s.old) t.old (range C.incoming.map)) :
    ∃ g, IsDiffeomorphism Y.smooth Z.smooth g ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn (g ∘ s.old) t.old U := by
  obtain ⟨_,hv,hj⟩ := oldPatch C s ha
  obtain ⟨_,ht,hl⟩ := oldPatch C t ha
  exact promote C hj hl hv ht he eq

open private DCollar.push from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar

lemma embeddingMatches {i : W.X → Y.X} (hi : IsSmoothEmbedding W.smooth Y.smooth i)
    (z : W.X) : matchesAt (charts W.smooth) (charts Y.smooth) i z := by
  obtain ⟨e,he⟩ := hi.2.2.2
  have emb : IsEmbedding i := by
    rw [show i = Subtype.val ∘ e from (funext he).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  intro n s f x _
  refine ⟨DGlue.smoothPlots hi.1,?_⟩
  intro h
  obtain ⟨b,hb,hy⟩ := Y.smooth.smoothStructure.property.1.1 (i (f x))
  have hf : ContinuousAt f x := emb.toIsInducing.continuousAt_iff.mpr h.1
  refine ⟨hf,?_⟩
  intro c hc hx
  apply DCollar.push hf (i := fun y => (b (i y)).val) (h.2 b hb hy)
  exact SubmanifoldRestrictions.immersion_coordinate_recovery W.smooth Y.smooth i
    hi.1 hi.2.2.1 (f x) c b hc hb hx hy

variable {M : Closed.{u} d}

lemma layerPatch (s : Layer C.W Y M)
    (ha : Disjoint (range C.incoming.map) (range (Subtype.val ∘ s.foot))) :
    ∃ U, range C.incoming.map ⊆ U ∧ Patch C.W Y s.old U := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : CompactSpace M.X := M.closed.1
  have ho := (isCompact_range s.stripEmb.continuous).isClosed.isOpen_compl
  obtain ⟨e,he⟩ := s.oldEmb.2.2.2
  have emb : IsEmbedding s.old := by
    rw [show s.old = Subtype.val ∘ e from (funext he).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨s.old ⁻¹' (range s.strip)ᶜ,?_,emb,ho.preimage emb.continuous,?_,
    fun x _ => embeddingMatches (W := C.W) (Y := Y) s.oldEmb x⟩
  · intro x hx
    rintro ⟨⟨u,t⟩,ht⟩
    have ht0 : t = 0 := (s.meet (u,t)).mp ⟨x,ht.symm⟩
    subst t
    exact disjoint_left.mp ha hx ⟨u,emb.injective ((s.bottom u).symm.trans ht)⟩
  · rw [image_preimage_eq_of_subset]
    · exact ho
    · intro y hy
      exact (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; exact mem_univ _).resolve_left hy

theorem absorbOfFace (s : Layer C.W Y M)
    (ha : Disjoint (range C.incoming.map) (range (Subtype.val ∘ s.foot)))
    {e : C.W.X → Y.X} (he : IsDiffeomorphism C.W.smooth Y.smooth e)
    (eq : EqOn e s.old (range C.incoming.map)) :
    ∃ g, IsDiffeomorphism C.W.smooth Y.smooth g ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn g s.old U := by
  obtain ⟨_,ht,hl⟩ := layerPatch C s ha
  have hj : Patch C.W C.W id univ :=
    ⟨.id,isOpen_univ,by simp,fun _ _ _ _ _ _ _ => Iff.rfl⟩
  exact promote C hj hl (subset_univ _) ht he eq

section Push
variable {b : Wall k q → W.X}

lemma descend (s : Pushout W Y b) (t : Pushout W Z b) :
    ∃ e : Y.X → Z.X, Continuous e ∧ e ∘ s.old = t.old ∧ e ∘ s.block = t.block := by
  let j := Sum.elim s.old s.block
  let l := Sum.elim t.old t.block
  have h : ∀ x y, j x = j y → l x = l y := by
    rintro (x|p) (y|r) he
    · exact congrArg t.old (s.oldEmb.injective he)
    · exact (t.meet _ _).mpr ((s.meet _ _).mp he)
    · exact ((t.meet _ _).mpr ((s.meet _ _).mp he.symm)).symm
    · exact congrArg t.block (s.blockEmb.injective he)
  obtain ⟨i,hi⟩ := s.quotientMap.surjective.hasRightInverse
  have eq : (l ∘ i) ∘ j = l := funext fun x => h _ _ (hi (j x))
  refine ⟨l ∘ i,s.quotientMap.continuous_iff.mpr ?_,funext fun x => congrFun eq (.inl x),
    funext fun p => congrFun eq (.inr p)⟩
  change Continuous ((l ∘ i) ∘ j)
  rw [eq]
  exact t.quotientMap.continuous

theorem pushHomeo (s : Pushout W Y b) (t : Pushout W Z b) :
    ∃ e : Y.X ≃ₜ Z.X, e ∘ s.old = t.old ∧ e ∘ s.block = t.block := by
  obtain ⟨e,ce,eo,eb⟩ := descend s t
  obtain ⟨i,ci,io,ib⟩ := descend t s
  refine ⟨⟨⟨e,i,?_,?_⟩,ce,ci⟩,eo,eb⟩
  · intro y
    obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
    · exact (congrArg i (congrFun eo x)).trans (congrFun io x)
    · exact (congrArg i (congrFun eb p)).trans (congrFun ib p)
  · intro z
    obtain ⟨x|p,rfl⟩ := t.quotientMap.surjective z
    · exact (congrArg e (congrFun io x)).trans (congrFun eo x)
    · exact (congrArg e (congrFun ib p)).trans (congrFun eb p)

lemma viaPiece {X : Type*} {P : Plots X} {j : X → Y.X} {l : X → Z.X}
    {e : Y.X ≃ₜ Z.X} (eq : e ∘ j = l) (ij : Function.Injective j) (ho : IsOpen (range j))
    (z : X) (hj : matchesAt P (charts Y.smooth) j z)
    (hl : matchesAt P (charts Z.smooth) l z) :
    matchesAt (charts Y.smooth) (charts Z.smooth) e (j z) := by
  intro n D f x hx
  let : Nonempty X := ⟨z⟩
  let g := Function.invFun j ∘ f
  have sub (cf : ContinuousAt f x) : j ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [cf.eventually (ho.eventually_mem (show f x ∈ range j by rw [hx]; exact mem_range_self _))] with y hy
    exact Function.invFun_eq hy
  have h (cf : ContinuousAt f x) (inj : Function.Injective j) :
      charts Y.smooth D f x ↔ charts Z.smooth D (e ∘ f) x := by
    have gz : g x = z := inj ((sub cf).eq_of_nhds.trans hx)
    have w := (hj n D g x gz).symm.trans (hl n D g x gz)
    rw [← eq] at w
    exact ⟨fun a => CollarComparison.charts_congr (w.mp
      (CollarComparison.charts_congr a (sub cf).symm)) ((sub cf).fun_comp e),
      fun a => CollarComparison.charts_congr (w.mpr
        (CollarComparison.charts_congr a ((sub cf).fun_comp e).symm)) (sub cf)⟩
  exact ⟨fun a => (h a.1 ij).mp a,fun a => (h
    (e.isEmbedding.toIsInducing.continuousAt_iff.mpr a.1) ij).mpr a⟩

lemma diffeoOfMatches (e : Y.X ≃ₜ Z.X)
    (h : ∀ x, matchesAt (charts Y.smooth) (charts Z.smooth) e x) :
    IsDiffeomorphism Y.smooth Z.smooth e := by
  refine ⟨DGlue.smoothOfMatches e.continuous h,e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩
  intro z n D f x _
  have a := h _ n D (e.symm ∘ f) x rfl
  rw [show e ∘ e.symm ∘ f = f from funext fun y => e.apply_symm_apply (f y)] at a
  exact a.symm

theorem compareBirth [CompactSpace W.X] {a₀ : Wall 0 q → W.X}
    (s : Attachment W Y a₀) (t : Attachment W Z a₀) :
    ∃ e, IsDiffeomorphism Y.smooth Z.smooth e ∧ e ∘ s.old = t.old ∧
      e ∘ s.block = t.block := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  have empty (x : HandleData.Sphere 0) : False := by
    have h := x.property
    rw [Subsingleton.elim x.val 0,norm_zero] at h
    exact zero_ne_one h
  have sep (x : W.X) (p : Handle 0 q) (h : s.old x = s.block p) : False := by
    obtain ⟨v,_⟩ := (s.meet x p).mp h
    exact empty v.1
  have eq : range s.old = (range s.block)ᶜ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩ ⟨p,hp⟩
      exact sep x p hp.symm
    · intro hn
      obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
      · exact mem_range_self x
      · exact (hn (mem_range_self p)).elim
  have ho : IsOpen (range s.old) := eq.symm ▸
    (isCompact_range s.blockEmb.continuous).isClosed.isOpen_compl
  have hb : IsOpen (range s.block) := by
    have h := (isCompact_range s.oldEmb.continuous).isClosed.isOpen_compl
    rwa [eq,compl_compl] at h
  have nz {T : Body.{u} (d+1)} (u : Attachment W T a₀) (z : T.X) :
      z ∉ u.rounding.zone := by
    rintro ⟨p,_⟩
    exact empty p.1.1
  obtain ⟨e,eo,eb⟩ := pushHomeo s.toPushout t.toPushout
  refine ⟨e,diffeoOfMatches (Y := Y) (Z := Z) e ?_,eo,eb⟩
  intro y
  obtain ⟨x|p,rfl⟩ := s.quotientMap.surjective y
  · have hx : x ∉ range a₀ := by rintro ⟨z,_⟩; exact empty z.1
    exact viaPiece (Y := Y) (Z := Z) (e := e) (j := s.old) (l := t.old)
      eo s.oldEmb.injective ho x (s.original x (nz s _) hx) (t.original x (nz t _) hx)
  · have hp : p ∉ range wall := by rintro ⟨z,_⟩; exact empty z.1
    exact viaPiece (Y := Y) (Z := Z) (e := e) (j := s.block) (l := t.block)
      eb s.blockEmb.injective hb p (s.added p (nz s _) hp) (t.added p (nz t _) hp)

end Push

theorem absorbEmpty [IsEmpty M.X] (s : Layer C.W Y M) :
    IsDiffeomorphism C.W.smooth Y.smooth s.old := by
  obtain ⟨e,he⟩ := s.oldEmb.2.2.2
  have emb : IsEmbedding s.old := by
    rw [show s.old = Subtype.val ∘ e from (funext he).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  have sur : Function.Surjective s.old := by
    intro y
    rcases (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; exact mem_univ _) with
      ⟨p,_⟩|h
    · exact isEmptyElim p.1
    · exact h
  let E := Equiv.ofBijective s.old ⟨emb.injective,sur⟩
  have ci : Continuous E.symm := by
    apply emb.toIsInducing.continuous_iff.mpr
    rw [show s.old ∘ E.symm = id from funext E.apply_symm_apply]
    exact continuous_id
  exact diffeoOfMatches (Y := C.W) (Z := Y) ⟨E,emb.continuous,ci⟩
    (embeddingMatches (W := C.W) (Y := Y) s.oldEmb)

/-- The topological comparison has the required smooth germs near the incoming
face even when its behavior along the gluing locus is unknown. -/
theorem localComparison (s : Attachment C.W Y a) (t : Attachment C.W Z a)
    (ha : Disjoint (range C.incoming.map) (range a)) :
    ∃ e : Y.X ≃ₜ Z.X, e ∘ s.old = t.old ∧ e ∘ s.block = t.block ∧
      ∃ V, IsOpen V ∧ s.old '' range C.incoming.map ⊆ V ∧
        ∀ y ∈ V, matchesAt (charts Y.smooth) (charts Z.smooth) e y := by
  obtain ⟨e,eo,eb⟩ := pushHomeo s.toPushout t.toPushout
  obtain ⟨U,hu,hj⟩ := oldPatch C s ha
  obtain ⟨T,ht,hl⟩ := oldPatch C t ha
  refine ⟨e,eo,eb,s.old '' (U ∩ T),?_,image_mono (subset_inter hu ht),?_⟩
  · rw [Set.image_inter hj.emb.injective]
    obtain ⟨V,hV,ev⟩ := hj.emb.toIsInducing.isOpen_iff.mp hl.src
    rw [← ev,image_preimage_eq_inter_range,← inter_assoc,
      inter_eq_self_of_subset_left (show s.old '' U ∩ V ⊆ range s.old from
        inter_subset_left.trans (image_subset_range _ _))]
    exact hj.tgt.inter hV
  · rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
    let j := s.old ∘ (Subtype.val : U → C.W.X)
    let l := t.old ∘ (Subtype.val : U → C.W.X)
    let P : Plots U := fun D g p => charts C.W.smooth D (Subtype.val ∘ g) p
    have hjo : IsOpen (range j) := by
      rw [show range j = s.old '' U by unfold j; rw [range_comp,Subtype.range_coe]]
      exact hj.tgt
    exact viaPiece (Y := Y) (Z := Z) (P := P) (e := e) (j := j) (l := l)
      (funext fun z => congrFun eo z.val) (s.oldEmb.injective.comp Subtype.val_injective)
      hjo ⟨x,hx⟩
      (fun n D g p h => hj.plots x hx n D (Subtype.val ∘ g) p (congrArg Subtype.val h))
      (fun n D g p h => hl.plots x hx' n D (Subtype.val ∘ g) p (congrArg Subtype.val h))

end JointTopology.Reorder.Germs

namespace JointTopology.Reorder.Germs.Slide
open HandleData SmoothManifolds Set Filter Topology
  RelativeManifoldApproximation CollarComparison
open scoped ContDiff
universe u
variable {d m : ℕ} {Y : Body.{u} (d+1)}
set_option maxHeartbeats 800000

/-- Euclidean coordinates on the entire interior with a smooth retraction. -/
structure Frame (Y : Body.{u} (d+1)) (m : ℕ) where
  j : Y.X → Euclidean m
  inj : InjOn j (manifoldInterior Y.smooth)
  V : Set (Euclidean m)
  vo : IsOpen V
  mem : ∀ y ∈ manifoldInterior Y.smooth, j y ∈ V
  r : Euclidean m → Y.X
  ret : ∀ y ∈ manifoldInterior Y.smooth, r (j y) = y
  push : ∀ {n} {D : Set (Euclidean n)} {f : D → Y.X} {x : D},
    f x ∈ manifoldInterior Y.smooth → charts Y.smooth D f x → ambient j D f x
  pull : ∀ {n} {D : Set (Euclidean n)} {f : D → Euclidean m} {x : D},
    f x ∈ V → ambient id D f x → charts Y.smooth D (r ∘ f) x

lemma frame [Nonempty Y.X] : Nonempty (Frame Y (2*(d+1)+1)) := by
  classical
  obtain ⟨B,⟨ho,hB,hs⟩,hb,_⟩ := DCoordinates.interior Y.smooth
  obtain ⟨S,hBS,hSB⟩ := exists_boundaryless_euclidean_smoothManifold B hb
  obtain ⟨j,hj,hi,_,h,hh⟩ := ProperWhitney.exists_proper_embedding S
  have he : IsEmbedding (j ∘ h.symm) := by
    have e : j ∘ h.symm = (Subtype.val : range j → _) := by
      funext y
      simpa only [Function.comp_apply,h.apply_symm_apply] using (hh (h.symm y)).symm
    rw [e]
    exact IsEmbedding.subtypeVal
  obtain ⟨R'⟩ := retraction_of_tubular EuclideanTubular.euclidean_tubular
    (transportedManifold S h) _ (euclideanImmersion_transport S h j hj)
    (hi.comp h.symm.injective) ⟨he.toHomeomorph,fun _ => rfl⟩
  obtain ⟨R⟩ := retraction_transport_back S h j R'
  let J := fun y : Y.X => if hy : y ∈ manifoldInterior Y.smooth then j ⟨y,hy⟩ else 0
  let r := fun w => if hw : w ∈ R.domain then (R.retract ⟨w,hw⟩).val else Classical.arbitrary Y.X
  refine ⟨J,?_,R.domain,R.open_domain,?_,r,?_,?_,?_⟩
  · intro x hx y hy e
    simp only [J,dite_eq_left hx,dite_eq_left hy] at e
    exact congrArg Subtype.val (hi e)
  · intro y hy
    simpa only [J,dite_eq_left hy] using R.image_mem ⟨y,hy⟩
  · intro y hy
    simp only [r,J,dite_eq_left hy,dite_eq_left (R.image_mem _),R.retracts]
  · intro n D f x hx hf
    let p : manifoldInterior Y.smooth := ⟨f x,hx⟩
    let g := fun z : D => if hz : f z ∈ manifoldInterior Y.smooth then
      (⟨f z,hz⟩ : manifoldInterior Y.smooth) else p
    have eg : Subtype.val ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hf.1.eventually (ho.eventually_mem hx)] with y hy
      simp [g,hy]
    have cg : ContinuousAt g x :=
      IsEmbedding.subtypeVal.continuousAt_iff.mpr (hf.1.congr eg.symm)
    obtain ⟨c,hc,hp⟩ := Y.smooth.smoothStructure.property.1.1 (g x).val
    let b := c.subtypeRestr (s := ⟨manifoldInterior Y.smooth,ho⟩) ⟨p⟩
    have hbm : b ∈ B.smoothStructure.val := by
      rw [hB]
      exact subset_maximalExtension (BoundaryOrientations.openSubsetAtlas_isContDiffAtlas _ _ ho)
        ⟨⟨p⟩,c,hc,rfl⟩
    have hh' := smoothEuclideanAt_comp B S (hBS (g x)) (hj.1 (g x))
    have a : ambient j D g x := LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (hh'.2 b hbm (by
        simpa only [b,OpenPartialHomeomorph.subtypeRestr_source,mem_preimage] using hp)) cg rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (g y)).val) x from
        (charts_congr hf eg.symm).2 c hc hp)
    obtain ⟨U,o,hx',F,hF,e⟩ := a
    refine ⟨U,o,hx',F,hF,e.trans ?_⟩
    filter_upwards [hf.1.eventually (ho.eventually_mem hx)] with y hy
    simp [J,g,hy]
  · intro n D f x hx hf
    let g := fun y : D => if hy : f y ∈ R.domain then (⟨f y,hy⟩ : R.domain) else ⟨f x,hx⟩
    obtain ⟨U,o,hx',F,hF,e⟩ := hf
    have cf : ContinuousAt f x := ((hF.continuousOn.continuousAt (o.mem_nhds hx')).comp
      continuous_subtype_val.continuousAt).congr e
    have ev := cf.eventually (R.open_domain.eventually_mem hx)
    have eg : Subtype.val ∘ g =ᶠ[𝓝 x] f := ev.mono fun y hy => by simp [g,hy]
    have cg : ContinuousAt g x := IsEmbedding.subtypeVal.continuousAt_iff.mpr (cf.congr eg.symm)
    have hr := R.continuous_retract.continuousAt.comp cg
    have a : charts S D (R.retract ∘ g) x := by
      refine ⟨hr,?_⟩
      intro b hbm hy
      have aa := LocalCoordinateExtension.comp
        (LocalCoordinateExtension.precomp (R.smooth_germs (g x) b hbm hy) cg rfl)
        (show MapData.LocalCoordinateExtension ⊤ Subtype.val (Subtype.val ∘ g) x from
          ⟨U,o,hx',F,hF,e.trans eg.symm⟩)
      exact aa
    apply charts_congr (DGlue.smoothPlots hs (DGlue.smoothPlots hSB a))
    filter_upwards [ev] with y hy
    simp [r,g,hy]

lemma inverseAt {H : ℝ → Y.X → Y.X} (h0 : ∀ y, H 0 y = y)
    {y : Y.X} (hy : y ∈ manifoldInterior Y.smooth)
    (hp : ∀ {n} (D : Set (Euclidean n)) (q : D) (u : D → ℝ) (v : D → Y.X),
      u q = 0 → v q = y → ambient id D u q → charts Y.smooth D v q →
      charts Y.smooth D (fun z => H (u z) (v z)) q) :
    InversePatch Y H 0 y := by
  obtain ⟨j,hj,hy,hi⟩ := hy
  obtain ⟨F,hF⟩ := represents_of_plots (M := Y) (H := H) (t := 0) hj hy
    (by rwa [h0]) hp
  have e : F (0,(j y).val) = (j y).val := by
    have a := hF.slice.self_of_nhds.2
    rwa [h0] at a
  have hm : modelSet (d+1) Y.kind ∈ 𝓝 (j y).val := mem_interior_iff_mem_nhds.mp hi
  apply make_patch hj hF
  · have h : ∀ᶠ p in 𝓝 (j y), F (0,p.val) = p.val := by
      filter_upwards [(j.symm.continuousAt (j.map_source hy)).eventually
        (show ∀ᶠ x in 𝓝 (j.symm (j y)), H 0 x ∈ j.source ∧ F (0,(j x).val) = (j (H 0 x)).val
          by rw [j.left_inv hy]; exact hF.slice),j.open_target.eventually_mem (j.map_source hy)]
        with p hp' ht
      simpa only [h0,j.right_inv ht] using hp'.2
    rw [← nhdsWithin_eq_nhds.mpr hm,nhdsWithin_eq_map_subtype_coe (j y).property]
    exact eventually_map.mpr h
  · have c := hF.2.1.diff.continuousAt
    have hf : modelSet (d+1) Y.kind ∈ 𝓝 (F (0,(j y).val)) := by rwa [e]
    filter_upwards [c hf,continuous_snd.continuousAt hm] with z hz hz'
    exact iff_of_true hz hz'

variable {n : ℕ} {D : Set (Euclidean n)} {x : D}

lemma cutoffPlot {χ : Y.X → ℝ} (hχ : PartitionData.ScalarSmooth Y.smooth.smoothStructure.val χ)
    {f : D → Y.X} (hf : charts Y.smooth D f x) : ambient id D (χ ∘ f) x := by
  obtain ⟨j,hj,hy⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  obtain ⟨C,⟨V,hV,hx,hC⟩,e⟩ := cutoff_nice (M := Y) hj hχ hy
  obtain ⟨U,ho,hp,G,hG,eg⟩ := hf.2 j hj hy
  refine ⟨_,hG.continuousOn.isOpen_inter_preimage ho hV,⟨hp,?_⟩,C ∘ G,
    hC.comp (hG.mono inter_subset_left) (fun _ h => h.2),?_⟩
  · change G x.val ∈ V
    rw [show G x.val = (j (f x)).val from eg.eq_of_nhds]
    exact hx
  · exact (eg.fun_comp C).trans (hf.1.eventually e)

variable (P : Frame Y m) (G : ℝ × Euclidean m → Euclidean m) (χ : Y.X → ℝ)

open Classical in
def motion (t : ℝ) (y : Y.X) :=
  if y ∈ manifoldInterior Y.smooth then P.r (G (χ y*t,P.j y)) else y

theorem motionSmall (hg : ContDiff ℝ ∞ G) (h0 : ∀ z, G (0,z) = z)
    (hc : PartitionData.ScalarSmooth Y.smooth.smoothStructure.val χ)
    (hk : IsCompact (tsupport χ)) (hi : tsupport χ ⊆ manifoldInterior Y.smooth) :
    ∀ᶠ t in 𝓝 (0:ℝ), IsDiffeomorphism Y.smooth Y.smooth (motion P G χ t) := by
  have zero (y) : motion P G χ 0 y = y := by
    by_cases hy : y ∈ manifoldInterior Y.smooth
    · simp only [motion,ite_eq_left hy,mul_zero,h0,P.ret y hy]
    · exact ite_eq_right hy
  apply smallStep hk zero
  · intro t y hy
    have hz : χ y = 0 := by
      by_contra h
      exact hy (subset_closure (show y ∈ Function.support χ from h))
    simpa only [motion,hz,zero_mul] using zero y
  intro y hy
  apply inverseAt zero (hi hy)
  intro n D q u v hu hv up vp
  have h := P.push (show v q ∈ manifoldInterior Y.smooth by rw [hv]; exact hi hy) vp
  have hp : ambient id D (fun z => G (χ (v z)*u z,P.j (v z))) q := by
    obtain ⟨A,ao,qa,a,da,ea⟩ := cutoffPlot (Y := Y) hc vp
    obtain ⟨B,bo,qb,b,db,eb⟩ := up
    obtain ⟨T,to',qt,c,dc,ec⟩ := h
    refine ⟨(A ∩ B) ∩ T,(ao.inter bo).inter to',⟨⟨qa,qb⟩,qt⟩,
      G ∘ (fun w => (a w * b w,c w)),hg.comp_contDiffOn
        ((((da.mono inter_subset_left).mul (db.mono inter_subset_right)).mono
          inter_subset_left).prodMk (dc.mono inter_subset_right)),?_⟩
    filter_upwards [ea,eb,ec] with z ha hb he
    exact congrArg G (Prod.ext (congrArg₂ (· * ·) ha hb) he)
  have hm : G (χ (v q)*u q,P.j (v q)) ∈ P.V := by
    rw [hu,mul_zero,h0,hv]
    exact P.mem y (hi hy)
  apply charts_congr (P.pull hm hp)
  filter_upwards [vp.1.eventually ((isOpen_manifoldInterior Y.smooth).eventually_mem
    (show v q ∈ manifoldInterior Y.smooth by rw [hv]; exact hi hy))] with z hz
  exact (ite_eq_left hz).symm

lemma Frame.cont {y : Y.X} (hy : y ∈ manifoldInterior Y.smooth) : ContinuousAt P.j y := by
  obtain ⟨j,hj,h⟩ := Y.smooth.smoothStructure.property.1.1 y
  obtain ⟨U,o,hx,F,hF,e⟩ := P.push (by rwa [j.left_inv h] : j.symm (j y) ∈ manifoldInterior Y.smooth)
    (chart_symm_identity_plot (R := Y.smooth) hj (j.map_source h))
  have cj := continuous_subtype_val.continuousAt.comp (j.continuousAt h)
  apply ((hF.continuousOn.continuousAt (o.mem_nhds hx)).comp (f := Subtype.val ∘ j) cj).congr
  filter_upwards [(j.continuousAt h).eventually e,j.open_source.eventually_mem h] with z hz he
  exact hz.trans (congrArg P.j (j.left_inv he))

variable {M : Closed.{u} d} {W : Body.{u} (d+1)} (s : Layer W Y M)
abbrev Short := Icc (0:ℝ) (1/3)
def low (p : M.X × Short) : M.X × unitInterval :=
  (p.1,⟨p.2.val,p.2.property.1,p.2.property.2.trans (by norm_num)⟩)
def raised (p : Short × M.X × Short) : M.X × unitInterval :=
  (p.2.1,⟨p.2.2.val+p.1.val,add_nonneg p.2.2.property.1 p.1.property.1,
    by linarith [p.2.2.property.2,p.1.property.2]⟩)

lemma inside (p : M.X × unitInterval) (hp : p.2.val < 1) :
    s.strip p ∈ manifoldInterior Y.smooth := by
  rw [← compl_intrinsicBoundary]
  intro h
  apply hp.ne
  rw [(s.top p).mp h]
  rfl

lemma lowIn (p : M.X × Short) : s.strip (low p) ∈ manifoldInterior Y.smooth :=
  inside s _ (p.2.property.2.trans_lt (by norm_num))

def code (p : Short × M.X × Short) : ℝ × Euclidean m :=
  (p.1.val,P.j (s.strip (low p.2)))

lemma translation :
    ∃ G : ℝ × Euclidean m → Euclidean m, ContDiff ℝ ∞ G ∧
      (∀ z, G (0,z) = z) ∧
      ∀ p : Short × M.X × Short, G (code P s p) = P.j (s.strip (raised p)) := by
  let : CompactSpace M.X := M.closed.1
  have cc : Continuous (code P s) := by
    refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
    apply continuous_iff_continuousAt.mpr
    intro p
    have c := s.stripEmb.continuous.comp (show Continuous (fun z : Short × M.X × Short => low z.2) by unfold low; fun_prop)
    exact (P.cont (lowIn s p.2)).comp (f := fun z : Short × M.X × Short => s.strip (low z.2)) c.continuousAt
  have ic : Function.Injective (code P s) := by
    intro a b h
    have e := s.stripEmb.injective (P.inj (lowIn s a.2) (lowIn s b.2) (congrArg Prod.snd h))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h))
      (Prod.ext (congrArg (fun z : M.X × unitInterval => z.1) e) (Subtype.ext (congrArg (fun z => z.2.val) e)))
  have test : ∀ n (D : Set (Euclidean n)) (f : D → Short × M.X × Short) x,
      ambient (code P s) D f x → ambient (fun z => P.j (s.strip (raised z))) D f x := by
    intro n D f x h
    obtain ⟨U,o,hx,F,hF,e⟩ := h
    have ht : ambient id D (fun z => (f z).1.val) x :=
      ⟨U,o,hx,Prod.fst ∘ F,hF.fst,e.mono fun _ he => congrArg Prod.fst he⟩
    let g := fun z => low (f z).2
    have hj : ambient id D (P.j ∘ s.strip ∘ g) x :=
      ⟨U,o,hx,Prod.snd ∘ F,hF.snd,e.mono fun _ he => congrArg Prod.snd he⟩
    have hg : charts Y.smooth D (s.strip ∘ g) x := by
      apply charts_congr (P.pull (P.mem _ (lowIn s (f x).2)) hj)
      exact Eventually.of_forall fun z => P.ret _ (lowIn s (f z).2)
    obtain ⟨hu,hv⟩ := (s.product _ n D g x rfl).mpr hg
    have hs : ambient id D (fun z => (f z).2.2.val) x := hv
    have hm : s.strip (raised (f x)) ∈ manifoldInterior Y.smooth := by
      apply inside
      change (f x).2.2.val + (f x).1.val < 1
      linarith [(f x).2.2.property.2,(f x).1.property.2]
    exact P.push (f := s.strip ∘ raised ∘ f) hm
      ((s.product _ n D (raised ∘ f) x rfl).mp ⟨hu,scalar_sum hs ht⟩)
  let E := Equiv.ofInjective (code P s) ic
  let : CompactSpace (range (code P s)) := isCompact_iff_compactSpace.mp (isCompact_range cc)
  obtain ⟨H,hH,eqH⟩ := Surgery.Radial.extendPlot (Subtype.val : range (code P s) → _) continuous_subtype_val Subtype.val_injective (fun z => P.j (s.strip (raised (E.symm z)))) (by
    intro n D f x h
    apply test n D (E.symm ∘ f) x
    have eq : code P s ∘ E.symm = Subtype.val := funext fun z => congrArg Subtype.val (E.apply_symm_apply z)
    obtain ⟨U,o,hx,F,hF,e⟩ := h
    exact ⟨U,o,hx,F,hF,e.trans (Eventually.of_forall fun z => (congrFun eq (f z)).symm)⟩)
  have eq (p) : H (code P s p) = P.j (s.strip (raised p)) := by
    exact (eqH (E p)).trans (congrArg (fun z => P.j (s.strip (raised z))) (E.symm_apply_apply p))
  refine ⟨fun p => H p - H (0,p.2) + p.2,?_,fun z => by simp,?_⟩
  · exact (hH.sub (hH.comp (contDiff_const.prodMk contDiff_snd))).add contDiff_snd
  intro p
  let q : Short × M.X × Short := (⟨0,le_rfl,by norm_num⟩,p.2)
  have e : raised q = low p.2 := Prod.ext rfl (Subtype.ext (add_zero _))
  change H (code P s p) - H (code P s q) + P.j (s.strip (low p.2)) = _
  rw [eq,eq,e,sub_add_cancel]

abbrev I := unitInterval

lemma slide [Nonempty Y.X] :
    ∃ (F : Y.X → Y.X) (t : I), IsDiffeomorphism Y.smooth Y.smooth F ∧
      0 < t ∧ t < 1 ∧ EqOn F id (boundary Y.smooth) ∧
      ∀ x : M.X, ∃ g : I → I, Continuous g ∧ g 0 = t ∧ g 1 = 1 ∧
        ∀ r, F (s.strip (x,r)) = s.strip (x,g r) := by
  let : CompactSpace M.X := M.closed.1
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let K := range (fun x => s.strip (x,0))
  let T := {p : M.X × I | 1/3 ≤ p.2.val}
  have kt : IsCompact T := (isClosed_le continuous_const
    (continuous_subtype_val.comp continuous_snd)).isCompact
  have kc : IsCompact K := isCompact_range
    (s.stripEmb.continuous.comp (continuous_id.prodMk continuous_const))
  have sub : K ⊆ manifoldInterior Y.smooth \ s.strip '' T := by
    rintro _ ⟨x,rfl⟩
    refine ⟨inside s (x,0) zero_lt_one,?_⟩
    rintro ⟨p,hp,he⟩
    rw [s.stripEmb.injective he] at hp
    exact (by norm_num : ¬(1:ℝ)/3 ≤ 0) hp
  obtain ⟨χ,hχ,bχ,⟨V,_,hV,eV⟩,supp,hk⟩ := Partition.compactSmoothCutoff Y.smooth K _
    kc ((isOpen_manifoldInterior _).sdiff (kt.image s.stripEmb.continuous).isClosed) sub
  obtain ⟨P⟩ := frame (Y := Y)
  obtain ⟨G,hg,h0,eg⟩ := translation P s
  have hi := supp.trans sdiff_subset
  obtain ⟨t,ht,hF⟩ := ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x ∈ Ioo 0 (1/3) from Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1/3)).and
    ((motionSmall P G χ hg h0 hχ hk hi).filter_mono nhdsWithin_le_nhds)).exists
  have ht1 : t < 1 := ht.2.trans (by norm_num)
  refine ⟨_,⟨t,ht.1.le,ht1.le⟩,hF,ht.1,ht1,?_,?_⟩
  · intro y hy
    exact ite_eq_right (show y ∉ manifoldInterior Y.smooth by
      rw [← compl_intrinsicBoundary]; exact not_not.mpr hy)
  intro x
  let y := fun r : I => s.strip (x,r)
  let a := fun r : I => χ (y r)*t
  have late (r : I) (hr : 1/3 ≤ r.val) : χ (y r) = 0 := by
    by_contra h
    exact (supp (subset_closure (show y r ∈ Function.support χ from h))).2 ⟨(x,r),hr,rfl⟩
  have ha (r : I) : a r ∈ Short :=
    ⟨mul_nonneg (bχ _).1 ht.1.le,(mul_le_of_le_one_left ht.1.le (bχ _).2).trans ht.2.le⟩
  have bound (r : I) : r.val + a r ∈ Icc (0:ℝ) 1 := by
    refine ⟨add_nonneg r.property.1 (ha r).1,?_⟩
    rcases le_total r.val (1/3) with h|h
    · linarith [(ha r).2]
    · simp only [a,late r h,zero_mul,add_zero]; exact r.property.2
  let g : I → I := fun r => ⟨_,bound r⟩
  refine ⟨g,?_,?_,?_,?_⟩
  · have ch : Continuous χ := continuous_iff_continuousAt.mpr fun z =>
      (continuous_apply 0).continuousAt.comp (hχ z).1
    have cy : Continuous y := s.stripEmb.continuous.comp (continuous_const.prodMk continuous_id)
    exact (continuous_subtype_val.add ((ch.comp cy).mul continuous_const)).subtype_mk _
  · have h : χ (y 0) = 1 := eV (hV ⟨x,rfl⟩)
    apply Subtype.ext
    change (0:ℝ) + χ (y 0)*t = t
    rw [h,one_mul,zero_add]
  · apply Subtype.ext
    change (1:ℝ) + χ (y 1)*t = 1
    rw [late 1 (by change (1:ℝ)/3 ≤ 1; norm_num),zero_mul,add_zero]
  intro r
  rcases le_total r.val (1/3) with hr|hr
  · let p : Short × M.X × Short := (⟨_,ha r⟩,x,⟨r.val,r.property.1,hr⟩)
    have hy := lowIn s p.2
    change s.strip (x,r) ∈ manifoldInterior Y.smooth at hy
    rw [motion,ite_eq_left hy]
    change P.r (G (code P s p)) = s.strip (raised p)
    rw [eg,P.ret _ (inside s _ (by
      change r.val + a r < 1
      linarith [(ha r).2]))]
  · have ge : g r = r := Subtype.ext (show r.val + χ (y r)*t = r.val by
      rw [late r hr,zero_mul,add_zero])
    rw [ge]
    by_cases hy : y r ∈ manifoldInterior Y.smooth
    · change motion P G χ t (y r) = y r
      rw [motion,ite_eq_left hy,late r hr,zero_mul,h0,P.ret _ hy]
    · exact ite_eq_right hy

structure Compression (t : I) where
  b : I → I
  inj : Function.Injective b
  range_b : range b = Iic t
  fixed : ∃ ε : ℝ, 0 < ε ∧ ∀ r : I, r.val ≤ ε → b r = r
  plots : ∀ {n} (D : Set (Euclidean n)) (f : D → I) (x : D),
    ambient Subtype.val D f x ↔ ambient Subtype.val D (b ∘ f) x

lemma compression {t : I} (ht : 0 < t) (ht1 : t < 1) : Nonempty (Compression t) := by
  have h : 0 < t.val := ht
  have h1 : t.val < 1 := ht1
  let a := fun x : ℝ => (1-t.val)*Real.smoothTransition (2*x/t.val-1)
  let B := fun x : ℝ => x + a x
  have ca : ContDiff ℝ ∞ a := contDiff_const.mul (Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const t.val).sub contDiff_const))
  have cb : ContDiff ℝ ∞ B := contDiff_id.add ca
  have ma : Monotone a := by
    intro x y e
    exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
      (show 2*x/t.val-1 ≤ 2*y/t.val-1 by gcongr)) (by linarith)
  have mb : StrictMono B := fun x y e => add_lt_add_of_lt_of_le e (ma e.le)
  have fixed (x : ℝ) (hx : x ≤ t.val/2) : B x = x := by
    have u : 2*x/t.val-1 ≤ 0 := sub_nonpos.mpr ((div_le_iff₀ h).mpr (by linarith))
    simp [B,a,Real.smoothTransition.zero_of_nonpos u]
  have b0 : B 0 = 0 := fixed _ (by linarith)
  have bt : B t.val = 1 := by
    have u : 1 ≤ 2*t.val/t.val-1 := by
      rw [mul_div_cancel_right₀ _ h.ne']; norm_num
    simp only [B,a,Real.smoothTransition.one_of_one_le u,mul_one]
    ring
  have ex (r : I) : ∃ y : I, B y.val = r.val := by
    obtain ⟨z,hz,ez⟩ := intermediate_value_Icc h.le cb.continuous.continuousOn
      (show r.val ∈ Icc (B 0) (B t.val) by rw [b0,bt]; exact r.property)
    exact ⟨⟨z,hz.1,hz.2.trans h1.le⟩,ez⟩
  choose b eb using ex
  refine ⟨b,fun x y e => Subtype.ext (by rw [← eb x,← eb y,e]),?_,
    ⟨t.val/2,by positivity,fun r hr => Subtype.ext (mb.injective ((eb r).trans (fixed _ hr).symm))⟩,?_⟩
  · ext r
    constructor
    · rintro ⟨z,rfl⟩
      exact mb.le_iff_le.mp (show B (b z).val ≤ B t.val by rw [eb,bt]; exact z.property.2)
    · intro hr
      let y : I := ⟨B r.val,by rw [← b0]; exact mb.monotone r.property.1,
        by rw [← bt]; exact mb.monotone (show r.val ≤ t.val from hr)⟩
      exact ⟨y,Subtype.ext (mb.injective (eb y))⟩
  · intro n D f x
    constructor
    · intro hf
      have hi : Function.Injective (fderiv ℝ B (b (f x)).val) := by
        have pos : 0 < deriv B (b (f x)).val := by
          have e := (hasDerivAt_id' (b (f x)).val).add
            ((ca.differentiable (by simp) _).hasDerivAt)
          change 0 < deriv ((fun x : ℝ => x) + a) _
          rw [e.deriv]
          exact add_pos_of_pos_of_nonneg zero_lt_one ma.deriv_nonneg
        intro z w e
        rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv,smul_eq_mul,smul_eq_mul] at e
        exact mul_right_cancel₀ pos.ne' e
      obtain ⟨j,hj,ej,hs⟩ := Surgery.Radial.smoothInverse isOpen_univ cb.contDiffOn
        (mem_univ _) hi
      have ht' : (f x).val ∈ j.target := by
        rw [← eb (f x),← ej]
        exact j.map_source hj
      have hp := Surgery.Radial.ambient_comp hf j.open_target ht' hs
      obtain ⟨U,o,hx,F,hF,e⟩ := hp
      refine ⟨U,o,hx,F,hF,e.trans ?_⟩
      have cont : ContinuousAt (fun z => (f z).val) x :=
        scalar_cont (f := fun z => (f z).val) hf
      filter_upwards [cont.eventually (j.open_target.eventually_mem ht')] with z hz
      apply mb.injective
      change B (j.symm (f z).val) = B (b (f z)).val
      rw [eb,← ej,j.right_inv hz]
    · intro hp
      have eq : B ∘ Subtype.val ∘ b = (Subtype.val : I → ℝ) := funext eb
      obtain ⟨U,o,hx,F,hF,e⟩ := Surgery.Radial.ambient_comp hp isOpen_univ (mem_univ _) cb.contDiffOn
      exact ⟨U,o,hx,F,hF,e.trans (Eventually.of_forall fun z => congrFun eq (f z))⟩

variable {t : I} (B : Compression t)

open Classical in
def squash (y : Y.X) : Y.X :=
  if h : y ∈ range s.strip then s.strip (h.choose.1,B.b h.choose.2) else y

lemma squash_strip (p : M.X × I) :
    squash s B (s.strip p) = s.strip (p.1,B.b p.2) := by
  have h := mem_range_self (f := s.strip) p
  rw [squash,dite_eq_left h,s.stripEmb.injective h.choose_spec]

lemma squash_old (x : W.X) : squash s B (s.old x) = s.old x := by
  obtain ⟨ε,he,h⟩ := B.fixed
  by_cases hx : s.old x ∈ range s.strip
  · obtain ⟨⟨a,r⟩,hr⟩ := hx
    have h0 : r = 0 := (s.meet (a,r)).mp ⟨x,hr.symm⟩
    subst r
    rw [← hr,squash_strip]
    exact congrArg s.strip (Prod.ext rfl (h 0 he.le))
  · exact dite_eq_right hx

lemma squash_inj : Function.Injective (squash s B) := by
  intro y z e
  by_cases hy : y ∈ range s.strip
  · obtain ⟨p,rfl⟩ := hy
    rw [squash_strip] at e
    by_cases hz : z ∈ range s.strip
    · obtain ⟨q,rfl⟩ := hz
      rw [squash_strip] at e
      have h := s.stripEmb.injective e
      exact congrArg s.strip (Prod.ext (Prod.mk.inj h).1 (B.inj (Prod.mk.inj h).2))
    · rw [squash,dite_eq_right hz] at e
      exact (hz ⟨_,e⟩).elim
  rw [squash,dite_eq_right hy] at e
  by_cases hz : z ∈ range s.strip
  · obtain ⟨p,rfl⟩ := hz
    rw [squash_strip] at e
    exact (hy ⟨_,e.symm⟩).elim
  exact e.trans (dite_eq_right hz)

lemma oldContinuous : Continuous s.old := continuous_iff_continuousAt.mpr fun x =>
  (s.oldEmb.1 x).1

lemma squashTest [CompactSpace W.X] {f : D → Y.X} (cf : ContinuousAt f x) :
    charts Y.smooth D f x ↔ charts Y.smooth D (squash s B ∘ f) x := by
  let : CompactSpace M.X := M.closed.1
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  by_cases h : f x ∈ range s.old
  · obtain ⟨ε,he,hb⟩ := B.fixed
    let T := {p : M.X × I | ε ≤ p.2.val}
    have kt : IsCompact T := (isClosed_le continuous_const
      (continuous_subtype_val.comp continuous_snd)).isCompact
    have hn : f x ∉ s.strip '' T := by
      rintro ⟨⟨u,r⟩,hr,e⟩
      have h0 : r = 0 := (s.meet (u,r)).mp (e.symm ▸ h)
      subst r
      exact he.not_ge hr
    have ev : squash s B ∘ f =ᶠ[𝓝 x] f := by
      filter_upwards [cf.eventually ((kt.image s.stripEmb.continuous).isClosed.isOpen_compl.eventually_mem hn)]
        with z hz
      change squash s B (f z) = f z
      by_cases hm : f z ∈ range s.strip
      · obtain ⟨⟨u,r⟩,hr⟩ := hm
        have a : r.val ≤ ε := le_of_not_ge fun h' => hz ⟨(u,r),h',hr⟩
        rw [← hr,squash_strip]
        exact congrArg s.strip (Prod.ext rfl (hb r a))
      exact dite_eq_right hm
    exact ⟨fun w => charts_congr w ev.symm,fun w => charts_congr w ev⟩
  · have ev : ∀ᶠ z in 𝓝 x, f z ∈ range s.strip := by
      filter_upwards [cf.eventually ((isCompact_range (oldContinuous s)).isClosed.isOpen_compl.eventually_mem h)]
        with z hz
      exact (show f z ∈ range s.strip ∪ range s.old by rw [s.cover]; exact mem_univ _).resolve_right hz
    let : Nonempty (M.X × I) := ⟨ev.self_of_nhds.choose⟩
    let g := Function.invFun s.strip ∘ f
    have eg : s.strip ∘ g =ᶠ[𝓝 x] f := ev.mono fun _ hy => Function.invFun_eq hy
    let l := fun y => ((g y).1,B.b (g y).2)
    have el : s.strip ∘ l =ᶠ[𝓝 x] squash s B ∘ f :=
      eg.mono fun y hy => (squash_strip s B (g y)).symm.trans (congrArg (squash s B) hy)
    have eq : charts Y.smooth D (s.strip ∘ g) x ↔ charts Y.smooth D (s.strip ∘ l) x :=
      (s.product _ n D g x rfl).symm.trans ((and_congr Iff.rfl
        (B.plots D (Prod.snd ∘ g) x)).trans (s.product _ n D l x rfl))
    exact ⟨fun w => charts_congr (eq.mp (charts_congr w eg.symm)) el,
      fun w => charts_congr (eq.mpr (charts_congr w el.symm)) eg⟩

lemma squashEmb [CompactSpace W.X] : IsEmbedding (squash s B) := by
  let : CompactSpace M.X := M.closed.1
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let : CompactSpace Y.X := ⟨s.cover ▸ ((isCompact_range s.stripEmb.continuous).union
    (isCompact_range (oldContinuous s)))⟩
  suffices h : Continuous (squash s B) from (h.isClosedEmbedding (squash_inj s B)).toIsEmbedding
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨j,hj,hy⟩ := Y.smooth.smoothStructure.property.1.1 y
  have a := chart_symm_identity_plot (R := Y.smooth) hj (j.map_source hy)
  have c := ((squashTest s B a.1).mp a).1
  apply (c.comp (j.continuousAt hy)).congr
  filter_upwards [j.open_source.eventually_mem hy] with z hz
  exact congrArg (squash s B) (j.left_inv hz)

lemma squashMem (p : M.X × I) :
    s.strip p ∈ range (squash s B) ↔ p.2 ≤ t := by
  constructor
  · rintro ⟨y,he⟩
    by_cases h : y ∈ range s.strip
    · obtain ⟨z,rfl⟩ := h
      rw [squash_strip] at he
      have e := s.stripEmb.injective he
      change p.2 ∈ Iic t
      rw [← B.range_b]
      exact ⟨z.2,congrArg Prod.snd e⟩
    · rw [squash,dite_eq_right h] at he
      exact (h ⟨p,he.symm⟩).elim
  · intro h
    obtain ⟨r,hr⟩ := (show p.2 ∈ range B.b by rw [B.range_b]; exact h)
    exact ⟨s.strip (p.1,r),(squash_strip s B _).trans (congrArg s.strip (Prod.ext rfl hr))⟩

lemma sameRange {F : Y.X → Y.X} (hF : IsDiffeomorphism Y.smooth Y.smooth F)
    (hg : ∀ x : M.X, ∃ g : I → I, Continuous g ∧ g 0 = t ∧ g 1 = 1 ∧
        ∀ r, F (s.strip (x,r)) = s.strip (x,g r)) :
    range (F ∘ s.old) = range (squash s B) := by
  obtain ⟨_,i,_,l,r⟩ := hF
  have hi := l.injective
  have pos (x : M.X) (u : I) :
      F (s.strip (x,u)) ∈ range (squash s B) ↔ u = 0 := by
    obtain ⟨g,c,g0,g1,e⟩ := hg x
    have inj : Function.Injective g := by
      intro a b h
      have he := (e a).trans ((congrArg (fun z => s.strip (x,z)) h).trans (e b).symm)
      exact congrArg Prod.snd (s.stripEmb.injective (hi he))
    have m := c.strictMono_of_inj_boundedOrder (by
      change g 0 ≤ g 1
      rw [g0,g1]
      exact t.property.2) inj
    rw [e,squashMem,← g0]
    exact m.le_iff_le.trans (le_bot_iff)
  ext y
  constructor
  · rintro ⟨w,rfl⟩
    change F (s.old w) ∈ range (squash s B)
    by_cases h : F (s.old w) ∈ range s.strip
    · obtain ⟨⟨x,v⟩,he⟩ := h
      rw [← he,squashMem]
      by_contra! hv
      obtain ⟨g,c,g0,g1,e⟩ := hg x
      obtain ⟨u,_,hu⟩ := intermediate_value_Icc (show (0:I) ≤ 1 from zero_le_one)
        c.continuousOn (show v ∈ Icc (g 0) (g 1) by
          rw [g0,g1]; exact ⟨hv.le,v.property.2⟩)
      have eq := hi ((e u).trans ((congrArg (fun z => s.strip (x,z)) hu).trans he))
      have hz : u = 0 := (s.meet (x,u)).mp ⟨w,eq.symm⟩
      exact hv.ne (g0.symm.trans (hz ▸ hu))
    exact ⟨_,dite_eq_right h⟩
  · intro hy
    obtain ⟨z,rfl⟩ := r.surjective y
    have hz : z ∈ range s.old := by
      rcases (show z ∈ range s.strip ∪ range s.old by rw [s.cover]; exact mem_univ _) with
        ⟨⟨x,u⟩,rfl⟩|h
      · exact (s.meet (x,u)).mpr ((pos x u).mp hy)
      · exact h
    obtain ⟨w,rfl⟩ := hz
    exact ⟨w,rfl⟩

lemma identify [CompactSpace W.X] {F : Y.X → Y.X}
    (hF : IsDiffeomorphism Y.smooth Y.smooth F)
    (eq : range (F ∘ s.old) = range (squash s B)) :
    ∃ e, IsDiffeomorphism W.smooth Y.smooth e ∧ ∀ x, squash s B (e x) = F (s.old x) := by
  have h (x) : ∃ y, squash s B y = F (s.old x) := by
    change (F ∘ s.old) x ∈ range (squash s B)
    rw [← eq]
    exact mem_range_self _
  choose e he using h
  have emb := squashEmb s B
  have ce : Continuous e := by
    apply emb.toIsInducing.continuous_iff.mpr
    rw [show squash s B ∘ e = F ∘ s.old from funext he]
    exact (continuous_iff_continuousAt.mpr fun x => (hF.1 x).1).comp (oldContinuous s)
  have bij : Function.Bijective e := by
    obtain ⟨_,_,l,_⟩ := hF.2
    constructor
    · intro a b hab
      exact s.oldEmb.2.1 (l.injective ((he a).symm.trans ((congrArg _ hab).trans (he b))))
    · intro y
      obtain ⟨x,hx⟩ := (show squash s B y ∈ range (F ∘ s.old) by rw [eq]; exact mem_range_self _)
      exact ⟨x,emb.injective ((he x).trans hx)⟩
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  let E := Equiv.ofBijective e bij
  have ci : Continuous E.symm := by
    apply (ce.isClosedEmbedding bij.1).toIsEmbedding.toIsInducing.continuous_iff.mpr
    rw [show e ∘ E.symm = id from funext E.apply_symm_apply]
    exact continuous_id
  refine ⟨e,diffeoOfMatches (Y := W) (Z := Y) ⟨E,ce,ci⟩ ?_,he⟩
  intro y n D f x hx
  have a := (embeddingMatches (W := W) (Y := Y) s.oldEmb y n D f x hx).trans
    (DGlue.diffeoPlots hF (s.old ∘ f) x)
  rw [show F ∘ s.old ∘ f = squash s B ∘ e ∘ f from funext fun z => (he (f z)).symm] at a
  constructor
  · intro hf
    exact (squashTest s B (ce.continuousAt.comp hf.1)).mpr (a.mp hf)
  · intro hf
    exact a.mpr ((squashTest s B (f := e ∘ f) hf.1).mp hf)

end JointTopology.Reorder.Germs.Slide

namespace JointTopology.Reorder
open HandleData Germs Germs.Slide Set
universe u

/-- Absorb a regular layer while preserving the given incoming germ.
This comparison is independent of both handle comparisons. -/
theorem absorbGerm_conditional : absorbGermType.{u} := by
  intro d A L C Y M s ha
  let : CompactSpace C.W.X := C.compact
  cases isEmpty_or_nonempty M.X with
  | inl h =>
    let : IsEmpty M.X := h
    exact ⟨s.old,absorbEmpty C s,univ,isOpen_univ,subset_univ _,fun _ _ => rfl⟩
  | inr h =>
    obtain ⟨x⟩ := h
    let : Nonempty Y.X := ⟨s.strip (x,0)⟩
    obtain ⟨F,t,hF,ht,ht1,hfix,hg⟩ := slide s
    obtain ⟨B⟩ := compression ht ht1
    obtain ⟨e,he,eq⟩ := identify s B hF (sameRange s B hF hg)
    obtain ⟨U,hu,hp⟩ := layerPatch C s ha
    apply absorbOfFace C s ha he
    intro w hw
    have hb : w ∈ boundary C.W.smooth := by
      obtain ⟨a,rfl⟩ := hw
      exact (C.incoming.incl a).property
    apply squash_inj s B
    rw [eq,squash_old]
    exact hfix ((hp.boundary_iff (hu hw)).mpr hb)

end JointTopology.Reorder

namespace JointTopology.Reorder.Germs.Graph
open HandleData Set Topology Filter
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {P : Pushout W Y a}
  (R : Rounding P)

/-- A common square controls both the marking and its inverse. -/
lemma commonSquare :
    ∃ b, R.support < b ∧ b < R.radius ∧
      ∀ y : R.domain, y.val ∉ square b → (R.change.symm y).val = y.val := by
  let D := (Icc (-R.support) R.support ×ˢ Icc (-R.support) R.support) ∩
    {p : Plane | 0 ≤ p.1 ∨ 0 ≤ p.2}
  have hc : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    ((isClosed_le continuous_const continuous_fst).union
      (isClosed_le continuous_const continuous_snd))
  let : CompactSpace D := isCompact_iff_compactSpace.mp hc
  let inc : D → angle R.radius := fun p =>
    ⟨p.val,⟨(abs_le.mpr p.property.1.1).trans_lt R.small,
      (abs_le.mpr p.property.1.2).trans_lt R.small⟩,p.property.2⟩
  let f : D → ℝ := fun p => max |(R.change (inc p)).val.1| |(R.change (inc p)).val.2|
  have cf : Continuous f := by unfold f inc; fun_prop
  have hn : (univ : Set D).Nonempty :=
    ⟨⟨(0,0),⟨⟨neg_nonpos.mpr R.pos.le,R.pos.le⟩,⟨neg_nonpos.mpr R.pos.le,R.pos.le⟩⟩,
      Or.inl le_rfl⟩,mem_univ _⟩
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn hn cf.continuousOn
  have h : (R.change (inc p)).val ∈ square R.radius := by
    have e := (R.change (inc p)).property
    exact (show R.domain ⊆ square R.radius by rw [R.shape]; exact fun _ h => h.1) e
  obtain ⟨b,hb,hbr⟩ := exists_between (max_lt R.small (show f p < R.radius from max_lt h.1 h.2))
  refine ⟨b,(le_max_left _ _).trans_lt hb,hbr,?_⟩
  intro y hy
  let z := R.change.symm y
  by_cases hz : z.val ∈ square R.support
  · let w : D := ⟨z.val,⟨abs_le.mp hz.1.le,abs_le.mp hz.2.le⟩,z.property.2⟩
    have hw : f w < b := (hp (mem_univ w)).trans_lt ((le_max_right _ _).trans_lt hb)
    have ew : R.change (inc w) = y := R.change.apply_symm_apply _
    unfold f at hw
    rw [ew] at hw
    exact (hy (max_lt_iff.mp hw)).elim
  · exact (R.fixed z hz).symm.trans (congrArg Subtype.val (R.change.apply_symm_apply y))

def point (w v : ℝ) : Plane := ((v+w)/2,(v-w)/2)

lemma box_iff (w v r : ℝ) : point w v ∈ square r ↔ |v| + |w| < 2*r := by
  simp only [point,square,mem_ofPred_eq,abs_lt]
  rw [abs_eq_max_neg,abs_eq_max_neg]
  rw [← max_add_add_right, ← max_add_add_left, ← max_add_add_left]
  simp only [max_lt_iff]
  constructor
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

lemma angle_iff {w v r : ℝ} (h : point w v ∈ square r) :
    point w v ∈ angle r ↔ -|w| ≤ v := by
  simp only [angle,mem_ofPred_eq,h,true_and]
  rw [neg_le,abs_eq_max_neg,le_max_iff]
  unfold point
  constructor <;> rintro (a|a) <;> simp only at * <;> (first | left; linarith | right; linarith)

lemma domain_iff {w v : ℝ} (h : point w v ∈ square R.radius) :
    point w v ∈ R.domain ↔ R.graph w ≤ v := by
  rw [R.shape]
  simp only [mem_ofPred_eq,h,true_and]
  rw [show (point w v).1 - (point w v).2 = w by unfold point; ring,
      show (point w v).1 + (point w v).2 = v by unfold point; ring]

/-- The graph has the ordinary reentrant tails. On the remaining lines
it stays in a strictly smaller square. No slope condition is used. -/
theorem bounds :
    ∃ b, R.support < b ∧ b < R.radius ∧
      (∀ w, b ≤ |w| → |w| < R.radius → R.graph w = -|w|) ∧
      (∀ w, |w| ≤ b → |R.graph w| + |w| ≤ 2*b) := by
  obtain ⟨b,hb,hr,hf⟩ := commonSquare R
  have out (w v : ℝ) (hv : 2*b ≤ |v| + |w|) (hu : |v| + |w| < 2*R.radius) :
      R.graph w ≤ v ↔ -|w| ≤ v := by
    have h := (box_iff w v R.radius).mpr hu
    rw [← domain_iff R h,← angle_iff h]
    constructor
    · intro e
      let y : R.domain := ⟨point w v,e⟩
      have hy := hf y (fun hz => hv.not_gt ((box_iff _ _ _).mp hz))
      change y.val ∈ angle R.radius
      rw [← hy]
      exact (R.change.symm y).property
    · intro e
      let p : angle R.radius := ⟨point w v,e⟩
      have hp := R.fixed p (fun hz => by
        have := (box_iff w v R.support).mp hz
        linarith)
      change p.val ∈ R.domain
      rw [← hp]
      exact (R.change p).property
  have tail (w : ℝ) (h : b ≤ |w|) (h' : |w| < R.radius) : R.graph w = -|w| := by
    have a : |(-|w|)| = |w| := by rw [abs_neg,abs_abs]
    refine le_antisymm ((out w (-|w|) (by rw [a]; linarith) (by rw [a]; linarith)).mpr le_rfl) ?_
    by_contra! e
    obtain ⟨v,hl,hu⟩ := exists_between (max_lt e (show |w|-2*R.radius < -|w| by linarith))
    obtain ⟨hl,hv⟩ := max_lt_iff.mp hl
    have av := abs_of_neg (show v < 0 by linarith [abs_nonneg w])
    exact hu.not_ge ((out w v (by rw [av]; linarith) (by rw [av]; linarith)).mp hl.le)
  refine ⟨b,hb,hr,tail,?_⟩
  intro w hw
  rcases hw.eq_or_lt with e|e
  · rw [tail w e.ge (e.trans_lt hr),abs_neg,abs_abs,e]
    linarith
  have hp : 0 < b := R.pos.trans hb
  have hv : 0 < 2*b-|w| := by linarith
  have hi := (out w (2*b-|w|) (by rw [abs_of_pos hv]; linarith)
    (by rw [abs_of_pos hv]; linarith)).mpr (by linarith)
  have lo := (out w (-(2*b-|w|)) (by rw [abs_neg,abs_of_pos hv]; linarith)
    (by rw [abs_neg,abs_of_pos hv]; linarith)).not.mpr (by linarith)
  exact (le_sub_iff_add_le.mp (abs_le.mpr ⟨(lt_of_not_ge lo).le,hi⟩))

end JointTopology.Reorder.Germs.Graph

namespace JointTopology.Reorder.Germs.Graph
open Set Filter Topology
open scoped ContDiff
open private RoundCompare.rootSmooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRoundCompare

/-- Lower a graph to a common smooth minorant. The downward displacement
decreases to zero above the graph, preserving strict monotonicity. -/
def down (g l : ℝ → ℝ) (δ : ℝ) (p : ℝ × ℝ) :=
  p.2 + (g p.1-l p.1)*(Real.smoothTransition ((p.2-g p.1)/δ)-1)

variable {g l : ℝ → ℝ} {δ : ℝ}

lemma downSmooth (hg : ContDiff ℝ ∞ g) (hl : ContDiff ℝ ∞ l) :
    ContDiff ℝ ∞ (down g l δ) := by
  exact contDiff_snd.add (((hg.comp contDiff_fst).sub (hl.comp contDiff_fst)).mul
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_snd.sub (hg.comp contDiff_fst)).div_const δ)).sub contDiff_const))

lemma downAt (g l : ℝ → ℝ) (δ w : ℝ) : down g l δ (w,g w) = l w := by
  simp only [down,sub_self,zero_div,Real.smoothTransition.zero]
  ring

lemma downHigh (g l : ℝ → ℝ) (hδ : 0 < δ) (w v : ℝ) (h : g w + δ ≤ v) :
    down g l δ (w,v) = v := by
  have e := Real.smoothTransition.one_of_one_le
    (show 1 ≤ (v-g w)/δ from (le_div_iff₀ hδ).mpr (by linarith))
  simp [down,e]

lemma downPos (h : l ≤ g) (hδ : 0 < δ) (w v : ℝ) :
    0 < deriv (fun z => down g l δ (w,z)) v := by
  let f := fun z => (g w-l w)*(Real.smoothTransition ((z-g w)/δ)-1)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const δ)).sub contDiff_const)
  have hm : Monotone f := by
    intro x y e
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right
      (Real.smoothTransition.monotone (div_le_div_of_nonneg_right (sub_le_sub_right e _) hδ.le)) _)
      (sub_nonneg.mpr (h w))
  change 0 < deriv ((fun z : ℝ => z) + f) v
  rw [((hasDerivAt_id' v).add (hf.differentiable (by simp) v).hasDerivAt).deriv]
  exact add_pos_of_pos_of_nonneg zero_lt_one hm.deriv_nonneg

lemma downBij (h : l ≤ g) (hδ : 0 < δ) (w : ℝ) :
    Function.Bijective (fun z => down g l δ (w,z)) := by
  have hd := downPos h hδ w
  refine ⟨(strictMono_of_deriv_pos hd).injective,?_⟩
  intro v
  let x := min (g w) v
  let y := max (g w + δ) v
  have hx : down g l δ (w,x) ≤ v := by
    have e := Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (show x ≤ g w from min_le_left _ _)) hδ.le)
    simp only [down,e]
    nlinarith [h w,show x ≤ v from min_le_right _ _]
  have hy : v ≤ down g l δ (w,y) := by
    rw [downHigh _ _ hδ w y (le_max_left _ _)]
    exact le_max_right _ _
  have c : Continuous (fun z => down g l δ (w,z)) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    exact (differentiableAt_of_deriv_ne_zero (hd z).ne').continuousAt
  obtain ⟨z,_,hz⟩ := intermediate_value_Icc (show x ≤ y from
    (min_le_right _ _).trans (le_max_right _ _)) c.continuousOn ⟨hx,hy⟩
  exact ⟨z,hz⟩

def up (g l : ℝ → ℝ) (δ : ℝ) (p : ℝ × ℝ) :=
  Function.invFun (fun z => down g l δ (p.1,z)) p.2

lemma downUp (h : l ≤ g) (hδ : 0 < δ) (w v : ℝ) :
    down g l δ (w,up g l δ (w,v)) = v :=
  Function.rightInverse_invFun (downBij h hδ w).surjective v

lemma upSmooth (hg : ContDiff ℝ ∞ g) (hl : ContDiff ℝ ∞ l) (h : l ≤ g) (hδ : 0 < δ) :
    ContDiff ℝ ∞ (up g l δ) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let L := fun x : (ℝ × ℝ) × ℝ => down g l δ (x.1.1,x.2) - x.1.2
  apply RoundCompare.rootSmooth (L := L) isOpen_univ (mem_univ _)
  · exact sub_eq_zero.mpr (downUp h hδ p.1 p.2)
  · exact (((downSmooth (δ := δ) hg hl).comp
      ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)).sub
      (contDiff_snd.comp contDiff_fst)).contDiffAt
  · have hd := downPos h hδ p.1 (up g l δ p)
    unfold L
    rw [((differentiableAt_of_deriv_ne_zero hd.ne').hasDerivAt.sub_const p.2).deriv]
    exact hd
  · filter_upwards with z
    intro y _ e
    exact (downBij h hδ z.1).injective ((downUp h hδ z.1 z.2).trans (sub_eq_zero.mp e).symm)

structure Transfer (g h : ℝ → ℝ) (δ : ℝ) where
  F : ℝ × ℝ → ℝ
  G : ℝ × ℝ → ℝ
  smooth : ContDiff ℝ ∞ F
  invSmooth : ContDiff ℝ ∞ G
  left : ∀ w v, G (w,F (w,v)) = v
  right : ∀ w v, F (w,G (w,v)) = v
  mono : ∀ w, StrictMono (fun v => F (w,v))
  graph : ∀ w, F (w,g w) = h w
  same : ∀ w, g w = h w → ∀ v, F (w,v) = v
  high : ∀ w v, g w + δ ≤ v → h w + δ ≤ v → F (w,v) = v

lemma transfer {h : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hδ : 0 < δ) : Nonempty (Transfer g h δ) := by
  let a := fun w => g w - (g w - h w)^2 - 1
  have ha : ContDiff ℝ ∞ a := (hg.sub ((hg.sub hh).pow 2)).sub contDiff_const
  have ag : a ≤ g := fun w => by unfold a; nlinarith [sq_nonneg (g w-h w)]
  have ah : a ≤ h := fun w => by unfold a; nlinarith [sq_nonneg (g w-h w-1/2)]
  let F := fun p : ℝ × ℝ => up h a δ (p.1,down g a δ p)
  let G := fun p : ℝ × ℝ => up g a δ (p.1,down h a δ p)
  have ef (w v) : down h a δ (w,F (w,v)) = down g a δ (w,v) := downUp ah hδ _ _
  have eg (w v) : down g a δ (w,G (w,v)) = down h a δ (w,v) := downUp ag hδ _ _
  refine ⟨F,G,(upSmooth hh ha ah hδ).comp (contDiff_fst.prodMk (downSmooth hg ha)),
    (upSmooth hg ha ag hδ).comp (contDiff_fst.prodMk (downSmooth hh ha)),?_,?_,?_,?_,?_,?_⟩
  · exact fun w v => (downBij ag hδ w).injective ((eg _ _).trans (ef w v))
  · exact fun w v => (downBij ah hδ w).injective ((ef _ _).trans (eg w v))
  · intro w x y xy
    apply (strictMono_of_deriv_pos (downPos ah hδ w)).lt_iff_lt.mp
    change down h a δ (w,F (w,x)) < down h a δ (w,F (w,y))
    rw [ef,ef]
    exact strictMono_of_deriv_pos (downPos ag hδ w) xy
  · intro w
    exact (downBij ah hδ w).injective ((ef _ _).trans
      ((downAt g a δ w).trans (downAt h a δ w).symm))
  · intro w hw v
    apply (downBij ah hδ w).injective
    exact (ef _ _).trans (by simp only [down,hw])
  · intro w v gv hv
    exact (downBij ah hδ w).injective ((ef _ _).trans
      ((downHigh g a hδ w v gv).trans (downHigh h a hδ w v hv).symm))

open HandleData
universe u
variable {n k q : ℕ} {W Y : Body.{u} n} {a : Wall k q → W.X} {P : Pushout W Y a}
  (R : Rounding P)

def region (r : ℝ) (g : ℝ → ℝ) : Set Plane :=
  {p | p ∈ square r ∧ g (p.1-p.2) ≤ p.1+p.2}

lemma regionPoint (r w v : ℝ) (g : ℝ → ℝ) :
    point w v ∈ region r g ↔ |v| + |w| < 2*r ∧ g w ≤ v := by
  change point w v ∈ square r ∧ _ ↔ _
  rw [box_iff,show (point w v).1 - (point w v).2 = w by unfold point; ring,
      show (point w v).1 + (point w v).2 = v by unfold point; ring]

/-- Replace the irrelevant part of the defining function outside the square.
The new graph has global tails and bounds for vertical transport. -/
lemma globalGraph :
    ∃ (b : ℝ) (g : ℝ → ℝ), R.support < b ∧ b < R.radius ∧ ContDiff ℝ ∞ g ∧
      R.domain = region R.radius g ∧
      (∀ w, b ≤ |w| → g w = -|w|) ∧
      (∀ w, |w| ≤ b → |g w| + |w| ≤ 2*b) := by
  obtain ⟨b,hb,hr,tail,small⟩ := bounds R
  have h := R.pos.trans hb
  obtain ⟨φ,cφ,_,hφ,_⟩ := DRound.exists_rounding b h
  let χ : ContDiffBump (0:ℝ) := ⟨b,R.radius,h,hr⟩
  let g := fun w => χ w * (R.graph w + φ w) - φ w
  have cχ : ContDiff ℝ ∞ (χ : ℝ → ℝ) := χ.contDiff
  have same (w : ℝ) (hw : |w| ≤ b) : g w = R.graph w := by
    have one := χ.one_of_mem_closedBall (show w ∈ Metric.closedBall (0:ℝ) χ.rIn by
      simpa [Metric.mem_closedBall,Real.dist_eq,χ] using hw)
    simp [g,one]
  have far (w : ℝ) (hw : b ≤ |w|) : g w = -|w| := by
    have hp := (hφ w).2.2.2 hw
    rcases lt_or_ge |w| R.radius with hh|hh
    · simp [g,hp,tail w hw hh]
    · have zero := χ.zero_of_le_dist (by simpa [Real.dist_eq,χ] using hh)
      simp [g,zero,hp]
  refine ⟨b,g,hb,hr,(cχ.mul (R.smooth.add cφ)).sub cφ,?_,far,
    fun w hw => by rw [same w hw]; exact small w hw⟩
  ext p
  by_cases hp : |p.1-p.2| < R.radius
  · have eq : g (p.1-p.2) = R.graph (p.1-p.2) := by
      rcases le_total |p.1-p.2| b with e|e
      · exact same _ e
      · rw [tail _ e hp,far _ e]
    rw [R.shape]
    simp only [region,mem_ofPred_eq,eq]
  · have hw := le_of_not_gt hp
    let w := p.1-p.2
    let v := p.1+p.2
    have ep : point w v = p := by
      unfold w v point
      ext <;> dsimp <;> ring
    change R.radius ≤ |w| at hw
    rw [← ep,regionPoint,far _ (hr.le.trans hw)]
    constructor
    · intro hy
      have hs := (show R.domain ⊆ square R.radius by rw [R.shape]; exact fun _ h => h.1) hy
      have hbox := (box_iff _ _ _).mp hs
      exact ⟨hbox,by linarith [neg_le_abs v]⟩
    · rintro ⟨hs,_⟩
      apply (domain_iff R ((box_iff _ _ _).mpr hs)).mpr
      obtain ⟨u,hu,hu'⟩ := exists_between (show |w|-2*R.radius < min v (|w|-2*R.support)
        from lt_min (by linarith [neg_le_abs v]) (by linarith))
      obtain ⟨uv,us⟩ := lt_min_iff.mp hu'
      have su : point w u ∈ square R.radius :=
        (box_iff _ _ _).mpr (by
          rw [← lt_sub_iff_add_lt,abs_lt]
          constructor <;> linarith [le_abs_self v])
      have au := (angle_iff su).mpr (by linarith)
      have nu : point w u ∉ square R.support := fun hn => by
        linarith [(box_iff _ _ _).mp hn,neg_le_abs u]
      have eq : (R.change ⟨point w u,au⟩).val = point w u := R.fixed _ nu
      have dm : point w u ∈ R.domain := eq ▸ (R.change ⟨point w u,au⟩).property
      exact ((domain_iff R su).mp dm).trans uv.le

variable {h : ℝ → ℝ}

def Transfer.map (T : Transfer g h δ) (p : Plane) :=
  point (p.1-p.2) (T.F (p.1-p.2,p.1+p.2))

lemma Transfer.mapPoint (T : Transfer g h δ) (w v : ℝ) :
    T.map (point w v) = point w (T.F (w,v)) := by
  rw [Transfer.map,show (point w v).1 - (point w v).2 = w by unfold point; ring,
      show (point w v).1 + (point w v).2 = v by unfold point; ring]

lemma point_surj (p : Plane) : ∃ w v, point w v = p := by
  exact ⟨p.1-p.2,p.1+p.2,by unfold point; ext <;> dsimp <;> ring⟩

def Transfer.symm (T : Transfer g h δ) : Transfer h g δ where
  F := T.G
  G := T.F
  smooth := T.invSmooth
  invSmooth := T.smooth
  left := T.right
  right := T.left
  mono w := by
    intro x y e
    exact (T.mono w).lt_iff_lt.mp (by simpa only [T.right] using e :
      T.F (w,T.G (w,x)) < T.F (w,T.G (w,y)))
  graph w := by rw [← T.graph w,T.left]
  same w e v := by simpa only [T.same w e.symm v] using T.left w v
  high w v hv gv := by simpa only [T.high w v gv hv] using T.left w v

lemma Transfer.leftMap (T : Transfer g h δ) (p : Plane) :
    T.symm.map (T.map p) = p := by
  obtain ⟨w,v,rfl⟩ := point_surj p
  rw [mapPoint,mapPoint]
  exact congrArg (point w) (T.left w v)

lemma Transfer.mapSmooth (T : Transfer g h δ) : ContDiff ℝ ∞ T.map := by
  have cw : ContDiff ℝ ∞ (fun p : Plane => p.1-p.2) := contDiff_fst.sub contDiff_snd
  have cv := T.smooth.comp (cw.prodMk (contDiff_fst.add contDiff_snd))
  exact ((cv.add cw).div_const 2).prodMk ((cv.sub cw).div_const 2)

def Limited (g : ℝ → ℝ) (b : ℝ) : Prop :=
  (∀ w, b ≤ |w| → g w = -|w|) ∧ (∀ w, |w| ≤ b → |g w| + |w| ≤ 2*b)

variable {b r : ℝ}

lemma Transfer.control (T : Transfer g h (r-b)) (hr : b < r)
    (hg : Limited g b) (hh : Limited h b) :
    MapsTo T.map (region r g) (region r h) ∧
      ∀ p ∈ region r g, p ∉ square ((b+r)/2) → T.map p = p := by
  have fixed (w v : ℝ) (hv : g w ≤ v) (hs : b+r ≤ |v| + |w|) : T.F (w,v) = v := by
    rcases le_total b |w| with hw|hw
    · exact T.same w ((hg.1 w hw).trans (hh.1 w hw).symm) v
    have x := hg.2 w hw
    have y := hh.2 w hw
    have pos : 0 ≤ v := by
      by_contra! h
      rw [abs_of_neg h] at hs
      linarith [neg_le_abs (g w)]
    rw [abs_of_nonneg pos] at hs
    exact T.high w v (by linarith [le_abs_self (g w)]) (by linarith [le_abs_self (h w)])
  constructor
  · intro p hp
    obtain ⟨w,v,rfl⟩ := point_surj p
    obtain ⟨hs,hv⟩ := (regionPoint _ _ _ _).mp hp
    rw [mapPoint,regionPoint]
    have he : h w ≤ T.F (w,v) := (T.graph w).symm.trans_le ((T.mono w).monotone hv)
    refine ⟨?_,he⟩
    rcases le_total b |w| with hw|hw
    · rw [T.same w ((hg.1 w hw).trans (hh.1 w hw).symm)]
      exact hs
    have H := hh.2 w hw
    have high : T.F (w,2*r-|w|) = 2*r-|w| :=
      fixed w _ (by linarith [hg.2 w hw,le_abs_self (g w)]) (by
        linarith [le_abs_self (2*r-|w|)])
    rw [← lt_sub_iff_add_lt,abs_lt]
    exact ⟨by linarith [neg_le_abs (h w)],((T.mono w)
      (show v < 2*r-|w| by linarith [le_abs_self v])).trans_eq high⟩
  · intro p hp hn
    obtain ⟨w,v,rfl⟩ := point_surj p
    rw [mapPoint,fixed w v ((regionPoint _ _ _ _).mp hp).2
      (by linarith [not_lt.mp (mt (box_iff w v ((b+r)/2)).mpr hn)])]

lemma profileLimited {e : ℝ} (he : 2*e ≤ b) (Q : RoundCompare.Profile e) :
    Limited (fun w => -Q.f w) b := by
  have pos : 0 ≤ e := by linarith [(Q.bounds 0).1,(Q.bounds 0).2]
  refine ⟨fun w hw => congrArg Neg.neg (Q.tail w (by linarith)),?_⟩
  intro w hw
  rw [abs_neg,abs_of_nonneg ((abs_nonneg _).trans (Q.bounds w).1)]
  rcases le_total e |w| with h|h
  · rw [Q.tail w h]; linarith
  · linarith [(Q.bounds w).2]

lemma profileExists {e : ℝ} (he : 0 < e) : Nonempty (RoundCompare.Profile e) := by
  obtain ⟨φ,hφ,_,h,_⟩ := DRound.exists_rounding e he
  exact ⟨φ,hφ,fun w => ⟨(h w).1,(h w).2.1⟩,fun w => (h w).2.2.1,fun w => (h w).2.2.2⟩

theorem normalize :
    ∃ c, R.support < c ∧ c < R.radius ∧
      ∀ e : ℝ, 2*e ≤ R.support → ∀ Q : RoundCompare.Profile e,
      ∃ F G : Plane → Plane, ContDiff ℝ ∞ F ∧ ContDiff ℝ ∞ G ∧
        Function.LeftInverse G F ∧ Function.RightInverse G F ∧
        (∀ p, p ∈ R.domain ↔ F p ∈ region R.radius (fun w => -Q.f w)) ∧
        ∀ p ∈ R.domain, p ∉ square c → F p = p := by
  obtain ⟨b,g,hb,hr,hg,eq,tail,small⟩ := globalGraph R
  refine ⟨(b+R.radius)/2,by linarith,by linarith,?_⟩
  intro e he Q
  obtain ⟨T⟩ := transfer hg Q.smooth.neg (sub_pos.mpr hr)
  have hl : Limited g b := ⟨tail,small⟩
  have hq := profileLimited (he.trans hb.le) Q
  obtain ⟨a,f⟩ := T.control hr hl hq
  have i := (T.symm.control hr hq hl).1
  rw [eq]
  refine ⟨T.map,T.symm.map,T.mapSmooth,T.symm.mapSmooth,T.leftMap,T.symm.leftMap,?_,f⟩
  intro p
  exact ⟨fun hp => a hp,fun hp => (T.leftMap p) ▸ i hp⟩

lemma changePlot {A B : Set Plane} (E : A ≃ₜ B) (f : Plane → Plane)
    (hf : ContDiff ℝ ∞ f) (eq : ∀ x, (E x).val = f x.val)
    {m} {D : Set (SmoothManifolds.ModelData.Euclidean m)} {z : D}
    {p : D → Rim k q × A} (hp : seamPlots k q A D p z) :
    seamPlots k q B D (fun x => ((p x).1,E (p x).2)) z := by
  obtain ⟨U,o,hz,G,c,e⟩ := hp
  refine ⟨U,o,hz,fun x => ((G x).1,(G x).2.1,f (G x).2.2),
    c.fst.prodMk (c.snd.fst.prodMk (hf.comp_contDiffOn c.snd.snd)),?_⟩
  filter_upwards [e] with x hx
  change G x.val = ((p x).1.1.val,(p x).1.2.val,(p x).2.val) at hx
  simp only [Function.comp_apply,hx,eq]

theorem standardChart {e : ℝ} (he : 2*e ≤ R.support) (Q : RoundCompare.Profile e) :
    ∃ D : Rounding P, D.radius = R.radius ∧ D.graph = (fun w => -Q.f w) ∧
      R.zone ⊆ D.zone ∧ R.support < D.support ∧ HEq D.left R.left ∧ HEq D.right R.right := by
  obtain ⟨c,hc,hcr,u⟩ := normalize R
  obtain ⟨F,G,hF,hG,l,r,iff',fix⟩ := u e he Q
  let V := region R.radius (fun w => -Q.f w)
  let E₀ : Plane ≃ₜ Plane := ⟨⟨F,G,l,r⟩,hF.continuous,hG.continuous⟩
  let E : R.domain ≃ₜ V := E₀.subtype (p := (· ∈ R.domain)) (q := (· ∈ V)) iff'
  let J : Rim k q × V ≃ₜ Rim k q × R.domain := (Homeomorph.refl _).prodCongr E.symm
  have prod : openProduct (seamPlots k q V) (charts Y.smooth) (R.chart ∘ J) := by
    refine ⟨R.product.1.comp J.isOpenEmbedding,?_⟩
    intro p m A f x hx
    refine Iff.trans ?_ (R.product.2 _ m A (J ∘ f) x rfl)
    constructor
    · exact changePlot E.symm G hG (fun _ => rfl)
    · intro h
      have h' := changePlot E F hF (fun _ => rfl) h
      have eq : (fun z => ((J (f z)).1,E (J (f z)).2)) = f := by
        funext z
        exact Prod.ext rfl (E.apply_symm_apply _)
      rw [← eq]
      exact h'
  let D : Rounding P :=
    { radius := R.radius
      support := c
      pos := R.pos.trans hc
      small := hcr
      graph := fun w => -Q.f w
      smooth := Q.smooth.neg
      domain := V
      shape := rfl
      change := R.change.trans E
      fixed := by
        intro p hp
        have h : p.val ∉ square R.support :=
          fun u => hp ⟨u.1.trans hc,u.2.trans hc⟩
        change F (R.change p).val = p.val
        rw [fix _ (R.change p).property (by rwa [R.fixed p h]),R.fixed p h]
      chart := R.chart ∘ J
      product := prod
      left := R.left
      right := R.right
      leftProduct := R.leftProduct
      rightProduct := R.rightProduct
      leftFace := R.leftFace
      rightWall := R.rightWall
      rightFree := R.rightFree
      center := R.center
      oldChart := by
        intro p
        rw [R.oldChart]
        exact congrArg R.chart (Prod.ext rfl (E.symm_apply_apply _).symm)
      blockChart := by
        intro p
        rw [R.blockChart]
        exact congrArg R.chart (Prod.ext rfl (E.symm_apply_apply _).symm) }
  refine ⟨D,rfl,rfl,?_,hc,HEq.rfl,HEq.rfl⟩
  rintro _ ⟨p,hp,rfl⟩
  refine ⟨(p.1,E p.2),?_,congrArg R.chart (Prod.ext rfl (E.symm_apply_apply _))⟩
  change (R.change.symm (E.symm (E p.2))).val ∈ square c
  rw [E.symm_apply_apply]
  exact ⟨hp.1.trans hc,hp.2.trans hc⟩

theorem standardAttachment (s : Attachment W Y a) {e : ℝ}
    (he : 2*e ≤ s.rounding.support) (Q : RoundCompare.Profile e) :
    ∃ t : Attachment W Y a, t.toPushout = s.toPushout ∧
      t.rounding.graph = (fun w => -Q.f w) ∧ t.rounding.radius = s.rounding.radius ∧
      HEq t.rounding.left s.rounding.left ∧ HEq t.rounding.right s.rounding.right := by
  obtain ⟨D,hr,hg,sub,_,hl,hb⟩ := standardChart s.rounding he Q
  exact ⟨⟨s.toPushout,s.foot,D,fun x hx => s.original x (mt (@sub _) hx),
    fun p hp => s.added p (mt (@sub _) hp),fun z hz => s.glue z (mt (@sub _) hz)⟩,
    rfl,hg,hr,hl,hb⟩

end JointTopology.Reorder.Germs.Graph

namespace JointTopology.Reorder.Germs
open HandleData Graph Set
universe u

/-- It suffices to compare attachments with a common regularized absolute
value. Its width may be chosen after inspecting both original pairs of
rim charts. The chart domains in the two summands stay unchanged. -/
theorem compareViaProfiles {d k q : ℕ} {A L : Closed.{u} d} (C : Cobordism A L)
    {Y Z : Body.{u} (d+1)} {a : Wall k q → C.W.X}
    (s : Attachment C.W Y a) (t : Attachment C.W Z a)
    (ha : Disjoint (range C.incoming.map) (range a))
    (step : ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ → ∀ Q : RoundCompare.Profile e,
      ∀ (u : Attachment C.W Y a) (v : Attachment C.W Z a),
      u.toPushout = s.toPushout → v.toPushout = t.toPushout →
      u.rounding.radius = s.rounding.radius → v.rounding.radius = t.rounding.radius →
      HEq u.rounding.left s.rounding.left → HEq u.rounding.right s.rounding.right →
      HEq v.rounding.left t.rounding.left → HEq v.rounding.right t.rounding.right →
      u.rounding.graph = (fun w => -Q.f w) → v.rounding.graph = (fun w => -Q.f w) →
      ∃ f, IsDiffeomorphism Y.smooth Z.smooth f ∧
        EqOn (f ∘ u.old) v.old (range C.incoming.map)) :
    ∃ g, IsDiffeomorphism Y.smooth Z.smooth g ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn (g ∘ s.old) t.old U := by
  obtain ⟨δ,hδ,hs⟩ := step
  obtain ⟨e,he,he'⟩ := exists_between (lt_min hδ (half_pos (lt_min s.rounding.pos t.rounding.pos)))
  obtain ⟨Q⟩ := profileExists he
  obtain ⟨h1,h2⟩ := lt_min_iff.mp he'
  have h3 : 2*e ≤ min s.rounding.support t.rounding.support := by linarith
  obtain ⟨u,us,ug,ur,ul,ub⟩ := standardAttachment s (h3.trans (min_le_left _ _)) Q
  obtain ⟨v,vt,vg,vr,vl,vb⟩ := standardAttachment t (h3.trans (min_le_right _ _)) Q
  obtain ⟨f,hf,eq⟩ := hs e he h1 Q u v us vt ur vr ul ub vl vb ug vg
  apply compareOfFace C s t ha hf
  rw [us,vt] at eq
  exact eq

end JointTopology.Reorder.Germs

namespace JointTopology.Reorder.Germs.Extension
open HandleData SmoothManifolds Set Filter Topology CollarComparison
open scoped ContDiff
universe u
variable {d k q : ℕ} {W Y Z : Body.{u} (d+1)}
set_option maxHeartbeats 800000

/-- Smooth test on every plot through a single point. -/
def Sends (Y Z : Body.{u} (d+1)) (f : Y.X → Z.X) (y : Y.X) : Prop :=
  ∀ {m} {D : Set (Euclidean m)} (p : D → Y.X) (x : D), p x = y →
    charts Y.smooth D p x → charts Z.smooth D (f ∘ p) x

lemma Sends.cont {f : Y.X → Z.X} {y : Y.X} (h : Sends Y Z f y) : ContinuousAt f y := by
  obtain ⟨c,hc,hy⟩ := Y.smooth.smoothStructure.property.1.1 y
  have cp := chart_symm_identity_plot (R := Y.smooth) hc (c.map_source hy)
  have a := h c.symm _ (c.left_inv hy) cp
  apply (a.1.comp (c.continuousAt hy)).congr
  filter_upwards [c.open_source.eventually_mem hy] with z hz
  exact congrArg f (c.left_inv hz)

lemma Sends.rep {f : Y.X → Z.X} {y : Y.X} (h : Sends Y Z f y)
    {c : ModelChart (d+1) Y.kind Y.X} {b : ModelChart (d+1) Z.kind Z.X}
    (hc : c ∈ Y.smooth.smoothStructure.val) (hy : y ∈ c.source)
    (hb : b ∈ Z.smooth.smoothStructure.val) (hz : f y ∈ b.source) :
    ∃ F : Euclidean (d+1) → Euclidean (d+1), Nice F (c y).val ∧
      ∀ᶠ z in 𝓝 y, F (c z).val = (b (f z)).val := by
  obtain ⟨U,o,hx,F,hF,e⟩ := (h c.symm _ (c.left_inv hy)
    (chart_symm_identity_plot (R := Y.smooth) hc (c.map_source hy))).2 b hb
    (by rwa [Function.comp_apply,c.left_inv hy])
  refine ⟨F,⟨U,o,hx,hF⟩,?_⟩
  filter_upwards [(c.continuousAt hy).eventually e,c.open_source.eventually_mem hy] with z hz he
  exact hz.trans (congrArg (fun x => (b (f x)).val) (c.left_inv he))

variable {X : Type*} [TopologicalSpace X] {i : X → Y.X} {j : X → Z.X}

/-- Extend a plot-smooth identification of compact subsets of the interiors.
The Euclidean extension is only retracted on a neighborhood of the subset. -/
lemma extend [CompactSpace X] [Nonempty Y.X] [Nonempty Z.X]
    (hi : IsEmbedding i) (hi' : range i ⊆ manifoldInterior Y.smooth)
    (hj' : range j ⊆ manifoldInterior Z.smooth)
    (h : ∀ {n} {D : Set (Euclidean n)} (p : D → X) (x : D),
      charts Y.smooth D (i ∘ p) x → charts Z.smooth D (j ∘ p) x) :
    ∃ f : Y.X → Z.X, f ∘ i = j ∧ ∀ y ∈ range i, ∀ᶠ z in 𝓝 y, Sends Y Z f z := by
  obtain ⟨A⟩ := Slide.frame (Y := Y)
  obtain ⟨B⟩ := Slide.frame (Y := Z)
  let u := A.j ∘ i
  have cu : Continuous u := continuous_iff_continuousAt.mpr fun x =>
    (A.cont (hi' (mem_range_self x))).comp hi.continuous.continuousAt
  have iu : Function.Injective u := fun x y e =>
    hi.injective (A.inj (hi' (mem_range_self x)) (hi' (mem_range_self y)) e)
  let a := Equiv.ofInjective u iu
  let : CompactSpace (range u) := isCompact_iff_compactSpace.mp (isCompact_range cu)
  obtain ⟨G,hG,eG⟩ := Surgery.Radial.extendPlot (Subtype.val : range u → _)
    continuous_subtype_val Subtype.val_injective (B.j ∘ j ∘ a.symm) (by
      intro m D p x hp
      have he (z : D) : A.j (i (a.symm (p z))) = (p z).val :=
        congrArg Subtype.val (a.apply_symm_apply _)
      have hm : (p x).val ∈ A.V := by
        rw [← he]; exact A.mem _ (hi' (mem_range_self _))
      have cp : charts Y.smooth D (i ∘ a.symm ∘ p) x := by
        apply charts_congr (A.pull (f := Subtype.val ∘ p) hm hp)
        filter_upwards with z
        exact (congrArg A.r (he z).symm).trans (A.ret _ (hi' (mem_range_self _)))
      exact B.push (hj' (mem_range_self _)) (h _ _ cp))
  have eq (x) : G (u x) = B.j (j x) :=
    (eG (a x)).trans (congrArg (B.j ∘ j) (a.symm_apply_apply x))
  refine ⟨B.r ∘ G ∘ A.j,funext fun x => (congrArg B.r (eq x)).trans
    (B.ret _ (hj' (mem_range_self _))),?_⟩
  rintro _ ⟨x,rfl⟩
  have h0 := hi' (mem_range_self (f := i) x)
  have hm : (G ∘ A.j) (i x) ∈ B.V := by
    change G (u x) ∈ B.V
    rw [eq]; exact B.mem _ (hj' (mem_range_self x))
  have ct := hG.continuous.continuousAt.comp (A.cont h0)
  filter_upwards [ct.eventually (B.vo.eventually_mem hm),
    (isOpen_manifoldInterior _).eventually_mem h0] with y hy hy'
  intro m D p z ez hp
  subst y
  exact B.pull (f := G ∘ A.j ∘ p) hy
    (Surgery.Radial.ambient_comp (A.push hy' hp) isOpen_univ (mem_univ _) hG.contDiffOn)

open InteriorInverse
variable {f : Y.X → Z.X} {g : Z.X → Y.X} {y : Y.X}

lemma derivativeId {F : Euclidean (d+1) → Euclidean (d+1)}
    {K : Set Y.X} (hy : y ∈ closure (interior K))
    (c : OpenPartialHomeomorph Y.X (Euclidean (d+1))) (hc : y ∈ c.source)
    (h : Nice F (c y)) (eq : ∀ᶠ z in 𝓝 y, z ∈ K → F (c z) = c z) :
    fderiv ℝ F (c y) = ContinuousLinearMap.id ℝ _ := by
  let : NeBot (𝓝[interior K] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  obtain ⟨U,o,hc',hf⟩ := h
  have ct := (hf.continuousOn_fderiv_of_isOpen o (by simp)).continuousAt (o.mem_nhds hc')
  apply tendsto_nhds_unique (f := fderiv ℝ F ∘ c) (l := 𝓝[interior K] y)
    ((ct.comp (c.continuousAt hc)).tendsto.mono_left nhdsWithin_le_nhds)
  apply tendsto_const_nhds.congr'
  filter_upwards [mem_nhdsWithin_of_mem_nhds (c.open_source.mem_nhds hc),
    (eventually_eventually_nhds.mpr eq).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz he hk
  have eg : F =ᶠ[𝓝 (c z)] id := by
    rw [← c.map_nhds_eq hz]
    apply eventually_map.mpr
    filter_upwards [he,isOpen_interior.eventually_mem hk] with w hw hw'
    exact hw (interior_subset hw')
  rw [Function.comp_apply,eg.fderiv_eq,fderiv_id]

/-- Use the same notion of local regularity as the cap gluing lemma. -/
abbrev Regular (Y Z : Body.{u} (d+1)) (f : Y.X → Z.X) (y : Y.X) : Prop :=
  Cap.Regular Y Z f y

lemma regularNear {K : Set Y.X} (hy : y ∈ closure (interior K))
    (iy : y ∈ manifoldInterior Y.smooth) (iz : f y ∈ manifoldInterior Z.smooth)
    (h : Sends Y Z f y) (h' : Sends Z Y g (f y)) (l : ∀ z ∈ K, g (f z) = z)
    (yk : y ∈ K) : ∀ᶠ x in 𝓝 y, Regular Y Z f x := by
  obtain ⟨c,hc,cy,ci⟩ := iy
  obtain ⟨b,hb,bz,bi⟩ := iz
  let A := ambientChart c
  let B := ambientChart b
  have ay : y ∈ A.source := ⟨cy,ci⟩
  have az : f y ∈ B.source := ⟨bz,bi⟩
  obtain ⟨F,hF,eF⟩ := h.rep hc cy hb bz
  obtain ⟨G,hG,eG⟩ := h'.rep hb bz hc (by rwa [l y yk])
  have xy : F (A y) = B (f y) := eF.self_of_nhds
  have ng : Nice G (F (A y)) := xy.symm ▸ (show Nice G (B (f y)) from hG)
  have nf : Nice F (A y) := hF
  have fid := derivativeId hy A ay (ng.comp nf) (by
    filter_upwards [eF,h.cont.eventually eG] with z ez ez' hz
    change G (F (c z).val) = (c z).val
    rw [ez,ez',l z hz])
  have inj : Function.Injective (fderiv ℝ F (A y)) := by
    rw [fderiv_comp _ ng.diff nf.diff] at fid
    intro u v e
    have a := congrArg (fderiv ℝ G (F (A y))) e
    change ((fderiv ℝ G (F (A y))).comp (fderiv ℝ F (A y))) u =
      ((fderiv ℝ G (F (A y))).comp (fderiv ℝ F (A y))) v at a
    rwa [fid] at a
  obtain ⟨U,uo,uy,df⟩ := nf
  obtain ⟨J,hj,ej,dj⟩ := Surgery.Radial.smoothInverse uo df uy inj
  let E := (A.trans J).trans B.symm
  have ye : y ∈ E.source :=
    ⟨⟨ay,hj⟩,show J (A y) ∈ B.target by rw [ej,xy]; exact B.map_source az⟩
  have ev : ∀ᶠ x in 𝓝 y, x ∈ E.source ∧ f x ∈ B.source ∧ A x ∈ U ∧
      F (A x) = B (f x) :=
    (E.open_source.eventually_mem ye).and ((h.cont.eventually (B.open_source.eventually_mem az)).and
      (((A.continuousAt ay).eventually (uo.eventually_mem uy)).and eF))
  filter_upwards [eventually_eventually_nhds.mpr ev] with x hx
  obtain ⟨xe,xb,xu,ex⟩ := hx.self_of_nhds
  have eq : E =ᶠ[𝓝 x] f := by
    filter_upwards [hx] with w hw
    change B.symm (J (A w)) = _
    rw [ej,hw.2.2.2,B.left_inv hw.2.1]
  have mf : map f (𝓝 x) = 𝓝 (f x) := by
    rw [← Filter.map_congr eq,E.map_nhds_eq xe,eq.eq_of_nhds]
  refine ⟨mf,⟨E.source ∩ {w | E w = f w},inter_mem (E.open_source.mem_nhds xe) eq,?_⟩,?_⟩
  · exact fun a ha b hb e => E.injOn ha.1 hb.1 (ha.2.trans (e.trans hb.2.symm))
  · intro n D p z ep cp
    subst x
    have ca : p z ∈ c.source := xe.1.1.1
    have cb : (f ∘ p) z ∈ b.source := xb.1
    refine (DGlue.testChart Y.smooth hc D p z ca).trans (Iff.trans ?_
      (DGlue.testChart Z.smooth hb D (f ∘ p) z cb).symm)
    have cf : ContinuousAt f (p z) := mf.le
    constructor
    · rintro ⟨_,hp⟩
      refine ⟨cf.comp cp,?_⟩
      obtain ⟨V,o,hz,L,hL,eL⟩ := Surgery.Radial.ambient_comp hp uo xu df
      refine ⟨V,o,hz,L,hL,eL.trans ?_⟩
      filter_upwards [cp.eventually hx] with w hw
      exact hw.2.2.2
    · rintro ⟨_,hp⟩
      refine ⟨cp,?_⟩
      have ht : (b ((f ∘ p) z)).val ∈ J.target := by
        change B (f (p z)) ∈ J.target
        rw [← ex,← ej]
        exact J.map_source xe.1.2
      obtain ⟨V,o,hz,L,hL,eL⟩ := Surgery.Radial.ambient_comp hp J.open_target ht dj
      refine ⟨V,o,hz,L,hL,eL.trans ?_⟩
      filter_upwards [cp.eventually hx] with w hw
      change J.symm (B (f (p w))) = A (p w)
      rw [← hw.2.2.2,← ej ]
      exact J.left_inv (show A (p w) ∈ J.source from hw.1.1.2)

lemma around [CompactSpace X] [Nonempty Y.X] [Nonempty Z.X]
    (hi : IsEmbedding i) (hj : IsEmbedding j)
    (hi' : range i ⊆ manifoldInterior Y.smooth)
    (hj' : range j ⊆ manifoldInterior Z.smooth)
    (cl : range i ⊆ closure (interior (range i)))
    (h : ∀ {n} {D : Set (Euclidean n)} (p : D → X) (x : D),
      charts Y.smooth D (i ∘ p) x ↔ charts Z.smooth D (j ∘ p) x) :
    ∃ (f : Y.X → Z.X) (U : Set Y.X), f ∘ i = j ∧ IsOpen U ∧ range i ⊆ U ∧
      InjOn f U ∧ ∀ x ∈ U, Regular Y Z f x := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨f,fi,hf⟩ := extend (Y := Y) (Z := Z) hi hi' hj' (fun p x => (h p x).mp)
  obtain ⟨g,gj,hg⟩ := extend (Y := Z) (Z := Y) hj hj' hi' (fun p x => (h p x).mpr)
  have l : ∀ z ∈ range i, g (f z) = z := by
    rintro _ ⟨x,rfl⟩
    exact (congrArg g (congrFun fi x)).trans (congrFun gj x)
  have reg (y) (hy : y ∈ range i) : ∀ᶠ x in 𝓝 y, Regular Y Z f x := by
    have hz : f y ∈ range j := by
      obtain ⟨x,rfl⟩ := hy
      exact ⟨x,(congrFun fi x).symm⟩
    exact regularNear (cl hy) (hi' hy) (hj' hz) (hf y hy).self_of_nhds
      (hg _ hz).self_of_nhds l hy
  have inj : InjOn f (range i) := fun a ha b hb e =>
    (l a ha).symm.trans ((congrArg g e).trans (l b hb))
  let : T2Space Z.X := Z.smooth.topologicalManifold.hausdorff
  obtain ⟨U,o,sub,iu⟩ := inj.exists_isOpen_superset (isCompact_range hi.continuous)
    (fun y hy => (reg y hy).self_of_nhds.1.le) (fun y hy => (reg y hy).self_of_nhds.2.1)
  exact ⟨f,U ∩ interior {x | Regular Y Z f x},fi,o.inter isOpen_interior,
    fun y hy => ⟨sub hy,mem_interior_iff_mem_nhds.mpr (reg y hy)⟩,iu.mono inter_subset_left,
    fun _ h => (show interior {x | Regular Y Z f x} ⊆ {x | Regular Y Z f x} from interior_subset) h.2⟩

end JointTopology.Reorder.Germs.Extension

namespace JointTopology.Reorder.Germs.Extension
open HandleData SmoothManifolds Set Filter Topology CollarComparison
universe u
variable {d k q : ℕ} {W Y Z : Body.{u} (d+1)} {a : Wall k q → W.X}

lemma restrictProduct {T X : Type*} [TopologicalSpace X] [TopologicalSpace T]
    {P : Plots T} {Q : Plots X} {i : T → X} {j : X → Y.X}
    (hi : openProduct P Q i) (hj : IsEmbedding j)
    (cont : ∀ {n} {D : Set (Euclidean n)} {f : D → X} {x : D}, Q D f x → ContinuousAt f x)
    (localQ : ∀ {n} {D : Set (Euclidean n)} {f g : D → X} {x : D},
      Q D f x → f =ᶠ[𝓝 x] g → Q D g x)
    (eq : ∀ z, matchesAt P (charts Y.smooth) (j ∘ i) z) (z : T) :
    matchesAt Q (charts Y.smooth) j (i z) := by
  intro n D f x hx
  let : Nonempty T := ⟨z⟩
  let g := Function.invFun i ∘ f
  have h (cf : ContinuousAt f x) : Q D f x ↔ charts Y.smooth D (j ∘ f) x := by
    have eg : i ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [cf.eventually (hi.1.isOpen_range.eventually_mem
        (show f x ∈ range i by rw [hx]; exact mem_range_self _))] with y hy
      exact Function.invFun_eq hy
    have w := (hi.2 (g x) n D g x rfl).symm.trans (eq (g x) n D g x rfl)
    exact ⟨fun b => charts_congr (w.mp (localQ b eg.symm)) (eg.fun_comp j),
      fun b => localQ (w.mpr (charts_congr b (eg.fun_comp j).symm)) eg⟩
  exact ⟨fun b => (h (cont b)).mp b,fun b => (h (hj.toIsInducing.continuousAt_iff.mpr b.1)).mpr b⟩

set_option maxHeartbeats 800000 in
lemma signedMatches {P : Pushout W Y a} {z : Wall k q} (hz : signedPatch P z) :
    matchesAt (charts W.smooth) (charts Y.smooth) P.old (a z) ∧
    matchesAt (handlePlots k q) (charts Y.smooth) P.block (wall z) := by
  obtain ⟨U,r,_,zu,hr,_,j,l,h,pj,pl,ph,base,eq⟩ := hz
  let T := U × Ico (0 : ℝ) r
  let t : T := (⟨z,zu⟩,⟨0,le_rfl,hr⟩)
  let pos : T → Band U r := fun p =>
    (p.1,⟨p.2.val,lt_of_lt_of_le (neg_lt_zero.mpr hr) p.2.property.1,p.2.property.2⟩)
  let neg : T → Band U r := fun p =>
    (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2,lt_of_le_of_lt (neg_nonpos.mpr p.2.property.1) hr⟩)
  have hl : j ∘ pos = P.old ∘ l := funext fun p => (eq p (pos p).2 rfl).1
  have hh : j ∘ neg = P.block ∘ h := funext fun p => (eq p (pos p).2 rfl).2 _ rfl
  constructor
  · change matchesAt _ _ _ (a t.1.val)
    rw [← (base t rfl).1]
    apply restrictProduct pl P.oldEmb (fun b => b.1) (fun b e => charts_congr b e) _ t
    rw [← hl]
    intro w n D f x _
    exact pj.2 _ n D (pos ∘ f) x rfl
  · change matchesAt _ _ _ (wall t.1.val)
    rw [← (base t rfl).2]
    refine restrictProduct ph P.blockEmb ?_ ?_ ?_ t
    · rintro n D f x ⟨V,o,xv,F,c,e⟩
      have b : ContinuousAt (fun y => ((f y).1.val,(f y).2.val)) x :=
        (((c.contDiffAt (o.mem_nhds xv)).continuousAt.comp continuous_subtype_val.continuousAt).congr e)
      exact (IsInducing.subtypeVal.continuousAt_iff.mpr b.fst).prodMk_nhds
        (IsInducing.subtypeVal.continuousAt_iff.mpr b.snd)
    · rintro n D f g x ⟨V,o,xv,F,c,e⟩ eg
      exact ⟨V,o,xv,F,c,e.trans (eg.fun_comp _)⟩
    rw [← hh]
    intro w n D f x _
    refine Iff.trans ?_ (pj.2 _ n D (neg ∘ f) x rfl)
    constructor <;> rintro ⟨V,o,xv,F,c,e⟩ <;>
      refine ⟨V,o,xv,fun u => ((F u).1,(F u).2.1,-(F u).2.2),
        c.fst.prodMk (c.snd.fst.prodMk c.snd.snd.neg),?_⟩ <;>
      filter_upwards [e] with y hy <;> simp only [Function.comp_apply,hy,neg,neg_neg]

end JointTopology.Reorder.Germs.Extension

namespace JointTopology.Reorder.Germs.Extension
open HandleData SmoothManifolds Set Filter Topology CollarComparison
universe u
variable {d k q : ℕ} {W Y Z : Body.{u} (d+1)} {a : Wall k q → W.X}

lemma inside {T : Type} [TopologicalSpace T] {v : T → V k}
    (dim : k = d+1) (op : IsOpenEmbedding v)
    {j : T → Y.X} (cj : Continuous j) (ij : Function.Injective j) (x : T) :
    j x ∈ manifoldInterior Y.smooth := by
  subst k
  obtain ⟨c,hc,hx⟩ := Y.smooth.smoothStructure.property.1.1 (j x)
  refine ⟨c,hc,hx,?_⟩
  let S := j ⁻¹' c.source
  let u : S → V (d+1) := v ∘ Subtype.val
  have ou : IsOpenEmbedding u := op.comp (IsOpen.isOpenEmbedding_subtypeVal (c.open_source.preimage cj))
  let H := ou.toIsEmbedding.toHomeomorph
  let g : S → Euclidean (d+1) := fun y => (c (j y.val)).val
  have cg : Continuous g := continuous_subtype_val.comp
    (c.continuousOn.comp_continuous (cj.comp continuous_subtype_val) (fun y => y.property))
  have ig : Function.Injective g := fun b e h => Subtype.ext
    (ij (c.injOn b.property e.property (Subtype.ext h)))
  let E := (EuclideanSpace.equiv (Fin (d+1)) ℝ).toHomeomorph.symm
  have o := (P202.InvarianceDomain.isOpenMap_injection d _ ou.isOpen_range
    (E ∘ g ∘ H.symm) (E.continuous.comp (cg.comp H.symm.continuous))
    (E.injective.comp (ig.comp H.symm.injective))).isOpen_range
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset ((o.preimage E.continuous).mem_nhds ?_) ?_
  · refine ⟨H ⟨x,hx⟩,?_⟩
    simp only [Function.comp_apply,H.symm_apply_apply]
    rfl
  · rintro y ⟨z,hz⟩
    exact E.injective hz ▸ (c (j (H.symm z).val)).property

variable {a₀ : Wall k 0 → W.X} (s : Attachment W Y a₀)

lemma noZone (y : Y.X) : y ∉ s.rounding.zone := by
  rintro ⟨p,_⟩
  have h := p.1.2.property
  rw [Subsingleton.elim p.1.2.val 0,norm_zero] at h
  exact zero_ne_one h

lemma wallInside (z : Wall k 0) : s.block (wall z) ∈ manifoldInterior Y.smooth := by
  obtain ⟨U,r,o,zu,hr,_,j,l,h,pj,pl,ph,base,eq⟩ := s.glue z (noZone s _)
  let D := ({0}ᶜ : Set (V k))
  have hn (x : D) : 0 < ‖x.val‖ := norm_pos_iff.mpr x.property
  let w : D → Wall k 0 := fun x =>
    (⟨‖x.val‖⁻¹ • x.val,by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hn x)),
      inv_mul_cancel₀ (hn x).ne']⟩,z.2)
  have cw : Continuous w :=
    (((continuous_subtype_val.norm.inv₀ (fun x => (hn x).ne')).smul
      continuous_subtype_val).subtype_mk _).prodMk continuous_const
  let T := w ⁻¹' U ∩ (fun x : D => ‖x.val‖ - 1) ⁻¹' Ioo (-r) r
  have ot : IsOpen T := (o.preimage cw).inter
    (isOpen_Ioo.preimage (continuous_subtype_val.norm.sub continuous_const))
  let i : T → Band U r := fun x => (⟨w x.val,x.property.1⟩,⟨‖x.val.val‖-1,x.property.2⟩)
  have ci : Continuous i := ((cw.comp continuous_subtype_val).subtype_mk _).prodMk
    ((((continuous_subtype_val.comp continuous_subtype_val).norm.sub continuous_const)).subtype_mk _)
  have ii : Function.Injective i := by
    let b : Band U r → V k := fun p => (p.2.val+1) • p.1.val.1.val
    have inv (x : T) : b (i x) = x.val.val := by
      simp only [b,i,w,sub_add_cancel,smul_inv_smul₀ (hn x.val).ne']
    exact fun x y e => Subtype.ext (Subtype.ext ((inv x).symm.trans ((congrArg b e).trans (inv y))))
  let x : D := ⟨z.1.val,norm_pos_iff.mp (z.1.property.symm ▸ zero_lt_one : 0 < ‖z.1.val‖)⟩
  have wx : w x = z := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    simp only [w,x,z.1.property,inv_one,one_smul]
  have xt : x ∈ T := ⟨show w x ∈ U by rwa [wx],by
    change ‖z.1.val‖ - 1 ∈ Ioo (-r) r
    rw [z.1.property,sub_self]
    exact ⟨neg_lt_zero.mpr hr,hr⟩⟩
  let t : T := ⟨x,xt⟩
  have a1 := inside (Y := Y) (k := k) (by simpa using s.foot.1)
    (isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp ot.isOpenEmbedding_subtypeVal)
    (pj.1.continuous.comp ci) (pj.1.injective.comp ii) t
  have ez : (i t).2.val = 0 := by change ‖z.1.val‖ - 1 = 0; rw [z.1.property,sub_self]
  let p : U × Ico (0 : ℝ) r := ((i t).1,⟨0,le_rfl,hr⟩)
  have e : j (i t) = s.block (wall z) := by
    refine ((eq p (i t).2 ez.symm).2 (i t).2 (by rw [ez,neg_zero])).trans (congrArg s.block ?_)
    exact (base p rfl).2.trans (congrArg wall wx)
  exact e ▸ (show j (i t) ∈ manifoldInterior Y.smooth from a1)

lemma capInside : range s.block ⊆ manifoldInterior Y.smooth := by
  rintro _ ⟨p,rfl⟩
  rcases p.1.property.lt_or_eq with h|h
  · let U := {x : V k | ‖x‖ < 1}
    have o : IsOpen U := isOpen_lt continuous_id.norm continuous_const
    let i : U → Handle k 0 := fun x => (⟨x.val,x.property.le⟩,p.2)
    have c : Continuous i := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
    exact inside (Y := Y) (k := k) (by simpa using s.foot.1) o.isOpenEmbedding_subtypeVal
      (s.blockEmb.continuous.comp c) (s.blockEmb.injective.comp
        (show Function.Injective i from fun _ _ e => Subtype.ext
          (congrArg (fun p : Handle k 0 => p.1.val) e))) ⟨p.1.val,h⟩
  · exact wallInside s (⟨p.1.val,h⟩,p.2)

lemma blockDense [CompactSpace W.X] (P : Pushout W Y a) :
    range P.block ⊆ closure (interior (range P.block)) := by
  let : T2Space Y.X := Y.smooth.topologicalManifold.hausdorff
  rintro _ ⟨p,rfl⟩
  let S := {x : Disk k | ‖x.val‖ < 1}
  have hs : p.1 ∈ closure S := by
    erw [IsInducing.subtypeVal.closure_eq_preimage_closure_image S,mem_preimage]
    have e : Subtype.val '' S = Metric.ball (0 : V k) 1 := by
      ext x
      rw [Metric.mem_ball,dist_zero_right]
      exact ⟨by rintro ⟨b,hb,rfl⟩; exact hb,fun h => ⟨⟨x,h.le⟩,h,rfl⟩⟩
    erw [e,closure_ball _ one_ne_zero,Metric.mem_closedBall,dist_zero_right]
    exact p.1.property
  let f : Disk k → Y.X := fun x => P.block (x,p.2)
  have c : Continuous f := P.blockEmb.continuous.comp (continuous_id.prodMk continuous_const)
  refine closure_mono ?_ (image_closure_subset_closure_image (s := S) c ⟨p.1,hs,rfl⟩)
  rintro _ ⟨x,hx,rfl⟩
  refine interior_maximal ?_
    (isCompact_range P.oldEmb.continuous).isClosed.isOpen_compl ?_
  · intro y hy
    obtain ⟨b|b,rfl⟩ := P.quotientMap.surjective y
    · exact (hy (mem_range_self b)).elim
    exact mem_range_self b
  · rintro ⟨y,hy⟩
    obtain ⟨z,_,hz⟩ := (P.meet y (x,p.2)).mp hy
    exact (show ‖x.val‖ < 1 from hx).ne
      ((congrArg (fun p : Handle k q => ‖p.1.val‖) hz).symm.trans z.1.property)

lemma capOld (x : W.X) : matchesAt (charts W.smooth) (charts Y.smooth) s.old x := by
  by_cases h : x ∈ range a₀
  · obtain ⟨z,rfl⟩ := h
    exact (signedMatches (s.glue z (noZone s _))).1
  exact s.original x (noZone s _) h

lemma capBlock (x : Handle k 0) : matchesAt (handlePlots k 0) (charts Y.smooth) s.block x := by
  by_cases h : x ∈ range wall
  · obtain ⟨z,rfl⟩ := h
    exact (signedMatches (s.glue z (noZone s _))).2
  exact s.added x (noZone s _) h

attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

lemma capExtension [CompactSpace W.X] (t : Attachment W Z a₀) :
    ∃ (f : Y.X → Z.X) (U : Set Y.X), f ∘ s.block = t.block ∧ IsOpen U ∧ range s.block ⊆ U ∧
      InjOn f U ∧ ∀ x ∈ U, Regular Y Z f x := by
  let p : Handle k 0 := (⟨0,by simp⟩,⟨0,by simp⟩)
  let : Nonempty Y.X := ⟨s.block p⟩
  let : Nonempty Z.X := ⟨t.block p⟩
  exact around (Y := Y) (Z := Z) s.blockEmb t.blockEmb (capInside s) (capInside t)
    (blockDense s.toPushout) (fun f x =>
      (capBlock s (f x) _ _ f x rfl).symm.trans (capBlock t (f x) _ _ f x rfl))

lemma extendBoundary [CompactSpace W.X] {m : W.X → W.X}
    (fix : EqOn m id (boundary W.smooth))
    (reg : ∀ x ∈ boundary W.smooth, ∀ᶠ y in 𝓝 x, Regular W W m y) :
    ∃ H, IsDiffeomorphism W.smooth W.smooth H ∧
      ∀ x ∈ boundary W.smooth, H =ᶠ[𝓝 x] m := by
  let : T2Space W.X := W.smooth.topologicalManifold.hausdorff
  have comp : IsCompact (boundary W.smooth) := (isClosed_intrinsicBoundary W.smooth).isCompact
  have inj : InjOn m (boundary W.smooth) :=
    fun x hx y hy e => (fix hx).symm.trans (e.trans (fix hy))
  obtain ⟨O,o,b,i⟩ := inj.exists_isOpen_superset comp
    (fun y hy => (reg y hy).self_of_nhds.1.le) (fun y hy => (reg y hy).self_of_nhds.2.1)
  let U := O ∩ interior {x | Regular W W m x}
  have bu : boundary W.smooth ⊆ U :=
    fun x h => ⟨b h,mem_interior_iff_mem_nhds.mpr (reg x h)⟩
  obtain ⟨B,_,J,_⟩ := DCollar.full W
  let X : Body.{u} d := { X := boundary W.smooth, kind := .euclidean, smooth := B }
  let : CompactSpace X.X := isCompact_iff_compactSpace.mp comp
  obtain ⟨r,hr,k⟩ := DCollar.shorten (X := X) J (o.inter isOpen_interior)
    (show range (Subtype.val : boundary W.smooth → W.X) ⊆ U by rw [Subtype.range_val]; exact bu)
  obtain ⟨K,_,sub,_⟩ := k r hr le_rfl
  have rg (p) : Regular W W m (K.j p) :=
    (show interior {x | Regular W W m x} ⊆ {x | Regular W W m x} from interior_subset)
      (sub (mem_range_self p)).2
  have base (x : boundary W.smooth) :
      (m ∘ K.j) (x,⟨0,le_rfl,K.pos⟩) = x.val := by
    rw [Function.comp_apply,K.base]
    exact fix x.property
  have me (p) : map (m ∘ K.j) (𝓝 p) = 𝓝 ((m ∘ K.j) p) := by
    rw [← map_map,K.product.1.map_nhds_eq]
    exact (rg p).1
  have emb : IsOpenEmbedding (m ∘ K.j) :=
    .of_continuous_injective_isOpenMap (continuous_iff_continuousAt.mpr fun p => (me p).le)
      (fun p q e => K.product.1.injective (i (sub (mem_range_self p)).1
        (sub (mem_range_self q)).1 e)) (IsOpenMap.of_nhds_le fun p => (me p).ge)
  let L : Collar B W Subtype.val :=
    { width := K.width
      pos := K.pos
      j := m ∘ K.j
      base := base
      inward := by
        intro p
        rw [← K.inward]
        constructor
        · intro h
          have e : K.j p = m (K.j p) :=
            i (sub (mem_range_self p)).1 (b h) (fix h).symm
          exact e.symm ▸ (show m (K.j p) ∈ boundary W.smooth from h)
        · intro h
          change m (K.j p) ∈ _
          rwa [show m (K.j p) = K.j p from fix h]
      product := by
        refine ⟨emb,?_⟩
        intro p n D f z hz
        refine (K.product.2 p n D f z hz).trans ?_
        have h := (rg p).2.2 (K.j ∘ f) z (congrArg K.j hz)
        exact ⟨fun a => (h a.1).mp a,fun a => (h (K.product.1.continuous.continuousAt.comp
          (emb.toIsEmbedding.toIsInducing.continuousAt_iff.mpr a.1))).mpr a⟩ }
  obtain ⟨H,t,hH,_,_,ht,_,_,hm⟩ := CollarComparison.compareCollars K L univ
    isCompact_univ univ isOpen_univ (subset_univ _)
  refine ⟨H,hH,fun x hx => ?_⟩
  let D := {p : X.X × Ico (0:ℝ) K.width | p.2.val < t}
  have ho : IsOpen D := isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const
  have hx' : x ∈ K.j '' D := ⟨(⟨x,hx⟩,⟨0,le_rfl,K.pos⟩),ht,K.base ⟨x,hx⟩⟩
  filter_upwards [(K.product.1.isOpenMap _ ho).eventually_mem hx'] with y hy
  obtain ⟨⟨a,v⟩,hv,rfl⟩ := hy
  exact hm a (mem_univ _) v v rfl hv

end JointTopology.Reorder.Germs.Extension

namespace JointTopology.Reorder
open Germs Germs.Extension Set
universe u

/-- Compare arbitrary smooth attachments relative to the incoming germ.
Births have disjoint summands. A cap uses extension along the whole
block. In the remaining case we normalize both smooth graphs, keeping
each pair of side charts, before invoking the comparison on the face. -/
theorem compareGerm_conditional :
    Cap.glueType.{u} → Mixed.compareProfilesType.{u} → compareGermType.{u} := by
  intro glue compareProfiles d k q A L C Y Z a s t ha hs ht
  let : CompactSpace C.W.X := C.compact
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨e,he,eo,_⟩ := compareBirth s t
    exact ⟨e,he,univ,isOpen_univ,subset_univ _,fun x _ => congrFun eo x⟩
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · obtain ⟨f,U,ef,ho,hu,hi,hr⟩ := capExtension s t
    obtain ⟨e,he,eq⟩ := glue C s t hk ha (capOld s) (capOld t) (capInside s)
      f U ef ho hu hi hr (extendBoundary (W := C.W))
    exact compareOfFace C s t ha he eq
  exact compareViaProfiles C s t ha (compareProfiles hk hq C s t ha hs ht)

end JointTopology.Reorder

universe v8_closure_78119b63c07a5c80_u0
theorem _root_.«JointTopology».«Reorder».«absorbGerm» : _root_.«JointTopology».«Reorder».«absorbGermType».{v8_closure_78119b63c07a5c80_u0} :=
  @_root_.«JointTopology».«Reorder».«absorbGerm_conditional».{v8_closure_78119b63c07a5c80_u0}
theorem _root_.«JointTopology».«Reorder».«compareGerm» : _root_.«JointTopology».«Reorder».«compareGermType».{v8_closure_78119b63c07a5c80_u0} :=
  @_root_.«JointTopology».«Reorder».«compareGerm_conditional».{v8_closure_78119b63c07a5c80_u0} (@_root_.«JointTopology».«Reorder».«Cap».«glue».{v8_closure_78119b63c07a5c80_u0}) (@_root_.«JointTopology».«Reorder».«Mixed».«compareProfiles».{v8_closure_78119b63c07a5c80_u0})
