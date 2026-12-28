import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderLocalTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderSort
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderLocalTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderPatchSquare

/-!
## Chronological sorting of low handles

For TOP02-5.8-A1 (paper.tex, lines 2777–2833), first reduce sorting to
exchanging the last two attachments of a prefix. Agreement on a short
incoming strip allows the original suffix and outgoing layer to be reused.

For a later one-handle, move its entire framing off an enlarged free face.
The kept part of the replacement then transports both disks to the lower
level. Disjoint supports give a common smooth body for the two orders.
Caps have empty rim and can instead be compared on the whole remaining
boundary.
-/

noncomputable section
namespace JointTopology.Reorder.Sort
open HandleData SurgeryData Set Filter Topology SmoothManifolds C3_1
universe u
variable {d k q : ℕ} {A B L M : Closed.{u} d}

def low (xs : List ℕ) :=
  List.replicate (xs.count 0) 0 ++ List.replicate (xs.count 1) 1 ++ xs.filter (2 ≤ ·)

section Lists
variable {P : List ℕ → Prop}
def Exchanges (P : List ℕ → Prop) :=
  ∀ (xs ys : List ℕ) (k i : ℕ), i ≤ 1 → i < k →
    P (xs ++ k :: i :: ys) → P (xs ++ i :: k :: ys)

lemma bubble (h : Exchanges P) (xs ys : List ℕ) (i : ℕ) (hi : i ≤ 1)
    (gt : ∀ k ∈ ys, i < k) : P (xs ++ ys ++ [i]) → P (xs ++ i :: ys) := by
  induction ys generalizing xs with
  | nil => simp
  | cons k ys ih =>
    intro p
    have r := ih (xs ++ [k]) (fun l hl => gt l (by simp [hl])) (by simpa using p)
    exact h xs ys k i hi (gt k (by simp)) (by simpa using r)

lemma sort (h : Exchanges P) (ks : List ℕ) :
    ∀ ys, P (ks ++ ys) → P (low ks ++ ys) := by
  induction ks using List.reverseRecOn with
  | nil => simp [low]
  | append_singleton xs i ih =>
    intro ys p
    have r := ih (i :: ys) (by simpa using p)
    have ht : Exchanges (fun l => P (l ++ ys)) := by
      intro l m k j hj hk a
      simpa using h l (m ++ ys) k j hj hk (by simpa using a)
    have hf (k) (hk : k ∈ xs.filter (2 ≤ ·)) : 2 ≤ k :=
      of_decide_eq_true (List.mem_filter.mp hk).2
    rcases i with _|_|i
    · have b := bubble ht (List.replicate (xs.count 0) 0)
        (List.replicate (xs.count 1) 1 ++ xs.filter (2 ≤ ·)) 0 (by decide) (by
          intro k hk
          rcases List.mem_append.mp hk with a|a
          · rw [(List.mem_replicate.mp a).2]; decide
          · exact lt_of_lt_of_le (by decide : 0 < 2) (hf _ a))
      simpa [low,List.replicate_add] using b (by simpa [low] using r)
    · have b := bubble ht (List.replicate (xs.count 0) 0 ++ List.replicate (xs.count 1) 1)
        (xs.filter (2 ≤ ·)) 1 le_rfl hf
      simpa [low,List.replicate_add] using b (by simpa [low] using r)
    · simpa [low,show 2 ≤ i+2 by omega] using r
end Lists

abbrev bottom (A : Closed.{u} d) : Set (A.X × unitInterval) := {p | p.2 = 0}
abbrev strip (A : Closed.{u} d) (δ : ℝ) : Set (A.X × unitInterval) := {p | p.2.val ≤ δ}

variable {W X Y : Body.{u} (d+1)} {w : A.X × unitInterval → W.X}
    {j : A.X × unitInterval → X.X} {ks : List ℕ}

def Realizes (w : A.X × unitInterval → W.X) (j : A.X × unitInterval → X.X)
    (ks : List ℕ) : Prop :=
  ∃ (l : A.X × unitInterval → X.X) (δ : ℝ), 0 < δ ∧ EqOn l j (strip A δ) ∧
    Nonempty (Presentation (bottom A) W w ks X l)

lemma stripBottom {δ : ℝ} (h : 0 < δ) : bottom A ⊆ strip A δ := by
  intro p hp
  change p.2.val ≤ δ
  rw [show p.2 = 0 from hp]
  exact h.le

lemma Realizes.refl (p : Presentation (bottom A) W w ks X j) :
    Realizes (A := A) (W := W) (X := X) w j ks :=
  ⟨j,1,one_pos,eqOn_refl _ _,⟨p⟩⟩

lemma Realizes.finish {C : Cobordism A B} {D : Collared C}
    (h : Realizes (A := A) (W := W) (X := X) w j ks)
    (last : Layer X C.W B) (hi : initialProduct A W w)
    (apart : Disjoint (j '' bottom A) (range (Subtype.val ∘ last.foot)))
    (right : ∃ r : ℝ, 0 < r ∧ r < D.right.width ∧ ∀ b (t : unitInterval)
      (s : Ico (0 : ℝ) D.right.width), s.val = r * (1 - t.val) →
        last.strip (b,t) = D.right.j (b,s))
    (left : ∃ r δ : ℝ, 0 < r ∧ 0 < δ ∧ δ ≤ 1 ∧ r * δ < D.left.width ∧
      ∀ a (t : unitInterval) (s : Ico (0 : ℝ) D.left.width), t.val ≤ δ →
        s.val = r * t.val → last.old (j (a,t)) = D.left.j (a,s)) :
    relativePresentation D ks := by
  obtain ⟨l,ε,hε,e,p⟩ := h
  obtain ⟨r,δ,hr,hδ,h1,hw,hl⟩ := left
  rw [← (e.mono (stripBottom hε)).image_eq] at apart
  refine ⟨_,_,_,_,last,hi,p,apart,right,r,min δ ε,hr,lt_min hδ hε,
    (min_le_left _ _).trans h1,lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hr.le) hw,?_⟩
  intro a t s ht hs
  rw [e (show (a,t) ∈ strip A ε from (le_min_iff.mp ht).2)]
  exact hl a t s (le_min_iff.mp ht).1 hs

section Boundary
open SmoothManifolds
variable {W Y : Body.{u} (d+1)} {F : Face W L} {G : Face Y M}

/-- In equal positive dimensions an injective continuous map can take only
boundary points to the boundary. We need no smoothness across roundings. -/
theorem boundaryPreimage {f : W.X → Y.X} (cf : Continuous f) (hf : Function.Injective f)
    {x : W.X} (hx : f x ∈ boundary Y.smooth) : x ∈ boundary W.smooth := by
  obtain ⟨c,hc,cx⟩ := W.smooth.smoothStructure.property.1.1 x
  obtain ⟨e,he,ex⟩ := Y.smooth.smoothStructure.property.1.1 (f x)
  have hx' := (mem_modelFace_iff_not_mem_interior _).mp
    ((intrinsicBoundary_iff_chart Y.smooth e he _ ex).mp hx)
  apply (intrinsicBoundary_iff_chart W.smooth c hc _ cx).mpr
  apply (mem_modelFace_iff_not_mem_interior _).mpr
  intro hi
  have ho := c.symm.continuousOn.isOpen_inter_preimage c.open_target
    (e.open_source.preimage cf)
  obtain ⟨T,hT,h⟩ := isOpen_induced_iff.mp ho
  let U := T ∩ interior (modelSet (d+1) W.kind)
  have hu : IsOpen U := hT.inter isOpen_interior
  let j : U → ModelSpace (d+1) W.kind := fun y => ⟨y.val,interior_subset y.property.2⟩
  have hj (y : U) : j y ∈ c.target ∧ f (c.symm (j y)) ∈ e.source := by
    have ht : j y ∈ Subtype.val ⁻¹' T := y.property.1
    rw [h] at ht
    exact ht
  let g : U → Euclidean (d+1) := fun y => (e (f (c.symm (j y)))).val
  have cg : Continuous g := by
    have cj : Continuous j := continuous_subtype_val.subtype_mk _
    exact continuous_subtype_val.comp (e.continuousOn.comp_continuous
      (cf.comp (c.symm.continuousOn.comp_continuous cj (fun y => (hj y).1))) (fun y => (hj y).2))
  have ig : Function.Injective g := by
    intro a b hab
    have eq := c.symm.injOn (hj a).1 (hj b).1
      (hf (e.injOn (hj a).2 (hj b).2 (Subtype.ext hab)))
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
      exact ⟨c.map_source cx,show f (c.symm (c x)) ∈ e.source by rwa [c.left_inv cx]⟩
    let y : U := ⟨(c x).val,ht,hi⟩
    refine ⟨E.image U y,?_⟩
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply]
    change E (e (f (c.symm (c x)))).val = _
    rw [c.left_inv cx]
  · rintro z ⟨w,hw⟩
    rw [← E.injective hw]
    exact (e _).property

private theorem rimSide {a : Framing L k q} (s : Step F G a)
    (p : Rim k q × leftHalf s.glue.rounding.radius)
    (hp : s.glue.rounding.left p ∈ boundary W.smooth) :
    s.glue.rounding.left p ∈ range F.map := by
  let R := s.glue.rounding
  have h0 : p.2.val.1 = 0 := (R.leftFace p).mp hp
  have hr : 0 < R.radius := R.pos.trans R.small
  let I := Ioo (-R.radius) R.radius
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  let side : I → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩)
  let path : I → boundary W.smooth := fun t =>
    ⟨R.left (side t),(R.leftFace _).mpr rfl⟩
  have hc : Continuous path :=
    (R.leftProduct.1.continuous.comp (show Continuous side by unfold side; fun_prop)).subtype_mk _
  let z : I := ⟨0,neg_lt_zero.mpr hr,hr⟩
  have hz : path z ∈ range F.incl := by
    let r : Rim k q × quadrant R.radius :=
      (p.1,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩)
    have e : s.glue.old (R.left (side z)) = s.glue.block (R.right r) :=
      (R.oldChart (side z)).trans (R.blockChart r).symm
    obtain ⟨w,hw,_⟩ := (s.glue.meet _ _).mp e
    exact ⟨a.a w,Subtype.ext hw⟩
  have hall := (F.components.preimage hc).eq_univ ⟨z,hz⟩
  let t : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  obtain ⟨v,hv⟩ := (show t ∈ path ⁻¹' range F.incl by rw [hall]; exact mem_univ _)
  have et : side t = p := Prod.ext rfl (Subtype.ext (Prod.ext h0.symm rfl))
  refine ⟨v,?_⟩
  change F.map v = R.left p
  rw [← et]
  exact congrArg Subtype.val hv

theorem awayRounding {a : Framing L k q} (s : Step F G a)
    {x : W.X} (hx : x ∈ boundary W.smooth) (ha : x ∉ range F.map) :
    s.glue.old x ∉ s.glue.rounding.zone := by
  let R := s.glue.rounding
  rintro ⟨⟨v,y⟩,_,he⟩
  let p := R.change.symm y
  have hy : R.chart (v,R.change p) = s.glue.old x := by
    rw [show R.change p = y from R.change.apply_symm_apply _]; exact he
  apply ha
  by_cases h : 0 ≤ p.val.1
  · let z : Rim k q × leftHalf R.radius := (v,⟨p.val,p.property.1,h⟩)
    have e : R.left z = x := s.glue.oldEmb.injective ((R.oldChart z).trans hy)
    exact e ▸ rimSide s z (e.symm ▸ hx)
  · let z : Rim k q × quadrant R.radius :=
      (v,⟨p.val,p.property.1,(le_of_not_ge h),p.property.2.resolve_left h⟩)
    obtain ⟨w,hw,_⟩ := (s.glue.meet _ _).mp ((R.blockChart z).trans hy).symm
    exact ⟨a.a w,hw⟩

end Boundary

def FinalExchange (A : Closed.{u} d) : Prop :=
  ∀ {W X : Body.{u} (d+1)} {w : A.X × unitInterval → W.X}
    {j : A.X × unitInterval → X.X} (xs : List ℕ) (k i : ℕ),
    i ≤ 1 → i < k → initialProduct A W w →
    Presentation (bottom A) W w (xs ++ [k,i]) X j →
    Realizes (A := A) (W := W) (X := X) w j (xs ++ [i,k])

lemma exchangeInside (h : FinalExchange A) (xs : List ℕ) (k i : ℕ)
    (hi : i ≤ 1) (hk : i < k) (p : Presentation (bottom A) W w ks X j)
    (hw : initialProduct A W w) (ys : List ℕ) (he : ks = xs ++ k :: i :: ys) :
    Realizes (A := A) (W := W) (X := X) w j (xs ++ i :: k :: ys) := by
  induction p generalizing ys with
  | start =>
    have := congrArg List.length he
    simp at this
  | rename _ f hf ih =>
    obtain ⟨l,δ,hδ,e,⟨r⟩⟩ := ih ys he
    exact ⟨_,δ,hδ,fun _ a => congrArg f (e a),⟨r.rename f hf⟩⟩
  | collar _ step away ih =>
    obtain ⟨l,δ,hδ,e,⟨r⟩⟩ := ih ys he
    rw [← (e.mono (stripBottom hδ)).image_eq] at away
    exact ⟨_,δ,hδ,fun _ a => congrArg step.old (e a),⟨r.collar step away⟩⟩
  | @attach ks X j Y m q prev a step away fixed ih =>
    induction ys using List.reverseRecOn with
    | nil =>
      apply h xs k i hi hk hw
      rw [← he]
      exact prev.attach step away fixed
    | append_singleton ys n _ =>
      rw [show xs ++ k :: i :: (ys ++ [n]) = (xs ++ k :: i :: ys) ++ [n] by simp] at he
      obtain ⟨eq,eq'⟩ := List.append_inj' he rfl
      have : m = n := List.singleton_inj.mp eq'
      subst n
      obtain ⟨l,δ,hδ,e,⟨r⟩⟩ := ih ys eq
      have e' := (e.mono (stripBottom hδ)).image_eq
      rw [← e'] at away
      rw [Set.image_comp,← e',← Set.image_comp] at fixed
      rw [show xs ++ i :: k :: (ys ++ [m]) = (xs ++ i :: k :: ys) ++ [m] by simp]
      exact ⟨_,δ,hδ,fun _ a => congrArg step.old (e a),⟨r.attach step away fixed⟩⟩

lemma chronological (h : FinalExchange A) {C : Cobordism A B} (D : Collared C)
    (ks : List ℕ) (p : relativePresentation D ks) : relativePresentation D (low ks) := by
  have ex : Exchanges (relativePresentation D) := by
    rintro xs ys k i hi hk ⟨W,X,w,j,last,hw,⟨r⟩,a,b,c⟩
    exact (exchangeInside h xs k i hi hk r hw ys rfl).finish last hw a b c
  simpa using sort ex ks [] (by simpa using p)

/-- A cut carries a cobordism structure on the actual body of the presentation. -/
structure Stage (A : Closed.{u} d) (W : Body.{u} (d+1)) (f : A.X → W.X) where
  L : Closed.{u} d
  compact : CompactSpace W.X
  F : Face W A
  G : Face W L
  sep : Disjoint (range F.incl) (range G.incl)
  cover : range F.incl ∪ range G.incl = univ
  base : F.map = f

variable {f : A.X → W.X}

def Stage.cob (S : Stage A W f) : Cobordism A S.L :=
  ⟨W,S.compact,S.F,S.G,S.sep,S.cover⟩

lemma Stage.collars (S : Stage A W f) : Nonempty (Collared S.cob) := by
  obtain ⟨l,r,_⟩ := DCollar.disjoint S.F S.G S.sep
  exact ⟨⟨l,r⟩⟩

lemma ofEnds (A L : Closed.{u} d) (W : Body.{u} (d+1)) (cw : CompactSpace W.X)
    (f : A.X → W.X) (g : L.X → W.X) (hf : Param A.smooth W.smooth f)
    (hg : Param L.smooth W.smooth g) (sep : ∀ x y, f x ≠ g y)
    (bd : boundary W.smooth = range f ∪ range g) : Nonempty (Stage A W f) := by
  obtain ⟨F,G,ef,_,hs,hc⟩ := makeEnds (A := A) (B := L) W f g hf hg sep bd
  exact ⟨⟨L,cw,F,G,hs,hc,ef⟩⟩

lemma Stage.push (S : Stage A W f) (e : W.X → X.X)
    (he : IsDiffeomorphism W.smooth X.smooth e) :
    Nonempty (Stage A X (e ∘ f)) := by
  have ce : Continuous e := continuous_iff_continuousAt.mpr fun x => (he.1 x).1
  obtain ⟨i,hi,li,ri⟩ := he.2
  have ci : Continuous i := continuous_iff_continuousAt.mpr fun x => (hi x).1
  let E : W.X ≃ₜ X.X := ⟨⟨e,i,li,ri⟩,ce,ci⟩
  have pe : Param W.smooth X.smooth e :=
    paramEmb (DGlue.embeddingOfMatches E.isEmbedding he.1
      (fun _ _ _ g x _ => DGlue.diffeoPlots he g x))
  let := S.compact
  rw [← S.base]
  refine ofEnds A S.L X E.compactSpace _ _ ((faceParam S.F).comp pe)
    ((faceParam S.G).comp pe) ?_ ?_
  · intro x y eq
    exact disjoint_left.mp S.sep (mem_range_self x) ⟨y,Subtype.ext (li.injective eq).symm⟩
  ext z
  obtain ⟨x,rfl⟩ := ri.surjective z
  constructor
  · intro hx
    let y : boundary W.smooth := ⟨x,boundaryPreimage (W := W) (Y := X) ce li.injective hx⟩
    rcases (show y ∈ range S.F.incl ∪ range S.G.incl by rw [S.cover]; trivial) with
      ⟨p,hp⟩|⟨p,hp⟩
    · exact Or.inl ⟨p,congrArg e (congrArg Subtype.val hp)⟩
    · exact Or.inr ⟨p,congrArg e (congrArg Subtype.val hp)⟩
  intro hx
  apply boundaryPreimage (W := X) (Y := W) ci ri.injective
  rcases hx with ⟨p,hp⟩|⟨p,hp⟩
  · rw [← hp,Function.comp_apply,li _]; exact (S.F.incl p).property
  · rw [← hp,Function.comp_apply,li _]; exact (S.G.incl p).property

lemma initialStage (hw : initialProduct A W w) :
    Nonempty (Stage A W (fun a => w (a,0))) := by
  obtain ⟨P⟩ := Surgery.TraceCharts.productCylinder A
  let Z : Body.{u} (d+1) := ⟨A.X × unitInterval,.halfSpace,P.S⟩
  let := A.closed.1
  have slice : Param A.smooth Z.smooth (Time.slice (0 : unitInterval)) := by
    have h : ∀ z, matchesAt (charts A.smooth) (charts Z.smooth) (Time.slice (0 : unitInterval)) z := by
      intro z n s g x _
      refine Iff.trans ?_ (P.product s (Time.slice (0 : unitInterval) ∘ g) x)
      exact ⟨fun hg => ⟨hg,univ,isOpen_univ,mem_univ _,fun _ => (0 : unitInterval).val,contDiffOn_const,
        Eventually.of_forall fun _ => rfl⟩,And.left⟩
    have ht : IsEmbedding (Time.slice (X := A.X) (0 : unitInterval)) := isEmbedding_prodMkLeft (0 : unitInterval)
    obtain ⟨T,hT,_⟩ := DCollar.full Z
    let i : A.X → boundary Z.smooth := fun x => ⟨(x,(0 : unitInterval)),by
      change (x,(0 : unitInterval)) ∈ boundary P.S
      rw [P.bd]; exact Or.inl ⟨x,rfl⟩⟩
    have ei : IsEmbedding i := .of_comp (ht.continuous.subtype_mk _) continuous_subtype_val ht
    have hm : ∀ z, matchesAt (charts A.smooth) (charts T) i z := fun z n s g x hx =>
      (h z n s g x hx).trans (Surgery.TraceCharts.Prepared.paramPlots
        (boundaryParam (W := Z) hT) IsEmbedding.subtypeVal (i ∘ g) x).symm
    exact (paramEmb (DGlue.embeddingOfMatches ei (DGlue.smoothOfMatches ei.continuous hm) hm)).comp
      (boundaryParam (W := Z) hT)
  obtain ⟨S⟩ := ofEnds A A Z (inferInstanceAs (CompactSpace (A.X × unitInterval)))
    _ _ slice (show Param A.smooth Z.smooth (Time.slice 1) by rw [← P.level]; exact faceParam P.top) (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) P.bd
  let e : (A.X × unitInterval) ≃ₜ W.X := Equiv.toHomeomorphOfContinuousOpen
    (Equiv.ofBijective w ⟨hw.1.1.injective,hw.2⟩) hw.1.1.continuous hw.1.1.isOpenMap
  have hm : ∀ z, matchesAt (charts Z.smooth) (charts W.smooth) e z :=
    fun z _ s g x h => (P.product s g x).symm.trans (hw.1.2 z _ s g x h)
  refine S.push w ⟨DGlue.smoothOfMatches e.continuous hm,e.symm,?_,e.symm_apply_apply,
    e.apply_symm_apply⟩
  apply DGlue.smoothOfMatches e.symm.continuous
  intro z n s g x h
  have r := (hm _ n s (e.symm ∘ g) x rfl).symm
  rwa [show e ∘ e.symm ∘ g = g from funext fun y => e.apply_symm_apply _] at r

lemma faceEmb (F : Face W A) : IsEmbedding F.map := by
  have := A.closed.1
  have := W.smooth.topologicalManifold.hausdorff
  have h := faceParam F
  exact ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding

lemma Stage.factor (S : Stage A W f) {a : Wall k q → W.X} (ha : framed W a)
    (away : Disjoint (range f) (range a)) :
    ∃ b : Framing S.L k q, S.G.map ∘ b.a = a := by
  have h (z) : ∃ y, S.G.map y = a z := by
    let x : boundary W.smooth := ⟨a z,ha.2.1 (mem_range_self _)⟩
    rcases (show x ∈ range S.F.incl ∪ range S.G.incl by rw [S.cover]; trivial) with
      ⟨p,hp⟩|⟨p,hp⟩
    · rw [← S.base] at away
      exact False.elim (disjoint_left.mp away ⟨p,congrArg Subtype.val hp⟩ (mem_range_self z))
    exact ⟨p,congrArg Subtype.val hp⟩
  choose b hb using h
  have e : S.G.map ∘ b = a := funext hb
  have emb := faceEmb S.G
  have eb : IsEmbedding (S.G.map ∘ b) := e.symm ▸ ha.2.2.1
  refine ⟨⟨ha.1,b,.of_comp (emb.isInducing.continuous_iff.mpr eb.continuous)
    emb.continuous eb,?_⟩,e⟩
  intro z n s g x hx
  refine Iff.trans ?_ (Surgery.TraceCharts.Prepared.paramPlots (faceParam S.G) emb (b ∘ g) x).symm
  rw [← Function.comp_assoc,e]
  exact ha.2.2.2 z n s g x hx

def birth (L : Closed.{u} d) : Framing L 0 (d+1) := by
  have no (p : Wall 0 (d+1)) : False := by
    have h := p.1.property
    rw [Subsingleton.elim p.1.val 0,norm_zero] at h
    exact zero_ne_one h
  letI : IsEmpty (Wall 0 (d+1)) := ⟨no⟩
  exact ⟨by omega,isEmptyElim,IsEmbedding.of_subsingleton _,fun z => (no z).elim⟩

lemma stepExists (ho : interchangeType.{u}) (C : Cobordism A L) (D : Collared C)
    (a : Framing L k q) :
    ∃ (M : Closed.{u} d) (E : Cobordism A M) (s : Step C.outgoing E.outgoing a),
      s.glue.old ∘ C.incoming.map = E.incoming.map := by
  obtain ⟨_,_,_,_,_,_,⟨M,E,s,_,_,e,_⟩,_⟩ := ho D a (birth L) (by
    apply disjoint_left.mpr
    rintro _ _ ⟨p,rfl⟩
    have h := p.1.property
    rw [Subsingleton.elim p.1.val 0,norm_zero] at h
    exact zero_ne_one h)
  exact ⟨M,E,s,e⟩

lemma sepMaps (C : Cobordism A L) : Disjoint (range C.incoming.map) (range C.outgoing.map) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext h⟩

lemma zone (C : Cobordism A L) {F : Face Y M} {a : Framing L k q}
    (s : Step C.outgoing F a) :
    Disjoint (s.glue.old '' range C.incoming.map) s.glue.rounding.zone := by
  apply disjoint_left.mpr
  rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
  exact awayRounding s (C.incoming.incl x).property
    (disjoint_left.mp (sepMaps C) (mem_range_self x))

def fromCob (C : Cobordism A L) : Stage A C.W C.incoming.map :=
  ⟨L,C.compact,C.incoming,C.outgoing,C.separate,C.cover,rfl⟩

lemma Stage.attach (hc : compareGermType.{u}) (ho : interchangeType.{u})
    (S : Stage A W f) {a : Wall k q → W.X} (t : Attachment W Y a)
    (ha : Disjoint (range f) (range a))
    (hz : Disjoint (t.old '' range f) t.rounding.zone) :
    Nonempty (Stage A Y (t.old ∘ f)) := by
  obtain ⟨b,rfl⟩ := S.factor t.foot ha
  obtain ⟨D⟩ := S.collars
  obtain ⟨N,E,s,hs⟩ := stepExists ho S.cob D b
  simp only [← S.base] at ha hz ⊢
  obtain ⟨e,he,U,_,hu,eq⟩ := hc S.cob s.glue t ha (zone S.cob s) hz
  have h : e ∘ E.incoming.map = t.old ∘ S.F.map := by
    rw [← hs]
    exact funext fun x => eq (hu (mem_range_self x))
  rw [← h]
  exact (fromCob E).push e he

lemma Stage.layer (ha : absorbGermType.{u}) (S : Stage A W f) (t : Layer W Y M)
    (h : Disjoint (range f) (range (Subtype.val ∘ t.foot))) :
    Nonempty (Stage A Y (t.old ∘ f)) := by
  rw [← S.base] at h
  obtain ⟨e,he,U,_,hu,eq⟩ := ha S.cob t h
  have a : e ∘ f = t.old ∘ f := by
    exact funext fun x => eq (hu ⟨x,congrFun S.base x⟩)
  rw [← a]
  exact S.push e he

lemma bottom_eq (j : A.X × unitInterval → X.X) :
    j '' bottom A = range (fun x => j (x,0)) := by
  ext y
  constructor
  · rintro ⟨⟨x,t⟩,ht,rfl⟩
    change t = 0 at ht
    exact ⟨x,by rw [ht]⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(x,0),rfl,rfl⟩

theorem stages (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : interchangeType.{u}) (hw : initialProduct A W w)
    (p : Presentation (bottom A) W w ks X j) :
    Nonempty (Stage A X (fun x => j (x,0))) := by
  induction p with
  | start => exact initialStage hw
  | rename _ e he ih => exact ih.elim fun S => S.push e he
  | collar _ t away ih =>
    rw [bottom_eq] at away
    exact ih.elim fun S => S.layer ha t away
  | attach _ t away fixed ih =>
    rw [bottom_eq] at away
    rw [image_comp,bottom_eq] at fixed
    exact ih.elim fun S => S.attach hc ho t away fixed

section Pullback
variable {Z : Body.{u} (d+1)} (e : X.X ≃ₜ Y.X)
    (he : IsDiffeomorphism X.smooth Y.smooth e)
    {a : Wall k q → Y.X}

def pullPushout (t : Pushout Y Z a) : Pushout X Z (e.symm ∘ a) where
  old := t.old ∘ e
  block := t.block
  oldEmb := t.oldEmb.comp e.isEmbedding
  blockEmb := t.blockEmb
  meet x p := by
    simp only [Function.comp_apply,t.meet,Homeomorph.symm_apply_eq]
  quotientMap := by
    rw [show Sum.elim (t.old ∘ e) t.block =
      Sum.elim t.old t.block ∘ e.sumCongr (Homeomorph.refl _) by
        funext z; cases z <;> rfl]
    exact t.quotientMap.comp (e.sumCongr (Homeomorph.refl _)).isQuotientMap

include he

omit he in
lemma pullsBoundary (x : Y.X) : e.symm x ∈ boundary X.smooth ↔ x ∈ boundary Y.smooth := by
  constructor
  · exact boundaryPreimage (W := Y) (Y := X) e.symm.continuous e.symm.injective
  · intro h
    apply boundaryPreimage (W := X) (Y := Y) e.continuous e.injective
    rwa [Homeomorph.apply_symm_apply]

lemma inverseMatches (x : Y.X) :
    matchesAt (charts Y.smooth) (charts X.smooth) e.symm x := by
  intro n s g y _
  have r := (DGlue.diffeoPlots he (e.symm ∘ g) y).symm
  rwa [show e ∘ e.symm ∘ g = g from funext fun _ => e.apply_symm_apply _] at r

lemma precompose {T : Type} [TopologicalSpace T] {P : Plots T} {j : T → Y.X}
    (h : openProduct P (charts Y.smooth) j) :
    openProduct P (charts X.smooth) (e.symm ∘ j) :=
  ⟨e.symm.isOpenEmbedding.comp h.1,fun z n s g x hx =>
    (h.2 z n s g x hx).trans (inverseMatches e he _ n s (j ∘ g) x rfl)⟩

def pullRounding {t : Pushout Y Z a} (R : Rounding t)
    (hd : IsDiffeomorphism X.smooth Y.smooth e) : Rounding (pullPushout (X := X) e t) where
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
  left := e.symm ∘ R.left
  right := R.right
  leftProduct := precompose e hd R.leftProduct
  rightProduct := R.rightProduct
  leftFace p := (pullsBoundary (X := X) (Y := Y) e _).trans (R.leftFace p)
  rightWall := R.rightWall
  rightFree := R.rightFree
  center := R.center
  oldChart p := by
    change t.old (e (e.symm (R.left p))) = _
    rw [Homeomorph.apply_symm_apply]
    exact R.oldChart _
  blockChart := R.blockChart

theorem pullAttachment (t : Attachment Y Z a) :
    ∃ r : Attachment X Z (e.symm ∘ a), r.old = t.old ∘ e ∧
      r.rounding.zone = t.rounding.zone := by
  refine ⟨{ toPushout := pullPushout (X := X) e t.toPushout
            foot := ?_
            rounding := pullRounding e t.rounding he
            original := ?_
            added := t.added
            glue := ?_ },rfl,rfl⟩
  · refine ⟨t.foot.1,?_,e.symm.isEmbedding.comp t.foot.2.2.1,?_⟩
    · rintro _ ⟨p,rfl⟩
      exact (pullsBoundary (X := X) (Y := Y) e _).mpr (t.foot.2.1 (mem_range_self p))
    intro z n s g x hx
    exact (t.foot.2.2.2 z n s g x hx).trans (inverseMatches e he _ n s (a ∘ g) x rfl)
  · intro z hz ha n s g x hx
    have h : e z ∉ range a := by
      rintro ⟨p,hp⟩
      exact ha ⟨p,(Homeomorph.symm_apply_eq _).mpr hp⟩
    exact (DGlue.diffeoPlots he g x).trans (t.original _ hz h n s (e ∘ g) x (congrArg e hx))
  intro z hz
  change t.old (e (e.symm (a z))) ∉ t.rounding.zone at hz
  rw [Homeomorph.apply_symm_apply] at hz
  obtain ⟨U,r,hu,hz,hr,h,j,l,b,hj,hl,hb,h0,hs⟩ := t.glue z hz
  refine ⟨U,r,hu,hz,hr,h,j,e.symm ∘ l,b,hj,precompose e he hl,hb,?_,?_⟩
  · intro p hp
    exact ⟨congrArg e.symm (h0 p hp).1,(h0 p hp).2⟩
  intro p s hp
  refine ⟨?_,(hs p s hp).2⟩
  change j _ = t.old (e (e.symm (l p)))
  rw [Homeomorph.apply_symm_apply]
  exact (hs p s hp).1
end Pullback

def Near {T : Type u} (A : Closed.{u} d) (l j : A.X × unitInterval → T) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ EqOn l j (strip A δ)

lemma Near.trans {T : Type u} {l m j : A.X × unitInterval → T}
    (h : Near A l m) (h' : Near A m j) : Near A l j := by
  obtain ⟨r,hr,e⟩ := h
  obtain ⟨s,hs,e'⟩ := h'
  exact ⟨min r s,lt_min hr hs,fun x (a : x.2.val ≤ min r s) =>
    (e (le_min_iff.mp a).1).trans (e' (le_min_iff.mp a).2)⟩

lemma Near.map {T U : Type u} {l m : A.X × unitInterval → T}
    (h : Near A l m) (g : T → U) : Near A (g ∘ l) (g ∘ m) := by
  obtain ⟨r,hr,e⟩ := h
  exact ⟨r,hr,fun _ a => congrArg g (e a)⟩

lemma nearOpen {T U : Type u} [TopologicalSpace T] {l : A.X × unitInterval → T}
    (cl : Continuous l) {V : Set T} (hv : IsOpen V) (h : ∀ x, l (x,0) ∈ V)
    {g g' : T → U} (e : EqOn g g' V) : Near A (g ∘ l) (g' ∘ l) := by
  have := A.closed.1
  have sub : (univ : Set A.X) ×ˢ {(0 : unitInterval)} ⊆ l ⁻¹' V := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    change t = 0 at ht
    subst t; exact h x
  obtain ⟨R,S,_,hs,hr,h0,prod⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hv.preimage cl) sub
  obtain ⟨T,hT,rfl⟩ := isOpen_induced_iff.mp hs
  have ht : (0 : ℝ) ∈ T := h0 (mem_singleton _)
  obtain ⟨r,hr',sub'⟩ : ∃ r, 0 < r ∧ Ico 0 r ⊆ T :=
    exists_Ico_subset_of_mem_nhds (hT.mem_nhds ht) ⟨1,one_pos⟩
  refine ⟨r/2,half_pos hr',?_⟩
  intro p hp
  exact e (prod ⟨hr (mem_univ _),sub' ⟨p.2.property.1,lt_of_le_of_lt hp (half_lt_self hr')⟩⟩)

lemma markingContinuous (hw : initialProduct A W w)
    (p : Presentation (bottom A) W w ks X j) : Continuous j := by
  induction p with
  | start => exact hw.1.1.continuous
  | rename _ e he ih => exact (continuous_iff_continuousAt.mpr fun x => (he.1 x).1).comp ih
  | collar _ s _ ih => exact (continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).comp ih
  | attach _ t _ _ ih => exact t.oldEmb.continuous.comp ih

lemma diffeoComp {g : W.X → X.X} {h : X.X → Y.X}
    (hg : IsDiffeomorphism W.smooth X.smooth g) (hh : IsDiffeomorphism X.smooth Y.smooth h) :
    IsDiffeomorphism W.smooth Y.smooth (h ∘ g) := by
  obtain ⟨hg,i,hi,li,ri⟩ := hg
  obtain ⟨hh,l,hl,ll,rl⟩ := hh
  exact ⟨compose hg hh,_,compose hl hi,fun x => by simp [ll _,li _],
    fun y => by simp [ri _,rl _]⟩

def Last (A : Closed.{u} d) (W X : Body.{u} (d+1)) (w : A.X × unitInterval → W.X)
    (j : A.X × unitInterval → X.X) (xs : List ℕ) (k : ℕ) : Prop :=
  ∃ (L : Closed.{u} d) (C : Cobordism A L) (l : A.X × unitInterval → C.W.X)
    (q : ℕ) (a : Framing L k q),
    Nonempty (Presentation (bottom A) W w xs C.W l) ∧ l '' bottom A = range C.incoming.map ∧
    ∀ {M : Closed.{u} d} (E : Cobordism A M) (s : Step C.outgoing E.outgoing a),
      ∃ e : E.W.X → X.X, IsDiffeomorphism E.W.smooth X.smooth e ∧
        Near A (e ∘ s.glue.old ∘ l) j

lemma Last.push (h : Last A W X w j ks k) {m : A.X × unitInterval → Y.X}
    (g : X.X → Y.X) (hg : IsDiffeomorphism X.smooth Y.smooth g) (e : Near A (g ∘ j) m) :
    Last A W Y w m ks k := by
  obtain ⟨L,C,l,q,a,p,b,r⟩ := h
  refine ⟨L,C,l,q,a,p,b,?_⟩
  intro M E s
  obtain ⟨f,hf,t⟩ := r E s
  exact ⟨g ∘ f,diffeoComp (W := E.W) (X := X) (Y := Y) hf hg,(t.map g).trans e⟩

lemma lastStep (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : interchangeType.{u}) (hw : initialProduct A W w)
    (p : Presentation (bottom A) W w ks X j) (xs : List ℕ) (he : ks = xs ++ [k]) :
    Last A W X w j xs k := by
  induction p with
  | start => simp at he
  | rename _ e h ih => exact (ih he).push e h ⟨1,one_pos,eqOn_refl _ _⟩
  | @collar _ X j Y p L t away ih =>
    obtain ⟨S⟩ := stages ha hc ho hw p
    rw [bottom_eq] at away
    have eq : range S.cob.incoming.map = range (fun x => j (x,0)) := congrArg range S.base
    obtain ⟨e,h,U,hu,sub,r⟩ := ha S.cob t (by rw [eq]; exact away)
    rw [eq] at sub
    exact (ih he).push e h (nearOpen (markingContinuous hw p) hu
      (fun x => sub (mem_range_self x)) r)
  | @attach ys X j Y m q p a t away fixed _ =>
    obtain ⟨rfl,hk⟩ := List.append_inj' he rfl
    obtain rfl := List.singleton_inj.mp hk
    obtain ⟨S⟩ := stages ha hc ho hw p
    have eq : j '' bottom A = range S.cob.incoming.map :=
      (bottom_eq (A := A) (X := X) j).trans (congrArg range S.base.symm)
    rw [image_comp,eq] at fixed
    rw [eq] at away
    obtain ⟨b,rfl⟩ := S.factor t.foot (by rw [← bottom_eq (A := A) (X := X),eq]; exact away)
    refine ⟨_,S.cob,j,q,b,⟨p⟩,eq,?_⟩
    intro M E s
    obtain ⟨e,h,U,hu,sub,r⟩ := hc S.cob s.glue t away (zone S.cob s) fixed
    rw [← eq] at sub
    exact ⟨e,h,nearOpen (markingContinuous hw p) hu (fun x => sub ⟨(x,0),rfl,rfl⟩) r⟩

lemma Near.image {T : Type u} {l m : A.X × unitInterval → T}
    (h : Near A l m) : l '' bottom A = m '' bottom A := by
  obtain ⟨_,hr,e⟩ := h
  exact (e.mono (stripBottom hr)).image_eq

lemma stepAppend {C : Cobordism A L} {E : Cobordism A M} {a : Framing L k q}
    (s : Step C.outgoing E.outgoing a) (hs : s.glue.old ∘ C.incoming.map = E.incoming.map)
    {l : A.X × unitInterval → C.W.X} (p : Presentation (bottom A) W w ks C.W l)
    (b : l '' bottom A = range C.incoming.map) :
    Nonempty (Presentation (bottom A) W w (ks ++ [k]) E.W (s.glue.old ∘ l)) ∧
      (s.glue.old ∘ l) '' bottom A = range E.incoming.map := by
  refine ⟨⟨p.attach s.glue ?_ ?_⟩,?_⟩
  · rw [b]; exact (sepMaps C).mono_right (range_comp_subset_range _ _)
  · rw [image_comp,b]; exact zone C s
  rw [image_comp,b,← range_comp,hs]

lemma pairAppend {C : Cobordism A L} {E : Cobordism A M} {a : Framing L k q}
    {i r : ℕ} {b : Framing L i r} {f g h} (pair : PairOrder (C := C) (E := E) a b f g h)
    {l : A.X × unitInterval → C.W.X} (p : Presentation (bottom A) W w ks C.W l)
    (hl : l '' bottom A = range C.incoming.map) :
    Nonempty (Presentation (bottom A) W w (ks ++ [k,i]) E.W (f ∘ l)) := by
  obtain ⟨N,D,s,b',t,hs,ht,_,rfl,_,_⟩ := pair
  obtain ⟨⟨p'⟩,h'⟩ := stepAppend s hs p hl
  have u := (stepAppend t ht p' h').1
  rw [List.append_assoc] at u
  exact u

def asHomeo {e : X.X → Y.X} (he : IsDiffeomorphism X.smooth Y.smooth e) : X.X ≃ₜ Y.X :=
  ⟨⟨e,he.2.choose,he.2.choose_spec.2.1,he.2.choose_spec.2.2⟩,
   continuous_iff_continuousAt.mpr fun x => (he.1 x).1,
   continuous_iff_continuousAt.mpr fun x => (he.2.choose_spec.1 x).1⟩

lemma transferLast {C : Cobordism A L} {E : Cobordism A M} {a : Framing L k q}
    (s : Step C.outgoing E.outgoing a) (hs : s.glue.old ∘ C.incoming.map = E.incoming.map)
    {l : A.X × unitInterval → C.W.X} (hl : l '' bottom A = range C.incoming.map)
    (e : E.W.X ≃ₜ X.X) (he : IsDiffeomorphism E.W.smooth X.smooth e)
    (h : Near A (e ∘ s.glue.old ∘ l) j) {i r : ℕ} {b : Wall i r → X.X}
    (t : Attachment X Y b) (ha : Disjoint (j '' bottom A) (range b))
    (hz : Disjoint ((t.old ∘ j) '' bottom A) t.rounding.zone) :
    ∃ u : Attachment E.W Y (e.symm ∘ b), u.old = t.old ∘ e ∧
      Disjoint (range E.incoming.map) (range (e.symm ∘ b)) ∧
      Disjoint (u.old '' range E.incoming.map) u.rounding.zone := by
  obtain ⟨u,hu,zu⟩ := pullAttachment (X := E.W) (Y := X) e he t
  have eq := h.image
  rw [image_comp,image_comp,hl,← range_comp,hs] at eq
  refine ⟨u,hu,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ hx ⟨z,rfl⟩
    rw [← eq] at ha
    exact disjoint_left.mp ha ⟨_,hx,e.apply_symm_apply _⟩ (mem_range_self z)
  rw [hu,zu,image_comp,eq,← image_comp]
  exact hz

lemma birthExchange (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : interchangeType.{u}) (hw : initialProduct A W w)
    (p : Presentation (bottom A) W w (ks ++ [k]) X j)
    {r : ℕ} {b : Wall 0 r → X.X} (t : Attachment X Y b)
    (away : Disjoint (j '' bottom A) (range b))
    (fixed : Disjoint ((t.old ∘ j) '' bottom A) t.rounding.zone) :
    Realizes (A := A) (W := W) (X := Y) w (t.old ∘ j) (ks ++ [0,k]) := by
  have hr : r = d+1 := by have := t.foot.1; omega
  subst r
  have no (z : Wall 0 (d+1)) : False := by
    have h := z.1.property
    rw [Subsingleton.elim z.1.val 0,norm_zero] at h
    exact zero_ne_one h
  obtain ⟨L,C,l,q,a,⟨prev⟩,hl,compare⟩ := lastStep ha hc ho hw p ks rfl
  obtain ⟨D⟩ := (fromCob C).collars
  obtain ⟨N,H,_,f,g,h,pair,rev,_⟩ := ho (C := C) D a (birth L) (by
    apply disjoint_left.mpr; rintro _ _ ⟨z,_⟩; exact no z)
  obtain ⟨M,E,s,b',v,hs,_,_,rfl,_,_⟩ := pair
  obtain ⟨e,he,ne⟩ := compare E s
  let φ := asHomeo (X := E.W) (Y := X) he
  obtain ⟨u,hu,au,zu⟩ := transferLast s hs hl φ he ne t away fixed
  have eq : E.outgoing.map ∘ b'.a = φ.symm ∘ b := funext fun z => (no z).elim
  obtain ⟨r,hr,ar,zr⟩ : ∃ r : Attachment E.W Y (E.outgoing.map ∘ b'.a),
      r.old = t.old ∘ e ∧ Disjoint (range E.incoming.map) (range (E.outgoing.map ∘ b'.a)) ∧
      Disjoint (r.old '' range E.incoming.map) r.rounding.zone := by
    rw [eq]; exact ⟨u,hu,au,zu⟩
  obtain ⟨m,hm,V,hv,sub,em⟩ := hc E v.glue r ar (zone E v) zr
  obtain ⟨front⟩ := pairAppend rev prev hl
  have cont := s.glue.oldEmb.continuous.comp (markingContinuous hw prev)
  have n := nearOpen cont hv (by
    intro x
    apply sub
    rw [← hs,range_comp,← hl]
    exact ⟨_,⟨(x,0),rfl,rfl⟩,rfl⟩) em
  rw [hr] at n
  obtain ⟨δ,hδ,eqδ⟩ := n.trans (ne.map t.old)
  exact ⟨_,δ,hδ,eqδ,⟨front.rename m hm⟩⟩

section Movement
open AttachTransport Surgery.CollarLift
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

/-- A common small translation in the two disk charts suffices. -/
private theorem pickOffset (e : Framing L 1 d) {U : Set L.X} (hu : IsOpen U) (hd : Dense U)
    {V' : Set (Disk d)} (hv : IsOpen V') (hne : V'.Nonempty)
    (hsmall : ∀ z ∈ V', ‖z.val‖ < 1) :
    ∃ z ∈ V', ∀ v, e.a (v,z) ∈ U := by
  let : Finite (HandleData.Sphere 1) := by
    let f : HandleData.Sphere 1 → Bool := fun v => decide (v.val 0 = 1)
    apply Finite.of_injective f
    intro v w he
    have h (x : HandleData.Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
      rw [← abs_eq (by norm_num : (0:ℝ) ≤ 1)]
      simpa [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs] using x.property
    apply Subtype.ext
    apply PiLp.ext
    intro i
    rw [Subsingleton.elim i 0]
    simp only [f,decide_eq_decide] at he
    rcases h v with a|a <;> rcases h w with b|b <;> simp_all
  let : DiscreteTopology (HandleData.Sphere 1) := Finite.instDiscreteTopology
  suffices ∀ S : Set (HandleData.Sphere 1), S.Finite → ∃ z ∈ V', ∀ v ∈ S, e.a (v,z) ∈ U by
    obtain ⟨z,hz,h⟩ := this _ finite_univ
    exact ⟨z,hz,fun v => h v (mem_univ _)⟩
  intro S hS
  induction S, hS using Set.Finite.induction_on generalizing V' with
  | empty => exact ⟨hne.choose,hne.choose_spec,by simp⟩
  | @insert v S _ _ ih =>
    have ho : IsOpen (({v} : Set (HandleData.Sphere 1)) ×ˢ V') := (isOpen_discrete _).prod hv
    obtain ⟨T,hT,he⟩ := e.emb.isInducing.image_eq_isOpen_inter_range ho
    obtain ⟨w,hw⟩ := hne
    have ht := (he ▸ (mem_image_of_mem e.a (show (v,w) ∈ ({v} : Set (HandleData.Sphere 1)) ×ˢ V' from
      ⟨rfl,hw⟩)) : e.a (v,w) ∈ T ∩ range e.a)
    obtain ⟨x,⟨hx,⟨p,hp,rfl⟩⟩,hxu⟩ := hd.inter_open_nonempty _
      (hT.inter (Quadratic.openImage e)) ⟨e.a (v,w),ht.1,⟨(v,w),hsmall w hw,rfl⟩⟩
    obtain ⟨y,⟨hy,hy'⟩,ey⟩ := (show e.a p ∈ e.a '' (({v} : Set (HandleData.Sphere 1)) ×ˢ V') from
      he.symm ▸ (show e.a p ∈ T ∩ range e.a from ⟨hx,mem_range_self _⟩))
    have ep := e.emb.injective ey
    subst p
    have ev : y.1 = v := hy
    let W := (fun z => e.a (v,z)) ⁻¹' U
    have hw' : IsOpen W := hu.preimage (e.emb.continuous.comp (continuous_const.prodMk continuous_id))
    have hwy : y.2 ∈ W := by change e.a (v,y.2) ∈ U; rw [← ev]; exact hxu
    obtain ⟨z,⟨hz,hz'⟩,h⟩ := ih (hv.inter hw') ⟨y.2,hy',hwy⟩ (fun a ha => hsmall a ha.1)
    exact ⟨z,hz,fun u hu' => by rcases hu' with rfl|hu'; exact hz'; exact h u hu'⟩

private def shift (z : Disk d) (t : unitInterval) (p : Wall 1 d) : Wall 1 d :=
  (p.1,⟨(1 - t.val * ‖z.val‖) • p.2.val + t.val • z.val, by
    have h := (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans z.property
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg t.property.1]
    nlinarith [mul_le_mul_of_nonneg_left p.2.property (sub_nonneg.mpr h)]⟩)

private theorem shiftPath (e : Framing L 1 d) (z : Disk d) (hz : ‖z.val‖ < 1) :
    ∃ b : unitInterval → Framing L 1 d, Isotopy b ∧ b 0 = e ∧
      ∀ t, (b t).a = e.a ∘ shift z t := by
  have pos (t : unitInterval) : 0 < 1 - t.val * ‖z.val‖ :=
    sub_pos.mpr ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt hz)
  have emb (t : unitInterval) : IsEmbedding (shift z t) := by
    have hc : Continuous (shift z t) := by unfold shift; fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    intro p w he
    refine Prod.ext (by simpa only [shift] using congrArg Prod.fst he) (Subtype.ext ?_)
    exact smul_right_injective _ (pos t).ne' (add_right_cancel
      (congrArg (fun y : Wall 1 d => y.2.val) he :
        (1-t.val*‖z.val‖) • p.2.val + t.val • z.val =
        (1-t.val*‖z.val‖) • w.2.val + t.val • z.val))
  let b : unitInterval → Framing L 1 d := fun t =>
    { dim := e.dim
      a := e.a ∘ shift z t
      emb := e.emb.comp (emb t)
      smooth := by
        intro p n s g x _
        refine Iff.trans ?_ (e.smooth _ n s (shift z t ∘ g) x rfl)
        constructor
        · rintro ⟨U,ho,hx,G,hG,eg⟩
          refine ⟨U,ho,hx,fun y => ((G y).1,(1-t.val*‖z.val‖) • (G y).2 + t.val • z.val),
            hG.fst.prodMk (((contDiffOn_const (c := 1-t.val*‖z.val‖)).smul hG.snd).add contDiffOn_const),?_⟩
          filter_upwards [eg] with y hy
          rw [hy]; rfl
        · rintro ⟨U,ho,hx,G,hG,eg⟩
          refine ⟨U,ho,hx,fun y => ((G y).1,(1-t.val*‖z.val‖)⁻¹ • ((G y).2 - t.val • z.val)),
            hG.fst.prodMk ((contDiffOn_const (c := (1-t.val*‖z.val‖)⁻¹)).smul (hG.snd.sub (contDiffOn_const (c := t.val • z.val)))),?_⟩
          filter_upwards [eg] with y hy
          rw [hy]
          simp only [Function.comp_apply,shift,add_sub_cancel_right,inv_smul_smul₀ (pos t).ne'] }
  refine ⟨b,?_,?_,fun _ => rfl⟩
  · intro n s g x h
    apply (e.smooth _ n s (fun y => shift z (g y).1 (g y).2) x rfl).mp
    obtain ⟨U,ho,hx,G,hG,eg⟩ := h
    refine ⟨U,ho,hx,fun y => ((G y).2.1,(1-(G y).1*‖z.val‖) • (G y).2.2 + (G y).1 • z.val),
      hG.snd.fst.prodMk (((contDiffOn_const.sub (hG.fst.mul contDiffOn_const)).smul
        hG.snd.snd).add (hG.fst.smul contDiffOn_const)),?_⟩
    filter_upwards [eg] with y hy
    rw [hy]; rfl
  · have eq : (b 0).a = e.a := by
      funext p
      exact congrArg e.a (show shift z 0 p = p from Prod.ext rfl (Subtype.ext (by simp [shift])))
    exact (show ∀ c : Framing L 1 d, c.a = e.a → c = e by
      cases e; rintro ⟨_,_,_,_⟩ h; cases h; rfl) _ eq

variable {C : Cobordism A L}

def Moves (C : Cobordism A L) (a b : Framing L k q) : Prop :=
  ∃ e : C.W.X ≃ₜ C.W.X, IsDiffeomorphism C.W.smooth C.W.smooth e ∧
    (∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn e id U) ∧
    ∀ p, e (C.outgoing.map (a.a p)) = C.outgoing.map (b.a p)

lemma Moves.symm {a b : Framing L k q} (h : Moves C a b) : Moves C b a := by
  obtain ⟨e,he,⟨U,hu,sub,r⟩,m⟩ := h
  refine ⟨e.symm,⟨DGlue.smoothOfMatches e.symm.continuous
    (inverseMatches (X := C.W) (Y := C.W) e he),e,he.1,e.apply_symm_apply,e.symm_apply_apply⟩,
    ⟨U,hu,sub,?_⟩,?_⟩
  · intro x hx
    exact (e.symm_apply_eq).mpr (r hx).symm
  intro p
  exact (e.symm_apply_eq).mpr (m p).symm

lemma Moves.trans {a b c : Framing L k q} (h : Moves C a b) (h' : Moves C b c) :
    Moves C a c := by
  obtain ⟨e,he,⟨U,hu,sub,r⟩,m⟩ := h
  obtain ⟨g,hg,⟨V,hv,sub',r'⟩,m'⟩ := h'
  refine ⟨e.trans g,diffeoComp (W := C.W) (X := C.W) (Y := C.W) (g := e) (h := g) he hg,
    ⟨U ∩ V,hu.inter hv,subset_inter sub sub',?_⟩,?_⟩
  · intro x hx
    exact (congrArg g (r hx.1)).trans (r' hx.2)
  intro p
  exact (congrArg g (m p)).trans (m' p)

lemma liftEnd (C : Cobordism A L) {H : unitInterval × L.X → L.X}
    (hH : IsAmbientIsotopy L.smooth H) :
    ∃ e : C.W.X ≃ₜ C.W.X, IsDiffeomorphism C.W.smooth C.W.smooth e ∧
      (∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn e id U) ∧
      ∀ x, e (C.outgoing.map x) = C.outgoing.map (H (1,x)) := by
  obtain ⟨l,r,_,_,hd⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  let c : Collared C := ⟨l,r⟩
  let := C.compact
  obtain ⟨F,χ,b,δ,hχ,hδ,_,hr,h1,h0,hj,hout,_⟩ := lift c hH
  obtain ⟨E,hE,hp⟩ := lift_homeo c.right.product hH hχ F hj
    (off_collar c hH hr h0 hj hout)
  refine ⟨E,(smooth_equiv hp).1,⟨range l.j,l.product.1.isOpen_range,?_,?_⟩,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_,l.base x⟩
  · intro x hx
    rw [hE]; exact hout x (disjoint_left.mp hd hx)
  intro x
  have t := hj x ⟨0,le_rfl,c.right.pos⟩
  rw [c.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,c.right.base] at t
  rw [hE]; exact t

lemma pathMoves (C : Cobordism A L) {b : unitInterval → Framing L k q} (h : Isotopy b) :
    Moves C (b 0) (b 1) := by
  obtain ⟨H,_,hh,_,_,_,m⟩ := Surgery.extendAttachment b h univ isOpen_univ
    (fun _ _ => mem_univ _)
  obtain ⟨e,he,r,e'⟩ := liftEnd C hh
  exact ⟨e,he,r,fun p => (e' _).trans (congrArg C.outgoing.map (m 1 p))⟩

lemma shrinkAway (sh : Reorder.shrinkType.{u}) (C : Cobordism A L)
    (a : Framing L k q) {U : Set L.X} (hu : IsOpen U) (ha : attaching a ⊆ U) :
    ∃ b, Moves C a b ∧ range b.a ⊆ U := by
  obtain ⟨r,hr,⟨b,hb,h0,ht⟩,h⟩ := sh a U hu ha
  refine ⟨b 1,h0 ▸ pathMoves C hb,?_⟩
  rintro _ ⟨p,rfl⟩
  obtain ⟨y,hy,eq⟩ := ht 1 p
  rw [eq]
  apply h
  change ‖y.val‖ ≤ r
  simp only [hy,show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,zero_add,
    norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
  exact mul_le_of_le_one_right hr.1.le p.2.property

lemma displace (mv : moveType.{u}) (sh : Reorder.shrinkType.{u}) (hd : 1 ≤ d)
    (C : Cobordism A L) (a : Framing L q k) (hk : 0 < k) (b : Framing L 1 d) :
    ∃ c, Moves C b c ∧ Disjoint (range c.a) (attaching a) := by
  let := L.smooth.topologicalManifold.hausdorff
  have ho : IsOpen (attaching a)ᶜ := by
    rw [isOpen_compl_iff]
    have hs : IsClosed (attachingSphere q k) :=
      isClosed_eq (f := fun p : Wall q k => p.2.val) (by fun_prop) continuous_const
    exact (hs.isCompact.image a.emb.continuous).isClosed
  have dense : Dense (attaching a)ᶜ := by
    intro x
    rw [mem_closure_iff]
    intro U hu hx
    obtain ⟨y,hy,hn,_⟩ := mv (L := L) hd {attaching a} (finite_singleton _)
      (by rintro z (rfl : z = attaching a); exact ⟨k,q,a,hk,rfl⟩) U hu x hx
    rw [sUnion_singleton] at hn
    exact ⟨y,hy,hn⟩
  obtain ⟨z,hz,hgood⟩ := pickOffset b ho dense
    (V' := {v | ‖v.val‖ < 1}) (isOpen_lt (by fun_prop) continuous_const)
    ⟨⟨0,by simp⟩,by change ‖(0 : V d)‖ < 1; simp⟩ (fun _ h => h)
  obtain ⟨c,hc,h0,ht⟩ := shiftPath b z hz
  have good : attaching (c 1) ⊆ (attaching a)ᶜ := by
    rintro _ ⟨p,hp,rfl⟩
    change p.2.val = 0 at hp
    have eq : shift z 1 p = (p.1,z) := Prod.ext rfl (Subtype.ext (by simp [shift,hp]))
    rw [ht,Function.comp_apply,eq]
    exact hgood _
  obtain ⟨e,he,sub⟩ := shrinkAway sh C (c 1) ho good
  have h := pathMoves C hc
  rw [h0] at h
  exact ⟨e,h.trans he,disjoint_left.mpr fun _ hx => sub hx⟩

lemma pullFoot (C : Cobordism A L) {a a' : Framing L k q} (h : Moves C a a')
    (c : Framing L 1 d) (hd : Disjoint (range c.a) (range a'.a)) :
    ∃ b, Moves C c b ∧ Disjoint (range b.a) (range a.a) := by
  obtain ⟨e,he,⟨U,hu,hU,fix⟩,m⟩ := h
  let u := e.symm ∘ C.outgoing.map ∘ c.a
  have hu' : framed C.W u := by
    refine ⟨c.dim,?_,e.symm.isEmbedding.comp ((faceEmb C.outgoing).comp c.emb),?_⟩
    · rintro _ ⟨p,rfl⟩
      exact (pullsBoundary (X := C.W) (Y := C.W) e _).mpr (C.outgoing.incl _).property
    intro z n s g x hx
    exact (c.smooth z n s g x hx).trans
      ((Surgery.TraceCharts.Prepared.paramPlots (faceParam C.outgoing) (faceEmb C.outgoing)
        (c.a ∘ g) x).trans (inverseMatches (X := C.W) (Y := C.W) e he _ n s
          (C.outgoing.map ∘ c.a ∘ g) x rfl))
  have away : Disjoint (range C.incoming.map) (range u) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨p,rfl⟩
    have eq : e (u p) = u p := fix (hU hx)
    exact disjoint_left.mp (sepMaps C) hx ⟨c.a p,(e.apply_symm_apply _).symm.trans eq⟩
  obtain ⟨b,hb⟩ := (fromCob C).factor hu' away
  have eb (p) : e (C.outgoing.map (b.a p)) = C.outgoing.map (c.a p) :=
    (congrArg e (congrFun hb p)).trans (e.apply_symm_apply _)
  have t : Moves C b c := ⟨e,he,⟨U,hu,hU,fix⟩,eb⟩
  refine ⟨b,t.symm,disjoint_left.mpr ?_⟩
  rintro _ ⟨p,rfl⟩ ⟨z,eq⟩
  have r := m z
  rw [eq,eb] at r
  exact disjoint_left.mp hd (mem_range_self p) ⟨z,(faceEmb C.outgoing).injective r.symm⟩

/-- Push the later feet outside a whole earlier free face. The inverse
of the extension of a contraction clears the entire face at once. -/
theorem clear (mv : moveType.{u}) (sh : Reorder.shrinkType.{u}) (hd : 1 ≤ d)
    (C : Cobordism A L) (a : Framing L q k) (hk : 0 < k) (b : Framing L 1 d) :
    ∃ c, Moves C b c ∧ Disjoint (range c.a) (range a.a) := by
  obtain ⟨c,hc,dis⟩ := displace mv sh hd C a hk b
  let := L.smooth.topologicalManifold.hausdorff
  have ho := (isCompact_range c.emb.continuous).isClosed.isOpen_compl
  obtain ⟨a',ha,sub⟩ := shrinkAway sh C a ho (fun _ hx hy => disjoint_left.mp dis hy hx)
  obtain ⟨v,hv,r⟩ := pullFoot C ha c (disjoint_right.mpr fun _ hx => sub hx)
  exact ⟨v,hc.trans hv,r⟩
end Movement

/-- A local comparison problem with a fixed first attachment. The forbidden
region is contained in one thickened belt chart, which may be empty. -/
def LocalPairAt (C : Cobordism A L) (a : Framing L k q) : Prop :=
    ∃ (M : Closed.{u} d) (E : Cobordism A M) (s : Step C.outgoing E.outgoing a)
      (z : Framing M q k), s.glue.old ∘ C.incoming.map = E.incoming.map ∧
      ∀ b : Framing M 1 d, Disjoint (range b.a) (range z.a) →
        ∃ (Z : Body.{u} (d+1)) (v : Attachment E.W Z (E.outgoing.map ∘ b.a)),
          Disjoint (v.old '' range E.incoming.map) v.rounding.zone ∧
          ∃ f U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn f (v.old ∘ s.glue.old) U ∧
            Nonempty (Presentation (range C.incoming.map) C.W id [1,k] Z f)

def LocalPairs (A : Closed.{u} d) : Prop :=
  ∀ {L : Closed.{u} d} (C : Cobordism A L) {k q : ℕ} (a : Framing L k q), 2 ≤ k → LocalPairAt C a

lemma concatenateMarked {I : Type u} {base : Set I} {i : I → W.X} {l : I → X.X}
    {S : Set X.X} {rs : List ℕ} {j : X.X → Y.X}
    (p : Presentation base W i ks X l) (hl : l '' base = S)
    (t : Presentation S X id rs Y j) :
    Nonempty (Presentation base W i (ks ++ rs) Y (j ∘ l)) := by
  induction t with
  | start => rw [List.append_nil]; exact ⟨p⟩
  | rename _ e he ih => exact ih.elim fun r => ⟨r.rename e he⟩
  | collar _ s away ih =>
    exact ih.elim fun r => ⟨r.collar s (by rw [image_comp,hl]; exact away)⟩
  | attach _ s away fixed ih =>
    rw [← List.append_assoc]
    exact ih.elim fun r => ⟨r.attach s (by rw [image_comp,hl]; exact away)
      (by rw [← Function.comp_assoc,image_comp,hl]; exact fixed)⟩

lemma moveBack {E : Cobordism A M} {b c : Framing M 1 d}
    (h : Moves E b c) (v : Attachment E.W Y (E.outgoing.map ∘ c.a))
    (hz : Disjoint (v.old '' range E.incoming.map) v.rounding.zone) :
    ∃ t : Attachment E.W Y (E.outgoing.map ∘ b.a),
      Disjoint (t.old '' range E.incoming.map) t.rounding.zone ∧
      ∃ U, IsOpen U ∧ range E.incoming.map ⊆ U ∧ EqOn t.old v.old U := by
  obtain ⟨e,he,⟨U,hu,sub,eq⟩,m⟩ := h
  obtain ⟨t,ht,zt⟩ := pullAttachment (X := E.W) (Y := E.W) e he v
  have e' : e.symm ∘ E.outgoing.map ∘ c.a = E.outgoing.map ∘ b.a :=
    funext fun p => e.symm_apply_eq.mpr (m p).symm
  have r : EqOn t.old v.old U := by
    rw [ht]; exact fun _ hx => congrArg v.old (eq hx)
  have h' : Disjoint (t.old '' range E.incoming.map) t.rounding.zone := by
    rw [(r.mono sub).image_eq,zt]; exact hz
  rw [← e']
  exact ⟨t,h',U,hu,sub,r⟩

lemma oneExchange (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : interchangeType.{u}) (mv : moveType.{u}) (sh : Reorder.shrinkType.{u})
    (hd : 1 ≤ d) (localPairs : LocalPairs A)
    (hw : initialProduct A W w) (hk : 2 ≤ k)
    (p : Presentation (bottom A) W w (ks ++ [k]) X j)
    {r : ℕ} {b : Wall 1 r → X.X} (t : Attachment X Y b)
    (away : Disjoint (j '' bottom A) (range b))
    (fixed : Disjoint ((t.old ∘ j) '' bottom A) t.rounding.zone) :
    Realizes (A := A) (W := W) (X := Y) w (t.old ∘ j) (ks ++ [1,k]) := by
  have hr : r = d := by have := t.foot.1; omega
  subst r
  obtain ⟨L,C,l,q,a,⟨prev⟩,hl,compare⟩ := lastStep ha hc ho hw p ks rfl
  obtain ⟨M,E,s,z,hs,swap⟩ := localPairs C a hk
  obtain ⟨e,he,ne⟩ := compare E s
  let φ := asHomeo (X := E.W) (Y := X) he
  obtain ⟨u,hu,au,zu⟩ := transferLast s hs hl φ he ne t away fixed
  obtain ⟨b',eb⟩ := (fromCob E).factor u.foot au
  obtain ⟨c,hm,dis⟩ := clear mv sh hd E z (by omega) b'
  obtain ⟨Z,v,hv,f,T,hT,hsubT,eqT,⟨rev⟩⟩ := swap c dis
  obtain ⟨v',hv',U,hU,sub,eq⟩ := moveBack hm v hv
  obtain ⟨r,hr,ar,zr⟩ : ∃ r : Attachment E.W Y (E.outgoing.map ∘ b'.a),
      r.old = t.old ∘ e ∧ Disjoint (range E.incoming.map) (range (E.outgoing.map ∘ b'.a)) ∧
      Disjoint (r.old '' range E.incoming.map) r.rounding.zone := by
    change E.outgoing.map ∘ b'.a = φ.symm ∘ b at eb
    rw [eb]; exact ⟨u,hu,au,zu⟩
  obtain ⟨m,hdm,V,hV,sub',em⟩ := hc E v' r ar hv' zr
  have cont := s.glue.oldEmb.continuous.comp (markingContinuous hw prev)
  have hsub (x) : (s.glue.old ∘ l) (x,0) ∈ range E.incoming.map := by
    rw [← hs,range_comp,← hl]
    exact ⟨_,⟨(x,0),rfl,rfl⟩,rfl⟩
  have cmp : EqOn (m ∘ v.old) r.old (U ∩ V) := fun _ hx =>
    (congrArg m (eq hx.1).symm).trans (em hx.2)
  have n := nearOpen cont (hU.inter hV) (fun x => ⟨sub (hsub x),sub' (hsub x)⟩) cmp
  rw [hr] at n
  have init := nearOpen (markingContinuous hw prev) hT (by
    intro x; apply hsubT; rw [← hl]; exact ⟨(x,0),rfl,rfl⟩) eqT
  obtain ⟨δ,hδ,eqδ⟩ := (init.map m).trans (n.trans (ne.map t.old))
  obtain ⟨front⟩ := concatenateMarked prev hl rev
  exact ⟨_,δ,hδ,eqδ,⟨front.rename m hdm⟩⟩

theorem finalExchange (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : interchangeType.{u}) (mv : moveType.{u}) (sh : Reorder.shrinkType.{u})
    (hd : 1 ≤ d) (localPairs : LocalPairs A) : FinalExchange A := by
  intro W X w j xs k i hi hk hw p
  generalize he : xs ++ [k,i] = ks at p
  induction p with
  | start => simp at he
  | rename _ f hf ih =>
    obtain ⟨l,δ,hδ,e,⟨r⟩⟩ := ih he
    exact ⟨_,δ,hδ,fun _ a => congrArg f (e a),⟨r.rename f hf⟩⟩
  | collar _ step away ih =>
    obtain ⟨l,δ,hδ,e,⟨r⟩⟩ := ih he
    rw [← (e.mono (stripBottom hδ)).image_eq] at away
    exact ⟨_,δ,hδ,fun _ a => congrArg step.old (e a),⟨r.collar step away⟩⟩
  | @attach ys X j Y m q prev a t away fixed _ =>
    rw [show xs ++ [k,i] = (xs ++ [k]) ++ [i] by simp] at he
    obtain ⟨eq,em⟩ := List.append_inj' he rfl
    subst ys
    have : i = m := List.singleton_inj.mp em
    subst m
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact birthExchange ha hc ho hw prev t away fixed
    · exact oneExchange ha hc ho mv sh hd localPairs hw hk prev t away fixed

theorem sortWithLocalPairs (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : Contracts.disjointOrdersType.{u}) (mv : moveType.{u}) (sh : Reorder.shrinkType.{u})
    {C : Cobordism A B} (D : Collared C) (ks : List ℕ) (hd : 1 ≤ d)
    (p : relativePresentation D ks) (h : LocalPairs A) : relativePresentation D (low ks) :=
  chronological (finalExchange ha hc ho mv sh hd h) D ks p

section Exterior
variable {C : Cobordism A L} {E : Cobordism A M} {a : Framing L k q}

def freeFraming (s : Step C.outgoing E.outgoing a) : Framing M q k :=
  ⟨(Nat.add_comm _ _).trans a.dim,s.endMap.insert,s.endMap.inserted,s.endMap.insertSmooth⟩

/-- The exterior of a marked Step suffices, even if its identification
through the interior of the new face is not smooth across the seam. -/
lemma exterior (s : Step C.outgoing E.outgoing a) (b : Framing M 1 d)
    (h : Disjoint (range b.a) (range s.endMap.insert)) :
    ∃ c : Framing L 1 d, Disjoint (range a.a) (range c.a) ∧
      E.outgoing.map ∘ b.a = s.glue.old ∘ C.outgoing.map ∘ c.a := by
  have lift (p) : ∃ x, s.endMap.keep x = b.a p := by
    obtain ⟨x,hx⟩ := s.endMap.quotientMap.surjective (b.a p)
    cases x with
    | inl x => exact ⟨x,hx⟩
    | inr x => exact False.elim (disjoint_left.mp h (mem_range_self p) ⟨x,hx⟩)
  choose f hf using lift
  have eq : s.endMap.keep ∘ f = b.a := funext hf
  have eb : IsEmbedding (s.endMap.keep ∘ f) := eq.symm ▸ b.emb
  have ef : IsEmbedding f := .of_comp
    (s.endMap.kept.isInducing.continuous_iff.mpr eb.continuous) s.endMap.kept.continuous eb
  have smooth (z) : matchesAt (wallPlots 1 d) (charts L.smooth) (Subtype.val ∘ f) z := by
    intro n U g x hx
    have t := s.endMap.keepSmooth _ n U (f ∘ g) x rfl
    rw [← Function.comp_assoc,eq] at t
    exact (b.smooth z n U g x hx).trans t.symm
  refine ⟨⟨b.dim,_,IsEmbedding.subtypeVal.comp ef,smooth⟩,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨w,rfl⟩ ⟨p,hp⟩
    change (f p).val = a.a w at hp
    have hw : ‖w.2.val‖ = 1 := le_antisymm w.2.property
      (le_of_not_gt fun lt => (f p).property ⟨w,lt,hp.symm⟩)
    let z : Rim k q := (w.1,⟨w.2.val,hw⟩)
    have m := (s.endMap.meet (f p) (rim z.swap)).mpr ⟨z,hp,rfl⟩
    exact disjoint_left.mp h (mem_range_self p) ⟨_,m.symm.trans (hf p)⟩
  funext p
  exact (congrArg E.outgoing.map (hf p).symm).trans (s.oldEnd (f p))

theorem moveToExterior (mv : moveType.{u}) (sh : Reorder.shrinkType.{u}) (hd : 1 ≤ d)
    (s : Step C.outgoing E.outgoing a) (hk : 0 < k) (b : Framing M 1 d) :
    ∃ (b' : Framing M 1 d) (c : Framing L 1 d), Moves E b b' ∧
      Disjoint (range a.a) (range c.a) ∧
      E.outgoing.map ∘ b'.a = s.glue.old ∘ C.outgoing.map ∘ c.a := by
  obtain ⟨b',h,dis⟩ := clear mv sh hd E (freeFraming s) hk b
  obtain ⟨c,hc,eq⟩ := exterior s b' dis
  exact ⟨b',c,h,hc,eq⟩

lemma capExterior {a : Framing L k 0} (s : Step C.outgoing E.outgoing a) (b : Framing M 1 d) :
    ∃ c : Framing L 1 d, Disjoint (range a.a) (range c.a) ∧
      E.outgoing.map ∘ b.a = s.glue.old ∘ C.outgoing.map ∘ c.a := by
  apply exterior s b
  apply disjoint_left.mpr
  rintro _ _ ⟨p,rfl⟩
  have hp := p.1.property
  rw [Subsingleton.elim p.1.val 0,norm_zero] at hp
  exact zero_ne_one hp
end Exterior

section Cap
open BoundaryOrientationData ModelData

lemma componentFace (W : Body.{u} (d+1)) [CompactSpace (boundary W.smooth)]
    (U : Set (boundary W.smooth)) (hu : IsClopen U) :
    ∃ (L : Closed.{u} d) (F : Face W L), range F.incl = U := by
  obtain ⟨B,hB,_⟩ := DCollar.full W
  obtain ⟨R,_,hr,hi⟩ := exists_openSubset_smoothManifold B U hu.2
  have hm (z) : matchesAt (charts R) (charts B) Subtype.val z := by
    intro n s f x _
    refine ⟨DGlue.smoothPlots hi,fun h => ?_⟩
    obtain ⟨c,hc,hx⟩ := B.smoothStructure.property.1.1 (f x).val
    let v := c.subtypeRestr (s := ⟨U,hu.2⟩) ⟨f x⟩
    have hv : v ∈ R.smoothStructure.val := by
      rw [hr]
      exact subset_maximalExtension (openSubsetAtlas_isContDiffAtlas _ _ B.smoothStructure.property.1
        U hu.2) ⟨⟨f x⟩,c,hc,rfl⟩
    exact (DGlue.testChart R hv s f x (by simpa [v] using hx)).mpr
      ⟨IsInducing.subtypeVal.continuousAt_iff.mpr h.1,h.2 c hc hx⟩
  have he := DGlue.embeddingOfMatches IsEmbedding.subtypeVal hi hm
  let M : Closed.{u} d := ⟨⟨U,.euclidean,R⟩,
    isCompact_iff_compactSpace.mp hu.1.isCompact,intrinsicBoundary_euclidean R⟩
  have eq : range (Subtype.val : U → boundary W.smooth) = U := Subtype.range_val
  exact ⟨M,⟨Subtype.val,B,hB,he,eq.symm ▸ hu⟩,eq⟩

variable {C : Cobordism A L} {a : Framing L k 0}

lemma capClopen (C : Cobordism A L) (a : Framing L k 0) :
    IsClopen (range (C.outgoing.incl ∘ a.a)) := by
  have := L.closed.1
  have := C.outgoing.natural.topologicalManifold.hausdorff
  have h := paramEmb C.outgoing.embedding
  have c := continuous_iff_continuousAt.mpr fun x => (h.sm x).1
  have em := (c.isClosedEmbedding h.inj).isEmbedding
  have op : IsOpenEmbedding C.outgoing.incl := ⟨em,C.outgoing.components.2⟩
  have cl := (Surgery.endpoints.2.1 a).1
  rw [range_comp]
  exact ⟨(cl.1.isCompact.image c).isClosed,op.isOpenMap _ cl.2⟩

lemma capCompare (hc : compareGermType.{u}) (C : Cobordism A L) {a : Framing L k 0}
    (s : Attachment C.W X (C.outgoing.map ∘ a.a))
    (t : Attachment C.W Y (C.outgoing.map ∘ a.a)) :
    ∃ e : X.X ≃ₜ Y.X, IsDiffeomorphism X.smooth Y.smooth e ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧
        (∀ x ∉ range a.a, C.outgoing.map x ∈ U) ∧ EqOn (e ∘ s.old) t.old U := by
  let := A.closed.1
  let := L.closed.1
  have : CompactSpace (boundary C.W.smooth) := by
    rw [← isCompact_univ_iff,← C.cover]
    exact (isCompact_range (continuous_iff_continuousAt.mpr fun x =>
      (C.incoming.embedding.1 x).1)).union (isCompact_range
        (continuous_iff_continuousAt.mpr fun x => (C.outgoing.embedding.1 x).1))
  obtain ⟨P,F,ef⟩ := componentFace C.W _ (capClopen C a).compl
  obtain ⟨Q,G,eg⟩ := componentFace C.W _ (capClopen C a)
  let D : Cobordism P Q := ⟨C.W,C.compact,F,G,by rw [ef,eg]; exact disjoint_compl_left,
    by rw [ef,eg,compl_union_self]⟩
  have mem (x : boundary C.W.smooth) : x.val ∈ range D.incoming.map ↔
      x ∉ range (C.outgoing.incl ∘ a.a) := by
    change x.val ∈ range (Subtype.val ∘ F.incl) ↔ _
    rw [range_comp,ef]
    exact ⟨fun ⟨y,h,e⟩ => Subtype.ext e ▸ h,fun h => ⟨x,h,rfl⟩⟩
  have away : Disjoint (range D.incoming.map) (range (C.outgoing.map ∘ a.a)) := by
    apply disjoint_left.mpr
    rintro _ hx ⟨p,rfl⟩
    exact (mem (C.outgoing.incl (a.a p))).mp hx (mem_range_self p)
  have emptyZone {Z : Body.{u} (d+1)} (v : Attachment C.W Z (C.outgoing.map ∘ a.a)) :
      Disjoint (v.old '' range D.incoming.map) v.rounding.zone := by
    let := (Surgery.endpoints.2.1 a).2.2
    apply disjoint_left.mpr
    rintro _ _ ⟨p,_,_⟩
    exact isEmptyElim p.1
  obtain ⟨e,he,U,hu,sub,eq⟩ := hc D s t away (emptyZone s) (emptyZone t)
  refine ⟨asHomeo (X := X) (Y := Y) he,he,U,hu,?_,?_,eq⟩
  · rintro _ ⟨p,rfl⟩
    apply sub
    apply (mem (C.incoming.incl p)).mpr
    exact fun ⟨z,hz⟩ => disjoint_left.mp C.separate (mem_range_self p) ⟨_,hz⟩
  intro x hx
  apply sub
  apply (mem (C.outgoing.incl x)).mpr
  exact fun ⟨z,hz⟩ => hx ⟨z,C.outgoing.embedding.2.1 hz⟩

lemma pairId {E : Cobordism A M} {i r : ℕ} {a : Framing L k q} {b : Framing L i r}
    {f g h} (pair : PairOrder (C := C) (E := E) a b f g h) :
    Nonempty (Presentation (range C.incoming.map) C.W id [k,i] E.W f) := by
  obtain ⟨N,D,s,b',t,hs,ht,_,rfl,_,_⟩ := pair
  have p := Presentation.start (bottom := range C.incoming.map) C.W id
  have q := p.attach s.glue (by
    rw [image_id]; exact (sepMaps C).mono_right (range_comp_subset_range _ _))
    (by rw [Function.comp_id]; exact zone C s)
  have eq : (s.glue.old ∘ id) '' range C.incoming.map = range D.incoming.map := by
    rw [Function.comp_id,← range_comp,hs]
  exact ⟨q.attach t.glue (by
    rw [eq]; exact (sepMaps D).mono_right (range_comp_subset_range _ _))
    (by rw [image_comp,eq]; exact zone D t)⟩

/-- A sufficient geometric comparison for one fixed index. Only the
specified two disks need pointwise control on the outgoing boundary. -/
def CompareFeet (C : Cobordism A L) (a : Framing L k q) : Prop :=
  ∀ {M P : Closed.{u} d} (E : Cobordism A M) (J : Cobordism A P)
    (s : Step C.outgoing E.outgoing a) (t : Step C.outgoing J.outgoing a),
    s.glue.old ∘ C.incoming.map = E.incoming.map →
    t.glue.old ∘ C.incoming.map = J.incoming.map →
    ∀ c : Framing L 1 d, Disjoint (range a.a) (range c.a) →
    ∃ e : E.W.X ≃ₜ J.W.X, IsDiffeomorphism E.W.smooth J.W.smooth e ∧
      ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧
        (∀ p, e (s.glue.old (C.outgoing.map (c.a p))) =
          t.glue.old (C.outgoing.map (c.a p))) ∧ EqOn (e ∘ s.glue.old) t.glue.old U

theorem exteriorPair (ho : interchangeType.{u}) (C : Cobordism A L)
    (a : Framing L k q) (cmp : CompareFeet C a) : LocalPairAt C a := by
  obtain ⟨D⟩ := (fromCob C).collars
  obtain ⟨M,E,s,hs⟩ := stepExists ho C D a
  refine ⟨M,E,s,freeFraming s,hs,?_⟩
  intro b hb
  obtain ⟨c,dis,old⟩ := exterior s b hb
  obtain ⟨N,H,_,f,g,h,pair,rev,_⟩ := ho (C := C) D a c dis
  obtain ⟨P,J,t,c',v,ht,_,foot,rfl,_,_⟩ := pair
  obtain ⟨e,he,U,hu,sub,ext,eq⟩ := cmp E J s t hs ht c dis
  have eb : e.symm ∘ J.outgoing.map ∘ c'.a = E.outgoing.map ∘ b.a := by
    rw [foot,old]
    funext p
    exact e.symm_apply_eq.mpr (ext p).symm
  obtain ⟨u,eu,zu⟩ := pullAttachment (X := E.W) (Y := J.W) e he v.glue
  have base : e ∘ E.incoming.map = J.incoming.map := by
    rw [← hs,← ht]
    exact funext fun x => eq (sub (mem_range_self x))
  refine ⟨H.W,?_⟩
  rw [← eb]
  refine ⟨u,?_,_,U,hu,sub,?_,pairId rev⟩
  · rw [eu,zu,image_comp,← range_comp,base]
    exact zone J v
  intro x hx
  rw [eu]
  exact congrArg v.glue.old (eq hx).symm

theorem capPair (hc : compareGermType.{u}) (ho : interchangeType.{u})
    (C : Cobordism A L) (a : Framing L k 0) : LocalPairAt C a := by
  apply exteriorPair ho
  intro M P E J s t _ _ c dis
  obtain ⟨e,he,U,hu,sub,ext,eq⟩ := capCompare hc C s.glue t.glue
  exact ⟨e,he,U,hu,sub,fun p => eq (ext (c.a p) (disjoint_right.mp dis (mem_range_self p))),eq⟩
end Cap

def InteriorPairs (A : Closed.{u} d) : Prop :=
  ∀ {L : Closed.{u} d} (C : Cobordism A L) {k q : ℕ} (a : Framing L k q),
    2 ≤ k → 0 < q → LocalPairAt C a

theorem localOfInterior (hc : compareGermType.{u}) (ho : interchangeType.{u})
    (h : InteriorPairs A) : LocalPairs A := by
  intro L C k q a hk
  cases q with
  | zero => exact capPair hc ho C a
  | succ q => exact h C a hk (Nat.succ_pos _)

/-- On a one-dimensional level every handle of index at least two is a cap. -/
theorem sortDimensionOne (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (ho : Contracts.disjointOrdersType.{u}) (mv : moveType.{u}) (sh : Reorder.shrinkType.{u})
    {A B : Closed.{u} 1} {C : Cobordism A B} (D : Collared C) (ks : List ℕ)
    (p : relativePresentation D ks) : relativePresentation D (low ks) := by
  apply sortWithLocalPairs ha hc ho mv sh D ks le_rfl p
  apply localOfInterior hc ho
  intro L C k q a hk hq
  have := a.dim
  omega

section LocalSwap
open Patchwork

/-- Both disks outside the enlarged free face pull back off the whole
footprint P. The equality retains their framing point by point. -/
lemma pullDisjoint {C : Cobordism A L} {E : Cobordism A M} {a : Framing L k q}
    (s : Step C.outgoing E.outgoing a) (z : Framing M q k) (P : Set L.X)
    (hi : range s.endMap.insert ⊆ range z.a)
    (ho : ∀ x : complement a, x.val ∈ P → s.endMap.keep x ∈ range z.a)
    (b : Framing M 1 d) (hb : Disjoint (range b.a) (range z.a)) :
    ∃ c : Framing L 1 d, Disjoint P (range c.a) ∧
      E.outgoing.map ∘ b.a = s.glue.old ∘ C.outgoing.map ∘ c.a := by
  obtain ⟨c,hc,eq⟩ := exterior s b (hb.mono_right hi)
  refine ⟨c,disjoint_left.mpr ?_,eq⟩
  rintro _ hx ⟨p,rfl⟩
  have h : c.a p ∈ complement a := by
    rintro ⟨v,_,hv⟩
    exact disjoint_left.mp hc ⟨v,hv⟩ (mem_range_self p)
  let x : complement a := ⟨c.a p,h⟩
  have he : b.a p = s.endMap.keep x :=
    (faceEmb E.outgoing).injective ((congrFun eq p).trans (s.oldEnd x).symm)
  exact disjoint_left.mp hb (mem_range_self p) (he.symm ▸ ho x hx)

private lemma fixedImage {a : Wall k q → X.X} {s : Attachment X Y a}
    {I K : Set X.X} (hs : Local s K) (h : Disjoint I K) :
    Disjoint (s.old '' I) s.rounding.zone := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩
  exact hs.fixed (disjoint_left.mp h hx)

/-- Attach two disjoint local models in the same smooth union. The two
orders agree on the entire original body, including the protected set I. -/
theorem localSwap {i r : ℕ} {a : Wall k q → X.X} {b : Wall i r → X.X}
    {s : Attachment X Y a} {t : Attachment X W b} {I K H : Set X.X}
    [CompactSpace X.X] [CompactSpace Y.X] [CompactSpace W.X]
    (hs : Local s K) (ht : Local t H) (apart : Disjoint K H)
    (ik : Disjoint I K) (ih : Disjoint I H) :
    ∃ (Z : Body.{u} (d+1)) (v : Attachment Y Z (s.old ∘ b)),
      Disjoint (v.old '' (s.old '' I)) v.rounding.zone ∧
      Nonempty (Presentation I X id [i,k] Z (v.old ∘ s.old)) := by
  obtain ⟨Z,f,g,_,sq,hf,hg,_⟩ := Patchwork.build hs ht.ext apart
  obtain ⟨u,hu,eu,_⟩ := hs.transport ht.ext apart sq hf hg
  obtain ⟨v,hv,ev,_⟩ := ht.transport hs.ext apart.symm sq.flip hg hf
  refine ⟨Z,v,fixedImage hv (disjoint_image_of_injective s.oldEmb.injective ih),?_⟩
  have eq : v.old ∘ s.old = u.old ∘ t.old := by
    rw [ev,eu]
    exact funext sq.eq
  rw [eq]
  have p := Presentation.start (bottom := I) X id
  have p' := p.attach t (by rw [image_id]; exact ih.mono_right ht.sub)
    (by rw [Function.comp_id]; exact fixedImage ht ih)
  have du := disjoint_image_of_injective t.oldEmb.injective ik
  exact ⟨p'.attach u (by rw [Function.comp_id]; exact du.mono_right hu.sub)
    (by rw [image_comp,Function.comp_id]; exact fixedImage hu du)⟩

/-- Choose the earlier step before the later foot is known. Both traces
use one collar embedding, so disjoint level footprints give disjoint
supports in the body. -/
theorem interiorPairs (loc : localTraceType.{u}) (A : Closed.{u} d) : InteriorPairs A := by
  intro L C k q a hk hq
  obtain ⟨i,hi,_,install⟩ := loc C
  obtain ⟨M,E,s,z,P,K,hs,localS,ik,cp,_,subK,ins,keep⟩ :=
    install (by omega : 0 < k) hq a ∅ isCompact_empty (disjoint_empty _)
  refine ⟨M,E,s,z,hs,?_⟩
  intro b hb
  obtain ⟨c,dc,foot⟩ := pullDisjoint s z P ins keep b hb
  have hd : 0 < d := by have := a.dim; omega
  obtain ⟨N,J,t,_,Q,H,_,localT,ih,_,qp,subH,_,_⟩ :=
    install (by decide : 0 < 1) hd c P cp dc.symm
  have apart : Disjoint K H := by
    apply Disjoint.mono subK subH
    exact disjoint_image_of_injective hi.injective (disjoint_prod.mpr (Or.inl qp.symm))
  let := C.compact
  let := E.compact
  let := J.compact
  obtain ⟨Z,v,hv,p⟩ := localSwap localS localT apart ik ih
  refine ⟨Z,?_⟩
  rw [foot,← hs,range_comp]
  exact ⟨v,hv,_,univ,isOpen_univ,subset_univ _,eqOn_refl _ _,p⟩

end LocalSwap
end JointTopology.Reorder.Sort

namespace JointTopology.Reorder
universe u

/-- Stable chronological sorting of a relative handle presentation.
The exterior argument uses the kept part of a marked step directly. -/
theorem sortLow_conditional (ha : absorbGermType.{u}) (hc : compareGermType.{u})
    (loc : Sort.localTraceType.{u}) : sortLowType.{u} := by
  intro mv sh _pull d A B C D ks hd p
  exact Sort.sortWithLocalPairs ha hc disjointOrders mv sh D ks hd p
    (Sort.localOfInterior hc disjointOrders (Sort.interiorPairs loc A))

end JointTopology.Reorder

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«sortLow» : _root_.«JointTopology».«Reorder».«sortLowType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«sortLow_conditional».{manual_level0} (@_root_.«JointTopology».«Reorder».«absorbGerm».{manual_level0}) (@_root_.«JointTopology».«Reorder».«compareGerm».{manual_level0}) (@_root_.«JointTopology».«Reorder».«Sort».«localTrace».{manual_level0})
end
