import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DReorderInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAttachTransport
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderBatch
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderGerms
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DReorderInterchange
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1

noncomputable section
namespace JointTopology.Reorder.Grouping
open HandleData SurgeryData Set SmoothManifolds C3_1
universe u
variable {d : ℕ} {A B L : Closed.{u} d}

def emptyLayer (C : Cobordism A L) (k q : ℕ) (dim : k+q = d+1) :
    HandleLayer C.outgoing C.outgoing k q :=
  ⟨dim,C.W,C.outgoing,id,[],.start _ id
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩ rfl,id,.skip⟩

open C3_1.Time Surgery.TraceCharts OrientationProducts ModelData

/-- Realize the given initial product by a marked cobordism up to a change of coordinates. -/
theorem initial {W : Body.{u} (d+1)} {i : A.X × unitInterval → W.X}
    (hi : initialProduct A W i) :
    ∃ (C : Cobordism A A) (T : Cylinder C) (f : C.W.X → W.X),
      IsDiffeomorphism C.W.smooth W.smooth f ∧ f ∘ T.j = i := by
  obtain ⟨B,hf,hg⟩ := exists_boundaryless_euclidean_smoothManifold A.smooth A.closed.2
  obtain ⟨S,hc⟩ := covers_exists B
  have hd : IsDiffeomorphism A.smooth B id := ⟨hf,id,hg,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨E,he,_⟩ := OrientationProducts.identity_differential_equiv A.smooth B hf hg
  have hp : Param A.smooth B id := ⟨hf,Function.injective_id,fun x =>
    (MapClasses.smooth_tangent_invariants A.smooth B id hf x _ (he x)).2.1.mpr (E x).injective⟩
  obtain ⟨F,G,ef,eg,hs,hu⟩ := makeEnds (A := A) (B := A) (bulkBody S)
    (Time.slice 0) (Time.slice 1) (hp.comp (slice_param hc 0)) (hp.comp (slice_param hc 1))
    (fun _ _ e => zero_ne_one (congrArg Prod.snd e)) (Time.boundary_eq hc)
  have := A.closed.1
  let C : Cobordism A A := ⟨bulkBody S,inferInstanceAs (CompactSpace (A.X × unitInterval)),F,G,hs,hu⟩
  let P : ProductCylinder A := ⟨S,cylPlots hc hd,Time.boundary_eq hc,G,eg⟩
  let T : Cylinder C := ⟨id,P.initial,fun x => congrFun ef.symm x,congrArg range eg.symm⟩
  let e := (Equiv.ofBijective i ⟨hi.1.1.injective,hi.2⟩).toHomeomorphOfContinuousOpen
    hi.1.1.continuous hi.1.1.isOpenMap
  have hm : ∀ z, matchesAt (charts S) (charts W.smooth) i z :=
    fun z n s g x h => (P.product s g x).symm.trans (hi.1.2 z n s g x h)
  refine ⟨C,T,i,⟨DGlue.smoothOfMatches hi.1.1.continuous hm,e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩,rfl⟩
  intro z n s g x _
  have h := hm _ n s (e.symm ∘ g) x rfl
  have eq : i ∘ e.symm ∘ g = g := funext fun y => e.apply_symm_apply (g y)
  rw [eq] at h
  exact h.symm

section Split
variable {n : ℕ} {I : Type u} {base : Set I} {W Y : Body.{u} n}
    {i : I → W.X} {j : I → Y.X} {ks : List ℕ}

theorem split (p : Presentation base W i ks Y j) (l r : List ℕ) (h : ks = l ++ r) :
    ∃ (X : Body.{u} n) (a : I → X.X), Nonempty (Presentation base W i l X a) ∧
      Nonempty (Presentation base X a r Y j) := by
  induction p generalizing l r with
  | start =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    exact ⟨_,_,⟨.start _ _⟩,⟨.start _ _⟩⟩
  | rename _ f hf ih =>
    obtain ⟨X,a,b,⟨t⟩⟩ := ih l r h
    exact ⟨X,a,b,⟨t.rename f hf⟩⟩
  | collar _ s ha ih =>
    obtain ⟨X,a,b,⟨t⟩⟩ := ih l r h
    exact ⟨X,a,b,⟨t.collar s ha⟩⟩
  | attach prev s ha hz ih =>
    induction r using List.reverseRecOn with
    | nil =>
      rw [List.append_nil] at h
      subst l
      exact ⟨_,_,⟨prev.attach s ha hz⟩,⟨.start _ _⟩⟩
    | append_singleton r k _ =>
      rw [← List.append_assoc] at h
      have h₁ := List.append_inj_left' h rfl
      have h₂ := List.append_inj_right' h rfl
      simp only [List.cons.injEq,and_true] at h₂
      subst k
      obtain ⟨X,a,b,⟨t⟩⟩ := ih l r h₁
      exact ⟨X,a,b,⟨t.attach s ha hz⟩⟩

end Split

structure Prefix (A : Closed.{u} d) (z o : ℕ) where
  L : Closed.{u} d
  M : Closed.{u} d
  initial : Cobordism A A
  cylinder : Cylinder initial
  middle : Cobordism A L
  low : Cobordism A M
  births : HandleLayer initial.outgoing middle.outgoing 0 (d+1)
  ones : HandleLayer middle.outgoing low.outgoing 1 d
  zeros : births.marks.length = z
  count : ones.marks.length = o
  base₀ : births.old ∘ initial.incoming.map = middle.incoming.map
  base₁ : ones.old ∘ middle.incoming.map = low.incoming.map

variable {z o : ℕ}
def Prefix.mark (P : Prefix A z o) := P.ones.old ∘ P.births.old ∘ P.cylinder.j

def bottom (A : Closed.{u} d) : Set (A.X × unitInterval) := {p | p.2 = 0}

theorem Prefix.base (P : Prefix A z o) (a : A.X) :
    P.mark (a,0) = P.low.incoming.map a := by
  unfold mark
  simp only [Function.comp_apply,P.cylinder.base]
  rw [← P.base₁,← P.base₀]
  rfl

theorem Prefix.image (P : Prefix A z o) :
    P.mark '' bottom A = range P.low.incoming.map := by
  ext y
  constructor
  · rintro ⟨⟨a,t⟩,ht,rfl⟩
    change t = 0 at ht
    subst t
    exact ⟨a,(P.base a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨(a,0),rfl,P.base a⟩

def Realizes (P : Prefix A z o) {X : Body.{u} (d+1)} (a : A.X × unitInterval → X.X) : Prop :=
  ∃ f, IsDiffeomorphism P.low.W.smooth X.smooth f ∧
    ∃ δ : ℝ, 0 < δ ∧ EqOn (f ∘ P.mark) a {p | p.2.val ≤ δ}

/-- A change of the starting marking on the complement of a strip leaves all
the avoidance conditions of the later steps intact. -/
theorem replay {W X Y : Body.{u} (d+1)}
    {i : A.X × unitInterval → W.X} {j : A.X × unitInterval → X.X}
    {l : A.X × unitInterval → Y.X} {ks : List ℕ}
    (p : Presentation (bottom A) X j ks Y l)
    {f : W.X → X.X} (hf : IsDiffeomorphism W.smooth X.smooth f)
    {S : Set (A.X × unitInterval)} (hs : bottom A ⊆ S) (h : EqOn (f ∘ i) j S) :
    ∃ l', Nonempty (Presentation (bottom A) W i ks Y l') ∧ EqOn l' l S := by
  induction p with
  | start => exact ⟨_,⟨(.start _ _ : Presentation (bottom A) W i [] W i).rename f hf⟩,h⟩
  | rename _ g hg ih =>
    obtain ⟨_,⟨q⟩,e⟩ := ih
    exact ⟨_,⟨q.rename g hg⟩,fun _ hx => congrArg g (e hx)⟩
  | collar _ s ha ih =>
    obtain ⟨_,⟨q⟩,e⟩ := ih
    rw [← (e.mono hs).image_eq] at ha
    exact ⟨_,⟨q.collar s ha⟩,fun _ hx => congrArg s.old (e hx)⟩
  | attach _ s ha hz ih =>
    obtain ⟨_,⟨q⟩,e⟩ := ih
    rw [← (e.mono hs).image_eq] at ha
    rw [Set.image_comp,← (e.mono hs).image_eq,← Set.image_comp] at hz
    exact ⟨_,⟨q.attach s ha hz⟩,fun _ hx => congrArg s.old (e hx)⟩

abbrev indices (z o : ℕ) := List.replicate z (0 : ℕ) ++ List.replicate o 1

/-- Reduction to the part ending immediately after the low handles. -/
theorem assemble {C : Cobordism A B} (D : Collared C) (ks : List ℕ)
    (build : ∀ {W X : Body.{u} (d+1)} {i : A.X × unitInterval → W.X}
      {a : A.X × unitInterval → X.X}, initialProduct A W i →
      Presentation (bottom A) W i (indices (ks.count 0) (ks.count 1)) X a →
      ∃ P : Prefix A (ks.count 0) (ks.count 1), Realizes P (X := X) a)
    (h : relativePresentation D (indices (ks.count 0) (ks.count 1) ++ ks.filter (2 ≤ ·))) :
    Nonempty (Ordered D ks) := by
  obtain ⟨W,Y,i,j,last,hi,⟨p⟩,apart,right,r,t,hr,ht,ht1,hw,left⟩ := h
  obtain ⟨X,a,⟨front⟩,⟨tail⟩⟩ := split p (indices (ks.count 0) (ks.count 1))
    (ks.filter (2 ≤ ·)) rfl
  obtain ⟨P,f,hf,δ,hδ,he⟩ := build hi front
  have sub : bottom A ⊆ {p : A.X × unitInterval | p.2.val ≤ δ} := by
    intro x hx
    change x.2 = 0 at hx
    change x.2.val ≤ δ
    rw [hx]
    exact hδ.le
  obtain ⟨j',⟨q⟩,eq⟩ := replay tail (W := P.low.W) hf sub he
  refine ⟨⟨A,P.L,P.M,P.initial,P.cylinder,P.middle,P.low,P.births,P.ones,
    P.zeros,P.count,P.base₀,P.base₁,Y,j',q,last,?_,right,r,min t δ,hr,lt_min ht hδ,
    (min_le_left _ _).trans ht1,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (min_le_left t δ) hr.le) hw,?_⟩⟩
  · change Disjoint (j' '' bottom A) _
    rw [(eq.mono sub).image_eq]
    exact apart
  · intro b u s hu hs
    rw [eq (show (b,u) ∈ {p : A.X × unitInterval | p.2.val ≤ δ} from
      hu.trans (min_le_right _ _))]
    exact left b u s (hu.trans (min_le_left _ _)) hs

section Regular
variable {X Y W : Body.{u} (d+1)} {i : A.X × unitInterval → W.X}
  {j : A.X × unitInterval → X.X} {P : Prefix A z o}

theorem continuousMark {ks : List ℕ} (hi : initialProduct A W i)
    (p : Presentation (bottom A) W i ks X j) : Continuous j := by
  induction p with
  | start => exact hi.1.1.continuous
  | rename _ f hf ih => exact (continuous_iff_continuousAt.mpr fun x => (hf.1 x).1).comp ih
  | collar _ s _ ih =>
    exact (continuous_iff_continuousAt.mpr fun x => (s.oldEmb.1 x).1).comp ih
  | attach _ s _ _ ih => exact s.oldEmb.continuous.comp ih

theorem diffeoComp {n : ℕ} {W X Y : Body.{u} n} {f : W.X → X.X} {g : X.X → Y.X}
    (h : IsDiffeomorphism W.smooth X.smooth f) (k : IsDiffeomorphism X.smooth Y.smooth g) :
    IsDiffeomorphism W.smooth Y.smooth (g ∘ f) := by
  obtain ⟨a,i,b,l,r⟩ := h
  obtain ⟨c,j,e,s,t⟩ := k
  exact ⟨compose a c,i ∘ j,compose e b,fun x => by simp [s _,l _],
    fun y => by simp [r _,t _]⟩

theorem Realizes.rename (p : Realizes P (X := X) j) {g : X.X → Y.X}
    (h : IsDiffeomorphism X.smooth Y.smooth g) : Realizes P (X := Y) (g ∘ j) := by
  obtain ⟨f,hf,t,ht,e⟩ := p
  exact ⟨g ∘ f,diffeoComp hf h,t,ht,fun _ hx => congrArg g (e hx)⟩

theorem transferredEnds (C : Cobordism A L) {f : C.W.X → X.X}
    (h : IsDiffeomorphism C.W.smooth X.smooth f) :
    CompactSpace X.X ∧ ∃ (F : Face X A) (G : Face X L),
      F.map = f ∘ C.incoming.map ∧ G.map = f ∘ C.outgoing.map ∧
      Disjoint (range F.incl) (range G.incl) ∧ range F.incl ∪ range G.incl = univ := by
  have hm : ∀ z, matchesAt (charts C.W.smooth) (charts X.smooth) f z :=
    fun _ _ _ g x _ => DGlue.diffeoPlots h g x
  obtain ⟨hf,g,hg,l,r⟩ := h
  let e : C.W.X ≃ₜ X.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (hf x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  have := C.compact
  have hp := paramEmb (DGlue.embeddingOfMatches e.isEmbedding hf hm)
  refine ⟨e.compactSpace,makeEnds X _ _ ((faceParam C.incoming).comp hp)
    ((faceParam C.outgoing).comp hp) ?_ ?_⟩
  · intro x y hxy
    exact disjoint_left.mp C.separate (mem_range_self x)
      ⟨y,Subtype.ext (e.injective hxy).symm⟩
  · ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    have eq := diffeomorph_boundary_iff C.W.smooth X.smooth ⟨e.toEquiv,hf,hg⟩ x
    refine eq.trans ⟨fun hx => ?_,?_⟩
    · have he : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
        C.cover.symm ▸ mem_univ _
      rcases he with ⟨a,ha⟩|⟨b,hb⟩
      · exact Or.inl ⟨a,congrArg f (congrArg Subtype.val ha)⟩
      · exact Or.inr ⟨b,congrArg f (congrArg Subtype.val hb)⟩
    · rintro (⟨a,ha⟩|⟨b,hb⟩)
      · exact (e.injective (show e (C.incoming.map a) = e x from ha)) ▸
          (show C.incoming.map a ∈ boundary C.W.smooth from (C.incoming.incl a).property)
      · exact (e.injective (show e (C.outgoing.map b) = e x from hb)) ▸
          (show C.outgoing.map b ∈ boundary C.W.smooth from (C.outgoing.incl b).property)

theorem strip {U : Set X.X} (hj : Continuous j) (hu : IsOpen U) (hb : j '' bottom A ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ p, p.2.val ≤ δ → j p ∈ U := by
  have := A.closed.1
  have sub : (univ : Set A.X) ×ˢ {(0 : unitInterval)} ⊆ j ⁻¹' U :=
    fun p hp => hb ⟨p,hp.2,rfl⟩
  obtain ⟨V,T,_,ht,hv,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage hj) sub
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (ht.mem_nhds (hz (mem_singleton 0)))
  refine ⟨r/2,half_pos hr,fun p hp => h (a := p) ⟨hv (mem_univ _),hr' ?_⟩⟩
  change dist p.2.val (0:ℝ) < r
  rw [Real.dist_eq,sub_zero,abs_of_nonneg p.2.property.1]
  exact hp.trans_lt (half_lt_self hr)

theorem Realizes.collar (absorb : absorbGermType.{u}) (p : Realizes P (X := X) j)
    (hj : Continuous j) {M : Closed.{u} d} (s : Layer X Y M)
    (away : Disjoint (j '' bottom A) (range (Subtype.val ∘ s.foot))) :
    Realizes P (X := Y) (s.old ∘ j) := by
  obtain ⟨f,hf,t,ht,e⟩ := p
  obtain ⟨hc,F,G,hF,_,hs,hu⟩ := transferredEnds (X := X) P.low hf
  let C : Cobordism A P.M := ⟨X,hc,F,G,hs,hu⟩
  have sub : bottom A ⊆ {p : A.X × unitInterval | p.2.val ≤ t} := by
    intro x hx
    change x.2 = 0 at hx
    change x.2.val ≤ t
    rw [hx]
    exact ht.le
  have eq : range C.incoming.map = j '' bottom A := by
    change range F.map = _
    rw [hF,range_comp,← P.image,← Set.image_comp]
    exact (e.mono sub).image_eq
  obtain ⟨g,hg,U,ho,hin,he⟩ := absorb C s (by rwa [eq])
  rw [eq] at hin
  obtain ⟨δ,hδ,hh⟩ := strip (X := X) hj ho hin
  refine ⟨g ∘ f,diffeoComp hf hg,min t δ,lt_min ht hδ,?_⟩
  intro x hx
  change x.2.val ≤ min t δ at hx
  exact (congrArg g (e (show x.2.val ≤ t from (le_min_iff.mp hx).1))).trans
    (he (hh x (le_min_iff.mp hx).2))

end Regular

section Births
open Topology
private theorem absurdSphere (x : HandleData.Sphere 0) : False := by
  have h := x.property
  rw [Subsingleton.elim x.val 0,norm_zero] at h
  exact zero_ne_one h

def noFoot (L : Closed.{u} d) : Framing L 0 (d+1) where
  dim := by omega
  a p := (absurdSphere p.1).elim
  emb := by
    let : IsEmpty (Wall 0 (d+1)) := ⟨fun p => absurdSphere p.1⟩
    exact IsEmbedding.of_subsingleton _
  smooth p := (absurdSphere p.1).elim

theorem noZone {W Y : Body.{u} (d+1)} {a : Wall 0 (d+1) → W.X}
    (s : Attachment W Y a) (S : Set Y.X) : Disjoint S s.rounding.zone := by
  apply disjoint_left.mpr
  rintro _ _ ⟨p,_,_⟩
  exact absurdSphere p.1.1

section Steps
open Topology
variable {k q : ℕ} {M : Closed.{u} d} {W X Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M}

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


/-- Change the old body by a diffeomorphism. The whole rounded chart in Y stays fixed. -/
theorem pullAttachment {a : Wall k q → X.X} (s : Attachment X Y a)
    {f : W.X → X.X} (hf : IsDiffeomorphism W.smooth X.smooth f)
    {b : Wall k q → W.X} (hb : f ∘ b = a) :
    ∃ t : Attachment W Y b, t.old = s.old ∘ f ∧ t.rounding.zone = s.rounding.zone ∧ t.block = s.block := by
  subst a
  have hm : ∀ x, matchesAt (charts W.smooth) (charts X.smooth) f x :=
    fun _ _ _ g x _ => DGlue.diffeoPlots hf g x
  obtain ⟨h,g,hg,l,r⟩ := hf
  let e : W.X ≃ₜ X.X := ⟨⟨f,g,l,r⟩,continuous_iff_continuousAt.mpr fun x => (h x).1,
    continuous_iff_continuousAt.mpr fun x => (hg x).1⟩
  have bd : ∀ x, g x ∈ boundary W.smooth ↔ x ∈ boundary X.smooth :=
    diffeomorph_boundary_iff X.smooth W.smooth ⟨e.symm.toEquiv,hg,h⟩
  have inv : ∀ {Z : Type} [TopologicalSpace Z] {T : Plots Z} {i : Z → X.X},
      openProduct T (charts X.smooth) i → openProduct T (charts W.smooth) (g ∘ i) :=
    fun {_} _ {_} {i} p => ⟨e.symm.isOpenEmbedding.comp p.1,
      fun z n S j x hx => (p.2 z n S j x hx).trans
        (DGlue.diffeoPlots (show IsDiffeomorphism X.smooth W.smooth g from
          ⟨hg,f,h,r,l⟩) (i ∘ j) x)⟩
  have hq : IsQuotientMap (Sum.elim (s.old ∘ f) s.block) := by
    rw [show Sum.elim (s.old ∘ f) s.block =
        Sum.elim s.old s.block ∘ e.sumCongr (Homeomorph.refl _) by
      funext z; cases z <;> rfl]
    exact s.quotientMap.comp (e.sumCongr (Homeomorph.refl _)).isQuotientMap
  let Q : Pushout W Y b := ⟨s.old ∘ f,s.block,s.oldEmb.comp e.isEmbedding,s.blockEmb,
    fun x p => by
      rw [Function.comp_apply,s.meet]
      simp only [Function.comp_apply,l.injective.eq_iff],hq⟩
  let R := s.rounding
  let D : Rounding Q := {
    radius := R.radius, support := R.support, pos := R.pos, small := R.small
    graph := R.graph, smooth := R.smooth, domain := R.domain, shape := R.shape
    change := R.change, fixed := R.fixed, chart := R.chart, product := R.product
    left := g ∘ R.left, right := R.right
    leftProduct := inv R.leftProduct
    rightProduct := R.rightProduct
    leftFace := fun p => (bd _).trans (R.leftFace p)
    rightWall := R.rightWall, rightFree := R.rightFree, center := R.center
    oldChart := fun p => (congrArg s.old (r _)).trans (R.oldChart p)
    blockChart := R.blockChart }
  have eq : b = g ∘ f ∘ b := funext fun p => (l _).symm
  have emb : IsEmbedding b := eq.symm ▸ e.symm.isEmbedding.comp s.foot.2.2.1
  refine ⟨⟨Q,⟨s.foot.1,?_,emb,?_⟩,D,?_,s.added,?_⟩,rfl,rfl,rfl⟩
  · rintro _ ⟨p,rfl⟩
    exact (diffeomorph_boundary_iff W.smooth X.smooth ⟨e.toEquiv,h,hg⟩ _).mp
      (s.foot.2.1 (mem_range_self p))
  · intro z n S i y hy
    exact (s.foot.2.2.2 z n S i y hy).trans (hm _ n S (b ∘ i) y rfl).symm
  · intro x hz hn n S i y hy
    exact (hm x n S i y hy).trans (s.original (f x) hz
      (by rintro ⟨p,hp⟩; exact hn ⟨p,l.injective hp⟩) n S (f ∘ i) y (congrArg f hy))
  · intro z hz
    obtain ⟨U,w,ho,hu,hw,hs,j,i,m,hj,hi,hm,h₀,H⟩ := s.glue z hz
    refine ⟨U,w,ho,hu,hw,hs,j,g ∘ i,m,hj,inv hi,hm,?_,?_⟩
    · intro p hp
      exact ⟨(congrArg g (h₀ p hp).1).trans (l _),(h₀ p hp).2⟩
    · intro p t ht
      exact ⟨(H p t ht).1.trans (congrArg s.old (r _).symm),(H p t ht).2⟩

theorem outgoingFraming {C : Cobordism A L} {a : Wall k q → X.X}
    (s : Attachment X Y a) {f : C.W.X → X.X} (hf : IsDiffeomorphism C.W.smooth X.smooth f)
    (away : Disjoint (range (f ∘ C.incoming.map)) (range a)) :
    ∃ b : Framing L k q, f ∘ C.outgoing.map ∘ b.a = a := by
  obtain ⟨hc,F,G,hF,hG,hs,hu⟩ := transferredEnds (X := X) C hf
  rw [← hF] at away
  have sub (p) : ∃ x, G.map x = a p := by
    let y : boundary X.smooth := ⟨a p,s.foot.2.1 (mem_range_self p)⟩
    have hy : y ∈ range F.incl ∪ range G.incl := hu.symm ▸ mem_univ _
    rcases hy with ⟨x,hx⟩|⟨x,hx⟩
    · exact (disjoint_left.mp away ⟨x,congrArg Subtype.val hx⟩ (mem_range_self p)).elim
    · exact ⟨x,congrArg Subtype.val hx⟩
  choose b hb using sub
  have eq : G.map ∘ b = a := funext hb
  have := L.closed.1
  have := X.smooth.topologicalManifold.hausdorff
  have emb : IsEmbedding G.map :=
    ((continuous_iff_continuousAt.mpr fun x => ((faceParam G).sm x).1).isClosedEmbedding
      (faceParam G).inj).isEmbedding
  have eb : IsEmbedding b := emb.of_comp_iff.mp (eq.symm ▸ s.foot.2.2.1)
  refine ⟨⟨s.foot.1,b,eb,?_⟩,?_⟩
  · intro z n S i y hy
    refine (s.foot.2.2.2 z n S i y hy).trans ?_
    rw [← eq]
    exact (Prepared.paramPlots (faceParam G) emb (b ∘ i) y).symm
  · exact (congrArg (· ∘ b) hG.symm).trans eq
end Steps

structure Born (A : Closed.{u} d) (z : ℕ) where
  L : Closed.{u} d
  initial : Cobordism A A
  cylinder : Cylinder initial
  middle : Cobordism A L
  old : initial.W.X → middle.W.X
  marks : List (Mark A middle.W 0 (d+1))
  steps : Batch initial.outgoing 0 (d+1) middle.outgoing old marks
  count : marks.length = z
  base : old ∘ initial.incoming.map = middle.incoming.map

def Born.pref (P : Born A z) : Prefix A z 0 :=
  ⟨P.L,P.L,P.initial,P.cylinder,P.middle,P.middle,
    ⟨by omega,_,_,_,_,P.steps,id,.skip⟩,emptyLayer P.middle _ _ (by omega),
    P.count,rfl,P.base,rfl⟩

theorem Born.next (compare : compareGermType.{u}) (orders : interchangeType.{u})
    {X Y : Body.{u} (d+1)} {j : A.X × unitInterval → X.X}
    (P : Born A z) (h : Realizes P.pref (X := X) j) (hj : Continuous j)
    {a : Wall 0 (d+1) → X.X} (s : Attachment X Y a) :
    ∃ Q : Born A (z+1), Realizes Q.pref (X := Y) (s.old ∘ j) := by
  obtain ⟨f,hf,t,ht,he⟩ := h
  obtain ⟨J,K,_⟩ := DCollar.disjoint P.middle.incoming P.middle.outgoing P.middle.separate
  let c : Collared P.middle := ⟨J,K⟩
  let b := noFoot P.L
  have dis (S : Set P.L.X) : Disjoint (range b.a) S := by
    apply disjoint_left.mpr
    rintro _ ⟨p,_⟩
    exact (absurdSphere p.1).elim
  obtain ⟨_,_,_,_,_,_,⟨M,D,u,_,_,base,_⟩,_⟩ := orders c b b (dis _)
  obtain ⟨v,hv,_⟩ := pullAttachment (W := P.middle.W) (b := P.middle.outgoing.map ∘ b.a)
    s hf (funext fun p => (absurdSphere p.1).elim)
  obtain ⟨g,hg,U,ho,hin,eq⟩ := compare P.middle u.glue v
    (by apply disjoint_left.mpr; rintro _ _ ⟨p,_⟩; exact absurdSphere p.1)
    (noZone _ _) (noZone _ _)
  have ap : ∀ m ∈ P.marks, Disjoint (range (noFoot A).a) (range m.1.a) := by
    intro m _
    apply disjoint_left.mpr
    rintro _ ⟨p,_⟩
    exact (absurdSphere p.1).elim
  let batch := P.steps.add (noFoot A) b u (funext fun p => (absurdSphere p.1).elim)
    ap (fun _ _ => noZone _ _)
  let Q : Born A (z+1) := ⟨M,P.initial,P.cylinder,D,_,_,batch,
    by simp [P.count],by rw [Function.comp_assoc,P.base,base]⟩
  have sub : bottom A ⊆ {p : A.X × unitInterval | p.2.val ≤ t} := by
    intro x hx
    change x.2 = 0 at hx
    change x.2.val ≤ t
    rw [hx]
    exact ht.le
  have hs : j '' bottom A ⊆ f '' U := by
    rw [← (he.mono sub).image_eq,Set.image_comp,P.pref.image]
    exact image_mono hin
  have op : IsOpenMap f := by
    obtain ⟨h,i,hi,l,r⟩ := hf
    exact (show P.middle.W.X ≃ₜ X.X from ⟨⟨f,i,l,r⟩,
      continuous_iff_continuousAt.mpr fun x => (h x).1,
      continuous_iff_continuousAt.mpr fun x => (hi x).1⟩).isOpenMap
  obtain ⟨δ,hδ,hstrip⟩ := strip (X := X) hj (op U ho) hs
  refine ⟨Q,g,hg,min t δ,lt_min ht hδ,?_⟩
  intro p hp
  change p.2.val ≤ min t δ at hp
  have ep : f (P.pref.mark p) = j p := he (show p.2.val ≤ t from (le_min_iff.mp hp).1)
  have hu : P.pref.mark p ∈ U := by
    obtain ⟨x,hx,ex⟩ := hstrip p (le_min_iff.mp hp).2
    obtain ⟨_,_,_,l,_⟩ := hf
    exact l.injective (ex.trans ep.symm) ▸ hx
  change g (u.glue.old (P.pref.mark p)) = s.old (j p)
  exact (eq hu).trans ((congrFun hv _).trans (congrArg s.old ep))

theorem births (absorb : absorbGermType.{u}) (compare : compareGermType.{u})
    (orders : interchangeType.{u}) {W X : Body.{u} (d+1)}
    {i : A.X × unitInterval → W.X} {j : A.X × unitInterval → X.X}
    {ks : List ℕ} (hi : initialProduct A W i) (p : Presentation (bottom A) W i ks X j)
    (h : ks = List.replicate z 0) : ∃ P : Born A z, Realizes P.pref (X := X) j := by
  induction p generalizing z with
  | start =>
    have hz := congrArg List.length h
    simp only [List.length_nil,List.length_replicate] at hz
    subst z
    obtain ⟨C,T,f,hf,eq⟩ := initial hi
    let P : Born A 0 := ⟨A,C,T,C,id,[],.start _ id
      ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩ rfl,rfl,rfl⟩
    exact ⟨P,f,hf,1,one_pos,fun x _ => congrFun eq x⟩
  | rename _ g hg ih =>
    obtain ⟨P,hP⟩ := ih h
    exact ⟨P,hP.rename hg⟩
  | collar prev s ha ih =>
    obtain ⟨P,hP⟩ := ih h
    exact ⟨P,hP.collar absorb (continuousMark hi prev) s ha⟩
  | @attach ks X j Y k q prev a s ha hz ih =>
    cases z with
    | zero => simp at h
    | succ z =>
      rw [List.replicate_succ'] at h
      have hk : k = 0 := List.singleton_inj.mp (List.append_inj_right' h rfl)
      subst k
      have hq : q = d+1 := by simpa using s.foot.1
      subst q
      obtain ⟨P,hP⟩ := ih (List.append_inj_left' h rfl)
      exact P.next compare orders hP (continuousMark hi prev) s

end Births

structure Packed (A : Closed.{u} d) (z o : ℕ) where
  born : Born A z
  M : Closed.{u} d
  low : Cobordism A M
  old : born.middle.W.X → low.W.X
  marks : List (Mark born.L low.W 1 d)
  steps : Batch born.middle.outgoing 1 d low.outgoing old marks
  count : marks.length = o
  base : old ∘ born.middle.incoming.map = low.incoming.map

abbrev Packed.pref (P : Packed A z o) : Prefix A z o :=
  ⟨P.born.L,P.M,P.born.initial,P.born.cylinder,P.born.middle,P.low,P.born.pref.births,
    ⟨by omega,_,_,_,_,P.steps,id,.skip⟩,P.born.count,P.count,P.born.base,P.base⟩

def Born.pack (P : Born A z) : Packed A z 0 :=
  ⟨P,P.L,P.middle,id,[],.start _ id
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩ rfl,rfl,rfl⟩

/-- A geometric placement of the next two parametrized disks. The change of
coordinates on the old cobordism is required to be trivial near its incoming end. -/
structure Placement (P : Packed A z o) (b : Framing P.M 1 d) where
  N : Closed.{u} d
  D : Cobordism A N
  first : Framing P.born.L 1 d
  current : Framing P.M 1 d
  step : Step P.low.outgoing D.outgoing current
  transport : P.low.outgoing.map ∘ current.a = P.old ∘ P.born.middle.outgoing.map ∘ first.a
  apart : ∀ m ∈ P.marks, Disjoint (range first.a) (range m.1.a)
  locality : ∀ m ∈ P.marks, Disjoint (range (step.glue.old ∘ m.2)) step.glue.rounding.zone
  base : step.glue.old ∘ P.low.incoming.map = D.incoming.map
  change : P.low.W.X → P.low.W.X
  smooth : IsDiffeomorphism P.low.W.smooth P.low.W.smooth change
  germ : ∃ U, IsOpen U ∧ range P.low.incoming.map ⊆ U ∧ EqOn change id U
  foot : change ∘ P.low.outgoing.map ∘ current.a = P.low.outgoing.map ∘ b.a

theorem firstPlacement (orders : interchangeType.{u}) (P : Born A z) (b : Framing P.L 1 d) :
    Nonempty (Placement P.pack b) := by
  obtain ⟨J,K,_⟩ := DCollar.disjoint P.middle.incoming P.middle.outgoing P.middle.separate
  let c : Collared P.middle := ⟨J,K⟩
  have dis : Disjoint (range b.a) (range (noFoot P.L).a) := by
    apply disjoint_left.mpr
    rintro _ _ ⟨p,_⟩
    exact absurdSphere p.1
  obtain ⟨_,_,_,_,_,_,⟨M,D,u,_,_,base,_⟩,_⟩ := orders c b (noFoot P.L) dis
  exact ⟨⟨M,D,b,b,u,rfl,fun _ h => (List.not_mem_nil h).elim,
    fun _ h => (List.not_mem_nil h).elim,base,id,
    ⟨identitySmooth _,id,identitySmooth _,fun _ => rfl,fun _ => rfl⟩,
    ⟨univ,isOpen_univ,subset_univ _,fun _ _ => rfl⟩,rfl⟩⟩

variable {P : Packed A z o} {b : Framing P.M 1 d}
def Placement.pack (T : Placement P b) : Packed A z (o+1) :=
  ⟨P.born,T.N,T.D,_,_,P.steps.add T.first T.current T.step T.transport T.apart T.locality,
    by simp [P.count],by rw [Function.comp_assoc,P.base,T.base]⟩

theorem Placement.realize (compare : compareGermType.{u})
    {X Y : Body.{u} (d+1)} {j : A.X × unitInterval → X.X}
    (hj : Continuous j) {a : Wall 1 d → X.X} (s : Attachment X Y a)
    (fixed : Disjoint ((s.old ∘ j) '' bottom A) s.rounding.zone)
    {f : P.low.W.X → X.X} (hf : IsDiffeomorphism P.low.W.smooth X.smooth f)
    {t : ℝ} (ht : 0 < t) (he : EqOn (f ∘ P.pref.mark) j {p | p.2.val ≤ t})
    (hb : f ∘ P.low.outgoing.map ∘ b.a = a) (T : Placement P b) :
    Realizes T.pack.pref (X := Y) (s.old ∘ j) := by
  have sub : bottom A ⊆ {p : A.X × unitInterval | p.2.val ≤ t} := by
    intro x hx
    change x.2 = 0 at hx
    change x.2.val ≤ t
    rw [hx]
    exact ht.le
  have eq : f '' range P.low.incoming.map = j '' bottom A := by
    rw [← (he.mono sub).image_eq,Set.image_comp,P.pref.image]
  have foot : (f ∘ T.change) ∘ (P.low.outgoing.map ∘ T.current.a) = a :=
    (congrArg (f ∘ ·) T.foot).trans hb
  obtain ⟨v,hv,hz,_⟩ := pullAttachment (W := P.low.W) s (diffeoComp T.smooth hf) foot
  obtain ⟨V,hV,hsub,hg⟩ := T.germ
  have sep : Disjoint (range P.low.incoming.map) (range P.low.outgoing.map) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,h⟩
    exact disjoint_left.mp P.low.separate (mem_range_self x) ⟨y,Subtype.ext h⟩
  have fix : Disjoint (v.old '' range P.low.incoming.map) v.rounding.zone := by
    have e : EqOn v.old (s.old ∘ f) (range P.low.incoming.map) := by
      intro x hx
      rw [hv]
      exact congrArg (s.old ∘ f) (hg (hsub hx))
    rw [hz,e.image_eq,Set.image_comp,eq,← Set.image_comp]
    exact fixed
  have safe : Disjoint (T.step.glue.old '' range P.low.incoming.map) T.step.glue.rounding.zone := by
    apply disjoint_left.mpr
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact awayRounding T.step (P.low.incoming.incl x).property
      (disjoint_left.mp sep (mem_range_self x))
  obtain ⟨g,hg',U,ho,hin,hgu⟩ := compare P.low T.step.glue v
    (sep.mono_right (range_comp_subset_range _ _)) safe fix
  have hs : j '' bottom A ⊆ f '' (U ∩ V) := by
    rw [← eq]
    exact image_mono (subset_inter hin hsub)
  have op : IsOpenMap f := by
    obtain ⟨h,i,hi,l,r⟩ := hf
    exact (show P.low.W.X ≃ₜ X.X from ⟨⟨f,i,l,r⟩,
      continuous_iff_continuousAt.mpr fun x => (h x).1,
      continuous_iff_continuousAt.mpr fun x => (hi x).1⟩).isOpenMap
  obtain ⟨δ,hδ,hstrip⟩ := strip (X := X) hj (op _ (ho.inter hV)) hs
  refine ⟨g,hg',min t δ,lt_min ht hδ,?_⟩
  intro p hp
  change p.2.val ≤ min t δ at hp
  have ep : f (P.pref.mark p) = j p := he (show p.2.val ≤ t from (le_min_iff.mp hp).1)
  have hu : P.pref.mark p ∈ U ∩ V := by
    obtain ⟨x,hx,ex⟩ := hstrip p (le_min_iff.mp hp).2
    obtain ⟨_,_,_,l,_⟩ := hf
    exact l.injective (ex.trans ep.symm) ▸ hx
  change g (T.step.glue.old (P.pref.mark p)) = s.old (j p)
  exact (hgu hu.1).trans ((congrFun hv _).trans (congrArg s.old
    ((congrArg f (hg hu.2)).trans ep)))

inductive Built : {o : ℕ} → Packed A z o → Prop
  | start (P : Born A z) : Built P.pack
  | add {o : ℕ} {P : Packed A z o} {b : Framing P.M 1 d}
      (h : Built P) (t : Placement P b) : Built t.pack

/-- This only asks for placements after at least one one-handle. -/
def More (A : Closed.{u} d) (z limit : ℕ) : Prop :=
  ∀ {o : ℕ} (P : Packed A z o), Built P → 0 < o → o < limit →
    ∀ b : Framing P.M 1 d, Nonempty (Placement P b)

theorem place (orders : interchangeType.{u}) {limit : ℕ} (more : More A z limit)
    (P : Packed A z o) (h : Built P) (hl : o < limit)
    (b : Framing P.M 1 d) : Nonempty (Placement P b) := by
  cases h with
  | start Q => exact firstPlacement orders Q b
  | add h t => exact more _ (.add h t) (Nat.succ_pos _) hl b

theorem low (absorb : absorbGermType.{u}) (compare : compareGermType.{u})
    (orders : interchangeType.{u}) {limit : ℕ} (more : More A z limit)
    {W X : Body.{u} (d+1)}
    {i : A.X × unitInterval → W.X} {j : A.X × unitInterval → X.X}
    {ks : List ℕ} (hi : initialProduct A W i) (p : Presentation (bottom A) W i ks X j)
    (h : ks = indices z o) (hl : o ≤ limit) :
    ∃ P : Packed A z o, Built P ∧ Realizes P.pref (X := X) j := by
  induction p generalizing o with
  | start =>
    have hz := congrArg List.length h
    simp [indices] at hz
    have ho : o = 0 := by omega
    have hz' : z = 0 := by omega
    subst o z
    obtain ⟨Q,hQ⟩ := births (z := 0) absorb compare orders hi (.start _ _) rfl
    exact ⟨Q.pack,.start Q,hQ⟩
  | rename _ g hg ih =>
    obtain ⟨P,built,hP⟩ := ih h hl
    exact ⟨P,built,hP.rename hg⟩
  | collar prev s ha ih =>
    obtain ⟨P,built,hP⟩ := ih h hl
    exact ⟨P,built,hP.collar absorb (continuousMark hi prev) s ha⟩
  | @attach ks X j Y k q prev a s ha hz ih =>
    cases o with
    | zero =>
      have eq : ks ++ [k] = List.replicate z 0 := by simpa [indices] using h
      obtain ⟨Q,hQ⟩ := births absorb compare orders hi (prev.attach s ha hz) eq
      exact ⟨Q.pack,.start Q,hQ⟩
    | succ o =>
      unfold indices at h
      rw [List.replicate_succ' (n := o),← List.append_assoc] at h
      have hk : k = 1 := List.singleton_inj.mp (List.append_inj_right' h rfl)
      subst k
      have hq : q = d := by have := s.foot.1; omega
      subst q
      obtain ⟨P,built,f,hf,t,ht,he⟩ := ih (o := o) (List.append_inj_left' h rfl) (by omega)
      have sub : bottom A ⊆ {p : A.X × unitInterval | p.2.val ≤ t} := by
        intro x hx
        change x.2 = 0 at hx
        change x.2.val ≤ t
        rw [hx]
        exact ht.le
      have away : Disjoint (range (f ∘ P.low.incoming.map)) (range a) := by
        rw [← (he.mono sub).image_eq,Set.image_comp,P.pref.image] at ha
        rw [range_comp]
        exact ha
      obtain ⟨b,hb⟩ := outgoingFraming (C := P.low) s hf away
      obtain ⟨T⟩ := place orders more P built hl b
      exact ⟨T.pack,.add built T,T.realize compare (continuousMark hi prev) s hz hf ht he hb⟩

theorem ofPlacements (absorb : absorbGermType.{u}) (compare : compareGermType.{u})
    (orders : interchangeType.{u}) {C : Cobordism A B} (D : Collared C) (ks : List ℕ)
    (more : More A (ks.count 0) (ks.count 1))
    (h : relativePresentation D (indices (ks.count 0) (ks.count 1) ++ ks.filter (2 ≤ ·))) :
    Nonempty (Ordered D ks) := by
  apply assemble D ks _ h
  intro W X i a hi p
  obtain ⟨P,_,hP⟩ := low absorb compare orders more hi p rfl le_rfl
  exact ⟨P.pref,hP⟩

theorem atMostOne (absorb : absorbGermType.{u}) (compare : compareGermType.{u})
    (orders : Contracts.disjointOrdersType.{u}) {C : Cobordism A B} (D : Collared C)
    (ks : List ℕ) (hk : ks.count 1 ≤ 1)
    (h : relativePresentation D (indices (ks.count 0) (ks.count 1) ++ ks.filter (2 ≤ ·))) :
    Nonempty (Ordered D ks) := by
  refine ofPlacements absorb compare orders D ks ?_ h
  intro o P _ ho hl
  omega


/-- On the complement of the entire new block the replacement is just
the kept piece, with the smooth structure induced by the old level. -/
theorem keepFraming {M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} {a : Framing L 1 d} (s : Step F G a)
    (b : Framing M 1 d)
    (avoid : Disjoint (range (G.map ∘ b.a)) (range s.glue.block)) :
    ∃ c : Framing L 1 d, G.map ∘ b.a = s.glue.old ∘ F.map ∘ c.a ∧
      Disjoint (range c.a) (range a.a) := by
  have hk (p) : ∃ x, s.endMap.keep x = b.a p := by
    obtain ⟨z,hz⟩ := s.endMap.quotientMap.surjective (b.a p)
    cases z with
    | inl w => exact ⟨w,hz⟩
    | inr w =>
      exact (disjoint_left.mp avoid (mem_range_self p)
        ⟨free w,(s.newEnd w).symm.trans (congrArg G.map hz)⟩).elim
  choose x hx using hk
  have eq : s.endMap.keep ∘ x = b.a := funext hx
  have emb := s.endMap.kept.of_comp_iff.mp (show Topology.IsEmbedding (s.endMap.keep ∘ x)
    from eq.symm ▸ b.emb)
  let c : Framing L 1 d := {
    dim := b.dim
    a := Subtype.val ∘ x
    emb := Topology.IsEmbedding.subtypeVal.comp emb
    smooth := by
      intro p n S i y hy
      have h := b.smooth p n S i y hy
      rw [← eq] at h
      exact h.trans (s.endMap.keepSmooth _ n S (x ∘ i) y rfl).symm }
  have e : G.map ∘ b.a = s.glue.old ∘ F.map ∘ c.a := funext fun p =>
    (congrArg G.map (hx p).symm).trans (s.oldEnd _)
  refine ⟨c,e,disjoint_left.mpr ?_⟩
  rintro _ ⟨p,rfl⟩ ⟨w,hw⟩
  apply disjoint_left.mp avoid (mem_range_self p)
  exact ⟨wall w,((s.glue.meet _ _).mpr ⟨w,congrArg F.map hw,rfl⟩).symm.trans
    (congrFun e p).symm⟩

def Clear (P : Packed A z o) (b : Framing P.M 1 d) : Prop :=
  ∀ m ∈ P.marks, Disjoint (range (P.low.outgoing.map ∘ b.a)) (range m.2)

theorem recover (h : Built P) (b : Framing P.M 1 d) (clear : Clear P b) :
    ∃ c : Framing P.born.L 1 d,
      P.low.outgoing.map ∘ b.a = P.old ∘ P.born.middle.outgoing.map ∘ c.a ∧
      ∀ m ∈ P.marks, Disjoint (range c.a) (range m.1.a) := by
  induction h with
  | start Q => exact ⟨b,rfl,fun _ h => (List.not_mem_nil h).elim⟩
  | @add o P a h T ih =>
    obtain ⟨e,he,hd⟩ := keepFraming T.step b (clear _ List.mem_cons_self)
    have prev : Clear P e := by
      intro m hm
      have hdis := clear (m.1,T.step.glue.old ∘ m.2)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨m,hm,rfl⟩))
      apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨v,hv⟩
      apply disjoint_left.mp hdis (mem_range_self p)
      exact ⟨v,(congrArg T.step.glue.old hv).trans (congrFun he p).symm⟩
    obtain ⟨c,hc,ha⟩ := ih e prev
    refine ⟨c,he.trans (congrArg (T.step.glue.old ∘ ·) hc),?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · apply disjoint_left.mpr
      rintro _ ⟨p,rfl⟩ ⟨w,hw⟩
      have eq : P.low.outgoing.map (T.current.a w) = P.low.outgoing.map (e.a p) :=
        (congrFun T.transport w).trans ((congrArg (P.old ∘ P.born.middle.outgoing.map) hw).trans
          (congrFun hc p).symm)
      exact disjoint_left.mp hd (mem_range_self p) ⟨w,(faceParam P.low.outgoing).inj eq⟩
    · obtain ⟨m,hin,rfl⟩ := List.mem_map.mp hm
      exact ha m hin

/-- Only geometric avoidance and support remain to be supplied here.
The batch transport and pairwise separation follow from full-block avoidance. -/
theorem placeClear (h : Built P) (current : Framing P.M 1 d) (clear : Clear P current)
    {N : Closed.{u} d} {D : Cobordism A N} (s : Step P.low.outgoing D.outgoing current)
    (base : s.glue.old ∘ P.low.incoming.map = D.incoming.map)
    (locality : ∀ m ∈ P.marks, Disjoint (range (s.glue.old ∘ m.2)) s.glue.rounding.zone)
    (f : P.low.W.X → P.low.W.X) (hf : IsDiffeomorphism P.low.W.smooth P.low.W.smooth f)
    (germ : ∃ U, IsOpen U ∧ range P.low.incoming.map ⊆ U ∧ EqOn f id U)
    (foot : f ∘ P.low.outgoing.map ∘ current.a = P.low.outgoing.map ∘ b.a) :
    Nonempty (Placement P b) := by
  obtain ⟨c,hc,ha⟩ := recover h current clear
  exact ⟨⟨N,D,c,current,s,hc,ha,locality,base,f,hf,germ,foot⟩⟩

section Exterior
open Topology Filter
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

theorem oldInjective (h : Built P) : Function.Injective P.old := by
  induction h with
  | start => exact Function.injective_id
  | add _ t ih => exact t.step.glue.oldEmb.injective.comp ih

theorem avoidOld (h : Built P) (x : P.born.middle.W.X)
    (hx : ∀ m ∈ P.marks, x ∉ range (P.born.middle.outgoing.map ∘ m.1.a)) :
    ∀ m ∈ P.marks, P.old x ∉ range m.2 := by
  induction h with
  | start Q => exact fun _ h => (List.not_mem_nil h).elim
  | @add o P a h T ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · rintro ⟨p,hp⟩
      obtain ⟨w,hw,_⟩ := (T.step.glue.meet _ _).mp hp.symm
      exact hx _ List.mem_cons_self
        ⟨w,oldInjective h ((congrFun T.transport w).symm.trans hw)⟩
    · obtain ⟨m,hin,rfl⟩ := List.mem_map.mp hm
      rintro ⟨p,hp⟩
      exact ih x (fun u hu => hx _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨u,hu,rfl⟩)))
        m hin ⟨p,T.step.glue.oldEmb.injective hp⟩

theorem separated (h : Built P) (T : Placement P b) :
    ∀ m ∈ P.marks, Disjoint (range T.step.glue.block) (range (T.step.glue.old ∘ m.2)) := by
  intro m hm
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩ ⟨q,hq⟩
  obtain ⟨w,hw,_⟩ := (T.step.glue.meet _ _).mp hq
  apply avoidOld h (P.born.middle.outgoing.map (T.first.a w)) _ m hm
  · exact ⟨q,hw.symm.trans (congrFun T.transport w)⟩
  · rintro u hu ⟨z,hz⟩
    exact disjoint_left.mp (T.apart u hu) (mem_range_self w)
      ⟨z,(faceParam P.born.middle.outgoing).inj hz⟩

theorem blockContinuous (h : Built P) : ∀ m ∈ P.marks, Continuous m.2 := by
  induction h with
  | start Q => exact fun _ h => (List.not_mem_nil h).elim
  | add _ T ih =>
    intro m hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact T.step.glue.blockEmb.continuous
    obtain ⟨m,hin,rfl⟩ := List.mem_map.mp hm
    exact T.step.glue.oldEmb.continuous.comp (ih m hin)

def exterior (P : Packed A z o) : Set P.M.X :=
  {x | ∀ m ∈ P.marks, P.low.outgoing.map x ∉ range m.2}

theorem exteriorOpen (h : Built P) : IsOpen (exterior P) := by
  have := P.low.W.smooth.topologicalManifold.hausdorff
  have hc := continuous_iff_continuousAt.mpr fun x => ((faceParam P.low.outgoing).sm x).1
  rw [show exterior P = ⋂ m ∈ {m | m ∈ P.marks},
    (P.low.outgoing.map ⁻¹' range m.2)ᶜ by ext; simp [exterior]]
  exact Set.Finite.isOpen_biInter (List.finite_toSet P.marks) fun m hm =>
    ((isCompact_range (blockContinuous h m hm)).isClosed.preimage hc).isOpen_compl

theorem oldExteriorOpen (h : Built P) (T : Placement P b) :
    IsOpen {x : T.N.X | ∀ m ∈ P.marks,
      T.D.outgoing.map x ∉ range (T.step.glue.old ∘ m.2)} := by
  have := T.D.W.smooth.topologicalManifold.hausdorff
  have hc := continuous_iff_continuousAt.mpr fun x => ((faceParam T.D.outgoing).sm x).1
  simp only [ofPred_forall]
  exact Set.Finite.isOpen_biInter (List.finite_toSet P.marks) fun m hm =>
    ((isCompact_range (T.step.glue.oldEmb.continuous.comp
      (blockContinuous h m hm))).isClosed.preimage hc).isOpen_compl

theorem offBlock {M : Closed.{u} d} {W Y : Body.{u} (d+1)}
    {F : Face W L} {G : Face Y M} {a : Framing L 1 d} (s : Step F G a)
    (x : M.X) (hx : x ∉ range s.endMap.insert) : G.map x ∉ range s.glue.block := by
  obtain ⟨z,hz⟩ := s.endMap.quotientMap.surjective x
  cases z with
  | inr w => exact (hx ⟨w,hz⟩).elim
  | inl w =>
    change s.endMap.keep w = x at hz
    subst x
    rintro ⟨v,hv⟩
    obtain ⟨u,hu,_⟩ := (s.glue.meet _ _).mp ((s.oldEnd w).symm.trans hv.symm)
    have he := (faceParam F).inj hu
    have norm : ‖u.2.val‖ = 1 := le_antisymm u.2.property
      (le_of_not_gt fun h => w.property ⟨u,h,he⟩)
    let p : Rim 1 d := (u.1,⟨u.2.val,norm⟩)
    exact hx ⟨rim p.swap,((s.endMap.meet w _).mpr ⟨p,he.symm,rfl⟩).symm⟩

theorem seamEscape {M : Closed.{u} d} {a : Framing L 1 d}
    (R : Replacement a M) (p : Wall d 1) {U : Set M.X} (hu : IsClopen U)
    (hp : R.insert p ∈ U) {V : Set M.X} (hv : IsOpen V) (h : range R.insert ⊆ V) :
    ∃ x ∈ U ∩ V, x ∉ range R.insert := by
  have : PreconnectedSpace (Disk 1) := by
    apply isPreconnected_iff_preconnectedSpace.mp
    change IsPreconnected {y : HandleData.V 1 | ‖y‖ ≤ 1}
    simpa only [Metric.closedBall,dist_zero_right] using
      (convex_closedBall (0 : HandleData.V 1) 1).isPreconnected
  let j := fun v : Disk 1 => R.insert (p.1,v)
  have cj : Continuous j := R.inserted.continuous.comp (continuous_const.prodMk continuous_id)
  have all := (hu.preimage cj).eq_univ ⟨p.2,hp⟩
  let v : HandleData.Sphere 1 := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
  let z : Rim 1 d := (v,p.1)
  have h₀ : R.insert (rim z.swap) ∈ U ∩ V :=
    ⟨show (rim z.swap).2 ∈ j ⁻¹' U by rw [all]; exact mem_univ _,h (mem_range_self _)⟩
  let i := fun t : Ioo (-R.width) R.width => R.seam (z,t)
  let t₀ : Ioo (-R.width) R.width := ⟨0,neg_lt_zero.mpr R.pos,R.pos⟩
  have ci : Continuous i := R.product.1.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : i t₀ ∈ U ∩ V := by unfold i; rw [R.center (z,t₀) rfl]; exact h₀
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (((hu.2.inter hv).preimage ci).mem_nhds hi)
  obtain ⟨w,hw,hwr⟩ := exists_between (lt_min R.pos hr)
  let t : Ioo (-R.width) R.width := ⟨w,(neg_lt_zero.mpr R.pos).trans hw,
    hwr.trans_le (min_le_left _ _)⟩
  refine ⟨i t,hs (a := t) ?_,fun hx => hw.not_ge ((R.sides (z,t)).2.mp hx)⟩
  change dist w (0:ℝ) < r
  rw [Real.dist_eq,sub_zero,abs_of_pos hw]
  exact hwr.trans_le (min_le_right _ _)

theorem keptClopen {M : Closed.{u} d} {a : Framing L 1 d}
    (R : Replacement a M) {U : Set M.X} (hu : IsClopen U)
    (hd : Disjoint U (range R.insert)) :
    IsClopen (Subtype.val '' (R.keep ⁻¹' U)) := by
  have := L.smooth.topologicalManifold.hausdorff
  have hc : IsClosed (complement a) := (Surgery.open_foot a).isClosed_compl
  refine ⟨hc.isClosedEmbedding_subtypeVal.isClosedMap _ (hu.1.preimage R.kept.continuous),?_⟩
  obtain ⟨V,hv,he⟩ := isOpen_induced_iff.mp (hu.2.preimage R.kept.continuous)
  have eq : Subtype.val '' (R.keep ⁻¹' U) = V ∩ (range a.a)ᶜ := by
    ext x
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨show w ∈ Subtype.val ⁻¹' V by rwa [he],?_⟩
      rintro ⟨u,h⟩
      have norm : ‖u.2.val‖ = 1 := le_antisymm u.2.property
        (le_of_not_gt fun h' => w.property ⟨u,h',h⟩)
      let z : Rim 1 d := (u.1,⟨u.2.val,norm⟩)
      exact disjoint_left.mp hd hw ⟨rim z.swap,((R.meet w _).mpr ⟨z,h.symm,rfl⟩).symm⟩
    · rintro ⟨hx,h⟩
      have hx' : x ∈ complement a := by
        rintro ⟨p,_,hp⟩
        exact h ⟨p,hp⟩
      exact ⟨⟨x,hx'⟩,by rw [← he]; exact hx,rfl⟩
  rw [eq]
  exact hv.inter (isCompact_range a.emb.continuous).isClosed.isOpen_compl

/-- Every nonempty clopen part of the new level contains an open patch of the
original level, outside all the attached blocks. -/
theorem exteriorMeets (h : Built P) {U : Set P.M.X} (hu : IsClopen U) (hne : U.Nonempty) :
    (U ∩ exterior P).Nonempty := by
  induction h with
  | start Q =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x,hx,fun _ hm => (List.not_mem_nil hm).elim⟩
  | @add o P a h T ih =>
    let R := T.step.endMap
    let V := {x : T.N.X | ∀ m ∈ P.marks,
      T.D.outgoing.map x ∉ range (T.step.glue.old ∘ m.2)}
    have finish (x : T.N.X) (hx : x ∈ U ∩ V) (hd : x ∉ range R.insert) :
        x ∈ U ∩ exterior T.pack := by
      refine ⟨hx.1,?_⟩
      intro m hm
      rcases List.mem_cons.mp hm with rfl|hm
      · exact offBlock T.step x hd
      obtain ⟨m,hin,rfl⟩ := List.mem_map.mp hm
      exact hx.2 m hin
    by_cases hd : Disjoint U (range R.insert)
    · have ne : (Subtype.val '' (R.keep ⁻¹' U)).Nonempty := by
        obtain ⟨x,hx⟩ := hne
        obtain ⟨z,hz⟩ := R.quotientMap.surjective x
        cases z with
        | inl w => exact ⟨_,w,show R.keep w ∈ U from (show R.keep w = x from hz).symm ▸ hx,rfl⟩
        | inr w => exact (disjoint_left.mp hd hx ⟨w,hz⟩).elim
      obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := ih (keptClopen R hu hd) ne
      refine ⟨R.keep w,finish _ ⟨hw,?_⟩ (disjoint_left.mp hd hw)⟩
      intro m hm
      rintro ⟨v,hv⟩
      exact he m hm ⟨v,T.step.glue.oldEmb.injective (hv.trans (T.step.oldEnd w))⟩
    · obtain ⟨_,hx,p,rfl⟩ := not_disjoint_iff.mp hd
      have sub : range R.insert ⊆ V := by
        rintro _ ⟨q,rfl⟩ m hm
        exact disjoint_left.mp (separated h T m hm) ⟨free q,(T.step.newEnd q).symm⟩
      obtain ⟨x,hx,hn⟩ := seamEscape R p hu hx (oldExteriorOpen h T) sub
      exact ⟨x,finish x hx hn⟩

end Exterior

section Motion
open Topology Filter AttachTransport
open private MovePoints.nearby from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact

private theorem signCases (x : HandleData.Sphere 1) : x.val 0 = 1 ∨ x.val 0 = -1 := by
  rw [← abs_eq (by norm_num : (0:ℝ) ≤ 1)]
  simpa [PiLp.norm_eq_of_L2,Real.sqrt_sq_eq_abs] using x.property

private theorem signExt {v w : HandleData.Sphere 1} (h : v.val 0 = w.val 0) : v = w := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  rw [Subsingleton.elim i 0]
  exact h

local instance : Finite (HandleData.Sphere 1) := by
  let f : HandleData.Sphere 1 → Bool := fun v => decide (v.val 0 = 1)
  apply Finite.of_injective f
  intro v w he
  apply signExt
  simp only [f,decide_eq_decide] at he
  rcases signCases v with a|a <;> rcases signCases w with b|b <;> simp_all

local instance : DiscreteTopology (HandleData.Sphere 1) := Finite.instDiscreteTopology

private theorem constantSide {n : ℕ} {s : Set (ModelData.Euclidean n)} {g : s → HandleData.Sphere 1} {x : s}
    {G : ModelData.Euclidean n → HandleData.V 1} {U : Set (ModelData.Euclidean n)} (ho : IsOpen U)
    (hx : x.val ∈ U) (hc : ContDiffOn ℝ (⊤ : ℕ∞) G U)
    (he : ∀ᶠ y in 𝓝 x, G y.val = (g y).val) : ∀ᶠ y in 𝓝 x, g y = g x := by
  have h : ContinuousAt g x := IsEmbedding.subtypeVal.continuousAt_iff.mpr
    (((hc.contDiffAt (ho.mem_nhds hx)).continuousAt.comp continuous_subtype_val.continuousAt).congr he)
  exact h.eventually ((isOpen_discrete {g x}).eventually_mem (mem_singleton _))

private def shift (z : Disk d) (t : unitInterval) (p : Wall 1 d) : Wall 1 d :=
  (p.1,⟨(1 - t.val * ‖z.val‖) • p.2.val + t.val • z.val, by
    have h := (mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans z.property
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg t.property.1]
    nlinarith [mul_le_mul_of_nonneg_left p.2.property (sub_nonneg.mpr h)]⟩)

private def shiftBoth (z : HandleData.Sphere 1 → Disk d) (t : unitInterval) (p : Wall 1 d) :=
  shift (z p.1) t p

private theorem shiftPath (e : Framing L 1 d) (z : HandleData.Sphere 1 → Disk d) (hz : ∀ v, ‖(z v).val‖ < 1) :
    ∃ b : unitInterval → Framing L 1 d, Isotopy b ∧ b 0 = e ∧
      ∀ t, (b t).a = e.a ∘ shiftBoth z t := by
  have pos (v) (t : unitInterval) : 0 < 1 - t.val * ‖(z v).val‖ :=
    sub_pos.mpr ((mul_le_of_le_one_left (norm_nonneg _) t.property.2).trans_lt (hz v))
  have emb (t : unitInterval) : IsEmbedding (shiftBoth z t) := by
    have cz : Continuous z := continuous_of_discreteTopology
    have hc : Continuous (shiftBoth z t) := by unfold shiftBoth shift; fun_prop
    apply (hc.isClosedEmbedding _).isEmbedding
    rintro ⟨v,p⟩ ⟨w,q⟩ he
    have hv : v = w := congrArg Prod.fst he
    subst w
    refine Prod.ext rfl (Subtype.ext ?_)
    exact smul_right_injective _ (pos v t).ne' (add_right_cancel
      (congrArg (fun y : Wall 1 d => y.2.val) he :
        (1-t.val*‖(z v).val‖) • p.val + t.val • (z v).val =
        (1-t.val*‖(z v).val‖) • q.val + t.val • (z v).val))
  let b : unitInterval → Framing L 1 d := fun t =>
    { dim := e.dim
      a := e.a ∘ shiftBoth z t
      emb := e.emb.comp (emb t)
      smooth := by
        intro p n s g x _
        refine Iff.trans ?_ (e.smooth _ n s (shiftBoth z t ∘ g) x rfl)
        let w := z (g x).1
        constructor
        · rintro ⟨U,ho,hx,G,hG,eg⟩
          have c := constantSide (g := Prod.fst ∘ g) ho hx hG.fst
            (eg.mono fun y hy => congrArg Prod.fst hy)
          refine ⟨U,ho,hx,fun y => ((G y).1,(1-t.val*‖w.val‖) • (G y).2 + t.val • w.val),
            hG.fst.prodMk (((contDiffOn_const (c := 1-t.val*‖w.val‖)).smul hG.snd).add contDiffOn_const),?_⟩
          filter_upwards [eg,c] with y hy h
          rw [hy]
          change (_,_) = (_, (1-t.val*‖(z (g y).1).val‖) • (g y).2.val + t.val • (z (g y).1).val)
          rw [show (g y).1 = (g x).1 from h]
          rfl
        · rintro ⟨U,ho,hx,G,hG,eg⟩
          have c := constantSide (g := Prod.fst ∘ g) ho hx hG.fst
            (eg.mono fun y hy => congrArg Prod.fst hy)
          refine ⟨U,ho,hx,fun y => ((G y).1,(1-t.val*‖w.val‖)⁻¹ • ((G y).2 - t.val • w.val)),
            hG.fst.prodMk ((contDiffOn_const (c := (1-t.val*‖w.val‖)⁻¹)).smul (hG.snd.sub (contDiffOn_const (c := t.val • w.val)))),?_⟩
          filter_upwards [eg,c] with y hy h
          rw [hy]
          simp only [Function.comp_apply,shiftBoth,shift,show (g y).1 = (g x).1 from h,w,
            add_sub_cancel_right,inv_smul_smul₀ (pos _ t).ne'] }
  refine ⟨b,?_,?_,fun _ => rfl⟩
  · intro n s g x h
    apply (e.smooth _ n s (fun y => shiftBoth z (g y).1 (g y).2) x rfl).mp
    obtain ⟨U,ho,hx,G,hG,eg⟩ := h
    have c := constantSide (g := fun y => (g y).2.1) ho hx hG.snd.fst
      (eg.mono fun y hy => congrArg (fun p => p.2.1) hy)
    let w := z (g x).2.1
    refine ⟨U,ho,hx,fun y => ((G y).2.1,(1-(G y).1*‖w.val‖) • (G y).2.2 + (G y).1 • w.val),
      hG.snd.fst.prodMk (((contDiffOn_const.sub (hG.fst.mul contDiffOn_const)).smul
        hG.snd.snd).add (hG.fst.smul contDiffOn_const)),?_⟩
    filter_upwards [eg,c] with y hy h
    rw [hy]
    simp only [Function.comp_apply,shiftBoth,shift,h,w]
  · have eq : (b 0).a = e.a := by
      funext p
      exact congrArg e.a (show shiftBoth z 0 p = p from Prod.ext rfl (Subtype.ext (by simp [shiftBoth,shift])))
    exact (show ∀ c : Framing L 1 d, c.a = e.a → c = e by
      cases e; rintro ⟨_,_,_,_⟩ h; cases h; rfl) _ eq

structure Lift (C : Cobordism A L) where
  g : L.X ≃ₜ L.X
  f : C.W.X ≃ₜ C.W.X
  hg : IsDiffeomorphism L.smooth L.smooth g
  hf : IsDiffeomorphism C.W.smooth C.W.smooth f
  top : ∀ x, f (C.outgoing.map x) = C.outgoing.map (g x)
  germ : ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn f id U

variable {C : Cobordism A L}

theorem inverseSmooth {n : ℕ} {W : Body.{u} n} {f : W.X ≃ₜ W.X}
    (h : IsDiffeomorphism W.smooth W.smooth f) :
    IsDiffeomorphism W.smooth W.smooth f.symm := by
  obtain ⟨hs,g,hg,l,r⟩ := h
  have e : g = f.symm := funext fun x => f.injective ((r x).trans (f.apply_symm_apply x).symm)
  subst g
  exact ⟨hg,f,hs,r,l⟩

open Surgery.CollarLift
def Lift.refl (C : Cobordism A L) : Lift C :=
  ⟨Homeomorph.refl _,Homeomorph.refl _,identity L.toBody,identity C.W,fun _ => rfl,
    univ,isOpen_univ,subset_univ _,fun _ _ => rfl⟩

def Lift.inv (p : Lift C) : Lift C :=
  ⟨p.g.symm,p.f.symm,inverseSmooth (W := L.toBody) p.hg,inverseSmooth p.hf,fun x => by
    apply p.f.injective
    rw [p.f.apply_symm_apply,p.top,p.g.apply_symm_apply],by
    obtain ⟨U,ho,hs,h⟩ := p.germ
    exact ⟨U,ho,hs,fun x hx => p.f.symm_apply_eq.mpr (h hx).symm⟩⟩

def Lift.thenDo (p q : Lift C) : Lift C :=
  ⟨p.g.trans q.g,p.f.trans q.f,diffeoComp (W := L.toBody) (X := L.toBody) (Y := L.toBody)
    (f := p.g) (g := q.g) p.hg q.hg,diffeoComp (f := p.f) (g := q.f) p.hf q.hf,fun x => by simp only [Homeomorph.trans_apply,p.top,q.top],by
    obtain ⟨U,ho,hs,h⟩ := p.germ
    obtain ⟨V,hv,ht,j⟩ := q.germ
    exact ⟨U ∩ V,ho.inter hv,subset_inter hs ht,fun x hx =>
      (congrArg q.f (h hx.1)).trans (j hx.2)⟩⟩

theorem ofIsotopy (C : Cobordism A L) (p : unitInterval → Framing L 1 d)
    (hp : Isotopy p) : ∃ l : Lift C, ∀ x, l.g ((p 0).a x) = (p 1).a x := by
  obtain ⟨H,_,hh,_,_,_,move⟩ := Surgery.extendAttachment p hp univ isOpen_univ (fun _ _ => mem_univ _)
  obtain ⟨J,K,_⟩ := DCollar.disjoint C.incoming C.outgoing C.separate
  let c : Collared C := ⟨J,K⟩
  let : CompactSpace C.W.X := C.compact
  obtain ⟨F,χ,r,δ,hχ,hδ,hdr,hr,h1,h0,hj,hout,hfix⟩ := lift c hh
  obtain ⟨E,hE,he⟩ := lift_homeo c.right.product hh hχ F hj (off_collar c hh hr h0 hj hout)
  obtain ⟨e,ee,hs⟩ := endMap hh
  have top (x) : E (C.outgoing.map x) = C.outgoing.map (e x) := by
    have t := hj x ⟨0,le_rfl,c.right.pos⟩
    rw [c.right.base,show χ (0:ℝ) = 1 from h1 0 hδ.le,c.right.base] at t
    rw [hE,ee]; exact t
  refine ⟨⟨e,E,(smooth_equiv (W := L.toBody) hs).1,(smooth_equiv he).1,top,?_⟩,
    fun x => (ee _).trans (move 1 x)⟩
  obtain ⟨ε,hε,hx⟩ := hfix
  refine ⟨c.left.j '' {p | p.2.val < ε},c.left.product.1.isOpenMap _ (isOpen_lt
    (by fun_prop) continuous_const),?_,?_⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨(x,⟨0,le_rfl,c.left.pos⟩),hε,c.left.base x⟩
  · rintro _ ⟨⟨x,t⟩,ht,rfl⟩
    rw [hE]
    exact hx x t ht

abbrev Side := HandleData.Sphere 1
def center (v : Side) (d : ℕ) : Wall 1 d := (v,⟨0,by simp⟩)

def pushFrame (e : Framing L 1 d) (g : L.X ≃ₜ L.X)
    (hg : IsDiffeomorphism L.smooth L.smooth g) : Framing L 1 d :=
  ⟨e.dim,g ∘ e.a,g.isEmbedding.comp e.emb,fun p n s i x hx =>
    (e.smooth p n s i x hx).trans (DGlue.diffeoPlots hg (e.a ∘ i) x)⟩

def FramedAt (L : Closed.{u} d) (S : Set L.X) (x : L.X) : Prop :=
  ∃ (e : Framing L 1 d) (v : Side), e.a (center v d) = x ∧ S ⊆ attaching e

theorem FramedAt.map {S : Set L.X} {x : L.X} (h : FramedAt L S x) (g : L.X ≃ₜ L.X)
    (hg : IsDiffeomorphism L.smooth L.smooth g) (fix : EqOn g id S) :
    FramedAt L S (g x) := by
  obtain ⟨e,v,rfl,h⟩ := h
  refine ⟨pushFrame e g hg,v,rfl,?_⟩
  intro y hy
  obtain ⟨p,hp,rfl⟩ := h hy
  exact ⟨p,hp,fix hy⟩

theorem moveLocal (C : Cobordism A L) {S : Set L.X} {x : L.X}
    (h : FramedAt L S x) (hx : x ∉ S) :
    ∀ᶠ y in 𝓝 x, ∃ l : Lift C, l.g x = y ∧ EqOn l.g id S := by
  classical
  obtain ⟨e,v,rfl,hs⟩ := h
  have ne : ∀ᶠ y in 𝓝 (e.a (center v d)), y ∈ e.a '' {p | ‖p.2.val‖ < 1} :=
    (Surgery.open_foot e).eventually_mem ⟨_,by simp [center],rfl⟩
  have hside : ∀ᶠ p in 𝓝 (center v d), p.1 = v :=
    continuous_fst.continuousAt.eventually ((isOpen_discrete {v}).eventually_mem (mem_singleton v))
  obtain ⟨T,ht,he⟩ := (e.emb.toIsInducing.nhds_eq_comap (center v d) ▸ hside :
    {p : Wall 1 d | p.1 = v} ∈ Filter.comap e.a (𝓝 (e.a (center v d))))
  filter_upwards [ne,ht] with y hy hy'
  obtain ⟨⟨w,p⟩,hp,rfl⟩ := hy
  have hw : w = v := he (show (w,p) ∈ e.a ⁻¹' T from hy')
  subst w
  let z : Side → Disk d := fun u => if u = v then p else ⟨0,by simp⟩
  have hz (u) : ‖(z u).val‖ < 1 := by
    unfold z
    split
    · exact hp
    · simp
  obtain ⟨a,ha,h0,h1⟩ := shiftPath e z hz
  obtain ⟨l,hl⟩ := ofIsotopy C a ha
  rw [h0,h1] at hl
  refine ⟨l,(hl _).trans (congrArg e.a ?_),?_⟩
  · exact Prod.ext rfl (Subtype.ext (by simp [center,shiftBoth,shift,z]))
  · intro y hy
    obtain ⟨⟨w,q⟩,hq,rfl⟩ := hs hy
    have hw : w ≠ v := by
      rintro rfl
      exact hx ((show (w,q) = center w d from Prod.ext rfl (Subtype.ext hq)) ▸ hy)
    exact (hl _).trans (congrArg e.a (show shiftBoth z 1 (w,q) = (w,q) from
      Prod.ext rfl (Subtype.ext (by simp [shiftBoth,shift,z,hw]))))

theorem moveInto (h : Built P) {S : Set P.M.X} (closed : IsClosed S) (safe : S ⊆ exterior P)
    {x : P.M.X} (hx : FramedAt P.M S x) :
    ∃ l : Lift P.low, l.g x ∈ exterior P ∧ EqOn l.g id S := by
  let bad := {y : P.M.X | FramedAt P.M S y ∧
    ¬∃ l : Lift P.low, l.g y ∈ exterior P ∧ EqOn l.g id S}
  have off (y) (hy : y ∈ bad) : y ∉ exterior P :=
    fun he => hy.2 ⟨Lift.refl P.low,he,fun _ _ => rfl⟩
  have ho : IsOpen bad := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    filter_upwards [moveLocal P.low hy.1 (fun hs => off y hy (safe hs))] with z hz
    obtain ⟨l,rfl,fix⟩ := hz
    refine ⟨hy.1.map _ l.hg fix,?_⟩
    rintro ⟨k,he,hk⟩
    exact hy.2 ⟨l.thenDo k,he,fun u hu => (congrArg k.g (fix hu)).trans (hk hu)⟩
  have hc : IsClosed bad := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    by_cases he : y ∈ exterior P
    · exact mem_of_superset ((exteriorOpen h).mem_nhds he) fun z hz hz' => off z hz' hz
    have n : y ∈ Sᶜ := fun hs => he (safe hs)
    by_cases hf : FramedAt P.M S y
    · obtain ⟨l,hl,hfix⟩ := not_not.mp (fun hn => hy ⟨hf,hn⟩ :
          ¬¬∃ l : Lift P.low, l.g y ∈ exterior P ∧ EqOn l.g id S)
      filter_upwards [((exteriorOpen h).preimage l.g.continuous).mem_nhds hl] with z hz
      exact fun hb => hb.2 ⟨l,hz,hfix⟩
    · filter_upwards [MovePoints.nearby P.M.smooth P.M.closed.2 closed.isOpen_compl y n] with z hz
      obtain ⟨f,⟨hs,g,hg,a,b⟩,rfl,K,_,hk,fix⟩ := hz
      let e : P.M.X ≃ₜ P.M.X := ⟨⟨f,g,a,b⟩,continuous_iff_continuousAt.mpr fun w => (hs w).1,
        continuous_iff_continuousAt.mpr fun w => (hg w).1⟩
      intro hb
      have h' := hb.1.map e.symm ⟨hg,f,hs,b,a⟩ (fun u hu =>
        e.symm_apply_eq.mpr (fix u (fun hK => hk hK hu)).symm)
      exact hf ((show e.symm (f y) = y from a _ ) ▸ h')
  by_contra hn
  obtain ⟨y,hy,hz⟩ := exteriorMeets h ⟨hc,ho⟩ ⟨x,hx,hn⟩
  exact off y hy hz

theorem movedCenters (h : Built P) (e : Framing P.M 1 d) :
    ∃ l : Lift P.low, attaching (pushFrame e l.g l.hg) ⊆ exterior P := by
  let v : Side := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
  let w : Side := ⟨EuclideanSpace.single 0 (-1 : ℝ),by simp⟩
  have either (u : Side) : u = v ∨ u = w := by
    rcases signCases u with h|h
    · exact Or.inl (signExt (by simp [v,h]))
    · exact Or.inr (signExt (by simp [w,h]))
  obtain ⟨l,hl,_⟩ := moveInto h isClosed_empty (empty_subset _)
    (show FramedAt P.M ∅ (e.a (center v d)) from ⟨e,v,rfl,empty_subset _⟩)
  have := P.M.smooth.topologicalManifold.hausdorff
  obtain ⟨k,hk,hfix⟩ := moveInto h isClosed_singleton (singleton_subset_iff.mpr hl)
    (show FramedAt P.M {l.g (e.a (center v d))} (l.g (e.a (center w d))) from
      ⟨pushFrame e l.g l.hg,w,rfl,singleton_subset_iff.mpr ⟨center v d,rfl,rfl⟩⟩)
  refine ⟨l.thenDo k,?_⟩
  rintro _ ⟨⟨u,p⟩,hp,rfl⟩
  have ep : (u,p) = center u d := Prod.ext rfl (Subtype.ext hp)
  rw [ep]
  rcases either u with rfl|rfl
  · change k.g (l.g (e.a (center v d))) ∈ exterior P
    rw [hfix (mem_singleton _)]
    exact hl
  · exact hk

theorem clearFeet (shrink : shrinkType.{u}) (h : Built P) (e : Framing P.M 1 d) :
    ∃ (c : Framing P.M 1 d) (l : Lift P.low), Clear P c ∧ l.g ∘ e.a = c.a := by
  obtain ⟨l,hl⟩ := movedCenters h e
  let a := pushFrame e l.g l.hg
  obtain ⟨r,hr,⟨j,hj,h0,path⟩,small⟩ := shrink a _ (exteriorOpen h) hl
  obtain ⟨k,hk⟩ := ofIsotopy P.low j hj
  rw [h0] at hk
  refine ⟨j 1,l.thenDo k,?_,funext hk⟩
  intro m hm
  apply disjoint_left.mpr
  rintro _ ⟨p,rfl⟩
  obtain ⟨q,hq,eq⟩ := path 1 p
  have hq' : ‖q.val‖ ≤ r := by
    simp only [hq,show (1 : unitInterval).val = (1 : ℝ) from rfl,sub_self,one_mul,
      zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1]
    exact mul_le_of_le_one_right hr.1.le p.2.property
  rw [Function.comp_apply,eq]
  exact small (p.1,q) hq' m hm
end Motion

section Compression
open Topology Filter
open scoped NNReal ContDiff
open private MovePoints.perturb from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
attribute [local instance] Surgery.Radial.sphereCompact Surgery.Radial.ballCompact
variable {r s : ℝ}

private theorem normSquare (x : Plane) : x ∈ square r ↔ ‖x‖ < r := by
  simp [square,Prod.norm_def,Real.norm_eq_abs]

private theorem contractOnce (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hs : 0 < s) (hr : s < r) :
    ∃ (e : E ≃ₜ E) (c : ℝ), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      0 < c ∧ c < 1 ∧ (∀ x, r ≤ ‖x‖ → e x = x) ∧
      (∀ x, ∃ t : ℝ, 0 < t ∧ e x = t • x) ∧
      ∀ x, ‖x‖ ≤ s → ‖e x‖ = c * ‖x‖ := by
  let b : ContDiffBump (0 : E) := ⟨s,r,hs,hr⟩
  let g : E → E := fun x => b x • x
  have hg : ContDiff ℝ ∞ g := b.contDiff.smul contDiff_id
  have hk : HasCompactSupport g := b.hasCompactSupport.smul_right (f' := id)
  obtain ⟨K,hK⟩ := hg.lipschitzWith_of_hasCompactSupport hk (by simp)
  obtain ⟨u,hu,hsmall⟩ := exists_between (show (0:ℝ) < ((K:ℝ)+1)⁻¹ by positivity)
  have hku : u * ((K:ℝ)+1) < 1 := by
    simpa [one_div] using (lt_div_iff₀ (by positivity : (0:ℝ) < K+1)).mp (show u < 1 / ((K:ℝ)+1) by simpa using hsmall)
  have hle : u < 1 := by nlinarith [show 0 ≤ u*(K:ℝ) by positivity]
  have hl : LipschitzWith (‖-u‖₊ * K) (fun x => (-u) • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm,NNReal.coe_mul,coe_nnnorm,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hK.dist_le_mul x y) (norm_nonneg _)
  have hlt : ‖-u‖₊ * K < 1 := by
    rw [← NNReal.coe_lt_coe,NNReal.coe_mul,coe_nnnorm,norm_neg,Real.norm_eq_abs,abs_of_pos hu,
      NNReal.coe_one]
    nlinarith
  obtain ⟨e,he,hi,eq⟩ := MovePoints.perturb (g := fun x => (-u) • g x) ((contDiff_const (c := -u)).smul hg) hl hlt
  have form (x : E) : e x = (1-u*b x) • x := by
    rw [eq]
    unfold g
    rw [smul_smul,neg_mul,neg_smul,sub_smul,one_smul,sub_eq_add_neg]
  refine ⟨e,1-u,he,hi,sub_pos.mpr hle,sub_lt_self _ hu,?_,?_,?_⟩
  · intro x hx
    rw [form,b.zero_of_le_dist (by rw [dist_zero_right]; exact hx),mul_zero,sub_zero,one_smul]
  · intro x
    exact ⟨_,sub_pos.mpr ((mul_le_of_le_one_right hu.le b.le_one).trans_lt hle),form x⟩
  · intro x hx
    rw [form,b.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact hx),
      mul_one,norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr hle)]

private theorem compress (hs : 0 < s) (hr : s < r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (e : Plane ≃ₜ Plane), ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      (∀ x, r ≤ ‖x‖ → e x = x) ∧ (∀ x, ∃ t : ℝ, 0 < t ∧ e x = t • x) ∧
      ∀ x, ‖x‖ ≤ s → ‖e x‖ < δ := by
  obtain ⟨e,c,he,hi,hc,hl,fix,pos,eq⟩ := contractOnce Plane hs hr
  have iter (n : ℕ) : ∃ f : Plane ≃ₜ Plane, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      (∀ x, r ≤ ‖x‖ → f x = x) ∧ (∀ x, ∃ t : ℝ, 0 < t ∧ f x = t • x) ∧
      ∀ x, ‖x‖ ≤ s → ‖f x‖ = c^n * ‖x‖ := by
    induction n with
    | zero => exact ⟨Homeomorph.refl _,contDiff_id,contDiff_id,fun _ _ => rfl,
        fun x => ⟨1,one_pos,(one_smul _ x).symm⟩,fun x _ => by simp⟩
    | succ n ih =>
      obtain ⟨f,hf,hg,h₁,h₂,h₃⟩ := ih
      refine ⟨f.trans e,he.comp hf,hg.comp hi,fun x hx => by
        simp only [Homeomorph.trans_apply,h₁ x hx,fix x hx],?_,?_⟩
      · intro x
        obtain ⟨t,ht,h⟩ := h₂ x
        obtain ⟨u,hu,k⟩ := pos (f x)
        exact ⟨u*t,mul_pos hu ht,k.trans (by rw [h,mul_smul])⟩
      · intro x hx
        have hfx : ‖f x‖ ≤ s := by
          rw [h₃ x hx]
          exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc.le hl.le)).trans hx
        rw [Homeomorph.trans_apply,eq _ hfx,h₃ x hx,pow_succ']
        ring
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ hs) hl
  obtain ⟨f,hf,hg,h₁,h₂,h₃⟩ := iter n
  refine ⟨f,hf,hg,h₁,h₂,fun x hx => ?_⟩
  rw [h₃ x hx]
  exact (mul_le_mul_of_nonneg_left hx (pow_nonneg hc.le n)).trans_lt ((lt_div_iff₀ hs).mp hn)

open Surgery.Remark
private theorem extendChart {n : ℕ} {W : Body.{u} n} [CompactSpace W.X]
    {X : Type} [TopologicalSpace X] {Q : Plots X} {j : X → W.X}
    (hj : openProduct Q (charts W.smooth) j)
    (e : X ≃ₜ X) (he : Preserves Q Q e)
    {K : Set X} (hk : IsCompact K) (hf : ∀ p ∉ K, e p = p) :
    ∃ f : W.X ≃ₜ W.X, IsDiffeomorphism W.smooth W.smooth f ∧
      (∀ p, f (j p) = j (e p)) ∧ EqOn f id (j '' K)ᶜ := by
  classical
  have := W.smooth.topologicalManifold.hausdorff
  let i := Equiv.ofInjective j hj.1.injective
  let F := (show Equiv.Perm X from e.toEquiv).extendDomain i
  have eq (p) : F (j p) = j (e p) := (show Equiv.Perm X from e.toEquiv).extendDomain_apply_image i p
  have away : EqOn F id (j '' K)ᶜ := by
    intro x hx
    by_cases h : x ∈ range j
    · obtain ⟨p,rfl⟩ := h
      rw [eq,hf p (fun hp => hx ⟨p,hp,rfl⟩)]
      rfl
    exact (show Equiv.Perm X from e.toEquiv).extendDomain_apply_not_subtype i h
  have germ (x) (hx : x ∉ range j) : F =ᶠ[𝓝 x] id :=
    ((hk.image hj.1.continuous).isClosed.isOpen_compl.eventually_mem
      (show x ∉ j '' K from fun h => hx (image_subset_range _ _ h))).mono fun _ h => away h
  have cf : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x ∈ range j
    · obtain ⟨p,rfl⟩ := h
      apply hj.1.continuousAt_iff.mp
      rw [show F ∘ j = j ∘ e from funext eq]
      exact (hj.1.continuous.comp e.continuous).continuousAt
    exact continuousAt_id.congr (germ x h).symm
  let E := cf.homeoOfEquivCompactToT2
  refine ⟨E,(Surgery.CollarLift.smooth_equiv (W := W) (e := E) ?_).1,eq,away⟩
  intro _ m S g x _
  have back : ContinuousAt (E ∘ g) x → ContinuousAt g x :=
    E.isEmbedding.continuousAt_iff.mpr
  by_cases h : g x ∈ range j
  · obtain ⟨p,hp⟩ := h
    have : Nonempty X := ⟨p⟩
    let a := Function.invFun j ∘ g
    have aux (cg : ContinuousAt g x) :
        charts W.smooth S g x ↔ charts W.smooth S (E ∘ g) x := by
      have h₁ : j ∘ a =ᶠ[𝓝 x] g := by
        filter_upwards [cg.preimage_mem_nhds (hj.1.isOpen_range.mem_nhds
          (show g x ∈ range j from ⟨p,hp⟩))] with y hy
        exact Function.invFun_eq hy
      have h₂ : j ∘ e ∘ a =ᶠ[𝓝 x] E ∘ g :=
        h₁.mono fun y hy => (eq (a y)).symm.trans (congrArg E hy)
      have iff' {l r : S → W.X} (h : l =ᶠ[𝓝 x] r) :
          charts W.smooth S l x ↔ charts W.smooth S r x :=
        ⟨fun u => CollarComparison.charts_congr u h,fun u => CollarComparison.charts_congr u h.symm⟩
      exact (iff' h₁).symm.trans (((hj.2 _ m S a x rfl).symm.trans
        ((he _ m S a x rfl).trans (hj.2 _ m S (e ∘ a) x rfl))).trans (iff' h₂))
    exact ⟨fun u => (aux u.1).mp u,fun u => (aux (back u.1)).mpr u⟩
  have eg (cg : ContinuousAt g x) : E ∘ g =ᶠ[𝓝 x] g := cg.eventually (germ _ h)
  exact ⟨fun u => CollarComparison.charts_congr u (eg u.1).symm,
    fun u => CollarComparison.charts_congr u (eg (back u.1))⟩

variable {k q : ℕ}

private theorem planePreserves (e : Plane ≃ₜ Plane) (he : ContDiff ℝ ∞ e)
    (hi : ContDiff ℝ ∞ e.symm) (h : ∀ x, x ∈ leftHalf r ↔ e x ∈ leftHalf r) :
    Preserves (seamPlots k q (leftHalf r)) (seamPlots k q (leftHalf r))
      ((Homeomorph.refl (Rim k q)).prodCongr (e.subtype h)) := by
  intro p n S i x _
  constructor
  · rintro ⟨U,ho,hx,G,hG,eg⟩
    refine ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,e (G y).2.2),
      hG.fst.prodMk (hG.snd.fst.prodMk (he.comp_contDiffOn hG.snd.snd)),?_⟩
    filter_upwards [eg] with y hy
    rw [hy]; rfl
  · rintro ⟨U,ho,hx,G,hG,eg⟩
    refine ⟨U,ho,hx,fun y => ((G y).1,(G y).2.1,e.symm (G y).2.2),
      hG.fst.prodMk (hG.snd.fst.prodMk (hi.comp_contDiffOn hG.snd.snd)),?_⟩
    filter_upwards [eg] with y hy
    rw [hy]
    exact Prod.ext rfl (Prod.ext rfl (e.symm_apply_apply _))

private theorem compactHalf {t : ℝ} (ht : t < r) :
    IsCompact {x : leftHalf r | ‖x.val‖ ≤ t} := by
  rw [Subtype.isCompact_iff,show Subtype.val '' {x : leftHalf r | ‖x.val‖ ≤ t} =
    Metric.closedBall (0 : Plane) t ∩ {y | 0 ≤ y.1} by
      ext x
      rw [mem_inter_iff,Metric.mem_closedBall,dist_zero_right]
      constructor
      · rintro ⟨p,hp,rfl⟩
        exact ⟨hp,p.property.2⟩
      · rintro ⟨h,h'⟩
        exact ⟨⟨x,(normSquare x).mpr (h.trans_lt ht),h'⟩,h,rfl⟩]
  exact (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_fst)

private theorem compressChart {W : Body.{u} (d+1)} [CompactSpace W.X]
    {j : Rim k q × leftHalf r → W.X}
    (hj : openProduct (seamPlots k q _) (charts W.smooth) j)
    (hs : 0 < s) (hr : s < r) {U : Set W.X} (hu : IsOpen U)
    (center : ∀ p, p.2.val = (0,0) → j p ∈ U) :
    ∃ (f : W.X ≃ₜ W.X) (V : Set W.X), IsDiffeomorphism W.smooth W.smooth f ∧
      IsOpen V ∧ (range j)ᶜ ⊆ V ∧ EqOn f id V ∧
      (∀ p, p.2.val ∈ square s → f (j p) ∈ U) ∧
      ∀ S : Set W.X, (∀ p, j p ∈ S ↔ p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2) → MapsTo f S S := by
  have := W.smooth.topologicalManifold.hausdorff
  have hr' := hs.trans hr
  let z : leftHalf r := ⟨0,(normSquare _).mpr (by simpa using hr'),le_rfl⟩
  have sub : (univ : Set (Rim k q)) ×ˢ {z} ⊆ j ⁻¹' U := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = z at hy
    subst y
    exact center _ rfl
  obtain ⟨A,B,_,hb,ha,hz,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (hu.preimage hj.1.continuous) sub
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhds_iff.mp (hb.mem_nhds (hz (mem_singleton _)))
  obtain ⟨t,hst,htr⟩ := exists_between hr
  obtain ⟨e,he,hi,fix,pos,small⟩ := compress hs hst hδ
  have iff' (x) : x ∈ leftHalf r ↔ e x ∈ leftHalf r := by
    by_cases hx : t ≤ ‖x‖
    · rw [fix _ hx]
    have h' : ‖e x‖ < t := lt_of_not_ge fun hn =>
      hx (by rwa [← e.injective (fix _ hn)] )
    have h₁ := (normSquare x).mpr ((lt_of_not_ge hx).trans htr)
    have h₂ := (normSquare (e x)).mpr (h'.trans htr)
    change x ∈ square r ∧ 0 ≤ x.1 ↔ e x ∈ square r ∧ 0 ≤ (e x).1
    rw [and_iff_right h₁,and_iff_right h₂]
    obtain ⟨a,hp,eq⟩ := pos x
    rw [eq,Prod.smul_fst,smul_eq_mul,mul_nonneg_iff_of_pos_left hp]
  let K := (univ : Set (Rim k q)) ×ˢ {x : leftHalf r | ‖x.val‖ ≤ t}
  have hk : IsCompact K := isCompact_univ.prod (compactHalf htr)
  let E := (Homeomorph.refl (Rim k q)).prodCongr (e.subtype iff')
  have off (p) (hp : p ∉ K) : E p = p :=
    Prod.ext rfl (Subtype.ext (fix _ (le_of_not_ge fun hh => hp ⟨mem_univ _,hh⟩)))
  obtain ⟨f,hf,eq,away⟩ := extendChart (W := W) hj E (planePreserves e he hi iff') hk off
  refine ⟨f,_,hf,(hk.image hj.1.continuous).isClosed.isOpen_compl,
    compl_subset_compl.mpr (image_subset_range _ _),away,?_,?_⟩
  swap
  · intro S hS x hx
    by_cases h : x ∈ range j
    · obtain ⟨p,rfl⟩ := h
      rw [eq,hS]
      obtain ⟨a,hp,ep⟩ := pos p.2.val
      obtain ⟨h₁,h₂⟩ := (hS _).mp hx
      change (e p.2.val).1 = 0 ∧ 0 ≤ (e p.2.val).2
      rw [ep,Prod.smul_fst,Prod.smul_snd,h₁,smul_zero]
      exact ⟨rfl,mul_nonneg hp.le h₂⟩
    rw [away (show x ∈ (j '' K)ᶜ from fun hh => h (image_subset_range _ _ hh))]
    exact hx
  intro p hp
  rw [eq]
  refine h (a := E p) ⟨ha (mem_univ _),hδ' ?_⟩
  change dist (e p.2.val) (0:Plane) < δ
  rw [dist_zero_right]
  exact small _ ((normSquare _).mp hp).le

variable {C : Cobordism A L} {M : Closed.{u} d} {D : Cobordism A M}
  {a : Framing L k q}

private theorem notInteriorWall (p : Wall k q) {U : Set (Handle k q)}
    (ho : IsOpen U) (hp : wall p ∈ U) (hs : U ⊆ range wall) : False := by
  let i : unitInterval → Handle k q := fun t =>
    (⟨t.val • p.1.val,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,
      p.1.property,mul_one]; exact t.property.2⟩,p.2)
  have ci : Continuous i := by unfold i; fun_prop
  have hi : i 1 = wall p := Prod.ext (Subtype.ext (one_smul ℝ _)) rfl
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp ((ho.preimage ci).mem_nhds
    (show (1 : unitInterval) ∈ i ⁻¹' U by rw [mem_preimage,hi]; exact hp))
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min zero_lt_one hδ)
  let t : unitInterval := ⟨1-w,sub_nonneg.mpr (hw'.le.trans (min_le_left _ _)),sub_le_self _ hw.le⟩
  have close : dist t 1 < δ := by
    change dist (1-w) (1:ℝ) < δ
    rw [Real.dist_eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos hw]
    exact hw'.trans_le (min_le_right _ _)
  obtain ⟨z,hz⟩ := hs (hd (a := t) close)
  have h : z.1.val = t.val • p.1.val := congrArg (fun v : Handle k q => v.1.val) hz
  have hn := congrArg norm h
  rw [z.1.property,norm_smul,Real.norm_eq_abs,abs_of_nonneg t.property.1,p.1.property,mul_one] at hn
  exact (sub_lt_self (1:ℝ) hw).ne hn.symm

private theorem inFoot (s : Step C.outgoing D.outgoing a)
    (p : Rim k q × leftHalf s.glue.rounding.radius) :
    s.glue.rounding.left p ∈ range (C.outgoing.map ∘ a.a) ↔
      p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2 := by
  let R := s.glue.rounding
  constructor
  · rintro ⟨z,hz⟩
    have eq : R.left p = C.outgoing.map (a.a z) := hz.symm
    have h₀ := (R.leftFace p).mp (eq.symm ▸
      (show C.outgoing.map (a.a z) ∈ boundary C.W.smooth from (C.outgoing.incl _).property))
    refine ⟨h₀,le_of_not_gt fun hn => ?_⟩
    let U := {w : Rim k q × R.domain | (R.change.symm w.2).val.2 < 0}
    have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have h : s.glue.block (wall z) ∈ R.chart '' U := by
      let y : angle R.radius := ⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩
      refine ⟨(p.1,R.change y),?_,(R.oldChart p).symm.trans ?_⟩
      · change (R.change.symm (R.change y)).val.2 < 0
        rw [Homeomorph.symm_apply_apply]
        exact hn
      exact (s.glue.meet _ _).mpr ⟨z,hz,rfl⟩
    apply notInteriorWall z ((R.product.1.isOpenMap U ho).preimage s.glue.blockEmb.continuous) h
    rintro v ⟨⟨b,w⟩,hw,he⟩
    let y := R.change.symm w
    have hy : 0 ≤ y.val.1 := y.property.2.resolve_right (not_le.mpr hw)
    let l : Rim k q × leftHalf R.radius := (b,⟨y.val,y.property.1,hy⟩)
    have hm : s.glue.old (R.left l) = s.glue.block v := by
      refine (R.oldChart l).trans ?_
      change R.chart (b,R.change (R.change.symm w)) = _
      rw [Homeomorph.apply_symm_apply]
      exact he
    obtain ⟨u,_,hu⟩ := (s.glue.meet _ _).mp hm
    exact ⟨u,hu⟩
  · rintro ⟨h₀,h₁⟩
    let w : Rim k q × quadrant R.radius :=
      (p.1,⟨p.2.val,p.2.property.1,h₀.le,h₁⟩)
    have hm : s.glue.old (R.left p) = s.glue.block (R.right w) :=
      (R.oldChart p).trans (R.blockChart w).symm
    obtain ⟨u,hu,_⟩ := (s.glue.meet _ _).mp hm
    exact ⟨u,hu⟩

private theorem inChart (s : Step C.outgoing D.outgoing a) {x : C.W.X}
    (hx : s.glue.old x ∈ s.glue.rounding.zone) :
    ∃ p, s.glue.rounding.left p = x ∧ p.2.val ∈ square s.glue.rounding.support := by
  let R := s.glue.rounding
  obtain ⟨⟨v,y⟩,hs,he⟩ := hx
  let p := R.change.symm y
  have hy : R.chart (v,R.change p) = s.glue.old x := by
    rw [show R.change p = y from R.change.apply_symm_apply _]; exact he
  by_cases h : 0 ≤ p.val.1
  · let z : Rim k q × leftHalf R.radius := (v,⟨p.val,p.property.1,h⟩)
    exact ⟨z,s.glue.oldEmb.injective ((R.oldChart z).trans hy),hs⟩
  · let z : Rim k q × quadrant R.radius :=
      (v,⟨p.val,p.property.1,(le_of_not_ge h),p.property.2.resolve_left h⟩)
    obtain ⟨w,_,hw⟩ := (s.glue.meet _ _).mp ((R.blockChart z).trans hy).symm
    exact (h ((R.rightWall z).mp ⟨w,hw⟩).ge).elim

private theorem restrictBoundary (C : Cobordism A L) (f : C.W.X ≃ₜ C.W.X)
    (hf : IsDiffeomorphism C.W.smooth C.W.smooth f)
    (germ : ∃ U, IsOpen U ∧ range C.incoming.map ⊆ U ∧ EqOn f id U) :
    ∃ l : Lift C, l.f = f := by
  have bd (x) : f x ∈ boundary C.W.smooth ↔ x ∈ boundary C.W.smooth :=
    diffeomorph_boundary_iff C.W.smooth C.W.smooth ⟨f.toEquiv,hf.1,(inverseSmooth hf).1⟩ x
  have iff' (x : C.W.X) :
      x ∈ range C.outgoing.map ↔ x ∈ boundary C.W.smooth ∧ x ∉ range C.incoming.map := by
    constructor
    · rintro ⟨v,rfl⟩
      refine ⟨(C.outgoing.incl v).property,?_⟩
      rintro ⟨w,hw⟩
      exact disjoint_left.mp C.separate ⟨w,Subtype.ext hw⟩ (mem_range_self v)
    · rintro ⟨hx,hn⟩
      have h : (⟨x,hx⟩ : boundary C.W.smooth) ∈ range C.incoming.incl ∪ range C.outgoing.incl :=
        C.cover.symm ▸ mem_univ _
      rcases h with ⟨w,hw⟩|⟨v,hv⟩
      · exact (hn ⟨w,congrArg Subtype.val hw⟩).elim
      exact ⟨v,congrArg Subtype.val hv⟩
  have iff'' (x) : x ∈ range C.outgoing.map ↔ f x ∈ range C.outgoing.map := by
    rw [iff',iff',bd]
    obtain ⟨_,_,hs,h⟩ := germ
    have fix (y) (hy : y ∈ range C.incoming.map) : f y = y := h (hs hy)
    refine and_congr_right fun _ => not_congr ⟨fun hx => (fix _ hx).symm ▸ hx,fun hx => ?_⟩
    exact f.injective (fix _ hx) ▸ hx
  have := L.closed.1
  have := C.W.smooth.topologicalManifold.hausdorff
  let F := C.outgoing
  have emb : IsEmbedding F.map :=
    ((continuous_iff_continuousAt.mpr fun x => ((faceParam F).sm x).1).isClosedEmbedding
      (faceParam F).inj).isEmbedding
  let i := emb.toHomeomorph
  let g := (i.trans (f.subtype iff'')).trans i.symm
  have top (x) : f (C.outgoing.map x) = C.outgoing.map (g x) :=
    (congrArg Subtype.val (i.apply_symm_apply ((f.subtype iff'') (i x)))).symm
  have sm : Preserves (charts L.smooth) (charts L.smooth) g := by
    intro _ n S j x _
    have eq : f ∘ F.map ∘ j = F.map ∘ g ∘ j := funext fun y => top (j y)
    have h := DGlue.diffeoPlots hf (F.map ∘ j) x
    rw [eq] at h
    exact (Prepared.paramPlots (faceParam F) emb j x).trans (h.trans
      (Prepared.paramPlots (faceParam F) emb (g ∘ j) x).symm)
  exact ⟨⟨g,f,(Surgery.CollarLift.smooth_equiv (W := L.toBody) sm).1,hf,top,germ⟩,rfl⟩

private theorem compressStep (s : Step C.outgoing D.outgoing a) {U : Set C.W.X}
    (ho : IsOpen U) (sub : range (C.outgoing.map ∘ a.a) ⊆ U) :
    ∃ l : Lift C, MapsTo l.f (range (C.outgoing.map ∘ a.a)) (range (C.outgoing.map ∘ a.a)) ∧
      ∀ x, s.glue.old x ∈ s.glue.rounding.zone → l.f x ∈ U := by
  have := C.compact
  let R := s.glue.rounding
  have center (p : Rim k q × leftHalf R.radius) (hp : p.2.val = (0,0)) : R.left p ∈ U :=
    sub ((inFoot s p).mpr (by change p.2.val.1 = 0 ∧ 0 ≤ p.2.val.2; rw [hp]; exact ⟨rfl,le_rfl⟩))
  obtain ⟨f,V,hf,hv,hsub,hfix,hsmall,hmap⟩ :=
    compressChart (W := C.W) R.leftProduct R.pos R.small ho center
  have base : range C.incoming.map ⊆ V := by
    apply Subset.trans _ hsub
    rintro _ ⟨x,rfl⟩ ⟨p,hp⟩
    have hb : R.left p ∈ boundary C.W.smooth := hp.symm ▸
      (show C.incoming.map x ∈ boundary C.W.smooth from (C.incoming.incl _).property)
    obtain ⟨y,hy⟩ := rimSide s p hb
    exact disjoint_left.mp C.separate (mem_range_self x) ⟨y,Subtype.ext (hy.trans hp)⟩
  obtain ⟨l,rfl⟩ := restrictBoundary C f hf ⟨V,hv,base,hfix⟩
  refine ⟨l,hmap _ (inFoot s),fun x hx => ?_⟩
  obtain ⟨p,rfl,hp⟩ := inChart s hx
  exact hsmall p hp

/-- Use the identity on handle coordinates and carry the old summand by the
compressing diffeomorphism. The target body and its chart are unchanged. -/
private theorem transferStep {a : Framing L 1 d} (s : Step C.outgoing D.outgoing a)
    (l : Lift C) :
    ∃ t : Step C.outgoing D.outgoing (pushFrame a l.g l.hg),
      t.glue.old = s.glue.old ∘ l.f.symm ∧ t.glue.rounding.zone = s.glue.rounding.zone := by
  let c := pushFrame a l.g l.hg
  have foot : l.f.symm ∘ C.outgoing.map ∘ c.a = C.outgoing.map ∘ a.a := by
    funext p
    exact l.f.symm_apply_eq.mpr (l.top _).symm
  obtain ⟨v,hv,hz,hb⟩ := pullAttachment (W := C.W) s.glue (inverseSmooth l.hf) foot
  let R : AttachTransport.Change 1 d :=
    ⟨Homeomorph.refl _,Homeomorph.refl _,fun _ _ _ _ _ _ => Iff.rfl,
      fun _ _ _ _ _ _ => Iff.rfl,fun _ => rfl,fun _ => Iff.rfl⟩
  have hs : Preserves (charts L.smooth) (charts L.smooth) l.g :=
    fun _ _ _ i x _ => DGlue.diffeoPlots l.hg i x
  obtain ⟨E,hE,hE'⟩ := replacement (b := c) R l.g (fun _ => rfl) hs s.endMap
  refine ⟨⟨v,E,?_,?_⟩,hv,hz⟩
  · intro x
    rw [hE,s.oldEnd,hv,Function.comp_apply]
    apply congrArg s.glue.old
    apply l.f.injective
    rw [l.top,Homeomorph.apply_symm_apply]
    exact congrArg C.outgoing.map (l.g.apply_symm_apply _)
  · intro p
    rw [hE',s.newEnd,hb]
    rfl

theorem placement (orders : interchangeType.{u}) (shrink : shrinkType.{u})
    (h : Built P) (b : Framing P.M 1 d) : Nonempty (Placement P b) := by
  obtain ⟨c,m,hc,hm⟩ := clearFeet shrink h b
  obtain ⟨J,K,_⟩ := DCollar.disjoint P.low.incoming P.low.outgoing P.low.separate
  let dC : Collared P.low := ⟨J,K⟩
  have dis : Disjoint (range c.a) (range (noFoot P.M).a) := by
    apply disjoint_left.mpr
    rintro _ _ ⟨p,_⟩
    exact absurdSphere p.1
  obtain ⟨_,_,_,_,_,_,⟨M,D,s,_,_,base,_⟩,_⟩ := orders dC c (noFoot P.M) dis
  let U : Set P.low.W.X := {x | ∀ w ∈ P.marks, x ∉ range w.2}
  have := P.low.W.smooth.topologicalManifold.hausdorff
  have ho : IsOpen U := by
    unfold U
    simp only [ofPred_forall]
    exact Set.Finite.isOpen_biInter P.marks.finite_toSet fun w hw =>
      (isCompact_range (blockContinuous h w hw)).isClosed.isOpen_compl
  have sub : range (P.low.outgoing.map ∘ c.a) ⊆ U :=
    fun _ hx w hw => disjoint_left.mp (hc w hw) hx
  obtain ⟨l,hmap,hs⟩ := compressStep s ho sub
  obtain ⟨t,ht,hz⟩ := transferStep s l
  let e := pushFrame c l.g l.hg
  have clear : Clear P e := by
    intro w hw
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩
    change P.low.outgoing.map (l.g (c.a p)) ∉ range w.2
    rw [← l.top]
    exact sub (hmap (mem_range_self p)) w hw
  let k := (m.thenDo l).inv
  refine placeClear (b := b) h e clear (D := D) t ?_ ?_ k.f k.hf k.germ ?_
  · rw [ht,← base]
    obtain ⟨_,_,hin,hfix⟩ := l.germ
    funext x
    exact congrArg s.glue.old (l.f.symm_apply_eq.mpr (hfix (hin (mem_range_self x))).symm)
  · intro w hw
    rw [ht,hz]
    apply disjoint_left.mpr
    rintro _ ⟨p,rfl⟩ hp
    have hn := hs (l.f.symm (w.2 p)) hp
    rw [Homeomorph.apply_symm_apply] at hn
    exact hn w hw (mem_range_self p)
  · funext p
    change k.f (P.low.outgoing.map (l.g (c.a p))) = P.low.outgoing.map (b.a p)
    rw [k.top]
    apply congrArg P.low.outgoing.map
    exact (m.thenDo l).g.symm_apply_eq.mpr (congrArg l.g (congrFun hm p).symm)

end Compression
end JointTopology.Reorder.Grouping

namespace JointTopology.Reorder
universe u

theorem groupLow_conditional (absorb : absorbGermType.{u}) (compare : compareGermType.{u})
    (orders : Contracts.disjointOrdersType.{u}) : groupLowType.{u} := by
  intro _move shrink _pull d A B C D ks _hd h
  refine Grouping.ofPlacements absorb compare orders D ks ?_ h
  intro o P hp _ _ b
  exact Grouping.placement orders shrink hp b

end JointTopology.Reorder

section
universe manual_level0
theorem _root_.«JointTopology».«Reorder».«groupLow» : _root_.«JointTopology».«Reorder».«groupLowType».{manual_level0} :=
  @_root_.«JointTopology».«Reorder».«groupLow_conditional».{manual_level0} (@_root_.«JointTopology».«Reorder».«absorbGerm».{manual_level0}) (@_root_.«JointTopology».«Reorder».«compareGerm».{manual_level0}) (@_root_.«JointTopology».«Reorder».«disjointOrders».{manual_level0})
end
