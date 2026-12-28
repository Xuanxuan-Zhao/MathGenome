import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SCompressCollar
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import Mathlib.Topology.Connected.Clopen

noncomputable section
namespace JointTopology.CollarMotion
open private convertCollar from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
open HandleData SurgeryData Set Topology
universe u
variable {d k q : ℕ} {L M A D : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

private theorem diskCompact (k : ℕ) : CompactSpace (Disk k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.closedBall] using! isCompact_closedBall (0 : V k) 1

private theorem compactSphere (k : ℕ) : CompactSpace (HandleData.Sphere k) := by
  apply isCompact_iff_compactSpace.mp
  simpa [Metric.sphere] using! isCompact_sphere (0 : V k) 1

variable {a : Framing L k q} {B : Closed.{u} d}
/-- The entire boundary edge of the left chart stays in outgoing components. -/
theorem leftOutgoing (S : Step F G a)
    (p : Rim k q × leftHalf S.glue.rounding.radius)
    (hp : S.glue.rounding.left p ∈ boundary W.smooth) :
    S.glue.rounding.left p ∈ range F.map := by
  let R := S.glue.rounding
  have hr := R.pos.trans R.small
  have hz := (R.leftFace p).mp hp
  let I := Ioo (-R.radius) R.radius
  let z : I := ⟨0,abs_lt.mp (by simpa using hr : |(0:ℝ)| < R.radius)⟩
  let l : I → Rim k q × leftHalf R.radius := fun t =>
    (p.1,⟨(0,t.val),⟨by simpa using hr,abs_lt.mpr t.property⟩,le_rfl⟩)
  let j : I → boundary W.smooth := fun t =>
    ⟨R.left (l t),(R.leftFace _).mpr rfl⟩
  have hc : Continuous j := by
    have hl : Continuous l := by unfold l; fun_prop
    exact (R.leftProduct.1.continuous.comp hl).subtype_mk _
  have h0 : j z ∈ range F.incl := by
    let b : Rim k q × quadrant R.radius :=
      (p.1,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩)
    have eq : S.glue.old (R.left (l z)) = S.glue.block (wall (rim p.1)) := by
      rw [R.oldChart,← show R.right b = wall (rim p.1) from R.center b rfl,R.blockChart]
    obtain ⟨w,hw,_⟩ := (S.glue.meet _ _).mp eq
    exact ⟨a.a w,Subtype.ext hw⟩
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hall := (F.components.preimage hc).eq_univ ⟨z,h0⟩
  let t : I := ⟨p.2.val.2,abs_lt.mp p.2.property.1.2⟩
  obtain ⟨x,hx⟩ := show j t ∈ range F.incl from
    show t ∈ j ⁻¹' range F.incl by rw [hall]; trivial
  have eq : l t = p := Prod.ext rfl (Subtype.ext (Prod.ext hz.symm rfl))
  exact ⟨x,(congrArg Subtype.val hx).trans (congrArg R.left eq)⟩

open SmoothManifolds
theorem faceInj (F : Face W L) : Function.Injective F.map :=
  Subtype.val_injective.comp F.embedding.2.1

theorem faceEmbedding (G : Face Y M) : IsEmbedding G.map := by
  obtain ⟨e,he⟩ := G.embedding.2.2.2
  have eq : G.incl = Subtype.val ∘ e := funext fun x => (he x).symm
  unfold Face.map
  rw [eq]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp e.isEmbedding)

theorem smoothPlot {m n : ℕ} {A : Body.{u} m} {B : Body.{u} n}
    {g : A.X → B.X} (hg : IsSmooth A.smooth B.smooth g)
    {l : ℕ} {s : Set (ModelData.Euclidean l)} {p : s → A.X} {x : s}
    (hp : charts A.smooth s p x) : charts B.smooth s (g ∘ p) x := by
  refine ⟨(hg (p x)).1.comp hp.1,?_⟩
  intro b hb hx
  obtain ⟨a,ha,hx'⟩ := A.smooth.smoothStructure.property.1.1 (p x)
  have h := (hg (p x)).2 a ha b hb hx' hx
  have ext := LocalCoordinateExtension.precomp (h := p) h hp.1 rfl
  exact LocalCoordinateExtension.comp ext
    (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (a (p y)).val) x
      from hp.2 a ha hx')

theorem facePlots (F : Face W L) (z : L.X) :
    matchesAt (charts L.smooth) (charts W.smooth) F.map z := by
  have emb : IsSmoothEmbedding L.smooth W.smooth F.map :=
    TransversePreimage.smoothEmbedding_comp _ _ _ _ _ F.embedding
      (TransversePreimage.natural_boundary_embedding W.smooth F.natural F.induced)
  intro l s p x hx
  constructor
  · exact smoothPlot (A := L.toBody) (B := W) emb.1
  intro h
  have cp : ContinuousAt p x := (faceEmbedding F).isInducing.continuousAt_iff.mpr h.1
  refine ⟨cp,?_⟩
  intro a ha hx'
  obtain ⟨b,hb,hy⟩ := W.smooth.smoothStructure.property.1.1 (F.map (p x))
  have r := TransversePreimage.immersion_coordinate_retraction _ _ _ emb.1 (p x)
    (emb.2.2.1 (p x)) a b ha hb hx' hy
  exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
    (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (F.map (p y))).val) x
      from h.2 b hb hy)

theorem insertedRim {a : Framing A k q} (R : Replacement a B) (p : Wall q k) :
    R.insert p ∈ range R.keep ↔ ∃ z : Rim k q, p = rim z.swap := by
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,_,hz⟩ := (R.meet _ _).mp hy
    exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩
    have h : a.a (rim z) ∈ SurgeryData.complement a := by
      rintro ⟨p,hp,he⟩
      have eq := a.emb.injective he
      subst p
      exact ne_of_lt hp z.2.property
    exact ⟨⟨_,h⟩,(R.meet _ _).mpr ⟨z,rfl,rfl⟩⟩
theorem compactComplement (R : Replacement a B) :
    CompactSpace (SurgeryData.complement a) := by
  let := B.closed.1
  rw [← isCompact_univ_iff,R.kept.isCompact_iff,image_univ]
  apply IsClosed.isCompact
  apply R.quotientMap.isCoinducing.isClosed_preimage.mp
  rw [isClosed_sum_iff]
  constructor
  · have h : Sum.inl ⁻¹' (Sum.elim R.keep R.insert ⁻¹' range R.keep) = univ :=
      eq_univ_of_forall fun p => mem_range_self p
    rw [h]
    exact isClosed_univ
  · change IsClosed (R.insert ⁻¹' range R.keep)
    rw [show R.insert ⁻¹' range R.keep = range (fun z : Rim k q => rim z.swap) by
      ext p; exact (insertedRim R p).trans (exists_congr fun _ => eq_comm)]
    let := compactSphere k
    let := compactSphere q
    exact (isCompact_range (by unfold rim; fun_prop :
      Continuous (fun z : Rim k q => rim z.swap))).isClosed


variable (S : Step F G a)

def line (z : Rim k q) (v : Ioc (-S.glue.rounding.radius) 0) : Rim k q × leftHalf S.glue.rounding.radius :=
  (z,⟨(0,v.val),⟨by simpa using S.glue.rounding.pos.trans S.glue.rounding.small,
    abs_lt.mpr ⟨v.property.1,v.property.2.trans_lt (S.glue.rounding.pos.trans S.glue.rounding.small)⟩⟩,le_rfl⟩)

lemma collision (z : Rim k q) (v : Ioc (-S.glue.rounding.radius) 0)
    (p : Rim k q × quadrant S.glue.rounding.radius)
    (e : S.glue.old (S.glue.rounding.left (line S z v)) = S.glue.block (S.glue.rounding.right p)) :
    v.val = 0 := by
  rw [S.glue.rounding.oldChart,S.glue.rounding.blockChart] at e
  have h := S.glue.rounding.change.injective (congrArg Prod.snd (S.glue.rounding.product.1.injective e))
  have he : v.val = p.2.val.2 := congrArg (fun t => t.val.2) h
  exact le_antisymm v.property.2 (he.symm ▸ p.2.property.2.2)

lemma centerEq (z : Rim k q) (v : Ioc (-S.glue.rounding.radius) 0) (hv : v.val = 0) :
    S.glue.old (S.glue.rounding.left (line S z v)) = S.glue.block (wall (rim z)) := by
  let b : Rim k q × quadrant S.glue.rounding.radius :=
    (z,⟨(0,v.val),(line S z v).2.property.1,le_rfl,hv.ge⟩)
  rw [S.glue.rounding.oldChart,← show S.glue.rounding.right b = wall (rim z) from S.glue.rounding.center b (Prod.ext rfl hv),S.glue.rounding.blockChart]
  rfl

lemma avoid (z : Rim k q) (v : Ioc (-S.glue.rounding.radius) 0) (hv : v.val < 0) :
    S.glue.old (S.glue.rounding.left (line S z v)) ∉ range S.glue.block := by
  let := diskCompact k
  let := diskCompact q
  let := Y.smooth.topologicalManifold.hausdorff
  let := W.smooth.topologicalManifold.hausdorff
  let := compactComplement S.endMap
  let I := Ioc (-S.glue.rounding.radius) 0
  let b : I → W.X := S.glue.rounding.left ∘ line S z
  have cb : Continuous b := S.glue.rounding.leftProduct.1.continuous.comp (by unfold line; fun_prop)
  let K := F.map ∘ (Subtype.val : SurgeryData.complement a → L.X)
  let D := S.glue.block '' (range S.glue.rounding.right)ᶜ
  have cd : IsClosed D := (S.glue.rounding.rightProduct.1.isOpen_range.isClosed_compl.isCompact.image
    S.glue.blockEmb.continuous).isClosed
  have ck : IsClosed (range K) := (isCompact_range
    ((faceEmbedding F).continuous.comp continuous_subtype_val :
      Continuous K)).isClosed
  have rimIn (w : Rim k q) : wall (rim w) ∈ range S.glue.rounding.right := by
    have hr := S.glue.rounding.pos.trans S.glue.rounding.small
    exact ⟨(w,⟨(0,0),⟨by simpa using hr,by simpa using hr⟩,le_rfl,le_rfl⟩),S.glue.rounding.center _ rfl⟩
  have eq : b ⁻¹' range K = ((S.glue.old ∘ b) ⁻¹' D)ᶜ := by
    ext t
    constructor
    · rintro ⟨y,hy⟩ ⟨p,hp,ep⟩
      obtain ⟨w,ew,rfl⟩ := (S.glue.meet _ _).mp ep.symm
      have he := faceInj F (ew.trans hy.symm)
      have hw : ‖w.2.val‖ = 1 := le_antisymm w.2.property
        (le_of_not_gt fun ht => y.property ⟨w,ht,he⟩)
      exact hp (rimIn (w.1,⟨w.2.val,hw⟩))
    · intro hn
      obtain ⟨y,hy⟩ := leftOutgoing S (line S z t) ((S.glue.rounding.leftFace _).mpr rfl)
      refine ⟨⟨y,?_⟩,hy⟩
      rintro ⟨w,hw,rfl⟩
      have e := (S.glue.meet _ (wall w)).mpr ⟨w,hy,rfl⟩
      have hin : wall w ∈ range S.glue.rounding.right := by
        by_contra ho
        exact hn ⟨_,ho,e.symm⟩
      obtain ⟨p,hp⟩ := hin
      have ht := collision S z t p (e.trans (congrArg S.glue.block hp.symm))
      have he := S.glue.blockEmb.injective (e.symm.trans (centerEq S z t ht))
      exact hw.ne ((congrArg (fun u => ‖u.2.val‖) he).trans z.2.property)
  have cl : IsClopen (b ⁻¹' range K) :=
    ⟨ck.preimage cb,by rw [eq]; exact (cd.preimage (S.glue.oldEmb.continuous.comp cb)).isOpen_compl⟩
  let := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_Ioc :
    IsPreconnected I)
  let o : I := ⟨0,neg_lt_zero.mpr (S.glue.rounding.pos.trans S.glue.rounding.small),le_rfl⟩
  have ho : o ∈ b ⁻¹' range K := by
    rw [eq]
    rintro ⟨p,hp,ep⟩
    exact hp ((S.glue.blockEmb.injective (ep.trans (centerEq S z o rfl))).symm ▸ rimIn z)
  have h : v ∈ b ⁻¹' range K := by rw [cl.eq_univ ⟨o,ho⟩]; trivial
  rw [eq] at h
  rintro ⟨p,hp⟩
  by_cases hi : p ∈ range S.glue.rounding.right
  · obtain ⟨t,rfl⟩ := hi
    exact hv.ne (collision S z v t hp.symm)
  exact h ⟨p,hi,hp⟩


abbrev Edge (k q : ℕ) (r : ℝ) := Rim k q × Ioo (-r) 0

def liftEdge (p : Edge k q S.glue.rounding.radius) :=
  line S p.1 ⟨p.2.val,p.2.property.1,p.2.property.2.le⟩

def edge := S.glue.rounding.left ∘ liftEdge S

lemma clear (p : Edge k q S.glue.rounding.radius) :
    S.glue.old (edge S p) ∉ range S.glue.block :=
  avoid S _ _ p.2.property.2

lemma retained (p : Edge k q S.glue.rounding.radius) :
    ∃ y : SurgeryData.complement a, F.map y.val = edge S p := by
  obtain ⟨y,hy⟩ := leftOutgoing S (liftEdge S p) ((S.glue.rounding.leftFace _).mpr rfl)
  refine ⟨⟨y,?_⟩,hy⟩
  rintro ⟨w,_,rfl⟩
  exact clear S p ⟨wall w,((S.glue.meet _ _).mpr ⟨w,hy,rfl⟩).symm⟩

def keptPoint (p : Edge k q S.glue.rounding.radius) := (retained S p).choose
def base := S.endMap.keep ∘ keptPoint S

lemma baseEq (p : Edge k q S.glue.rounding.radius) :
    G.map (base S p) = S.glue.old (edge S p) :=
  (S.oldEnd _).trans (congrArg S.glue.old (retained S p).choose_spec)

def strip := S.glue.rounding.left '' {p | p.2.val.2 < 0}
def safe := (range S.glue.block ∪ S.glue.old '' (strip S)ᶜ)ᶜ

lemma safeOpen [CompactSpace W.X] : IsOpen (safe S) := by
  let := diskCompact k
  let := diskCompact q
  let := Y.smooth.topologicalManifold.hausdorff
  have ho : IsOpen (strip S) := S.glue.rounding.leftProduct.1.isOpenMap _
    (isOpen_lt (by fun_prop) continuous_const)
  exact ((isCompact_range S.glue.blockEmb.continuous).isClosed.union
    (ho.isClosed_compl.isCompact.image S.glue.oldEmb.continuous).isClosed).isOpen_compl

lemma baseSafe (p : Edge k q S.glue.rounding.radius) : G.map (base S p) ∈ safe S := by
  rw [baseEq]
  rintro (h|⟨x,hx,e⟩)
  · exact clear S p h
  · exact hx ((S.glue.oldEmb.injective e).symm ▸
      (show edge S p ∈ strip S from ⟨liftEdge S p,p.2.property.2,rfl⟩))

lemma ofStrip {x : W.X} (hb : x ∈ boundary W.smooth) (hs : x ∈ strip S) :
    x ∈ range (edge S) := by
  obtain ⟨p,hp,rfl⟩ := hs
  exact ⟨(p.1,⟨p.2.val.2,(abs_lt.mp p.2.property.1.2).1,hp⟩),
    congrArg S.glue.rounding.left (Prod.ext rfl (Subtype.ext (Prod.ext ((S.glue.rounding.leftFace p).mp hb).symm rfl)))⟩

lemma baseOpen [CompactSpace W.X] : IsOpenEmbedding (base S) := by
  have li : IsEmbedding (liftEdge S) := by
    let i : Edge k q S.glue.rounding.radius → Rim k q × ℝ := Prod.map id Subtype.val
    have hi : IsEmbedding i := IsEmbedding.id.prodMap IsEmbedding.subtypeVal
    exact IsEmbedding.of_comp (g := fun p : Rim k q × leftHalf S.glue.rounding.radius =>
      (p.1,p.2.val.2)) (by unfold liftEdge line; fun_prop) (by fun_prop) hi
  constructor
  · apply (faceEmbedding G).of_comp_iff.mp
    rw [show G.map ∘ base S = S.glue.old ∘ edge S from funext (baseEq S)]
    exact S.glue.oldEmb.comp (S.glue.rounding.leftProduct.1.isEmbedding.comp li)
  have he : range (base S) = G.map ⁻¹' safe S := by
    ext y
    constructor
    · rintro ⟨p,rfl⟩
      exact baseSafe S p
    intro hy
    obtain ⟨t,rfl⟩ := S.endMap.quotientMap.surjective y
    cases t with
    | inr p => exact False.elim (hy (.inl ⟨_,(S.newEnd p).symm⟩))
    | inl p =>
      change G.map (S.endMap.keep p) ∈ safe S at hy
      rw [S.oldEnd] at hy
      have hs : F.map p.val ∈ strip S := by
        by_contra h
        exact hy (.inr ⟨_,h,rfl⟩)
      obtain ⟨z,hz⟩ := ofStrip S (F.incl p.val).property hs
      exact ⟨z,faceInj G ((baseEq S z).trans
        ((congrArg S.glue.old hz).trans (S.oldEnd p).symm))⟩
  rw [he]
  exact (safeOpen S).preimage (faceEmbedding G).continuous

def edgePlots (k q : ℕ) (r : ℝ) : Plots (Edge k q r) :=
  ambient (fun p => (p.1.1.val,p.1.2.val,((0:ℝ),p.2.val)))

lemma basePlots (z : Edge k q S.glue.rounding.radius) :
    matchesAt (edgePlots k q S.glue.rounding.radius) (charts M.smooth) (base S) z := by
  intro n s p x _
  have e : S.glue.rounding.left ∘ liftEdge S ∘ p = F.map ∘ Subtype.val ∘ keptPoint S ∘ p :=
    funext fun t => (retained S (p t)).choose_spec.symm
  have h := S.glue.rounding.leftProduct.2 _ n s (liftEdge S ∘ p) x rfl
  rw [e] at h
  exact h.trans (((facePlots F _ n s (Subtype.val ∘ keptPoint S ∘ p) x rfl).symm).trans
    (S.endMap.keepSmooth _ n s (keptPoint S ∘ p) x rfl))


section Extension
open Filter Function
variable {X : Type} [TopologicalSpace X] {P : Plots X} {i : X → Y.X}
  {K : Set X} {m : X → X} {f₀ : Y.X → Y.X}

def Extends (i : X → Y.X) (m : X → X) (f : Y.X → Y.X) :=
  (∀ p, f (i p) = i (m p)) ∧ (∀ y ∉ range i, f y = y)

lemma extendExists (hi : IsOpenEmbedding i) (m : X → X) : ∃ f, Extends (Y := Y) i m f := by
  classical
  refine ⟨Function.extend i (i ∘ m) id,fun p => hi.injective.extend_apply _ _ _,?_⟩
  intro y hy
  exact extend_apply' _ _ _ hy

lemma extRegular (hi : openProduct P (charts Y.smooth) i) (ck : IsCompact K)
    (hm : Continuous m) (fix : ∀ p ∉ K, m p = p)
    (plots : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → X) x,
      P s p x → P s (m ∘ p) x) (hf : Extends (Y := Y) i m f₀) :
    Continuous f₀ ∧ ∀ n (s : Set (ModelData.Euclidean n)) (p : s → Y.X) x,
      charts Y.smooth s p x → charts Y.smooth s (f₀ ∘ p) x := by
  classical
  let := Y.smooth.topologicalManifold.hausdorff
  have loc (y) (hy : y ∉ range i) : f₀ =ᶠ[𝓝 y] id := by
    have h : y ∉ i '' K := fun ⟨p,_,e⟩ => hy ⟨p,e⟩
    filter_upwards [(ck.image hi.1.continuous).isClosed.isOpen_compl.eventually_mem h] with z hz
    by_cases he : z ∈ range i
    · obtain ⟨p,rfl⟩ := he
      rw [hf.1,fix p (fun hp => hz ⟨p,hp,rfl⟩)]
      rfl
    exact hf.2 _ he
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ range i
    · obtain ⟨p,rfl⟩ := hy
      apply hi.1.continuousAt_iff.mp
      rw [show f₀ ∘ i = i ∘ m from funext hf.1]
      exact (hi.1.continuous.comp hm).continuousAt
    exact continuousAt_id.congr (loc _ hy).symm
  intro n s p x hp
  by_cases hx : p x ∈ range i
  · obtain ⟨a,ha⟩ := hx
    let q : s → X := fun z => if h : p z ∈ range i then h.choose else a
    have e : i ∘ q =ᶠ[𝓝 x] p := by
      filter_upwards [hp.1.eventually (hi.1.isOpen_range.eventually_mem
        (show p x ∈ range i from ⟨a,ha⟩))] with z hz
      exact (congrArg i (dite_eq_left hz)).trans hz.choose_spec
    have hq := (hi.2 _ n s q x rfl).mpr ((DGlue.chartsCongr Y.smooth e).mpr hp)
    have h := (hi.2 _ n s (m ∘ q) x rfl).mp (plots n s q x hq)
    apply (DGlue.chartsCongr Y.smooth _).mp h
    exact (EventuallyEq.of_eq (show i ∘ m ∘ q = f₀ ∘ (i ∘ q) from
      funext fun z => (hf.1 _).symm)).trans (e.fun_comp f₀)
  exact (DGlue.chartsCongr Y.smooth ((loc _ hx).comp_tendsto hp.1)).mpr hp

lemma extendMotion (hi : openProduct P (charts Y.smooth) i) (ck : IsCompact K)
    (m j : X → X) (jm : LeftInverse j m) (mj : LeftInverse m j)
    (reg : ∀ a, a = m ∨ a = j → Continuous a ∧ (∀ p ∉ K, a p = p) ∧
      ∀ n (s : Set (ModelData.Euclidean n)) (p : s → X) x, P s p x → P s (a ∘ p) x) :
    ∃ e : Y.X ≃ₜ Y.X, IsDiffeomorphism Y.smooth Y.smooth e ∧
      (∀ p, e (i p) = i (m p)) ∧ ∀ y ∉ i '' K, e y = y := by
  obtain ⟨f,hf⟩ := extendExists hi.1 m
  obtain ⟨g,hg⟩ := extendExists hi.1 j
  have inv {a b : X → X} {u v : Y.X → Y.X}
      (ha : Extends (Y := Y) i a u) (hb : Extends (Y := Y) i b v)
      (h : LeftInverse b a) : LeftInverse v u := by
    intro y
    by_cases hy : y ∈ range i
    · obtain ⟨p,rfl⟩ := hy
      rw [ha.1,hb.1,h p]
    rw [ha.2 _ hy,hb.2 _ hy]
  have gf := inv hf hg jm
  have fg := inv hg hf mj
  obtain ⟨cm,fm,pm⟩ := reg m (.inl rfl)
  obtain ⟨cj,fj,pj⟩ := reg j (.inr rfl)
  obtain ⟨cf,pf⟩ := extRegular hi ck cm fm pm hf
  obtain ⟨cg,pg⟩ := extRegular hi ck cj fj pj hg
  have sm {u v : Y.X → Y.X} (c : Continuous u) (h : LeftInverse v u)
      (pu : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → Y.X) x,
        charts Y.smooth s p x → charts Y.smooth s (u ∘ p) x)
      (pv : ∀ n (s : Set (ModelData.Euclidean n)) (p : s → Y.X) x,
        charts Y.smooth s p x → charts Y.smooth s (v ∘ p) x) :
      IsSmooth Y.smooth Y.smooth u := by
    apply DGlue.smoothOfMatches c
    intro y n s p x _
    refine ⟨pu _ _ _ _,fun hp => ?_⟩
    rw [← show v ∘ (u ∘ p) = p from funext fun z => h _]
    exact pv _ _ _ _ hp
  refine ⟨⟨⟨f,g,gf,fg⟩,cf,cg⟩,⟨sm cf gf pf pg,g,sm cg fg pg pf,gf,fg⟩,hf.1,?_⟩
  intro y hy
  change f y = y
  by_cases ha : y ∈ range i
  · obtain ⟨p,rfl⟩ := ha
    rw [hf.1,fm p (fun h => hy ⟨p,h,rfl⟩)]
  exact hf.2 _ ha
end Extension


section Scalar
variable {r w l h : ℝ}
abbrev Box (k q : ℕ) (r w : ℝ) := Edge k q r × Ico (0:ℝ) w
def boxPlots (k q : ℕ) (r w : ℝ) : Plots (Box k q r w) :=
  pair (edgePlots k q r) (ambient Subtype.val)

structure Good (r l h : ℝ) (g : ℝ × ℝ → ℝ) : Prop where
  lo : 0 < l
  mid : l < h
  hi : h < r
  smooth : ContDiff ℝ (⊤ : ℕ∞) g
  mono : ∀ t : ℝ, StrictMono fun x : ℝ => g (t,x)
  fix : ∀ t x, h ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x

variable {g j : ℝ × ℝ → ℝ}

lemma Good.inside (H : Good r l h g) (t : ℝ) {v : ℝ} (hv : v ∈ Ioo (-r) 0) :
    -g (t,-v) ∈ Ioo (-r) 0 := by
  have a : g (t,0) < g (t,-v) := H.mono t (neg_pos.mpr hv.2)
  have b : g (t,-v) < g (t,r) := H.mono t (neg_lt.mp hv.1)
  rw [H.fix _ _ (.inr (.inl H.lo.le))] at a
  rw [H.fix _ _ (.inr (.inr H.hi.le))] at b
  exact ⟨neg_lt_neg b,neg_lt_zero.mpr a⟩

def move (H : Good r l h g) (c : ℝ) (p : Box k q r w) : Box k q r w :=
  ((p.1.1,⟨-g (c*p.2.val,-p.1.2.val),H.inside _ p.1.2.property⟩),p.2)

lemma undo (H : Good r l h g) (J : Good r l h j) (c : ℝ)
    (inv : ∀ t x, j (t,g (t,x)) = x) :
    Function.LeftInverse (move (k := k) (q := q) (w := w) J c) (move H c) := by
  intro p
  refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
  change -j (c*p.2.val,- -g (c*p.2.val,-p.1.2.val)) = p.1.2.val
  rw [neg_neg,inv,neg_neg]

def band (k q : ℕ) (r l h : ℝ) : Set (Edge k q r) :=
  {p | p.2.val ∈ Icc (-h) (-l)}

lemma bandCompact (H : Good r l h g) : IsCompact (band k q r l h) := by
  let := compactSphere k
  let := compactSphere q
  apply (IsEmbedding.id.prodMap IsEmbedding.subtypeVal).isCompact_iff.mpr
  rw [show Prod.map id Subtype.val '' band k q r l h =
      (univ : Set (Rim k q)) ×ˢ Icc (-h) (-l) by
    ext ⟨z,v⟩
    constructor
    · rintro ⟨p,hp,e⟩
      exact ⟨trivial, (show p.2.val = v from congrArg Prod.snd e) ▸
        (show p.2.val ∈ Icc (-h) (-l) from hp)⟩
    · rintro ⟨_,a,b⟩
      exact ⟨(z,⟨v,(neg_lt_neg H.hi).trans_le a,b.trans_lt (neg_lt_zero.mpr H.lo)⟩),
        ⟨a,b⟩,rfl⟩]
  exact isCompact_univ.prod isCompact_Icc

def short (w b : ℝ) : Set (Ico (0:ℝ) w) := {t | t.val ≤ b}

lemma shortCompact {b : ℝ} (hb : b < w) : IsCompact (short w b) := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [show Subtype.val '' short w b = Icc 0 b by
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property.1,hz⟩
    · rintro ⟨a,c⟩
      exact ⟨⟨t,a,c.trans_lt hb⟩,c,rfl⟩]
  exact isCompact_Icc

lemma moveReg (H : Good r l h g) {b : ℝ} (hb : 0 < b) :
    Continuous (move (k := k) (q := q) (w := w) H (h/b)) ∧
    (∀ p ∉ band k q r l h ×ˢ short w b, move H (h/b) p = p) ∧
    ∀ n (s : Set (ModelData.Euclidean n)) (p : s → Box k q r w) x,
      boxPlots k q r w s p x → boxPlots k q r w s (move H (h/b) ∘ p) x := by
  refine ⟨by have := H.smooth.continuous; unfold move; fun_prop,?_,?_⟩
  · intro p hp
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
    have hh := H.lo.trans H.mid
    have hf : g (h/b*p.2.val,-p.1.2.val) = -p.1.2.val := by
      apply H.fix
      by_cases ht : p.2.val ≤ b
      · right
        by_contra! hn
        exact hp ⟨⟨by linarith [hn.2],by linarith [hn.1]⟩,ht⟩
      left
      apply le_trans _ (le_abs_self _)
      exact (div_mul_cancel₀ h hb.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left (le_of_not_ge ht) (div_pos hh hb).le)
    exact (congrArg Neg.neg hf).trans (neg_neg _)
  intro n s p x hp
  refine ⟨?_,hp.2⟩
  obtain ⟨U,oU,xU,A,dA,eA⟩ := hp.1
  obtain ⟨V,oV,xV,T,dT,eT⟩ := hp.2
  refine ⟨U ∩ V,oU.inter oV,⟨xU,xV⟩,
    fun y => ((A y).1,(A y).2.1,((0:ℝ),-g (h/b*T y,-(A y).2.2.2))),?_,?_⟩
  · have da := dA.mono (inter_subset_left (t := V))
    have dt := dT.mono (inter_subset_right (s := U))
    have dg := H.smooth
    fun_prop
  filter_upwards [eA,eT] with y ha ht
  change A y.val = _ at ha
  change T y.val = _ at ht
  simp only [ha,ht]
  rfl
end Scalar


variable (J : Collar M.smooth Y G.map)
def patch : Box k q S.glue.rounding.radius J.width → Y.X := J.j ∘ Prod.map (base S) id

lemma patchOpen [CompactSpace W.X] :
    openProduct (boxPlots k q S.glue.rounding.radius J.width) (charts Y.smooth) (patch S J) := by
  refine ⟨J.product.1.comp ((baseOpen S).prodMap IsOpenEmbedding.id),?_⟩
  intro z n s p x _
  exact (and_congr_left' (basePlots S _ n s (Prod.fst ∘ p) x rfl)).trans
    (J.product.2 _ n s (Prod.map (base S) id ∘ p) x rfl)

lemma patchZero (p : Edge k q S.glue.rounding.radius) :
    patch S J (p,⟨0,le_rfl,J.pos⟩) = S.glue.old (edge S p) :=
  (J.base _).trans (baseEq S p)

lemma thin [CompactSpace W.X] {A : Set (Edge k q S.glue.rounding.radius)} (hA : IsCompact A) :
    ∃ b : ℝ, 0 < b ∧ b < J.width ∧ patch S J '' (A ×ˢ short J.width b) ⊆ safe S := by
  let z : Ico (0:ℝ) J.width := ⟨0,le_rfl,J.pos⟩
  have sub : A ×ˢ {z} ⊆ patch S J ⁻¹' safe S := by
    rintro ⟨p,t⟩ ⟨_,ht⟩
    change t = z at ht
    subst t
    change J.j (base S p,z) ∈ safe S
    rw [show J.j (base S p,z) = G.map (base S p) from J.base _]
    exact baseSafe S p
  obtain ⟨U,V,_,oV,hU,hz,h⟩ := generalized_tube_lemma hA isCompact_singleton
    ((safeOpen S).preimage (patchOpen S J).1.continuous) sub
  obtain ⟨T,oT,rfl⟩ := isOpen_induced_iff.mp oV
  have ht : (0:ℝ) ∈ T := hz (mem_singleton z)
  obtain ⟨b,hb,hbt⟩ : ∃ b, 0 < b ∧ Ico 0 b ⊆ T :=
    exists_Ico_subset_of_mem_nhds (oT.mem_nhds ht) ⟨J.width,J.pos⟩
  obtain ⟨c,hc,cl⟩ := exists_between (lt_min hb J.pos)
  refine ⟨c,hc,(lt_min_iff.mp cl).2,?_⟩
  rintro _ ⟨⟨p,t⟩,⟨hp,ht⟩,rfl⟩
  exact h (a := (p,t)) ⟨hU hp,hbt ⟨t.property.1,lt_of_le_of_lt ht (lt_min_iff.mp cl).1⟩⟩

lemma realize [CompactSpace W.X] {l h : ℝ} {g j : ℝ × ℝ → ℝ}
    (H : Good S.glue.rounding.radius l h g) (I : Good S.glue.rounding.radius l h j)
    (gj : ∀ t x, g (t,j (t,x)) = x) (jg : ∀ t x, j (t,g (t,x)) = x) :
    ∃ e : Y.X ≃ₜ Y.X, IsDiffeomorphism Y.smooth Y.smooth e ∧
      (∀ y ∉ safe S, e y = y) ∧
      ∀ p : Edge k q S.glue.rounding.radius, e (S.glue.old (edge S p)) =
        S.glue.old (edge S (p.1,⟨-g (0,-p.2.val),H.inside _ p.2.property⟩)) := by
  obtain ⟨C⟩ := DCollar.allDimensions Y
  obtain ⟨J,_,_⟩ := DCollar.restrict (convertCollar C G.induced)
    M.toBody G.incl G.embedding G.components.isOpen
  have ck := bandCompact (k := k) (q := q) H
  obtain ⟨b,hb,bw,sub⟩ := thin S J ck
  obtain ⟨e,de,act,fix⟩ := extendMotion (patchOpen S J) (ck.prod (shortCompact bw))
    (move H (h/b)) (move I (h/b)) (undo H I _ jg) (undo I H _ gj)
    (by rintro m (rfl|rfl); exact moveReg H hb; exact moveReg I hb)
  refine ⟨e,de,fun y hy => fix y (fun h => hy (sub h)),?_⟩
  intro p
  rw [← patchZero S J,act,← patchZero S J]
  apply congrArg (patch S J)
  refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) rfl
  change -g (h/b*0,-p.2.val) = -g (0,-p.2.val)
  rw [mul_zero]

end JointTopology.CollarMotion

namespace JointTopology.Surgery
open CollarMotion HandleData SurgeryData Set
universe u

theorem compressCollar : compressCollarType.{u} := by
  intro d k q _ _ W Y L M F G a S cw
  let := cw
  dsimp only
  intro l h hl lh hr g j dg dj mg mj gj jg fg fj
  have H : Good S.glue.rounding.radius l h g := ⟨hl,lh,hr,dg,mg,fg⟩
  have I : Good S.glue.rounding.radius l h j := ⟨hl,lh,hr,dj,mj,fj⟩
  obtain ⟨e,de,fix,act⟩ := realize S H I gj jg
  refine ⟨Set.disjoint_left.mpr ?_,e,de,?_,?_,?_⟩
  · rintro _ ⟨z,v,hv,rfl⟩ ⟨w,hw⟩
    exact clear S (z,⟨v,hv⟩) ⟨wall w,((S.glue.meet _ _).mpr ⟨w,hw,rfl⟩).symm⟩
  · exact fun p => fix _ (fun hy => hy (.inl (mem_range_self p)))
  · intro x hx hn
    apply fix
    intro hy
    apply hy
    right
    refine ⟨x,?_,rfl⟩
    intro hs
    obtain ⟨p,hp⟩ := ofStrip S hx hs
    exact hn ⟨p.1,p.2.val,p.2.property,hp⟩
  · exact fun z v hv => ⟨H.inside _ hv,act (z,⟨v,hv⟩)⟩

end JointTopology.Surgery

