import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleReverseSectorFit
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleReverseProfiles
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandlePlaneExtension
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.HadamardLocal

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology Filter Surgery.TraceCharts Surgery.Radial RimPlane
open scoped unitInterval ContDiff
open Classical

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {j : Fin m}
variable {D : Coordinates C} {B : Upper C j D.radius} {r : ℝ}

namespace VertexCollar

def highPoint (C : AttachmentCharts T) : C.H.M.X ≃ₜ C.finish.base :=
  C.H.emb.toHomeomorph.trans (Homeomorph.setCongr (C.H.image.trans C.top.1.symm))

variable (B) (h : 2*r ≤ D.radius) (hr : 4*r ≤ 1)

def patch (p : Rim q k × domain r) : ↥C.finish.base × I :=
  (highPoint C (B.map (p.1.1,p.1.2,(RimPlane.split h hr p.2).1)),
    (RimPlane.split h hr p.2).2)

lemma patch_open : IsOpenEmbedding (patch B h hr) :=
  (((highPoint C).isOpenEmbedding.comp (B.product.1.comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)).prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (split_open h hr)))

def imageMap : Rim q k × domain r → X := C.finish.map ∘ patch B h hr

lemma image_emb : IsEmbedding (imageMap B h hr) :=
  C.finish.emb.comp (patch_open B h hr).isEmbedding

lemma image_test (p) : matchesAt (seamPlots q k _) (tests A) (imageMap B h hr) p := by
  intro n s f x _
  let g := fun y => ((f y).1.1,(f y).1.2,(RimPlane.split h hr (f y).2).1)
  refine Iff.trans ?_ (C.top.2.1 _ n s (patch B h hr ∘ f) x rfl)
  refine Iff.trans (goodSeam (x := x) f) ?_
  have e := (B.product.2 _ n s g x rfl).trans (C.H.smooth _ n s (B.map ∘ g) x rfl)
  refine Iff.trans ?_ (and_congr e Iff.rfl)
  change _ ↔ Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.1)) ∧
    Good x (fun y => (f y).2.val.2)
  rw [goodPair,goodPair,and_assoc,and_assoc]

lemma edge (z : Rim q k) (p : domain r) (hp : p.val.2 = 0) :
    imageMap B h hr (z,p) = C.H.upper (B.map (z.1,z.2,(RimPlane.split h hr p).1)) := by
  have e : (RimPlane.split h hr p).2 = 0 := Subtype.ext hp
  unfold imageMap patch
  simp only [Function.comp_apply,e,C.finish.zero]
  rfl

variable {B} (P : Parameters C E j D B)

lemma edge_free (z : Rim q k) (p : domain r) (s : I) (hs : s.val < P.width)
    (hp : p.val = (s.val,0)) :
    imageMap B h hr (z,p) = T.disk j (SurgeryData.free (P.w (collar (z,s)))) := by
  rw [edge B h hr z p (congrArg Prod.snd hp),
    ← P.upper z s hs (RimPlane.split h hr p).1 (congrArg Prod.fst hp),C.H.newEnd]

lemma edge_band (align : D.Aligned B) (z : Rim q k) (p : domain r) (s : I)
    (hs : s.val < P.width) (hp : p.val = (-s.val,0)) :
    imageMap B h hr (z,p) = T.cyl (E.band j (P.a (z.swap,s)),1) := by
  let u := (RimPlane.split h hr p).1
  have hu : u.val = -s.val := congrArg Prod.fst hp
  have ht : |u.val| < 2*D.radius := by linarith [abs_lt.mpr u.property,D.pos]
  let t : Both (2*D.radius) := ⟨u.val,abs_lt.mp ht⟩
  obtain ⟨x,hx,ex⟩ := align (z.1,z.2,u) (hu.trans_le (neg_nonpos.mpr s.property.1)) t rfl
  rw [edge B h hr z p (congrArg Prod.snd hp),hx,C.H.oldEnd,ex,P.lower _ _ hs t hu]
  rfl

/-- The upper signed coordinate is positive on the free ray. The first
coordinate of flatRadius is negative there, so exchange the restored radii. -/
def radii (p : domain r) : Plane :=
  ((1+(restore p.val).2)/2,1-(restore p.val).1)

include hr in
lemma radii_bounds (p : domain r) :
    0 < (radii p).1 ∧ (radii p).1 ≤ 1 ∧ 0 < (radii p).2 ∧ (radii p).2 ≤ 2 ∧
    ((radii p).2 ≤ 1 ∨ 1/2 ≤ (radii p).1) := by
  have ha : |(restore p.val).1| < r := p.property.1.1
  have hb : |(restore p.val).2| < r := p.property.1.2
  have e := ((change r).symm p).property.2
  change 0 ≤ (restore p.val).1 ∨ 0 ≤ (restore p.val).2 at e
  rw [abs_lt] at ha hb
  unfold radii
  refine ⟨by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,by dsimp; linarith,?_⟩
  rcases e with e|e
  · exact Or.inl (by dsimp; linarith)
  · exact Or.inr (by dsimp; linarith)

def sourceMap (p : Rim q k × domain r) : ShellDomain k q :=
  ⟨((radii p.2).1 • p.1.2.val,(radii p.2).2 • p.1.1.val),by
    obtain ⟨a,b,c,d,e⟩ := radii_bounds hr p.2
    simp only [norm_smul,p.1.2.property,p.1.1.property,mul_one,Real.norm_of_nonneg a.le,
      Real.norm_of_nonneg c.le]
    exact ⟨b,d,e⟩⟩

lemma lengths (p : Rim q k × domain r) :
    (‖(sourceMap hr p).val.1‖,‖(sourceMap hr p).val.2‖) = radii p.2 := by
  obtain ⟨a,_,b,_⟩ := radii_bounds hr p.2
  simp only [sourceMap,norm_smul,p.1.2.property,p.1.1.property,mul_one,
    Real.norm_of_nonneg a.le,Real.norm_of_nonneg b.le]

lemma angles (p : Rim q k × domain r) :
    normalizeV (sourceMap hr p).val.1 = p.1.2.val ∧
    normalizeV (sourceMap hr p).val.2 = p.1.1.val := by
  obtain ⟨a,_,b,_⟩ := radii_bounds hr p.2
  unfold normalizeV
  rw [show ‖(sourceMap hr p).val.1‖ = (radii p.2).1 from congrArg Prod.fst (lengths hr p),
    show ‖(sourceMap hr p).val.2‖ = (radii p.2).2 from congrArg Prod.snd (lengths hr p)]
  exact ⟨inv_smul_smul₀ a.ne' _,inv_smul_smul₀ b.ne' _⟩

lemma recover (p : domain r) :
    (1-(radii p).2,2*(radii p).1-1) = restore p.val := by
  unfold radii
  ext <;> dsimp <;> ring

lemma flat (p : Rim q k × domain r) :
    flatRadius (sourceMap hr p) = (-p.2.val.1,p.2.val.2) := by
  change flatten (2*‖(sourceMap hr p).val.1‖-1,1-‖(sourceMap hr p).val.2‖) = _
  rw [show ‖(sourceMap hr p).val.1‖ = (radii p.2).1 from congrArg Prod.fst (lengths hr p),
    show ‖(sourceMap hr p).val.2‖ = (radii p.2).2 from congrArg Prod.snd (lengths hr p)]
  change flatten (Prod.swap (1-(radii p.2).2,2*(radii p.2).1-1)) = _
  rw [recover]
  have e (u : Plane) : flatten u.swap = (-(flatten u).1,(flatten u).2) := by
    simp only [flatten,Prod.fst_swap,Prod.snd_swap,neg_sub]
    rw [add_comm u.2 u.1,add_comm (u.2^2) (u.1^2)]
  rw [e,flatten_restore _ p.2.property.2]

lemma source_cont : Continuous (sourceMap (k := k) (q := q) hr) := by
  have cr : Continuous (radii (r := r)) := by
    unfold radii
    have := restore_cont
    fun_prop
  unfold sourceMap
  have := restore_cont
  fun_prop

open RelativeTrace.Sharp RelativeTrace.Sharp.Corner

variable {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} {x : s}

lemma radial_test (g : s → domain r) (hne : radii (g x) ≠ (1/2,1)) :
    Good x (fun y => (g y).val) ↔ Good x (fun y => radii (g y)) := by
  have nz : restore (g x).val ≠ 0 := by
    intro e
    apply hne
    simp [radii,e]
  have nn : (g x).val ≠ 0 := fun e => nz (by simp [e,RimPlane.restore])
  have op : IsOpen ({0}ᶜ : Set Plane) := isClosed_singleton.isOpen_compl
  constructor
  · intro h₁
    have a : Good x (fun y => restore (g y).val) :=
      ambient_comp (i := id) h₁ op nn (g := restore)
        (fun u hu => (inverse_regular u hu).contDiffWithinAt)
    exact ambient_comp (i := id) a isOpen_univ (mem_univ _)
      (g := fun u => ((1+u.2)/2,1-u.1)) (by fun_prop)
  intro h₁
  have a : Good x (fun y => (1-(radii (g y)).2,2*(radii (g y)).1-1)) :=
    ambient_comp (i := id) h₁ isOpen_univ (mem_univ _)
      (g := fun u => (1-u.2,2*u.1-1)) (by fun_prop)
  simp only [recover] at a
  have b : Good x (fun y => flatten (restore (g y).val)) :=
    ambient_comp (i := id) a op nz (g := flatten)
      (fun u hu => (RimPlane.regular u hu).contDiffWithinAt)
  have e (p : domain r) := flatten_restore p.val p.property.2
  simpa only [e] using b

lemma source_test (p : Rim q k × domain r) :
    matchesAt (seamPlots q k _) (shellPlots k q) (sourceMap hr) p := by
  intro n s f x _
  have ct (a : seamPlots q k (domain r) s f x) : ContinuousAt (sourceMap hr ∘ f) x := by
    obtain ⟨i,j,u,v⟩ := (goodSeam f).mp a
    have cf : ContinuousAt f x :=
      ((ambient_cont IsEmbedding.subtypeVal i).prodMk_nhds
        (ambient_cont IsEmbedding.subtypeVal j)).prodMk_nhds
        (ambient_cont IsEmbedding.subtypeVal (goodPair.mpr ⟨u,v⟩))
    exact (source_cont hr).continuousAt.comp cf
  unfold shellPlots
  refine ⟨fun a => ⟨ct a,?_⟩,fun a => ?_⟩ <;>
    simp only [Function.comp_apply,lengths] at * 
  · obtain ⟨i,j,u,v⟩ := (goodSeam f).mp a
    split
    · change Good x (fun y => normalizeV (sourceMap hr (f y)).val.1) ∧
        Good x (fun y => normalizeV (sourceMap hr (f y)).val.2) ∧
        Good x (fun y => flatRadius (sourceMap hr (f y)))
      simp only [(angles hr _).1,(angles hr _).2,flat]
      exact ⟨j,i,goodPair.mpr ⟨u.neg,v⟩⟩
    · rename_i ne
      have a' := (radial_test (x := x) (fun y => (f y).2) ne).mp (goodPair.mpr ⟨u,v⟩)
      change Good x (fun y => ((radii (f y).2).1,(radii (f y).2).2)) at a'
      obtain ⟨b,c⟩ := goodPair.mp a'
      exact goodPair.mpr ⟨b.smul j,c.smul i⟩
  · apply (goodSeam f).mpr
    replace a := a.2
    split at a
    · change Good x (fun y => normalizeV (sourceMap hr (f y)).val.1) ∧
        Good x (fun y => normalizeV (sourceMap hr (f y)).val.2) ∧
        Good x (fun y => flatRadius (sourceMap hr (f y))) at a
      simp only [(angles hr _).1,(angles hr _).2,flat,goodPair,goodNeg] at a
      exact ⟨a.2.1,a.1,a.2.2⟩
    · rename_i ne
      change Good x (fun y => ((sourceMap hr (f y)).val.1,(sourceMap hr (f y)).val.2)) at a
      obtain ⟨b,c⟩ := goodPair.mp a
      have b₀ : (sourceMap hr (f x)).val.1 ≠ 0 := norm_ne_zero_iff.mp
        ((congrArg Prod.fst (lengths hr (f x))).trans_ne (radii_bounds hr _).1.ne')
      have c₀ : (sourceMap hr (f x)).val.2 ≠ 0 := norm_ne_zero_iff.mp
        ((congrArg Prod.snd (lengths hr (f x))).trans_ne (radii_bounds hr _).2.2.1.ne')
      have i := b.normalized b₀
      have j := c.normalized c₀
      simp only [(angles hr _).1,(angles hr _).2] at i j
      have l := goodPair.mpr ⟨b.norm b₀,c.norm c₀⟩
      simp only [lengths] at l
      exact ⟨j,i,goodPair.mp ((radial_test (x := x) (fun y => (f y).2) ne).mpr l)⟩

lemma source_free (z : Rim q k) (p : domain r) (s : I) (hp : p.val = (s.val,0)) :
    (sourceMap hr (z,p)).val = ((1/2:ℝ) • (collar (z,s)).2.val,z.1.val) := by
  have e : RimPlane.restore p.val = (0,-s.val) := by
    rw [hp]
    simp only [RimPlane.restore,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_add,Real.sqrt_sq s.property.1]
    ext <;> dsimp <;> ring
  change (((1+(RimPlane.restore p.val).2)/2) • z.2.val,
    (1-(RimPlane.restore p.val).1) • z.1.val) = ((1/2:ℝ) • ((1-s.val) • z.2.val),z.1.val)
  rw [e,smul_smul]
  simp only [sub_zero,one_smul]
  rw [show (1 + -s.val)/2 = 1/2*(1-s.val) by ring]

lemma source_band (z : Rim q k) (p : domain r) (s : I) (hp : p.val = (-s.val,0)) :
    (sourceMap hr (z,p)).val = ((1-(1:ℝ)/2) • z.2.val,(1+s.val) • z.1.val) := by
  have e : RimPlane.restore p.val = (-s.val,0) := by
    rw [hp]
    simp only [RimPlane.restore,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,mul_zero,zero_add,neg_sq,Real.sqrt_sq s.property.1]
    ext <;> dsimp <;> ring
  change (((1+(RimPlane.restore p.val).2)/2) • z.2.val,
    (1-(RimPlane.restore p.val).1) • z.1.val) = _
  rw [e]
  simp only [add_zero,sub_neg_eq_add]
  norm_num

def normal (p : ShellDomain k q) : Plane := (1-‖p.val.2‖,2*‖p.val.1‖-1)

def neighborhood (k q : ℕ) (r : ℝ) : Set (ShellDomain k q) := normal ⁻¹' square r

lemma neighborhood_open : IsOpen (neighborhood k q r) := by
  have o : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact o.preimage (show Continuous (normal (k := k) (q := q)) by unfold normal; fun_prop)

lemma normal_eq (p : Rim q k × domain r) :
    normal (sourceMap hr p) = RimPlane.restore p.2.val := by
  let a : Plane → Plane := fun u => (1-u.2,2*u.1-1)
  exact (congrArg a (lengths hr p)).trans (recover p.2)

def localSource (p : Rim q k × domain r) : neighborhood k q r :=
  ⟨sourceMap hr p,show normal (sourceMap hr p) ∈ square r by
    rw [normal_eq]; exact p.2.property.1⟩

def rawNormal (p : neighborhood k q r) : angle r :=
  ⟨normal p.val,p.property,by
    unfold normal
    rcases p.val.property.2.2 with h|h
    · exact Or.inl (sub_nonneg.mpr h)
    · exact Or.inr (by dsimp; linarith)⟩

include hr in
lemma positiveNorm (p : neighborhood k q r) : p.val.val.1 ≠ 0 ∧ p.val.val.2 ≠ 0 := by
  have a : |1-‖p.val.val.2‖| < r := p.property.1
  have b : |2*‖p.val.val.1‖-1| < r := p.property.2
  rw [abs_lt] at a b
  constructor <;> apply norm_ne_zero_iff.mp <;> linarith

def unparam (p : neighborhood k q r) : Rim q k × domain r :=
  ((⟨_,normalizeV_norm (positiveNorm hr p).2⟩,⟨_,normalizeV_norm (positiveNorm hr p).1⟩),
    change r (rawNormal p))

def sourceHomeo : (Rim q k × domain r) ≃ₜ neighborhood k q r where
  toFun := localSource hr
  invFun := unparam hr
  left_inv p := by
    refine Prod.ext (Prod.ext (Subtype.ext (angles hr p).2) (Subtype.ext (angles hr p).1)) ?_
    change change r (rawNormal (localSource hr p)) = p.2
    exact (change r).toEquiv.eq_symm_apply.mp (Subtype.ext (normal_eq hr p))
  right_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change ((radii (change r (rawNormal p))).1 • normalizeV p.val.val.1,
      (radii (change r (rawNormal p))).2 • normalizeV p.val.val.2) = p.val.val
    have e : radii (change r (rawNormal p)) = (‖p.val.val.1‖,‖p.val.val.2‖) := by
      change ((1+(RimPlane.restore (flatten (normal p.val))).2)/2,
        1-(RimPlane.restore (flatten (normal p.val))).1) = _
      rw [restore_flatten]
      ext <;> simp only [normal] <;> ring
    rw [e]
    exact Prod.ext (smul_inv_smul₀ (norm_ne_zero_iff.mpr (positiveNorm hr p).1) _)
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr (positiveNorm hr p).2) _)
  continuous_toFun := (source_cont hr).subtype_mk _
  continuous_invFun := by
    have a : Continuous (rawNormal (k := k) (q := q) (r := r)) := by
      unfold rawNormal normal
      fun_prop
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ((change r).continuous.comp a)
    · apply Continuous.subtype_mk
      exact ((continuous_subtype_val.subtype_val.snd.norm.inv₀
        (fun p => norm_ne_zero_iff.mpr (positiveNorm hr p).2)).smul
          continuous_subtype_val.subtype_val.snd)
    · apply Continuous.subtype_mk
      exact ((continuous_subtype_val.subtype_val.fst.norm.inv₀
        (fun p => norm_ne_zero_iff.mpr (positiveNorm hr p).1)).smul
          continuous_subtype_val.subtype_val.fst)

lemma source_open : IsOpenEmbedding (sourceMap (k := k) (q := q) hr) :=
  neighborhood_open.isOpenEmbedding_subtypeVal.comp (sourceHomeo hr).isOpenEmbedding

def vertexMap (B : Upper C j D.radius) : neighborhood k q r → X :=
  imageMap B h hr ∘ (sourceHomeo hr).symm

lemma vertex_emb (B : Upper C j D.radius) : IsEmbedding (vertexMap h hr B) :=
  (image_emb B h hr).comp (sourceHomeo hr).symm.isEmbedding

lemma vertex_test (B : Upper C j D.radius) (p : neighborhood k q r) :
    matchesAt (fun s f x => shellPlots k q s (Subtype.val ∘ f) x)
      (tests A) (vertexMap h hr B) p := by
  intro n s f x _
  let g := (sourceHomeo hr).symm ∘ f
  have e : sourceMap hr ∘ g = Subtype.val ∘ f := by
    funext y
    exact congrArg Subtype.val ((sourceHomeo hr).apply_symm_apply (f y))
  have a := (source_test hr _ n s g x rfl).symm.trans (image_test B h hr _ n s g x rfl)
  rw [e] at a
  exact a

attribute [local instance] sphereCompact ballCompact

theorem inside [T2Space X] (E : T.Enlargement) (B : Upper C j D.radius) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ (a : 2*u ≤ D.radius) (b : 4*u ≤ 1)
      (p : neighborhood k q u),
      vertexMap a b B p ∈ E.block j ∧ vertexMap a b B p ∉ Correction.rest E j := by
  let g : Rim q k × Both D.radius × I → X := fun p =>
    C.finish.map (highPoint C (B.map (p.1.1,p.1.2,p.2.1)),p.2.2)
  have cg : Continuous g := C.finish.emb.continuous.comp
    (((highPoint C).continuous.comp (B.product.1.continuous.comp
      (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd.fst)))).prodMk
      continuous_snd.snd)
  let t : Both D.radius := ⟨0,neg_lt_zero.mpr D.pos,D.pos⟩
  have center (z : Rim q k) : g (z,t,0) ∉ Correction.rest E j := by
    have e : g (z,t,0) = T.cyl (T.foot j (rim z.swap),1) := by
      unfold g
      rw [C.finish.zero,B.center (z.1,z.2,t) rfl]
      change C.H.upper (C.H.insert j (rim z)) = _
      rw [C.H.newEnd]
      exact ((T.glue j _ _).mpr ⟨rim z.swap,rfl,rfl⟩).symm
    rw [e]
    rintro (⟨v,hv,ev⟩|hv)
    · cases T.cylinder.injective ev
      exact hv (Widen.foot_inside E j (mem_range_self _))
    obtain ⟨l,w,ew⟩ := mem_iUnion.mp hv
    obtain ⟨v,eq,_⟩ := (T.glue l.val _ _).mp ew.symm
    exact disjoint_left.mp (T.apart l.property)
      (mem_range_self v) (show T.foot l.val v ∈ range (T.foot j) from
        ⟨rim z.swap,congrArg Prod.fst eq⟩)
  obtain ⟨V,W,_,ow,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim q k)) (isCompact_singleton (x := (t,(0:I))))
    ((Correction.rest_closed E j).isOpen_compl.preimage cg) (by
      rintro ⟨z,v⟩ ⟨_,ht⟩
      change v = (t,0) at ht
      subst v
      exact center z)
  obtain ⟨δ,hδ,subW⟩ := Metric.isOpen_iff.mp ow (t,0) (hw (mem_singleton _))
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
    (show 0 < δ/4 by linarith))] with u hu
  intro a b p
  let v := (sourceHomeo b).symm p
  have hw' : RimPlane.split a b v.2 ∈ W := by
    apply subW
    rw [Metric.mem_ball,Prod.dist_eq,Subtype.dist_eq,Subtype.dist_eq,Real.dist_eq,Real.dist_eq]
    change max (|v.2.val.1 - 0|) (|v.2.val.2 - 0|) < δ
    rw [sub_zero,sub_zero,abs_of_nonneg (show 0 ≤ v.2.val.2 from v.2.property.2)]
    have sm : u < δ/4 := hu
    exact max_lt (by linarith [(bounds v.2).1]) (by linarith [(bounds v.2).2])
  have out : vertexMap a b B p ∉ Correction.rest E j :=
    sub (show (v.1,RimPlane.split a b v.2) ∈ V ×ˢ W from ⟨hv (mem_univ _),hw'⟩)
  exact ⟨(Correction.cover E j (C.top.2.2.1 ⟨patch B a b v,rfl⟩)).resolve_right out,out⟩

lemma shell_local (n : ℕ) (s : Set (SmoothManifolds.Euclidean n)) (f g : s → ShellDomain k q)
    (x : s) (e : f =ᶠ[𝓝 x] g) : shellPlots k q s f x ↔ shellPlots k q s g x := by
  have aux {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (u : ShellDomain k q → Y) : ambient u s f x ↔ ambient u s g x :=
    ⟨fun a => ambient_congr a (e.fun_comp u),fun a => ambient_congr a (e.symm.fun_comp u)⟩
  unfold shellPlots
  rw [e.eq_of_nhds]
  refine and_congr (continuousAt_congr e) ?_
  split
  · exact and_congr (aux (fun p => normalizeV p.val.1))
      (and_congr (aux (fun p => normalizeV p.val.2)) (aux flatRadius))
  exact aux Subtype.val

variable {Y : ShellDomain k q → X}

def FitsVertex (B : Upper C j D.radius) (Y : ShellDomain k q → X) :=
  ∀ p, Y (sourceMap hr p) = imageMap B h hr p

lemma test_of_fit (emb : IsEmbedding Y) (fit : FitsVertex h hr B Y)
    (z : ShellDomain k q) (hz : z ∈ neighborhood k q r) :
    matchesAt (shellPlots k q) (tests A) Y z := by
  let v := (sourceHomeo hr).symm ⟨z,hz⟩
  have e : sourceMap hr v = z := congrArg Subtype.val ((sourceHomeo hr).apply_symm_apply ⟨z,hz⟩)
  rw [← e]
  refine throughPatch (source_open hr).isEmbedding (source_test hr) emb shell_local
    (fun _ _ _ _ a => a.1) v ((source_open hr).isOpen_range.mem_nhds (mem_range_self _)) ?_
  rw [show Y ∘ sourceMap hr = imageMap B h hr from funext fit]
  exact image_test B h hr v

lemma test_outside (pos : 0 < r) (z : ShellDomain k q) (hz : z ∉ neighborhood k q r)
    (test : matchesAt (ambient Subtype.val) (tests A) Y z) :
    matchesAt (shellPlots k q) (tests A) Y z := by
  intro n s f x hx
  have ne : (‖(f x).val.1‖,‖(f x).val.2‖) ≠ ((1:ℝ)/2,1) := by
    rw [hx]
    intro e
    apply hz
    obtain ⟨a,b⟩ := Prod.mk.inj e
    change |1-‖z.val.2‖| < r ∧ |2*‖z.val.1‖-1| < r
    rw [a,b]
    norm_num
    exact pos
  refine Iff.trans ?_ (test n s f x hx)
  simp only [shellPlots,ite_eq_right ne]
  exact and_iff_right_of_imp (fun a => ambient_cont IsEmbedding.subtypeVal a)

lemma free_of_fit (fit : FitsVertex h hr B Y) (z : Rim q k) (s : I)
    (hs : s.val < r) (hw : s.val < P.width) (p : ShellDomain k q)
    (hp : p.val = ((1/2:ℝ) • (collar (z,s)).2.val,z.1.val)) :
    Y p = T.disk j (SurgeryData.free (P.w (collar (z,s)))) := by
  have pos := s.property.1.trans_lt hs
  let u : angle r := ⟨(0,-s.val),⟨by simpa using pos,by simpa [abs_of_nonneg s.property.1] using hs⟩,
    Or.inl le_rfl⟩
  have e : (change r u).val = (s.val,0) := by
    change flatten (0,-s.val) = _
    simp [flatten,Real.sqrt_sq s.property.1]
  rw [show p = sourceMap hr (z,change r u) from Subtype.ext (hp.trans (source_free hr z _ s e).symm),
    fit,edge_free h hr P z _ s hw e]

lemma band_of_fit (fit : FitsVertex h hr B Y) (align : D.Aligned B) (z : Rim q k) (s : I)
    (hs : s.val < r) (hw : s.val < P.width) (p : ShellDomain k q)
    (hp : p.val = ((1-(1:ℝ)/2) • z.2.val,(1+s.val) • z.1.val)) :
    Y p = T.cyl (E.band j (P.a (z.swap,s)),1) := by
  have pos := s.property.1.trans_lt hs
  let u : angle r := ⟨(-s.val,0),⟨by simpa [abs_of_nonneg s.property.1] using hs,by simpa using pos⟩,
    Or.inr le_rfl⟩
  have e : (change r u).val = (-s.val,0) := by
    change flatten (-s.val,0) = _
    simp [flatten,Real.sqrt_sq s.property.1]
  rw [show p = sourceMap hr (z,change r u) from Subtype.ext (hp.trans (source_band hr z _ s e).symm),
    fit,edge_band h hr P align z _ s hw e]

/-- A global extension of the prescribed local embedding only has to be
tested in ordinary coordinates outside the open vertex neighborhood. -/
theorem chart_of_extension (hk : 0 < k) (align : D.Aligned B)
    (pos : 0 < r) (small : r ≤ P.width)
    (Y : ShellDomain k q ≃ₜ E.block j)
    (fit : FitsVertex h hr B (Subtype.val ∘ Y))
    (test : ∀ z ∉ neighborhood k q r,
      matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ Y) z)
    (foot : ∀ (x : HandleData.Sphere k) (u : Disk q) (z : ShellDomain k q),
      z.val = (x.val,u.val) → (Y z).val = T.cyl (T.foot j (x,u),0))
    (free : ∀ (y : HandleData.Sphere q) (v : Disk k) (z : ShellDomain k q),
      r ≤ 1-‖v.val‖ → z.val = ((1/2:ℝ) • v.val,y.val) →
      (Y z).val = T.disk j (SurgeryData.free (P.w (y,v))))
    (δ : ℝ) (hδ : 0 < δ) (sδ : δ < D.radius)
    (band : ∀ (z : Rim k q) (s t : I) (p : ShellDomain k q),
      p.val = ((1-t.val/2) • z.1.val,(1+s.val) • z.2.val) →
      t = 0 ∨ (t = 1 ∧ r ≤ s.val) ∨ 1-s.val < δ →
      (Y p).val = T.cyl (E.band j (P.a (z,s)),t))
    (base : ∀ (z : Rim k q) (s : Both (2*D.radius)) (t : I) (p : ShellDomain k q),
      |s.val| < δ → t.val < δ →
      p.val = ((1-t.val) • z.1.val,(1-s.val) • z.2.val) →
      (Y p).val = C.start.map (lowPoint C ((D.incoming j).map (z.1,z.2,s)),t)) :
    Nonempty (ForwardChart C E j D B P) := by
  refine ⟨⟨Y,?_,foot,?_,δ,hδ,sδ,?_,base⟩⟩
  · intro z
    by_cases hz : z ∈ neighborhood k q r
    · exact test_of_fit h hr (IsEmbedding.subtypeVal.comp Y.isEmbedding) fit z hz
    exact test_outside pos z hz (test z hz)
  · intro y v p hp
    rcases le_or_gt r (1-‖v.val‖) with hv|hv
    · exact free y v p hv hp
    obtain ⟨⟨z,s⟩,e⟩ := collar_surj hk (y,v)
    have hs : s.val < r := by
      have a : ‖v.val‖ = 1-s.val := by
        change ‖(y,v).2.val‖ = _
        rw [← e,norm_collar]
      linarith
    have eq := free_of_fit h hr P fit z s hs (hs.trans_le small) p
    have ey : z.1 = y := congrArg Prod.fst e
    rw [e,ey] at eq
    exact eq hp
  · intro z s t p hp ht
    rcases ht with ht|ht|ht
    · exact band z s t p hp (Or.inl ht)
    · subst t
      rcases le_or_gt r s.val with hs|hs
      · exact band z s 1 p hp (Or.inr (Or.inl ⟨rfl,hs⟩))
      exact band_of_fit h hr P fit align z.swap s hs (hs.trans_le small) p hp
    exact band z s t p hp (Or.inr (Or.inr ht))

end VertexCollar
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Initial
open JointTopology HandleData Set Topology Filter Surgery.TraceCharts Surgery.Radial RimPlane Block
open scoped unitInterval ContDiff
open Classical
attribute [local instance] sphereCompact ballCompact

/-- Descend two changes of coordinates which fix the identified locus pointwise. -/
lemma reglue {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
    [CompactSpace L] [CompactSpace R] [T2Space Z]
    (l : L → Z) (r : R → Z) (il : Function.Injective l) (ir : Function.Injective r)
    (cont : Continuous (Sum.elim l r)) (sur : Function.Surjective (Sum.elim l r))
    (a : L ≃ₜ L) (b : R ≃ₜ R)
    (fix : ∀ x y, l x = r y → a x = x ∧ b y = y) :
    ∃ e : Z ≃ₜ Z, (∀ x, e (l x) = l (a x)) ∧ (∀ y, e (r y) = r (b y)) := by
  let f := Sum.elim l r
  let g := Sum.elim (l ∘ a) (r ∘ b)
  have cg : Continuous g :=
    ((cont.comp continuous_inl).comp a.continuous).sumElim
      ((cont.comp continuous_inr).comp b.continuous)
  have cross (x y) : l x = r y ↔ l (a x) = r (b y) := by
    constructor
    · intro h
      rw [(fix x y h).1,(fix x y h).2,h]
    intro h
    obtain ⟨i,j⟩ := fix _ _ h
    rwa [a.injective i,b.injective j] at h
  have ker (x y) : f x = f y ↔ g x = g y := by
    cases x <;> cases y
    · exact il.eq_iff.trans (il.comp a.injective).eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross _ _).trans eq_comm)
    exact ir.eq_iff.trans (ir.comp b.injective).eq_iff.symm
  obtain ⟨e,ce,he⟩ := Block.descend cont cg sur (fun x y => (ker x y).mp)
  have inj : Function.Injective e := by
    intro x y
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    rw [he,he]
    exact (ker u v).mpr
  have onto : Function.Surjective e := by
    intro x
    obtain ⟨u,rfl⟩ := sur x
    cases u with
    | inl v => exact ⟨l (a.symm v),(he (.inl _)).trans (congrArg l (a.apply_symm_apply v))⟩
    | inr v => exact ⟨r (b.symm v),(he (.inr _)).trans (congrArg r (b.apply_symm_apply v))⟩
  letI : CompactSpace Z := sur.compactSpace cont
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e ⟨inj,onto⟩) ce,
    fun x => he (.inl x),fun y => he (.inr y)⟩

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {j : Fin m}
variable {D : Coordinates C} {B : Upper C j D.radius} (P : Parameters C E j D B)

def diskChange : Handle k q ≃ₜ Handle k q :=
  ((Homeomorph.prodComm _ _).trans P.dsk).trans (Homeomorph.prodComm _ _)

lemma disk_wall (v : Wall k q) : diskChange P (wall v) = wall v := by
  change (P.dsk (wall v).swap).swap = _
  exact congrArg Prod.swap (P.dsk_fixed (wall v).swap v.1.property)

lemma disk_free (v : Wall q k) :
    diskChange P (SurgeryData.free v) = SurgeryData.free (P.w v) := by
  have e (u : Wall q k) : expand 1 u = wall u := by
    exact Prod.ext (Subtype.ext (one_smul ℝ _)) rfl
  have eq := P.dsk_wall 1 (by norm_num) v
  rw [e,e] at eq
  exact congrArg Prod.swap eq

lemma center_change :
    ∃ e : Handle k q ≃ₜ Handle k q,
      (∀ x, e (innerDisk x) = innerDisk (diskChange P x)) ∧
      ∀ y, e (outerDisk y) = outerDisk y := by
  refine reglue innerDisk outerDisk inner_inj outer_inj
    (by unfold innerDisk outerDisk; fun_prop) halves_surjective
    (diskChange P) (Homeomorph.refl _) ?_
  intro x y eq
  rw [← ((halves_meet y x).mp eq.symm).2]
  exact ⟨disk_wall P _,rfl⟩

lemma change_exists :
    ∃ e : ShellDomain k q ≃ₜ ShellDomain k q,
      (∀ x, e (central (innerDisk x)) = central (innerDisk (diskChange P x))) ∧
      (∀ y, e (central (outerDisk y)) = central (outerDisk y)) ∧
      ∀ p : Ring k q, e (ringPoint p) = ringPoint (P.a p.1,p.2) := by
  obtain ⟨v,hv,ov⟩ := center_change P
  have fix (x : Handle k q) (p : Ring k q) (eq : central x = ringPoint p) :
      v x = x ∧ (P.a.prodCongr (Homeomorph.refl I)) p = p := by
    rcases p with ⟨⟨z,s⟩,t⟩
    have hn := second_norm ((z,s),t)
    rw [← eq] at hn
    change ‖x.2.val‖ = 1+s.val at hn
    have e : s = 0 := Subtype.ext (show s.val = 0 by linarith [x.2.property,s.property.1])
    subst s
    rw [ring_base] at eq
    rw [central_inj eq]
    exact ⟨ov _,Prod.ext (P.a_zero z) rfl⟩
  obtain ⟨e,he,hr⟩ := reglue central ringPoint central_inj ring_injective coord_cont coord_sur
    v (P.a.prodCongr (Homeomorph.refl I)) fix
  exact ⟨e,fun x => (he _).trans (congrArg central (hv x)),
    fun y => (he _).trans (congrArg central (ov y)),hr⟩

variable [T2Space X]

def raw : ShellDomain k q ≃ₜ E.block j :=
  (change_exists P).choose.trans ((chart_emb E j).toHomeomorph.trans
    (Homeomorph.setCongr (chart_range E j)))

lemma raw_inner (p : Handle k q) :
    (raw P (central (innerDisk p))).val = T.disk j (diskChange P p) := by
  change Block.chart E j ((change_exists P).choose _) = _
  rw [(change_exists P).choose_spec.1,chart_central,RadialTurn.inner]

lemma raw_outer (w : Wall k q) (t : I) :
    (raw P (central (outerDisk (w,t)))).val = T.cyl (T.foot j w,t) := by
  change Block.chart E j ((change_exists P).choose _) = _
  rw [(change_exists P).choose_spec.2.1,chart_central,RadialTurn.outer]

lemma raw_band (p : Ring k q) :
    (raw P (ringPoint p)).val = T.cyl (E.band j (P.a p.1),p.2) := by
  change Block.chart E j ((change_exists P).choose _) = _
  rw [(change_exists P).choose_spec.2.2]
  exact chart_coord E j (.inr _)

lemma raw_foot (x : HandleData.Sphere k) (u : Disk q) (z : ShellDomain k q)
    (e : z.val = (x.val,u.val)) :
    (raw P z).val = T.cyl (T.foot j (x,u),0) := by
  have eq : z = central (outerDisk ((x,u),0)) := by
    apply Subtype.ext
    rw [e]
    simp [central,outerDisk]
  exact (congrArg (fun v => (raw P v).val) eq).trans (raw_outer P _ _)

lemma raw_free (y : HandleData.Sphere q) (v : Disk k) (z : ShellDomain k q)
    (e : z.val = ((1/2:ℝ) • v.val,y.val)) :
    (raw P z).val = T.disk j (SurgeryData.free (P.w (y,v))) := by
  have eq : z = central (innerDisk (SurgeryData.free (y,v))) := Subtype.ext e
  subst z
  exact (raw_inner P _).trans (congrArg (T.disk j) (disk_free P _))

/-- The two pieces already give a single smooth signed base coordinate,
with cylinder time twice the inward radial displacement. -/
lemma raw_seam (z : Rim k q) (s : Both (2*D.radius)) (t : I)
    (hs : |s.val| < P.width) (p : ShellDomain k q)
    (hp : p.val = ((1-t.val/2) • z.1.val,(1-s.val) • z.2.val)) :
    (raw P p).val = T.cyl ((D.incoming j).map (z.1,z.2,s),t) := by
  have bound := hs.trans (P.small.trans D.small)
  rcases le_total 0 s.val with h|h
  · let u : Disk q := ⟨(1-s.val) • z.2.val,by
      rw [norm_smul,z.2.property,mul_one,Real.norm_of_nonneg (by linarith [(abs_lt.mp bound).2])]
      linarith⟩
    have eq : p = central (outerDisk ((z.1,u),t)) := Subtype.ext hp
    subst p
    rw [(D.incoming j).radial (z.1,z.2,s) u rfl]
    exact raw_outer P _ _
  let u : I := ⟨-s.val,neg_nonneg.mpr h,by linarith [(abs_lt.mp bound).1]⟩
  have eq : p = ringPoint ((z,u),t) := by
    apply Subtype.ext
    rw [hp]
    exact Prod.ext rfl (by simp [ringPoint,u,sub_eq_add_neg])
  subst p
  have hu : u.val < P.width := by simpa [u,abs_of_nonpos h] using hs
  exact (raw_band P _).trans (congrArg (fun n => T.cyl (n,t))
    (P.lower z u hu s (neg_neg _).symm))

omit [T2Space X] in
lemma band_kept (p : Ann k q) : E.band j p ∈ T.keptSet := by
  intro hn
  obtain ⟨l,v,hv,e⟩ := mem_iUnion.mp hn
  by_cases h : j = l
  · subst l
    have eq := (E.meet j p).mp ⟨v,e⟩
    rcases p with ⟨z,s⟩
    change s = 0 at eq
    subst s
    rw [E.start] at e
    have ev := (T.framed j).1.injective e
    subst v
    exact (show ‖z.2.val‖ < 1 from hv).ne z.2.property
  exact disjoint_left.mp (E.apart h) (Or.inr (mem_range_self p)) (Or.inl ⟨v,e⟩)

open SmoothManifolds.CornerData

/-- Retain the actual normalized germ, as well as the smooth tests on
the separate closed pieces away from the vertex. -/
structure Adjustment (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m) where
  G : Correction E j
  support : Set X
  closed : IsClosed support
  low : Disjoint support T.low
  outside : Disjoint support (Correction.rest E j)
  off : ∀ x ∉ support, G.map x = x
  cylinder : ∀ p : T.N.X × I, p.1 ∈ E.footprint j → (∀ z, p ≠ (T.foot j (rim z),1)) →
    matchesAt T.cylPlots (tests A) (G.map ∘ T.cyl) p
  disk : ∀ p, (∀ z, p ≠ wall (rim z)) →
    matchesAt (handlePlots k q) (tests A) (G.map ∘ T.disk j) p
  germ : ∃ r V, Original.VertexModel (C.rimChart j) r V ∧
    ∀ (z : Rim k q) (p : angle r) (u : angle (C.rimChart j).radius), u.val = p.val →
      G.map ((C.rimChart j).chart (z,(C.rimChart j).change u)) =
        (C.rimChart j).chart (z,V p)

lemma adjustment (W : CornerManifold (d+1) X) {U : Set X}
    (cut : JointCut A S T.low U T.region) (sub : E.footprint j ⊆ C.tube j)
    (norm : Original.NormalizedPlane C E j) :
    Nonempty (Adjustment C E j) := by
  obtain ⟨K,J,⟨compact,room,inside⟩,off,edge,left,right,r,V,model,eq⟩ := norm
  let L : Original.Patch C E j := ⟨K,compact,by rw [Original.support_eq]; exact room,inside⟩
  let F : L.ReplacementPlane := ⟨J,off,edge,left,right⟩
  obtain ⟨G,onChart,out,cyl,disk⟩ := L.transfer W cut sub F
  refine ⟨⟨G,L.zone,L.closed,L.away_low W cut,L.away_rest,out,cyl,disk,r,V,model,?_⟩⟩
  intro z p u e
  exact (onChart z u).trans (congrArg (fun v => (C.rimChart j).chart (z,v)) (eq p u e))

variable (F : Adjustment C E j)

def adjusted : ShellDomain k q ≃ₜ E.block j := by
  letI : CompactSpace (ShellDomain k q) := coord_sur.compactSpace coord_cont
  let f := Subtype.val ∘ raw P
  have ef : IsEmbedding f := IsEmbedding.subtypeVal.comp (raw P).isEmbedding
  have ran : range f = E.block j := by
    rw [show f = Subtype.val ∘ raw P from rfl,range_comp,
      range_eq_univ.mpr (raw P).surjective,image_univ,Subtype.range_val]
  have eg : IsEmbedding (F.G.map ∘ f) :=
    ((F.G.cont.comp_continuous ef.continuous (fun z => Block.block_in E j (raw P z).property)
      ).isClosedEmbedding (F.G.inj.comp ef.injective)).isEmbedding
  exact eg.toHomeomorph.trans (Homeomorph.setCongr (by rw [range_comp,ran,F.G.onto]))

lemma adjusted_eq (z : ShellDomain k q) :
    (adjusted P F z).val = F.G.map (raw P z).val := rfl

lemma adjusted_foot (x : HandleData.Sphere k) (u : Disk q) (z : ShellDomain k q)
    (e : z.val = (x.val,u.val)) :
    (adjusted P F z).val = T.cyl (T.foot j (x,u),0) := by
  rw [adjusted_eq,raw_foot P x u z e]
  exact F.G.ends _ (Or.inl (Or.inl ⟨_,rfl⟩))

lemma adjusted_free (y : HandleData.Sphere q) (v : Disk k) (z : ShellDomain k q)
    (e : z.val = ((1/2:ℝ) • v.val,y.val)) :
    (adjusted P F z).val = T.disk j (SurgeryData.free (P.w (y,v))) := by
  rw [adjusted_eq,raw_free P y v z e]
  exact F.G.ends _ (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr
    ⟨j,SurgeryData.free (P.w (y,v)),(P.w (y,v)).1.property,rfl⟩))))

lemma adjusted_band_ends (z : Ann k q) (t : I) (ht : t = 0 ∨ t = 1) :
    (adjusted P F (ringPoint (z,t))).val = T.cyl (E.band j (P.a z),t) := by
  refine (congrArg F.G.map (raw_band P (z,t))).trans ?_
  apply F.G.ends
  rcases ht with rfl|rfl
  · exact Or.inl (Or.inl ⟨_,rfl⟩)
  exact Or.inl (Or.inr (Or.inl ⟨(E.band j (P.a z),1),⟨rfl,band_kept (E := E) (j := j) (P.a z)⟩,rfl⟩))

lemma adjusted_outside :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (z : Rim k q) (s t : I), 1-s.val < δ →
      (adjusted P F (ringPoint ((z,s),t))).val = T.cyl (E.band j (P.a (z,s)),t) := by
  let f := fun p : (Rim k q × I) × I => T.cyl (E.band j (P.a (p.1.1,p.2)),p.1.2)
  have cf : Continuous f := T.cylinder.continuous.comp
    (((E.emb j).continuous.comp (P.a.continuous.comp
      (continuous_fst.fst.prodMk continuous_snd))).prodMk continuous_fst.snd)
  obtain ⟨V,W,_,ow,hv,hw,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q × I)) (isCompact_singleton (x := (1:I)))
    (F.closed.isOpen_compl.preimage cf) (by
      rintro ⟨⟨z,t⟩,s⟩ ⟨_,hs⟩
      change s = 1 at hs
      subst s
      change T.cyl (E.band j (P.a (z,1)),t) ∉ F.support
      rw [P.a_far _ (by norm_num)]
      intro bad
      have fr : E.band j (z,1) ∈ frontier (E.footprint j) := by
        rw [Enlargement.footprint,E.frontier_eq]; exact mem_range_self z
      exact disjoint_left.mp F.outside bad (Or.inl ⟨_,fr.2,rfl⟩))
  obtain ⟨δ,hδ,hw'⟩ := Metric.isOpen_iff.mp ow 1 (hw (mem_singleton _))
  refine ⟨δ,hδ,?_⟩
  intro z s t hs
  refine (congrArg F.G.map (raw_band P ((z,s),t))).trans ?_
  apply F.off
  have sw : s ∈ W := hw' (by
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,show ((1:I):ℝ) = 1 from rfl,abs_of_nonpos (sub_nonpos.mpr s.property.2)]
    change -(s.val-1) < δ
    linarith)
  exact sub (show ((z,t),s) ∈ V ×ˢ W from ⟨hv (mem_univ _),sw⟩)

open RelativeTrace.Sharp RelativeTrace.Sharp.Corner

omit [T2Space X] in
lemma through {Z : Type} [TopologicalSpace Z] (f : ShellDomain k q → X) (ef : IsEmbedding f)
    (b : Z → ShellDomain k q) (eb : IsEmbedding b) (p : Z)
    (op : range b ∈ 𝓝 (b p))
    (test : matchesAt (ambient (Subtype.val ∘ b)) (tests A) (f ∘ b) p) :
    matchesAt (ambient Subtype.val) (tests A) f (b p) := by
  refine throughPatch eb (fun _ _ _ _ _ _ => Iff.rfl) ef ?_ ?_ p op test
  · intro n s f g x e
    exact ⟨fun a => ambient_congr a (e.fun_comp Subtype.val),
      fun a => ambient_congr a (e.symm.fun_comp Subtype.val)⟩
  exact fun _ _ _ _ a => ambient_cont IsEmbedding.subtypeVal a

variable {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} {x : s}

omit [T2Space X] in
lemma good_half (v : s → V k) :
    Good x (fun y => (1/2:ℝ) • v y) ↔ Good x v := by
  constructor
  · intro h
    have a : Good x (fun y => (2:ℝ) • (1/2:ℝ) • v y) :=
      ambient_comp (i := id) h isOpen_univ (mem_univ _) (g := fun z => (2:ℝ) • z) (by fun_prop)
    simpa only [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] using a
  exact fun h => ambient_comp (i := id) h isOpen_univ (mem_univ _)
    (g := fun z => (1/2:ℝ) • z) (by fun_prop)

omit [T2Space X] in
lemma swap_plot (v : s → Handle k q) :
    handlePlots k q s v x ↔ handlePlots q k s (Prod.swap ∘ v) x := by
  change Good x (fun y => ((v y).1.val,(v y).2.val)) ↔
    Good x (fun y => ((v y).2.val,(v y).1.val))
  rw [goodPair,goodPair,and_comm]

omit [T2Space X] in
lemma disk_plot (v : s → Handle k q) :
    ambient (Subtype.val ∘ central ∘ innerDisk) s v x ↔
      handlePlots k q s (diskChange P ∘ v) x := by
  refine Iff.trans ?_ ((swap_plot (x := x) v).trans
    ((P.dsk_smooth _ n s (Prod.swap ∘ v) x rfl).trans
      (swap_plot (x := x) (P.dsk ∘ Prod.swap ∘ v))))
  change Good x (fun y => ((1/2:ℝ) • (v y).1.val,(v y).2.val)) ↔
    Good x (fun y => ((v y).1.val,(v y).2.val))
  rw [goodPair,goodPair,good_half]

def innerPoint (p : Handle k q) : ShellDomain k q := central (innerDisk p)
def outerPoint (p : Wall k q × I) : ShellDomain k q := central (outerDisk p)

omit [T2Space X] in
lemma cases_shell (p : ShellDomain k q) :
    p ∈ range innerPoint ∨ p ∈ range outerPoint ∨ p ∈ range ringPoint := by
  obtain ⟨z,rfl⟩ := coord_sur p
  cases z with
  | inr z => exact Or.inr (Or.inr ⟨z,rfl⟩)
  | inl z =>
    obtain ⟨w,rfl⟩ := halves_surjective z
    cases w with
    | inl v => exact Or.inl ⟨v,rfl⟩
    | inr v => exact Or.inr (Or.inl ⟨v,rfl⟩)

lemma inner_test (p : Handle k q) (hp : ‖p.1.val‖ < 1) :
    matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ adjusted P F) (innerPoint p) := by
  have eb : IsEmbedding (innerPoint (k := k) (q := q)) :=
    ((show Continuous (@innerPoint k q) by unfold innerPoint central innerDisk; fun_prop
      ).isClosedEmbedding (central_inj.comp inner_inj)).isEmbedding
  refine through _ (IsEmbedding.subtypeVal.comp (adjusted P F).isEmbedding) _ eb p ?_ ?_
  · have small : ‖(innerPoint p).val.1‖ < 1/2 := by
      change ‖(1/2:ℝ) • p.1.val‖ < _
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith
    apply mem_of_superset ((isOpen_lt continuous_subtype_val.fst.norm continuous_const).mem_nhds small)
    intro z hz
    change ‖z.val.1‖ < 1/2 at hz
    rcases cases_shell z with a|⟨u,rfl⟩|⟨u,rfl⟩
    · exact a
    · change ‖(outerDisk u).1.val‖ < 1/2 at hz
      rw [outer_norm] at hz
      linarith [u.2.property.2]
    rw [first_norm] at hz
    linarith [u.2.property.2]
  have eq : (Subtype.val ∘ adjusted P F) ∘ innerPoint = (F.G.map ∘ T.disk j) ∘ diskChange P :=
    funext fun v => congrArg F.G.map (raw_inner P v)
  rw [eq]
  have ne (z : Rim k q) : diskChange P p ≠ wall (rim z) := by
    intro e
    have ep := (diskChange P).injective (e.trans (disk_wall P (rim z)).symm)
    rw [ep] at hp
    exact hp.ne z.1.property
  intro n s v x hx
  exact (disk_plot P v).trans (F.disk _ ne n s (diskChange P ∘ v) x (congrArg (diskChange P) hx))

omit [T2Space X] in
lemma positive_polar (a : s → ℝ) (v : s → HandleData.Sphere k) (pos : ∀ y, 0 < a y) :
    Good x (fun y => a y • (v y).val) ↔
      Good x (fun y => (v y).val) ∧ Good x a := by
  have e (y : s) : ‖a y • (v y).val‖ = a y := by
    rw [norm_smul,(v y).property,mul_one,Real.norm_of_nonneg (pos y).le]
  have nz : a x • (v x).val ≠ 0 := norm_ne_zero_iff.mp (by rw [e]; exact (pos x).ne')
  have f (y : s) : normalizeV (a y • (v y).val) = (v y).val := by
    rw [normalizeV,e,inv_smul_smul₀ (pos y).ne']
  exact ⟨fun h => ⟨by simpa only [f] using h.normalized nz,by simpa only [e] using h.norm nz⟩,
    fun h => h.2.smul h.1⟩

omit [T2Space X] in
lemma time_polar (t : s → I) (v : s → HandleData.Sphere k) :
    Good x (fun y => (1-(t y).val/2) • (v y).val) ↔
      Good x (fun y => (v y).val) ∧ Good x (fun y => (t y).val) := by
  rw [positive_polar _ _ (fun y => by linarith [(t y).property.2]),goodOneSub]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    have a : Good x (fun y => (t y).val / 2 * 2) :=
      ambient_comp (i := id) h isOpen_univ (mem_univ _) (g := fun z => z * 2) (by fun_prop)
    simpa only [div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using a
  exact fun h => ambient_comp (i := id) h isOpen_univ (mem_univ _) (g := fun z => z/2) (by fun_prop)

omit [T2Space X] in
lemma outer_plot (v : s → Wall k q × I) :
    ambient (Subtype.val ∘ outerPoint) s v x ↔
    T.cylPlots s (fun y => (T.foot j (v y).1,(v y).2)) x := by
  refine Iff.trans ?_ (and_congr ((T.framed j).2 _ n s (fun y => (v y).1) x rfl) Iff.rfl)
  change Good x (fun y => ((1-(v y).2.val/2) • (v y).1.1.val,(v y).1.2.val)) ↔
    Good x (fun y => ((v y).1.1.val,(v y).1.2.val)) ∧ Good x (fun y => (v y).2.val)
  rw [goodPair,time_polar,goodPair]
  tauto

omit [T2Space X] in
lemma band_plot (v : s → Ring k q) :
    ambient (Subtype.val ∘ ringPoint) s v x ↔
    T.cylPlots s (fun y => (E.band j (P.a (v y).1),(v y).2)) x := by
  have e := (P.a_smooth _ n s (fun y => (v y).1) x rfl)
  have a := E.smooth j _ n s (fun y => P.a (v y).1) x rfl
  have eq (f : s → Ann k q) : ambient annCoord s f x ↔
      ambient (fun p => (p.1.1.val,p.1.2.val,p.2.val)) s f x := by
    change Good x (fun y => (((f y).1.1.val,(f y).1.2.val),(f y).2.val)) ↔
      Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val))
    simp only [goodPair,and_assoc]
  refine Iff.trans ?_ (and_congr (e.trans ((eq _).trans a)) Iff.rfl)
  change Good x (fun y => ((1-(v y).2.val/2) • (v y).1.1.1.val,
      (1+(v y).1.2.val) • (v y).1.1.2.val)) ↔
    Good x (fun y => (((v y).1.1.1.val,(v y).1.1.2.val),(v y).1.2.val)) ∧
    Good x (fun y => (v y).2.val)
  simp only [goodPair,time_polar]
  rw [positive_polar _ _ (fun y => by linarith [(v y).1.2.property.1])]
  simp only [← sub_neg_eq_add,goodOneSub,goodNeg]
  tauto

lemma outer_test (w : Wall k q) (t : I) (ht : t.val < 1) (hw : ‖w.2.val‖ < 1) :
    matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ adjusted P F) (outerPoint (w,t)) := by
  have eb : IsEmbedding (outerPoint (k := k) (q := q)) :=
    ((show Continuous (@outerPoint k q) by unfold outerPoint central outerDisk; fun_prop
      ).isClosedEmbedding (central_inj.comp outer_inj)).isEmbedding
  refine through _ (IsEmbedding.subtypeVal.comp (adjusted P F).isEmbedding) _ eb (w,t) ?_ ?_
  · have big : 1/2 < ‖(outerPoint (w,t)).val.1‖ := by
      change 1/2 < ‖(outerDisk (w,t)).1.val‖
      rw [outer_norm]
      dsimp; linarith
    have small : ‖(outerPoint (w,t)).val.2‖ < 1 := hw
    apply mem_of_superset (inter_mem
      ((isOpen_lt continuous_const continuous_subtype_val.fst.norm).mem_nhds big)
      ((isOpen_lt continuous_subtype_val.snd.norm continuous_const).mem_nhds small))
    intro z hz
    change 1/2 < ‖z.val.1‖ ∧ ‖z.val.2‖ < 1 at hz
    rcases cases_shell z with ⟨u,rfl⟩|a|⟨u,rfl⟩
    · have e : 1/2 < ‖(1/2:ℝ) • u.1.val‖ := hz.1
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at e
      linarith [u.1.property]
    · exact a
    rw [second_norm] at hz
    linarith [u.1.2.property.1]
  let g : Wall k q × I → T.N.X × I := fun p => (T.foot j p.1,p.2)
  have eq : (Subtype.val ∘ adjusted P F) ∘ outerPoint = (F.G.map ∘ T.cyl) ∘ g :=
    funext fun p => congrArg F.G.map (raw_outer P p.1 p.2)
  rw [eq]
  have ne (z : Rim k q) : g (w,t) ≠ (T.foot j (rim z),1) :=
    fun e => ht.ne (congrArg (fun p : T.N.X × I => p.2.val) e)
  intro n s v x hx
  exact (outer_plot (T := T) (j := j) v).trans
    (F.cylinder _ (Or.inl (mem_range_self w)) ne n s (g ∘ v) x (congrArg g hx))

lemma band_test (p : Ring k q) (hp : 0 < p.1.2.val) :
    matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ adjusted P F) (ringPoint p) := by
  have eb : IsEmbedding (ringPoint (k := k) (q := q)) :=
    ((show Continuous (@ringPoint k q) by unfold ringPoint; fun_prop
      ).isClosedEmbedding ring_injective).isEmbedding
  refine through _ (IsEmbedding.subtypeVal.comp (adjusted P F).isEmbedding) ringPoint eb p ?_ ?_
  · have big : 1 < ‖(ringPoint p).val.2‖ := by rw [second_norm]; linarith
    apply mem_of_superset ((isOpen_lt continuous_const continuous_subtype_val.snd.norm).mem_nhds big)
    intro z hz
    change 1 < ‖z.val.2‖ at hz
    rcases cases_shell z with ⟨u,rfl⟩|⟨u,rfl⟩|a
    · exact (hz.not_ge u.2.property).elim
    · exact (hz.not_ge u.1.2.property).elim
    exact a
  let g : Ring k q → T.N.X × I := fun p => (E.band j (P.a p.1),p.2)
  have eq : (Subtype.val ∘ adjusted P F) ∘ ringPoint = (F.G.map ∘ T.cyl) ∘ g :=
    funext fun p => congrArg F.G.map (raw_band P p)
  rw [eq]
  have ne (z : Rim k q) : g p ≠ (T.foot j (rim z),1) := by
    intro e
    have a := (E.emb j).injective ((congrArg Prod.fst e).trans (E.start j z).symm)
    have b := P.a.injective (a.trans (P.a_zero z).symm)
    exact hp.ne' (congrArg (fun u : Ann k q => u.2.val) b)
  intro n s v x hx
  exact (band_plot P v).trans
    (F.cylinder _ (Or.inr (mem_range_self (P.a p.1))) ne n s (g ∘ v) x (congrArg g hx))

abbrev StripBox (k q : ℕ) (r : ℝ) := (Rim k q × Icc (-r) r) × I

variable {r : ℝ} (hr : r < 1)

def stripPoint (p : StripBox k q r) : ShellDomain k q :=
  ⟨((1-p.2.val/2) • p.1.1.1.val,(1-p.1.2.val) • p.1.1.2.val),by
    have a : 0 < 1-p.2.val/2 := by linarith [p.2.property.2]
    have b : 0 < 1-p.1.2.val := by linarith [p.1.2.property.2]
    simp only [norm_smul,p.1.1.1.property,p.1.1.2.property,mul_one,
      Real.norm_of_nonneg a.le,Real.norm_of_nonneg b.le]
    exact ⟨by linarith [p.2.property.1],by linarith [p.1.2.property.1],
      Or.inr (by linarith [p.2.property.2])⟩⟩

omit [T2Space X] in
lemma strip_emb : IsEmbedding (stripPoint (k := k) (q := q) hr) := by
  have c : Continuous (stripPoint (k := k) (q := q) hr) := by unfold stripPoint; fun_prop
  refine (c.isClosedEmbedding ?_).isEmbedding
  have e (p : StripBox k q r) :
      (‖(stripPoint hr p).val.1‖,‖(stripPoint hr p).val.2‖) = (1-p.2.val/2,1-p.1.2.val) := by
    simp only [stripPoint,norm_smul,p.1.1.1.property,p.1.1.2.property,mul_one,
      Real.norm_of_nonneg (by linarith [p.2.property.2] : 0 ≤ 1-p.2.val/2),
      Real.norm_of_nonneg (by linarith [p.1.2.property.2] : 0 ≤ 1-p.1.2.val)]
  rintro ⟨⟨⟨x,y⟩,s⟩,t⟩ ⟨⟨⟨u,v⟩,a⟩,b⟩ h
  have eq := e (((x,y),s),t)
  rw [h,e] at eq
  obtain ⟨i,j⟩ := Prod.mk.inj eq
  dsimp at i j
  have eb : t = b := Subtype.ext (by linarith)
  have ea : s = a := Subtype.ext (by linarith)
  subst a b
  have ex := congrArg (fun p : ShellDomain k q => p.val.1) h
  have ey := congrArg (fun p : ShellDomain k q => p.val.2) h
  exact Prod.ext (Prod.ext (Prod.ext
    (Subtype.ext (smul_right_injective (V k) (by linarith [t.property.2] : 1-t.val/2 ≠ 0) ex))
    (Subtype.ext (smul_right_injective (V q) (by linarith [s.property.2] : 1-s.val ≠ 0) ey)))
    rfl) rfl

omit [T2Space X] in
lemma strip_range (z : ShellDomain k q) (hz : 1/2 ≤ ‖z.val.1‖)
    (hy : |1-‖z.val.2‖| ≤ r) : z ∈ range (stripPoint hr) := by
  have a : z.val.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have b : z.val.2 ≠ 0 := norm_ne_zero_iff.mp (by linarith [(abs_le.mp hy).2])
  let t : I := ⟨2*(1-‖z.val.1‖),by constructor <;> linarith [z.property.1]⟩
  let s : Icc (-r) r := ⟨1-‖z.val.2‖,abs_le.mp hy⟩
  let v : Rim k q := (⟨_,normalizeV_norm a⟩,⟨_,normalizeV_norm b⟩)
  refine ⟨((v,s),t),Subtype.ext (Prod.ext ?_ ?_)⟩
  · change (1-t.val/2) • normalizeV z.val.1 = _
    rw [show 1-t.val/2 = ‖z.val.1‖ by unfold t; dsimp; ring,normalizeV,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr a)]
  · change (1-s.val) • normalizeV z.val.2 = _
    rw [show 1-s.val = ‖z.val.2‖ by unfold s; dsimp; ring,normalizeV,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr b)]

lemma seam_test (z : ShellDomain k q) (hz : 1/2 < ‖z.val.1‖) (hy : ‖z.val.2‖ = 1) :
    matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ adjusted P F) z := by
  let w := P.width/2
  have pos : 0 < w := half_pos P.pos
  have small : w < P.width := half_lt_self P.pos
  have lt := small.trans (P.small.trans D.small)
  have op : range (stripPoint (k := k) (q := q) lt) ∈ 𝓝 z := by
    have s : |1-‖z.val.2‖| < w := by simpa [hy] using pos
    have o : IsOpen {v : ShellDomain k q | |1-‖v.val.2‖| < w} :=
      isOpen_lt (continuous_const.sub continuous_subtype_val.snd.norm).abs continuous_const
    apply mem_of_superset (inter_mem
      ((isOpen_lt continuous_const continuous_subtype_val.fst.norm).mem_nhds hz) (o.mem_nhds s))
    intro v h
    exact strip_range lt v (le_of_lt h.1) (le_of_lt h.2)
  obtain ⟨p,rfl⟩ := mem_of_mem_nhds op
  refine through _ (IsEmbedding.subtypeVal.comp (adjusted P F).isEmbedding)
    _ (strip_emb lt) p op ?_
  have less (a : Icc (-w) w) : |a.val| < P.width := (abs_le.mpr a.property).trans_lt small
  let u : Icc (-w) w → Both (2*D.radius) := fun a =>
    ⟨a.val,abs_lt.mp ((less a).trans (by linarith [P.small,D.pos]))⟩
  let c : StripBox k q w → PolarStrip k q (2*D.radius) := fun a =>
    (a.1.1.1,a.1.1.2,u a.1.2)
  let g := fun a : StripBox k q w => ((D.incoming j).map (c a),a.2)
  have e : (Subtype.val ∘ adjusted P F) ∘ stripPoint lt = (F.G.map ∘ T.cyl) ∘ g :=
    funext fun a => congrArg F.G.map
      (raw_seam P a.1.1 (u a.1.2) a.2 (less _) (stripPoint lt a) rfl)
  rw [e]
  have mem : (g p).1 ∈ E.footprint j := by
    rcases le_total 0 p.1.2.val with a|a
    · exact Or.inl (((D.incoming j).side (c p)).mpr a)
    let s : I := ⟨-p.1.2.val,neg_nonneg.mpr a,by linarith [p.1.2.property.1]⟩
    have hs : s.val < P.width := by simpa [s,abs_of_nonpos a] using less p.1.2
    exact Or.inr ⟨_,P.lower p.1.1 s hs (u p.1.2) (neg_neg _).symm⟩
  have ne (v : Rim k q) : g p ≠ (T.foot j (rim v),1) := by
    intro eq
    have h : p.2.val = 1 := congrArg (fun a : T.N.X × I => a.2.val) eq
    change 1/2 < ‖(1-p.2.val/2) • p.1.1.1.val‖ at hz
    rw [norm_smul,h,p.1.1.1.property] at hz
    norm_num at hz
  intro n s f x hx
  refine Iff.trans ?_ (F.cylinder _ mem ne n s (g ∘ f) x (congrArg g hx))
  refine Iff.trans ?_ (and_congr ((D.incoming j).product.2 _ n s (c ∘ f) x rfl) Iff.rfl)
  change Good x (fun y => ((1-(f y).2.val/2) • (f y).1.1.1.val,
      (1-(f y).1.2.val) • (f y).1.1.2.val)) ↔
    Good x (fun y => ((f y).1.1.1.val,(f y).1.1.2.val,(f y).1.2.val)) ∧
    Good x (fun y => (f y).2.val)
  simp only [goodPair,time_polar]
  rw [positive_polar _ _ (fun y => by linarith [(f y).1.2.property.2]),goodOneSub]
  tauto

def joining (k q : ℕ) : Set (ShellDomain k q) := {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ ≤ 1}

theorem away_wall (z : ShellDomain k q) (hz : z ∉ joining k q) :
    matchesAt (ambient Subtype.val) (tests A) (Subtype.val ∘ adjusted P F) z := by
  rcases cases_shell z with ⟨p,rfl⟩|⟨⟨w,t⟩,rfl⟩|⟨p,rfl⟩
  · apply inner_test
    apply lt_of_le_of_ne p.1.property
    intro h
    apply hz
    refine ⟨?_,p.2.property⟩
    change ‖(1/2:ℝ) • p.1.val‖ = _
    rw [norm_smul,h,mul_one,Real.norm_of_nonneg (by norm_num)]
  · have ht : t.val < 1 := by
      apply lt_of_le_of_ne t.property.2
      intro h
      apply hz
      refine ⟨?_,w.2.property⟩
      change ‖(outerDisk (w,t)).1.val‖ = _
      rw [outer_norm]
      dsimp; linarith
    rcases w.2.property.lt_or_eq with hw|hw
    · exact outer_test P F w t ht hw
    refine seam_test P F (outerPoint (w,t)) ?_ hw
    change 1/2 < ‖(outerDisk (w,t)).1.val‖
    rw [outer_norm]
    dsimp; linarith
  · rcases p.1.2.property.1.lt_or_eq with hs|hs
    · exact band_test P F p hs
    have e : ‖(ringPoint p).val.2‖ = 1 := by rw [second_norm,← hs,add_zero]
    refine seam_test P F (ringPoint p) ?_ e
    apply lt_of_le_of_ne
    · rw [first_norm]; linarith [p.2.property.2]
    exact fun h => hz ⟨h.symm,e.le⟩

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Initial

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.CollarFit
open JointTopology HandleData Set Filter Topology RelativeTrace.Sharp RelativeTrace.Sharp.Corner
open scoped unitInterval
open Classical

abbrev HalfBox (k q : ℕ) (r : ℝ) := Domain k q (zone false r)

variable {k q : ℕ} {r : ℝ} {Z : Type} [TopologicalSpace Z] {Q : Plots Z} {K : Set Z}
  {b c e : HalfBox k q r → Z}

/-- Move one parametrization to another on a uniform neighborhood of the rim
while fixing a prescribed closed subset. -/
def Related (Q : Plots Z) (K : Set Z) (b c : HalfBox k q r → Z) :=
  ∃ A : Change Q Q, (∀ x ∈ K, A.path 1 x = x) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : HalfBox k q r, w.2.val ∈ square δ → A.path 1 (b w) = c w

lemma Related.symm (a : Related Q K b c) : Related Q K c b := by
  obtain ⟨A,fix,δ,hδ,h⟩ := a
  exact ⟨A.symm,fun x hx => (A.path 1).symm_apply_eq.mpr (fix x hx).symm,δ,hδ,
    fun w hw => (A.path 1).symm_apply_eq.mpr (h w hw).symm⟩

lemma Related.trans (a : Related Q K b c) (d : Related Q K c e) : Related Q K b e := by
  obtain ⟨A,fix,δ,hδ,h⟩ := a
  obtain ⟨B,fx,η,hη,g⟩ := d
  refine ⟨A.trans B,fun x hx => (congrArg (B.path 1) (fix x hx)).trans (fx x hx),
    min δ η,lt_min hδ hη,?_⟩
  intro w hw
  rw [square_iff,lt_min_iff] at hw
  exact (congrArg (B.path 1) (h w ((square_iff _ _).mpr hw.1))).trans
    (g w ((square_iff _ _).mpr hw.2))

lemma propagate (f : ℝ → HalfBox k q r → Z)
    (step : ∀ s : I, ∀ᶠ t : I in 𝓝 s, Related Q K (f s.val) (f t.val)) :
    Related Q K (f 0) (f 1) := by
  let U := {s : I | Related Q K (f 0) (f s.val)}
  have op : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (step s).mono fun _ ht h' => hs (Related.trans h' ht.symm)
    exact isOpen_iff_mem_nhds.mpr fun s hs => (step s).mono fun _ ht => Related.trans hs ht
  exact (show (1 : I) ∈ U from op.eq_univ ⟨0,(step 0).self_of_nhds⟩ ▸ mem_univ _)

lemma stationary (hc : Function.Injective c) (p : HalfBox k q r)
    (hp : b p = c p) (s : ℝ) : motion b c s p = b p := by
  have m : blend s p.2.val p.2.val ∈ zone false r := by rw [blend_self]; exact p.2.property
  unfold motion
  rw [hp,interpolate_apply hc _ _ _ _ p rfl m]
  exact congrArg c (Prod.ext (by simp [rimBlend,sphereBlend_self])
    (Subtype.ext (blend_self _ _)))

variable [CompactSpace Z] [T2Space Z]

theorem relative_motion (H : Overlap (r := false) (ρ := r) («σ» := r) Q b c)
    (loc : LocalPlots Q) (det : Detects Q) (cl : IsClosed K)
    (fix : ∀ p, b p ∈ K → b p = c p) :
    Related Q K b c := by
  let f := motion b c
  have same (s : ℝ) (z : Rim k q) : f s (originPt false H.src z) = b (originPt false H.src z) :=
    stationary H.second.1.injective _ (H.center z) s
  have rel : Related Q K (f 0) (f 1) := by
    apply propagate f
    intro s
    obtain ⟨d,hd,inj,model⟩ := H.uniform s.property
    let U := Kᶜ ∪ b '' inner k q false r d
    have o : IsOpen U := cl.isOpen_compl.union (H.first.1.isOpenMap _ open_inner)
    have near (z : Rim k q) : originPt false H.src z ∈ interior (f s.val ⁻¹' U) := by
      let w := originPt false H.src z
      have hw : w.2.val ∈ square d := by change (0 : Plane) ∈ square d; simp [square,hd]
      have a := (model w hw).choose_spec.slice H.second.1
      apply mem_interior_iff_mem_nhds.mpr
      change U ∈ map (f s.val) (𝓝 w)
      rw [show map (f s.val) (𝓝 w) = 𝓝 (f s.val w) from a.1,same]
      exact o.mem_nhds (Or.inr ⟨w,hw,rfl⟩)
    obtain ⟨u,hu,sub⟩ := uniformSquare (zero_zone false H.src) isOpen_interior near
    let δ := min (min d u) (r/2)
    have pos : 0 < δ := lt_min (lt_min hd hu) (half_pos H.src)
    have sm (p : HalfBox k q r) (hp : p ∈ inner k q false r δ) :
        p.2.val ∈ square d ∧ p.2.val ∈ square u := by
      change p.2.val ∈ square (min (min d u) (r/2)) at hp
      simp only [square_iff,lt_min_iff] at hp ⊢
      exact hp.1
    have J : Corner.Strip (r := false) (ρ := r) («σ» := r) Q c f s.val δ :=
      ⟨pos,lt_of_le_of_lt (min_le_right _ _) (half_lt_self H.src),H.second,
        inj.mono (fun w hw => (sm w hw).1),fun w hw => model w (sm w hw).1⟩
    let χ := cutoff pos
    have L := J.step χ loc det
    have hv : ContinuousAt (Subtype.val : I → ℝ) s := continuous_subtype_val.continuousAt
    filter_upwards [hv.eventually L.change] with t ht
    obtain ⟨A,hA⟩ := ht
    have h1 : stepTime s.val t.val 1 = t.val := by simp [stepTime]
    refine ⟨A,?_,δ/4,by positivity,?_⟩
    · intro x hx
      rw [hA,h1]
      by_cases h : x ∈ f s.val '' inner k q false r δ
      · obtain ⟨p,hp,rfl⟩ := h
        have mem : f s.val p ∈ U := interior_subset (s := f s.val ⁻¹' U) (sub p (sm p hp).2)
        obtain ⟨v,hv,ev⟩ := mem.resolve_left (fun a => a hx)
        have he := fix v (ev.symm ▸ hx)
        have stat (a : ℝ) : f a v = b v := stationary H.second.1.injective v he a
        have ep : v = p := inj hv (sm p hp).1 ((stat _).trans ev)
        subst p
        rw [J.eval χ _ _ hp,stat,stat]
      unfold extend
      rw [dite_eq_right h]
    intro w hw
    rw [hA,h1]
    exact J.exact_near χ _ _ hw
  obtain ⟨A,fx,δ,hδ,h⟩ := rel
  have near (z : Rim k q) : originPt false H.src z ∈ b ⁻¹' range c :=
    ⟨_,(H.center z).symm⟩
  obtain ⟨u,hu,sub⟩ := uniformSquare (zero_zone false H.src)
    (H.second.1.isOpen_range.preimage H.first.1.continuous) near
  refine ⟨A,fx,min δ u,lt_min hδ hu,?_⟩
  intro w hw
  rw [square_iff,lt_min_iff] at hw
  have a : f 0 w = b w := interpolate_zero H.second.1.injective _ _ _
  have d : f 1 w = c w := interpolate_one H.second.1.injective _ _ _
    (sub w ((square_iff _ _).mpr hw.2)) w.2.property
  exact (congrArg (A.path 1) a.symm).trans ((h w ((square_iff _ _).mpr hw.1)).trans d)

open Surgery.TraceCharts Surgery.Radial
attribute [local instance] sphereCompact ballCompact

def protectedSet (k q : ℕ) : Set (ShellDomain k q) :=
  {p | ‖p.val.1‖ ≤ 3/4} ∪ {p | 3/2 ≤ ‖p.val.2‖} ∪ {p | ‖p.val.1‖ = 1}

lemma protected_closed : IsClosed (protectedSet k q) :=
  ((isClosed_le continuous_subtype_val.fst.norm continuous_const).union
    (isClosed_le continuous_const continuous_subtype_val.snd.norm)).union
      (isClosed_eq continuous_subtype_val.fst.norm continuous_const)

variable (hr : r ≤ 1/4)

lemma bounds (p : HalfBox k q r) :
    0 ≤ p.2.val.1 ∧ p.2.val.1 < r ∧ |p.2.val.2| < r :=
  ⟨p.2.property.2,(abs_lt.mp p.2.property.1.1).2,p.2.property.1.2⟩

def radial (p : HalfBox k q r) : ShellDomain k q :=
  ⟨((1-p.2.val.1) • p.1.1.val,(1-p.2.val.2) • p.1.2.val),by
    obtain ⟨a,b,c⟩ := bounds p
    rw [abs_lt] at c
    simp only [norm_smul,p.1.1.property,p.1.2.property,mul_one,
      Real.norm_of_nonneg (show 0 ≤ 1-p.2.val.1 by linarith),
      Real.norm_of_nonneg (show 0 ≤ 1-p.2.val.2 by linarith)]
    exact ⟨by linarith,by linarith,Or.inr (by linarith)⟩⟩

def depth (z : ShellDomain k q) : Plane := (1-‖z.val.1‖,1-‖z.val.2‖)

lemma radial_depth (p : HalfBox k q r) : depth (radial hr p) = p.2.val := by
  obtain ⟨a,b,c⟩ := bounds p
  rw [abs_lt] at c
  simp only [depth,radial,norm_smul,p.1.1.property,p.1.2.property,mul_one,
    Real.norm_of_nonneg (show 0 ≤ 1-p.2.val.1 by linarith),
    Real.norm_of_nonneg (show 0 ≤ 1-p.2.val.2 by linarith),sub_sub_cancel]

lemma radial_fixed (p : HalfBox k q r) :
    radial hr p ∈ protectedSet k q ↔ p.2.val.1 = 0 := by
  obtain ⟨a,b,c⟩ := bounds p
  rw [abs_lt] at c
  have e : 1-‖(radial hr p).val.1‖ = p.2.val.1 := congrArg Prod.fst (radial_depth hr p)
  have f : 1-‖(radial hr p).val.2‖ = p.2.val.2 := congrArg Prod.snd (radial_depth hr p)
  simp only [protectedSet,mem_union,mem_ofPred_eq]
  constructor
  · rintro ((h|h)|h) <;> linarith
  exact fun h => Or.inr (by linarith)

lemma radial_open : IsOpenEmbedding (radial (k := k) (q := q) hr) := by
  let U : Set (ShellDomain k q) := depth ⁻¹' square r
  have o : IsOpen U :=
    ((isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)).preimage
        (show Continuous (depth (k := k) (q := q)) by unfold depth; fun_prop)
  have nz (z : U) : z.val.val.1 ≠ 0 ∧ z.val.val.2 ≠ 0 := by
    have a : |1-‖z.val.val.1‖| < r := z.property.1
    have b : |1-‖z.val.val.2‖| < r := z.property.2
    rw [abs_lt] at a b
    constructor <;> apply norm_ne_zero_iff.mp <;> linarith
  let inv : U → HalfBox k q r := fun z =>
    ((⟨_,normalizeV_norm (nz z).1⟩,⟨_,normalizeV_norm (nz z).2⟩),
      ⟨depth z.val,z.property,sub_nonneg.mpr z.val.property.1⟩)
  have ci : Continuous inv := by
    have h : Continuous (depth (k := k) (q := q)) := by unfold depth; fun_prop
    refine Continuous.prodMk (Continuous.prodMk ?_ ?_) ((h.comp continuous_subtype_val).subtype_mk _)
    · apply Continuous.subtype_mk
      exact (continuous_subtype_val.subtype_val.fst.norm.inv₀
        (fun p => norm_ne_zero_iff.mpr (nz p).1)).smul continuous_subtype_val.subtype_val.fst
    · apply Continuous.subtype_mk
      exact (continuous_subtype_val.subtype_val.snd.norm.inv₀
        (fun p => norm_ne_zero_iff.mpr (nz p).2)).smul continuous_subtype_val.subtype_val.snd
  let f : HalfBox k q r → U := fun p => ⟨radial hr p,show depth (radial hr p) ∈ square r by
    rw [radial_depth]; exact p.2.property.1⟩
  have cf : Continuous f := (show Continuous (radial (k := k) (q := q) hr) by
    unfold radial; fun_prop).subtype_mk _
  have ri : Function.RightInverse inv f := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    change ((1-(1-‖z.val.val.1‖)) • normalizeV z.val.val.1,
      (1-(1-‖z.val.val.2‖)) • normalizeV z.val.val.2) = _
    simp only [sub_sub_cancel,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz z).1),
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (nz z).2)]
  have li : Function.LeftInverse inv f := by
    intro p
    obtain ⟨a,b,c⟩ := bounds p
    rw [abs_lt] at c
    refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) (Subtype.ext (radial_depth hr p))
    · change normalizeV ((1-p.2.val.1) • p.1.1.val) = _
      rw [normalizeV,norm_smul,p.1.1.property,mul_one,Real.norm_of_nonneg (by linarith),
        inv_smul_smul₀ (by linarith)]
    · change normalizeV ((1-p.2.val.2) • p.1.2.val) = _
      rw [normalizeV,norm_smul,p.1.2.property,mul_one,Real.norm_of_nonneg (by linarith),
        inv_smul_smul₀ (by linarith)]
  let e : HalfBox k q r ≃ₜ U := ⟨⟨f,inv,li,ri⟩,cf,ci⟩
  exact o.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

lemma radial_product :
    openProduct (seamPlots k q _) (ambient Subtype.val) (radial (k := k) (q := q) hr) := by
  refine ⟨radial_open hr,?_⟩
  intro p n s f x _
  refine (goodSeam (x := x) f).trans ?_
  change _ ↔ Good x (fun y => ((1-(f y).2.val.1) • (f y).1.1.val,
    (1-(f y).2.val.2) • (f y).1.2.val))
  rw [goodPair,Initial.positive_polar _ _ (fun y => by linarith [(bounds (f y)).2.1]),
    Initial.positive_polar _ _ (fun y => by linarith [(abs_lt.mp (bounds (f y)).2.2).2]),
    goodOneSub,goodOneSub]
  tauto

variable {X : Type} [TopologicalSpace X] {d m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {j : Fin m}
variable (D : RimPlane.Coordinates C) (h : r ≤ D.radius)

def splitBottom (p : zone false r) : Both (2*D.radius) × I :=
  (⟨p.val.2,abs_lt.mp (p.property.1.2.trans_le (by linarith only [h,D.pos]))⟩,
    ⟨p.val.1,p.property.2,by linarith only [h,(abs_lt.mp p.property.1.1).2,D.depth]⟩)

lemma splitBottom_open : IsOpenEmbedding (splitBottom D h) := by
  let f : Both (2*D.radius) × I → Plane := fun p => (p.2.val,p.1.val)
  have cf : Continuous f := by unfold f; fun_prop
  have e : IsEmbedding (splitBottom D h) :=
    .of_comp (g := f) (by unfold splitBottom; fun_prop) cf IsEmbedding.subtypeVal
  have ran : range (splitBottom D h) = f ⁻¹' square r := by
    ext p
    exact ⟨by rintro ⟨z,rfl⟩; exact z.property.1,
      fun hp => ⟨⟨f p,hp,p.2.property.1⟩,rfl⟩⟩
  have o : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  exact ⟨e,ran.symm ▸ o.preimage cf⟩

variable (i : Fin m)

def bottomPatch (p : HalfBox k q r) : ↥C.start.base × I :=
  (lowPoint C ((D.incoming i).map (p.1.1,p.1.2,(splitBottom D h p.2).1)),(splitBottom D h p.2).2)

lemma bottomPatch_open : IsOpenEmbedding (bottomPatch D h i) :=
  (((RimPlane.bottomEquiv C).isOpenEmbedding.comp ((D.incoming i).product.1.comp
    (Homeomorph.prodAssoc _ _ _).isOpenEmbedding)).prodMap IsOpenEmbedding.id).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (splitBottom_open D h)))

def bottomMap : HalfBox k q r → X := C.start.map ∘ bottomPatch D h i

lemma bottom_emb : IsEmbedding (bottomMap D h i) :=
  C.start.emb.comp (bottomPatch_open D h i).isEmbedding

lemma bottom_test (p) : matchesAt (seamPlots k q _) (tests A) (bottomMap D h i) p := by
  intro n s f x _
  let g := fun y => ((f y).1.1,(f y).1.2,(splitBottom D h (f y).2).1)
  refine Iff.trans ?_ (C.bottom.2.1 _ n s (bottomPatch D h i ∘ f) x rfl)
  refine Iff.trans (goodSeam (x := x) f) ?_
  have e := ((D.incoming i).product.2 _ n s g x rfl).trans (T.bottom _ n s ((D.incoming i).map ∘ g) x rfl)
  refine Iff.trans ?_ (and_congr e Iff.rfl)
  change _ ↔ Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.2)) ∧
    Good x (fun y => (f y).2.val.1)
  rw [goodPair,goodPair]
  tauto

lemma bottom_near (p : HalfBox k q r) :
    range (bottomMap D h i) ∈ 𝓝[T.region] (bottomMap D h i p) := by
  obtain ⟨O,o,e⟩ := C.start.emb.isInducing.isOpen_iff.mp (bottomPatch_open D h i).isOpen_range
  have mem : bottomMap D h i p ∈ O := by
    change bottomPatch D h i p ∈ C.start.map ⁻¹' O
    rw [e]; exact mem_range_self _
  have ht : (bottomPatch D h i p).2.val < 4*D.radius := by
    change p.2.val.1 < 4*D.radius
    linarith [(bounds p).2.1,D.pos]
  apply mem_of_superset (inter_mem (D.near _ ht) (mem_nhdsWithin_of_mem_nhds (o.mem_nhds mem)))
  rintro _ ⟨⟨v,rfl⟩,hv⟩
  have a : v ∈ range (bottomPatch D h i) := by rw [← e]; exact hv
  obtain ⟨w,rfl⟩ := a
  exact ⟨w,rfl⟩

variable {D} {B : RimPlane.Upper C j D.radius} (P : Parameters C E j D B)
  [T2Space X] (F : Initial.Adjustment C E j)

lemma bottom_edge (h : r ≤ D.radius) (small : r ≤ P.width) (p : HalfBox k q r)
    (hp : p.2.val.1 = 0) :
    (Initial.adjusted P F (radial hr p)).val = bottomMap D h j p := by
  let u := (splitBottom D h p.2).1
  have hu : |u.val| < P.width := (bounds p).2.2.trans_le small
  have a : (radial hr p).val =
      ((1-((0:I):ℝ)/2) • p.1.1.val,(1-u.val) • p.1.2.val) := by
    unfold radial
    simp only [hp,show ((0:I):ℝ) = 0 from rfl,zero_div]
    rfl
  rw [Initial.adjusted_eq,Initial.raw_seam P _ _ _ hu _ a,F.G.ends _
    (Or.inl (Or.inl ⟨_,rfl⟩))]
  unfold bottomMap bottomPatch
  simp only [Function.comp_apply,show (splitBottom D h p.2).2 = 0 from Subtype.ext hp,C.start.zero]
  rfl

abbrev included := Subtype.val ∘ Initial.adjusted P F

lemma included_emb : IsEmbedding (included P F) :=
  IsEmbedding.subtypeVal.comp (Initial.adjusted P F).isEmbedding

def badSet := Correction.rest E j ∪ included P F '' Initial.joining k q

lemma bad_closed : IsClosed (badSet P F) := by
  letI : CompactSpace (ShellDomain k q) := Block.coord_sur.compactSpace Block.coord_cont
  have cl : IsClosed (Initial.joining k q) :=
    (isClosed_eq continuous_subtype_val.fst.norm continuous_const).inter
      (isClosed_le continuous_subtype_val.snd.norm continuous_const)
  exact (Correction.rest_closed E j).union (cl.isCompact.image (included_emb P F).continuous).isClosed

lemma bottom_small :
    ∃ r : ℝ, 0 < r ∧ ∃ h : r ≤ D.radius, r ≤ P.width ∧
      ∀ p, bottomMap D h j p ∉ badSet P F := by
  let a := bottomMap D le_rfl j
  have near (z : Rim k q) : originPt false D.pos z ∈ a ⁻¹' (badSet P F)ᶜ := by
    let w := originPt false D.pos z
    have e : a w = T.cyl (T.foot j (rim z),0) := by
      have eu : (splitBottom D le_rfl w.2).2 = 0 := Subtype.ext rfl
      unfold a bottomMap bottomPatch
      simp only [Function.comp_apply,eu,C.start.zero,lowPoint]
      rw [(D.incoming j).radial _ (rim z).2 (by change z.2.val = (1-(0:ℝ)) • z.2.val; simp)]
      rfl
    change a w ∉ badSet P F
    rw [e]
    rintro (hrest|⟨v,hv,eq⟩)
    · have top : T.cyl (T.foot j (rim z),0) ∈ range (RadialTurn.block T j) :=
        (RadialTurn.cylinder_mem T j _).mpr (mem_range_self _)
      exact disjoint_left.mp (Original.original_block_clear j E) top hrest
    have he : included P F v = included P F (Block.central (wall (rim z))) :=
      eq.trans (Initial.adjusted_foot P F z.1 (rim z).2 _ rfl).symm
    have ev := (included_emb P F).injective he
    subst v
    have hx : ‖z.1.val‖ = 1/2 := hv.1
    linarith [z.1.property]
  obtain ⟨δ,hδ,sub⟩ := uniformSquare (zero_zone false D.pos)
    ((bad_closed P F).isOpen_compl.preimage (bottom_emb D le_rfl j).continuous) near
  let r := min δ P.width
  have h : r ≤ D.radius := (min_le_right _ _).trans P.small.le
  refine ⟨r,lt_min hδ P.pos,h,min_le_right _ _,?_⟩
  intro p
  have s : p.2.val ∈ square r := p.2.property.1
  have sm (t : ℝ) (ht : r ≤ t) : p.2.val ∈ square t := ⟨s.1.trans_le ht,s.2.trans_le ht⟩
  exact sub (p.1,⟨p.2.val,sm _ h,p.2.property.2⟩) (sm _ (min_le_left _ _))

variable (a : r ≤ D.radius) (clear : ∀ p, bottomMap D a j p ∉ badSet P F)

def pulled (p : HalfBox k q r) : ShellDomain k q :=
  (Initial.adjusted P F).symm ⟨bottomMap D a j p,
    (Correction.cover E j (C.bottom.2.2.1 ⟨bottomPatch D a j p,rfl⟩)).resolve_right
      (fun h => clear p (Or.inl h))⟩

lemma pulled_eq : included P F ∘ pulled P F a clear = bottomMap D a j := by
  funext p
  exact congrArg Subtype.val ((Initial.adjusted P F).apply_symm_apply _)

lemma pulled_open : IsOpenEmbedding (pulled P F a clear) := by
  have eq := pulled_eq P F a clear
  have emb : IsEmbedding (pulled P F a clear) :=
    (included_emb P F).of_comp_iff.mp (by rw [eq]; exact bottom_emb D a j)
  refine ⟨emb,isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨p,rfl⟩
  have near := bottom_near D a j p
  rw [← eq] at near
  have t : Tendsto (included P F) (𝓝 (pulled P F a clear p))
      (𝓝[T.region] (included P F (pulled P F a clear p))) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (included P F)
      ((included_emb P F).continuous.tendsto _) (Eventually.of_forall
        fun z => Block.block_in E j (Initial.adjusted P F z).property)
  have m : included P F ⁻¹' range (included P F ∘ pulled P F a clear) ∈ 𝓝 (pulled P F a clear p) := t near
  apply mem_of_superset m
  rintro v ⟨u,hu⟩
  exact ⟨u,(included_emb P F).injective hu⟩

lemma pulled_product :
    openProduct (seamPlots k q _) (ambient Subtype.val) (pulled P F a clear) := by
  refine ⟨pulled_open P F a clear,?_⟩
  intro p n s f x hx
  have out : pulled P F a clear p ∉ Initial.joining k q := by
    intro bad
    exact clear p (Or.inr ⟨_,bad,congrFun (pulled_eq P F a clear) p⟩)
  have e := bottom_test D a j p n s f x hx
  rw [← pulled_eq P F a clear] at e
  exact e.trans ((Initial.away_wall P F _ out) n s (pulled P F a clear ∘ f) x
    (congrArg (pulled P F a clear) hx)).symm

lemma align_bottom (small : r ≤ P.width) (pos : 0 < r) :
    Related (ambient Subtype.val) (protectedSet k q) (radial hr) (pulled P F a clear) := by
  letI : CompactSpace (ShellDomain k q) := Block.coord_sur.compactSpace Block.coord_cont
  have edge (p : HalfBox k q r) (hp : p.2.val.1 = 0) :
      radial hr p = pulled P F a clear p :=
    (included_emb P F).injective ((bottom_edge hr P F a small p hp).trans
      (congrFun (pulled_eq P F a clear) p).symm)
  have H : Overlap (r := false) (ρ := r) («σ» := r) (ambient Subtype.val)
      (radial hr) (pulled P F a clear) := by
    refine ⟨pos,pos,radial_product hr,pulled_product P F a clear,fun z => edge _ rfl,
      r,pos,?_⟩
    intro w y _ eq
    have hit (h : w.2.val.1 = 0) : w = y :=
      (pulled_open P F a clear).injective ((edge w h).symm.trans eq)
    refine ⟨fun h => by rwa [← hit h], (fun h => by cases h),fun h t => ?_⟩
    rwa [← hit h]
  exact relative_motion H (localAmbient _) (fun h => ambient_cont IsEmbedding.subtypeVal h)
    protected_closed fun p hp => edge p ((radial_fixed hr p).mp hp)

structure LowerChange (P : Parameters C E j D B) (F : Initial.Adjustment C E j) where
  e : ShellDomain k q ≃ₜ ShellDomain k q
  test : ∀ p, matchesAt (ambient Subtype.val) (ambient Subtype.val) e p
  fix : ∀ p ∈ protectedSet k q, e p = p
  width : ℝ
  pos : 0 < width
  small : width < D.radius
  base : ∀ (z : Rim k q) (s : Both (2*D.radius)) (t : I) (p : ShellDomain k q),
    |s.val| < width → t.val < width →
    p.val = ((1-t.val) • z.1.val,(1-s.val) • z.2.val) →
    included P F (e p) = C.start.map (lowPoint C ((D.incoming j).map (z.1,z.2,s)),t)

theorem lower_change : Nonempty (LowerChange P F) := by
  obtain ⟨u,hu,h,small,ok⟩ := bottom_small P F
  have b : u ≤ 1/4 := by linarith [D.depth]
  obtain ⟨G,fix,δ,hδ,eq⟩ := align_bottom b P F h ok small hu
  refine ⟨⟨G.path 1,G.smooth 1,fix,min δ u,lt_min hδ hu,
    lt_of_le_of_lt (min_le_right _ _) (small.trans_lt P.small),?_⟩⟩
  intro z s t p hs ht hp
  have he : |t.val| < min δ u := by rwa [abs_of_nonneg t.property.1]
  have sq : ((t.val,s.val) : Plane) ∈ square u := ⟨(lt_min_iff.mp he).2,(lt_min_iff.mp hs).2⟩
  let w : HalfBox k q u := (z,⟨(t.val,s.val),sq,t.property.1⟩)
  have m : w.2.val ∈ square δ := ⟨(lt_min_iff.mp he).1,(lt_min_iff.mp hs).1⟩
  have e : p = radial b w := Subtype.ext hp
  rw [e,eq w m]
  exact congrFun (pulled_eq P F h ok) w

namespace LowerChange
variable {P F} (L : LowerChange P F)

lemma rounded (p : ShellDomain k q) : matchesAt (shellPlots k q) (shellPlots k q) L.e p := by
  intro n s f x hx
  subst p
  have c : ContinuousAt f x ↔ ContinuousAt (L.e ∘ f) x :=
    L.e.isEmbedding.continuousAt_iff
  by_cases small : ‖(f x).val.1‖ < 3/4
  · by_cases h : ContinuousAt f x
    · have e : f =ᶠ[𝓝 x] L.e ∘ f := by
        filter_upwards [h.preimage_mem_nhds
          ((isOpen_lt continuous_subtype_val.fst.norm continuous_const).mem_nhds small)] with y hy
        change ‖(f y).val.1‖ < 3/4 at hy
        exact (L.fix (f y) (Or.inl (Or.inl (le_of_lt hy)))).symm
      exact VertexCollar.shell_local n s f _ x e
    exact iff_of_false (fun a => h a.1) (fun a => h (c.mpr a.1))
  have ne : (‖(f x).val.1‖,‖(f x).val.2‖) ≠ ((1:ℝ)/2,1) := by
    intro e
    linarith [(Prod.mk.inj e).1]
  have ne' : (‖(L.e (f x)).val.1‖,‖(L.e (f x)).val.2‖) ≠ ((1:ℝ)/2,1) := by
    intro e
    have h : L.e (f x) ∈ protectedSet k q := Or.inl (Or.inl (show ‖(L.e (f x)).val.1‖ ≤ 3/4 by linarith [(Prod.mk.inj e).1]))
    exact ne (by rwa [L.e.injective (L.fix _ h)] at e)
  simp only [shellPlots,Function.comp_apply,ite_eq_right ne,ite_eq_right ne']
  exact and_congr c (L.test _ n s f x rfl)

end LowerChange

structure MarkedChart (C : AttachmentCharts T) (E : T.Enlargement) (j : Fin m)
    (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (P : Parameters C E j D B) (U : Set (ShellDomain k q)) where
  Y : ShellDomain k q ≃ₜ E.block j
  smooth : ∀ z ∈ U, matchesAt (shellPlots k q) (tests A) (Subtype.val ∘ Y) z
  foot : ∀ (x : HandleData.Sphere k) (u : Disk q) (z : ShellDomain k q),
    z.val = (x.val,u.val) → (Y z).val = T.cyl (T.foot j (x,u),0)
  free : ∀ (y : HandleData.Sphere q) (v : Disk k) (z : ShellDomain k q),
    z.val = ((1/2:ℝ) • v.val,y.val) → (Y z).val = T.disk j (SurgeryData.free (P.w (y,v)))
  width : ℝ
  pos : 0 < width
  small : width < D.radius
  band : ∀ (r : Rim k q) (s t : I) (z : ShellDomain k q),
    z.val = ((1-t.val/2) • r.1.val,(1+s.val) • r.2.val) →
    t = 0 ∨ t = 1 ∨ 1-s.val < width →
    (Y z).val = T.cyl (E.band j (P.a (r,s)),t)
  base : ∀ (r : Rim k q) (s : Both (2*D.radius)) (h : I) (z : ShellDomain k q),
    |s.val| < width → h.val < width →
    z.val = ((1-h.val) • r.1.val,(1-s.val) • r.2.val) →
    (Y z).val = C.start.map (lowPoint C ((D.incoming j).map (r.1,r.2,s)),h)

/-- Remaining change of coordinates at the upper end. The supported lower
adjustment is independent of this one. -/
structure WallChange (P : Parameters C E j D B) (F : Initial.Adjustment C E j)
    (U : Set (ShellDomain k q)) where
  e : ShellDomain k q ≃ₜ ShellDomain k q
  smooth : ∀ p ∈ U, matchesAt (shellPlots k q) (tests A) (included P F ∘ e) p
  bottom : ∀ p, 3/4 ≤ ‖p.val.1‖ → e p = p
  free : ∀ p, ‖p.val.1‖ ≤ 1/2 → ‖p.val.2‖ = 1 → e p = p
  top : ∀ p, ‖p.val.1‖ = 1/2 → 1 ≤ ‖p.val.2‖ → e p = p
  outside : ∀ p, 3/2 ≤ ‖p.val.2‖ → e p = p

theorem combine_with {U : Set (ShellDomain k q)} (sub : Uᶜ ⊆ protectedSet k q)
    (J : WallChange P F U) (L : LowerChange P F) :
    ∃ R : MarkedChart C E j D B P U, Subtype.val ∘ R.Y = (included P F ∘ J.e) ∘ L.e := by
  obtain ⟨δ,hδ,out⟩ := Initial.adjusted_outside P F
  let ε := min L.width (min δ (1/4))
  have hε : 0 < ε := lt_min L.pos (lt_min hδ (by norm_num))
  have bound : ε ≤ L.width := min_le_left _ _
  have b : ε ≤ 1/4 := (min_le_right _ _).trans (min_le_right _ _)
  let Y := L.e.trans (J.e.trans (Initial.adjusted P F))
  have eq (z) : (Y z).val = included P F (J.e (L.e z)) := rfl
  refine ⟨⟨Y,?_,?_,?_,ε,hε,bound.trans_lt L.small,?_,?_⟩,rfl⟩
  · intro p hp n s f x hx
    have mem : L.e p ∈ U := by
      by_contra bad
      exact bad ((L.e.injective (L.fix _ (sub bad))).symm ▸ hp)
    exact (L.rounded p n s f x hx).trans
      (J.smooth _ mem n s (L.e ∘ f) x (congrArg L.e hx))
  · intro x u z hz
    have e : ‖z.val.1‖ = 1 := by rw [hz]; exact x.property
    rw [eq,L.fix z (Or.inr e),J.bottom z (by linarith)]
    exact Initial.adjusted_foot P F x u z hz
  · intro y v z hz
    have e : ‖z.val.1‖ ≤ 1/2 := by
      rw [hz]
      change ‖(1/2:ℝ) • v.val‖ ≤ _
      rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
      linarith [v.property]
    have a : ‖z.val.2‖ = 1 := by rw [hz]; exact y.property
    rw [eq,L.fix z (Or.inl (Or.inl (show ‖z.val.1‖ ≤ 3/4 by linarith))),J.free z e a]
    exact Initial.adjusted_free P F y v z hz
  · intro z s t p hp ht
    have ep : p = Block.ringPoint ((z,s),t) := Subtype.ext hp
    have f : ‖p.val.1‖ = 1-t.val/2 := ep.symm ▸ Block.first_norm ((z,s),t)
    have g : ‖p.val.2‖ = 1+s.val := ep.symm ▸ Block.second_norm ((z,s),t)
    rw [eq]
    rcases ht with ht|ht|ht
    · subst t
      change ‖p.val.1‖ = 1-(0:ℝ)/2 at f
      rw [L.fix p (Or.inr (show ‖p.val.1‖ = 1 by linarith)),J.bottom p (by linarith),ep]
      exact Initial.adjusted_band_ends P F (z,s) 0 (Or.inl rfl)
    · subst t
      change ‖p.val.1‖ = 1-(1:ℝ)/2 at f
      rw [L.fix p (Or.inl (Or.inl (show ‖p.val.1‖ ≤ 3/4 by linarith))),
        J.top p (by linarith) (by linarith [s.property.1]),ep]
      exact Initial.adjusted_band_ends P F (z,s) 1 (Or.inr rfl)
    have a : 3/2 ≤ ‖p.val.2‖ := by linarith
    rw [L.fix p (Or.inl (Or.inr a)),J.outside p a,ep]
    exact out z s t (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  · intro z s t p hs ht hp
    have a : 3/4 ≤ ‖p.val.1‖ := by
      rw [hp]
      change 3/4 ≤ ‖(1-t.val) • z.1.val‖
      rw [norm_smul,z.1.property,mul_one,Real.norm_of_nonneg (by linarith)]
      linarith
    have h : 3/4 ≤ ‖(L.e p).val.1‖ := by
      by_contra! u
      have e := L.e.injective (L.fix (L.e p) (Or.inl (Or.inl u.le)))
      rw [e] at u
      exact u.not_ge a
    rw [eq,J.bottom _ h]
    exact L.base z s t p (hs.trans_le bound) (ht.trans_le bound) hp

theorem combine {U : Set (ShellDomain k q)} (sub : Uᶜ ⊆ protectedSet k q)
    (J : WallChange P F U) : Nonempty (MarkedChart C E j D B P U) := by
  obtain ⟨L⟩ := lower_change P F
  obtain ⟨R,_⟩ := combine_with P F sub J L
  exact ⟨R⟩

theorem finish (J : WallChange P F univ) : Nonempty (ForwardChart C E j D B P) := by
  obtain ⟨M⟩ := combine P F (by simp) J
  exact ⟨⟨M.Y,fun p => M.smooth p (mem_univ _),M.foot,M.free,M.width,M.pos,M.small,M.band,M.base⟩⟩

include F in
theorem off_wall : Nonempty (MarkedChart C E j D B P (Initial.joining k q)ᶜ) := by
  refine combine P F ?_ ⟨Homeomorph.refl _,?_,fun _ _ => rfl,fun _ _ _ => rfl,
    fun _ _ _ => rfl,fun _ _ => rfl⟩
  · rw [compl_compl]
    intro p hp
    exact Or.inl (Or.inl (show ‖p.val.1‖ ≤ 3/4 by linarith [hp.1]))
  intro p hp n s f x hx
  have ne : (‖(f x).val.1‖,‖(f x).val.2‖) ≠ ((1:ℝ)/2,1) := by
    rw [hx]
    intro eq
    exact hp ⟨(Prod.mk.inj eq).1,(Prod.mk.inj eq).2.le⟩
  refine Iff.trans ?_ (Initial.away_wall P F p hp n s f x hx)
  simp only [shellPlots,ite_eq_right ne]
  exact and_iff_right_of_imp (fun a => ambient_cont IsEmbedding.subtypeVal a)

open SmoothManifolds.CornerData

/-- All marking and collar equations with the smoothness locus obtained
before the transverse wall adjustment. -/
theorem marked_off_wall {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c) (hp : SmoothSided p) (i : Fin (d+2))
    (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement)
    (sub : ∀ j, E.footprint j ⊆ C.tube j)
    (norm : ∀ j, Original.NormalizedPlane C E j)
    (j : Fin (c i.val)) (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (P : Parameters C E j D B) :
    Nonempty (MarkedChart C E j D B P (Initial.joining _ _)ᶜ) := by
  letI := W.hausdorff
  obtain ⟨G⟩ := Initial.adjustment W (hp.1.2.2.2 i).1 (sub j) (norm j)
  exact off_wall P G

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.CollarFit

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.High
open JointTopology HandleData Set Filter Topology Surgery.TraceCharts Surgery.Radial RimPlane
open scoped unitInterval ContDiff
open Classical
attribute [local instance] sphereCompact ballCompact

variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {j : Fin m} {r : ℝ} {D : Coordinates C}

abbrev Edge (k q : ℕ) (r : ℝ) := Rim k q × Both r
def edgeCoord (p : Edge k q r) := (p.1.1.val,p.1.2.val,p.2.val)

variable (B : Upper C j D.radius)

def boundary : Edge k q D.radius → C.H.M.X := B.map ∘ flipStrip

lemma boundary_product :
    openProduct (ambient edgeCoord) (charts C.H.M.smooth) (boundary B) := by
  refine ⟨B.product.1.comp flipStrip.isOpenEmbedding,?_⟩
  intro p n s f x _
  refine Iff.trans ?_ (B.product.2 _ n s (flipStrip ∘ f) x rfl)
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val)) ↔
    Good x (fun y => ((f y).1.2.val,(f y).1.1.val,-(f y).2.val))
  simp only [goodPair,goodNeg]
  tauto

def narrow (h : r ≤ D.radius) (p : Edge k q r) : Edge k q D.radius :=
  (p.1,⟨p.2.val,Ioo_subset_Ioo (neg_le_neg h) h p.2.property⟩)

lemma narrow_open (h : r ≤ D.radius) : IsOpenEmbedding (narrow (k := k) (q := q) h) :=
  IsOpenEmbedding.id.prodMap (IsOpenEmbedding.inclusion
    (Ioo_subset_Ioo (neg_le_neg h) h) (isOpen_Ioo.preimage continuous_subtype_val))

/-- Boundary transition in the old signed seam coordinates, using the
kept ray as the positive half of the parameter. -/
structure Transition (B : Upper C j D.radius) where
  radius : ℝ
  pos : 0 < radius
  small : radius ≤ D.radius
  map : Edge k q radius → Edge k q C.H.width
  product : openProduct (ambient edgeCoord) (ambient edgeCoord) map
  eq : ∀ p, C.H.seam j (map p) = boundary B (narrow small p)

lemma transition : Nonempty (Transition B) := by
  let a : Both D.radius := ⟨0,neg_lt_zero.mpr D.pos,D.pos⟩
  let b : Both C.H.width := ⟨0,neg_lt_zero.mpr C.H.pos,C.H.pos⟩
  have near (z : Rim k q) : boundary B (z,a) ∈ range (C.H.seam j) := by
    refine ⟨(z,b),?_⟩
    rw [C.H.center _ _ rfl]
    exact (B.center (flipStrip (z,a)) (neg_zero)).symm
  obtain ⟨V,U,_,o,hv,hu,sub⟩ := generalized_tube_lemma
    (isCompact_univ (X := Rim k q)) (isCompact_singleton (x := a))
    ((C.H.product j).1.isOpen_range.preimage (boundary_product B).1.continuous) (by
      rintro ⟨z,s⟩ ⟨_,hs⟩
      change s = a at hs
      subst s
      exact near z)
  obtain ⟨δ,hδ,subU⟩ := Metric.isOpen_iff.mp o a (hu (mem_singleton _))
  let r := min δ D.radius
  have hr : r ≤ D.radius := min_le_right _ _
  have lift (p : Edge k q r) : ∃ u, C.H.seam j u = boundary B (narrow hr p) := by
    apply sub
    refine ⟨hv (mem_univ _),subU ?_⟩
    rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq]
    change |p.2.val - 0| < δ
    rw [sub_zero]
    exact (abs_lt.mpr p.2.property).trans_le (min_le_left _ _)
  choose f hf using lift
  have e : C.H.seam j ∘ f = boundary B ∘ narrow hr := funext hf
  have op : IsOpenEmbedding (C.H.seam j ∘ f) := by
    rw [e]
    exact (boundary_product B).1.comp (narrow_open hr)
  have emb : IsOpenEmbedding f := by
    refine ⟨(C.H.product j).1.isEmbedding.of_comp_iff.mp op.isEmbedding,?_⟩
    have a := op.isOpen_range
    rw [range_comp] at a
    simpa only [Set.preimage_image_eq _ (C.H.product j).1.injective] using
      (a.preimage (C.H.product j).1.continuous)
  refine ⟨⟨r,lt_min hδ D.pos,hr,f,⟨emb,?_⟩,hf⟩⟩
  intro p n s v x _
  refine Iff.trans ?_ ((C.H.product j).2 _ n s (f ∘ v) x rfl).symm
  rw [← Function.comp_assoc,e,Function.comp_assoc]
  exact (boundary_product B).2 _ n s (narrow hr ∘ v) x rfl

namespace Transition
variable {B} (J : Transition B)

lemma center (p : Edge k q J.radius) (hp : p.2.val = 0) :
    (J.map p).1 = p.1 ∧ (J.map p).2.val = 0 := by
  let b : Both C.H.width := ⟨0,neg_lt_zero.mpr C.H.pos,C.H.pos⟩
  have e : J.map p = (p.1,b) := by
    apply (C.H.product j).1.injective
    rw [J.eq,C.H.center _ _ rfl]
    exact B.center _ (show -p.2.val = 0 by rw [hp,neg_zero])
  rw [e]
  exact ⟨rfl,rfl⟩

lemma zero_iff (p : Edge k q J.radius) : (J.map p).2.val = 0 ↔ p.2.val = 0 := by
  refine ⟨fun h => ?_,fun h => (J.center p h).2⟩
  let a : Both J.radius := ⟨0,neg_lt_zero.mpr J.pos,J.pos⟩
  have e : p = ((J.map p).1,a) :=
    J.product.1.injective (Prod.ext (J.center ((J.map p).1,a) rfl).1.symm
      (Subtype.ext (h.trans (J.center ((J.map p).1,a) rfl).2.symm)))
  exact congrArg (fun v : Edge k q J.radius => v.2.val) e

lemma nonpos_iff (p : Edge k q J.radius) : (J.map p).2.val ≤ 0 ↔ p.2.val ≤ 0 := by
  rw [← (C.H.sides j (J.map p)).2,J.eq]
  exact (B.side (flipStrip (narrow J.small p))).trans neg_nonneg

lemma ratio_pos (p : Edge k q J.radius) (hp : p.2.val ≠ 0) :
    0 < (J.map p).2.val / p.2.val := by
  rcases hp.lt_or_gt with h|h
  · exact div_pos_of_neg_of_neg
      (lt_of_le_of_ne ((J.nonpos_iff p).mpr h.le) (mt (J.zero_iff p).mp hp)) h
  exact div_pos (lt_of_not_ge (mt (J.nonpos_iff p).mp h.not_ge)) h

end Transition

/-- Simultaneous positive scaling preserves the sectors of the sharp
angle and acts by the same scaling in the flattened plane. -/
lemma flatten_smul (u : Plane) (a : ℝ) (ha : 0 ≤ a) :
    flatten (a • u) = a • flatten u := by
  have e : (a*u.1)^2 + (a*u.2)^2 = a^2 * (u.1^2+u.2^2) := by ring
  simp only [flatten,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,e,
    Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha]
  ext <;> dsimp <;> ring

open MeasureTheory

/-- Divide in the last coordinate, leaving the parameters fixed.
The subtraction is important since the ambient extension need only
vanish on the actual rim. -/
lemma divide_last {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : Y × ℝ → ℝ) (U : Set (Y × ℝ)) (o : IsOpen U) (hf : ContDiffOn ℝ ∞ f U)
    (z : Y) (hz : (z,(0:ℝ)) ∈ U) :
    ∃ (g : Y × ℝ → ℝ) (V : Set (Y × ℝ)), IsOpen V ∧ (z,(0:ℝ)) ∈ V ∧
      ContDiffOn ℝ ∞ g V ∧ ∀ p ∈ V, f p - f (p.1,0) = p.2 * g p := by
  let S : (Y × ℝ) × ℝ → Y × ℝ := fun p => (p.1.1,p.2*p.1.2)
  have cs : ContDiff ℝ ∞ S := by unfold S; fun_prop
  let W := S ⁻¹' U
  have ow : IsOpen W := o.preimage cs.continuous
  obtain ⟨V,R,ov,_,hv,hr,sub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (z,(0:ℝ)))) (isCompact_Icc (a := (0:ℝ)) (b := 1)) ow (by
      rintro ⟨y,t⟩ ⟨hy,_⟩
      change y = (z,0) at hy
      subst y
      simpa [W,S] using hz)
  have seg (p : Y × ℝ) (hp : p ∈ V) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      (p,t) ∈ W := sub ⟨hp,hr ht⟩
  let k := fun p => fderiv ℝ f (S p) ((0,1) : Y × ℝ)
  have df : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen o (by simp)
  have dk : ContDiffOn ℝ ∞ k W :=
    (df.clm_apply contDiffOn_const).comp cs.contDiffOn (fun _ h => h)
  refine ⟨_,V,ov,hv (mem_singleton _),
    SmoothManifolds.Hadamard.contDiffOn_integral W ow k dk V ov seg,?_⟩
  intro p hp
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt (fun t => f (S (p,t))) (p.2*k (p,t)) t := by
    have h := ((hf.contDiffAt (o.mem_nhds (seg p hp t ht))).differentiableAt
      (by simp)).hasFDerivAt
    have hs : HasDerivAt (fun t : ℝ => S (p,t)) (p.2 • ((0,1) : Y × ℝ)) t := by
      simpa [S,Prod.smul_mk] using (hasDerivAt_const t p.1).prodMk
        ((hasDerivAt_id' t).mul_const p.2)
    simpa only [map_smul,smul_eq_mul,k,Function.comp_def] using h.comp_hasDerivAt t hs
  have ck : ContinuousOn (fun t => k (p,t)) (Icc (0:ℝ) 1) :=
    dk.continuousOn.comp (by fun_prop) (seg p hp)
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t ht => hd t (by simpa [uIcc_of_le zero_le_one] using ht))
    ((ck.intervalIntegrable_of_Icc zero_le_one).const_mul _)
  rw [intervalIntegral.integral_const_mul] at eq
  simpa only [S,one_mul,zero_mul,Prod.mk.eta] using eq.symm

abbrev Ambient (k q : ℕ) := (V k × V q) × ℝ
def coord (p : Edge k q r) : Ambient k q := ((p.1.1.val,p.1.2.val),p.2.val)
lemma coord_emb : IsEmbedding (@coord k q r) :=
  (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal).prodMap IsEmbedding.subtypeVal

lemma reassociate {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} (f : s → Edge k q r) (x : s) :
    ambient coord s f x ↔ ambient edgeCoord s f x := by
  change Good x (fun y => (((f y).1.1.val,(f y).1.2.val),(f y).2.val)) ↔
    Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val))
  simp only [goodPair,and_assoc]

lemma factor {R : ℝ} {Z : Type} [TopologicalSpace Z] {Q : Plots Z}
    {b : Edge k q r → Z} {c : Edge k q R → Z}
    (hb : openProduct (ambient coord) Q b) (hc : openProduct (ambient coord) Q c)
    (zero : ∀ p u, b p = c u → p.2.val = 0 → u.2.val = 0)
    (x : Edge k q r) (hx : x.2.val = 0) (m : b x ∈ range c) :
    ∃ (g : Ambient k q → ℝ) (U : Set (Ambient k q)),
      IsOpen U ∧ coord x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      ∀ᶠ p in 𝓝 x, ∀ u, b p = c u → u.2.val = p.2.val * g (coord p) := by
  obtain ⟨G,U,o,m,d,e⟩ := RelativeTrace.Sharp.Corner.transition coord_emb hb hc x m
  have ex : coord x = ((coord x).1,(0:ℝ)) := Prod.ext rfl hx
  obtain ⟨g,V,ov,mv,dg,eq⟩ := divide_last (fun p => (G p).2) U o d.snd (coord x).1
    (show ((coord x).1,(0:ℝ)) ∈ U by rw [← ex]; exact m)
  have mem : coord x ∈ V := by rw [ex]; exact mv
  refine ⟨g,V,ov,mem,dg,?_⟩
  let base : Edge k q r → Edge k q r := fun p => (p.1,x.2)
  have ev : ∀ᶠ p in 𝓝 x, ∃ u, G (coord p) = coord u ∧ b p = c u := by
    filter_upwards [(coord_emb.continuous.tendsto x).eventually e] with p hp
    exact hp p rfl
  have t : Tendsto base (𝓝 x) (𝓝 x) := (show Continuous base by unfold base; fun_prop).tendsto x
  filter_upwards [ev,t.eventually ev,(coord_emb.continuous.tendsto x).eventually
    (ov.eventually_mem mem)] with p hp ht hv u hu
  obtain ⟨v,ev,bv⟩ := hp
  obtain ⟨w,ew,bw⟩ := ht
  have a : ((coord p).1,(0:ℝ)) = coord (base p) := Prod.ext rfl hx.symm
  have he : (G (coord (base p))).2 = 0 := (congrArg Prod.snd ew).trans (zero _ _ bw hx)
  have h := eq (coord p) hv
  rw [a,he,sub_zero,ev,hc.1.injective (bv.symm.trans hu)] at h
  exact h

lemma near_nonzero (x : Edge k q r) : ∃ᶠ p in 𝓝 x, p.2.val ≠ 0 := by
  by_cases hz : x.2.val = 0
  · intro h
    obtain ⟨U,sub,o,hu⟩ := mem_nhds_iff.mp h
    have op : IsOpen (Subtype.val '' ((fun t : Both r => (x.1,t)) ⁻¹' U)) :=
      isOpen_Ioo.isOpenMap_subtype_val _ (o.preimage (continuous_const.prodMk continuous_id))
    have m : x.2.val ∈ Subtype.val '' ((fun t : Both r => (x.1,t)) ⁻¹' U) := ⟨x.2,hu,rfl⟩
    rw [hz] at m
    obtain ⟨y,⟨v,hv,rfl⟩,hy⟩ := Filter.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (op.mem_nhds m))
        (show Ioi 0 ∈ 𝓝[>] (0:ℝ) from self_mem_nhdsWithin))
    exact sub (show (x.1,v) ∈ U from hv) (show v.val ≠ 0 from (show 0 < v.val from hy).ne')
  exact fun h => h.self_of_nhds hz

namespace Transition
variable {B} (J : Transition B)

theorem positive_factor (x : Edge k q J.radius) (hx : x.2.val = 0) :
    ∃ (g : Ambient k q → ℝ) (U : Set (Ambient k q)),
      IsOpen U ∧ coord x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ 0 < g (coord x) ∧
      ∀ᶠ p in 𝓝 x, (J.map p).2.val = p.2.val * g (coord p) := by
  have h : openProduct (ambient coord) (ambient coord) J.map :=
    ⟨J.product.1,fun p n s v y hy =>
      (reassociate v y).trans ((J.product.2 p n s v y hy).trans (reassociate (J.map ∘ v) y).symm)⟩
  have i : openProduct (ambient coord) (ambient coord)
      (id : Edge k q C.H.width → Edge k q C.H.width) :=
    ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩
  obtain ⟨g,U,o,m,d,e⟩ := factor h i
    (fun p u hu hp => (congrArg (fun a : Edge k q C.H.width => a.2.val) hu.symm).trans
      ((J.zero_iff p).mpr hp)) x hx (mem_range_self _)
  obtain ⟨l,V,v,n,a,b⟩ := factor i h
    (fun p u hu hp => (J.zero_iff u).mp ((congrArg
      (fun a : Edge k q C.H.width => a.2.val) hu.symm).trans hp))
    (J.map x) ((J.zero_iff x).mpr hx) (mem_range_self _)
  have cg : ContinuousAt (g ∘ coord) x :=
    (d.continuousOn.continuousAt (o.mem_nhds m)).comp coord_emb.continuous.continuousAt
  have cl : ContinuousAt (l ∘ coord ∘ J.map) x :=
    ((a.continuousOn.continuousAt (v.mem_nhds n)).comp coord_emb.continuous.continuousAt).comp
      J.product.1.continuous.continuousAt
  have eq : ∀ᶠ p in 𝓝 x, (J.map p).2.val = p.2.val * g (coord p) :=
    e.mono fun p ep => ep _ rfl
  refine ⟨g,U,o,m,d,?_,eq⟩
  have ht : ∃ᶠ p in 𝓝 x, 0 ≤ (g ∘ coord) p ∧
      (g ∘ coord) p * (l ∘ coord ∘ J.map) p = 1 := by
    apply ((near_nonzero x).and_eventually
      (eq.and ((J.product.1.continuous.tendsto x).eventually b))).mono
    rintro p ⟨hp,he,hb⟩
    have pos := J.ratio_pos p hp
    rw [he,mul_comm,mul_div_cancel_right₀ _ hp] at pos
    refine ⟨pos.le,mul_left_cancel₀ hp ?_⟩
    change p.2.val * (g (coord p) * l (coord (J.map p))) = _
    rw [← mul_assoc,← he,mul_one]
    exact (hb p rfl).symm
  by_contra! bad
  rcases bad.lt_or_eq with lt|eq
  · obtain ⟨p,⟨hp,_⟩,hp'⟩ := (ht.and_eventually (cg.eventually (gt_mem_nhds lt))).exists
    exact hp.not_gt hp'
  have z : (g ∘ coord) x * (l ∘ coord ∘ J.map) x < 1 := by
    simp only [Function.comp_apply,eq,zero_mul,zero_lt_one]
  obtain ⟨p,⟨_,hp⟩,hp'⟩ := (ht.and_eventually ((cg.mul cl).eventually (gt_mem_nhds z))).exists
  exact (show (g ∘ coord) p * (l ∘ coord ∘ J.map) p < 1 from hp').ne hp

lemma local_factor (x : Edge k q J.radius) :
    ∃ (g : Ambient k q → ℝ) (U : Set (Ambient k q)),
      IsOpen U ∧ coord x ∈ U ∧ ContDiffOn ℝ ∞ g U ∧ 0 < g (coord x) ∧
      ∀ᶠ p in 𝓝 x, (J.map p).2.val = p.2.val * g (coord p) := by
  by_cases h : x.2.val = 0
  · exact J.positive_factor x h
  have d : openProduct (ambient coord) (ambient coord) J.map :=
    ⟨J.product.1,fun p n s v y hy =>
      (reassociate v y).trans ((J.product.2 p n s v y hy).trans (reassociate (J.map ∘ v) y).symm)⟩
  obtain ⟨G,U,o,m,dg,e⟩ := RelativeTrace.Sharp.Corner.transition coord_emb d
    (show openProduct (ambient coord) (ambient coord) (id : Edge k q C.H.width → Edge k q C.H.width)
      from ⟨IsOpenEmbedding.id,fun _ _ _ _ _ _ => Iff.rfl⟩) x (mem_range_self _)
  have ev : ∀ᶠ p in 𝓝 x, (G (coord p)).2 = (J.map p).2.val := by
    filter_upwards [(coord_emb.continuous.tendsto x).eventually e] with p hp
    obtain ⟨v,hv,hf⟩ := hp p rfl
    exact congrArg Prod.snd (hv.trans (congrArg coord hf.symm))
  let V := U ∩ {p : Ambient k q | p.2 ≠ 0}
  have op : IsOpen V := o.inter (isOpen_ne_fun continuous_snd continuous_const)
  have mem : coord x ∈ V := ⟨m,h⟩
  refine ⟨fun p => (G p).2 / p.2,V,op,mem,
    (dg.snd.mono inter_subset_left).div contDiffOn_snd (fun _ hp => hp.2),?_,?_⟩
  · change 0 < (G (coord x)).2 / x.2.val
    rw [ev.self_of_nhds]
    exact J.ratio_pos x h
  filter_upwards [ev,(coord_emb.continuous.tendsto x).eventually (op.eventually_mem mem)] with p hp hv
  rw [hp]
  exact (mul_div_cancel₀ _ (show p.2.val ≠ 0 from hv.2)).symm

def multiplier (p : Edge k q J.radius) := (J.local_factor p).choose (coord p)

lemma multiplier_pos (p : Edge k q J.radius) : 0 < J.multiplier p := by
  obtain ⟨_,_,_,_,h,_⟩ := (J.local_factor p).choose_spec
  exact h

lemma multiplier_eq (p : Edge k q J.radius) :
    (J.map p).2.val = p.2.val * J.multiplier p := by
  obtain ⟨_,_,_,_,_,e⟩ := (J.local_factor p).choose_spec
  exact e.self_of_nhds

lemma multiplier_germ (p : Edge k q J.radius) :
    ∃ (g : Ambient k q → ℝ) (U : Set (Ambient k q)),
      IsOpen U ∧ coord p ∈ U ∧ ContDiffOn ℝ ∞ g U ∧
      J.multiplier =ᶠ[𝓝 p] g ∘ coord := by
  obtain ⟨g,U,o,m,d,_,e⟩ := J.local_factor p
  refine ⟨g,U,o,m,d,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr e,
    (coord_emb.continuous.tendsto p).eventually (o.eventually_mem m)] with x ex hx
  let f := (J.local_factor x).choose
  obtain ⟨V,v,n,a,_,b⟩ := (J.local_factor x).choose_spec
  have cf : ContinuousAt (f ∘ coord) x :=
    (a.continuousOn.continuousAt (v.mem_nhds n)).comp coord_emb.continuous.continuousAt
  have cg : ContinuousAt (g ∘ coord) x :=
    (d.continuousOn.continuousAt (o.mem_nhds hx)).comp coord_emb.continuous.continuousAt
  by_contra bad
  have ne : ∀ᶠ y in 𝓝 x, (f ∘ coord) y ≠ (g ∘ coord) y :=
    (cf.prodMk_nhds cg).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).eventually_mem bad)
  obtain ⟨y,hy,ef,eg,hne⟩ := ((near_nonzero x).and_eventually (b.and (ex.and ne))).exists
  exact hne (mul_left_cancel₀ hy (ef.symm.trans eg))

theorem multiplier_cont : Continuous J.multiplier := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  obtain ⟨g,U,o,m,d,e⟩ := J.multiplier_germ p
  exact (continuousAt_congr e).mpr
    ((d.continuousOn.continuousAt (o.mem_nhds m)).comp coord_emb.continuous.continuousAt)

theorem multiplier_good {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)}
    {f : s → Edge k q J.radius} {x : s} (hf : ambient edgeCoord s f x) :
    Good x (J.multiplier ∘ f) := by
  obtain ⟨g,U,o,m,d,e⟩ := J.multiplier_germ (f x)
  have h := (reassociate f x).mpr hf
  have c := RelativeTrace.Sharp.Corner.ambient_cont coord_emb h
  exact RelativeTrace.Sharp.Corner.ambient_congr (ambient_comp h o m d)
    (e.symm.comp_tendsto c)


def stretch : (Edge k q J.radius × ℝ) ≃ₜ (Edge k q J.radius × ℝ) where
  toFun p := (p.1,J.multiplier p.1 * p.2)
  invFun p := (p.1,(J.multiplier p.1)⁻¹ * p.2)
  left_inv p := Prod.ext rfl (inv_mul_cancel_left₀ (J.multiplier_pos p.1).ne' _)
  right_inv p := Prod.ext rfl (mul_inv_cancel_left₀ (J.multiplier_pos p.1).ne' _)
  continuous_toFun := continuous_fst.prodMk
    ((J.multiplier_cont.comp continuous_fst).mul continuous_snd)
  continuous_invFun := continuous_fst.prodMk
    (((J.multiplier_cont.comp continuous_fst).inv₀
      (fun p => (J.multiplier_pos p.1).ne')).mul continuous_snd)

def lift (p : Edge k q J.radius × ℝ) : Edge k q C.H.width × ℝ :=
  (J.map p.1,J.multiplier p.1 * p.2)

def extendedCoord (p : Edge k q r × ℝ) := (edgeCoord p.1,p.2)

theorem lift_product :
    openProduct (ambient extendedCoord) (ambient extendedCoord) J.lift := by
  refine ⟨(J.product.1.prodMap IsOpenEmbedding.id).comp J.stretch.isOpenEmbedding,?_⟩
  intro p n s f x _
  let v := Prod.fst ∘ f
  have h := J.product.2 _ n s v x rfl
  change Good x (fun y => (edgeCoord (v y),(f y).2)) ↔
    Good x (fun y => (edgeCoord (J.map (v y)),J.multiplier (v y) * (f y).2))
  rw [goodPair (g := fun y => (f y).2),
    goodPair (g := fun y => J.multiplier (v y) * (f y).2)]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨h.mp a,(J.multiplier_good (f := v) a).smul b⟩
  rintro ⟨a,b⟩
  have m := J.multiplier_good (h.mpr a)
  have i : Good x (fun y => (J.multiplier (v y))⁻¹) :=
    ambient_comp (i := id) m (isOpen_ne_fun continuous_id (continuous_const (y := (0:ℝ))))
      (J.multiplier_pos _).ne' (g := fun z => z⁻¹) (contDiffOn_id.inv fun _ h => h)
  refine ⟨h.mpr a,?_⟩
  have e (y : s) : (J.multiplier (v y))⁻¹ • (J.multiplier (v y) * (f y).2) = (f y).2 :=
    inv_mul_cancel_left₀ (J.multiplier_pos _).ne' _
  simpa only [e] using i.smul b

theorem lift_flatten (p : Edge k q J.radius) (u : Plane) (hu : (flatten u).1 = p.2.val) :
    flatten (J.multiplier p • u) =
      ((J.lift (p,(flatten u).2)).1.2.val,(J.lift (p,(flatten u).2)).2) := by
  rw [flatten_smul _ _ (J.multiplier_pos p).le]
  change (J.multiplier p * (flatten u).1,J.multiplier p * (flatten u).2) =
    ((J.map p).2.val,J.multiplier p * (flatten u).2)
  rw [J.multiplier_eq,hu,mul_comm]

end Transition
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.High
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.High
open JointTopology HandleData Set Filter Topology Surgery.TraceCharts Surgery.Radial RimPlane
open scoped unitInterval ContDiff
open Classical
attribute [local instance] sphereCompact ballCompact
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {j : Fin m} {r : ℝ} {D : Coordinates C}
variable {B : Upper C j D.radius}

namespace Transition

def shear : Plane ≃ₜ Plane where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := Prod.ext (add_sub_cancel_right _ _) rfl
  right_inv p := Prod.ext (sub_add_cancel _ _) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def sharp (p : Edge k q r × ℝ) : Rim k q × Plane :=
  (p.1.1,shear (p.1.2.val,p.2))

def fullCoord (p : Rim k q × Plane) := (p.1.1.val,p.1.2.val,p.2)

lemma sharp_product :
    openProduct (ambient extendedCoord) (ambient fullCoord)
      (sharp (k := k) (q := q) (r := r)) := by
  refine ⟨(IsOpenEmbedding.id.prodMap shear.isOpenEmbedding).comp
    ((IsOpenEmbedding.id.prodMap (isOpen_Ioo.isOpenEmbedding_subtypeVal.prodMap
      IsOpenEmbedding.id)).comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding),?_⟩
  intro p n s f x _
  let g := fun y => ((f y).1.2.val,(f y).2)
  have test : Good x g ↔ Good x (shear ∘ g) := by
    constructor
    · intro h
      exact ambient_comp (i := id) h isOpen_univ (mem_univ _) (g := shear)
        ((contDiff_fst.add contDiff_snd).prodMk contDiff_snd).contDiffOn
    intro h
    have hg : Good x (shear.symm ∘ shear ∘ g) :=
      ambient_comp (i := id) h isOpen_univ (mem_univ _) (g := shear.symm)
        ((contDiff_fst.sub contDiff_snd).prodMk contDiff_snd).contDiffOn
    simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using hg
  change Good x (fun y => (((f y).1.1.1.val,(f y).1.1.2.val,(f y).1.2.val),(f y).2)) ↔
    Good x (fun y => ((f y).1.1.1.val,(f y).1.1.2.val,(shear ∘ g) y))
  unfold g at test
  rw [goodPair] at test
  simp only [goodPair]
  exact ⟨fun ⟨⟨a,b,c⟩,d⟩ => ⟨a,b,test.mp ⟨c,d⟩⟩,
    fun ⟨a,b,c⟩ => ⟨⟨a,b,(test.mpr c).1⟩,(test.mpr c).2⟩⟩

variable (J : Transition B)

lemma sharp_lift (p : Edge k q J.radius × ℝ) :
    sharp (J.lift p) = ((J.map p.1).1,J.multiplier p.1 • (sharp p).2) := by
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  change (J.map p.1).2.val + J.multiplier p.1 * p.2 =
    J.multiplier p.1 * (p.1.2.val + p.2)
  rw [J.multiplier_eq,mul_add,mul_comm p.1.2.val]

abbrev Box (k q : ℕ) (r : ℝ) := Rim k q × square r

def inc {L : Set Plane} (p : Rim k q × L) : Rim k q × Plane := (p.1,p.2.val)

def encode (h : 2*r ≤ J.radius) (p : Box k q r) : Edge k q J.radius × ℝ :=
  ((p.1,⟨p.2.val.1 - p.2.val.2,by
    obtain ⟨a,b⟩ := p.2.property
    rw [abs_lt] at a b
    constructor <;> linarith⟩),p.2.val.2)

lemma encode_eq (h : 2*r ≤ J.radius) : sharp ∘ J.encode h = inc := by
  funext p
  exact Prod.ext rfl (Prod.ext (sub_add_cancel _ _) rfl)

lemma encode_product (h : 2*r ≤ J.radius) :
    openProduct (seamPlots k q _) (ambient extendedCoord) (J.encode h) := by
  have o : IsOpen (square r) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  refine ⟨IsOpenEmbedding.of_comp _ sharp_product.1 (by
    rw [J.encode_eq]; exact IsOpenEmbedding.id.prodMap o.isOpenEmbedding_subtypeVal),?_⟩
  intro p n s f x _
  refine Iff.trans ?_ (sharp_product.2 _ n s (J.encode h ∘ f) x rfl).symm
  rw [← Function.comp_assoc,J.encode_eq]
  rfl

def scale (h : 2*r ≤ J.radius) := sharp ∘ J.lift ∘ J.encode h

theorem scale_product (h : 2*r ≤ J.radius) :
    openProduct (seamPlots k q _) (ambient fullCoord) (J.scale h) := by
  refine ⟨sharp_product.1.comp (J.lift_product.1.comp (J.encode_product h).1),?_⟩
  intro p n s f x _
  exact ((J.encode_product h).2 _ n s f x rfl).trans
    ((J.lift_product.2 _ n s (J.encode h ∘ f) x rfl).trans
      (sharp_product.2 _ n s (J.lift ∘ J.encode h ∘ f) x rfl))

lemma scale_eq (h : 2*r ≤ J.radius) (p : Box k q r) :
    J.scale h p = ((J.map (J.encode h p).1).1,J.multiplier (J.encode h p).1 • p.2.val) := by
  unfold scale
  simp only [Function.comp_apply,J.sharp_lift,show sharp (J.encode h p) = inc p from
    congrFun (J.encode_eq h) p]
  rfl

lemma scale_zero (h : 2*r ≤ J.radius) (p : Box k q r) (hp : p.2.val = 0) :
    J.scale h p = (p.1,0) := by
  have e : (J.encode h p).1.2.val = 0 := by
    change p.2.val.1 - p.2.val.2 = 0
    simp [hp]
  rw [J.scale_eq,(J.center _ e).1,hp,smul_zero]
  rfl

open Original

structure Fitted (a b : Axis) (t : ℝ) where
  width : ℝ
  pos : 0 < width
  small : 2*width ≤ J.radius
  map : Box k q width → Rim k q × Plane
  product : openProduct (seamPlots k q _) (ambient fullCoord) map
  bound : ∀ p, (map p).2 ∈ square t
  src : ∀ p, (map p).2 ∈ (a.plane b).source
  eq : ∀ p, ((map p).1,a.plane b (map p).2) = J.scale small p
  signs : ∀ p, (0 ≤ a.j (map p).2.1 ↔ 0 ≤ (map p).2.1) ∧
    (0 ≤ b.j (map p).2.2 ↔ 0 ≤ (map p).2.2)

lemma fit (a b : Axis) {t : ℝ} (ht : 0 < t) : Nonempty (J.Fitted a b t) := by
  let e := a.plane b
  have base : (0 : Plane) ∈ e.source := ⟨a.base,b.base⟩
  have so : IsOpen (square t) := (isOpen_lt continuous_fst.abs continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)
  obtain ⟨U,us,uo,uz⟩ := mem_nhds_iff.mp (show ∀ᶠ p : Plane in 𝓝 0,
      p ∈ e.source ∧ p ∈ square t ∧ (0 ≤ a.j p.1 ↔ 0 ≤ p.1) ∧ (0 ≤ b.j p.2 ↔ 0 ≤ p.2) from
    (e.open_source.eventually_mem base).and ((so.eventually_mem
      (show (0 : Plane) ∈ square t from ⟨by simpa using ht,by simpa using ht⟩)).and
        (((continuous_fst.tendsto (0 : Plane)).eventually a.sign).and
          ((continuous_snd.tendsto (0 : Plane)).eventually b.sign))))
  have sub : U ⊆ e.source := fun _ hp => (us hp).1
  let R := J.radius / 2
  have hr : 0 < R := half_pos J.pos
  have h : 2 * R ≤ J.radius := by unfold R; linarith
  have z : (0 : Plane) ∈ square R := ⟨by simpa using hr,by simpa using hr⟩
  obtain ⟨δ,hd,room⟩ := RelativeTrace.Sharp.uniformSquare z
    ((e.isOpen_image_of_subset_source uo sub).preimage
      (J.scale_product h).1.continuous.snd)
    (fun x => show (J.scale h (x,⟨0,z⟩)).2 ∈ e '' U from
      ⟨0,uz,by rw [J.scale_zero _ _ rfl]; exact a.plane_zero b⟩)
  let w := min δ R
  have hw : 2*w ≤ J.radius := (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans h
  have mem (p : Box k q w) : (J.scale hw p).2 ∈ e '' U := by
    obtain ⟨i,j⟩ := p.2.property
    exact room (p.1,⟨p.2.val,i.trans_le (min_le_right _ _),j.trans_le (min_le_right _ _)⟩)
      ⟨i.trans_le (min_le_left _ _),j.trans_le (min_le_left _ _)⟩
  let f := fun p => ((J.scale hw p).1,e.symm (J.scale hw p).2)
  have prop (p) : (f p).2 ∈ U ∧ e (f p).2 = (J.scale hw p).2 := by
    obtain ⟨x,hx,eq⟩ := mem p
    change e.symm _ ∈ U ∧ e (e.symm _) = _
    rw [← eq,e.left_inv (sub hx)]
    exact ⟨hx,rfl⟩
  have src (p) := sub (prop p).1
  refine ⟨⟨w,lt_min hd hr,hw,f,⟨?_,?_⟩,fun p => (us (prop p).1).2.1,src,
    fun p => Prod.ext rfl (prop p).2,fun p => (us (prop p).1).2.2⟩⟩
  · let g : Box k q w → Rim k q × e.source := fun p => ((f p).1,⟨(f p).2,src p⟩)
    have og : IsOpenEmbedding g := by
      apply IsOpenEmbedding.of_comp g (IsOpenEmbedding.id.prodMap e.isOpenEmbedding_restrict)
      rw [show Prod.map id (e.source.domRestrict e) ∘ g = J.scale hw from
        funext fun p => Prod.ext rfl (prop p).2]
      exact (J.scale_product hw).1
    exact (IsOpenEmbedding.id.prodMap e.open_source.isOpenEmbedding_subtypeVal).comp og
  intro p n s v x _
  refine ((J.scale_product hw).2 _ n s v x rfl).trans ?_
  change Good x (fun y => ((J.scale hw (v y)).1.1.val,(J.scale hw (v y)).1.2.val,
    (J.scale hw (v y)).2)) ↔
    Good x (fun y => ((f (v y)).1.1.val,(f (v y)).1.2.val,(f (v y)).2))
  simp only [goodPair]
  have test := a.plane_test b (fun y => (f (v y)).2) x (fun y => src _)
  rw [show (a.plane b) ∘ (fun y => (f (v y)).2) = fun y => (J.scale hw (v y)).2 from
    funext fun y => (prop _).2] at test
  simp only [goodPair] at test
  exact and_congr Iff.rfl (and_congr Iff.rfl test.symm)

namespace Fitted
variable {J} {a b : Axis} {t : ℝ} (F : J.Fitted a b t)

lemma formula (p) :
    ((F.map p).1,a.plane b (F.map p).2) =
      ((J.map (J.encode F.small p).1).1,J.multiplier (J.encode F.small p).1 • p.2.val) :=
  (F.eq p).trans (J.scale_eq F.small p)

lemma faces (p) :
    ((F.map p).2.1 = 0 ↔ p.2.val.1 = 0) ∧ ((F.map p).2.2 = 0 ↔ p.2.val.2 = 0) ∧
    (0 ≤ (F.map p).2.1 ↔ 0 ≤ p.2.val.1) ∧ (0 ≤ (F.map p).2.2 ↔ 0 ≤ p.2.val.2) := by
  have e := congrArg Prod.snd (F.formula p)
  let c := J.multiplier (J.encode F.small p).1
  have hc : 0 < c := J.multiplier_pos _
  have u : a.j (F.map p).2.1 = c * p.2.val.1 := congrArg Prod.fst e
  have v : b.j (F.map p).2.2 = c * p.2.val.2 := congrArg Prod.snd e
  have eq (x : Axis) {s : ℝ} (hs : s ∈ x.j.source) : s = 0 ↔ x.j s = 0 :=
    ⟨fun h => h ▸ x.zero,fun h => x.j.injOn hs x.base (h.trans x.zero.symm)⟩
  rw [eq a (F.src p).1,eq b (F.src p).2,← (F.signs p).1,← (F.signs p).2,u,v,
    mul_eq_zero,mul_eq_zero,mul_nonneg_iff_of_pos_left hc,mul_nonneg_iff_of_pos_left hc]
  simp [hc.ne']

lemma center (p) (hp : p.2.val = 0) : F.map p = (p.1,0) := by
  have e := (F.eq p).trans (J.scale_zero _ _ hp)
  exact Prod.ext (Prod.mk.inj e).1 ((a.plane b).injOn (F.src p) ⟨a.base,b.base⟩
    ((congrArg Prod.snd e).trans (a.plane_zero b).symm))

variable {L M : Set Plane} (sub : L ⊆ square F.width)

def box (p : Rim k q × L) : Box k q F.width := (p.1,⟨p.2.val,sub p.2.property⟩)

variable (ok : ∀ p, (F.map p).2 ∈ M ↔ p.2.val ∈ L)
def sector (p : Rim k q × L) : Rim k q × M :=
  ((F.map (F.box sub p)).1,⟨(F.map (F.box sub p)).2,(ok _).mpr p.2.property⟩)

theorem sector_product :
    openProduct (seamPlots k q L) (seamPlots k q M) (F.sector sub ok) := by
  have emb (W : Set Plane) : IsEmbedding (inc (k := k) (q := q) (L := W)) :=
    IsEmbedding.id.prodMap IsEmbedding.subtypeVal
  have ib : IsEmbedding (F.box sub) := by
    exact (IsEmbedding.of_comp_iff (emb (square F.width))).mp (show IsEmbedding (inc ∘ F.box sub) from emb L)
  have eq : inc ∘ F.sector sub ok = F.map ∘ F.box sub := rfl
  have h : IsEmbedding (F.sector sub ok) := by
    exact (IsEmbedding.of_comp_iff (emb M)).mp (by rw [eq]; exact F.product.1.isEmbedding.comp ib)
  refine ⟨⟨h,?_⟩,?_⟩
  · have e : range (F.sector sub ok) = inc ⁻¹' range F.map := by
      ext p
      constructor
      · rintro ⟨x,rfl⟩
        exact ⟨F.box sub x,rfl⟩
      rintro ⟨v,hv⟩
      have m : v.2.val ∈ L := (ok _).mp (by rw [hv]; exact p.2.property)
      exact ⟨(v.1,⟨v.2.val,m⟩),(emb M).injective hv⟩
    rw [e]
    exact F.product.1.isOpen_range.preimage (emb M).continuous
  intro p n s v x _
  exact F.product.2 _ n s (F.box sub ∘ v) x rfl

variable (h : t ≤ r)

lemma bound_of_le (h : t ≤ r) (p) : (F.map p).2 ∈ square r :=
  ⟨(F.bound p).1.trans_le h,(F.bound p).2.trans_le h⟩

lemma left_ok (h : t ≤ r) (p) : (F.map p).2 ∈ leftHalf r ↔ p.2.val ∈ leftHalf F.width :=
  ⟨fun m => ⟨p.2.property,(F.faces p).2.2.1.mp m.2⟩,
    fun m => ⟨F.bound_of_le h p,(F.faces p).2.2.1.mpr m.2⟩⟩

lemma right_ok (h : t ≤ r) (p) : (F.map p).2 ∈ quadrant r ↔ p.2.val ∈ quadrant F.width := by
  obtain ⟨x,_,y,z⟩ := F.faces p
  have u : (F.map p).2.1 ≤ 0 ↔ p.2.val.1 ≤ 0 := by
    rw [le_iff_lt_or_eq,le_iff_lt_or_eq,← not_le,← not_le (a := 0) (b := p.2.val.1),x,y]
  exact ⟨fun m => ⟨p.2.property,u.mp m.2.1,z.mp m.2.2⟩,
    fun m => ⟨F.bound_of_le h p,u.mpr m.2.1,z.mpr m.2.2⟩⟩

lemma angle_ok (h : t ≤ r) (p) : (F.map p).2 ∈ angle r ↔ p.2.val ∈ angle F.width := by
  have u := or_congr (F.faces p).2.2.1 (F.faces p).2.2.2
  exact ⟨fun m => ⟨p.2.property,u.mp m.2⟩,fun m => ⟨F.bound_of_le h p,u.mpr m.2⟩⟩

def left (h : t ≤ r) := F.sector (fun _ hp => hp.1) (F.left_ok h)
def right (h : t ≤ r) := F.sector (fun _ hp => hp.1) (F.right_ok h)
def both (h : t ≤ r) := F.sector (fun _ hp => hp.1) (F.angle_ok h)

lemma left_product (h : t ≤ r) :
    openProduct (seamPlots k q _) (seamPlots k q _) (F.left h) :=
  F.sector_product _ _
lemma right_product (h : t ≤ r) :
    openProduct (seamPlots k q _) (seamPlots k q _) (F.right h) :=
  F.sector_product _ _
lemma both_product (h : t ≤ r) :
    openProduct (seamPlots k q _) (seamPlots k q _) (F.both h) :=
  F.sector_product _ _

def edge (p : Rim k q × angle F.width) :=
  (J.encode F.small (F.box (L := angle F.width) (fun _ h => h.1) p)).1

def depth (p : Rim k q × angle F.width) := (F.edge p,(flatten p.2.val).2)

def roundedCoord {r : ℝ} (p : Rim k q × angle r) :=
  (p.1.1.val,p.1.2.val,flatten p.2.val)

lemma depth_test {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)}
    (f : s → Rim k q × angle F.width) (x : s) :
    ambient roundedCoord s f x ↔ ambient extendedCoord s (F.depth ∘ f) x := by
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,flatten (f y).2.val)) ↔
    Good x (fun y => (((f y).1.1.val,(f y).1.2.val,(flatten (f y).2.val).1),
      (flatten (f y).2.val).2))
  simp only [goodPair,and_assoc]

variable {V : angle t → (C.rimChart j).domain}
def normalized (F : J.Fitted a b t) (V : angle t → (C.rimChart j).domain)
    (p : Rim k q × angle F.width) := ((F.both le_rfl p).1,V (F.both le_rfl p).2)

variable (hv : ∀ p : angle t, (V p).val = flatten (a.plane b p.val))

include hv in
lemma normalized_eq (p) :
    inc (F.normalized V p) =
      ((J.lift (F.depth p)).1.1, (J.lift (F.depth p)).1.2.val, (J.lift (F.depth p)).2) := by
  let u := F.box (L := angle F.width) (fun _ h => h.1) p
  have e := F.formula u
  refine Prod.ext (Prod.mk.inj e).1 ?_
  change (V (F.both le_rfl p).2).val = _
  rw [hv]
  change flatten (a.plane b (F.map u).2) = _
  rw [(Prod.mk.inj e).2]
  exact J.lift_flatten (F.edge p) p.2.val rfl

include hv in
theorem normalized_test (p) :
    matchesAt (ambient roundedCoord) (seamPlots k q _) (F.normalized V) p := by
  intro n s f x _
  refine (F.depth_test f x).trans ((J.lift_product.2 _ n s (F.depth ∘ f) x rfl).trans ?_)
  let l := J.lift ∘ F.depth ∘ f
  change Good x (fun y => (((l y).1.1.1.val,(l y).1.1.2.val,(l y).1.2.val),(l y).2)) ↔
    Good x (fun y => fullCoord (inc (F.normalized V (f y))))
  simp only [F.normalized_eq hv,fullCoord,goodPair,and_assoc,l,Function.comp_apply]

include hv in
lemma normalized_edge (p) (hp : (flatten p.2.val).2 = 0) :
    (C.rimChart j).chart (F.normalized V p) =
      C.H.upper (boundary B (narrow J.small (F.edge p))) := by
  have e := F.normalized_eq hv p
  have h : (F.normalized V p).2.val = ((J.map (F.edge p)).2.val,0) := by
    refine (congrArg Prod.snd e).trans (Prod.ext rfl ?_)
    change J.multiplier (F.edge p) * (flatten p.2.val).2 = 0
    rw [hp,mul_zero]
  have m : ((J.map (F.edge p)).2.val, (0:ℝ)) ∈ (C.rimChart j).domain :=
    h ▸ (F.normalized V p).2.property
  rw [← J.eq,← (C.rimChart j).signed _ _ m]
  exact congrArg _ (Prod.ext (Prod.mk.inj e).1 (Subtype.ext h))

lemma size : 4*F.width ≤ 1 := by linarith [F.small,J.small,D.depth]

end Fitted
end Transition

def flipAngle (r : ℝ) : angle r ≃ₜ angle r where
  toFun p := ⟨p.val.swap,⟨p.property.1.2,p.property.1.1⟩,p.property.2.symm⟩
  invFun p := ⟨p.val.swap,⟨p.property.1.2,p.property.1.1⟩,p.property.2.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_swap.comp continuous_subtype_val).subtype_mk _

def flipChart (k q : ℕ) (r : ℝ) : Rim k q × angle r ≃ₜ Rim q k × domain r :=
  (Homeomorph.prodComm _ _).prodCongr ((flipAngle r).trans (change r))

def vertexSource (h : 4*r ≤ 1) : Rim k q × angle r → ShellDomain k q :=
  VertexCollar.sourceMap h ∘ flipChart k q r

lemma vertexSource_open (h : 4*r ≤ 1) :
    IsOpenEmbedding (vertexSource (k := k) (q := q) h) :=
  (VertexCollar.source_open h).comp (flipChart k q r).isOpenEmbedding

lemma vertexSource_val (h : 4*r ≤ 1) (p : Rim k q × angle r) :
    (vertexSource h p).val = (((1+p.2.val.1)/2) • p.1.1.val,(1-p.2.val.2) • p.1.2.val) := by
  change (((1+(restore (flatten p.2.val.swap)).2)/2) • p.1.1.val,
    (1-(restore (flatten p.2.val.swap)).1) • p.1.2.val) = _
  rw [restore_flatten]
  rfl

lemma vertexSource_test (h : 4*r ≤ 1) (p : Rim k q × angle r) :
    matchesAt (ambient Transition.Fitted.roundedCoord) (shellPlots k q) (vertexSource h) p := by
  intro n s f x _
  refine Iff.trans ?_ (VertexCollar.source_test h _ n s (flipChart k q r ∘ f) x rfl)
  have e (u : Plane) : flatten u.swap = (-(flatten u).1,(flatten u).2) := by
    simp only [flatten,Prod.fst_swap,Prod.snd_swap,neg_sub]
    rw [add_comm u.2 u.1,add_comm (u.2^2) (u.1^2)]
  change Good x (fun y => ((f y).1.1.val,(f y).1.2.val,flatten (f y).2.val)) ↔
    Good x (fun y => ((f y).1.2.val,(f y).1.1.val,flatten (f y).2.val.swap))
  simp only [e,goodPair,goodNeg]
  tauto

variable {E : T.Enlargement}

structure Comparison (G : Initial.Adjustment C E j) (B : Upper C j D.radius) where
  width : ℝ
  pos : 0 < width
  small : 4*width ≤ 1
  left : Rim k q × leftHalf width → T.N.X × I
  right : Rim k q × quadrant width → Handle k q
  leftProduct : openProduct (seamPlots k q _) T.cylPlots left
  rightProduct : openProduct (seamPlots k q _) (handlePlots k q) right
  leftFace : ∀ p, (left p).2 = 1 ↔ p.2.val.1 = 0
  rightWall : ∀ p, right p ∈ range wall ↔ p.2.val.1 = 0
  rightFree : ∀ p, right p ∈ freeFace k q ↔ p.2.val.2 = 0
  center : ∀ p, p.2.val = 0 → right p = wall (rim p.1)
  common : ∀ p u, p.1 = u.1 → p.2.val = u.2.val → T.cyl (left p) = T.disk j (right u)
  target : Rim k q × angle width → X
  test : ∀ p, matchesAt (ambient Transition.Fitted.roundedCoord) (tests A) target p
  cyl : ∀ p u, p.1 = u.1 → p.2.val = u.2.val → G.G.map (T.cyl (left p)) = target u
  disk : ∀ p u, p.1 = u.1 → p.2.val = u.2.val → G.G.map (T.disk j (right p)) = target u
  edge : ∀ p (v : Edge k q D.radius), (flatten p.2.val).2 = 0 →
    p.1 = v.1 → (flatten p.2.val).1 = v.2.val → target p = C.H.upper (boundary B v)

theorem comparison (G : Initial.Adjustment C E j) (B : Upper C j D.radius) :
    Nonempty (Comparison G B) := by
  obtain ⟨J⟩ := transition B
  obtain ⟨t,V,⟨ht,lt,_,_,_,f,g,df,dg,fz,gz,pos,v⟩,germ⟩ := G.germ
  obtain ⟨pf,pg⟩ := pos 0 ⟨neg_lt_zero.mpr ht,ht⟩
  obtain ⟨a,ea⟩ := Original.build_axis f df fz pf
  obtain ⟨b,eb⟩ := Original.build_axis g dg gz pg
  have hv (p : angle t) : (V p).val = flatten (a.plane b p.val) := by
    change (V p).val = flatten (a.j p.val.1,b.j p.val.2)
    rw [ea,eb]
    exact v p
  obtain ⟨F⟩ := J.fit a b ht
  let R := C.rimChart j
  have h : t ≤ R.radius := (lt.trans R.small).le
  let l := R.left ∘ F.left h
  let dsk := R.right ∘ F.right h
  let Y := R.chart ∘ F.normalized V
  have agree {L M : Set Plane} (i : L ⊆ square F.width) (j : M ⊆ square F.width)
      (p : Rim k q × L) (u : Rim k q × M) (e : p.1 = u.1) (w : p.2.val = u.2.val) :
      F.map (F.box i p) = F.map (F.box j u) := congrArg F.map (Prod.ext e (Subtype.ext w))
  refine ⟨⟨F.width,F.pos,F.size,l,dsk,⟨R.leftProduct.1.comp (F.left_product h).1,?_⟩,
    ⟨R.rightProduct.1.comp (F.right_product h).1,?_⟩,?_,?_,?_,?_,?_,Y,?_,?_,?_,?_⟩⟩
  · intro p n s w x _
    exact ((F.left_product h).2 _ n s w x rfl).trans
      (R.leftProduct.2 _ n s (F.left h ∘ w) x rfl)
  · intro p n s w x _
    exact ((F.right_product h).2 _ n s w x rfl).trans
      (R.rightProduct.2 _ n s (F.right h ∘ w) x rfl)
  · intro p
    exact (R.leftFace _).trans (F.faces (F.box (fun _ hz => hz.1) p)).1
  · intro p
    exact (R.rightWall _).trans (F.faces (F.box (fun _ hz => hz.1) p)).1
  · intro p
    exact (R.rightFree _).trans (F.faces (F.box (fun _ hz => hz.1) p)).2.1
  · intro p hp
    have e := F.center (F.box (fun _ hz => hz.1) p) hp
    exact (R.center (F.right h p) (Prod.mk.inj (show
      ((F.right h p).1,(F.right h p).2.val) = (p.1,0) from e)).2).trans
        (congrArg (fun z => wall (rim z)) (congrArg Prod.fst e))
  · intro p u e w
    have z := agree (fun _ hz => hz.1) (fun _ hz => hz.1) p u e w
    refine (R.oldChart _).trans (Eq.trans ?_ (R.blockChart _).symm)
    exact congrArg R.chart (Prod.ext (Prod.mk.inj z).1
      (congrArg R.change (Subtype.ext (congrArg Prod.snd z))))
  · intro p n s w x _
    exact (F.normalized_test hv _ n s w x rfl).trans
      (R.product _ n s (F.normalized V ∘ w) x rfl)
  · intro p u e w
    have z := agree (fun _ hz => hz.1) (fun _ hz => hz.1) p u e w
    unfold l
    rw [Function.comp_apply,R.oldChart]
    refine (germ _ (F.both le_rfl u).2 _ (congrArg Prod.snd z)).trans ?_
    exact congrArg R.chart (Prod.ext (Prod.mk.inj z).1 rfl)
  · intro p u e w
    have z := agree (fun _ hz => hz.1) (fun _ hz => hz.1) p u e w
    unfold dsk
    rw [Function.comp_apply,R.blockChart]
    refine (germ _ (F.both le_rfl u).2 _ (congrArg Prod.snd z)).trans ?_
    exact congrArg R.chart (Prod.ext (Prod.mk.inj z).1 rfl)
  · intro p v hp e w
    exact (F.normalized_edge hv p hp).trans
      (congrArg (C.H.upper ∘ boundary B) (Prod.ext e (Subtype.ext w)))

namespace Comparison
variable {G : Initial.Adjustment C E j} (K : Comparison G B)

theorem test_of_fit {Y : ShellDomain k q → X} (emb : IsEmbedding Y)
    {p : Rim k q × angle K.width}
    (fit : Y ∘ vertexSource K.small =ᶠ[𝓝 p] K.target) :
    matchesAt (shellPlots k q) (tests A) Y (vertexSource K.small p) := by
  refine throughPatch (vertexSource_open K.small).isEmbedding (vertexSource_test K.small)
    emb VertexCollar.shell_local (fun _ _ _ _ a => a.1) p
      ((vertexSource_open K.small).isOpen_range.mem_nhds (mem_range_self _)) ?_
  intro n s f x hx
  have e : IsEmbedding (Transition.Fitted.roundedCoord (k := k) (q := q) (r := K.width)) := by
    let i : Rim k q × domain K.width → V k × V q × Plane := fun z =>
      (z.1.1.val,z.1.2.val,z.2.val)
    have ei : IsEmbedding i :=
      (IsEmbedding.subtypeVal.prodMap (IsEmbedding.subtypeVal.prodMap
        IsEmbedding.subtypeVal)).comp (Homeomorph.prodAssoc _ _ _).isEmbedding
    exact ei.comp (IsEmbedding.id.prodMap (change K.width).isEmbedding)
  have ev (c : ContinuousAt f x) : (Y ∘ vertexSource K.small) ∘ f =ᶠ[𝓝 x] K.target ∘ f :=
    fit.comp_tendsto (by rw [← hx]; exact c)
  have loc {v w : s → X} (h : tests A s v x) (e : v =ᶠ[𝓝 x] w) : tests A s w x :=
    ⟨(continuousAt_congr e).mp h.1,fun b hb m =>
      RelativeTrace.Sharp.Corner.ambient_congr (h.2 b hb (e.eq_of_nhds.symm ▸ m)) (e.fun_comp b.coord)⟩
  constructor
  · intro h
    have c := RelativeTrace.Sharp.Corner.ambient_cont e h
    exact loc ((K.test p n s f x hx).mp h) (ev c).symm
  intro h
  have c : ContinuousAt f x :=
    (emb.comp (vertexSource_open K.small).isEmbedding).continuousAt_iff.mpr h.1
  exact (K.test p n s f x hx).mpr (loc h (ev c))

lemma left_kept (align : D.Aligned B) (p : Rim k q × leftHalf K.width)
    (hu : p.2.val.1 = 0) (hv : p.2.val.2 ≤ 0)
    (v : Both (2*D.radius)) (he : v.val = p.2.val.2) (hs : |v.val| < D.radius) :
    K.left p = ((D.incoming j).map (p.1.1,p.1.2,v),1) := by
  let u : Rim k q × angle K.width :=
    (p.1,⟨p.2.val,p.2.property.1,Or.inl p.2.property.2⟩)
  let t : Both D.radius := ⟨-v.val,abs_lt.mp (by rwa [abs_neg])⟩
  have eq : flatten u.2.val = (t.val,0) := by
    change flatten p.2.val = (-v.val,0)
    simp [flatten,hu,he,Real.sqrt_sq_eq_abs,abs_of_nonpos hv]
  have ht : -t.val = v.val := neg_neg _
  obtain ⟨z,hz,m⟩ := align (flipStrip (p.1,t)) (show -t.val ≤ 0 by rw [ht,he]; exact hv)
    v ht.symm
  have e := (K.cyl p u rfl rfl).trans
    (K.edge u (p.1,t) (congrArg Prod.snd eq) rfl (congrArg Prod.fst eq))
  unfold boundary at e
  rw [Function.comp_apply,hz,C.H.oldEnd] at e
  apply T.cylinder.injective
  apply G.G.inj
  rw [← show z.val = (D.incoming j).map (p.1.1,p.1.2,v) from m,e]
  exact (G.G.ends _ (Or.inl (Or.inr (Or.inl ⟨(z.val,1),⟨rfl,z.property⟩,rfl⟩)))).symm

lemma right_insert (P : Parameters C E j D B) (p : Rim k q × quadrant K.width)
    (hv : p.2.val.2 = 0) (s : I) (he : s.val = -p.2.val.1) (hs : s.val < P.width) :
    K.right p = SurgeryData.free (P.w (collar (p.1.swap,s))) := by
  let u : Rim k q × angle K.width :=
    (p.1,⟨p.2.val,p.2.property.1,Or.inr p.2.property.2.2⟩)
  let t : Both D.radius := ⟨-s.val,abs_lt.mp (by
    rw [abs_neg,abs_of_nonneg s.property.1]; exact hs.trans P.small)⟩
  have eq : flatten u.2.val = (t.val,0) := by
    change flatten p.2.val = (-s.val,0)
    simp [flatten,hv,he,Real.sqrt_sq_eq_abs,abs_of_nonpos p.2.property.2.1]
  have e := (K.disk p u rfl rfl).trans
    (K.edge u (p.1,t) (congrArg Prod.snd eq) rfl (congrArg Prod.fst eq))
  have a : boundary B (p.1,t) = C.H.insert j (P.w (collar (p.1.swap,s))) :=
    (P.upper p.1.swap s hs (flipStrip (p.1,t)).2.2 (neg_neg _)).symm
  rw [a,C.H.newEnd] at e
  apply (T.disks j).injective
  apply G.G.inj
  rw [e]
  exact (G.G.ends _ (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr
    ⟨j,SurgeryData.free (P.w (collar (p.1.swap,s))),
      (P.w (collar (p.1.swap,s))).1.property,rfl⟩))))).symm

end Comparison
end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.High
noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Sectors
open JointTopology HandleData Set Topology Filter Surgery.TraceCharts Surgery.Radial RimPlane Block
open RelativeTrace.Sharp RelativeTrace.Sharp.Corner Initial High
open scoped unitInterval ContDiff
open Classical
attribute [local instance] sphereCompact ballCompact
variable {X : Type} [TopologicalSpace X] {d k q m : ℕ}
variable {A : Atlas X (d+1)} {S : Set X} {T : Trace A S k q m}
variable {C : AttachmentCharts T} {E : T.Enlargement} {j : Fin m}
variable {D : Coordinates C} {B : Upper C j D.radius} {r : ℝ}
variable (P : Parameters C E j D B) {G : Adjustment C E j} (K : Comparison G B)

abbrev LBox (k q : ℕ) (r : ℝ) := Rim k q × leftHalf r
abbrev RBox (k q : ℕ) (r : ℝ) := Rim k q × quadrant r

def cyl (p : LBox k q P.width) : T.N.X × I :=
  ((D.incoming j).map (p.1.1,p.1.2,(CollarFit.splitBottom D P.small.le p.2).1),
   unitInterval.symm (CollarFit.splitBottom D P.small.le p.2).2)

def dsk := diskChange P ∘ right (k := k) (q := q) (P.small.trans D.small)

lemma cyl_product : openProduct (seamPlots k q _) T.cylPlots (cyl P) := by
  refine ⟨((((D.incoming j).product.1.comp (Homeomorph.prodAssoc _ _ _).isOpenEmbedding).prodMap
    unitInterval.symmHomeomorph.isOpenEmbedding).comp
    ((Homeomorph.prodAssoc _ _ _).symm.isOpenEmbedding.comp
      (IsOpenEmbedding.id.prodMap (CollarFit.splitBottom_open D P.small.le)))),?_⟩
  intro p n s f x _
  let g := fun y => ((f y).1.1,(f y).1.2,(CollarFit.splitBottom D P.small.le (f y).2).1)
  refine Iff.trans (goodSeam (x := x) f) ?_
  refine Iff.trans ?_ (and_congr ((D.incoming j).product.2 _ n s g x rfl) Iff.rfl)
  change _ ↔ Good x (fun y => ((f y).1.1.val,(f y).1.2.val,(f y).2.val.2)) ∧
    Good x (fun y => 1-(f y).2.val.1)
  rw [goodPair,goodPair,goodOneSub]
  tauto

lemma dsk_product : openProduct (seamPlots k q _) (handlePlots k q) (dsk P) := by
  have h := rightProduct (k := k) (q := q) (P.small.trans D.small)
  refine ⟨(diskChange P).isOpenEmbedding.comp h.1,?_⟩
  intro p n s f x hx
  let v := right (P.small.trans D.small) ∘ f
  exact (h.2 _ n s f x hx).trans ((swap_plot (x := x) v).trans
    ((P.dsk_smooth _ n s (Prod.swap ∘ v) x rfl).trans
      (swap_plot (x := x) (P.dsk ∘ Prod.swap ∘ v))))

lemma cyl_top (p : LBox k q P.width) : (cyl P p).2 = 1 ↔ p.2.val.1 = 0 := by
  rw [Subtype.ext_iff]
  change 1-p.2.val.1 = 1 ↔ _
  constructor <;> intro h <;> linarith

lemma cyl_side (p : LBox k q P.width) : (cyl P p).1 ∈ range (T.foot j) ↔ 0 ≤ p.2.val.2 :=
  (D.incoming j).side _

lemma dsk_wall (p : RBox k q P.width) : dsk P p ∈ range wall ↔ p.2.val.1 = 0 := by
  rw [← rightWall (P.small.trans D.small)]
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨w,(diskChange P).injective ((disk_wall P w).trans hw)⟩
  rintro ⟨w,hw⟩
  exact ⟨w,(disk_wall P w).symm.trans (congrArg (diskChange P) hw)⟩

lemma free_iff (p : Handle k q) : p ∈ freeFace k q ↔ p ∈ range SurgeryData.free := by
  constructor
  · intro h
    exact ⟨(⟨p.2.val,h⟩,p.1),rfl⟩
  rintro ⟨w,rfl⟩
  exact w.1.property

lemma dsk_free (p : RBox k q P.width) : dsk P p ∈ freeFace k q ↔ p.2.val.2 = 0 := by
  rw [← rightFree (P.small.trans D.small),free_iff,free_iff]
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨P.w.symm w,(diskChange P).injective ?_⟩
    rw [disk_free,P.w.apply_symm_apply]
    exact hw
  rintro ⟨w,hw⟩
  exact ⟨P.w w,(disk_free P w).symm.trans (congrArg (diskChange P) hw)⟩

lemma meet (p : LBox k q P.width) (u : RBox k q P.width)
    (e : p.1 = u.1) (a : p.2.val = u.2.val) :
    T.cyl (cyl P p) = T.disk j (dsk P u) := by
  have hu : u.2.val.1 = 0 := le_antisymm u.2.property.2.1 (a ▸ p.2.property.2)
  unfold dsk
  rw [Function.comp_apply,rightZero _ u hu,disk_wall]
  refine (T.glue j _ _).mpr ⟨_,Prod.ext ?_ ((cyl_top P p).mpr (by rw [a,hu])),rfl⟩
  unfold cyl
  dsimp only
  rw [e]
  apply (D.incoming j).radial
  change _ = (1-p.2.val.2) • u.1.2.val
  rw [a]
  rfl

lemma left_fixed (align : D.Aligned B) (p : LBox k q K.width) (u : LBox k q P.width)
    (e : p.1 = u.1) (a : p.2.val = u.2.val)
    (h : p.2.val.1 = 0) (v : p.2.val.2 ≤ 0) : K.left p = cyl P u := by
  have eq := K.left_kept align p h v (CollarFit.splitBottom D P.small.le u.2).1
    (congrArg Prod.snd a.symm) (u.2.property.1.2.trans P.small)
  rw [eq,e]
  exact Prod.ext rfl ((cyl_top P u).mpr (by rw [← a,h])).symm

lemma right_fixed (p : RBox k q K.width) (u : RBox k q P.width)
    (e : p.1 = u.1) (a : p.2.val = u.2.val) (h : p.2.val.2 = 0) :
    K.right p = dsk P u := by
  let t : I := ⟨-u.2.val.1,neg_nonneg.mpr u.2.property.2.1,by
    linarith [(abs_lt.mp u.2.property.1.1).1,P.small,D.small]⟩
  have ht : t.val < P.width := by
    simpa [t,abs_of_nonpos u.2.property.2.1] using u.2.property.1.1
  rw [K.right_insert P p h t (by rw [a]) ht,e,← disk_free]
  apply congrArg (diskChange P)
  refine Prod.ext rfl (Subtype.ext ?_)
  change u.1.2.val = (1-u.2.val.2) • u.1.2.val
  rw [← a,h,sub_zero,one_smul]

lemma left_side (align : D.Aligned B) (p : LBox k q K.width)
    (sm : p.2.val ∈ square P.width) (h : p.2.val.1 = 0) :
    (K.left p).1 ∈ range (T.foot j) ↔ 0 ≤ p.2.val.2 := by
  rcases le_total p.2.val.2 0 with v|v
  · let u : LBox k q P.width := (p.1,⟨p.2.val,sm,h.ge⟩)
    rw [left_fixed P K align p u rfl rfl h v]
    exact cyl_side P u
  let b : RBox k q K.width := (p.1,⟨p.2.val,p.2.property.1,h.le,v⟩)
  obtain ⟨w,ew,_⟩ := (T.glue j _ _).mp (K.common p b rfl rfl)
  exact iff_of_true ⟨w,congrArg Prod.fst ew.symm⟩ v

lemma left_overlap (align : D.Aligned B) :
    Overlap (r := false) (ρ := K.width) («σ» := P.width) T.cylPlots K.left (cyl P) := by
  refine ⟨K.pos,P.pos,K.leftProduct,cyl_product P,fun z =>
    left_fixed P K align _ _ rfl rfl rfl le_rfl,P.width,P.pos,?_⟩
  intro p y sm e
  have a : p.2.val.1 = 0 → y.2.val.1 = 0 :=
    fun h => (cyl_top P y).mp (e ▸ (K.leftFace p).mpr h)
  refine ⟨a,by simp,fun h v => (cyl_side P y).mp ?_⟩
  exact e ▸ (left_side P K align p sm h).mpr v

lemma right_overlap :
    Overlap (r := true) (ρ := K.width) («σ» := P.width) (handlePlots k q) K.right (dsk P) := by
  refine ⟨K.pos,P.pos,K.rightProduct,dsk_product P,fun z =>
    right_fixed P K _ _ rfl rfl rfl,P.width,P.pos,?_⟩
  intro p y _ e
  exact ⟨fun h => (dsk_wall P y).mp (e ▸ (K.rightWall p).mpr h),
    fun _ h => (dsk_free P y).mp (e ▸ (K.rightFree p).mpr h),fun _ _ => y.2.property.2.2⟩

def lm := motion (r := false) (ρ := K.width) («σ» := P.width) K.left (cyl P)
def rm := motion (r := true) (ρ := K.width) («σ» := P.width) K.right (dsk P)

structure Room (δ : ℝ) : Prop where
  pos : 0 < δ
  small : δ ≤ P.width
  left : ∀ p : LBox k q K.width, p.2.val ∈ square δ → K.left p ∈ range (cyl P)
  right : ∀ p : RBox k q K.width, p.2.val ∈ square δ → K.right p ∈ range (dsk P)

lemma room (align : D.Aligned B) : ∃ δ, Room P K δ := by
  obtain ⟨a,ha,ea⟩ := uniformSquare (zero_zone false K.pos)
    ((cyl_product P).1.isOpen_range.preimage K.leftProduct.1.continuous)
    (fun z => ⟨_,((left_overlap P K align).center z).symm⟩)
  obtain ⟨b,hb,eb⟩ := uniformSquare (zero_zone true K.pos)
    ((dsk_product P).1.isOpen_range.preimage K.rightProduct.1.continuous)
    (fun z => ⟨_,((right_overlap P K).center z).symm⟩)
  refine ⟨min P.width (min a b),lt_min P.pos (lt_min ha hb),min_le_left _ _,?_,?_⟩
  · intro p h
    rw [square_iff,lt_min_iff,lt_min_iff] at h
    exact ea p ((square_iff _ _).mpr h.2.1)
  intro p h
  rw [square_iff,lt_min_iff,lt_min_iff] at h
  exact eb p ((square_iff _ _).mpr h.2.2)

variable {δ : ℝ} (H : Room P K δ)
include H
lemma Room.sm {v : Plane} (h : v ∈ square δ) : v ∈ square P.width :=
  (square_iff _ _).mpr (((square_iff _ _).mp h).trans_le H.small)

lemma left_geometry (align : D.Aligned B) (t : I) (p : LBox k q K.width)
    (hp : p.2.val ∈ square δ) :
    lm P K t.val p ∈ range (cyl P) ∧
    ((lm P K t.val p).2 = 1 ↔ p.2.val.1 = 0) ∧
    (∀ w, lm P K t.val p = (T.foot j w,1) → 0 ≤ p.2.val.2) ∧
    ((lm P K t.val p).2 = 1 → (lm P K t.val p).1 ∉ range (T.foot j) →
      ∀ s : I, lm P K s.val p = lm P K t.val p) := by
  obtain ⟨y,ey⟩ := H.left p hp
  have u : y.2.val.1 = 0 ↔ p.2.val.1 = 0 := by rw [← cyl_top P,← K.leftFace,ey]
  have sm := Room.sm P K H hp
  have m : blend t.val y.2.val p.2.val ∈ leftHalf P.width :=
    ⟨blend_square y.2.property.1 sm t,
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) y.2.property.2)
        (mul_nonneg t.property.1 p.2.property.2)⟩
  let l : LBox k q P.width := (rimBlend t.val y.1 p.1,⟨_,m⟩)
  have e : lm P K t.val p = cyl P l :=
    interpolate_apply (cyl_product P).1.injective t.val _ p.1 p.2.val y ey m
  have top : (cyl P l).2 = 1 ↔ p.2.val.1 = 0 :=
    (cyl_top P l).trans (blend_zero t y.2.property.2 p.2.property.2 u)
  have side (h : p.2.val.1 = 0) : (cyl P l).1 ∈ range (T.foot j) ↔ 0 ≤ p.2.val.2 := by
    have v := left_side P K align p sm h
    rw [← ey,cyl_side] at v
    rw [cyl_side]
    change 0 ≤ (1-t.val)*y.2.val.2 + t.val*p.2.val.2 ↔ _
    constructor
    · intro a
      by_contra! hn
      have b := lt_of_not_ge (mt v.mp hn.not_ge)
      linarith [blend_pos t (neg_pos.mpr b) (neg_pos.mpr hn)]
    exact fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (v.mpr a))
      (mul_nonneg t.property.1 a)
  rw [e]
  refine ⟨mem_range_self _,top,fun w h => (side (top.mp (congrArg Prod.snd h))).mp
    ⟨w,congrArg Prod.fst h.symm⟩,?_⟩
  intro h a s
  have v := (lt_of_not_ge (mt (side (top.mp h)).mpr a)).le
  let z : LBox k q P.width := (p.1,⟨p.2.val,sm,p.2.property.2⟩)
  have eq := left_fixed P K align p z rfl rfl (top.mp h) v
  have stat (b : ℝ) : lm P K b p = cyl P z := by
    have mb : blend b z.2.val p.2.val ∈ leftHalf P.width := by
      change blend b p.2.val p.2.val ∈ _
      rw [blend_self]
      exact z.2.property
    refine (interpolate_apply (cyl_product P).1.injective b _ p.1 p.2.val z eq.symm mb).trans ?_
    exact congrArg (cyl P) (Prod.ext (by simp [z,rimBlend,sphereBlend_self])
      (Subtype.ext (blend_self _ _)))
  exact (stat _).trans ((stat _).symm.trans e)

lemma right_geometry (t : I) (p : RBox k q K.width) (hp : p.2.val ∈ square δ) :
    (rm P K t.val p ∈ range wall ↔ p.2.val.1 = 0) ∧
    (rm P K t.val p ∈ freeFace k q → ∀ s : I, rm P K s.val p = rm P K t.val p) := by
  obtain ⟨y,ey⟩ := H.right p hp
  have u : y.2.val.1 = 0 ↔ p.2.val.1 = 0 := by rw [← dsk_wall P,← K.rightWall,ey]
  have v : y.2.val.2 = 0 ↔ p.2.val.2 = 0 := by rw [← dsk_free P,← K.rightFree,ey]
  have sm := Room.sm P K H hp
  have m : blend t.val y.2.val p.2.val ∈ quadrant P.width :=
    ⟨blend_square y.2.property.1 sm t,
      add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t.property.2) y.2.property.2.1)
        (mul_nonpos_of_nonneg_of_nonpos t.property.1 p.2.property.2.1),
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) y.2.property.2.2)
        (mul_nonneg t.property.1 p.2.property.2.2)⟩
  let l : RBox k q P.width := (rimBlend t.val y.1 p.1,⟨_,m⟩)
  have e : rm P K t.val p = dsk P l :=
    interpolate_apply (dsk_product P).1.injective t.val _ p.1 p.2.val y ey m
  rw [e,dsk_wall,dsk_free]
  constructor
  · have neg := blend_zero t (neg_nonneg.mpr y.2.property.2.1) (neg_nonneg.mpr p.2.property.2.1)
      (by simpa using u)
    change (1-t.val)*y.2.val.1 + t.val*p.2.val.1 = 0 ↔ _
    simpa only [mul_neg,← neg_add,neg_eq_zero] using neg
  intro h s
  let z : RBox k q P.width := (p.1,⟨p.2.val,sm,p.2.property.2⟩)
  have eq := right_fixed P K p z rfl rfl ((blend_zero t y.2.property.2.2 p.2.property.2.2 v).mp h)
  have stat (b : ℝ) : rm P K b p = dsk P z := by
    have mb : blend b z.2.val p.2.val ∈ quadrant P.width := by
      change blend b p.2.val p.2.val ∈ _
      rw [blend_self]
      exact z.2.property
    refine (interpolate_apply (dsk_product P).1.injective b _ p.1 p.2.val z eq.symm mb).trans ?_
    exact congrArg (dsk P) (Prod.ext (by simp [z,rimBlend,sphereBlend_self])
      (Subtype.ext (blend_self _ _)))
  exact (stat _).trans ((stat _).symm.trans e)

lemma agree (t : I) (p : LBox k q K.width) (b : RBox k q K.width)
    (hp : p.2.val ∈ square δ) (e : p.1 = b.1) (a : p.2.val = b.2.val) :
    T.cyl (lm P K t.val p) = T.disk j (rm P K t.val b) := by
  obtain ⟨y,ey⟩ := H.right b (a ▸ hp)
  have hu : b.2.val.1 = 0 := le_antisymm b.2.property.2.1 (a ▸ p.2.property.2)
  have hy := (dsk_wall P y).mp (ey.symm ▸ (K.rightWall b).mpr hu)
  let x : LBox k q P.width := (y.1,⟨y.2.val,y.2.property.1,hy.ge⟩)
  have ex : cyl P x = K.left p := T.cylinder.injective
    ((meet P x y rfl rfl).trans ((congrArg (T.disk j) ey).trans (K.common p b e a).symm))
  have sm := Room.sm P K H hp
  have zero : (blend t.val y.2.val b.2.val).1 = 0 := by simp [blend,hy,hu]
  have m : blend t.val y.2.val b.2.val ∈ quadrant P.width :=
    ⟨blend_square y.2.property.1 (a ▸ sm) t,zero.le,
      add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) y.2.property.2.2)
        (mul_nonneg t.property.1 b.2.property.2.2)⟩
  have n : blend t.val x.2.val p.2.val ∈ leftHalf P.width := by
    rw [a]
    exact ⟨m.1,zero.ge⟩
  have l : lm P K t.val p = cyl P (rimBlend t.val x.1 p.1,⟨_,n⟩) :=
    interpolate_apply (cyl_product P).1.injective t.val _ p.1 p.2.val x ex n
  have g : rm P K t.val b = dsk P (rimBlend t.val y.1 b.1,⟨_,m⟩) :=
    interpolate_apply (dsk_product P).1.injective t.val _ b.1 b.2.val y ey m
  rw [l,g]
  exact meet P _ _ (congrArg (rimBlend t.val y.1) e) (congrArg (blend t.val y.2.val) a)
omit H

structure Motion where
  l : Change T.cylPlots T.cylPlots
  g : Change (handlePlots k q) (handlePlots k q)
  off : ∀ x ∉ range (cyl P), l.path 1 x = x
  top : ∀ x : T.N.X × I, x.2 = 1 → x.1 ∉ range (T.foot j) → l.path 1 x = x
  free : ∀ y ∈ freeFace k q, g.path 1 y = y
  cross : ∀ x y, T.cyl x = T.disk j y ↔ T.cyl (l.path 1 x) = T.disk j (g.path 1 y)

def Rel (s t : I) : Prop :=
  ∃ (M : Motion P) (a : ℝ), 0 < a ∧
    (∀ p : LBox k q K.width, p.2.val ∈ square a → M.l.path 1 (lm P K s.val p) = lm P K t.val p) ∧
    (∀ p : RBox k q K.width, p.2.val ∈ square a → M.g.path 1 (rm P K s.val p) = rm P K t.val p)

variable {P K}
lemma Rel.symm {s t : I} (h : Rel P K s t) : Rel P K t s := by
  obtain ⟨M,a,ha,l,g⟩ := h
  refine ⟨⟨M.l.symm,M.g.symm,fun x hx => (M.l.path 1).symm_apply_eq.mpr (M.off x hx).symm,
    fun x hx e => (M.l.path 1).symm_apply_eq.mpr (M.top x hx e).symm,
    fun x hx => (M.g.path 1).symm_apply_eq.mpr (M.free x hx).symm,?_⟩,a,ha,
    fun p hp => (M.l.path 1).symm_apply_eq.mpr (l p hp).symm,
    fun p hp => (M.g.path 1).symm_apply_eq.mpr (g p hp).symm⟩
  intro x y
  simpa [Change.symm] using (M.cross ((M.l.path 1).symm x) ((M.g.path 1).symm y)).symm

lemma Rel.trans {s t u : I} (h : Rel P K s t) (e : Rel P K t u) : Rel P K s u := by
  obtain ⟨M,a,ha,l,g⟩ := h
  obtain ⟨N,b,hb,i,j⟩ := e
  refine ⟨⟨M.l.trans N.l,M.g.trans N.g,
    fun x hx => (congrArg (N.l.path 1) (M.off x hx)).trans (N.off x hx),
    fun x hx e => (congrArg (N.l.path 1) (M.top x hx e)).trans (N.top x hx e),
    fun x hx => (congrArg (N.g.path 1) (M.free x hx)).trans (N.free x hx),
    fun x y => (M.cross x y).trans (N.cross _ _)⟩,min a b,lt_min ha hb,?_,?_⟩
  · intro p hp
    rw [square_iff,lt_min_iff] at hp
    exact (congrArg (N.l.path 1) (l p ((square_iff _ _).mpr hp.1))).trans
      (i p ((square_iff _ _).mpr hp.2))
  intro p hp
  rw [square_iff,lt_min_iff] at hp
  exact (congrArg (N.g.path 1) (g p ((square_iff _ _).mpr hp.1))).trans
    (j p ((square_iff _ _).mpr hp.2))

variable (P K)
structure Stage (s : I) (δ : ℝ) : Prop extends Room P K δ where
  leftStrip : Corner.Strip (r := false) (ρ := K.width) («σ» := P.width)
    T.cylPlots (cyl P) (lm P K) s.val δ
  rightStrip : Corner.Strip (r := true) (ρ := K.width) («σ» := P.width)
    (handlePlots k q) (dsk P) (rm P K) s.val δ

lemma stage (align : D.Aligned B) (s : I) : ∃ δ, Stage P K s δ := by
  letI := T.N.smooth.topologicalManifold.hausdorff
  obtain ⟨a,ha,ia,ma⟩ := (left_overlap P K align).uniform s.property
  obtain ⟨b,hb,ib,mb⟩ := (right_overlap P K).uniform s.property
  obtain ⟨c,hc⟩ := room P K align
  let w := min (min a b) (min c (K.width/2))
  have pos : 0 < w := lt_min (lt_min ha hb) (lt_min hc.pos (half_pos K.pos))
  have lt : w < K.width := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _))
    (half_lt_self K.pos)
  have sub (p : Plane) (h : p ∈ square w) : p ∈ square a ∧ p ∈ square b ∧ p ∈ square c := by
    simp only [square_iff,w,lt_min_iff] at h ⊢
    exact ⟨h.1.1,h.1.2,h.2.1⟩
  exact ⟨w,⟨pos,le_trans ((min_le_right _ _).trans (min_le_left _ _)) hc.small,
    fun p h => hc.left p (sub _ h).2.2,fun p h => hc.right p (sub _ h).2.2⟩,
    ⟨pos,lt,cyl_product P,ia.mono (fun _ h => (sub _ h).1),fun p h => ma p (sub _ h).1⟩,
    ⟨pos,lt,dsk_product P,ib.mono (fun _ h => (sub _ h).2.1),fun p h => mb p (sub _ h).2.1⟩⟩

variable {P K} {s : I} (J : Stage P K s δ) (χ : Cut δ)
include J
lemma common (align : D.Aligned B) (t : I) (w : Wall k q) :
    T.cyl (Corner.extend (lm P K) s.val χ t.val (T.foot j w,1)) =
    T.disk j (Corner.extend (rm P K) s.val χ t.val (wall w)) := by
  have orig : T.cyl (T.foot j w,1) = T.disk j (wall w) := (T.glue j _ _).mpr ⟨w,rfl,rfl⟩
  by_cases h : wall w ∈ rm P K s.val '' inner k q true K.width δ
  · obtain ⟨b,hb,eb⟩ := h
    have u := (right_geometry P K J.toRoom s b hb).1.mp ⟨w,eb.symm⟩
    let p : LBox k q K.width := (b.1,⟨b.2.val,b.2.property.1,u.ge⟩)
    have e : lm P K s.val p = (T.foot j w,1) := T.cylinder.injective
      ((agree P K J.toRoom s p b hb rfl rfl).trans ((congrArg (T.disk j) eb).trans orig.symm))
    rw [← e,← eb,J.leftStrip.eval χ _ p hb,J.rightStrip.eval χ _ b hb]
    exact agree P K J.toRoom ⟨_,χ.between s t p.2.val⟩ p b hb rfl rfl
  have off : (T.foot j w,1) ∉ lm P K s.val '' inner k q false K.width δ := by
    rintro ⟨p,hp,ep⟩
    have g := left_geometry P K J.toRoom align s p hp
    have u := g.2.1.mp (congrArg Prod.snd ep)
    let b : RBox k q K.width := (p.1,⟨p.2.val,p.2.property.1,u.le,g.2.2.1 w ep⟩)
    exact h ⟨b,hp,(T.disks j).injective
      ((agree P K J.toRoom s p b hp rfl rfl).symm.trans ((congrArg T.cyl ep).trans orig))⟩
  unfold Corner.extend
  rw [dite_eq_right off,dite_eq_right h]
  exact orig

lemma step (align : D.Aligned B) : ∀ᶠ t : I in 𝓝 s, Rel P K s t := by
  letI := T.N.smooth.topologicalManifold.hausdorff
  letI := T.compact
  have loc : LocalPlots T.cylPlots := by
    intro n u f g x h e
    exact ⟨localCharts T.N h.1 (e.fun_comp Prod.fst),
      localAmbient Subtype.val h.2 (e.fun_comp Prod.snd)⟩
  have det : Detects T.cylPlots := by
    intro n u f x h
    exact h.1.1.prodMk_nhds (ambient_cont IsEmbedding.subtypeVal h.2)
  let b := cutoff J.pos
  have L := J.leftStrip.step b loc det
  have R := J.rightStrip.step b (localAmbient _) (fun h =>
    ambient_cont (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal) h)
  have hv : ContinuousAt (Subtype.val : I → ℝ) s := continuous_subtype_val.continuousAt
  filter_upwards [hv.eventually L.change,hv.eventually R.change] with t ht hu
  obtain ⟨l,hl⟩ := ht
  obtain ⟨g,hg⟩ := hu
  have h1 : stepTime s.val t.val 1 = t.val := by simp [stepTime]
  have el (x) : l.path 1 x = Corner.extend (lm P K) s.val b t.val x := by rw [hl,h1]
  have eg (x) : g.path 1 x = Corner.extend (rm P K) s.val b t.val x := by rw [hg,h1]
  refine ⟨⟨l,g,?_,?_,?_,?_⟩,δ/4,by linarith [J.pos],?_,?_⟩
  · intro x hx
    have a : x ∉ lm P K s.val '' inner k q false K.width δ := by
      rintro ⟨p,hp,rfl⟩
      exact hx (left_geometry P K J.toRoom align s p hp).1
    rw [el]
    unfold Corner.extend
    rw [dite_eq_right a]
  · intro x hx ex
    rw [el]
    by_cases a : x ∈ lm P K s.val '' inner k q false K.width δ
    · obtain ⟨p,hp,rfl⟩ := a
      rw [J.leftStrip.eval b _ p hp]
      exact (left_geometry P K J.toRoom align s p hp).2.2.2 hx ex ⟨_,b.between s t p.2.val⟩
    unfold Corner.extend
    rw [dite_eq_right a]
  · intro y hy
    rw [eg]
    by_cases a : y ∈ rm P K s.val '' inner k q true K.width δ
    · obtain ⟨p,hp,rfl⟩ := a
      rw [J.rightStrip.eval b _ p hp]
      exact (right_geometry P K J.toRoom s p hp).2 hy ⟨_,b.between s t p.2.val⟩
    unfold Corner.extend
    rw [dite_eq_right a]
  · have e (w : Wall k q) : T.cyl (l.path 1 (T.foot j w,1)) = T.disk j (g.path 1 (wall w)) := by
      rw [el,eg]
      exact common J b align t w
    intro x y
    constructor
    · intro h
      obtain ⟨w,rfl,rfl⟩ := (T.glue j _ _).mp h
      exact e w
    intro h
    have mem : g.path 1 y ∈ range wall := by
      obtain ⟨w,_,ew⟩ := (T.glue j _ _).mp h
      exact ⟨w,ew⟩
    have a : y ∈ range wall := by
      rw [eg] at mem
      by_cases z : y ∈ rm P K s.val '' inner k q true K.width δ
      · obtain ⟨p,hp,rfl⟩ := z
        rw [J.rightStrip.eval b _ p hp] at mem
        exact (right_geometry P K J.toRoom s p hp).1.mpr
          ((right_geometry P K J.toRoom ⟨_,b.between s t p.2.val⟩ p hp).1.mp mem)
      unfold Corner.extend at mem
      rwa [dite_eq_right z] at mem
    obtain ⟨w,rfl⟩ := a
    exact (T.glue j _ _).mpr ⟨w,(l.path 1).injective
      (T.cylinder.injective (h.trans (e w).symm)),rfl⟩
  · intro p hp
    rw [el]
    exact J.leftStrip.exact_near b _ p hp
  intro p hp
  rw [eg]
  exact J.rightStrip.exact_near b _ p hp
omit J

variable (P K)
theorem endpoint (align : D.Aligned B) : Rel P K 1 0 := by
  have near (s : I) : ∀ᶠ t : I in 𝓝 s, Rel P K s t := by
    obtain ⟨δ,J⟩ := stage P K align s
    exact step J align
  let U := {s : I | Rel P K 1 s}
  have op : IsClopen U := by
    constructor
    · apply isOpen_compl_iff.mp
      exact isOpen_iff_mem_nhds.mpr fun s hs =>
        (near s).mono fun _ ht h' => hs (Rel.trans h' ht.symm)
    exact isOpen_iff_mem_nhds.mpr fun s hs => (near s).mono fun _ ht => Rel.trans hs ht
  exact (show (0 : I) ∈ U from op.eq_univ ⟨1,(near 1).self_of_nhds⟩ ▸ mem_univ _)

theorem fit_motion (align : D.Aligned B) :
    ∃ (M : Motion P) (a : ℝ), 0 < a ∧
      (∀ (p : LBox k q K.width) (v : LBox k q P.width), p.2.val ∈ square a →
        p.1 = v.1 → p.2.val = v.2.val → M.l.path 1 (cyl P v) = K.left p) ∧
      (∀ (p : RBox k q K.width) (v : RBox k q P.width), p.2.val ∈ square a →
        p.1 = v.1 → p.2.val = v.2.val → M.g.path 1 (dsk P v) = K.right p) := by
  obtain ⟨M,a,ha,l,g⟩ := endpoint P K align
  obtain ⟨r,H⟩ := room P K align
  refine ⟨M,min a r,lt_min ha H.pos,?_,?_⟩
  · intro p v hp e h
    rw [square_iff,lt_min_iff] at hp
    have b := (square_iff _ _).mpr hp.2
    have x : lm P K 1 p = cyl P v := by
      refine (interpolate_one (cyl_product P).1.injective _ _ _ (H.left p b)
        (show p.2.val ∈ leftHalf P.width from ⟨Room.sm P K H b,p.2.property.2⟩)).trans ?_
      exact congrArg (cyl P) (Prod.ext e (Subtype.ext h))
    rw [← x]
    exact (l p ((square_iff _ _).mpr hp.1)).trans
      (interpolate_zero (cyl_product P).1.injective _ _ _)
  intro p v hp e h
  rw [square_iff,lt_min_iff] at hp
  have b := (square_iff _ _).mpr hp.2
  have x : rm P K 1 p = dsk P v := by
    refine (interpolate_one (dsk_product P).1.injective _ _ _ (H.right p b)
      (show p.2.val ∈ quadrant P.width from ⟨Room.sm P K H b,p.2.property.2⟩)).trans ?_
    exact congrArg (dsk P) (Prod.ext e (Subtype.ext h))
  rw [← x]
  exact (g p ((square_iff _ _).mpr hp.1)).trans
    (interpolate_zero (dsk_product P).1.injective _ _ _)

lemma descendPair {L R Z : Type} [TopologicalSpace L] [TopologicalSpace R] [TopologicalSpace Z]
    [CompactSpace L] [CompactSpace R] [T2Space Z]
    (l : L → Z) (r : R → Z) (il : Function.Injective l) (ir : Function.Injective r)
    (cont : Continuous (Sum.elim l r)) (sur : Function.Surjective (Sum.elim l r))
    (a : L ≃ₜ L) (b : R ≃ₜ R)
    (cross : ∀ x y, l x = r y ↔ l (a x) = r (b y)) :
    ∃ e : Z ≃ₜ Z, (∀ x, e (l x) = l (a x)) ∧ (∀ y, e (r y) = r (b y)) := by
  let f := Sum.elim l r
  let g := Sum.elim (l ∘ a) (r ∘ b)
  have cg : Continuous g :=
    ((cont.comp continuous_inl).comp a.continuous).sumElim
      ((cont.comp continuous_inr).comp b.continuous)
  have ker (x y) : f x = f y ↔ g x = g y := by
    cases x <;> cases y
    · exact il.eq_iff.trans (il.comp a.injective).eq_iff.symm
    · exact cross _ _
    · exact eq_comm.trans ((cross _ _).trans eq_comm)
    exact ir.eq_iff.trans (ir.comp b.injective).eq_iff.symm
  obtain ⟨e,ce,he⟩ := Block.descend cont cg sur (fun x y => (ker x y).mp)
  have inj : Function.Injective e := by
    intro x y
    obtain ⟨u,rfl⟩ := sur x
    obtain ⟨v,rfl⟩ := sur y
    rw [he,he]
    exact (ker u v).mpr
  have onto : Function.Surjective e := by
    intro x
    obtain ⟨u,rfl⟩ := sur x
    cases u with
    | inl v => exact ⟨l (a.symm v),(he (.inl _)).trans (congrArg l (a.apply_symm_apply v))⟩
    | inr v => exact ⟨r (b.symm v),(he (.inr _)).trans (congrArg r (b.apply_symm_apply v))⟩
  letI : CompactSpace Z := sur.compactSpace cont
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e ⟨inj,onto⟩) ce,
    fun x => he (.inl x),fun y => he (.inr y)⟩


variable {P} (M : Motion P)
lemma cyl_mem (p : LBox k q P.width) : (cyl P p).1 ∈ E.footprint j := by
  rcases le_total 0 p.2.val.2 with h|h
  · exact Or.inl ((cyl_side P p).mpr h)
  let t : I := ⟨-p.2.val.2,neg_nonneg.mpr h,by
    linarith [(abs_lt.mp p.2.property.1.2).1,P.small,D.small]⟩
  have ht : t.val < P.width := by simpa [t,abs_of_nonpos h] using p.2.property.1.2
  exact Or.inr ⟨_,P.lower p.1 t ht (CollarFit.splitBottom D P.small.le p.2).1 (neg_neg _).symm⟩

lemma Motion.preserves (x : T.N.X × I) :
    x.1 ∈ E.footprint j ↔ (M.l.path 1 x).1 ∈ E.footprint j := by
  have off (v : T.N.X × I) (h : v.1 ∉ E.footprint j) : M.l.path 1 v = v := by
    apply M.off
    rintro ⟨p,rfl⟩
    exact h (cyl_mem p)
  constructor
  · intro h
    by_contra n
    exact n ((M.l.path 1).injective (off _ n) |>.symm ▸ h)
  intro h
  by_contra n
  rw [off _ n] at h
  exact n h

variable [T2Space X]
structure Glued (M : Motion P) where
  e : ShellDomain k q ≃ₜ ShellDomain k q
  left : ∀ z x, (raw P z).val = T.cyl x → x.1 ∈ E.footprint j →
    (raw P (e z)).val = T.cyl (M.l.path 1 x)
  right : ∀ z y, (raw P z).val = T.disk j y → (raw P (e z)).val = T.disk j (M.g.path 1 y)

lemma glue : Nonempty (Glued M) := by
  let U := {x : T.N.X × I | x.1 ∈ E.footprint j}
  letI := T.N.smooth.topologicalManifold.hausdorff
  letI := T.compact
  have cl : IsClosed (E.footprint j) := (isCompact_range (T.framed j).1.continuous).isClosed.union
    (isCompact_range (E.emb j).continuous).isClosed
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (cl.preimage continuous_fst).isCompact
  let l : U → E.block j := fun x => ⟨T.cyl x.val,Or.inl ⟨_,x.property,rfl⟩⟩
  let g : Handle k q → E.block j := fun y => ⟨T.disk j y,Or.inr (mem_range_self y)⟩
  let a : U ≃ₜ U := (M.l.path 1).subtype M.preserves
  have c : Continuous (Sum.elim l g) :=
    ((T.cylinder.continuous.comp continuous_subtype_val).subtype_mk _).sumElim
      ((T.disks j).continuous.subtype_mk _)
  have sur : Function.Surjective (Sum.elim l g) := by
    rintro ⟨x,hx⟩
    rcases hx with ⟨p,hp,rfl⟩|⟨p,rfl⟩
    · exact ⟨.inl ⟨p,hp⟩,rfl⟩
    exact ⟨.inr p,rfl⟩
  obtain ⟨v,vl,vg⟩ := descendPair l g
    (fun _ _ h => Subtype.ext (T.cylinder.injective (congrArg Subtype.val h)))
    (fun _ _ h => (T.disks j).injective (congrArg Subtype.val h)) c sur a (M.g.path 1)
    (by intro x y; simp only [Subtype.ext_iff]; exact M.cross x.val y)
  let e := (raw P).trans (v.trans (raw P).symm)
  have eq (z) : raw P (e z) = v (raw P z) := (raw P).apply_symm_apply _
  refine ⟨⟨e,?_,?_⟩⟩
  · intro z x h hx
    rw [eq,show raw P z = l ⟨x,hx⟩ from Subtype.ext h,vl]
    rfl
  intro z y h
  rw [eq,show raw P z = g y from Subtype.ext h,vg]

variable {M} (J : Glued M)
namespace Glued

def map := CollarFit.included P G ∘ J.e

lemma emb : IsEmbedding (J.map (G := G)) := (CollarFit.included_emb P G).comp J.e.isEmbedding

lemma map_left (z x) (h : (raw P z).val = T.cyl x) (hx : x.1 ∈ E.footprint j) :
    J.map (G := G) z = G.G.map (T.cyl (M.l.path 1 x)) :=
  congrArg G.G.map (J.left z x h hx)

lemma map_right (z y) (h : (raw P z).val = T.disk j y) :
    J.map (G := G) z = G.G.map (T.disk j (M.g.path 1 y)) :=
  congrArg G.G.map (J.right z y h)

lemma left_fix (z x) (h : (raw P z).val = T.cyl x) (hx : x.1 ∈ E.footprint j)
    (e : M.l.path 1 x = x) : J.e z = z :=
  (raw P).injective (Subtype.ext ((J.left z x h hx).trans ((congrArg T.cyl e).trans h.symm)))

lemma right_fix (z y) (h : (raw P z).val = T.disk j y) (hy : y ∈ freeFace k q) : J.e z = z :=
  (raw P).injective (Subtype.ext ((J.right z y h).trans
    ((congrArg (T.disk j) (M.free y hy)).trans h.symm)))

lemma rim_fix (z : Rim k q) : M.l.path 1 (T.foot j (rim z),1) = (T.foot j (rim z),1) := by
  have h := (T.glue j _ _).mpr (show ∃ w, (T.foot j (rim z),(1:I)) =
    (T.foot j w,1) ∧ wall w = wall (rim z) from ⟨_,rfl,rfl⟩)
  have a := (M.cross _ _).mp h
  rw [M.free _ (show wall (rim z) ∈ freeFace k q from z.2.property)] at a
  exact T.cylinder.injective (a.trans h.symm)

lemma cyl_test (x : T.N.X × I) (hx : x.1 ∈ E.footprint j)
    (ne : ∀ z, x ≠ (T.foot j (rim z),1)) :
    matchesAt T.cylPlots (tests A) ((G.G.map ∘ T.cyl) ∘ M.l.path 1) x := by
  have n (z) : M.l.path 1 x ≠ (T.foot j (rim z),1) :=
    fun h => ne z ((M.l.path 1).injective (h.trans (rim_fix (M := M) z).symm))
  intro d s f y h
  exact (M.l.smooth 1 x d s f y h).trans
    (G.cylinder _ ((M.preserves x).mp hx) n d s (M.l.path 1 ∘ f) y (congrArg (M.l.path 1) h))

lemma disk_test (x : Handle k q) (ne : ∀ z, x ≠ wall (rim z)) :
    matchesAt (handlePlots k q) (tests A) ((G.G.map ∘ T.disk j) ∘ M.g.path 1) x := by
  have n (z : Rim k q) : M.g.path 1 x ≠ wall (rim z) :=
    fun h => ne z ((M.g.path 1).injective (h.trans (M.free (wall (rim z)) z.2.property).symm))
  intro d s f y h
  exact (M.g.smooth 1 x d s f y h).trans
    (G.disk _ n d s (M.g.path 1 ∘ f) y (congrArg (M.g.path 1) h))

lemma in_patch (p : LBox k q P.width) :
    ∃ z : ShellDomain k q, (raw P z).val = T.cyl (cyl P p) ∧
      ‖z.val.1‖ < 3/4 ∧ ‖z.val.2‖ < 3/2 := by
  have small : 4*P.width ≤ 1 := by linarith [P.small,D.depth]
  let z := vertexSource small (p.1,il p.2)
  have e : z.val = (((1+p.2.val.1)/2) • p.1.1.val,(1-p.2.val.2) • p.1.2.val) :=
    vertexSource_val small (p.1,il p.2)
  have a := abs_lt.mp p.2.property.1.1
  have b := abs_lt.mp p.2.property.1.2
  refine ⟨z,raw_seam P p.1 (CollarFit.splitBottom D P.small.le p.2).1
    (cyl P p).2 p.2.property.1.2 z ?_,?_⟩
  · rw [e]
    change _ = ((1-(1-p.2.val.1)/2) • p.1.1.val,(1-p.2.val.2) • p.1.2.val)
    rw [show 1-(1-p.2.val.1)/2 = (1+p.2.val.1)/2 by ring]
  rw [e]
  simp only [norm_smul,p.1.1.property,p.1.2.property,mul_one,Real.norm_eq_abs,abs_lt]
  constructor <;> constructor <;> linarith

lemma far (z : ShellDomain k q) (h : 3/4 ≤ ‖z.val.1‖ ∨ 3/2 ≤ ‖z.val.2‖) : J.e z = z := by
  have aux (x) (a : (raw P z).val = T.cyl x) (hx : x.1 ∈ E.footprint j) : J.e z = z := by
    apply J.left_fix z x a hx
    apply M.off
    rintro ⟨p,rfl⟩
    obtain ⟨v,hv,b,c⟩ := in_patch (P := P) p
    have eq := (raw P).injective (Subtype.ext (hv.trans a.symm))
    subst v
    exact h.elim b.not_ge c.not_ge
  rcases cases_shell z with ⟨p,rfl⟩|⟨p,rfl⟩|⟨p,rfl⟩
  · change 3/4 ≤ ‖(1/2:ℝ) • p.1.val‖ ∨ 3/2 ≤ ‖p.2.val‖ at h
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    rcases h with h|h <;> linarith [p.1.property,p.2.property]
  · exact aux _ (raw_outer P p.1 p.2) (Or.inl (mem_range_self _))
  exact aux _ (raw_band P p) (Or.inr (mem_range_self _))

lemma free_fix (z : ShellDomain k q) (hx : ‖z.val.1‖ ≤ 1/2) (hy : ‖z.val.2‖ = 1) :
    J.e z = z := by
  let y : HandleData.Sphere q := ⟨_,hy⟩
  let v : Disk k := ⟨(2:ℝ) • z.val.1,by rw [norm_smul]; norm_num; linarith⟩
  have e : z.val = ((1/2:ℝ) • v.val,y.val) := by
    simp [v,y,smul_smul]
  exact J.right_fix _ _ (raw_free P y v z e) (P.w (y,v)).1.property

lemma top_fix (z : ShellDomain k q) (hx : ‖z.val.1‖ = 1/2) (hy : 1 ≤ ‖z.val.2‖) :
    J.e z = z := by
  have a : z.val.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have b : z.val.2 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  let v : Rim k q := (⟨_,normalizeV_norm a⟩,⟨_,normalizeV_norm b⟩)
  let t : I := ⟨‖z.val.2‖-1,by constructor <;> linarith [z.property.2.1]⟩
  have e : z = ringPoint ((v,t),1) := by
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change _ = (1-(1:ℝ)/2) • normalizeV z.val.1
      rw [show (1:ℝ)-1/2 = ‖z.val.1‖ by linarith,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr a)]
    change _ = (1+(‖z.val.2‖-1)) • normalizeV z.val.2
    rw [show 1+(‖z.val.2‖-1) = ‖z.val.2‖ by ring,normalizeV,smul_inv_smul₀ (norm_ne_zero_iff.mpr b)]
  rw [e]
  apply J.left_fix _ _ (raw_band P ((v,t),1)) (Or.inr (mem_range_self _))
  by_cases h : E.band j (P.a (v,t)) ∈ range (T.foot j)
  · have hz := (E.meet j _).mp h
    have he : P.a (v,t) = ((P.a (v,t)).1,0) := Prod.ext rfl hz
    change M.l.path 1 (E.band j (P.a (v,t)),1) = _
    conv_lhs => rw [he,E.start,rim_fix]
    exact Prod.ext (by rw [← E.start]; exact congrArg (E.band j) he.symm) rfl
  exact M.top _ rfl h


omit [T2Space X] in
lemma test_congr {n : ℕ} {s : Set (SmoothManifolds.Euclidean n)} {x : s} {f g : s → X}
    (e : f =ᶠ[𝓝 x] g) : tests A s f x ↔ tests A s g x := by
  simp only [tests]
  rw [e.eq_of_nhds]
  refine and_congr (continuousAt_congr e) ?_
  exact ⟨fun h b hb m => ambient_congr (h b hb m) (e.fun_comp b.coord),
    fun h b hb m => ambient_congr (h b hb m) (e.symm.fun_comp b.coord)⟩

lemma transport {Y : Type} {Q : Plots Y} {u v : Y → X}
    {z : ShellDomain k q} (hz : z ∉ joining k q)
    (near : ∀ᶠ w in 𝓝 z, ∃ y, CollarFit.included P G w = u y ∧ J.map (G := G) w = v y ∧
      matchesAt Q (tests A) u y ∧ matchesAt Q (tests A) v y) :
    matchesAt (shellPlots k q) (tests A) (J.map (G := G)) z := by
  intro n s f x hx
  have ne : (‖(f x).val.1‖,‖(f x).val.2‖) ≠ ((1:ℝ)/2,1) := by
    rw [hx]
    intro e
    exact hz ⟨(Prod.mk.inj e).1,(Prod.mk.inj e).2.le⟩
  by_cases c : ContinuousAt f x
  · simp only [shellPlots,ite_eq_right ne,and_iff_right c]
    refine (away_wall P G z hz n s f x hx).trans ?_
    have ev := (show Tendsto f (𝓝 x) (𝓝 z) by rw [← hx]; exact c).eventually near
    letI : Nonempty Y := ⟨ev.self_of_nhds.choose⟩
    let g : s → Y := fun t => if h : ∃ y, CollarFit.included P G (f t) = u y ∧
        J.map (G := G) (f t) = v y ∧ matchesAt Q (tests A) u y ∧ matchesAt Q (tests A) v y
      then h.choose else Classical.arbitrary Y
    have h : ∀ᶠ t in 𝓝 x, CollarFit.included P G (f t) = u (g t) ∧
        J.map (G := G) (f t) = v (g t) ∧ matchesAt Q (tests A) u (g t) ∧ matchesAt Q (tests A) v (g t) := by
      filter_upwards [ev] with t ht
      unfold g
      rw [dite_eq_left ht]
      exact ht.choose_spec
    have a : CollarFit.included P G ∘ f =ᶠ[𝓝 x] u ∘ g := h.mono fun _ e => e.1
    have b : J.map (G := G) ∘ f =ᶠ[𝓝 x] v ∘ g := h.mono fun _ e => e.2.1
    obtain ⟨i,j⟩ := h.self_of_nhds.2.2
    exact (test_congr a).trans (((i n s g x rfl).symm.trans (j n s g x rfl)).trans
      (test_congr b).symm)
  exact iff_of_false (fun a => c a.1) (fun a => c (J.emb.continuousAt_iff.mpr a.1))

lemma on_both (z : ShellDomain k q) (p y) (a : (raw P z).val = T.cyl p)
    (b : (raw P z).val = T.disk j y) : z ∈ joining k q := by
  obtain ⟨w,_,rfl⟩ := (T.glue j p y).mp (a.symm.trans b)
  have eq : z = innerPoint (wall w) := (raw P).injective (Subtype.ext (by
    rw [b,innerPoint,raw_inner,disk_wall]))
  rw [eq]
  refine ⟨?_,w.2.property⟩
  change ‖(1/2:ℝ) • w.1.val‖ = _
  rw [norm_smul,w.1.property,mul_one,Real.norm_of_nonneg (by norm_num)]

lemma away (z : ShellDomain k q) (hz : z ∉ joining k q) :
    matchesAt (shellPlots k q) (tests A) (J.map (G := G)) z := by
  let L := T.cyl '' {p | p.1 ∈ E.footprint j}
  let R := range (T.disk j)
  have c := (continuous_subtype_val.comp (raw P).continuous).continuousAt (x := z)
  by_cases h : (raw P z).val ∈ R
  · obtain ⟨y,ey⟩ := h
    have a : (raw P z).val ∉ L := by
      rintro ⟨p,_,ep⟩
      exact hz (on_both z p y ep.symm ey.symm)
    letI := T.N.smooth.topologicalManifold.hausdorff
    letI := T.compact
    have cl : IsClosed (E.footprint j) := (isCompact_range (T.framed j).1.continuous).isClosed.union
      (isCompact_range (E.emb j).continuous).isClosed
    have closed : IsClosed L := ((cl.preimage continuous_fst).isCompact.image T.cylinder.continuous).isClosed
    apply J.transport (Q := handlePlots k q) (u := G.G.map ∘ T.disk j)
      (v := (G.G.map ∘ T.disk j) ∘ M.g.path 1) hz
    filter_upwards [c.preimage_mem_nhds (closed.isOpen_compl.mem_nhds a)] with w hw
    obtain ⟨u,eu⟩ := (raw P w).property.resolve_left hw
    have ne (v) : u ≠ wall (rim v) := by
      intro e
      subst u
      exact hw ⟨_,Or.inl (mem_range_self _),((T.glue j _ _).mpr ⟨rim v,rfl,rfl⟩).trans eu⟩
    exact ⟨u,congrArg G.G.map eu.symm,J.map_right _ _ eu.symm,G.disk _ ne,disk_test _ ne⟩
  apply J.transport (Q := T.cylPlots) (u := G.G.map ∘ T.cyl)
    (v := (G.G.map ∘ T.cyl) ∘ M.l.path 1) hz
  have closed : IsClosed R := (isCompact_range (T.disks j).continuous).isClosed
  filter_upwards [c.preimage_mem_nhds (closed.isOpen_compl.mem_nhds h)] with w hw
  obtain ⟨u,hu,eu⟩ := (raw P w).property.resolve_right hw
  have ne (v) : u ≠ (T.foot j (rim v),1) := by
    intro e
    subst u
    exact hw ⟨_,((T.glue j _ _).mpr ⟨rim v,rfl,rfl⟩).symm.trans eu⟩
  exact ⟨u,congrArg G.G.map eu.symm,J.map_left _ _ eu.symm hu,G.cylinder _ hu ne,cyl_test _ hu ne⟩

lemma half_patch {Z : Type} [TopologicalSpace Z] {H : Set (ShellDomain k q)}
    (b : Z → ShellDomain k q) (eb : IsEmbedding b) (hb : ∀ v, b v ∈ H)
    (p : H) (op : ∀ᶠ w : H in 𝓝 p, w.val ∈ range b)
    (test : ∀ v, b v = p.val →
      matchesAt (ambient (Subtype.val ∘ b)) (tests A) (J.map (G := G) ∘ b) v) :
    matchesAt (ambient (fun u : H => u.val.val)) (tests A) (J.map (G := G) ∘ Subtype.val) p := by
  let i : Z → H := fun v => ⟨b v,hb v⟩
  have ei : IsEmbedding i := .of_comp (eb.continuous.subtype_mk _) continuous_subtype_val eb
  have rng : range i ∈ 𝓝 p := by
    filter_upwards [op] with w hw
    obtain ⟨v,hv⟩ := hw
    exact ⟨v,Subtype.ext hv⟩
  obtain ⟨v,rfl⟩ := mem_of_mem_nhds rng
  refine throughPatch (P := ambient (Subtype.val ∘ b)) ei (fun _ _ _ _ _ _ => Iff.rfl)
    (J.emb.comp IsEmbedding.subtypeVal) ?_ ?_ v rng (test v rfl)
  · intro n s f g x e
    exact ⟨fun h => ambient_congr h (e.fun_comp _),fun h => ambient_congr h (e.symm.fun_comp _)⟩
  exact fun _ _ _ _ h => ambient_cont (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) h

lemma inside_test {U : Set (ShellDomain k q)}
    (hu : U ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1}) :
    sectorSide (tests A) (J.map (G := G)) U {z | ‖z.val.1‖ ≤ 1/2} := by
  intro p hp
  have h : ‖p.val.val.2‖ < 1 := (hu hp).2
  have eb : IsEmbedding (innerPoint (k := k) (q := q)) :=
    ((show Continuous (@innerPoint k q) by unfold innerPoint central innerDisk; fun_prop
      ).isClosedEmbedding (central_inj.comp inner_inj)).isEmbedding
  refine J.half_patch innerPoint eb ?_ p ?_ ?_
  · intro v
    change ‖(1/2:ℝ) • v.1.val‖ ≤ 1/2
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [v.1.property]
  · filter_upwards [((isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).snd.norm
      continuous_const).mem_nhds h)] with w hw
    change ‖w.val.val.2‖ < 1 at hw
    have hw' : ‖w.val.val.1‖ ≤ 1/2 := w.property
    refine ⟨(⟨(2:ℝ) • w.val.val.1,by rw [norm_smul]; norm_num; linarith⟩,
      ⟨w.val.val.2,hw.le⟩),Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1/2:ℝ) • (2:ℝ) • w.val.val.1 = _
    rw [smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul]
  intro v hv
  have ne (z : Rim k q) : diskChange P v ≠ wall (rim z) := by
    intro e
    have eq := (diskChange P).injective (e.trans (disk_wall P (rim z)).symm)
    rw [← hv,eq] at h
    exact h.ne z.2.property
  have eq : J.map (G := G) ∘ innerPoint =
      ((G.G.map ∘ T.disk j) ∘ M.g.path 1) ∘ diskChange P :=
    funext fun y => J.map_right _ _ (raw_inner P y)
  rw [eq]
  intro n s f x hx
  exact (disk_plot P f).trans (disk_test (M := M) (G := G) _ ne n s (diskChange P ∘ f) x
    (congrArg (diskChange P) hx))

lemma outside_test {U : Set (ShellDomain k q)}
    (hu : U ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1}) :
    sectorSide (tests A) (J.map (G := G)) U {z | 1/2 ≤ ‖z.val.1‖} := by
  intro p hp
  have h : ‖p.val.val.2‖ < 1 := (hu hp).2
  have eb : IsEmbedding (outerPoint (k := k) (q := q)) :=
    ((show Continuous (@outerPoint k q) by unfold outerPoint central outerDisk; fun_prop
      ).isClosedEmbedding (central_inj.comp outer_inj)).isEmbedding
  refine J.half_patch outerPoint eb ?_ p ?_ ?_
  · intro v
    change 1/2 ≤ ‖(outerDisk v).1.val‖
    rw [outer_norm]
    linarith [v.2.property.2]
  · filter_upwards [((isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).snd.norm
      continuous_const).mem_nhds h)] with w hw
    change ‖w.val.val.2‖ < 1 at hw
    have hw' : 1/2 ≤ ‖w.val.val.1‖ := w.property
    have nz : w.val.val.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let t : I := ⟨2*(1-‖w.val.val.1‖),by constructor <;> linarith [w.val.property.1]⟩
    refine ⟨((⟨_,normalizeV_norm nz⟩,⟨w.val.val.2,hw.le⟩),t),Subtype.ext (Prod.ext ?_ rfl)⟩
    change (1-t.val/2) • normalizeV w.val.val.1 = _
    rw [show 1-t.val/2 = ‖w.val.val.1‖ by unfold t; dsimp; ring,normalizeV,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr nz)]
  intro v hv
  let g : Wall k q × I → T.N.X × I := fun p => (T.foot j p.1,p.2)
  have ne (z : Rim k q) : g v ≠ (T.foot j (rim z),1) := by
    intro e
    have eq : v.1 = rim z := (T.framed j).1.injective (congrArg Prod.fst e)
    rw [← hv] at h
    change ‖v.1.2.val‖ < 1 at h
    rw [eq] at h
    exact h.ne z.2.property
  have eq : J.map (G := G) ∘ outerPoint =
      ((G.G.map ∘ T.cyl) ∘ M.l.path 1) ∘ g :=
    funext fun y => J.map_left _ _ (raw_outer P y.1 y.2) (Or.inl (mem_range_self _))
  rw [eq]
  intro n s f x hx
  exact (outer_plot (T := T) (j := j) f).trans
    (cyl_test (M := M) (G := G) (g v) (Or.inl (mem_range_self _)) ne n s (g ∘ f) x (congrArg g hx))

lemma fitted {a : ℝ} (sm : a ≤ P.width)
    (l : ∀ (p : LBox k q K.width) (v : LBox k q P.width), p.2.val ∈ square a →
        p.1 = v.1 → p.2.val = v.2.val → M.l.path 1 (cyl P v) = K.left p)
    (g : ∀ (p : RBox k q K.width) (v : RBox k q P.width), p.2.val ∈ square a →
        p.1 = v.1 → p.2.val = v.2.val → M.g.path 1 (dsk P v) = K.right p)
    (u : Rim k q × angle K.width) (hu : u.2.val ∈ square a) :
    J.map (G := G) (vertexSource K.small u) = K.target u := by
  have sub : u.2.val ∈ square P.width := (square_iff _ _).mpr (((square_iff _ _).mp hu).trans_le sm)
  rcases splitAngle u with ⟨p,rfl⟩|⟨p,rfl⟩
  · let v : LBox k q P.width := (p.1,⟨p.2.val,sub,p.2.property.2⟩)
    let z := vertexSource K.small (p.1,il p.2)
    have h : (raw P z).val = T.cyl (cyl P v) := by
      apply raw_seam P p.1 (CollarFit.splitBottom D P.small.le v.2).1 (cyl P v).2 sub.2
      rw [show z = vertexSource K.small (p.1,il p.2) from rfl,vertexSource_val]
      change (((1+p.2.val.1)/2) • p.1.1.val,(1-p.2.val.2) • p.1.2.val) =
        ((1-(1-p.2.val.1)/2) • p.1.1.val,(1-p.2.val.2) • p.1.2.val)
      rw [show 1-(1-p.2.val.1)/2 = (1+p.2.val.1)/2 by ring]
    exact (J.map_left z _ h (cyl_mem v)).trans
      ((congrArg (G.G.map ∘ T.cyl) (l p v hu rfl rfl)).trans (K.cyl p _ rfl rfl))
  let v : RBox k q P.width := (p.1,⟨p.2.val,sub,p.2.property.2⟩)
  let z := vertexSource K.small (p.1,ir p.2)
  have h : (raw P z).val = T.disk j (dsk P v) := by
    have e : z = innerPoint (Surgery.TraceCharts.right (P.small.trans D.small) v) := by
      apply Subtype.ext
      unfold z
      rw [vertexSource_val]
      refine Prod.ext ?_ rfl
      change ((1+p.2.val.1)/2) • p.1.1.val = (1/2:ℝ) • (1- -p.2.val.1) • p.1.1.val
      rw [smul_smul,show (1/2:ℝ)*(1- -p.2.val.1) = (1+p.2.val.1)/2 by ring]
    rw [e]
    exact raw_inner P _
  exact (J.map_right z _ h).trans
    ((congrArg (G.G.map ∘ T.disk j) (g p v hu rfl rfl)).trans (K.disk p _ rfl rfl))

lemma compact_wall {a : ℝ} (ha : 0 < a)
    (fit : ∀ u : Rim k q × angle K.width, u.2.val ∈ square a →
      J.map (G := G) (vertexSource K.small u) = K.target u) :
    ∃ U : Set (ShellDomain k q), IsCompact U ∧
      U ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1} ∧
      ∀ z ∉ U, matchesAt (shellPlots k q) (tests A) (J.map (G := G)) z := by
  letI : CompactSpace (ShellDomain k q) := Block.coord_sur.compactSpace Block.coord_cont
  let O := {u : Rim k q × angle K.width | u.2.val ∈ square a}
  have o : IsOpen O := by
    have op : IsOpen (square a) := (isOpen_lt continuous_fst.abs continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
    exact op.preimage (continuous_subtype_val.comp continuous_snd)
  have cl : IsClosed (joining k q) :=
    (isClosed_eq continuous_subtype_val.fst.norm continuous_const).inter
      (isClosed_le continuous_subtype_val.snd.norm continuous_const)
  refine ⟨joining k q \ vertexSource K.small '' O,
    (cl.sdiff ((vertexSource_open K.small).isOpenMap _ o)).isCompact,?_,?_⟩
  · rintro z ⟨⟨hx,hy⟩,out⟩
    refine ⟨hx,lt_of_le_of_ne hy ?_⟩
    intro eq
    have nz : z.val.1 ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let v : Rim k q := (⟨_,normalizeV_norm nz⟩,⟨_,eq⟩)
    let u : angle K.width := ⟨0,by simp [square,K.pos],Or.inl le_rfl⟩
    apply out
    refine ⟨(v,u),show (0:Plane) ∈ square a by simp [square,ha],Subtype.ext ?_⟩
    rw [vertexSource_val]
    change (((1+(0:ℝ))/2) • normalizeV z.val.1,(1-(0:ℝ)) • z.val.2) = z.val
    have res : (1/2:ℝ) • normalizeV z.val.1 = z.val.1 := by
      simpa only [hx] using (show ‖z.val.1‖ • normalizeV z.val.1 = z.val.1 from
        smul_inv_smul₀ (norm_ne_zero_iff.mpr nz) _)
    rw [add_zero,res,sub_zero,one_smul]
  intro z hz
  by_cases h : z ∈ joining k q
  · have mem : z ∈ vertexSource K.small '' O := by_contra fun n => hz ⟨h,n⟩
    obtain ⟨u,hu,rfl⟩ := mem
    exact K.test_of_fit J.emb ((o.eventually_mem hu).mono fun v hv => fit v hv)
  exact J.away z h

lemma retain_side {H U : Set (ShellDomain k q)}
    (hu : U ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1})
    (L : CollarFit.LowerChange P G)
    (test : sectorSide (tests A) (J.map (G := G)) U H) :
    sectorSide (tests A) (J.map (G := G) ∘ L.e) U H := by
  intro p hp n s f x hx
  refine (test p hp n s f x hx).trans ?_
  have emb : IsEmbedding (J.map (G := G) ∘ Subtype.val (p := fun z => z ∈ H)) :=
    J.emb.comp IsEmbedding.subtypeVal
  have emb' : IsEmbedding ((J.map (G := G) ∘ L.e) ∘ Subtype.val (p := fun z => z ∈ H)) :=
    (J.emb.comp L.e.isEmbedding).comp IsEmbedding.subtypeVal
  by_cases c : ContinuousAt f x
  · have h : ‖(f x).val.val.1‖ < 3/4 := by rw [hx]; linarith [(hu hp).1]
    apply test_congr
    filter_upwards [c.preimage_mem_nhds
      ((isOpen_lt (continuous_subtype_val.comp continuous_subtype_val).fst.norm
        continuous_const).mem_nhds h)] with w hw
    change ‖(f w).val.val.1‖ < 3/4 at hw
    exact congrArg (J.map (G := G)) (L.fix _ (Or.inl (Or.inl hw.le))).symm
  exact iff_of_false (fun h => c (emb.continuousAt_iff.mpr h.1))
    (fun h => c (emb'.continuousAt_iff.mpr h.1))

open CollarFit

lemma assemble {U : Set (ShellDomain k q)} (compact : IsCompact U)
    (hu : U ⊆ {z | ‖z.val.1‖ = 1/2 ∧ ‖z.val.2‖ < 1})
    (smooth : ∀ z ∉ U, matchesAt (shellPlots k q) (tests A) (J.map (G := G)) z) :
    Nonempty (SectorChart C E j D B P) := by
  let V : WallChange P G Uᶜ :=
    ⟨J.e,smooth,fun z h => J.far z (Or.inl h),J.free_fix,J.top_fix,fun z h => J.far z (Or.inr h)⟩
  have sub : (Uᶜ)ᶜ ⊆ protectedSet k q := by
    rw [compl_compl]
    intro z hz
    exact Or.inl (Or.inl (show ‖z.val.1‖ ≤ 3/4 by linarith [(hu hz).1]))
  obtain ⟨L⟩ := lower_change P G
  obtain ⟨R,e⟩ := combine_with P G sub V L
  refine ⟨⟨R.Y,U,compact,hu,R.smooth,?_,?_,R.foot,R.free,R.width,R.pos,R.small,R.band,R.base⟩⟩
  · rw [e]
    exact J.retain_side hu L (J.inside_test hu)
  rw [e]
  exact J.retain_side hu L (J.outside_test hu)

end Glued

variable (P)
theorem fit (align : D.Aligned B) (G : Adjustment C E j) :
    Nonempty (SectorChart C E j D B P) := by
  obtain ⟨K⟩ := comparison G B
  obtain ⟨M,a,ha,l,g⟩ := fit_motion P K align
  obtain ⟨J⟩ := glue M
  have sub (u : Plane) (h : u ∈ square (min a P.width)) : u ∈ square a :=
    (square_iff _ _).mpr (((square_iff _ _).mp h).trans_le (min_le_left _ _))
  have f := J.fitted K (min_le_right a P.width)
    (fun p v h => l p v (sub _ h)) (fun p v h => g p v (sub _ h))
  obtain ⟨U,hU,hu,smooth⟩ := J.compact_wall K (lt_min ha P.pos) f
  exact J.assemble hU hu smooth

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles.Sectors

namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology Set SmoothManifolds.CornerData

theorem sector_fit {X : Type} [TopologicalSpace X] [CompactSpace X] {d : ℕ}
    {W : CornerManifold (d+1) X} {L U S : Set X} {c : ℕ → ℕ}
    (p : Sided W L U S c) (hp : SmoothSided p)
    (i : Fin (d+2)) (_hi : 0 < i.val) (_hm : 0 < c i.val) (_hq : 0 < d+1-i.val)
    (C : AttachmentCharts (p.trace i)) (E : (p.trace i).Enlargement)
    (sub : ∀ j, E.footprint j ⊆ C.tube j)
    (norm : ∀ j, Original.NormalizedPlane C E j)
    (j : Fin (c i.val)) (D : RimPlane.Coordinates C) (B : RimPlane.Upper C j D.radius)
    (align : D.Aligned B) (_inside : range (D.incoming j).map ⊆ interior (E.footprint j))
    (P : Parameters C E j D B) : Nonempty (SectorChart C E j D B P) := by
  letI := W.hausdorff
  obtain ⟨G⟩ := Initial.adjustment W (hp.1.2.2.2 i).1 (sub j) (norm j)
  exact Sectors.fit P align G

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
