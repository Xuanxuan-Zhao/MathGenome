import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SDualModelTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SQuadraticTrace
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_1
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DCollar
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C6_3
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.Factor
open SmoothManifolds MorseData HandleData SurgeryData DualData MorseFilter
  Set Topology Filter
open private reg endRegular reflectCritical build from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMorseFilter
open private boundaryCases from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C3_6
open private index_sum from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_2

universe u
variable {d k q : ℕ} {A B : Closed.{u} d} {C : Cobordism A B}
  {J : Collared C} {f : C.W.X → ℝ}

set_option maxHeartbeats 800000

lemma flip_twice {X : Type u} (g : X → ℝ) : flipHeight (flipHeight g) = g :=
  funext fun _ => sub_sub_cancel _ _

section Reflection
variable {n : ℕ} {α : ModelKind} {X : Type u} [TopologicalSpace X]
  {S : Manifold n α X} {g : X → ℝ} {p : X}

lemma critical_flip : IsCritical S (flipHeight g) p ↔ IsCritical S g p := by
  refine ⟨fun h => ?_,fun h => reflectCritical h⟩
  have e : IsCritical S (flipHeight (flipHeight g)) p := reflectCritical h
  rwa [flip_twice] at e

lemma hessian_flip {c : ModelChart n α X} {G : Euclidean n → ℝ}
    {H : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ}
    (h : HasHessianIn S g p c G H) :
    HasHessianIn S (flipHeight g) p c (flipHeight G) (-H) := by
  obtain ⟨⟨⟨hc,hp,U,ho,hu,hG,he⟩,hz⟩,rfl⟩ := h
  have e : fderiv ℝ (flipHeight G) = -fderiv ℝ G := by
    funext x
    unfold flipHeight
    rw [fderiv_const_sub]
    rfl
  refine ⟨⟨⟨hc,hp,U,ho,hu,contDiffOn_const.sub hG,?_⟩,?_⟩,?_⟩
  · exact he.mono fun _ hy => congrArg (fun v : ℝ => 1-v) hy
  · rw [e,Pi.neg_apply,hz,neg_zero]
  · rw [chartHessian,chartHessian,e,fderiv_neg]

lemma morse_flip (h : IsMorse S g) : IsMorse S (flipHeight g) := by
  constructor
  · intro x
    exact ScalarContDiffAt.add (ScalarContDiffAt.const _ _ 1 _) (ScalarContDiffAt.neg (h.1 x))
  · intro x hx
    obtain ⟨c,G,H,hh,hn⟩ := h.2 x (critical_flip.mp hx)
    refine ⟨_,_,_,hessian_flip hh,fun v hv => hn v (fun w => ?_)⟩
    simpa using hv w

lemma index_flip (hm : IsMorse S g) (hi : HasIndex S g p k) (dim : k + q = n) :
    HasIndex S (flipHeight g) p q := by
  obtain ⟨c,G,H,h,hk⟩ := hi
  obtain ⟨c',G',_,⟨h',rfl⟩,hn⟩ := hm.2 p ⟨c,G,h.1⟩
  have ns : IsNonsingular H := by
    rw [h.2]
    exact (Hessian.change S g p c c' G G' h' h.1.1).2.2.2.mpr hn
  have sum := index_sum H (Hessian.symmetric S g p c G H h) ns
  exact ⟨_,_,_,hessian_flip h,by omega⟩
end Reflection

lemma reverseRelative (h : Relative J f) :
    Relative (C := turn C) ⟨J.right,J.left⟩ (flipHeight f) := by
  obtain ⟨hm,⟨fin,inj⟩,bounds,left,right⟩ := h
  refine ⟨morse_flip hm,⟨fin.subset (fun x hx => critical_flip.mp hx),?_⟩,?_,right,?_⟩
  · exact fun x hx y hy e => inj (critical_flip.mp hx) (critical_flip.mp hy)
      (sub_right_injective e)
  · intro x
    exact ⟨sub_nonneg.mpr (bounds x).2,sub_le_self _ (bounds x).1⟩
  · change EndFormula J.left (flipHeight (flipHeight f))
    rw [flip_twice]
    exact left

lemma ends (h : Relative J f) (x : C.W.X) (hx : x ∈ boundary C.W.smooth) :
    f x = 0 ∧ x ∈ range C.incoming.map ∨ f x = 1 ∧ x ∈ range C.outgoing.map := by
  rcases boundaryCases C x hx with e|e
  · exact .inl ⟨show x ∈ level f 0 from h.2.2.2.1.1.symm.subset e,e⟩
  · have he : 1 - f x = 0 := h.2.2.2.2.1.symm.subset e
    exact .inr ⟨(sub_eq_zero.mp he).symm,e⟩

lemma endCondition (h : Relative J f) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    RegularSlab.EndCondition C f a b := by
  intro x hx hx'
  rcases ends h x hx' with ⟨e,y,rfl⟩|⟨e,y,rfl⟩
  · have ea := le_antisymm (hx.1.trans e.le) ha
    refine .inl ⟨e.trans ea.symm,y,J.left,rfl,?_⟩
    obtain ⟨r,hr,eq⟩ := h.2.2.2.1.2
    rw [ea]
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt
      (Iio_mem_nhds (show (0:ℝ) < r from hr))] with z hz
    exact (eq z hz).trans (zero_add _).symm
  · have eb := le_antisymm hb (e.ge.trans hx.2)
    refine .inr ⟨e.trans eb.symm,y,J.right,rfl,?_⟩
    obtain ⟨r,hr,eq⟩ := h.2.2.2.2.2
    rw [eb]
    filter_upwards [(continuous_subtype_val.comp continuous_snd).continuousAt
      (Iio_mem_nhds (show (0:ℝ) < r from hr))] with z hz
    exact (sub_sub_cancel 1 _).symm.trans (congrArg (fun t => 1-t) (eq z hz))

lemma regularPiece (h : Relative J f) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (lt : a < b) (free : ∀ x ∈ slab f a b, ¬ IsCritical C.W.smooth f x) :
    Chain C.W f a b [] [] := by
  let := C.compact
  exact .product lt free (RegularSlab.cobordism C f a b (endCondition h ha hb) lt h.1.1
    (isClosed_Icc.preimage (HandleBlock.scalarCont h.1.1)).isCompact free).1

open SmoothHandle

lemma noInteriorMax {p : C.W.X} (hf : IsSmoothReal C.W.smooth f)
    (hb : p ∉ boundary C.W.smooth) (hn : ¬ IsCritical C.W.smooth f p)
    (hm : ∀ᶠ x in 𝓝 p, f x ≤ f p) : False := by
  obtain ⟨c,g,hg⟩ := HandleBlock.extension hf p
  refine hn ⟨c,g,hg,IsLocalMax.fderiv_eq_zero ?_⟩
  let e := InteriorInverse.ambientChart c
  have hp : p ∈ e.source := by
    refine ⟨hg.2.1,?_⟩
    by_contra h
    exact hb ((intrinsicBoundary_iff_chart C.W.smooth c hg.1 _ hg.2.1).mpr
      ((mem_modelFace_iff_not_mem_interior _).mpr h))
  obtain ⟨_,_,_,_,_,_,he⟩ := hg
  have t : Tendsto e.symm (𝓝 (e p)) (𝓝 p) := by
    simpa only [e.left_inv hp] using (e.symm.continuousAt (e.map_source hp)).tendsto
  change ∀ᶠ y in 𝓝 (e p), g y ≤ g (e p)
  filter_upwards [t.eventually he,t.eventually hm,e.open_target.eventually_mem
    (e.map_source hp)] with y hy le mem
  change g (e (e.symm y)) = f (e.symm y) at hy
  rw [e.right_inv mem] at hy
  exact hy.le.trans (le.trans he.eq_of_nhds.ge)

lemma bandDomain (h : Relative J f) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (lo : ∀ x, f x = a → ¬ IsCritical C.W.smooth f x)
    (hi : ∀ x, f x = b → ¬ IsCritical C.W.smooth f x) :
    ∃ D : Domain C.W.smooth (slab f a b),
      ∀ x, x ∈ boundary D.body.smooth ↔ f (D.i x) = a ∨ f (D.i x) = b := by
  have hf := HandleBlock.scalarCont h.1.1
  have cl : IsClosed (slab f a b) := isClosed_Icc.preimage hf
  have away (x) (hx : x ∈ slab f a b) : x ∉ boundary C.W.smooth := by
    intro e
    rcases ends h x e with r|r
    · exact (ha.trans_le hx.1).ne r.1.symm
    · exact (hx.2.trans_lt hb).ne r.1
  have edge (x) : x ∈ frontier (slab f a b) ↔ f x = a ∨ f x = b := by
    rw [frontier,cl.closure_eq]
    constructor
    · rintro ⟨hx,nh⟩
      by_contra! bad
      exact nh (mem_interior_iff_mem_nhds.mpr (mem_of_superset
        (hf.continuousAt (Ioo_mem_nhds (lt_of_le_of_ne hx.1 bad.1.symm)
          (lt_of_le_of_ne hx.2 bad.2))) fun y hy =>
            (show f y ∈ Ioo a b from hy).imp le_of_lt le_of_lt))
    · intro hx
      have hx' : x ∈ slab f a b := by
        change f x ∈ Icc a b
        rcases hx with e|e <;> rw [e] <;> simp [hab.le]
      refine ⟨hx',fun m => ?_⟩
      have ev := mem_interior_iff_mem_nhds.mp m
      rcases hx with e|e
      · apply noInteriorMax (C := C) (morse_flip h.1).1 (away x hx')
          (mt critical_flip.mp (lo x e))
        filter_upwards [ev] with y hy
        exact sub_le_sub_left (e.le.trans hy.1) _
      · apply noInteriorMax (C := C) h.1.1 (away x hx') (hi x e)
        filter_upwards [ev] with y hy
        exact hy.2.trans e.ge
  have ex : Nonempty (Domain C.W.smooth (slab f a b)) := by
    apply Domains.domain cl.frontier_subset
    intro x hx
    refine ⟨away x (cl.frontier_subset hx),?_⟩
    rcases (edge x).mp hx with e|e
    · apply Domains.height (morse_flip h.1).1 (mt critical_flip.mp (lo x e))
        (congrArg (fun t => 1-t) e)
      filter_upwards [hf.continuousAt (gt_mem_nhds (e.trans_lt hab))] with y hy
      change a ≤ f y ∧ f y ≤ b ↔ 1 - f y ≤ 1 - a
      rw [and_iff_left (show f y < b from hy).le,sub_le_sub_iff_left]
    · apply Domains.height h.1.1 (hi x e) e
      filter_upwards [hf.continuousAt (lt_mem_nhds (hab.trans_eq e.symm))] with y hy
      exact and_iff_right (show a < f y from hy).le
  obtain ⟨D⟩ := ex
  refine ⟨D,fun x => ?_⟩
  rw [Tube.faceMem,← edge]
  exact or_iff_right (fun h' => away _ h'.1 h'.2)

lemma cutFace (W : Body.{u} (d+1)) [CompactSpace W.X]
    (V : Set (boundary W.smooth)) (hv : IsClopen V) :
    ∃ (L : Closed.{u} d) (F : Face W L), range F.incl = V := by
  obtain ⟨T,hT⟩ := BoundaryRegularLevels.natural_boundary_exists W.smooth
  obtain ⟨E⟩ := Field.inducedExists (S := T) hv.isOpen
    (by rw [show boundary T = ∅ from intrinsicBoundary_euclidean T]; simp)
  let : CompactSpace (boundary W.smooth) :=
    isCompact_iff_compactSpace.mp (isClosed_intrinsicBoundary W.smooth).isCompact
  let L : Closed.{u} d := ⟨⟨V,.euclidean,E.E⟩,isCompact_iff_compactSpace.mp
    hv.isClosed.isCompact,intrinsicBoundary_euclidean E.E⟩
  let Y : Body.{u} d := ⟨boundary W.smooth,.euclidean,T⟩
  have emb := Decomposition.plotEmbedding (X := L.toBody) (Y := Y)
    IsEmbedding.subtypeVal E.plots
  exact ⟨L,⟨Subtype.val,T,hT,emb,by rwa [Subtype.range_val]⟩,Subtype.range_val⟩

lemma placeBand (h : Relative J f) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (lo : ∀ x, f x = a → ¬ IsCritical C.W.smooth f x)
    (hi : ∀ x, f x = b → ¬ IsCritical C.W.smooth f x) :
    ∃ (L M : Closed.{u} d) (D : Cobordism L M),
      Nonempty (Placement C.W f a b D) ∧ Nonempty (Collared D) := by
  obtain ⟨R,edge⟩ := bandDomain h ha hab hb lo hi
  let := C.compact
  let : CompactSpace R.body.X := isCompact_univ_iff.mp (R.emb.isCompact_iff.mpr (by
    rw [image_univ,R.image]
    exact (isClosed_Icc.preimage (HandleBlock.scalarCont h.1.1)).isCompact))
  let g := f ∘ R.i ∘ (Subtype.val : boundary R.body.smooth → _)
  have cg : Continuous g := (HandleBlock.scalarCont h.1.1).comp
    (R.emb.continuous.comp continuous_subtype_val)
  let V := level g a
  have other : Vᶜ = level g b := by
    ext x
    change g x ≠ a ↔ g x = b
    exact ⟨fun hn => ((edge _).mp x.property).resolve_left hn,
      fun e he => hab.ne (he.symm.trans e)⟩
  have cl : IsClopen V := ⟨isClosed_eq cg continuous_const,
    isClosed_compl_iff.mp (by rw [other]; exact isClosed_eq cg continuous_const)⟩
  obtain ⟨L,F,hF⟩ := cutFace R.body V cl
  obtain ⟨M,G,hG⟩ := cutFace R.body Vᶜ cl.compl
  let D : Cobordism L M := ⟨R.body,inferInstance,F,G,
    by rw [hF,hG]; exact disjoint_compl_right,
    by rw [hF,hG,union_compl_self]⟩
  have face {N : Closed.{u} d} (E : Face R.body N) (t : ℝ) (ht : t = a ∨ t = b)
      (he : range E.incl = level g t) : range (R.i ∘ E.map) = level f t := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact he.subset (mem_range_self y)
    · intro (hx : f x = t)
      have mem : x ∈ slab f a b := by
        change f x ∈ Icc a b
        rw [hx]
        rcases ht with rfl|rfl <;> simp [hab.le]
      obtain ⟨y,rfl⟩ := R.image.symm.subset mem
      have by' := (edge y).mpr (ht.imp (hx.trans ·) (hx.trans ·))
      obtain ⟨z,hz⟩ := he.symm.subset (show (⟨y,by'⟩ : boundary R.body.smooth) ∈ level g t from hx)
      exact ⟨z,congrArg R.i (congrArg Subtype.val hz)⟩
  obtain ⟨left,right,_⟩ := DCollar.disjoint D.incoming D.outgoing D.separate
  exact ⟨L,M,D,⟨⟨R.i,R.emb,R.induced,R.image,face F a (.inl rfl) hF,
    face G b (.inr rfl) (hG.trans other)⟩⟩,⟨⟨left,right⟩⟩⟩

/-- Read a framed wall in the ambient manifold as a full framed
attaching map on the marked incoming level of the slab. -/
lemma levelFraming {L M : Closed.{u} d} {D : Cobordism L M} {l b : ℝ}
    (P : Placement C.W f l b D) (dim : k + q = d+1) (w : Wall k q → C.W.X)
    (ew : IsEmbedding w) (mw : ∀ z, matchesAt (wallPlots k q) (charts C.W.smooth) w z)
    (height : ∀ z, f (w z) = l) :
    ∃ a : Framing L k q, ∀ z, P.j (D.incoming.map (a.a z)) = w z := by
  let := L.closed.1
  let := D.W.smooth.topologicalManifold.hausdorff
  have hp := C3_1.faceParam D.incoming
  have em : IsEmbedding D.incoming.map :=
    ((continuous_iff_continuousAt.mpr fun x => (hp.sm x).1).isClosedEmbedding hp.inj).isEmbedding
  have ex (z) : ∃ x, P.j (D.incoming.map x) = w z :=
    P.low.symm.subset (show w z ∈ level f l from height z)
  choose a eq using ex
  have he : (P.j ∘ D.incoming.map) ∘ a = w := funext eq
  refine ⟨⟨dim,a,(P.emb.comp em).of_comp_iff.mp (he.symm ▸ ew),?_⟩,eq⟩
  intro z n s g x _
  refine Iff.trans ?_ (Surgery.TraceCharts.Prepared.paramPlots hp em (a ∘ g) x).symm
  refine Iff.trans ?_ (P.smooth _ n s (D.incoming.map ∘ (a ∘ g)) x rfl).symm
  change wallPlots k q s g x ↔ charts C.W.smooth s (((P.j ∘ D.incoming.map) ∘ a) ∘ g) x
  rw [he]
  exact mw _ n s g x rfl

section Block
open HandleBlock QuadraticData
variable {p : C.W.X} {ε : ℝ}

lemma scaledBlock (L : LocalModel C.W.smooth f p k q) (ep : 0 < ε) (fit : FitsBox L ε)
    {b : ℝ} (hb : b ≤ 1) :
    ∃ i : block k q b → C.W.X, IsEmbedding i ∧
      (∀ z, matchesAt (ambient Subtype.val) (charts C.W.smooth) i z) ∧
      (∀ z, i z ∈ L.e.source ∧ L.e (i z) = Real.sqrt ε • z.val) ∧
      ∀ z, f (i z) = f p + ε * QuadraticData.f z.val := by
  let j := fun z : block k q b => Real.sqrt ε • z.val
  have mem (z) : j z ∈ L.e.target := by
    obtain ⟨⟨lo,hi⟩,r⟩ := z.property
    unfold QuadraticData.f at lo hi
    unfold QuadraticData.r at r
    have x : ‖z.val.1‖^2 ≤ 2 := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_left (show 1 < ‖z.val.2‖^2 by linarith)
        (show 0 < ‖z.val.1‖^2 by linarith)]
    have y : ‖z.val.2‖^2 ≤ 2 := by
      by_contra! h
      nlinarith [mul_lt_mul_of_pos_right (show 1 < ‖z.val.1‖^2 by linarith)
        (show 0 < ‖z.val.2‖^2 by linarith)]
    apply fit
    · change ‖Real.sqrt ε • z.val.1‖^2 ≤ _
      rw [scale_sq ep.le,mul_comm 2]
      exact mul_le_mul_of_nonneg_left x ep.le
    · change ‖Real.sqrt ε • z.val.2‖^2 ≤ _
      rw [scale_sq ep.le,mul_comm 2]
      exact mul_le_mul_of_nonneg_left y ep.le
  let i := L.e.symm ∘ j
  have eq (z) : L.e (i z) = j z := L.e.right_inv (mem z)
  have src (z) : i z ∈ L.e.source := L.e.map_target (mem z)
  have cont : Continuous i := L.e.continuousOn_symm.comp_continuous
    (by unfold j; fun_prop) mem
  have hn : Real.sqrt ε ≠ 0 := by positivity
  let := C.W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
  have emb : IsEmbedding i := (cont.isClosedEmbedding (by
    intro z w h
    exact Subtype.ext (smul_right_injective _ hn
      ((eq z).symm.trans ((congrArg L.e h).trans (eq w)))))).isEmbedding
  refine ⟨i,emb,?_,fun z => ⟨src z,eq z⟩,?_⟩
  · intro z n s g x _
    have ct : ContinuousAt g x ↔ ContinuousAt (i ∘ g) x := emb.isInducing.continuousAt_iff
    constructor
    · intro hg
      have cg : ContinuousAt g x := IsInducing.subtypeVal.continuousAt_iff.mpr
        (Gluing.ambientContinuous hg)
      apply (Gluing.euclideanTest (L := L) (ct.mp cg) (src _)).mpr
      obtain ⟨U,o,m,G,hG,e⟩ := hg
      refine ⟨U,o,m,fun y => Real.sqrt ε • G y,(contDiffOn_const (c := Real.sqrt ε)).smul hG,?_⟩
      exact e.mono fun y hy => (congrArg (Real.sqrt ε • ·) hy).trans (eq _).symm
    · intro hg
      obtain ⟨U,o,m,G,hG,e⟩ := (Gluing.euclideanTest (L := L) hg.1 (src _)).mp hg
      refine ⟨U,o,m,fun y => (Real.sqrt ε)⁻¹ • G y,(contDiffOn_const (c := (Real.sqrt ε)⁻¹)).smul hG,?_⟩
      filter_upwards [e] with y hy
      change G y.val = L.e (i (g y)) at hy
      rw [eq] at hy
      exact (congrArg ((Real.sqrt ε)⁻¹ • ·) hy).trans (inv_smul_smul₀ hn _)
  · intro z
    rw [L.form _ (src z),eq]
    change f p - ‖Real.sqrt ε • z.val.1‖^2 + ‖Real.sqrt ε • z.val.2‖^2 = _
    rw [scale_sq ep.le,scale_sq ep.le]
    unfold QuadraticData.f
    ring

lemma rescaleBottom (ep : 0 < ε) (z : Wall k q) :
    Real.sqrt ε • bottom (5/16) z = HandleBlock.scale ε (incl (wall z)) := by
  have rad : radius (-1) (5/16) = 1/2 := by
    have e := Quadratic.radius_sq (-1) (show (0:ℝ) < 5/16 by norm_num)
    have h : Real.sqrt ((-1:ℝ)^2 + 4*(5/16)) = 3/2 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num
    rw [h] at e
    nlinarith [Quadratic.radius_pos (-1) (show (0:ℝ) < 5/16 by norm_num)]
  have r : Real.sqrt ε * (1/2) = Real.sqrt (ε/4) := by
    rw [Real.sqrt_div ep.le,show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    ring
  simp only [bottom,HandleBlock.scale,incl,wall,Prod.smul_mk,rad,smul_smul,r]
  congr 2
  rw [← Real.sqrt_mul ep.le,scale_sq (by positivity),norm_smul,Real.norm_eq_abs,
    abs_of_pos (show (0:ℝ) < 1/2 by norm_num)]
  congr 1
  ring
end Block


section Exterior
open QuadraticData
variable {W Y : Body.{u} (d+1)} {L N : Closed.{u} d} {E : Cobordism L N}
    {a : Framing L k q} {b : ℝ}

/-- Descend a plot comparison on a patch containing a whole neighborhood. -/
lemma patchMatch {Z : Type*} {u : Z → W.X} {v : W.X → Y.X}
    (ev : IsEmbedding v) {P : Plots Z}
    (hu : ∀ z, matchesAt P (charts W.smooth) u z)
    (hv : ∀ z, matchesAt P (charts Y.smooth) (v ∘ u) z)
    {x : W.X} (hx : range u ∈ 𝓝 x) :
    matchesAt (charts W.smooth) (charts Y.smooth) v x := by
  classical
  intro n s g t hg
  have aux (ct : ContinuousAt g t) :
      charts W.smooth s g t ↔ charts Y.smooth s (v ∘ g) t := by
    obtain ⟨z,hz⟩ := mem_of_mem_nhds hx
    let : Nonempty Z := ⟨z⟩
    let r := Function.invFun u ∘ g
    have eq : u ∘ r =ᶠ[𝓝 t] g := by
      filter_upwards [ct.eventually (show ∀ᶠ y in 𝓝 (g t), y ∈ range u by rwa [hg])]
        with y hy
      exact Function.invFun_eq hy
    exact (DGlue.chartsCongr _ eq).symm.trans ((hu _ n s r t rfl).symm.trans
      ((hv _ n s r t rfl).trans (DGlue.chartsCongr _ (eq.fun_comp v))))
  exact ⟨fun h => (aux h.1).mp h,fun h => (aux (ev.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩

/-- Smooth exterior product in the given manifold. The seam test is
local, since the two closed restrictions alone cannot test transverse jets. -/
structure Exterior (G : Gluing a b E) (W : Body.{u} (d+1)) (g : W.X → ℝ)
    (c ε : ℝ) (i : block k q b → W.X) where
  j : complement a × Time → W.X
  emb : IsEmbedding j
  smooth : ∀ z, matchesAt (pair
    (fun s h t => charts L.smooth s (Subtype.val ∘ h) t) (ambient Subtype.val))
    (charts W.smooth) j z
  height : ∀ z, g (j z) = c + ε * z.2.val
  cover : range i ∪ range j = slab g (c-ε) (c+ε)
  meet : ∀ z p, i z = j p ↔ G.inside z = G.outside p
  seam : ∀ v : E.W.X → W.X, v ∘ G.inside = i → v ∘ G.outside = j →
    ∀ z, matchesAt (ambient (fun p => (dirs p.1,p.2.1.val,p.2.2.val)))
      (charts W.smooth) (v ∘ G.seam) z

lemma pasteExterior {G : Gluing a b E} {g : W.X → ℝ} {c ε : ℝ}
    {i : block k q b → W.X} (ei : IsEmbedding i)
    (mi : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (X : Exterior G W g c ε i) :
    ∃ v : E.W.X → W.X, IsEmbedding v ∧ v ∘ G.inside = i ∧ v ∘ G.outside = X.j ∧
      (∀ z, matchesAt (charts E.W.smooth) (charts W.smooth) v z) ∧
      range v = slab g (c-ε) (c+ε) := by
  let π := Sum.elim G.inside G.outside
  let m := Sum.elim i X.j
  have kernel (x y) : m x = m y ↔ π x = π y := by
    cases x <;> cases y
    · exact ei.injective.eq_iff.trans G.innerEmb.injective.eq_iff.symm
    · exact X.meet _ _
    · exact eq_comm.trans ((X.meet _ _).trans eq_comm)
    · exact X.emb.injective.eq_iff.trans G.outerEmb.injective.eq_iff.symm
  obtain ⟨s,hs⟩ := G.quotient.surjective.hasRightInverse
  let v := m ∘ s
  have eq (x) : v (π x) = m x := (kernel _ _).mpr (hs _)
  have e₁ : v ∘ G.inside = i := funext fun z => eq (.inl z)
  have e₂ : v ∘ G.outside = X.j := funext fun z => eq (.inr z)
  have cv : Continuous v := G.quotient.continuous_iff.mpr (by
    rw [show v ∘ Sum.elim G.inside G.outside = m from funext eq]
    exact ei.continuous.sumElim X.emb.continuous)
  let := E.compact
  let := W.smooth.topologicalManifold.hausdorff
  let := E.W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
  have ev := (cv.isClosedEmbedding (show Function.Injective v from fun x y h =>
    (hs x).symm.trans (((kernel _ _).mp h).trans (hs y)))).isEmbedding
  have all (x) : x ∈ range G.inside ∨ x ∈ range G.outside := by
    obtain ⟨z|z,rfl⟩ := G.quotient.surjective x
    · exact .inl (mem_range_self z)
    · exact .inr (mem_range_self z)
  refine ⟨v,ev,e₁,e₂,?_,?_⟩
  · intro x
    by_cases h : x ∈ range G.outside
    · by_cases h' : x ∈ range G.inside
      · obtain ⟨z,rfl⟩ := h'
        obtain ⟨p,hp⟩ := h
        obtain ⟨u,hu,_⟩ := (G.meet z p).mp hp.symm
        let t : Ioo (-G.width) G.width := ⟨0,neg_lt_zero.mpr G.small.1,G.small.1⟩
        obtain ⟨w,hw,ew⟩ := G.minus (u,p.2,t) le_rfl
        have he : w = z := Subtype.ext (ew.trans (by simpa [t] using hu.symm))
        exact patchMatch (W := E.W) (Y := W) ev G.smooth.2 (X.seam v e₁ e₂)
          (G.smooth.1.isOpen_range.mem_nhds ⟨_,hw.symm.trans (congrArg G.inside he)⟩)
      · apply patchMatch (W := E.W) (Y := W) ev G.outerSmooth (by rw [e₂]; exact X.smooth)
        exact mem_of_superset ((isCompact_range G.innerEmb.continuous).isClosed.isOpen_compl.mem_nhds h')
          (fun y hy => (all y).resolve_left hy)
    · apply patchMatch (W := E.W) (Y := W) ev G.innerSmooth (by rw [e₁]; exact mi)
      exact mem_of_superset ((isCompact_range G.outerEmb.continuous).isClosed.isOpen_compl.mem_nhds h)
        (fun y hy => (all y).resolve_right hy)
  · rw [← X.cover,← e₂,← e₁]
    conv_rhs => rw [range_comp,range_comp,← image_union]
    rw [
      show range G.inside ∪ range G.outside = univ from eq_univ_of_forall all,image_univ]


lemma modelEnds (G : Gluing a b E) :
    range E.incoming.map = level G.height (-1) ∧
    range E.outgoing.map = level G.height 1 := by
  have hb := G.small.1.trans G.small.2
  constructor
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      change G.height _ = -1
      rw [← G.ends.left.base,G.incoming]
      simp
    · intro (hx : G.height x = -1)
      obtain ⟨z|⟨p,t⟩,rfl⟩ := G.quotient.surjective x
      · change G.height (G.inside z) = -1 at hx
        rw [G.onBlock] at hx
        obtain ⟨w,hw⟩ := (Quadratic.bottom_range hb).symm.subset
          (show z.val ∈ {v ∈ block k q b | QuadraticData.f v = -1} from ⟨z.property,hx⟩)
        obtain ⟨u,hu,eq⟩ := G.low w
        exact ⟨a.a w,eq.symm.trans (congrArg G.inside (Subtype.ext (hu.trans hw)))⟩
      · change G.height (G.outside (p,t)) = -1 at hx
        rw [G.onCylinder] at hx
        exact ⟨p.val,(G.left p).symm.trans
          (congrArg (fun s => G.outside (p,s)) (Subtype.ext hx.symm))⟩
  · ext x
    constructor
    · rintro ⟨z,rfl⟩
      change G.height _ = 1
      rw [← G.ends.right.base,G.outgoing]
      simp
    · intro (hx : G.height x = 1)
      obtain ⟨z|⟨p,t⟩,rfl⟩ := G.quotient.surjective x
      · change G.height (G.inside z) = 1 at hx
        rw [G.onBlock] at hx
        obtain ⟨w,hw⟩ := (Quadratic.top_range hb).symm.subset
          (show z.val ∈ {v ∈ block k q b | QuadraticData.f v = 1} from ⟨z.property,hx⟩)
        obtain ⟨u,hu,eq⟩ := G.high w
        exact ⟨G.replacement.insert w,eq.symm.trans (congrArg G.inside (Subtype.ext (hu.trans hw)))⟩
      · change G.height (G.outside (p,t)) = 1 at hx
        rw [G.onCylinder] at hx
        exact ⟨G.replacement.keep p,(G.right p).symm.trans
          (congrArg (fun s => G.outside (p,s)) (Subtype.ext hx.symm))⟩

lemma placeExterior {G : Gluing a b E} {g : W.X → ℝ} {c ε : ℝ}
    {i : block k q b → W.X} (ep : 0 < ε) (ei : IsEmbedding i)
    (mi : ∀ z, matchesAt (ambient Subtype.val) (charts W.smooth) i z)
    (height : ∀ z, g (i z) = c + ε * QuadraticData.f z.val)
    (X : Exterior G W g c ε i) : Nonempty (Placement W g (c-ε) (c+ε) E) := by
  obtain ⟨v,ev,h₁,h₂,sm,im⟩ := pasteExterior ei mi X
  have clock (x) : g (v x) = c + ε * G.height x := by
    obtain ⟨z|z,rfl⟩ := G.quotient.surjective x
    · change g ((v ∘ G.inside) z) = c + ε * G.height (G.inside z)
      rw [h₁,height,G.onBlock]
    · change g ((v ∘ G.outside) z) = c + ε * G.height (G.outside z)
      rw [h₂,X.height,G.onCylinder]
  have fiber (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      v '' level G.height t = level g (c + ε * t) := by
    ext x
    constructor
    · rintro ⟨z,(hz : G.height z = t),rfl⟩
      exact (clock z).trans (by rw [hz])
    · intro (hx : g x = c + ε * t)
      obtain ⟨z,rfl⟩ := im.symm.subset (show x ∈ slab g (c-ε) (c+ε) from
        ⟨by nlinarith [ht.1],by nlinarith [ht.2]⟩)
      exact ⟨z,mul_left_cancel₀ ep.ne' (add_left_cancel ((clock z).symm.trans hx)),rfl⟩
  refine ⟨⟨v,ev,sm,im,?_,?_⟩⟩
  · rw [range_comp,(modelEnds G).1,fiber _ (by constructor <;> norm_num),mul_neg_one,sub_eq_add_neg]
  · rw [range_comp,(modelEnds G).2,fiber _ (by constructor <;> norm_num),mul_one]
end Exterior

section Motion
open QuadraticData
variable {W : Body.{u} (d+1)} {g : W.X → ℝ} {c ε b δ : ℝ}
  {i : block k q b → W.X}

def keptBand (g : W.X → ℝ) (c ε δ : ℝ) (i : block k q b → W.X) : Set W.X :=
  slab g (c-ε) (c+ε) \ i '' {z | r z.val < δ}

def rayPoint (u : Rim k q) (t : Time) {s b : ℝ} (hs : 0 < s) (hb : s ≤ b) :
    block k q b :=
  ⟨recover (dirs u,t.val,s),by
    have e := congrArg Prod.snd (Quadratic.coords_recover u t.val s hs)
    have h : QuadraticData.f (recover (dirs u,t.val,s)) = t.val := congrArg Prod.fst e
    exact ⟨by rw [h]; exact t.property,(congrArg Prod.snd e).le.trans hb⟩⟩

lemma rayData (u : Rim k q) (t : Time) {s b : ℝ} (hs : 0 < s) (hb : s ≤ b) :
    QuadraticData.f (rayPoint u t hs hb).val = t.val ∧ r (rayPoint u t hs hb).val = s :=
  Prod.mk.inj (congrArg Prod.snd (Quadratic.coords_recover u t.val s hs))

lemma onRay (z : block k q b) (hz : 0 < r z.val) :
    ∃ u : Rim k q, z = rayPoint u ⟨QuadraticData.f z.val,z.property.1⟩ hz z.property.2 := by
  obtain ⟨hx,hy,he⟩ := Quadratic.recover_coords z.val hz
  exact ⟨(⟨_,hx⟩,⟨_,hy⟩),Subtype.ext he.symm⟩

/-- Unit-height transport on the compact part left after removing a
strictly smaller block. The time argument is the target normalized level. -/
structure Motion (W : Body.{u} (d+1)) (g : W.X → ℝ) (c ε δ : ℝ)
    (i : block k q b → W.X) where
  move : W.X → Time → W.X
  cont : ContinuousOn (fun z : W.X × Time => move z.1 z.2) (keptBand g c ε δ i ×ˢ univ)
  stays : ∀ x ∈ keptBand g c ε δ i, ∀ t, move x t ∈ keptBand g c ε δ i
  clock : ∀ x ∈ keptBand g c ε δ i, ∀ t, g (move x t) = c + ε*t.val
  undo : ∀ x ∈ keptBand g c ε δ i, ∀ t u : Time, g x = c + ε*u.val → move (move x t) u = x
  smooth : ∀ {n} {s : Set (ModelData.Euclidean n)} (h : s → W.X) (t : s → Time) (x : s),
    (∀ y, h y ∈ keptBand g c ε δ i) → charts W.smooth s h x →
    ambient Subtype.val s t x → charts W.smooth s (fun y => move (h y) (t y)) x
  ray : ∀ (u : Rim k q) (t v : Time) {s} (hs : 0 < s) (hb : s ≤ b), δ ≤ s →
    move (i (rayPoint u t hs hb)) v = i (rayPoint u v hs hb)

namespace Motion
variable (R : Motion W g c ε δ i)

lemma plot (ep : 0 < ε) (hg : IsSmoothReal W.smooth g)
    {n} {s : Set (ModelData.Euclidean n)} (h : s → W.X) (t : s → Time) (x : s)
    (mem : ∀ y, h y ∈ keptBand g c ε δ i) (base : ∀ y, g (h y) = c-ε) :
    charts W.smooth s (fun y => R.move (h y) (t y)) x ↔
    charts W.smooth s h x ∧ ambient Subtype.val s t x := by
  refine ⟨fun hh => ?_,fun p => R.smooth h t x mem p.1 p.2⟩
  have back := R.smooth _ (fun _ => Quadratic.start) x
    (fun y => R.stays _ (mem y) (t y)) hh
    ⟨univ,isOpen_univ,mem_univ _,fun _ => -1,contDiffOn_const,EventuallyEq.rfl⟩
  have eq (y) : R.move (R.move (h y) (t y)) Quadratic.start = h y :=
    R.undo _ (mem y) _ _ (by rw [base]; change c-ε = c+ε*(-1); ring)
  simp only [eq] at back
  obtain ⟨U,o,m,H,hH,e⟩ := RegularSlab.scalarPlot hg hh
  refine ⟨back,U,o,m,fun z => (H z-c)/ε,(hH.sub contDiffOn_const).div_const _,?_⟩
  filter_upwards [e] with y hy
  change H y.val = g (R.move (h y) (t y)) at hy
  rw [R.clock _ (mem y)] at hy
  change (H y.val-c)/ε = (t y).val
  rw [hy,add_sub_cancel_left,mul_div_cancel_left₀ _ ep.ne']

end Motion

variable {L M N : Closed.{u} d} {D : Cobordism L M} {E : Cobordism L N}
  {a : Framing L k q} {G : Gluing a b E}

lemma faceTest (F : Face W L) :
    IsEmbedding F.map ∧ ∀ z, matchesAt (charts L.smooth) (charts W.smooth) F.map z := by
  let := L.closed.1
  let := W.smooth.topologicalManifold.hausdorff
  have h := C3_1.faceParam F
  have e := ((continuous_iff_continuousAt.mpr fun x => (h.sm x).1).isClosedEmbedding h.inj).isEmbedding
  exact ⟨e,fun _ _ _ f x _ => Surgery.TraceCharts.Prepared.paramPlots h e f x⟩

structure Foot (W : Body.{u} (d+1)) (g : W.X → ℝ) (c ε : ℝ) (i : block k q b → W.X)
    (a : Framing L k q) where
  j : L.X → W.X
  emb : IsEmbedding j
  smooth : ∀ x, matchesAt (charts L.smooth) (charts W.smooth) j x
  image : range j = level g (c-ε)
  hb : 0 < b
  low : ∀ w, i (Quadratic.low hb w) = j (a.a w)
  inner : IsEmbedding i
  clock : ∀ z, g (i z) = c + ε * QuadraticData.f z.val
  ep : 0 < ε

namespace Foot
variable (P : Foot W g c ε i a)

lemma base (x) : g (P.j x) = c-ε := P.image.subset (mem_range_self x)

lemma atStart (z : block k q b) {x} (h : i z = P.j x) :
    ∃ w, z = Quadratic.low P.hb w ∧ a.a w = x := by
  have e := P.clock z
  rw [h,P.base] at e
  have ht : QuadraticData.f z.val = -1 := mul_left_cancel₀ P.ep.ne' (by linarith)
  obtain ⟨w,hw⟩ := (Quadratic.bottom_range P.hb).symm.subset
    (show z.val ∈ {v ∈ block k q b | QuadraticData.f v = -1} from ⟨z.property,ht⟩)
  have ez : z = Quadratic.low P.hb w := Subtype.ext hw.symm
  rw [ez,P.low] at h
  exact ⟨w,ez,P.emb.injective h⟩

lemma outside (x : complement a) (z : block k q b) (h : i z = P.j x.val) :
    ∃ u : Rim k q, z = rayPoint u Quadratic.start P.hb le_rfl ∧ x.val = a.a (rim u) := by
  obtain ⟨w,rfl,e⟩ := P.atStart z h
  have hn : ‖w.2.val‖ = 1 := le_antisymm w.2.property
    (le_of_not_gt (fun hl => x.property ⟨w,hl,e⟩))
  let u : Rim k q := (w.1,⟨w.2.val,hn⟩)
  exact ⟨u,Subtype.ext (Quadratic.rim_bottom P.hb u),e.symm⟩

lemma inBand (x : complement a) (hδ : δ ≤ b) : P.j x.val ∈ keptBand g c ε δ i := by
  refine ⟨⟨(P.base _).ge,(P.base _).le.trans (by linarith [P.ep])⟩,?_⟩
  rintro ⟨z,(hz : r z.val < δ),e⟩
  obtain ⟨u,rfl,_⟩ := P.outside x z e
  rw [(rayData _ _ _ _).2] at hz
  exact hδ.not_gt hz

include P in
lemma rayMem {s} (hs : 0 < s) (hb : s ≤ b) (hd : δ ≤ s) (u : Rim k q) (t : Time) :
    i (rayPoint u t hs hb) ∈ keptBand g c ε δ i := by
  have h := P.clock (rayPoint u t hs hb)
  rw [(rayData _ _ _ _).1] at h
  refine ⟨⟨by nlinarith [P.ep,t.property.1],by nlinarith [P.ep,t.property.2]⟩,?_⟩
  rintro ⟨z,hz,e⟩
  have eq := P.inner.injective e
  subst z
  exact hd.not_gt (lt_of_eq_of_lt (rayData u t hs hb).2.symm hz)


variable (R : Motion W g c ε δ i)

def strip (p : complement a × Time) := R.move (P.j p.1.val) p.2

lemma meet (hd : 0 < δ) (db : δ ≤ b) (G : Gluing a b E)
    (z : block k q b) (p : complement a × Time) :
    i z = P.strip R p ↔ G.inside z = G.outside p := by
  rw [G.meet]
  have back : R.move (P.strip R p) Quadratic.start = P.j p.1.val :=
    R.undo _ (P.inBand p.1 db) _ _ (by rw [P.base]; change c-ε = c+ε*(-1); ring)
  constructor
  · intro h
    have hz : δ ≤ r z.val := le_of_not_gt (fun hh =>
      (R.stays _ (P.inBand p.1 db) p.2).2 ⟨z,hh,h⟩)
    have ht : QuadraticData.f z.val = p.2.val := by
      have e := P.clock z
      rw [h,strip,R.clock _ (P.inBand p.1 db)] at e
      exact mul_left_cancel₀ P.ep.ne' (add_left_cancel e.symm)
    obtain ⟨u,hu⟩ := onRay z (hd.trans_le hz)
    rw [← h,hu,R.ray _ _ _ _ _ hz] at back
    obtain ⟨v,hv,he⟩ := P.outside p.1 _ back
    have hv' := congrArg (fun w : block k q b => coords w.val) hv
    change coords (recover (dirs u,-1,r z.val)) = coords (recover (dirs v,-1,b)) at hv'
    rw [Quadratic.coords_recover _ _ _ (hd.trans_le hz),Quadratic.coords_recover _ _ _ P.hb] at hv'
    refine ⟨v,?_,he⟩
    have zz := congrArg Subtype.val hu
    have du := congrArg Prod.fst hv'
    have rr := congrArg (fun w => w.2.2) hv'
    exact zz.trans (congrArg recover (Prod.ext du (Prod.ext ht rr)))
  · rintro ⟨u,hu,he⟩
    have low : i (rayPoint u Quadratic.start P.hb le_rfl) = P.j p.1.val := by
      rw [he,← P.low]
      exact congrArg i (Subtype.ext (Quadratic.rim_bottom P.hb u).symm)
    unfold strip
    rw [← low,R.ray _ _ _ _ _ db]
    exact congrArg i (Subtype.ext hu)

lemma cover (hd : 0 < δ) (db : δ ≤ b) :
    range i ∪ range (P.strip R) = slab g (c-ε) (c+ε) := by
  ext x
  constructor
  · rintro (⟨z,rfl⟩ | ⟨p,rfl⟩)
    · have h := P.clock z
      exact ⟨by nlinarith [P.ep,z.property.1.1],by nlinarith [P.ep,z.property.1.2]⟩
    · exact (R.stays _ (P.inBand p.1 db) p.2).1
  intro hx
  by_cases hi : x ∈ range i
  · exact .inl hi
  have mem : x ∈ keptBand g c ε δ i := ⟨hx,fun ⟨z,_,e⟩ => hi ⟨z,e⟩⟩
  let t : Time := ⟨(g x-c)/ε,(le_div_iff₀ P.ep).mpr (by linarith [hx.1]),
    (div_le_iff₀ P.ep).mpr (by linarith [hx.2])⟩
  have ht : g x = c + ε*t.val := by
    change g x = c + ε*((g x-c)/ε)
    rw [mul_div_cancel₀ _ P.ep.ne',add_sub_cancel]
  have low : R.move x Quadratic.start ∈ level g (c-ε) := by
    change g _ = c-ε
    rw [R.clock _ mem]; change c+ε*(-1) = c-ε; ring
  obtain ⟨y,hy⟩ := P.image.symm.subset low
  have hy' : R.move (P.j y) t = x := by rw [hy,R.undo _ mem _ _ ht]
  have out : y ∈ complement a := by
    rintro ⟨w,_,rfl⟩
    rw [← P.low] at hy hy'
    let z := Quadratic.low P.hb w
    have hz : δ ≤ r z.val := le_of_not_gt fun h =>
      (R.stays _ mem Quadratic.start).2 ⟨z,h,hy⟩
    obtain ⟨u,hu⟩ := onRay z (hd.trans_le hz)
    change R.move (i z) t = x at hy'
    rw [hu,R.ray _ _ _ _ _ hz] at hy'
    exact hi ⟨_,hy'⟩
  exact .inr ⟨(⟨y,out⟩,t),hy'⟩

lemma embedding (db : δ ≤ b) : IsEmbedding (P.strip R) := by
  let := W.smooth.topologicalManifold.hausdorff
  have ct : Continuous (P.strip R) := R.cont.comp_continuous
    ((P.emb.continuous.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    (fun p => ⟨P.inBand p.1 db,trivial⟩)
  have back (p : complement a × Time) :
      R.move (P.strip R p) Quadratic.start = P.j p.1.val :=
    R.undo _ (P.inBand p.1 db) _ _ (by rw [P.base]; change c-ε = c+ε*(-1); ring)
  refine (ct.isClosedEmbedding ?_).isEmbedding
  intro x y e
  refine Prod.ext (Subtype.ext (P.emb.injective (by rw [← back x,← back y,e]))) ?_
  have h := congrArg g e
  unfold strip at h
  rw [R.clock _ (P.inBand x.1 db),R.clock _ (P.inBand y.1 db)] at h
  exact Subtype.ext (mul_left_cancel₀ P.ep.ne' (add_left_cancel h))


def initialPanel {w : ℝ} (p : Side k q w) : Side k q w := (p.1,Quadratic.start,p.2.2)

lemma seamBase (G : Gluing a b E) (hd : δ ≤ b-G.width) (v : E.W.X → W.X)
    (vi : v ∘ G.inside = i) (vo : v ∘ G.outside = P.strip R)
    (p : Side k q G.width) :
    ∃ x, E.incoming.map x = G.seam (initialPanel p) ∧
      P.j x ∈ keptBand g c ε δ i ∧ v (G.seam p) = R.move (P.j x) p.2.1 := by
  rcases le_total 0 p.2.2.val with h|h
  · let y := G.collar (p.1,⟨p.2.2.val,h,p.2.2.property.2⟩)
    refine ⟨y.val,?_,P.inBand y (hd.trans (sub_le_self _ G.small.1.le)),?_⟩
    · rw [G.plus _ (show 0 ≤ (initialPanel p).2.2.val from h)]
      exact (G.left y).symm
    · rw [G.plus _ h]
      exact congrFun vo (y,p.2.1)
  · let s := b + p.2.2.val
    have hs : 0 < s := by unfold s; linarith [p.2.2.property.1,G.small.2]
    have sb : s ≤ b := add_le_of_nonpos_right h
    have ds : δ ≤ s := by unfold s; linarith [p.2.2.property.1]
    let z := rayPoint p.1 Quadratic.start hs sb
    obtain ⟨u,hu,eu⟩ := G.minus (initialPanel p) h
    have uz : u = z := Subtype.ext eu
    obtain ⟨w,hw⟩ := (Quadratic.bottom_range P.hb).symm.subset
      (show z.val ∈ {v ∈ block k q b | QuadraticData.f v = -1} from
        ⟨z.property,(rayData _ _ _ _).1⟩)
    obtain ⟨z',hz',eq⟩ := G.low w
    have low : i z = P.j (a.a w) := by
      rw [← P.low]
      exact congrArg i (Subtype.ext hw.symm)
    refine ⟨a.a w,eq.symm.trans ((congrArg G.inside
      ((Subtype.ext (hz'.trans hw)).trans uz.symm)).trans hu),?_,?_⟩
    · rw [← low]
      exact P.rayMem hs sb ds _ _
    · obtain ⟨y,hy,ey⟩ := G.minus p h
      rw [← hy,← low,show v (G.inside y) = _ from congrFun vi y]
      unfold z
      rw [R.ray _ _ _ _ _ ds]
      exact congrArg i (Subtype.ext ey)

lemma seamTest (hg : IsSmoothReal W.smooth g) (G : Gluing a b E)
    (hd : δ ≤ b-G.width) (v : E.W.X → W.X) (vi : v ∘ G.inside = i)
    (vo : v ∘ G.outside = P.strip R) (z : Side k q G.width) :
    matchesAt (ambient (fun p => (dirs p.1,p.2.1.val,p.2.2.val)))
      (charts W.smooth) (v ∘ G.seam) z := by
  choose l el ml eq using P.seamBase R G hd v vi vo
  intro n s u x _
  have face := (faceTest E.incoming).2 _ n s (l ∘ u) x rfl
  have a₁ := P.smooth _ n s (l ∘ u) x rfl
  have low : E.incoming.map ∘ (l ∘ u) = G.seam ∘ (initialPanel ∘ u) :=
    funext fun y => el _
  rw [low] at face
  have a₂ := G.smooth.2 _ n s (initialPanel ∘ u) x rfl
  have e : (v ∘ G.seam) ∘ u = fun y => R.move ((P.j ∘ l ∘ u) y) (u y).2.1 :=
    funext fun y => eq _
  rw [e]
  refine Iff.trans ?_ (R.plot P.ep hg (P.j ∘ l ∘ u) (fun y => (u y).2.1) x
    (fun y => ml _) (fun y => P.base _)).symm
  refine Iff.trans ?_ (and_congr (a₂.trans (face.symm.trans a₁)) Iff.rfl)
  simp only [Quadratic.ambientPair]
  have ht : ambient (fun p : Side k q G.width => p.2.1.val) s (initialPanel ∘ u) x :=
    ⟨univ,isOpen_univ,mem_univ _,fun _ => -1,contDiffOn_const,EventuallyEq.rfl⟩
  exact ⟨fun ⟨h₁,h₂,h₃⟩ => ⟨⟨h₁,ht,h₃⟩,h₂⟩,fun ⟨⟨h₁,_,h₃⟩,h₂⟩ => ⟨h₁,h₂,h₃⟩⟩

include P R in
lemma exterior (hg : IsSmoothReal W.smooth g) (G : Gluing a b E)
    (hδ : 0 < δ) (hd : δ ≤ b-G.width) : Nonempty (Exterior G W g c ε i) := by
  have db := hd.trans (sub_le_self b G.small.1.le)
  refine ⟨⟨P.strip R,P.embedding R db,?_,fun z => R.clock _ (P.inBand z.1 db) z.2,
    P.cover R hδ db,P.meet R hδ db G,P.seamTest R hg G hd⟩⟩
  intro z n s u x _
  have h := R.plot P.ep hg (fun y => P.j (u y).1.val) (fun y => (u y).2) x
    (fun y => P.inBand _ db) (fun y => P.base _)
  exact (and_congr (P.smooth _ n s (fun y => (u y).1.val) x rfl) Iff.rfl).trans h.symm

end Foot
end Motion

section Reach
open QuadraticData TangentBundleData VectorFieldData MaximalFlowData
open private curveCont reverseTime from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSlabFlow
variable {W : Body.{u} (d+1)} {g : W.X → ℝ} {c ε b δ : ℝ}
  {i : block k q b → W.X} {U : Set W.X}
  {J : SmoothHandle.Field.Induced W.smooth U}
  {B : TangentBundleStructure J.E} {X : SmoothField B} {F : CurveFamily U}

def travel (g : W.X → ℝ) (c ε : ℝ) (x : W.X) (t : Time) : ℝ := c + ε*t.val - g x

structure Passage (J : SmoothHandle.Field.Induced W.smooth U)
    {B : TangentBundleStructure J.E} (X : SmoothField B) (F : CurveFamily U)
    (g : W.X → ℝ) (c ε δ : ℝ) (i : block k q b → W.X) : Prop where
  maximal : IsMaximalFamily X F
  compact : IsCompact (keptBand g c ε δ i)
  subset : keptBand g c ε δ i ⊆ U
  height : ∀ x t, t ∈ (F.interval x).carrier → g (F.curve x t).val = g x.val + t
  model : ∀ (u : Rim k q) (t v : Time) {s} (hs : 0 < s) (hb : s ≤ b), δ ≤ s →
    ∀ x : U, x.val = i (rayPoint u t hs hb) →
    travel (W := W) g c ε x.val v ∈ (F.interval x).carrier ∧
      (F.curve x (travel (W := W) g c ε x.val v)).val = i (rayPoint u v hs hb)

namespace Passage
variable {L : Closed.{u} d} {a : Framing L k q} (P : Foot W g c ε i a)
  (H : Passage J X F g c ε δ i)

include H in
lemma closedReturn (x : U) :
    IsClosed {t | t ∈ (F.interval x).carrier ∧ (F.curve x t).val ∈ keptBand g c ε δ i} := by
  let := W.smooth.topologicalManifold.hausdorff
  obtain ⟨r,hr,uniform⟩ := (Flow.continuation X F H.maximal _
    (SmoothHandle.Field.compactPull H.compact H.subset)).1
  apply isClosed_of_closure_subset
  intro t ht
  have near := mem_closure_iff_frequently.mp ht
  obtain ⟨s,⟨hs,hk⟩,h₁,h₂⟩ := (near.and_eventually
    (Ioo_mem_nhds (show t-r < t by linarith) (show t < t+r by linarith))).exists
  obtain ⟨up,dn⟩ := uniform x s hs hk
  have ok := (F.interval x).ordConnected.out dn up
    (show t ∈ Icc (s-r) (s+r) from ⟨by linarith,by linarith⟩)
  exact ⟨ok,H.compact.isClosed.mem_of_frequently_of_tendsto (near.mono fun _ h => h.2)
    (continuousAt_subtype_val.comp (curveCont H.maximal x ok))⟩

include P H in
lemma reach (hd : 0 < δ) (_db : δ ≤ b) (x : U) (hx : x.val ∈ keptBand g c ε δ i)
    (t : Time) : travel (W := W) g c ε x.val t ∈ (F.interval x).carrier ∧
      (F.curve x (travel (W := W) g c ε x.val t)).val ∈ keptBand g c ε δ i := by
  let τ := travel (W := W) g c ε x.val
  have ct : Continuous τ := by unfold τ travel; fun_prop
  let T := {v : Time | τ v ∈ (F.interval x).carrier ∧
    (F.curve x (τ v)).val ∈ keptBand g c ε δ i}
  let := W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
  have cl : IsClosed (i '' {z | r z.val ≤ δ}) := by
    have cr : Continuous (fun z : block k q b => r z.val) := by unfold r; fun_prop
    exact ((isClosed_le cr continuous_const).isCompact.image P.inner.continuous).isClosed
  have openT : IsOpen T := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    obtain ⟨life,hk⟩ := (show τ v ∈ (F.interval x).carrier ∧
      (F.curve x (τ v)).val ∈ keptBand g c ε δ i from hv)
    let y := F.curve x (τ v)
    by_cases he : y.val ∈ i '' {z | r z.val ≤ δ}
    · obtain ⟨z,hz,ez⟩ := he
      have dz : δ ≤ r z.val := le_of_not_gt (fun h => hk.2 ⟨z,h,ez⟩)
      obtain ⟨u,hu⟩ := onRay z (hd.trans_le dz)
      have e : y.val = i (rayPoint u ⟨_,z.property.1⟩ (hd.trans_le dz) z.property.2) :=
        ez.symm.trans (congrArg i hu)
      obtain ⟨shift,law⟩ := Flow.flow.2.2.1 J.E B X F H.maximal x _ life
      apply Eventually.of_forall
      intro w
      obtain ⟨hw,ew⟩ := H.model _ _ w _ _ dz y e
      have time : τ v + travel (W := W) g c ε y.val w = τ w := by
        unfold travel
        rw [H.height x _ life]
        unfold τ travel
        ring
      have life' : τ v + travel (W := W) g c ε y.val w ∈ (F.interval x).carrier :=
        show _ from (shift ▸ hw : travel (W := W) g c ε y.val w ∈
          {t | τ v + t ∈ (F.interval x).carrier})
      have eq := law _ life'
      rw [time] at eq life'
      refine ⟨life',?_⟩
      rw [← eq,ew]
      exact P.rayMem _ _ dz _ _
    · have cy : ContinuousAt (fun w => (F.curve x (τ w)).val) v :=
        continuousAt_subtype_val.comp ((curveCont H.maximal x life).comp ct.continuousAt)
      filter_upwards [ct.continuousAt.eventually ((F.interval x).isOpen.eventually_mem life),
        cy.eventually (cl.isOpen_compl.eventually_mem he)] with w hw haway
      have clock : g (F.curve x (τ w)).val = c + ε*w.val := by
        rw [H.height x _ hw]
        unfold τ travel
        ring
      refine ⟨hw,⟨by nlinarith [P.ep,w.property.1],by nlinarith [P.ep,w.property.2]⟩,?_⟩
      rintro ⟨z,(hz : r z.val < δ),ez⟩
      exact haway ⟨z,hz.le,ez⟩
  let v : Time := ⟨(g x.val-c)/ε,(le_div_iff₀ P.ep).mpr (by linarith [hx.1.1]),
    (div_le_iff₀ P.ep).mpr (by linarith [hx.1.2])⟩
  have hv : τ v = 0 := by
    change c + ε*((g x.val-c)/ε) - g x.val = 0
    rw [mul_div_cancel₀ _ P.ep.ne',add_sub_cancel,sub_self]
  let : PreconnectedSpace Time := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have all : T = univ := IsClopen.eq_univ ⟨(H.closedReturn x).preimage ct,openT⟩
    ⟨v,by dsimp [T]; rw [hv,(H.maximal x).2.1]; exact ⟨(H.maximal x).1,hx⟩⟩
  exact all.symm.subset (mem_univ t)

include P H in
lemma motion (hg : IsSmoothReal W.smooth g) (hd : 0 < δ) (db : δ ≤ b) :
    Nonempty (Motion W g c ε δ i) := by
  classical
  let K := keptBand g c ε δ i
  let τ := travel (W := W) g c ε
  let m := fun x : W.X => fun t : Time =>
    if h : x ∈ U then (F.curve ⟨x,h⟩ (τ x t)).val else x
  have eq (x : U) (t) : m x.val t = (F.curve x (τ x.val t)).val := by simp [m,x.property]
  have smooth (x : U) (hx : x.val ∈ K) (t) :
      FlowSmoothAt J.E F (τ x.val t,x) :=
    (Flow.flow.2.1 J.E B X F H.maximal).2 _ (H.reach P hd db x hx t).1
  have clock (x : U) (hx : x.val ∈ K) (t) :
      g (F.curve x (τ x.val t)).val = c + ε*t.val := by
    rw [H.height _ _ (H.reach P hd db x hx t).1]
    unfold travel
    ring
  refine ⟨⟨m,?_,?_,?_,?_,?_,?_⟩⟩
  · have ct : Continuous (fun z : W.X × Time => τ z.1 z.2) := by
      have := HandleBlock.scalarCont hg
      unfold τ travel
      fun_prop
    rintro ⟨x,t⟩ ⟨hx,_⟩
    let z : U := ⟨x,H.subset hx⟩
    apply ContinuousAt.continuousWithinAt
    let : Nonempty U := ⟨z⟩
    let j := Function.invFun (Subtype.val : U → W.X)
    have bj (v : U) : j v.val = v := Function.leftInverse_invFun Subtype.val_injective v
    have cj : ContinuousAt j x := IsInducing.subtypeVal.continuousAt_iff.mpr
      (continuousAt_id.congr (by
        filter_upwards [J.o.mem_nhds z.property] with y hy
        exact (congrArg Subtype.val (bj ⟨y,hy⟩)).symm))
    have cs : ContinuousAt (fun p : W.X × Time => (τ p.1 p.2,j p.1)) (x,t) :=
      ct.continuousAt.prodMk_nhds (cj.tendsto.comp (continuousAt_fst (p := (x,t))).tendsto)
    have h : ContinuousAt (flow F) (τ x t,j x) := by
      rw [show j x = z from bj z]
      exact (smooth z hx t).1
    refine (continuousAt_subtype_val.comp (h.comp (f := fun p : W.X × Time => (τ p.1 p.2,j p.1)) cs)).congr ?_
    filter_upwards [continuousAt_fst.eventually (J.o.eventually_mem z.property)] with y hy
    change (F.curve (j y.1) (τ y.1 y.2)).val = m y.1 y.2
    rw [show j y.1 = ⟨y.1,hy⟩ from bj ⟨y.1,hy⟩]
    exact (eq ⟨_,hy⟩ _).symm
  · intro x hx t
    let z : U := ⟨x,H.subset hx⟩
    rw [show m x t = _ from eq z t]
    exact (H.reach P hd db z hx t).2
  · intro x hx t
    let z : U := ⟨x,H.subset hx⟩
    rw [show m x t = _ from eq z t]
    exact clock z hx t
  · intro x hx t v hv
    let z : U := ⟨x,H.subset hx⟩
    rw [show m x t = _ from eq z t,eq]
    have tm : τ (F.curve z (τ z.val t)).val v = -τ z.val t := by
      change c + ε*v.val - g (F.curve z (τ z.val t)).val = -τ z.val t
      rw [clock z hx t]
      change c + ε*v.val - (c + ε*t.val) = -(c + ε*t.val - g x)
      linarith
    rw [tm,(reverseTime H.maximal z (H.reach P hd db z hx t).1).2]
  · intro n s h t x mem ph pt
    let y : s → U := fun w => ⟨h w,H.subset (mem w)⟩
    have hy := (J.plots _ n s y x rfl).mpr ph
    have time : ambient id s (fun w => τ (h w) (t w)) x := by
      obtain ⟨V,o,mv,G,sg,e⟩ := pt
      obtain ⟨A,o',ma,B,sb,e'⟩ := RegularSlab.scalarPlot hg ph
      refine ⟨V ∩ A,o.inter o',⟨mv,ma⟩,fun w => c + ε*G w - B w,
        (contDiffOn_const.add (contDiffOn_const.mul (sg.mono inter_subset_left))).sub
          (sb.mono inter_subset_right),?_⟩
      filter_upwards [e,e'] with w hw hw'
      exact congrArg₂ (· - ·) (congrArg (fun r => c + ε*r) hw) hw'
    have q := RegularSlab.flowPlot time hy (smooth (y x) (mem x) (t x))
    have he : (fun w => m (h w) (t w)) =
        Subtype.val ∘ (fun w => F.curve (y w) (τ (h w) (t w))) :=
      funext fun w => eq (y w) _
    rw [he]
    exact (J.plots _ n s _ x rfl).mp q
  · intro u t v s hs hb ds
    let z : U := ⟨_,H.subset (P.rayMem hs hb ds u t)⟩
    exact (eq z v).trans (H.model u t v hs hb ds z rfl).2

end Passage
end Reach

section Local
open HandleBlock QuadraticData SmoothHandle
open scoped ContDiff
variable {W : Body.{u} (d+1)} {g : W.X → ℝ} {p : W.X} {b δ ε : ℝ}
  {i : block k q b → W.X}

lemma scaleCoords (ep : 0 < ε) (z : QuadraticData.Plane k q) :
    coords (Real.sqrt ε • z) = ((coords z).1, ε * QuadraticData.f z, ε^2 * r z) := by
  have hp := Real.sqrt_pos.mpr ep
  have dir {n : ℕ} (x : V n) :
      ‖Real.sqrt ε • x‖⁻¹ • (Real.sqrt ε • x) = ‖x‖⁻¹ • x := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,smul_smul,mul_inv_rev,
      mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]
  obtain ⟨x,y⟩ := z
  simp only [QuadraticData.coords,Prod.smul_mk,dir,QuadraticData.f,r,scale_sq ep.le,Prod.mk.injEq,true_and]
  constructor <;> ring

lemma compactBand [CompactSpace W.X] (L : LocalModel W.smooth g p k q)
    (hg : IsSmoothReal W.smooth g) (ep : 0 < ε) (hd : 0 < δ) (db : δ ≤ b)
    (coord : ∀ z, i z ∈ L.e.source ∧ L.e (i z) = Real.sqrt ε • z.val) :
    IsCompact (keptBand g (g p) ε δ i) ∧ p ∉ keptBand g (g p) ε δ i := by
  let A := {x | x ∈ L.e.source ∧ r (L.e x) < ε^2 * δ}
  have op : IsOpen A := L.e.isOpen_inter_preimage (s := {w | r w < ε^2 * δ})
    (isOpen_lt (by unfold r; fun_prop) continuous_const)
  have eq : keptBand g (g p) ε δ i = slab g (g p-ε) (g p+ε) \ A := by
    ext x
    apply and_congr_right
    intro hx
    apply not_congr
    constructor
    · rintro ⟨z,(hz : r z.val < δ),rfl⟩
      refine ⟨(coord z).1,?_⟩
      rw [(coord z).2,show r (Real.sqrt ε • z.val) = ε^2 * r z.val from
        congrArg (fun w => w.2.2) (scaleCoords ep z.val)]
      exact mul_lt_mul_of_pos_left hz (by positivity)
    · rintro ⟨hs,hr⟩
      let z := (Real.sqrt ε)⁻¹ • L.e x
      have ez : Real.sqrt ε • z = L.e x := smul_inv_smul₀ (by positivity) _
      have e := scaleCoords ep z
      rw [ez] at e
      have h₁ : QuadraticData.f (L.e x) = ε * QuadraticData.f z := congrArg (fun w => w.2.1) e
      have h₂ : r (L.e x) = ε^2 * r z := congrArg (fun w => w.2.2) e
      have hz : r z < δ := lt_of_mul_lt_mul_left (h₂.symm.trans_lt hr) (sq_nonneg _)
      have he : g x = g p + ε * QuadraticData.f z := by
        rw [← h₁,L.form x hs]; unfold QuadraticData.f; ring
      have ht : QuadraticData.f z ∈ Time := by
        constructor
        · apply le_of_mul_le_mul_left _ ep; linarith [hx.1]
        · apply le_of_mul_le_mul_left _ ep; linarith [hx.2]
      let y : block k q b := ⟨z,ht,hz.le.trans db⟩
      exact ⟨y,hz,L.e.injOn (coord y).1 hs ((coord y).2.trans ez)⟩
  rw [eq]
  refine ⟨((isClosed_Icc.preimage (HandleBlock.scalarCont hg)).sdiff op).isCompact,
    fun h => h.2 ⟨L.center,?_⟩⟩
  rw [L.zero]
  simpa [r] using (show 0 < ε^2*δ by positivity)

def velocity (z : QuadraticData.Plane k q) := fderiv ℝ (@recover k q) (coords z) (0,1,0)

lemma orbitSmooth (u : Rim k q) {s : ℝ} (hs : 0 < s) :
    ContDiff ℝ ∞ (fun t : ℝ => recover (dirs u,t,s)) :=
  (Quadratic.smooth_recover k q).comp_contDiff
    (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const)) (fun _ => hs)

lemma orbitDeriv (u : Rim k q) {s : ℝ} (hs : 0 < s) (t : ℝ) :
    HasDerivAt (fun v => recover (dirs u,v,s)) (velocity (recover (dirs u,t,s))) t := by
  unfold velocity
  rw [Quadratic.coords_recover _ _ _ hs]
  have h := (Quadratic.smooth_recover k q).contDiffAt
    ((isOpen_lt continuous_const continuous_snd.snd).mem_nhds
      (show (dirs u,t,s) ∈ {z : QuadraticData.Plane k q × ℝ × ℝ | 0 < z.2.2} from hs))
  exact (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t (dirs u)).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s)))

lemma unitVelocity (z : QuadraticData.Plane k q) (hz : 0 < r z) (c : ℝ) :
    fderiv ℝ (fun w : QuadraticData.Plane k q => c - ‖w.1‖^2 + ‖w.2‖^2) z (velocity z) = 1 := by
  obtain ⟨hx,hy,he⟩ := Quadratic.recover_coords z hz
  let u : Rim k q := (⟨_,hx⟩,⟨_,hy⟩)
  let A := fun w : QuadraticData.Plane k q => c - ‖w.1‖^2 + ‖w.2‖^2
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ)
  have h := ((hA.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt _
    (orbitDeriv u hz (QuadraticData.f z))
  have ee : A ∘ (fun v => recover (dirs u,v,r z)) = fun t : ℝ => c+t := by
    funext t
    have h : QuadraticData.f (recover (dirs u,t,r z)) = t :=
      congrArg (fun w => w.2.1) (Quadratic.coords_recover u t _ hz)
    unfold QuadraticData.f at h
    dsimp only [Function.comp_apply,A]
    linarith
  rw [ee,show recover (dirs u,QuadraticData.f z,r z) = z from he] at h
  exact h.unique ((hasDerivAt_id' _).const_add c)

lemma velocitySmooth (k q : ℕ) :
    ContDiffOn ℝ ∞ (@velocity k q) {z | 0 < r z} := by
  have hr := (Quadratic.smooth_recover k q).fderiv_of_isOpen (m := ∞)
    (isOpen_lt continuous_const continuous_snd.snd) (by simp)
  exact (hr.comp (Quadratic.smooth_coords k q) (fun _ h => h)).clm_apply contDiffOn_const

end Local

section Lift
open HandleBlock QuadraticData SmoothHandle TangentBundleData VectorFieldData
  MaximalFlowData BundleOperationsData FrameData
open scoped ContDiff
variable {W : Body.{u} (d+1)} {g : W.X → ℝ} {p : W.X} {b δ ε : ℝ}
  {i : block k q b → W.X} {U : Set W.X} {L : LocalModel W.smooth g p k q}
  {J : SmoothHandle.Field.Induced W.smooth U}
  {B : TangentBundleStructure J.E} {X : SmoothField B} {F : CurveFamily U}

def shellBand (δ : ℝ) (i : block k q b → W.X) : Set W.X :=
  i '' {z | δ ≤ r z.val}

/-- On an open set covering the retained part of the model, the
coordinate speed is obtained by differentiating the inverse Morse chart. -/
structure Adapted (J : SmoothHandle.Field.Induced W.smooth U)
    {B : TangentBundleStructure J.E} (X : SmoothField B)
    (L : LocalModel W.smooth g p k q) (δ : ℝ) (i : block k q b → W.X) where
  e : ModelChart (d+1) .euclidean U
  mem : e ∈ J.E.smoothStructure.val
  j : QuadraticData.Plane k q → Euclidean (d+1)
  smooth : ContDiffOn ℝ ∞ j L.e.target
  O : Set U
  op : IsOpen O
  cover : Subtype.val ⁻¹' shellBand δ i ⊆ O
  source : ∀ y ∈ O, y.val ∈ L.e.source ∧ y ∈ e.source
  eq : ∀ y ∈ O, j (L.e y.val) = (e y).val
  action : ∀ y (h : y ∈ O), B.fiberCoordinates.equiv e mem y (source y h).2 (X.val y) =
    fderiv ℝ j (L.e y.val) (velocity (L.e y.val))

lemma adapt (J : Field.Induced W.smooth U) (B : TangentBundleStructure J.E)
    (hne : Nonempty U) (L : LocalModel W.smooth g p k q)
    (Y : SmoothField B) (unit : ∀ x, Field.acts Y (g ∘ Subtype.val) x 1)
    (hd : 0 < δ) (ep : 0 < ε) (ei : IsEmbedding i)
    (co : ∀ z, i z ∈ L.e.source ∧ L.e (i z) = Real.sqrt ε • z.val) :
    ∃ X : SmoothField B, (∀ x, Field.acts X (g ∘ Subtype.val) x 1) ∧
      Nonempty (Adapted J X L δ i) := by
  classical
  let := W.smooth.topologicalManifold.hausdorff
  let := isCompact_iff_compactSpace.mp (Quadratic.compactBlock k q b)
  let A : Set U := Subtype.val ⁻¹' shellBand δ i
  let V : Set U := Subtype.val ⁻¹' {x | x ∈ L.e.source ∧ 0 < r (L.e x)}
  have hcA : IsClosed A := by
    have cr : Continuous (fun z : block k q b => r z.val) := by unfold r; fun_prop
    exact ((isClosed_le continuous_const cr).isCompact.image ei.continuous).isClosed.preimage
      continuous_subtype_val
  have hoV : IsOpen V :=
    (L.e.isOpen_inter_preimage (s := {w | 0 < r w})
      (isOpen_lt continuous_const (by unfold r; fun_prop))).preimage continuous_subtype_val
  have sub : A ⊆ V := by
    rintro x ⟨z,(hz : δ ≤ r z.val),eq⟩
    change x.val ∈ L.e.source ∧ 0 < r (L.e x.val)
    rw [← eq,(co z).2,show r (Real.sqrt ε • z.val) = ε^2*r z.val from
      congrArg (fun w => w.2.2) (scaleCoords ep z.val)]
    exact ⟨(co z).1,mul_pos (by positivity) (hd.trans_le hz)⟩
  obtain ⟨χ,hχ,_,⟨O,ho,ha,one⟩,sup⟩ := Partition.smoothCutoff J.E A V hcA hoV sub
  obtain ⟨c,hc,src,D,l,j,op,sl,sj,hl,hj⟩ := L.smooth
  let e := Field.restrictChart J.o hne c
  have mem := J.mem hne c hc
  let v := fun y => fderiv ℝ j (L.e y) (velocity (L.e y))
  obtain ⟨R⟩ := TangentResults.tangent.2 J.E B
  have sm : smoothSection R (fun x => χ x • liftVector B e (v ∘ Subtype.val) x) := by
    apply weighted R e χ hχ
    intro x hx
    obtain ⟨hs,hr⟩ := sup hx
    refine ⟨mem,J.source hne c hc x (src hs),J.pull (v := v) ?_⟩
    have he : VectorSmoothAt W.smooth.smoothStructure.val L.e x.val := by
      apply BundleOperations.vectorSmoothAt_of_chart W.smooth _ x.val c hc (src hs)
        D op (hl _ hs).1 l sl
      filter_upwards [L.e.open_source.mem_nhds hs] with y hy
      exact (hl y hy).2
    exact (he.postcompOn L.e.open_target (L.e.map_source hs)
      (sj.fderiv_of_isOpen L.e.open_target (by simp))).clm_apply
      (he.postcompOn (show IsOpen {w : QuadraticData.Plane k q | 0 < r w} from isOpen_lt continuous_const (by unfold r; fun_prop)) hr
        (velocitySmooth k q))
  obtain ⟨Z,ez⟩ := Field.asField R _ sm
  let ψ := fun x => 1 - χ x
  have hψ : IsSmoothReal J.E ψ := fun x =>
    ScalarContDiffAt.add (ScalarContDiffAt.const _ _ 1 _) (ScalarContDiffAt.neg (hχ x))
  let T : SmoothField B := ⟨fun x => ψ x • Y.val x,
    (TangentBundle.operations_smooth J.E B J.E id Y.val Y.val ψ).2 Y.smooth hψ⟩
  let X : SmoothField B := ⟨fun x => Z.val x + T.val x,
    (TangentBundle.operations_smooth J.E B J.E id Z.val T.val ψ).1 Z.smooth T.smooth⟩
  refine ⟨X,?_,?_⟩
  · intro x G hG
    have a₁ : (Z.val x).val G = χ x := by
      rw [ez]
      change χ x * (liftVector B e (v ∘ Subtype.val) x).val G = χ x
      by_cases hx : χ x = 0
      · rw [hx,zero_mul]
      obtain ⟨hs,hr⟩ := sup (subset_closure hx)
      obtain ⟨he,ht⟩ := HandleBlock.transport hc src op sl sj hl hj hs
        (fun w => g p - ‖w.1‖^2 + ‖w.2‖^2)
        ((contDiff_const.sub (contDiff_fst.norm_sq ℝ)).add (contDiff_snd.norm_sq ℝ))
        (r := g) (fun y hy => (L.form y hy).symm)
      rw [lift_eval B _ (J.extendsAt hne he) G hG]
      change χ x * fderiv ℝ _ (c x.val).val (v x.val) = χ x
      unfold v
      rw [ht,unitVelocity _ hr,mul_one]
    change (Z.val x).val G + ψ x * (Y.val x).val G = 1
    rw [a₁,unit x G hG]
    unfold ψ
    ring
  · have inside (x) (hx : x ∈ O) : x ∈ V :=
      sup (subset_closure (show χ x ≠ 0 by rw [one hx]; exact one_ne_zero))
    refine ⟨⟨e,mem,j,sj,O,ho,ha,fun x hx => ⟨(inside x hx).1,
      J.source hne c hc x (src (inside x hx).1)⟩,?_,?_⟩⟩
    · intro y hy
      have h := (inside y hy).1
      rw [hj _ (L.e.map_source h),L.e.left_inv h]
      rfl
    · intro y hy
      have h : y ∈ e.source := J.source hne c hc y (src (inside y hy).1)
      have eq : X.val y = liftVector B e (v ∘ Subtype.val) y := by
        change Z.val y + (1 - χ y) • Y.val y = _
        rw [ez]
        simp [one hy]
      rw [eq]
      simp [liftVector,h,show e ∈ J.E.smoothStructure.val from mem,v]


lemma thickenInterval {a b : ℝ} (ab : a ≤ b) {V : Set ℝ} (op : IsOpen V)
    (sub : Icc a b ⊆ V) :
    ∃ I : D13Unified.OpenTimeInterval, Icc a b ⊆ I.carrier ∧ I.carrier ⊆ V := by
  obtain ⟨l,m,hl,lo⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (op.mem_nhds (sub (left_mem_Icc.mpr ab)))
  obtain ⟨n,r,hr,hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (op.mem_nhds (sub (right_mem_Icc.mpr ab)))
  refine ⟨⟨⟨Ioo l r,⟨a,hl.1,ab.trans_lt hr.2⟩,ordConnected_Ioo⟩,isOpen_Ioo⟩,
    fun t ht => ⟨hl.1.trans_le ht.1,ht.2.trans_lt hr.2⟩,?_⟩
  intro t ht
  rcases le_total t a with h|h
  · exact lo ⟨ht.1,h.trans_lt hl.2⟩
  rcases le_total t b with h'|h'
  · exact sub ⟨h,h'⟩
  exact hi ⟨hr.1.trans_le h',ht.2⟩

lemma rayFlow (A : Adapted J X L δ i) (H : IsMaximalFamily X F)
    (ep : 0 < ε) (co : ∀ z, i z ∈ L.e.source ∧ L.e (i z) = Real.sqrt ε • z.val)
    (sub : shellBand δ i ⊆ U)
    (height : ∀ z, g (i z) = g p + ε*QuadraticData.f z.val)
    (u : Rim k q) (t v : Time) {s} (hs : 0 < s) (hb : s ≤ b) (ds : δ ≤ s)
    (x : U) (hx : x.val = i (rayPoint u t hs hb)) :
    travel (W := W) g (g p) ε x.val v ∈ (F.interval x).carrier ∧
      (F.curve x (travel (W := W) g (g p) ε x.val v)).val = i (rayPoint u v hs hb) := by
  classical
  let z := fun w : Time => rayPoint u w hs hb
  let a := ε*t.val
  let σ := ε^2*s
  have hσ : 0 < σ := by unfold σ; positivity
  let path := fun h : ℝ => recover (dirs u,a+h,σ)
  have smooth : ContDiff ℝ ∞ path :=
    (orbitSmooth u hσ).comp (contDiff_const.add contDiff_id)
  have deriv (h) : HasDerivAt path (velocity (path h)) h := by
    have e := (orbitDeriv u hσ (a+h)).scomp h ((hasDerivAt_id' h).const_add a)
    rw [one_smul] at e
    exact e
  have point (w : Time) (h) (eh : a+h = ε*w.val) :
      path h = L.e (i (z w)) := by
    have e := scaleCoords ep (z w).val
    have data : QuadraticData.coords (z w).val = (dirs u,w.val,s) :=
      Quadratic.coords_recover u w.val s hs
    rw [data,(rayData u w hs hb).1,(rayData u w hs hb).2] at e
    have rr : 0 < r (Real.sqrt ε • (z w).val) :=
      lt_of_lt_of_eq hσ (congrArg (fun w => w.2.2) e).symm
    unfold path
    rw [eh,(co _).2]
    exact (congrArg recover e.symm).trans (Quadratic.recover_coords _ rr).2.2
  let V := Subtype.val '' A.O
  have op : IsOpen V := J.o.isOpenEmbedding_subtypeVal.isOpenMap _ A.op
  let T := {h | path h ∈ L.e.target ∧ L.e.symm (path h) ∈ V}
  have ht : IsOpen T := (L.e.symm.isOpen_inter_preimage op).preimage smooth.continuous
  have band : Icc (-ε-a) (ε-a) ⊆ T := by
    intro h hh
    let w : Time := ⟨(a+h)/ε,(le_div_iff₀ ep).mpr (by linarith [hh.1]),
      (div_le_iff₀ ep).mpr (by linarith [hh.2])⟩
    have hw : a+h = ε*w.val := (mul_div_cancel₀ _ ep.ne').symm
    have mem : i (z w) ∈ shellBand δ i :=
      ⟨z w,ds.trans (rayData u w hs hb).2.ge,rfl⟩
    let y : U := ⟨_,sub mem⟩
    change path h ∈ L.e.target ∧ L.e.symm (path h) ∈ V
    rw [point w h hw,L.e.left_inv (co _).1]
    exact ⟨L.e.map_source (co _).1,y,A.cover mem,rfl⟩
  obtain ⟨I,inside,valid⟩ := thickenInterval (by linarith) ht band
  let : Nonempty U := ⟨x⟩
  let γ := fun h => Function.invFun (Subtype.val : U → W.X) (L.e.symm (path h))
  have val (h) (hh : h ∈ I.carrier) :
      γ h ∈ A.O ∧ (γ h).val = L.e.symm (path h) := by
    obtain ⟨y,hy,ey⟩ := (valid hh).2
    have e : γ h = y := by
      unfold γ
      rw [← ey]
      exact Function.leftInverse_invFun Subtype.val_injective _
    rw [e]
    exact ⟨hy,ey⟩
  have xy (h) (hh : h ∈ I.carrier) : L.e (γ h).val = path h := by
    rw [(val h hh).2,L.e.right_inv (valid hh).1]
  have chartsEq (h) (hh : h ∈ I.carrier) : (A.e (γ h)).val = A.j (path h) := by
    rw [← A.eq _ (val h hh).1,xy h hh]
  have integral : IntegralCurveData.IsIntegralCurveOn X I.carrier γ := by
    apply IntegralCurves.integral_of_chart X I.isOpen A.e A.mem _
      (fun h hh => (A.source (γ h) (val h hh).1).2)
    · exact (A.smooth.comp smooth.contDiffOn (fun _ h => (valid h).1)).congr chartsEq
    · intro h hh
      rw [A.action _ (val h hh).1,xy h hh]
      have dj := (A.smooth.contDiffAt (L.e.open_target.mem_nhds
        (valid hh).1)).differentiableAt (by simp)
      exact (dj.hasFDerivAt.comp_hasDerivAt h (deriv h)).congr_of_eventuallyEq
        ((I.isOpen.eventually_mem hh).mono chartsEq)
    · intro h hh
      apply ContinuousAt.continuousWithinAt
      apply IsInducing.subtypeVal.continuousAt_iff.mpr
      exact ((L.e.symm.continuousAt (valid hh).1).comp smooth.continuous.continuousAt).congr
        ((I.isOpen.eventually_mem hh).mono fun y hy => (val y hy).2.symm)
  have zer : 0 ∈ I.carrier := inside
    ⟨by unfold a; nlinarith [t.property.1],by unfold a; nlinarith [t.property.2]⟩
  have start : γ 0 = x := by
    apply Subtype.ext
    rw [(val _ zer).2,point t 0 (add_zero a),L.e.left_inv (co _).1]
    exact hx.symm
  let τ := travel (W := W) g (g p) ε x.val v
  have endEq : a + τ = ε*v.val := by
    unfold τ travel a
    rw [hx,height,(rayData _ _ _ _).1]
    ring
  have stop : τ ∈ I.carrier := inside
    ⟨by nlinarith [v.property.1],by nlinarith [v.property.2]⟩
  obtain ⟨life,eq⟩ := (H x).2.2.2 I γ zer start integral
  refine ⟨life stop,?_⟩
  change (F.curve x τ).val = _
  rw [eq stop,(val _ stop).2,point v τ endEq,L.e.left_inv (co _).1]

lemma buildMotion {D : Closed.{u} d} {a : Framing D k q}
    {ρ : ℝ} (I : Input L ε ρ) (C : Cut L ε) (P : Foot W g (g p) ε i a)
    (hd : 0 < δ) (db : δ ≤ b)
    (co : ∀ z, i z ∈ L.e.source ∧ L.e (i z) = Real.sqrt ε • z.val)
    [CompactSpace W.X] :
    Nonempty (Motion W g (g p) ε δ i) := by
  let := W.smooth.topologicalManifold.hausdorff
  obtain ⟨compact,exclude⟩ := compactBand L I.smooth I.pos hd db co
  let U := g ⁻¹' Ioo (g p - ρ) (g p + ρ) \ {p}
  have ho : IsOpen U := (isOpen_Ioo.preimage (scalarCont I.smooth)).sdiff isClosed_singleton
  have sub : keptBand g (g p) ε δ i ⊆ U := by
    intro x hx
    refine ⟨⟨by linarith [hx.1.1,I.small],by linarith [hx.1.2,I.small]⟩,?_⟩
    rintro rfl
    exact exclude hx
  have reg (x : W.X) (hx : x ∈ U) := I.regular x ⟨hx.1.1.le,hx.1.2.le⟩
  have disj : Disjoint U (boundary W.smooth) := disjoint_left.mpr fun x hx => (reg x hx).1
  obtain ⟨J⟩ := Field.inducedExists ho disj
  obtain ⟨B⟩ := TangentResults.tangent.1 J.E
  obtain ⟨Y,unit,_⟩ := Field.build J I C (fun x h => x.property.2 ((reg x.val x.property).2 h)) B
  by_cases hne : Nonempty U
  · obtain ⟨X,norm,⟨A⟩⟩ := adapt J B hne L Y unit hd I.pos P.inner co
    obtain ⟨F,H⟩ := MaximalFlow.maximal_family_exists J.E B X
    have shellSub : shellBand δ i ⊆ U := by
      rintro x ⟨z,hz,rfl⟩
      obtain ⟨u,hu⟩ := onRay z (hd.trans_le hz)
      rw [hu]
      exact sub (P.rayMem _ _ hz _ _)
    have pass : Passage J X F g (g p) ε δ i := by
      refine ⟨H,compact,sub,?_,rayFlow A H I.pos co shellSub P.clock⟩
      intro x t ht
      have speed (s) (hs : s ∈ (F.interval x).carrier) :
          HasDerivAt (fun r => g (F.curve x r).val) 1 s :=
        Field.along H hs (norm _) (HandleBlock.extension (J.smooth I.smooth) _)
      have zero (s) (hs : s ∈ (F.interval x).carrier) :
          HasDerivAt (fun r => g (F.curve x r).val - r) 0 s := by
        have e := (speed s hs).sub (hasDerivAt_id' s)
        rw [sub_self] at e
        exact e
      have eq := (F.interval x).ordConnected.convex.norm_image_sub_le_of_norm_deriv_le
        (f := fun r => g (F.curve x r).val - r) (C := 0)
        (fun s hs => (zero s hs).differentiableAt)
        (fun s hs => by rw [(zero s hs).deriv,norm_zero]) (H x).1 ht
      simpa [(H x).2.1,sub_eq_zero,sub_eq_iff_eq_add] using eq
    exact pass.motion P I.smooth hd db
  · obtain ⟨F,H⟩ := MaximalFlow.maximal_family_exists J.E B Y
    have pass : Passage J Y F g (g p) ε δ i := by
      refine ⟨H,compact,sub,fun x => (hne ⟨x⟩).elim,?_⟩
      intro u t v s hs hb ds x
      exact (hne ⟨x⟩).elim
    exact pass.motion P I.smooth hd db

end Lift

/-- Local geometric step. The radius may shrink so
that the model and the rounding fit in the isolated critical band. -/
lemma criticalPiece (h : Relative J f) {p : C.W.X} {r : ℝ} (pos : 0 < r)
    (low : 0 < f p - r) (high : f p + r < 1)
    (idx : HasIndex C.W.smooth f p k)
    (only : ∀ x ∈ slab f (f p-r) (f p+r), IsCritical C.W.smooth f x → x = p) :
    ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ∃ (q : ℕ) (L M : Closed.{u} d) (D : Cobordism L M)
      (a : Framing L k q), Nonempty (Placement C.W f (f p-ε) (f p+ε) D) ∧
        Nonempty (Trace a D) := by
  let := C.compact
  have crit : IsCritical C.W.smooth f p := by
    obtain ⟨c,g,_,hh,_⟩ := idx
    exact ⟨c,g,hh.1⟩
  have interior : ∀ x ∈ slab f (f p-r) (f p+r), x ∉ boundary C.W.smooth ∧
      (IsCritical C.W.smooth f x → x = p) := by
    intro x hx
    refine ⟨fun hb => ?_,only x hx⟩
    rcases ends h x hb with e|e
    · exact (low.trans_le hx.1).ne e.1.symm
    · exact (hx.2.trans_lt high).ne e.1
  obtain ⟨q,dim,model,ev⟩ := HandleBlock.construct C.W.smooth f p r h.1.1
    (h.1.2 p crit) idx pos (isClosed_Icc.preimage (HandleBlock.scalarCont h.1.1)).isCompact
    interior
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε,ep,⟨er,block,shell,seam,field,_,_⟩,fit⟩ :=
    (hp.and (ev.and (HandleBlock.eventuallyFits model))).exists
  have I : SmoothHandle.Input model ε r := ⟨dim,h.1.1,ep,er,
    (isClosed_Icc.preimage (HandleBlock.scalarCont h.1.1)).isCompact,interior,block,shell,seam,field⟩
  obtain ⟨cut,stages,attached,_⟩ := SmoothHandle.construct model ε r I
  have lo (x) (e : f x = f p-ε) (hc : IsCritical C.W.smooth f x) : False := by
    have hx := only x ⟨by linarith,by linarith⟩ hc
    subst x
    linarith
  have hi (x) (e : f x = f p+ε) (hc : IsCritical C.W.smooth f x) : False := by
    have hx := only x ⟨by linarith,by linarith⟩ hc
    subst x
    linarith
  obtain ⟨L,M,D,⟨P⟩,⟨collars⟩⟩ := placeBand h (by linarith : 0 < f p-ε)
    (by linarith : f p-ε < f p+ε) (by linarith) lo hi
  let w := stages.A.i ∘ attached.foot
  have mw (z) : matchesAt (wallPlots k q) (charts C.W.smooth) w z := by
    intro n s g x hx
    exact (attached.step.foot.2.2.2 z n s g x hx).trans
      (stages.A.induced _ n s (attached.foot ∘ g) x rfl)
  have height (z) : f (w z) = f p-ε := by
    unfold w
    rw [Function.comp_apply,attached.wallMap]
    exact (block.wallEq _).mpr (mem_range_self z)
  obtain ⟨a,foot⟩ := levelFraming (C := C) P dim w
    (stages.A.emb.comp attached.step.foot.2.2.1) mw height
  obtain ⟨i,ei,mi,coord,heightQ⟩ := scaledBlock (C := C) model ep fit
    (show (5:ℝ)/16 ≤ 1 by norm_num)
  have bottom (z : Wall k q) : ∃ u, u.val = QuadraticData.bottom (5/16) z ∧
      i u = P.j (D.incoming.map (a.a z)) := by
    have mem := (Quadratic.bottom_range (k := k) (q := q)
      (show (0:ℝ) < 5/16 by norm_num)).subset (mem_range_self z)
    let u : QuadraticData.block k q (5/16) := ⟨_,mem.1⟩
    refine ⟨u,rfl,?_⟩
    rw [foot,show w z = _ from attached.wallMap z,← model.e.left_inv (coord u).1,
      (coord u).2,rescaleBottom ep z]
    rfl
  obtain ⟨N,E,⟨G⟩⟩ := Surgery.gluingAllIndices a (show (0:ℝ) < 5/16 by norm_num)
  have hb : (0:ℝ) < 5/16 := by norm_num
  obtain ⟨em,sm⟩ := faceTest D.incoming
  let base : Foot C.W f (f p) ε i a := {
    j := P.j ∘ D.incoming.map
    emb := P.emb.comp em
    smooth := fun z n s u x hx => (sm _ n s u x hx).trans (P.smooth _ n s (D.incoming.map ∘ u) x rfl)
    image := P.low
    hb := hb
    low := by
      intro w
      obtain ⟨z,ez,eq⟩ := bottom w
      exact (congrArg i (show Quadratic.low hb w = z from Subtype.ext ez.symm)).trans eq
    inner := ei
    clock := heightQ
    ep := ep }
  have hd := sub_pos.mpr G.small.2
  obtain ⟨R⟩ := buildMotion I cut base hd (sub_le_self _ G.small.1.le) coord
  obtain ⟨X⟩ := base.exterior R h.1.1 G hd le_rfl
  obtain ⟨Q⟩ := placeExterior ep ei mi heightQ X
  obtain ⟨T,_⟩ := Surgery.ModelTrace.modelTrace G
  exact ⟨ε,ep,er,q,L,N,E,a,⟨Q⟩,⟨T⟩⟩

lemma assemble (h : Relative J f) {l t : ℝ} {L : List (C.W.X × ℕ)}
    {bound : C.W.X → ℝ} (st : Steps C.W.smooth f bound 1 l L)
    (ht : 0 ≤ t) (tl : t ≤ l)
    (gap : ∀ x ∈ slab f t l, ¬ IsCritical C.W.smooth f x) :
    Chain C.W f t 1 (L.map Prod.snd) ((L.map Prod.snd).reverse.map (fun i => d+1-i)) := by
  induction st generalizing t with
  | @finish l lt _ _ free =>
    apply regularPiece h ht le_rfl (tl.trans_lt lt)
    intro x hx
    rcases le_total (f x) l with e|e
    · exact gap x ⟨hx.1,e⟩
    · exact free x ⟨e,hx.2⟩
  | @next l p k r tail pos _ gl ub _ _ free crit idx only _ ih =>
    obtain ⟨ε,ep,er,q,L,M,D,a,⟨P⟩,⟨T⟩⟩ :=
      criticalPiece h pos ((ht.trans tl).trans_lt gl) ub idx only
    have dim := a.dim
    obtain ⟨U,hu⟩ := Surgery.dualTrace T
    have before : ∀ x ∈ slab f t (f p-ε), ¬ IsCritical C.W.smooth f x := by
      intro x hx hc
      rcases le_total (f x) l with e|e
      · exact gap x ⟨hx.1,e⟩ hc
      rcases le_total (f x) (f p-r) with e'|e'
      · exact free x ⟨e,e'⟩ hc
      have eq := only x ⟨e',hx.2.trans (by linarith)⟩ hc
      subst x
      linarith [show f p ≤ f p-ε from hx.2]
    have after : ∀ x ∈ slab f (f p+ε) (f p+r), ¬ IsCritical C.W.smooth f x := by
      intro x hx hc
      have eq := only x ⟨le_trans (by linarith) hx.1,hx.2⟩ hc
      subst x
      linarith [show f p+ε ≤ f p from hx.1]
    have left := regularPiece h ht (show f p-ε ≤ 1 by linarith) (by linarith) before
    have mid : Chain C.W f (f p-ε) (f p+ε) [k] [q] :=
      .surgery P T U hu p ⟨by linarith,by linarith⟩
        (fun x hx => only x ⟨le_trans (by linarith) hx.1,hx.2.trans (by linarith)⟩)
        idx (index_flip h.1 idx dim)
    have right := ih (show 0 ≤ f p+ε by linarith) (by linarith) after
    have lo : IsRegularLevel C.W.smooth f (f p-ε) :=
      reg h.1.1 (fun x (e : f x = f p-ε) => before x ⟨by linarith,e.le⟩)
    have hi : IsRegularLevel C.W.smooth f (f p+ε) :=
      reg h.1.1 (fun x (e : f x = f p+ε) => after x ⟨e.ge,by linarith⟩)
    simpa [show d+1-k = q by omega] using Chain.join lo left (Chain.join hi mid right)

theorem factor : factorType.{u} := by
  intro d A B C J
  obtain ⟨f,hm,hs,bounds,hl,hr⟩ := Decomposition.chooseMorse J
  have h : Relative J f := ⟨hm,hs,bounds,hl,hr⟩
  have low (x) (hx : IsCritical C.W.smooth f x) : 0 < f x :=
    lt_of_le_of_ne (bounds x).1 (fun e => endRegular hl x e.symm hx)
  have high (x) (hx : IsCritical C.W.smooth f x) : f x < 1 :=
    lt_of_le_of_ne (bounds x).2 (fun e => endRegular hr x (sub_eq_zero.mpr e.symm)
      (reflectCritical hx))
  obtain ⟨L,_,_,st⟩ := build hm hs high (bound := fun _ => 1) (fun _ _ => one_pos)
    {x | IsCritical C.W.smooth f x} 0 zero_lt_one
    (fun x => ⟨fun hc => ⟨hc,(bounds x).1⟩,And.left⟩) low
  exact ⟨f,_,h,reverseRelative h,assemble h st le_rfl le_rfl
    (fun x hx hc => (low x hc).not_ge hx.2)⟩

end JointTopology.Factor
