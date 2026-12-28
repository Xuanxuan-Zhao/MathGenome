import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DGlue
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SRim
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.TransversePreimage
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.SmoothMaps

/-!
## Absorbing the regular strip at a marked lower cut

For the reordering in paper.tex 5083–5121, the lower cut may have a regular
extension. The markings on both ends must survive its removal.

* Extend the inverse coordinates of the closed strip. A Whitney embedding
  of the body allows Euclidean extension of each coordinate, and a tubular
  retraction returns the base coordinate to the closed level.
* At height zero the coordinate map has a smooth right inverse on a closed
  half neighborhood. Uniqueness of derivatives there gives a surjective
  differential. Local inversion and compactness give a single signed band.
* Stretch height on the old side of that band, sending zero to one and
  leaving the lower part fixed. The resulting map on the cut is bijective,
  and it preserves and reflects smooth plots right up to the boundary.
-/

noncomputable section
namespace JointTopology.Surgery.Strip
open HandleData SurgeryData ReorderData Set Topology Filter SmoothManifolds ModelData
  RelativeManifoldApproximation RelativeManifoldApproximationData Radial
open scoped ContDiff
universe u
variable {d k q : ℕ} {L M : Closed.{u} d} {W Y : Body.{u} (d+1)}
  {F : Face W L} {G : Face Y M} {f : W.X → Y.X} {ms : List (Mark L Y k q)}

theorem cutCompact [CompactSpace W.X] (b : Batch F k q G f ms) : CompactSpace Y.X := by
  induction b with
  | start G f hf h =>
    obtain ⟨hs,_,_,_,hr⟩ := hf
    apply isCompact_univ_iff.mp
    rw [← hr.surjective.range_eq]
    exact isCompact_range (continuous_iff_continuousAt.mpr fun x => (hs x).1)
  | add prev a b step _ _ _ ih =>
    have disk (n : ℕ) : CompactSpace (Disk n) := by
      apply isCompact_iff_compactSpace.mp
      simpa [Metric.closedBall] using! isCompact_closedBall (0 : V n) 1
    let := disk k
    let := disk q
    apply isCompact_univ_iff.mp
    rw [← step.glue.quotientMap.surjective.range_eq]
    exact isCompact_range step.glue.quotientMap.continuous

theorem embeddingPlots {n m : ℕ} {A : Body.{u} n} {B : Body.{u} m}
    {i : A.X → B.X} (h : IsSmoothEmbedding A.smooth B.smooth i) :
    IsEmbedding i ∧ ∀ x, matchesAt (charts A.smooth) (charts B.smooth) i x := by
  obtain ⟨e,he⟩ := h.2.2.2
  have hi : IsEmbedding i := by
    rw [show i = Subtype.val ∘ e from funext fun z => (he z).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨hi,?_⟩
  intro _ l s p z _
  obtain ⟨a,ha,hx⟩ := A.smooth.smoothStructure.property.1.1 (p z)
  obtain ⟨b,hb,hy⟩ := B.smooth.smoothStructure.property.1.1 (i (p z))
  constructor
  · intro hp
    refine ⟨(h.1 _).1.comp hp.1,?_⟩
    intro c hc hm
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp (h := p) ((h.1 _).2 a ha c hc hx hm) hp.1 rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (a (p y)).val) z
        from hp.2 a ha hx)
  · intro hp
    have cp := hi.isInducing.continuousAt_iff.mpr (show ContinuousAt (i ∘ p) z from hp.1)
    refine ⟨cp,?_⟩
    intro c hc hm
    have r := TransversePreimage.immersion_coordinate_retraction _ _ _ h.1 (p z)
      (h.2.2.1 (p z)) c b hc hb hm hy
    exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (b (i (p y))).val) z
        from hp.2 b hb hy)

theorem ambientModel (Y : Body.{u} (d+1)) :
    ∃ j : Y.X → Euc (2*(d+1)+1), IsEmbedding j ∧
      ∀ n (s : Set (Euc n)) (p : s → Y.X) z, charts Y.smooth s p z ↔ ambient j s p z := by
  obtain ⟨j,hj,hi,_,hh⟩ := ProperWhitney.exists_proper_embedding Y.smooth
  obtain ⟨E,hE⟩ := standardEuclidean_exists (2*(d+1)+1)
  have he := euclideanImmersion_isSmoothEmbedding Y.smooth E hE j hj hi hh
  obtain ⟨e,heq⟩ := hh
  have emb : IsEmbedding j := by
    rw [show j = Subtype.val ∘ e from funext fun z => (heq z).symm]
    exact IsEmbedding.subtypeVal.comp e.isEmbedding
  refine ⟨j,emb,?_⟩
  intro n s p z
  constructor
  · intro hp
    obtain ⟨a,ha,hx⟩ := Y.smooth.smoothStructure.property.1.1 (p z)
    exact LocalCoordinateExtension.comp
      (LocalCoordinateExtension.precomp ((hj.1 _).2 a ha hx) hp.1 rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (fun y => (a (p y)).val) z
        from hp.2 a ha hx)
  · intro hp
    have cp : ContinuousAt p z := by
      obtain ⟨U,o,hx,g,hg,e⟩ := hp
      exact emb.continuousAt_iff.mpr (((hg.continuousOn.continuousAt
        (o.mem_nhds hx)).comp continuous_subtype_val.continuousAt).congr e)
    refine ⟨cp,?_⟩
    intro c hc hm
    have r := TransversePreimage.immersion_coordinate_retraction _ _ _ he.1 (p z)
      (he.2.2.1 (p z)) c _ hc hE hm (mem_univ _)
    exact LocalCoordinateExtension.comp (LocalCoordinateExtension.precomp r cp rfl)
      (show MapData.LocalCoordinateExtension ⊤ Subtype.val (j ∘ p) z from hp)

/-- Read strip coordinates smoothly on a neighborhood, including points on
the old side of the seam. No smooth compatibility across the seam is assumed. -/
structure Readout (s : Layer W Y L) where
  read : Y.X → L.X × ℝ
  region : Set Y.X
  op : IsOpen region
  mem : ∀ p, s.strip p ∈ region
  eq : ∀ p, read (s.strip p) = (p.1,p.2.val)
  plots : ∀ {n} {D : Set (Euc n)} {f : D → Y.X} {z : D}, f z ∈ region →
    charts Y.smooth D f z →
    pair (charts L.smooth) (ambient id) D (read ∘ f) z

theorem readout [Nonempty L.X] (s : Layer W Y L) : Nonempty (Readout s) := by
  classical
  let := L.closed.1
  obtain ⟨j,hj,tj⟩ := ambientModel Y
  obtain ⟨P⟩ := presentation L
  let i := j ∘ s.strip
  have test (n) (D : Set (Euc n)) (p : D → L.X × unitInterval) z
      (h : ambient i D p z) :=
    (s.product (p z) n D p z rfl).mpr ((tj n D (s.strip ∘ p) z).mpr h)
  have hi : IsEmbedding i := hj.comp s.stripEmb
  let e := hi.toHomeomorph
  let := isCompact_iff_compactSpace.mp (isCompact_range hi.continuous)
  have lift (n) (D : Set (Euc n)) (p : D → range i) z
      (h : ambient Subtype.val D p z) :
      pair (charts L.smooth) (ambient Subtype.val) D (e.symm ∘ p) z := by
    apply test
    have eq : i ∘ (e.symm ∘ p) = Subtype.val ∘ p :=
      funext fun y => congrArg Subtype.val (e.apply_symm_apply (p y))
    unfold ambient
    rw [eq]
    exact h
  obtain ⟨b,hb,eb'⟩ := extendPlot (Subtype.val : range i → _) continuous_subtype_val
    Subtype.val_injective (fun p : range i => P.j (e.symm p).1)
    (fun n D p z h => P.push (lift n D p z h).1)
  obtain ⟨t,ht,et'⟩ := extendPlot (Subtype.val : range i → _) continuous_subtype_val
    Subtype.val_injective (fun p : range i => (e.symm p).2.val)
    (fun n D p z h => (lift n D p z h).2)
  have eb (p) : b (i p) = P.j p.1 := (eb' (e p)).trans (by rw [e.symm_apply_apply])
  have et (p) : t (i p) = p.2.val := (et' (e p)).trans (by rw [e.symm_apply_apply])
  let a : L.X := Classical.arbitrary _
  let r : Y.X → P.W := fun y => if h : b (j y) ∈ P.W then ⟨_,h⟩ else ⟨_,P.mem a⟩
  have mem (p) : b (j (s.strip p)) ∈ P.W := by
    rw [show b (j (s.strip p)) = P.j p.1 from eb p]
    exact P.mem _
  refine ⟨⟨fun y => (P.r (r y),t (j y)), (b ∘ j) ⁻¹' P.W,
    P.ho.preimage (hb.continuous.comp hj.continuous),mem,?_,?_⟩⟩
  · intro p
    refine Prod.ext ((congrArg P.r (show r (s.strip p) = ⟨_,P.mem p.1⟩ from ?_)).trans
      (P.ret _)) (et p)
    apply Subtype.ext
    simp only [r,dite_eq_left (mem p)]
    exact eb p
  · intro n D f z hz hf
    have hu := (tj n D f z).mp hf
    refine ⟨P.pull (f := r ∘ f) ?_,ambient_comp hu isOpen_univ (mem_univ _) ht.contDiffOn⟩
    obtain ⟨U,o,m,g,hg,e⟩ := ambient_comp hu isOpen_univ (mem_univ _) hb.contDiffOn
    refine ⟨U,o,m,g,hg,e.trans ?_⟩
    filter_upwards [hf.1.eventually ((P.ho.preimage
      (hb.continuous.comp hj.continuous)).eventually_mem hz)] with y hy
    exact (congrArg Subtype.val (dite_eq_left (show b (j (f y)) ∈ P.W from hy) :
      r (f y) = ⟨_,hy⟩)).symm

structure Stretch (r : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  mono : StrictMono f
  zero : f 0 = 1
  fixed : ∀ x, x ≤ -r/2 → f x = x
  inverse : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.LeftInverse g f ∧ Function.RightInverse g f

theorem stretch {r : ℝ} (hr : 0 < r) : Nonempty (Stretch r) := by
  let a := fun x : ℝ => Real.smoothTransition (1 + x / (r/2))
  let f := fun x => x + a x
  have ha : ContDiff ℝ ∞ a := Real.smoothTransition.contDiff.comp
    (contDiff_const.add (contDiff_id.div_const _))
  have hf : ContDiff ℝ ∞ f := contDiff_id.add ha
  have am : Monotone a := fun _ _ h => Real.smoothTransition.monotone
    (add_le_add_right (div_le_div_of_nonneg_right h (by positivity)) _)
  have fm : StrictMono f := fun _ _ h => add_lt_add_of_lt_of_le h (am h.le)
  have sur : Function.Surjective f := by
    intro y
    have h := intermediate_value_Icc (show y-1 ≤ y by linarith) hf.continuous.continuousOn
    obtain ⟨x,_,e⟩ := h (show y ∈ Icc (f (y-1)) (f y) from
      ⟨by dsimp [f,a]; linarith [Real.smoothTransition.le_one (1+(y-1)/(r/2))],
       le_add_of_nonneg_right (Real.smoothTransition.nonneg _)⟩)
    exact ⟨x,e⟩
  let e := Equiv.ofBijective f ⟨fm.injective,sur⟩
  refine ⟨⟨f,hf,fm,by simp [f,a],?_,e.symm,?_,e.symm_apply_apply,e.apply_symm_apply⟩⟩
  · intro x hx
    have h : 1 + x / (r/2) ≤ 0 := by
      have : x / (r/2) ≤ -1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    exact add_eq_left.mpr (Real.smoothTransition.zero_of_nonpos h)
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    obtain ⟨x,rfl⟩ := sur y
    have hp : 0 < deriv f x := by
      have hd := ha.differentiable (by simp) x
      dsimp only [f]
      rw [deriv_fun_add (show DifferentiableAt ℝ (fun y : ℝ => y) x from differentiableAt_id) hd,deriv_id'']
      exact add_pos_of_pos_of_nonneg zero_lt_one am.deriv_nonneg
    have hi : Function.Injective (fderiv ℝ f x) := by
      intro z w he
      rw [fderiv_eq_smul_deriv,fderiv_eq_smul_deriv,smul_eq_mul,smul_eq_mul] at he
      exact mul_right_cancel₀ hp.ne' he
    obtain ⟨j,hx,hj,hs⟩ := smoothInverse isOpen_univ hf.contDiffOn (mem_univ x) hi
    have ht : f x ∈ j.target := hj ▸ j.map_source hx
    apply (hs.contDiffAt (j.open_target.mem_nhds ht)).congr_of_eventuallyEq
    filter_upwards [j.open_target.mem_nhds ht] with z hz
    apply fm.injective
    exact (e.apply_symm_apply z).trans (show f (j.symm z) = z by
      rw [← hj]; exact j.right_inv hz).symm

abbrev Band (L : Closed d) (r : ℝ) := L.X × Ioc (-r) (1 : ℝ)

structure Signed (s : Layer W Y L) where
  r : ℝ
  pos : 0 < r
  j : Band L r → Y.X
  prod : openProduct (pair (charts L.smooth) (ambient Subtype.val)) (charts Y.smooth) j
  interior : ∀ p : Band L r, p.2.val < 1 → j p ∉ boundary Y.smooth
  agree : ∀ (x : L.X) (t : unitInterval),
    j (x,⟨t.val,lt_of_lt_of_le (neg_neg_of_pos pos) t.property.1,t.property.2⟩) = s.strip (x,t)

namespace Signed
variable {s : Layer W Y L} (b : Signed s)

theorem old_iff (p : Band L b.r) : b.j p ∈ range s.old ↔ p.2.val ≤ 0 := by
  constructor
  · intro h
    by_contra! ht
    let t : unitInterval := ⟨p.2.val,ht.le,p.2.property.2⟩
    have h0 : t = 0 := (s.meet (p.1,t)).mp ((b.agree p.1 t) ▸ h)
    exact ht.ne' (congrArg Subtype.val h0)
  · intro h
    by_contra hn
    obtain ⟨⟨x,t⟩,e⟩ := Or.resolve_right
      (show b.j p ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial) hn
    have he := b.prod.1.injective ((b.agree x t).trans e)
    have et : t.val = p.2.val := congrArg (fun w => w.2.val) he
    have h0 : t = 0 := Subtype.ext (le_antisymm (et.le.trans h) t.property.1)
    exact hn (e ▸ (s.meet (x,t)).mpr h0)

variable (a : Stretch b.r)

/-- Clipping defines a continuous map on the whole band. On the old
side the formula is exactly the smooth scalar stretch. -/
def move (p : Band L b.r) : Band L b.r :=
  (p.1,⟨min (a.f p.2.val) 1,lt_min
    (by have h := a.mono p.2.property.1
        rwa [a.fixed _ (by linarith [b.pos] : -b.r ≤ -b.r/2)] at h)
    (by linarith [b.pos]),min_le_right _ _⟩)

theorem formula (p : Band L b.r) (h : b.j p ∈ range s.old) :
    (b.move a p).2.val = a.f p.2.val :=
  min_eq_left ((a.mono.monotone ((b.old_iff p).mp h)).trans a.zero.le)

theorem move_inj {p q : Band L b.r} (hp : b.j p ∈ range s.old)
    (hq : b.j q ∈ range s.old) (e : b.move a p = b.move a q) : p = q := by
  have ef := congrArg Prod.fst e
  refine Prod.ext ef (Subtype.ext (a.mono.injective ?_))
  rw [← b.formula a p hp,← b.formula a q hq,e]

theorem onto (p : Band L b.r) :
    ∃ q, b.j q ∈ range s.old ∧ b.move a q = p := by
  obtain ⟨g,_,_,hg⟩ := a.inverse
  have lo : -b.r < g p.2.val := a.mono.lt_iff_lt.mp (by
    rw [hg,a.fixed _ (by linarith [b.pos] : -b.r ≤ -b.r/2)]
    exact p.2.property.1)
  have hi : g p.2.val ≤ 0 := a.mono.le_iff_le.mp (by rw [hg,a.zero]; exact p.2.property.2)
  let q : Band L b.r := (p.1,⟨_,lo,hi.trans zero_le_one⟩)
  have hq := (b.old_iff q).mpr hi
  exact ⟨q,hq,Prod.ext rfl (Subtype.ext ((b.formula a q hq).trans (hg _)))⟩

def push : Y.X → Y.X := Function.extend b.j (b.j ∘ b.move a) id

theorem push_j (p) : b.push a (b.j p) = b.j (b.move a p) :=
  b.prod.1.injective.extend_apply _ _ p

theorem outside {y} (hy : y ∉ range b.j) : b.push a y = y :=
  Function.extend_apply' _ _ _ hy

theorem bijective : Function.Bijective (b.push a ∘ s.old) := by
  have hi := (embeddingPlots (A := W) (B := Y) s.oldEmb).1.injective
  constructor
  · intro x y e
    apply hi
    change b.push a (s.old x) = b.push a (s.old y) at e
    by_cases hx : s.old x ∈ range b.j
    · obtain ⟨p,hp⟩ := hx
      rw [← hp,b.push_j] at e
      by_cases hy : s.old y ∈ range b.j
      · obtain ⟨q,hq⟩ := hy
        rw [← hq,b.push_j] at e
        rw [← hp,← hq,b.move_inj a ⟨x,hp.symm⟩ ⟨y,hq.symm⟩ (b.prod.1.injective e)]
      rw [b.outside a hy] at e
      exact (hy ⟨_,e⟩).elim
    rw [b.outside a hx] at e
    by_cases hy : s.old y ∈ range b.j
    · obtain ⟨q,hq⟩ := hy
      rw [← hq,b.push_j] at e
      exact (hx ⟨_,e.symm⟩).elim
    rwa [b.outside a hy] at e
  · intro y
    by_cases hy : y ∈ range b.j
    · obtain ⟨p,rfl⟩ := hy
      obtain ⟨q,⟨x,hx⟩,e⟩ := b.onto a p
      exact ⟨x,by rw [Function.comp_apply,hx,b.push_j,e]⟩
    have ho : y ∈ range s.old := by
      apply Or.resolve_left (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial)
      rintro ⟨⟨x,t⟩,rfl⟩
      exact hy ⟨_,b.agree x t⟩
    obtain ⟨x,rfl⟩ := ho
    exact ⟨x,b.outside a hy⟩

theorem stationary {y} (hy : y ∉ range b.j) : b.push a =ᶠ[𝓝 y] id := by
  let := Y.smooth.topologicalManifold.hausdorff
  let := L.closed.1
  let i : L.X × Icc (-b.r/2) (1:ℝ) → Band L b.r := fun p =>
    (p.1,⟨p.2.val,lt_of_lt_of_le (by linarith [b.pos]) p.2.property.1,p.2.property.2⟩)
  have ci : Continuous i := continuous_fst.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
  have h : y ∉ range (b.j ∘ i) := fun ⟨p,e⟩ => hy ⟨_,e⟩
  filter_upwards [(isCompact_range (b.prod.1.continuous.comp ci)).isClosed.isOpen_compl.mem_nhds h]
    with z hz
  by_cases he : z ∈ range b.j
  · obtain ⟨p,rfl⟩ := he
    have lt : p.2.val < -b.r/2 := lt_of_not_ge fun h' =>
      hz ⟨(p.1,⟨_,h',p.2.property.2⟩),rfl⟩
    rw [b.push_j]
    exact congrArg b.j (Prod.ext rfl (Subtype.ext (by
      change min (a.f p.2.val) 1 = p.2.val
      rw [a.fixed _ lt.le,min_eq_left p.2.property.2])))
  exact b.outside a he

theorem cont : Continuous (b.push a) := by
  have cm : Continuous (b.move a) := continuous_fst.prodMk
    (((a.smooth.continuous.comp (continuous_subtype_val.comp continuous_snd)).min
      continuous_const).subtype_mk _)
  apply continuous_iff_continuousAt.mpr
  intro y
  by_cases h : y ∈ range b.j
  · obtain ⟨p,rfl⟩ := h
    rw [ContinuousAt,← b.prod.1.map_nhds_eq,Filter.tendsto_map'_iff,b.push_j]
    rw [show b.push a ∘ b.j = b.j ∘ b.move a from funext (b.push_j a)]
    exact (b.prod.1.continuous.comp cm).continuousAt
  exact continuousAt_id.congr (b.stationary a h).symm

theorem plotMatch [CompactSpace W.X] (x : W.X) :
    matchesAt (charts W.smooth) (charts Y.smooth) (b.push a ∘ s.old) x := by
  let := Y.smooth.topologicalManifold.hausdorff
  obtain ⟨hi,hm⟩ := embeddingPlots (A := W) (B := Y) s.oldEmb
  intro n D f z hz
  apply (hm _ n D f z hz).trans
  suffices ∀ h : ContinuousAt (s.old ∘ f) z,
      charts Y.smooth D (s.old ∘ f) z ↔ charts Y.smooth D ((b.push a ∘ s.old) ∘ f) z by
    have he := (((b.cont a).comp hi.continuous).isClosedEmbedding (b.bijective a).1).isEmbedding
    exact ⟨fun h => (this h.1).mp h,fun h => (this (hi.continuous.continuousAt.comp
      (he.isInducing.continuousAt_iff.mpr h.1))).mpr h⟩
  intro h
  by_cases hx : (s.old ∘ f) z ∈ range b.j
  · obtain ⟨p,ep⟩ := hx
    let := show Nonempty (Band L b.r) from ⟨p⟩
    let g := Function.invFun b.j ∘ s.old ∘ f
    have eg : b.j ∘ g =ᶠ[𝓝 z] s.old ∘ f :=
      (h.eventually (b.prod.1.isOpen_range.eventually_mem ⟨p,ep⟩)).mono
        fun _ hy => Function.invFun_eq hy
    have eg' : b.j ∘ (b.move a ∘ g) =ᶠ[𝓝 z] (b.push a ∘ s.old) ∘ f :=
      eg.mono fun y hy => (b.push_j a (g y)).symm.trans (congrArg (b.push a) hy)
    rw [← DGlue.chartsCongr _ eg,← DGlue.chartsCongr _ eg']
    refine (b.prod.2 _ n D g z rfl).symm.trans (Iff.trans ?_ (b.prod.2 _ n D (b.move a ∘ g) z rfl))
    apply and_congr_right
    intro _
    have e : ∀ᶠ y in 𝓝 z, (b.move a (g y)).2.val = a.f (g y).2.val :=
      eg.mono fun y hy => b.formula a _ ⟨f y,hy.symm⟩
    constructor
    · intro ht
      obtain ⟨U,o,m,G,hG,E⟩ := ambient_comp ht isOpen_univ (mem_univ _) a.smooth.contDiffOn
      exact ⟨U,o,m,G,hG,E.trans (EventuallyEq.symm e)⟩
    · intro ht
      obtain ⟨l,hl,il,_⟩ := a.inverse
      obtain ⟨U,o,m,G,hG,E⟩ := ambient_comp ht isOpen_univ (mem_univ _) hl.contDiffOn
      exact ⟨U,o,m,G,hG,E.trans (e.mono fun y hy => (congrArg l hy).trans (il _))⟩
  exact DGlue.chartsCongr _ (h.eventually (b.stationary a hx).symm)

theorem diffeo [CompactSpace W.X] :
    IsDiffeomorphism W.smooth Y.smooth (b.push a ∘ s.old) := by
  let := Y.smooth.topologicalManifold.hausdorff
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (b.bijective a))
    ((b.cont a).comp (embeddingPlots (A := W) (B := Y) s.oldEmb).1.continuous)
  refine ⟨DGlue.smoothOfMatches e.continuous (b.plotMatch a),e.symm,
    DGlue.smoothOfMatches e.symm.continuous ?_,e.symm_apply_apply,e.apply_symm_apply⟩
  intro _ n D g z _
  have h := b.plotMatch a _ n D (e.symm ∘ g) z rfl
  rw [show (b.push a ∘ s.old) ∘ e.symm ∘ g = g from funext fun x => e.apply_symm_apply _] at h
  exact h.symm

theorem push_bottom (x : L.X) :
    b.push a (s.strip (x,0)) = s.strip (x,1) := by
  rw [← b.agree x 0,← b.agree x 1,b.push_j]
  apply congrArg b.j
  refine Prod.ext rfl (Subtype.ext ?_)
  change min (a.f 0) 1 = 1
  rw [a.zero,min_self]

theorem push_fixed {y} (hy : y ∈ boundary Y.smooth) (ho : y ∈ range s.old) :
    b.push a y = y := by
  apply b.outside
  rintro ⟨p,rfl⟩
  exact b.interior p (lt_of_le_of_lt ((b.old_iff _).mp ho) zero_lt_one) hy

end Signed

def SignedExistence : Prop :=
  ∀ {d : ℕ} {W Y : Body.{u} (d+1)} {L : Closed.{u} d}
    [CompactSpace W.X] (s : Layer W Y L), Nonempty (Signed s)

theorem absorb (hs : SignedExistence.{u}) [CompactSpace W.X] {J : Face Y L}
    (e : Extension F J f) :
    ∃ g, IsDiffeomorphism W.smooth Y.smooth g ∧ g ∘ F.map = J.map ∧
      ∀ x, f x ∈ boundary Y.smooth → g x = f x := by
  cases e with
  | skip =>
    have h : IsSmooth W.smooth W.smooth id :=
      manifoldContDiff_id _ _ W.smooth.smoothStructure.property.1
    exact ⟨id,⟨h,id,h,fun _ => rfl,fun _ => rfl⟩,rfl,fun _ _ => rfl⟩
  | strip G s bottom top =>
    obtain ⟨b⟩ := hs s
    obtain ⟨a⟩ := stretch b.pos
    refine ⟨_,b.diffeo a,?_,fun x hx => b.push_fixed a hx (mem_range_self _)⟩
    funext x
    rw [Function.comp_apply,Function.comp_apply,← bottom,← s.bottom,b.push_bottom,top]

theorem assemble (hs : SignedExistence.{u}) : absorbLowerStripType.{u} := by
  intro d k A B C _ _ P _ _
  let := P.initial.compact
  let hc := cutCompact P.lower.handles
  obtain ⟨g,hg,he,hf⟩ := absorb hs P.lower.extension
  refine ⟨hc,g,hg,he,?_⟩
  funext x
  have e := congrFun P.lowerBase x
  refine (hf _ ?_).trans e
  change (P.lower.old ∘ P.initial.incoming.map) x ∈ boundary P.intermediate.W.smooth
  rw [e]
  exact (P.intermediate.incoming.incl x).property

open InteriorInverse
namespace Readout
variable {s : Layer W Y L} (R : Readout s)
abbrev P (L : Closed d) : Plots (L.X × ℝ) := pair (charts L.smooth) (ambient id)

def pack (d : ℕ) : (Euc d × ℝ) ≃L[ℝ] Euc (d+1) :=
  ((LinearEquiv.prodComm ℝ (Euc d) ℝ).trans
    (Fin.consLinearEquiv ℝ (fun _ : Fin (d+1) => ℝ))).toContinuousLinearEquiv

def coords (c : ModelData.ModelChart d L.kind L.X) :=
  ((ambientChart c).prod (OpenPartialHomeomorph.refl ℝ)).trans
    (pack d).toHomeomorph.toOpenPartialHomeomorph

theorem encode {c : ModelData.ModelChart d L.kind L.X} (hc : c ∈ L.smooth.smoothStructure.val)
    {n} {D : Set (Euc n)} {f : D → L.X × ℝ} {z : D}
    (hx : (f z).1 ∈ c.source) (h : P L D f z) :
    ContinuousAt f z ∧ ambient (coords (L := L) c) D f z := by
  obtain ⟨U,o,m,g,hg,e⟩ := h.1.2 c hc hx
  obtain ⟨V,v,l,t,ht,et⟩ := h.2
  have ct : ContinuousAt (Prod.snd ∘ f) z :=
    ((ht.continuousOn.continuousAt (v.mem_nhds l)).comp continuousAt_subtype_val).congr et
  refine ⟨h.1.1.prodMk ct,U ∩ V,o.inter v,⟨m,l⟩,fun y => pack d (g y,t y),
    (pack d).contDiff.comp_contDiffOn ((hg.mono inter_subset_left).prodMk
      (ht.mono inter_subset_right)),?_⟩
  filter_upwards [e,et] with y hy hy'
  exact congrArg (pack d) (Prod.ext hy hy')

theorem rightDerivative {n : ℕ} {D : Set (Euc n)} (hd : UniqueDiffOn ℝ D)
    (z : D) {F G : Euc n → Euc n}
    (g : DifferentiableAt ℝ G z.val) (f : DifferentiableAt ℝ F (G z.val))
    (h : ∀ᶠ w : D in 𝓝 z, F (G w.val) = w.val) :
    Function.Injective (fderiv ℝ F (G z.val)) := by
  have he : F ∘ G =ᶠ[𝓝[D] z.val] id := by
    rw [← map_nhds_subtype_val z]
    exact h
  have eq := hd.eq z.property (f.hasFDerivAt.comp z.val g.hasFDerivAt).hasFDerivWithinAt
    ((hasFDerivAt_id z.val).hasFDerivWithinAt.congr_of_eventuallyEq he h.self_of_nhds)
  apply (LinearMap.injective_iff_surjective (f := (fderiv ℝ F (G z.val)).toLinearMap)).mpr
  exact fun y => ⟨fderiv ℝ G z.val y, DFunLike.congr_fun eq y⟩

theorem backward {c : ModelData.ModelChart d L.kind L.X} (hc : c ∈ L.smooth.smoothStructure.val)
    {x : L.X} (hx : x ∈ (ambientChart c).source)
    {a : ModelData.ModelChart (d+1) Y.kind Y.X} (ha : a ∈ Y.smooth.smoothStructure.val)
    (hy : s.strip (x,0) ∈ (ambientChart a).source)
    {F : Euc (d+1) → Euc (d+1)}
    (hf : DifferentiableAt ℝ F (ambientChart a (s.strip (x,0))))
    (he : ∀ᶠ y in 𝓝 (s.strip (x,0)), F (ambientChart a y) = coords (L := L) c (R.read y)) :
    Function.Injective (fderiv ℝ F (ambientChart a (s.strip (x,0)))) := by
  let H := pack d
  let D := H.symm ⁻¹' ((univ : Set (Euc d)) ×ˢ Icc (0:ℝ) 1)
  have hd : UniqueDiffOn ℝ D := H.symm.uniqueDiffOn_preimage_iff.mpr
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc zero_lt_one))
  let e := ambientChart c
  let z : D := ⟨H (e x,0),by simp [D]⟩
  let p : D → L.X × unitInterval := fun w =>
    (e.symm (H.symm w.val).1,⟨_,w.property.2⟩)
  have pz : p z = (x,0) := by
    apply Prod.ext
    · change e.symm (H.symm (H (e x,0))).1 = x
      rw [H.symm_apply_apply]; exact e.left_inv hx
    · apply Subtype.ext
      change (H.symm (H (e x,0))).2 = 0
      rw [H.symm_apply_apply]
  have hm : (H.symm z.val).1 ∈ e.target := by
    change (H.symm (H (e x,0))).1 ∈ e.target
    rw [H.symm_apply_apply]; exact e.map_source hx
  have ct : Continuous (fun w : D => (H.symm w.val).1) :=
    (H.symm.continuous.comp continuous_subtype_val).fst
  have near := ct.continuousAt.eventually (e.open_target.eventually_mem hm)
  have hp : charts Y.smooth D (s.strip ∘ p) z := by
    apply (s.product _ _ _ _ _ rfl).mp
    refine ⟨(DGlue.testChart L.smooth hc D (Prod.fst ∘ p) z (e.map_target hm).1).mpr
      ⟨(e.symm.continuousAt hm).comp (f := fun w : D => (H.symm w.val).1) ct.continuousAt,univ,isOpen_univ,mem_univ _,fun w => (H.symm w).1,
      H.symm.contDiff.fst.contDiffOn,?_⟩,
      univ,isOpen_univ,mem_univ _,_,H.symm.contDiff.snd.contDiffOn,.rfl⟩
    exact near.mono fun _ hw => (e.right_inv hw).symm
  have ez : (s.strip ∘ p) z = s.strip (x,0) := congrArg s.strip pz
  obtain ⟨U,o,m,G,hg,eg⟩ := hp.2 a ha (ez ▸ hy.1)
  have gz : G z.val = ambientChart a (s.strip (x,0)) :=
    eg.eq_of_nhds.trans (congrArg (ambientChart a) ez)
  rw [← gz] at hf ⊢
  refine rightDerivative hd z ((hg.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) hf ?_
  rw [← ez] at he
  filter_upwards [near,eg,hp.1.eventually he] with w hw ew fw
  change G w.val = ambientChart a ((s.strip ∘ p) w) at ew
  rw [ew,fw,Function.comp_apply,R.eq]
  change H (e (e.symm (H.symm w.val).1),(H.symm w.val).2) = w.val
  rw [e.right_inv hw,Prod.mk.eta,H.apply_symm_apply]

theorem forward {y : Y.X} (hy : y ∈ R.region)
    {a : ModelData.ModelChart (d+1) Y.kind Y.X} (ha : a ∈ Y.smooth.smoothStructure.val)
    (hay : y ∈ a.source)
    {c : ModelData.ModelChart d L.kind L.X} (hc : c ∈ L.smooth.smoothStructure.val)
    (hx : (R.read y).1 ∈ c.source) :
    ContinuousAt R.read y ∧
    ∃ U : Set (Euc (d+1)), IsOpen U ∧ ambientChart a y ∈ U ∧
    ∃ F : Euc (d+1) → Euc (d+1), ContDiffOn ℝ ∞ F U ∧
      ∀ᶠ w in 𝓝 y, F (ambientChart a w) = coords (L := L) c (R.read w) := by
  have ht := a.map_source hay
  have hp : charts Y.smooth (ModelData.modelSet (d+1) Y.kind) a.symm (a y) :=
    (DGlue.testChart Y.smooth ha _ _ _ (a.map_target ht)).mpr
      ⟨a.symm.continuousAt ht,univ,isOpen_univ,mem_univ _,id,contDiffOn_id,
        (a.open_target.eventually_mem ht).mono fun _ hw => (congrArg Subtype.val (a.right_inv hw)).symm⟩
  have eq := a.left_inv hay
  obtain ⟨ct,U,o,m,F,hF,e⟩ := encode hc
    (show (R.read (a.symm (a y))).1 ∈ c.source by rw [eq]; exact hx)
    (R.plots (by rw [eq]; exact hy) hp)
  have et : (R.read ∘ a.symm) ∘ a =ᶠ[𝓝 y] R.read :=
    (a.open_source.eventually_mem hay).mono fun _ hw => congrArg R.read (a.left_inv hw)
  refine ⟨(ct.comp (a.continuousAt hay)).congr et,U,o,m,F,hF,?_⟩
  filter_upwards [(a.continuousAt hay).eventually e,et] with w hw ew
  exact hw.trans (congrArg (coords (L := L) c) ew)

theorem continuous {y} (hy : y ∈ R.region) : ContinuousAt R.read y := by
  obtain ⟨a,ha,h⟩ := Y.smooth.smoothStructure.property.1.1 y
  obtain ⟨c,hc,h'⟩ := L.smooth.smoothStructure.property.1.1 (R.read y).1
  exact (R.forward hy ha h hc h').1

def Regular (y : Y.X) : Prop :=
  y ∉ boundary Y.smooth ∧ map R.read (𝓝 y) = 𝓝 (R.read y) ∧
  (∃ V ∈ 𝓝 y, InjOn R.read V) ∧ ∀ {n} (D : Set (Euc n)) (f : D → Y.X) z, f z = y →
    ContinuousAt f z → (charts Y.smooth D f z ↔ P L D (R.read ∘ f) z)

theorem near (x : L.X) : ∀ᶠ w in 𝓝 (s.strip (x,0)), R.Regular w := by
  let y := s.strip (x,0)
  obtain ⟨a,ha,h⟩ := Y.smooth.smoothStructure.property.1.1 y
  obtain ⟨c,hc,h'⟩ := L.smooth.smoothStructure.property.1.1 x
  let e := ambientChart a
  let C := coords (L := L) c
  have hy : y ∈ e.source := by
    refine ⟨h,not_not.mp (mt (mem_modelFace_iff_not_mem_interior (a y)).mpr ?_)⟩
    exact fun m => zero_ne_one ((s.top (x,0)).mp ⟨a,ha,h,m⟩)
  have hx : x ∈ (ambientChart c).source := by
    refine ⟨h',not_not.mp (mt (mem_modelFace_iff_not_mem_interior (c x)).mpr ?_)⟩
    exact fun m => L.closed.2.subset (show x ∈ boundary L.smooth from ⟨c,hc,h',m⟩)
  have hC : R.read y ∈ C.source := by
    unfold y
    rw [R.eq]
    exact ⟨⟨hx,mem_univ _⟩,mem_univ _⟩
  obtain ⟨ct,U,o,m,F,hF,ef⟩ := R.forward (R.mem (x,0)) ha h hc hC.1.1.1
  obtain ⟨j,hj,ej,hs⟩ := smoothInverse o hF m
    (R.backward hc hx ha hy ((hF.contDiffAt (o.mem_nhds m)).differentiableAt (by simp)) ef)
  let K := (e.trans j).trans C.symm
  have ek : ∀ᶠ w in 𝓝 y, w ∈ K.source ∧ K w = R.read w ∧ R.read w ∈ C.source ∧
      w ∈ R.region ∧ j (e w) = C (R.read w) := by
    filter_upwards [ef,e.open_source.eventually_mem hy,
      (e.continuousAt hy).eventually (j.open_source.eventually_mem hj),
      ct.eventually (C.open_source.eventually_mem hC),R.op.eventually_mem (R.mem _)]
      with w ew hw hw' mw rw'
    have ex : j (e w) = C (R.read w) := by rw [ej]; exact ew
    exact ⟨⟨⟨hw,hw'⟩,show j (e w) ∈ C.target by rw [ex]; exact C.map_source mw⟩,
      (congrArg C.symm ex).trans (C.left_inv mw),mw,rw',ex⟩
  filter_upwards [eventually_eventually_nhds.mpr ek] with w hw
  obtain ⟨wk,kw,wc,wr,we⟩ := hw.self_of_nhds
  have ew : R.read =ᶠ[𝓝 w] K := hw.mono fun _ hm => hm.2.1.symm
  refine ⟨?_,(map_congr ew).trans ((K.map_nhds_eq wk).trans (by rw [kw])),
    ⟨_,hw,fun p hp q hq eq => K.injOn hp.1 hq.1 (hp.2.1.trans (eq.trans hq.2.1.symm))⟩,?_⟩
  · intro hb
    exact (mem_modelFace_iff_not_mem_interior (a w)).mp
      ((intrinsicBoundary_iff_chart Y.smooth a ha w wk.1.1.1).mp hb) wk.1.1.2
  intro n D f z hz cf
  constructor
  · exact R.plots (hz.symm ▸ wr)
  intro hp
  obtain ⟨cp,ap⟩ := encode hc (show (R.read (f z)).1 ∈ c.source by rw [hz]; exact wc.1.1.1) hp
  have hv : C ((R.read ∘ f) z) ∈ j.target := by
    rw [Function.comp_apply,hz,← we]
    exact j.map_source wk.1.2
  obtain ⟨V,v,l,G,hG,eg⟩ := ambient_comp ap j.open_target hv hs
  refine (DGlue.testChart Y.smooth ha D f z (hz.symm ▸ wk.1.1.1)).mpr
    ⟨cf,V,v,l,G,hG,eg.trans ?_⟩
  rw [← hz] at hw
  filter_upwards [cf.eventually hw] with t ht
  exact (congrArg j.symm ht.2.2.2.2.symm).trans (j.left_inv ht.1.1.2)

section
variable [CompactSpace W.X]

theorem positive {p : L.X × unitInterval} (hp : p.2 ≠ 0) :
    range s.strip ∈ 𝓝 (s.strip p) := by
  let := Y.smooth.topologicalManifold.hausdorff
  have h := (isCompact_range (embeddingPlots (A := W) (B := Y)
    s.oldEmb).1.continuous).isClosed.isOpen_compl
  refine mem_of_superset (h.mem_nhds (show s.strip p ∉ range s.old from
    mt (s.meet p).mp hp)) ?_
  intro y hy
  exact Or.resolve_right (show y ∈ range s.strip ∪ range s.old by rw [s.cover]; trivial) hy

theorem neighborhood :
    ∃ V : Set Y.X, IsOpen V ∧ range s.strip ⊆ V ∧ InjOn R.read V ∧
      ∀ y ∈ V, y ∈ range s.strip ∨ R.Regular y := by
  let := L.smooth.topologicalManifold.hausdorff
  let := L.closed.1
  have hi : InjOn R.read (range s.strip) := by
    rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ e
    rw [R.eq,R.eq] at e
    exact congrArg s.strip (Prod.ext (Prod.mk.inj e).1 (Subtype.ext (Prod.mk.inj e).2))
  have loc : ∀ y ∈ range s.strip, ∃ V ∈ 𝓝 y, InjOn R.read V := by
    rintro _ ⟨⟨x,t⟩,rfl⟩
    by_cases h : t = 0
    · subst t; exact (R.near x).self_of_nhds.2.2.1
    exact ⟨_,positive (s := s) (p := (x,t)) h,hi⟩
  obtain ⟨U,o,sub,inj⟩ := hi.exists_isOpen_superset (isCompact_range s.stripEmb.continuous)
    (by rintro _ ⟨p,rfl⟩; exact R.continuous (R.mem p)) loc
  let A := {y | y ∈ range s.strip ∨ R.Regular y}
  refine ⟨U ∩ interior A,o.inter isOpen_interior,subset_inter sub ?_,
    inj.mono inter_subset_left,fun _ h => (interior_subset (s := A) h.2)⟩
  rintro _ ⟨⟨x,t⟩,rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  by_cases h : t = 0
  · subst t; exact (R.near x).mono fun _ h' => Or.inr h'
  exact mem_of_superset (positive (s := s) (p := (x,t)) h) fun _ h' => Or.inl h'

end

def project {r} (p : Band L r) : L.X × ℝ := (p.1,p.2.val)

theorem width {V : Set Y.X} (o : IsOpen V) (sub : range s.strip ⊆ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Band L r, project p ∈ R.read '' V := by
  let := L.closed.1
  have hm : (univ : Set L.X) ×ˢ {(0:ℝ)} ⊆ interior (R.read '' V) := by
    rintro ⟨x,t⟩ ⟨_,ht⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    have h := image_mem_map (m := R.read) (o.mem_nhds (sub (mem_range_self (x,0))))
    rw [(R.near x).self_of_nhds.2.1,R.eq] at h
    exact h
  obtain ⟨A,B,_,bo,ha,hb,h⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    isOpen_interior hm
  obtain ⟨r,hr,br⟩ := Metric.mem_nhds_iff.mp (bo.mem_nhds (hb (mem_singleton _)))
  refine ⟨r,hr,fun p => ?_⟩
  by_cases hp : 0 ≤ p.2.val
  · let q : L.X × unitInterval := (p.1,⟨_,hp,p.2.property.2⟩)
    exact ⟨s.strip q,sub (mem_range_self _),R.eq q⟩
  apply interior_subset
  apply h
  refine ⟨ha (mem_univ _),br ?_⟩
  change dist p.2.val 0 < r
  rw [Real.dist_eq,sub_zero,abs_lt]
  exact ⟨p.2.property.1,(lt_of_not_ge hp).trans hr⟩

def inc {r : ℝ} (hr : 0 < r) (p : L.X × unitInterval) : Band L r :=
  (p.1,⟨_,lt_of_lt_of_le (neg_neg_of_pos hr) p.2.property.1,p.2.property.2⟩)

variable {r : ℝ} (hr : 0 < r) {V : Set Y.X} (o : IsOpen V) (sub : range s.strip ⊆ V)
  (inj : InjOn R.read V) (good : ∀ y ∈ V, y ∈ range s.strip ∨ R.Regular y)
  (j : Band L r → Y.X) (mj : ∀ p, j p ∈ V) (ej : ∀ p, R.read (j p) = project p)

include sub inj mj ej hr in
theorem agree (p : L.X × unitInterval) : j (inc hr p) = s.strip p :=
  inj (mj _) (sub (mem_range_self _)) ((ej _).trans (R.eq p).symm)

theorem projectEmb : IsEmbedding (project (L := L) (r := r)) :=
  IsEmbedding.id.prodMap IsEmbedding.subtypeVal

include o inj mj ej in
theorem regularMap (p : Band L r) (hp : p.2.val ≤ 0) (h : R.Regular (j p)) :
    map j (𝓝 p) = 𝓝 (j p) := by
  classical
  let := show Nonempty V from ⟨⟨_,mj p⟩⟩
  let g := Subtype.val ∘ Function.invFun (fun y : V => R.read y.val)
  have hg (y) (hy : y ∈ V) : g (R.read y) = y := by
    have hi : Function.Injective (fun y : V => R.read y.val) :=
      fun a b e => Subtype.ext (inj a.property b.property e)
    exact congrArg Subtype.val (Function.leftInverse_invFun hi ⟨y,hy⟩)
  have he : j = g ∘ project := funext fun q => by
    rw [Function.comp_apply,← ej,hg _ (mj q)]
  have hm : range (project (L := L) (r := r)) ∈ 𝓝 (project p) := by
    filter_upwards [continuous_snd.continuousAt.eventually
      (isOpen_Ioo.eventually_mem (show (project p).2 ∈ Ioo (-r) 1 from
        ⟨p.2.property.1,hp.trans_lt zero_lt_one⟩))] with w hw
    exact ⟨(w.1,⟨w.2,hw.1,hw.2.le⟩),rfl⟩
  calc
    _ = map g (map project (𝓝 p)) := by rw [map_map,← he]
    _ = map g (map R.read (𝓝 (j p))) := by rw [projectEmb.map_nhds_of_mem _ hm,h.2.1,ej]
    _ = 𝓝 (j p) := by
      rw [map_map, map_congr (show g ∘ R.read =ᶠ[𝓝 (j p)] id from
        (o.eventually_mem (mj p)).mono hg),map_id]

include good mj ej in
theorem nonpositive (p : Band L r) (hp : p.2.val ≤ 0) : R.Regular (j p) := by
  rcases good _ (mj p) with ⟨⟨x,t⟩,e⟩ | h
  · have eq := (R.eq (x,t)).symm.trans ((congrArg R.read e).trans (ej p))
    have ht : t = 0 := Subtype.ext (le_antisymm ((congrArg Prod.snd eq).le.trans hp) t.property.1)
    subst t
    rw [← e]
    exact (R.near x).self_of_nhds
  exact h

theorem incMem (p : Band L r) (hp : 0 < p.2.val) (hr : 0 < r) :
    range (inc (L := L) hr) ∈ 𝓝 p := by
  filter_upwards [((continuous_subtype_val.comp continuous_snd).continuousAt
    (x := p)).eventually (isOpen_Ioi.eventually_mem hp)] with w hw
  exact ⟨(w.1,⟨_,le_of_lt hw,w.2.property.2⟩),rfl⟩

variable [CompactSpace W.X]

include o sub inj good mj ej hr in
theorem openBand : IsOpenEmbedding j := by
  have hm (p : Band L r) : map j (𝓝 p) = 𝓝 (j p) := by
    by_cases hp : p.2.val ≤ 0
    · exact R.regularMap o inj j mj ej p hp (R.nonpositive good j mj ej p hp)
    let q : L.X × unitInterval := (p.1,⟨_,le_of_not_ge hp,p.2.property.2⟩)
    have hq : q.2 ≠ 0 := fun h => hp (congrArg Subtype.val h).le
    have hi : IsEmbedding (inc (L := L) hr) :=
      projectEmb.of_comp_iff.mp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)
    have he : j ∘ inc hr = s.strip := funext (R.agree hr sub inj j mj ej)
    calc
      _ = map j (map (inc hr) (𝓝 q)) := by
        rw [hi.map_nhds_of_mem q (incMem p (lt_of_not_ge hp) hr)]; rfl
      _ = 𝓝 (s.strip q) := by
        rw [map_map,he,s.stripEmb.map_nhds_of_mem _ (positive hq)]
      _ = 𝓝 (j p) := congrArg nhds (R.agree hr sub inj j mj ej q).symm
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_iff_continuousAt.mpr fun p => (hm p).le) ?_
    (isOpenMap_iff_nhds_le.mpr fun p => (hm p).ge)
  intro p q e
  exact projectEmb.injective ((ej p).symm.trans ((congrArg R.read e).trans (ej q)))

theorem heightCont {n} {D : Set (Euc n)} {f : D → Band L r} {z : D}
    (h : pair (charts L.smooth) (ambient Subtype.val) D f z) : ContinuousAt f z := by
  obtain ⟨U,o,m,g,hg,e⟩ := h.2
  have ct : ContinuousAt (Prod.snd ∘ f) z := IsInducing.subtypeVal.continuousAt_iff.mpr
    (((hg.continuousOn.continuousAt (o.mem_nhds m)).comp continuousAt_subtype_val).congr e)
  exact h.1.1.prodMk ct

include o sub inj good mj ej hr in
theorem productBand : openProduct (pair (charts L.smooth) (ambient Subtype.val))
    (charts Y.smooth) j := by
  have hj := R.openBand hr o sub inj good j mj ej
  refine ⟨hj,?_⟩
  intro p n D f z hz
  suffices ContinuousAt f z →
      (pair (charts L.smooth) (ambient Subtype.val) D f z ↔ charts Y.smooth D (j ∘ f) z) from
    ⟨fun h => (this (heightCont h)).mp h,
     fun h => (this (hj.isEmbedding.isInducing.continuousAt_iff.mpr h.1)).mpr h⟩
  intro cf
  by_cases hp : p.2.val ≤ 0
  · have h := (R.nonpositive good j mj ej p hp).2.2.2 D (j ∘ f) z
      (congrArg j hz) (hj.continuous.continuousAt.comp cf)
    rw [show R.read ∘ j ∘ f = project ∘ f from funext fun y => ej _] at h
    exact h.symm
  have hm := incMem p (lt_of_not_ge hp) hr
  rw [← hz] at hm
  let := show Nonempty (L.X × unitInterval) from ⟨(p.1,0)⟩
  let g := Function.invFun (inc (L := L) hr) ∘ f
  have eg : inc hr ∘ g =ᶠ[𝓝 z] f := (cf.eventually hm).mono fun y hy => Function.invFun_eq hy
  have es : s.strip ∘ g =ᶠ[𝓝 z] j ∘ f := eg.mono fun y hy =>
    (R.agree hr sub inj j mj ej (g y)).symm.trans (congrArg j hy)
  refine Iff.trans ?_ ((s.product _ n D g z rfl).trans (DGlue.chartsCongr _ es))
  have ef : Prod.fst ∘ f =ᶠ[𝓝 z] Prod.fst ∘ g := eg.symm.fun_comp Prod.fst
  refine and_congr (DGlue.chartsCongr _ ef) ?_
  have et : (fun y => (f y).2.val) =ᶠ[𝓝 z] fun y => (g y).2.val :=
    eg.symm.fun_comp (fun p => p.2.val)
  constructor
  · rintro ⟨U,h,m,F,hF,e⟩
    exact ⟨U,h,m,F,hF,e.trans et⟩
  · rintro ⟨U,h,m,F,hF,e⟩
    exact ⟨U,h,m,F,hF,e.trans et.symm⟩

include R in
theorem signed : Nonempty (Signed s) := by
  obtain ⟨V,o,sub,inj,good⟩ := R.neighborhood
  obtain ⟨r,hr,h⟩ := R.width o sub
  choose j mj ej using h
  refine ⟨⟨r,hr,j,R.productBand hr o sub inj good j mj ej,?_,
    fun x t => R.agree hr sub inj j mj ej (x,t)⟩⟩
  intro p hp
  by_cases h0 : p.2.val ≤ 0
  · exact (R.nonpositive good j mj ej p h0).1
  let q : L.X × unitInterval := (p.1,⟨_,le_of_not_ge h0,p.2.property.2⟩)
  have e : j p = s.strip q := R.agree hr sub inj j mj ej q
  rw [e,s.top]
  exact fun h1 => hp.ne (congrArg Subtype.val h1)

end Readout

theorem signedExistence : SignedExistence.{u} := by
  intro d W Y L _ s
  cases isEmpty_or_nonempty L.X with
  | inl h =>
    let j : Band L 1 → Y.X := isEmptyElim
    exact ⟨⟨1,zero_lt_one,j,⟨IsOpenEmbedding.of_isEmpty j,fun p => isEmptyElim p⟩,
      fun p => isEmptyElim p,fun x => isEmptyElim x⟩⟩
  | inr h =>
    obtain ⟨R⟩ := readout s
    exact R.signed

end JointTopology.Surgery.Strip

namespace JointTopology.Surgery
universe u

theorem absorbLowerStrip : ReorderData.absorbLowerStripType.{u} :=
  Strip.assemble Strip.signedExistence

end JointTopology.Surgery
