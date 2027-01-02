import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover
import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.PunctureGeometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Geometry.Manifold.Algebra.SMul
/-!
The radial charts identify the exterior with the nonnegative side of a
product chart. The domain construction restricts ambient smooth coordinates
to this side. It also repackages the stereographic sphere atlas in the
Euclidean model used by GEO12.

For orientations, lift the identity to the determinant-ray cover. The
signed chart transition law then gives signs on tangent frames along
the inclusion. Prepending an outward vector defines each boundary sign.
-/

noncomputable section
open scoped Manifold ContDiff
namespace IndexGeometry.TOP08.Puncture.Radial
open Geometry Set Metric

variable {n : ℕ} {M : Space} (D E : Disk n M)

lemma bodyCompact : IsCompact D.body :=
  (isCompact_closedBall _ _).image_of_continuousOn (D.chart.continuousOn.mono D.contains)

lemma diskImage : D.chart.IsImage (closedBall 0 1) D.body := by
  have ht : D.body ⊆ D.chart.target := image_subset_iff.mpr (D.contains.trans D.chart.mapsTo)
  apply OpenPartialHomeomorph.IsImage.of_image_eq
  rw [inter_eq_self_of_subset_right D.contains, inter_eq_self_of_subset_right ht]
  rfl

lemma interior_iff {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.chart.source) :
    D.chart x ∈ interior D.body ↔ ‖x‖ < 1 := by
  have h := (diskImage D).interior hx
  rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at h
  exact h

lemma wider (hd : Disjoint D.body E.body) :
    ∃ r : ℝ, 0 < r ∧ closedBall 0 (r + 1) ⊆ D.chart.source ∩ D.chart ⁻¹' E.bodyᶜ := by
  have ho := D.chart.isOpen_inter_preimage
    (bodyCompact E).isClosed.isOpen_compl
  obtain ⟨r, hr, hsub⟩ := (isCompact_closedBall 0 1).exists_cthickening_subset_open ho
    (fun x hx => ⟨D.contains hx, Set.disjoint_left.mp hd ⟨x,hx,rfl⟩⟩)
  rw [cthickening_closedBall hr.le zero_le_one] at hsub
  exact ⟨r,hr,hsub⟩

variable {k : ℕ}
abbrev V (k : ℕ) := EuclideanSpace ℝ (Fin (k+1))
abbrev S (k : ℕ) := StandardSphere k

structure Width (D E : Disk (k+1) M) where
  r : ℝ
  pos : 0 < r
  sub : closedBall 0 (r + 1) ⊆ D.chart.source ∩ D.chart ⁻¹' E.bodyᶜ

namespace Width
variable {A B : Disk (k+1) M} (w : Width A B)

def patch : TopologicalSpace.Opens M :=
  ⟨A.chart.target ∩ A.chart.symm ⁻¹' {x | ‖x‖ ∈ Ioo 0 (w.r + 1)},
    A.chart.isOpen_inter_preimage_symm (isOpen_Ioo.preimage continuous_norm)⟩

def strip : Set (S k × ℝ) := {p | p.2 ∈ Ioo (-1) w.r}

def ray (p : S k × ℝ) : V k := (p.2 + 1) • p.1.val

lemma length {p : S k × ℝ} (hp : p ∈ w.strip) : ‖ray p‖ = p.2 + 1 := by
  have ht := hp.1
  rw [ray, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < p.2 + 1),
    mem_sphere_zero_iff_norm.mp p.1.property, mul_one]

lemma region {p : S k × ℝ} (hp : p ∈ w.strip) :
    ray p ∈ A.chart.source ∩ A.chart ⁻¹' B.bodyᶜ :=
  w.sub (mem_closedBall_zero_iff.mpr ((w.length hp).le.trans (add_le_add_left hp.2.le _)))

def enter (A : Disk (k+1) M) (p : S k × ℝ) := A.chart (ray p)

lemma into {p : S k × ℝ} (hp : p ∈ w.strip) : enter A p ∈ w.patch := by
  have hs := (w.region hp).1
  refine ⟨A.chart.map_source hs, ?_⟩
  change ‖A.chart.symm (A.chart (ray p))‖ ∈ Ioo _ _
  rw [A.chart.left_inv hs, w.length hp]
  exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

lemma side {p : S k × ℝ} (hp : p ∈ w.strip) :
    enter A p ∈ complement A B ↔ 0 ≤ p.2 := by
  have hb : enter A p ∉ interior B.body := fun h => (w.region hp).2 (interior_subset h)
  rw [complement, mem_compl_iff, mem_union, or_iff_left hb, enter, interior_iff A (w.region hp).1,
    w.length hp]
  rw [not_lt, le_add_iff_nonneg_left]

local instance rankFact : Fact (Module.finrank ℝ (V k) = k + 1) := ⟨by simp [V]⟩
lemma smoothEnter : ContMDiffOn ((𝓡 k).prod 𝓘(ℝ, ℝ)) M.model ∞ (enter A) w.strip := by
  have h : ContMDiff ((𝓡 k).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V k) ∞ (@ray k) :=
    (contMDiff_snd.add (contMDiff_const (c := (1 : ℝ)))).smul
      ((contMDiff_coe_sphere (E := V k) (n := k)).comp contMDiff_fst)
  exact A.smooth.comp h.contMDiffOn (fun _ hp => (w.region hp).1)

def vec (x : w.patch) : V k := A.chart.symm x.val

lemma bounds (x : w.patch) : ‖w.vec x‖ ∈ Ioo 0 (w.r + 1) := x.property.2

def coord (x : w.patch) : S k × ℝ :=
  (⟨‖w.vec x‖⁻¹ • w.vec x, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (w.bounds x).1), inv_mul_cancel₀ (w.bounds x).1.ne']⟩,
    ‖w.vec x‖ - 1)

lemma smoothCoord : ContMDiff M.model ((𝓡 k).prod 𝓘(ℝ, ℝ)) ∞ w.coord := by
  have hv : ContMDiff M.model 𝓘(ℝ, V k) ∞ w.vec :=
    A.inverse.comp_contMDiff contMDiff_subtype_val (fun x => x.property.1)
  have hn : ContMDiff M.model 𝓘(ℝ, ℝ) ∞ (fun x => ‖w.vec x‖) := fun x =>
    (contDiffAt_norm ℝ (norm_pos_iff.mp (w.bounds x).1)).contMDiffAt.comp x (hv x)
  exact (((hn.inv₀ (fun x => (w.bounds x).1.ne')).smul hv).codRestrict_sphere (n := k)
    (fun x => (w.coord x).1.property)).prodMk (hn.sub contMDiff_const)

lemma coord_strip (x : w.patch) : w.coord x ∈ w.strip := by
  change ‖w.vec x‖ - 1 ∈ Ioo _ _
  exact ⟨by linarith [(w.bounds x).1], by linarith [(w.bounds x).2]⟩

lemma right (x : w.patch) : enter A (w.coord x) = x.val := by
  change A.chart ((‖w.vec x‖ - 1 + 1) • (‖w.vec x‖⁻¹ • w.vec x)) = x.val
  rw [sub_add_cancel, smul_inv_smul₀ (w.bounds x).1.ne']
  exact A.chart.right_inv x.property.1

lemma left (p : S k × ℝ) (h : p ∈ w.strip) :
    w.coord ⟨enter A p, w.into h⟩ = p := by
  have he : w.vec ⟨enter A p, w.into h⟩ = ray p := A.chart.left_inv (w.region h).1
  apply Prod.ext
  · apply Subtype.ext
    change ‖w.vec _‖⁻¹ • w.vec _ = p.1.val
    rw [he, w.length h, ray, inv_smul_smul₀ (by linarith [h.1] : p.2 + 1 ≠ 0)]
  · change ‖w.vec _‖ - 1 = p.2
    rw [he, w.length h, add_sub_cancel_right]

lemma frontier_iff {p : S k × ℝ} (hp : p ∈ w.strip) :
    enter A p ∈ frontier A.body ↔ p.2 = 0 := by
  have h := (diskImage A).frontier (w.region hp).1
  rw [frontier_closedBall _ one_ne_zero, mem_sphere_zero_iff_norm, w.length hp,
    add_eq_right] at h
  exact h

lemma zero_range : range (fun x : S k => enter A (x, 0)) = frontier A.body := by
  have h := (diskImage A).frontier.image_eq
  have ht : A.body ⊆ A.chart.target := image_subset_iff.mpr (A.contains.trans A.chart.mapsTo)
  rw [frontier_closedBall _ one_ne_zero,
    inter_eq_self_of_subset_right (sphere_subset_closedBall.trans A.contains),
    inter_eq_self_of_subset_right ((bodyCompact A).isClosed.frontier_subset.trans ht)] at h
  rw [← h]
  simp only [enter, ray, zero_add, one_smul]
  ext y; exact ⟨fun ⟨x,hx⟩ => ⟨x.val,x.property,hx⟩, fun ⟨x,hx,hy⟩ => ⟨⟨x,hx⟩,hy⟩⟩

lemma zero_mem (x : S k) : (x, (0:ℝ)) ∈ w.strip := ⟨neg_one_lt_zero, w.pos⟩

def sectionMap (A : Disk (k+1) M) (x : S k) := enter A (x, 0)

def sectionLift (x : S k) : w.patch :=
  ⟨sectionMap A x, w.into (w.zero_mem x)⟩

include w in
lemma smoothSection : ContMDiff (𝓡 k) M.model ∞ (sectionMap A) :=
  w.smoothEnter.comp_contMDiff (contMDiff_id.prodMk contMDiff_const) w.zero_mem

lemma smoothLift : ContMDiff (𝓡 k) M.model ∞ w.sectionLift :=
  (ContMDiff.subtypeVal_comp_iff _ _).mp (smoothSection w)

lemma retract : Function.LeftInverse (Prod.fst ∘ w.coord) w.sectionLift :=
  fun x => congrArg Prod.fst (w.left (x,0) (w.zero_mem x))

include w in
lemma embeddingSection : Topology.IsEmbedding (sectionMap A) :=
  Topology.IsEmbedding.subtypeVal.comp
    (w.retract.isEmbedding w.smoothCoord.continuous.fst w.smoothLift.continuous)

include w in
lemma immersionSection (x : S k) :
    Function.Injective (mfderiv (𝓡 k) M.model (sectionMap A) x) := by
  have ht : sectionMap A x ∈ A.chart.target := (w.sectionLift x).property.1
  have hi := (A.inverse.contMDiffAt (A.chart.open_target.mem_nhds ht)).mdifferentiableAt
    (by simp)
  have he : A.chart.symm ∘ sectionMap A = (Subtype.val : S k → V k) := by
    funext y
    change A.chart.symm (A.chart (ray (y,0))) = y.val
    rw [A.chart.left_inv (w.region (w.zero_mem y)).1]
    simp [ray]
  have h : Function.Injective
      (mfderiv (𝓡 k) 𝓘(ℝ, V k) (A.chart.symm ∘ sectionMap A) x) := by
    rw [he]
    exact injective_mvfderiv_subtypeVal_sphere (n := k) x
  rw [mfderiv_comp x hi ((smoothSection w x).mdifferentiableAt (by simp))] at h
  exact Function.Injective.of_comp h

def faceOpen : TopologicalSpace.Opens (complement A B) :=
  ⟨Subtype.val ⁻¹' (w.patch : Set M), w.patch.isOpen.preimage continuous_subtype_val⟩

def fromFace (x : w.faceOpen) : w.patch := ⟨x.val.val, x.property⟩

lemma coord_half (x : w.faceOpen) : (w.coord (w.fromFace x)).2 ∈ Ico 0 w.r := by
  have h := w.coord_strip (w.fromFace x)
  refine ⟨(w.side h).mp ?_, h.2⟩
  rw [w.right]
  exact x.val.property

lemma half_strip (p : S k × ↥(Ico 0 w.r)) : (p.1,p.2.val) ∈ w.strip :=
  ⟨neg_one_lt_zero.trans_le p.2.property.1,p.2.property.2⟩

def collar : (S k × ↥(Ico 0 w.r)) ≃ₜ w.faceOpen where
  toFun p := ⟨⟨enter A (p.1,p.2.val), (w.side (w.half_strip p)).mpr p.2.property.1⟩,
    w.into (w.half_strip p)⟩
  invFun x := ((w.coord (w.fromFace x)).1, ⟨(w.coord (w.fromFace x)).2, w.coord_half x⟩)
  left_inv p := by
    have h := w.left _ (w.half_strip p)
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    exact Prod.ext h₁ (Subtype.ext h₂)
  right_inv x := Subtype.ext (Subtype.ext (w.right (w.fromFace x)))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact w.smoothEnter.continuousOn.comp_continuous
      (continuous_fst.prodMk continuous_snd.subtype_val) w.half_strip
  continuous_invFun := by
    have hc : Continuous w.fromFace :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have h := w.smoothCoord.continuous.comp hc
    exact h.fst.prodMk (h.snd.subtype_mk _)

lemma outside {p : S k × ℝ} (hp : p ∈ w.strip) :
    enter A p ∈ (A.body ∪ B.body)ᶜ ↔ 0 < p.2 := by
  have hb : enter A p ∉ B.body := (w.region hp).2
  rw [mem_compl_iff, mem_union, or_iff_left hb, enter, diskImage A (w.region hp).1,
    mem_closedBall_zero_iff, w.length hp, not_le, lt_add_iff_pos_left]

include w in
lemma in_patch : frontier A.body ⊆ w.patch := by
  rw [← zero_range (A := A)]
  rintro _ ⟨x,rfl⟩
  exact w.into (w.zero_mem x)

lemma avoids : (w.patch : Set M) ⊆ B.bodyᶜ := by
  intro y hy
  let x : w.patch := ⟨y, hy⟩
  have h : enter A (w.coord x) ∈ B.bodyᶜ := (w.region (w.coord_strip x)).2
  rw [w.right] at h
  exact h

end Width

lemma compactComplement (hM : ClosedSpace M) : IsCompact (complement D E) := by
  let := hM.1
  exact (isOpen_interior.union isOpen_interior).isClosed_compl.isCompact

lemma decompose (hd : Disjoint D.body E.body) :
    complement D E = (D.body ∪ E.body)ᶜ ∪ frontier D.body ∪ frontier E.body := by
  rw [complement, (bodyCompact D).isClosed.frontier_eq, (bodyCompact E).isClosed.frontier_eq]
  have hD : interior D.body ⊆ D.body := interior_subset
  have hE : interior E.body ⊆ E.body := interior_subset
  exact Set.ext (fun x => by
    simp only [mem_compl_iff, mem_union, mem_sdiff]
    specialize hD (a := x)
    specialize hE (a := x)
    have h : x ∈ D.body → x ∈ E.body → False := fun hx => Set.disjoint_left.mp hd hx
    tauto)

lemma widths {A B : Disk (k+1) M} (hd : Disjoint A.body B.body) :
    Nonempty (Width A B) := by
  obtain ⟨r, hr, hs⟩ := wider A B hd
  exact ⟨⟨r,hr,hs⟩⟩

lemma cover {A B : Disk (k+1) M} (hd : Disjoint A.body B.body)
    (w : Width A B) (v : Width B A) :
    complement A B ⊆ (A.body ∪ B.body)ᶜ ∪ w.patch ∪ v.patch := by
  rw [decompose A B hd]
  exact union_subset_union (union_subset_union (Subset.refl _) w.in_patch) v.in_patch

end IndexGeometry.TOP08.Puncture.Radial

namespace IndexGeometry.TOP08.Puncture.Radial
open Geometry Set

def reverse (F : Space) (o : GEO12.Orientation F) : GEO12.Orientation F where
  sign x b := -o.sign x b
  unit x b := by rw [abs_neg, o.unit]
  change x b c := by rw [o.change x b c, mul_neg]
  continuous U ho b hb := (o.continuous U ho b hb).neg

variable {n : ℕ} {M W : Space} {D E : Disk n M}

lemma regularClosed (A : Disk n M) : closure (interior A.body) = A.body := by
  refine Subset.antisymm (closure_minimal interior_subset (bodyCompact A).isClosed) ?_
  rintro _ ⟨x,hx,rfl⟩
  have h := (diskImage A).interior.closure (A.contains hx)
  rw [interior_closedBall _ one_ne_zero, closure_ball _ one_ne_zero] at h
  exact h.mpr hx

lemma complementInterior (A B : Disk n M) :
    interior (complement A B) = (A.body ∪ B.body)ᶜ := by
  rw [complement, interior_compl, closure_union, regularClosed, regularClosed]

lemma complementFrontier (hd : Disjoint D.body E.body) :
    frontier (complement D E) = frontier D.body ∪ frontier E.body := by
  have hc : IsClosed (complement D E) :=
    (isOpen_interior.union isOpen_interior).isClosed_compl
  rw [hc.frontier_eq, complementInterior, decompose D E hd]
  have hD := (bodyCompact D).isClosed.frontier_subset
  have hE := (bodyCompact E).isClosed.frontier_subset
  ext x
  have h₁ : x ∈ frontier D.body → x ∈ D.body := fun h => hD h
  have h₂ : x ∈ frontier E.body → x ∈ E.body := fun h => hE h
  simp only [mem_union, mem_compl_iff, mem_sdiff]
  tauto

lemma connectedFace (hn : 3 ≤ n) (A : Disk n M) :
    ConnectedSpace (frontier A.body) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [← Width.zero_range (A := A)]
    have hr : 1 < Module.rank ℝ (V k) := by
      rw [← Module.finrank_eq_rank]
      simp [V]
      omega
    let : ConnectedSpace (S k) :=
      isConnected_iff_connectedSpace.mp (isConnected_sphere hr 0 zero_le_one)
    apply isConnected_iff_connectedSpace.mp
    apply isConnected_range
    have h : Continuous (Subtype.val : S k → V k) := continuous_subtype_val
    simp only [Width.enter, Width.ray, zero_add, one_smul]
    exact A.chart.continuousOn.comp_continuous h
      (fun x => A.contains (Metric.sphere_subset_closedBall x.property))

theorem assemble (hn : 3 ≤ n) (hd : Disjoint D.body E.body) (hM : ClosedSpace M)
    (j : W → M) (dim : W.dim = n) (emb : GEO12.Embedding W M j)
    (ran : range j = complement D E)
    (bd : ∀ x, x ∈ W.model.boundary W ↔ j x ∈ frontier D.body ∪ frontier E.body)
    (F G : Space) (cf : ClosedSpace F) (cg : ClosedSpace G)
    (i : BoundaryMarking F W) (o : BoundaryMarking G W)
    (ri : range (j ∘ i.incl) = frontier D.body)
    (ro : range (j ∘ o.incl) = frontier E.body)
    (ci : Collar i) (co : Collar o)
    (ow : GEO12.Orientation W) (oi : GEO12.Orientation F) (oo : GEO12.Orientation G)
    (si : BoundaryOrientation i ow oi) (so : BoundaryOrientation o ow oo) :
    ∃ (B : IncomingManifold) (C : MarkedCobordism B) (j : C.W → M), Realizes D E C j := by
  have cw : CompactSpace W := by
    constructor
    rw [emb.2.isCompact_iff, image_univ, ran]
    exact compactComplement D E hM
  have disj : Disjoint (range i.incl) (range o.incl) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,rfl⟩ ⟨y,hy⟩
    have hi : j (i.incl x) ∈ frontier D.body := ri ▸ mem_range_self (f := j ∘ i.incl) x
    have ho : j (i.incl x) ∈ frontier E.body := by
      rw [← ro, ← hy]
      exact mem_range_self y
    exact disjoint_left.mp hd ((bodyCompact D).isClosed.frontier_subset hi)
      ((bodyCompact E).isClosed.frontier_subset ho)
  have boundary : W.model.boundary W = range i.incl ∪ range o.incl := by
    ext x
    rw [bd, ← ri, ← ro, range_comp, range_comp, mem_union, mem_union,
      emb.2.injective.mem_set_image, emb.2.injective.mem_set_image]
  have conn : ConnectedSpace F := by
    apply (emb.2.comp i.embedding.2).toHomeomorph.connectedSpace_iff.mpr
    rw [ri]
    exact connectedFace hn D
  let base : IncomingManifold := ⟨F,cf,conn,oi⟩
  let C : MarkedCobordism base :=
    ⟨W,cw,ow,G,cg,reverse G oo,i,o,disj,boundary,ci,co,si,oo,so,
      fun x b => (neg_neg (oo.sign x b)).symm⟩
  exact ⟨base,C,j,dim,emb,ran,ri,ro⟩


def marking (hd : Disjoint D.body E.body) (j : W → M)
    (emb : GEO12.Embedding W M j)
    (bd : ∀ x, x ∈ W.model.boundary W ↔ j x ∈ frontier D.body ∪ frontier E.body)
    (F : Space) (cf : ClosedSpace F) (dim : W.dim = F.dim + 1)
    (i : F → W) (si : SmoothMap F W i) (hi : GEO12.Embedding F M (j ∘ i))
    (ri : range (j ∘ i) = frontier D.body) : BoundaryMarking F W where
  dim := dim
  noBoundary := cf.2
  incl := i
  embedding := by
    refine ⟨⟨si, fun x => ?_⟩, ?_⟩
    · have h := hi.1.2 x
      rw [mfderiv_comp x ((emb.1.1 (i x)).mdifferentiableAt (by simp))
        ((si x).mdifferentiableAt (by simp))] at h
      exact Function.Injective.of_comp h
    · exact Topology.IsEmbedding.of_comp (ContMDiff.continuous si) emb.2.continuous hi.2
  face := by
    refine ⟨j ⁻¹' E.bodyᶜ, (bodyCompact E).isClosed.isOpen_compl.preimage emb.2.continuous, ?_⟩
    ext x
    have h : j x ∈ frontier D.body ↔ x ∈ range i := by
      rw [← ri, range_comp, emb.2.injective.mem_set_image]
    rw [mem_inter_iff, bd, mem_union, ← h]
    exact ⟨fun hx => ⟨disjoint_left.mp hd ((bodyCompact D).isClosed.frontier_subset hx),
      Or.inl hx⟩, fun ⟨hn,hor⟩ =>
        hor.resolve_right fun he => hn ((bodyCompact E).isClosed.frontier_subset he)⟩



/-- Trivialize the determinant-ray cover by lifting the identity. -/
theorem orientPresentation (X : Space) [SimplyConnectedSpace X] :
    Nonempty (SmoothManifolds.OrientationData.Orientation X.presentation) := by
  let := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace
    X.presentation.topologicalManifold
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let y := (SmoothManifolds.OrientationCover.fiberEquiv X.presentation x).symm true
  have cov := SmoothManifolds.OrientationCover.isCovering_projection (S := X.presentation)
  obtain ⟨s, ⟨_, hs⟩, _⟩ :=
    cov.existsUnique_continuousMap_lifts (ContinuousMap.id X) x y.val y.property
  exact SmoothManifolds.OrientationCover.orientation_of_section s s.continuous hs

end IndexGeometry.TOP08.Puncture.Radial

namespace IndexGeometry.TOP08.Puncture.Domain
open SmoothManifolds (ModelKind)
open Geometry SmoothManifolds.ModelData SmoothManifolds.AtlasData
  IndexGeometry.TOP05.Collars Set Filter
open scoped Topology
set_option maxHeartbeats 250000
variable {X Y H L : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace H]
  [NormedAddCommGroup L] [NormedSpace ℝ L] (I : ModelWithCorners ℝ L H) [ChartedSpace H Y]
  (j : X → Y) {n : ℕ} {a : ModelKind}

/-- The coordinate map extends locally to an ambient diffeomorphism.
This gives smooth extensions of all changes of chart, even at the seam. -/
def charts (n : ℕ) (a : ModelKind) : Set (ModelChart n a X) :=
  {c | ∃ e : OpenPartialHomeomorph Y (Euclidean n),
    ContMDiffOn I 𝓘(ℝ, Euclidean n) ∞ e e.source ∧
    ContMDiffOn 𝓘(ℝ, Euclidean n) I ∞ e.symm e.target ∧
    ∀ x ∈ c.source, j x ∈ e.source ∧ (c x).val = e (j x)}

lemma regular (hc : IsAtlas (charts I j n a)) : IsContDiffAtlas ⊤ (charts I j n a) := by
  apply atlas_of_extends _ hc
  rintro c ⟨e,_,he,ce⟩ d ⟨f,hf,_,df⟩ x hx hy
  refine ⟨e.target ∩ e.symm ⁻¹' f.source, e.isOpen_inter_preimage_symm f.open_source,
    ?_, f ∘ e.symm, ?_, ?_⟩
  · rw [(ce x hx).2]
    exact ⟨e.map_source (ce x hx).1, by
      rw [mem_preimage, e.left_inv (ce x hx).1]; exact (df x hy).1⟩
  · exact (hf.comp (he.mono inter_subset_left) (fun _ h => h.2)).contDiffOn
  · filter_upwards [c.open_source.mem_nhds hx, d.open_source.mem_nhds hy] with z hz hz'
    rw [Function.comp_apply, (ce z hz).2, e.left_inv (ce z hz).1, (df z hz').2]

variable [T2Space X] [SecondCountableTopology X]
  (J : ModelWithCorners ℝ (Euclidean n) (ModelSpace n a)) (inc : ∀ x, J x = x.val)
  (hc : IsAtlas (charts I j n a))

def bundle := fromAtlas J inc _ (regular I j hc)

abbrev inclusion : bundle I j J inc hc → Y := j

lemma preferred (x : bundle I j J inc hc) :
    ∃ e : OpenPartialHomeomorph Y (Euclidean n),
      ContMDiffAt I 𝓘(ℝ, Euclidean n) ∞ e (j x) ∧
      ContMDiffAt 𝓘(ℝ, Euclidean n) I ∞ e.symm (extChartAt (bundle I j J inc hc).model x x) ∧
      (extChartAt (bundle I j J inc hc).model x : bundle I j J inc hc → Euclidean n) =ᶠ[𝓝 x] e ∘ inclusion I j J inc hc ∧
      inclusion I j J inc hc =ᶠ[𝓝 x] e.symm ∘ extChartAt (bundle I j J inc hc).model x := by
  let W := bundle I j J inc hc
  let c := chartAt (ModelSpace W.dim W.kind) x
  have h : c ∈ charts I j n a := chart_mem_atlas (ModelSpace W.dim W.kind) x
  obtain ⟨e,he,hi,hs⟩ := h
  have hx : x ∈ c.source := mem_chart_source (ModelSpace W.dim W.kind) x
  have eq (z : W) (hz : z ∈ c.source) : extChartAt (bundle I j J inc hc).model x z = e (j z) :=
    (inc (c z)).trans (hs z hz).2
  refine ⟨e, he.contMDiffAt (e.open_source.mem_nhds (hs x hx).1), ?_, ?_, ?_⟩
  · rw [eq x hx]
    exact hi.contMDiffAt (e.open_target.mem_nhds (e.map_source (hs x hx).1))
  · filter_upwards [c.open_source.mem_nhds hx] with z hz using eq z hz
  · filter_upwards [c.open_source.mem_nhds hx] with z hz
    exact (e.left_inv (hs z hz).1).symm.trans (congrArg e.symm (eq z hz).symm)

lemma smooth : ContMDiff (bundle I j J inc hc).model I ∞ (inclusion I j J inc hc) := by
  intro x
  obtain ⟨e,_,hg,_,he⟩ := preferred I j J inc hc x
  exact (hg.comp x contMDiffAt_extChartAt).congr_of_eventuallyEq he

lemma injective (x : bundle I j J inc hc) :
    Function.Injective (mfderiv (bundle I j J inc hc).model I (inclusion I j J inc hc) x) := by
  obtain ⟨e,hf,_,he,_⟩ := preferred I j J inc hc x
  have h := he.mfderiv_eq (I := (bundle I j J inc hc).model) (I' := 𝓘(ℝ, Euclidean (bundle I j J inc hc).dim))
  erw [mfderiv_extChartAt_self, mfderiv_comp x (hf.mdifferentiableAt (by simp))
    ((smooth I j J inc hc x).mdifferentiableAt (by simp))] at h
  intro u v huv
  apply (show Function.Injective (ContinuousLinearMap.id ℝ
    (TangentSpace (bundle I j J inc hc).model x)) from Function.injective_id)
  exact (DFunLike.congr_fun h u).trans ((congrArg (fun z =>
    (tangentSpaceCast 𝓘(ℝ, Euclidean n) ((e ∘ inclusion I j J inc hc) x)
      (@id (Euclidean n) (extChartAt (bundle I j J inc hc).model x x)))
      (mfderiv I 𝓘(ℝ, Euclidean n) e (j x) z)) huv).trans (DFunLike.congr_fun h v).symm)

variable {N K P : Type} [TopologicalSpace N] [TopologicalSpace K]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {R : ModelWithCorners ℝ P K} [ChartedSpace K N]

lemma lift (hj : Topology.IsEmbedding j) {f : N → bundle I j J inc hc} {s : Set N}
    (h : ContMDiffOn R I ∞ (inclusion I j J inc hc ∘ f) s) : ContMDiffOn R (bundle I j J inc hc).model ∞ f s := by
  intro x hx
  have hj' : Topology.IsEmbedding (inclusion I j J inc hc) := hj
  have ht := hj'.isInducing.continuousWithinAt_iff.mpr (h x hx).continuousWithinAt
  obtain ⟨e,he,_,eq,_⟩ := preferred I j J inc hc (f x)
  rw [contMDiffWithinAt_iff_target]
  exact ⟨ht, (he.comp_contMDiffWithinAt x (h x hx)).congr_of_eventuallyEq
    (eq.comp_tendsto ht) eq.eq_of_nhds⟩

def fullEquiv (n : ℕ) : Euclidean n ≃ₜ ModelSpace n .euclidean :=
  (Homeomorph.Set.univ (Euclidean n)).symm

def full (n : ℕ) : ModelWithCorners ℝ (Euclidean n) (ModelSpace n .euclidean) :=
  ModelWithCorners.ofConvexRange (fullEquiv n).symm.toPartialEquiv rfl
    convex_univ (fullEquiv n).symm.continuous (fullEquiv n).continuous
    (by simp)

lemma full_val (n : ℕ) (x : ModelSpace n .euclidean) : full n x = x.val := rfl

open Radial
local instance rankFact (k : ℕ) : Fact (Module.finrank ℝ (V k) = k + 1) := ⟨by simp [V]⟩

def sphereChart (x : S n) : OpenPartialHomeomorph (S n) (Euclidean n) :=
  (chartAt (EuclideanSpace ℝ (Fin n)) x).trans
    (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toOpenPartialHomeomorph

lemma sphereAtlas (n : ℕ) : IsAtlas (charts (𝓡 n) (id : S n → S n) n .euclidean) := by
  intro x
  let e := sphereChart x
  let c := e.trans (fullEquiv n).toOpenPartialHomeomorph
  refine ⟨c, ⟨e, ?_, ?_, fun y hy => ⟨hy.1, rfl⟩⟩, ⟨⟨mem_chart_source _ _, trivial⟩, trivial⟩⟩
  · exact ((EuclideanSpace.equiv (Fin n) ℝ).contDiff.contMDiff.comp_contMDiffOn
      contMDiffOn_chart).mono inter_subset_left
  · let d := chartAt (EuclideanSpace ℝ (Fin n)) x
    let l := (EuclideanSpace.equiv (Fin n) ℝ).symm
    have hs : ContMDiffOn (𝓡 n) (𝓡 n) ∞ d.symm d.target :=
      contMDiffOn_chart_symm (x := x)
    have hl : ContMDiff 𝓘(ℝ, Euclidean n) (𝓡 n) ∞ l := l.contDiff.contMDiff
    exact hs.comp (hl.contMDiffOn (s := e.target)) (fun _ h => h.2)

def face (n : ℕ) : Space := bundle (𝓡 n) id (full n) (full_val n) (sphereAtlas n)
def faceVal (n : ℕ) : face n → S n := id
def faceMk (n : ℕ) : S n → face n := id

lemma faceSmooth (n : ℕ) : ContMDiff (face n).model (𝓡 n) ∞ (faceVal n) :=
  smooth (𝓡 n) id (full n) (full_val n) (sphereAtlas n)

lemma faceInverse (n : ℕ) : ContMDiff (𝓡 n) (face n).model ∞ (faceMk n) := by
  rw [← contMDiffOn_univ]
  apply lift (𝓡 n) id (full n) (full_val n) (sphereAtlas n) Topology.IsEmbedding.id
  exact contMDiff_id.contMDiffOn

lemma faceClosed (n : ℕ) : ClosedSpace (face n) := by
  refine ⟨show CompactSpace (S n) from inferInstance, ?_⟩
  have hr : range (face n).model = univ := by
    exact eq_univ_of_forall (fun y => ⟨⟨y,trivial⟩,rfl⟩)
  ext x
  simp [ModelWithCorners.boundary, ModelWithCorners.IsBoundaryPoint,
    hr]

lemma restrictChart {s : Set Y} (x : s) (e : OpenPartialHomeomorph Y (Euclidean n))
    (hx : x.val ∈ e.source) (hs : e.IsImage s (modelSet n a))
    (hf : ContMDiffOn I 𝓘(ℝ, Euclidean n) ∞ e e.source)
    (hg : ContMDiffOn 𝓘(ℝ, Euclidean n) I ∞ e.symm e.target) :
    ∃ c ∈ charts I (Subtype.val : s → Y) n a, x ∈ c.source := by
  classical
  let U : Set s := Subtype.val ⁻¹' e.source
  let V : Set (ModelSpace n a) := Subtype.val ⁻¹' e.target
  let f (z : s) : ModelSpace n a :=
    if h : z ∈ U then ⟨e z.val, (hs h).mpr z.property⟩ else ⟨e x.val, (hs hx).mpr x.property⟩
  let g (y : ModelSpace n a) : s :=
    if h : y ∈ V then ⟨e.symm y.val, (hs.symm h).mpr y.property⟩ else x
  have fe (z : s) (hz : z ∈ U) : (f z).val = e z.val := by simp [f,hz]
  have ge (y : ModelSpace n a) (hy : y ∈ V) : (g y).val = e.symm y.val := by simp [g,hy]
  have ft : MapsTo f U V := by
    intro z hz
    change (f z).val ∈ e.target
    rw [fe z hz]
    exact e.map_source hz
  have gt : MapsTo g V U := by
    intro y hy
    change (g y).val ∈ e.source
    rw [ge y hy]
    exact e.map_target hy
  let c : ModelChart n a s := {
    toFun := f
    invFun := g
    source := U
    target := V
    map_source' := ft
    map_target' := gt
    left_inv' := fun z hz => Subtype.ext (by rw [ge _ (ft hz), fe z hz, e.left_inv hz])
    right_inv' := fun y hy => Subtype.ext (by rw [fe _ (gt hy), ge y hy, e.right_inv hy])
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target.preimage continuous_subtype_val
    continuousOn_toFun := Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
      ((e.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun z hz => fe z hz))
    continuousOn_invFun := Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp continuous_subtype_val.continuousOn (fun _ h => h)).congr
        (fun y hy => ge y hy)) }
  exact ⟨c,⟨e,hf,hg,fun z hz => ⟨hz,fe z hz⟩⟩,hx⟩

lemma interiorChart {M : Space} (hM : ClosedSpace M) {s : Set M} (x : s)
    (hx : x.val ∈ interior s) {d : ℕ} (hd : M.dim = d + 1) :
    ∃ c ∈ charts M.model (Subtype.val : s → M) (d+1) .halfSpace, x ∈ c.source := by
  let l : Euclidean M.dim ≃L[ℝ] Euclidean (d+1) :=
    ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) (finCongr hd)
  let e := fullChart hM x.val
  let b : Euclidean (d+1) := 1 - l (e x.val)
  let t := l.toHomeomorph.trans (Homeomorph.addLeft b)
  let g := e.trans t.toOpenPartialHomeomorph
  have gf : ContMDiffOn M.model 𝓘(ℝ, Euclidean (d+1)) ∞ g g.source := by
    have ht : ContDiff ℝ ∞ t := contDiff_const.add l.contDiff
    have hf : ContMDiffOn M.model 𝓘(ℝ, Euclidean M.dim) ∞ e e.source := by
      change ContMDiffOn M.model 𝓘(ℝ, Euclidean M.dim) ∞ (extChartAt M.model x.val) (extChartAt M.model x.val).source
      rw [extChartAt_source]
      exact contMDiffOn_extChartAt
    exact (ht.contMDiff.comp_contMDiffOn hf).mono inter_subset_left
  have gi : ContMDiffOn 𝓘(ℝ, Euclidean (d+1)) M.model ∞ g.symm g.target := by
    have ht : ContDiff ℝ ∞ t.symm := l.symm.contDiff.comp (contDiff_const.add contDiff_id)
    have hi : ContMDiffOn 𝓘(ℝ, Euclidean M.dim) M.model ∞ e.symm e.target :=
      contMDiffOn_extChartAt_symm x.val
    exact hi.comp (ht.contMDiff.contMDiffOn (s := g.target)) (fun _ h => h.2)
  let U := interior s ∩ (g.source ∩ g ⁻¹' {v | 0 < v (Fin.last d)})
  have ho : IsOpen U := isOpen_interior.inter
    (g.isOpen_inter_preimage (isOpen_lt continuous_const (continuous_apply _)))
  have gx : g x.val = 1 := sub_add_cancel _ _
  have hxs : x.val ∈ g.source := ⟨mem_extChartAt_source _, trivial⟩
  have hxu : x.val ∈ U := ⟨hx,hxs,by rw [mem_preimage,gx]; exact (zero_lt_one : (0:ℝ) < 1)⟩
  apply restrictChart M.model x (g.restrOpen U ho) ⟨hxs,hxu⟩
  · intro y hy
    exact iff_of_true (show 0 ≤ g y (Fin.last d) from le_of_lt hy.2.2.2)
      (interior_subset hy.2.1)
  · exact gf.mono inter_subset_left
  · exact gi.mono inter_subset_left

namespace Polar
variable {M : Space} {A B : Disk (n+1) M} (w : Width A B) (x : w.patch)

open Radial.Width

def polar (y : M) : S n × ℝ := by
  classical
  exact if h : y ∈ w.patch then w.coord ⟨y,h⟩ else w.coord x

lemma polar_eq (y : w.patch) : polar w x y.val = w.coord y := by
  simp [polar, y.property]

lemma polar_smooth : ContMDiffOn M.model ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ (polar w x) w.patch := by
  intro y hy
  have h : (fun z : w.patch => polar w x z.val) = w.coord := funext (polar_eq w x)
  have hs := w.smoothCoord
  rw [← h] at hs
  exact (contMDiffAt_subtype_iff (f := polar w x) (x := (⟨y,hy⟩ : w.patch)) |>.mp
    (hs ⟨y,hy⟩)).contMDiffWithinAt

def polarChart : OpenPartialHomeomorph M (S n × ℝ) where
  toFun := polar w x
  invFun := enter A
  source := w.patch
  target := w.strip
  map_source' := fun y hy => by
    rw [show polar w x y = w.coord ⟨y,hy⟩ from polar_eq w x ⟨y,hy⟩]
    exact w.coord_strip _
  map_target' := fun _ h => w.into h
  left_inv' := fun y hy => (congrArg (enter A) (polar_eq w x ⟨y,hy⟩)).trans (w.right _)
  right_inv' := fun p hp => (polar_eq w x ⟨_,w.into hp⟩).trans (w.left p hp)
  open_source := w.patch.isOpen
  open_target := isOpen_Ioo.preimage continuous_snd
  continuousOn_toFun := (polar_smooth w x).continuousOn
  continuousOn_invFun := w.smoothEnter.continuousOn

lemma polar_side {y : M} (hy : y ∈ (polarChart w x).source) :
    0 ≤ (polarChart w x y).2 ↔ y ∈ complement A B := by
  have h := (w.side ((polarChart w x).map_source hy)).symm
  exact h.trans (iff_of_eq (congrArg (· ∈ complement A B) ((polarChart w x).left_inv hy)))

lemma productChart (p : S n × ℝ) :
    ∃ e : OpenPartialHomeomorph (S n × ℝ) (Euclidean (n+1)), p ∈ e.source ∧
      (∀ q, e q (Fin.last n) = q.2) ∧
      ContMDiffOn ((𝓡 n).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Euclidean (n+1)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, Euclidean (n+1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ e.symm e.target := by
  obtain ⟨c, ⟨e,he,hi,hc⟩,hp⟩ := sphereAtlas n p.1
  let g := e.prod (OpenPartialHomeomorph.refl ℝ)
  let d := g.trans (joinHomeo n).toOpenPartialHomeomorph
  refine ⟨d, ⟨⟨(hc _ hp).1,trivial⟩,trivial⟩, fun q => ?_, ?_, ?_⟩
  · change joinTime (e q.1,q.2) (Fin.last n) = q.2
    simp [joinTime]
  · have hg : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ, Euclidean n × ℝ) ∞ g g.source := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact he.prodMap (contMDiff_id.contMDiffOn (s := univ))
    exact ((joinTime_smooth n).contMDiff.comp_contMDiffOn hg).mono inter_subset_left
  · have hg : ContMDiffOn 𝓘(ℝ, Euclidean n × ℝ) ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ g.symm g.target := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact hi.prodMap (contMDiff_id.contMDiffOn (s := univ))
    have hj : ContDiff ℝ ∞ (joinHomeo n).symm := by
      exact (contDiff_pi.mpr (fun i : Fin n => contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) i.castSucc)).prodMk
        (contDiff_apply ℝ (fun _ : Fin (n+1) => ℝ) (Fin.last n))
    exact hg.comp (hj.contMDiff.contMDiffOn (s := d.target)) (fun _ h => h.2)

lemma boundaryChart {s : Set M} (hs : s = complement A B) (z : s) (hz : z.val ∈ w.patch) :
    ∃ c ∈ charts M.model (Subtype.val : s → M) (n+1) .halfSpace, z ∈ c.source := by
  let x : w.patch := ⟨z.val,hz⟩
  let g := polarChart w x
  obtain ⟨e,hp,hl,he,hi⟩ := productChart (g z.val)
  have hg : ContMDiffOn M.model ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ g g.source := polar_smooth w x
  have hu : ContMDiffOn ((𝓡 n).prod 𝓘(ℝ,ℝ)) M.model ∞ g.symm g.target := w.smoothEnter
  apply restrictChart M.model z (g.trans e) ⟨hz,hp⟩
  · intro y hy
    change 0 ≤ e (g y) (Fin.last n) ↔ y ∈ s
    rw [hl, hs]
    exact polar_side w x hy.1
  · exact he.comp (hg.mono inter_subset_left) (fun _ h => h.2)
  · exact hu.comp (hi.mono inter_subset_left) (fun _ h => h.2)

end Polar

variable {M : Space} {A B : Disk (n+1) M}

lemma domainAtlas (hM : ClosedSpace M) (hd : M.dim = n+1) (dis : Disjoint A.body B.body) :
    IsAtlas (charts M.model (Subtype.val : complement A B → M) (n+1) .halfSpace) := by
  obtain ⟨w⟩ := widths dis
  obtain ⟨v⟩ := widths dis.symm
  intro z
  rcases cover dis w v z.property with (h | h) | h
  · exact interiorChart hM z (by rw [complementInterior]; exact h) hd
  · exact Polar.boundaryChart w rfl z h
  · exact Polar.boundaryChart v (by rw [complement, complement, union_comm]) z h

lemma interiorRange (hj : Topology.IsEmbedding j) (x : bundle I j J inc hc) :
    (bundle I j J inc hc).model.IsInteriorPoint x ↔ j x ∈ interior (range j) := by
  let W := bundle I j J inc hc
  let c := chartAt (ModelSpace W.dim W.kind) x
  let i : W → Y := j
  have hi : Topology.IsEmbedding i := hj
  change W.model.IsInteriorPoint x ↔ i x ∈ interior (range i)
  have h : c ∈ charts I i n a := chart_mem_atlas (ModelSpace W.dim W.kind) x
  obtain ⟨e,_,_,hs⟩ := h
  have hx : x ∈ c.source := mem_chart_source (ModelSpace W.dim W.kind) x
  have eq (z : W) (hz : z ∈ c.source) : c.extend W.model z = e (i z) :=
    (inc (c z)).trans (hs z hz).2
  have sub : i '' c.source ⊆ e.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hs z hz).1
  have im : e '' (i '' c.source) = (c.extend W.model).target := by
    rw [OpenPartialHomeomorph.extend_target_eq_image_source, image_image]
    exact image_congr (fun z hz => (eq z hz).symm)
  have isIm : e.IsImage (i '' c.source) (c.extend W.model).target := by
    apply OpenPartialHomeomorph.IsImage.of_image_eq
    rw [inter_eq_self_of_subset_right sub, ← im,
      inter_eq_self_of_subset_right (image_subset_iff.mpr (sub.trans e.mapsTo))]
  erw [ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (ModelSpace W.dim W.kind) x) hx, eq x hx, isIm.interior (hs x hx).1]
  refine ⟨fun h => interior_mono (image_subset_range _ _) h, fun h => ?_⟩
  obtain ⟨U,ho,hu⟩ := hi.isInducing.isOpen_iff.mp c.open_source
  have hux : i x ∈ U := show x ∈ i ⁻¹' U from hu.symm ▸ hx
  apply mem_interior_iff_mem_nhds.mpr
  apply mem_of_superset (inter_mem (ho.mem_nhds hux) (mem_interior_iff_mem_nhds.mp h))
  rintro _ ⟨hy, z, rfl⟩
  exact ⟨z,hu ▸ (show z ∈ i ⁻¹' U from hy),rfl⟩

structure Cut (A B : Disk (n+1) M) where
  W : Space
  dim : W.dim = n+1
  incl : W → M
  emb : GEO12.Embedding W M incl
  ran : range incl = complement A B
  bd : ∀ x, x ∈ W.model.boundary W ↔ incl x ∈ frontier A.body ∪ frontier B.body
  liftMap : ∀ {N K P : Type} [TopologicalSpace N] [TopologicalSpace K]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {R : ModelWithCorners ℝ P K} [ChartedSpace K N]
    {f : N → W} {s : Set N}, ContMDiffOn R M.model ∞ (incl ∘ f) s → ContMDiffOn R W.model ∞ f s

def cut (hM : ClosedSpace M) (hd : M.dim = n+1) (dis : Disjoint A.body B.body) :
    Cut A B := by
  let i := (Subtype.val : complement A B → M)
  let ha := domainAtlas hM hd dis
  let W := bundle M.model i (lastModel n) (lastModel_val n) ha
  let f : W → M := i
  have hr : range f = complement A B := Subtype.range_coe
  refine ⟨W,rfl,f,⟨⟨smooth M.model i _ _ ha, injective M.model i _ _ ha⟩,
    Topology.IsEmbedding.subtypeVal⟩,hr,?_,?_⟩
  · intro x
    have ht : W.model.IsInteriorPoint x ↔ f x ∈ interior (range f) :=
      interiorRange M.model i _ _ ha Topology.IsEmbedding.subtypeVal x
    change W.model.IsBoundaryPoint x ↔ _
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ht, hr,
      ← complementFrontier dis, frontier, Set.mem_sdiff]
    exact (and_iff_right (subset_closure (show f x ∈ complement A B from
      hr ▸ mem_range_self x))).symm
  · intro N K P _ _ _ _ R _ g s h
    exact lift M.model i _ _ ha Topology.IsEmbedding.subtypeVal (f := g) h

def Cut.swap (C : Cut A B) : Cut B A where
  W := C.W
  dim := C.dim
  incl := C.incl
  emb := C.emb
  ran := by rw [C.ran, complement, complement, union_comm]
  bd x := by rw [C.bd, union_comm]
  liftMap := C.liftMap

namespace Cut
open Radial.Width
variable (C : Cut A B) (w : Width A B)

def base (p : face n × ℝ) : S n × ℝ := (faceVal n p.1, p.2)

def seam (y : face n) : C.W :=
  (show sectionMap A (faceVal n y) ∈ range C.incl from by
    rw [C.ran]
    exact (w.side (w.zero_mem _)).mpr le_rfl).choose

lemma seam_eq : C.incl ∘ C.seam w = sectionMap A ∘ faceVal n := by
  funext y
  exact Exists.choose_spec (show sectionMap A (faceVal n y) ∈ range C.incl from by
    rw [C.ran]; exact (w.side (w.zero_mem _)).mpr le_rfl)

lemma seam_range : range (C.incl ∘ C.seam w) = frontier A.body := by
  rw [C.seam_eq]
  exact zero_range

lemma seam_embed : GEO12.Embedding (face n) M (C.incl ∘ C.seam w) := by
  rw [C.seam_eq]
  refine ⟨⟨(smoothSection w).comp (faceSmooth n), fun y => ?_⟩, ?_⟩
  · rw [mfderiv_comp y ((smoothSection w _).mdifferentiableAt (by simp))
      ((faceSmooth n y).mdifferentiableAt (by simp))]
    exact (immersionSection w _).comp (injective (𝓡 n) id (full n) (full_val n) (sphereAtlas n) y)
  · exact (embeddingSection w).comp (show Topology.IsEmbedding (faceVal n) from
      Topology.IsEmbedding.id (X := S n))

def mark (dis : Disjoint A.body B.body) : BoundaryMarking (face n) C.W :=
  marking dis C.incl C.emb C.bd (face n) (faceClosed n) C.dim (C.seam w)
    (contMDiffOn_univ.mp (C.liftMap (ContMDiff.contMDiffOn (C.seam_embed w).1.1)))
    (C.seam_embed w) (C.seam_range w)

lemma strip_mem {p : face n × ℝ} (h : p.2 ∈ Ico 0 w.r) : base p ∈ w.strip :=
  ⟨neg_one_lt_zero.trans_le h.1,h.2⟩

lemma entry_exists (p : face n × ℝ) (h : p.2 ∈ Ico 0 w.r) :
    enter A (base p) ∈ range C.incl := by
  rw [C.ran]
  exact (w.side (strip_mem w h)).mpr h.1

def entry (p : face n × ℝ) : C.W := by
  classical
  exact if h : p.2 ∈ Ico 0 w.r then (C.entry_exists w p h).choose else C.seam w p.1

lemma entry_eq (p : face n × ℝ) (h : p.2 ∈ Ico 0 w.r) :
    C.incl (C.entry w p) = enter A (base p) := by
  unfold entry
  rw [dite_eq_left h]
  exact (C.entry_exists w p h).choose_spec

lemma entry_smooth : ContMDiffOn ((face n).model.prod 𝓘(ℝ,ℝ)) C.W.model ∞
    (C.entry w) {p | p.2 ∈ Ico 0 w.r} := by
  apply C.liftMap
  have hb : ContMDiff ((face n).model.prod 𝓘(ℝ,ℝ)) ((𝓡 n).prod 𝓘(ℝ,ℝ)) ∞ (@base n) :=
    (faceSmooth n).prodMap contMDiff_id
  exact (w.smoothEnter.comp hb.contMDiffOn (fun _ h => strip_mem w h)).congr
    (fun p hp => C.entry_eq w p hp)

def tube : TopologicalSpace.Opens C.W :=
  ⟨C.incl ⁻¹' w.patch, w.patch.isOpen.preimage C.emb.2.continuous⟩

def tubeIncl (z : C.tube w) : w.patch := ⟨C.incl z.val,z.property⟩

def coordinates (z : C.tube w) : face n × ℝ :=
  Prod.map (faceMk n) id (w.coord (C.tubeIncl w z))

lemma inverseSmooth : ContMDiff C.W.model ((face n).model.prod 𝓘(ℝ,ℝ)) ∞
    (C.coordinates w) := by
  have h : ContMDiff C.W.model M.model ∞ (C.tubeIncl w) := by
    apply (ContMDiff.subtypeVal_comp_iff w.patch _).mp
    exact (show ContMDiff C.W.model M.model ∞ C.incl from C.emb.1.1).comp contMDiff_subtype_val
  exact ((faceInverse n).prodMap contMDiff_id).comp (w.smoothCoord.comp h)

lemma bounds (z : C.tube w) : (C.coordinates w z).2 ∈ Ico 0 w.r := by
  have h := w.coord_strip (C.tubeIncl w z)
  refine ⟨(w.side h).mp ?_,h.2⟩
  rw [w.right, ← C.ran]
  exact mem_range_self z.val

lemma entry_into (p : face n × ℝ) (hp : p.2 ∈ Ico 0 w.r) : C.entry w p ∈ C.tube w := by
  change C.incl (C.entry w p) ∈ w.patch
  rw [C.entry_eq w p hp]
  exact w.into (strip_mem w hp)

lemma entry_inside (p : face n × ℝ) (hp : p.2 ∈ Ioo 0 w.r) :
    C.entry w p ∈ C.W.model.interior C.W := by
  have h : p.2 ∈ Ico 0 w.r := ⟨hp.1.le,hp.2⟩
  rw [show C.W.model.interior C.W = (C.W.model.boundary C.W)ᶜ by
    ext z; exact ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _ ,
    mem_compl_iff, C.bd, C.entry_eq w p h]
  have ho := (w.outside (strip_mem w h)).mpr hp.1
  rintro (ha|hb)
  · exact ho (Or.inl ((bodyCompact A).isClosed.frontier_subset ha))
  · exact ho (Or.inr ((bodyCompact B).isClosed.frontier_subset hb))

def collarChart (dis : Disjoint A.body B.body) : CollarChart (C.mark w dis) where
  width := w.r
  positive := w.pos
  enter := C.entry w
  zero y := C.emb.2.injective ((C.entry_eq w (y,0) ⟨le_rfl,w.pos⟩).trans
    (congrFun (C.seam_eq w) y).symm)
  smooth := C.entry_smooth w
  patch := C.tube w
  into := C.entry_into w
  inside := C.entry_inside w
  coord := C.coordinates w
  inverseSmooth := C.inverseSmooth w
  bounds := C.bounds w
  left p h := by
    have he : C.tubeIncl w ⟨_,C.entry_into w p h⟩ =
        (⟨_,w.into (strip_mem w h)⟩ : w.patch) := Subtype.ext (C.entry_eq w p h)
    rw [coordinates, he, w.left _ (strip_mem w h)]
    rfl
  right y := C.emb.2.injective ((C.entry_eq w _ (C.bounds w y)).trans (w.right (C.tubeIncl w y)))

def collar (dis : Disjoint A.body B.body) : Collar (C.mark w dis) :=
  ⟨_,mem_range_self (C.collarChart w dis)⟩

end Cut

end IndexGeometry.TOP08.Puncture.Domain

namespace IndexGeometry.TOP08.Puncture.Signs
open Geometry Set Filter GEO12 Module SmoothManifolds.ModelData
  SmoothManifolds.OrientationData SmoothManifolds.OrientationResults
  IndexGeometry.TOP05.Collars
open scoped Topology
set_option maxHeartbeats 400000

variable {M : Space}

def pref (x : M) := chartAt (CSpace M) x

lemma pref_mem (x : M) : pref x ∈ M.presentation.smoothStructure.val :=
  M.compatible (chart_mem_atlas _ x)

def localSign (o : SignedCharts M.presentation) (p : M) (x : (pref p).source) : ℝ :=
  signValue (o.sign (pref p) (pref_mem p) x)

def atPoint (o : SignedCharts M.presentation) (x : M) : ℝ :=
  localSign o x ⟨x,mem_chart_source _ x⟩

def changeMap (p x : M) : Euclidean M.dim →L[ℝ] Euclidean M.dim :=
  fderivWithin ℝ (extChartAt M.model p ∘ (extChartAt M.model x).symm)
    (range M.model) (extChartAt M.model x x)

/-- Match the Jacobian in the signed atlas to the change of trivialization
of the Mathlib tangent bundle. Closedness makes the full chart targets open. -/
lemma compatibility (hM : ClosedSpace M) (o : SignedCharts M.presentation)
    (p x : M) (hx : x ∈ (pref p).source) :
    0 < atPoint o x * (changeMap p x).toLinearMap.det * localSign o p ⟨x,hx⟩ := by
  let K := Classical.choice (SmoothManifolds.TangentBundle.fiberCoordinates_exists M.presentation)
  let y : ↥((pref x).source ∩ (pref p).source) := ⟨x,mem_chart_source _ _,hx⟩
  let δ := transitionDeterminant K (pref x) (pref p) (pref_mem x) (pref_mem p) y
  have hδ : δ ≠ 0 :=
    (LinearEquiv.isUnit_det' ((K.equiv (pref x) (pref_mem x) x y.property.1).symm.trans
      (K.equiv (pref p) (pref_mem p) x hx))).ne_zero
  have h := (scalar_sign_compatibility_iff δ hδ _ _).mp
    (o.compatible K (pref x) (pref p) (pref_mem x) (pref_mem p) y)
  let e := fullChart hM x
  let d := fullChart hM p
  have hs : x ∈ e.source := mem_extChartAt_source x
  have ht : x ∈ d.source := by
    change x ∈ (extChartAt M.model p).source
    rw [extChartAt_source]; exact hx
  have hu : e x ∈ (e.symm.trans d).source :=
    ⟨e.map_source hs, by change e.symm (e x) ∈ d.source; rw [e.left_inv hs]; exact ht⟩
  have hd : ContMDiffOn M.model 𝓘(ℝ, Euclidean M.dim) ∞ d d.source := by
    change ContMDiffOn M.model _ ∞ (extChartAt M.model p) (extChartAt M.model p).source
    rw [extChartAt_source]; exact contMDiffOn_extChartAt
  have hi : ContMDiffOn 𝓘(ℝ, Euclidean M.dim) M.model ∞ e.symm e.target :=
    contMDiffOn_extChartAt_symm x
  have hf : ContDiffOn ℝ ∞ (d ∘ e.symm) (e.symm.trans d).source :=
    (hd.comp (hi.mono inter_subset_left) (fun _ hy => hy.2)).contDiffOn
  have eq (z : M) : (pref x z).val = e z := (ext_value x z).symm
  have hch : δ = (changeMap p x).toLinearMap.det := by
    have mem : range M.model ∈ 𝓝 (extChartAt M.model x x) := by
      have hix : M.model.IsInteriorPoint x := by
        rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
        change x ∉ M.model.boundary M
        simp [hM.2]
      exact mem_interior_iff_mem_nhds.mp hix
    rw [changeMap, fderivWithin_of_mem_nhds mem, ← show (pref x x).val =
      extChartAt M.model x x from eq x]
    apply transition_jacobian M.presentation K (pref x) (pref p) (pref_mem x) (pref_mem p)
      y _ (d ∘ e.symm) (e.symm.trans d).open_source _ hf
    · filter_upwards [e.open_source.mem_nhds hs] with z hz
      rw [Function.comp_apply, eq z, e.left_inv hz]
      exact ext_value p z
    · exact (eq x).symm ▸ hu
  rw [← hch]
  exact h

def sgn (t : ℝ) : ℝ := if 0 < t then 1 else -1

lemma sgn_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) : sgn (x*y) = sgn x * sgn y := by
  rcases hx.lt_or_gt with h|h <;> rcases hy.lt_or_gt with k|k
  · simp [sgn, h.not_gt, k.not_gt, mul_pos_of_neg_of_neg h k]
  · simp [sgn, h.not_gt, k, (mul_neg_of_neg_of_pos h k).not_gt]
  · simp [sgn, h, k.not_gt, (mul_neg_of_pos_of_neg h k).not_gt]
  · simp [sgn, h,k,mul_pos h k]

lemma sgn_match {x y : ℝ} (h : 0 < x*y) : sgn x = sgn y := by
  rcases mul_pos_iff.mp h with ⟨hx,hy⟩|⟨hx,hy⟩
  · simp [sgn,hx,hy]
  · simp [sgn,hx.not_gt,hy.not_gt]

lemma sgn_cont {x : ℝ} (hx : x ≠ 0) : ContinuousAt sgn x := by
  rcases hx.lt_or_gt with h|h
  · apply (continuousAt_const (y := (-1:ℝ))).congr
    filter_upwards [gt_mem_nhds h] with t ht using (ite_eq_right (not_lt.mpr (le_of_lt ht))).symm
  · apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [lt_mem_nhds h] with t ht using (ite_eq_left ht).symm

lemma fixed_sign (o : SignedCharts M.presentation) (p : M) :
    ∀ᶠ x in 𝓝 p, ∃ hx : x ∈ (pref p).source, localSign o p ⟨x,hx⟩ = atPoint o p := by
  have ho : IsOpen {z : (pref p).source | localSign o p z = atPoint o p} :=
    ((o.locallyConstant _ _).comp signValue).isOpen_fiber _
  have hp : p ∈ (pref p).source := mem_chart_source _ _
  filter_upwards [((pref p).open_source.isOpenEmbedding_subtypeVal.isOpenMap _ ho).mem_nhds
    (show p ∈ Subtype.val '' {z : (pref p).source | localSign o p z = atPoint o p} from
      ⟨⟨p,hp⟩,rfl,rfl⟩)] with x hx
  obtain ⟨z,hz,rfl⟩ := hx
  exact ⟨z.property,hz⟩

variable {k : ℕ}

lemma continuous_det (b : Basis (Fin k) ℝ (Euclidean M.dim)) :
    Continuous (fun v : Fin k → Euclidean M.dim => b.det v) := by
  simp only [Basis.det_apply]
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (b.coord i).continuous_of_finiteDimensional.comp (continuous_apply j)

lemma vector_cont {X : Type} [TopologicalSpace X] {f : X → M}
    (v : ∀ x, Tangent M (f x)) {z : X}
    (hv : ContinuousAt (fun x => (⟨f x, v x⟩ : TangentBundle M.model M)) z) :
    ContinuousAt (fun x => changeMap (f z) (f x) (v x)) z := by
  let t := trivializationAt (Euclidean M.dim) (TangentSpace M.model) (f z)
  exact ((t.continuousAt (show (⟨f z,v z⟩ : TangentBundle M.model M) ∈ t.source from
    t.mem_source.mpr (mem_chart_source _ _))).comp (f := fun x => (⟨f x, v x⟩ : TangentBundle M.model M)) hv).snd

lemma atPoint_ne (o : SignedCharts M.presentation) (p : M) : atPoint o p ≠ 0 :=
  signValue_ne_zero _

lemma continuous_sign {X : Type} [TopologicalSpace X] {f : X → M}
    (hM : ClosedSpace M) (o : SignedCharts M.presentation)
    (b : Basis (Fin k) ℝ (Euclidean M.dim))
    (v : X → Fin k → Euclidean M.dim) (z : X)
    (hf : ContinuousAt f z)
    (hv : ∀ i, ContinuousAt (fun x => (⟨f x, v x i⟩ : TangentBundle M.model M)) z)
    (hn : b.det (v z) ≠ 0) :
    ContinuousAt (fun x => sgn (atPoint o (f x) * b.det (v x))) z := by
  let p := f z
  let t := fun x => (changeMap p (f x)).toLinearMap ∘ v x
  have ht : ContinuousAt t z := continuousAt_pi.mpr (fun i =>
    vector_cont (f := f) (fun x => v x i) (hv i))
  let g := fun x => atPoint o p * b.det (t x)
  have hg : ContinuousAt g z :=
    continuousAt_const.mul ((continuous_det (M := M) b).continuousAt.comp ht)
  have he : ∀ᶠ x in 𝓝 z, 0 < atPoint o (f x) * b.det (v x) * g x := by
    have hd : ∀ᶠ x in 𝓝 z, g x ≠ 0 := by
      apply hg.eventually_ne
      have h := compatibility hM o p p (mem_chart_source _ _)
      have hu : (changeMap p p).toLinearMap.det ≠ 0 := by
        intro hh
        rw [hh,mul_zero,zero_mul] at h
        exact lt_irrefl _ h
      unfold g t
      rw [Basis.det_comp]
      exact mul_ne_zero (atPoint_ne _ _) (mul_ne_zero hu hn)
    filter_upwards [hf.eventually (fixed_sign o p),hd] with x hx hne
    obtain ⟨hx,hs⟩ := hx
    have hc := compatibility hM o p (f x) hx
    rw [hs] at hc
    unfold g t at hne ⊢
    rw [Basis.det_comp] at hne ⊢
    have hvx : b.det (v x) ≠ 0 := fun h => hne (by rw [h,mul_zero,mul_zero])
    convert mul_pos hc (sq_pos_of_ne_zero hvx) using 1
    ring
  have hnz := he.self_of_nhds
  have hgz : g z ≠ 0 := fun h => by rw [h,mul_zero] at hnz; exact lt_irrefl _ hnz
  apply ((sgn_cont hgz).comp (f := g) hg).congr
  exact he.mono (fun _ h => (sgn_match h).symm)

variable {W : Space} {j : W → M}

def push (hd : W.dim = M.dim) (hj : GEO12.Embedding W M j) (x : W) :
    Tangent W x ≃ₗ[ℝ] Euclidean M.dim :=
  LinearEquiv.ofInjectiveOfFinrankEq (mfderiv W.model M.model j x).toLinearMap (hj.1.2 x)
    (by change finrank ℝ (Euclidean W.dim) = finrank ℝ (Euclidean M.dim); rw [hd])

def transfer (hM : ClosedSpace M) (o : SignedCharts M.presentation)
    (hd : W.dim = M.dim) (hj : GEO12.Embedding W M j) : GEO12.Orientation W := by
  let b : Basis (Fin W.dim) ℝ (Euclidean M.dim) :=
    finBasisOfFinrankEq ℝ _ (by simp [Euclidean,hd])
  let v := fun (x : W) (a : Frame W x) => a.map (push hd hj x)
  refine {
    sign := fun x a => sgn (atPoint o (j x) * b.det (v x a))
    unit := ?_
    change := ?_
    continuous := ?_ }
  · intro x a
    unfold sgn
    split <;> simp
  · intro x a c
    have ht : (v x a).det (v x c) = (a.toMatrix c).det := by
      rw [show v x a = a.map (push hd hj x) from rfl, Basis.det_map]
      have eq : (push hd hj x).symm ∘ (v x c) = ⇑c := by
        ext i
        simp [v]
      rw [eq,Basis.det_apply]
    rw [← b.det_mul_det (v x a) (v x c), ← mul_assoc,
      sgn_mul (mul_ne_zero (atPoint_ne _ _) (b.isUnit_det _).ne_zero)
        ((v x a).isUnit_det _).ne_zero, ht, mul_comm]
    rfl
  · intro U hU a ha x hx
    apply ContinuousAt.continuousWithinAt
    apply continuous_sign (f := j) hM o b (fun y => v y (a y)) x hj.2.continuous.continuousAt
    · intro i
      have hv := (ha i).continuousOn.continuousAt (hU.mem_nhds hx)
      exact ((show ContMDiff W.model M.model ∞ j from hj.1.1).continuous_tangentMap
        (by simp)).continuousAt.comp hv
    · exact (b.isUnit_det _).ne_zero

/-- Continuity along frames based on a map, including a boundary inclusion. -/
def Along (ow : GEO12.Orientation W) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (f : X → W) (v : ∀ x, Frame W (f x)) (z : X),
    ContinuousAt f z →
    (∀ i, ContinuousAt (fun x => (⟨f x, v x i⟩ : TangentBundle W.model W)) z) →
    ContinuousAt (fun x => ow.sign (f x) (v x)) z

lemma transfer_along (hM : ClosedSpace M) (o : SignedCharts M.presentation)
    (hd : W.dim = M.dim) (hj : GEO12.Embedding W M j) : Along (transfer hM o hd hj) := by
  intro X _ f v z hf hv
  let b : Basis (Fin W.dim) ℝ (Euclidean M.dim) :=
    finBasisOfFinrankEq ℝ _ (by simp [Euclidean,hd])
  let a := fun x => (v x).map (push hd hj (f x))
  apply continuous_sign (f := j ∘ f) hM o b (fun y => a y) z (hj.2.continuous.continuousAt.comp hf)
  · intro i
    exact ((show ContMDiff W.model M.model ∞ j from hj.1.1).continuous_tangentMap
      (by simp)).continuousAt.comp (hv i)
  · exact (b.isUnit_det _).ne_zero

section Frames
variable {U V : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  (L : U →ₗ[ℝ] V) (N : V →ₗ[ℝ] ℝ)
  (hi : Function.Injective L) (hz : ∀ x, N (L x) = 0)
  (d : finrank ℝ V = k + 1) (b : Basis (Fin k) ℝ U) (v : V) (hv : N v < 0)

include hi hz hv in
lemma independent : LinearIndependent ℝ (Fin.cons v (L ∘ b) : Fin (k+1) → V) := by
  rw [linearIndependent_finCons]
  refine ⟨b.linearIndependent.map' L (LinearMap.ker_eq_bot.mpr hi),fun h => hv.ne ?_⟩
  exact (Submodule.span_le.mpr (show range (L ∘ b) ⊆ LinearMap.ker N from by
    rintro _ ⟨i,rfl⟩
    exact hz _)) h

def prepend : Basis (Fin (k+1)) ℝ V :=
  basisOfLinearIndependentOfCardEqFinrank (independent L N hi hz b v hv)
    (by rw [Fintype.card_fin,d])

@[simp] lemma first : prepend L N hi hz d b v hv 0 = v := by
  rw [prepend, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.cons_zero]

@[simp] lemma rest (i : Fin k) : prepend L N hi hz d b v hv i.succ = L (b i) := by
  rw [prepend, coe_basisOfLinearIndependentOfCardEqFinrank, Fin.cons_succ]; rfl

lemma normal_coord (u : V) : N u = N v * (prepend L N hi hz d b v hv).repr u 0 := by
  let a := prepend L N hi hz d b v hv
  have h : N = (N v) • a.coord 0 := by
    apply a.ext
    intro i
    cases i using Fin.cases with
    | zero => simp only [LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self]; simp [a]
    | succ i => simp only [LinearMap.smul_apply, Basis.coord_apply, Basis.repr_self]; simp [a,hz]
  exact DFunLike.congr_fun h u

lemma tail_coord (i : Fin k) (u : U) :
    (prepend L N hi hz d b v hv).repr (L u) i.succ = b.repr u i := by
  let a := prepend L N hi hz d b v hv
  have h : (a.coord i.succ).comp L = b.coord i := by
    apply b.ext
    intro j
    rw [LinearMap.comp_apply, ← rest L N hi hz d b v hv j]
    simp [a,-rest,Finsupp.single_apply]
  exact DFunLike.congr_fun h u

lemma det_prepend (c : Basis (Fin k) ℝ U) (u : V) (hu : N u < 0) :
    ∃ r : ℝ, 0 < r ∧
      ((prepend L N hi hz d b v hv).toMatrix (prepend L N hi hz d c u hu)).det =
        r * (b.toMatrix c).det := by
  let a := prepend L N hi hz d b v hv
  let a' := prepend L N hi hz d c u hu
  let T := a.toMatrix a'
  have h₀ : 0 < T 0 0 := by
    have h := normal_coord L N hi hz d b v hv u
    change 0 < a.repr (a' 0) 0
    rw [show a' 0 = u from first ..]
    exact pos_of_mul_neg_right (h ▸ hu) hv.le
  refine ⟨T 0 0,h₀,?_⟩
  change T.det = _
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single 0]
  · have hsub : T.submatrix Fin.succ (0 : Fin (k+1)).succAbove = b.toMatrix c := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero, T, Basis.toMatrix_apply, a', rest]
      exact tail_coord L N hi hz d b v hv _ _
    rw [Fin.succAbove_zero] at hsub
    simp [hsub]
  · intro i _ hne
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hne
    have h := normal_coord L N hi hz d b v hv (L (c i))
    rw [hz] at h
    have ht : T 0 i.succ = 0 := by
      simp only [T,a',Basis.toMatrix_apply,rest]
      exact (mul_eq_zero.mp h.symm).resolve_left hv.ne
    rw [ht,mul_zero,zero_mul]
  · simp
end Frames

section Normal
variable {F : Space} (m : BoundaryMarking F W) (i : Fin W.dim)
  (hr : range W.model = {v | 0 ≤ v i})

include hr in
lemma nonneg (x y : W) : 0 ≤ extChartAt W.model x y i := by
  have h : extChartAt W.model x y ∈ range W.model := ⟨_,rfl⟩
  rwa [hr] at h

include hr in
lemma zero_boundary {p x : W} (hx : x ∈ W.model.boundary W)
    (hp : x ∈ (extChartAt W.model p).source) : extChartAt W.model p x i = 0 := by
  apply le_antisymm _ (nonneg i hr p x)
  by_contra! h
  have hu : extChartAt W.model p x ∈ interior (range W.model) := by
    rw [hr]
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset
      ((isOpen_lt continuous_const (continuous_apply i)).mem_nhds h)
      (fun v hz => show 0 ≤ v i from le_of_lt hz))
  have hi : W.model.IsInteriorPoint x := by
    rw [extChartAt_source] at hp
    exact (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (I := W.model)
      (n := ∞) (by simp) (chart_mem_atlas (CSpace W) p) hp).mpr
        ((chartAt (CSpace W) p).mem_interior_extend_target
          ((chartAt (CSpace W) p).map_source hp) hu)
  exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint x).mp hi hx

lemma on_boundary (x : F) : m.incl x ∈ W.model.boundary W := by
  obtain ⟨U,_,h⟩ := m.face
  exact (show m.incl x ∈ U ∩ W.model.boundary W from h ▸ mem_range_self x).2

include hr in
lemma horizontal (x : F) (v : Tangent F x) :
    (@id (Euclidean W.dim) (mfderiv F.model W.model m.incl x v)) i = 0 := by
  let e := extChartAt F.model x
  let g := writtenInExtChartAt F.model W.model x m.incl
  have hm : IsLocalMinOn (fun z => g z i) (range F.model) (e x) := by
    filter_upwards with z
    change extChartAt W.model (m.incl x) (m.incl (e.symm (e x))) i ≤ _
    rw [e.left_inv (mem_extChartAt_source x),
      zero_boundary i hr (on_boundary m x) (mem_extChartAt_source _)]
    exact nonneg i hr _ _
  have hd := ((m.embedding.1.1 x).mdifferentiableAt (by simp))
  have hy := hasFDerivWithinAt_pi'.mp hd.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt i
  have hall : posTangentConeAt (range F.model) (e x) = univ := by
    have hi : F.model.IsInteriorPoint x := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      change x ∉ F.model.boundary F
      simp [m.noBoundary]
    apply eq_univ_of_forall
    intro u
    apply mem_posTangentConeAt_of_frequently_mem
    have hc : ContinuousAt (fun t : ℝ => e x + t • u) 0 := by fun_prop
    have ht : range F.model ∈ 𝓝 (e x + (0:ℝ) • u) := by
      simp only [zero_smul,add_zero]
      exact mem_interior_iff_mem_nhds.mp hi
    exact ((hc.continuousWithinAt (s := Ioi 0)).eventually ht).frequently
  rw [hd.mfderiv_abuse]
  exact hm.hasFDerivWithinAt_eq_zero hy (by rw [hall]; trivial) (by rw [hall]; trivial)

def normal (p x : W) : Tangent W x :=
  (trivializationAt (Euclidean W.dim) (TangentSpace W.model) p).symmL ℝ x (-1)

lemma normal_cont (p : W) :
    ContinuousAt (fun x => (⟨x,normal p x⟩ : TangentBundle W.model W)) p := by
  let t := trivializationAt (Euclidean W.dim) (TangentSpace W.model) p
  have hp : p ∈ t.baseSet := mem_chart_source _ _
  apply (t.continuousAt_symm_prodMk_left (v := -1) hp).congr
  filter_upwards [t.open_baseSet.mem_nhds hp] with x hx
  change _ = Bundle.TotalSpace.mk x (t.symmL ℝ x (-1))
  rw [t.symmL_apply hx,t.mk_symm hx]

/- A chart change preserves the outward side. If the new last coordinate
were nonnegative, the inverse transition would have nonnegative normal
derivative on this vector by the local minimum property. -/
include hr in
lemma normal_neg (p x : W) (hx : x ∈ W.model.boundary W)
    (hp : x ∈ (extChartAt W.model p).source) : (@id (Euclidean W.dim) (normal p x)) i < 0 := by
  let e := extChartAt W.model x
  let d := extChartAt W.model p
  let u := @id (Euclidean W.dim) (normal p x)
  have he : x ∈ e.source := mem_extChartAt_source _
  have hder := hasFDerivWithinAt_tangentCoordChange (I := W.model) (x := x) (y := p)
    (z := x) ⟨he,hp⟩
  have hm : IsLocalMinOn (fun z => d (e.symm z) i) (range W.model) (e x) := by
    filter_upwards with z
    change d (e.symm (e x)) i ≤ d (e.symm z) i
    rw [e.left_inv he]
    exact (zero_boundary i hr hx hp).le.trans (nonneg i hr _ _)
  by_contra! hu
  have hc : u ∈ posTangentConeAt (range W.model) (e x) := by
    apply mem_posTangentConeAt_of_segment_subset
    apply W.model.convex_range.segment_subset
    · exact ⟨_,rfl⟩
    rw [hr]
    exact add_nonneg (nonneg i hr x x) hu
  have h : 0 ≤ tangentCoordChange W.model x p x u i :=
    hm.hasFDerivWithinAt_nonneg (hasFDerivWithinAt_pi'.mp hder i) hc
  have eq : u = tangentCoordChange W.model p x x (-1) := by
    rw [extChartAt_source] at hp
    exact DFunLike.congr_fun (TangentBundle.symmL_trivializationAt_eq_core
      (I := W.model) hp) (-1)
  rw [eq, tangentCoordChange_comp ⟨⟨hp,he⟩,hp⟩, tangentCoordChange_self hp] at h
  exact (by norm_num : ¬ (0:ℝ) ≤ -1) h

def height (x : W) : Tangent W x →ₗ[ℝ] ℝ :=
  LinearMap.proj i

lemma rank (x : F) : finrank ℝ (Tangent W (m.incl x)) = F.dim + 1 := by
  change finrank ℝ (Euclidean W.dim) = _
  simp [Euclidean,m.dim]

def liftBasis (x : F) (b : Frame F x) (v : Tangent W (m.incl x))
    (hv : height i (m.incl x) v < 0) : Frame W (m.incl x) :=
  (prepend (mfderiv F.model W.model m.incl x).toLinearMap (height i (m.incl x))
    (m.embedding.1.2 x) (horizontal m i hr x) (rank m x) b v hv).reindex (finCongr m.dim.symm)

lemma lift_zero (x : F) (b : Frame F x) (v : Tangent W (m.incl x))
    (hv : height i (m.incl x) v < 0) :
    liftBasis m i hr x b v hv (Fin.cast m.dim.symm 0) = v := by
  rw [liftBasis, Basis.reindex_apply]
  simpa using first (mfderiv F.model W.model m.incl x).toLinearMap (height i (m.incl x))
    (m.embedding.1.2 x) (horizontal m i hr x) (rank m x) b v hv

lemma lift_succ (x : F) (b : Frame F x) (v : Tangent W (m.incl x))
    (hv : height i (m.incl x) v < 0) (j : Fin F.dim) :
    liftBasis m i hr x b v hv (Fin.cast m.dim.symm j.succ) =
      mfderiv F.model W.model m.incl x (b j) := by
  simp [liftBasis,Basis.reindex_apply]
  exact rest (mfderiv F.model W.model m.incl x).toLinearMap (height i (m.incl x))
    (m.embedding.1.2 x) (horizontal m i hr x) (rank m x) b v hv j

lemma reindex_det {V : Type} [AddCommGroup V] [Module ℝ V] {k l : ℕ}
    (a b : Basis (Fin k) ℝ V) (e : Fin k ≃ Fin l) :
    ((a.reindex e).toMatrix (b.reindex e)).det = (a.toMatrix b).det := by
  rw [← Matrix.det_submatrix_equiv_self e.symm (a.toMatrix b)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, Basis.repr_reindex]

variable (ow : GEO12.Orientation W)

lemma sign_change (x : F) (b c : Frame F x) (v u : Tangent W (m.incl x))
    (hv : height i (m.incl x) v < 0) (hu : height i (m.incl x) u < 0) :
    ow.sign _ (liftBasis m i hr x c u hu) =
      (if 0 < (b.toMatrix c).det then 1 else -1) * ow.sign _ (liftBasis m i hr x b v hv) := by
  obtain ⟨r,hpos,he⟩ := det_prepend (mfderiv F.model W.model m.incl x).toLinearMap
    (height i (m.incl x)) (m.embedding.1.2 x) (horizontal m i hr x) (rank m x) b v hv c u hu
  rw [ow.change _ (liftBasis m i hr x b v hv)]
  unfold liftBasis
  rw [reindex_det, he]
  simp only [mul_pos_iff_of_pos_left hpos]

lemma sign_independent (x : F) (b : Frame F x) (v u : Tangent W (m.incl x))
    (hv : height i (m.incl x) v < 0) (hu : height i (m.incl x) u < 0) :
    ow.sign _ (liftBasis m i hr x b u hu) = ow.sign _ (liftBasis m i hr x b v hv) := by
  simpa using sign_change m i hr ow x b b v u hv hu

def localNormal (p x : W) : Tangent W x := by
  classical
  exact if x ∈ (extChartAt W.model p).source then normal p x else normal x x

include hr in
lemma local_neg (p : W) (x : F) : height i (m.incl x) (localNormal p (m.incl x)) < 0 := by
  unfold localNormal
  split
  · exact normal_neg i hr p _ (on_boundary m x) ‹_›
  · exact normal_neg i hr _ _ (on_boundary m x) (mem_extChartAt_source _)

lemma local_cont (p : W) :
    ContinuousAt (fun x => (⟨x,localNormal p x⟩ : TangentBundle W.model W)) p := by
  apply (normal_cont p).congr
  filter_upwards [extChartAt_source_mem_nhds (I := W.model) p] with x hx
  simp only [localNormal, ite_eq_left hx]

def induced (along : Along ow) : GEO12.Orientation F where
  sign x b := ow.sign _ (liftBasis m i hr x b _ (local_neg m i hr (m.incl x) x))
  unit x b := ow.unit _ _
  change x b c := sign_change m i hr ow x b c _ _ _ _
  continuous U ho b hb := by
    intro z hz
    let p := m.incl z
    let a := fun x => liftBasis m i hr x (b x) _ (local_neg m i hr p x)
    have he : (fun x => ow.sign _ (liftBasis m i hr x (b x) _
        (local_neg m i hr (m.incl x) x))) = fun x => ow.sign _ (a x) :=
      funext (fun x => sign_independent m i hr ow x _ _ _ _ _)
    rw [he]
    apply ContinuousAt.continuousWithinAt
    apply along m.incl a z m.embedding.2.continuous.continuousAt
    intro l
    obtain ⟨l,rfl⟩ := (finCongr m.dim.symm).surjective l
    cases l using Fin.cases with
    | zero =>
      have h (x : F) : a x (finCongr m.dim.symm 0) = localNormal p (m.incl x) :=
        lift_zero m i hr _ _ _ _
      simp only [h]
      exact (local_cont p).comp (f := m.incl) m.embedding.2.continuous.continuousAt
    | succ j =>
      have h (x : F) : a x (finCongr m.dim.symm j.succ) =
          mfderiv F.model W.model m.incl x (b x j) := lift_succ m i hr _ _ _ _ _
      simp only [h]
      exact ((show ContMDiff F.model W.model ∞ m.incl from m.embedding.1.1).continuous_tangentMap
        (by simp)).continuousAt.comp ((hb j).continuousOn.continuousAt (ho.mem_nhds hz))

lemma boundarySign (along : Along ow) (hi : i.val + 1 = W.dim) :
    BoundaryOrientation m ow (induced m i hr ow along) := by
  rintro x b v ⟨_,l,hl,hv⟩
  have h : l = i := Fin.ext (Nat.succ.inj (hl.trans hi.symm))
  subst l
  refine ⟨liftBasis m i hr x b v hv, lift_zero m i hr _ _ _ _,lift_succ m i hr _ _ _ _,?_⟩
  exact sign_independent m i hr ow x b _ _ (local_neg m i hr (m.incl x) x) hv
end Normal
end IndexGeometry.TOP08.Puncture.Signs

namespace IndexGeometry.TOP08.Puncture
open Geometry Set Domain Radial Signs

/-- The complement carries the restricted smooth structure in product coordinates,
with the two radial parametrizations as its marked boundary. -/
theorem geometry : geometryStatement := by
  intro m hn M hM hs D E dis
  cases m with
  | zero => omega
  | succ k =>
    let C := cut hM.2.1 hM.1 dis
    obtain ⟨w⟩ := widths dis
    obtain ⟨v⟩ := widths dis.symm
    let i := C.mark w dis
    let o := C.swap.mark v dis.symm
    let ci := C.collar w dis
    let co := C.swap.collar v dis.symm
    obtain ⟨ambient⟩ := orientPresentation M
    obtain ⟨signs,_,_⟩ :=
      (SmoothManifolds.OrientationResults.signed_charts_equivalence
        M.presentation ambient.val).mp ambient.property
    let ow := transfer hM.2.1 signs (C.dim.trans hM.1.symm) C.emb
    have along : Along ow := transfer_along hM.2.1 signs (C.dim.trans hM.1.symm) C.emb
    let l : Fin C.W.dim := Fin.last k
    have hl : l.val + 1 = C.W.dim := rfl
    have hr : range C.W.model = {u | 0 ≤ u l} := by
      change range (TOP05.Collars.lastModel k) = {u | 0 ≤ u (Fin.last k)}
      ext u
      exact ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨u,h⟩,rfl⟩⟩
    exact Radial.assemble hn dis hM.2.1 C.incl C.dim C.emb C.ran C.bd
      (face k) (face k) (faceClosed k) (faceClosed k) i o
      (C.seam_range w) (C.swap.seam_range v) ci co ow
      (induced i l hr ow along) (induced o l hr ow along)
      (boundarySign i l hr ow along hl) (boundarySign o l hr ow along hl)

end IndexGeometry.TOP08.Puncture
