import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.RoundingBoundarySigns
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.BoundaryCones
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.DoubleCover

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter IndexGeometry.GEO12 IndexGeometry.GEO12.Atlas IndexGeometry.TOP08.Geometry
open IndexGeometry.TOP08.Atlas SmoothManifolds.OrientationData SmoothManifolds.OrientationCover
namespace IndexGeometry.TOP08.Surgery.Rounding.BoundarySigns
set_option maxHeartbeats 800000

section Algebra
variable {n m : ℕ} {U V : Type} [AddCommGroup U] [Module ℝ U]
  [AddCommGroup V] [Module ℝ V] (d : m = n+1)
  (L : U →ₗ[ℝ] V) (P : V →ₗ[ℝ] ℝ) (hz : ∀ u, P (L u) = 0)

private theorem completeFrame (d : m = n+1) (hL : Function.Injective L)
    (hz : ∀ u, P (L u) = 0) (hV : Module.finrank ℝ V = m)
    (b : Module.Basis (Fin n) ℝ U) (v : V) (hv : P v < 0) :
    ∃ a : Module.Basis (Fin m) ℝ V, a (Fin.cast d.symm 0) = v ∧
      ∀ i, a (Fin.cast d.symm i.succ) = L (b i) := by
  subst m
  have hi : LinearIndependent ℝ (Fin.cons v (L ∘ b) : Fin (n+1) → V) := by
    refine linearIndependent_finCons.mpr ⟨b.linearIndependent.map' L
      (LinearMap.ker_eq_bot.mpr hL), ?_⟩
    have h : Submodule.span ℝ (range (L ∘ b)) ≤ LinearMap.ker P := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact hz _
    exact fun e => hv.ne (h e)
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hi (by simp [hV]), ?_⟩
  simp [coe_basisOfLinearIndependentOfCardEqFinrank]

/- In the completed bases the normal covector is supported in row zero.
   Its two negative values give a positive leading entry. -/
private theorem changeFrame (d : m = n+1) (hz : ∀ u, P (L u) = 0)
    (b c : Module.Basis (Fin n) ℝ U) (a e : Module.Basis (Fin m) ℝ V)
    (ha : P (a (Fin.cast d.symm 0)) < 0)
    (he : P (e (Fin.cast d.symm 0)) < 0)
    (hb : ∀ i : Fin n, a (Fin.cast d.symm i.succ) = L (b i))
    (hc : ∀ i : Fin n, e (Fin.cast d.symm i.succ) = L (c i)) :
    0 < (a.toMatrix e).det ↔ 0 < (b.toMatrix c).det := by
  subst m
  simp only [Fin.cast_refl, id_eq] at *
  have hP : P = P (a 0) • a.coord 0 := by
    apply a.ext
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => rw [hb, hz]; simp [← hb]
  have zero (i : Fin n) : a.toMatrix e 0 i.succ = 0 := by
    have t := LinearMap.congr_fun hP (e i.succ)
    rw [hc, hz, LinearMap.smul_apply, smul_eq_mul] at t
    rw [Module.Basis.toMatrix_apply, hc]
    exact (mul_eq_zero.mp t.symm).resolve_left ha.ne
  have pos : 0 < a.toMatrix e 0 0 := by
    rw [hP] at he
    exact pos_of_mul_neg_right he ha.le
  have sub : (a.toMatrix e).submatrix Fin.succ Fin.succ = b.toMatrix c := by
    ext i j
    have H : (a.coord i.succ).comp L = b.coord i := by
      apply b.ext
      intro k
      simp [← hb, Finsupp.single_apply]
    simp only [Matrix.submatrix_apply, Module.Basis.toMatrix_apply, hc]
    exact LinearMap.congr_fun H (c j)
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [zero, sub, mul_pos_iff_of_pos_left pos]
end Algebra

open SmoothManifolds IndexGeometry.GEO12.Support.AtlasComparison
private lemma faceZero {n : ℕ} {k : ModelKind} (i : Fin n) (hi : i.val+1 = n)
    {v : ModelData.Euclidean n} (hv : v ∈ modelFace n k) : v i = 0 := by
  cases k with
  | euclidean => contradiction
  | halfSpace =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      rw [show i = Fin.last n from Fin.ext (Nat.succ.inj hi)]
      exact hv

variable {M W : Geometry.Space} {j : M → W}
/- Use differentiation within the source model range, also at boundary points. -/
private lemma tangentZero (hj : Embedding M W j) (hr : ∀ x, j x ∈ W.model.boundary W)
    (x : M) (i : Fin W.dim) (hi : i.val+1 = W.dim) (v : Tangent M x) :
    (@id (Fin W.dim → ℝ) (mfderiv M.model W.model j x v)) i = 0 := by
  let P : ModelData.Euclidean W.dim →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have md := (show ContMDiffAt M.model W.model ∞ j x from hj.1.1 x).mdifferentiableAt (by simp)
  have hd := P.hasFDerivAt.comp_hasFDerivWithinAt _ md.hasMFDerivAt.2
  have h : (Function.const _ (0:ℝ)) =ᶠ[𝓝[range M.model] extChartAt M.model x x]
      P ∘ writtenInExtChartAt M.model W.model x j := by
    rw [← map_extChartAt_nhds]
    apply eventually_map.mpr
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x,
      hj.2.continuous.continuousAt.preimage_mem_nhds
        ((chart W (j x)).open_source.mem_nhds (mem_chart_source _ _))] with y hy hy'
    change 0 = P (extChartAt W.model (j x) (j ((extChartAt M.model x).symm _)))
    rw [(extChartAt M.model x).left_inv hy, extValue]
    have hyb : j y ∈ intrinsicBoundary W.presentation := by
      simpa only [Atlas.boundary W] using hr y
    exact (faceZero i hi ((intrinsicBoundary_iff_chart _ _ (W.compatible
      (chart_mem_atlas _ (j x))) _ hy').mp hyb)).symm
  have eq := (hd.congr_of_eventuallyEq h (h.self_of_nhdsWithin
    (mem_range_self _))).fderivWithin M.model.uniqueDiffWithinAt_image
  rw [fderivWithin_const] at eq
  exact DFunLike.congr_fun eq.symm ((tangentSpaceCastModel M.model x) v)

private lemma transition {n : ℕ} {k : ModelKind} {X : Type} [TopologicalSpace X]
    (S : SmoothManifold n k X) (p : X) (hp : p ∈ intrinsicBoundary S)
    (e c : ModelData.ModelChart n k X) (he : e ∈ S.smoothStructure.val)
    (hc : c ∈ S.smoothStructure.val) (hpe : p ∈ e.source) (hpc : p ∈ c.source)
    (E F : TangentData.TangentSpace S p ≃ₗ[ℝ] ModelData.Euclidean n)
    (hE : DifferentialData.IsChartCoordinates S p e E)
    (hF : DifferentialData.IsChartCoordinates S p c F)
    (i : Fin n) (hi : i.val+1 = n) (v : TangentData.TangentSpace S p)
    (hv : E v i < 0) : F v i < 0 := by
  cases k with
  | euclidean => simp at hp
  | halfSpace =>
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      obtain ⟨r,hr,eq⟩ := boundary_transition_positive S ⟨p,hp⟩ e c he hc hpe hpc E F hE hF
      rw [show i = Fin.last n from Fin.ext (Nat.succ.inj hi)] at hv ⊢
      rw [eq]
      exact mul_neg_of_pos_of_neg hr hv


private lemma negativeFrame (p z : W) (hp : p ∈ W.model.boundary W)
    (hz : p ∈ (chart W z).source) (i : Fin W.dim) (hi : i.val+1 = W.dim) :
    Outward W p (-(chartFrame W z p i)) := by
  refine ⟨hp,i,hi,?_⟩
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists W.presentation
  have hb : p ∈ intrinsicBoundary W.presentation := by simpa only [Atlas.boundary W] using hp
  have hm := W.compatible (chart_mem_atlas _ z)
  have hn := W.compatible (chart_mem_atlas _ p)
  have h := transition W.presentation p hb (chart W z) (chart W p) hm hn hz
    (mem_chart_source _ _) _ (coords W p) (K.isCoordinates _ hm _ hz)
    (coordinateDerivationEquiv_isChartCoordinates _ _ _ _ _) i hi
    (tangentEquiv W p (-(chartFrame W z p i)))
  have he : p ∈ (triv W z).baseSet := hz
  rw [frameCoordinates K z p hz] at h
  have h' := h (by
    simp only [map_neg, chartFrame, dite_eq_left he, Bundle.Trivialization.basisAt,
      Module.Basis.map_apply, LinearEquiv.apply_symm_apply]
    simp)
  simp only [tangentEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply] at h'
  exact h'

variable (d : W.dim = M.dim + 1) (hj : Embedding M W j)
  (hr : ∀ x, j x ∈ W.model.boundary W)

private def last (d : W.dim = M.dim+1) : Fin W.dim := Fin.cast d.symm (Fin.last M.dim)

private lemma last_eq (d : W.dim = M.dim+1) : (last d).val+1 = W.dim := d.symm

private def height (d : W.dim = M.dim+1) (p : W) : Tangent W p →ₗ[ℝ] ℝ :=
  (LinearMap.proj (last d)).comp (tangentSpaceCastModel W.model p).toLinearEquiv.toLinearMap

private lemma neg_height (p : W) (v : Tangent W p) (hv : Outward W p v) :
    height d p v < 0 := by
  obtain ⟨_,i,hi,h⟩ := hv
  rw [show i = last d from Fin.ext (Nat.succ.inj (hi.trans (last_eq d).symm))] at h
  exact h

private def Tail (d : W.dim = M.dim+1) (j : M → W) (x : M)
    (b : Frame M x) (a : Frame W (j x)) :=
  ∀ i : Fin M.dim, a (Fin.cast d.symm i.succ) = mfderiv M.model W.model j x (b i)

private def Good (d : W.dim = M.dim+1) (j : M → W) (x : M)
    (b : Frame M x) (a : Frame W (j x)) :=
  Outward W (j x) (a (Fin.cast d.symm 0)) ∧ Tail d j x b a

include hj hr in
private lemma extend (x : M) (b : Frame M x) (v : Tangent W (j x)) (hv : Outward W _ v) :
    ∃ a : Frame W (j x), a (Fin.cast d.symm 0) = v ∧ Tail d j x b a := by
  let e := tangentSpaceCastModel W.model (j x)
  have hV : Module.finrank ℝ (Tangent W (j x)) = W.dim := by
    rw [e.toLinearEquiv.finrank_eq]
    simp [ModelData.Euclidean]
  exact completeFrame (mfderiv M.model W.model j x).toLinearMap (height d (j x)) d
    (hj.1.2 x) (tangentZero hj hr x _ (last_eq d)) hV b v (neg_height d _ v hv)

include hj hr in
private lemma compareGood {x : M} {b c : Frame M x} {a e : Frame W (j x)}
    (ha : Good d j x b a) (he : Good d j x c e) :
    0 < (a.toMatrix e).det ↔ 0 < (b.toMatrix c).det :=
  changeFrame (mfderiv M.model W.model j x).toLinearMap (height d (j x)) d
    (tangentZero hj hr x _ (last_eq d)) b c a e (neg_height d _ _ ha.1)
    (neg_height d _ _ he.1) ha.2 he.2

include hj hr in
private lemma adapted (z : W) (b : ∀ x, Frame M x) :
    ∃ a : ∀ x, Frame W (j x), (∀ x, Good d j x (b x) (a x)) ∧
      ∀ x, j x ∈ (chart W z).source →
        a x (Fin.cast d.symm 0) = -chartFrame W z (j x) (last d) := by
  suffices ∀ x, ∃ a : Frame W (j x), Good d j x (b x) a ∧
      (j x ∈ (chart W z).source → a (Fin.cast d.symm 0) = -chartFrame W z (j x) (last d)) by
    choose a ha he using this
    exact ⟨a,ha,he⟩
  intro x
  classical
  let t := if j x ∈ (chart W z).source then z else j x
  have ht : j x ∈ (chart W t).source := by
    unfold t
    split
    · assumption
    · exact mem_chart_source _ _
  have hv := negativeFrame (j x) t (hr x) ht _ (last_eq d)
  obtain ⟨a,ha,he⟩ := extend d hj hr x (b x) _ hv
  exact ⟨a,⟨ha.symm ▸ hv,he⟩,fun h => by simpa [t,h] using ha⟩

private lemma reprChart (z p : W) (hp : p ∈ (chart W z).source) (v : Tangent W p)
    (i : Fin W.dim) :
    (chartFrame W z p).repr v i = ((triv W z) ⟨p,v⟩).2 i := by
  have h : p ∈ (triv W z).baseSet := hp
  simp only [chartFrame, dite_eq_left h, Bundle.Trivialization.basisAt,
    Module.Basis.map_repr, LinearEquiv.symm_symm]
  rfl

include hj hr in
/- In a fixed chart the first column is constant. The other columns
   are the tangent map applied to the given local frame. -/
private lemma localFrames {U : Set M} (ho : IsOpen U) (b : ∀ x, Frame M x)
    (hb : FrameOn M U b) (x : M) (hx : x ∈ U) :
    ∃ a : ∀ y, Frame W (j y), (∀ y, Good d j y (b y) (a y)) ∧
      ∀ᶠ y in 𝓝 x, (0 < ((chartFrame W (j x) (j y)).toMatrix (a y)).det ↔
        0 < ((chartFrame W (j x) (j x)).toMatrix (a x)).det) := by
  obtain ⟨a,ha,hn⟩ := adapted d hj hr (j x) b
  refine ⟨a,ha,?_⟩
  let f := fun y => (chartFrame W (j x) (j y)).toMatrix (a y)
  have hs : ∀ᶠ y in 𝓝 x, j y ∈ (chart W (j x)).source :=
    hj.2.continuous.continuousAt.preimage_mem_nhds
      ((chart W (j x)).open_source.mem_nhds (mem_chart_source _ _))
  have h : ContinuousAt f x := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro k
    obtain ⟨k,rfl⟩ := (finCongr d.symm).surjective k
    change ContinuousAt (fun y => f y i (Fin.cast d.symm k)) x
    cases k using Fin.cases with
    | zero =>
      apply (show ContinuousAt (fun _ : M => -(Finsupp.single (last d) (1:ℝ)) i) x from
        continuousAt_const).congr_of_eventuallyEq
      filter_upwards [hs] with y hy
      simp only [f, Module.Basis.toMatrix_apply, hn y hy, map_neg, Module.Basis.repr_self,
        Finsupp.neg_apply]
    | succ k =>
      let g := fun y => (⟨y,b y k⟩ : TangentBundle M.model M)
      have hg : ContinuousAt g x := ((hb k).contMDiffAt (ho.mem_nhds hx)).continuousAt
      have ht := (ContMDiff.continuous_tangentMap hj.1.1 (by simp)).continuousAt.comp hg
      let t := triv W (j x)
      have hm : (tangentMap M.model W.model j ∘ g) x ∈ t.source := by
        rw [t.mem_source]
        exact mem_chart_source _ (j x)
      have hc := (t.continuousOn.continuousAt (t.open_source.mem_nhds hm)).comp ht
      apply ((continuous_apply i).continuousAt.comp hc.snd).congr_of_eventuallyEq
      filter_upwards [hs] with y hy
      simp only [f, Module.Basis.toMatrix_apply, (ha y).2 k, reprChart _ _ hy]
      rfl
  have hd := continuous_id.matrix_det.continuousAt.comp h
  have ne : (f x).det ≠ 0 := ((chartFrame W (j x) (j x)).isUnit_det (a x)).ne_zero
  rcases ne.lt_or_gt with he | he
  · filter_upwards [hd.eventually (gt_mem_nhds he)] with y hy
    exact iff_of_false (not_lt.mpr (le_of_lt hy)) (not_lt.mpr he.le)
  · filter_upwards [hd.eventually (lt_mem_nhds he)] with y hy
    exact iff_of_true hy he

include hj hr in
private lemma existsGood (x : M) (b : Frame M x) : ∃ a, Good d j x b a := by
  have hv := negativeFrame (j x) (j x) (hr x) (mem_chart_source _ _) _ (last_eq d)
  obtain ⟨a,ha,he⟩ := extend d hj hr x b _ hv
  exact ⟨a,ha.symm ▸ hv,he⟩

/-- Pull the ambient orientation back using an outward vector first. -/
theorem outgoing : OutgoingRays := by
  intro M W j d hj hr w
  choose a ha using existsGood d hj hr
  let s := fun x b => w.sign (j x) (a x b)
  have eq (x : M) (b : Frame M x) (e : Frame W (j x)) (he : Good d j x b e) :
      w.sign (j x) e = s x b := by
    rw [w.change _ (a x b), ite_eq_left ((compareGood d hj hr (ha x b) he).mpr
      (by rw [Module.Basis.toMatrix_self, Matrix.det_one]; exact one_pos)), one_mul]
  have ch (x : M) (b c : Frame M x) :
      s x c = (if 0 < (b.toMatrix c).det then 1 else -1) * s x b := by
    unfold s
    rw [w.change _ (a x b), if_congr (compareGood d hj hr (ha x b) (ha x c)) rfl rfl]
  have cont : ∀ U, IsOpen U → ∀ b, FrameOn M U b → ContinuousOn (fun x => s x (b x)) U := by
    intro U ho b hb x hx
    obtain ⟨e,he,ht⟩ := localFrames d hj hr ho b hb x hx
    let c := chartFrame W (j x)
    let k : ℝ := if 0 < ((c (j x)).toMatrix (e x)).det then 1 else -1
    have hc := (w.continuous _ (chart W (j x)).open_source c (chartFrame_smooth W (j x))).continuousAt
      ((chart W (j x)).open_source.mem_nhds (mem_chart_source _ _))
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_const (y := k) |>.mul (hc.comp (hj.2.continuous.continuousAt (x := x)))).congr_of_eventuallyEq
    filter_upwards [ht] with y hy
    rw [← eq _ _ _ (he y), w.change _ (c (j y))]
    exact congrArg (· * w.sign (j y) (c (j y))) (if_congr hy rfl rfl)
  refine ⟨⟨s,fun _ _ => w.unit _ _,ch,cont⟩,?_⟩
  intro x b v hv
  obtain ⟨e,hv',he⟩ := extend d hj hr x b v hv
  refine ⟨e,hv',he,?_⟩
  rw [one_mul]
  exact eq x b e ⟨hv'.symm ▸ hv,he⟩

private def basisRay (x : W) (a : Frame W x) : DeterminantRay W.presentation x :=
  rayOfNeZero ℝ _ (wedge_ne x a)

private lemma basisRay_change (x : W) (a e : Frame W x) :
    basisRay x e = if 0 < (a.toMatrix e).det then basisRay x a else -basisRay x a := by
  rw [← Module.Basis.det_apply]
  split
  next h =>
    exact (ray_eq_iff _ _).mpr (by
      rw [wedge_change x a e]
      exact SameRay.sameRay_pos_smul_left _ h)
  next h =>
    unfold basisRay
    rw [neg_rayOfNeZero,ray_eq_iff,wedge_change x a e]
    have hn := lt_of_le_of_ne (le_of_not_gt h) (a.isUnit_det e).ne_zero
    have t : SameRay ℝ ((-a.det e) • (-wedge x a)) (-wedge x a) :=
      SameRay.sameRay_pos_smul_left (-wedge x a) (neg_pos.mpr hn)
    simpa using t

private lemma unitCases (o : GEO12.Orientation M) (x : M) (b : Frame M x) :
    o.sign x b = 1 ∨ o.sign x b = -1 :=
  (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp (o.unit x b)

private def prescribed (o : GEO12.Orientation M) (x : M) (b : Frame M x)
    (p : W) (a : Frame W p) : DeterminantRay W.presentation p :=
  if o.sign x b = -1 then basisRay p a else -basisRay p a

include hj hr in
private lemma independent (o : GEO12.Orientation M) (x : M) (b c : Frame M x)
    (a e : Frame W (j x)) (ha : Good d j x b a) (he : Good d j x c e) :
    prescribed o x c (j x) e = prescribed o x b (j x) a := by
  unfold prescribed
  rw [basisRay_change _ a e, o.change x b c]
  have h := compareGood d hj hr ha he
  rcases unitCases o x b with hb|hb <;> by_cases ht : 0 < (b.toMatrix c).det <;>
    norm_num [h,hb,ht]
  exact neg_neg (basisRay (j x) a)

private lemma signLocal (o : GEO12.Orientation M) {U : Set M} (ho : IsOpen U)
    (b : ∀ x, Frame M x) (hb : FrameOn M U b) (x : M) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, o.sign y (b y) = o.sign x (b x) := by
  have h := (o.continuous U ho b hb).continuousAt (ho.mem_nhds hx)
  rcases unitCases o x (b x) with e|e
  · filter_upwards [h.eventually (lt_mem_nhds (show 0 < o.sign x (b x) by rw [e]; norm_num))]
      with y hy
    rcases unitCases o y (b y) with f|f
    · exact f.trans e.symm
    · rw [f] at hy
      exact False.elim (by norm_num at hy)
  · filter_upwards [h.eventually (gt_mem_nhds (show o.sign x (b x) < 0 by rw [e]; norm_num))]
      with y hy
    rcases unitCases o y (b y) with f|f
    · rw [f] at hy
      exact False.elim (by norm_num at hy)
    · exact f.trans e.symm

abbrev CoverSpace (W : Geometry.Space) := OrientationCoverData.Space W.presentation

private lemma chartLift (z : W) :
    ContinuousOn (fun p => (⟨p,basisRay p (chartFrame W z p)⟩ : CoverSpace W))
      (chart W z).source := by
  obtain ⟨K⟩ := SmoothManifolds.TangentBundle.fiberCoordinates_exists W.presentation
  rw [continuousOn_iff_continuous_domRestrict]
  apply (continuous_lift (coordinateLocal K (chart W z)
    (W.compatible (chart_mem_atlas _ z)))).congr
  intro p
  apply congrArg (Sigma.mk p.val)
  exact (ray_eq_iff _ _).mpr (by rw [chartWedge K z p])

include hj hr in
private lemma prescribedContinuous (o : GEO12.Orientation M)
    (s : ∀ x, DeterminantRay W.presentation (j x))
    (hs : ∀ x b a, Good d j x b a → s x = prescribed o x b (j x) a) :
    Continuous (fun x => (⟨j x,s x⟩ : CoverSpace W)) := by
  rw [continuous_iff_continuousAt]
  intro x
  let b := chartFrame M x
  let c := chartFrame W (j x)
  have hx := mem_chart_source (ModelData.ModelSpace M.dim M.kind) x
  have ho := (chart M x).open_source
  have hb := chartFrame_smooth M x
  obtain ⟨a,ha,hd⟩ := localFrames d hj hr ho b hb x hx
  let g := fun y => (⟨j y,basisRay (j y) (c (j y))⟩ : CoverSpace W)
  have hg : ContinuousAt g x := ((chartLift (j x)).continuousAt
    ((chart W (j x)).open_source.mem_nhds (mem_chart_source _ _))).comp
      (hj.2.continuous.continuousAt (x := x))
  let flip := OrientationCoverData.deck W.presentation
  have hf : Continuous flip := continuous_deck
  let r := if 0 < ((c (j x)).toMatrix (a x)).det then g else flip ∘ g
  have ht : ContinuousAt r x := by
    unfold r
    split
    · exact hg
    · exact hf.continuousAt.comp hg
  let l := if o.sign x (b x) = -1 then r else flip ∘ r
  have hl : ContinuousAt l x := by
    unfold l
    split
    · exact ht
    · exact hf.continuousAt.comp ht
  apply hl.congr_of_eventuallyEq
  filter_upwards [hd, signLocal o ho b hb x hx] with y hy he
  rw [hs y _ _ (ha y)]
  unfold prescribed
  rw [he,basisRay_change _ (c (j y)) (a y),if_congr hy rfl rfl]
  unfold l r
  split_ifs <;> rfl

/-- Construct the negatively marked lift along the incoming end. -/
theorem incoming : IncomingRays := by
  intro M W j d hj hr o
  let b := fun x => chartFrame M x x
  choose a ha using fun x => existsGood d hj hr x (b x)
  let s := fun x => prescribed o x (b x) (j x) (a x)
  have hs (x : M) (c : Frame M x) (e : Frame W (j x)) (he : Good d j x c e) :
      s x = prescribed o x c (j x) e :=
    independent d hj hr o x c (b x) e (a x) he (ha x)
  refine ⟨s,prescribedContinuous d hj hr o s hs,?_⟩
  intro x c v hv
  obtain ⟨e,hv',he⟩ := extend d hj hr x c v hv
  refine ⟨e,hv',he,?_⟩
  change IsPositive (s x) (wedge (j x) e) ↔ _
  have test : IsPositive (s x) (wedge (j x) e) ↔ basisRay (j x) e = s x :=
    ⟨fun ⟨_,h⟩ => h, fun h => ⟨wedge_ne _ e,h⟩⟩
  rw [test,hs x c e ⟨hv'.symm ▸ hv,he⟩]
  unfold prescribed
  split
  · exact iff_of_true rfl ‹_›
  · exact iff_of_false (Module.Ray.ne_neg_self _) ‹_›

end IndexGeometry.TOP08.Surgery.Rounding.BoundarySigns
