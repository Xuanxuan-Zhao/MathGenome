import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GraphPeak
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SheetFrameCompactness
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Normed.Ring.Units

noncomputable section
open Metric Filter Set Topology
open scoped Manifold ContDiff
namespace IndexGeometry.GEO12.Support
open Geometry GraphPeak SheetFrames
set_option maxHeartbeats 1200000
variable {N : Manifold} {h : RiemannianMetric N} {x : N}
  {e : OpenPartialHomeomorph Space N} {R : ℝ}

private theorem regular (c : Centered h x e R) :
    (e.restrOpen (ball 0 R) isOpen_ball).MDifferentiable 𝓘(ℝ, Space) N.model := by
  refine ⟨fun z hz => ((c.2.2.2.1.contMDiffAt (isOpen_ball.mem_nhds hz.2)).mdifferentiableAt
    (by simp)).mdifferentiableWithinAt, ?_⟩
  intro z hz
  have hm : z ∈ e '' ball 0 R := ⟨e.symm z,hz.2,e.right_inv hz.1⟩
  exact ((c.2.2.2.2.1.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball c.2.2.1).mem_nhds hm)).mdifferentiableAt
      (by simp)).mdifferentiableWithinAt

theorem changeD : SheetFrames.changeD := by
  intro N h x e R c y hy t p he A v
  let F := fun z : Space => A.symm (-y + z)
  have hd (z : Space) : HasFDerivAt F A.symm.toContinuousLinearMap z :=
    A.symm.toContinuousLinearMap.hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_add (-y))
  have hb := (c.2.2.2.2.1.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball c.2.2.1).mem_nhds
      (show t.f p ∈ e '' ball 0 R from ⟨y,hy,he⟩))).mdifferentiableAt (by simp)
  have hf := (t.embedded.1.1 p).mdifferentiableAt (by simp)
  have eq := mfderiv_comp_apply p (hd ((e.symm ∘ t.f) p)).differentiableAt.mdifferentiableAt
    (hb.comp p hf) v
  rw [mfderiv_eq_fderiv,(hd _).fderiv] at eq
  exact eq

theorem rotateCentered : SheetFrames.rotate := by
  intro N h x e R c A ho
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (A.continuous.continuousAt (x := 0) (isOpen_ball.mem_nhds
      (show A 0 ∈ ball 0 R by rw [map_zero]; exact mem_ball_self c.1)))
  have sub : MapsTo A (ball 0 r) (ball 0 R) := hs
  have ef : ⇑(affine e 0 A) = e ∘ A := by
    funext v
    change e (0 + A v) = e (A v)
    rw [zero_add]
  have eb : ⇑(affine e 0 A).symm = A.symm ∘ e.symm := by
    funext v
    change A.symm (-0 + e.symm v) = A.symm (e.symm v)
    rw [neg_zero, zero_add]
  refine ⟨r,hr,by rw [ef,Function.comp_apply,map_zero,c.2.1],?_,?_,?_,?_⟩
  · intro z hz
    refine ⟨mem_univ _,?_⟩
    change 0 + A z ∈ e.source
    rw [zero_add]
    exact c.2.2.1 (sub hz)
  · rw [ef]
    exact c.2.2.2.1.comp (contMDiffOn_iff_contDiffOn.mpr A.contDiff.contDiffOn) sub
  · rw [ef,eb]
    have H : ContMDiffOn 𝓘(ℝ, Space) 𝓘(ℝ, Space) ∞ A.symm univ :=
      contMDiffOn_iff_contDiffOn.mpr A.symm.contDiff.contDiffOn
    refine H.comp (c.2.2.2.2.1.mono ?_) (fun _ _ => mem_univ _)
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨A z,sub hz,rfl⟩
  · intro v
    have hd := (c.2.2.2.1.contMDiffAt (isOpen_ball.mem_nhds
      (sub (mem_ball_self hr)))).mdifferentiableAt (by simp)
    have eq := mfderiv_comp_apply (0 : Space) hd
      A.toContinuousLinearMap.differentiableAt.mdifferentiableAt v
    rw [mfderiv_eq_fderiv,A.hasFDerivAt.fderiv] at eq
    rw [ef,scaledMetric,eq]
    change scaledMetric h 1 e (A v) (A v) (A 0) = _
    rw [map_zero,c.2.2.2.2.2,ho]

private theorem inverse_limit (a : ℕ → G) (A : G)
    (ha : Tendsto (fun n => (a n).toContinuousLinearMap) atTop (𝓝 A.toContinuousLinearMap)) :
    FrameLimit a A := by
  have hv := (NormedRing.inverse_continuousAt A.toUnit).tendsto.comp ha
  have eq (B : G) : Ring.inverse B.toContinuousLinearMap = B.symm.toContinuousLinearMap :=
    Ring.inverse_unit B.toUnit
  change Tendsto (fun n => Ring.inverse (a n).toContinuousLinearMap) atTop
    (𝓝 (Ring.inverse A.toContinuousLinearMap)) at hv
  simp only [eq] at hv
  exact ⟨ha,hv⟩

open Module
private theorem orthonormal (hn : N.dim = 3) (h : RiemannianMetric N) (x : N) :
    ∃ T : Space ≃ₗ[ℝ] Tangent N x, ∀ v w, h.g x (T v) (T w) =
      @inner ℝ Plane _ v.1 w.1 + v.2*w.2 := by
  let : FiniteDimensional ℝ (Tangent N x) := Module.Finite.of_basis (basis x)
  let cd : InnerProductSpace.Core ℝ (Tangent N x) :=
    { inner := fun v w => h.g x v w
      conj_inner_symm := fun v w => h.symm x w v
      re_inner_nonneg := fun v => by
        by_cases hv : v = 0
        · simp [hv]
        exact (h.positive x v hv).le
      add_left := by intros; rw [map_add, LinearMap.add_apply]
      smul_left := by intros; simp [map_smul]
      definite := fun v hh => by
        by_contra hv
        exact (h.positive x v hv).ne' hh }
  let := cd.toNormedAddCommGroup
  let := InnerProductSpace.ofCore cd.toCore
  let B := WithLp.linearEquiv 2 ℝ Space
  have hd : finrank ℝ (WithLp 2 Space) = finrank ℝ (Tangent N x) := by
    rw [B.finrank_eq, finrank_eq_card_basis (basis x)]
    simp [Space,Plane,hn,finrank_prod]
  let L := (stdOrthonormalBasis ℝ (WithLp 2 Space)).equiv
    (stdOrthonormalBasis ℝ (Tangent N x)) (finCongr hd)
  refine ⟨B.symm.trans L.toLinearEquiv,fun v w => ?_⟩
  change inner ℝ (L (B.symm v)) (L (B.symm w)) = _
  rw [L.inner_map_map,WithLp.prod_inner_apply]
  change _ + w.2 * v.2 = _
  rw [mul_comm w.2]
  rfl

private def form (h : RiemannianMetric N) (e : OpenPartialHomeomorph Space N) (y : Space) :
    Space →ₗ[ℝ] Space →ₗ[ℝ] ℝ :=
  let J := (mfderiv 𝓘(ℝ, Space) N.model e y).toLinearMap
  (h.g (e y)).compl₁₂ J J

private theorem positive (c : Centered h x e R) {y : Space} (hy : y ∈ ball 0 R)
    (v : Space) (hv : v ≠ 0) : 0 < form h e y v v := by
  apply h.positive
  exact (map_ne_zero_iff _ ((regular c).mfderiv_injective ⟨c.2.2.1 hy,hy⟩)).mpr hv

private theorem form_eq (h : RiemannianMetric N) (e : OpenPartialHomeomorph Space N)
    (y v w : Space) : scaledMetric h 1 e v w y = form h e y v w := by
  rw [scaledMetric,one_pow,one_mul]
  rfl

private theorem pullFrame (c : Centered h x e R) {y : Space} (hy : y ∈ ball 0 R)
    (b : N) (he : e y = b) (T : Space ≃ₗ[ℝ] Tangent N b) :
    ∃ A : G, (∀ v w, form h e y (A v) (A w) = h.g b (T v) (T w)) ∧
      (∀ v, A v = (mfderiv N.model 𝓘(ℝ, Space) e.symm b (T v) : Space)) := by
  subst b
  let J := (regular c).mfderiv (show y ∈ (e.restrOpen (ball 0 R) isOpen_ball).source from
    ⟨c.2.2.1 hy,hy⟩)
  let B : Space ≃ₗ[ℝ] Space := T.trans J.symm.toLinearEquiv
  refine ⟨B.toContinuousLinearEquiv,?_,fun _ => rfl⟩
  intro v w
  change h.g (e y) (J (J.symm (T v))) (J (J.symm (T w))) = _
  exact congrArg₂ (fun u z => h.g (e y) u z) (J.apply_symm_apply (T v)) (J.apply_symm_apply (T w))

private theorem makeFrame (c : Centered h x e R) {y : Space} (hy : y ∈ ball 0 R)
    (t : Sheet h) (p : t.S) (he : e y = t.f p)
    (T : Space ≃ₗ[ℝ] Tangent N (t.f p))
    (ht : ∀ v w, h.g (t.f p) (T v) (T w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2)
    (hw : ∀ w, ∃ v : Plane, mfderiv t.S.model N.model t.f p w = T (v,0)) :
    ∃ A : G, Adapted e y t p A ∧
      ∀ v w, form h e y (A v) (A w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2 := by
  obtain ⟨A,ha,hb⟩ := pullFrame c hy _ he T
  refine ⟨A,⟨he,fun v => by rw [form_eq,ha,ht],?_⟩,fun v w => (ha v w).trans (ht v w)⟩
  intro w
  obtain ⟨u,hu⟩ := hw w
  have hi := (c.2.2.2.2.1.contMDiffAt
    ((e.isOpen_image_of_subset_source isOpen_ball c.2.2.1).mem_nhds
      (show t.f p ∈ e '' ball 0 R from ⟨y,hy,he⟩))).mdifferentiableAt (by simp)
  have hf := (t.embedded.1.1 p).mdifferentiableAt (by simp)
  have eq : D t e p w = A (u,0) := by
    rw [hb,D,mfderiv_comp_apply p hi hf,hu]
  rw [changeD N h x e R c y hy t p he,eq,A.symm_apply_apply]

private theorem upgrade (B : Space →L[ℝ] Space)
    (ho : ∀ v, @inner ℝ Plane _ (B v).1 (B v).1 + (B v).2*(B v).2 =
      @inner ℝ Plane _ v.1 v.1 + v.2*v.2) :
    ∃ A : G, A.toContinuousLinearMap = B ∧ SheetFrames.Ortho A := by
  have hi : Function.Injective B.toLinearMap := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    change B v = 0 at hv
    have hh := ho v
    rw [hv] at hh
    simp only [Prod.fst_zero,Prod.snd_zero,inner_zero_left,zero_mul,add_zero,
      real_inner_self_eq_norm_sq] at hh
    exact Prod.ext (norm_eq_zero.mp (by nlinarith [sq_nonneg v.2]))
      (by change v.2 = 0; nlinarith [sq_nonneg ‖v.1‖])
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨(LinearEquiv.ofBijective B.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl,ho⟩

private theorem extract (c : Centered h x e R)
    (y : ℕ → Space) (hy : Tendsto y atTop (𝓝 0)) (a : ℕ → G)
    (ha : ∀ n v w, form h e (y n) (a n v) (a n w) =
      @inner ℝ Plane _ v.1 w.1 + v.2*w.2)
    (K : Set Space) (hk : K ∈ 𝓝 (0 : Space))
    (hc : IsCompact {q : K × (Space →L[ℝ] Space) | ∀ v w,
      form h e q.1.val (q.2 v) (q.2 w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2}) :
    ∃ (σ : ℕ → ℕ) (A : G), StrictMono σ ∧ FrameLimit (a ∘ σ) A ∧ SheetFrames.Ortho A := by
  classical
  let z : ℕ → K := fun n => if hz : y n ∈ K then ⟨y n,hz⟩ else ⟨0,mem_of_mem_nhds hk⟩
  have he : (fun n => (z n).val) =ᶠ[atTop] y := by
    filter_upwards [hy hk] with n hn
    change y n ∈ K at hn
    simp [z,hn]
  let q := fun n => (z n,(a n).toContinuousLinearMap)
  obtain ⟨⟨b,B⟩,hb,σ,hs,ht⟩ := hc.tendsto_subseq' (x := q) (by
    apply Eventually.frequently
    filter_upwards [he] with n hn
    intro v w
    change form h e (z n).val (a n v) (a n w) = _
    rw [show (z n).val = y n from hn, ha])
  have hz : b.val = 0 := tendsto_nhds_unique
    (((continuous_subtype_val.comp continuous_fst).tendsto (b,B)).comp ht)
    ((hy.congr' he.symm).comp hs.tendsto_atTop)
  have ho (v : Space) : @inner ℝ Plane _ (B v).1 (B v).1 + (B v).2*(B v).2 =
      @inner ℝ Plane _ v.1 v.1 + v.2*v.2 := by
    rw [← c.2.2.2.2.2,form_eq,← hz]
    exact hb v v
  obtain ⟨A,hA,hoA⟩ := upgrade B ho
  refine ⟨σ,A,hs,inverse_limit _ _ ?_,hoA⟩
  rw [hA]
  exact (continuous_snd.tendsto (b,B)).comp ht

private theorem continuous_form (c : Centered h x e R)
    (d : OpenPartialHomeomorph N (Model N))
    (hd : ContMDiffOn N.model 𝓘(ℝ, Model N) ∞ d d.source)
    (g : Model N → Model N →L[ℝ] Model N →L[ℝ] ℝ)
    (hg : ContDiffOn ℝ ∞ g d.target)
    (hval : ∀ y ∈ ball 0 R, e y ∈ d.source → ∀ v w,
      g (d (e y)) (fderiv ℝ (d ∘ e) y v) (fderiv ℝ (d ∘ e) y w) = form h e y v w)
    {K : Set Space} (hk : K ⊆ ball 0 R ∩ e ⁻¹' d.source) :
    Continuous (fun q : K × Space × Space => form h e q.1.val q.2.1 q.2.2) := by
  let U := ball (0 : Space) R ∩ e ⁻¹' d.source
  have hu : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    exact inter_mem (isOpen_ball.mem_nhds hy.1)
      (e.continuousAt (c.2.2.1 hy.1) (d.open_source.mem_nhds hy.2))
  have hs : ContDiffOn ℝ ∞ (d ∘ e) U :=
    contMDiffOn_iff_contDiffOn.mp (hd.comp (c.2.2.2.1.mono inter_subset_left) inter_subset_right)
  have hf := hs.continuousOn_fderiv_of_isOpen hu (by simp)
  have hm : Continuous (fun q : K × Space × Space => g (d (e q.1.val))) :=
    (hg.continuousOn.comp hs.continuousOn (fun _ hy => d.map_source hy.2)).comp_continuous
      (continuous_subtype_val.comp continuous_fst) (fun q => hk q.1.property)
  have hj : Continuous (fun q : K × Space × Space => fderiv ℝ (d ∘ e) q.1.val) :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_fst) (fun q => hk q.1.property)
  exact ((hm.clm_apply (hj.clm_apply continuous_snd.fst)).clm_apply
    (hj.clm_apply continuous_snd.snd)).congr fun q =>
      hval _ (hk q.1.property).1 (hk q.1.property).2 _ _

open IndexGeometry.GEO12.Support.GraphCoordinates IndexGeometry.GEO12.Support.GraphCoordinates.Coordinates

theorem centeredExists : SheetFrames.centeredExists := by
  intro N hn hc h x
  have hx : x ∈ (chart hc x).source := mem_extChartAt_source _
  obtain ⟨d,h0,sub,eq,hd,hi⟩ :=
    (spray hc x h).joint_inverse (x := chart hc x x) ((chart hc x).map_source hx)
  let j : Joint hc x h := ⟨d,sub,eq,hd,hi⟩
  obtain ⟨O,hO,U,F,hu,_,ch⟩ := j.localNormal h0
  obtain ⟨T,hT⟩ := orthonormal hn h x
  let q := (extChartAt N.model x x, matrixOf (axes x x hx) T)
  obtain ⟨hz,e,he⟩ := ch x (mem_of_mem_nhds hO) hx T hT
  have hop : IsOpen {z : Space | (q,z) ∈ U} :=
    hu.preimage (continuous_const.prodMk continuous_id)
  have hm : {z : Space | (q,z) ∈ U} ∈ 𝓝 (0 : Space) := hop.mem_nhds hz
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hm
  refine ⟨e,r,hr,he.center,hs.trans he.sub,he.forward.mono hs,
    he.backward.mono (image_mono hs),fun v => ?_⟩
  exact (he.metric 0 hz v v).symm.trans (he.value_zero hz hT v)

private theorem compact_frames (c : Centered h x e R) (hc : Closed N) :
    ∃ K ∈ 𝓝 (0 : Space), IsCompact {q : K × (Space →L[ℝ] Space) | ∀ v w,
      form h e q.1.val (q.2 v) (q.2 w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2} := by
  let d := chart hc x
  have hx : e 0 ∈ d.source := by rw [c.2.1]; exact mem_extChartAt_source _
  have hz : (0 : Space) ∈ ball 0 R := mem_ball_self c.1
  have hm : ball 0 R ∩ e ⁻¹' d.source ∈ 𝓝 (0 : Space) :=
    inter_mem (isOpen_ball.mem_nhds hz)
      (e.continuousAt (c.2.2.1 hz) (d.open_source.mem_nhds hx))
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hm
  let K := closedBall (0 : Space) r
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine ⟨K,closedBall_mem_nhds _ hr,compact_matrices (fun z : K => form h e z.val) ?_
    (fun z => positive c (hs z.property).1)⟩
  refine continuous_form c d (chart_smooth hc x) (Coordinates.metric x h) (metric_smooth x h) ?_ hs
  intro y hy hd v w
  have hf := (c.2.2.2.1.contMDiffAt (isOpen_ball.mem_nhds hy)).mdifferentiableAt (by simp)
  have H := metric_apply x h (x := e y) hd (mfderiv 𝓘(ℝ, Space) N.model e y v)
    (mfderiv 𝓘(ℝ, Space) N.model e y w)
  rw [chain_vector hc x hf hd EventuallyEq.rfl v,chain_vector hc x hf hd EventuallyEq.rfl w] at H
  exact H

theorem framesExist : SheetFrames.framesExist := by
  intro N hn hc h x e R c t y p hy he hm
  have each (n : ℕ) : ∃ A : G, Adapted e (y n) (t n) (p n) A ∧
      ∀ v w, form h e (y n) (A v) (A w) = @inner ℝ Plane _ v.1 w.1 + v.2*w.2 := by
    obtain ⟨T,hT,_,hw⟩ := GraphCoordinates.adapted hn (t n) (p n)
    exact makeFrame c (hm n) (t n) (p n) (he n) T hT hw
  choose a ha hb using each
  obtain ⟨K,hk,hcomp⟩ := compact_frames c hc
  obtain ⟨σ,A,hs,ht,ho⟩ := extract c y hy a hb K hk hcomp
  exact ⟨σ,a ∘ σ,A,hs,fun n => ha (σ n),ht,ho⟩

end IndexGeometry.GEO12.Support
