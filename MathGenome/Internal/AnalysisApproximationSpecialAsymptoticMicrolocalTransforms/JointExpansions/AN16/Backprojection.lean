import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.Backprojection
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.C05_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PolarVolume

noncomputable section
open MeasureTheory JointExpansions.AN19 Filter Metric Set
open scoped ContDiff ComplexConjugate Topology RealInnerProductSpace
namespace JointExpansions.AN16.Backprojection

abbrev formula : Expected.formulaType := @backprojection

variable {n : ℕ} {B F : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def Regular (G : Direction n → B → F) : Prop :=
  ∀ v : Direction n, ∃ c : Direction n, v ≠ c ∧ ∀ x : B,
    ContDiffAt ℝ ∞ (fun p : perp c × B => G (angularParam c p.1) p.2)
      (stereographic (norm_eq_of_mem_sphere c) v,x)

omit [NormedSpace ℝ B] [NormedSpace ℝ F] in
private lemma viaChart {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : OpenPartialHomeomorph X Y) (G : X → B → F) (v : X) (x : B)
    (hv : v ∈ e.source)
    (hs : ContinuousAt (fun p : Y × B => G (e.symm p.1) p.2) (e v,x)) :
    ContinuousAt (Function.uncurry G) (v,x) := by
  have he : ContinuousAt (fun p : X × B => (e p.1,p.2)) (v,x) :=
    ((e.continuousAt hv).comp (f := @Prod.fst X B) continuousAt_fst).prodMk continuousAt_snd
  apply (hs.comp (f := fun p : X × B => (e p.1,p.2)) he).congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds hv)]
    with p hp
  change G (e.symm (e p.1)) p.2 = G p.1 p.2
  rw [e.left_inv hp]

private lemma joint {G : Direction n → B → F} (h : Regular G) :
    Continuous (Function.uncurry G) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨v,x⟩
  obtain ⟨c,hc,hs⟩ := h v
  let e := stereographic (norm_eq_of_mem_sphere c)
  exact viaChart e G v x hc (hs x).continuousAt

private lemma regular {g : Direction n → ℝ → ℂ} (h : uniformSchwartzHyperplane g) :
    Regular g := by
  obtain ⟨t,U,cover,ht⟩ := h
  intro v
  obtain ⟨c,hc,hv⟩ := cover v
  obtain ⟨_,_,hp,hs⟩ := ht c hc
  have hn : v ≠ c := by rintro rfl; exact hp (subset_closure hv)
  refine ⟨c,hn,fun x => hs.1 _ ?_ x⟩
  let e := stereographic (norm_eq_of_mem_sphere c)
  change e.symm (e v) ∈ closure (U c)
  rw [e.left_inv (show v ∈ e.source from hn)]
  exact subset_closure hv

private lemma derivative {G : Direction n → B → F} (h : Regular G) :
    Regular (fun v => fderiv ℝ (G v)) := by
  intro v
  obtain ⟨c,hc,hs⟩ := h v
  refine ⟨c,hc,fun x => ?_⟩
  apply ContDiffAt.fderiv (f := fun p : perp c × B => G (angularParam c p.1))
    (g := Prod.snd) (n := ∞) _ contDiffAt_snd (by simp)
  exact (hs x).comp (f := fun p : (perp c × B) × B => (p.1.1,p.2)) ((stereographic (norm_eq_of_mem_sphere c) v,x),x) (by fun_prop)

private lemma sectionSmooth {G : Direction n → B → F} (h : Regular G) (v : Direction n) :
    ContDiff ℝ ∞ (G v) := by
  obtain ⟨c,hc,hs⟩ := h v
  let e := stereographic (norm_eq_of_mem_sphere c)
  have he : angularParam c (e v) = v := e.left_inv hc
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have H : ContDiffAt ℝ ∞ (G (angularParam c (e v))) x :=
    (hs x).comp (f := fun y : B => (e v,y)) x (by fun_prop)
  rwa [he] at H

omit [NormedSpace ℝ F] in
private lemma sphereInt [IsFiniteMeasure (surfaceMeasure n)] {g : Direction n → F}
    (hg : Continuous g) : Integrable g (surfaceMeasure n) :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma avgDeriv [IsFiniteMeasure (surfaceMeasure n)] {G : Direction n → E n → F}
    (h : Regular G) (x : E n) :
    HasFDerivAt (fun y => ∫ v, G v y ∂surfaceMeasure n)
      (∫ v, fderiv ℝ (G v) x ∂surfaceMeasure n) x := by
  have hi (y : E n) : Integrable (fun v => G v y) (surfaceMeasure n) :=
    sphereInt ((joint h).comp (continuous_id.prodMk continuous_const))
  have hd := joint (derivative h)
  obtain ⟨C,hC⟩ := (isCompact_univ.prod (isCompact_closedBall x 1)).exists_bound_of_continuousOn
    hd.continuousOn
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y v => G v y) (F' := fun y v => fderiv ℝ (G v) y)
    (closedBall_mem_nhds x one_pos)
    (Eventually.of_forall fun y => (hi y).aestronglyMeasurable)
    (hi x) (sphereInt (hd.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun v y hy => hC (v,y) ⟨mem_univ _,hy⟩)
    (integrable_const C)
  exact Eventually.of_forall fun v y _ =>
    ((sectionSmooth h v).differentiable (by simp) y).hasFDerivAt

private lemma avgSmooth [IsFiniteMeasure (surfaceMeasure n)] {G : Direction n → E n → F}
    (h : Regular G) (k : ℕ) :
    ContDiff ℝ k (fun y => ∫ v, G v y ∂surfaceMeasure n) := by
  induction k generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x => (avgDeriv h x).continuousAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    exact ⟨_, ih (derivative h), avgDeriv h⟩

private lemma evaluate {g : Direction n → ℝ → ℂ} (h : Regular g) :
    Regular (fun v (x : E n) => g v (dot x v.val)) := by
  intro v
  obtain ⟨c,hc,hs⟩ := h v
  refine ⟨c,hc,fun x => ?_⟩
  have hu : ContDiff ℝ ∞ (fun p : perp c × E n => (angularParam c p.1).val) :=
    contDiff_stereoInvFunAux.comp ((perp c).subtypeL.contDiff.comp contDiff_fst)
  let a := stereographic (norm_eq_of_mem_sphere c) v
  exact (hs (dot x (angularParam c a).val)).comp
    (f := fun p : perp c × E n => (p.1,dot p.2 (angularParam c p.1).val))
    (a,x) (contDiff_fst.prodMk (contDiff_snd.inner ℝ hu)).contDiffAt

theorem pointwise : Expected.pointwise := by
  intro n hn g hg _ x
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  apply sphereInt
  exact hg.comp (f := fun v : Direction n => (v,dot x v.val)) (by unfold dot; fun_prop)

private lemma decay {g : Direction n → ℝ → ℂ} (h : uniformSchwartzHyperplane g) (N : ℕ) :
    ∃ C : ℝ, ∀ v s, (1 + ‖s‖)^N * ‖g v s‖ ≤ C := by
  obtain ⟨t,U,cover,ht⟩ := h
  have localBound (c : Direction n) (hc : c ∈ t) :
      ∃ C : ℝ, ∀ v ∈ U c, ∀ s, (1 + ‖s‖)^N * ‖g v s‖ ≤ C := by
    obtain ⟨_,_,hp,hs⟩ := ht c hc
    obtain ⟨C,hC⟩ := hs.2 0 N
    refine ⟨C,fun v hv s => ?_⟩
    let e := stereographic (norm_eq_of_mem_sphere c)
    have he : angularParam c (e v) = v :=
      e.left_inv (show v ≠ c by rintro rfl; exact hp (subset_closure hv))
    have hm : angularParam c (e v) ∈ closure (U c) := he.symm ▸ subset_closure hv
    simpa only [norm_iteratedFDeriv_zero, hyperplaneChart, he] using hC (e v) hm s
  choose! C hC using localBound
  obtain ⟨d,hd⟩ := (t.finite_toSet.image C).bddAbove
  refine ⟨d,fun v s => ?_⟩
  obtain ⟨c,hc,hv⟩ := cover v
  exact (hC c hc v hv s).trans (hd (mem_image_of_mem C hc))

private lemma dataInt [IsFiniteMeasure (surfaceMeasure n)] {g : Direction n → ℝ → ℂ}
    (h : uniformSchwartzHyperplane g) :
    Integrable (Function.uncurry g) ((surfaceMeasure n).prod volume) := by
  obtain ⟨C,hC⟩ := decay h 2
  have hi := (integrable_one_add_norm (μ := (volume : Measure ℝ)) (r := (2 : ℕ))
    (by simp)).const_mul C
  refine (hi.comp_snd (surfaceMeasure n)).mono' (joint (regular h)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  simp only [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖p.2‖), Real.rpow_natCast, ← div_eq_mul_inv]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact hC p.1 p.2

private lemma splitPair (v : Direction n) (f : E n → ℂ) (g : ℝ → ℂ)
    (h : Integrable (fun x => f x * conj (g (dot x v.val))) volume) :
    (∫ s, R f v s * conj (g s) ∂offsetVolume) =
      ∫ x, f x * conj (g (dot x v.val)) := by
  have hp := (FiberVolume.directionSplit v).1
  unfold offsetVolume subspaceVolume euclideanVolume at hp
  have hi := hp.integrable_comp_of_integrable h
  have hm := h.aestronglyMeasurable
  rw [← hp.map_eq] at hm ⊢
  simp only [Function.comp_def] at hi
  rw [integral_map hp.measurable.aemeasurable hm, integral_prod _ hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  unfold R subspaceVolume
  dsimp only
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have he : dot (s • v.val + y.val) v.val = s := by
    unfold dot
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      norm_eq_of_mem_sphere,real_inner_comm v.val,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property]
    simp
  simp only [he]

private lemma weighted {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} {f g : X → ℂ} {C : ℝ}
    (hf : Integrable f μ) (hg : Continuous g) (hb : ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x => f x * conj (g x)) μ :=
  hf.mul_bdd (g := fun x => conj (g x)) (c := C) hg.star.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using hb x)

theorem adjoint : Expected.adjoint := by
  intro n hn f g hg
  have : NeZero n := ⟨by omega⟩
  have := (PolarVolume.sphere n).1
  obtain ⟨C,hC⟩ := decay hg 0
  simp only [pow_zero,one_mul] at hC
  have h := regular hg
  have he := evaluate h
  refine ⟨pointwise hn g (joint h) ⟨C,hC⟩, contDiff_infty.mpr (avgSmooth he),
    weighted (dataInt (C05_01.uniformData hn f).1) (joint h) (fun p => hC p.1 p.2), ?_⟩
  let H := fun (v : Direction n) (x : E n) => f x * conj (g v (dot x v.val))
  have hf : Integrable f volume := f.integrable
  have hi : Integrable (Function.uncurry H) ((surfaceMeasure n).prod volume) :=
    weighted (hf.comp_snd _) (joint he) (fun p => hC p.1 _)
  have eq (x : E n) :
      (∫ v, H v x ∂surfaceMeasure n) = f x * conj (backprojection g x) := by
    unfold H backprojection
    rw [integral_const_mul, integral_conj]
  constructor
  · have hr : Integrable (fun x => ∫ v, H v x ∂surfaceMeasure n) volume :=
      hi.integral_prod_right
    simp_rw [eq] at hr
    exact hr
  calc
    _ = ∫ v, ∫ x, H v x ∂volume ∂surfaceMeasure n := by
      apply integral_congr_ae
      refine Eventually.of_forall fun v => splitPair v f (g v) ?_
      exact weighted hf (sectionSmooth he v).continuous (fun x => hC v _)
    _ = ∫ x, ∫ v, H v x ∂surfaceMeasure n ∂volume := integral_integral_swap hi
    _ = _ := integral_congr_ae (Eventually.of_forall eq)

end JointExpansions.AN16.Backprojection
