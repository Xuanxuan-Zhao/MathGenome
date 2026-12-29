import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneSlices
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.FiberPolar
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.PlaneSliceIdentity
import Mathlib.Analysis.SpecialFunctions.Pow.Integral

noncomputable section
open MeasureTheory JointExpansions.AN19 Set
open scoped ComplexConjugate Topology ContDiff
namespace JointExpansions.AN16.PlaneSlices
open PlaneFrames FiberPolar
set_option maxHeartbeats 800000
variable {d n : ℕ}

private def liftData (g : (V : Plane d n) → planeOffset V → ℂ) (p : Plane d n × E n) :=
  g p.1 ((planeOffset p.1).orthogonalProjectionOnto p.2)

private lemma lift_regular {g : (V : Plane d n) → planeOffset V → ℂ}
    (hg : uniformSchwartzPlane g) :
    Continuous (liftData g) ∧ ∃ C : ℝ, ∀ p, ‖liftData g p‖ ≤ C := by
  classical
  have he : Topology.IsEmbedding (@planeProjection d n) :=
    ⟨⟨rfl⟩, fun _ _ e => plane_ext (Submodule.starProjection_inj.mp e)⟩
  have := he.t2Space
  obtain ⟨t,U,hcov,h⟩ := hg
  let K (i : ↥t) := closure (U i.val)
  let J (i : ↥t) := Prod.map (fun a : ↥(K i) => graphPlane i.val a.val) (id : E n → E n)
  have hj (i : ↥t) : Topology.IsClosedEmbedding (J i) := by
    have : CompactSpace ↥(K i) := isCompact_iff_compactSpace.mp (h i i.property).2.1
    exact (((graph_cont i.val).comp continuous_subtype_val).isClosedEmbedding
      ((graph_inj i.val).comp Subtype.val_injective)).prodMap .id
  have cov : (⋃ i, range (J i)) = univ := by
    apply eq_univ_of_forall
    rintro ⟨V,x⟩
    obtain ⟨W,hw,a,ha,rfl⟩ := hcov V
    exact mem_iUnion.mpr ⟨⟨W,hw⟩, (⟨a,subset_closure ha⟩,x), rfl⟩
  have localReg (i : ↥t) : ContinuousOn (liftData g) (range (J i)) ∧
      ∃ C : ℝ, ∀ p ∈ range (J i), ‖liftData g p‖ ≤ C := by
    obtain ⟨_,_,G,hG,hb⟩ := h i i.property
    let T (p : ↥(K i) × E n) := (p.1.val, (emb G p.1.val).adjoint
      (p.2 - planeProjection (graphPlane i.val p.1.val) p.2))
    have eq (p : ↥(K i) × E n) :
        liftData g (J i p) = planeChart g i.val G (T p) := by
      let V := graphPlane i.val p.1.val
      let y := (planeOffset V).orthogonalProjectionOnto p.2
      have hy : p.2 - planeProjection V p.2 = y.val := by
        exact sub_eq_of_eq_add' (V.space.starProjection_add_starProjection_orthogonal p.2).symm
      change g V y = g V (G p.1.val ((emb G p.1.val).adjoint (p.2 - planeProjection V p.2)))
      rw [hy, emb_inv, LinearIsometryEquiv.apply_symm_apply]
    constructor
    · rw [← image_univ, (hj i).isInducing.continuousOn_image_iff, continuousOn_univ]
      apply continuous_iff_continuousAt.mpr
      intro p
      have ha : ContinuousAt (fun q : ↥(K i) × E n => q.1.val) p :=
        (continuous_subtype_val.comp continuous_fst).continuousAt
      have hf : ContDiffAt ℝ ∞ (emb G) p.1.val := by
        rw [← contDiffWithinAt_univ, contDiffWithinAt_clm_apply]
        exact fun z => (hG _ p.1.property z).contDiffWithinAt
      have hp : ContinuousAt (fun q : ↥(K i) × E n =>
          planeProjection (graphPlane i.val q.1.val)) p :=
        (he.continuous.comp (graph_cont i.val)).continuousAt.comp ha
      let L : (planeOffset i.val →L[ℝ] E n) →L[ℝ] (E n →L[ℝ] planeOffset i.val) :=
        ContinuousLinearMap.adjoint.toLinearIsometry.toContinuousLinearMap
      have hl : ContinuousAt (fun q : ↥(K i) × E n => L (emb G q.1.val)) p :=
        (L.continuous.continuousAt.comp hf.continuousAt).comp
          (f := fun q : ↥(K i) × E n => q.1.val) ha
      have ht : ContinuousAt T p := ha.prodMk
        (hl.clm_apply (continuousAt_snd.sub (hp.clm_apply continuousAt_snd)))
      have hct : ContinuousAt (planeChart g i.val G) (T p) :=
        (hb.1 _ p.1.property _).continuousAt
      exact (hct.comp ht).congr
        (Filter.Eventually.of_forall fun q => (eq q).symm)
    · obtain ⟨C,hC⟩ := hb.2 0 0
      refine ⟨C, ?_⟩
      rintro _ ⟨p,rfl⟩
      rw [eq]
      simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using
        hC p.1.val p.1.property (T p).2
  refine ⟨(locallyFinite_of_finite _).continuous cov (fun i => (hj i).isClosed_range)
    (fun i => (localReg i).1), ?_⟩
  choose C hC using fun i => (localReg i).2
  obtain ⟨M,hM⟩ := (finite_range C).bddAbove
  refine ⟨M,fun p => ?_⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (show p ∈ ⋃ i, range (J i) by rw [cov]; trivial)
  exact (hC i p hi).trans (hM (mem_range_self i))

private lemma fiber_pair (V : Plane d n) (f : SchwartzMap (E n) ℂ)
    (g : (V : Plane d n) → planeOffset V → ℂ)
    (hi : Integrable (fun x => f x * conj (liftData g (V,x))) volume) :
    Integrable (fun y => Td f V y * conj (g V y)) volume ∧
    (∫ y, Td f V y * conj (g V y)) = ∫ x, f x * conj (liftData g (V,x)) := by
  let H (x : E n) := f x * conj (liftData g (V,x))
  have ha := FiberVolume.addition V.space
  unfold euclideanVolume subspaceVolume at ha
  have hi' := ha.integrable_comp_of_integrable hi
  have e : (fun y => Td f V y * conj (g V y)) =
      fun y => ∫ z : V.space, H (z.val + y.val) := by
    funext y
    unfold Td subspaceVolume
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [] with z
    have hy : (planeOffset V).orthogonalProjectionOnto (z.val + y.val) = y := by
      rw [map_add, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero z.property,
        zero_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    simp only [H,liftData,hy,add_comm y.val z.val]
  rw [e]
  refine ⟨hi'.integral_prod_right, ?_⟩
  rw [FiberVolume.fubini V.space H hi]
  exact integral_integral_swap (f := fun (y : planeOffset V) (z : V.space) =>
    H (z.val + y.val)) hi'.swap

theorem adjoint : Expected.adjoint := by
  intro d n hd hn W f g hg
  have := (probability hd hn W).1
  have he : Topology.IsEmbedding (@planeProjection d n) :=
    ⟨⟨rfl⟩, fun _ _ e => plane_ext (Submodule.starProjection_inj.mp e)⟩
  have := he.secondCountableTopology
  obtain ⟨hc,C,hC⟩ := lift_regular hg
  let H (V : Plane d n) (x : E n) := f x * conj (liftData g (V,x))
  have hb (p : Plane d n × E n) : ‖conj (liftData g p)‖ ≤ C := by
    simpa using hC p
  have hm : Continuous (fun p => conj (liftData g p)) := continuous_star.comp hc
  have hi : Integrable (Function.uncurry H) ((planeProbability W).prod volume) :=
    (f.integrable.comp_snd (planeProbability W)).mul_bdd hm.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  have hv (V : Plane d n) : Integrable (H V) volume :=
    f.integrable.mul_bdd (hm.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hb (V,x))
  have h1 : (fun V => ∫ y, Td f V y * conj (g V y)) = fun V => ∫ x, H V x :=
    funext fun V => (fiber_pair V f g (hv V)).2
  have h2 : (fun x => f x * conj (backproject W g x)) =
      fun x => ∫ V, H V x ∂planeProbability W := by
    funext x
    unfold H backproject liftData
    rw [← integral_conj, integral_const_mul]
  unfold planeIntegral subspaceVolume euclideanVolume
  refine ⟨fun x => ?_, fun V => (fiber_pair V f g (hv V)).1, ?_, ?_, ?_⟩
  · exact (integrable_const C).mono'
      (hc.comp (continuous_id.prodMk (continuous_const (y := x)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun V => hC (V,x))
  · rw [h1]
    exact hi.integral_prod_left
  · rw [h2]
    exact hi.integral_prod_right
  · change (∫ V, (∫ y, Td f V y * conj (g V y)) ∂planeProbability W) = _
    rw [h1,h2]
    exact integral_integral_swap hi

lemma weighted_integrable (hd : 1 ≤ d) (hn : d < n) (f : SchwartzMap (E n) ℂ) (x : E n) :
    Integrable (fun z => weight d n z • f (x - z)) volume := by
  let q (z : E n) := f (x - z)
  have hq : Integrable q volume :=
    (volume.measurePreserving_sub_left x).integrable_comp_of_integrable f.integrable
  have hm : AEStronglyMeasurable (fun z => weight d n z • q z) volume := by
    have hw : Measurable (weight d n) := by unfold weight; fun_prop
    exact hw.aestronglyMeasurable.smul hq.aestronglyMeasurable
  have he (z : E n) : ‖weight d n z • q z‖ = ‖q z‖ * (‖z‖ ^ (n-d))⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ weight d n z by unfold weight; positivity),
      mul_comm]
    rfl
  rw [← integrableOn_univ, ← union_compl_self (Metric.ball (0 : E n) 1)]
  apply IntegrableOn.union
  · refine integrableOn_ball_of_norm_le_rpow (C := SchwartzMap.seminorm ℝ 0 0 f)
      (α := ((n-d : ℕ) : ℝ)) ?_ ?_ ?_ hm
    · rw [finrank_euclideanSpace_fin]; omega
    · rw [finrank_euclideanSpace_fin]; exact_mod_cast (show n-d < n by omega)
    · filter_upwards [] with z
      rw [he, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℝ f _) (by positivity)
  · refine Integrable.mono (hq.integrableOn) hm.restrict ?_
    filter_upwards [ae_restrict_mem (s := (Metric.ball (0 : E n) 1)ᶜ) Metric.isOpen_ball.measurableSet.compl] with z hz
    have hz' : 1 ≤ ‖z‖ := by simpa [Metric.mem_ball] using hz
    rw [he]
    exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ hz'))

private lemma translate (V : Plane d n) (f : E n → ℂ) (x : E n) :
    Td f V ((planeOffset V).orthogonalProjectionOnto x) =
      ∫ z : V.space, f (x - z.val) ∂subspaceVolume V.space := by
  let y := (planeOffset V).orthogonalProjectionOnto x
  let a := V.space.orthogonalProjectionOnto x
  have hx : a.val + y.val = x := V.space.starProjection_add_starProjection_orthogonal x
  unfold Td subspaceVolume
  rw [← integral_sub_left_eq_self (fun z : V.space => f (y.val + z.val)) volume a]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [Submodule.coe_sub, ← add_sub_assoc, add_comm y.val, hx]

theorem normal : Expected.normal := by
  intro d n hd hn W f x
  have hw := weighted_integrable hd hn f x
  have h := (planes hd hn W).2 (fun z => f (x - z))
    (f.continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable hw
  have he := funext fun V : Plane d n => translate V f x
  unfold backproject
  rw [he]
  exact ⟨h.1, hw, h.2⟩

end JointExpansions.AN16.PlaneSlices
