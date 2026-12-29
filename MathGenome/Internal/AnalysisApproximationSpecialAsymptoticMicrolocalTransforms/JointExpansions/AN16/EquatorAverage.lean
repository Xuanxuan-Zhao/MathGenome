import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.EquatorAverage
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN16.SphereCalculus
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Convex.Integral

noncomputable section
open MeasureTheory Set JointExpansions.AN19 Filter
open scoped Pointwise ENNReal Matrix Matrix.Norms.Frobenius
namespace JointExpansions.AN16.Funk
open RotationMeasure
set_option maxHeartbeats 300000

local instance areaProb : IsProbabilityMeasure sphereAreaProb := SphereCalculus.area.2
local instance arcProb (z : S) : IsProbabilityMeasure (arc z) := by
  constructor
  rw [arc, Measure.smul_apply, smul_eq_mul, SphereCalculus.circleLength,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

private def turn (A : E 3 ≃ₗᵢ[ℝ] E 3) (z : S) : S := ⟨A z.val, by simp⟩

private lemma transport (A : E 3 ≃ₗᵢ[ℝ] E 3) (z : S) :
    ∃ B : Circle z → Circle (turn A z),
      MeasurePreserving B (arc z) (arc (turn A z)) ∧ MeasurableEmbedding B ∧
      ∀ x, includePoint _ (B x) = turn A (includePoint z x) := by
  let L : perp z →ₗᵢ[ℝ] perp (turn A z) :=
    { toFun := fun x => ⟨A x.val, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact (A.inner_map_map z.val x.val).trans
          (Submodule.mem_orthogonal_singleton_iff_inner_right.mp x.property)⟩
      map_add' := fun x y => Subtype.ext (map_add A x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_smul A r x.val)
      norm_map' := fun x => A.norm_map x.val }
  let D := L.toLinearIsometryEquiv (by rw [SphereCalculus.dimPerp, SphereCalculus.dimPerp])
  let B : Circle z → Circle (turn A z) := fun x => ⟨D x.val, by simp⟩
  have hc : Continuous B := (D.continuous.comp continuous_subtype_val).subtype_mk _
  have hb := hc.isClosedEmbedding (fun x y h => Subtype.ext (D.injective (congrArg (fun w : Circle (turn A z) => w.val) h)))
  refine ⟨B, ?_, hb.measurableEmbedding, fun x => rfl⟩
  unfold arc
  apply MeasurePreserving.smul_measure
  refine ⟨hc.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hc.measurable hs, Measure.toSphere_apply' _ (hc.measurable hs),
    Measure.toSphere_apply' _ hs, subspaceVolume, subspaceVolume]
  rw [SphereCalculus.dimPerp, SphereCalculus.dimPerp]
  congr 1
  rw [← D.measurePreserving.measure_preimage_emb D.toHomeomorph.measurableEmbedding
    (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨B w, hw, rfl⟩, (map_smul D r w.val).symm⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, h⟩
    let v : Circle z := ⟨D.symm w.val, by simp⟩
    have hv : B v = w := Subtype.ext (D.apply_symm_apply _)
    exact ⟨r, hr, _, ⟨v, show B v ∈ s by rwa [hv], rfl⟩,
      D.injective (by rw [map_smul]; simpa [v] using h)⟩

private abbrev G := O 3
local instance cg : CompactSpace G := RotationMeasure.compact 3
private lemma polishCompact (X : Type) [MetricSpace X] [CompactSpace X] : PolishSpace X := by
  have : SecondCountableTopology X := EMetric.secondCountable_of_sigmaCompact X
  infer_instance
local instance pol : PolishSpace G := @polishCompact G _ cg
private abbrev ρ := normalized (induced 3)
local instance rhoProb : IsProbabilityMeasure ρ := (haar 3).choose_spec.2.2.2.2.1
private def pole : S := Classical.choice (nonempty_of_isProbabilityMeasure sphereAreaProb)
private abbrev C := Circle pole
private abbrev ν := ρ.prod (arc pole)
private def base (Q : G) := act Q pole
private def point (p : G × C) := act p.1 (includePoint pole p.2)
private def pair (p : G × C) := (base p.1, point p)
private lemma cb : Continuous base := (contAct (k := 3)).comp (f := fun Q : G => (Q,pole)) (continuous_id.prodMk continuous_const)
private lemma cp : Continuous point := by
  have hi : Continuous (includePoint pole) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  exact (contAct (k := 3)).comp (f := fun p : G × C => (p.1, includePoint pole p.2)) (continuous_fst.prodMk (hi.comp continuous_snd))
private lemma cm : Measurable pair := ((cb.comp continuous_fst).prodMk cp).measurable
private lemma bp : MeasurePreserving base ρ sphereAreaProb := by
  refine ⟨cb.measurable, (sphereOrbit pole).trans ?_⟩
  rw [normalized, SphereCalculus.area.1, sphereAreaProb, ENNReal.ofReal_inv_of_pos (by positivity)]
private lemma bs : Function.Surjective base := transitive pole

private def slice (s : Set (S × S)) (z : S) := arc z {x | (z, includePoint z x) ∈ s}
private lemma slices (s : Set (S × S)) (Q : G) :
    slice s (base Q) = arc pole (Prod.mk Q ⁻¹' (pair ⁻¹' s)) := by
  obtain ⟨B,hb,he,h⟩ := transport (rotation Q) pole
  change slice s (turn (rotation Q) pole) = _
  unfold slice
  rw [← hb.measure_preimage_emb he]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, h]
  rfl

private def law := ν.map pair
private lemma formula (s : Set (S × S)) (hs : MeasurableSet s) :
    law s = ∫⁻ z, slice s z ∂sphereAreaProb := by
  have h : Measurable (slice s ∘ base) := by
    simp only [Function.comp_def, slices]
    exact measurable_measure_prodMk_left (cm hs)
  rw [law, Measure.map_apply cm hs, Measure.prod_apply (cm hs),
    ← bp.lintegral_comp ((cb.measurable.measurable_comp_iff_of_surjective bs).mp h)]
  simp_rw [slices]

private lemma matrixOf (A : E 3 ≃ₗᵢ[ℝ] E 3) : ∃ Q : G, ∀ x, act Q x = turn A x := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let Q : G := ⟨_, A.toMatrix_mem_unitaryGroup b b⟩
  refine ⟨Q, fun x => Subtype.ext ?_⟩
  change Q.val.toEuclideanLin x.val = A x.val
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  change Matrix.toLin b.toBasis b.toBasis (LinearMap.toMatrix b.toBasis b.toBasis
    A.toLinearEquiv.toLinearMap) x.val = A x.val
  rw [Matrix.toLin_toMatrix]
  rfl

private lemma exchange (x y : S) : ∃ Q : G, act Q x = y ∧ act Q y = x := by
  let A := (Submodule.span ℝ {x.val - y.val}).orthogonal.reflection
  obtain ⟨Q,h⟩ := matrixOf A
  have he : A x.val = y.val := Submodule.reflection_sub (by simp)
  refine ⟨Q, (h x).trans (Subtype.ext he), (h y).trans (Subtype.ext ?_)⟩
  change A y.val = x.val
  rw [← he]
  exact Submodule.reflection_reflection _ _

private lemma symmLaw : MeasurePreserving Prod.swap law law := by
  refine ⟨measurable_swap, ?_⟩
  ext s hs
  rw [Measure.map_apply measurable_swap hs, law,
    Measure.map_apply cm (measurable_swap hs), Measure.map_apply cm hs,
    Measure.prod_apply_symm (cm (measurable_swap hs)), Measure.prod_apply_symm (cm hs)]
  refine lintegral_congr fun x => ?_
  obtain ⟨R,h₁,h₂⟩ := exchange pole (includePoint pole x)
  have hr := ((haar 3).choose_spec.2.2.2.2.2.1 R).2
  have hpre : MeasurableSet ((fun Q : G => (Q,x)) ⁻¹' (pair ⁻¹' s)) := (cm hs).preimage (measurable_id.prodMk measurable_const)
  change ρ _ = ρ _
  have hr' : MeasurePreserving (fun Q => Q * R) ρ ρ := hr
  rw [← hr'.measure_preimage hpre.nullMeasurableSet]
  congr 1
  ext Q
  simp only [mem_preimage, pair, base, point, act_mul, h₁, h₂, Prod.swap]

private lemma pp : MeasurePreserving pair ν law := ⟨cm,rfl⟩

theorem pairs : Expected.pairs := by
  refine ⟨law, (Measure.isProbabilityMeasure_map_iff cm.aemeasurable).mpr inferInstance, formula, ?_, symmLaw⟩
  intro A
  obtain ⟨R,h⟩ := matrixOf A
  have hl := ((haar 3).choose_spec.2.2.2.2.2.1 R).1
  have he : MeasurePreserving (Prod.map (fun Q => R * Q) id) ν ν :=
    hl.prod (MeasurePreserving.id _)
  let T := Prod.map (turn A) (turn A)
  have ht : Continuous (turn A) := (A.continuous.comp continuous_subtype_val).subtype_mk _
  have hm : Measurable T := ht.measurable.prodMap ht.measurable
  refine ⟨hm, ?_⟩
  change law.map T = law
  rw [law, Measure.map_map hm cm]
  convert (pp.comp he).map_eq using 2
  · funext p
    rcases p with ⟨Q,x⟩
    simp only [Function.comp_apply, pair, base, point, T, Prod.map_apply, id_eq, act_mul, h]
  · rfl

private lemma first : MeasurePreserving Prod.fst law sphereAreaProb := by
  refine ⟨measurable_fst, ?_⟩
  rw [law, Measure.map_map measurable_fst cm]
  exact (bp.comp measurePreserving_fst).map_eq

private lemma second : MeasurePreserving Prod.snd law sphereAreaProb :=
  first.comp symmLaw

private lemma pt : MeasurePreserving point ν sphereAreaProb := second.comp pp

private lemma avgBase (f : S → ℂ) (Q : G) :
    average f (base Q) = ∫ x, f (point (Q,x)) ∂arc pole := by
  obtain ⟨B,hb,he,h⟩ := transport (rotation Q) pole
  change average f (turn (rotation Q) pole) = _
  unfold average
  rw [← hb.integral_comp he]
  simp_rw [h]
  rfl

private lemma avgMeas (f : H) : Measurable (average f) := by
  apply (cb.measurable.measurable_comp_iff_of_surjective bs).mp
  simp only [Function.comp_def, avgBase]
  exact ((Lp.stronglyMeasurable f).comp_measurable cp.measurable).integral_prod_right'.measurable

private lemma avgCont (f : S → ℂ) (hf : Continuous f) : Continuous (average f) := by
  apply (cb.isClosedMap.isQuotientMap cb bs).continuous_iff.mpr
  simp only [Function.comp_def, avgBase]
  simpa using continuous_parametric_integral_of_continuous (μ := arc pole)
    (f := fun Q x => f (point (Q,x))) (hf.comp cp) isCompact_univ

private lemma avgLp (f : H) : MemLp (average f) 2 sphereAreaProb := by
  have hm : AEStronglyMeasurable (average f) sphereAreaProb := (avgMeas f).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  apply (bp.integrable_comp ((hm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable)).mp
  have hp := (Lp.memLp f).comp_measurePreserving pt
  have hs := hp.norm.integrable_sq
  refine hs.integral_prod_left.mono' (((hm.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable).comp_measurePreserving bp) ?_
  filter_upwards [hs.prod_right_ae, (hp.integrable (by norm_num)).prod_right_ae] with Q hq hi
  simp only [Function.comp_apply, avgBase, Real.norm_eq_abs, abs_pow, abs_norm]
  have hi' := norm_integral_le_integral_norm (μ := arc pole) (fun x => f (point (Q,x)))
  exact (pow_le_pow_left₀ (norm_nonneg _) hi' 2).trans
    ((convexOn_pow 2).map_integral_le (by fun_prop) isClosed_Ici
      (Eventually.of_forall fun x => norm_nonneg _) hi.norm hq)

private abbrev K := Lp ℂ 2 law
private def left : H →ₗᵢ[ℂ] K := Lp.compMeasurePreservingₗᵢ ℂ Prod.fst first
private def right : H →ₗᵢ[ℂ] K := Lp.compMeasurePreservingₗᵢ ℂ Prod.snd second
private def F : H →L[ℂ] H :=
  (ContinuousLinearMap.adjoint left.toContinuousLinearMap).comp right.toContinuousLinearMap

private def kernel (g f : H) (p : S × S) := inner ℂ (g p.1) (f p.2)
private lemma kernelAE (g f : H) :
    (fun x => inner ℂ (left g x) (right f x)) =ᵐ[law] kernel g f := by
  filter_upwards [Lp.coeFn_compMeasurePreserving g first,
    Lp.coeFn_compMeasurePreserving f second] with x hx hy
  exact congrArg₂ (inner ℂ) hx hy

private lemma dual (g f : H) :
    inner ℂ g (F f) = ∫ p, kernel g f p ∂law := by
  unfold F
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, L2.inner_def]
  exact integral_congr_ae (kernelAE g f)

private lemma symmetric (g f : H) : inner ℂ (F g) f = inner ℂ g (F f) := by
  rw [dual, ← symmLaw.integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
  unfold F
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving g second,
    Lp.coeFn_compMeasurePreserving f first] with x hx hy
  exact congrArg₂ (inner ℂ) hx hy

private lemma actual (f : H) : ⇑(F f) =ᵐ[sphereAreaProb] average f := by
  suffices h : F f = (avgLp f).toLp _ by
    rw [h]
    exact (avgLp f).coeFn_toLp
  apply ext_inner_left ℂ
  intro g
  have hk : Integrable (kernel g f) law :=
    (L2.integrable_inner (𝕜 := ℂ) (left g) (right f)).congr (kernelAE g f)
  have ht : Integrable (kernel g f ∘ pair) ν :=
    (pp.integrable_comp hk.aestronglyMeasurable).mpr hk
  rw [dual, law, integral_map cm.aemeasurable hk.aestronglyMeasurable, L2.inner_def]
  trans ∫ z, inner ℂ (g z) (average f z) ∂sphereAreaProb
  · have hm : Measurable (fun z => inner ℂ (g z) (average f z)) :=
      (show Continuous (fun p : ℂ × ℂ => inner ℂ p.1 p.2) from
        continuous_fst.inner continuous_snd).measurable.comp
          ((Lp.stronglyMeasurable g).measurable.prodMk (avgMeas f))
    have hmap := integral_map bp.measurable.aemeasurable (hm.aestronglyMeasurable (μ := ρ.map base))
    rw [bp.map_eq] at hmap
    rw [hmap]
    refine (integral_prod _ ht).trans ?_
    apply integral_congr_ae
    filter_upwards [((Lp.memLp f).comp_measurePreserving pt |>.integrable
      (by norm_num)).prod_right_ae] with Q hQ
    rw [avgBase]
    exact integral_inner hQ (g (base Q))
  · apply integral_congr_ae
    filter_upwards [(avgLp f).coeFn_toLp] with z hz
    rw [hz]

private lemma fiberInt (f : H) :
    ∀ᵐ z ∂sphereAreaProb, Integrable (fun x => f (includePoint z x)) (arc z) := by
  let P := fun z => Integrable (fun x => f (includePoint z x)) (arc z)
  have e (Q : G) : P (base Q) ↔ Integrable (fun x => f (point (Q,x))) (arc pole) := by
    obtain ⟨B,hb,he,h⟩ := transport (rotation Q) pole
    change P (turn (rotation Q) pole) ↔ _
    unfold P
    rw [← hb.integrable_comp_emb he]
    simp only [Function.comp_def, h]
    rfl
  have hm : MeasurableSet {z | P z} := by
    apply (cb.measurable.measurableSet_preimage_iff_of_surjective bs).mp
    rw [show base ⁻¹' {z | P z} = {Q | Integrable (fun x => f (point (Q,x))) (arc pole)}
      from Set.ext e]
    exact measurableSet_integrable (f := fun Q x => f (point (Q,x)))
      ((Lp.stronglyMeasurable f).comp_measurable cp.measurable)
  change ∀ᵐ z ∂sphereAreaProb, P z
  rw [← bp.map_eq, ae_map_iff bp.measurable.aemeasurable hm]
  simp_rw [e]
  exact ((Lp.memLp f).comp_measurePreserving pt |>.integrable (by norm_num)).prod_right_ae

private lemma fibers_congr {f g : S → ℂ} (h : f =ᵐ[sphereAreaProb] g) :
    ∀ᵐ z ∂sphereAreaProb, (fun x => f (includePoint z x)) =ᵐ[arc z]
      (fun x => g (includePoint z x)) := by
  let t := {z | ¬ f z = g z}
  let u := toMeasurable sphereAreaProb t
  have hu : MeasurableSet u := measurableSet_toMeasurable _ _
  have hz : sphereAreaProb u = 0 := (measure_toMeasurable t).trans (ae_iff.mp h)
  let s : Set (S × S) := Prod.snd ⁻¹' u
  have hs : MeasurableSet s := measurable_snd hu
  have he : law s = 0 := (second.measure_preimage hu.nullMeasurableSet).trans hz
  rw [formula s hs] at he
  have hm : Measurable (slice s) := by
    apply (cb.measurable.measurable_comp_iff_of_surjective bs).mp
    simp only [Function.comp_def, slices]
    exact measurable_measure_prodMk_left (cm hs)
  filter_upwards [(lintegral_eq_zero_iff hm).mp he] with z hz
  apply ae_iff.mpr
  exact measure_mono_null (fun x hx => subset_toMeasurable sphereAreaProb t hx) hz

theorem operator : Expected.operator := by
  refine ⟨F, ?_, symmetric, ?_, avgCont⟩
  · unfold F
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) left.norm_toContinuousLinearMap_le).trans
      right.norm_toContinuousLinearMap_le
  · intro f hf
    have he := fibers_congr hf.coeFn_toLp
    constructor
    · filter_upwards [he, fiberInt (hf.toLp f)] with z hz hi
      exact hi.congr hz
    · refine (actual (hf.toLp f)).trans ?_
      filter_upwards [he] with z hz
      exact integral_congr_ae hz

end JointExpansions.AN16.Funk
