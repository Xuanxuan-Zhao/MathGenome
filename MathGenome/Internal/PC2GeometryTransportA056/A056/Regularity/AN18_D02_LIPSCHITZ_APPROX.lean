import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D02_LIPSCHITZ_APPROX
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_DENSITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltAlgebra
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C01_FIVE_BALLS
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.PlaneCompact
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GoodTiltGraph
noncomputable section
open MeasureTheory Metric Set Function
open scoped ENNReal NNReal InnerProductSpace
namespace A056.Varifold
open VarifoldTheory
variable {N m : ℕ} {P : G N m} {V : Varifold (ball (0 : E N) 1) m}
  {F : ↥(ball (0 : E N) 1) → E N} {e t : ℝ}

set_option maxHeartbeats 800000
private def K (m : ℕ) (t : ℝ) :=
  (ω m + min (ENNReal.ofReal t) (ω m / 2)) * ENNReal.ofReal 5 ^ m * (ENNReal.ofReal t)⁻¹

private lemma badMass (ht : 0 < t)
    (hu : ∀ x ∈ ball (0 : E N) (1/4), ∀ s : ℝ, 0 < s → s < 1/2 →
        V.ballMass x s ≤ (ω m + min (ENNReal.ofReal t) (ω m / 2)) * ENNReal.ofReal s ^ m) :
    V.ambientWeight ((V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t) ≤
      K m t * V.tilt P 0 1 := by
  let A := (V.relativeSupport ∩ ball 0 (1/128)) \ V.goodTiltSet P t
  have hr : ∀ x ∈ A, ∃ r : ℝ, 0 < r ∧ r < 1/16 ∧ ENNReal.ofReal t < V.tilt P x r := by
    intro x hx
    by_contra! h
    exact hx.2 ⟨hx.1,h⟩
  choose! r hr using hr
  obtain ⟨u,hu',hc,hd,hcov⟩ := fiveBalls A id r (1/16) (fun x hx => (hr x hx).1)
    (fun x hx => (hr x hx).2.1.le)
  have : Countable u := hc.to_subtype
  have hsub : A ⊆ ⋃ i : u, ball i.val (5*r i.val) := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcov (mem_iUnion₂.mpr
      ⟨x,hx,mem_ball_self (hr x hx).1⟩))
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,hxy⟩
  let B := GrassmannBundle (ball (0 : E N) 1) m
  let D (i : u) := {z : B | z.1.val ∈ ball i.val (r i.val)}
  let g (z : B) := ENNReal.ofReal (projectionGapSq z.2 P)
  have hsum : (∑' i : u, ∫⁻ z in D i, g z ∂V.val) ≤ V.tilt P 0 1 := by
    have hmeas : ∀ i, MeasurableSet (D i) := fun i =>
      (measurable_subtype_coe.comp measurable_fst) measurableSet_ball
    have hdis : Pairwise (fun i j => Disjoint (D i) (D j)) := by
      intro i j hij
      exact disjoint_left.mpr fun z hz hz' => disjoint_left.mp
        (hd i.property j.property (fun h => hij (Subtype.ext h))) hz hz'
    rw [← lintegral_iUnion hmeas hdis g, tilt, ENNReal.ofReal_one, one_pow, div_one]
    exact lintegral_mono_set (fun z _ => z.1.property)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans
    (le_trans ?_ (mul_le_mul_right hsum (K m t))))
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  have hi := hu' i.property
  obtain ⟨hp,hb,hv⟩ := hr _ hi
  refine (hu _ (ball_subset_ball (by norm_num : (1:ℝ)/128 ≤ 1/4) hi.1.2)
    _ (by positivity) (by linarith)).trans ?_
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), mul_pow, K, mul_assoc _ _ (∫⁻ z in D i, g z ∂V.val),
    ← mul_assoc]
  apply mul_le_mul_right
  rw [mul_comm (ENNReal.ofReal t)⁻¹, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr ht).ne') (.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact (ENNReal.le_div_iff_mul_le (.inl (pow_ne_zero m (ENNReal.ofReal_pos.mpr hp).ne'))
    (.inl (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))).mp hv.le


private lemma gapJac (S P : G N m) :
    1 ≤ ENNReal.ofReal (columnJacobian (P.val.comp (planeSubspace S).subtypeL)) +
      ENNReal.ofReal (projectionGapSq S P) := by
  let D := S.val.toLinearMap - P.val.toLinearMap
  have he : LinearMap.trace ℝ (E N) (D.adjoint ∘ₗ D) = projectionGapSq S P := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin N) ℝ)]
    unfold projectionGapSq
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    rfl
  have h := (tiltAlgebra S P).2.2.2.2.2
  change 1 - columnJacobian (P.val.comp (planeSubspace S).subtypeL) ≤
    LinearMap.trace ℝ (E N) (D.adjoint ∘ₗ D) / 2 at h
  rw [he] at h
  have hp : 0 ≤ projectionGapSq S P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact (show (1 : ℝ≥0∞) = ENNReal.ofReal 1 from ENNReal.ofReal_one.symm).le.trans
    ((ENNReal.ofReal_le_ofReal (by linarith :
      1 ≤ columnJacobian (P.val.comp (planeSubspace S).subtypeL) + projectionGapSq S P)).trans
        ENNReal.ofReal_add_le)

private lemma projectionMass {S : Set (E N)} (hm : 1 ≤ m) (hn : m ≤ N)
    (hs : MeasurableSet S) (hr : CountablyRectifiable m S) (hfin : H m S < ∞)
    (hinj : InjOn P.val S) (himg : MeasurableSet (P.val '' S))
    {M : Set (E N)} {T : E N → G N m}
    (hmr : CountablyRectifiable m M) (ht : HasChartTangents M T)
    (ha : ∀ᵐ x ∂(H m).restrict S, x ∈ M) :
    H m S ≤ H m (P.val '' S) +
      ∫⁻ x in S, ENNReal.ofReal (projectionGapSq (T x) P) ∂H m := by
  classical
  have : IsFiniteMeasure ((H m).restrict S) := by
    constructor
    simpa using hfin
  have hl : LocallyLipschitzOn univ P.val := P.val.lipschitzWith.locallyLipschitz.locallyLipschitzOn
  obtain ⟨R,D,hR,hD,hder,hchart⟩ := ChartDifferential.chartDifferential hm hn
    hs.nullMeasurableSet hr inferInstance isOpen_univ (subset_univ _) hl
  have ht' : HasChartTangents S R := by
    refine ⟨fun _ => S, by rw [iUnion_const, sdiff_self, measure_empty], fun _ => ⟨Subset.rfl,hfin,?_⟩⟩
    apply measure_mono_null (t := {x | ¬ (x ∈ S → HasApproxTangent S x (R x))}) (fun x hx h => hx.2 (h hx.1))
    rw [← ae_iff]
    filter_upwards [(ae_restrict_iff' hs).mp hder] with x hx
    exact fun h => (hx h).1
  have hc := chartTangentCompatibility hm hn hr hmr ht' ht
  obtain ⟨hj,he⟩ := SurfaceArea.area hm hn hn hs.nullMeasurableSet hr inferInstance
    isOpen_univ (subset_univ _) hl (T := R) (D := D) hchart
  have hjle : (∫⁻ x in S, SurfaceAreaSpec.jac R D x ∂H m) ≤ H m (P.val '' S) := by
    have eq := (he (g := fun _ => 1) aemeasurable_const).2
    simp only [one_mul] at eq
    rw [eq, ← lintegral_indicator_one himg]
    apply lintegral_mono
    intro y
    apply iSup_le
    intro s
    by_cases hy : y ∈ P.val '' S
    · have hu : (s : Set (fiber S P.val y)).Subsingleton := fun x _ z _ =>
        Subtype.ext (hinj x.property.1 z.property.1 (x.property.2.trans z.property.2.symm))
      have hcard := Finset.card_le_one.mpr (show ∀ x ∈ s, ∀ z ∈ s, x = z from
        fun _ hx _ hz => hu hx hz)
      simp only [indicator_of_mem hy, Finset.sum_const, nsmul_one]
      change (s.card : ℝ≥0∞) ≤ 1
      exact_mod_cast hcard
    · have hem : s = ∅ := Finset.eq_empty_of_forall_notMem fun x _ =>
        hy ⟨x.val,x.property.1,x.property.2⟩
      simp [hem]
  refine le_trans ?_ (add_le_add hjle le_rfl)
  rw [← lintegral_add_left' hj, ← setLIntegral_one]
  apply lintegral_mono_ae
  filter_upwards [hder,ha,ae_restrict_mem hs,ae_restrict_of_ae hc] with x hx hm' hs' hcompat
  have hdx := hx.2.2.2 P.val.differentiableAt
  rw [P.val.hasFDerivAt.fderiv] at hdx
  have hsub : (R x).val.comp (planeSubspace (R x)).subtypeL =
      (planeSubspace (R x)).subtypeL := by
    apply ContinuousLinearMap.ext
    intro z
    rw [ContinuousLinearMap.comp_apply, plane_projection (R x)]
    exact congrArg Subtype.val ((planeSubspace (R x)).orthogonalProjectionOnto_mem_subspace_eq_self z)
  dsimp only [SurfaceAreaSpec.jac]
  rw [hdx, ContinuousLinearMap.comp_assoc, hsub, ← hcompat ⟨hs',hm'⟩]
  exact gapJac _ _


private def volDisk (m : ℕ) := ω m * ENNReal.ofReal (1/128) ^ m

private lemma diskMass (P : G N m) : H m (planeDisk P (1/128)) = volDisk m := by
  obtain ⟨b⟩ := plane_frame P
  let L := b.repr.symm
  have he : planeDisk P (1/128) = L '' ball 0 (1/128) := by
    ext z
    constructor
    · intro hz
      refine ⟨L.symm z, ?_, L.apply_symm_apply z⟩
      simpa [mem_ball, dist_zero_right] using (show ‖z‖ < 1/128 by
        simpa [planeDisk, mem_ball] using hz)
    · rintro ⟨x,hx,rfl⟩
      simpa [planeDisk, mem_ball] using hx
  rw [he, H, Measure.smul_apply, L.isometry.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  change H m (ball (0 : E m) (1/128)) = _
  rw [H_eq_lebesgueVolume, lebesgueVolume_ball _ (by norm_num)]
  rfl

private lemma graphMass {S : Set (E N)} {l : ℝ} (hl : l < 1)
    {f : planeSubspace P → ↥(planeSubspace P)ᗮ}
    (hf : LipschitzWith l.toNNReal f) (hs : MeasurableSet S)
    (hg : S ⊆ (fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128)) :
    InjOn P.val S ∧ MeasurableSet (P.val '' S) ∧ H m (P.val '' S) ≤ volDisk m ∧
    ∀ d : ℝ≥0∞, volDisk m ≤ H m (P.val '' S) + d →
      H m (((fun z : planeSubspace P => (z : E N) + (f z : E N)) '' planeDisk P (1/128)) \ S)
        ≤ 2 ^ m * d := by
  let g := fun z : planeSubspace P => (z : E N) + (f z : E N)
  let D := planeDisk P (1/128)
  let A := D ∩ g ⁻¹' S
  have hg' : LipschitzWith 2 g := by
    have h1 : LipschitzWith 1 (fun z : planeSubspace P => (z : E N)) :=
      isometry_subtype_coe.lipschitzWith
    have h2 : LipschitzWith 1 (fun z : planeSubspace P => (f z : E N)) :=
      isometry_subtype_coe.lipschitzWith.comp (hf.weaken (show l.toNNReal ≤ 1 by
        rw [← Real.toNNReal_one]; exact Real.toNNReal_mono hl.le)) |>.weaken (by simp)
    exact (h1.add h2).weaken (by norm_num)
  have hp (z : planeSubspace P) : P.val (g z) = z := by
    rw [plane_projection, Submodule.starProjection_apply]
    simp only [g, map_add, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
      Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal (f z).property, add_zero]
  have hi : InjOn P.val S := by
    intro x hx y hy he
    obtain ⟨z,_,rfl⟩ := hg hx
    obtain ⟨w,_,rfl⟩ := hg hy
    exact congrArg g (Subtype.ext ((hp z).symm.trans (he.trans (hp w))))
  have ha : MeasurableSet A := measurableSet_ball.inter (hg'.continuous.measurable hs)
  have he : P.val '' S = (Subtype.val : planeSubspace P → E N) '' A := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hg hx
      exact ⟨z,⟨hz,hx⟩,(hp z).symm⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨g z,hz.2,hp z⟩
  have hm : H m (P.val '' S) = H m A := by
    rw [he,H,H,Measure.smul_apply,Measure.smul_apply,
      isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg m))]
  have hle : H m A ≤ volDisk m := (measure_mono inter_subset_left).trans_eq (diskMass P)
  refine ⟨hi,hs.image_of_continuousOn_injOn P.val.continuous.continuousOn hi,hm.le.trans hle,?_⟩
  intro d hd
  rw [hm, ← diskMass P, ← measure_inter_add_sdiff _ ha, inter_eq_self_of_subset_right
    (show A ⊆ planeDisk P (1/128) from inter_subset_left)] at hd
  have hfin : volDisk m ≠ ∞ := ENNReal.mul_ne_top (ω_lt_top m).ne
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hdiff := (ENNReal.add_le_add_iff_left (hle.trans_lt hfin.lt_top).ne).mp hd
  have hsub : (g '' D) \ S ⊆ g '' (D \ A) := by
    rintro y ⟨⟨z,hz,rfl⟩,hy⟩
    exact ⟨z,⟨hz,fun h => hy h.2⟩,rfl⟩
  refine (measure_mono hsub).trans ((H_image_le_lipschitz hg'.lipschitzOnWith
    (Nat.cast_nonneg m)).trans ?_)
  rw [ENNReal.rpow_natCast]
  simpa [D] using mul_le_mul_right hdiff ((2 : ℝ≥0∞)^m)


private lemma lower (h : V.UnitScale P F e) :
    volDisk m ≤ V.ballMass 0 (1/128) + volDisk m * V.curvatureBound F := by
  let b := (V.curvatureBound F).toReal
  have hf := h.2.2.2.2.2.1
  obtain ⟨x,hx,h0⟩ := h.2.2.2.2.1
  obtain ⟨hi,ν,hν,hF⟩ := hf.1
  let lam : LocalVectorMeasure (ball (0 : E N) 1) (E N) :=
    ⟨fun W => -ν.val W, fun W => by simpa [VectorMeasure.variation_neg] using ν.property.1 W,
      fun W Z hw => by rw [VectorMeasure.restrict_neg, ν.property.2 W Z hw]⟩
  have hn : V.HasNegativeFirstVariation lam := by
    intro X W hs
    simp [lam, VectorMeasure.integral_neg_vectorMeasure,hν X W hs]
  have hr : CurvatureSpec.localRepresentation V x.val (1/128) lam F := by
    intro W s hs _ hw
    simp [lam,hF W s hs,inter_eq_left.mpr hw]
  have hb : ∀ᵐ z ∂V.weight, ‖F z‖ ≤ b := by
    filter_upwards [enorm_ae_le_eLpNormEssSup F V.weight] with z hz
    rw [← eLpNorm_exponent_top hi.aestronglyMeasurable] at hz
    simpa [b, curvatureBound] using ENNReal.toReal_mono hf.2.ne hz
  have hm := ballMass_lower_of_integral V h.1 h.2.2.2.1 x hx (1/128) b (by norm_num)
    (by rw [h0]; exact ball_subset_ball (by norm_num)) lam hn F hr hi.aestronglyMeasurable.restrict
    (ae_restrict_of_ae hb)
  rw [h0,mul_assoc] at hm
  have he : 1 ≤ ENNReal.ofReal (Real.exp (-(b * (1/128)))) + V.curvatureBound F := by
    have hb' : 0 ≤ b := ENNReal.toReal_nonneg
    have ha : 1 ≤ Real.exp (-(b * (1/128))) + b := by linarith [Real.add_one_le_exp (-(b*(1/128)))]
    have he := (ENNReal.ofReal_le_ofReal ha).trans ENNReal.ofReal_add_le
    rwa [ENNReal.ofReal_one, show ENNReal.ofReal b = _ from ENNReal.ofReal_toReal hf.2.ne] at he
  have hc := mul_le_mul_left he (volDisk m)
  rw [one_mul,add_mul,mul_comm (V.curvatureBound F)] at hc
  exact hc.trans (add_le_add hm le_rfl)

private lemma goodMass (h : V.UnitScale P F e)
    (hs : MeasurableSet (V.goodTiltSet P t))
    (hu : V.ambientWeight.restrict (ball 0 (1/128)) =
        (H m).restrict (V.relativeSupport ∩ ball 0 (1/128)))
    (hinj : InjOn P.val (V.goodTiltSet P t))
    (himg : MeasurableSet (P.val '' V.goodTiltSet P t)) :
    H m (V.goodTiltSet P t) ≤ H m (P.val '' V.goodTiltSet P t) + V.tilt P 0 1 := by
  obtain ⟨M,θ,T,hr,_⟩ := h.2.2.2.1
  let S := V.goodTiltSet P t
  have he : V.ambientWeight.restrict S = (H m).restrict S := by
    rw [← Measure.restrict_restrict_of_subset
      (show S ⊆ ball 0 (1/128) from fun _ hx => hx.1.2), hu,
      Measure.restrict_restrict_of_subset (show S ⊆ V.relativeSupport ∩ ball 0 (1/128)
        from fun _ hx => hx.1)]
  have ha : ∀ᵐ x ∂(H m).restrict S, x ∈ M := by
    rw [← he]
    exact ae_restrict_of_ae ((ambient_ac hr).ae_le (ae_restrict_mem₀ hr.1.2.1))
  have hrect : CountablyRectifiable m S := by
    obtain ⟨D,p,hp,hz⟩ := hr.1.2.2.1
    refine ⟨D,p,hp,?_⟩
    have hnull : H m (S \ M) = 0 := by
      rw [ae_iff, Measure.restrict_apply' hs] at ha
      exact (measure_mono_null (t := {x | x ∉ M} ∩ S) (fun _ hx => ⟨hx.2,hx.1⟩) ha)
    exact measure_mono_null (by intro x hx; by_cases hx' : x ∈ M
                                · exact Or.inr ⟨hx',hx.2⟩
                                · exact Or.inl ⟨hx.1,hx'⟩) (measure_union_null hnull hz)
  have hfin : H m S < ∞ := by
    rw [← Measure.restrict_apply_univ, ← he, Measure.restrict_apply_univ]
    exact (measure_mono (show S ⊆ ball 0 1 from fun _ hx =>
      ball_subset_ball (by norm_num : (1:ℝ)/128 ≤ 1) hx.1.2)).trans_lt
        (h.2.2.2.2.2.2.1.trans_lt (ENNReal.add_lt_top.mpr ⟨ω_lt_top _,ENNReal.ofReal_lt_top⟩))
  refine (projectionMass h.1 h.2.1.le hs hrect hfin hinj himg hr.1.2.2.1 hr.1.2.2.2.1 ha).trans
    (add_le_add le_rfl ?_)
  rw [← he,hr.tilt_eq_tangent, ENNReal.ofReal_one,one_pow,div_one,
    show {x : ↥(ball (0 : E N) 1) | x.val ∈ ball 0 1} = univ from
      eq_univ_of_forall fun x => x.property, Measure.restrict_univ]
  refine (setLIntegral_le_lintegral S _).trans_eq ?_
  exact (MeasurableEmbedding.subtype_coe measurableSet_ball).lintegral_map _


theorem lipschitzApprox_conditional (good : GoodTiltGraphSpec.goodTiltGraph) :
    LipschitzApproxSpec.lipschitzApprox := by
  intro N m l hl hl'
  obtain ⟨t,ht,hg⟩ := good (N := N) (m := m) l hl hl'
  let k := K m t
  let L := 1 + k + volDisk m
  let C := k + 2 ^ m * L
  have hk : k ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top
    (ENNReal.add_ne_top.mpr ⟨(ω_lt_top _).ne, (lt_of_le_of_lt (min_le_left _ _)
      ENNReal.ofReal_lt_top).ne⟩) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
      (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr ht).ne')
  have hd : volDisk m ≠ ∞ := ENNReal.mul_ne_top (ω_lt_top m).ne
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have hL : L ≠ ∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,hk⟩,hd⟩
  have hC : C ≠ ∞ := ENNReal.add_ne_top.mpr
    ⟨hk,ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) hL⟩
  refine ⟨t,C.toReal + 1,ht,by positivity,?_⟩
  intro β hβ hβ'
  obtain ⟨e,he,hV⟩ := hg β hβ hβ'
  refine ⟨e,he,?_⟩
  intro P V F hv
  obtain ⟨hu,hθ,hup,hh,hs,f,hf,hb,hz,hsub⟩ := hV P V F hv
  refine ⟨hu,hθ,hh,hs,f,hf,hb,hz,hsub,?_⟩
  let A := V.relativeSupport ∩ ball 0 (1/128)
  let S := V.goodTiltSet P t
  let E₀ := V.tilt P 0 1 + V.curvatureBound F
  have ht₀ : V.tilt P 0 1 ≤ E₀ := le_self_add
  have hf₀ : V.curvatureBound F ≤ E₀ := le_add_self
  have hbad : H m (A \ S) ≤ k * E₀ := by
    have h1 := badMass (P := P) ht hup
    have heq : V.ambientWeight (A \ S) = H m (A \ S) := by
      rw [← Measure.restrict_apply_univ, ← Measure.restrict_restrict_of_subset
        (show A \ S ⊆ ball 0 (1/128) from fun _ hx => hx.1.2),hu,
        Measure.restrict_restrict_of_subset (show A \ S ⊆ A from sdiff_subset),Measure.restrict_apply_univ]
    rw [← heq]
    exact h1.trans (mul_le_mul_right ht₀ _)
  obtain ⟨hi,himg,_,hgraph⟩ := graphMass hl' hf hs hsub
  have hproj := goodMass hv hs hu hi himg
  have heq : V.ballMass 0 (1/128) = H m S + H m (A \ S) := by
    rw [ballMass, ← Measure.restrict_apply_univ,hu,Measure.restrict_apply_univ,
      ← measure_inter_add_sdiff _ hs,inter_eq_self_of_subset_right
        (show S ⊆ A from fun _ hx => hx.1)]
  have hmiss : volDisk m ≤ H m (P.val '' S) + L * E₀ := by
    refine (lower hv).trans ?_
    rw [heq,show L = 1 + k + volDisk m from rfl,add_mul,add_mul,one_mul,
      ← add_assoc,← add_assoc]
    exact add_le_add (add_le_add (hproj.trans (add_le_add le_rfl ht₀)) hbad)
      (mul_le_mul_right hf₀ _)
  refine (add_le_add hbad (hgraph _ hmiss)).trans ?_
  have hc : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg zero_le_one, ENNReal.ofReal_toReal hC]
    exact le_self_add
  rw [← mul_assoc,← add_mul]
  exact mul_le_mul_left hc _

end A056.Varifold

theorem _root_.«A056».«Varifold».«lipschitzApprox» : _root_.«A056».«Varifold».«LipschitzApproxSpec».«lipschitzApprox» :=
  @_root_.«A056».«Varifold».«lipschitzApprox_conditional» (@_root_.«A056».«Varifold».«goodTiltGraph»)
