import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.ProjectedMultiplicity
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.TiltAlgebra
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.SurfaceArea
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
import Batteries.Tactic.OpenPrivate
import Mathlib.Topology.UrysohnsLemma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal CompactlySupported RealInnerProductSpace
namespace A056.Projected
open private A056.GrassmannPush.col_cont A056.GrassmannPush.factor from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.GrassmannPush
variable {N m : ℕ} {U : Set (E N)} (P : G N m) (e : E m ≃ₗᵢ[ℝ] planeSubspace P)

lemma base_apply (x : E N) : (e (base P e x) : E N) = P.val x := by
  rw [plane_projection P]
  exact congrArg Subtype.val (e.apply_symm_apply ((planeSubspace P).orthogonalProjectionOnto x))

lemma base_left (x : E m) : base P e (e x) = x := by
  apply e.injective
  apply Subtype.ext
  rw [base_apply, plane_projection P]
  exact Submodule.starProjection_eq_self_iff.mpr (e x).property

lemma normal_zero (x : E m) : perpProj P (e x) = 0 := by
  change (e x : E N) - P.val (e x) = 0
  rw [← base_apply P e, base_left, sub_self]

lemma compact_cylinder {K : Set (E m)} (hk : IsCompact K) (h : ℝ) :
    IsCompact (closure (cylinder P e K h)) := by
  have hc := (hk.prod (isCompact_closedBall (0 : E N) h)).image
    (show Continuous (fun z : E m × E N => (e z.1 : E N) + z.2) from
      (continuous_subtype_val.comp (e.continuous.comp continuous_fst)).add continuous_snd)
  apply hc.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hc.isClosed
  intro x hx
  refine ⟨(base P e x, perpProj P x), ⟨hx.1, ?_⟩, ?_⟩
  · simpa [mem_closedBall] using hx.2.le
  · change (e (base P e x) : E N) + (x - P.val x) = x
    rw [base_apply, add_sub_cancel]

lemma jac_self : planeJacobian P.val P = 1 := by
  have he : P.val.comp (planeSubspace P).subtypeL = (planeSubspace P).subtypeL := by
    ext1 x
    change P.val x = (x : E N)
    rw [plane_projection P]
    exact Submodule.starProjection_eq_self_iff.mpr x.property
  rw [planeJacobian, he, GramVolumes.column_eq]
  exact LinearMap.normDet_subtype _

lemma jac_cont : Continuous (planeJacobian P.val : G N m → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro S
  let D := planeSubspace S
  let f := fun Q : G N m => Q.val.comp D.subtypeL
  have hf : Continuous f := continuous_subtype_val.clm_comp continuous_const
  have h1 : columnJacobian (f S) = 1 := jac_self S
  have hn := ((A056.GrassmannPush.col_cont).comp hf).continuousAt (x := S) |>.eventually_ne
    (by rw [h1]; norm_num : columnJacobian (f S) ≠ 0)
  apply (((A056.GrassmannPush.col_cont).comp (continuous_const.clm_comp hf :
      Continuous (fun Q => P.val.comp (f Q)))).continuousAt.div
    ((A056.GrassmannPush.col_cont).comp hf).continuousAt (by change columnJacobian (f S) ≠ 0; rw [h1]; norm_num)).congr
  filter_upwards [hn] with Q hQ
  exact (div_eq_iff hQ).mpr (A056.GrassmannPush.factor (f Q) P.val Q S.property.2 fun x => ⟨_,rfl⟩)

lemma jac_base (S : G N m) :
    columnJacobian ((base P e).comp (planeSubspace S).subtypeL) = planeJacobian P.val S := by
  let i := (planeSubspace P).subtypeₗᵢ.comp e.toLinearIsometry
  let f := (base P e).comp (planeSubspace S).subtypeL
  have he : (P.val.comp (planeSubspace S).subtypeL).toLinearMap = i.toLinearMap.comp f.toLinearMap :=
    LinearMap.ext fun x => (base_apply P e x).symm
  rw [planeJacobian, GramVolumes.column_eq, GramVolumes.column_eq, he,
    LinearMap.normDet_comp_of_finrank_eq _ _ (by simp [E, show Module.finrank ℝ (planeSubspace S) = m from S.property.2]),
    i.normDet_eq_one, one_mul]

lemma integer_sum {ι : Type} (a : ι → ℝ≥0∞) (ha : ∀ i, ∃ n : ℕ, a i = n)
    (hf : (⨆ s : Finset ι, ∑ i ∈ s, a i) < ∞) :
    ∃ n : ℕ, (⨆ s : Finset ι, ∑ i ∈ s, a i) = n := by
  choose k hk using ha
  let b := fun s : Finset ι => ∑ i ∈ s, k i
  have he (s : Finset ι) : ∑ i ∈ s, a i = (b s : ℝ≥0∞) := by simp [hk,b]
  have hb : BddAbove (range b) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (⨆ s : Finset ι, ∑ i ∈ s, a i).toReal
    refine ⟨n, ?_⟩
    rintro _ ⟨s,rfl⟩
    have hl : (b s : ℝ≥0∞) ≤ ⨆ t : Finset ι, ∑ i ∈ t, a i := by
      rw [← he]; exact le_iSup (fun t : Finset ι => ∑ i ∈ t, a i) s
    have := (ENNReal.toReal_mono hf.ne hl).trans hn.le
    rw [ENNReal.toReal_natCast] at this
    exact_mod_cast this
  refine ⟨sSup (range b), le_antisymm (iSup_le fun s => ?_) ?_⟩
  · rw [he]
    exact_mod_cast (le_csSup hb (mem_range_self s) : b s ≤ sSup (range b))
  · obtain ⟨s,hs⟩ := Nat.sSup_mem (range_nonempty b) hb
    rw [← hs, ← he]
    exact le_iSup (fun t : Finset ι => ∑ i ∈ t, a i) s

lemma integer_fibers {S : Set (E N)} {g : E N → ℝ≥0∞}
    (hg : ∀ᵐ x ∂H m, x ∈ S → ∃ n : ℕ, g x = n)
    (hm : AEMeasurable (weightedMultiplicity S (base P e) g) volume)
    (hf : (∫⁻ y, weightedMultiplicity S (base P e) g y) < ∞) :
    ∀ᵐ y ∂volume, ∃ k : ℕ, weightedMultiplicity S (base P e) g y = k := by
  let B := {x | ¬ (x ∈ S → ∃ n : ℕ, g x = n)}
  have hb : H m B = 0 := ae_iff.mp hg
  have hz := SurfaceArea.nullImage (f := base P e)
    (base P e).lipschitzWith.locallyLipschitz.locallyLipschitzOn (subset_univ B) hb
  rw [H_eq_euclideanVolume] at hz
  filter_upwards [ae_lt_top' hm hf.ne, ae_iff.mpr (show volume {y | ¬ y ∉ base P e '' B} = 0 by
    simpa only [not_not,ofPred_mem_eq] using hz)] with y hy hB
  apply integer_sum (fun i : fiber S (base P e) y => g i) _ hy
  intro i
  by_contra hi
  exact hB ⟨i.val,fun h => hi (h i.property.1),i.property.2⟩

set_option maxHeartbeats 800000 in
lemma surface_formula (hm : 1 ≤ m) (hn : m ≤ N) {S M : Set (E N)}
    {T : E N → G N m} (hs : NullMeasurableSet S (H m))
    (hr : CountablyRectifiable m M) (hsub : S ⊆ M) (hf : H m S < ∞)
    (ht : HasChartTangents M T) :
    ∀ {g : E N → ℝ≥0∞}, AEMeasurable g ((H m).restrict S) →
      AEMeasurable (weightedMultiplicity S (base P e) g) volume ∧
      (∫⁻ x in S, g x * ENNReal.ofReal (planeJacobian P.val (T x)) ∂H m) =
        ∫⁻ y, weightedMultiplicity S (base P e) g y := by
  have hr' : CountablyRectifiable m S := by
    obtain ⟨d,f,hl,hz⟩ := hr
    exact ⟨d,f,hl,measure_mono_null (sdiff_subset_sdiff_left hsub) hz⟩
  have hi : IsFiniteMeasure ((H m).restrict S) := ⟨by simpa using hf⟩
  have hl := (base P e).lipschitzWith.locallyLipschitz.locallyLipschitzOn (s := univ)
  obtain ⟨R,D,_,_,ha,hc⟩ := ChartDifferential.chartDifferential hm hn hs hr' inferInstance
    isOpen_univ (subset_univ _) hl
  have ht' : HasChartTangents S R := by
    refine ⟨fun _ : ℕ => S, by rw [iUnion_const,sdiff_self,measure_empty], fun _ => ⟨Subset.rfl,hf,?_⟩⟩
    have hh := (ae_restrict_iff'₀ hs).mp (ha.mono fun x hx => hx.1)
    rw [ae_iff] at hh
    apply measure_mono_null _ hh
    intro x hx h
    exact hx.2 (h hx.1)
  have he := VarifoldTheory.overlap hr' hr ht' ht
  intro g hg
  have hh := (SurfaceArea.area hm hn le_rfl hs hr' inferInstance isOpen_univ
    (subset_univ _) hl (T := R) (D := D) hc).2 hg
  rw [H_eq_euclideanVolume] at hh
  refine ⟨hh.1, Eq.trans ?_ hh.2⟩
  apply lintegral_congr_ae
  filter_upwards [ha,ae_restrict_of_ae he,ae_restrict_mem₀ hs] with x hx hx' hxs
  have hd := hx.2.2.2 (base P e).differentiableAt
  rw [SurfaceAreaSpec.jac, hd, ContinuousLinearMap.fderiv, ← hx' ⟨hxs,hsub hxs⟩, ← jac_base P e]
  have heq : ((base P e).comp (R x).val).comp (planeSubspace (R x)).subtypeL =
      (base P e).comp (planeSubspace (R x)).subtypeL := by
    ext1 y
    change base P e ((R x).val y) = base P e y
    rw [plane_projection (R x), Submodule.starProjection_eq_self_iff.mpr y.property]
  rw [heq]

variable {M : Set (E N)} {θ : U → ℝ} {T : E N → G N m} {W : Varifold U m}
def density (θ : U → ℝ) : E N → ℝ≥0∞ :=
  Function.extend Subtype.val (fun x : U => ENNReal.ofReal (θ x)) 0

lemma density_val (x : U) : density θ x = ENNReal.ofReal (θ x) :=
  Subtype.val_injective.extend_apply _ _ x

lemma surf_map (hw : W.Represents M θ T) :
    (surfaceMeasure U m M).map Subtype.val = (H m).restrict M := by
  rw [surfaceMeasure,map_comap_subtype_coe W.property.1.measurableSet,
    Measure.restrict_restrict W.property.1.measurableSet,inter_eq_self_of_subset_right hw.1.1]

lemma graph (hw : W.Represents M θ T) {F : Bundle N m → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z, F z ∂ambient W) =
      ∫⁻ x in M, density θ x * F (x,T x) ∂H m := by
  have he := MeasurableEmbedding.subtype_coe W.property.1.measurableSet
  rw [ambient, lintegral_map hF (measurable_subtype_coe.prodMap measurable_id), hw.2,
    hw.1.lintegral_graph (φ := fun z => F (Prod.map Subtype.val id z)) (hF.comp (measurable_subtype_coe.prodMap measurable_id)),
    ← surf_map hw, he.lintegral_map]
  exact lintegral_congr fun x => by rw [density_val]; rfl

lemma compact_mass {C : Set (E N)} (hc : IsCompact C) (hu : C ⊆ U) (W : Varifold U m) :
    ambient W (Prod.fst ⁻¹' C) < ∞ := by
  have hi := (GrassmannPush.weight_radon W).2.1
  have hpre : IsCompact ((Subtype.val : U → E N) ⁻¹' C) := by
    rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset]
    · exact hc
    · simpa using hu
  rw [ambient, Measure.map_apply (measurable_subtype_coe.prodMap measurable_id)
    (measurable_fst hc.measurableSet)]
  have hh := hpre.measure_lt_top (μ := W.weight)
  rw [Varifold.weight, Measure.map_apply measurable_fst hpre.measurableSet] at hh
  exact hh

def slab (h : ℝ) : Set (Bundle N m) := {z | ‖perpProj P z.1‖ < h}
def J (z : Bundle N m) := planeJacobian P.val z.2
def w (h : ℝ) := (slab P h).indicator (J P)
lemma slab_meas (h : ℝ) : MeasurableSet (slab P h) :=
  (isOpen_lt ((perpProj P).continuous.comp continuous_fst).norm continuous_const).measurableSet
lemma j_cont : Continuous (J P) := (jac_cont P).comp continuous_snd
lemma j_pos (z : Bundle N m) : 0 ≤ J P z := Real.sqrt_nonneg _
lemma w_meas (h : ℝ) : Measurable (w P h) :=
  (j_cont P).measurable.indicator (slab_meas P h)
lemma w_pos (h : ℝ) (z : Bundle N m) : 0 ≤ w P h z :=
  indicator_nonneg (fun z _ => j_pos P z) z

lemma projected_eq (h : ℝ) (μ : Measure (Bundle N m)) :
    projected P e h μ = (μ.withDensity (fun z => ENNReal.ofReal (w P h z))).map
      (base P e ∘ Prod.fst) := by
  unfold projected
  congr 2
  funext z
  change (slab P h).indicator (fun w => ENNReal.ofReal (J P w)) z = _
  by_cases hz : z ∈ slab P h <;> simp [w,hz]

lemma projected_mass (h : ℝ) (μ : Measure (Bundle N m)) {K : Set (E m)} (hk : MeasurableSet K) :
    projected P e h μ K ≤ μ (Prod.fst ⁻¹' closure (cylinder P e K h)) := by
  rw [projected_eq, Measure.map_apply ((base P e).continuous.measurable.comp measurable_fst) hk,
    withDensity_apply _ ((base P e).continuous.measurable.comp measurable_fst hk),
    ← lintegral_indicator ((base P e).continuous.measurable.comp measurable_fst hk),
    ← lintegral_indicator_one (measurable_fst isClosed_closure.measurableSet)]
  apply lintegral_mono
  intro z
  by_cases hz : z ∈ (base P e ∘ Prod.fst) ⁻¹' K
  · rw [indicator_of_mem hz]
    by_cases hs : z ∈ slab P h
    · have hc : z ∈ Prod.fst ⁻¹' closure (cylinder P e K h) := subset_closure ⟨hz,hs⟩
      rw [indicator_of_mem hc, w, indicator_of_mem hs]
      exact ENNReal.ofReal_le_one.mpr (sub_nonneg.mp (tiltAlgebra z.2 P).2.2.2.2.1)
    · simp [w,hs]
  · simp [hz]

lemma cylinder_meas {K : Set (E m)} (hk : MeasurableSet K) (h : ℝ) :
    MeasurableSet (cylinder P e K h) :=
  ((base P e).continuous.measurable hk).inter
    (isOpen_lt (perpProj P).continuous.norm continuous_const).measurableSet

lemma finite_surface (hw : W.Represents M θ T)
    (hi : ∀ᵐ x ∂surfaceMeasure U m M, ∃ k : ℕ, θ x = (k : ℝ))
    {C : Set (E N)} (hc : MeasurableSet C) (hf : ambient W (Prod.fst ⁻¹' C) < ∞) :
    H m (M ∩ C) < ∞ := by
  have h1 : ∀ᵐ x ∂(H m).restrict M, 1 ≤ density θ x := by
    rw [← surf_map hw, (MeasurableEmbedding.subtype_coe W.property.1.measurableSet).ae_map_iff]
    filter_upwards [hi,hw.1.2.2.2.2.2.2.1] with x hx hp
    obtain ⟨k,hk⟩ := hx
    rw [density_val,hk]
    rw [hk] at hp
    have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hp)
    simpa using ENNReal.ofReal_le_ofReal (show (1 : ℝ) ≤ k by exact_mod_cast hk')
  rw [← lintegral_indicator_one (measurable_fst hc),
    graph hw (measurable_one.indicator (measurable_fst hc))] at hf
  rw [inter_comm, ← Measure.restrict_apply hc, ← lintegral_indicator_one hc]
  apply lt_of_le_of_lt _ hf
  apply lintegral_mono_ae
  filter_upwards [h1] with x hx
  by_cases h : x ∈ C <;> simp [h,hx]

set_option maxHeartbeats 600000 in
lemma projected_apply (hw : W.Represents M θ T) {K B : Set (E m)} (hk : MeasurableSet K)
    (hb : MeasurableSet B) (h : ℝ) :
    (projected P e h (ambient W)).restrict K B =
    ∫⁻ x in M ∩ cylinder P e K h, ((base P e) ⁻¹' B).indicator (density θ) x *
      ENNReal.ofReal (planeJacobian P.val (T x)) ∂H m := by
  have hm : Measurable (base P e ∘ (Prod.fst : Bundle N m → E N)) := (base P e).continuous.measurable.comp measurable_fst
  rw [Measure.restrict_apply hb, projected_eq, Measure.map_apply hm (hb.inter hk),
    withDensity_apply _ (hm (hb.inter hk)), ← lintegral_indicator (hm (hb.inter hk)),
    graph hw ((w_meas P h).ennreal_ofReal.indicator (hm (hb.inter hk))),
    inter_comm M, ← Measure.restrict_restrict (cylinder_meas P e hk h),
    ← lintegral_indicator (cylinder_meas P e hk h)]
  apply lintegral_congr
  intro x
  by_cases h1 : base P e x ∈ B <;> by_cases h2 : base P e x ∈ K <;>
    by_cases h3 : ‖perpProj P x‖ < h <;>
    simp [w,slab,J,cylinder,h1,h2,h3]

lemma fiber_indicator {S : Set (E N)} {g : E N → ℝ≥0∞} (B : Set (E m)) :
    weightedMultiplicity S (base P e) ((base P e ⁻¹' B).indicator g) =
    B.indicator (weightedMultiplicity S (base P e) g) := by
  funext y
  by_cases hy : y ∈ B
  · rw [indicator_of_mem hy, Area.weighted_tsum, Area.weighted_tsum]
    exact tsum_congr fun x => indicator_of_mem (show x.val ∈ base P e ⁻¹' B by change base P e x.val ∈ B; rw [x.property.2]; exact hy) _
  · rw [indicator_of_notMem hy, Area.weighted_tsum]
    rw [← tsum_zero (α := ℝ≥0∞) (β := fiber S (base P e) y)]
    apply tsum_congr
    intro x
    exact indicator_of_notMem (show x.val ∉ base P e ⁻¹' B by change base P e x.val ∉ B; rw [x.property.2]; exact hy) _

set_option maxHeartbeats 800000 in
theorem projectionArea : area := by
  intro N m U hm W M θ T hw hi P e K h hk _ hu
  let C := cylinder P e K h
  have hc := cylinder_meas P e hk.measurableSet h
  have hf := compact_mass (compact_cylinder P e hk h) hu W
  have hs := finite_surface hw hi hc ((measure_mono (preimage_mono subset_closure)).trans_lt hf)
  have hsm := hw.1.2.1.inter hc.nullMeasurableSet
  have hg : AEMeasurable (density θ) ((H m).restrict (M ∩ C)) := by
    refine AEMeasurable.mono_set inter_subset_left ?_
    rw [← surf_map hw, (MeasurableEmbedding.subtype_coe W.property.1.measurableSet).aemeasurable_map_iff]
    exact hw.1.2.2.2.2.2.1.ennreal_ofReal.congr (ae_of_all _ fun x => (density_val x).symm)
  have ha := @surface_formula N m P e hm W.property.2.1 _ _ _ hsm hw.1.2.2.1 inter_subset_left hs hw.1.2.2.2.1
  have hmeas := (ha hg).1
  have he : (projected P e h (ambient W)).restrict K = volume.withDensity (count P e K h M θ) := by
    ext B hb
    rw [projected_apply P e hw hk.measurableSet hb, (ha (hg.indicator ((base P e).continuous.measurable hb))).2,
      fiber_indicator, lintegral_indicator hb, withDensity_apply _ hb]
    rfl
  have hfin : (∫⁻ x, count P e K h M θ x) < ∞ := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← he, Measure.restrict_apply_univ]
    exact (projected_mass P e h _ hk.measurableSet).trans_lt hf
  refine ⟨hmeas,hfin,integer_fibers P e (g := density θ) (S := M ∩ C) ?_ hmeas hfin, he⟩
  apply (ae_restrict_iff'₀ hsm).mp
  apply ae_mono (Measure.restrict_mono inter_subset_left (le_refl ((H m) : Measure (E N))))
  change ∀ᵐ x ∂(H m).restrict M, ∃ n : ℕ, density θ x = n
  rw [← surf_map hw, (MeasurableEmbedding.subtype_coe W.property.1.measurableSet).ae_map_iff]
  filter_upwards [hi] with x hx
  obtain ⟨n,hn⟩ := hx
  exact ⟨n, by simp [density_val,hn]⟩

lemma projected_integral (h : ℝ) (μ : Measure (Bundle N m)) {g : E m → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂projected P e h μ) = ∫ z, g (base P e z.1) * w P h z ∂μ := by
  rw [projected_eq, integral_map ((base P e).continuous.measurable.comp measurable_fst).aemeasurable
    hg.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      (w_meas P h).ennreal_ofReal (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    dsimp only [Function.comp_apply]; rw [ENNReal.toReal_ofReal (w_pos P h z), smul_eq_mul,mul_comm])

variable {D : ℕ → Set (E N)} {V : ∀ i, Varifold (D i) m}
    (hex : ∀ K : Set (E N), IsCompact K → ∀ᶠ i in atTop, K ⊆ D i)

include hex in
lemma eventual_mass {K : Set (Bundle N m)} (hk : IsCompact K) :
    ∀ᶠ i in atTop, ambient (V i) K < ∞ := by
  filter_upwards [hex _ (hk.image continuous_fst)] with i hi
  exact (measure_mono (subset_preimage_image Prod.fst K)).trans_lt
    (compact_mass (hk.image continuous_fst) hi (V i))

include hex in
lemma eventual_integrable (f : C_c(Bundle N m, ℝ)) :
    ∀ᶠ i in atTop, Integrable f (ambient (V i)) := by
  filter_upwards [eventual_mass (V := V) hex f.hasCompactSupport] with i hi
  have : IsFiniteMeasure ((ambient (V i)).restrict (tsupport f)) := ⟨by simpa using hi⟩
  have h := f.continuous.continuousOn.integrableOn_compact
    (μ := (ambient (V i)).restrict (tsupport f)) f.hasCompactSupport
  rw [IntegrableOn, Measure.restrict_restrict f.hasCompactSupport.measurableSet, inter_self] at h
  exact (integrableOn_iff_integrable_of_support_subset (subset_tsupport f)).mp h

def flat (b : ℝ) : Measure (Bundle N m) :=
  ENNReal.ofReal b • volume.map (fun x : E m => ((e x : E N),P))

lemma flat_integral (b : ℝ) (f : C_c(Bundle N m, ℝ)) :
    (∫ z, f z ∂flat P e b) = (ENNReal.ofReal b).toReal *
      ∫ x : E m, f ((e x : E N),P) := by
  rw [flat,integral_smul_measure, integral_map (f := ⇑f) _ f.continuous.aestronglyMeasurable, smul_eq_mul]
  exact ((continuous_subtype_val.comp e.continuous).prodMk continuous_const).measurable.aemeasurable

lemma discrepancy (h : ℝ) (hh : 0 < h) (c : ℝ) (F : Bundle N m → ℝ)
    (z : Bundle N m) :
    |F z - w P h z * c| ≤ |F z - J P z * c| + |J P z * c| * (‖perpProj P z.1‖ / h) := by
  by_cases hz : z ∈ slab P h
  · rw [w,indicator_of_mem hz]
    exact le_add_of_nonneg_right (by positivity)
  · rw [w,indicator_of_notMem hz,zero_mul,sub_zero]
    have ht : 1 ≤ ‖perpProj P z.1‖ / h := (one_le_div hh).mpr (not_lt.mp hz)
    have h1 := abs_add_le (F z - J P z * c) (J P z * c)
    rw [sub_add_cancel] at h1
    exact h1.trans (add_le_add le_rfl (le_mul_of_one_le_right (abs_nonneg _) ht))

lemma integral_error {X : Type} [MeasurableSpace X] {μ : Measure X} {a d r s : X → ℝ}
    (ha : Measurable a) (hd : Measurable d) (hr : Integrable r μ) (hs : Integrable s μ)
    (h1 : ∀ x, |a x| ≤ r x) (h2 : ∀ x, |a x - d x| ≤ s x) :
    |(∫ x, a x ∂μ) - ∫ x, d x ∂μ| ≤ ∫ x, s x ∂μ := by
  have ia := hr.mono' ha.aestronglyMeasurable (ae_of_all _ fun x => by simpa using h1 x)
  have ie := hs.mono' (ha.sub hd).aestronglyMeasurable (ae_of_all _ fun x => by simpa using h2 x)
  have id' : Integrable d μ := by simpa using ia.sub ie
  rw [← integral_sub ia id', ← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono ie.norm hs fun x => by simpa using h2 x)

variable {b : ℝ} (hv : VaguelyConverges atTop (fun i => ambient (V i)) (flat P e b))

def box (K : Set (E m)) (h : ℝ) : Set (Bundle N m) :=
  closure (cylinder P e K (2*h)) ×ˢ univ

lemma compact_box {K : Set (E m)} (hk : IsCompact K) (h : ℝ) :
    IsCompact (box P e K h) := by
  have := plane_compact N m
  exact (compact_cylinder P e hk _).prod isCompact_univ

lemma outside {K : Set (E m)} {h : ℝ} {g : E m → ℝ} (hg : Function.support g ⊆ K)
    {F : Bundle N m → ℝ} (hf : ∀ z, 2*h ≤ ‖perpProj P z.1‖ → F z = 0)
    {z : Bundle N m} (hz : z ∉ box P e K h) : g (base P e z.1) * F z = 0 := by
  by_cases hx : g (base P e z.1) = 0
  · rw [hx, zero_mul]
  have ht : 2*h ≤ ‖perpProj P z.1‖ := le_of_not_gt fun hlt =>
    hz ⟨subset_closure ⟨hg hx,hlt⟩,mem_univ _⟩
  rw [hf _ ht,mul_zero]

include hex hv in
set_option maxHeartbeats 800000 in
lemma uniform_error {K : Set (E m)} (hk : IsCompact K) {h : ℝ} (hh : 0 < h)
    (F : Bundle N m → ℝ) (hF : Continuous F) (hf : ∀ z, 2*h ≤ ‖perpProj P z.1‖ → F z = 0)
    (c : ℝ) (hc : ∀ x : E m, F ((e x : E N),P) = c)
    (C : ℝ) (hC : 0 ≤ C) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ g : E m → ℝ, Measurable g → (∀ x, |g x| ≤ C) → Function.support g ⊆ K →
      |(∫ z, g (base P e z.1) * F z ∂ambient (V i)) -
        (∫ x, g x ∂projected P e h (ambient (V i))) * c| < ε := by
  have := plane_compact N m
  obtain ⟨ρ,hρ,hcomp,_,hb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (compact_box P e hk h) isOpen_univ (subset_univ _)
  let L := fun z : Bundle N m => |F z - J P z * c| + |J P z * c| * (‖perpProj P z.1‖ / h)
  have hL : Continuous L := ((hF.sub ((j_cont P).mul continuous_const)).abs).add
    (((j_cont P).mul continuous_const).abs.mul
      (((perpProj P).continuous.comp continuous_fst).norm.div_const h))
  let r : C_c(Bundle N m, ℝ) := ⟨⟨fun z => ρ z * (C * |F z|),
    ρ.continuous.mul (continuous_const.mul hF.abs)⟩, HasCompactSupport.mul_right (f := ⇑ρ) hcomp (f' := fun z => C * |F z|)⟩
  let s : C_c(Bundle N m, ℝ) := ⟨⟨fun z => ρ z * (C * L z),
    ρ.continuous.mul (continuous_const.mul hL)⟩, HasCompactSupport.mul_right (f := ⇑ρ) hcomp (f' := fun z => C * L z)⟩
  have hz : (∫ z, s z ∂flat P e b) = 0 := by
    rw [flat_integral]
    have he : ∀ x : E m, s ((e x : E N),P) = 0 := by
      intro x
      change ρ ((e x : E N),P) * (C * L ((e x : E N),P)) = 0
      simp [L,hc,J,jac_self,normal_zero]
    simp [he]
  have ht := hv s
  rw [hz] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε), eventual_integrable (V := V) hex r,
    eventual_integrable (V := V) hex s] with i hi ir iS
  intro g hg hgb hgs
  rw [projected_integral P e h _ hg, ← integral_mul_const]
  have hgm : Measurable (fun z : Bundle N m => g (base P e z.1)) :=
    hg.comp ((base P e).continuous.measurable.comp measurable_fst)
  apply lt_of_le_of_lt _ (show (∫ z, s z ∂ambient (V i)) < ε from hi)
  apply integral_error (hgm.mul hF.measurable) ((hgm.mul (w_meas P h)).mul measurable_const) ir iS
  · intro z
    change |g (base P e z.1) * F z| ≤ ρ z * (C * |F z|)
    by_cases hmem : z ∈ box P e K h
    · rw [show ρ z = 1 from hρ hmem,one_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (hgb _) (abs_nonneg _)
    · rw [outside P e hgs hf hmem,abs_zero]
      exact mul_nonneg (hb z).1 (by positivity)
  · intro z
    change |g (base P e z.1) * F z - g (base P e z.1) * w P h z * c| ≤ ρ z * (C * L z)
    by_cases hmem : z ∈ box P e K h
    · rw [show ρ z = 1 from hρ hmem,one_mul,mul_assoc,← mul_sub,abs_mul]
      exact mul_le_mul (hgb _) (discrepancy P h hh c F z) (abs_nonneg _) hC
    · have hw : ∀ z, 2*h ≤ ‖perpProj P z.1‖ → w P h z = 0 := by
        intro z ht
        exact indicator_of_notMem (show z ∉ slab P h from not_lt.mpr ((show h ≤ 2*h by linarith).trans ht)) _
      rw [outside P e hgs hf hmem,outside P e hgs hw hmem,zero_mul,sub_zero,abs_zero]
      apply mul_nonneg (hb z).1
      unfold L
      positivity

open private A056.WeightPortmanteau.cutoff from MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.WeightPortmanteau

include hex hv in
lemma local_bound {K : Set (E m)} (hk : IsCompact K) (h : ℝ) :
    ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ᶠ i in atTop, projected P e h (ambient (V i)) K ≤ C := by
  have := plane_compact N m
  have hk' : IsCompact ((Prod.fst : Bundle N m → E N) ⁻¹' closure (cylinder P e K h)) :=
    by simpa [Set.prod_univ] using (compact_cylinder P e hk h).prod (isCompact_univ (X := G N m))
  obtain ⟨f,_,hf⟩ := A056.WeightPortmanteau.cutoff hk' isOpen_univ (subset_univ _)
  let a := ∫ z, f z ∂flat P e b
  refine ⟨ENNReal.ofReal (a+1), ENNReal.ofReal_lt_top, ?_⟩
  have ht := (hv f).eventually (gt_mem_nhds (show a < a+1 by linarith))
  filter_upwards [ht,eventual_mass (V := V) hex f.hasCompactSupport] with i hi hi'
  exact (projected_mass P e h _ hk.measurableSet).trans
    ((hf _ hi').1.trans (ENNReal.ofReal_le_ofReal (le_of_lt hi)))

include hex hv in
set_option maxHeartbeats 600000 in
lemma weak_limit {h : ℝ} (hh : 0 < h) :
    VaguelyConverges atTop (fun i => projected P e h (ambient (V i))) (ENNReal.ofReal b • volume) := by
  intro g
  let F := fun z : Bundle N m => max 0 (1 - ‖perpProj P z.1‖ / h)
  have hF : Continuous F := continuous_const.max
    (continuous_const.sub (((perpProj P).continuous.comp continuous_fst).norm.div_const h))
  have hf : ∀ z, 2*h ≤ ‖perpProj P z.1‖ → F z = 0 := by
    intro z hz
    exact max_eq_left (sub_nonpos.mpr ((one_le_div hh).mpr ((show h ≤ 2*h by linarith).trans hz)))
  have h1 : ∀ x : E m, F ((e x : E N),P) = 1 := by simp [F,normal_zero]
  have hk : IsCompact (tsupport g) := g.hasCompactSupport
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn g.continuous.continuousOn
  have hb : ∀ x, |g x| ≤ max 0 C := by
    intro x
    by_cases hx : x ∈ tsupport g
    · exact (show |g x| ≤ C by simpa using hC x hx).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero]; exact le_max_left _ _
  let f := fun z : Bundle N m => g (base P e z.1) * F z
  have hc : HasCompactSupport f := by
    apply (compact_box P e hk h).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (compact_box P e hk h).isClosed
    intro z hz
    exact Classical.byContradiction fun hn => hz (outside P e (subset_tsupport g) hf hn)
  let φ : C_c(Bundle N m, ℝ) :=
    ⟨⟨f,(g.continuous.comp ((base P e).continuous.comp continuous_fst)).mul hF⟩,hc⟩
  have ht := hv φ
  have he : (∫ z, φ z ∂flat P e b) = ∫ x, g x ∂(ENNReal.ofReal b • volume) := by
    rw [flat_integral,integral_smul_measure,smul_eq_mul]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    change g (base P e (e x)) * F ((e x : E N),P) = g x
    rw [base_left,h1,mul_one]
  rw [he] at ht
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he' := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp ht _ he',
    uniform_error P e hex hv hk hh F hF hf 1 h1 _ (le_max_left 0 C) _ he'] with i hi hu
  have hj := hu g g.continuous.measurable hb (subset_tsupport g)
  rw [mul_one,← Real.dist_eq,dist_comm] at hj
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hj hi).trans_eq
    (add_halves ε))

theorem projectionLimit : convergence := by
  intro N m U _ W _ hex P e b _ hv h hh
  change VaguelyConverges atTop (fun i => ambient (W i)) (flat P e b) at hv
  refine ⟨weak_limit P e hex hv hh, ?_⟩
  intro K hk
  refine ⟨hex _ (compact_cylinder P e hk h), local_bound P e hex hv hk h, ?_⟩
  intro χ hχ _ hχ1 hχ0 u v
  let F := fun z : Bundle N m => χ (perpProj P z.1) * ⟪(e u : E N), z.2.val (e v)⟫
  have hF : Continuous F := (hχ.comp ((perpProj P).continuous.comp continuous_fst)).mul
    (continuous_const.inner ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const))
  have hf : ∀ z, 2*h ≤ ‖perpProj P z.1‖ → F z = 0 := by
    intro z hz
    unfold F
    rw [hχ0 _ hz,zero_mul]
  have hc : ∀ x : E m, F ((e x : E N),P) = ⟪u,v⟫ := by
    intro x
    change χ (perpProj P (e x)) * ⟪(e u : E N), P.val (e v)⟫ = _
    rw [normal_zero,hχ1 _ (by simpa using hh.le),one_mul,← base_apply P e,base_left]
    exact e.inner_map_map u v
  exact uniform_error P e hex hv hk hh F hF hf _ hc 1 zero_le_one


/-- In full dimension no cutoff is needed, even before taking the limit. -/
lemma full_dimension (Q : G N N) (a : E N ≃ₗᵢ[ℝ] planeSubspace Q)
    {h : ℝ} (hh : 0 < h) (K : Set (E N)) (μ : Measure (Bundle N N)) :
    cylinder Q a K h = base Q a ⁻¹' K ∧
    ∀ (u v : E N) (g : E N → ℝ), Measurable g →
      (∫ z, g (base Q a z.1) * ⟪(a u : E N), z.2.val (a v)⟫ ∂μ) =
      (∫ x, g x ∂projected Q a h μ) * ⟪u,v⟫ := by
  have hz : perpProj Q = 0 := by rw [perpProj, (tiltFull Q Q).2.1,sub_self]
  constructor
  · ext x
    simp [cylinder,hz,hh]
  intro u v g hg
  rw [projected_integral Q a h μ hg, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  have hw : w Q h z = 1 := by
    rw [w,indicator_of_mem (show z ∈ slab Q h by simp [slab,hz,hh])]
    exact (tiltFull z.2 Q).2.2
  rw [hw,mul_one,(tiltFull z.2 Q).2.1]
  exact congrArg (g (base Q a z.1) * ·) (a.inner_map_map u v)

end A056.Projected
