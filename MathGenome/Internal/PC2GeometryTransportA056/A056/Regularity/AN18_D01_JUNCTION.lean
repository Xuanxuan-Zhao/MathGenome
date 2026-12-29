import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OrientedSuperposition
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_JUNCTION
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.FlatConsequences

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology InnerProductSpace CompactlySupported
namespace A056.Junction
variable {N m : ℕ}

abbrev base (P : G N m) := (H m).restrict (planeSubspace P : Set (E N))

lemma finiteBase (P : G N m) : IsFiniteMeasureOnCompacts (base P) := by
  obtain ⟨f,_,h⟩ := Flat.coordinates P
  unfold base
  rw [h]
  constructor
  intro K hK
  rw [Measure.map_apply f.continuous.measurable hK.measurableSet]
  exact (f.isometry.isClosedEmbedding.isCompact_preimage hK).measure_lt_top

lemma shift (P : G N m) (a : E N) :
    (H m).restrict {x | x - a ∈ planeSubspace P} =
      (base P).map (fun x => x + a) := by
  ext s hs
  rw [Measure.map_apply (show Measurable (fun x => x+a) by fun_prop) hs, base,
    Measure.restrict_apply hs, Measure.restrict_apply ((show Measurable (fun x => x+a) by fun_prop) hs)]
  let f := fun x : E N => x + a
  have h : s ∩ {x | x - a ∈ planeSubspace P} =
      f '' (f ⁻¹' s ∩ (planeSubspace P : Set (E N))) := by
    ext x
    constructor
    · exact fun hx => ⟨x-a,⟨by simpa [f] using hx.1,hx.2⟩,sub_add_cancel _ _⟩
    · rintro ⟨y,⟨hy,hp⟩,rfl⟩
      exact ⟨hy,by simpa [f] using hp⟩
  rw [h, H, Measure.smul_apply, Measure.smul_apply,
    (show Isometry f from isometry_add_right a).hausdorffMeasure_image
      (Or.inl (Nat.cast_nonneg m))]

/-- Small translations have a common compact support bound, obtained by subtracting the closed unit ball from the support. -/
lemma translate (P : G N m) (g : E N → ℝ) (hg : Continuous g)
    (hs : HasCompactSupport g) :
    ContinuousAt (fun a : E N => ∫ x, g (x+a) ∂base P) 0 := by
  have := finiteBase P
  have hk := (hs.prod (isCompact_closedBall (0 : E N) 1)).image
    (continuous_fst.sub continuous_snd)
  apply ContinuousOn.continuousAt (s := Metric.closedBall 0 1) _ (Metric.closedBall_mem_nhds _ one_pos)
  apply continuousOn_integral_of_compact_support (f := fun a x => g (x+a)) hk
  · exact (hg.comp (continuous_snd.add continuous_fst)).continuousOn
  intro a x ha hx
  by_contra hn
  exact hx ⟨(x+a,a),⟨subset_tsupport g hn,ha⟩,add_sub_cancel_right _ _⟩

private abbrev normInst (F : Type) [NormedAddCommGroup F] : ContinuousENorm F := inferInstance
local instance {d : ℕ} {k : ℤ} : ContinuousENorm (ExteriorVector d k) :=
  normInst (ExteriorVector d k)

lemma sheet_apply (P : G N m) (a : E N) (ξ : ExteriorVector N (m : ℤ))
    (α : TestForm (⊤ : Opens (E N)) (m : ℤ)) :
    sheet P a ξ α = ∫ x, ξ (α (x+a)) ∂base P := by
  have := finiteBase P
  have : IsFiniteMeasureOnCompacts ((base P).map (fun x => x+a)) := by
    constructor
    intro K hK
    rw [Measure.map_apply (show Measurable (fun x => x+a) by fun_prop) hK.measurableSet]
    exact ((isometry_add_right a).isClosedEmbedding.isCompact_preimage hK).measure_lt_top
  have hi : LocallyIntegrableOn (fun _ : E N => (1 : ℝ) • ξ) (⊤ : Opens (E N))
      ((base P).map (fun x => x+a)) := (locallyIntegrable_const (μ := (base P).map (fun x => x+a)) ((1 : ℝ) • ξ)).locallyIntegrableOn _
  unfold sheet orientedCurrent
  rw [TestFunction.integralAgainstBilinCLM_apply]
  rw [← shift P a] at hi
  split
  case isFalse h => exact (h hi).elim
  simp only [one_smul, ContinuousLinearMap.apply_apply]
  change (∫ x, ξ (α x) ∂(H m).restrict {x | x - a ∈ planeSubspace P}) = _
  rw [shift]
  exact integral_map (show Measurable (fun x => x+a) by fun_prop).aemeasurable
    (ξ.continuous.comp α.continuous).aestronglyMeasurable

theorem currents : currentsStatement := by
  intro N m _ _ P e _ _ ξ _ α
  have h := translate P (ξ ∘ α) (ξ.continuous.comp α.continuous)
    (α.hasCompactSupport.comp_left (map_zero ξ))
  have ht : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • e) by fun_prop).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
  have hn := ht.neg
  rw [neg_zero] at hn
  simpa only [sub_apply, sheet_apply, zero_apply,
    Function.comp_def, sub_self] using (h.tendsto.comp ht).sub (h.tendsto.comp hn)

abbrev point (x : E N) : (univ : Set (E N)) := ⟨x,trivial⟩
abbrev graph (P : G N m) (x : E N) : GrassmannBundle (univ : Set (E N)) m :=
  (point x,P)

lemma graph_cont (P : G N m) : Continuous (graph P) :=
  (continuous_id.subtype_mk _).prodMk continuous_const

lemma graph_measure (P : G N m) (a : E N) :
    unitPlaneVarifold univ a P = (base P).map (fun x => graph P (x+a)) := by
  have hp : Measurable (point (N := N)) := measurable_id.subtype_mk
  have h (μ : Measure (E N)) :
      μ.comap (Subtype.val : ↥(univ : Set (E N)) → E N) = μ.map point := by
    apply Eq.symm
    apply Measure.map_eq_comap hp (MeasurableEmbedding.subtype_coe MeasurableSet.univ)
    · exact Eventually.of_forall fun x => ⟨point x,rfl⟩
    · exact fun _ => rfl
  rw [unitPlaneVarifold,h,Measure.map_map (show Measurable (fun x : ↥(univ : Set (E N)) => (x,P)) by fun_prop) hp, shift]
  exact Measure.map_map (graph_cont P).measurable (show Measurable (fun x => x+a) by fun_prop)

lemma finiteGraph (P : G N m) (a : E N) :
    IsFiniteMeasureOnCompacts (unitPlaneVarifold univ a P) := by
  have := finiteBase P
  constructor
  intro K hK
  rw [graph_measure, Measure.map_apply
    (show Measurable (fun x => graph P (x+a)) from
      ((graph_cont P).comp (by fun_prop : Continuous (fun x => x+a))).measurable)
    hK.measurableSet]
  refine lt_of_le_of_lt ?_ ((hK.image
    (continuous_subtype_val.comp continuous_fst |>.sub (continuous_const (y := a)))).measure_lt_top (μ := base P))
  exact measure_mono fun x hx => ⟨graph P (x+a),hx,add_sub_cancel_right _ _⟩

lemma graph_test (P : G N m) (a : E N)
    (g : C_c(GrassmannBundle (univ : Set (E N)) m, ℝ)) :
    (∫ z, g z ∂unitPlaneVarifold univ a P) = ∫ x, g (graph P (x+a)) ∂base P := by
  rw [graph_measure]
  exact integral_map ((graph_cont P).comp
    (by fun_prop : Continuous (fun x => x+a))).measurable.aemeasurable
      g.continuous.aestronglyMeasurable

theorem sheets : sheetsStatement := by
  intro N m _ hm P e _ _
  have := (isOpen_univ (X := E N)).locallyCompactSpace
  have := plane_compact N m
  have rad (t : ℝ) : IsRadon (pair P e t) := by
    have := finiteGraph P (t • e)
    have := finiteGraph P (-(t • e))
    have hf : IsFiniteMeasureOnCompacts (pair P e t) := by
      constructor
      intro K hK
      rw [pair,Measure.add_apply]
      exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top,hK.measure_lt_top⟩
    exact ⟨inferInstance,inferInstance,inferInstance,inferInstance⟩
  refine ⟨fun t => ⟨pair P e t,isOpen_univ,hm,rad t⟩,fun _ => rfl,?_,?_⟩
  · simp [pair,two_smul]
  intro g
  have hs : HasCompactSupport (g ∘ graph P) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (g.hasCompactSupport.image (continuous_subtype_val.comp continuous_fst))
    intro x hx
    exact ⟨graph P x,subset_tsupport g hx,rfl⟩
  have h := translate P _ (g.continuous.comp (graph_cont P)) hs
  have ht : Tendsto (fun t : ℝ => t • e) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • e) by fun_prop).continuousWithinAt
      (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
  have hn := ht.neg
  rw [neg_zero] at hn
  have he (t : ℝ) : (∫ z, g z ∂pair P e t) =
      (∫ x, g (graph P (x+t • e)) ∂base P) + ∫ x, g (graph P (x+ -(t • e))) ∂base P := by
    have := finiteGraph P (t • e)
    have := finiteGraph P (-(t • e))
    rw [pair, integral_add_measure,graph_test,graph_test]
    all_goals exact g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport
  change Tendsto (fun t => ∫ z, g z ∂pair P e t) _ (𝓝 (∫ z, g z ∂pair P e 0))
  simp only [he,zero_smul,neg_zero]
  exact (h.tendsto.comp ht).add (h.tendsto.comp hn)

open Module
abbrev Domain (m : ℕ) := WithLp 2 (E m × ℝ)

lemma domain_dim (m : ℕ) : finrank ℝ (Domain m) = m+1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E m × ℝ)).finrank_eq, finrank_prod]
  simp [E]

def extend (P : G N m) (f : E m →ₗᵢ[ℝ] E N)
    (hf : range f = (planeSubspace P : Set (E N)))
    (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ) :
    Domain m →ₗᵢ[ℝ] E N where
  toFun z := f z.fst + z.snd • u
  map_add' x y := by simp [add_smul]; abel
  map_smul' c x := by simp [smul_add, smul_smul]
  norm_map' z := by
    change ‖f z.fst + z.snd • u‖ = ‖z‖
    have hx : f z.fst ∈ (planeSubspace P : Set (E N)) := by rw [← hf]; exact mem_range_self _
    have hz := (planeSubspace P).mem_orthogonal _ |>.mp
      ((planeSubspace P)ᗮ.smul_mem z.snd ho) _ hx
    rw [← sq_eq_sq₀ (by positivity) (by positivity), WithLp.prod_norm_sq_eq_of_L2,
      sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz, norm_smul, hu,
      mul_one, f.norm_map, ← sq, ← sq]

lemma fullCoordinates (L : Domain m →ₗᵢ[ℝ] E N) :
    (H (m+1 : ℕ)).restrict (range L) = volume.map L := by
  let e := ((stdOrthonormalBasis ℝ (Domain m)).reindex (finCongr (domain_dim m))).repr.symm
  let F := L.comp e.toLinearIsometry
  have hr : range F = range L := e.surjective.range_comp L
  have hv : (volume : Measure (Domain m)) = volume.map e := e.measurePreserving.map_eq.symm
  rw [hv, Measure.map_map L.continuous.measurable e.continuous.measurable]
  change _ = volume.map F
  ext s hs
  rw [Measure.restrict_apply hs, ← hr, ← image_preimage_eq_inter_range,
    Measure.map_apply F.continuous.measurable hs]
  exact (H_affineIsometry_image F.toAffineIsometry _).trans (lebesgueVolume_apply _)

/-- The Euclidean product is used for the isometry. Its volume becomes ordinary product measure under the canonical identification. -/
lemma halfCoordinates (P : G N m) (f : E m →ₗᵢ[ℝ] E N)
    (hf : range f = (planeSubspace P : Set (E N)))
    (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ) :
    (H (m+1 : ℕ)).restrict (half P u) =
      ((volume : Measure (E m)).prod (volume.restrict (Ici (0 : ℝ)))).map
        (fun z => f z.1 + z.2 • u) := by
  let L := extend P f hf u hu ho
  let F := fun z : E m × ℝ => f z.1 + z.2 • u
  have hf' : Continuous F := by unfold F; fun_prop
  have h : (H (m+1 : ℕ)).restrict (range F) = volume.map F := by
    have hr : range F = range L := (WithLp.toLp_surjective 2).range_comp L
    rw [hr,fullCoordinates,← (WithLp.volume_preserving_toLp (E m) ℝ).map_eq,
      Measure.map_map L.continuous.measurable (WithLp.volume_preserving_toLp (E m) ℝ).measurable]
    rfl
  have he : half P u = F '' (univ ×ˢ Ici (0 : ℝ)) := by
    ext x
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      obtain ⟨z,rfl⟩ := (show y ∈ range f by rw [hf]; exact hy)
      exact ⟨(z,t),⟨trivial,ht⟩,rfl⟩
    · rintro ⟨⟨z,t⟩,hz,rfl⟩
      exact ⟨f z,show f z ∈ (planeSubspace P : Set (E N)) by rw [← hf]; exact mem_range_self _,t,hz.2,rfl⟩
  have hi : Function.Injective F := L.injective.comp (WithLp.toLp_injective 2)
  have hb : MeasurableEmbedding F := hf'.measurable.measurableEmbedding hi
  rw [he,← Measure.restrict_restrict_of_subset (image_subset_range F _), h,
    hb.restrict_map, preimage_image_eq _ hi, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

lemma symmetric_slice (s : Set ℝ) (hs : MeasurableSet s)
    (h : ∀ x, -x ∈ s ↔ x ∈ s) :
    volume s = (volume.restrict (Ici (0 : ℝ))) s + (volume.restrict (Ici (0 : ℝ))) s := by
  have hn : (fun x : ℝ => -x) ⁻¹' (s ∩ Ici 0) = s ∩ Iic 0 := by
    ext x
    simp [h]
  have he : volume (s ∩ Iic 0) = volume (s ∩ Ici 0) := by
    rw [← hn]
    exact (LinearIsometryEquiv.neg ℝ : ℝ ≃ₗᵢ[ℝ] ℝ).measurePreserving |>.measure_preimage
      (hs.inter measurableSet_Ici).nullMeasurableSet
  rw [Measure.restrict_apply hs]
  have hz : volume ((s ∩ Iic 0) ∩ (s ∩ Ici 0)) = 0 := by
    apply measure_mono_null _ (measure_singleton (μ := volume) (0 : ℝ))
    exact fun x hx => le_antisymm hx.1.2 hx.2.2
  have hu : (s ∩ Iic 0) ∪ (s ∩ Ici 0) = s := by
    ext x
    simp only [mem_union,mem_inter_iff,mem_Iic,mem_Ici]
    grind
  have hh := measure_union_add_inter (μ := volume) (t := s ∩ Ici 0) (s ∩ Iic 0) (hs.inter measurableSet_Ici)
  rw [hz,add_zero,hu,he] at hh
  exact hh

open Metric

lemma half_ball (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ)
    (x : E N) (hx : x ∈ planeSubspace P) (r : ℝ) (hr : 0 < r) :
    let b := ((H (m+1 : ℕ)).restrict (half P u)) (ball x r)
    b + b = ω (m+1) * ENNReal.ofReal r ^ (m+1) := by
  obtain ⟨f,hf,_⟩ := Flat.coordinates P
  obtain ⟨a,rfl⟩ := (show x ∈ range f by rw [hf]; exact hx)
  let F := fun z : E m × ℝ => f z.1 + z.2 • u
  let L := extend P f hf u hu ho
  let A := WithLp.toLp 2 (a,(0 : ℝ))
  have ha : L A = f a := by change f a + (0 : ℝ) • u = _; simp
  let s := F ⁻¹' ball (f a) r
  have hs : MeasurableSet s := (show Measurable F by unfold F; fun_prop) measurableSet_ball
  have he : s = WithLp.toLp 2 ⁻¹' ball A r := by
    unfold s
    rw [← ha]
    exact congrArg (fun t => WithLp.toLp 2 ⁻¹' t) (L.isometry.preimage_ball A r)
  have hv : volume s = ω (m+1) * ENNReal.ofReal r ^ (m+1) := by
    rw [he, (WithLp.volume_preserving_toLp (E m) ℝ).measure_preimage
      measurableSet_ball.nullMeasurableSet]
    let e := ((stdOrthonormalBasis ℝ (Domain m)).reindex (finCongr (domain_dim m))).repr
    have hv := e.measurePreserving.measure_preimage (measurableSet_ball (x := e A) (ε := r)).nullMeasurableSet
    rw [e.isometry.preimage_ball] at hv
    rw [hv, ← lebesgueVolume_apply, lebesgueVolume_ball _ hr]
  dsimp only
  rw [halfCoordinates P f hf u hu ho,Measure.map_apply (show Measurable F by unfold F; fun_prop)
    measurableSet_ball, ← hv,Measure.volume_eq_prod, Measure.prod_apply hs,Measure.prod_apply hs,
    ← lintegral_add_left (measurable_measure_prodMk_left hs)]
  symm
  apply lintegral_congr
  intro y
  apply symmetric_slice _ (measurable_prodMk_left hs)
  intro t
  rw [he]
  simp [mem_ball,dist_eq_norm,WithLp.prod_norm_eq_of_L2,A]

lemma junctionDensity (P : G N m) (u : Fin 3 → E N)
    (hu : ∀ i, ‖u i‖ = 1) (ho : ∀ i, u i ∈ (planeSubspace P)ᗮ)
    (V : Varifold (univ : Set (E N)) (m+1))
    (hv : V.ambientWeight = ∑ i, (H (m+1 : ℕ)).restrict (half P (u i)))
    (x : E N) (hx : x ∈ planeSubspace P) : V.HasTheta x (3/2) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  let d := ω (m+1) * ENNReal.ofReal r ^ (m+1)
  have hd : d ≠ 0 := mul_ne_zero (ω_pos _).ne' (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne')
  have ht : d ≠ ⊤ := ENNReal.mul_ne_top (ω_lt_top _).ne (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
  have he (i : Fin 3) : ((H (m+1 : ℕ)).restrict (half P (u i))) (ball x r) = d / 2 := by
    have h := half_ball P (u i) (hu i) (ho i) x hx r hr
    dsimp only at h
    rw [← two_mul] at h
    exact (ENNReal.eq_div_iff (by norm_num) (by simp)).mpr h
  change 3/2 = V.ambientWeight (ball x r) / d
  rw [hv,Measure.finsetSum_apply]
  simp only [he,Finset.sum_const, Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  norm_num
  calc
    _ = 3 * (2 : ℝ≥0∞)⁻¹ * (d * d⁻¹) := by rw [ENNReal.mul_inv_cancel hd ht,mul_one]
    _ = _ := by ac_rfl

lemma unitWeight (W : Varifold (univ : Set (E N)) m)
    {M : Set (E N)} {T : E N → G N m}
    (h : W.Represents M (fun _ => 1) T) :
    W.ambientWeight = (H m).restrict M := by
  rw [Varifold.ambientWeight,h.weight_eq,surfaceWeight]
  simp only [ENNReal.ofReal_one]
  change (Measure.map Subtype.val ((surfaceMeasure univ m M).withDensity 1)) = _
  rw [withDensity_one,surfaceMeasure,map_comap_subtype_coe MeasurableSet.univ,Measure.restrict_univ]

lemma density_of_sum (P : G N m) (u : Fin 3 → E N)
    (hu : ∀ i, ‖u i‖ = 1) (ho : ∀ i, u i ∈ (planeSubspace P)ᗮ)
    (S : Fin 3 → G N (m+1))
    (W : Fin 3 → Varifold (univ : Set (E N)) (m+1))
    (hw : ∀ i, (W i).Represents (half P (u i)) (fun _ => 1) (fun _ => S i))
    (V : Varifold (univ : Set (E N)) (m+1))
    (hv : V.val = ∑ i, (W i).val) :
    ∀ x ∈ planeSubspace P, V.HasTheta x (3/2) := by
  apply junctionDensity P u hu ho V
  have he (i : Fin 3) := unitWeight (W i) (hw i)
  simp_rw [← he]
  ext s hs
  simp only [Varifold.ambientWeight,Varifold.weight,hv,Measure.finsetSum_apply,
    Measure.map_apply measurable_subtype_coe hs,
    Measure.map_apply measurable_fst (measurable_subtype_coe hs)]

lemma subplane_tangents (S : G N m) {M : Set (E N)}
    (hm : MeasurableSet M) (hs : M ⊆ planeSubspace S) :
    CountablyRectifiable m M ∧ HasChartTangents M (fun _ => S) := by
  obtain ⟨f,hf,_⟩ := Flat.coordinates S
  have hr : CountablyRectifiable m M := by
    refine ⟨fun _ => univ,fun _ => f,fun _ => ⟨1,f.isometry.lipschitzWith.lipschitzOnWith⟩,?_⟩
    simp only [image_univ, hf, iUnion_const, sdiff_eq_empty.mpr hs, measure_empty]
  refine ⟨hr,?_⟩
  obtain ⟨T,_,D,hD,hd⟩ := VarifoldTheory.tangents (plane_dim_le S) hm.nullMeasurableSet hr
  refine ⟨D,hD,fun i => ⟨(hd i).1,(hd i).2.1,measure_mono_null ?_ (hd i).2.2⟩⟩
  rintro x ⟨hx,hbad⟩
  refine ⟨hx, fun h => hbad ⟨h.1,fun a ha => ?_⟩⟩
  have he (r : ℝ) : (D i ∩ ball x r) \ (X x S a ∪ {x}) = ∅ := by
    apply sdiff_eq_empty.mpr
    intro y hy
    by_cases hxy : y = x
    · exact Or.inr hxy
    apply Or.inl
    refine ⟨hxy,?_⟩
    rw [(Flat.perpZero S _).mpr ((planeSubspace S).sub_mem
      (hs ((hd i).1 hy.1)) (hs ((hd i).1 hx))),norm_zero]
    exact mul_pos ha (norm_sub_pos_iff.mpr hxy)
  simp only [he,measure_empty,mul_zero]
  exact tendsto_const_nhds

abbrev Whole (N : ℕ) := ↥(univ : Set (E N))

lemma finiteRealization (hn : m ≤ N) (M : Set (E N)) (S : G N m)
    (hm : MeasurableSet M) (hs : M ⊆ planeSubspace S) :
    ∃ W : Varifold (univ : Set (E N)) m, W.Represents M (fun _ => 1) (fun _ => S) := by
  obtain ⟨hr,ht⟩ := subplane_tangents S hm hs
  apply VarifoldTheory.realization isOpen_univ hn (subset_univ _) hm.nullMeasurableSet
    hr ht aemeasurable_const (Eventually.of_forall fun x => one_pos)
  have := finiteBase S
  have : IsFiniteMeasureOnCompacts (surfaceMeasure univ m M) := by
    constructor
    intro K hK
    rw [surfaceMeasure,comap_subtype_coe_apply MeasurableSet.univ]
    exact lt_of_le_of_lt (Measure.restrict_mono hs le_rfl _)
      ((hK.image continuous_subtype_val).measure_lt_top (μ := base S))
  have := (isOpen_univ (X := E N)).locallyCompactSpace
  simp only [surfaceWeight,ENNReal.ofReal_one]
  change IsLocallyFiniteMeasure ((surfaceMeasure univ m M).withDensity 1)
  rw [withDensity_one]
  infer_instance

/-- The multiplicity counts the sheets through a point. Compatibility of chart tangents identifies the graphs even on overlaps. -/
lemma integralSum (hn : m ≤ N) (M : Fin 3 → Set (E N))
    (hm : ∀ i, MeasurableSet (M i)) (S : Fin 3 → G N m)
    (W : Fin 3 → Varifold (univ : Set (E N)) m)
    (hw : ∀ i, (W i).Represents (M i) (fun _ => 1) (fun _ => S i)) :
    ∃ V : Varifold (univ : Set (E N)) m, V.val = ∑ i, (W i).val ∧ V.IsIntegral := by
  classical
  let A := ⋃ i, M i
  have ha : MeasurableSet A := MeasurableSet.iUnion hm
  have hi (i) : M i ⊆ A := subset_iUnion M i
  have hr (i) := (hw i).1.2.2.1
  have hra : CountablyRectifiable m A := by
    obtain ⟨g,hg⟩ := exists_surjective_nat (Fin 3)
    rw [show A = ⋃ i, M (g i) by exact (hg.iUnion_comp M).symm]
    exact OrientedSuperposition.rect_union (fun i => hr (g i))
  obtain ⟨T,hT,ht⟩ := VarifoldTheory.tangents hn ha.nullMeasurableSet hra
  let B := fun i => (Subtype.val : Whole N → E N) ⁻¹' M i
  have hb (i) : MeasurableSet (B i) := measurable_subtype_coe (hm i)
  let θ := fun x : Whole N => ∑ i, (B i).indicator (1 : Whole N → ℝ) x
  have hθ : Measurable θ := Finset.measurable_fun_sum _ fun i _ =>
    measurable_one.indicator (hb i)
  have hpos : ∀ᵐ x ∂surfaceMeasure univ m A, 0 < θ x := by
    apply (ae_restrict_iff_subtype (μ := (H m).restrict A)
      (p := fun x => 0 < θ (point x)) MeasurableSet.univ).mp
    apply ae_restrict_of_ae
    filter_upwards [ae_restrict_mem ha] with x hx
    obtain ⟨i,hi'⟩ := mem_iUnion.mp hx
    apply Finset.sum_pos' (fun j _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    exact ⟨i,Finset.mem_univ _,by rw [indicator_of_mem (show point x ∈ B i from hi')]; exact one_pos⟩
  have he : surfaceWeight m A θ = ∑ i, surfaceMeasure univ m (M i) := by
    let g := fun i => (B i).indicator (1 : Whole N → ℝ≥0∞)
    have hg (i) : Measurable (g i) := measurable_one.indicator (hb i)
    have eq : (fun x => ENNReal.ofReal (θ x)) = ∑' i, g i := by
      ext x
      rw [tsum_fintype,Finset.sum_apply,ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro i _
        by_cases h : x ∈ B i <;> simp [g,h]
      · exact fun i _ => indicator_nonneg (fun _ _ => zero_le_one) _
    rw [surfaceWeight,eq,withDensity_tsum hg,Measure.sum_fintype]
    apply Finset.sum_congr rfl
    intro i _
    rw [show g i = _ from rfl,withDensity_indicator_one (hb i),surfaceMeasure,surfaceMeasure,
      ← (MeasurableEmbedding.subtype_coe MeasurableSet.univ).comap_restrict _ (M i),
      Measure.restrict_restrict_of_subset (hi i)]
  have hwgt (i) : (W i).weight = surfaceMeasure univ m (M i) := by
    rw [(hw i).weight_eq,surfaceWeight]
    simp only [ENNReal.ofReal_one]
    exact withDensity_one
  have hl : IsLocallyFiniteMeasure (surfaceWeight m A θ) := by
    have := (isOpen_univ (X := E N)).locallyCompactSpace
    have hf : IsFiniteMeasureOnCompacts (surfaceWeight m A θ) := by
      constructor
      intro K hK
      rw [he,Measure.finsetSum_apply]
      apply ENNReal.sum_lt_top.mpr
      intro i _
      rw [← hwgt]
      have := (GrassmannPush.weight_radon (W i)).2.1
      exact hK.measure_lt_top
    infer_instance
  obtain ⟨V,hV⟩ := VarifoldTheory.realization isOpen_univ hn (subset_univ A)
    ha.nullMeasurableSet hra ht hθ.aemeasurable hpos hl
  refine ⟨V,?_,A,θ,T,hV,Eventually.of_forall fun x => ?_⟩
  · let F := fun x : Whole N => (x,T x.val)
    have hf : Measurable F := measurable_id.prodMk (hT.comp measurable_subtype_coe)
    have hwi (i) : (W i).val = (surfaceMeasure univ m (M i)).map F := by
      have ho := VarifoldTheory.overlap (hr i) hra (hw i).1.2.2.2.1 ht
      rw [(hw i).2,tangentGraphMeasure,← (hw i).weight_eq,hwgt]
      apply Measure.map_congr
      apply (ae_restrict_iff_subtype (μ := (H m).restrict (M i))
        (p := fun x => (point x,S i) = F (point x)) MeasurableSet.univ).mp
      apply ae_restrict_of_ae
      apply (ae_restrict_iff' (hm i)).mpr
      filter_upwards [ho] with x hx h
      exact congrArg (fun R => (point x,R)) (hx ⟨h,hi i h⟩)
    rw [hV.2,tangentGraphMeasure,he]
    simp_rw [hwi]
    ext s hs
    simp only [Measure.finsetSum_apply, Measure.map_apply hf hs]
    exact (Measure.map_apply hf hs).trans (Measure.finsetSum_apply _ _ _)
  · refine ⟨∑ i, (B i).indicator (1 : Whole N → ℕ) x,?_⟩
    rw [Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : x ∈ B i <;> simp [h]

lemma geometry (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ) :
    ∃ S : G N (m+1), planeSubspace S = planeSubspace P ⊔ ℝ ∙ u ∧
      MeasurableSet (half P u) ∧ half P u ⊆ planeSubspace S := by
  obtain ⟨f,hf,_⟩ := Flat.coordinates P
  let L := extend P f hf u hu ho
  have he : L.toLinearMap.range = planeSubspace P ⊔ ℝ ∙ u := by
    ext x
    rw [Submodule.mem_sup]
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨f z.fst,show f z.fst ∈ (planeSubspace P : Set (E N)) by rw [← hf]; exact mem_range_self _,
        z.snd • u,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩
    · rintro ⟨y,hy,w,hw,rfl⟩
      obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hw
      obtain ⟨z,rfl⟩ := (show y ∈ range f by rw [hf]; exact hy)
      exact ⟨WithLp.toLp 2 (z,t),rfl⟩
  obtain ⟨S,hS⟩ := plane_exists L.toLinearMap.range
    ((LinearMap.finrank_range_of_inj L.injective).trans (domain_dim m))
  have hh : half P u = L '' {z | 0 ≤ z.snd} := by
    ext x
    constructor
    · rintro ⟨y,hy,t,ht,rfl⟩
      obtain ⟨z,rfl⟩ := (show y ∈ range f by rw [hf]; exact hy)
      exact ⟨WithLp.toLp 2 (z,t),ht,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨f z.fst,show f z.fst ∈ (planeSubspace P : Set (E N)) by rw [← hf]; exact mem_range_self _,z.snd,hz,rfl⟩
  refine ⟨S,hS.trans he,?_,?_⟩
  · rw [hh]
    exact (L.isometry.isClosedEmbedding.isClosedMap _ (isClosed_le continuous_const
      (by fun_prop))).measurableSet
  · rw [hh,hS]
    exact image_subset_range _ _

lemma projection (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ)
    (S : G N (m+1)) (hs : planeSubspace S = planeSubspace P ⊔ ℝ ∙ u)
    (x : E N) : S.val x = P.val x + ⟪u,x⟫_ℝ • u := by
  have hp : P.val x ∈ planeSubspace P := ⟨x,rfl⟩
  rw [plane_projection S,hs]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact Submodule.mem_sup.mpr ⟨_,hp,_,Submodule.mem_span_singleton.mpr ⟨_,rfl⟩,rfl⟩
  intro w hw
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hw
  obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have hy' : ⟪x - P.val x,y⟫_ℝ = 0 := by
    rw [plane_projection P]
    exact (planeSubspace P).starProjection_inner_eq_zero _ _ hy
  have h1 := (planeSubspace P).mem_orthogonal u |>.mp ho _ hp
  have h2 := (planeSubspace P).mem_orthogonal u |>.mp ho _ hy
  rw [← sub_sub,inner_add_right,inner_sub_left,hy',real_inner_smul_left,real_inner_comm y u,
    h2,real_inner_smul_right,inner_sub_left,inner_sub_left,h1,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hu,real_inner_comm u x]
  ring


abbrev Field (N : ℕ) := VariationTest (univ : Set (E N))

lemma derivIntegrable (X : Field N) (l : E N →L[ℝ] ℝ) (v : E N)
    (μ : Measure (E N)) [IsFiniteMeasureOnCompacts μ] :
    Integrable (fun x => l (fderiv ℝ X.val x v)) μ := by
  have hc := X.property.1.continuous_fderiv one_ne_zero
  exact (l.continuous.comp (hc.clm_apply continuous_const)).integrable_of_hasCompactSupport
    ((X.property.2.1.fderiv_apply ℝ v).comp_left (map_zero l))

lemma tangential_slice (X : Field N) (l : E N →L[ℝ] ℝ)
    (f : E m →ₗᵢ[ℝ] E N) (a : E N) (v : E m) :
    (∫ y, l (fderiv ℝ X.val (f y + a) (f v))) = 0 := by
  let g := fun y => l (X.val (f y + a))
  have hc : ContDiff ℝ 1 g := l.contDiff.comp (X.property.1.comp
    (f.toContinuousLinearMap.contDiff.add contDiff_const))
  have hk : HasCompactSupport g := (X.property.2.1.comp_isClosedEmbedding
    ((isometry_add_right a).comp f.isometry).isClosedEmbedding).comp_left (map_zero l)
  have hd (y) : fderiv ℝ g y v = l (fderiv ℝ X.val (f y+a) (f v)) := by
    have h := ((X.property.1.differentiable one_ne_zero (f y+a)).hasFDerivAt.comp y
      (f.toContinuousLinearMap.hasFDerivAt.add_const a))
    exact DFunLike.congr_fun (l.hasFDerivAt.comp y h).fderiv v
  simp_rw [← hd]
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := g) (v := v)
    (by simp) (by
      simp only [one_mul]
      exact ((hc.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
        (hk.fderiv_apply ℝ v))
    (by simpa using hc.continuous.integrable_of_hasCompactSupport (μ := volume) hk)
    (fun _ _ => differentiableAt_const _) (fun y _ => hc.differentiable one_ne_zero y)
  simpa using h

lemma normal_slice (X : Field N) (u : E N) (hu : ‖u‖ = 1) (y : E N) :
    (∫ t in Ici (0 : ℝ), ⟪u,fderiv ℝ X.val (y+t • u) u⟫_ℝ) = -⟪u,X.val y⟫_ℝ := by
  let g := fun t : ℝ => y+t • u
  let l := innerSL ℝ u
  have hg : Isometry g := by
    apply Isometry.of_dist_eq
    intro t s
    simp [g,dist_eq_norm,← sub_smul,norm_smul,hu]
  have hc : ContDiff ℝ 1 (l ∘ X.val ∘ g) :=
    l.contDiff.comp (X.property.1.comp (by unfold g; fun_prop))
  have hk : HasCompactSupport (l ∘ X.val ∘ g) :=
    (X.property.2.1.comp_isClosedEmbedding hg.isClosedEmbedding).comp_left (map_zero l)
  have hd (t) : deriv (l ∘ X.val ∘ g) t = ⟪u,fderiv ℝ X.val (y+t • u) u⟫_ℝ := by
    have dg : HasDerivAt g u t := by
      simpa [g] using (((hasDerivAt_id' t).smul_const u).const_add y)
    have h := ((X.property.1.differentiable one_ne_zero (g t)).hasFDerivAt.comp_hasDerivAt t dg)
    exact (l.hasFDerivAt.comp_hasDerivAt t h).deriv
  rw [integral_Ici_eq_integral_Ioi]
  simp_rw [← hd]
  rw [hk.integral_Ioi_deriv_eq hc]
  simp [g,l]

lemma divSplit (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ)
    (S : G N (m+1)) (hs : planeSubspace S = planeSubspace P ⊔ ℝ ∙ u)
    (X : Field N) (x : E N) :
    tangentialDiv S X.val x = tangentialDiv P X.val x + ⟪u,fderiv ℝ X.val x u⟫_ℝ := by
  let D := fderiv ℝ X.val x
  have he : (S.val.comp D).toLinearMap = (P.val.comp D).toLinearMap +
      ((innerSL ℝ u).comp D).toLinearMap.smulRight u := by
    apply LinearMap.ext
    intro y
    exact projection P u hu ho S hs (D y)
  unfold tangentialDiv
  rw [he,map_add,LinearMap.trace_smulRight]
  rfl

lemma divTrace (P : G N m) (X : Field N) (x : E N) (b : Basis (Fin N) ℝ (E N)) :
    tangentialDiv P X.val x =
      ∑ i, (b.coord i).toContinuousLinearMap (fderiv ℝ X.val x (P.val (b i))) := by
  change LinearMap.trace ℝ (E N) (P.val.toLinearMap.comp (fderiv ℝ X.val x).toLinearMap) = _
  rw [LinearMap.trace_comp_comm', LinearMap.trace_eq_matrix_trace ℝ b,Matrix.trace]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply]
  rfl

lemma div_cont (X : Field N) :
    Continuous (fun z : GrassmannBundle (univ : Set (E N)) m =>
      tangentialDiv z.2 X.val z.1.val) := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  simp_rw [divTrace _ X _ b]
  apply continuous_finsetSum
  intro i _
  exact (b.coord i).toContinuousLinearMap.continuous.comp
    (((X.property.1.continuous_fderiv one_ne_zero).comp
      (continuous_subtype_val.comp continuous_fst)).clm_apply
      ((continuous_subtype_val.comp continuous_snd).clm_apply continuous_const))

lemma div_int (X : Field N) (P : G N m) (μ : Measure (E N))
    [IsFiniteMeasureOnCompacts μ] : Integrable (tangentialDiv P X.val) μ := by
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
  conv => arg 1; ext x; rw [divTrace _ X _ b]
  exact integrable_finsetSum _ fun i _ => derivIntegrable X _ _ μ

lemma coordIntegral (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ)
    (f : E m →ₗᵢ[ℝ] E N) (hf : range f = (planeSubspace P : Set (E N)))
    (g : E N → ℝ) (hg : Integrable g ((H (m+1 : ℕ)).restrict (half P u))) :
    let F := fun z : E m × ℝ => f z.1 + z.2 • u
    let μ := (volume : Measure (E m)).prod (volume.restrict (Ici (0 : ℝ)))
    Integrable (g ∘ F) μ ∧ (∫ x in half P u, g x ∂H (m+1 : ℕ)) = ∫ z, (g ∘ F) z ∂μ := by
  rw [halfCoordinates P f hf u hu ho] at hg ⊢
  have h : Measurable (fun z : E m × ℝ => f z.1 + z.2 • u) := by fun_prop
  exact ⟨hg.comp_measurable h,integral_map h.aemeasurable hg.aestronglyMeasurable⟩

/-- Integrate the spine derivatives over the entire spine and the ray derivative over the positive half-line. Only the lower endpoint survives. -/
lemma conormal (P : G N m) (u : E N) (hu : ‖u‖ = 1) (ho : u ∈ (planeSubspace P)ᗮ)
    (S : G N (m+1)) (hs : planeSubspace S = planeSubspace P ⊔ ℝ ∙ u)
    (X : Field N) :
    (∫ x in half P u, tangentialDiv S X.val x ∂H (m+1 : ℕ)) =
      - ∫ y, ⟪u,X.val y⟫_ℝ ∂base P := by
  obtain ⟨f,hf,hb⟩ := Flat.coordinates P
  let μ := (H (m+1 : ℕ)).restrict (half P u)
  have hsub : half P u ⊆ planeSubspace S := by
    rw [hs]
    rintro x ⟨y,hy,t,_,rfl⟩
    exact Submodule.mem_sup.mpr ⟨_,hy,_,Submodule.mem_span_singleton.mpr ⟨t,rfl⟩,rfl⟩
  have : IsFiniteMeasureOnCompacts μ := by
    have := finiteBase S
    constructor
    intro K hK
    exact (Measure.restrict_mono hsub le_rfl K).trans_lt (hK.measure_lt_top (μ := base S))
  have hzero (l : E N →L[ℝ] ℝ) (v : E N) (hv : v ∈ planeSubspace P) :
      (∫ x, l (fderiv ℝ X.val x v) ∂μ) = 0 := by
    obtain ⟨w,rfl⟩ := (show v ∈ range f by rw [hf]; exact hv)
    obtain ⟨hi,he⟩ := coordIntegral P u hu ho f hf _ (derivIntegrable X l (f w) μ)
    refine he.trans ((integral_prod_symm _ hi).trans ?_)
    simp only [Function.comp_apply,tangential_slice,integral_zero]
  have htan : (∫ x, tangentialDiv P X.val x ∂μ) = 0 := by
    let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis
    simp_rw [divTrace _ X _ b]
    rw [integral_finsetSum _ (fun i _ => derivIntegrable X _ _ μ)]
    exact Finset.sum_eq_zero fun i _ => hzero _ _ ⟨b i,rfl⟩
  have hn := derivIntegrable X (innerSL ℝ u) u μ
  change Integrable (fun x => ⟪u,fderiv ℝ X.val x u⟫_ℝ) μ at hn
  simp_rw [divSplit P u hu ho S hs X]
  rw [integral_add (div_int X P μ) hn,htan,zero_add]
  obtain ⟨hi,he⟩ := coordIntegral P u hu ho f hf _ hn
  refine he.trans ((integral_prod _ hi).trans ?_)
  simp only [Function.comp_apply,normal_slice X u hu,integral_neg]
  symm
  rw [base,hb]
  exact congrArg Neg.neg (integral_map f.continuous.measurable.aemeasurable
    ((innerSL ℝ u).continuous.comp X.property.1.continuous).aestronglyMeasurable)

lemma variation_graph (S : G N m) {M : Set (E N)} (hm : M ⊆ planeSubspace S)
    (W : Varifold (univ : Set (E N)) m)
    (hw : W.Represents M (fun _ => 1) (fun _ => S)) (X : Field N) :
    Integrable (fun z => tangentialDiv z.2 X.val z.1.val) W.val ∧
    W.firstVariation X = ∫ x in M, tangentialDiv S X.val x ∂H m := by
  have := finiteBase S
  have : IsFiniteMeasureOnCompacts ((H m).restrict M) := by
    constructor
    intro K hK
    exact (Measure.restrict_mono hm le_rfl K).trans_lt (hK.measure_lt_top (μ := base S))
  have he : W.val = ((H m).restrict M).map (graph S) := by
    rw [← unitWeight W hw,Varifold.ambientWeight,
      Measure.map_map (graph_cont S).measurable measurable_subtype_coe,hw.weight_eq,hw.2]
    rfl
  unfold Varifold.firstVariation
  rw [he]
  have hf := (graph_cont S).measurable.aemeasurable (μ := (H m).restrict M)
  have hg := (div_cont (m := m) X).aestronglyMeasurable (μ := ((H m).restrict M).map (graph S))
  exact ⟨(integrable_map_measure hg hf).mpr (div_int X S _),integral_map hf hg⟩

theorem balanced : balancedStatement := by
  intro N m hn P u hu ho _ hsum
  choose S hs hm hsub using fun i => geometry P (u i) (hu i) (ho i)
  choose W hw using fun i => finiteRealization hn _ (S i) (hm i) (hsub i)
  obtain ⟨V,hv,hi⟩ := integralSum hn _ hm S W hw
  refine ⟨S,W,V,fun i => ⟨hs i,hw i⟩,hv,?_,hi,density_of_sum P u hu ho S W hw V hv⟩
  intro X
  have h (i) := variation_graph (S i) (hsub i) (W i) (hw i) X
  have he (i) : (W i).firstVariation X = - ∫ y, ⟪u i,X.val y⟫_ℝ ∂base P :=
    (h i).2.trans (conormal P (u i) (hu i) (ho i) (S i) (hs i) X)
  have := finiteBase P
  have hint (i) : Integrable (fun y => ⟪u i,X.val y⟫_ℝ) (base P) :=
    ((innerSL ℝ (u i)).continuous.comp X.property.1.continuous).integrable_of_hasCompactSupport
      (X.property.2.1.comp_left (map_zero (innerSL ℝ (u i))))
  rw [Varifold.firstVariation,hv,integral_finsetSum_measure (fun i _ => (h i).1)]
  change ∑ i, (W i).firstVariation X = 0
  simp_rw [he]
  rw [Finset.sum_neg_distrib,← integral_finsetSum _ (fun i _ => hint i)]
  simp [← sum_inner,hsum]

end A056.Junction
