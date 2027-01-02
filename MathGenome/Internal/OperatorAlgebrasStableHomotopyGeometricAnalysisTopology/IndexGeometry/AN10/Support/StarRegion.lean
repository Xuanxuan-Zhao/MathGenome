import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.StarRegion
import Mathlib.Analysis.BoxIntegral.UnitPartition
import Mathlib.MeasureTheory.Measure.Count
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped Pointwise ENNReal
namespace IndexGeometry.AN10.StarRegion
open Torus
variable {d : ℕ} [NeZero d]
private abbrev R := Ioi (0 : ℝ)
private abbrev H (d : ℕ) := homeomorphUnitSphereProd (E d)
private def rad (b : C(S d, ℝ)) (θ : S d) := (b θ / (2 * Real.pi)^d) ^ (1 / (d : ℝ))
private def subgraph (b : C(S d, ℝ)) := {p : S d × R | p.2.val < rad b p.1}

omit [NeZero d] in
private lemma cr (b : C(S d, ℝ)) : Continuous (rad b) :=
  (Real.continuous_rpow_const (q := 1 / (d : ℝ)) (by positivity)).comp
    (b.continuous.div_const _)

private lemma mem (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) (x : ({0}ᶜ : Set (E d))) :
    x.val ∈ region b ↔ ‖x.val‖ < rad b ((H d x).1) := by
  have hx : x.val ≠ 0 := x.property
  have hn := norm_pos_iff.mpr hx
  have hd := NeZero.pos d
  simp only [region, mem_ofPred_eq, symbol, dite_eq_right hx, rad, one_div]
  rw [Real.lt_rpow_inv_iff_of_pos hn.le (div_nonneg (hb _) (by positivity)) (by positivity),
    Real.rpow_natCast, lt_div_iff₀ (by positivity), lt_div_iff₀ (by positivity),
    one_mul, mul_pow, mul_comm]

private lemma pre (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) :
    Subtype.val ⁻¹' region b = (H d) ⁻¹' subgraph b := by
  ext x
  rw [mem_preimage, mem b hb]
  change _ ↔ ‖x.val‖ / 1 < _
  rw [div_one]

private lemma op (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) : IsOpen (region b) := by
  have ho := (isClosed_singleton (X := E d) (x := 0)).isOpen_compl
  have he : region b ⊆ ({0}ᶜ : Set (E d)) := by
    rintro x hx (rfl : x = 0)
    simp [region,symbol] at hx; norm_num at hx
  rw [← inter_eq_self_of_subset_left he, ← Subtype.range_coe (s := ({0}ᶜ : Set (E d))), ← image_preimage_eq_inter_range]
  apply ho.isOpenMap_subtype_val
  rw [pre b hb]
  exact (isOpen_lt (continuous_subtype_val.comp continuous_snd)
    ((cr b).comp continuous_fst)).preimage (H d).continuous

private lemma vol (A : Set (E d)) (ha : MeasurableSet A) :
    volume A = ((area d).prod (Measure.volumeIoiPow (d-1)))
      ((H d).symm ⁻¹' (Subtype.val ⁻¹' A)) := by
  have mp := MeasurePreserving.symm (H d).toMeasurableEquiv
    (volume : Measure (E d)).measurePreserving_homeomorphUnitSphereProd
  have eq := mp.measure_preimage (measurable_subtype_coe ha).nullMeasurableSet
  rw [(MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E d)).compl).comap_apply,
    image_preimage_eq_inter_range, Subtype.range_coe] at eq
  rw [show A ∩ ({0}ᶜ : Set (E d)) = A \ {0} from rfl, measure_sdiff_null (measure_singleton _)] at eq
  simpa [H, area, E] using eq.symm

theorem boundary : Specs.boundary := by
  intro d _ b hb
  rw [vol _ measurableSet_frontier,
    isClosed_singleton.isOpen_compl.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
      continuous_subtype_val, pre b hb, ← Homeomorph.preimage_frontier]
  simp only [← preimage_comp, Homeomorph.self_comp_symm, preimage_id]
  rw [Measure.prod_apply measurableSet_frontier]
  suffices ∀ θ : S d, Measure.volumeIoiPow (d-1)
      (Prod.mk θ ⁻¹' frontier (subgraph b)) = 0 by simp [this]
  intro θ
  apply withDensity_absolutelyContinuous
  rw [(MeasurableEmbedding.subtype_coe measurableSet_Ioi).comap_apply]
  apply measure_mono_null _ (measure_singleton (rad b θ))
  rintro _ ⟨r,hr,rfl⟩
  exact frontier_lt_subset_eq (continuous_subtype_val.comp continuous_snd)
    ((cr b).comp continuous_fst) hr

private lemma slice (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) (θ : S d) :
    Measure.volumeIoiPow (d-1) (Prod.mk θ ⁻¹' subgraph b) =
      ENNReal.ofReal (b θ / (d * (2 * Real.pi)^d)) := by
  have hd := NeZero.pos d
  by_cases h : 0 < rad b θ
  · change Measure.volumeIoiPow (d-1) (Iio (⟨rad b θ,h⟩ : R)) = _
    rw [Measure.volumeIoiPow_apply_Iio, Nat.sub_add_cancel hd,
      ← Nat.cast_add_one, Nat.sub_add_cancel hd]
    simp only [rad, one_div]
    rw [Real.rpow_inv_natCast_pow (div_nonneg (hb θ) (by positivity)) (NeZero.ne d), div_div, mul_comm]
  · have he : Prod.mk θ ⁻¹' subgraph b = ∅ := by
      ext r
      exact iff_of_false (fun hr => h (lt_trans r.property hr)) (notMem_empty _)
    have hz : b θ = 0 := (hb θ).eq_or_lt.resolve_right (fun hp => h (by unfold rad; positivity)) |>.symm
    simp [he,hz]

theorem polar : Specs.polar := by
  intro d _ b hb
  rw [Measure.real, vol _ (op b hb).measurableSet, pre b hb]
  simp only [← preimage_comp, Homeomorph.self_comp_symm, preimage_id]
  have hs : IsOpen (subgraph b) := isOpen_lt (continuous_subtype_val.comp continuous_snd)
    ((cr b).comp continuous_fst)
  rw [Measure.prod_apply hs.measurableSet]
  simp_rw [slice b hb]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((b.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := area d)).div_const _) (Eventually.of_forall fun θ => div_nonneg (hb θ) (by positivity)),
    integral_div, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg hb) (by positivity))]

private def line (θ : S 1) : ℝ ≃ₗᵢ[ℝ] E 1 :=
  let f := LinearIsometry.toSpanSingleton ℝ (E 1)
    (show ‖θ.val‖ = 1 by simp [S])
  LinearIsometryEquiv.ofSurjective f
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap)
      (by simp [E])).mp f.injective)

theorem dimensionOne : Specs.dimensionOne := by
  have : Countable (S 1) := by
    obtain ⟨θ⟩ : Nonempty (S 1) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
    have hf : (sphere (0 : ℝ) 1).Finite := by rw [Real.sphere_eq_pair 0 zero_le_one]; simp
    apply Set.Countable.to_subtype
    apply (hf.image (line θ)).countable.mono
    intro x hx
    exact ⟨(line θ).symm x, by simpa [S] using hx, (line θ).apply_symm_apply x⟩
  apply Measure.ext_of_singleton
  intro θ
  rw [area, Measure.toSphere_apply' _ (measurableSet_singleton _), image_singleton]
  have he : Ioo (0 : ℝ) 1 • ({θ.val} : Set (E 1)) = line θ '' Ioo (0 : ℝ) 1 := by
    rw [← image2_smul, image2_singleton_right]
    rfl
  rw [he, LinearIsometryEquiv.image_eq_preimage_symm, (line θ).symm.measurePreserving.measure_preimage measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo]
  simp [E]

private abbrev coord (d : ℕ) := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)
private def U (b : C(S d, ℝ)) := (coord d).symm ⁻¹' region b

private lemma bounded (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) :
    Bornology.IsBounded (U b) := by
  obtain ⟨C,hC⟩ := (isCompact_range (cr b)).bddAbove
  apply ((isCompact_closedBall (0 : E d) C).image (coord d).continuous).isBounded.subset
  intro x hx
  have hx' : (coord d).symm x ∈ region b := hx
  have hn : (coord d).symm x ≠ 0 := by
    intro h
    rw [h] at hx'
    norm_num [region,symbol] at hx'
  refine ⟨_, ?_, (coord d).apply_symm_apply x⟩
  rw [mem_closedBall, dist_zero_right]
  exact ((mem b hb ⟨_,hn⟩).mp hx').le.trans (hC (mem_range_self _))

omit [NeZero d] in
private lemma scale (b : C(S d, ℝ)) (x : E d) {t : ℝ} (ht : 0 < t) :
    symbol b (t • x) = symbol b x / t^d := by
  by_cases hx : x = 0
  · simp [hx,symbol]
  have hy := smul_ne_zero ht.ne' hx
  have he : (H d ⟨t • x,hy⟩).1 = (H d ⟨x,hx⟩).1 := by
    apply Subtype.ext
    change (1 : ℝ) • ‖t • x‖⁻¹ • t • x = (1 : ℝ) • ‖x‖⁻¹ • x
    rw [norm_smul, Real.norm_of_nonneg ht.le, mul_inv_rev, one_smul, one_smul, smul_smul,
      mul_assoc, inv_mul_cancel₀ ht.ne', mul_one]
  unfold H at he
  simp only [symbol, dite_eq_right hy, dite_eq_right hx, he, norm_smul, Real.norm_of_nonneg ht.le]
  rw [div_div, ← mul_pow, mul_comm t ‖x‖, ← mul_assoc (2 * Real.pi)]

omit [NeZero d] in
private lemma nested (b : C(S d, ℝ)) {x y : ℝ} (hx : 0 < x) (h : x ≤ y) :
    x • U b ⊆ y • U b := by
  have hy := hx.trans_le h
  rintro _ ⟨v,hv,rfl⟩
  refine ⟨(x/y) • v, ?_, by dsimp only; rw [smul_smul, mul_div_cancel₀ _ hy.ne']⟩
  change 1 < symbol b ((coord d).symm _)
  rw [map_smul, scale _ _ (div_pos hx hy), lt_div_iff₀ (by positivity), one_mul]
  exact lt_of_le_of_lt (pow_le_one₀ (by positivity) ((div_le_one hy).mpr h)) hv


private def grid (t : ℝ) (k : Freq d) : Fin d → ℝ := t • (fun i => (k i : ℝ))
omit [NeZero d] in
private lemma grid_inj {t : ℝ} (ht : 0 < t) : Function.Injective (grid (d := d) t) := by
  intro k l h
  funext i
  have hi : t * (k i : ℝ) = t * (l i : ℝ) := congrFun h i
  exact_mod_cast mul_left_cancel₀ ht.ne' hi

omit [NeZero d] in
private lemma grid_range (t : ℝ) :
    range (grid (d := d) t) = t • (↑(Submodule.span ℤ (range (Pi.basisFun ℝ (Fin d)))) :
      Set (Fin d → ℝ)) := by
  ext v
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨fun i => (k i : ℝ), ?_, rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem]
    intro i
    exact ⟨k i, by simp⟩
  · rintro ⟨w,hw,rfl⟩
    rw [SetLike.mem_coe, Module.Basis.mem_span_iff_repr_mem] at hw
    simp only [Pi.basisFun_repr, mem_range] at hw
    choose k hk using hw
    exact ⟨k, congrArg (fun z : Fin d → ℝ => t • z) (funext hk)⟩

private lemma scaledAbove (b : C(S d, ℝ)) {s : ℝ} (hs : 0 < s) :
    above b s = grid (s ^ (1 / (d : ℝ))) ⁻¹' U b := by
  ext k
  change s < symbol b (point k) ↔
    1 < symbol b ((coord d).symm ((s ^ (1 / (d : ℝ))) • (fun i => (k i : ℝ))))
  rw [map_smul, scale _ _ (by positivity), lt_div_iff₀ (by positivity), one_mul,
    one_div, Real.rpow_inv_natCast_pow hs.le (NeZero.ne d)]
  rfl

private lemma finite_grid (b : C(S d, ℝ)) (hb : ∀ θ, 0 ≤ b θ) {t : ℝ} (ht : 0 < t) :
    (grid t ⁻¹' U b).Finite := by
  obtain ⟨C,hC⟩ := (bounded b hb).subset_closedBall 0
  obtain ⟨N,hN⟩ := exists_nat_gt (C/t)
  apply (Set.Finite.pi' (fun _ : Fin d => Set.finite_Icc (-(N : ℤ)) (N : ℤ))).subset
  intro k hk i
  have h := hC hk
  rw [mem_closedBall, dist_zero_right] at h
  have hi := (norm_le_pi_norm (grid t k) i).trans h
  change ‖t * (k i : ℝ)‖ ≤ C at hi
  rw [norm_mul, Real.norm_of_nonneg ht.le, Real.norm_eq_abs, mul_comm] at hi
  have ha := abs_le.mp (((le_div_iff₀ ht).mpr hi).trans hN.le)
  exact_mod_cast ha

theorem counting : Specs.counting := by
  intro d _ b hb
  constructor
  · intro s hs
    rw [scaledAbove b hs]
    refine ⟨finite_grid b hb (by positivity), ?_⟩
    ext k
    change (coord d).symm ((s ^ (1 / (d : ℝ))) • (fun i => (k i : ℝ))) ∈ region b ↔ _
    rw [map_smul]
    rfl
  have mp : MeasurePreserving (coord d).symm volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hf : volume (frontier (U b)) = 0 := by
    unfold U
    exact (congrArg (volume : Measure (Fin d → ℝ))
      ((coord d).symm.toHomeomorph.preimage_frontier (region b)).symm).trans
        ((mp.measure_preimage measurableSet_frontier.nullMeasurableSet).trans (boundary b hb))
  have hm := (op b hb).measurableSet
  have hv : volume.real (U b) = volume.real (region b) :=
    congrArg ENNReal.toReal (mp.measure_preimage hm.nullMeasurableSet)
  have hl := tendsto_card_div_pow_atTop_volume' (U b) (bounded b hb)
    (mp.measurable hm) hf (fun _ _ => nested b)
  rw [hv, polar b hb] at hl
  have hd := NeZero.pos d
  refine (hl.comp (tendsto_rpow_neg_nhdsGT_zero
    (y := -(1 / (d : ℝ))) (by apply neg_neg_of_pos; positivity))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  simp only [Function.comp_apply, Real.rpow_neg hs.le, inv_inv, Fintype.card_fin, inv_pow,
    Nat.card_coe_set_eq]
  rw [← grid_range, scaledAbove b hs, ← image_preimage_eq_inter_range,
    ncard_image_of_injective _ (grid_inj (by positivity)), one_div,
    Real.rpow_inv_natCast_pow hs.le (NeZero.ne d), div_inv_eq_mul, mul_comm]

end IndexGeometry.AN10.StarRegion
