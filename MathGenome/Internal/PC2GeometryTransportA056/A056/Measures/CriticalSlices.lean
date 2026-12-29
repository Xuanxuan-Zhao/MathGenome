import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.JacobianData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CriticalSlices
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.AN18_C02_FIBER_MEASURABILITY
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BorelRemainders
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.RademacherPart
import Mathlib.LinearAlgebra.Matrix.SchurComplement

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace A056
variable {n k : ℕ} {U S : Set (E n)} {f : E n → E k}
-- Identity on the orthogonal complement and multiplication by 1+a along a unit w.
private def stretch (w : E k) (a : ℝ) : E k →ₗ[ℝ] E k :=
  LinearMap.id + (innerSL ℝ w).toLinearMap.smulRight (a • w)

private lemma det_stretch {w : E k} (hw : ‖w‖ = 1) (a : ℝ) :
    LinearMap.det (stretch w a) = 1 + a := by
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have he : LinearMap.toMatrix b b (stretch w a) =
      1 + Matrix.replicateCol Unit (a • w).ofLp * Matrix.replicateRow Unit w.ofLp := by
    ext i j
    simp [stretch, LinearMap.toMatrix_apply, b, Matrix.mul_apply, Matrix.one_apply,
      EuclideanSpace.inner_single_right, mul_comm, mul_assoc]
  rw [← LinearMap.det_toMatrix b, he,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  have h : w.ofLp ⬝ᵥ w.ofLp = 1 := by
    have hh := real_inner_self_eq_norm_sq w
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hh
    simpa [hw] using hh
  simp [dotProduct_smul, h]

-- Compare integrals via the identity from the completed space to its Borel version.
private lemma borel_le_upper (g : E k → ℝ≥0∞) :
    (∫⁻ y, g y ∂euclideanVolume k) ≤ upperIntegral (lebesgueVolume k) g := by
  let j : NullMeasurableSpace (E k) (euclideanVolume k) → E k := id
  have hj : Measurable j := fun _ hs => hs.nullMeasurableSet
  have he : Measure.map j (lebesgueVolume k) = euclideanVolume k := by
    ext s hs
    rw [Measure.map_apply hj hs]
    rfl
  have h := lintegral_map_le g (μ := lebesgueVolume k) hj.aemeasurable
  rw [he] at h
  exact h.trans (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => lintegral_mono hu)

private lemma relabel_bound (hk : 1 ≤ k) (hkn : k ≤ n) (hm : MeasurableSet S)
    (T : E k →ₗ[ℝ] E k) (ht : T.det ≠ 0) {L : ℝ≥0}
    (hl : LipschitzOnWith L (T ∘ f) S) :
    (∫⁻ y, H (↑(n-k) : ℝ) (fiber S f y) ∂euclideanVolume k) ≤
      ENNReal.ofReal |T.det⁻¹| * (ω k * ω (n-k) / ω n * (L : ℝ≥0∞)^k) *
        euclideanVolume n S := by
  let g := fun y => H (↑(n-k) : ℝ) (fiber S (T ∘ f) y)
  have hg := (fiber_measurability hk hkn (U := S) (f := T ∘ f)
    (fun _ _ => ⟨L, S, self_mem_nhdsWithin, hl⟩) Subset.rfl hm.nullMeasurableSet).2
  have he := Measure.map_linearMap_addHaar_eq_smul_addHaar (euclideanVolume k) ht
  have hgm : AEMeasurable g (Measure.map T (euclideanVolume k)) := by
    rw [he]
    exact hg.smul_measure _
  have ht' : Function.Injective T := (T.equivOfDetNeZero ht).injective
  have eq : (fun y => H (↑(n-k) : ℝ) (fiber S f y)) = fun y => g (T y) := by
    funext y
    simp [g, fiber, ht'.eq_iff]
  rw [eq, ← lintegral_map' hgm T.continuous_of_finiteDimensional.measurable.aemeasurable,
    he, lintegral_smul_measure, smul_eq_mul, mul_assoc (ENNReal.ofReal _)]
  have hb := slicing_bound hk (n-k) hl
  rw [Nat.add_sub_of_le hkn, H_eq_euclideanVolume] at hb
  exact mul_le_mul_right ((borel_le_upper g).trans hb) _

open TopologicalSpace ContinuousLinearMap

private lemma left_null (A : E n →L[ℝ] E k) (ha : ¬ Function.Surjective A) :
    ∃ v, adjoint A v = 0 ∧ v ≠ 0 := by
  have hn : (adjoint A).ker ≠ ⊥ := by
    intro he
    have ht := Submodule.orthogonal_eq_bot_iff.mp (A.orthogonal_range.trans he)
    exact ha (LinearMap.range_eq_top.mp ht)
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  exact ⟨v, LinearMap.mem_ker.mp hv, hne⟩

private lemma small_direction_aux (B : E k →L[ℝ] E n) (v : E k)
    (hz : B v = 0) (hne : v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {w : ℕ → Metric.sphere (0 : E k) 1} (hw : DenseRange w) :
    ∃ i, ‖B (w i)‖ < ε := by
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : E k) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  let V := {z : Metric.sphere (0 : E k) 1 | ‖B z.val‖ < ε}
  have ho : IsOpen V := isOpen_lt (B.continuous.comp continuous_subtype_val).norm continuous_const
  have hn : V.Nonempty := by
    refine ⟨⟨_, hu⟩, ?_⟩
    change ‖B (‖v‖⁻¹ • v)‖ < ε
    rw [map_smul, hz, smul_zero, norm_zero]
    exact hε
  obtain ⟨i, hi⟩ := hw.exists_mem_open ho hn
  exact ⟨i, hi⟩

private lemma stretch_lip {w : E k} (hw : ‖w‖ = 1) {a ε : ℝ} (ha : 0 ≤ a)
    (he : (1+a)*(ε+ε) = 1) {L : ℝ≥0} (hl : LipschitzOnWith L f S)
    (hd : ∀ x ∈ S, ‖adjoint (fderiv ℝ f x) w‖ < ε)
    (hr : ∀ x ∈ S, ∀ y ∈ S, ‖f y - f x - fderiv ℝ f x (y-x)‖ ≤ ε * ‖y-x‖) :
    LipschitzOnWith (NNReal.sqrt (L^2+1)) (stretch w a ∘ f) S := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy x hx => ?_
  have hb := hl.dist_le_mul y hy x hx
  rw [dist_eq_norm, dist_eq_norm] at hb
  simp only [Function.comp_apply, dist_eq_norm, ← map_sub, Real.coe_sqrt,
    NNReal.coe_add, NNReal.coe_pow, NNReal.coe_one]
  let z := f y - f x
  let u := fderiv ℝ f x (y-x)
  have hp : |⟪w,z⟫| ≤ (ε+ε)*‖y-x‖ := by
    calc
      _ = |⟪w,z-u⟫ + ⟪w,u⟫| := by rw [inner_sub_right w z u, sub_add_cancel]
      _ ≤ |⟪w,z-u⟫| + |⟪w,u⟫| := abs_add_le _ _
      _ ≤ ε * ‖y-x‖ + ε * ‖y-x‖ := by
        apply add_le_add
        · exact (abs_real_inner_le_norm w (z-u)).trans (by rw [hw, one_mul]; exact hr x hx y hy)
        · unfold u
          rw [← adjoint_inner_left]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hd x hx).le (norm_nonneg _))
      _ = _ := (add_mul _ _ _).symm
  have hs := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1+a by positivity)
  rw [← mul_assoc, he, one_mul] at hs
  have hs' := pow_le_pow_left₀ (by positivity) hs 2
  rw [mul_pow, sq_abs] at hs'
  have hb' : ‖z‖^2 ≤ (L:ℝ)^2 * ‖y-x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  change ‖z + ⟪w,z⟫ • (a • w)‖ ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), norm_add_sq_real, real_inner_smul_right,
    real_inner_smul_right, real_inner_comm w z, norm_smul, norm_smul, hw,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, mul_one, mul_pow, sq_abs]
  nlinarith [sq_nonneg ⟪w,z⟫]

private def critical (S : Set (E n)) (f : E n → E k) :=
  {x ∈ S | DifferentiableAt ℝ f x ∧ ¬ Function.Surjective (fderiv ℝ f x)}

-- Disjointize the countable cover indexed by remainder patch and approximate null direction.
private lemma pieces (hk : 1 ≤ k) (hu : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hm : MeasurableSet S) (hs : S ⊆ U) {L : ℝ≥0} (hl : LipschitzOnWith L f S)
    (a : ℝ) (ha : 0 ≤ a) :
    ∃ P : ℕ → Set (E n), (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧
      critical S f ⊆ ⋃ i, P i ∧ (⋃ i, P i) ⊆ S ∧
      ∀ i, ∃ T : E k →ₗ[ℝ] E k, T.det = 1+a ∧
        LipschitzOnWith (NNReal.sqrt (L^2+1)) (T ∘ f) (P i) := by
  have : NeZero k := ⟨by omega⟩
  let W := Metric.sphere (0 : E k) 1
  have : Nonempty W := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let w := denseSeq W
  let ε := 1 / (2*(1+a))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨R, hmR, hR, hr⟩ := exists_borel_remainder_cover hu hf hε
  let V := fun j : ℕ => {x | ‖adjoint (fderiv ℝ f x) (w j).val‖ < ε}
  let Q := fun i : ℕ => (S ∩ R (Nat.unpair i).1) ∩ V (Nat.unpair i).2
  have hmQ (i) : MeasurableSet (Q i) := by
    refine (hm.inter (hmR _)).inter ?_
    have hc : Continuous (fun A : E n →L[ℝ] E k =>
        ‖adjoint A (w (Nat.unpair i).2).val‖) := by fun_prop
    exact (isOpen_lt hc continuous_const).measurableSet.preimage (measurable_fderiv ℝ f)
  refine ⟨disjointed Q, MeasurableSet.disjointed hmQ, disjoint_disjointed Q, ?_, ?_, ?_⟩
  · rw [iUnion_disjointed]
    rintro x ⟨hx, hd, hn⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hR.symm.subset ⟨hs hx, hd⟩)
    obtain ⟨v, hz, hne⟩ := left_null _ hn
    obtain ⟨j, hj⟩ := small_direction_aux _ v hz hne hε (denseRange_denseSeq W)
    refine mem_iUnion.mpr ⟨Nat.pair i j, ?_⟩
    simp only [Q, Nat.unpair_pair]
    exact ⟨⟨hx, hi⟩, hj⟩
  · rw [iUnion_disjointed]
    exact iUnion_subset fun _ _ hx => hx.1.1
  · intro i
    let v := (w (Nat.unpair i).2).val
    have hv : ‖v‖ = 1 := by simp [Metric.mem_sphere, v]
    refine ⟨stretch v a, det_stretch hv a, LipschitzOnWith.mono ?_ (disjointed_subset Q i)⟩
    exact stretch_lip hv ha (ε := ε) (by
      unfold ε
      have : 0 < 1+a := by positivity
      field_simp
      ring) (hl.mono fun _ hx => hx.1.1) (fun _ hx => hx.2)
        (fun x hx y hy => hr _ x hx.1.2 y hy.1.2)

private lemma critical_patch (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : IsOpen U) (hf : LocallyLipschitzOn U f)
    (hm : MeasurableSet S) (hs : S ⊆ U) {L : ℝ≥0} (hl : LipschitzOnWith L f S)
    (hfin : euclideanVolume n S ≠ ∞) :
    ∀ᵐ y ∂euclideanVolume k, H (↑(n-k) : ℝ) (fiber (critical S f) f y) = 0 := by
  choose P hp hd hc hs' ht using fun j : ℕ =>
    pieces hk hu hf hm hs hl j (Nat.cast_nonneg j)
  -- A common Borel superset lets us take the limit without a separate rank measurability lemma.
  let D := ⋂ j, ⋃ i, P j i
  have hmD : MeasurableSet D := MeasurableSet.iInter fun j => MeasurableSet.iUnion (hp j)
  have sub (j) : D ⊆ ⋃ i, P j i := iInter_subset _ j
  have hD : D ⊆ U := (sub 0).trans ((hs' 0).trans hs)
  let M := H (X := E n) (↑(n-k) : ℝ)
  let C := ω k * ω (n-k) / ω n * (NNReal.sqrt (L^2+1) : ℝ≥0∞)^k
  have hC : C * euclideanVolume n S ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.div_ne_top
      (ENNReal.mul_ne_top (ω_lt_top k).ne (ω_lt_top _).ne) (ω_pos n).ne')
      (ENNReal.pow_ne_top (ENNReal.coe_ne_top))) hfin
  have bound (j : ℕ) : (∫⁻ y, M (fiber D f y) ∂euclideanVolume k) ≤
      (↑(j+1) : ℝ≥0∞)⁻¹ * (C * euclideanVolume n S) := by
    let g := fun i y => M (fiber (P j i) f y)
    have hg (i) : AEMeasurable (g i) (euclideanVolume k) :=
      (fiber_measurability hk hkn hf
        ((subset_iUnion (P j) i).trans ((hs' j).trans hs)) (hp j i).nullMeasurableSet).2
    calc
      _ ≤ ∫⁻ y, ∑' i, g i y ∂euclideanVolume k := by
        refine lintegral_mono fun y => le_trans (measure_mono ?_)
          (measure_iUnion_le (μ := M) (fun i => fiber (P j i) f y))
        intro x hx
        obtain ⟨i, hi⟩ := mem_iUnion.mp (sub j hx.1)
        exact mem_iUnion.mpr ⟨i, hi, hx.2⟩
      _ = ∑' i, ∫⁻ y, g i y ∂euclideanVolume k := lintegral_tsum hg
      _ ≤ ∑' i, (↑(j+1) : ℝ≥0∞)⁻¹ * C * euclideanVolume n (P j i) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        obtain ⟨T, he, hT⟩ := ht j i
        have hb := relabel_bound hk hkn (hp j i) T (by rw [he]; positivity) hT
        rw [he, abs_of_pos (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
          add_comm (1 : ℝ), ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_natCast, ENNReal.ofReal_one] at hb
        simpa only [Nat.cast_add, Nat.cast_one] using hb
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion (hd j) (hp j), mul_assoc]
        exact mul_le_mul_right (mul_le_mul_right (measure_mono (hs' j)) _) _
  have htend := ENNReal.Tendsto.mul_const
    (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (Or.inr hC)
  rw [zero_mul] at htend
  have hz := le_zero_iff.mp (ge_of_tendsto htend (Eventually.of_forall bound))
  have hae := (lintegral_eq_zero_iff'
    (fiber_measurability hk hkn hf hD hmD.nullMeasurableSet).2).mp hz
  filter_upwards [hae] with y hy
  exact measure_mono_null (t := fiber D f y)
    (fun x hx => ⟨(subset_iInter hc) hx.1, hx.2⟩) hy

theorem criticalSlices {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {U : Set (E n)} {f : E n → E k} (hu : IsOpen U) (hf : LocallyLipschitzOn U f) :
    ∀ᵐ y ∂euclideanVolume k,
      H (↑(n-k) : ℝ) (fiber {x ∈ U | DifferentiableAt ℝ f x ∧
        ¬ Function.Surjective (fderiv ℝ f x)} f y) = 0 ∧
      H (↑(n-k) : ℝ) (fiber {x ∈ U | ¬ DifferentiableAt ℝ f x} f y) = 0 := by
  apply Eventually.and
  · let p := fun T : Set (E n) =>
      ∀ᵐ y ∂euclideanVolume k, H (↑(n-k) : ℝ) (fiber T f y) = 0
    apply (HereditarilyLindelofSpace.isLindelof (critical U f)).induction_on (p := p)
    · intro A B hab hb
      filter_upwards [hb] with y hy
      exact measure_mono_null (t := fiber B f y) (fun x hx => ⟨hab hx.1, hx.2⟩) hy
    · intro C hc hC
      filter_upwards [(ae_ball_iff hc).mpr hC] with y hy
      have := hc.to_subtype
      refine measure_mono_null (t := ⋃ T : C, fiber T.val f y) ?_
        (measure_iUnion_null fun T => hy T T.property)
      rintro x ⟨hx, he⟩
      obtain ⟨T, ht, hx⟩ := mem_sUnion.mp hx
      exact mem_iUnion.mpr ⟨⟨T, ht⟩, hx, he⟩
    · intro x hx
      obtain ⟨L, V, hv, hl⟩ := hf hx.1
      rw [hu.nhdsWithin_eq hx.1] at hv
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hv (hu.mem_nhds hx.1))
      refine ⟨critical (Metric.ball x r) f, ?_, critical_patch hk hkn hu hf
        Metric.isOpen_ball.measurableSet (hb.trans inter_subset_right)
        (hl.mono (hb.trans inter_subset_left)) measure_ball_lt_top.ne⟩
      exact mem_of_superset (inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x hr))) fun _ hz => ⟨hz.2, hz.1.2⟩
  · apply ae_null_fiber hk hkn hf (fun _ hx => hx.1)
    have h := (ae_restrict_iff' hu.measurableSet).mp (rademacherPart hu hf).1
    rw [ae_iff] at h
    refine measure_mono_null ?_ h
    exact fun x hx hn => hx.2 (hn hx.1)

end A056
