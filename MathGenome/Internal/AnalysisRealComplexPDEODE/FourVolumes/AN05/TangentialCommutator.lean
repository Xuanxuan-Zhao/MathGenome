import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Function.L2Space
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.TangentialCommutator
import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Convex.Integral
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace FourVolumes.AN05.Tangential
variable {d m n : ℕ} {a ε : ℝ} {ρ : X d → ℝ} {K : Set (X d)}

local instance : IsLocallyFiniteMeasure (μ d a) := by unfold μ; infer_instance

theorem strip_meas : MeasurableSet (strip d a) :=
  measurable_snd measurableSet_Ioo

theorem mp (a : ℝ) (y : X d) :
    MeasurePreserving (fun p : Chart d => (p.1 - y, p.2)) (μ d a) (μ d a) := by
  have h := ((measurePreserving_sub_right (volume : Measure (X d)) y).prod
    (MeasurePreserving.id (volume : Measure ℝ))).restrict_preimage (strip_meas (a := a) (d := d))
  exact h

theorem joint (a ε : ℝ) (ν : Measure (X d)) [IsProbabilityMeasure ν] :
    MeasurePreserving (fun r : Chart d × X d => shift r.1 ε r.2) ((μ d a).prod ν) (μ d a) := by
  have hm : Measurable (fun r : Chart d × X d => shift r.1 ε r.2) := by
    unfold shift
    fun_prop
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs)]
  calc
    _ = ∫⁻ _ : X d, μ d a s ∂ν := by
      apply lintegral_congr
      intro z
      exact (mp a (ε • z)).measure_preimage hs.nullMeasurableSet
    _ = _ := by simp

theorem translate_limit {v : Field d m} (hv : MemLp v 2 (μ d a)) :
    Tendsto (fun y : X d => eLpNorm (fun p : Chart d => v (p.1-y,p.2) - v p) 2 (μ d a))
      (𝓝 0) (𝓝 0) := by
  let u := hv.toLp v
  let f : X d → C(Chart d, Chart d) := fun y => ⟨fun p => (p.1-y,p.2), by fun_prop⟩
  have hf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun q : X d × Chart d => (q.2.1 - q.1, q.2.2))
    fun_prop)
  let g := fun y => Lp.compMeasurePreserving (f y) (mp a y) u
  have hg : Continuous g := (continuous_const (y := u)).compMeasurePreservingLp hf
    (mp a) (by norm_num)
  have eq (y : X d) : ‖g y - u‖ₑ =
      eLpNorm (fun p : Chart d => v (p.1-y,p.2) - v p) 2 (μ d a) := by
    rw [Lp.enorm_def]
    apply eLpNorm_congr_ae
    exact (Lp.coeFn_sub _ _).trans (((Lp.coeFn_compMeasurePreserving u (mp a y)).trans
      ((mp a y).quasiMeasurePreserving.ae hv.coeFn_toLp)).sub hv.coeFn_toLp)
  simp_rw [← eq]
  have hz : ‖g 0 - u‖ₑ = 0 := by simp [eq]
  exact hz ▸ (hg.sub continuous_const).enorm.tendsto 0

theorem mean_bound {ν : Measure (X d)} [IsProbabilityMeasure ν]
    {g : Chart d → X d → Fiber m} (hg : AEStronglyMeasurable (Function.uncurry g) ((μ d a).prod ν))
    {b : ℝ≥0∞} (hb : ∀ᵐ z ∂ν, eLpNorm (fun p => g p z) 2 (μ d a) ≤ b) :
    eLpNorm (fun p => ∫ z, g p z ∂ν) 2 (μ d a) ≤ b := by
  have hp : 1 ≤ (2 : ℝ≥0∞) := by norm_num
  have h0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have ht : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hq := ENNReal.toReal_pos h0 ht
  have powEq {α : Type} [MeasurableSpace α] {nu : Measure α} {f : α → Fiber m}
      (hf : AEStronglyMeasurable f nu) :
      (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ≥0∞).toReal ∂nu) = eLpNorm f 2 nu ^ (2 : ℝ≥0∞).toReal := by
    rw [eLpNorm_eq_eLpNorm' h0 ht hf, lintegral_rpow_enorm_eq_rpow_eLpNorm' hq]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal h0 ht
    (show AEStronglyMeasurable (fun p => ∫ z, g p z ∂ν) (μ d a) from hg.integral_prod_right'), one_div]
  refine le_trans (b := (b ^ (2 : ℝ≥0∞).toReal) ^ (2 : ℝ≥0∞).toReal⁻¹)
    (ENNReal.rpow_le_rpow ?_ (inv_nonneg.mpr hq.le)) (ENNReal.rpow_rpow_inv hq.ne' b).le
  calc
    _ ≤ ∫⁻ p, ∫⁻ z, ‖g p z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂ν ∂μ d a := by
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_left] with p hp'
      rw [powEq (f := g p) hp']
      exact ENNReal.rpow_le_rpow ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_enorm_le_eLpNorm_one.trans (eLpNorm_le_eLpNorm_of_exponent_le hp))) hq.le
    _ = ∫⁻ z, ∫⁻ p, ‖g p z‖ₑ ^ (2 : ℝ≥0∞).toReal ∂μ d a ∂ν :=
      lintegral_lintegral_swap (hg.enorm.pow_const _)
    _ ≤ ∫⁻ _z, b ^ (2 : ℝ≥0∞).toReal ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [hg.prodMk_right, hb] with z hz h
      rw [powEq (f := fun p => g p z) hz]
      exact ENNReal.rpow_le_rpow h hq.le
    _ = _ := by simp

def law (ρ : X d → ℝ) := (volume : Measure (X d)).withDensity fun z => ENNReal.ofReal (ρ z)

theorem Kernel.prob (h : Kernel ρ) : IsProbabilityMeasure (law ρ) := by
  constructor
  unfold law
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (h.1.continuous.integrable_of_hasCompactSupport h.2.1)
      (Eventually.of_forall h.2.2.1), h.2.2.2, ENNReal.ofReal_one]

theorem Kernel.mean (h : Kernel ρ) (ε : ℝ) (v : Field d m) (p : Chart d) :
    J ρ ε v p = ∫ z, v (shift p ε z) ∂law ρ := by
  unfold law J
  rw [integral_withDensity_eq_integral_toReal_smul h.1.continuous.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [fun z => ENNReal.toReal_ofReal (h.2.2.1 z)]

theorem contraction (h : Kernel ρ) (ε : ℝ) {v : Field d m} (hv : MemLp v 2 (μ d a)) :
    MemLp (J ρ ε v) 2 (μ d a) ∧ eLpNorm (J ρ ε v) 2 (μ d a) ≤ eLpNorm v 2 (μ d a) := by
  let := h.prob
  have hm := (hv.comp_measurePreserving (joint a ε (law ρ))).aestronglyMeasurable
  have eq : J ρ ε v = fun p => ∫ z, v (shift p ε z) ∂law ρ := funext (h.mean ε v)
  rw [eq]
  have hb := mean_bound (g := fun p z => v (shift p ε z)) (a := a) (ν := law ρ) hm
    (b := eLpNorm v 2 (μ d a)) (Eventually.of_forall fun z =>
      (eLpNorm_comp_measurePreserving hv.aestronglyMeasurable (mp a (ε • z))).le)
  exact ⟨hb.trans_lt hv.eLpNorm_lt_top, hb⟩

theorem slice_mem {ν : Measure (X d)} [IsProbabilityMeasure ν] {v : Field d m}
    (hv : MemLp v 2 (μ d a)) (ε : ℝ) :
    ∀ᵐ p ∂μ d a, Integrable (fun z => v (shift p ε z)) ν := by
  have hg := hv.comp_measurePreserving (joint a ε ν)
  filter_upwards [hg.aestronglyMeasurable.prodMk_left, ((memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg).prod_right_ae]
    with p hp hsq
  exact ((memLp_two_iff_integrable_sq_norm hp).mpr hsq).integrable (by norm_num)


theorem small_shifts {R : ℝ} (hR : 0 < R) {S : Set (X d)} (hs : IsCompact S) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ z ∈ S, ε • z ∈ closedBall (0 : X d) R := by
  obtain ⟨C,hC⟩ := hs.isBounded.exists_norm_le
  have ht : Tendsto (fun ε : ℝ => ‖ε‖ * C) (𝓝[>] 0) (𝓝 0) := by
    have ht := ((continuous_id.norm.mul (continuous_const (y := C))).tendsto (0 : ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    change Tendsto (fun ε : ℝ => ‖ε‖ * C) (𝓝[>] 0) (𝓝 (‖(0:ℝ)‖ * C)) at ht
    rwa [norm_zero, zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hR)] with ε he z hz
  rw [mem_closedBall, dist_zero_right, norm_smul]
  exact (mul_le_mul_of_nonneg_left (hC z hz) (norm_nonneg ε)).trans (le_of_lt he)

theorem J_limit (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) :
    Vanishes a (fun ε => J ρ ε v - v) := by
  let := h.prob
  refine ⟨Eventually.of_forall fun ε => (contraction h ε hv).1.sub hv, ?_⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  obtain ⟨δ, hd, hs⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp (translate_limit hv) b hb)
  filter_upwards [small_shifts hd h.2.1] with ε he
  have eq : J ρ ε v - v =ᵐ[μ d a] fun p => ∫ z, v (shift p ε z) - v p ∂law ρ := by
    filter_upwards [slice_mem (ν := law ρ) hv ε] with p hp
    rw [Pi.sub_apply, h.mean, integral_sub hp (integrable_const _), integral_const,
      probReal_univ, one_smul]
  rw [eLpNorm_congr_ae eq]
  apply mean_bound (g := fun p z => v (shift p ε z) - v p)
  · exact (hv.comp_measurePreserving (joint a ε (law ρ))).aestronglyMeasurable.sub
      (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
  · apply (ae_withDensity_iff h.1.continuous.measurable.ennreal_ofReal).mpr
    refine Eventually.of_forall fun z hz => hs (he z (subset_closure ?_))
    intro hzero
    exact hz (by simp [hzero])

theorem Vanishes.add {f g : ℝ → Field d n} (hf : Vanishes a f) (hg : Vanishes a g) :
    Vanishes a (fun ε => f ε + g ε) := by
  refine ⟨(hf.1.and hg.1).mono fun ε h => h.1.add h.2, ?_⟩
  have h := hf.2.add hg.2
  rw [zero_add] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => zero_le) (fun _ => eLpNorm_add_le (by norm_num))

theorem Vanishes.neg {f : ℝ → Field d n} (hf : Vanishes a f) :
    Vanishes a (fun ε => -f ε) := by
  refine ⟨hf.1.mono fun ε h => h.neg, ?_⟩
  simp only [eLpNorm_neg]
  exact hf.2

theorem Vanishes.sum {ι : Type} (s : Finset ι) {f : ι → ℝ → Field d n}
    (hf : ∀ i, Vanishes a (f i)) : Vanishes a (fun ε => ∑ i ∈ s, f i ε) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Vanishes, MemLp]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).add ih

def act (c : Coeff d m n) (v : Field d m) : Field d n := fun p => c p (v p)

theorem act_bound {c : Coeff d m n} (hc : BoundedZero a c) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ v : Field d m, MemLp v 2 (μ d a) →
      eLpNorm (act c v) 2 (μ d a) ≤ C * eLpNorm v 2 (μ d a) := by
  obtain ⟨M,hM⟩ := hc.2
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_lt_top, fun v hv =>
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul ?_ ?_ _⟩
  · have hm : AEStronglyMeasurable c (μ d a) := hc.1.aestronglyMeasurable strip_meas
    exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hm.prodMk hv.aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp
    exact ((c p).le_opNorm (v p)).trans (mul_le_mul_of_nonneg_right (hM p hp) (norm_nonneg _))

theorem zeroOrder : Expected.zeroOrder := by
  intro d m n a _ K _ ρ h c hc
  obtain ⟨C,hC,hb⟩ := act_bound hc
  have ha (v : Field d m) (hv : MemLp v 2 (μ d a)) : MemLp (act c v) 2 (μ d a) :=
    (hb v hv).trans_lt (ENNReal.mul_lt_top hC hv.eLpNorm_lt_top)
  constructor
  · refine ⟨C+C, ENNReal.add_lt_top.mpr ⟨hC,hC⟩, Eventually.of_forall fun ε v hv => ?_⟩
    obtain ⟨hj,hl⟩ := contraction h ε hv.1
    obtain ⟨hk,hr⟩ := contraction h ε (ha v hv.1)
    refine ⟨(ha _ hj).sub hk, ?_⟩
    change eLpNorm (act c (J ρ ε v) - J ρ ε (act c v)) _ _ ≤ _
    rw [add_mul]
    exact (eLpNorm_sub_le (by norm_num)).trans
      (add_le_add ((hb _ hj).trans (mul_le_mul_right hl C)) (hr.trans (hb _ hv.1)))
  · intro v hv
    have hj := J_limit h hv.1
    have hk := J_limit h (ha v hv.1)
    have ht : Vanishes a (fun ε => act c (J ρ ε v - v)) := by
      refine ⟨hj.1.mono fun ε he => ha _ he, ?_⟩
      have lim := ENNReal.Tendsto.const_mul (a := C) hj.2 (Or.inr hC.ne)
      rw [mul_zero] at lim
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
        (Eventually.of_forall fun _ => zero_le) (hj.1.mono fun ε he => hb _ he)
    have eq : (fun ε => lower ρ c ε v) =
        fun ε => act c (J ρ ε v - v) + -(J ρ ε (act c v) - act c v) := by
      funext ε p
      simp only [lower, act, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, map_sub]
      abel
    rw [eq]
    exact ht.add hk.neg

theorem output_limit
    (ha : 0 < a) (hK : IsCompact K) (h : Kernel ρ) {B : Fin d → Coeff d m n}
    {c : Coeff d m n} (hB : ∀ i, Estimate a K (comm ρ (B i) i)) (hc : BoundedZero a c)
    {v : Field d m} {w : Field d n} (hv : Localized a K v) (hw : MemLp w 2 (μ d a)) :
    Vanishes a (fun ε => output ρ B c v w ε - w) := by
  have hz := (zeroOrder ha hK h hc).2 v hv
  have hi := Vanishes.sum Finset.univ (f := fun i ε => comm ρ (B i) i ε v)
    (fun i => (hB i).2 v hv)
  have he : (fun ε => output ρ B c v w ε - w) =
      fun ε => (J ρ ε w - w) + lower ρ c ε v + ∑ i, comm ρ (B i) i ε v := by
    funext ε
    unfold output
    abel
  rw [he]
  exact ((J_limit h hw).add hz).add hi


/-- Normalized difference representation. The volume of the compact averaging
region is absorbed in the matrix kernel. -/
def DifferenceForm (a : ℝ) (K : Set (X d)) (T : ℝ → Field d m → Field d n) : Prop :=
  ∃ (ν : Measure (X d)) (_ : IsProbabilityMeasure ν) (S : Set (X d)),
    IsCompact S ∧ (∀ᵐ z ∂ν, z ∈ S) ∧ ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
    ∃ k : Chart d → X d → Mat m n, Continuous (Function.uncurry k) ∧
      (∀ p, ∀ z ∈ S, ‖k p z‖ ≤ C) ∧ ∀ v, Localized a K v →
        T ε v =ᵐ[μ d a] fun p => ∫ z, k p z (v (shift p ε z) - v p) ∂ν

theorem diff_bound {ν : Measure (X d)} [IsProbabilityMeasure ν]
    {v : Field d m} (hv : MemLp v 2 (μ d a)) {k : Chart d → X d → Mat m n}
    (hk : Continuous (Function.uncurry k)) {C : ℝ} {b : ℝ≥0∞}
    (hz : ∀ᵐ z ∂ν, (∀ p, ‖k p z‖ ≤ C) ∧
      eLpNorm (fun p => v (shift p ε z) - v p) 2 (μ d a) ≤ b) :
    eLpNorm (fun p => ∫ z, k p z (v (shift p ε z) - v p) ∂ν) 2 (μ d a) ≤ ENNReal.ofReal C * b := by
  have hm : AEStronglyMeasurable (Function.uncurry
      (fun p z => k p z (v (shift p ε z) - v p))) ((μ d a).prod ν) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk
        ((hv.comp_measurePreserving (joint a ε ν)).aestronglyMeasurable.sub
          (hv.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))
  apply mean_bound hm
  filter_upwards [hz, hm.prodMk_right] with z h hmz
  exact (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmz
    (g := fun p => v (shift p ε z) - v p)
    (Eventually.of_forall fun p => ((k p z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (h.1 p) (norm_nonneg _))) 2).trans
        (mul_le_mul_right h.2 _)

theorem DifferenceForm.estimate {T : ℝ → Field d m → Field d n} (h : DifferenceForm a K T) :
    Estimate a K T := by
  obtain ⟨ν, hν, S, hS, hs, C, hc⟩ := h
  have bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ v, Localized a K v →
      MemLp (T ε v) 2 (μ d a) ∧ eLpNorm (T ε v) 2 (μ d a) ≤
        (ENNReal.ofReal C + ENNReal.ofReal C) * eLpNorm v 2 (μ d a) := by
    filter_upwards [hc] with ε he v hv
    obtain ⟨k,hk,hb,heq⟩ := he
    have aux : eLpNorm (T ε v) 2 (μ d a) ≤
        ENNReal.ofReal C * (eLpNorm v 2 (μ d a) + eLpNorm v 2 (μ d a)) := by
      rw [eLpNorm_congr_ae (heq v hv)]
      apply diff_bound hv.1 hk
      filter_upwards [hs] with z hz
      refine ⟨fun p => hb p z hz, ?_⟩
      have eq := eLpNorm_comp_measurePreserving (p := 2) hv.1.aestronglyMeasurable
        (mp a (ε • z))
      exact (eLpNorm_sub_le (f := v ∘ fun p => (p.1 - ε • z, p.2)) (g := v)
        (by norm_num)).trans (add_le_add eq.le le_rfl)
    rw [mul_add, ← add_mul] at aux
    exact ⟨aux.trans_lt (ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩) hv.1.eLpNorm_lt_top), aux⟩
  refine ⟨⟨_, ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩, bound⟩,
    fun v hv => ⟨bound.mono fun ε he => (he v hv).1, ?_⟩⟩
  apply ENNReal.tendsto_nhds_zero.mpr
  intro b hb
  obtain ⟨δ,hd,hδ⟩ := nhds_basis_closedBall.eventually_iff.mp
    (ENNReal.tendsto_nhds_zero.mp (translate_limit hv.1) (b / (ENNReal.ofReal C + 1))
      (ENNReal.div_pos hb.ne' (by finiteness)).bot_lt)
  filter_upwards [hc, small_shifts hd hS] with ε he hd'
  obtain ⟨k,hk,hb',heq⟩ := he
  rw [eLpNorm_congr_ae (heq v hv)]
  refine (diff_bound hv.1 hk (C := C) (b := b / (ENNReal.ofReal C + 1)) ?_).trans ?_
  · filter_upwards [hs] with z hz
    exact ⟨fun p => hb' p z hz, hδ (hd' z hz)⟩
  · rw [mul_comm]
    exact (mul_le_mul_right (show ENNReal.ofReal C ≤ ENNReal.ofReal C + 1 by simp) _).trans
      (ENNReal.div_mul_cancel (by positivity) (by finiteness)).le


variable {b : Coeff d m n}

/- Reflect about the value at the nearest endpoint. On the strip both
arguments coincide with the original point. -/
set_option maxHeartbeats 1000000 in
theorem reflect_coeff (ha : 0 < a) (hb : RegularUpTo a K b) :
    ∃ g : Coeff d m n, (∀ p ∈ K ×ˢ Icc (-a) 0, ContDiffAt ℝ 1 g p) ∧
      ∀ p ∈ strip d a, g p = b p := by
  obtain ⟨U,hU,hK,hb,D,hD,hd⟩ := hb
  let P : Chart d → Chart d := fun p => (p.1, max (-a) (min p.2 0))
  let R : Chart d → Chart d := fun p => (2:ℝ) • P p - p
  let g : Coeff d m n := fun p => (2:ℝ) • b (P p) - b (R p)
  let L : Chart d →L[ℝ] Chart d := (ContinuousLinearMap.fst ℝ (X d) ℝ).prod 0
  let M := (2:ℝ) • L - ContinuousLinearMap.id ℝ (Chart d)
  let E := fun p => (2:ℝ) • (D (P p)).comp L - (D (R p)).comp M
  have mid (p : Chart d) (hp : p.2 ∈ Icc (-a) 0) : P p = p ∧ R p = p := by
    have e : P p = p := by simp [P,min_eq_left hp.2,max_eq_right hp.1]
    exact ⟨e, by simp [R,e,two_smul]⟩
  have same (p : Chart d) (hp : p.2 ∈ Icc (-a) 0) : g p = b p := by
    unfold g; rw [(mid p hp).1,(mid p hp).2]; module
  refine ⟨g,?_,fun p hp => same p (Ioo_subset_Icc_self hp)⟩
  intro x hx
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds (hK hx.1))
  let B := closedBall x.1 r
  let S := B ×ˢ Icc (-a) 0
  let T := ball x.1 r ×ˢ Ioo (-a) 0
  have cl : closure T = S := by
    unfold T; rw [closure_prod_eq, closure_ball _ hr.ne', closure_Ioo (by linarith : -a ≠ 0)]
  have sub : S ⊆ U ×ˢ Icc (-a) 0 := prod_mono hu Subset.rfl
  have ts : T ⊆ S := cl ▸ subset_closure
  have dt (p) (hp : p ∈ T) := hd p ⟨hu (ball_subset_closedBall hp.1),hp.2⟩
  have ds (p) (hp : p ∈ S) : HasFDerivWithinAt b (D p) S p := by
    rw [← cl]
    apply hasFDerivWithinAt_closure_of_tendsto_fderiv
      (fun y hy => (dt y hy).differentiableAt.differentiableWithinAt)
      ((convex_ball _ _).prod (convex_Ioo _ _)) (isOpen_ball.prod isOpen_Ioo)
    · rw [cl]
      exact fun y hy => (hb y (sub hy)).mono (ts.trans sub)
    · apply ((hD p (sub hp)).mono (ts.trans sub)).tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with y hy
      exact (dt y hy).fderiv.symm
  let W := B ×ˢ Icc (-(2*a)) a
  have pmap : MapsTo P W S := by
    intro p hp
    exact ⟨hp.1,le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  have rmap : MapsTo R W S := by
    intro p hp
    refine ⟨by simpa [R,P,two_smul] using hp.1,?_⟩
    obtain ⟨h1,h2⟩ := hp.2
    change 2 * max (-a) (min p.2 0) - p.2 ∈ Icc (-a) 0
    simp only [mem_Icc,max_def,min_def]
    split_ifs <;> constructor <;> linarith
  have pc : Continuous P := continuous_fst.prodMk (continuous_const.max (continuous_snd.min continuous_const))
  have rc : Continuous R := (pc.const_smul (2:ℝ)).sub continuous_id
  have ec : ContinuousOn E W :=
    (((hD.comp pc.continuousOn (pmap.mono_right sub)).clm_comp continuousOn_const).const_smul
      (2:ℝ)).sub ((hD.comp rc.continuousOn (rmap.mono_right sub)).clm_comp continuousOn_const)
  let V := ball x.1 r ×ˢ Ioo (-(2*a)) a
  have vw : V ⊆ W := prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have vo : IsOpen V := isOpen_ball.prod isOpen_Ioo
  obtain ⟨hx1,hx2⟩ := hx.2
  refine contDiffAt_one_iff.mpr ⟨E,V,vo.mem_nhds ⟨mem_ball_self hr,by constructor <;> linarith⟩,
    ec.mono vw,?_⟩
  intro p hp
  have inside : HasFDerivWithinAt g (E p) S p := by
    by_cases hs : p ∈ S
    · have e : E p = D p := by
        simp only [E,(mid p hs.2).1,(mid p hs.2).2]
        apply ContinuousLinearMap.ext
        intro y
        simp [M]
      rw [e]
      exact (ds p hs).congr (fun y hy => same y hy.2) (same p hs.2)
    · exact HasFDerivWithinAt.of_notMem_closure (by
        rwa [(show IsClosed S from isClosed_closedBall.prod isClosed_Icc).closure_eq])
  have outside (I : Set ℝ) (hi : IsClosed I) (hw : B ×ˢ I ⊆ W) (c : ℝ)
      (he : ∀ y ∈ B ×ˢ I, P y = (y.1,c)) :
      HasFDerivWithinAt g (E p) (B ×ˢ I) p := by
    by_cases hs : p ∈ B ×ˢ I
    · have dp : HasFDerivWithinAt P L (B ×ˢ I) p :=
        (hasFDerivAt_fst.prodMk (hasFDerivAt_const (𝕜 := ℝ) c p)).hasFDerivWithinAt.congr
          (fun y hy => he y hy) (he p hs)
      have dr : HasFDerivWithinAt R M (B ×ˢ I) p :=
        (dp.const_smul (2:ℝ)).sub (hasFDerivAt_id p).hasFDerivWithinAt
      exact (((ds _ (pmap (hw hs))).comp p dp (pmap.mono_left hw)).const_smul (2:ℝ)).sub
        ((ds _ (rmap (hw hs))).comp p dr (rmap.mono_left hw))
    · exact HasFDerivWithinAt.of_notMem_closure (by
        rwa [(isClosed_closedBall.prod hi).closure_eq])
  have lo := outside (Icc (-(2*a)) (-a)) isClosed_Icc
    (prod_mono Subset.rfl (Icc_subset_Icc le_rfl (by linarith))) (-a)
    (fun y hy => by simp [P,max_eq_left ((min_le_left _ _).trans hy.2.2)])
  have up := outside (Icc 0 a) isClosed_Icc
    (prod_mono Subset.rfl (Icc_subset_Icc (by linarith) le_rfl)) 0
    (fun y hy => by simp [P,min_eq_right hy.2.1,max_eq_right (by linarith : -a ≤ 0)])
  apply ((inside.union lo).union up).hasFDerivAt
  apply mem_of_superset (vo.mem_nhds hp)
  intro y hy
  obtain ⟨h1,h2⟩ := hy.2
  have h3 := ball_subset_closedBall hy.1
  rcases le_total y.2 (-a) with h|h
  · exact Or.inl (Or.inr ⟨h3,h1.le,h⟩)
  rcases le_total y.2 0 with k|k
  · exact Or.inl (Or.inl ⟨h3,h,k⟩)
  exact Or.inr ⟨h3,k,h2.le⟩


set_option maxHeartbeats 600000 in
theorem cutoff_coeff (hK : IsCompact K) (hb : ∀ p ∈ K ×ˢ Icc (-a) 0, ContDiffAt ℝ 1 b p) :
    ∃ (g : Coeff d m n) (r : ℝ), 0 < r ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ p ∈ cthickening r (K ×ˢ Icc (-a) 0), g p = b p := by
  let S := K ×ˢ Icc (-a) 0
  have hS : IsCompact S := hK.prod isCompact_Icc
  let U := {p | ContDiffAt ℝ 1 b p}
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun p hp =>
    (show ContDiffAt ℝ 1 b p from hp).eventually (by simp)
  obtain ⟨δ,hδ,hs⟩ := hS.exists_cthickening_subset_open hU (fun p hp =>
    show ContDiffAt ℝ 1 b p from hb p hp)
  obtain ⟨χ,hχ,_,hsupp,hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := 1) (isOpen_thickening (δ := δ) (E := S)) isClosed_cthickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) S)
  have ht : tsupport χ ⊆ cthickening δ S := by
    unfold tsupport
    rw [hsupp]
    exact closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  refine ⟨fun p => χ p • b p, δ / 2, half_pos hδ, ?_, ?_, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro p
    by_cases hp : p ∈ tsupport χ
    · exact (hχ.contDiffAt.smul (show ContDiffAt ℝ 1 b p from hs (ht hp)))
    · apply (contDiffAt_const (c := (0 : Mat m n))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp] with q hq
      have hh : χ q = (0 : ℝ) := hq
      rw [hh]; ext v j; simp
  · exact (show HasCompactSupport χ from hS.cthickening.of_isClosed_subset
      (isClosed_tsupport _) ht).smul_right (f' := b)
  · intro p hp
    simp [(hχ1 p).mp hp]

def Extendible (a : ℝ) (K : Set (X d)) (b : Coeff d m n) : Prop :=
  ∃ (g : Coeff d m n) (r : ℝ), 0 < r ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
    ∀ p ∈ strip d a, p ∈ cthickening r (K ×ˢ Icc (-a) 0) → g p = b p

theorem extend_coeff (hK : IsCompact K) (hb : SmoothNear a K b) :
    ∃ (g : Coeff d m n) (r : ℝ), 0 < r ∧ ContDiff ℝ 1 g ∧ HasCompactSupport g ∧
      ∀ p ∈ cthickening r (K ×ˢ Icc (-a) 0), g p = b p :=
  cutoff_coeff hK (fun p hp => (hb p hp).of_le (by simp))

theorem SmoothNear.extendible (hb : SmoothNear a K b) (hK : IsCompact K) :
    Extendible a K b := by
  obtain ⟨g,r,hr,hg,hc,he⟩ := extend_coeff hK hb
  exact ⟨g,r,hr,hg,hc,fun p _ => he p⟩

theorem RegularUpTo.extendible (hb : RegularUpTo a K b) (ha : 0 < a) (hK : IsCompact K) :
    Extendible a K b := by
  obtain ⟨f,hf,he⟩ := reflect_coeff ha hb
  obtain ⟨g,r,hr,hg,hc,heq⟩ := cutoff_coeff hK hf
  exact ⟨g,r,hr,hg,hc,fun p hp hq => (heq p hq).trans (he p hp)⟩

theorem open_strip : IsOpen (strip d a) := isOpen_Ioo.preimage continuous_snd

def kernelMat (ρ : X d → ℝ) (b : Coeff d m n) (i : Fin d) (ε : ℝ)
    (p : Chart d) (z : X d) : Mat m n :=
  (ε⁻¹ * fderiv ℝ ρ z (axis i)) • (b p - b (shift p ε z)) +
    ρ z • db b i (shift p ε z)

theorem kernel_cont (h : Kernel ρ) (hb : ContDiff ℝ 1 b) (i : Fin d) (ε : ℝ) :
    Continuous (Function.uncurry (kernelMat ρ b i ε)) := by
  have h₁ := h.1.continuous_fderiv (by simp)
  have h₂ := hb.continuous_fderiv one_ne_zero
  have h₃ := h.1.continuous
  have h₄ := hb.continuous
  have hq : Continuous (fun r : Chart d × X d => shift r.1 ε r.2) :=
    (continuous_fst.fst.sub ((continuous_const (y := ε)).smul continuous_snd)).prodMk continuous_fst.snd
  exact ((continuous_const.mul ((h₁.comp continuous_snd).clm_apply continuous_const)).smul
    ((h₄.comp continuous_fst).sub (h₄.comp hq))).add
    ((h₃.comp continuous_snd).smul ((h₂.comp hq).clm_apply continuous_const))

theorem shift_dist (p : Chart d) (ε : ℝ) (z : X d) :
    dist p (shift p ε z) = ‖ε • z‖ := by
  rw [Prod.dist_eq]; simp [shift]

theorem kernel_bound (h : Kernel ρ) (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b)
    (i : Fin d) {S : Set (X d)} (hs : IsCompact S) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ p, ∀ z ∈ S, ‖kernelMat ρ b i ε p z‖ ≤ C := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hbc hb one_ne_zero
  let g := fun z => ‖fderiv ℝ ρ z (axis i)‖ * L * ‖z‖ + ‖ρ z‖ * (L * ‖(axis i, (0:ℝ))‖)
  have hg : Continuous g := by
    exact ((((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).norm.mul
      continuous_const).mul continuous_id.norm).add (h.1.continuous.norm.mul continuous_const)
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨C, fun ε he p z hz => ?_⟩
  apply le_trans _ ((le_abs_self (g z)).trans (hC z hz))
  unfold kernelMat g db
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, norm_mul, norm_inv]
  apply add_le_add
  · apply (mul_le_mul_of_nonneg_left (hL.norm_sub_le p (shift p ε z)) (by positivity :
      0 ≤ ‖ε‖⁻¹ * ‖fderiv ℝ ρ z (axis i)‖)).trans
    rw [← dist_eq_norm_sub, shift_dist, norm_smul, Real.norm_of_nonneg he.le]
    field_simp
    exact le_rfl
  · exact mul_le_mul_of_nonneg_left (((fderiv ℝ b _).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hL) (norm_nonneg _))) (norm_nonneg _)

theorem kernel_zero_outside (b : Coeff d m n) (ρ : X d → ℝ) (i : Fin d) (ε : ℝ)
    (p : Chart d) {z : X d} (hz : z ∉ tsupport ρ) : kernelMat ρ b i ε p z = 0 := by
  have h₁ := image_eq_zero_of_notMem_tsupport hz
  have h₂ : fderiv ℝ ρ z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_fderiv_subset ℝ h))
  ext v j; simp [kernelMat, h₁, h₂]

set_option maxHeartbeats 600000 in
theorem kernel_cancel (h : Kernel ρ) (hb : ContDiff ℝ 1 b) (i : Fin d) (he : ε ≠ 0)
    (p : Chart d) : (∫ z, kernelMat ρ b i ε p z) = 0 := by
  let g := fun z => ε⁻¹ • (b p - b (shift p ε z))
  have hs : ContDiff ℝ 1 (shift p ε) :=
    (contDiff_const.sub ((contDiff_const (c := ε)).smul contDiff_id)).prodMk contDiff_const
  have hg : ContDiff ℝ 1 g :=
    (contDiff_const (c := ε⁻¹)).smul (contDiff_const.sub (hb.comp hs))
  have hd (z) : fderiv ℝ g z (axis i) = db b i (shift p ε z) := by
    have hq := (((hasFDerivAt_id (𝕜 := ℝ) z).const_smul ε).const_sub p.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) p.2 z)
    have h' := (((hb.differentiable one_ne_zero (shift p ε z)).hasFDerivAt.comp z hq).const_sub
      (b p)).const_smul ε⁻¹
    change HasFDerivAt g _ z at h'
    rw [h'.fderiv]
    simp only [smul_apply, neg_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, zero_apply]
    rw [show (-(ε • axis i), (0:ℝ)) = -(ε • (axis i, (0:ℝ))) by simp [Prod.smul_mk],
      map_neg, neg_neg, map_smul, inv_smul_smul₀ he]
    rfl
  have hc : HasCompactSupport (fun z => fderiv ℝ ρ z (axis i)) :=
    (h.2.1.fderiv ℝ).comp_left (g := fun L : X d →L[ℝ] ℝ => L (axis i)) rfl
  have hi : Integrable (fun z => fderiv ℝ ρ z (axis i) • g z) := by
    exact (((h.1.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hg.continuous).integrable_of_hasCompactSupport (hc.smul_right (f' := g))
  have hj : Integrable (fun z => ρ z • fderiv ℝ g z (axis i)) := by
    exact (h.1.continuous.smul ((hg.continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport
        (h.2.1.smul_right (f' := fun z => fderiv ℝ g z (axis i)))
  have hk : Integrable (fun z => ρ z • g z) :=
    (h.1.continuous.smul hg.continuous).integrable_of_hasCompactSupport
      (h.2.1.smul_right (f' := g))
  have ibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hi hj hk
    (fun z _ => h.1.differentiable (by simp) z) (fun z _ => hg.differentiable one_ne_zero z)
  have eq : kernelMat ρ b i ε p =
      fun z => fderiv ℝ ρ z (axis i) • g z + ρ z • fderiv ℝ g z (axis i) := by
    funext z
    rw [hd]
    simp only [kernelMat, g, smul_smul, mul_comm]
  rw [eq, integral_add hi hj, ibp, add_neg_cancel]

open ProbabilityTheory

theorem Kernel.pos (h : Kernel ρ) : volume (tsupport ρ) ≠ 0 := by
  intro hzero
  have e : (∫ z in tsupport ρ, ρ z) = ∫ z, ρ z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hz => image_eq_zero_of_notMem_tsupport hz
  rw [Measure.restrict_eq_zero.mpr hzero, integral_zero_measure, h.2.2.2] at e
  exact zero_ne_one e

theorem Kernel.norm_integral (h : Kernel ρ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X d → E) (hf : ∀ z ∉ tsupport ρ, f z = 0) :
    (∫ z, (volume (tsupport ρ)).toReal • f z ∂cond volume (tsupport ρ)) = ∫ z, f z := by
  rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul,
    setIntegral_eq_integral_of_forall_compl_eq_zero hf, ENNReal.toReal_inv,
    inv_smul_smul₀ (ENNReal.toReal_pos h.pos h.2.1.isCompact.measure_lt_top.ne).ne']

theorem applied_integrable {ν : Measure (X d)} {k : X d → Mat m n} {f : X d → Fiber m}
    (hk : Continuous k) {C : ℝ} (hb : ∀ᵐ z ∂ν, ‖k z‖ ≤ C) (hf : Integrable f ν) :
    Integrable (fun z => k z (f z)) ν := by
  refine (hf.norm.const_mul C).mono'
    ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hk.aestronglyMeasurable.prodMk hf.aestronglyMeasurable)) ?_
  filter_upwards [hb] with z hz
  exact ((k z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))


theorem subtract_constant {ν : Measure (X d)} [IsProbabilityMeasure ν]
    {k : X d → Mat m n} {f : X d → Fiber m} (hk : Continuous k) {C : ℝ}
    (hb : ∀ᵐ z ∂ν, ‖k z‖ ≤ C) (hf : Integrable f ν) (v : Fiber m)
    (hz : (∫ z, k z ∂ν) = 0) :
    (∫ z, k z (f z - v) ∂ν) = ∫ z, k z (f z) ∂ν := by
  have hi : Integrable k ν := Integrable.of_bound hk.aestronglyMeasurable C hb
  simp_rw [map_sub]
  rw [integral_sub (applied_integrable hk hb hf)
    (applied_integrable hk hb (integrable_const _)), ← ContinuousLinearMap.integral_apply hi,
    hz, zero_apply, sub_zero]

theorem replace_coeff {r : ℝ} (hr : 0 < r) {g : Coeff d m n}
    (hg : ∀ p ∈ strip d a, p ∈ cthickening r (K ×ˢ Icc (-a) 0) → g p = b p)
    (i : Fin d) {v : Field d m} (hv : Localized a K v)
    (h : Kernel ρ) (he : ∀ z ∈ tsupport ρ, ε • z ∈ closedBall (0 : X d) r) :
    ∀ᵐ p ∂μ d a, ∀ᵐ z ∂ProbabilityTheory.cond volume (tsupport ρ),
      kernelMat ρ b i ε p z (v (shift p ε z)) = kernelMat ρ g i ε p z (v (shift p ε z)) := by
  let ν := ProbabilityTheory.cond volume (tsupport ρ)
  have : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite h.pos
    h.2.1.isCompact.measure_lt_top.ne
  filter_upwards [Measure.ae_ae_of_ae_prod ((joint a ε ν).quasiMeasurePreserving.ae hv.2),
    ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp ht
  filter_upwards [hp, ae_cond_mem (μ := volume) (isClosed_tsupport ρ).measurableSet] with z hz hs
  let q := shift p ε z
  by_cases hq : q.1 ∈ K
  · have hq' : q ∈ K ×ˢ Icc (-a) 0 := ⟨hq, Ioo_subset_Icc_self ht⟩
    have hpeq := hg p ht (mem_cthickening_of_dist_le p q r _ hq'
      ((shift_dist p ε z).le.trans (mem_closedBall_zero_iff.mp (he z hs))))
    have eq : g =ᶠ[𝓝 q] b := by
      filter_upwards [closedBall_mem_nhds q hr, open_strip.mem_nhds (show q ∈ strip d a from ht)] with x hx xt
      exact hg x xt (mem_cthickening_of_dist_le x q r _ hq' hx)
    have hder : fderiv ℝ g q = fderiv ℝ b q := eq.fderiv_eq
    unfold kernelMat db
    rw [hpeq, show g (shift p ε z) = _ from eq.eq_of_nhds, hder]
  · have hvz : v (shift p ε z) = 0 := hz hq
    simp [hvz]

set_option maxHeartbeats 250000 in
theorem estimate_extendible (h : Kernel ρ) (hb : Extendible a K b) (i : Fin d) :
    Estimate a K (comm ρ b i) := by
  refine DifferenceForm.estimate (T := comm ρ b i) ?_
  obtain ⟨g,r,hr,hg,hgc,heq⟩ := hb
  let S := tsupport ρ
  let ν := ProbabilityTheory.cond volume S
  let V := (volume S).toReal
  have hS : IsCompact S := h.2.1
  have hn : IsProbabilityMeasure ν := cond_isProbabilityMeasure_of_finite h.pos hS.measure_lt_top.ne
  have hs : ∀ᵐ z ∂ν, z ∈ S := ae_cond_mem hS.measurableSet
  obtain ⟨C,hC⟩ := kernel_bound h hg hgc i hS
  refine ⟨ν, hn, S, hS, hs, ‖V‖ * C, ?_⟩
  filter_upwards [small_shifts hr hS, self_mem_nhdsWithin] with ε he he'
  change 0 < ε at he'
  let k : Chart d → X d → Mat m n := fun p z => V • kernelMat ρ g i ε p z
  have hk : Continuous (Function.uncurry k) :=
    (kernel_cont h hg i ε).const_smul V
  have hkb (p) (z) (hz : z ∈ S) : ‖k p z‖ ≤ ‖V‖ * C := by
    unfold k
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hC ε he' p z hz) (norm_nonneg _)
  refine ⟨k,hk,hkb,fun v hv => ?_⟩
  filter_upwards [slice_mem (ν := ν) hv.1 ε, replace_coeff hr heq i hv h he] with p hp hp'
  have hz : (∫ z, k p z ∂ν) = 0 :=
    (h.norm_integral (kernelMat ρ g i ε p) (fun z hz => kernel_zero_outside g ρ i ε p hz)).trans
      (kernel_cancel h hg i he'.ne' p)
  have hk' := hk.comp ((continuous_const (y := p)).prodMk (continuous_id (X := X d)))
  have hbound : ∀ᵐ z ∂ν, ‖k p z‖ ≤ ‖V‖ * C := hs.mono fun z hz => hkb p z hz
  refine Eq.trans ?_ (subtract_constant (k := k p) (ν := ν) (C := ‖V‖ * C) (f := fun z => v (shift p ε z)) hk' hbound hp (v p) hz).symm
  let F := fun z => kernelMat ρ b i ε p z (v (shift p ε z))
  change (∫ z, F z) = _
  refine (h.norm_integral F (by intro z hz; simp [F, kernel_zero_outside b ρ i ε p hz])).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hp'] with z hz'
  change V • F z = V • (kernelMat ρ g i ε p z (v (shift p ε z)))
  exact congrArg (fun x : Fiber n => V • x) hz'

abbrev ν (ρ : X d → ℝ) := ProbabilityTheory.cond volume (tsupport ρ)
abbrev mass (ρ : X d → ℝ) := (volume (tsupport ρ)).toReal

theorem Kernel.probS (h : Kernel ρ) : IsProbabilityMeasure (ν ρ) :=
  cond_isProbabilityMeasure_of_finite h.pos h.2.1.isCompact.measure_lt_top.ne

def shear (d : ℕ) (ε : ℝ) : Chart d × X d → Chart d × X d :=
  fun r => (shift r.1 ε r.2, r.2)

@[simp] theorem shift_inv (p : Chart d) (z : X d) (ε : ℝ) :
    shift (shift p (-ε) z) ε z = p := by simp [shift, sub_neg_eq_add]

theorem shear_mp (a ε : ℝ) (ρ : X d → ℝ) (h : Kernel ρ) :
    MeasurePreserving (shear d ε) ((μ d a).prod (ν ρ)) ((μ d a).prod (ν ρ)) := by
  let := h.probS
  have hm : Measurable (shear d ε) := by unfold shear shift; fun_prop
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  apply lintegral_congr
  intro z
  exact (mp a (ε • z)).measure_preimage (measurable_prodMk_right hs).nullMeasurableSet

def Transfer (a : ℝ) (ρ : X d → ℝ) (f : Field d n) (D : Chart d → X d → Fiber n) : Prop :=
  Integrable f (μ d a) ∧ Integrable (Function.uncurry D) ((μ d a).prod (ν ρ)) ∧
    (∫ p, f p ∂μ d a) = mass ρ • ∫ q, ∫ z, D q z ∂ν ρ ∂μ d a

theorem Transfer.sub (h : Kernel ρ) {f g : Field d n} {D E : Chart d → X d → Fiber n}
    (hf : Transfer a ρ f D) (hg : Transfer a ρ g E) :
    Transfer a ρ (f-g) (fun q z => D q z - E q z) := by
  let := h.probS
  refine ⟨hf.1.sub hg.1, hf.2.1.sub hg.2.1, ?_⟩
  rw [integral_sub' hf.1 hg.1, hf.2.2, hg.2.2, ← smul_sub]
  congr 1
  refine (integral_sub hf.2.1.integral_prod_left hg.2.1.integral_prod_left).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf.2.1.prod_right_ae, hg.2.1.prod_right_ae] with q hq hq'
  exact (integral_sub hq hq').symm

theorem Transfer.sum (h : Kernel ρ) {ι : Type} (s : Finset ι) {f : ι → Field d n}
    {D : ι → Chart d → X d → Fiber n} (hf : ∀ i, Transfer a ρ (f i) (D i)) :
    Transfer a ρ (∑ i ∈ s, f i) (fun q z => ∑ i ∈ s, D i q z) := by
  let := h.probS
  refine ⟨integrable_finsetSum' _ (fun i _ => (hf i).1),
    integrable_finsetSum _ (fun i _ => (hf i).2.1), ?_⟩
  simp only [Finset.sum_apply]
  rw [integral_finsetSum _ (fun i _ => (hf i).1)]
  simp_rw [fun i => (hf i).2.2]
  rw [← Finset.smul_sum, ← integral_finsetSum s (f := fun i q => ∫ z, D i q z ∂ν ρ)
    (fun i _ => (hf i).2.1.integral_prod_left)]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr (fun i : s => (hf i).2.1.prod_right_ae)] with q hq
  exact (integral_finsetSum s (f := fun i => D i q) (fun i hi => hq ⟨i,hi⟩)).symm

theorem transfer_of_kernel (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a))
    {k : Chart d → X d → Mat m n} (hk : Continuous (Function.uncurry k))
    {L : Set (Chart d)} (hL : IsCompact L) (hl : ∀ p ∉ L, ∀ z, k p z = 0)
    {f : Field d n} (hf : ∀ᵐ p ∂μ d a, f p = mass ρ • ∫ z, k p z (v (shift p ε z)) ∂ν ρ) :
    Transfer a ρ f (fun q z => k (shift q (-ε) z) z (v q)) := by
  let := h.probS
  let F := fun r : Chart d × X d => k r.1 r.2 (v (shift r.1 ε r.2))
  let measureP := (μ d a).prod (ν ρ)
  have hi : Integrable F measureP := by
    let S := L ×ˢ tsupport ρ
    have hs : IsCompact S := hL.prod h.2.1.isCompact
    obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hk.continuousOn
    have hm := hv.comp_measurePreserving (joint a ε (ν ρ))
    have hu : IntegrableOn (v ∘ fun r : Chart d × X d => shift r.1 ε r.2) S measureP :=
      (hm.locallyIntegrable (by norm_num)).integrableOn_isCompact hs
    have hr : IntegrableOn F S measureP := by
      refine (hu.norm.const_mul C).mono'
        ((continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hk.aestronglyMeasurable.prodMk hu.aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem hs.measurableSet] with r hr
      exact ((k r.1 r.2).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC r hr) (norm_nonneg _))
    apply (integrable_indicator_iff hs.measurableSet).mpr hr |>.congr
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_cond_mem (μ := volume) (isClosed_tsupport ρ).measurableSet)] with r hr
    by_cases hp : r.1 ∈ L
    · exact indicator_of_mem (show r ∈ S from ⟨hp,hr⟩) _
    · rw [indicator_of_notMem (show r ∉ S from fun h => hp h.1)]
      simp [F,hl _ hp]
  have mp' := shear_mp a (-ε) ρ h
  have hd := (mp'.integrable_comp hi.aestronglyMeasurable).mpr hi
  have eq : F ∘ shear d (-ε) = Function.uncurry (fun q z => k (shift q (-ε) z) z (v q)) := by
    funext r
    simp [Function.uncurry, F, shear]
  rw [eq] at hd
  refine ⟨(hi.integral_prod_left.smul (mass ρ)).congr (hf.mono fun p he => he.symm),hd,?_⟩
  rw [integral_congr_ae hf, integral_smul, ← integral_prod F hi]
  congr 1
  refine Eq.trans ?_ (integral_prod _ hd)
  rw [← eq]
  exact ((integral_map mp'.measurable.aemeasurable (show AEStronglyMeasurable F _ from by rw [mp'.map_eq]; exact hi.aestronglyMeasurable)).symm.trans
    (by rw [mp'.map_eq])).symm

theorem Kernel.recover (h : Kernel ρ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X d → E) (hf : ∀ z ∉ tsupport ρ, f z = 0) :
    mass ρ • (∫ z, f z ∂ν ρ) = ∫ z, f z := by
  rw [← integral_smul]
  exact h.norm_integral f hf

theorem weighted_slice (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) (ε : ℝ) :
    ∀ᵐ p ∂μ d a, Integrable (fun z => ρ z • v (shift p ε z)) (ν ρ) := by
  let := h.probS
  obtain ⟨C,hC⟩ := h.2.1.exists_bound_of_continuous h.1.continuous
  filter_upwards [slice_mem (ν := ν ρ) hv ε] with p hp
  exact hp.bdd_smul C h.1.continuous.aestronglyMeasurable (Eventually.of_forall hC)

theorem transfer_J (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) (ε : ℝ)
    {M : Coeff d m n} (hm : Continuous M) (hc : HasCompactSupport M) :
    Transfer a ρ (fun p => M p (J ρ ε v p))
      (fun q z => ρ z • M (shift q (-ε) z) (v q)) := by
  let k := fun p z => ρ z • M p
  have hk : Continuous (Function.uncurry k) :=
    (h.1.continuous.comp continuous_snd).smul (hm.comp continuous_fst)
  have eq : (fun q z => ρ z • M (shift q (-ε) z) (v q)) =
      fun q z => k (shift q (-ε) z) z (v q) := rfl
  rw [eq]
  refine transfer_of_kernel (ε := ε) h hv hk hc.isCompact ?_ ?_
  · intro p hp z
    ext x j; simp [k,image_eq_zero_of_notMem_tsupport hp]
  filter_upwards [weighted_slice h hv ε] with p hp
  have eq' := h.recover (fun z => ρ z • v (shift p ε z)) (by
    intro z hz; simp [image_eq_zero_of_notMem_tsupport hz])
  unfold J
  rw [← eq', map_smul, ← (M p).integral_comp_comm hp]
  simp only [k, map_smul, smul_apply]


variable {φ : Chart d → ℝ} {b g : Coeff d m n}

theorem transfer_comm (h : Kernel ρ) {v : Field d m} (hv : Localized a K v)
    (i : Fin d) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) (heq : ∀ p ∈ strip d a, p ∈ cthickening r (K ×ˢ Icc (-a) 0) → g p = b p)
    (hs : ∀ z ∈ tsupport ρ, ε • z ∈ closedBall (0 : X d) r)
    (hm : Continuous φ) (hc : HasCompactSupport φ) :
    Transfer a ρ (fun p => φ p • comm ρ b i ε v p)
      (fun q z => φ (shift q (-ε) z) • kernelMat ρ g i ε (shift q (-ε) z) z (v q)) := by
  let := h.probS
  let k := fun p z => φ p • kernelMat ρ g i ε p z
  have hk : Continuous (Function.uncurry k) :=
    (hm.comp continuous_fst).smul (kernel_cont h hg i ε)
  refine transfer_of_kernel (ε := ε) h hv.1 hk hc.isCompact ?_ ?_
  · intro p hp z
    ext x j; simp [k,image_eq_zero_of_notMem_tsupport hp]
  filter_upwards [replace_coeff hr heq i hv h hs] with p hp
  let F := fun z => kernelMat ρ b i ε p z (v (shift p ε z))
  have e := h.recover F (by intro z hz; simp [F, kernel_zero_outside b ρ i ε p hz])
  change φ p • (∫ z, F z) = _
  rw [← e, smul_comm, ← integral_smul]
  congr 1
  apply integral_congr_ae
  filter_upwards [hp] with z hz
  exact congrArg (fun w : Fiber n => φ p • w) hz

def row (b : Coeff d m n) (φ : Chart d → ℝ) (i : Fin d) (p q : Chart d) : Mat m n :=
  fderiv ℝ φ p (axis i,0) • b q + φ p • db b i q

theorem row_cont (hg : ContDiff ℝ 1 g) (hφ : ContDiff ℝ 1 φ) (i : Fin d) :
    Continuous (fun p : Chart d => row g φ i p p) :=
  (((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hg.continuous).add
    (hφ.continuous.smul ((hg.continuous_fderiv one_ne_zero).clm_apply continuous_const))

theorem test_outside {p : Chart d} (hp : p ∉ tsupport φ) : fderiv ℝ φ p = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hp (tsupport_fderiv_subset ℝ h))

theorem row_compact (hc : HasCompactSupport φ) (g : Coeff d m n) (i : Fin d) :
    HasCompactSupport (fun p : Chart d => row g φ i p p) := by
  apply HasCompactSupport.of_support_subset_isCompact hc.isCompact
  intro p hp
  by_contra h
  apply hp
  ext x j
  simp [row,test_outside h,image_eq_zero_of_notMem_tsupport h]

theorem near_eq {r : ℝ} (hr : 0 < r)
    (heq : ∀ p ∈ strip d a, p ∈ cthickening r (K ×ˢ Icc (-a) 0) → g p = b p)
    {p q : Chart d} (ht : p ∈ strip d a) (hq : q ∈ K ×ˢ Icc (-a) 0) (hd : dist p q ≤ r/2) :
    g =ᶠ[𝓝 p] b := by
  filter_upwards [closedBall_mem_nhds p (half_pos hr), open_strip.mem_nhds ht] with x hx xt
  apply heq x xt
  exact mem_cthickening_of_dist_le x q r _ hq ((dist_triangle x p q).trans
    ((add_le_add (mem_closedBall.mp hx) hd).trans (le_of_eq (add_halves r))))

theorem row_eq {p q : Chart d} (h : g =ᶠ[𝓝 q] b) (i : Fin d) :
    row g φ i p q = row b φ i p q := by
  unfold row db
  rw [h.eq_of_nhds,h.fderiv_eq]

theorem transfer_row (h : Kernel ρ) {v : Field d m} (hv : Localized a K v)
    (i : Fin d) (hg : ContDiff ℝ 1 g)
    {r : ℝ} (hr : 0 < r) (heq : ∀ p ∈ strip d a, p ∈ cthickening r (K ×ˢ Icc (-a) 0) → g p = b p)
    (hs : ∀ z ∈ tsupport ρ, ε • z ∈ closedBall (0 : X d) (r/2))
    (hm : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Transfer a ρ (fun p => row b φ i p p (J ρ ε v p))
      (fun q z => ρ z • row g φ i (shift q (-ε) z) (shift q (-ε) z) (v q)) := by
  let := h.probS
  have t := transfer_J h hv.1 ε (row_cont hg hm i) (row_compact hc g i)
  have eq : (fun p => row b φ i p p (J ρ ε v p)) =ᵐ[μ d a]
      (fun p => row g φ i p p (J ρ ε v p)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod ((joint a ε (ν ρ)).quasiMeasurePreserving.ae hv.2),
      ae_restrict_mem (strip_meas (a := a) (d := d))] with p hp ht
    by_cases hh : g =ᶠ[𝓝 p] b
    · rw [row_eq hh]
    have hvp : J ρ ε v p = 0 := by
      have eq := h.recover (fun z => ρ z • v (shift p ε z)) (by
        intro z hz; simp [image_eq_zero_of_notMem_tsupport hz])
      unfold J
      rw [← eq]
      suffices (∫ z, ρ z • v (shift p ε z) ∂ν ρ) = 0 by rw [this, smul_zero]
      apply integral_eq_zero_of_ae
      filter_upwards [hp, ae_cond_mem (μ := volume) (isClosed_tsupport ρ).measurableSet] with z hz hz'
      have hq : (shift p ε z).1 ∉ K := fun hq => hh (near_eq hr heq (q := shift p ε z) ht
        ⟨hq,Ioo_subset_Icc_self ht⟩ ((shift_dist p ε z).le.trans (mem_closedBall_zero_iff.mp (hs z hz'))))
      rw [show v (shift p ε z) = 0 from hz hq, smul_zero]; rfl
    simp [hvp]
  exact ⟨t.1.congr eq.symm,t.2.1,(integral_congr_ae eq).trans t.2.2⟩

theorem Transfer.add (h : Kernel ρ) {f g : Field d n} {D E : Chart d → X d → Fiber n}
    (hf : Transfer a ρ f D) (hg : Transfer a ρ g E) :
    Transfer a ρ (f+g) (fun q z => D q z + E q z) := by
  let := h.probS
  refine ⟨hf.1.add hg.1, hf.2.1.add hg.2.1, ?_⟩
  rw [integral_add' hf.1 hg.1, hf.2.2, hg.2.2, ← smul_add]
  congr 1
  refine (integral_add hf.2.1.integral_prod_left hg.2.1.integral_prod_left).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [hf.2.1.prod_right_ae, hg.2.1.prod_right_ae] with q hq hq'
  exact (integral_add hq hq').symm

def auxCoeff (g : Coeff d m n) (φ : Chart d → ℝ) (q : Chart d) : Coeff d m n :=
  fun p => φ p • (g p - g q)

theorem aux_deriv (hg : ContDiff ℝ 1 g) (hm : ContDiff ℝ 1 φ) (q p : Chart d) (i : Fin d) :
    db (auxCoeff g φ q) i p = φ p • db g i p + fderiv ℝ φ p (axis i,0) • (g p - g q) := by
  have e := (hm.differentiable one_ne_zero p).hasFDerivAt.smul
    ((hg.differentiable one_ne_zero p).hasFDerivAt.sub_const (g q))
  change HasFDerivAt (auxCoeff g φ q) _ p at e
  unfold db
  rw [e.fderiv]
  rfl

set_option maxHeartbeats 500000 in
theorem aux_identity (hg : ContDiff ℝ 1 g) (hm : ContDiff ℝ 1 φ) (q : Chart d)
    (i : Fin d) (z : X d) (u : Fiber m) :
    let p := shift q (-ε) z
    ρ z • row g φ i p p u + φ p • kernelMat ρ g i ε p z u - ρ z • row g φ i p q u =
      kernelMat ρ (auxCoeff g φ q) i (-ε) q z u := by
  dsimp only
  unfold row kernelMat
  rw [shift_inv, aux_deriv hg hm]
  simp only [auxCoeff, sub_self, smul_zero, inv_neg, neg_mul, zero_sub, neg_smul,
    smul_neg, neg_neg, add_apply, sub_apply, smul_apply]
  module

theorem dual_integrable (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) (i : Fin d)
    (ε : ℝ) (hg : ContDiff ℝ 1 g) (hm : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ) :
    Integrable (Function.uncurry (fun q z => ρ z • row g φ i (shift q (-ε) z) q (v q)))
      ((μ d a).prod (ν ρ)) := by
  let k := fun p z => ρ z • row g φ i p (shift p ε z)
  have hq : Continuous (fun r : Chart d × X d => shift r.1 ε r.2) :=
    (continuous_fst.fst.sub ((continuous_const (y := ε)).smul continuous_snd)).prodMk continuous_fst.snd
  have hk : Continuous (Function.uncurry k) :=
    (h.1.continuous.comp continuous_snd).smul
      (((((hm.continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const).smul
        (hg.continuous.comp hq)).add ((hm.continuous.comp continuous_fst).smul
          (((hg.continuous_fderiv one_ne_zero).comp hq).clm_apply continuous_const)))
  have hl (p) (hp : p ∉ tsupport φ) (z) : k p z = 0 := by
    ext x j; simp [k,row,test_outside hp,image_eq_zero_of_notMem_tsupport hp]
  have t := transfer_of_kernel (ε := ε) (f := fun p =>
    mass ρ • ∫ z, k p z (v (shift p ε z)) ∂ν ρ) h hv hk hc.isCompact hl
      (Eventually.of_forall fun _ => rfl)
  simpa only [k,shift_inv,smul_apply] using t.2.1

theorem aux_cancel (h : Kernel ρ) (hg : ContDiff ℝ 1 g) (hm : ContDiff ℝ 1 φ)
    (q : Chart d) (i : Fin d) (he : 0 < ε) (u : Fiber m) :
    mass ρ • (∫ z, kernelMat ρ (auxCoeff g φ q) i (-ε) q z u ∂ν ρ) = 0 := by
  let l := auxCoeff g φ q
  have hl : ContDiff ℝ 1 l := hm.smul (hg.sub contDiff_const)
  have hk := (kernel_cont h hl i (-ε)).comp
    ((continuous_const (y := q)).prodMk (continuous_id (X := X d)))
  have hkc : HasCompactSupport (kernelMat ρ l i (-ε) q) :=
    HasCompactSupport.of_support_subset_isCompact h.2.1.isCompact
      (fun z hz => by_contradiction fun hh => hz (kernel_zero_outside l ρ i (-ε) q hh))
  have hi : Integrable (kernelMat ρ l i (-ε) q) := hk.integrable_of_hasCompactSupport hkc
  refine (h.recover (fun z => kernelMat ρ l i (-ε) q z u)
    (fun z hz => by rw [kernel_zero_outside l ρ i (-ε) q hz,zero_apply])).trans ?_
  rw [← ContinuousLinearMap.integral_apply hi,kernel_cancel h hl i (neg_ne_zero.mpr he.ne'),zero_apply]

theorem Transfer.correct (h : Kernel ρ) {f : Field d n} {D E : Chart d → X d → Fiber n}
    (hf : Transfer a ρ f D)
    (hi : Integrable (Function.uncurry E) ((μ d a).prod (ν ρ)))
    (hz : ∀ q, mass ρ • (∫ z, D q z - E q z ∂ν ρ) = 0) : Transfer a ρ f E := by
  let := h.probS
  refine ⟨hf.1,hi,hf.2.2.trans ?_⟩
  rw [← integral_smul, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [hf.2.1.prod_right_ae,hi.prod_right_ae] with q hq he
  have t := hz q
  have hd : Integrable (D q) (ν ρ) := hq
  have he' : Integrable (E q) (ν ρ) := he
  rw [integral_sub hd he',smul_sub] at t
  exact sub_eq_zero.mp t

theorem Transfer.congr (h : Kernel ρ) {f : Field d n} {D E : Chart d → X d → Fiber n}
    (hf : Transfer a ρ f D) (he : ∀ᵐ q ∂μ d a, ∀ z, D q z = E q z) :
    Transfer a ρ f E := by
  let := h.probS
  have eq : Function.uncurry D =ᵐ[(μ d a).prod (ν ρ)] Function.uncurry E := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he] with r hr
    exact hr r.2
  refine ⟨hf.1,hf.2.1.congr eq,hf.2.2.trans ?_⟩
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with q hq
  exact integral_congr_ae (Eventually.of_forall hq)

def pairRow (ρ : X d → ℝ) (b : Coeff d m n) (v : Field d m) (ε : ℝ)
    (φ : Chart d → ℝ) (i : Fin d) : Field d n :=
  fun p => row b φ i p p (J ρ ε v p) + φ p • comm ρ b i ε v p

theorem transfer_first (h : Kernel ρ) {v : Field d m} (hv : Localized a K v)
    (hK : IsCompact K) {b : Coeff d m n} (hb : Extendible a K b) (i : Fin d) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ φ : Chart d → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    Transfer a ρ (pairRow ρ b v ε φ i)
      (fun q z => ρ z • row b φ i (shift q (-ε) z) q (v q)) := by
  obtain ⟨g,r,hr,hg,_,heq⟩ := hb
  filter_upwards [small_shifts (half_pos hr) h.2.1.isCompact, self_mem_nhdsWithin] with ε hs he φ hm hc
  change 0 < ε at he
  have hs' (z) (hz : z ∈ tsupport ρ) := closedBall_subset_closedBall (half_le_self hr.le) (hs z hz)
  have t := (transfer_row h hv i hg hr heq hs hm hc).add h
    (transfer_comm h hv i hg hr heq hs' hm.continuous hc)
  have t' := t.correct h (dual_integrable h hv.1 i ε hg hm hc) (by
    intro q
    simp_rw [aux_identity hg hm]
    exact aux_cancel h hg hm q i he (v q))
  apply t'.congr h
  filter_upwards [hv.2, ae_restrict_mem (strip_meas (a := a) (d := d))] with q hq ht z
  by_cases hk : q.1 ∈ K
  · have eq := near_eq hr heq (p := q) (q := q) ht ⟨hk,Ioo_subset_Icc_self ht⟩
      (by rw [dist_self]; exact (half_pos hr).le)
    rw [row_eq eq]
  · simp [hq hk]

theorem Transfer.compare (h : Kernel ρ) {f g : Field d n} {D E : Chart d → X d → Fiber n}
    (hf : Transfer a ρ f D) (hg : Transfer a ρ g E)
    (he : ∀ z, (∫ q, D q z ∂μ d a) = ∫ q, E q z ∂μ d a) :
    (∫ p, f p ∂μ d a) = ∫ p, g p ∂μ d a := by
  let := h.probS
  rw [hf.2.2,hg.2.2,integral_integral_swap hf.2.1,integral_integral_swap hg.2.1]
  simp_rw [he]

theorem graph_translate {A : Mat m n} {B : Fin d → Coeff d m n} {c : Coeff d m n}
    {v : Field d m} {w : Field d n} (hw : Graph a A B c v w)
    {φ : Chart d → ℝ} (hm : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ strip d a) (ε : ℝ) (z : X d) :
    (∫ q, φ (shift q (-ε) z) • w q ∂μ d a) =
    ∫ q, φ (shift q (-ε) z) • c q (v q) - fderiv ℝ φ (shift q (-ε) z) (0,1) • A (v q) -
      ∑ i, row (B i) φ i (shift q (-ε) z) q (v q) ∂μ d a := by
  let e := Homeomorph.subRight ((-ε) • z, (0:ℝ))
  have eq (q : Chart d) : e q = shift q (-ε) z := by
    change q - ((-ε) • z, (0:ℝ)) = _
    ext <;> simp [shift]
  have hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) (φ ∘ e) := hm.comp (contDiff_id.sub contDiff_const)
  have ht : tsupport (φ ∘ e) ⊆ strip d a := by
    rw [tsupport_comp_eq_preimage]
    intro q hq
    change e q ∈ tsupport φ at hq
    rw [eq] at hq
    exact (show shift q (-ε) z ∈ strip d a from hs hq)
  have hd (q : Chart d) : fderiv ℝ (φ ∘ e) q = fderiv ℝ φ (e q) :=
    ((hm.differentiable (by simp) (e q)).hasFDerivAt.comp q
      ((hasFDerivAt_id (𝕜 := ℝ) q).sub_const ((-ε) • z, (0:ℝ)))).fderiv
  have ht' := hw.2.2 _ hφ (hc.comp_homeomorph e) ht
  simpa only [hd,Function.comp_apply,eq,row,add_apply,smul_apply] using ht'

theorem transfer_const (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) (ε : ℝ)
    (A : Mat m n) {φ : Chart d → ℝ} (hm : Continuous φ) (hc : HasCompactSupport φ) :
    Transfer a ρ (fun p => φ p • A (J ρ ε v p))
      (fun q z => ρ z • (φ (shift q (-ε) z) • A (v q))) := by
  exact transfer_J h hv ε (M := fun p => φ p • A) (hm.smul continuous_const)
    (hc.smul_right (f' := fun _ => A))

theorem transfer_scalar (h : Kernel ρ) {v : Field d m} (hv : MemLp v 2 (μ d a)) (ε : ℝ)
    {φ : Chart d → ℝ} (hm : Continuous φ) (hc : HasCompactSupport φ) :
    Transfer a ρ (fun p => φ p • J ρ ε v p)
      (fun q z => ρ z • (φ (shift q (-ε) z) • v q)) :=
  transfer_const h hv ε (ContinuousLinearMap.id ℝ _) hm hc

theorem test_integrable {v : Field d m} (hv : MemLp v 2 (μ d a))
    {φ : Chart d → ℝ} (hm : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (fun p => φ p • v p) (μ d a) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hm
  have hi := (hv.locallyIntegrable (by norm_num)).integrableOn_isCompact hc.isCompact
  exact IntegrableOn.integrable_of_forall_notMem_eq_zero
    (hi.bdd_smul C hm.aestronglyMeasurable (Eventually.of_forall hC))
    (fun p hp => by simp [image_eq_zero_of_notMem_tsupport hp])

set_option maxHeartbeats 500000 in
theorem graph_pairing (h : Kernel ρ) (hK : IsCompact K)
    {A : Mat m n} {B : Fin d → Coeff d m n} {c : Coeff d m n}
    {v : Field d m} {w : Field d n} (hv : Localized a K v) (hw : Graph a A B c v w)
    (hB : ∀ i, Extendible a K (B i)) (h0 : BoundedZero a c) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), MemLp (output ρ B c v w ε) 2 (μ d a) →
      Graph a A B c (J ρ ε v) (output ρ B c v w ε) := by
  obtain ⟨C,hC,hb⟩ := act_bound h0
  have hcv : MemLp (act c v) 2 (μ d a) :=
    (hb v hv.1).trans_lt (ENNReal.mul_lt_top hC hv.1.eLpNorm_lt_top)
  filter_upwards [eventually_all.mpr (fun i => transfer_first h hv hK (hB i) i)] with ε he ho
  refine ⟨(contraction h ε hv.1).1,ho,?_⟩
  intro φ hm hc hs
  have h1 : ContDiff ℝ 1 φ := hm.of_le (by simp)
  have hd : HasCompactSupport (fun p => fderiv ℝ φ p (0,1)) :=
    (hc.fderiv ℝ).comp_left (g := fun L : Chart d →L[ℝ] ℝ => L (0,1)) rfl
  have tL := transfer_scalar h hw.2.1 ε hm.continuous hc
  have t0 := transfer_scalar h hcv ε hm.continuous hc
  have tA := transfer_const h hv.1 ε A
    ((hm.continuous_fderiv (by simp)).clm_apply continuous_const) hd
  have tB := Transfer.sum h Finset.univ (fun i => he i φ h1 hc)
  have tR := (t0.sub h tA).sub h tB
  have eq := tL.compare h tR (by
    intro z
    have hz := congrArg (fun x : Fiber n => ρ z • x) (graph_translate hw hm hc hs ε z)
    simpa only [← integral_smul, smul_sub, Finset.smul_sum, act] using hz)
  let R := fun p => φ p • (output ρ B c v w ε p - J ρ ε w p)
  have hi : Integrable R (μ d a) :=
    test_integrable (ho.sub (contraction h ε hw.2.1).1) hm.continuous hc
  refine Eq.trans ?_ ((integral_add tL.1 hi).trans ((congrArg
    (fun x => x + ∫ p, R p ∂μ d a) eq).trans ((integral_add tR.1 hi).symm.trans ?_)))
  · apply integral_congr_ae
    exact Eventually.of_forall fun p => by simp [R,smul_sub]
  · apply integral_congr_ae
    refine Eventually.of_forall fun p => ?_
    simp only [Pi.sub_apply, Finset.sum_apply, pairRow, row, add_apply, smul_apply, R, output,
      Pi.add_apply, lower, show act c v = fun q => c q (v q) from rfl, smul_sub, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    abel

theorem firstOrder : Expected.firstOrder := by
  intro d m n a _ K hK ρ h b hb i
  exact estimate_extendible h (hb.extendible hK) i

theorem firstOrderUpTo : Expected.firstOrderUpTo := by
  intro d m n a ha K hK ρ h b hb i
  exact estimate_extendible h (hb.extendible ha hK) i

theorem graph_extendible (ha : 0 < a) (hK : IsCompact K) (h : Kernel ρ)
    {A : Mat m n} {B : Fin d → Coeff d m n} {c : Coeff d m n}
    (hB : ∀ i, Extendible a K (B i)) (hc : BoundedZero a c)
    {v : Field d m} {w : Field d n} (hv : Localized a K v) (hw : Graph a A B c v w) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), Graph a A B c (J ρ ε v) (output ρ B c v w ε)) ∧
    Vanishes a (fun ε => J ρ ε v - v) ∧
    Vanishes a (fun ε => output ρ B c v w ε - w) := by
  have ht := output_limit ha hK h (B := B) (fun i => estimate_extendible h (hB i) i) hc hv hw.2.1
  refine ⟨?_, J_limit h hv.1, ht⟩
  filter_upwards [graph_pairing h hK hv hw hB hc, ht.1] with ε he hm
  apply he
  simpa only [sub_add_cancel] using hm.add hw.2.1

theorem graphLimit : Expected.graphLimit := by
  intro d m n a ha K hK ρ h A B c hB hc v w hv hw
  exact graph_extendible ha hK h (fun i => (hB i).extendible hK) hc hv hw

theorem graphLimitUpTo : Expected.graphLimitUpTo := by
  intro d m n a ha K hK ρ h A B c hB hc v w hv hw
  exact graph_extendible ha hK h (fun i => (hB i).extendible ha hK) hc hv hw

end FourVolumes.AN05.Tangential
