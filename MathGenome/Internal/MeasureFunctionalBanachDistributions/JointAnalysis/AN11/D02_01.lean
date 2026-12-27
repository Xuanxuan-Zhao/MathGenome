import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.D02_01
import MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.SmoothPieces
import Mathlib.Probability.Independence.Integration
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open P102.Specs.U3 (Euclidean WeakTempered)
namespace JointAnalysis.AN11.Diagonal

abbrev Axis := @Specs.JointAnalysis.AN11.Diagonal.Axis
abbrev Valid := @Specs.JointAnalysis.AN11.Diagonal.Valid
abbrev Q := @Specs.JointAnalysis.AN11.Diagonal.Q
abbrev rho := @Specs.JointAnalysis.AN11.Diagonal.rho
abbrev dilation := @Specs.JointAnalysis.AN11.Diagonal.dilation
abbrev interval := @Specs.JointAnalysis.AN11.Diagonal.interval
abbrev sides := @Specs.JointAnalysis.AN11.Diagonal.sides
abbrev box := @Specs.JointAnalysis.AN11.Diagonal.box
abbrev maximal := @Specs.JointAnalysis.AN11.Diagonal.maximal
abbrev Weight := @Specs.JointAnalysis.AN11.Diagonal.Weight
abbrev characteristic := @Specs.JointAnalysis.AN11.Diagonal.characteristic
abbrev Ah := @Specs.JointAnalysis.AN11.Diagonal.Ah
abbrev LineAh := @Specs.JointAnalysis.AN11.Diagonal.LineAh
abbrev productWeight := @Specs.JointAnalysis.AN11.Diagonal.productWeight
abbrev Allowed := @Specs.JointAnalysis.AN11.Diagonal.Allowed
abbrev weighted := @Specs.JointAnalysis.AN11.Diagonal.weighted
abbrev spatial := @Specs.JointAnalysis.AN11.Diagonal.spatial
abbrev Symbol := @Specs.JointAnalysis.AN11.Diagonal.Symbol
abbrev rescale := @Specs.JointAnalysis.AN11.Diagonal.rescale
abbrev cutoffSymbols := @Specs.JointAnalysis.AN11.Diagonal.cutoffSymbols
abbrev Admissible := @Specs.JointAnalysis.AN11.Diagonal.Admissible
abbrev block := @Specs.JointAnalysis.AN11.Diagonal.block
abbrev blockFun := @Specs.JointAnalysis.AN11.Diagonal.blockFun
abbrev factor := @Specs.JointAnalysis.AN11.Diagonal.factor
abbrev bSize := @Specs.JointAnalysis.AN11.Diagonal.bSize
abbrev fSize := @Specs.JointAnalysis.AN11.Diagonal.fSize
abbrev Besov := @Specs.JointAnalysis.AN11.Diagonal.Besov
abbrev TriebelLizorkin := @Specs.JointAnalysis.AN11.Diagonal.TriebelLizorkin
open Specs.JointAnalysis.AN11.Diagonal
variable {d : ℕ}

theorem subadditive : subadditiveType := by
  intro d hd a ha x y
  unfold Specs.JointAnalysis.AN11.Diagonal.rho
  refine ciSup_le fun i => ?_
  have hi := ha i
  have hp : 0 < 1 / a i := one_div_pos.mpr (by linarith)
  change |x i + y i| ^ (1 / a i) ≤ _
  refine (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hp.le).trans ?_
  refine (Real.rpow_add_le_add_rpow (abs_nonneg _) (abs_nonneg _) hp.le
    ((div_le_iff₀ (by linarith : 0 < a i)).2 (by simpa))).trans ?_
  exact add_le_add (le_ciSup (Set.finite_range (fun j => |x j| ^ (1 / a j))).bddAbove i)
    (le_ciSup (Set.finite_range (fun j => |y j| ^ (1 / a j))).bddAbove i)

theorem homogeneous : homogeneousType := by
  intro d hd a ha t ht x
  unfold Specs.JointAnalysis.AN11.Diagonal.rho
  rw [Real.mul_iSup_of_nonneg ht.le]
  refine iSup_congr fun i => ?_
  have hi := ha i
  change |t ^ a i * x i| ^ (1 / a i) = _
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos ht _),
    Real.mul_rpow (Real.rpow_pos_of_pos ht _).le (abs_nonneg _),
    ← Real.rpow_mul ht.le, mul_one_div_cancel (by linarith : a i ≠ 0), Real.rpow_one]

theorem determinant : determinantType := by
  intro d a t ht
  let e := (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm
  let f := fun i => t ^ a i • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
  change LinearMap.det (e.toLinearMap ∘ₗ (LinearMap.pi fun i => f i ∘ₗ LinearMap.proj i)
    ∘ₗ e.symm.toLinearMap) = t ^ (∑ i, a i)
  rw [LinearMap.det_conj, LinearMap.det_pi f, Real.rpow_sum_of_pos ht]
  simp [f]

theorem ball : ballType := by
  intro d hd a ha x r hr
  ext y
  change (⨆ i, |y i - x i| ^ (1 / a i)) < r ↔ ∀ i, y i ∈ sides a x r i
  rw [Finite.ciSup_lt_iff]
  refine forall_congr' fun i => ?_
  have hi : 0 < a i := lt_of_lt_of_le zero_lt_one (ha i)
  rw [← Real.rpow_lt_rpow_iff (Real.rpow_nonneg (abs_nonneg _) _) hr.le hi,
    ← Real.rpow_mul (abs_nonneg _), one_div_mul_cancel hi.ne', Real.rpow_one, abs_lt]
  change _ ↔ x i - r ^ a i < y i ∧ y i < x i + r ^ a i
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private lemma box_eq (a : Axis d) (x : Euclidean d) (r : ℝ) :
    box a x r = WithLp.ofLp ⁻¹' Set.univ.pi (sides a x r) := by
  ext y
  simp [box, Specs.JointAnalysis.AN11.Diagonal.box, Set.mem_pi, sides]

private lemma vol_prod (a : Axis d) (x : Euclidean d) (r : ℝ) :
    volume (box a x r) = ∏ i, volume (sides a x r i) := by
  rw [box_eq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage_emb
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  exact Measure.pi_pi (fun _ => volume) _

private lemma length_interval (x r : ℝ) :
    volume (interval x r) = ENNReal.ofReal (2*r) := by
  rw [interval, Specs.JointAnalysis.AN11.Diagonal.interval, Real.volume_Ioo]
  ring_nf

theorem volumeBox : volumeBoxType := by
  intro d a x r hr
  rw [vol_prod]
  simp only [sides, Specs.JointAnalysis.AN11.Diagonal.sides, length_interval]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intros; positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_sum_of_pos hr]
  rfl

private lemma char_mono {X : Type} [MeasureSpace X] {w : X → ℝ}
    {h k : ℝ} (hh : 1 < h) (hw : Weight w) (hk : h ≤ k)
    {s : Set X} (hs : volume s ≠ 0) (hf : volume s ≠ ∞) :
    characteristic k w (cond volume s) ≤ characteristic h w (cond volume s) := by
  have := cond_isProbabilityMeasure_of_finite hs hf
  have hp : 0 < h - 1 := sub_pos.mpr hh
  have hq := sub_le_sub_right hk 1
  exact mul_le_mul_right (eLpNorm'_le_eLpNorm'_of_exponent_le
    (one_div_pos.mpr (hp.trans_le hq)) (one_div_le_one_div_of_le hp hq) _
    (hw.1.inv.mono_ac cond_absolutelyContinuous).aestronglyMeasurable) _

theorem persistent : persistentType := by
  intro d a w h k hw hk
  refine ⟨hw.1.trans_le hk, hw.2.1, lt_of_le_of_lt ?_ hw.2.2⟩
  refine iSup_mono fun x => iSup_mono fun r => iSup_mono fun hr => ?_
  apply char_mono hw.1 hw.2.1 hk
  · rw [volumeBox a x hr]; positivity
  · rw [volumeBox a x hr]; exact ENNReal.ofReal_ne_top

theorem linePersistent : linePersistentType := by
  intro w h k hw hk
  refine ⟨hw.1.trans_le hk, hw.2.1, lt_of_le_of_lt ?_ hw.2.2⟩
  refine iSup_mono fun x => iSup_mono fun r => iSup_mono fun hr => ?_
  apply char_mono hw.1 hw.2.1 hk
  · rw [length_interval]; positivity
  · rw [length_interval]; exact ENNReal.ofReal_ne_top

private lemma sides_prob (a : Axis d) (x : Euclidean d) {r : ℝ} (hr : 0 < r) (i : Fin d) :
    IsProbabilityMeasure (cond volume (sides a x r i)) := by
  apply cond_isProbabilityMeasure_of_finite
  · rw [sides, Specs.JointAnalysis.AN11.Diagonal.sides, length_interval]; positivity
  · rw [sides, Specs.JointAnalysis.AN11.Diagonal.sides, length_interval]; exact ENNReal.ofReal_ne_top

private lemma box_law (a : Axis d) (x : Euclidean d) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving WithLp.ofLp (cond volume (box a x r))
      (Measure.pi (fun i => cond volume (sides a x r i))) := by
  have := sides_prob a x hr
  have mp := PiLp.volume_preserving_ofLp (Fin d)
  have emb := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding
  refine ⟨mp.measurable, ?_⟩
  conv => lhs; unfold ProbabilityTheory.cond
  rw [Measure.map_smul _ mp.measurable.aemeasurable, vol_prod, box_eq,
    (mp.restrict_preimage_emb emb _).map_eq, volume_pi, Measure.restrict_pi_pi]
  refine (Measure.pi_eq fun s hs => ?_).symm
  have fin : ∀ i, volume (sides a x r i) ≠ ∞ := by
    intro i
    rw [sides, Specs.JointAnalysis.AN11.Diagonal.sides, length_interval]
    exact ENNReal.ofReal_ne_top
  simp only [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul, Measure.pi_pi, Finset.prod_mul_distrib]
  rw [ENNReal.prod_inv_distrib (fun i _ j _ _ => Or.inr (fin j))]

private lemma integral_product (μ : Fin d → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (f : Fin d → ℝ → ℝ≥0∞) (hf : ∀ i, AEMeasurable (f i) (μ i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ y, f i y ∂μ i := by
  let g := fun i => (hf i).mk (f i)
  have hg : ∀ i, Measurable (g i) := fun i => (hf i).measurable_mk
  have he : ∀ᵐ x ∂Measure.pi μ, ∀ i, f i (x i) = g i (x i) :=
    ae_all_iff.mpr fun i => (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (hf i).ae_eq_mk
  refine (lintegral_congr_ae (he.mono fun x hx => Finset.prod_congr rfl
    (fun i _ => hx i))).trans ?_
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _
    (iIndepFun_pi (μ := μ) (X := g) (fun i => (hg i).aemeasurable))
    (fun i => (hg i).comp (measurable_pi_apply i))]
  exact Finset.prod_congr rfl fun i _ => ((measurePreserving_eval μ i).lintegral_comp
    (hg i)).trans (lintegral_congr_ae (hf i).ae_eq_mk.symm)

private lemma moment (a : Axis d) (x : Euclidean d) {r : ℝ} (hr : 0 < r)
    (v : Fin d → ℝ → ℝ) (hv : ∀ i, AEMeasurable (v i) volume) {q : ℝ} (hq : 0 < q) :
    eLpNorm' (productWeight v) q (cond volume (box a x r)) =
      ∏ i, eLpNorm' (v i) q (cond volume (sides a x r i)) := by
  have := sides_prob a x hr
  let μ := fun i => cond volume (sides a x r i)
  let f := fun i y => ‖v i y‖ₑ ^ q
  have hf : ∀ i, AEMeasurable (f i) (μ i) := by
    intro i
    exact ((hv i).mono_ac cond_absolutelyContinuous).enorm.pow_const q
  unfold eLpNorm'
  rw [ENNReal.prod_rpow_of_nonneg (one_div_nonneg.mpr hq.le),
    ← integral_product μ f hf,
    ← (box_law a x hr).lintegral_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding]
  congr 1
  apply lintegral_congr
  intro y
  change ‖∏ i, v i (y i)‖ₑ ^ q = ∏ i, ‖v i (y i)‖ₑ ^ q
  rw [ENNReal.prod_rpow_of_nonneg hq.le]
  simp only [← ofReal_norm, norm_prod,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => norm_nonneg _)]

private lemma product_weight {v : Fin d → ℝ → ℝ} (hv : ∀ i, Weight (v i)) :
    Weight (productWeight v) := by
  have h : ∀ i : Fin d, QuasiMeasurePreserving (fun x : Euclidean d => x i) volume volume :=
    fun i => (Measure.quasiMeasurePreserving_eval (fun _ => volume) i).comp
      (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving
  constructor
  · exact Finset.aemeasurable_fun_prod (f := fun i (x : Euclidean d) => v i (x i)) _
      fun i _ => (hv i).1.comp_quasiMeasurePreserving (h i)
  · have hp : ∀ᵐ x : Euclidean d, ∀ i, 0 < v i (x i) :=
      ae_all_iff.mpr fun i => (h i).ae (hv i).2
    exact hp.mono fun x hx => Finset.prod_pos fun i _ => hx i

theorem product : productType := by
  intro d a h v hh hv
  let C := fun i => ⨆ x, ⨆ r : ℝ, ⨆ _ : 0 < r,
    characteristic h (v i) (cond volume (interval x r))
  have hc : ∀ i, C i < ∞ := fun i => (hv i).2.2
  refine ⟨hh, product_weight (fun i => (hv i).2.1),
    lt_of_le_of_lt ?_ (ENNReal.prod_lt_top (s := Finset.univ) (fun i _ => hc i))⟩
  refine iSup_le fun x => iSup_le fun r => iSup_le fun hr => ?_
  have he : (fun y => (productWeight v y)⁻¹) =
      productWeight (fun i t => (v i t)⁻¹) := by
    funext y
    exact (Finset.prod_inv_distrib (fun i => v i (y i))).symm
  unfold Specs.JointAnalysis.AN11.Diagonal.characteristic
  rw [he, moment a x hr v (fun i => (hv i).2.1.1) zero_lt_one,
    moment a x hr (fun i t => (v i t)⁻¹) (fun i => (hv i).2.1.1.inv) (one_div_pos.mpr (sub_pos.mpr hh)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun i _ => ?_
  exact le_iSup_of_le (x i) (le_iSup_of_le (r ^ a i)
    (le_iSup_of_le (Real.rpow_pos_of_pos hr (a i)) le_rfl))

theorem membership : membershipType := by
  intro d hd a w hw
  rcases hw with ⟨_, h⟩ | ⟨v, rfl, hv⟩
  · exact h
  choose h hh using hv
  obtain ⟨i, hi⟩ := Finite.exists_max h
  exact ⟨h i, product a (hh i).1 (fun j => linePersistent (hh j) (hi j))⟩

open AN06.FunctionSpaces AN06.Fourier

private lemma cover_symbol (m : Symbol d) (χ : DyadicCutoff d) :
    ∃ s : Finset ℕ, ∀ ξ, m.val ξ * (∑ k ∈ s, (dyadicSymbol χ k ξ : ℂ)) = m.val ξ := by
  obtain ⟨R, _, hb⟩ := m.property.2.isBounded.subset_closedBall_lt (0 : ℝ) (0 : AN06.Fourier.Euclidean d)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt R (one_lt_two : (1 : ℝ) < 2)
  refine ⟨Finset.range (n+1), fun ξ => ?_⟩
  have tel (j : ℕ) : (∑ k ∈ Finset.range (j+1), (dyadicSymbol χ k ξ : ℂ)) =
      (χ (((2 : ℝ)^j)⁻¹ • ξ) : ℂ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, ih, dyadicSymbol_succ, Complex.ofReal_sub, add_sub_cancel]
  by_cases h : m.val ξ = 0
  · simp [h]
  have hξ : ‖ξ‖ ≤ R := by
    simpa using hb (subset_closure (Function.mem_support.mpr h))
  have h1 : ‖((2 : ℝ)^n)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity), mul_one]
    exact hξ.trans hn.le
  rw [tel, χ.eq_one _ h1, Complex.ofReal_one, mul_one]

/-- Testing the positive phase gives a smooth representative of the actual
multiplier, even for nonradial complex symbols. -/
theorem block_representation (φ : ℕ → Symbol d) (u : WeakTempered d) (j : ℕ) :
    ∃ h : (blockFun φ u j).HasTemperateGrowth, Tempered.regularFunction h = block φ j u := by
  obtain ⟨χ⟩ := cutoff_nonempty d
  let m := φ j
  let v := block φ j u
  let T := Tempered.fourier d u
  have hm : m.val.HasTemperateGrowth :=
    (m.property.2.toSchwartzMap m.property.1).hasTemperateGrowth
  obtain ⟨s, hs⟩ := cover_symbol m χ
  have hv : Tempered.fourier d v = Tempered.multiply m.val T := by
    change Tempered.fourier d (Tempered.multiplier m.val u) = _
    rw [Tempered.multiplier_apply, ContinuousLinearEquiv.apply_symm_apply]
  have test_sum (ψ : ℕ → Schwartz d) (θ : Schwartz d)
      (he : ∀ ξ, m.val ξ * (∑ k ∈ s, ψ k ξ) = θ ξ) :
      (∑ k ∈ s, Tempered.fourier d v (ψ k)) = T θ := by
    rw [← map_sum, hv, Tempered.multiply_apply]
    congr 1
    ext ξ : 1
    rw [Tempered.schwartzMultiply_apply hm, sum_apply]
    exact he ξ
  let g := fun k => dyadicPieceFun χ k v
  have hg : ∀ k, (g k).HasTemperateGrowth := fun k => dyadicPieceFun_temperate χ k v
  have heq : blockFun φ u j = fun x => ∑ k ∈ s, g k x := by
    funext x
    symm
    apply test_sum (fun k => dyadicTest χ k x)
    intro ξ
    simp only [dyadicTest_apply, ← Finset.mul_sum]
    rw [mul_left_comm, hs]
    rfl
  suffices aux : ∃ h : (fun x => ∑ k ∈ s, g k x).HasTemperateGrowth,
      Tempered.regularFunction h = v by rwa [heq]
  refine ⟨Function.HasTemperateGrowth.sum (fun i _ => hg i), ?_⟩
  apply (Tempered.regularFunction_eq_iff _ _).mpr
  intro η
  have hi (k : ℕ) (_ : k ∈ s) : Integrable (fun x => η x * g k x) volume := by
    simpa only [SchwartzMap.smulLeftCLM_apply (hg k), smul_eq_mul, mul_comm] using
      (SchwartzMap.smulLeftCLM ℂ (g k) η).integrable (μ := volume)
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  have hk (k : ℕ) : (∫ x, η x * g k x) = dyadicPiece χ k v η :=
    (Tempered.regularFunction_eq_iff (hg k) _).mp
      (regularFunction_dyadicPieceFun χ k v (hg k)) η
  simp only [hk, dyadicPiece_apply, Tempered.fourierInv_apply, Tempered.multiply_apply]
  change _ = (Tempered.multiplier m.val u) η
  rw [Tempered.multiplier_apply, Tempered.fourierInv_apply, Tempered.multiply_apply]
  apply test_sum
  intro ξ
  simp only [Tempered.schwartzMultiply_apply hm,
    Tempered.schwartzMultiply_apply (dyadicSymbol_temperate χ _), ← Finset.sum_mul, ← mul_assoc, hs]


theorem partition {a : Axis d} (ha : Valid a) {φ : ℕ → Symbol d}
    (hφ : Admissible a φ) (ξ : AN06.Fourier.Euclidean d) :
    HasSum (fun j => (φ j).val ξ) 1 := by
  rcases hφ with ⟨χ, hχ, rfl⟩ | ⟨_, _, _, h⟩
  · let t := fun n : ℕ => ((2 : ℝ)^n)⁻¹
    have ht : Tendsto t atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    have hl : Tendsto (fun n => dilation a (t n) ξ) atTop (𝓝 0) := by
      have hp : Tendsto (fun n i => t n ^ a i * ξ i) atTop (𝓝 (0 : Fin d → ℝ)) := by
        refine tendsto_pi_nhds.mpr fun i => ?_
        have hi := lt_of_lt_of_le zero_lt_one (ha i)
        simpa [Function.comp_def, Real.zero_rpow hi.ne'] using
          (((Real.continuousAt_rpow_const 0 (a i) (.inr hi.le)).tendsto.comp ht).mul_const (ξ i))
      exact (WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous
        |>.continuousAt.tendsto.comp hp
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hl.eventually hχ)
    have tel (n : ℕ) : (∑ j ∈ Finset.range (n+1), (cutoffSymbols a χ j).val ξ) =
        χ.val (dilation a (t n) ξ) := by
      induction n with
      | zero =>
        have e : dilation a (t 0) ξ = ξ := by
          ext i
          change t 0 ^ a i * ξ i = ξ i
          simp [t]
        rw [e, Finset.sum_range_one]
        rfl
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        change _ + (χ.val (dilation a (t (n+1)) ξ) - χ.val (dilation a (t n) ξ)) = _
        rw [add_sub_cancel]
    rw [← hN N le_rfl, ← tel N]
    apply hasSum_sum_of_ne_finset_zero
    intro j hj
    simp only [Finset.mem_range, not_lt] at hj
    cases j with
    | zero => omega
    | succ k =>
      change χ.val (dilation a (t (k+1)) ξ) - χ.val (dilation a (t k) ξ) = 0
      rw [hN _ (by omega), hN _ (by omega), sub_self]
  · exact h ξ

end JointAnalysis.AN11.Diagonal
