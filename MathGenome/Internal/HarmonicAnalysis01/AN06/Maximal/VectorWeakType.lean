import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping
import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.CubeCovering
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.DyadicDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.HardyLittlewood
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.Comparison
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.VectorWeakType
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter
open scoped Function
open scoped ENNReal NNReal BigOperators Topology

namespace AN06.Maximal

open Geometry

noncomputable section

private def replaceOn {X I E : Type*} (B : I → Set X) (a : I → E) (u : X → E) (x : X) : E :=
  open Classical in
  if h : ∃ i, x ∈ B i then a (Classical.choose h) else u x

private theorem replaceOn_eq_of_mem {X I E : Type*} {B : I → Set X}
    (hB : Pairwise (Disjoint on B)) (a : I → E) (u : X → E) {x : X} {i : I} (hx : x ∈ B i) :
    replaceOn B a u x = a i := by
  have h : ∃ k, x ∈ B k := ⟨i, hx⟩
  rw [replaceOn, dite_eq_left h]
  congr 1
  by_contra hne
  exact disjoint_left.mp (hB hne) (Classical.choose_spec h) hx

private theorem replaceOn_eq_of_notMem {X I E : Type*} {B : I → Set X}
    (a : I → E) (u : X → E) {x : X} (hx : x ∉ ⋃ i, B i) :
    replaceOn B a u x = u x := by
  rw [replaceOn, dite_eq_right]
  simpa only [mem_iUnion] using hx

private theorem measurable_replaceOn {X I E : Type*} [MeasurableSpace X] [MeasurableSpace E]
    [Countable I] {B : I → Set X} (hB : Pairwise (Disjoint on B))
    (hBm : ∀ i, MeasurableSet (B i)) (a : I → E) {u : X → E} (hu : Measurable u) :
    Measurable (replaceOn B a u) := by
  intro S hS
  have hpre : replaceOn B a u ⁻¹' S =
      ((⋃ i, B i)ᶜ ∩ u ⁻¹' S) ∪ ⋃ i : {i // a i ∈ S}, B i.1 := by
    ext x
    by_cases hx : x ∈ ⋃ i, B i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      simp only [mem_preimage, replaceOn_eq_of_mem hB a u hi, mem_union, mem_inter_iff,
        mem_compl_iff, hx, not_true_eq_false, false_and, false_or, mem_iUnion, Subtype.exists]
      exact ⟨fun hs => ⟨i, hs, hi⟩, fun ⟨k, hk, hxk⟩ => by
        rw [← replaceOn_eq_of_mem hB a u hi, replaceOn_eq_of_mem hB a u hxk]
        exact hk⟩
    · simp only [mem_preimage, replaceOn_eq_of_notMem a u hx, mem_union, mem_inter_iff,
        mem_compl_iff, hx, not_false_eq_true, true_and, mem_iUnion]
      exact ⟨Or.inl, fun h => h.elim id fun ⟨i, hi⟩ => (hx (mem_iUnion.2 ⟨i.1, hi⟩)).elim⟩
  rw [hpre]
  exact ((MeasurableSet.iUnion hBm).compl.inter (hu hS)).union
    (MeasurableSet.iUnion fun i => hBm i.1)

variable {d : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin d)

private theorem cubeSet_subset_triple (Q : Cube d) :
    cubeSet Q ⊆ cubeSet (cubeDilate 3 (by norm_num) Q) := by
  intro x hx i
  change |x i - Q.1 i| ≤ 3 * (Q.2 : ℝ) / 2
  exact (hx i).trans (by linarith [Q.2.property])

private theorem dyadicBox_subset_closed (Q : Cube d) :
    dyadicBox Q ⊆ cubeSet Q := by
  intro x hx i
  have h := (mem_dyadicBox Q x).mp hx i
  change Q.1 i - (Q.2 : ℝ) / 2 ≤ x i ∧
    x i < Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) at h
  exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

private theorem cube_volume_ne_zero (Q : Cube d) : volume (cubeSet Q) ≠ 0 := by
  rw [volume_cubeSet]
  exact pow_ne_zero _ (ENNReal.ofReal_pos.mpr Q.2.property).ne'

private theorem cube_volume_ne_top (Q : Cube d) : volume (cubeSet Q) ≠ ∞ :=
  ((isCompact_cubeSet Q).measure_lt_top (μ := volume)).ne

/-- Outside the triples of the replacement cubes, each scalar maximal function is bounded
by the maximal function of its replacement with a factor equal to the triple volume ratio. -/
private theorem cubeMaximal_le_of_replacement {I : Type*} [Countable I] (Q : I → Cube d)
    (hdis : Pairwise (Disjoint on (fun i => dyadicBox (Q i))))
    (f g : Point → ℂ)
    (hgood : ∀ y ∉ ⋃ i, dyadicBox (Q i), ‖f y‖ₑ = ‖g y‖ₑ)
    (hmass : ∀ i, (∫⁻ y in dyadicBox (Q i), ‖f y‖ₑ) = ∫⁻ y in dyadicBox (Q i), ‖g y‖ₑ)
    {x : Point} (hx : x ∉ ⋃ i, cubeSet (cubeDilate 3 (by norm_num) (Q i))) :
    cubeMaximal f x ≤ (3 : ℝ≥0∞) ^ d * cubeMaximal g x := by
  let B (i : I) := dyadicBox (Q i)
  let T := ⋃ i, B i
  have hB (i : I) : MeasurableSet (B i) := measurableSet_dyadicBox _
  have hT : MeasurableSet T := MeasurableSet.iUnion hB
  refine iSup_le fun R => iSup_le fun hxR => ?_
  let R' := cubeDilate 3 (by norm_num) R
  let J := {i : I // (cubeSet R ∩ B i).Nonempty}
  let U : Set Point := ⋃ i : J, B i.1
  let V := cubeSet R ∩ Tᶜ
  have hVR : V ⊆ cubeSet R' := inter_subset_left.trans (cubeSet_subset_triple R)
  have hVm : MeasurableSet V := (measurableSet_cubeSet R).inter hT.compl
  have hUT : U ⊆ T := iUnion_subset fun i => subset_iUnion B i.1
  have hUR : U ⊆ cubeSet R' := by
    apply iUnion_subset
    intro i
    have hi : (cubeSet (Q i.1) ∩ cubeSet R).Nonempty := by
      obtain ⟨y, hyR, hyB⟩ := i.2
      exact ⟨y, dyadicBox_subset_closed _ hyB, hyR⟩
    have hside : ((Q i.1).2 : ℝ) ≤ (R.2 : ℝ) := by
      by_contra! hlt
      apply hx
      exact mem_iUnion.mpr ⟨i.1,
        cubeSet_subset_triple_of_inter R (Q i.1) hlt.le (by rwa [inter_comm]) hxR⟩
    exact (dyadicBox_subset_closed _).trans (cubeSet_subset_triple_of_inter _ _ hside hi)
  have hRU : cubeSet R ⊆ U ∪ V := by
    intro y hy
    by_cases hyT : y ∈ T
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hyT
      exact Or.inl (mem_iUnion.mpr ⟨⟨i, ⟨y, hy, hi⟩⟩, hi⟩)
    · exact Or.inr ⟨hy, hyT⟩
  have hUV : Disjoint U V := disjoint_left.mpr fun _ hu hv => hv.2 (hUT hu)
  have hUeq : (∫⁻ y in U, ‖f y‖ₑ) = ∫⁻ y in U, ‖g y‖ₑ := by
    have hdJ : Pairwise (Disjoint on fun i : J => B i.1) :=
      fun _ _ hij => hdis (fun heq => hij (Subtype.ext heq))
    dsimp only [U]
    rw [lintegral_iUnion (fun i : J => hB i.1) hdJ,
      lintegral_iUnion (fun i : J => hB i.1) hdJ]
    exact tsum_congr fun i => hmass i.1
  have hVeq : (∫⁻ y in V, ‖f y‖ₑ) = ∫⁻ y in V, ‖g y‖ₑ :=
    setLIntegral_congr_fun hVm fun y hy => hgood y hy.2
  have hint : (∫⁻ y in cubeSet R, ‖f y‖ₑ) ≤ ∫⁻ y in cubeSet R', ‖g y‖ₑ := by
    calc
      _ ≤ ∫⁻ y in U ∪ V, ‖f y‖ₑ := lintegral_mono_set hRU
      _ = ∫⁻ y in U ∪ V, ‖g y‖ₑ := by rw [lintegral_union hVm hUV, lintegral_union hVm hUV, hUeq, hVeq]
      _ ≤ _ := lintegral_mono_set (union_subset hUR hVR)
  have hvol : volume (cubeSet R') = (3 : ℝ≥0∞) ^ d * volume (cubeSet R) := by
    simpa using volume_cubeDilate 3 (by norm_num) R
  have hratio (a : ℝ≥0∞) : a / volume (cubeSet R) = (3 : ℝ≥0∞) ^ d * (a / volume (cubeSet R')) := by
    rw [hvol, mul_comm ((3 : ℝ≥0∞) ^ d), ← ENNReal.mul_div_right_comm,
      mul_comm a, ENNReal.mul_div_mul_left]
    · exact pow_ne_zero _ (by norm_num)
    · exact ENNReal.pow_ne_top (by norm_num)
  change (∫⁻ y in cubeSet R, ‖f y‖ₑ) / volume (cubeSet R) ≤ _
  calc
    _ ≤ (∫⁻ y in cubeSet R', ‖g y‖ₑ) / volume (cubeSet R) :=
      ENNReal.div_le_div_right hint _
    _ = (3 : ℝ≥0∞) ^ d * absAverage g R' := hratio _
    _ ≤ _ := mul_le_mul_right (le_iSup_of_le R'
      (le_iSup (fun _ : x ∈ cubeSet R' => absAverage g R') (cubeSet_subset_triple R hxR))) _

private theorem dyadic_volume_ne_zero (Q : Cube d) : volume (dyadicBox Q) ≠ 0 := by
  rw [measure_congr (dyadicBox_ae_eq Q)]
  exact cube_volume_ne_zero Q

private theorem dyadic_volume_ne_top (Q : Cube d) : volume (dyadicBox Q) ≠ ∞ := by
  rw [measure_congr (dyadicBox_ae_eq Q)]
  exact cube_volume_ne_top Q

private theorem enorm_dyadicAverage_mul_volume_le {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (u : Point → E) (Q : Cube d) :
    ‖dyadicAverage u Q‖ₑ * volume (dyadicBox Q) ≤ ∫⁻ x in dyadicBox Q, ‖u x‖ₑ := by
  let m : ℝ≥0∞ := volume (dyadicBox Q)
  have hm0 : m ≠ 0 := dyadic_volume_ne_zero Q
  have hmt : m ≠ ∞ := dyadic_volume_ne_top Q
  change ‖m.toReal⁻¹ • ∫ x in dyadicBox Q, u x‖ₑ * m ≤ _
  rw [enorm_smul, Real.enorm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm0 hmt), ENNReal.ofReal_toReal hmt]
  calc
    _ = ‖∫ x in dyadicBox Q, u x‖ₑ * (m⁻¹ * m) := by ac_rfl
    _ = ‖∫ x in dyadicBox Q, u x‖ₑ := by rw [ENNReal.inv_mul_cancel hm0 hmt, mul_one]
    _ ≤ _ := enorm_integral_le_lintegral_enorm _

private theorem lintegral_ofReal_dyadicAverage (u : Point → ℝ) (Q : Cube d)
    (hu : IntegrableOn u (dyadicBox Q) volume) (hu0 : ∀ x, 0 ≤ u x) :
    (∫⁻ _ in dyadicBox Q, ENNReal.ofReal (dyadicAverage u Q)) =
      ∫⁻ x in dyadicBox Q, ENNReal.ofReal (u x) := by
  let m : ℝ≥0∞ := volume (dyadicBox Q)
  have hm0 : m ≠ 0 := dyadic_volume_ne_zero Q
  have hmt : m ≠ ∞ := dyadic_volume_ne_top Q
  rw [setLIntegral_const]
  change ENNReal.ofReal (m.toReal⁻¹ * ∫ x in dyadicBox Q, u x) * m = _
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hm0 hmt), ENNReal.ofReal_toReal hmt,
    ofReal_integral_eq_lintegral_ofReal hu (ae_of_all _ hu0)]
  calc
    _ = (∫⁻ x in dyadicBox Q, ENNReal.ofReal (u x)) * (m⁻¹ * m) := by ac_rfl
    _ = _ := by rw [ENNReal.inv_mul_cancel hm0 hmt, mul_one]

private theorem lintegral_replaceOn_enorm_le {I E : Type} [Countable I]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (Q : I → Cube d) (hdis : Pairwise (Disjoint on fun i => dyadicBox (Q i)))
    (u : Point → E) :
    let B := fun i => dyadicBox (Q i)
    let v := replaceOn B (fun i => dyadicAverage u (Q i)) u
    (∫⁻ x, ‖v x‖ₑ) ≤ ∫⁻ x, ‖u x‖ₑ := by
  dsimp only
  let B := fun i => dyadicBox (Q i)
  let a := fun i => dyadicAverage u (Q i)
  let v := replaceOn B a u
  let T := ⋃ i, B i
  have hB i : MeasurableSet (B i) := measurableSet_dyadicBox _
  have hT : MeasurableSet T := MeasurableSet.iUnion hB
  change (∫⁻ x, ‖v x‖ₑ) ≤ ∫⁻ x, ‖u x‖ₑ
  rw [← lintegral_add_compl (fun x => ‖v x‖ₑ) hT, ← lintegral_add_compl (fun x => ‖u x‖ₑ) hT,
    show (∫⁻ x in Tᶜ, ‖v x‖ₑ) = ∫⁻ x in Tᶜ, ‖u x‖ₑ from
      setLIntegral_congr_fun hT.compl fun x hx => congrArg (fun z => ‖z‖ₑ) (replaceOn_eq_of_notMem a u hx)]
  apply add_le_add_left
  dsimp only [T]
  rw [lintegral_iUnion hB hdis, lintegral_iUnion hB hdis]
  refine ENNReal.tsum_le_tsum fun i => ?_
  calc
    _ = ∫⁻ x in B i, ‖a i‖ₑ :=
      setLIntegral_congr_fun (hB i) fun x hx => congrArg (fun z => ‖z‖ₑ) (replaceOn_eq_of_mem hdis a u hx)
    _ = ‖a i‖ₑ * volume (B i) := setLIntegral_const _ _
    _ ≤ _ := enorm_dyadicAverage_mul_volume_le u (Q i)

private theorem ae_le_dyadicMaximal_of_nonneg (hd : 0 < d) (F : Point → ℝ)
    (hF : LocallyIntegrable F volume) (hF0 : ∀ x, 0 ≤ F x) :
    ∀ᵐ x ∂volume, ∀ t : ℝ≥0, dyadicMaximal (standardDyadicGrid d) F x ≤ t → F x ≤ t := by
  let : NeZero d := ⟨hd.ne'⟩
  let G := standardDyadicGrid d
  have hG := standard_isDyadicGrid d
  filter_upwards [ae_dyadic_differentiation F hF] with x hx
  intro t ht
  have hlim := ((dyadic_grid_differentiation_at_lebesguePoint F hF x hx.1 G hG).1 0).2
  apply le_of_tendsto' hlim
  intro n
  let i := dyadicContaining G hG (0 - (n : ℤ)) x
  have hxi : x ∈ dyadicBox (G.cube i) := (dyadicContaining_spec G hG _ x).2
  have hle : dyadicAbsAverage F (G.cube i) ≤ (t : ℝ≥0∞) :=
    (show dyadicAbsAverage F (G.cube i) ≤ dyadicMaximal G F x from
      le_iSup_of_le i (le_iSup
        (fun _ : x ∈ dyadicBox (G.cube i) => dyadicAbsAverage F (G.cube i)) hxi)).trans ht
  rw [dyadicAbsAverage_of_nonneg F hF (ae_of_all _ hF0),
    ← ENNReal.ofReal_coe_nnreal] at hle
  exact (ENNReal.ofReal_le_ofReal_iff t.coe_nonneg).mp hle

private theorem cubeMaximal_moment_le (hd : 0 < d) {q : ℝ} (hq : 1 < q) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ f : Point → ℂ,
      MemLp f (ENNReal.ofReal q) volume →
        (∫⁻ x, cubeMaximal f x ^ q) ≤ K * ∫⁻ x, ‖f x‖ₑ ^ q := by
  obtain ⟨A, B, hA, hAt, hB, hBt, hcomp⟩ :=
    ball_cube_maximal_comparison (d := d) (show 1 ≤ d by omega)
  obtain ⟨C, hC⟩ := centeredBallMaximal_strong_finite d hd q hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  refine ⟨B ^ q * (C : ℝ≥0∞) ^ q, ENNReal.mul_ne_top
    ((ENNReal.rpow_lt_top_iff_of_pos hq0).mpr hBt).ne
    ((ENNReal.rpow_lt_top_iff_of_pos hq0).mpr ENNReal.coe_lt_top).ne, ?_⟩
  intro f hf
  have hmoment := ENNReal.rpow_le_rpow (hC f hf).1 hq0.le
  have hone : (1 / q) * q = 1 := by field_simp
  rw [← ENNReal.rpow_mul, hone, ENNReal.rpow_one, ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, hone,
    ENNReal.rpow_one] at hmoment
  calc
    _ ≤ ∫⁻ x, B ^ q * centeredBallMaximal f x ^ q := by
      apply lintegral_mono
      intro x
      dsimp only
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
      exact ENNReal.rpow_le_rpow (hcomp f x).2 hq0.le
    _ = B ^ q * ∫⁻ x, centeredBallMaximal f x ^ q :=
      lintegral_const_mul _ ((centeredBallMaximal_measurable d hd f).pow_const q)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right hmoment _

private theorem lintegral_rpow_le_of_ae_bound {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E]
    {v : Point → E} (hvm : Measurable v) {q : ℝ} (hq : 1 ≤ q) {b : ℝ≥0∞}
    (hv : ∀ᵐ x ∂volume, ‖v x‖ₑ ≤ b) :
    (∫⁻ x, ‖v x‖ₑ ^ q) ≤ b ^ (q - 1) * ∫⁻ x, ‖v x‖ₑ := by
  calc
    _ ≤ ∫⁻ x, b ^ (q - 1) * ‖v x‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [hv] with x hx
      conv_lhs => rw [show q = (q - 1) + 1 by ring]
      rw [ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hq) zero_le_one, ENNReal.rpow_one]
      exact mul_le_mul_left (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hq)) _
    _ = _ := lintegral_const_mul _ hvm.enorm

private theorem dyadicAverage_apply {ι : Type} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {u : Point → PiLp p (fun _ : ι => ℝ)} (hu : Integrable u volume) (Q : Cube d) (j : ι) :
    dyadicAverage u Q j = dyadicAverage (fun x => u x j) Q := by
  let L : PiLp p (fun _ : ι => ℝ) →L[ℝ] ℝ := PiLp.proj p _ j
  have h := L.integral_comp_comm (μ := volume.restrict (dyadicBox Q)) hu.integrableOn
  change (∫ x in dyadicBox Q, u x j) = (∫ x in dyadicBox Q, u x) j at h
  change (volume (dyadicBox Q)).toReal⁻¹ * (∫ x in dyadicBox Q, u x) j =
    (volume (dyadicBox Q)).toReal⁻¹ * ∫ x in dyadicBox Q, u x j
  rw [h]

private theorem enorm_complex_ofReal (r : ℝ) : ‖(r : ℂ)‖ₑ = ‖r‖ₑ :=
  (ofReal_norm (r : ℂ)).symm.trans
    ((congrArg ENNReal.ofReal (Complex.norm_real r)).trans (ofReal_norm r))

private theorem enorm_complex_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    ‖(r : ℂ)‖ₑ = ENNReal.ofReal r :=
  (enorm_complex_ofReal r).trans (Real.enorm_of_nonneg hr)

private theorem sum_enorm_rpow_eq {ι : Type} [Fintype ι] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {q : ℝ} (hq : 0 < q) (hp : p.toReal = q) (v : PiLp p (fun _ : ι => ℝ)) :
    (∑ j, ‖(v j : ℂ)‖ₑ ^ q) = ‖v‖ₑ ^ q := by
  conv_rhs => rw [← edist_zero_right, PiLp.edist_eq_sum (hp ▸ hq)]
  rw [hp, ← ENNReal.rpow_mul, show 1 / q * q = 1 by field_simp, ENNReal.rpow_one]
  simp only [PiLp.zero_apply, edist_zero_right, enorm_complex_ofReal]

private theorem weakConstant_rpow_div (q : ℝ) (hq : 0 < q) {t : ℝ≥0∞}
    (ht : t ≠ 0) (htt : t ≠ ∞) (a : ℝ≥0∞) :
    a * t ^ (q - 1) / t ^ q = a / t := by
  have htq := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr ht) hq.le).ne'
  have htqt := ((ENNReal.rpow_lt_top_iff_of_pos hq).mpr htt.lt_top).ne
  rw [ENNReal.rpow_sub q 1 ht htt, ENNReal.rpow_one]
  simp only [div_eq_mul_inv]
  calc
    _ = a * t⁻¹ * (t ^ q * (t ^ q)⁻¹) := by ac_rfl
    _ = _ := by rw [ENNReal.mul_inv_cancel htq htqt, mul_one]

/-- The finite-family Fefferman–Stein weak endpoint, uniformly in cardinality. -/
theorem cubeVectorMaximal_weak_one : Specs.AN06.Maximal.cubeVectorMaximalWeakOneType := by
  classical
  intro d hd q hq
  let A : ℝ≥0∞ := (3 : ℝ≥0∞) ^ d
  let D : ℝ≥0∞ := (2 : ℝ≥0∞) ^ d
  have hAt : A ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hDt : D ≠ ∞ := ENNReal.pow_ne_top (by norm_num)
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨K, hKt, hK⟩ := cubeMaximal_moment_le hd hq
  let W := A ^ q * K * D ^ (q - 1)
  have hWt : W ≠ ∞ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top ((ENNReal.rpow_lt_top_iff_of_pos hq0).2 hAt.lt_top).ne hKt)
    ((ENNReal.rpow_lt_top_iff_of_pos (sub_pos.mpr hq)).2 hDt.lt_top).ne
  refine ⟨(A + W).toNNReal, ?_⟩
  intro ι inst f hf F hF t ht
  rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.mpr ⟨hAt, hWt⟩)]
  let τ := ENNReal.ofReal t
  let s : ℝ≥0 := ⟨t, ht.le⟩
  have hs : 0 < s := ht
  have ht0 : τ ≠ 0 := (ENNReal.ofReal_pos.mpr ht).ne'
  have hts : (s : ℝ≥0∞) = τ := (ENNReal.ofReal_coe_nnreal (p := s)).symm
  let p := ENNReal.ofReal q
  have hp : p.toReal = q := ENNReal.toReal_ofReal hq0.le
  have hOne : 1 ≤ p := by simpa [p] using ENNReal.ofReal_le_ofReal hq.le
  let : Fact (1 ≤ p) := ⟨hOne⟩
  let E : Type := PiLp p (fun _ : ι => ℝ)
  let u (x : EuclideanSpace ℝ (Fin d)) : E := @WithLp.toLp p (ι → ℝ) (fun j => ‖f j x‖)
  have huNorm (x : EuclideanSpace ℝ (Fin d)) : ‖u x‖ = F x := by
    have hp0 : 0 < p.toReal := hp ▸ hq0
    rw [PiLp.norm_eq_sum hp0, hp]
    simp only [u, Real.norm_of_nonneg (norm_nonneg _), F]
  have hF0 (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ F x := huNorm x ▸ norm_nonneg _
  have hum : Measurable u :=
    (WithLp.measurable_toLp p (ι → ℝ)).comp (Measurable.of_eval fun j => (hf j).norm)
  have hui : Integrable u volume := hF.mono' hum.aestronglyMeasurable (ae_of_all _ fun x => (huNorm x).le)
  have hNorm (x : EuclideanSpace ℝ (Fin d)) : ‖F x‖ₑ = ‖u x‖ₑ := by
    rw [Real.enorm_of_nonneg (hF0 x), ← huNorm, ofReal_norm]
  let L := eLpNorm F 1 volume
  have hL : (∫⁻ x, ‖u x‖ₑ) = L := by
    change _ = eLpNorm F 1 volume
    rw [eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable]
    exact lintegral_congr (fun x => (hNorm x).symm)
  have hLt : L < ∞ := (memLp_one_iff_integrable.mpr hF).eLpNorm_lt_top

  -- Replace the vector of moduli by its average on every stopping cube.
  let G := standardDyadicGrid d
  have hG := standard_isDyadicGrid d
  let I := dyadicStoppingCubes G univ F s
  let Q (i : I) : Cube d := G.cube i.1
  let B (i : I) := dyadicBox (Q i)
  obtain ⟨hpart, hparent⟩ := dyadicMaximal_stopping G hG F s hs
    (tendsto_dyadicAbsAverage_ancestor G hG hd F hF.hasFiniteIntegral)
  let : Countable I := hpart.1.to_subtype
  have hdis : Pairwise (Disjoint on B) := hpart.2.1.subtype
  let a (i : I) := dyadicAverage u (Q i)
  let v : (EuclideanSpace ℝ (Fin d)) → E := replaceOn B a u
  have hvm : Measurable v := measurable_replaceOn hdis (fun i => measurableSet_dyadicBox (Q i)) a hum
  have hmean (i : I) : ‖a i‖ₑ ≤ dyadicAbsAverage F (Q i) := by
    have hm0 := dyadic_volume_ne_zero (Q i)
    have hmt := dyadic_volume_ne_top (Q i)
    apply (ENNReal.le_div_iff_mul_le (Or.inl hm0) (Or.inl hmt)).mpr
    exact (enorm_dyadicAverage_mul_volume_le u (Q i)).trans_eq
      (lintegral_congr fun x => (hNorm x).symm)
  have hvBound : ∀ᵐ x ∂volume, ‖v x‖ₑ ≤ D * τ := by
    filter_upwards [ae_le_dyadicMaximal_of_nonneg hd F hF.locallyIntegrable hF0] with x hx
    by_cases hxB : x ∈ ⋃ i, B i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hxB
      change ‖replaceOn B a u x‖ₑ ≤ _
      rw [replaceOn_eq_of_mem hdis a u hi]
      exact (hmean i).trans (hts ▸ hparent i.1 i.2)
    · change ‖replaceOn B a u x‖ₑ ≤ _
      rw [replaceOn_eq_of_notMem a u hxB, ← hNorm, Real.enorm_of_nonneg (hF0 x)]
      have hxD : dyadicMaximal G F x ≤ s := by
        exact not_lt.mp (fun h => hxB (hpart.2.2.1.symm ▸ h))
      change ENNReal.ofReal (F x) ≤ D * τ
      calc
        _ ≤ ENNReal.ofReal (s : ℝ) := ENNReal.ofReal_le_ofReal (hx s hxD)
        _ = τ := rfl
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_left hD τ
  have hvMass : (∫⁻ x, ‖v x‖ₑ) ≤ L :=
    (lintegral_replaceOn_enorm_le Q hdis u).trans_eq hL
  have hvMoment : (∫⁻ x, ‖v x‖ₑ ^ q) ≤ (D * τ) ^ (q - 1) * L :=
    (lintegral_rpow_le_of_ae_bound hvm hq.le hvBound).trans (mul_le_mul_right hvMass _)
  have hvFin : (∫⁻ x, ‖v x‖ₑ ^ q) < ∞ := hvMoment.trans_lt <|
    ENNReal.mul_lt_top ((ENNReal.rpow_lt_top_iff_of_pos (sub_pos.mpr hq)).mpr
      (ENNReal.mul_lt_top hDt.lt_top ENNReal.ofReal_lt_top)) hLt

  let g (j : ι) (x : EuclideanSpace ℝ (Fin d)) : ℂ := (v x j : ℂ)
  have hgm (j : ι) : Measurable (g j) :=
    Complex.continuous_ofReal.measurable.comp ((PiLp.continuous_apply p _ j).measurable.comp hvm)
  have hglp (j : ι) : MemLp (g j) p volume := by
    have hgm' := (hgm j).aestronglyMeasurable (μ := volume)
    apply (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
      (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hgm').2
    rw [hp]
    refine (lintegral_mono fun x => ENNReal.rpow_le_rpow ?_ hq0.le).trans_lt hvFin
    simpa only [g, enorm_complex_ofReal] using PiLp.enorm_apply_le (v x) j

  -- The triples account for the points where the comparison with the replacement can fail.
  let X : Set (EuclideanSpace ℝ (Fin d)) := ⋃ i, cubeSet (cubeDilate 3 (by norm_num) (Q i))
  have hX : volume X ≤ A * (L / τ) := by
    calc
      _ ≤ ∑' i : I, volume (cubeSet (cubeDilate 3 (by norm_num) (Q i))) := measure_iUnion_le _
      _ = A * ∑' i : I, volume (B i) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by
          rw [measure_congr (dyadicBox_ae_eq (Q i))]
          simpa [A] using volume_cubeDilate 3 (by norm_num) (Q i)
      _ ≤ _ := by
        have hsum := dyadicMaximal_volume_sum G hG F s hs
        rw [hts, ← eLpNorm_one_eq_lintegral_enorm hF.aestronglyMeasurable] at hsum
        rw [ENNReal.div_eq_inv_mul]
        exact mul_le_mul_right hsum _

  have hdom (j : ι) (x : EuclideanSpace ℝ (Fin d)) (hx : x ∉ X) : cubeMaximal (f j) x ≤ A * cubeMaximal (g j) x := by
    apply cubeMaximal_le_of_replacement Q hdis _ _ _ _ hx
    · intro y hy
      have hvu : v y = u y := replaceOn_eq_of_notMem a u hy
      change ‖f j y‖ₑ = ‖(v y j : ℂ)‖ₑ
      rw [hvu]
      exact (ofReal_norm (f j y)).symm.trans (enorm_complex_of_nonneg (norm_nonneg (f j y))).symm
    · intro i
      have hi (y : (EuclideanSpace ℝ (Fin d))) (hy : y ∈ B i) : v y = a i := replaceOn_eq_of_mem hdis a u hy
      have hcoord : a i j = dyadicAverage (fun x => ‖f j x‖) (Q i) :=
        dyadicAverage_apply hui (Q i) j
      have hcoord0 : 0 ≤ a i j := by
        rw [hcoord]
        exact mul_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg) (integral_nonneg fun _ => norm_nonneg _)
      have hfi : IntegrableOn (fun y => ‖f j y‖) (B i) volume := by
        exact ((PiLp.proj p (fun _ : ι => ℝ) j : E →L[ℝ] ℝ).integrable_comp hui).integrableOn
      calc
        _ = ∫⁻ y in B i, ENNReal.ofReal ‖f j y‖ := lintegral_congr fun y => (ofReal_norm _).symm
        _ = ∫⁻ _ in B i, ENNReal.ofReal (a i j) := by
          rw [hcoord, lintegral_ofReal_dyadicAverage _ _ hfi (fun _ => norm_nonneg _)]
        _ = _ := setLIntegral_congr_fun (measurableSet_dyadicBox _) fun y hy => by
          change ENNReal.ofReal (a i j) = ‖(v y j : ℂ)‖ₑ
          rw [hi y hy, enorm_complex_of_nonneg hcoord0]

  -- Sum the scalar moment bounds before applying Markov's inequality.
  let H (x : EuclideanSpace ℝ (Fin d)) := A ^ q * ∑ j, cubeMaximal (g j) x ^ q
  have hMm (j : ι) : Measurable (fun x => cubeMaximal (g j) x ^ q) :=
    (measurable_cubeMaximal ((hglp j).locallyIntegrable hOne)).pow_const q
  have hSum : Measurable (fun x => ∑ j, cubeMaximal (g j) x ^ q) :=
    Finset.measurable_sum _ (fun j _ => hMm j)
  have hHm : Measurable H := hSum.const_mul _
  have hH : (∫⁻ x, H x) ≤ W * τ ^ (q - 1) * L := by
    calc
      _ = A ^ q * ∑ j, ∫⁻ x, cubeMaximal (g j) x ^ q := by
        change (∫⁻ x, A ^ q * ∑ j, cubeMaximal (g j) x ^ q) = _
        rw [lintegral_const_mul _ hSum, lintegral_finsetSum _ (fun j _ => hMm j)]
      _ ≤ A ^ q * ∑ j, K * ∫⁻ x, ‖g j x‖ₑ ^ q :=
        mul_le_mul_right (Finset.sum_le_sum fun j _ => hK (g j) (hglp j)) _
      _ = A ^ q * K * ∫⁻ x, ‖v x‖ₑ ^ q := by
        rw [← Finset.mul_sum, ← mul_assoc, ← lintegral_finsetSum]
        · congr 1
          exact lintegral_congr fun x => sum_enorm_rpow_eq hq0 hp (v x)
        · exact fun j _ => (hgm j).enorm.pow_const q
      _ ≤ A ^ q * K * ((D * τ) ^ (q - 1) * L) := mul_le_mul_right hvMoment _
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hq.le)]; simp only [W, mul_assoc]
  let Y : Set (EuclideanSpace ℝ (Fin d)) := {x | τ ^ q ≤ H x}
  have hY : volume Y ≤ (W * τ ^ (q - 1) * L) / τ ^ q := by
    have htq := (ENNReal.rpow_pos_of_nonneg (pos_iff_ne_zero.mpr ht0) hq0.le).ne'
    have htqt : τ ^ q ≠ ∞ :=
      ((ENNReal.rpow_lt_top_iff_of_pos hq0).mpr ENNReal.ofReal_lt_top).ne
    exact (meas_ge_le_lintegral_div hHm.aemeasurable htq htqt).trans (ENNReal.div_le_div_right hH _)
  have hset : {x | τ < (∑ j, cubeMaximal (f j) x ^ q) ^ (1 / q)} ⊆ X ∪ Y := by
    intro x hx
    by_cases hxX : x ∈ X
    · exact Or.inl hxX
    · refine Or.inr ?_
      have hineq := ENNReal.rpow_lt_rpow hx hq0
      rw [← ENNReal.rpow_mul, show 1 / q * q = 1 by field_simp, ENNReal.rpow_one] at hineq
      refine hineq.le.trans ?_
      dsimp only [H]
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ hq0.le]
        exact ENNReal.rpow_le_rpow (hdom j x hxX) hq0.le
  change volume {x | τ < (∑ j, cubeMaximal (f j) x ^ q) ^ (1 / q)} ≤ (A + W) * L / τ
  calc
    _ ≤ volume (X ∪ Y) := measure_mono hset
    _ ≤ volume X + volume Y := measure_union_le X Y
    _ ≤ A * (L / τ) + (W * τ ^ (q - 1) * L) / τ ^ q := add_le_add hX hY
    _ = _ := by
      rw [mul_right_comm W, weakConstant_rpow_div q hq0 ht0 ENNReal.ofReal_ne_top]
      simp only [div_eq_mul_inv, add_mul, mul_assoc]

end

end AN06.Maximal
