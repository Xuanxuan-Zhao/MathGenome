import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SliceTrace
import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.FlatFractionalLift
/-! AN11-C05-05, flat right inverse. Multiply the tangential blocks by scaled
continuous tents. The normal translation estimate and the tangential block
estimate give joint first-difference control, so dyadic synthesis applies
without a Fourier support assumption on the normal factor. Absolute Lp
summability identifies the continuous slice series almost everywhere. -/

noncomputable section
open MeasureTheory P102.Fractional Set Filter
open scoped ENNReal Topology
open Specs.AN06.Fourier Specs.FourierAN06.Scales
open Specs.FourierAN06.Scales.HigherDifference
open Specs.JointAnalysis.AN11.SliceTrace Specs.JointAnalysis.AN11.FlatFractionalLift
namespace JointAnalysis.AN11.FlatFractionalLift
open SliceTrace
open private FourierAN06.Scales.regular_reconstruction besovSequence besovNorm_eq
  block_difference_le sequence_bound
  from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Scales.BesovToHigherDifferences
open private AN06.FunctionSpaces.dyadicWeight dyadicWeight_pos dyadicWeight_neg
  summable_dyadicWeight dyadicWeight_add_exponent
  from MathGenome.Internal.HarmonicAnalysis01.AN06.FunctionSpaces.BesovToDifference
open private diff_bounds from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.BesovGagliardo
local notation "wt" => AN06.FunctionSpaces.dyadicWeight
variable {n : ℕ} {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
set_option backward.isDefEq.respectTransparency false

private lemma pn (p : ℝ≥0∞) [Fact (1 ≤ p)] : p ≠ 0 :=
  (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

private def tent (t : ℝ) := max 0 (1 - |t|)
private lemma tc : Continuous tent := by unfold tent; fun_prop
private lemma tm (p : ℝ≥0∞) : MemLp tent p volume := by
  apply tc.memLp_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1:ℝ)) (b := 1))
  intro x hx
  apply abs_le.mp
  by_contra! h
  exact hx (max_eq_left (by linarith : 1 - |x| ≤ 0))

private def N (p : ℝ≥0∞) := eLpNorm tent p volume

private lemma normal (hp : p ≠ ∞) :
    ∃ A : ℝ≥0∞, A < ∞ ∧ ∀ a : ℝ,
      eLpNorm (fun t => tent (t+a) - tent t) p volume ≤
        A * ENNReal.ofReal (min 1 |a|) * N p := by
  have hn : N p ≠ 0 := by
    intro h
    have he := Measure.eq_of_ae_eq ((eLpNorm_eq_zero_iff (pn p)).mp h) tc continuous_const
    simpa [tent] using congrFun he 0
  let B := volume (Icc (-2:ℝ) 2) ^ (1/p.toReal)
  have hb : B < ∞ := by unfold B; rw [Real.volume_Icc]; finiteness
  refine ⟨B / N p + 2, by finiteness, fun a => ?_⟩
  by_cases ha : |a| ≤ 1
  · rw [min_eq_right ha, add_mul, add_mul]
    apply le_trans _ le_self_add
    have eq : B / N p * ENNReal.ofReal |a| * N p = ENNReal.ofReal |a| * B := by
      rw [mul_comm _ (ENNReal.ofReal _), mul_assoc, ENNReal.div_mul_cancel hn (tm p).ne]
    rw [eq, ← Real.enorm_eq_ofReal (abs_nonneg a)]
    apply le_trans _ (eLpNorm_indicator_const (μ := volume) (c := |a|)
      (s := Icc (-2:ℝ) 2) measurableSet_Icc.nullMeasurableSet (pn p) hp).le
    apply eLpNorm_mono (Continuous.aestronglyMeasurable (by unfold tent; fun_prop))
    intro x
    by_cases h : x ∈ Icc (-2:ℝ) 2
    · rw [indicator_of_mem h, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      have h1 := abs_add_le x a
      have h2 := abs_add_le (x+a) (-a)
      rw [add_neg_cancel_right, abs_neg] at h2
      unfold tent
      rw [abs_le]
      constructor <;> cases le_total 0 (1 - |x+a|) <;> cases le_total 0 (1 - |x|) <;>
        simp only [max_def] <;> split_ifs <;> linarith [abs_nonneg a]
    · have hx : 2 < |x| := lt_of_not_ge (mt abs_le.mp h)
      have hh := abs_add_le (x+a) (-a)
      rw [add_neg_cancel_right, abs_neg] at hh
      simp [tent, max_eq_left (show 1 - |x+a| ≤ 0 by linarith),
        max_eq_left (show 1 - |x| ≤ 0 by linarith)]
  · rw [min_eq_left (le_of_not_ge ha), ENNReal.ofReal_one, mul_one, add_mul]
    apply le_trans _ le_add_self
    refine (eLpNorm_sub_le (f := tent ∘ (· + a)) (g := tent) Fact.out).trans ?_
    rw [eLpNorm_comp_measurePreserving tc.aestronglyMeasurable
      (measurePreserving_add_right volume a), two_mul]
    exact le_rfl

private def φ (j : ℕ) (t : ℝ) := tent (2^j*t)
omit [Fact (1 ≤ p)] in
private lemma scale (j : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    eLpNorm (fun t : ℝ => f (2^j*t)) p volume =
      ENNReal.ofReal (wt (-(1/p.toReal)) j) * eLpNorm f p volume := by
  have hj : 0 < (2:ℝ)^j := by positivity
  change eLpNorm (f ∘ fun t : ℝ => 2^j*t) p volume = _
  rw [← eLpNorm_map_measure hf.aestronglyMeasurable
    (show AEMeasurable (fun t : ℝ => 2^j*t) volume by fun_prop),
    Real.map_volume_mul_left hj.ne', abs_of_pos (inv_pos.mpr hj),
    eLpNorm_smul_measure_of_ne_zero (by positivity), smul_eq_mul,
    ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.ofReal_rpow_of_nonneg
      (by positivity) (by positivity), Real.inv_rpow hj.le,
    AN06.FunctionSpaces.dyadicWeight, Real.rpow_mul (by norm_num), Real.rpow_natCast,
    Real.rpow_neg hj.le]

private lemma pc (j : ℕ) : Continuous (φ j) := tc.comp (by fun_prop : Continuous (fun t : ℝ => 2^j*t))

private lemma scalar {f : ℝ → ℝ} (hf : Continuous f) (g : EuclideanLp n p) :
    eLpNorm (fun t => f t • g) p volume = eLpNorm f p volume * ‖g‖ₑ := by
  rw [mul_comm, ← eLpNorm_enorm f hf.aestronglyMeasurable,
    ← eLpNorm_const_mul_ennreal (hf.enorm.aestronglyMeasurable)]
  apply eLpNorm_congr_enorm_ae (by fun_prop) ((measurable_const.mul hf.enorm.measurable).aestronglyMeasurable)
  exact Eventually.of_forall fun t => by simp [enorm_smul, mul_comm]

private lemma tensor (hp : p ≠ ∞) (j : ℕ) (g : EuclideanLp n p) :
    ∃ u : EuclideanLp (n+1) p, Profile u (fun t => φ j t • g) ∧
      ‖u‖ₑ = ENNReal.ofReal (wt (-(1/p.toReal)) j) * N p * ‖g‖ₑ := by
  let y (z : Domain (n+1)) : Domain n := WithLp.toLp 2 (fun i => z i.succ)
  let u (z : Domain (n+1)) := φ j (z 0) • g (y z)
  have hy : Continuous y := by unfold y; fun_prop
  have hm : AEStronglyMeasurable u volume :=
    (((pc j).comp (by fun_prop : Continuous (fun z : Domain (n+1) => z 0))).stronglyMeasurable.smul
      ((Lp.stronglyMeasurable g).comp_measurable hy.measurable) : StronglyMeasurable u).aestronglyMeasurable
  have he : eLpNorm u p volume = ENNReal.ofReal (wt (-(1/p.toReal)) j) * N p * ‖g‖ₑ := by
    rw [← eLpNorm_comp_measurePreserving hm (point_preserving n)]
    have eq : u ∘ (fun z : ℝ × Domain n => point z.1 z.2) =
        fun z => φ j z.1 • g z.2 := by
      funext z
      simp [u, point, y]
    rw [eq, ← show eLpNorm (φ j) p volume = ENNReal.ofReal (wt (-(1/p.toReal)) j) * N p
      from scale j tc, Lp.enorm_def]
    have hφ := (pc j).aestronglyMeasurable (μ := volume)
    have hg := (Lp.memLp g).aestronglyMeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (pn p) hp (by rw [← eq]; exact hm.comp_measurePreserving (point_preserving n)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (pn p) hp hφ,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (pn p) hp hg]
    simp only [enorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
    rw [lintegral_prod_mul (hφ.enorm.pow_const p.toReal) (hg.enorm.pow_const p.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  have hn : N p < ∞ := (tm p).eLpNorm_lt_top
  have hu : MemLp u p volume := by rw [memLp_iff]; rw [he]; finiteness
  refine ⟨hu.toLp u, ?_, (Lp.enorm_toLp hu).trans he⟩
  filter_upwards [Measure.ae_ae_of_ae_prod
    ((point_preserving n).quasiMeasurePreserving.ae hu.coeFn_toLp)] with t ht
  apply (Lp.coeFn_smul (φ j t) g).trans
  filter_upwards [ht] with x hx
  rw [hx]
  simp [point,u,y]


private lemma tensor_diff (hp : p ≠ ∞) {A B : ℝ≥0∞}
    (ha : ∀ a : ℝ, eLpNorm (fun t => tent (t+a) - tent t) p volume ≤
      A * ENNReal.ofReal (min 1 |a|) * N p)
    (j : ℕ) (g : EuclideanLp n p) (u : EuclideanLp (n+1) p)
    (hu : Profile u (fun t => φ j t • g))
    (he : ‖u‖ₑ = ENNReal.ofReal (wt (-(1/p.toReal)) j) * N p * ‖g‖ₑ)
    (hg : ∀ h, ‖difference 1 h g‖ₑ ≤ B * ENNReal.ofReal (min 1 ((2^j * ‖h‖)^1)) * ‖g‖ₑ)
    (z : Domain (n+1)) :
    ‖difference 1 z u‖ₑ ≤ (A+B) * ENNReal.ofReal (min 1 ((2^j * ‖z‖)^1)) * ‖u‖ₑ := by
  obtain ⟨a,h,rfl⟩ : ∃ a h, z = point a h := by
    refine ⟨z 0, WithLp.toLp 2 (fun i => z i.succ), ?_⟩
    ext i; cases i using Fin.cases <;> simp [point]
  have hz := point_norm a h
  rw [Real.norm_eq_abs] at hz
  have h1 : |a| ≤ ‖point a h‖ := by nlinarith [norm_nonneg (point a h)]
  have h2 : ‖h‖ ≤ ‖point a h‖ := by nlinarith [norm_nonneg (point a h)]
  have hc := pc j
  have hm : MemLp (fun t => φ j t • g) p volume := by
    rw [memLp_iff]
    rw [scalar hc, show eLpNorm (φ j) p volume = _ from scale (p := p) j tc]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (tm p).eLpNorm_lt_top) enorm_lt_top
  rw [← profile_shift hp hu hm a h, he, pow_one, add_mul, add_mul]
  have eq : (fun t => shift h (φ j (t+a) • g) - φ j t • g) =
      (fun t => (φ j (t+a) - φ j t) • shift h g) +
      (fun t => φ j t • (shift h g - g)) := by
    funext t
    simp only [Pi.add_apply, sub_smul, smul_sub, show ∀ r : ℝ, shift h (r • g) = r • shift h g from fun r => ((shift h).restrictScalars ℝ).map_smul r g]
    abel
  rw [eq]
  apply (eLpNorm_add_le Fact.out).trans
  apply add_le_add
  · rw [scalar (by fun_prop), shift_norm]
    have eq' : (fun t => φ j (t+a) - φ j t) =
        fun t => (fun x => tent (x+2^j*a) - tent x) (2^j*t) := by
      simp [φ, mul_add]
    rw [eq', scale j (f := fun x => tent (x+2^j*a) - tent x) (by unfold tent; fun_prop)]
    have b := ha (2^j*a)
    rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^j)] at b
    apply le_trans (mul_le_mul_left (mul_le_mul_right
      (b.trans (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal
        (min_le_min le_rfl (mul_le_mul_of_nonneg_left h1 (by positivity)))) _) _)) _) _)
    exact le_of_eq (by ac_rfl)
  · rw [scalar hc, show eLpNorm (φ j) p volume = _ from scale (p := p) j tc]
    have b := hg h
    rw [pow_one] at b
    change ‖shift h g - g‖ₑ ≤ _ at b
    apply le_trans (mul_le_mul_right (b.trans (mul_le_mul_left (mul_le_mul_right
      (ENNReal.ofReal_le_ofReal (min_le_min le_rfl (mul_le_mul_of_nonneg_left h2
        (by positivity)))) _) _)) _)
    unfold N
    exact le_of_eq (by ac_rfl)

private lemma profiles {g : ℕ → EuclideanLp n p} {u : ℕ → EuclideanLp (n+1) p}
    (hg : Summable (fun j => ‖g j‖)) (hu : ∑' j, ‖u j‖ₑ ≠ ∞)
    (hf : ∀ j, Profile (u j) (fun t => φ j t • g j)) :
    Continuous (fun t => ∑' j, φ j t • g j) ∧
      Profile (⇑(∑' j, u j)) (fun t => ∑' j, φ j t • g j) := by
  have b (j : ℕ) (t : ℝ) : ‖φ j t • g j‖ ≤ ‖g j‖ := by
    rw [norm_smul, Real.norm_eq_abs, φ, tent, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one
      (sub_le_self _ (abs_nonneg _)))
  refine ⟨continuous_tsum (fun j => (pc j).smul continuous_const) hg b, ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod ((point_preserving n).quasiMeasurePreserving.ae
    (Lp.coeFn_tsum hu)), ae_all_iff.mpr hf] with t ht h
  have hs := (hg.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => b j t)).tsum_ofReal_lt_top
  simp only [ofReal_norm] at hs
  apply (Lp.coeFn_tsum hs.ne).trans
  filter_upwards [ht, ae_all_iff.mpr h] with x hx h'
  rw [hx]
  exact tsum_congr h'


private lemma synth (hp : p < ∞) (hs : 0 < s) (hs' : s < 1) {C : ℝ≥0∞} (hc : C < ∞) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ (u : ℕ → EuclideanLp (n+1) p) (b : ℕ → ℝ≥0∞),
      eLpNorm b p Measure.count < ∞ →
      (∀ j, b j = ENNReal.ofReal (wt s j) * ‖u j‖ₑ) →
      (∀ j h, ‖difference 1 h (u j)‖ₑ ≤
        C * ENNReal.ofReal (min 1 ((2^j * ‖h‖)^1)) * ‖u j‖ₑ) →
      (∑' j, ‖u j‖ₑ ≠ ∞) ∧
      ‖∑' j, u j‖ₑ + seminorm univ s p (⇑(∑' j, u j)) ≤ K * eLpNorm b p Measure.count := by
  obtain ⟨_,D,_,_,_,hd,hD⟩ := diff_bounds (d := n+1) hp hs hs'
  obtain ⟨E,_,he,hE⟩ := FourierAN06.Scales.HigherDifference.norm_comparison
    1 s p (by decide) hs (by simpa using hs') Fact.out
  let L := ∑' j, ENNReal.ofReal (wt (-s) j)
  let W := ∑' j, ENNReal.ofReal (wt (max (s - (↑(1:ℕ):ℝ)) (-s)) j)
  have hl : L < ∞ := (summable_dyadicWeight (neg_neg_of_pos hs)).tsum_ofReal_lt_top
  have hw : W < ∞ := (summable_dyadicWeight
    (max_lt (sub_neg.mpr (by simpa using hs')) (neg_neg_of_pos hs))).tsum_ofReal_lt_top
  refine ⟨D * (E * (L + C * W * 2)), by finiteness, fun u b hb eq h => ?_⟩
  have ht : ∑' j, ‖u j‖ₑ ≤ L * eLpNorm b p Measure.count := by
    unfold L
    rw [← ENNReal.tsum_mul_right]
    apply ENNReal.tsum_le_tsum
    intro j
    have hle := enorm_le_eLpNorm_count b j (pn p)
    rw [enorm_eq_self, eq] at hle
    apply le_trans _ (mul_le_mul_right hle _)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (dyadicWeight_pos _ _).le, dyadicWeight_neg,
      inv_mul_cancel₀ (dyadicWeight_pos _ _).ne', ENNReal.ofReal_one, one_mul]
  have hf := (ht.trans_lt (ENNReal.mul_lt_top hl hb)).ne
  have hu : Summable u := Summable.of_norm (by
    simpa only [toReal_enorm] using ENNReal.summable_toReal hf)
  refine ⟨hf, (hD _).2.trans ?_⟩
  rw [mul_assoc D, mul_assoc E, add_mul]
  apply mul_le_mul_right
  apply (hE _).1.trans
  apply mul_le_mul_right
  exact add_le_add ((tsum_of_enorm_bounded ENNReal.summable.hasSum
    (fun j => le_rfl : ∀ j, ‖u j‖ₑ ≤ ‖u j‖ₑ)).trans ht)
    (sequence_bound 1 Fact.out u hu b eq h)

private abbrev Full (n : ℕ) (s : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :=
  Space ℂ (univ : Set (Domain n)) s p

private lemma proj :
    ∃ P : Full n s p →ₗ[ℂ] EuclideanLp n p,
      (∀ v, ⇑(P v) = ⇑(firstProjection v)) ∧
      (∀ v, ‖P v‖ₑ = ‖firstProjection v‖ₑ) ∧
      Function.Injective P ∧
      ∀ u : EuclideanLp n p, seminorm univ s p u < ∞ → p ≠ ∞ → ∃ v, P v = u := by
  have h : ∃ J : Lp ℂ p (domainMeasure (univ : Set (Domain n))) ≃ₗ[ℂ] EuclideanLp n p,
      (∀ u, ⇑(J u) = ⇑u) ∧ ∀ u, ‖J u‖ₑ = ‖u‖ₑ := by
    rw [show domainMeasure (univ : Set (Domain n)) = volume from Measure.restrict_univ]
    exact ⟨LinearEquiv.refl _ _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨J,hj,hn⟩ := h
  refine ⟨J.toLinearMap.comp firstProjection, fun _ => hj _, fun _ => hn _,
    J.injective.comp firstProjection_injective, fun u hu hp => ?_⟩
  have he := hj (J.symm u)
  rw [J.apply_symm_apply] at he
  rw [he] at hu
  obtain ⟨v,hv⟩ := (firstProjection_range_seminorm hp _).mpr hu
  exact ⟨v, show J (firstProjection v) = u by rw [hv, J.apply_symm_apply]⟩

private lemma exact_norm (hp : p ≠ ∞) (v : Full n s p) (u : EuclideanLp n p)
    (he : ⇑u = ⇑(firstProjection v)) (hn : ‖u‖ₑ = ‖firstProjection v‖ₑ) :
    ‖v‖ₑ = ‖u‖ₑ + seminorm univ s p u := by
  have hfin := (firstProjection_range_seminorm hp (firstProjection v)).mp ⟨v,rfl⟩
  rw [← ofReal_norm, space_norm hp, ENNReal.ofReal_add (norm_nonneg _)
    ENNReal.toReal_nonneg, ofReal_norm, ENNReal.ofReal_toReal hfin.ne, he, hn]

private lemma build (hn : 0 < n) (hp : p < ∞) (hs : 1/p.toReal < s) (hs' : s < 1)
    (r : InhomogeneousResolution n) :
    ∃ K : ℝ≥0∞, K < ∞ ∧ ∀ T ∈ InhomogeneousBesov r (s-1/p.toReal) p p,
      ∃ (v : Bulk n s p) (g : ℕ → EuclideanLp n p),
        ‖v‖ₑ ≤ K * inhomogeneousBesovNorm r (s-1/p.toReal) p p T ∧
        Summable (fun j => ‖g j‖) ∧ (∀ j, Tempered.regularLp (g j) = inhomogeneousBlock r j T) ∧
        Tempered.regularLp (∑' j, g j) = T ∧ Slices v (fun t => ∑' j, φ j t • g j) := by
  obtain ⟨A,ha,hA⟩ := normal hp.ne
  obtain ⟨B,_,hb,hB⟩ := block_difference_le (p := p) hn r 1
  obtain ⟨K,hk,hK⟩ := synth (n := n) hp (lt_of_le_of_lt (by positivity) hs) hs'
    (ENNReal.add_lt_top.mpr ⟨ha,hb⟩)
  have hn' : N p < ∞ := (tm p).eLpNorm_lt_top
  refine ⟨K*N p, by finiteness, fun T ht => ?_⟩
  change inhomogeneousBesovNorm r (s-1/p.toReal) p p T < ∞ at ht
  obtain ⟨g,_,hg,he,hseq,hsum,_⟩ := FourierAN06.Scales.regular_reconstruction
    (p := p) r (sub_pos.mpr hs) Fact.out T ht
  choose u hu hnorm using fun j => tensor hp.ne j (g j)
  let b := besovSequence r (s-1/p.toReal) p T
  have eq : eLpNorm (fun j => N p * b j) p Measure.count =
      N p * inhomogeneousBesovNorm r (s-1/p.toReal) p p T := by
    rw [eLpNorm_const_mul_ennreal StronglyMeasurable.of_discrete.aestronglyMeasurable]
    exact congrArg (N p * ·) (besovNorm_eq (p := p) (q := p) r (s-1/p.toReal) T).symm
  have hw (j : ℕ) : N p * b j = ENNReal.ofReal (wt s j) * ‖u j‖ₑ := by
    unfold b
    rw [hseq, hnorm, sub_eq_add_neg, dyadicWeight_add_exponent,
      ENNReal.ofReal_mul (dyadicWeight_pos _ _).le]
    ac_rfl
  obtain ⟨hf,hbound⟩ := hK u _ (eq.trans_lt (ENNReal.mul_lt_top hn' ht)) hw
    (fun j => tensor_diff hp.ne hA j (g j) (u j) (hu j) (hnorm j) (hB j T _ (he j)))
  rw [eq, ← mul_assoc] at hbound
  obtain ⟨P,hp1,hp2,_,hr⟩ := proj (n := n+1) (s := s) (p := p)
  obtain ⟨v,hv⟩ := hr (∑' j, u j) (le_add_self.trans_lt
    (hbound.trans_lt (by finiteness))) hp.ne
  refine ⟨v,g,?_,hg,he,hsum,?_⟩
  · rw [exact_norm hp.ne v _ (hp1 v) (hp2 v), hv]
    exact hbound
  · unfold Slices
    rw [← hp1, hv]
    exact profiles hg hf hu

private lemma unique {v w : Bulk n s p} {f : ℝ → EuclideanLp n p}
    (h : Slices v f) (k : Slices w f) : v = w := by
  apply firstProjection_injective
  apply Lp.ext
  have hm := point_preserving n
  have hv := (Lp.stronglyMeasurable (firstProjection v)).measurable
  have hw := (Lp.stronglyMeasurable (firstProjection w)).measurable
  simp only [domainMeasure, Measure.restrict_univ]
  apply (show ∀ a b : Domain (n+1) → ℂ, a =ᵐ[Measure.map (fun z : ℝ × Domain n => point z.1 z.2) (volume.prod volume)] b → a =ᵐ[volume] b from by rw [hm.map_eq]; exact fun _ _ h => h)
  apply (ae_map_iff hm.measurable.aemeasurable (measurableSet_eq_fun hv hw)).mpr
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp hm.measurable)
    (hw.comp hm.measurable))).mpr
  filter_upwards [h.2,k.2] with t ht kt
  exact ht.symm.trans kt

open private slice_ae from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.SliceTrace

private lemma plus {v w : Bulk n s p} {f g : ℝ → EuclideanLp n p}
    (h : Slices v f) (k : Slices w g) : Slices (v+w) (f+g) := by
  refine ⟨h.1.add k.1, ?_⟩
  filter_upwards [h.2,k.2,slice_ae (Lp.coeFn_add (firstProjection v) (firstProjection w))]
    with t ht kt he
  exact (Lp.coeFn_add _ _).trans ((ht.add kt).trans he.symm)

private lemma times {v : Bulk n s p} {f : ℝ → EuclideanLp n p}
    (h : Slices v f) (c : ℂ) : Slices (c • v) (c • f) := by
  refine ⟨continuous_const.smul h.1, ?_⟩
  filter_upwards [h.2,slice_ae (Lp.coeFn_smul c (firstProjection v))] with t ht he
  apply (Lp.coeFn_smul c (f t)).trans
  apply Filter.EventuallyEq.trans _ he.symm
  filter_upwards [ht] with x hx
  exact congrArg (c • ·) hx

private lemma restrict_half (hp : p ≠ ∞) :
    ∃ R : Bulk n s p →L[ℂ] Half n s p, ∀ v, Extends v (R v) ∧ ‖R v‖ₑ ≤ ‖v‖ₑ := by
  have hsub : domainMeasure (upperHalfSpace n) ≤ domainMeasure univ :=
    Measure.restrict_mono (subset_univ _) le_rfl
  have h (v : Bulk n s p) := (firstProjection_range hp (firstProjection v)).mp ⟨v,rfl⟩
  obtain ⟨R,hr⟩ := exists_continuousLinearMap_of_representatives
    (G := (univ : Set (Domain (n+1)))) (J := upperHalfSpace n) (s := s) (𝕜 := ℂ)
    hp LinearMap.id (fun _ _ he => he.filter_mono (ae_mono hsub))
    (fun v => (Lp.memLp _).mono_measure hsub)
    (fun v => (energy_mono_domain (subset_univ _) _).trans_lt (h v)) 1 (by
      intro v
      rw [one_mul, space_norm hp, Lp.norm_def]
      exact add_le_add (ENNReal.toReal_mono (Lp.memLp _).ne (eLpNorm_mono_measure _ hsub))
        (ENNReal.toReal_mono ((firstProjection_range_seminorm hp _).mp ⟨v,rfl⟩).ne
          (ENNReal.rpow_le_rpow (energy_mono_domain (subset_univ _) _) (by positivity))))
  refine ⟨R, fun v => ⟨(hr v).1.symm, ?_⟩⟩
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (by simpa using (hr v).2)

private lemma linear {P : Boundary n s p →ₗ[ℂ] EuclideanLp n p}
    {r : InhomogeneousResolution n}
    (v : Boundary n s p → Bulk n s p) (g : Boundary n s p → ℕ → EuclideanLp n p)
    (hs : ∀ x, Summable (fun j => ‖g x j‖))
    (he : ∀ x j, Tempered.regularLp (g x j) = inhomogeneousBlock r j (Tempered.regularLp (P x)))
    (hf : ∀ x, Slices (v x) (fun t => ∑' j, φ j t • g x j)) :
    ∃ F : Boundary n s p →ₗ[ℂ] Bulk n s p, ∀ x, F x = v x := by
  have summ (x : Boundary n s p) (t : ℝ) : Summable (fun j => φ j t • g x j) := by
    apply Summable.of_norm
    apply (hs x).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro j
    rw [norm_smul, Real.norm_eq_abs, φ, tent, abs_of_nonneg (le_max_left _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (max_le zero_le_one (sub_le_self _ (abs_nonneg _)))
  refine ⟨{ toFun := v, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro x y
    apply unique (hf _)
    have eq (j : ℕ) : g (x+y) j = g x j + g y j := by
      apply AN06.Fourier.Tempered.regularLp_injective
      simp only [map_add,he]
    have e := plus (hf x) (hf y)
    convert e using 1
    funext t
    simp only [eq, smul_add, Pi.add_apply, (summ x t).tsum_add (summ y t)]
  · intro c x
    apply unique (hf _)
    have eq (j : ℕ) : g (c • x) j = c • g x j := by
      apply AN06.Fourier.Tempered.regularLp_injective
      simp only [map_smul,he]
    have e := times (hf x) c
    convert e using 1
    funext t
    simp only [eq, Pi.smul_apply, smul_comm (φ _ t) c, (summ x t).tsum_const_smul c]

theorem lift : liftType := by
  intro n hn s p _ _hp hp hs hs' r
  obtain ⟨P,hp1,hp2,_,hr⟩ := proj (n := n) (s := s-1/p.toReal) (p := p)
  obtain ⟨⟨A,_,_,ha,_,_,hA⟩,mem⟩ := BesovGagliardo.equivalence hn r (s-1/p.toReal)
    p hp (sub_pos.mpr hs) (by linarith [show 0 ≤ 1/p.toReal by positivity])
  have b (x : Boundary n s p) :
      inhomogeneousBesovNorm r (s-1/p.toReal) p p (Tempered.regularLp (P x)) ≤ A * ‖x‖ₑ := by
    rw [exact_norm hp.ne x _ (hp1 x) (hp2 x)]
    exact (hA _).1
  obtain ⟨K,hk,hK⟩ := build hn hp hs hs' r
  choose v g hv hg he ht hf using fun x : Boundary n s p =>
    hK (Tempered.regularLp (P x)) ((b x).trans_lt (ENNReal.mul_lt_top ha enorm_lt_top))
  obtain ⟨F,hF⟩ := linear v g hg he hf
  have bound (x : Boundary n s p) : ‖F x‖ ≤ (K*A).toReal * ‖x‖ := by
    rw [hF]
    have h := (hv x).trans (mul_le_mul_right (b x) K)
    rw [← mul_assoc] at h
    simpa only [toReal_enorm, ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top hk.ne ha.ne) enorm_ne_top) h
  obtain ⟨R,hR⟩ := restrict_half (n := n) (s := s) hp.ne
  refine ⟨R.comp (F.mkContinuous _ bound), fun x => ?_, K,hk, fun T hT => ?_⟩
  · refine ⟨F x, (hR _).1, fun t => ∑' j, φ j t • g x j, by rw [hF]; exact hf x, ?_⟩
    have h : ∑' j, g x j = P x := AN06.Fourier.Tempered.regularLp_injective (ht x)
    simp only [φ,tent,mul_zero,abs_zero,sub_zero,max_eq_right zero_le_one,one_smul,h,hp1]
    exact EventuallyEq.rfl
  · obtain ⟨u,hu,hsu,_⟩ := (mem T).mp hT
    obtain ⟨x,hx⟩ := hr u hsu hp.ne
    refine ⟨x,u,?_,hu,(hR (F x)).2.trans ?_⟩
    · rw [← hx, hp1]
    · rw [hF]
      simpa only [hx,hu] using hv x

end JointAnalysis.AN11.FlatFractionalLift
