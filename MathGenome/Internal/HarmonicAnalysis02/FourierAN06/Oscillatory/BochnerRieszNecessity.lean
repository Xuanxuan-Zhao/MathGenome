import MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszKernel
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.BochnerRieszNecessity
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere

open Set MeasureTheory Complex Filter Function
open scoped ENNReal NNReal ContDiff FourierTransform SchwartzMap ComplexConjugate Topology

namespace FourierAN06.Oscillatory

open BochnerRieszSpec (Space firstAxis)
open private firstAxis_norm integrable_multiplier from MathGenome.Internal.HarmonicAnalysis02.FourierAN06.Oscillatory.BochnerRieszKernel

noncomputable def bochnerRieszOnSchwartz : BochnerRieszNecessitySpec.actionType :=
  BochnerRieszNecessitySpec.action

private theorem exists_action_eq_kernel (n : ℕ) (δ : ℝ) :
    ∃ f : 𝓢(Space n, ℂ), bochnerRieszOnSchwartz δ f = BochnerRieszSpec.kernel δ := by
  let b : ContDiffBump (0 : Space n) := ⟨1, 2, by norm_num, by norm_num⟩
  let g : Space n → ℂ := fun x => (b x : ℂ)
  have hg : HasCompactSupport g := b.hasCompactSupport.comp_left Complex.ofReal_zero
  let φ : 𝓢(Space n, ℂ) :=
    hg.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  refine ⟨𝓕⁻ φ, ?_⟩
  change 𝓕⁻ (fun ξ => BochnerRieszSpec.multiplier δ ξ * 𝓕 (↑(𝓕⁻ φ : 𝓢(Space n, ℂ)) : Space n → ℂ) ξ) =
    𝓕⁻ (BochnerRieszSpec.multiplier δ)
  rw [← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]
  congr 1
  funext ξ
  by_cases hξ : ‖ξ‖ < 1
  · have hb : b ξ = 1 := b.one_of_mem_closedBall (by simpa [b] using hξ.le)
    change BochnerRieszSpec.multiplier δ ξ * (b ξ : ℂ) = _
    simp [hb]
  · simp [BochnerRieszSpec.multiplier, hξ]

/-- Fixed-length intervals in successive periods retain a fixed fraction of the leading term. -/
private theorem kernel_period_lower_bound {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) :
    let s := δ + ((n : ℝ) - 1) / 2 + 1
    ∃ d a : ℝ, 0 < d ∧ 1 ≤ a ∧ ∀ (k : ℕ) (r : ℝ),
      r ∈ Ioc (a + k) (a + k + 1 / 8) →
      d * r ^ (-s) ≤ ‖BochnerRieszSpec.kernel δ (r • firstAxis (by omega : 0 < n))‖ := by
  dsimp only
  let β : ℝ := δ + ((n : ℝ) - 1) / 2
  let s : ℝ := β + 1
  have hnc : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hs : 0 ≤ s := by dsimp [s, β]; linarith
  obtain ⟨_, _, ⟨c, hc, C, hC, r₀, hr₀, herr⟩, _⟩ :=
    bochnerRieszKernel_sizeAndOscillation n hn δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (max r₀ (4 * C / c))
  let a := (N : ℝ) + s / 4
  have hNa : (N : ℝ) ≤ a := by dsimp [a]; linarith
  have hNr : r₀ ≤ (N : ℝ) := (le_max_left _ _).trans hN.le
  have ha : 1 ≤ a := hr₀.trans (hNr.trans hNa)
  refine ⟨c / 4, a, by positivity, ha, fun k r hr => ?_⟩
  have hak : a ≤ a + (k : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have har : a ≤ r := hak.trans hr.1.le
  have hrr : r₀ ≤ r := hNr.trans (hNa.trans har)
  have hrp : 0 < r := zero_lt_one.trans_le (ha.trans har)
  have hu0 : 0 ≤ r - (a + (k : ℝ)) := sub_nonneg.mpr hr.1.le
  have hu1 : r - (a + (k : ℝ)) ≤ 1 / 8 := by linarith [hr.2]
  have hphase :
      2 * Real.pi * r - Real.pi * s / 2 =
        2 * Real.pi * (r - (a + k)) + ((N + k : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast
    dsimp [a]
    ring
  have hcos : 1 / 2 ≤ Real.cos (2 * Real.pi * r - Real.pi * s / 2) := by
    rw [hphase, Real.cos_add_nat_mul_two_pi, ← Real.cos_pi_div_three]
    have hangle : 2 * Real.pi * (r - (a + (k : ℝ))) ≤ Real.pi / 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hu1 Real.pi_pos.le, Real.pi_pos]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) hangle
  have hCr : C / r ≤ c / 4 := by
    have ht := (le_max_right r₀ (4 * C / c)).trans (hN.le.trans (hNa.trans har))
    have ht' := (div_le_iff₀ hc).mp ht
    exact (div_le_iff₀ hrp).mpr (by linarith)
  let K := BochnerRieszSpec.kernel δ (r • firstAxis (by omega : 0 < n))
  let L : ℝ := c * r ^ (-s) * Real.cos (2 * Real.pi * r - Real.pi * s / 2)
  have hL : (c / 2) * r ^ (-s) ≤ L := by
    calc
      _ = (c * r ^ (-s)) * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcos (by positivity)
  have herr' : ‖K - (L : ℂ)‖ ≤ (c / 4) * r ^ (-s) := by
    calc
      ‖K - (L : ℂ)‖ ≤ C * r ^ (-β - 2) := by
        have he : -β - 1 = -s := by dsimp [s]; ring
        have h := herr r hrr
        change ‖BochnerRieszSpec.kernel δ (r • firstAxis (by omega : 0 < n)) -
          ((c * r ^ (-β - 1) * Real.cos (2 * Real.pi * r - Real.pi * (β + 1) / 2) : ℝ) : ℂ)‖
          ≤ C * r ^ (-β - 2) at h
        change ‖BochnerRieszSpec.kernel δ (r • firstAxis (by omega : 0 < n)) -
          ((c * r ^ (-s) * Real.cos (2 * Real.pi * r - Real.pi * (β + 1) / 2) : ℝ) : ℂ)‖
          ≤ C * r ^ (-β - 2)
        rw [← he]
        exact h
      _ = (C / r) * r ^ (-s) := by
        rw [show -β - 2 = -s - 1 by dsimp [s]; ring, Real.rpow_sub hrp, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCr (Real.rpow_nonneg hrp.le _)
  have hnrm := norm_sub_norm_le (L : ℂ) K
  rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg ((by positivity : 0 ≤
    (c / 2) * r ^ (-s)).trans hL)] at hnrm
  change (c / 4) * r ^ (-s) ≤ ‖K‖
  linarith

private theorem not_integrableOn_of_period_lower_bound {g : ℝ → ℝ} {a D : ℝ}
    (ha : 1 ≤ a) (hD : 0 < D)
    (h : ∀ (k : ℕ) (r : ℝ), r ∈ Ioc (a + k) (a + k + 1 / 8) → D / r ≤ g r) :
    ¬ IntegrableOn g (Ioi 0) := by
  intro hg
  let J : ℕ → Set ℝ := fun k => Ioc (a + k) (a + k + 1 / 8)
  have hJ : ∀ k, J k ⊆ Ioi 0 := by
    intro k r hr
    exact (by dsimp [J] at hr; linarith [hr.1, Nat.cast_nonneg (α := ℝ) k] : 0 < r)
  have hdis : Pairwise (Disjoint on J) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro r hi hj
    change a + (i : ℝ) < r ∧ r ≤ a + i + 1 / 8 at hi
    change a + (j : ℝ) < r ∧ r ≤ a + j + 1 / 8 at hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      linarith [hi.2, hj.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast hgt
      linarith [hj.2, hi.1]
  have hs : Summable (fun k => ∫ r in J k, g r) :=
    (hasSum_integral_iUnion (fun _ => measurableSet_Ioc) hdis
      (hg.mono_set (iUnion_subset hJ))).summable
  have hbound (k : ℕ) :
      (D / 8) * (1 / ((k : ℝ) + (a + 1))) ≤ ∫ r in J k, g r := by
    let b : ℝ := a + k + 1
    have hb : 0 < b := by dsimp [b]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hconst : IntegrableOn (fun _ : ℝ => D / b) (J k) :=
      integrableOn_const (by simp [J, Real.volume_Ioc])
    calc
      _ = ∫ _ in J k, D / b := by
        rw [setIntegral_const, measureReal_def]
        have hlen : a + (k : ℝ) + 1 / 8 - (a + k) = 1 / 8 := by ring
        simp only [J, Real.volume_Ioc, hlen, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/8),
          smul_eq_mul]
        rw [show (k : ℝ) + (a + 1) = b by dsimp [b]; ring]
        ring
      _ ≤ _ := setIntegral_mono_on hconst (hg.mono_set (hJ k)) measurableSet_Ioc
        (fun r hr => (div_le_div_of_nonneg_left hD.le (hJ k hr) (by
          have hr' : r ≤ a + (k : ℝ) + 1 / 8 := hr.2
          dsimp [b]
          linarith)).trans (h k r hr))
  have hs' := Summable.of_nonneg_of_le (fun k => by
    have : (0 : ℝ) < k + (a + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    positivity) hbound hs
  have hser : Summable (fun k : ℕ => 1 / ((k : ℝ) + (a + 1))) := by
    have hcoef : D / 8 ≠ 0 := by positivity
    simpa only [← mul_assoc, inv_mul_cancel₀ hcoef, one_mul] using hs'.mul_left (D / 8)⁻¹
  have hser' : Summable (fun k : ℕ => 1 / |(k : ℝ) + (a + 1)| ^ (1 : ℝ)) := by
    refine hser.congr fun k => ?_
    rw [Real.rpow_one, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
  exact (lt_irrefl (1 : ℝ)) ((Real.summable_one_div_nat_add_rpow (a+1) 1).mp hser')

private theorem weighted_kernel_not_integrable {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {q w : ℝ} (hqp : 0 < q) (hw : 0 ≤ w)
    (hcritical : (δ + ((n : ℝ) - 1) / 2 + 1) * q ≤ n + 2 * w) :
    ¬ Integrable (fun x : Space n =>
      (1 + ‖x‖ ^ (2 : ℕ)) ^ w * ‖BochnerRieszSpec.kernel δ x‖ ^ q) := by
  intro hK
  have hn0 : 0 < n := by omega
  let e : Space n := firstAxis hn0
  have he : ‖e‖ = 1 := firstAxis_norm hn0
  let : Nontrivial (Space n) := ⟨⟨e, 0, by intro h; simp [h] at he⟩⟩
  let K := BochnerRieszSpec.kernel (n := n) δ
  let f (r : ℝ) := (1 + r ^ (2 : ℕ)) ^ w * ‖K (r • e)‖ ^ q
  have hrad := (bochnerRieszKernel_sizeAndOscillation n hn δ hδ).1
  have hf : Integrable (fun x : Space n => f ‖x‖) := by
    refine hK.congr (.of_forall fun x => ?_)
    exact congrArg (fun z : ℂ => (1 + ‖x‖ ^ (2 : ℕ)) ^ w * ‖z‖ ^ q)
      (hrad (show ‖x‖ = ‖‖x‖ • e‖ by simp [norm_smul, he]))
  have hf' := (integrable_fun_norm_addHaar volume (f := f)).mp hf
  rw [finrank_euclideanSpace] at hf'
  simp only [Fintype.card_fin, smul_eq_mul] at hf'
  let s := δ + ((n : ℝ) - 1) / 2 + 1
  obtain ⟨d, a, hd, ha, hlower⟩ := kernel_period_lower_bound hn hδ
  apply not_integrableOn_of_period_lower_bound ha (Real.rpow_pos_of_pos hd q) _ hf'
  intro k r hr
  have hr1 : 1 ≤ r := by linarith [hr.1, Nat.cast_nonneg (α := ℝ) k]
  have hr0 := zero_lt_one.trans_le hr1
  have hexp : -(1 : ℝ) ≤ (n : ℝ) - 1 + 2 * w + (-s) * q := by
    dsimp [s]
    linarith only [hcritical]
  have heq : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hweight : r ^ (2 * w) ≤ (1 + r ^ (2 : ℕ)) ^ w := by
    rw [Real.rpow_mul hr0.le, Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hw
  calc
    d ^ q / r = d ^ q * r ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
    _ ≤ d ^ q * r ^ ((n : ℝ) - 1 + 2 * w + (-s) * q) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1 hexp) (by positivity)
    _ = r ^ (n - 1) * (r ^ (2 * w) * (d * r ^ (-s)) ^ q) := by
      rw [Real.rpow_add hr0, Real.rpow_add hr0, Real.mul_rpow hd.le (by positivity),
        ← Real.rpow_mul hr0.le, ← Real.rpow_natCast, heq]
      ring
    _ ≤ r ^ (n - 1) * f r := by
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr0.le _)
      exact mul_le_mul hweight (Real.rpow_le_rpow (by positivity) (hlower k r hr) hqp.le)
        (by positivity) (by positivity)

private theorem kernel_not_memLp {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (hqt : q ≠ ⊤)
    (hcritical : (δ + ((n : ℝ) - 1) / 2 + 1) * q.toReal ≤ n) :
    ¬ MemLp (BochnerRieszSpec.kernel (n := n) δ) q volume := by
  intro hK
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hqp : 0 < q.toReal := ENNReal.toReal_pos hq0 hqt
  apply weighted_kernel_not_integrable hn hδ hqp (le_refl (0 : ℝ)) (by simpa using hcritical)
  simpa using hK.integrable_norm_rpow hq0 hqt

private theorem contDiff_kernel {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ContDiff ℝ ∞ (BochnerRieszSpec.kernel (n := n) δ) := by
  let m := BochnerRieszSpec.multiplier (n := n) δ
  have hm : Integrable m := integrable_multiplier n hδ
  have hF : ContDiff ℝ ∞ (𝓕 m) := by
    apply Real.contDiff_fourier
    intro j _
    refine hm.norm.mono' (by fun_prop) (.of_forall fun ξ => ?_)
    change ‖‖ξ‖ ^ j * ‖m ξ‖‖ ≤ ‖m ξ‖
    by_cases hξ : ‖ξ‖ < 1
    · rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hξ.le)
    · simp [m, BochnerRieszSpec.multiplier, hξ]
  have he : BochnerRieszSpec.kernel (n := n) δ = fun x => 𝓕 m (-x) :=
    funext (Real.fourierInv_eq_fourier_neg m)
  rw [he]
  exact hF.comp (contDiff_id.neg)

private theorem integrable_symbol_mul_fourier {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f : 𝓢(Space n, ℂ)) :
    Integrable (fun ξ => BochnerRieszSpec.multiplier δ ξ * 𝓕 (f : Space n → ℂ) ξ) := by
  rw [← SchwartzMap.fourier_coe]
  exact (integrable_multiplier n hδ).mul_bdd (𝓕 f : 𝓢(Space n, ℂ)).continuous.aestronglyMeasurable
    (.of_forall ((𝓕 f : 𝓢(Space n, ℂ)).norm_le_seminorm ℝ))

private theorem continuous_action {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (f : 𝓢(Space n, ℂ)) :
    Continuous (bochnerRieszOnSchwartz δ f) := by
  have h := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ (E := Space n)).continuous₂ (integrable_symbol_mul_fourier hδ f)
  have he : bochnerRieszOnSchwartz δ f = fun x =>
      𝓕 (fun ξ => BochnerRieszSpec.multiplier δ ξ * 𝓕 (f : Space n → ℂ) ξ) (-x) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  rw [he]
  exact h.comp continuous_neg

private theorem integral_conj_fourier_mul {n : ℕ} {g h : Space n → ℂ}
    (hg : Integrable g) (hh : Integrable h) :
    (∫ ξ, conj (𝓕 g ξ) * h ξ) = ∫ x, conj (g x) * 𝓕⁻ h x := by
  change (∫ ξ, conj (VectorFourier.fourierIntegral 𝐞 volume (innerₗ (Space n)) g ξ) * h ξ) =
    ∫ x, conj (g x) * VectorFourier.fourierIntegral 𝐞 volume (-innerₗ (Space n)) h x
  simpa only [innerSL_apply_apply, RCLike.inner_apply', flip_innerₗ] using
    (VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := ℂ))
      (L := innerₗ (Space n)) Real.continuous_fourierChar continuous_inner hg hh)

private theorem action_adjoint {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (f g : 𝓢(Space n, ℂ)) :
    (∫ x, conj (g x) * bochnerRieszOnSchwartz δ f x) =
      ∫ x, conj (bochnerRieszOnSchwartz δ g x) * f x := by
  let m := BochnerRieszSpec.multiplier (n := n) δ
  let F := 𝓕 (f : Space n → ℂ)
  let G := 𝓕 (g : Space n → ℂ)
  have hf := integral_conj_fourier_mul g.integrable (integrable_symbol_mul_fourier hδ f)
  have hg := congrArg conj
    (integral_conj_fourier_mul f.integrable (integrable_symbol_mul_fourier hδ g))
  simp only [← integral_conj, map_mul, conj_conj] at hg
  refine hf.symm.trans (Eq.trans ?_ (hg.trans ?_))
  · apply integral_congr_ae
    refine .of_forall fun ξ => ?_
    change conj (G ξ) * (m ξ * F ξ) = F ξ * (conj (m ξ) * conj (G ξ))
    have hm : conj (m ξ) = m ξ := by
      simp only [m, BochnerRieszSpec.multiplier]
      split_ifs <;> simp
    rw [hm]
    ring
  · exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

private theorem action_pairing_bound {n : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    {p q : ℝ≥0∞} [ENNReal.HolderConjugate p q] (C : ℝ≥0)
    (hB : ∀ g : 𝓢(Space n, ℂ), eLpNorm (bochnerRieszOnSchwartz δ g) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (g : Space n → ℂ) p volume)
    (f g : 𝓢(Space n, ℂ)) :
    ‖∫ x, conj (g x) * bochnerRieszOnSchwartz δ f x‖ ≤
      (C : ℝ) * (eLpNorm (f : Space n → ℂ) q volume).toReal *
        (eLpNorm (g : Space n → ℂ) p volume).toReal := by
  rw [action_adjoint hδ]
  let h : Space n → ℂ := fun x => conj (bochnerRieszOnSchwartz δ g x)
  have hh : AEStronglyMeasurable h volume :=
    (Complex.continuous_conj.comp (continuous_action hδ g)).aestronglyMeasurable
  have he : eLpNorm h p volume = eLpNorm (bochnerRieszOnSchwartz δ g) p volume :=
    eLpNorm_congr_norm_ae hh (continuous_action hδ g).aestronglyMeasurable
      (.of_forall fun x => Complex.norm_conj _)
  have hbound : ‖∫ x, h x * f x‖ₑ ≤
      (C : ℝ≥0∞) * eLpNorm (f : Space n → ℂ) q volume * eLpNorm (g : Space n → ℂ) p volume := by
    calc
      _ ≤ ∫⁻ x, ‖h x * f x‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ eLpNorm (fun x => h x * f x) 1 volume := lintegral_enorm_le_eLpNorm_one
      _ ≤ eLpNorm h p volume * eLpNorm (f : Space n → ℂ) q volume := by
        change eLpNorm (h • (f : Space n → ℂ)) 1 volume ≤ _
        exact eLpNorm_smul_le_mul_eLpNorm hh f.continuous.aestronglyMeasurable
      _ ≤ _ := by
        rw [he, mul_right_comm (C : ℝ≥0∞)]
        exact mul_le_mul_left (hB g) _
  have htop : (C : ℝ≥0∞) * eLpNorm (f : Space n → ℂ) q volume *
      eLpNorm (g : Space n → ℂ) p volume ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top (f.memLp q).eLpNorm_ne_top)
      (g.memLp p).eLpNorm_ne_top
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, toReal_enorm] using
    ENNReal.toReal_mono htop hbound

private theorem mul_rpow_le_of_decay {B t k W s w u v : ℝ}
    (hB : 0 ≤ B) (ht : 1 ≤ t) (hk : 0 ≤ k) (hW : 0 ≤ W)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hk' : k ≤ B * t ^ (-s)) (hW' : W ≤ t ^ (2 * w))
    (hexp : (-s) * u + (2 * w) * v ≤ 0) : k ^ u * W ^ v ≤ B ^ u := by
  have ht0 := zero_le_one.trans ht
  calc
    _ ≤ (B * t ^ (-s)) ^ u * (t ^ (2 * w)) ^ v :=
      mul_le_mul (Real.rpow_le_rpow hk hk' hu) (Real.rpow_le_rpow hW hW' hv)
        (Real.rpow_nonneg hW _) (Real.rpow_nonneg (by positivity) _)
    _ = B ^ u * t ^ ((-s) * u + (2 * w) * v) := by
      rw [Real.mul_rpow hB (Real.rpow_nonneg ht0 _), ← Real.rpow_mul ht0,
        ← Real.rpow_mul ht0, Real.rpow_add (zero_lt_one.trans_le ht), mul_assoc]
    _ ≤ _ := mul_le_of_le_one_right (Real.rpow_nonneg hB _)
      (Real.rpow_le_one_of_one_le_of_nonpos ht hexp)

/-- The smooth test is the kernel times a radial weight and a compact cutoff.
The weight makes the pairing diverge at the critical exponent. -/
private theorem weighted_cutoff_bound {n : ℕ} {K : Space n → ℂ} {s B : ℝ}
    (hK : ContDiff ℝ ∞ K) (hB : 1 ≤ B)
    (hdecay : ∀ x, ‖K x‖ ≤ B * (1 + ‖x‖) ^ (-s))
    (hw : 0 ≤ s - (n : ℝ) / 2) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hcritical : s ≤ (n : ℝ) * (1 - (p⁻¹).toReal))
    (b : ContDiffBump (0 : Space n)) :
    let W (x : Space n) := (1 + ‖x‖ ^ (2 : ℕ)) ^ (s - (n : ℝ) / 2)
    let J := ∫ x : Space n, b x * W x * ‖K x‖ ^ (2 : ℕ)
    ∃ g : 𝓢(Space n, ℂ),
      (∫ x, conj (g x) * K x) = (J : ℂ) ∧
      (eLpNorm (g : Space n → ℂ) p volume).toReal ≤ B * √(max 1 J) := by
  dsimp only
  let w := s - (n : ℝ) / 2
  let W (x : Space n) := (1 + ‖x‖ ^ (2 : ℕ)) ^ w
  let j (x : Space n) := b x * W x * ‖K x‖ ^ (2 : ℕ)
  let J := ∫ x, j x
  have hW : ContDiff ℝ ∞ W :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne (fun _ => by positivity)
  have hj0 (x : Space n) : 0 ≤ j x :=
    mul_nonneg (mul_nonneg b.nonneg (by dsimp [W]; positivity)) (sq_nonneg _)
  have hji : Integrable j := by
    have hc : Continuous j := (b.continuous.mul hW.continuous).mul (hK.continuous.norm.pow 2)
    exact hc.integrable_of_hasCompactSupport (b.hasCompactSupport.mul_right.mul_right)
  have hJ : 0 ≤ J := integral_nonneg hj0
  let φ (x : Space n) := (b x * W x) • K x
  let g : 𝓢(Space n, ℂ) :=
    (b.hasCompactSupport.mul_right.smul_right).toSchwartzMap
      ((b.contDiff.mul hW).smul hK)
  have hg (x : Space n) : g x = φ x := rfl
  refine ⟨g, ?_, ?_⟩
  · change (∫ x, conj (g x) * K x) = (J : ℂ)
    rw [show (J : ℂ) = ∫ x, (j x : ℂ) by exact integral_complex_ofReal.symm]
    apply integral_congr_ae
    refine .of_forall fun x => ?_
    change conj (g x) * K x = (j x : ℂ)
    rw [hg]
    simp only [φ, j, Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul,
      Complex.ofReal_pow, mul_assoc]
    congr 1
    rw [Complex.conj_mul', mul_comm]
  have hg_norm (x : Space n) : ‖g x‖ = b x * W x * ‖K x‖ := by
    rw [hg, show φ x = (b x * W x) • K x by rfl, norm_smul, Real.norm_of_nonneg]
    exact mul_nonneg b.nonneg (by dsimp [W]; positivity)
  have hW0 (x : Space n) : 0 ≤ W x := by dsimp [W]; positivity
  have hWle (x : Space n) : W x ≤ (1 + ‖x‖) ^ (2 * w) := by
    rw [Real.rpow_mul (by positivity), Real.rpow_two]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg x]) hw
  by_cases hpt : p = ⊤
  · have hsn : s ≤ (n : ℝ) := by simpa [hpt] using hcritical
    have hbdd (x : Space n) : ‖g x‖ ≤ B := by
      have h := mul_rpow_le_of_decay (zero_le_one.trans hB) (le_add_of_nonneg_right (norm_nonneg x))
        (norm_nonneg (K x)) (hW0 x) (u := 1) (v := 1) (by norm_num) (by norm_num)
        (hdecay x) (hWle x) (by dsimp [w]; linarith : (-s) * 1 + 2 * w * 1 ≤ 0)
      rw [hg_norm, mul_assoc, mul_comm (W x)]
      exact (mul_le_of_le_one_left (by positivity) b.le_one).trans
        (by simpa only [Real.rpow_one] using h)
    have hle : eLpNorm (g : Space n → ℂ) p volume ≤ ENNReal.ofReal B := by
      rw [hpt, eLpNorm_exponent_top g.continuous.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_bound (ae_of_all _ hbdd)
    have hle' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal (zero_le_one.trans hB)] at hle'
    exact hle'.trans (le_mul_of_one_le_right (zero_le_one.trans hB)
      (Real.one_le_sqrt.mpr (le_max_left _ _)))
  · let P := p.toReal
    have hP : 2 ≤ P := by
      have h := ENNReal.toReal_mono hpt hp
      simpa [P] using h
    have hPpos : 0 < P := by linarith
    have hPu : P⁻¹ ≤ (1 / 2 : ℝ) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hP
    have hSP : s * P ≤ (n : ℝ) * (P - 1) := by
      have h := mul_le_mul_of_nonneg_right hcritical hPpos.le
      rw [ENNReal.toReal_inv, ← show P = p.toReal by rfl, mul_assoc, sub_mul, one_mul,
        inv_mul_cancel₀ hPpos.ne'] at h
      exact h
    have hpoint (x : Space n) : ‖g x‖ ^ P ≤ B ^ (P - 2) * j x := by
      have h := mul_rpow_le_of_decay (zero_le_one.trans hB) (le_add_of_nonneg_right (norm_nonneg x))
        (norm_nonneg (K x)) (hW0 x) (u := P - 2) (v := P - 1) (by linarith) (by linarith)
        (hdecay x) (hWle x) (by dsimp [w]; nlinarith only [hSP] :
          (-s) * (P - 2) + 2 * w * (P - 1) ≤ 0)
      have hbpower : b x ^ P ≤ b x := by
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_ge' b.nonneg b.le_one (by norm_num : (0 : ℝ) ≤ 1)
            (by linarith : 1 ≤ P))
      have hkpower : ‖K x‖ ^ P = ‖K x‖ ^ (2 : ℕ) * ‖K x‖ ^ (P - 2) := by
        rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (norm_nonneg _) (by norm_num) (by linarith)]
        congr 1
        ring
      have hwpower : W x ^ P = W x * W x ^ (P - 1) := by
        have h := Real.rpow_add_of_nonneg (hW0 x) (by norm_num : (0 : ℝ) ≤ 1)
          (by linarith : 0 ≤ P - 1)
        rwa [show 1 + (P - 1) = P by ring, Real.rpow_one] at h
      calc
        ‖g x‖ ^ P = b x ^ P * W x ^ P * ‖K x‖ ^ P := by
          rw [hg_norm, Real.mul_rpow (mul_nonneg b.nonneg (hW0 x)) (norm_nonneg _),
            Real.mul_rpow b.nonneg (hW0 x)]
        _ ≤ b x * W x ^ P * ‖K x‖ ^ P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbpower (by positivity))
            (by positivity)
        _ = (‖K x‖ ^ (P - 2) * W x ^ (P - 1)) * j x := by rw [hkpower, hwpower]; dsimp [j]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h (hj0 x)
    have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hp).ne'
    have hgp := (g.memLp p).integrable_norm_rpow hp0 hpt
    have hint : (∫ x, ‖g x‖ ^ P) ≤ B ^ (P - 2) * J := by
      rw [← integral_const_mul]
      exact integral_mono hgp (hji.const_mul _) hpoint
    change (eLpNorm (g : Space n → ℂ) p volume).toReal ≤ B * √(max 1 J)
    rw [(g.memLp p volume).eLpNorm_eq_integral_rpow_norm hp0 hpt, ENNReal.toReal_ofReal (by positivity)]
    change (∫ x, ‖g x‖ ^ P) ^ P⁻¹ ≤ B * √(max 1 J)
    calc
      _ ≤ (B ^ (P - 2) * J) ^ P⁻¹ :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hint (by positivity)
      _ = B ^ ((P - 2) * P⁻¹) * J ^ P⁻¹ := by
        rw [Real.mul_rpow (by positivity) hJ, ← Real.rpow_mul (zero_le_one.trans hB)]
      _ ≤ B ^ (1 : ℝ) * (max 1 J) ^ (1 / 2 : ℝ) := by
        have hPu' : (P - 2) * P⁻¹ ≤ 1 := by
          calc
            _ ≤ P * P⁻¹ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = 1 := mul_inv_cancel₀ hPpos.ne'
        refine mul_le_mul (Real.rpow_le_rpow_of_exponent_le hB hPu') ?_ (by positivity)
          (by positivity)
        exact (Real.rpow_le_rpow hJ (le_max_right _ _) (by positivity)).trans
          (Real.rpow_le_rpow_of_exponent_le (le_max_left _ _) hPu)
      _ = _ := by rw [Real.rpow_one, Real.sqrt_eq_rpow]

private theorem le_max_one_sq_of_le_mul_sqrt_max {J A : ℝ}
    (h : J ≤ A * √(max 1 J)) : J ≤ max 1 (A ^ 2) := by
  by_cases hJ : J ≤ 1
  · exact hJ.trans (le_max_left _ _)
  have hJ' : 1 ≤ J := le_of_not_ge hJ
  have hpos : 0 < √J := Real.sqrt_pos.2 (zero_lt_one.trans_le hJ')
  rw [max_eq_right hJ'] at h
  have hsq : √J * √J = J := by rw [← pow_two, Real.sq_sqrt (zero_le_one.trans hJ')]
  have hroot : √J ≤ A := le_of_mul_le_mul_right (hsq.le.trans h) hpos
  exact (calc
    J = (√J) ^ 2 := (Real.sq_sqrt (zero_le_one.trans hJ')).symm
    _ ≤ A ^ 2 := pow_le_pow_left₀ hpos.le hroot _).trans (le_max_right _ _)

private theorem weighted_kernel_integrable_of_high_bound {n : ℕ} (hn : 2 ≤ n)
    {δ : ℝ} (hδ : 0 ≤ δ) {p : ℝ≥0∞} (hp : 2 ≤ p)
    (hcritical : δ + ((n : ℝ) - 1) / 2 + 1 ≤ (n : ℝ) * (1 - (p⁻¹).toReal))
    (C : ℝ≥0) (hB : ∀ g : 𝓢(Space n, ℂ), eLpNorm (bochnerRieszOnSchwartz δ g) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (g : Space n → ℂ) p volume) :
    Integrable (fun x : Space n => (1 + ‖x‖ ^ (2 : ℕ)) ^ (δ + 1 / 2) *
      ‖BochnerRieszSpec.kernel δ x‖ ^ (2 : ℕ)) := by
  let s := δ + ((n : ℝ) - 1) / 2 + 1
  let w := s - (n : ℝ) / 2
  have hwe : w = δ + 1 / 2 := by dsimp [w, s]; ring
  have hw : 0 ≤ w := by rw [hwe]; linarith
  let K := BochnerRieszSpec.kernel (n := n) δ
  let W (x : Space n) := (1 + ‖x‖ ^ (2 : ℕ)) ^ w
  let F (x : Space n) := W x * ‖K x‖ ^ (2 : ℕ)
  have hKi : ContDiff ℝ ∞ K := contDiff_kernel hδ
  have hFc : Continuous F := by
    apply Continuous.mul _ (hKi.continuous.norm.pow 2)
    have hc : ContDiff ℝ ∞ W :=
      (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne (fun _ => by positivity)
    exact hc.continuous
  have hF0 (x : Space n) : 0 ≤ F x := by dsimp [F, W]; positivity
  have hpi : p⁻¹ ≤ (1 : ℝ≥0∞) := by
    simpa using ENNReal.inv_le_inv.mpr ((by norm_num : (1 : ℝ≥0∞) ≤ 2).trans hp)
  let q : ℝ≥0∞ := (1 - p⁻¹)⁻¹
  let : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr (by
    change p⁻¹ + ((1 - p⁻¹)⁻¹)⁻¹ = 1
    rw [inv_inv, add_comm, tsub_add_cancel_of_le hpi])
  obtain ⟨f, hf⟩ := exists_action_eq_kernel n δ
  obtain ⟨D, hD, hdecay⟩ := (bochnerRieszKernel_sizeAndOscillation n hn δ hδ).2.2.2
  let B : ℝ := D + 1
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hdecayB (x : Space n) : ‖K x‖ ≤ B * (1 + ‖x‖) ^ (-s) := by
    refine (hdecay x).trans ?_
    rw [show -s = -(δ + ((n : ℝ) - 1) / 2) - 1 by dsimp [s]; ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
  let M := (C : ℝ) * (eLpNorm (f : Space n → ℂ) q volume).toReal
  let R : ℝ := max 1 ((M * B) ^ (2 : ℕ))
  have hball (i : ℕ) : ∫ x in Metric.closedBall (0 : Space n) i, F x ≤ R := by
    let b : ContDiffBump (0 : Space n) :=
      ⟨(i : ℝ) + 1, (i : ℝ) + 2, by positivity, by linarith⟩
    let J := ∫ x : Space n, b x * W x * ‖K x‖ ^ (2 : ℕ)
    obtain ⟨g, hpair, hnorm⟩ := weighted_cutoff_bound hKi hB1 hdecayB hw hp hcritical b
    change (∫ x, conj (g x) * K x) = (J : ℂ) at hpair
    change (eLpNorm (g : Space n → ℂ) p volume).toReal ≤ B * √(max 1 J) at hnorm
    have hpair' := action_pairing_bound hδ (p := p) (q := q) C hB f g
    rw [hf, hpair, Complex.norm_real] at hpair'
    have hMJ : J ≤ (M * B) * √(max 1 J) := by
      calc
        J ≤ |J| := le_abs_self _
        _ ≤ M * (eLpNorm (g : Space n → ℂ) p volume).toReal := hpair'
        _ ≤ _ := by
          have hM : 0 ≤ M := by dsimp [M]; positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm hM
    have hJR : J ≤ R := le_max_one_sq_of_le_mul_sqrt_max hMJ
    refine le_trans ?_ hJR
    have hbi : Integrable (fun x => b x * F x) :=
      (b.continuous.mul hFc).integrable_of_hasCompactSupport b.hasCompactSupport.mul_right
    change (∫ x in Metric.closedBall (0 : Space n) ↑i, F x) ≤ J
    calc
      _ = ∫ x in Metric.closedBall (0 : Space n) ↑i, b x * F x := by
        apply setIntegral_congr_fun measurableSet_closedBall
        intro x hx
        have hx' : x ∈ Metric.closedBall (0 : Space n) b.rIn :=
          Metric.closedBall_subset_closedBall (by dsimp [b]; linarith) hx
        change F x = b x * F x
        rw [b.one_of_mem_closedBall hx', one_mul]
      _ ≤ ∫ x, b x * F x :=
        setIntegral_le_integral hbi (.of_forall fun x => mul_nonneg b.nonneg (hF0 x))
      _ = J := by simp only [J, F, mul_assoc]
  have hF : Integrable F := by
    refine (lintegral_ofReal_ne_top_iff_integrable hFc.aestronglyMeasurable (.of_forall hF0)).mp ?_
    have hdir : Directed (· ⊆ ·) (fun i : ℕ => Metric.closedBall (0 : Space n) (i : ℝ)) := by
      intro i j
      exact ⟨max i j, Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_left i j),
        Metric.closedBall_subset_closedBall (by exact_mod_cast le_max_right i j)⟩
    rw [← Measure.restrict_univ (μ := (volume : Measure (Space n))),
      ← Metric.iUnion_closedBall_nat (0 : Space n),
      setLIntegral_iUnion_of_directed _ hdir]
    refine (lt_of_le_of_lt (iSup_le fun i => ?_) (ENNReal.ofReal_lt_top (r := R))).ne
    rw [← ofReal_integral_eq_lintegral_ofReal
      (hFc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)) (.of_forall hF0)]
    exact ENNReal.ofReal_le_ofReal (hball i)
  simpa only [F, W, hwe, K] using hF

/-- Failure of the strict critical inequality precludes an `L^p` bound even on Schwartz input. -/
theorem bochnerRiesz_unboundedOnSchwartz : BochnerRieszNecessitySpec.unboundedOnSchwartz := by
  intro n hn δ hδ p hp hcrit h
  have h : ∃ C : ℝ≥0, ∀ f : 𝓢(Space n, ℂ), eLpNorm (bochnerRieszOnSchwartz δ f) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (f : Space n → ℂ) p volume := h
  obtain ⟨C, hB⟩ := h
  let s := δ + ((n : ℝ) - 1) / 2 + 1
  have hcrit' : s ≤ (n : ℝ) * (|(p⁻¹).toReal - 1 / 2| + 1 / 2) := by
    dsimp [s]
    linarith only [hcrit]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hpi : p⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hp0
  have htwo : ((2 : ℝ≥0∞)⁻¹).toReal = 1 / 2 := by norm_num
  by_cases hple : p ≤ 2
  · have hpt : p ≠ ⊤ := ne_top_of_le_ne_top (by norm_num) hple
    have hside : (1 / 2 : ℝ) ≤ (p⁻¹).toReal := by
      rw [← htwo]
      exact ENNReal.toReal_mono hpi (ENNReal.inv_le_inv.mpr hple)
    rw [abs_of_nonneg (sub_nonneg.mpr hside), sub_add_cancel] at hcrit'
    have hpp : 0 < p.toReal := ENNReal.toReal_pos hp0 hpt
    have hsp : s * p.toReal ≤ (n : ℝ) := by
      have ht := mul_le_mul_of_nonneg_right hcrit' hpp.le
      rwa [ENNReal.toReal_inv, mul_assoc, inv_mul_cancel₀ hpp.ne', mul_one] at ht
    obtain ⟨f, hf⟩ := exists_action_eq_kernel n δ
    have hlt := (hB f).trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top (f.memLp p).eLpNorm_lt_top)
    rw [hf] at hlt
    exact kernel_not_memLp hn hδ hp hpt hsp (memLp_iff.mpr hlt)
  · have hple' : 2 ≤ p := le_of_not_ge hple
    have hside : (p⁻¹).toReal ≤ (1 / 2 : ℝ) := by
      rw [← htwo]
      exact ENNReal.toReal_mono (by norm_num) (ENNReal.inv_le_inv.mpr hple')
    rw [abs_of_nonpos (sub_nonpos.mpr hside)] at hcrit'
    have hs : s ≤ (n : ℝ) * (1 - (p⁻¹).toReal) := by convert hcrit' using 1; ring
    have hi := weighted_kernel_integrable_of_high_bound hn hδ hple' hs C hB
    apply weighted_kernel_not_integrable hn hδ (q := 2) (w := δ + 1 / 2)
      (by norm_num) (by linarith) (by ring_nf; exact le_rfl)
    simpa only [Real.rpow_two] using hi

end FourierAN06.Oscillatory
