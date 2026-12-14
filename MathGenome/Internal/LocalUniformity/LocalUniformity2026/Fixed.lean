import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Fixed
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SimultaneousModel
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.TransferCriterion
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Scalar
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SimultaneousModel
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TransferCriterion
open Filter MeasureTheory Set
open scoped Topology

namespace LocalUniformity.Fixed

universe u v

open ModelData (completeExtension_one_bounded completeExtension_multiplicative
  model_one_bounded)

open private positive_polynomials window_bdd supremum_mul correlation_integrable from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

variable {N : NilpotentLieGroup.{u,v}} {k dim : ℕ} {M : FilteredNilmanifold N k}

private theorem uniformity_nonneg (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (f : ArithmeticSequence) (X H : ℝ) :
    0 ≤ AtomSpec.localUniformity F f X H := by
  let := positive_polynomials B
  apply integral_nonneg
  intro x
  let g : M.AdaptedPolynomial := Classical.choice inferInstance
  exact (norm_nonneg _).trans (le_ciSup (window_bdd F hF.2.2 f ⟨x, H⟩) g)

private theorem uniformity_zero (F : M.Quotient → ℂ) {f : ArithmeticSequence}
    (hf : ModelSpec.ZeroOnPositive f) (X H : ℝ) :
    AtomSpec.localUniformity F f X H = 0 := by
  have hz (n : ℤ) : zeroExtend f n = 0 := by
    by_cases h : 0 < n
    · simp [zeroExtend, h, hf _ (Int.pos_iff_toNat_pos.mp h)]
    · simp [zeroExtend, h]
  simp [AtomSpec.localUniformity, AtomSpec.localCorrelation, hz]

private theorem uniformity_finset_le {ι : Type*} (B : AdaptedIntegralBasis M dim)
    (F : M.Quotient → ℂ) (hF : AtomSpec.IsFixedObservable B F)
    (s : Finset ι) (a : ι → ArithmeticSequence) (f : ArithmeticSequence)
    {X H : ℝ} (h : ShortAdmissible X H)
    (hf : ∀ n : ℕ, 0 < n → f n = ∑ i ∈ s, a i n) :
    AtomSpec.localUniformity F f X H ≤ ∑ i ∈ s, AtomSpec.localUniformity F (a i) X H := by
  classical
  let := positive_polynomials B
  let J := Icc X (2 * X)
  have hi (b : ArithmeticSequence) : IntegrableOn (fun x => AtomSpec.localCorrelation F b x H) J :=
    correlation_integrable B F hF b h.1 h.2
  simp only [AtomSpec.localUniformity]
  rw [← integral_finsetSum s (fun i _ => hi (a i))]
  apply setIntegral_mono_on (hi f) (integrable_finsetSum _ fun i _ => hi (a i)) measurableSet_Icc
  intro x _
  apply ciSup_le
  intro g
  have he (n : ℤ) : zeroExtend f n = ∑ i ∈ s, zeroExtend (a i) n := by
    by_cases hn : 0 < n
    · simpa only [zeroExtend, hn, ite_true] using hf n.toNat (Int.pos_iff_toNat_pos.mp hn)
    · simp [zeroExtend, hn]
  simp only [he, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    le_ciSup (window_bdd F hF.2.2 (a i) ⟨x, H⟩) g)

private theorem uniformity_add_le (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (a b f : ArithmeticSequence)
    {X H : ℝ} (h : ShortAdmissible X H)
    (hf : ∀ n : ℕ, 0 < n → f n = a n + b n) :
    AtomSpec.localUniformity F f X H ≤
      AtomSpec.localUniformity F a X H + AtomSpec.localUniformity F b X H := by
  classical
  simpa only [Finset.sum_insert, Finset.mem_singleton, Bool.false_eq_true, not_false_eq_true,
    Finset.sum_singleton, ite_true, ite_false] using
    (uniformity_finset_le B F hF {false, true} (fun i n => if i then b n else a n) f h
      (by simpa using hf))

private theorem uniformity_smul (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (c : ℂ) (b : ArithmeticSequence) (X H : ℝ) :
    AtomSpec.localUniformity F (fun n => c * b n) X H = ‖c‖ * AtomSpec.localUniformity F b X H := by
  let := positive_polynomials B
  simp only [AtomSpec.localUniformity, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he (n : ℤ) : zeroExtend (fun n => c * b n) n = c * zeroExtend b n := by
    by_cases hn : 0 < n <;> simp [zeroExtend, hn]
  simp only [AtomSpec.localCorrelation, he, mul_assoc, ← Finset.mul_sum, norm_mul]
  exact supremum_mul _ (window_bdd F hF.2.2 b ⟨x, H⟩) (norm_nonneg _)

private theorem uniformity_one_bound (B : AdaptedIntegralBasis M dim) (F : M.Quotient → ℂ)
    (hF : AtomSpec.IsFixedObservable B F) (b : ArithmeticSequence) (hb : OneBounded b)
    {X H : ℝ} (h : ShortAdmissible X H) :
    AtomSpec.localUniformity F b X H ≤ X * (H + 1) := by
  let := positive_polynomials B
  have hX : 0 < X := h.1.trans_le h.2
  unfold AtomSpec.localUniformity
  have hi : IntegrableOn (fun _ : ℝ => H + 1) (Icc X (2 * X)) :=
    integrableOn_const measure_Icc_lt_top.ne
  calc
    _ ≤ ∫ _ in Icc X (2 * X), H + 1 := by
      apply setIntegral_mono_on (correlation_integrable B F hF b h.1 h.2) hi measurableSet_Icc
      intro x _
      apply ciSup_le
      intro g
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _n ∈ (ShortInterval.mk x H).integers, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro n _
          have hn : ‖zeroExtend b n‖ ≤ 1 := by
            by_cases hn : 0 < n
            · simpa [zeroExtend, hn] using hb n.toNat (Int.pos_iff_toNat_pos.mp hn)
            · simp [zeroExtend, hn]
          rw [norm_mul]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hF.2.2 _)).trans hn
        _ ≤ H + 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ShortInterval.integers,
            Int.card_Ioc]
          have ht : 0 ≤ ⌊x + H⌋ - ⌊x⌋ := sub_nonneg.mpr (Int.floor_mono (by linarith [h.1]))
          rw [show ((⌊x + H⌋ - ⌊x⌋).toNat : ℝ) = ((⌊x + H⌋ - ⌊x⌋ : ℤ) : ℝ) by
            exact_mod_cast Int.toNat_of_nonneg ht, Int.cast_sub]
          linarith [Int.floor_le (x + H), Int.lt_floor_add_one x]
    _ = X * (H + 1) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp only [smul_eq_mul]
      ring

theorem modelBias_conditional
    (hlocal : SimultaneousModelSpec.localCorrelationsStatement.{u,v})
    (happrox : SimultaneousModelSpec.simultaneousApproximationStatement) :
    FixedSpec.modelBiasStatement.{u,v} := by
  intro η hη
  obtain ⟨K, hK, hdist⟩ := happrox.2.2.2 (η / 3) (by positivity)
  obtain ⟨Xd, hXd⟩ := eventually_atTop.mp hdist
  obtain ⟨Xc, hXc⟩ := eventually_atTop.mp (happrox.1 1 one_pos)
  refine ⟨K, hK, ?_⟩
  intro N k dim M B F hF
  obtain ⟨Xl, Hl, hloc⟩ := hlocal B F hF (η / 2) (by positivity)
  refine ⟨max Xd (max Xc Xl), max 2 Hl, ?_⟩
  intro X H f a hX hH had hf hm ha hηf
  have hXpos : 0 < X := had.1.trans_le had.2
  have hXH : 0 < X * H := mul_pos hXpos had.1
  have hl := hloc X H f a (le_trans (le_max_right _ _) ((le_max_right _ _).trans hX))
    ((le_max_right _ _).trans hH) had hf hm ha
  have hr := (div_lt_iff₀ hXH).mp (lt_of_abs_lt hl)
  let c := ModelSpec.coefficient f X a
  let g := ModelSpec.model f X a
  have hg : OneBounded g := by
    classical
    by_cases hz : ModelSpec.ZeroOnPositive f
    · intro n _
      simp [g, ModelSpec.model, hz]
    · simpa [g, ModelSpec.model, hz] using
        model_one_bounded (modelCutoff X) f a.xi.character a.tau hf
  have hadd := uniformity_add_le B F hF (ModelSpec.remainder f X a) (fun n => c * g n) f had
    (fun n _ => by dsimp [ModelSpec.remainder, c, g]; ring)
  rw [uniformity_smul B F hF] at hadd
  have hp : η * X * H / 2 ≤ ‖c‖ * AtomSpec.localUniformity F g X H := by
    linarith
  have hupper := uniformity_one_bound B F hF g hg had
  have hH2 : 2 ≤ H := (le_max_left _ _).trans hH
  have hc : η / 3 ≤ ‖c‖ := by
    have hbound : AtomSpec.localUniformity F g X H ≤ 3 / 2 * (X * H) := by
      nlinarith [mul_nonneg hXpos.le (sub_nonneg.mpr hH2)]
    have hh := hp.trans (mul_le_mul_of_nonneg_left hbound (norm_nonneg c))
    have hh' : η / 2 * (X * H) ≤ (‖c‖ * (3 / 2)) * (X * H) := by
      convert hh using 1 <;> ring
    linarith [le_of_mul_le_mul_right hh' hXH]
  refine ⟨hc, hXd X ((le_max_left _ _).trans hX) f a hf hm ha hc, ?_⟩
  have hc2 := hXc X ((le_max_left _ _).trans ((le_max_right _ _).trans hX)) f a hf hm ha
  have h := hp.trans (mul_le_mul_of_nonneg_right hc2 (uniformity_nonneg B F hF g X H))
  linarith

open PrimePowersSpec (correctionBound correctionWeight primePowerCorrection convolutionTail
  convolutionTerm dirichletConvolution)
open private at_one correctionWeight_one correctionWeight_nonneg from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimePowers

private theorem convolution_truncation (w a : ArithmeticSequence) (D : ℝ) (n : ℕ)
    (hn : 0 < n) :
    dirichletConvolution w a n =
      (∑ d ∈ initialSegment ⌊D⌋₊, convolutionTerm w a d n) + convolutionTail w a D n := by
  classical
  simp only [dirichletConvolution, convolutionTail]
  rw [Nat.sum_divisorsAntidiagonal (fun d m => w d * a m),
    Nat.sum_divisorsAntidiagonal (fun d m => Set.indicator {d : ℕ | D < (d : ℝ)} w d * a m)]
  have he :
      (∑ d ∈ initialSegment ⌊D⌋₊, convolutionTerm w a d n) =
        ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ D), w d * a (n / d) := by
    simp only [convolutionTerm, ← Finset.sum_filter]
    congr 1
    ext d
    simp only [Finset.mem_filter, initialSegment, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, hD⟩, hdn⟩
      exact ⟨⟨hdn, hn.ne'⟩, (Nat.le_floor_iff' (by omega : d ≠ 0)).mp hD⟩
    · rintro ⟨⟨hdn, _⟩, hD⟩
      exact ⟨⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hn.ne' hdn), Nat.le_floor hD⟩, hdn⟩
  rw [he]
  simp only [Set.indicator, Set.mem_ofPred_eq, ite_mul, zero_mul, ← Finset.sum_filter]
  simpa only [not_le] using
    (Finset.sum_filter_add_sum_filter_not n.divisors (fun d : ℕ => (d : ℝ) ≤ D)
      (fun d => w d * a (n / d))).symm

theorem extensionBias_conditional : FixedSpec.extensionBiasStatement.{u,v} := by
  classical
  intro N k dim M B F hF η D hη hD htail X H f had hf hm hbf
  have hX : 0 < X := had.1.trans_le had.2
  have hXH : 0 < X * H := mul_pos hX had.1
  have hnz : ¬ ModelSpec.ZeroOnPositive f := by
    intro hz
    rw [uniformity_zero F hz] at hbf
    exact (not_le_of_gt (mul_pos (mul_pos hη hX) had.1)) hbf
  have hnz' : ∃ n : ℕ, 0 < n ∧ f n ≠ 0 := by
    simpa [ModelSpec.ZeroOnPositive, not_forall, not_imp] using hnz
  have h₁ := at_one hm hnz'
  obtain ⟨hsum, htotal⟩ := PrimePowers.correctionBound.2 f h₁ hf
  have hC : 0 < correctionBound :=
    (by rw [← correctionWeight_one f]; exact hsum.le_tsum 1 (fun d _ => correctionWeight_nonneg f d) :
      1 ≤ ∑' d, correctionWeight f d).trans htotal |> lt_of_lt_of_le one_pos
  let w := primePowerCorrection f
  let a := completeExtension f
  have ha : OneBounded a := completeExtension_one_bounded f hf
  let s := initialSegment ⌊D⌋₊
  let b : ArithmeticSequence := fun n => ∑ d ∈ s, convolutionTerm w a d n
  let t := convolutionTail w a D
  have hsplit := uniformity_add_le B F hF b t f had (fun n hn =>
    (PrimePowers.convolutionExtension f hm hnz' n hn).trans (convolution_truncation w a D n hn))
  have hb := uniformity_finset_le B F hF s (convolutionTerm w a) b had (by intros; rfl)
  have ht := PrimePowers.integratedTail B F hF w a ha X H D had.1 had.2
  obtain ⟨htsum, htbound⟩ := PrimePowers.correctionTail f w h₁ hf (fun d _ => le_rfl) D
    (one_pos.trans_le hD)
  have htail' : AtomSpec.localUniformity F t X H ≤ η * X * H / 2 := by
    have htfin :
        (∑ d ∈ (initialSegment ⌊3 * X⌋₊).filter (fun d : ℕ => D < (d : ℝ)),
            ‖w d‖ / (d : ℝ)) ≤ correctionBound * D ^ (-(1 / 4 : ℝ)) := by
      rw [Finset.sum_filter]
      exact (htsum.sum_le_tsum _ (fun d _ => by split_ifs <;> positivity)).trans htbound
    calc
      _ ≤ 3 * X * H * (correctionBound * D ^ (-(1 / 4 : ℝ))) :=
        ht.trans (mul_le_mul_of_nonneg_left htfin (mul_nonneg (by positivity) had.1.le))
      _ = (X * H) * (3 * correctionBound * D ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ (X * H) * (η / 2) := mul_le_mul_of_nonneg_left htail hXH.le
      _ = _ := by ring
  by_contra! hno
  have hterm (d : ℕ) (hd : d ∈ s) :
      AtomSpec.localUniformity F (convolutionTerm w a d) X H ≤
        (η / (2 * correctionBound) * (X * H)) * (‖w d‖ / (d : ℝ)) := by
    have hd₁ := (Finset.mem_Icc.mp hd).1
    have hdD := (Nat.le_floor_iff' (by omega : d ≠ 0)).mp (Finset.mem_Icc.mp hd).2
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd₁
    have hbad := hno d hd₁ hdD
    have hbad' : AtomSpec.localUniformity F a (X / d) (H / d) / ((X / d) * (H / d)) ≤
        η / (2 * correctionBound) := by
      apply (div_le_iff₀ (mul_pos (div_pos hX hd') (div_pos had.1 hd'))).mpr
      convert hbad.le using 1
      ring
    have hdil := PrimePowers.normalizedDilation B F hF w a ha d hd₁ X H had.1 had.2
    have hh := (div_le_iff₀ hXH).mp
      (hdil.trans (mul_le_mul_of_nonneg_left hbad' (by positivity)))
    convert hh using 1
    ring
  have hweight : (∑ d ∈ s, ‖w d‖ / (d : ℝ)) ≤ correctionBound := by
    refine (Finset.sum_le_sum (g := correctionWeight f) ?_).trans
      ((hsum.sum_le_tsum _ (fun d _ => correctionWeight_nonneg f d)).trans htotal)
    intro d hd
    have hd₁ : 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le hd₁ (show (3 / 4 : ℝ) ≤ 1 by norm_num)
  have hsmall : AtomSpec.localUniformity F b X H < η * X * H / 2 := by
    -- Index 1 has positive weight, so the failed bias bounds give a strict sum bound.
    have hone : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hD)⟩
    have ht₁ := hno 1 (by decide) (by simpa using hD)
    have he₁ : AtomSpec.localUniformity F (convolutionTerm w a 1) X H <
        (η / (2 * correctionBound) * (X * H)) * (‖w 1‖ / (1 : ℝ)) := by
      have hw : w 1 = 1 := (PrimePowers.correction f).1
      have he : convolutionTerm w a 1 = a := by
        funext n
        simp [convolutionTerm, hw]
      rw [he]
      simpa [hw, a, mul_assoc] using ht₁
    calc
      _ ≤ ∑ d ∈ s, AtomSpec.localUniformity F (convolutionTerm w a d) X H := hb
      _ < ∑ d ∈ s, (η / (2 * correctionBound) * (X * H)) * (‖w d‖ / (d : ℝ)) :=
        Finset.sum_lt_sum hterm ⟨1, hone, by simpa using he₁⟩
      _ ≤ (η / (2 * correctionBound) * (X * H)) * correctionBound := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hweight (by positivity)
      _ = _ := by field_simp
  linarith

private theorem height_box_margin (A : ℝ) (hA : 1 ≤ A) :
    ∀ᶠ X : ℝ in atTop, X ^ A + 2 * modelLog X ^ (1 / 50 : ℝ) ≤ X ^ (A + 1) := by
  filter_upwards [eventually_ge_atTop (3 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hX hL
  change 1 ≤ modelLog X at hL
  have hXp : 0 < X := by linarith
  have hT : modelLog X ^ (1 / 50 : ℝ) ≤ X := by
    calc
      _ ≤ modelLog X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ X := by rw [Real.rpow_one]; exact (Real.log_le_sub_one_of_pos hXp).trans (by linarith)
  have hXA : X ≤ X ^ A := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ X) hA
  rw [Real.rpow_add hXp, Real.rpow_one]
  nlinarith [mul_nonneg (show 0 ≤ X ^ A by positivity) (show 0 ≤ X - 3 by linarith)]

private theorem rescale_long_twists {A C D κ K X d D₀ : ℝ} {r : ArithmeticSequence}
    (hA : 1 ≤ A) (hC : 1 ≤ C) (hD : 1 ≤ D) (hκ : 0 < κ) (hK : 0 < K)
    (hX : 0 < X) (hd : 1 ≤ d) (hdD : d ≤ D₀)
    (hL : max 1 (max D₀ (1 + Real.log D₀)) ≤ Real.log X)
    (h : DilSpec.LongTwistBound A C (D + 1) κ K X r) :
    DilSpec.LongTwistBound A C D κ K (X / d) r := by
  let L := Real.log X
  let L' := Real.log (X / d)
  have hdpos : 0 < d := one_pos.trans_le hd
  have hy : 0 < X / d := div_pos hX hdpos
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hDL : D₀ ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hL' : 1 ≤ L' := by
    dsimp [L', L]
    rw [Real.log_div hX.ne' hdpos.ne']
    have hlog := Real.log_le_log hdpos hdD
    have hlarge : 1 + Real.log D₀ ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    linarith
  have hLL : L' ≤ L := by
    dsimp [L', L]
    exact Real.log_le_log hy (div_le_self hX.le hd)
  have hLp : 0 < L := by linarith
  have hyX := div_le_self hX.le hd
  intro Z v hZ₁ hZ₂ hv Q _ hQ χ
  change X / d * L' ^ (-D) ≤ Z at hZ₁
  change Z ≤ X / d * L' ^ D at hZ₂
  change (Q : ℝ) ≤ L' ^ C at hQ
  have hZ₀ : 0 ≤ Z := (by positivity : 0 ≤ X / d * L' ^ (-D)).trans hZ₁
  have hleft : X * L ^ (-(D + 1)) ≤ Z := by
    refine le_trans ?_ hZ₁
    rw [neg_add, Real.rpow_add hLp, Real.rpow_neg_one]
    have hdiv : X / L ≤ X / d :=
      div_le_div_of_nonneg_left hX.le hdpos (hdD.trans hDL)
    calc
      _ = (X / L) * L ^ (-D) := by rw [div_eq_mul_inv]; ring
      _ ≤ (X / d) * L' ^ (-D) :=
        mul_le_mul hdiv (Real.rpow_le_rpow_of_nonpos (by linarith) hLL (by linarith))
          (by positivity) hy.le
  have hright : Z ≤ X * L ^ (D + 1) := by
    refine hZ₂.trans ?_
    exact (mul_le_mul hyX (Real.rpow_le_rpow (by linarith) hLL (by linarith))
      (by positivity) hX.le).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) hX.le)
  have hb := h Z v hleft hright
    (hv.trans (Real.rpow_le_rpow hy.le hyX (by linarith))) Q
    (hQ.trans (Real.rpow_le_rpow (by linarith) hLL (by linarith))) χ
  exact hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hLL (by linarith)) hZ₀) hK.le)

theorem polynomialBox_conditional
    (htransfer : TransferCriterionSpec.transferCriterionStatement.{u,v}) :
    FixedSpec.polynomialBoxStatement.{u,v} := by
  classical
  intro N k dim M B F hF η hη
  have hC₀ : 0 < correctionBound := by
    let f : ArithmeticSequence := 1
    obtain ⟨hs, htotal⟩ := PrimePowers.correctionBound.2 f rfl (by intro n hn; simp [f])
    have h := hs.le_tsum 1 (fun d _ => correctionWeight_nonneg f d)
    rw [correctionWeight_one] at h
    exact one_pos.trans_le (h.trans htotal)
  have htend : Tendsto (fun D : ℝ => 3 * correctionBound * D ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (3 * correctionBound)
  obtain ⟨D₀, hD₀, htail⟩ := (eventually_ge_atTop (1 : ℝ)).and
    (htend.eventually (eventually_le_nhds (by positivity : 0 < η / 2))) |>.exists
  let η₀ := η / (4 * correctionBound)
  obtain ⟨C, B₀, A, hC, _, hA, htr⟩ := htransfer B F hF η₀ (by positivity)
  refine ⟨C + 1, A + 1, ?_⟩
  by_contra! hfailure
  have hbad (j : ℕ) :
      ∃ (X H : ℝ) (f : ArithmeticSequence) (a : ModelPair),
        (j : ℝ) ≤ X ∧ (j : ℝ) ≤ H ∧ ShortAdmissible X H ∧
        OneBounded f ∧ CoprimeMultiplicative f ∧ ModelSpec.IsChoice f X a ∧
        η * X * H ≤ AtomSpec.localUniformity F f X H ∧
        (modelLog X ^ (C + 1) < (a.xi.character.conductor : ℝ) ∨ X ^ (A + 1) < |a.tau|) := by
    obtain ⟨X, H, f, a, hx, hh, had, hf, hm, ha, hb, hout⟩ :=
      hfailure (j : ℝ) (j : ℝ) (by linarith) (by linarith)
    refine ⟨X, H, f, a, hx, hh, had, hf, hm, ha, hb, ?_⟩
    by_cases hq : (a.xi.character.conductor : ℝ) ≤ modelLog X ^ (C + 1)
    · exact Or.inr (hout hq)
    · exact Or.inl (lt_of_not_ge hq)
  choose X H f a hX hH had hf hm ha hηf hbeyond using hbad
  choose d hd hdD hbias using fun j =>
    extensionBias_conditional B F hF η D₀ hη hD₀ htail (X j) (H j) (f j)
      (had j) (hf j) (hm j) (hηf j)
  let Y (j : ℕ) := X j / (d j : ℝ)
  let J (j : ℕ) := H j / (d j : ℝ)
  let r (j : ℕ) := completeExtension (f j)
  have hd1 (j : ℕ) : 1 ≤ (d j : ℝ) := by exact_mod_cast hd j
  have hdpos (j : ℕ) : 0 < (d j : ℝ) := one_pos.trans_le (hd1 j)
  have hXpos (j : ℕ) : 0 < X j := (had j).1.trans_le (had j).2
  have hXlim : Tendsto X atTop atTop := tendsto_atTop_mono hX tendsto_natCast_atTop_atTop
  have hYJ (j : ℕ) : ShortAdmissible (Y j) (J j) :=
    ⟨div_pos (had j).1 (hdpos j), div_le_div_of_nonneg_right (had j).2 (hdpos j).le⟩
  have hJlim : Tendsto J atTop atTop := by
    refine tendsto_atTop_mono ?_ (Tendsto.atTop_div_const (one_pos.trans_le hD₀) tendsto_natCast_atTop_atTop)
    intro j
    exact (div_le_div_of_nonneg_right (hH j) (by positivity)).trans
      (div_le_div_of_nonneg_left (had j).1.le (hdpos j) (hdD j))
  have hYlim : Tendsto Y atTop atTop := tendsto_atTop_mono (fun j => (hYJ j).2) hJlim
  have hDil : DilSpec.DilationAlong B₀ Y r := by
    apply Eventually.of_forall
    intro j
    have hr := completeExtension_one_bounded (f j) (hf j)
    exact ⟨r j, hr, fun p hp _ => ⟨hr p hp.pos, fun n hn =>
      completeExtension_multiplicative (f j) p n hp.pos hn⟩⟩
  obtain ⟨κ, hκ, hlong⟩ := Scalar.long_sums
  have hLong : DilSpec.LongCriterion A C Y r := by
    refine ⟨κ, hκ, ?_⟩
    intro D hD
    obtain ⟨K, hK, hlim⟩ := hlong A C (D + 1) hA.le (by linarith) (by linarith)
    refine ⟨K, hK, ?_⟩
    filter_upwards [hXlim.eventually hlim, hXlim.eventually (height_box_margin A hA.le),
      (Real.tendsto_log_atTop.comp hXlim).eventually_ge_atTop (max 1 (max D₀ (1 + Real.log D₀)))]
      with j hj hmargin hLj
    have hnz : ¬ ModelSpec.ZeroOnPositive (f j) := by
      intro hz
      have h := hηf j
      rw [uniformity_zero F hz] at h
      exact (not_le_of_gt (mul_pos (mul_pos hη (hXpos j)) (had j).1)) h
    have hex := (hj (f j) (a j) (hf j) (hm j) hnz ((ha j).2 hnz)).2
    have hXL : 1 ≤ modelLog (X j) := by
      exact (le_max_left _ _).trans hLj
    have he := hex (by
      rcases hbeyond j with hjq | hjτ
      · exact Or.inl ((Real.rpow_le_rpow_of_exponent_le hXL (by linarith)).trans_lt hjq)
      · exact Or.inr (hmargin.trans_lt hjτ))
    exact rescale_long_twists hA.le (by linarith) hD hκ hK (hXpos j) (hd1 j) (hdD j) hLj he
  obtain ⟨j, hj⟩ := (htr Y J r ⟨hYlim, hJlim, Eventually.of_forall hYJ⟩ hDil hLong).exists
  have hh : η₀ * Y j * J j ≤ η / (2 * correctionBound) * (Y j) * (J j) := by
    have hη₀ : η₀ ≤ η / (2 * correctionBound) :=
      div_le_div_of_nonneg_left hη.le (by positivity) (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hη₀
      ((hYJ j).1.trans_le (hYJ j).2).le) (hYJ j).1.le
  exact (not_lt_of_ge (hh.trans (hbias j))) hj

end LocalUniformity.Fixed

universe v8_closure_a045865f6ea82444_u0 v8_closure_a045865f6ea82444_u1
theorem _root_.«LocalUniformity».«Fixed».«extensionBias» : _root_.«LocalUniformity».«FixedSpec».«extensionBiasStatement».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1} :=
  @_root_.«LocalUniformity».«Fixed».«extensionBias_conditional».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1}
theorem _root_.«LocalUniformity».«Fixed».«modelBias» : _root_.«LocalUniformity».«FixedSpec».«modelBiasStatement».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1} :=
  @_root_.«LocalUniformity».«Fixed».«modelBias_conditional».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1} (@_root_.«LocalUniformity».«SimultaneousModel».«localCorrelations».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1}) (@_root_.«LocalUniformity».«SimultaneousModel».«simultaneousApproximation»)
theorem _root_.«LocalUniformity».«Fixed».«polynomialBox» : _root_.«LocalUniformity».«FixedSpec».«polynomialBoxStatement».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1} :=
  @_root_.«LocalUniformity».«Fixed».«polynomialBox_conditional».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1} (@_root_.«LocalUniformity».«TransferCriterion».«transferCriterion».{v8_closure_a045865f6ea82444_u0, v8_closure_a045865f6ea82444_u1})
