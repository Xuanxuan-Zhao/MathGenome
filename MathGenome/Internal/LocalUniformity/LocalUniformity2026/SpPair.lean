import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpPair
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpPairFactor
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpPairGraph
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpPairErrorBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LocalUniformity.SpPair

open Filter SpScaleSpec

universe u v

noncomputable section

private theorem tStar_tendsto : Tendsto tStar atTop atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)

private theorem envelope_mono {a b X : ℝ} (ht : 1 ≤ tStar X) (hab : a ≤ b) :
    spectralEnvelope a X ≤ spectralEnvelope b X :=
  Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le ht hab)

/-- Fixed polynomial losses in an envelope are absorbed by increasing its exponent. -/
private theorem envelope_mul_pow (c b : ℝ) (n : ℕ) (hc : 0 ≤ c) :
    ∀ᶠ X : ℝ in atTop,
      b * spectralEnvelope c X ^ n ≤ spectralEnvelope (c + 1) X := by
  let B := max 1 b
  have hB : 1 ≤ B := le_max_left _ _
  have hb : b ≤ B := le_max_right _ _
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  filter_upwards [tStar_tendsto.eventually_ge_atTop (max 1 (Real.log B + (n : ℝ)))] with X hX
  let t := tStar X
  have ht : 1 ≤ t := (le_max_left _ _).trans hX
  have htn : Real.log B + (n : ℝ) ≤ t := (le_max_right _ _).trans hX
  have htl : 1 ≤ t ^ c := Real.one_le_rpow ht hc
  refine (mul_le_mul_of_nonneg_right hb (by unfold spectralEnvelope; positivity)).trans ?_
  change B * (Real.exp (t ^ c)) ^ n ≤ Real.exp (t ^ (c + 1))
  rw [← Real.exp_nat_mul, ← Real.exp_log hB₀, ← Real.exp_add, Real.exp_le_exp,
    Real.rpow_add (zero_lt_one.trans_le ht), Real.rpow_one]
  calc
    Real.log B + (n : ℝ) * t ^ c ≤ Real.log B * t ^ c + (n : ℝ) * t ^ c :=
      add_le_add (le_mul_of_one_le_right (Real.log_nonneg hB) htl) le_rfl
    _ = t ^ c * (Real.log B + (n : ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htn (zero_le_one.trans htl)

private abbrev SpectralBudget (f : ℝ → ℝ) : Prop := IsSpectralBound atTop id f

private theorem spectral_const (b : ℝ) : SpectralBudget (fun _ => b) := by
  refine ⟨1, zero_lt_one, ?_⟩
  simpa only [id_eq, pow_zero, mul_one, zero_add] using
    (envelope_mul_pow 0 |b| 0 le_rfl)

private theorem spectral_exp (c : ℝ) (hc : 0 < c) : SpectralBudget (spectralEnvelope c) :=
  ⟨c, hc, Eventually.of_forall fun X => by
    rw [abs_of_pos (show 0 < spectralEnvelope c X from Real.exp_pos _)]
    rfl⟩

private theorem spectral_add {f g : ℝ → ℝ} (hf : SpectralBudget f) (hg : SpectralBudget g) :
    SpectralBudget (fun X => f X + g X) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  refine ⟨c + 1, by positivity, ?_⟩
  filter_upwards [hf, hg, tStar_tendsto.eventually_ge_atTop 1, envelope_mul_pow c 2 1 hc.le]
    with X hF hG ht hbudget
  calc
    |f X + g X| ≤ |f X| + |g X| := abs_add_le _ _
    _ ≤ spectralEnvelope c X + spectralEnvelope c X :=
      add_le_add (hF.trans (envelope_mono ht (le_max_left _ _)))
        (hG.trans (envelope_mono ht (le_max_right _ _)))
    _ ≤ _ := by simpa only [id_eq, pow_one, two_mul] using hbudget

private theorem spectral_mul {f g : ℝ → ℝ} (hf : SpectralBudget f) (hg : SpectralBudget g) :
    SpectralBudget (fun X => f X * g X) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, hb, hg⟩ := hg
  let c := max a b
  have hc : 0 < c := ha.trans_le (le_max_left _ _)
  refine ⟨c + 1, by positivity, ?_⟩
  filter_upwards [hf, hg, tStar_tendsto.eventually_ge_atTop 1, envelope_mul_pow c 1 2 hc.le]
    with X hF hG ht hbudget
  rw [abs_mul]
  exact (mul_le_mul (hF.trans (envelope_mono ht (le_max_left _ _)))
    (hG.trans (envelope_mono ht (le_max_right _ _))) (abs_nonneg _)
    (Real.exp_pos _).le).trans (by simpa only [id_eq, one_mul, pow_two] using hbudget)

private theorem spectral_pow {f : ℝ → ℝ} (hf : SpectralBudget f) (n : ℕ) :
    SpectralBudget (fun X => f X ^ n) := by
  obtain ⟨c, hc, hf⟩ := hf
  refine ⟨c + 1, by positivity, ?_⟩
  filter_upwards [hf, envelope_mul_pow c 1 n hc.le] with X hF hbudget
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) hF _).trans (by simpa only [id_eq, one_mul] using hbudget)

private theorem spectral_max {f g : ℝ → ℝ} (hf : SpectralBudget f) (hg : SpectralBudget g) :
    SpectralBudget (fun X => max (f X) (g X)) := by
  obtain ⟨a, ha, hf⟩ := hf
  obtain ⟨b, _, hg⟩ := hg
  refine ⟨max a b, ha.trans_le (le_max_left _ _), ?_⟩
  filter_upwards [hf, hg, tStar_tendsto.eventually_ge_atTop 1] with X hF hG ht
  rcases le_total (f X) (g X) with h | h
  · rw [max_eq_right h]
    exact hG.trans (envelope_mono ht (le_max_right _ _))
  · rw [max_eq_left h]
    exact hF.trans (envelope_mono ht (le_max_left _ _))

private theorem spectral_ceil {f : ℝ → ℝ} (hf : SpectralBudget f) :
    SpectralBudget (fun X => (⌈f X⌉₊ : ℝ)) := by
  obtain ⟨c, hc, h⟩ : SpectralBudget (fun X => |f X| + 1) :=
    spectral_add (by
      obtain ⟨a, ha, hf⟩ := hf
      exact ⟨a, ha, by simpa only [abs_abs] using hf⟩) (spectral_const 1)
  refine ⟨c, hc, ?_⟩
  filter_upwards [h] with X hX
  refine le_trans ?_ ((le_abs_self _).trans hX)
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  by_cases hn : 0 ≤ f X
  · exact (Nat.ceil_lt_add_one hn).le.trans (add_le_add (le_abs_self _) le_rfl)
  · rw [Nat.ceil_eq_zero.mpr (le_of_not_ge hn), Nat.cast_zero]
    positivity

private def factorBound (d C : ℕ) (Q : ℝ) : ℝ :=
  InvSizeSpec.Q (2 + (d * 2 : ℕ) + Real.log ((1 + 2 * Q) / (40 * Q ^ 4)⁻¹)) C

/-- Result V has an exponential of a fixed power of the log of the input budget. -/
private theorem spectral_factorBound (d C : ℕ) (c : ℝ) (hc : 0 < c) :
    SpectralBudget (fun X => factorBound d C (spectralEnvelope c X)) := by
  let M : ℝ := 2 + (d * 2 : ℕ) + Real.log 120 + 5
  have hlog120 : 0 ≤ Real.log 120 := Real.log_nonneg (by norm_num)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨c * (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [tStar_tendsto.eventually_ge_atTop (max 1 (M ^ C))] with X hX
  let t := tStar X
  let Q := spectralEnvelope c X
  have ht₁ : 1 ≤ t := (le_max_left _ _).trans hX
  have ht₀ : 0 < t := zero_lt_one.trans_le ht₁
  have htPow : 1 ≤ t ^ c := Real.one_le_rpow ht₁ hc.le
  have hQ : 1 ≤ Q := Real.one_le_exp (zero_le_one.trans htPow)
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  let ratio := (1 + 2 * Q) / (40 * Q ^ 4)⁻¹
  let A : ℝ := 2 + (d * 2 : ℕ) + Real.log ratio
  have hr : 1 ≤ ratio := by
    dsimp [ratio]
    rw [div_inv_eq_mul]
    have h := one_le_pow₀ (n := 4) hQ
    nlinarith [mul_le_mul (show 1 ≤ 1 + 2 * Q by linarith) (show 1 ≤ 40 * Q ^ 4 by linarith)
      zero_le_one (by positivity : 0 ≤ 1 + 2 * Q)]
  have hr' : ratio ≤ 120 * Q ^ 5 := by
    dsimp [ratio]
    rw [div_inv_eq_mul, pow_succ Q 4]
    have h := mul_le_mul_of_nonneg_right (show 1 + 2 * Q ≤ 3 * Q by linarith)
      (show 0 ≤ 40 * Q ^ 4 by positivity)
    linarith
  have hlogr : Real.log ratio ≤ Real.log 120 + 5 * t ^ c := by
    have h := Real.log_le_log (zero_lt_one.trans_le hr) hr'
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h
    simpa only [Nat.cast_ofNat, Q, spectralEnvelope, Real.log_exp] using h
  have hA : 0 ≤ A := by dsimp [A]; have := Real.log_nonneg hr; positivity
  have hAt : A ≤ M * t ^ c := by
    dsimp [A, M]
    nlinarith [mul_le_mul_of_nonneg_left htPow
      (show 0 ≤ 2 + ((d * 2 : ℕ) : ℝ) + Real.log 120 by positivity)]
  change |Real.exp (A ^ C)| ≤ Real.exp (t ^ (c * (C : ℝ) + 1))
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  calc
    A ^ C ≤ (M * t ^ c) ^ C := pow_le_pow_left₀ hA hAt _
    _ = M ^ C * t ^ (c * (C : ℝ)) := by rw [mul_pow, Real.rpow_mul_natCast ht₀.le]
    _ ≤ _ := by
      rw [Real.rpow_add ht₀, Real.rpow_one, mul_comm (t ^ (c * (C : ℝ)))]
      exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hX) (by positivity)

private theorem spectral_inverseBound {U : ℝ → ℕ} (hU : SpectralBudget (fun X => (U X : ℝ)))
    (d : ℕ) : SpectralBudget (fun X => (RationalOpsSpec.inverseBound d (U X) : ℝ)) := by
  simp only [RationalOpsSpec.inverseBound, RationalOpsSpec.detBound, Nat.cast_mul, Nat.cast_pow]
  exact spectral_mul (spectral_pow hU _) (spectral_mul (spectral_const _) (spectral_pow (spectral_pow hU _) _))

private theorem spectral_sumBound {U : ℝ → ℕ} (hU : SpectralBudget (fun X => (U X : ℝ)))
    (d : ℕ) : SpectralBudget (fun X => (RationalOpsSpec.sumBound d (U X) : ℝ)) := by
  simp only [RationalOpsSpec.sumBound, Nat.cast_mul, Nat.cast_pow]
  exact spectral_mul (spectral_const _) (spectral_pow hU _)

private theorem spectral_horizontalHeight {U : ℝ → ℕ}
    (hU : SpectralBudget (fun X => (U X : ℝ))) (d : ℕ) :
    SpectralBudget (fun X => SpPairGraphSpec.horizontalHeightBound d (U X)) := by
  simp only [SpPairGraphSpec.horizontalHeightBound, RationalOpsSpec.projectionBound, Nat.cast_mul,
    Nat.cast_ofNat]
  exact spectral_pow (spectral_mul (spectral_const 2) (spectral_sumBound
    (U := fun X => U X * RationalOpsSpec.inverseBound d (U X))
    (by push_cast; exact spectral_mul hU (spectral_inverseBound hU d)) _)) _

private theorem spectral_smoothBound {S K : ℝ → ℝ}
    (hS : SpectralBudget S) (hK : SpectralBudget K) (k : ℕ) :
    SpectralBudget (fun X => SubstituteSpec.smoothBound k (S X) (K X)) := by
  unfold SubstituteSpec.smoothBound
  exact spectral_mul (spectral_mul (spectral_const _) hS) (spectral_pow hK k)

private theorem spectral_obstructionBound {U : ℝ → ℕ} {S A K : ℝ → ℝ}
    (hU : SpectralBudget (fun X => (U X : ℝ))) (hS : SpectralBudget S)
    (hA : SpectralBudget A) (hK : SpectralBudget K) (k d : ℕ) :
    SpectralBudget (fun X => SpPairGraphSpec.obstructionBound k d (U X) (S X) (A X) (K X)) := by
  unfold SpPairGraphSpec.obstructionBound
  have hW := spectral_horizontalHeight hU d
  exact spectral_max (spectral_const 1) (spectral_max (spectral_mul hA hW)
    (spectral_mul hA (spectral_mul (spectral_const _) (spectral_mul (spectral_smoothBound hS hK k) hW))))

/-- All thresholds are chosen from the input envelope and the fixed dimensions.
In particular the rational error bound here uses the largest permitted step. -/
private theorem eventual_comparison_budgets (k d C₀ a e : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      let Q := spectralEnvelope c X
      let S := factorBound d C₀ Q
      let A := S * (Q ^ 2) ^ k
      let K := 1 + 80 * Q ^ 4
      let R := spectralEnvelope C X
      ∃ U V : ℕ, 1 ≤ U ∧ Q ≤ (U : ℝ) ∧ S ≤ (U : ℝ) ∧ 2 ≤ V ∧ U ≤ V ∧
        let H := RationalOpsSpec.sumBound (2 * d) (U * RationalOpsSpec.inverseBound (2 * d) U)
        H ≤ V ∧ (H : ℝ) ≤ R ∧
        SubstituteSpec.smoothBound k S K ≤ (V : ℝ) ∧ A ≤ (V : ℝ) ∧
        SpPairGraphSpec.obstructionBound k d U S A K ≤ R ∧ (a : ℝ) * (V : ℝ) ^ e ≤ R := by
  let Q := spectralEnvelope c
  let S (X : ℝ) := factorBound d C₀ (Q X)
  let A (X : ℝ) := S X * (Q X ^ 2) ^ k
  let K (X : ℝ) := 1 + 80 * Q X ^ 4
  let U (X : ℝ) := ⌈max (Q X) (S X)⌉₊
  let H (X : ℝ) := RationalOpsSpec.sumBound (2 * d) (U X * RationalOpsSpec.inverseBound (2 * d) (U X))
  let E (X : ℝ) := SubstituteSpec.smoothBound k (S X) (K X)
  let V (X : ℝ) := ⌈max 2 (max (U X : ℝ) (max (H X : ℝ) (max (E X) (A X))))⌉₊
  have hQ : SpectralBudget Q := spectral_exp c hc
  have hS : SpectralBudget S := spectral_factorBound d C₀ c hc
  have hA : SpectralBudget A := spectral_mul hS (spectral_pow (spectral_pow hQ 2) k)
  have hK : SpectralBudget K := spectral_add (spectral_const 1)
    (spectral_mul (spectral_const 80) (spectral_pow hQ 4))
  have hU : SpectralBudget (fun X => (U X : ℝ)) := spectral_ceil (spectral_max hQ hS)
  have hH : SpectralBudget (fun X => (H X : ℝ)) := spectral_sumBound
    (U := fun X => U X * RationalOpsSpec.inverseBound (2 * d) (U X))
    (by push_cast; exact spectral_mul hU (spectral_inverseBound hU (2 * d))) _
  have hE : SpectralBudget E := spectral_smoothBound hS hK k
  have hV : SpectralBudget (fun X => (V X : ℝ)) := spectral_ceil
    (spectral_max (spectral_const 2) (spectral_max hU (spectral_max hH (spectral_max hE hA))))
  have hR := spectral_max hH (spectral_max (spectral_obstructionBound hU hS hA hK k d)
    (spectral_mul (spectral_const (a : ℝ)) (spectral_pow hV e)))
  obtain ⟨C, hC, hR⟩ := hR
  refine ⟨C, hC, ?_⟩
  filter_upwards [hR, tStar_tendsto.eventually_ge_atTop 1] with X hR ht
  have hQ₁ : 1 ≤ Q X := Real.one_le_exp (zero_le_one.trans (Real.one_le_rpow ht hc.le))
  have hU' : max (Q X) (S X) ≤ (U X : ℝ) := Nat.le_ceil _
  have hV' : max 2 (max (U X : ℝ) (max (H X : ℝ) (max (E X) (A X)))) ≤ (V X : ℝ) :=
    Nat.le_ceil _
  simp only [max_le_iff] at hU' hV'
  have hR' := (le_abs_self _).trans hR
  simp only [max_le_iff, id_eq] at hR'
  refine ⟨U X, V X, ?_, hU'.1, hU'.2, ?_, ?_, ?_, hR'.1, hV'.2.2.2.1,
    hV'.2.2.2.2, hR'.2.1, hR'.2.2⟩
  · exact_mod_cast hQ₁.trans hU'.1
  · exact_mod_cast hV'.1
  · exact_mod_cast hV'.2.1
  · exact_mod_cast hV'.2.2.1

private theorem obstructionBound_mono_denominator (k d U : ℕ) {S A A' K : ℝ}
    (hS : 0 ≤ S) (hK : 0 ≤ K) (hA : A ≤ A') :
    SpPairGraphSpec.obstructionBound k d U S A K ≤ SpPairGraphSpec.obstructionBound k d U S A' K := by
  let W := SpPairGraphSpec.horizontalHeightBound d U
  have hW : 0 ≤ W := by dsimp [W, SpPairGraphSpec.horizontalHeightBound]; positivity
  have hE : 0 ≤ SubstituteSpec.smoothBound k S K := by unfold SubstituteSpec.smoothBound; positivity
  exact max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_right hA hW)
    (mul_le_mul_of_nonneg_right hA (by positivity)))

private theorem height_mono {x A B : ℝ} (h : RationalEntryHeightAtMost x A) (hAB : A ≤ B) :
    RationalEntryHeightAtMost x B := by
  obtain ⟨q, hq, h⟩ := h
  exact ⟨q, hq, h.trans hAB⟩

private theorem smoothOn_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {g : ℝ → N.G}
    {J : ShortInterval} {A R : ℝ} (h : B.smoothOn g J A) (hAR : A ≤ R) :
    B.smoothOn g J R := by
  obtain ⟨hg, hJ, x, hx, h⟩ := h
  exact ⟨hg, hJ, x, fun i => (hx i).trans hAR, h⟩

private theorem denominatorAtMost_mono {N : NilpotentLieGroup.{u,v}} {k d : ℕ}
    {M : FilteredNilmanifold N k} {B : AdaptedIntegralBasis M d} {g : ℝ → N.G}
    {A R : ℝ} (h : B.denominatorAtMost g A) (hAR : A ≤ R) :
    B.denominatorAtMost g R := by
  obtain ⟨hg, n, hn, hA, x, hx, h⟩ := h
  exact ⟨hg, n, hn, hA.trans hAR, x, hx, h⟩

open SpPairSpec SpecdefSpec GridDSpec
open scoped ComplexConjugate

private def ComparisonAtRank (D k r : ℕ) (h T Q R : ℝ) (p q : ℕ) : Prop :=
  ∀ (N : NilpotentLieGroup.{u,v})
    (M : FilteredNilmanifold N (r * filtrationStretch D k r))
    (B : AdaptedIntegralBasis M r) (Z : N.Algebra)
    (A₁ A₂ : WindowTest M) (m : ℤ) (x₁ x₂ z : ℝ),
    let ell := h / T
    let I₁ : ShortInterval := ⟨x₁, h⟩
    let I₂ : ShortInterval := ⟨x₂, h⟩
    let J₁ := I₁.divide (p : ℝ)
    let J₂ := I₂.divide (q : ℝ)
    let J : ShortInterval := ⟨z, 2 * ell⟩
    let g₁ := FilteredNilmanifold.dilate (p : ℝ) (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory)
    let g₂ := FilteredNilmanifold.dilate (q : ℝ) (FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory)
    (∀ i, M.layer i = characteristicLayer N D k r i) →
    B.structureConstantsHeightAtMost Q →
    (∀ Y : N.Algebra, (∀ W : N.Algebra, ⁅Y, W⁆ = 0) → ∃ t : ℝ, Y = t • Z) →
    HasCentralFrequency M Z m A₁.observable → m ≠ 0 → |(m : ℝ)| ≤ Q →
    A₁.bounds B Q → A₂.bounds B Q →
    J₁.v ∈ Set.Ico z (z + ell) → J₂.v ∈ Set.Ico z (z + ell) →
    (¬ UnitGridObstruction M B.basis g₁ J₁ R) →
    (¬ UnitGridObstruction M B.basis g₂ J₂ R) →
    ell / Q ≤ ‖∑ n ∈ J.integers ∩ J₁.integers ∩ J₂.integers,
      A₁.value I₁ ((p : ℤ) * n) * conj (A₂.value I₂ ((q : ℤ) * n))‖ →
    ∃ (φ : N.G ≃* N.G) (E γ : ℝ → N.G),
      RationalAutomorphismAtMost B φ R ∧
      (∀ i x, φ x ∈ M.layer i ↔ x ∈ M.layer i) ∧
      B.smoothOn E J R ∧ B.denominatorAtMost γ R ∧
      ∀ t, g₁ t = E t * φ (g₂ t) * γ t

set_option maxHeartbeats 400000 in
private theorem eventual_comparison_at_rank
    (D k r : ℕ) (c bMax : ℝ) (hc : 0 < c) (hbMax : 1 ≤ bMax) (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ cₕ : ℝ, 0 < cₕ → ∀ᶠ X : ℝ in atTop,
      ∀ R : ℝ, spectralEnvelope C X ≤ R →
      ∀ (h T : ℝ) (p q : ℕ),
        0 < T → T ≤ (SpScaleSpec.L X) ^ bMax →
        cₕ * (SpScaleSpec.L X) ^ (10 * bMax + 2) ≤ h →
        PrimeInBand T p → PrimeInBand T q →
        ComparisonAtRank.{u,v} D k r h T (spectralEnvelope c X) R p q := by
  let j := r * filtrationStretch D k r
  obtain ⟨C₀, hFactor⟩ := SpPairFactor.factor_window_pair.{u,v} j r c bMax hc.le hbMax hr
  obtain ⟨a, e, _, hRecombine⟩ := SpPairErrorBounds.recombine.{u,v} r j
  obtain ⟨C, hC, hbudget⟩ := eventual_comparison_budgets j r C₀ a e c hc
  refine ⟨C, hC, fun cₕ hcₕ => ?_⟩
  filter_upwards [hFactor cₕ hcₕ, hbudget, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with X hFactor hbudget hLog
  intro R hR h T p q hT hTmax hh hp hq N M B Z A₁ A₂ m x₁ x₂ z
  dsimp only
  intro hlayers hB hcenter hfreq hm hmQ hA₁ hA₂ _ _ hNo₁ hNo₂ hbias
  let A₁' : SpPairFactorSpec.WindowTest M := ⟨A₁.trajectory, A₁.observable, A₁.smoothMask, A₁.periodicMask⟩
  let A₂' : SpPairFactorSpec.WindowTest M := ⟨A₂.trajectory, A₂.observable, A₂.smoothMask, A₂.periodicMask⟩
  let Q := spectralEnvelope c X
  let S := factorBound r C₀ Q
  let K := 1 + 80 * Q ^ 4
  let ell := h / T
  let J₁ := (ShortInterval.mk x₁ h).divide (p : ℝ)
  let J₂ := (ShortInterval.mk x₂ h).divide (q : ℝ)
  let J := ShortInterval.mk z (2 * ell)
  have hBias' : SpPairFactorSpec.overlapBias A₁' A₂' h T Q x₁ x₂ z p q := hbias
  have hA₁' : A₁'.bounds B Q := hA₁
  have hA₂' : A₂'.bounds B Q := hA₂
  obtain ⟨P, Y, f, L, E, idx, w, v, s, n, _, _, hExp, hLayer, _, _, hIdx,
    htraj, hs, hn, hsQ, hlength, hpoints, _, _, hfac⟩ :=
    hFactor N M B Z m A₁' A₂' h T x₁ x₂ z p q hT hTmax hh hp hq hB hcenter hfreq hm hmQ hA₁' hA₂' hBias'
  let g : ℝ → P.G := FilteredNilmanifold.AdaptedPolynomial.eval Y w
  let I := ShortInterval.mk (v : ℝ) ((s : ℝ) * n)
  let A := S * (s : ℝ) ^ j
  have hfirst : v + (s : ℤ) ∈ J.integers ∩ J₁.integers ∩ J₂.integers := by
    change _ ∈ SpPairFactorSpec.overlap h T x₁ x₂ z p q
    simpa only [Nat.cast_zero, zero_add, mul_one] using hpoints 0 hn
  have hQpos : 0 < Q := Real.exp_pos _
  have hS : 0 ≤ S := (Real.exp_pos _).le
  have hK : 1 ≤ K := le_add_of_nonneg_right (by positivity : 0 ≤ 80 * Q ^ 4)
  have hh₀ : 0 ≤ h :=
    (mul_nonneg hcₕ.le (Real.rpow_nonneg (zero_le_one.trans hLog) _)).trans hh
  have hell : 0 ≤ ell := div_nonneg hh₀ hT.le
  have hJ₁ : J₁.length ≤ ell := div_le_div_of_nonneg_left hh₀ hT hp.2.1
  have hJ₂ : J₂.length ≤ ell := div_le_div_of_nonneg_left hh₀ hT hq.2.1
  have hln : 2 * ell ≤ (80 * Q ^ 4) * (n : ℝ) := by
    have hf := (div_le_iff₀ (by positivity : 0 < 40 * Q ^ 4)).mp hlength
    calc
      2 * ell ≤ 2 * ((n : ℝ) * (40 * Q ^ 4)) := mul_le_mul_of_nonneg_left hf (by norm_num)
      _ = _ := by ring
  have hWindows (W : ShortInterval) (hW : W ∈ ({J₁, J₂, J} : Set ShortInterval)) :
      0 < W.length ∧ W.length ≤ K * I.length ∧ |W.v - I.v| ≤ K * I.length := by
    have hsamples := Finset.mem_inter.mp hfirst
    have hJ₁mem := (Finset.mem_inter.mp hsamples.1).2
    have hJ₂mem := hsamples.2
    have hJmem := (Finset.mem_inter.mp hsamples.1).1
    have hEll : ell ≤ (80 * Q ^ 4) * (n : ℝ) :=
      (by linarith : ell ≤ 2 * ell).trans hln
    have hData : W.length ≤ (80 * Q ^ 4) * (n : ℝ) ∧
        v + (s : ℤ) ∈ W.integers := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
      rcases hW with rfl | rfl | rfl
      · exact ⟨hJ₁.trans hEll, hJ₁mem⟩
      · exact ⟨hJ₂.trans hEll, hJ₂mem⟩
      · exact ⟨hln, hJmem⟩
    exact SpPairGraph.progression_span_comparison W v s n hs hn _ (by positivity)
      hData.1 hData.2
  obtain ⟨U, V, hU, hQU, hSU, hV, hUV, hHV, hHR, hSmooth, hAV, hOb, hFinal⟩ := hbudget
  have hAmax : A ≤ S * (Q ^ 2) ^ j :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hsQ _) hS
  have hOb' : SpPairGraphSpec.obstructionBound j r U S A K ≤ R :=
    (obstructionBound_mono_denominator j r U hS (zero_le_one.trans hK) hAmax).trans (hOb.trans hR)
  have hBU : B.structureConstantsHeightAtMost U := fun i l t => height_mono (hB i l t) hQU
  have htraj₁ : (fun t => (f (g t)).1) =
      FilteredNilmanifold.dilate (p : ℝ)
        (FilteredNilmanifold.AdaptedPolynomial.eval M A₁.trajectory) :=
    funext fun t => congrArg Prod.fst (htraj t)
  have htraj₂ : (fun t => (f (g t)).2) =
      FilteredNilmanifold.dilate (q : ℝ)
        (FilteredNilmanifold.AdaptedPolynomial.eval M A₂.trajectory) :=
    funext fun t => congrArg Prod.snd (htraj t)
  have hNo₁' : ¬ UnitGridObstruction M B.basis (fun t => (f (g t)).1) J₁ R := by
    rw [htraj₁]
    exact hNo₁
  have hNo₂' : ¬ UnitGridObstruction M B.basis (fun t => (f (g t)).2) J₂ R := by
    rw [htraj₂]
    exact hNo₂
  obtain ⟨φ, l, ε₁, ε₂, γ₁, γ₂, hφ, hφHeight, hφLayer, hε₁, hε₂, hγ₁, hγ₂, hcmp⟩ :=
    SpPairGraph.comparison_from_product_factorization B E f L hExp (fun i x hx => (hLayer i x).mp hx)
      (fun i => idx (.inl i)) (fun i => idx (.inr i))
      (fun x i => (hIdx x i).1.symm) (fun x i => (hIdx x i).2.symm)
      Z hfreq.1.1 hcenter D k hlayers g ⟨w, rfl⟩ I J₁ J₂ J U S A K R
      hU hBU hSU hS hK hWindows hOb' hNo₁' hNo₂' hfac
  have hB' : B.structureConstantsHeightAtMost V :=
    fun i l t => height_mono (hBU i l t) (by exact_mod_cast hUV)
  have hφHeight' (i l') : RationalEntryHeightAtMost (B.basis.repr (l (B.basis i)) l') V :=
    height_mono (hφHeight i l') (by exact_mod_cast hHV)
  obtain ⟨he, hγ⟩ := hRecombine N M B J φ l ε₁ ε₂ γ₁ γ₂ V hV hB' hφHeight' hφ
    (fun i x hx => (hφLayer i x).mpr hx)
    (smoothOn_mono hε₁ hSmooth) (smoothOn_mono hε₂ hSmooth)
    (denominatorAtMost_mono hγ₁ (hAmax.trans hAV)) (denominatorAtMost_mono hγ₂ (hAmax.trans hAV))
  refine ⟨φ, (fun t => ε₁ t * (φ (ε₂ t))⁻¹), (fun t => (φ (γ₂ t))⁻¹ * γ₁ t),
    ⟨l, hφ, fun i l' => height_mono (hφHeight i l') (hHR.trans hR)⟩, hφLayer,
    smoothOn_mono he (hFinal.trans hR), denominatorAtMost_mono hγ (hFinal.trans hR), ?_⟩
  simpa only [g, htraj, A₁', A₂', FilteredNilmanifold.dilate] using hcmp

/-- The pair comparison in §8, with one threshold uniform over the allowed ranks. -/
theorem comparison : SpPairSpec.comparisonStatement.{u,v} := by
  classical
  intro D k c bStar bMax hMax _ hc hbStar hbMax
  have hB : 1 ≤ bMax := hbStar.le.trans hbMax.le
  have ranks (i : Fin D) := eventual_comparison_at_rank.{u,v}
    D k (i.val + 1) c bMax hc hB (Nat.succ_pos _)
  choose C hC hRanks using ranks
  let Cmax := 1 + ∑ i : Fin D, C i
  have hCmax : 0 < Cmax :=
    lt_add_of_pos_of_le (by norm_num) (Finset.sum_nonneg (fun i _ => (hC i).le))
  refine ⟨Cmax, hCmax, fun cₕ hcₕ => ?_⟩
  filter_upwards [eventually_all.mpr (fun i => hRanks i cₕ hcₕ), tStar_tendsto.eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with X hAll ht hLog
  intro h T p q hh _ hTmin hTmax hp hq _ r hr hrD
  let i : Fin D := ⟨r - 1, by omega⟩
  have hi : i.val + 1 = r := by dsimp [i]; omega
  have hcmax : C i ≤ Cmax :=
    (Finset.single_le_sum (fun l _ => (hC l).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hT : 0 < T := (div_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hLog) _) (by norm_num)).trans_le hTmin
  change ComparisonAtRank D k r h T (spectralEnvelope c X) (spectralEnvelope Cmax X) p q
  rw [← hi]
  exact hAll i _ (envelope_mono ht hcmax) h T p q hT hTmax hh hp hq

end
end LocalUniformity.SpPair
