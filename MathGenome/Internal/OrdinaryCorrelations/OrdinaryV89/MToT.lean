import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.MToT
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.OrbitDefs
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.PascalOrbits
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped BigOperators ENat Polynomial Topology

namespace OrdinaryV89.MToT

noncomputable section

private def phase (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I t

private theorem norm_phase_sub (t s : ℝ) : ‖phase t - phase s‖ ≤ |t - s| := by
  have he : phase t - phase s = (phase (t - s) - 1) * phase s := by
    rw [sub_mul, one_mul, phase, phase, phase, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [he, norm_mul, norm_phase, mul_one]
  simpa [phase, mul_comm Complex.I, Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := t - s))

private theorem twist_eq_phase (v : ℝ) (n : ℕ) :
    LocalUniformity.archimedeanTwist (-v) n = phase (-v * Real.log n) := by
  simp only [LocalUniformity.archimedeanTwist, phase, Complex.ofReal_mul]
  congr 1
  ring

private def logPolynomial (D : ℕ) (a : ℝ) : ℝ[X] :=
  Polynomial.C (Real.log a) -
    ∑ i ∈ Finset.range D,
      Polynomial.C ((-a⁻¹) ^ (i + 1) / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)

private theorem logPolynomial_degree (D : ℕ) (a : ℝ) :
    (logPolynomial D a).natDegree ≤ D := by
  unfold logPolynomial
  calc
    _ ≤ max D D := by
      apply Polynomial.natDegree_sub_le_of_le
      · simp
      · apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hi)
    _ = D := max_self D

private theorem logPolynomial_error (D : ℕ) {a j : ℝ} (ha : 0 < a) (hj : 0 ≤ j)
    (hsmall : j / a ≤ 1 / 2) :
    |Real.log (a + j) - (logPolynomial D a).eval j| ≤ 2 * (j / a) ^ (D + 1) := by
  have hnonneg : 0 ≤ j / a := div_nonneg hj ha.le
  have habs : |-(j / a)| = j / a := by rw [abs_neg, abs_of_nonneg hnonneg]
  have htail := Real.abs_log_sub_add_sum_range_le
    (show |-(j / a)| < 1 by rw [habs]; linarith) D
  rw [habs] at htail
  have hlog : Real.log (a + j) = Real.log a + Real.log (1 - -(j / a)) := by
    rw [← Real.log_mul ha.ne' (by linarith : 1 - -(j / a) ≠ 0)]
    congr 1
    field_simp
    ring
  have heval : (logPolynomial D a).eval j = Real.log a -
      ∑ i ∈ Finset.range D, (-(j / a)) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [logPolynomial, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [div_mul_eq_mul_div, ← mul_pow]
    congr 2
    rw [div_eq_mul_inv]
    ring
  rw [hlog, heval, show ∀ x y z : ℝ, x + y - (x - z) = z + y by intros; ring]
  refine htail.trans ((div_le_iff₀ (by linarith : 0 < 1 - j / a)).2 ?_)
  have hp : 0 ≤ (j / a) ^ (D + 1) := by positivity
  nlinarith only [mul_nonneg hp (show 0 ≤ 1 - 2 * (j / a) by linarith)]

private theorem orbit_approximates_twist (D : ℕ) (v : ℝ) {a : ℕ} (ha : 0 < a) :
    ∃ y : PascalOrbits.Torus D, ∀ j : ℕ, (j : ℝ) / a ≤ 1 / 2 →
      ‖LocalUniformity.archimedeanTwist (-v) (a + j) -
         PascalOrbits.observable D ((PascalOrbits.step D)^[j] y)‖ ≤
        |v| * (2 * ((j : ℝ) / a) ^ (D + 1)) := by
  let P : ℝ[X] := Polynomial.C (-v / (2 * Real.pi)) * logPolynomial D a
  obtain ⟨y, hy⟩ := PascalOrbits.realizesPolynomial D P
    ((Polynomial.natDegree_C_mul_le _ _).trans (logPolynomial_degree D a))
  refine ⟨y, fun j hj => ?_⟩
  have hp : 2 * Real.pi * P.eval (j : ℝ) = -v * (logPolynomial D a).eval (j : ℝ) := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_C]
    field_simp [Real.pi_ne_zero]
  simp only [PascalOrbits.observable, PascalOrbits.step, hy, hp, twist_eq_phase, Nat.cast_add]
  change ‖phase _ - phase _‖ ≤ _
  refine (norm_phase_sub _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_neg]
  gcongr
  exact logPolynomial_error D (by exact_mod_cast ha) (Nat.cast_nonneg j) hj

private theorem character_weight_norm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (n : ℕ) : ‖star (characterSequence χ n)‖ ≤ 1 := by
  rw [norm_star]
  by_cases h : IsUnit (n : ZMod q)
  · rw [characterSequence_norm_of_isUnit χ n h]
  · rw [characterSequence_eq_zero χ n h, norm_zero]
    exact zero_le_one

private theorem character_weight_periodic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    BoundedPeriodic (fun n => star (characterSequence χ n)) := by
  refine ⟨⟨1, zero_le_one, fun n _ => character_weight_norm χ n⟩,
    ⟨q, Nat.pos_of_ne_zero (NeZero.ne q), fun n _ => ?_⟩⟩
  simp [LocalUniformity.characterSequence, Nat.cast_add]

private def blockKeys (N H : ℕ) : Finset ℕ :=
  (Finset.range (N / H + 1)).filter fun k => k * H < N

private def block (N H : ℕ) (hH : 0 < H) (k : {k // k ∈ blockKeys N H}) :
    IntegerInterval :=
  ⟨k.val * H + 1, min N (k.val * H + H), by
    have hk := (Finset.mem_filter.mp k.property).2
    omega⟩

private theorem mem_block {N H : ℕ} (hH : 0 < H) (k : {k // k ∈ blockKeys N H})
    (n : ℕ) : n ∈ (block N H hH k).indices ↔
    n ∈ LocalUniformity.initialSegment N ∧ (n - 1) / H = k.val := by
  simp only [block, IntegerInterval.indices, LocalUniformity.initialSegment, Finset.mem_Icc,
    Nat.div_eq_iff hH]
  omega

private def blocks (N H : ℕ) (hH : 0 < H) : IntervalPartition N := by
  classical
  refine ⟨(blockKeys N H).attach.image (block N H hH), ?_, ?_⟩
  · intro I hI J hJ hij
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hI
    obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp hJ
    refine Finset.disjoint_left.mpr fun n hn hm => hij ?_
    have hk := ((mem_block hH k n).mp hn).2
    have hl := ((mem_block hH l n).mp hm).2
    exact congrArg (block N H hH) (Subtype.ext (hk.symm.trans hl))
  · ext n
    simp only [Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨k, _, rfl⟩, hn⟩
      exact ((mem_block hH k n).mp hn).1
    · intro hn
      have hn' := Finset.mem_Icc.mp hn
      let k := (n - 1) / H
      have hkN : k * H ≤ n - 1 := Nat.div_mul_le_self _ _
      have hk : k ∈ blockKeys N H :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hH).2 (by omega))), by omega⟩
      exact ⟨_, ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩,
        (mem_block hH ⟨k, hk⟩ n).mpr ⟨hn, rfl⟩⟩

private theorem block_card_le (N H : ℕ) (hH : 0 < H) :
    (blocks N H hH).intervals.card ≤ N / H + 1 := by
  classical
  unfold blocks
  exact Finset.card_image_le.trans (by
    rw [Finset.card_attach, blockKeys]
    exact Finset.card_filter_le _ _ |>.trans_eq (Finset.card_range _))

private theorem block_offset_lt {N H : ℕ} {hH : 0 < H} {I : IntegerInterval}
    (hI : I ∈ (blocks N H hH).intervals) {n : ℕ} (hn : n ∈ I.indices) :
    n - I.lower < H := by
  classical
  change I ∈ (blockKeys N H).attach.image (block N H hH) at hI
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hI
  simp only [IntegerInterval.indices, block, Finset.mem_Icc] at hn ⊢
  omega

/-- Consecutive blocks of width `⌊√N⌋`, truncated at the right endpoint. -/
private def sqrtBlocks (N : ℕ) : IntervalPartition N :=
  blocks N (max 1 N.sqrt) (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))

private theorem sqrtBlocks_sublinear : SublinearPartitionCount sqrtBlocks := by
  have hs : Tendsto (fun N : ℕ => (max 1 N.sqrt : ℝ)) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro B
    obtain ⟨k, hk⟩ := exists_nat_ge B
    refine ⟨k * k, fun N hN => hk.trans ?_⟩
    exact_mod_cast (Nat.le_sqrt.mpr hN).trans (le_max_right 1 N.sqrt)
  have hinv := tendsto_inv_atTop_zero.comp hs
  have hNinv := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop)
  have hlim := hinv.add hNinv
  rw [add_zero] at hlim
  apply squeeze_zero' (Eventually.of_forall (fun N => by positivity)) ?_ hlim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  let H := max 1 N.sqrt
  have hH : 0 < H := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hc := block_card_le N H hH
  simp only [Function.comp_apply]
  have hcast : (H : ℝ) = max 1 (N.sqrt : ℝ) := by simp [H]
  rw [← hcast]
  have hdiv : ((N / H : ℕ) : ℝ) ≤ (N : ℝ) / H := by
    apply (le_div_iff₀ hH').2
    exact_mod_cast Nat.div_mul_le_self N H
  calc
    ((sqrtBlocks N).intervals.card : ℝ) / N ≤ ((N / H : ℕ) + 1 : ℝ) / N := by
      gcongr
      exact_mod_cast hc
    _ ≤ ((N : ℝ) / H + 1) / N := by gcongr
    _ = (H : ℝ)⁻¹ + (N : ℝ)⁻¹ := by field_simp

private theorem block_width_le_sqrt {X : ℝ} (hX : 1 ≤ X) :
    ((max 1 (Nat.floor X).sqrt : ℕ) : ℝ) ≤ Real.sqrt X := by
  have hfloor := Nat.floor_le (show 0 ≤ X by linarith)
  have hsq : ((Nat.sqrt (Nat.floor X) : ℕ) : ℝ) ^ 2 ≤ (Nat.floor X : ℝ) := by
    exact_mod_cast Nat.sqrt_le' (Nat.floor X)
  have hs : (1 : ℝ) ≤ Real.sqrt X := Real.one_le_sqrt.mpr hX
  have hs' : ((Nat.sqrt (Nat.floor X) : ℕ) : ℝ) ≤ Real.sqrt X :=
    Real.le_sqrt_of_sq_le (hsq.trans hfloor)
  exact_mod_cast max_le hs hs'

private theorem eventual_twist_approximation {A δ η : ℝ} {D : ℕ}
    (hD : 0 < (D + 1 : ℕ) / (2 : ℝ) - A) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ X : ℝ in atTop, Real.sqrt X ≤ δ * X ∧
      ∀ (v : ℝ), |v| ≤ X ^ A → ∀ (a : ℕ), δ * X ≤ a →
        ∃ y : PascalOrbits.Torus D, ∀ j : ℕ, (j : ℝ) ≤ Real.sqrt X →
          ‖LocalUniformity.archimedeanTwist (-v) (a + j) -
             PascalOrbits.observable D ((PascalOrbits.step D)^[j] y)‖ ≤ η := by
  have h₁ := tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  have h₂ : Tendsto (fun X : ℝ =>
      (2 * δ⁻¹ ^ (D + 1)) * X ^ (-((D + 1 : ℕ) / (2 : ℝ) - A))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hD).const_mul (2 * δ⁻¹ ^ (D + 1))
  filter_upwards [eventually_ge_atTop (1 : ℝ), h₁.eventually_lt_const (half_pos hδ),
    h₂.eventually_lt_const hη] with X hX hs he
  have hX' : 0 < X := by linarith
  have hratio : Real.sqrt X / X = X ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    conv_lhs => arg 2; rw [← Real.rpow_one X]
    rw [← Real.rpow_sub hX']
    norm_num
  have hwidth : Real.sqrt X ≤ (δ / 2) * X :=
    (div_le_iff₀ hX').mp (hratio.trans_le hs.le)
  refine ⟨hwidth.trans (by nlinarith), fun v hv a ha => ?_⟩
  have ha' : 0 < (a : ℝ) := (mul_pos hδ hX').trans_le ha
  obtain ⟨y, hy⟩ := orbit_approximates_twist D v (a := a) (by exact_mod_cast ha')
  refine ⟨y, fun j hj => ?_⟩
  have hj' : (j : ℝ) / a ≤ 1 / 2 := (div_le_iff₀ ha').mpr (by linarith)
  have hbound : (j : ℝ) / a ≤ δ⁻¹ * X ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ Real.sqrt X / (δ * X) := by gcongr
      _ = δ⁻¹ * X ^ (-(1 / 2 : ℝ)) := by rw [← hratio]; ring
  refine (hy j hj').trans (le_of_lt (lt_of_le_of_lt ?_ he))
  calc
    |v| * (2 * ((j : ℝ) / a) ^ (D + 1))
      ≤ X ^ A * (2 * (δ⁻¹ * X ^ (-(1 / 2 : ℝ))) ^ (D + 1)) := by
        have hn : 0 ≤ (j : ℝ) / a := by positivity
        gcongr
    _ = (2 * δ⁻¹ ^ (D + 1)) * X ^ (-((D + 1 : ℕ) / (2 : ℝ) - A)) := by
      rw [mul_pow, ← Real.rpow_natCast (X ^ (-(1 / 2 : ℝ))), ← Real.rpow_mul hX'.le]
      rw [show ∀ x y z : ℝ, x * (2 * (y * z)) = (2 * y) * (x * z) by intros; ring]
      rw [← Real.rpow_add hX']
      congr 2
      ring

universe u

/-- Use the same dynamics in the universe quantified over by condition (M). -/
private def liftedStep {Y : Type*} (S : Y → Y) (x : ULift.{u} Y) : ULift.{u} Y :=
  ⟨S x.down⟩

private theorem liftedStep_iterate {Y : Type*} (S : Y → Y) (j : ℕ) (x : ULift.{u} Y) :
    ((liftedStep S)^[j] x).down = S^[j] x.down := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [Function.iterate_succ_apply', liftedStep, ← ih]

private theorem liftedStep_entropy {Y : Type*} [MetricSpace Y] (S : Y → Y)
    (hS : LocalUniformity.HasZeroOrbitBallEntropy S) :
    LocalUniformity.HasZeroOrbitBallEntropy (liftedStep S : ULift.{u} Y → ULift.{u} Y) := by
  classical
  intro δ hδ ε hε
  filter_upwards [hS δ hδ ε hε] with m hm
  refine (ENat.toENNReal_mono ?_).trans hm
  unfold LocalUniformity.orbitBallCoverNumber
  refine le_iInf₂ fun s hs => ?_
  let e : Y ↪ ULift.{u} Y := ⟨ULift.up, ULift.up_injective⟩
  have hc : (Set.univ : Set (ULift.{u} Y)) ⊆
      ⋃ x ∈ s.map e, LocalUniformity.orbitBall (liftedStep S) m δ x := by
    intro x _
    obtain ⟨y, hy, hy'⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ x.down))
    refine Set.mem_iUnion₂.mpr ⟨e y, Finset.mem_map.mpr ⟨y, hy, rfl⟩, ?_⟩
    have hdown : (e y).down = y := rfl
    simpa only [LocalUniformity.orbitBall, Set.mem_ofPred_eq, LocalUniformity.orbitDistance,
      ULift.nndist_eq, liftedStep_iterate, hdown] using hy'
  have hh : LocalUniformity.orbitBallCoverNumber (liftedStep S : ULift.{u} Y → _) δ m ≤
      ((s.map e).card : ℕ∞) := by
    unfold LocalUniformity.orbitBallCoverNumber
    exact iInf₂_le (s.map e) hc
  change LocalUniformity.orbitBallCoverNumber (liftedStep S : ULift.{u} Y → _) δ m ≤
    (s.card : ℕ∞)
  simpa only [Finset.card_map] using hh

private theorem prefix_error_sum_le (N : ℕ) {X δ η : ℝ} (hX : 0 ≤ X)
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) (hN : (N : ℝ) ≤ X) :
    (∑ n ∈ LocalUniformity.initialSegment N,
      ((if n ≤ ⌊2 * δ * X⌋₊ then 1 else 0) + η)) ≤ (2 * δ + η) * X := by
  rw [Finset.sum_add_distrib]
  have h₁ :
      (∑ n ∈ LocalUniformity.initialSegment N,
        (if n ≤ ⌊2 * δ * X⌋₊ then 1 else 0 : ℝ)) ≤ 2 * δ * X := by
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : ((LocalUniformity.initialSegment N).filter
        fun n => n ≤ ⌊2 * δ * X⌋₊).card ≤ ⌊2 * δ * X⌋₊ := by
      calc
        _ ≤ (LocalUniformity.initialSegment ⌊2 * δ * X⌋₊).card :=
          Finset.card_le_card (by
            intro n hn
            simp only [LocalUniformity.initialSegment, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
            exact ⟨hn.1.1, hn.2⟩)
        _ = _ := by simp [LocalUniformity.initialSegment, Nat.card_Icc]
    exact (by exact_mod_cast hcard : _ ≤ (⌊2 * δ * X⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have h₂ : (∑ _ ∈ LocalUniformity.initialSegment N, η) ≤ η * X := by
    simpa [LocalUniformity.initialSegment, Nat.card_Icc, mul_comm] using
      mul_le_mul_of_nonneg_right hN hη
  linarith

/-- Piecewise orthogonality gives uniform cancellation of the character twists
for every fixed polynomial frequency bound. -/
theorem m_to_t : MToTSpec.mToTStatement.{u} := by
  classical
  intro b hb hM
  apply (t_iff_uniform b).mpr
  intro A _ q _ χ ε hε
  let δ := ε / 8
  let η := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (2 * A)
  have hD' : 0 < (D + 1 : ℕ) / (2 : ℝ) - A := by push_cast; linarith
  let Y := ULift.{u} (PascalOrbits.Torus D)
  let S : Y → Y := liftedStep (PascalOrbits.step D)
  have hS : Continuous S :=
    Homeomorph.ulift.symm.continuous.comp
      ((PascalOrbits.continuousStep D).comp Homeomorph.ulift.continuous)
  let f : C(Y, ℂ) := ⟨fun y => PascalOrbits.observable D y.down,
    (PascalOrbits.continuousObservable D).comp Homeomorph.ulift.continuous⟩
  let w : ArithmeticSequence := fun n => star (characterSequence χ n)
  have hlim := hM Y S hS (liftedStep_entropy _ (PascalOrbits.zeroEntropy D))
    f w (character_weight_periodic χ) sqrtBlocks sqrtBlocks_sublinear
  have hlim' := hlim.comp (tendsto_nat_floor_atTop (α := ℝ))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hlim'.eventually_lt_const hη,
    eventual_twist_approximation hD' hδ hη] with X hX hpart happ
  intro v hv
  have hX' : 0 < X := by linarith
  let N := Nat.floor X
  have hN : (N : ℝ) ≤ X := Nat.floor_le hX'.le
  have hNpos : 0 < N := Nat.floor_pos.mpr hX
  let P := sqrtBlocks N
  let F (n : ℕ) := b n * w n * LocalUniformity.archimedeanTwist (-v) n
  -- A block starting below δX is contained in the prefix up to 2δX.
  let err (n : ℕ) : ℝ := (if n ≤ ⌊2 * δ * X⌋₊ then 1 else 0) + η
  let row (I : IntegerInterval) (y : Y) :=
    ‖∑ n ∈ I.indices, w n * (b n * f (S^[n - I.lower] y))‖
  have hrow (I : IntegerInterval) : BddAbove (Set.range (row I)) :=
    boundedOrbitRows_of_continuous S hS w (fun n y => b n * f y)
      (fun _ => continuous_const.mul f.continuous) I
  have hsup (I : IntegerInterval) : 0 ≤ ⨆ y, row I y :=
    (norm_nonneg _ : 0 ≤ row I (Classical.choice (inferInstance : Nonempty Y))).trans
      (le_ciSup (hrow I) _)
  have hweighted (n : ℕ) (hn : 0 < n) : ‖b n * w n‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (hb n hn) (norm_nonneg _)).trans
      (by simpa only [one_mul] using character_weight_norm χ n)
  have hblock (I : IntegerInterval) (hI : I ∈ P.intervals) :
      ‖∑ n ∈ I.indices, F n‖ ≤ (⨆ y, row I y) + ∑ n ∈ I.indices, err n := by
    have hmem (n : ℕ) (hn : n ∈ I.indices) : n ∈ LocalUniformity.initialSegment N := by
      rw [← P.cover]
      exact Finset.mem_biUnion.mpr ⟨I, hI, hn⟩
    have hlow (n : ℕ) (hn : n ∈ I.indices) : I.lower ≤ n := (Finset.mem_Icc.mp hn).1
    have hoff (n : ℕ) (hn : n ∈ I.indices) : ((n - I.lower : ℕ) : ℝ) ≤ Real.sqrt X :=
      (by exact_mod_cast (block_offset_lt hI hn).le :
        ((n - I.lower : ℕ) : ℝ) ≤ (max 1 N.sqrt : ℕ)).trans
        (block_width_le_sqrt hX)
    have hnpos (n : ℕ) (hn : n ∈ I.indices) : 0 < n := (Finset.mem_Icc.mp (hmem n hn)).1
    by_cases ha : δ * X ≤ (I.lower : ℝ)
    · obtain ⟨y, hy⟩ := happ.2 v hv I.lower ha
      let G (n : ℕ) := w n * (b n * f (S^[n - I.lower] (ULift.up y)))
      have herror (n : ℕ) (hn : n ∈ I.indices) : ‖F n - G n‖ ≤ err n := by
        have hy' := hy (n - I.lower) (hoff n hn)
        rw [Nat.add_sub_of_le (hlow n hn)] at hy'
        have hG : G n = b n * w n *
            PascalOrbits.observable D ((PascalOrbits.step D)^[n - I.lower] y) := by
          change _ * (_ * PascalOrbits.observable D (((liftedStep _)^[_] (ULift.up y)).down)) = _
          rw [liftedStep_iterate]
          ring
        rw [hG, show F n = _ from rfl, ← mul_sub, norm_mul]
        calc
          _ ≤ 1 * η := mul_le_mul (hweighted n (hnpos n hn)) hy' (norm_nonneg _) zero_le_one
          _ ≤ _ := by
            rw [one_mul]
            change η ≤ (if n ≤ ⌊2 * δ * X⌋₊ then (1 : ℝ) else 0) + η
            split <;> linarith
      calc
        _ ≤ ‖∑ n ∈ I.indices, G n‖ + ‖∑ n ∈ I.indices, (F n - G n)‖ := by
          rw [Finset.sum_sub_distrib]
          simpa only [add_sub_cancel] using
            norm_add_le (∑ n ∈ I.indices, G n) ((∑ n ∈ I.indices, F n) - ∑ n ∈ I.indices, G n)
        _ ≤ _ := add_le_add (le_ciSup (hrow I) (ULift.up y))
          ((norm_sum_le _ _).trans (Finset.sum_le_sum herror))
    · refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)).trans
        (le_add_of_nonneg_left (hsup I))
      have hnsmall : (n : ℝ) ≤ 2 * δ * X := by
        have hsplit := Nat.add_sub_of_le (hlow n hn)
        have hre : (I.lower : ℝ) + (↑(n - I.lower : ℕ) : ℝ) = n := by exact_mod_cast hsplit
        linarith [hoff n hn, happ.1]
      have hncut : n ≤ ⌊2 * δ * X⌋₊ := (Nat.le_floor_iff (by positivity)).mpr hnsmall
      rw [show F n = _ from rfl, norm_mul, twist_eq_phase, norm_phase, mul_one]
      exact (hweighted n (hnpos n hn)).trans (by simp [err, hncut, hη.le])
  have hsum :
      ‖∑ n ∈ LocalUniformity.initialSegment N, F n‖ ≤
        (∑ I ∈ P.intervals, ⨆ y, row I y) + (2 * δ + η) * X := by
    rw [← P.cover, Finset.sum_biUnion P.disjoint]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hblock).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_biUnion P.disjoint, P.cover]
    exact add_le_add_right (prefix_error_sum_le N hX'.le hδ.le hη.le hN) _
  have hsumrows : (∑ I ∈ P.intervals, ⨆ y, row I y) < η * (N : ℝ) :=
    (div_lt_iff₀ (by exact_mod_cast hNpos)).mp hpart
  rw [twistedPrefixNorm_eq b χ v X hX']
  change 1 / X * ‖∑ n ∈ LocalUniformity.initialSegment N, F n‖ < ε
  rw [one_div, ← div_eq_inv_mul]
  apply (div_lt_iff₀ hX').2
  have hηN := mul_le_mul_of_nonneg_left hN hη.le
  have hstrict : (2 * δ + η + η) * X < ε * X := by
    apply mul_lt_mul_of_pos_right _ hX'
    dsimp [δ, η]
    linarith
  linarith

end

end OrdinaryV89.MToT
