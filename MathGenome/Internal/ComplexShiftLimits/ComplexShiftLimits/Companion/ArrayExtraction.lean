import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.Companion.ArrayExtraction
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeFacts
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Companion.CubeWindows
import Mathlib.Topology.Sequences

open Filter
open scoped BigOperators Topology
open OrdinaryV89 (ArithmeticSequence OneBounded prefixIndices zeroExtend)

namespace ComplexShiftLimits.Companion.ArrayExtraction

open ArrayDataSpec
open ArrayExtractionSpec (translatedWeightAtStatement recenterCorrelationStatement
  commonSubsequenceStatement floorCutoffsStatement)

noncomputable section

abbrev translatedWeight := @ArrayExtractionSpec.translatedWeight

theorem translatedWeightAt : translatedWeightAtStatement := by
  intro d ψ a n
  have : NeZero (d : ℕ) := ⟨d.property.ne'⟩
  let r := (n : ZMod (d : ℕ))
  have hr : ((OrdinaryV89.AffineRecords.positiveRepresentative d r : ℕ) :
      ZMod (d : ℕ)) = r := by
    unfold OrdinaryV89.AffineRecords.positiveRepresentative
    split
    · rename_i hz
      have : r = 0 := (ZMod.val_eq_zero r).mp hz
      simp [this]
    · exact ZMod.natCast_zmod_val r
  unfold ArrayExtractionSpec.translatedWeight
  change weightAt ψ (((OrdinaryV89.AffineRecords.positiveRepresentative d r : ℕ) : ℤ) - a) =
    weightAt ψ (n - a)
  have he : (((OrdinaryV89.AffineRecords.positiveRepresentative d r : ℕ) : ℤ) - a :
      ℤ) ≡ n - a [ZMOD (d : ℤ)] := by
    apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
    push_cast
    rw [hr]
  unfold weightAt
  apply congrArg (fun t : Set.Icc (1 : ℕ) (d : ℕ) => (ψ t : ℂ))
  apply Subtype.ext
  exact congrArg (OrdinaryV89.AffineRecords.positiveRepresentative d)
    ((ZMod.intCast_eq_intCast_iff _ _ _).mpr he)

private theorem norm_zeroExtend_le {b : ArithmeticSequence} (hb : OneBounded b) (n : ℤ) :
    ‖zeroExtend b n‖ ≤ 1 := by
  unfold OrdinaryV89.zeroExtend LocalUniformity.zeroExtend
  split
  · exact hb _ (by omega)
  · simp

private def summand {k : ℕ} {d : ℕ+} (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) (n : ℤ) : ℂ :=
  weightAt ψ n * ∏ j, zeroExtend (v j) (n + h j)

private theorem norm_summand_le {k : ℕ} {d : ℕ+} (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j))
    (n : ℤ) : ‖summand ψ h v n‖ ≤ 1 := by
  rw [summand, norm_mul, norm_prod]
  calc
    _ ≤ 1 * (∏ j, ‖zeroExtend (v j) (n + h j)‖) :=
      mul_le_mul_of_nonneg_right (by unfold weightAt; exact (ψ _).property) (by positivity)
    _ ≤ 1 := by
      rw [one_mul]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_zeroExtend_le (hv j) _)

private theorem sum_prefix_translate_le (N : ℕ) (f : ℤ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (a : ℤ) :
    ‖(∑ n ∈ Finset.Icc 1 N, f (n : ℤ)) -
      ∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) - a)‖ ≤ 2 * (a.natAbs : ℝ) := by
  let S (b : ℤ) := ∑ n ∈ Finset.range N, f (b + (n : ℤ))
  have hstep (b : ℤ) : ‖S b - S (b + 1)‖ ≤ 2 := by
    have heq : S b - S (b + 1) = f b - f (b + N) := by
      have h := (Finset.sum_range_succ (fun n => f (b + (n : ℤ))) N).symm.trans
        (Finset.sum_range_succ' (fun n => f (b + (n : ℤ))) N)
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at h
      have hh : S b + f (b + N) = S (b + 1) + f b := by
        simpa only [S, add_right_comm b 1, ← add_assoc] using h
      linear_combination hh
    rw [heq]
    exact (norm_sub_le _ _).trans (by linarith [hf b, hf (b + N)])
  have hdist (b : ℤ) (j : ℕ) : ‖S b - S (b + j)‖ ≤ 2 * (j : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
      calc
        _ ≤ ‖S b - S (b + j)‖ + ‖S (b + j) - S (b + j + 1)‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ 2 * ((j : ℝ) + 1) := by linarith [hstep (b + j)]
  have hrewrite (b : ℤ) :
      (∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) + b)) = S (1 + b) := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, add_left_comm, add_comm]
  rw [show (∑ n ∈ Finset.Icc 1 N, f (n : ℤ)) = S 1 by simpa using hrewrite 0]
  rw [show (∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) - a)) = S (1 + -a) by
    simpa only [sub_eq_add_neg] using hrewrite (-a)]
  by_cases ha : 0 ≤ a
  · have he : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha
    have hb : 1 + -a + (a.natAbs : ℤ) = 1 := by omega
    simpa only [hb, norm_sub_rev] using hdist (1 + -a) a.natAbs
  · have he : (a.natAbs : ℤ) = -a := by omega
    simpa only [he] using hdist 1 a.natAbs

theorem recenterCorrelation : recenterCorrelationStatement := by
  intro k d N ψ h v i hv
  unfold weightedCorrelation
  rw [← sub_div, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  change ‖(∑ n ∈ Finset.Icc 1 N, summand ψ h v (n : ℤ)) -
      ∑ n ∈ Finset.Icc 1 N, _‖ ≤ _
  have hterm (n : ℕ) :
      weightAt (translatedWeight ψ (h i)) (n : ℤ) *
          ∏ j, zeroExtend (v j) ((n : ℤ) + (h j - h i)) =
        summand ψ h v ((n : ℤ) - h i) := by
    rw [translatedWeightAt, summand]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    ring
  simp_rw [hterm]
  exact sum_prefix_translate_le N _ (norm_summand_le ψ h v hv) _

/-- Recentering preserves distinctness and every condition on the original rows. -/
theorem recenterHypotheses {k : ℕ} {N : ℕ → ℕ} {h : Fin k → ℤ}
    {v : ℕ → Fin k → ArithmeticSequence} {α : Fin k → ShiftSpec.Phase}
    (H : TransferHypotheses N h v α) :
    let i := firstSite H.1
    (h i - h i = 0) ∧ TransferHypotheses N (fun j => h j - h i) v α := by
  refine ⟨sub_self _, H.1, ?_, H.2.2⟩
  intro j j' he
  apply H.2.1
  exact sub_left_injective he

private theorem norm_correlation_le {k : ℕ} {d : ℕ+} (N : ℕ) (ψ : PeriodicWeight d)
    (h : Fin k → ℤ) (v : Fin k → ArithmeticSequence) (hv : ∀ j, OneBounded (v j)) :
    ‖weightedCorrelation N ψ h v‖ ≤ 1 := by
  change ‖(∑ n ∈ Finset.Icc 1 N, summand ψ h v (n : ℤ)) / (N : ℂ)‖ ≤ 1
  by_cases hN : N = 0
  · simp [hN]
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hN)]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 N, (1 : ℝ) :=
      norm_sum_le_of_le _ (fun n _ => norm_summand_le ψ h v hv n)
    _ = 1 * (N : ℝ) := by simp [Nat.card_Icc]

private theorem window_mem_Icc {s : ℕ} (hs : 2 ≤ s) (m u : ℕ)
    {b : ArithmeticSequence} (hb : OneBounded b) :
    CubeWindowsSpec.aValue s m b u ∈ Set.Icc (0 : ℝ) 1 := by
  let f : ℤ → ℂ := fun i => zeroExtend b ((u : ℤ) + i)
  have h := CubeFacts.intervalBounds ⟨-1, (m : ℝ)⟩ f hs
    (fun n _ => norm_zeroExtend_le hb ((u : ℤ) + n))
  rw [CubeWindows.intervalGowers_translate] at h
  have hfloor : ⌊(-1 : ℝ)⌋ = -1 := by norm_num
  simpa [CubeWindowsSpec.aValue, CubeWindowsSpec.blockGowersValue, f, hfloor,
    show (-1 : ℝ) + (m : ℝ) = (m : ℝ) + (-1 : ℤ) by simp [add_comm]] using h

private theorem windowAverage_mem_Icc {s : ℕ} (hs : 2 ≤ s) (m B N : ℕ)
    {b : ArithmeticSequence} (hb : OneBounded b) :
    windowAverage s m B N b ∈ Set.Icc (0 : ℝ) 1 := by
  unfold windowAverage
  refine ⟨div_nonneg (Finset.sum_nonneg fun u _ => (window_mem_Icc hs m u hb).1)
    (Nat.cast_nonneg _), ?_⟩
  generalize 4 * B * N = M
  by_cases hM : M = 0
  · simp [hM]
  rw [div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hM)]
  calc
    _ ≤ ∑ _ ∈ Finset.Icc 1 M, (1 : ℝ) :=
      Finset.sum_le_sum fun u _ => (window_mem_Icc hs m u hb).2
    _ = 1 * (M : ℝ) := by simp [Nat.card_Icc]

theorem commonSubsequence : commonSubsequenceStatement := by
  intro k d N h v α ψ H hp
  let z (l : ℕ) := weightedCorrelation (N l) ψ h (v l)
  let w (l : ℕ) (p : ℕ × ℕ) := firstWindowAverage H.1 p.1 p.2 (N l) (v l)
  obtain ⟨ε, hε, hlim⟩ := exists_between hp
  have hf : ∃ᶠ l in atTop, ε < ‖z l‖ := by
    apply frequently_lt_of_lt_limsup _ hlim
    exact IsCoboundedUnder.of_frequently_ge (a := 0)
      (Frequently.of_forall fun _ => norm_nonneg _)
  obtain ⟨ρ, hρ, hlarge⟩ := extraction_of_frequently_atTop hf
  let K := Metric.closedBall (0 : ℂ) 1 ∩ {z : ℂ | ε ≤ ‖z‖}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let x (l : ℕ) : K × (ℕ × ℕ → Set.Icc (0 : ℝ) 1) :=
    (⟨z (ρ l), by
        refine ⟨?_, (hlarge l).le⟩
        simpa [Metric.mem_closedBall, dist_zero_right] using
          norm_correlation_le (N (ρ l)) ψ h (v (ρ l)) (H.2.2.2.2.1 (ρ l))⟩,
      fun p => ⟨w (ρ l) p, windowAverage_mem_Icc H.1 p.1 p.2 (N (ρ l))
        (H.2.2.2.2.1 (ρ l) _)⟩)
  obtain ⟨y, τ, hτ, hy⟩ := CompactSpace.tendsto_subseq x
  let φ := ρ ∘ τ
  let γ : ℂ := y.1.val
  have hγ : γ ≠ 0 := by
    have h := y.1.property.2
    change ε ≤ ‖γ‖ at h
    intro hz
    rw [hz, norm_zero] at h
    linarith
  have hφ : StrictMono φ := hρ.comp hτ
  have hz : Tendsto (fun l => z (φ l)) atTop (𝓝 γ) := by
    have hproj : Tendsto (fun t : K => (t : ℂ)) (𝓝 y.1) (𝓝 γ) :=
      continuous_subtype_val.continuousAt
    have hfst : Tendsto (fun l => (x (τ l)).1) atTop (𝓝 y.1) :=
      continuous_fst.continuousAt.tendsto.comp hy
    exact hproj.comp hfst
  refine ⟨φ, hφ, γ, fun m B => (y.2 (m,B)).val, hγ, hz, ?_, ?_⟩
  · let z' (l : ℕ) := weightedCorrelation (N l) (translatedWeight ψ (h (firstSite H.1)))
      (fun j => h j - h (firstSite H.1)) (v l)
    have hNat : Tendsto (fun l => (N (φ l) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (H.2.2.2.1.comp hφ.tendsto_atTop)
    have herr : Tendsto (fun l => z (φ l) - z' (φ l)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun l => ?_)
        ((tendsto_const_nhds (x := 2 * (Int.natAbs (h (firstSite H.1)) : ℝ))).div_atTop hNat)
      exact recenterCorrelation _ _ _ _ _ (H.2.2.2.2.1 (φ l))
    simpa [z', sub_sub_cancel] using hz.sub herr
  · intro m B _ _ _
    have hsnd : Tendsto (fun l => (x (τ l)).2) atTop (𝓝 y.2) :=
      continuous_snd.continuousAt.tendsto.comp hy
    have hval : Tendsto (fun t : Set.Icc (0 : ℝ) 1 => (t : ℝ))
        (𝓝 (y.2 (m, B))) (𝓝 (y.2 (m, B)).val) := continuous_subtype_val.continuousAt
    exact hval.comp (tendsto_pi_nhds.mp hsnd (m, B))

private theorem prefix_card (x : ℝ) : (prefixIndices x).card = ⌊x⌋₊ := by
  simp [prefixIndices, LocalUniformity.initialSegment, Nat.card_Icc]

private theorem prefix_mono : Monotone prefixIndices := by
  intro x y h n hn
  change n ∈ Finset.Icc 1 ⌊y⌋₊
  change n ∈ Finset.Icc 1 ⌊x⌋₊ at hn
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
    (Finset.mem_Icc.mp hn).2.trans (Nat.floor_mono h)⟩

private theorem positive_of_mem_prefix {x : ℝ} {n : ℕ} (hn : n ∈ prefixIndices x) : 0 < n :=
  (Finset.mem_Icc.mp hn).1

/-- The same endpoint estimate applies to real and complex prefix sums. -/
private theorem floor_prefix_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℕ → E) {C A x : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hx : 1 ≤ x)
    (hf : ∀ n, 0 < n → ‖f n‖ ≤ C) :
    ‖x⁻¹ • (∑ n ∈ prefixIndices (A * x), f n) -
      (⌊x⌋₊ : ℝ)⁻¹ • (∑ n ∈ prefixIndices (A * (⌊x⌋₊ : ℝ)), f n)‖ ≤
      (C * (2 * A + 1)) / x := by
  classical
  let y : ℝ := ⌊x⌋₊
  have hyx : y ≤ x := Nat.floor_le (by linarith)
  have hxy : x - y ≤ 1 := by have := Nat.lt_floor_add_one x; linarith
  have hy : 0 < y := by
    have hn : 1 ≤ ⌊x⌋₊ := (Nat.one_le_floor_iff x).mpr hx
    change 0 < (⌊x⌋₊ : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt hn)
  have hx' : 0 < x := by linarith
  let P := prefixIndices (A * x)
  let Q := prefixIndices (A * y)
  have hQP : Q ⊆ P := prefix_mono (mul_le_mul_of_nonneg_left hyx hA)
  have hQ : (Q.card : ℝ) ≤ A * y := by
    rw [show Q.card = ⌊A * y⌋₊ from prefix_card _]
    exact Nat.floor_le (mul_nonneg hA hy.le)
  have hP : (P.card : ℝ) ≤ A * x := by
    rw [show P.card = ⌊A * x⌋₊ from prefix_card _]
    exact Nat.floor_le (mul_nonneg hA hx'.le)
  have hQ' : A * y ≤ (Q.card : ℝ) + 1 := by
    rw [show Q.card = ⌊A * y⌋₊ from prefix_card _]
    exact (Nat.lt_floor_add_one _).le
  have hcard : ((P \ Q).card : ℝ) ≤ A + 1 := by
    have hc := congrArg (fun n : ℕ => (n : ℝ))
      (Finset.card_sdiff_add_card_eq_card hQP)
    push_cast at hc
    have hmul := mul_le_mul_of_nonneg_left hxy hA
    linarith
  let U := ∑ n ∈ P, f n
  let V := ∑ n ∈ Q, f n
  have hV : ‖V‖ ≤ C * (A * y) := calc
    _ ≤ ∑ _ ∈ Q, C := norm_sum_le_of_le _ (fun n hn => hf n (positive_of_mem_prefix hn))
    _ = (Q.card : ℝ) * C := by simp
    _ ≤ C * (A * y) := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right hQ hC
  have hUV : ‖U - V‖ ≤ C * (A + 1) := by
    have he : U - V = ∑ n ∈ P \ Q, f n := by
      change (∑ n ∈ P, f n) - (∑ n ∈ Q, f n) = _
      rw [← Finset.sum_sdiff hQP (f := f), add_sub_cancel_right]
    rw [he]
    calc
      _ ≤ ∑ _ ∈ P \ Q, C :=
        norm_sum_le_of_le _ (fun n hn => hf n (positive_of_mem_prefix (Finset.mem_sdiff.mp hn).1))
      _ = ((P \ Q).card : ℝ) * C := by simp
      _ ≤ C * (A + 1) := by rw [mul_comm C]; exact mul_le_mul_of_nonneg_right hcard hC
  have hnorm : ‖x⁻¹ - y⁻¹‖ = (x - y) / (x * y) := by
    rw [inv_sub_inv hx'.ne' hy.ne', Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos hx' hy), abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
  change ‖x⁻¹ • U - y⁻¹ • V‖ ≤ _
  rw [show x⁻¹ • U - y⁻¹ • V = x⁻¹ • (U - V) + (x⁻¹ - y⁻¹) • V by
    simp only [smul_sub, sub_smul]; abel]
  calc
    _ ≤ ‖x⁻¹ • (U - V)‖ + ‖(x⁻¹ - y⁻¹) • V‖ := norm_add_le _ _
    _ ≤ x⁻¹ * (C * (A + 1)) + ((x - y) / (x * y)) * (C * (A * y)) := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx'), hnorm]
      exact add_le_add (mul_le_mul_of_nonneg_left hUV (by positivity))
        (mul_le_mul_of_nonneg_left hV (div_nonneg (sub_nonneg.mpr hyx) (by positivity)))
    _ ≤ x⁻¹ * (C * (A + 1)) + (1 / (x * y)) * (C * (A * y)) := by
      gcongr
    _ = _ := by field_simp; ring

private theorem tendsto_floor_prefix_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (f : ℕ → ℕ → E) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hf : ∀ l n, 0 < n → ‖f l n‖ ≤ C) :
    Tendsto (fun l =>
      (X l)⁻¹ • (∑ n ∈ prefixIndices (A * X l), f l n) -
      (⌊X l⌋₊ : ℝ)⁻¹ • (∑ n ∈ prefixIndices (A * (⌊X l⌋₊ : ℝ)), f l n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C * (2 * A + 1))).div_atTop hX)
  filter_upwards [hX.eventually_ge_atTop 1] with l hl
  exact floor_prefix_bound (f l) hC hA hl (hf l)

theorem floorCutoffs : floorCutoffsStatement := by
  intro k d X ψ h v α hX hv
  dsimp only
  refine ⟨tendsto_nat_floor_atTop.comp hX, ?_, ?_, ?_⟩
  · have hf := tendsto_floor_prefix_sub hX (fun l n => summand ψ h (v l) n)
      (C := 1) (A := 1) zero_le_one zero_le_one
      (fun l n _ => norm_summand_le ψ h (v l) (hv l) n)
    simpa [summand, weightedCorrelation, prefixIndices, LocalUniformity.initialSegment,
      Complex.real_smul, div_eq_mul_inv, mul_comm] using hf
  · intro hk m B _ _
    let A : ℝ := 4 * (B : ℝ)
    have hA : 0 ≤ A := by positivity
    have hf := tendsto_floor_prefix_sub hX (fun l => CubeWindowsSpec.aValue k m (v l (firstSite hk)))
      (C := 1) (A := A) zero_le_one hA (fun l n _ => by
        have hr := window_mem_Icc hk m n (hv l (firstSite hk))
        rw [Real.norm_eq_abs, abs_of_nonneg hr.1]
        exact hr.2)
    have hg := hf.const_mul A⁻¹
    have hcast (l : ℕ) : A * (⌊X l⌋₊ : ℝ) = ((4 * B * ⌊X l⌋₊ : ℕ) : ℝ) := by
      simp [A]
    convert hg using 1
    · ext l
      rw [mul_sub]
      unfold firstWindowAverage windowAverage
      rw [show prefixIndices (A * (⌊X l⌋₊ : ℝ)) = Finset.Icc 1 (4 * B * ⌊X l⌋₊) by
        rw [hcast l]
        simp only [prefixIndices, LocalUniformity.initialSegment, Nat.floor_natCast]]
      rw [← hcast]
      simp only [A, smul_eq_mul, div_eq_mul_inv, mul_inv_rev]
      ring
    · simp
  · intro j c A hA
    have hf := tendsto_floor_prefix_sub hX
      (fun l n => ‖v l j ((c : ℕ) * n) - (α j (c : ℕ) : ℂ) * v l j n‖)
      (C := 2) (A := A) (by norm_num) hA.le (fun l n hn => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        refine (norm_sub_le _ _).trans ?_
        rw [norm_mul, Circle.norm_coe, one_mul]
        linarith [hv l j n hn, hv l j ((c : ℕ) * n) (Nat.mul_pos c.property hn)])
    simpa [dilationError, smul_eq_mul, div_eq_mul_inv, mul_comm] using hf

end
end ComplexShiftLimits.Companion.ArrayExtraction
