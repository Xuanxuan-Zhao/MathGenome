import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ReduceZ
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Rows
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFirstPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSecondPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZFixed
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZPoisson
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZRadial
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
import Mathlib.Data.Nat.Log
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ReduceZ

open Set RowsSpec FixedSpec ReduceZSpec SecondPoissonSpec
open scoped BigOperators ContDiff Topology

noncomputable section
open Classical

open private elementsInDisk elementsInDisk_finite disk_card idealFinset idealFinset_linear_bound from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCount
open private good_of_le good_prime_six sextic_pow_six from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZCoeff

noncomputable def shorterSupremum : shorterSupremumType :=
  @shorterSupremumValue

private lemma idealNorm_ge_one (n : NonzeroIdeal) : (1 : ℝ) ≤ idealNorm n := by
  exact_mod_cast ZCount.ideal_norm_pos n

private lemma bound_zero {m : ℕ} {W : ℝ → ℂ} {B : ℝ}
    (h : HasCjBound m univ W B) (x : ℝ) : ‖W x‖ ≤ B := by
  simpa only [norm_iteratedFDeriv_zero] using (h x (mem_univ x)).2 0 (Nat.zero_le _)

private lemma energy_nonneg {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ)
    (v H X F : ℝ) (hX : 0 ≤ X) (hF : 0 ≤ F) :
    0 ≤ energyValue S ξ W v H X F := by
  apply mul_nonneg (inv_nonneg.mpr (mul_nonneg hX hF))
  exact finsum_nonneg (fun _ => finsum_nonneg (fun _ => sq_nonneg _))

lemma shorterSupremum_nonneg {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (m : ℕ) (H L F totalScale : ℝ) :
    0 ≤ shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale := by
  apply Real.sSup_nonneg
  rintro a ⟨ξ, W, H', X', F', hp, -, -, rfl⟩
  have hx : 0 ≤ X' := zero_le_one.trans hp.2.1
  have hf : 0 ≤ F' := zero_le_one.trans hp.2.2.1
  exact div_nonneg (energy_nonneg S ξ W _ _ _ _ hx hf) (mul_nonneg hx hf)

private lemma norm_sextic_le_one {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {n : NonzeroIdeal} (hn : CoeffSpec.Good moduli S n) (a : Integer) :
    ‖sexticSymbol n a‖ ≤ 1 := by
  by_cases ha : IsUnit (Ideal.Quotient.mk n.val a)
  · exact (Complex.norm_eq_one_of_pow_eq_one (sextic_pow_six hn a ha) (by decide)).le
  · have hz : sexticSymbol n a = 0 :=
      (Symbols.symbol_nonunit 6 n 1 a (Or.inr (Or.inr rfl))
        (fun P hP hle => good_prime_six (good_of_le hn hle) hP)).mpr ha
    simp [hz]

private lemma rows_finite (H : ℝ) (hH : 0 ≤ H) : (rowIndices H).Finite := by
  apply (elementsInDisk_finite (Real.sqrt H)).subset
  intro k hk
  exact Real.le_sqrt_of_sq_le hk.2

private lemma norm_rowSum_le_bound {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hS : ValidExclusions moduli S)
    (hM : AdmissibleModulus moduli S M) (ξ : Character M hm)
    (W : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hW : ∀ z, ‖W z‖ ≤ B) (v X : ℝ) (f : NonzeroIdeal) (k : Integer) :
    ‖rowSum S ξ W v X (fun _ => True) f k‖ ≤ (Nat.card (idealsUpTo (v * X)) : ℝ) * B := by
  letI : Finite (PrimaryResidues M hm) := (ZFixed.representatives moduli S M hm hS hM).1
  letI := (ZCount.ideals_up_to_finite (v * X)).fintype
  letI : Fintype (columnIndices S (v * X) (fun _ => True)) :=
    ((ZCount.ideals_up_to_finite (v * X)).subset (fun _ h => h.2.1)).fintype
  unfold rowSum
  rw [finsum_eq_sum_of_fintype]
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (g := fun _ => B) fun n _ => ?_).trans ?_
  · have hgood : CoeffSpec.Good moduli S n.val := ⟨hS, n.property.1.1⟩
    rw [norm_mul, norm_mul, norm_mul, ZCoeff.a_norm moduli S _ hgood n.property.1.2]
    have hξ : ‖fixedValue ξ n.val‖ = 1 := AddChar.norm_apply _ _
    simp only [hξ, one_mul]
    exact (mul_le_mul_of_nonneg_left (hW _) (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (norm_sextic_le_one hgood _) hB).trans_eq (one_mul B))
  · have hc := Fintype.card_le_of_injective
      (f := Set.inclusion (show columnIndices S (v * X) (fun _ => True) ⊆ idealsUpTo (v * X)
        from fun _ h => h.2.1)) (Set.inclusion_injective _)
    have hcard : (Fintype.card (columnIndices S (v * X) (fun _ => True)) : ℝ) ≤
        Fintype.card (idealsUpTo (v * X)) := by exact_mod_cast hc
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] using
      mul_le_mul_of_nonneg_right hcard hB

private lemma norm_rowSum_le {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3} (hS : ValidExclusions moduli S)
    (hM : AdmissibleModulus moduli S M) (ξ : Character M hm)
    (W : ℝ → ℂ) (hW : ∀ z, ‖W z‖ ≤ 1) (v X : ℝ) (f : NonzeroIdeal) (k : Integer) :
    ‖rowSum S ξ W v X (fun _ => True) f k‖ ≤ (Nat.card (idealsUpTo (v * X)) : ℝ) := by
  simpa only [mul_one] using norm_rowSum_le_bound hS hM ξ W 1 zero_le_one hW v X f k



private lemma ideal_count_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      (Nat.card (idealsUpTo Y) : ℝ) ≤ C * Y := by
  obtain ⟨C, hC, hc⟩ := idealFinset_linear_bound
  refine ⟨C, hC, fun Y hY => ?_⟩
  have hcard : (idealFinset Y).card = Nat.card (idealsUpTo Y) := by
    letI := (ZCount.ideals_up_to_finite Y).fintype
    rw [Nat.card_eq_fintype_card]
    exact Set.Finite.card_toFinset (ZCount.ideals_up_to_finite Y)
  simpa only [hcard] using hc Y hY

private lemma card_set_le {α : Type} {a b : Set α} (hb : b.Finite) (h : a ⊆ b) :
    (Nat.card a : ℝ) ≤ Nat.card b := by
  letI : Finite b := hb.to_subtype
  exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)

/-- Counting rows and columns gives the transfer's elementary bound when
(HL) is already at most the total scale. -/
theorem transfer_of_counting (I : CompactRatios) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
      {M : NonzeroIdeal} {hm : M.val ≤ principal 3},
      ValidExclusions moduli S → AdmissibleModulus moduli S M →
      ∀ (ξ : Character M hm) (W : ℝ → ℂ) (B H L F totalScale : ℝ),
      0 ≤ B → (∀ z, ‖W z‖ ≤ B) → 1 ≤ H → 1 ≤ L → 1 ≤ F → H * L ≤ totalScale →
      energyValue S ξ W I.upper H L F ≤ C * totalScale * B ^ 2 := by
  obtain ⟨C, hC, hcount⟩ := ideal_count_linear
  let V := max 1 I.upper
  have hV : 1 ≤ V := le_max_left _ _
  let K := 2 * C * (6 * C + 1) * (C * V) ^ 2
  refine ⟨K, by positivity, ?_⟩
  intro moduli S M hm hS hM ξ W B H L F totalScale hB hW hH hL hF hHT
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hFp : 0 < F := zero_lt_one.trans_le hF
  letI := (rows_finite H hHp.le).fintype
  have hfSub : outerIndices S F ⊆ idealsUpTo (2 * F) :=
    fun _ h => h.2.2.le
  letI := ((ZCount.ideals_up_to_finite (2 * F)).subset hfSub).fintype
  have hcols : (Nat.card (idealsUpTo (I.upper * L)) : ℝ) ≤ C * V * L := by
    have hsub : idealsUpTo (I.upper * L) ⊆ idealsUpTo (V * L) :=
      fun _ h => h.trans (mul_le_mul_of_nonneg_right (le_max_right 1 I.upper) hLp.le)
    exact (card_set_le (ZCount.ideals_up_to_finite (V * L)) hsub).trans
      ((hcount _ (one_le_mul_of_one_le_of_one_le hV hL)).trans_eq (mul_assoc _ _ _).symm)
  have htwists : (Nat.card (outerIndices S F) : ℝ) ≤ 2 * C * F :=
    (card_set_le (ZCount.ideals_up_to_finite (2 * F)) hfSub).trans
      ((hcount _ (by linarith)).trans_eq (by ring))
  have hrows : (Nat.card (rowIndices H) : ℝ) ≤ (6 * C + 1) * H := by
    have hsub : rowIndices H ⊆ elementsInDisk (Real.sqrt H) :=
      fun _ h => Real.le_sqrt_of_sq_le h.2
    have hr := card_set_le (elementsInDisk_finite (Real.sqrt H)) hsub
    rw [disk_card H hHp.le] at hr
    push_cast at hr
    exact hr.trans (by nlinarith [hcount H hH])
  have hrow (f : NonzeroIdeal) (k : Integer) :
      ‖rowSum S ξ W I.upper L (fun _ => True) f k‖ ≤ C * V * L * B :=
    (norm_rowSum_le_bound hS hM ξ W B hB hW I.upper L f k).trans
      (mul_le_mul_of_nonneg_right hcols hB)
  have hs :
      (∑ᶠ f : outerIndices S F, ∑ᶠ k : rowIndices H,
        ‖rowSum S ξ W I.upper L (fun _ => True) f.val k.val‖ ^ 2) ≤
      (2 * C * F) * ((6 * C + 1) * H) * (C * V * L * B) ^ 2 := by
    simp only [finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ _f : outerIndices S F, ∑ _k : rowIndices H, (C * V * L * B) ^ 2 := by
        exact Finset.sum_le_sum fun f _ => Finset.sum_le_sum fun k _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hrow f.val k.val) 2
      _ = (Nat.card (outerIndices S F) : ℝ) * Nat.card (rowIndices H) *
          (C * V * L * B) ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
        ring
      _ ≤ _ := by gcongr
  change (L * F)⁻¹ * _ ≤ _
  apply (mul_le_mul_of_nonneg_left hs (by positivity)).trans
  calc
    _ = K * (H * L) * B ^ 2 := by dsimp [K]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHT (by positivity)) (sq_nonneg _)

private lemma majorant_summable (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ H : ℝ)
    (hΦ : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ) (hH : 0 < H) :
    Summable (fun k : Integer => Φ (qElement k / H)) := by
  let r := (Real.sqrt H)⁻¹
  have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr hH)
  have hs := (Poisson.dilatedClass 1 one_ne_zero f 0 r hr).1
  have he (k : Integer) : normSquared (r • (0 + 1 * embedding k)) = qElement k / H := by
    simp only [zero_add, one_mul, normSquared, norm_smul, Real.norm_of_nonneg hr.le,
      mul_pow, PairSpec.integralNorm, div_eq_mul_inv]
    dsimp only [r]
    rw [inv_pow, Real.sq_sqrt hH.le, mul_comm]
  convert hs using 1
  funext k
  rw [hΦ.2.2.2.2.1, he, Complex.norm_real, Real.norm_of_nonneg]
  exact hΦ.2.2.1 _ (div_nonneg (sq_nonneg _) hH.le)

/-- The first Poisson majorant dominates the sharp energy. This step also
establishes absolute convergence of its smoothed row sum. -/
theorem energy_le_smoothed
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (ξ : Character M hm) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ : ℝ)
    (hΦ : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ)
    (W : ℝ → ℂ) (B v H L F : ℝ) (hB : 0 ≤ B) (hW : ∀ z, ‖W z‖ ≤ B)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) :
    energyValue S ξ W v H L F ≤
      (L * F)⁻¹ * ∑ᶠ d : outerIndices S F, ∑' k : Integer,
        Φ (qElement k / H) * ‖rowSum S ξ W v L (fun _ => True) d.val k‖ ^ 2 := by
  have hΦ₀ (k : Integer) : 0 ≤ Φ (qElement k / H) :=
    hΦ.2.2.1 _ (div_nonneg (sq_nonneg _) hH.le)
  have hΦ₁ (k : rowIndices H) : 1 ≤ Φ (qElement k.val / H) :=
    hΦ.2.2.2.1 _ ⟨div_nonneg (sq_nonneg _) hH.le, (div_le_one hH).mpr k.property.2⟩
  let K := (Nat.card (idealsUpTo (v * L)) : ℝ) * B
  have hs (d : NonzeroIdeal) :
      Summable (fun k : Integer =>
        Φ (qElement k / H) * ‖rowSum S ξ W v L (fun _ => True) d k‖ ^ 2) := by
    apply Summable.of_nonneg_of_le _ _ ((majorant_summable Φ f CΦ H hΦ hH).mul_right (K ^ 2))
    · exact fun k => mul_nonneg (hΦ₀ k) (sq_nonneg _)
    · intro k
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (norm_rowSum_le_bound hS hM ξ W B hB hW v L d k) 2) (hΦ₀ k)
  letI : Fintype (outerIndices S F) :=
    ((ZCount.ideals_up_to_finite (2 * F)).subset (fun _ h => h.2.2.le)).fintype
  change (L * F)⁻¹ * _ ≤ _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [finsum_eq_sum_of_fintype (α := outerIndices S F)]
  apply Finset.sum_le_sum
  intro d _
  let Q := rowIndices H
  let hQ : Q.Finite := rows_finite H hH.le
  let s := hQ.toFinset
  let w (k : Integer) := ‖rowSum S ξ W v L (fun _ => True) d.val k‖ ^ 2
  change (∑ᶠ k : Q, w k.val) ≤ ∑' k : Integer, Φ (qElement k / H) * w k
  rw [finsum_set_coe_eq_finsum_mem (f := w), finsum_mem_eq_finite_toFinset_sum w hQ]
  calc
    _ ≤ ∑ k ∈ s, Φ (qElement k / H) * w k := by
      apply Finset.sum_le_sum
      intro k hk
      have h := hΦ₁ ⟨k, hQ.mem_toFinset.mp hk⟩
      exact le_mul_of_one_le_left (sq_nonneg _) h
    _ ≤ _ := (hs d.val).sum_le_tsum s (fun k _ => mul_nonneg (hΦ₀ k) (sq_nonneg _))

lemma shorterEnergies_bddAbove
    {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (I : CompactRatios) (m : ℕ) (H L F totalScale : ℝ)
    (hH : 0 ≤ H) (hL : 1 ≤ L) (hF : 1 ≤ F) (hT : 1 ≤ totalScale) :
    BddAbove (shorterEnergies (M := M) (hm := hm) I S m H L F totalScale) := by
  let v := (shorterWindow I).upper
  let Y := H * L / (totalScale * F)
  have hv : 0 ≤ v := (shorterWindow I).lower_pos.le.trans (shorterWindow I).lower_le_upper
  have hY : 0 ≤ Y :=
    div_nonneg (mul_nonneg hH (zero_le_one.trans hL))
      (mul_nonneg (zero_le_one.trans hT) (zero_le_one.trans hF))
  letI : Finite (rowIndices Y) := (rows_finite Y hY).to_subtype
  letI : Finite (idealsUpTo (2 * L)) := (ZCount.ideals_up_to_finite (2 * L)).to_subtype
  letI : Finite (idealsUpTo (v * L)) := (ZCount.ideals_up_to_finite (v * L)).to_subtype
  refine ⟨(Nat.card (idealsUpTo (2 * L)) : ℝ) * Nat.card (rowIndices Y) *
    (Nat.card (idealsUpTo (v * L)) : ℝ) ^ 2, ?_⟩
  rintro _ ⟨ξ, W, H', X', F', hp, -, hW, rfl⟩
  rcases hp with ⟨hH', hX', hF', hrow, hprod, _⟩
  have hxl : X' ≤ L := (le_mul_of_one_le_right (zero_le_one.trans hX') hF').trans hprod
  have hfl : F' ≤ L := (le_mul_of_one_le_left (zero_le_one.trans hF') hX').trans hprod
  have hout : outerIndices S F' ⊆ idealsUpTo (2 * L) :=
    fun f hf => hf.2.2.le.trans (mul_le_mul_of_nonneg_left hfl (by norm_num))
  have hrows : rowIndices H' ⊆ rowIndices Y :=
    fun k hk => ⟨hk.1, hk.2.trans hrow⟩
  letI := ((ZCount.ideals_up_to_finite (2 * L)).subset hout).fintype
  letI := ((rows_finite Y hY).subset hrows).fintype
  have hcard {α : Type} {a b : Set α} [Finite b] (h : a ⊆ b) :
      (Nat.card a : ℝ) ≤ Nat.card b := by
    exact_mod_cast Nat.card_le_card_of_injective (Set.inclusion h) (Set.inclusion_injective h)
  have hcol : (Nat.card (idealsUpTo (v * X')) : ℝ) ≤ Nat.card (idealsUpTo (v * L)) :=
    hcard (fun n hn => hn.trans (mul_le_mul_of_nonneg_left hxl hv))
  have hsum :
      (∑ᶠ f : outerIndices S F', ∑ᶠ k : rowIndices H',
        ‖rowSum S ξ W v X' (fun _ => True) f.val k.val‖ ^ 2) ≤
          (Nat.card (idealsUpTo (2 * L)) : ℝ) * Nat.card (rowIndices Y) *
            (Nat.card (idealsUpTo (v * L)) : ℝ) ^ 2 := by
    rw [finsum_eq_sum_of_fintype]
    calc
      _ ≤ ∑ _f : outerIndices S F', (Nat.card (rowIndices Y) : ℝ) *
            (Nat.card (idealsUpTo (v * L)) : ℝ) ^ 2 := by
        apply Finset.sum_le_sum
        intro f _
        rw [finsum_eq_sum_of_fintype]
        calc
          _ ≤ ∑ _k : rowIndices H', (Nat.card (idealsUpTo (v * L)) : ℝ) ^ 2 := by
            apply Finset.sum_le_sum
            intro k _
            exact pow_le_pow_left₀ (norm_nonneg _)
              ((norm_rowSum_le hS hM ξ W (bound_zero hW) v X' f.val k.val).trans hcol) 2
          _ ≤ _ := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
            exact mul_le_mul_of_nonneg_right (hcard hrows) (sq_nonneg _)
      _ ≤ _ := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hcard hout) (by positivity)
  have hprod' : 1 ≤ X' * F' := one_le_mul_of_one_le_of_one_le hX' hF'
  have hnonneg : 0 ≤ X' * F' := zero_le_one.trans hprod'
  have hinv : (X' * F')⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hprod'
  change ((X' * F')⁻¹ * _) / (X' * F') ≤ _
  rw [div_le_iff₀ (zero_lt_one.trans_le hprod')]
  exact (mul_le_mul hinv hsum (finsum_nonneg (fun _ => finsum_nonneg (fun _ => sq_nonneg _)))
    (by positivity)).trans (by rw [one_mul]; exact le_mul_of_one_le_right (by positivity) hprod')


private lemma qElement_ge_one {k : Integer} (hk : 0 < qElement k) :
    1 ≤ qElement k := by
  have he := (embedding_norm k).1
  change 0 < normSquared (embedding k) at hk
  change 1 ≤ normSquared (embedding k)
  rw [he] at hk ⊢
  exact_mod_cast (show (1 : ℤ) ≤ QuadraticAlgebra.norm k by exact_mod_cast hk)

private lemma frequency_le {H L F totalScale : ℝ} (hr : NonzeroIdeal)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hF : 0 < F) (hT : 0 < totalScale) :
    H * L / (totalScale * F * q hr ^ 2) ≤ H * L / (totalScale * F) := by
  apply div_le_div_of_nonneg_left (mul_nonneg hH hL) (mul_pos hT hF)
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (idealNorm_ge_one hr))

/-- The bounded fiber statement makes the entire transformed row domain finite. -/
lemma transformedRows_finite (hFiber : fiberBoundStatement)
    (S : Set (Ideal Integer)) (v H L F totalScale : ℝ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hF : 0 < F) (hT : 0 < totalScale) :
    (transformedRows S v H L F totalScale).Finite := by
  let V := 2 * v * L
  let Y := H * L / (totalScale * F)
  let key (a : RowData × NonzeroIdeal × NonzeroIdeal) := (a.2.1, a.2.2, a.1.frequency)
  apply Set.Finite.of_finite_fibers key
  · refine ((ZCount.ideals_up_to_finite V).prod
      ((ZCount.ideals_up_to_finite V).prod (rows_finite Y (by dsimp [Y]; positivity)))).subset ?_
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨?_, ?_, ha.2.2.1, ha.2.2.2.trans (frequency_le a.2.1 hH hL hF hT)⟩
    · exact (le_mul_of_one_le_right (by positivity) (idealNorm_ge_one a.2.2)).trans ha.2.1
    · exact (le_mul_of_one_le_left (by positivity) (idealNorm_ge_one a.2.1)).trans ha.2.1
  · intro b _
    apply ((hFiber S v L b.1 b.2.1 b.2.2).1.image
      (fun a => (a, b.1, b.2.1))).subset
    rintro a ⟨ha, hb⟩
    have he : key a = b := hb
    refine ⟨a.1, ?_, ?_⟩
    · rw [← he]
      exact ha.1
    · rw [← he]

private def transformedRowTerm {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (v cI H L F totalScale : ℝ)
    (ξ : Character M hm) (a : transformedRows S v H L F totalScale) : ℂ :=
  let r := a.val.2.1
  let f' := a.val.2.2
  let k := a.val.1.frequency
  let X₀ := L / (q r * q f')
  let cols := columnIndices S (2 * v * X₀) (fun _ => True)
  ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
    multiplier ξ r f' k n₁.val * star (multiplier ξ r f' k n₂.val) *
      kernel f U cI totalScale F H L r k (q n₁.val / X₀) (q n₂.val / X₀)

/-- Taking norms after the column sums leaves bounded weights and a positive
prefactor. This form is suitable for the subsequent separation estimate. -/
lemma quadratic_le_diagonal_add_row_norms
    (hdecomp : decompositionStatement) (hfiber : fiberBoundStatement)
    (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ)
    (hf : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ)
    (hcI : max 1 (4 * CΦ * I.upper ^ 2) ≤ cI)
    (H L F totalScale : ℝ) (hH : 1 ≤ H) (hL : 1 ≤ L) (hF : 1 ≤ F)
    (hHT : H ≤ totalScale) (hLF : L * F ≤ totalScale)
    (ξ₁ : Character M hm) (U : ℝ → ℂ) (hc : ContDiff ℝ ∞ U)
    (hs : Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper)) :
    FirstPoissonSpec.quadraticFormValue S ξ₁ Φ U I.upper cI totalScale H L F ≤
      |diagonal S f U I.upper cI totalScale H L F| +
      ∑ᶠ a : transformedRows S I.upper H L F totalScale, ∑ᶠ ξ : Character M hm,
        (cI * totalScale * q a.val.2.1 / L ^ 2) *
          ‖transformedRowTerm S f U I.upper cI H L F totalScale ξ a‖ := by
  obtain ⟨weight, hw, he⟩ := hdecomp I moduli S M hm hS hM Φ f CΦ cI hf hcI
    H L F totalScale hH hL hF hHT hLF ξ₁
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hTp : 0 < totalScale := hHp.trans_le hHT
  have hcIp : 0 < cI := zero_lt_one.trans_le ((le_max_left _ _).trans hcI)
  let rows := transformedRows S I.upper H L F totalScale
  letI : Fintype rows := (transformedRows_finite hfiber S I.upper H L F totalScale
    hHp.le hLp.le hFp hTp).fintype
  letI : Finite (Additive (PrimaryResidues M hm)) := (ZFixed.representatives moduli S M hm hS hM).1
  letI : Fintype (Character M hm) := AddChar.instFintype (Additive (PrimaryResidues M hm)) ℂ
  rw [he U hc hs]
  apply add_le_add (le_abs_self _)
  change (∑ᶠ a : rows, ∑ᶠ ξ : Character M hm,
    ((cI * totalScale * q a.val.2.1 / L ^ 2 : ℝ) : ℂ) * weight a ξ *
      transformedRowTerm S f U I.upper cI H L F totalScale ξ a).re ≤
    ∑ᶠ a : rows, ∑ᶠ ξ : Character M hm, _ * _
  simp only [finsum_eq_sum_of_fintype, Complex.re_sum]
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro ξ _
  apply (Complex.re_le_norm _).trans
  have hp : 0 ≤ cI * totalScale * q a.val.2.1 / L ^ 2 := by positivity
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp]
  gcongr
  simpa using mul_le_mul_of_nonneg_left (hw a ξ) hp

lemma transformedRows_isEmpty_of_short {S : Set (Ideal Integer)} {v H L F totalScale : ℝ}
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hF : 0 < F) (hT : 0 < totalScale)
    (hshort : H * L / (totalScale * F) < 1) :
    IsEmpty (transformedRows S v H L F totalScale) := by
  refine ⟨fun a => ?_⟩
  have ha := a.property.2.2
  exact (not_lt_of_ge (qElement_ge_one ha.1))
    (ha.2.trans_lt ((frequency_le a.val.2.1 hH hL hF hT).trans_lt hshort))

/-- If the shorter row range has no positive integral norm, the entire
quadratic form is controlled by the diagonal estimate. -/
lemma quadratic_bound_short
    (hdiag : diagonalBoundStatement) (hdecomp : decompositionStatement)
    (hfiber : fiberBoundStatement)
    (I : CompactRatios) (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
    (M : NonzeroIdeal) (hm : M.val ≤ principal 3)
    (hS : ValidExclusions moduli S) (hM : AdmissibleModulus moduli S M)
    (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI C₀ : ℝ)
    (hf : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ)
    (hcI : max 1 (4 * CΦ * I.upper ^ 2) ≤ cI)
    (hC₀ : 1 ≤ C₀) (m : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ (D H L F totalScale : ℝ), 2 ≤ D → 1 ≤ H → 1 ≤ L → 1 ≤ F →
        H ≤ totalScale → L * F ≤ totalScale → totalScale ≤ D ^ C₀ →
        H * L / (totalScale * F) < 1 →
      ∀ (ξ : Character M hm) (U : ℝ → ℂ) (B : ℝ),
        ContDiff ℝ ∞ U → Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound (2 * m + 4) univ U B →
        FirstPoissonSpec.quadraticFormValue S ξ Φ U I.upper cI totalScale H L F ≤
          K * D ^ ε * totalScale *
            (1 + shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale) * B ^ 2 := by
  obtain ⟨K, hK, hb⟩ := hdiag I S f cI C₀ ((le_max_left _ _).trans hcI) hC₀ ε hε
  refine ⟨K, hK, ?_⟩
  intro D H L F totalScale hD hH hL hF hHT hLF hTD hshort ξ U B hc hs hB hU
  haveI := transformedRows_isEmpty_of_short (S := S) (v := I.upper)
    (zero_le_one.trans hH) (zero_le_one.trans hL) (zero_lt_one.trans_le hF)
    (zero_lt_one.trans_le (hH.trans hHT)) hshort
  have hmain := quadratic_le_diagonal_add_row_norms hdecomp hfiber I moduli S M hm hS hM
    Φ f CΦ cI hf hcI H L F totalScale hH hL hF hHT hLF ξ U hc hs
  rw [finsum_of_isEmpty, add_zero] at hmain
  apply hmain.trans ((hb D H L F totalScale hD hH hL hF hHT hLF hTD U B hB
    (bound_zero hU)).trans ?_)
  have hT : 0 ≤ totalScale := zero_le_one.trans (hH.trans hHT)
  calc
    _ = (K * D ^ ε * totalScale) * 1 * B ^ 2 := by rw [mul_one]
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (shorterSupremum_nonneg I S m H L F totalScale)

lemma band_scales {H L F totalScale R F' qr qf qk : ℝ}
    (hH : 0 < H) (hL : 0 < L) (hF : 1 ≤ F) (hT : 0 < totalScale)
    (hHT : H ≤ totalScale) (hR : 1 ≤ R) (hF' : 1 ≤ F')
    (hr : InDyadicBand R qr) (hf : InDyadicBand F' qf)
    (hk : 1 ≤ qk) (hcut : qk ≤ H * L / (totalScale * F * qr ^ 2)) :
    let X' := L / (R * F')
    let H' := H * L / (totalScale * F * R ^ 2)
    let X₀ := L / (qr * qf)
    0 < X' ∧ 1 ≤ H' ∧ H' ≤ H * L / (totalScale * F) ∧
      X' * F' = L / R ∧ X' * F' ≤ L ∧
      H' / (X' * F') = H / (totalScale * F * R) ∧
      H' / (X' * F') ≤ H / totalScale ∧ H' ≤ X' * F' ∧
      1 ≤ X' / X₀ ∧ X' / X₀ < 4 := by
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hF'p : 0 < F' := zero_lt_one.trans_le hF'
  have hrp : 0 < qr := hRp.trans_le hr.1
  have hfp : 0 < qf := hF'p.trans_le hf.1
  have hX : 0 < L / (R * F') := by positivity
  have hnorm : L / (R * F') * F' = L / R := by field_simp
  have hrati : (H * L / (totalScale * F * R ^ 2)) / (L / R) =
      H / (totalScale * F * R) := by field_simp
  have hratio : H / (totalScale * F * R) ≤ H / totalScale := by
    apply div_le_div_of_nonneg_left hH.le hT
    calc
      totalScale ≤ totalScale * F := le_mul_of_one_le_right hT.le hF
      _ ≤ totalScale * F * R := le_mul_of_one_le_right (by positivity) hR
  have hH' : 1 ≤ H * L / (totalScale * F * R ^ 2) := hk.trans (hcut.trans (by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRp.le hr.1 2) (by positivity)))
  have hHS : H * L / (totalScale * F * R ^ 2) ≤ H * L / (totalScale * F) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)
  have hs : 0 < L / R := by positivity
  have htarget : L / R ≤ L := div_le_self hL.le hR
  have hcomp : H * L / (totalScale * F * R ^ 2) ≤ L / R := by
    apply (div_le_one hs).mp
    rw [hrati]
    exact hratio.trans ((div_le_one hT).mpr hHT)
  have hscale : (L / (R * F')) / (L / (qr * qf)) = qr * qf / (R * F') := by
    field_simp
  have hlo : R * F' ≤ qr * qf := mul_le_mul hr.1 hf.1 hF'p.le hrp.le
  have hhi : qr * qf < 4 * (R * F') := by
    calc
      qr * qf < (2 * R) * (2 * F') := mul_lt_mul'' hr.2 hf.2 hrp.le hfp.le
      _ = 4 * (R * F') := by ring
  exact ⟨hX, hH', hHS, hnorm, hnorm ▸ htarget, hnorm ▸ hrati,
    by rw [hnorm, hrati]; exact hratio,
    hnorm ▸ hcomp, hscale ▸ (le_div_iff₀ (by positivity)).mpr (by simpa using hlo),
    hscale ▸ (div_lt_iff₀ (by positivity)).mpr hhi⟩

/-- Every nonzero kernel entry in band coordinates lies in the same compact
rectangle, even when the band length is less than one. -/
lemma rescaled_kernel_support
    (I : CompactRatios) (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ)
    (hU : Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper))
    (cI totalScale F H L : ℝ) (r : NonzeroIdeal) (k : Integer)
    {b x y : ℝ} (hb : 1 ≤ b) (hb' : b ≤ 4)
    (hK : kernel f U cI totalScale F H L r k (b * x) (b * y) ≠ 0) :
    x ∈ Icc (I.lower / 8) (2 * I.upper) ∧ y ∈ Icc (I.lower / 8) (2 * I.upper) := by
  have hv : ∀ z, U (b * z) ≠ 0 → z ∈ Icc (I.lower / 8) (2 * I.upper) := by
    intro z hz
    have hbs : 0 < b := zero_lt_one.trans_le hb
    have hz' := hU (Function.mem_support.mpr hz)
    have hzpos : 0 ≤ z := by
      apply nonneg_of_mul_nonneg_right _ hbs
      exact (by linarith [I.lower_pos] : 0 ≤ I.lower / 2).trans hz'.1
    constructor
    · have hn := hz'.1.trans (mul_le_mul_of_nonneg_right hb' hzpos)
      linarith
    · exact (le_mul_of_one_le_left hzpos hb).trans hz'.2
  refine ⟨hv x ?_, hv y ?_⟩
  · intro hz
    exact hK (by simp [kernel, normalizedTest, hz])
  · intro hz
    exact hK (by simp [kernel, normalizedTest, hz])

lemma idealNorm_dyadic (n : NonzeroIdeal) :
    InDyadicBand ((2 : ℝ) ^ Nat.log 2 (idealNorm n)) (q n) := by
  have hlow := Nat.pow_log_le_self 2 (ZCount.ideal_norm_pos n).ne'
  have hupp := Nat.lt_pow_succ_log_self (b := 2) (by decide) (idealNorm n)
  rw [Nat.succ_eq_add_one, pow_succ, mul_comm] at hupp
  exact ⟨by exact_mod_cast hlow, by exact_mod_cast hupp⟩

/-- For large (D), the number of relevant dyadic exponents for an ideal
with norm at most (A D^{C_0}) is bounded by every positive power of (D). -/
lemma dyadic_index_bound (A C₀ δ : ℝ) (hA : 1 ≤ A) (hC : 0 ≤ C₀)
    (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ℝ), 2 ≤ D →
      ∀ (n : ℕ), n ≠ 0 → (n : ℝ) ≤ A * D ^ C₀ →
        (Nat.log 2 n : ℝ) + 1 ≤ K * D ^ δ := by
  let c := Real.log 2
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hlnA : 0 ≤ Real.log A := Real.log_nonneg hA
  refine ⟨1 + Real.log A / c + C₀ / (c * δ), by positivity, ?_⟩
  intro D hD n hn0 hn
  have hDp : 0 < D := by linarith
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hDδ : 1 ≤ D ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hlog :
      (Nat.log 2 n : ℝ) * c ≤ Real.log A + C₀ * Real.log D := by
    have hlow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 hn0
    have ht := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 n)
      (hlow.trans hn)
    simpa only [Real.log_mul hAp.ne' (Real.rpow_pos_of_pos hDp _).ne',
      Real.log_rpow hDp, Real.log_pow, c] using ht
  have ht := (le_div_iff₀ hc).2 hlog
  calc
    _ ≤ (Real.log A + C₀ * Real.log D) / c + 1 := add_le_add_left ht _
    _ = (1 + Real.log A / c) + C₀ / c * Real.log D := by ring
    _ ≤ (1 + Real.log A / c) * D ^ δ + C₀ / c * (D ^ δ / δ) := by
      exact add_le_add
        (le_mul_of_one_le_right (by positivity) hDδ)
        (mul_le_mul_of_nonneg_left (Real.log_le_rpow_div hDp.le hδ) (by positivity))
    _ = _ := by ring

open private cutoff from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSeparate

/-- Smoothness on a neighborhood of a common compact set bounds all derivatives
in the sample coordinates uniformly as the parameters vary. -/
lemma uniform_section_derivatives
    {P V : Type} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A : SeparationSpec.Window (SeparationSpec.Joint P V)) (s : ℕ)
    (F : SeparationSpec.Joint P V → ℂ) (hF : ContDiffOn ℝ ∞ F A.outer)
    (params : Set P) (samples : Set V) (ho : IsOpen samples)
    (hjoint : ∀ p ∈ params, ∀ x ∈ samples, SeparationSpec.join p x ∈ A.core) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ params,
      HasCjBound s samples (fun x => F (SeparationSpec.join p x)) C := by
  obtain ⟨χ, hχ, hχc, hχs, hχone⟩ := cutoff A
  let g (z : SeparationSpec.Joint P V) := χ z * F z
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ A.outer
    · exact hχ.contDiffAt.mul (hF.contDiffAt (A.open_outer.mem_nhds hz))
    · have hev : g =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
          (show z ∉ tsupport χ from fun h => hz (hχs h))] with y hy
        simp only [g, image_eq_zero_of_notMem_tsupport hy, zero_mul]
      exact contDiff_zero_fun.contDiffAt.congr_of_eventuallyEq hev
  have hgc : HasCompactSupport g := hχc.mono (Function.support_mul_subset_left χ F)
  obtain ⟨C, hC, hCG⟩ := hgc.exists_bound_iteratedFDeriv hg s
  let J : V →L[ℝ] SeparationSpec.Joint P V :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ P V).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ P V)
  let D := max 1 ‖J‖
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨C * D ^ s, by positivity, ?_⟩
  intro p hp x hx
  let gp (y : SeparationSpec.Joint P V) := g (SeparationSpec.join p 0 + y)
  have hgp : ContDiff ℝ ∞ gp := hg.comp (contDiff_const.add contDiff_id)
  have hEq : (fun y => F (SeparationSpec.join p y)) =ᶠ[𝓝 x] gp ∘ J := by
    filter_upwards [ho.mem_nhds hx] with y hy
    have heq : SeparationSpec.join p 0 + J y = SeparationSpec.join p y := by
      apply (WithLp.prodContinuousLinearEquiv 2 ℝ P V).injective
      simp [SeparationSpec.join, J]
    simp [Function.comp_def, gp, heq, g, hχone _ (hjoint p hp y hy)]
  constructor
  · exact ((hgp.comp J.contDiff).of_le (by simp)).contDiffAt.congr_of_eventuallyEq hEq
  · intro i hi
    rw [hEq.iteratedFDeriv (𝕜 := ℝ) i |>.eq_of_nhds,
      J.iteratedFDeriv_comp_right hgp x (by simp),
      show iteratedFDeriv ℝ i gp (J x) =
        iteratedFDeriv ℝ i g (SeparationSpec.join p 0 + J x) from
          iteratedFDeriv_comp_add_left i _ _]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul (hCG i hi _) ((pow_le_pow_left₀ (norm_nonneg _) (le_max_right 1 _) i).trans
      (pow_le_pow_right₀ hD hi)) (by positivity) hC


private lemma mul_hasCjBound_on_open
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set V} (hO : IsOpen O) {n : ℕ} {f g : V → ℂ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hf : HasCjBound n O f A) (hg : HasCjBound n O g B) :
    HasCjBound n O (fun x => f x * g x) (2 ^ n * A * B) := by
  intro x hx
  refine ⟨(hf x hx).1.mul (hg x hx).1, ?_⟩
  intro i hi
  have hfO : ContDiffOn ℝ n f O := fun y hy => (hf y hy).1.contDiffWithinAt
  have hgO : ContDiffOn ℝ n g O := fun y hy => (hg y hy).1.contDiffWithinAt
  have h := norm_iteratedFDerivWithin_mul_le hfO hgO hO.uniqueDiffOn hx (by exact_mod_cast hi)
  simp only [iteratedFDerivWithin_of_isOpen _ hO hx] at h
  calc
    _ ≤ ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * A * B := by
      apply h.trans
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hfl := (hf x hx).2 j (by omega)
      have hgl := (hg x hx).2 (i - j) (by omega)
      gcongr
    _ = 2 ^ i * A * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
      norm_num
    _ ≤ _ := by gcongr; norm_num

private lemma linear_pullback_hasCjBound
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : V →L[ℝ] ℝ) {n : ℕ} {U : ℝ → ℂ} {B D : ℝ}
    (hU : ContDiff ℝ ∞ U) (hdU : HasCjBound n univ U B)
    (hB : 0 ≤ B) (hD : 1 ≤ D) (hL : ‖L‖ ≤ D) :
    HasCjBound n univ (U ∘ L) (B * D ^ n) := by
  intro x _
  refine ⟨((hU.comp L.contDiff).of_le (by simp)).contDiffAt, ?_⟩
  intro i hi
  rw [L.iteratedFDeriv_comp_right hU x (by simp)]
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul ((hdU _ (mem_univ _)).2 i hi)
    ((pow_le_pow_left₀ (norm_nonneg _) hL _).trans (pow_le_pow_right₀ hD hi))
    (by positivity) hB

private lemma conj_hasCjBound
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {O : Set V} {n : ℕ} {U : V → ℂ} {B : ℝ}
    (hdU : HasCjBound n O U B) : HasCjBound n O (fun x => star (U x)) B := by
  intro x hx
  change ContDiffAt ℝ n (Complex.conjLIE ∘ U) x ∧ _
  have hcont : ContDiff ℝ n (Complex.conjLIE : ℂ → ℂ) :=
    Complex.conjLIE.toContinuousLinearEquiv.contDiff
  refine ⟨hcont.contDiffAt.comp x (hdU x hx).1, ?_⟩
  intro i hi
  change ‖iteratedFDeriv ℝ i (Complex.conjLIE.toLinearIsometry ∘ U) x‖ ≤ B
  rw [Complex.conjLIE.toLinearIsometry.norm_iteratedFDeriv_comp_left
    (hdU x hx).1 (by exact_mod_cast hi)]
  exact (hdU x hx).2 i hi


private abbrev Plane := SeparationSpec.Joint ℝ ℝ

private def planeProjection₁ : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap

private def planeProjection₂ : Plane →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap

private def planeBox (a₁ b₁ a₂ b₂ : ℝ) : Set Plane :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm '' (Icc a₁ b₁ ×ˢ Icc a₂ b₂)

private def bandSamples (I : CompactRatios) : Set Plane :=
  WithLp.ofLp ⁻¹' (Ioo (I.lower / 16) (4 * I.upper) ×ˢ Ioo (I.lower / 16) (4 * I.upper))

private lemma isOpen_bandSamples (I : CompactRatios) : IsOpen (bandSamples I) :=
  (isOpen_Ioo.prod isOpen_Ioo).preimage (WithLp.prod_continuous_ofLp 2 ℝ ℝ)

private lemma prefactor_derivative_bound
    (I : CompactRatios) (s : ℕ) (g : ℂ → ℂ) (hg : ContDiff ℝ ∞ g) (c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (b θ : ℝ), b ∈ Icc 1 4 → θ ∈ Icc 0 c →
      HasCjBound s (bandSamples I)
        (fun z =>
          let x := Real.sqrt (b * planeProjection₁ z)
          let y := Real.sqrt (b * planeProjection₂ z)
          ((x⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ) * g ((θ / (x * y) : ℝ) : ℂ)) C := by
  let params := planeBox 1 4 0 c
  let B := planeBox (I.lower / 16) (4 * I.upper) (I.lower / 16) (4 * I.upper)
  let E := WithLp.prodContinuousLinearEquiv 2 ℝ Plane Plane
  let b := planeProjection₁.comp ((ContinuousLinearMap.fst ℝ Plane Plane).comp E.toContinuousLinearMap)
  let t := planeProjection₂.comp ((ContinuousLinearMap.fst ℝ Plane Plane).comp E.toContinuousLinearMap)
  let p := planeProjection₁.comp ((ContinuousLinearMap.snd ℝ Plane Plane).comp E.toContinuousLinearMap)
  let q := planeProjection₂.comp ((ContinuousLinearMap.snd ℝ Plane Plane).comp E.toContinuousLinearMap)
  let O := b ⁻¹' Ioi 0 ∩ (p ⁻¹' Ioi 0 ∩ q ⁻¹' Ioi 0)
  have hbox (a₁ b₁ a₂ b₂ : ℝ) : IsCompact (planeBox a₁ b₁ a₂ b₂) :=
    (isCompact_Icc.prod isCompact_Icc).image ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.continuous)
  let A : SeparationSpec.Window (SeparationSpec.Joint Plane Plane) :=
    { core := E.symm '' (params ×ˢ B)
      outer := O
      compact_core := ((hbox 1 4 0 c).prod (hbox _ _ _ _)).image E.symm.continuous
      open_outer := (isOpen_Ioi.preimage b.continuous).inter
        ((isOpen_Ioi.preimage p.continuous).inter (isOpen_Ioi.preimage q.continuous))
      core_subset := by
        rintro _ ⟨⟨z₁, z₂⟩, ⟨⟨u, hu, huval⟩, ⟨v, hv, hvval⟩⟩, rfl⟩
        change _ = z₁ at huval
        rw [← huval]
        change _ = z₂ at hvval
        rw [← hvval]
        change 0 < u.1 ∧ 0 < v.1 ∧ 0 < v.2
        exact ⟨zero_lt_one.trans_le hu.1.1, (by linarith [I.lower_pos] : 0 < I.lower / 16).trans_le hv.1.1,
          (by linarith [I.lower_pos] : 0 < I.lower / 16).trans_le hv.2.1⟩ }
  let x (z : SeparationSpec.Joint Plane Plane) := Real.sqrt (b z * p z)
  let y (z : SeparationSpec.Joint Plane Plane) := Real.sqrt (b z * q z)
  let P (z : SeparationSpec.Joint Plane Plane) : ℂ :=
    (((x z)⁻¹ : ℝ) : ℂ) * (((y z)⁻¹ : ℝ) : ℂ) * g ((t z / (x z * y z) : ℝ) : ℂ)
  have hP : ContDiffOn ℝ ∞ P A.outer := by
    intro z hz
    change 0 < b z ∧ 0 < p z ∧ 0 < q z at hz
    have hxp : 0 < x z := Real.sqrt_pos.2 (mul_pos hz.1 hz.2.1)
    have hyp : 0 < y z := Real.sqrt_pos.2 (mul_pos hz.1 hz.2.2)
    have hx : ContDiffAt ℝ ∞ x z := (b.contDiff.contDiffAt.mul p.contDiff.contDiffAt).sqrt
      (mul_pos hz.1 hz.2.1).ne'
    have hy : ContDiffAt ℝ ∞ y z := (b.contDiff.contDiffAt.mul q.contDiff.contDiffAt).sqrt
      (mul_pos hz.1 hz.2.2).ne'
    have hxi := Complex.ofRealCLM.contDiff.contDiffAt.comp z (hx.inv hxp.ne')
    have hyi := Complex.ofRealCLM.contDiff.contDiffAt.comp z (hy.inv hyp.ne')
    have harg := t.contDiff.contDiffAt.div (hx.mul hy) (mul_pos hxp hyp).ne'
    exact ((hxi.mul hyi).mul (hg.contDiffAt.comp z
      (Complex.ofRealCLM.contDiff.contDiffAt.comp z harg))).contDiffWithinAt
  have hsample : bandSamples I ⊆ B := by
    intro z hz
    exact ⟨WithLp.ofLp z, ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩,
      WithLp.toLp_ofLp _ _⟩
  obtain ⟨C, hC, hCP⟩ := uniform_section_derivatives A s P hP params (bandSamples I)
    (isOpen_bandSamples I) (fun u hu z hz => ⟨(u, z), ⟨hu, hsample hz⟩, rfl⟩)
  refine ⟨C, hC, ?_⟩
  intro b' θ hb ht
  have h := hCP (SeparationSpec.join b' θ) ⟨(b', θ), ⟨hb, ht⟩, rfl⟩
  change HasCjBound s (bandSamples I)
    (fun z =>
      (((Real.sqrt (b' * planeProjection₁ z))⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt (b' * planeProjection₂ z))⁻¹ : ℝ) : ℂ) *
      g ((θ / (Real.sqrt (b' * planeProjection₁ z) * Real.sqrt (b' * planeProjection₂ z)) : ℝ) : ℂ)) C
  exact h


/-- The band kernel has a uniform derivative bound on the open test
rectangle. Using the smooth transform on the plane avoids differentiation
in the squared-radius parameter at zero. -/
lemma band_kernel_derivative_bound
    (I : CompactRatios) (s : ℕ) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ)
    (hf : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {b η : ℝ}, b ∈ Icc 1 4 → η ∈ Icc 0 cI →
    ∀ (U : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ U → 0 ≤ B → HasCjBound s univ U B →
      HasCjBound s (bandSamples I)
        (fun z =>
          let x := b * planeProjection₁ z
          let y := b * planeProjection₂ z
          normalizedTest U x * star (normalizedTest U y) *
            RadialSpec.profile (fourier f) (η / (x * y))) (C * B ^ 2) := by
  obtain ⟨g, hg, _, _⟩ := Radial.transform (fun x => (Φ x : ℂ)) f hf.2.2.2.2.1
  obtain ⟨C, hC, hpref⟩ := prefactor_derivative_bound I s g (g.smooth ⊤) (Real.sqrt cI)
  let D := max 1 (4 * max ‖planeProjection₁‖ ‖planeProjection₂‖)
  have hD : 1 ≤ D := le_max_left _ _
  let M := (2 : ℝ) ^ s * (2 ^ s * D ^ (2 * s)) * C
  refine ⟨M, by positivity, ?_⟩
  intro b η hb hη U B hU hB hdU
  have hb0 : 0 < b := zero_lt_one.trans_le hb.1
  let L₁ := b • planeProjection₁
  let L₂ := b • planeProjection₂
  have hl₁ : ‖L₁‖ ≤ D := by
    change ‖b • planeProjection₁‖ ≤ D
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
    exact (mul_le_mul hb.2 (le_max_left _ _) (norm_nonneg _) (by norm_num)).trans (le_max_right _ _)
  have hl₂ : ‖L₂‖ ≤ D := by
    change ‖b • planeProjection₂‖ ≤ D
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb0]
    exact (mul_le_mul hb.2 (le_max_right _ _) (norm_nonneg _) (by norm_num)).trans (le_max_right _ _)
  have hx : HasCjBound s (bandSamples I) (U ∘ L₁) (B * D ^ s) :=
    fun z _ => linear_pullback_hasCjBound L₁ hU hdU hB hD hl₁ z (mem_univ _)
  have hy : HasCjBound s (bandSamples I) (fun z => star ((U ∘ L₂) z)) (B * D ^ s) :=
    conj_hasCjBound (fun z _ => linear_pullback_hasCjBound L₂ hU hdU hB hD hl₂ z (mem_univ _))
  let θ := Real.sqrt η
  have ht : θ ∈ Icc 0 (Real.sqrt cI) := ⟨Real.sqrt_nonneg _, Real.sqrt_le_sqrt hη.2⟩
  have hxy := mul_hasCjBound_on_open (isOpen_bandSamples I) (by positivity) (by positivity) hx hy
  have hp := mul_hasCjBound_on_open (isOpen_bandSamples I) (by positivity) hC hxy (hpref b θ hb ht)
  have hc : 2 ^ s * (2 ^ s * (B * D ^ s) * (B * D ^ s)) * C = M * B ^ 2 := by
    dsimp [M]
    rw [two_mul, pow_add]
    ring
  rw [hc] at hp
  intro z hz
  have heq :
      (fun w =>
        let x := b * planeProjection₁ w
        let y := b * planeProjection₂ w
        normalizedTest U x * star (normalizedTest U y) *
          RadialSpec.profile (fourier f) (η / (x * y))) =ᶠ[𝓝 z]
      (fun w =>
        let x := Real.sqrt (b * planeProjection₁ w)
        let y := Real.sqrt (b * planeProjection₂ w)
        ((U ∘ L₁) w * star ((U ∘ L₂) w)) *
          ((((x⁻¹ : ℝ) : ℂ) * ((y⁻¹ : ℝ) : ℂ)) * g ((θ / (x * y) : ℝ) : ℂ))) := by
    filter_upwards [(isOpen_bandSamples I).mem_nhds hz] with w hw
    dsimp only
    have hxp : 0 ≤ b * planeProjection₁ w := mul_nonneg hb0.le
      ((by linarith [I.lower_pos] : 0 < I.lower / 16).trans hw.1.1).le
    rw [RadialSpec.profile, Real.sqrt_div hη.1, Real.sqrt_mul hxp, ← hg]
    have hstar (a : ℝ) : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
    simp only [normalizedTest, Function.comp_apply, L₁, L₂, ContinuousLinearMap.smul_apply,
      smul_eq_mul, star_mul', hstar]
    dsimp [θ]
    ring
  refine ⟨(hp z hz).1.congr_of_eventuallyEq heq, ?_⟩
  intro i hi
  rw [heq.iteratedFDeriv (𝕜 := ℝ) i |>.eq_of_nhds]
  exact (hp z hz).2 i hi

open SeparationSpec

private def separationWindow (I : CompactRatios) : Window ℝ where
  core := Icc (I.lower / 10) (3 * I.upper)
  outer := Ioo (I.lower / 16) (4 * I.upper)
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := by
    intro x hx
    exact ⟨(by linarith [I.lower_pos] : I.lower / 16 < I.lower / 10).trans_le hx.1,
      hx.2.trans_lt (by linarith [I.lower_le_upper, I.lower_pos])⟩

private def cutoffWindow (I : CompactRatios) : Window ℝ where
  core := Icc (I.lower / 8) (2 * I.upper)
  outer := Ioo (I.lower / 10) (3 * I.upper)
  compact_core := isCompact_Icc
  open_outer := isOpen_Ioo
  core_subset := by
    intro x hx
    exact ⟨(by linarith [I.lower_pos] : I.lower / 10 < I.lower / 8).trans_le hx.1,
      hx.2.trans_lt (by linarith [I.lower_le_upper, I.lower_pos])⟩

/-- Insert common column cutoffs equal to one on the coupled kernel support.
The row estimates are applied to the full column sums with cutoff tests. -/
lemma separate_band
    (I : CompactRatios) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {ι β : Type} (rows : Finset ι) (cols : Finset β)
      (a b : ι → β → ℂ) (x : β → ℝ) (K : ι → Plane → ℂ)
      (U L R : ℝ), 0 ≤ U → 0 ≤ L → 0 ≤ R →
      (∀ h ∈ rows, HasCjBound (2 * m + 4) (bandSamples I) (K h) U) →
      (∀ h ∈ rows, ∀ z w, K h (join z w) ≠ 0 →
        z ∈ (cutoffWindow I).core ∧ w ∈ (cutoffWindow I).core) →
      (∀ (test : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ test →
        tsupport test ⊆ (separationWindow I).outer → 0 ≤ B → HasCjBound m univ test B →
        rowNorm rows (columnSum cols a x test) ≤ B * L) →
      (∀ (test : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ test →
        tsupport test ⊆ (separationWindow I).outer → 0 ≤ B → HasCjBound m univ test B →
        rowNorm rows (columnSum cols b x test) ≤ B * R) →
      (∑ h ∈ rows, ‖∑ i ∈ cols, ∑ j ∈ cols,
        a h i * b h j * K h (join (x i) (x j))‖) ≤ C * U * L * R := by
  let A := separationWindow I
  let W := cutoffWindow I
  obtain ⟨χ, hχc, hχk, hχs, hχone⟩ := cutoff W
  obtain ⟨Bχ, hBχ, hχm⟩ := hχk.exists_bound_iteratedFDeriv hχc m
  let B₀ := (2 : ℝ) ^ m * max 1 Bχ
  have hB₀ : 0 < B₀ := by positivity
  obtain ⟨C, hC, hsep⟩ := Separation.bilinear ℝ ℝ A A m (2 * m + 4) (by simp; omega)
  refine ⟨C * B₀ ^ 2, by positivity, ?_⟩
  intro ι β rows cols a b x K U L R hU hL hR hK hsupport ha hb
  let cs := cols.filter (fun i => x i ∈ A.core)
  let withCutoff (d : ι → β → ℂ) (h : ι) (i : β) := d h i * χ (x i)
  have hcol : ∀ i ∈ cs, x i ∈ A.core := fun i hi => (Finset.mem_filter.1 hi).2
  have hW : W.outer ⊆ A.core := Ioo_subset_Icc_self
  have hzero (i : β) (hi : x i ∉ A.core) : χ (x i) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hs => hi (hW (hχs hs)))
  have hRows (d : ι → β → ℂ) (M : ℝ) (hM : 0 ≤ M)
      (hd : ∀ (test : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ test →
        tsupport test ⊆ A.outer → 0 ≤ B → HasCjBound m univ test B →
        rowNorm rows (columnSum cols d x test) ≤ B * M) :
      SmoothRows A m rows cs (withCutoff d) x (B₀ * M) := by
    refine ⟨mul_nonneg hB₀.le hM, ?_⟩
    intro test htest hts hdtest
    have hχbd : HasCjBound m univ χ (max 1 Bχ) :=
      fun z _ => ⟨(hχc.of_le (by simp)).contDiffAt, fun i hi =>
        (hχm i hi z).trans (le_max_right _ _)⟩
    have hprod := mul_hasCjBound_on_open isOpen_univ
      (zero_le_one.trans (le_max_left 1 Bχ)) zero_le_one hχbd hdtest
    rw [mul_one] at hprod
    have hprodSupp : tsupport (fun z => χ z * test z) ⊆ A.outer :=
      tsupport_mul_subset_left.trans (hχs.trans (hW.trans A.core_subset))
    have htested := hd (fun z => χ z * test z) B₀ (hχc.mul htest) hprodSupp hB₀.le hprod
    convert htested using 1
    congr 1
    funext h
    unfold columnSum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    split_ifs with hx
    · simp [withCutoff, mul_assoc]
    · simp [hzero i hx]
  have hbil := hsep rows cs cs (withCutoff a) (withCutoff b) x x K
    U (B₀ * L) (B₀ * R) hU hcol hcol hK (hRows a L hL ha) (hRows b R hR hb)
  have hval (h : ι) (hh : h ∈ rows) :
      (∑ i ∈ cols, ∑ j ∈ cols, a h i * b h j * K h (join (x i) (x j))) =
        ∑ i ∈ cs, ∑ j ∈ cs, withCutoff a h i * withCutoff b h j * K h (join (x i) (x j)) := by
    simp only [cs, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hxi : x i ∈ A.core
    · rw [if_pos hxi]
      apply Finset.sum_congr rfl
      intro j hj
      by_cases hKij : K h (join (x i) (x j)) = 0
      · simp [hKij]
      · have hs := hsupport h hh (x i) (x j) hKij
        have hjcore : x j ∈ A.core := hW (W.core_subset hs.2)
        simp [hjcore, withCutoff, hχone _ hs.1, hχone _ hs.2]
    · rw [if_neg hxi]
      apply Finset.sum_eq_zero
      intro j hj
      have hk : K h (join (x i) (x j)) = 0 := by
        by_contra hn
        exact hxi (hW (W.core_subset (hsupport h hh (x i) (x j) hn).1))
      simp [hk]
  calc
    _ = ∑ h ∈ rows, ‖∑ i ∈ cs, ∑ j ∈ cs,
        withCutoff a h i * withCutoff b h j * K h (join (x i) (x j))‖ :=
      Finset.sum_congr rfl (fun h hh => congrArg norm (hval h hh))
    _ ≤ _ := hbil.trans_eq (by ring)


private lemma rowSum_smul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ) (c : ℝ)
    (v X : ℝ) (condition : NonzeroIdeal → Prop) (f : NonzeroIdeal) (k : Integer) :
    rowSum S ξ (c • W) v X condition f k = c • rowSum S ξ W v X condition f k := by
  unfold rowSum
  rw [Complex.real_smul, mul_finsum]
  apply finsum_congr
  intro n
  simp only [Pi.smul_apply, Complex.real_smul]
  ring

private lemma excludedEnergy_smul {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ) (c : ℝ)
    (v H X F : ℝ) (r : NonzeroIdeal) :
    excludedEnergyValue S ξ (c • W) v H X F r =
      c ^ 2 * excludedEnergyValue S ξ W v H X F r := by
  unfold excludedEnergyValue energyWithColumns
  simp only [rowSum_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [← mul_finsum]
  ring

private lemma normalize_test {W : ℝ → ℂ} {m : ℕ} {B : ℝ}
    (hB : 0 < B) (hW : HasCjBound m univ W B) :
    HasCjBound m univ (B⁻¹ • W) 1 := by
  intro x hx
  refine ⟨ContDiffAt.const_smul (B⁻¹ : ℝ) (hW x hx).1, ?_⟩
  intro i hi
  rw [iteratedFDeriv_const_smul_apply
    ((hW x hx).1.of_le (by exact_mod_cast hi)), norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hB)]
  exact (mul_le_mul_of_nonneg_left ((hW x hx).2 i hi) (inv_nonneg.mpr hB.le)).trans_eq
    (inv_mul_cancel₀ hB.ne')

/-- The multiplier column sum over the unrestricted starred columns equals
the Rows sum with the additional coprimality restriction. -/
lemma multiplier_sum_eq_excluded_rowSum
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm) (W : ℝ → ℂ)
    (v X : ℝ) (r f : NonzeroIdeal) (k : Integer) :
    (∑ᶠ n : columnIndices S (v * X) (fun _ => True),
      multiplier ξ r f k n.val * W (q n.val / X)) =
      rowSum S ξ W v X (fun n => CoeffSpec.Coprime n r) f k := by
  let f₁ (n : NonzeroIdeal) := multiplier ξ r f k n * W (q n / X)
  let f₂ (n : NonzeroIdeal) := CoeffSpec.aValue n * fixedValue ξ n *
    sexticSymbol n (k * normalizedGenerator f ^ 4) * W (q n / X)
  change (∑ᶠ n : columnIndices S (v * X) (fun _ => True), f₁ n.val) =
    (∑ᶠ n : columnIndices S (v * X) (fun n => CoeffSpec.Coprime n r), f₂ n.val)
  rw [finsum_set_coe_eq_finsum_mem (f := f₁), finsum_set_coe_eq_finsum_mem (f := f₂)]
  simp only [finsum_mem_def]
  apply finsum_congr
  intro n
  by_cases hg : GoodSquarefree S n
  · by_cases hn : q n ≤ v * X
    · by_cases hc : CoeffSpec.Coprime n r
      · simp [Set.indicator, columnIndices, multiplier, f₁, f₂, hn]
        rw [if_pos hg, if_pos hc, if_pos (And.intro hg hc)]
      · simp [Set.indicator, columnIndices, multiplier, f₁, hg, hn, hc]
    · simp [Set.indicator, columnIndices, hg, hn]
  · simp [Set.indicator, columnIndices, hg]

/-- Passing from the unit derivative ball to an arbitrary derivative bound
costs precisely its square, including when the bound is zero. -/
lemma excludedEnergy_bound_of_unit
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (ξ : Character M hm)
    (H X F : ℝ) (r : NonzeroIdeal) (m : ℕ) (T : ℝ)
    (hunit : ∀ V : ℝ → ℂ, smoothSupported I V → HasCjBound m univ V 1 →
      excludedEnergyValue S ξ V I.upper H X F r ≤ T)
    (W : ℝ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hW : smoothSupported I W)
    (hderiv : HasCjBound m univ W B) :
    excludedEnergyValue S ξ W I.upper H X F r ≤ T * B ^ 2 := by
  rcases eq_or_lt_of_le hB with hzero | hpos
  · have hW0 : W = (0 : ℝ) • W := by
      funext x
      have h := bound_zero hderiv x
      rw [← hzero] at h
      simpa using norm_le_zero_iff.mp h
    calc
      _ = excludedEnergyValue S ξ ((0 : ℝ) • W) I.upper H X F r := congrArg (fun V => excludedEnergyValue S ξ V I.upper H X F r) hW0
      _ ≤ _ := by rw [excludedEnergy_smul, ← hzero]; simp
  · let V : ℝ → ℂ := B⁻¹ • W
    have hV : smoothSupported I V :=
      ⟨ContDiff.const_smul B⁻¹ hW.1,
        fun x hx => hW.2 (fun h => hx (show V x = 0 by simp [V, h]))⟩
    have hbound := hunit V hV (normalize_test hpos hderiv)
    have hWV : B • V = W := by
      dsimp [V]
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    calc
      _ = excludedEnergyValue S ξ (B • V) I.upper H X F r := congrArg (fun V => excludedEnergyValue S ξ V I.upper H X F r) hWV.symm
      _ ≤ T * B ^ 2 := by
        rw [excludedEnergy_smul, mul_comm]
        exact mul_le_mul_of_nonneg_right hbound (sq_nonneg B)

/-- Squaring the full band row norm recovers the excluded energy multiplied
by its normalization. The cutoff inserted by separation acts on the test. -/
lemma band_row_norm_sq
    {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (S : Set (Ideal Integer)) (ξ : Character M hm)
    (W : ℝ → ℂ) (v H X F : ℝ) (r : NonzeroIdeal)
    [Fintype (outerIndices S F)] [Fintype (rowIndices H)]
    [Fintype (columnIndices S (v * X) (fun _ => True))]
    (hX : 0 < X) (hF : 0 < F) :
    rowNorm (Finset.univ : Finset (outerIndices S F × rowIndices H))
      (columnSum (Finset.univ : Finset (columnIndices S (v * X) (fun _ => True)))
        (fun h n => multiplier ξ r h.1.val h.2.val n.val) (fun n => q n.val / X) W) ^ 2 =
      (X * F) * excludedEnergyValue S ξ W v H X F r := by
  unfold rowNorm columnSum
  rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Fintype.sum_prod_type]
  simp_rw [← finsum_eq_sum_of_fintype (α := columnIndices S (v * X) (fun _ => True)),
    multiplier_sum_eq_excluded_rowSum]
  unfold excludedEnergyValue energyWithColumns
  simp_rw [finsum_eq_sum_of_fintype (α := rowIndices H),
    finsum_eq_sum_of_fintype (α := outerIndices S F)]
  rw [← mul_assoc, mul_inv_cancel₀ (mul_pos hX hF).ne', one_mul]


/-- Every replacement has the same normalization. The admissibility
constraints depend only on that normalization and the row bound. -/
lemma replacement_parameters {H L F totalScale H' X' F' qj : ℝ}
    (hH' : 1 ≤ H') (hX' : 0 < X') (hF' : 1 ≤ F') (hqj : 1 ≤ qj)
    (hrow : H' ≤ H * L / (totalScale * F))
    (htarget : X' * F' ≤ L) (hratio : H' / (X' * F') ≤ H / totalScale)
    (hnew : 1 ≤ X' / qj) :
    ShorterParameters H L F totalScale H' (X' / qj) (F' * qj) := by
  have hq : 0 < qj := zero_lt_one.trans_le hqj
  have heq : X' / qj * (F' * qj) = X' * F' := by field_simp
  exact ⟨hH', hnew, one_le_mul_of_one_le_of_one_le hF' hqj, hrow,
    heq ▸ htarget, heq ▸ hratio⟩

private lemma uniformNorm_le_one {m : ℕ} {W : ℝ → ℂ}
    (hW : HasCjBound m univ W 1) : uniformNorm W ≤ 1 :=
  ciSup_le (bound_zero hW)

private lemma uniformNorm_nonneg (W : ℝ → ℂ) : 0 ≤ uniformNorm W := by
  exact Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact norm_nonneg _)

lemma excluded_band_energy
    (hremove : removeExclusionStatement) (hshort : shortBoundStatement)
    (I : CompactRatios) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (moduli : Finset (Ideal Integer)) (S : Set (Ideal Integer))
        (M : NonzeroIdeal) (hm : M.val ≤ principal 3),
      ValidExclusions moduli S → AdmissibleModulus moduli S M →
      ∀ (m : ℕ) (H L F totalScale H' X' F' : ℝ),
        BddAbove (shorterEnergies (M := M) (hm := hm) I S m H L F totalScale) →
        1 ≤ H' → 0 < X' → 1 ≤ F' →
        H' ≤ H * L / (totalScale * F) → X' * F' ≤ L →
        H' / (X' * F') ≤ H / totalScale → H' ≤ X' * F' →
      ∀ (ξ : Character M hm) (W : ℝ → ℂ) (r : NonzeroIdeal),
        GoodSquarefree S r → smoothSupported (shorterWindow I) W →
        HasCjBound m univ W 1 →
        excludedEnergyValue S ξ W (shorterWindow I).upper H' X' F' r ≤
          C * (idealDivisorCount r : ℝ) ^ 2 * (X' * F') *
            (1 + shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale) := by
  obtain ⟨C, hC, hsmall⟩ := hshort (shorterWindow I)
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro moduli S M hm hS hM m H L F totalScale H' X' F' hb
    hH' hX' hF' hrow htarget hratio hHtarget ξ W r hr hW hderiv
  let s := shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale
  have hs : 0 ≤ s := shorterSupremum_nonneg I S m H L F totalScale
  have hscale : 0 < X' * F' := mul_pos hX' (zero_lt_one.trans_le hF')
  have hHpos : 0 < H' := zero_lt_one.trans_le hH'
  have hsup : sSup (replacementEnergies S ξ W (shorterWindow I).upper H' X' F' r) ≤
      max 1 C * (X' * F') * (1 + s) := by
    apply csSup_le
    · exact ⟨_, r, le_rfl, rfl⟩
    rintro _ ⟨j, _, rfl⟩
    have hj := idealNorm_ge_one j
    have hjpos : 0 < (idealNorm j : ℝ) := zero_lt_one.trans_le hj
    have hnorm : X' / idealNorm j * (F' * idealNorm j) = X' * F' := by field_simp
    by_cases hx : 1 ≤ X' / idealNorm j
    · have hp := replacement_parameters hH' hX' hF' hj hrow htarget hratio hx
      have hmem : energyValue S ξ W (shorterWindow I).upper H' (X' / idealNorm j)
            (F' * idealNorm j) / (X' / idealNorm j * (F' * idealNorm j)) ∈
          shorterEnergies (M := M) (hm := hm) I S m H L F totalScale :=
        ⟨ξ, W, _, _, _, hp, hW, hderiv, rfl⟩
      have hle : _ ≤ s := le_csSup hb hmem
      rw [hnorm, div_le_iff₀ hscale] at hle
      calc
        _ ≤ s * (X' * F') := hle
        _ ≤ (1 + s) * (X' * F') := mul_le_mul_of_nonneg_right (by linarith) hscale.le
        _ = 1 * (X' * F') * (1 + s) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have hle := hsmall moduli S M hm hS hM ξ W hW H' (X' / idealNorm j)
          (F' * idealNorm j) hHpos (div_pos hX' hjpos)
          (one_le_mul_of_one_le_of_one_le hF' hj) (le_of_not_ge hx)
      calc
        _ ≤ C * H' * uniformNorm W ^ 2 := hle
        _ ≤ max 1 C * (X' * F') * 1 := by
          gcongr
          · exact le_max_right _ _
          · simpa using pow_le_pow_left₀ (uniformNorm_nonneg W) (uniformNorm_le_one hderiv) 2
        _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ (idealDivisorCount r : ℝ) ^ 2 *
        sSup (replacementEnergies S ξ W (shorterWindow I).upper H' X' F' r) :=
      hremove (shorterWindow I) moduli S M hm hS hM ξ W hW H' X' F' hHpos hX' hF' r hr
    _ ≤ (idealDivisorCount r : ℝ) ^ 2 * (max 1 C * (X' * F') * (1 + s)) :=
      mul_le_mul_of_nonneg_left hsup (sq_nonneg _)
    _ = _ := by dsimp [s]; ring

private lemma sum_columns_enlarge (S : Set (Ideal Integer)) {Y Y' : ℝ} (hYY' : Y ≤ Y')
    (G : NonzeroIdeal → ℂ) (hG : ∀ n, Y < q n → G n = 0) :
    (∑ᶠ n : columnIndices S Y (fun _ => True), G n.val) =
      ∑ᶠ n : columnIndices S Y' (fun _ => True), G n.val := by
  simp only [finsum_set_coe_eq_finsum_mem, finsum_mem_def]
  apply finsum_congr
  intro n
  by_cases h : q n ≤ Y
  · simp [columnIndices, indicator, h, h.trans hYY']
  · simp [indicator, hG n (lt_of_not_ge h)]

private def bandKernel (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X : ℝ)
    (r d : NonzeroIdeal) (k : Integer) (z : Plane) : ℂ :=
  let b := X / (L / (q r * q d))
  kernel f U cI totalScale F H L r k (b * planeProjection₁ z) (b * planeProjection₂ z)

private lemma bandKernel_eq (f : SchwartzMap ℂ ℂ) (U : ℝ → ℂ) (cI totalScale F H L X : ℝ)
    (r d : NonzeroIdeal) (k : Integer) (z : Plane) :
    let b := X / (L / (q r * q d))
    let x := b * planeProjection₁ z
    let y := b * planeProjection₂ z
    let η := cI * totalScale * F * qElement k * q r ^ 2 / (H * L)
    bandKernel f U cI totalScale F H L X r d k z =
      normalizedTest U x * star (normalizedTest U y) *
        RadialSpec.profile (fourier f) (η / (x * y)) := by
  dsimp [bandKernel, kernel]
  simp only [div_div, mul_assoc]

private lemma transformedRowTerm_enlarge {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
    (I : CompactRatios) (S : Set (Ideal Integer)) (f : SchwartzMap ℂ ℂ)
    (U : ℝ → ℂ) (hs : Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper))
    (cI H L F totalScale X : ℝ) (hL : 0 < L) (hX : 0 < X)
    (ξ : Character M hm) (a : transformedRows S I.upper H L F totalScale)
    (hb : 1 ≤ X / (L / (q a.val.2.1 * q a.val.2.2))) :
    let r := a.val.2.1
    let d := a.val.2.2
    let k := a.val.1.frequency
    let cols := columnIndices S ((4 * I.upper) * X) (fun _ => True)
    transformedRowTerm S f U I.upper cI H L F totalScale ξ a =
      ∑ᶠ n₁ : cols, ∑ᶠ n₂ : cols,
        multiplier ξ r d k n₁.val * star (multiplier ξ r d k n₂.val) *
          bandKernel f U cI totalScale F H L X r d k (join (q n₁.val / X) (q n₂.val / X)) := by
  let r := a.val.2.1
  let d := a.val.2.2
  let k := a.val.1.frequency
  let X₀ := L / (q r * q d)
  have hX₀ : 0 < X₀ := by
    exact div_pos hL (mul_pos (zero_lt_one.trans_le (idealNorm_ge_one r))
      (zero_lt_one.trans_le (idealNorm_ge_one d)))
  have hv := I.lower_pos.trans_le I.lower_le_upper
  have hscale : 2 * I.upper * X₀ ≤ (4 * I.upper) * X := by
    have hle : X₀ ≤ X := by simpa using (le_div_iff₀ hX₀).mp hb
    nlinarith [mul_le_mul_of_nonneg_left hle hv.le, mul_pos hv hX]
  have hz (n : NonzeroIdeal) (hn : 2 * I.upper * X₀ < q n) : U (q n / X₀) = 0 := by
    by_contra h
    exact (not_lt_of_ge (hs h).2)
      ((lt_div_iff₀ hX₀).mpr hn)
  let G (n₁ n₂ : NonzeroIdeal) :=
    multiplier ξ r d k n₁ * star (multiplier ξ r d k n₂) *
      kernel f U cI totalScale F H L r k (q n₁ / X₀) (q n₂ / X₀)
  let A := columnIndices S (2 * I.upper * X₀) (fun _ => True)
  let C := columnIndices S ((4 * I.upper) * X) (fun _ => True)
  change (∑ᶠ n₁ : A, ∑ᶠ n₂ : A, G n₁.val n₂.val) = _
  calc
    _ = ∑ᶠ n₁ : C, ∑ᶠ n₂ : A, G n₁.val n₂.val :=
      sum_columns_enlarge S hscale (fun n => ∑ᶠ j : A, G n j.val) (fun n hn =>
        finsum_eq_zero_of_forall_eq_zero (fun _ => by simp [G, kernel, normalizedTest, hz n hn]))
    _ = ∑ᶠ n₁ : C, ∑ᶠ n₂ : C, G n₁.val n₂.val := by
      apply finsum_congr
      intro n
      exact sum_columns_enlarge S hscale _ (fun j hj =>
        by simp [G, kernel, normalizedTest, hz j hj])
    _ = _ := by
      apply finsum_congr
      intro n
      apply finsum_congr
      intro j
      have he (z : ℝ) : X / X₀ * (z / X) = z / X₀ := by
        field_simp
      change G n.val j.val = _ * _ * kernel _ _ _ _ _ _ _ _ _
        (X / X₀ * (q n.val / X)) (X / X₀ * (q j.val / X))
      rw [he, he]

private lemma transformed_good (hreindex : reindexStatement)
    (S : Set (Ideal Integer)) (v H L F T cI : ℝ)
    (hS : ∀ P ∈ S, Ideal.IsPrime P)
    (hH : 0 < H) (hL : 0 < L) (hF : 0 < F) (hT : 0 < T) (hcI : 0 < cI)
    (a : transformedRows S v H L F T) :
    GoodSquarefree S a.val.2.1 ∧ GoodSquarefree S a.val.2.2 := by
  let g : NonzeroIdeal := ⟨a.val.1.common, mul_ne_zero a.val.1.e.property a.val.1.s.property⟩
  have ha := a.property.1
  have hh := hreindex S a.val.1 g a.val.2.1 a.val.2.2 g g v H L F T cI hS
    ha.1 rfl ha.2.1 ha.2.2.1 hH hL hF hT hcI
  exact ⟨hh.1, hh.2.1⟩

private lemma conjugate_columnSum {ι β : Type} (cols : Finset β) (a : ι → β → ℂ)
    (x : β → ℝ) (test : ℝ → ℂ) (h : ι) :
    columnSum cols (fun h j => star (a h j)) x test h =
      star (columnSum cols a x (fun y => star (test y)) h) := by
  unfold columnSum
  change _ = (starRingEnd ℂ) (∑ i ∈ cols, a h i * star (test (x i)))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [mul_comm, star_mul']

private lemma dyadic_twist_sum (I : CompactRatios) (m : ℕ) (Φ : ℝ → ℝ)
    (f : SchwartzMap ℂ ℂ) (CΦ cI : ℝ) (hf : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ)
    (hcI : 0 ≤ cI) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
      (S : Set (Ideal Integer)) (ξ : Character M hm) (r : NonzeroIdeal)
      (H L F T P : ℝ), 0 < H → 0 < L → 0 < F → 0 < T → 1 ≤ P →
      ∀ (U : ℝ → ℂ) (B N : ℝ), ContDiff ℝ ∞ U →
        Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound (2 * m + 4) univ U B → 0 ≤ N →
      let X := L / (q r * P)
      let Y := H * L / (T * F * q r ^ 2)
      (∀ W : ℝ → ℂ, smoothSupported (shorterWindow I) W →
        HasCjBound m univ W 1 →
        excludedEnergyValue S ξ W (4 * I.upper) Y X P r ≤ N) →
      let R := outerIndices S P × rowIndices Y
      let A := columnIndices S ((4 * I.upper) * X) (fun _ => True)
      (∑ᶠ h : R, ‖∑ᶠ i : A, ∑ᶠ j : A,
        multiplier ξ r h.1.val h.2.val i.val * star (multiplier ξ r h.1.val h.2.val j.val) *
          bandKernel f U cI T F H L X r h.1.val h.2.val
            (join (q i.val / X) (q j.val / X))‖) ≤ K * B ^ 2 * ((X * P) * N) := by
  obtain ⟨C, hC, hsep⟩ := separate_band I m
  obtain ⟨J, hJ, hder⟩ := band_kernel_derivative_bound I (2 * m + 4) Φ f CΦ cI hf
  refine ⟨C * (J + 1), by positivity, ?_⟩
  intro M hm S ξ r H L F T P hH hL hF hT hP U B N hU hUs hB hUd hN X Y hunit R A
  have hqr : 0 < q r := zero_lt_one.trans_le (idealNorm_ge_one r)
  have hX : 0 < X := div_pos hL (mul_pos hqr (zero_lt_one.trans_le hP))
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hnormp : 0 < X * P := mul_pos hX hPp
  letI : Fintype (outerIndices S P) :=
    ((ZCount.ideals_up_to_finite (2 * P)).subset (fun _ h => h.2.2.le)).fintype
  letI : Fintype (rowIndices Y) := (rows_finite Y hY).fintype
  letI : Fintype A :=
    ((ZCount.ideals_up_to_finite ((4 * I.upper) * X)).subset (fun _ h => h.2.1)).fintype
  letI : Fintype R := inferInstanceAs (Fintype (outerIndices S P × rowIndices Y))
  let a (h : R) (i : A) := multiplier ξ r h.1.val h.2.val i.val
  let x (i : A) := q i.val / X
  let K (h : R) := bandKernel f U cI T F H L X r h.1.val h.2.val
  let D := Real.sqrt ((X * P) * N)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = (X * P) * N := Real.sq_sqrt (mul_nonneg hnormp.le hN)
  have hb (h : R) : X / (L / (q r * q h.1.val)) ∈ Icc 1 4 := by
    have hs : X / (L / (q r * q h.1.val)) = q h.1.val / P := by
      dsimp [X]
      field_simp
    rw [hs]
    have hh := h.1.property.2
    exact ⟨by simpa using (le_div_iff₀ hPp).mpr (by simpa using hh.1),
      (div_le_iff₀ hPp).mpr (hh.2.le.trans (by linarith))⟩
  have hη (h : R) : cI * T * F * qElement h.2.val * q r ^ 2 / (H * L) ∈ Icc 0 cI := by
    have hh : qElement h.2.val ∈ Ioc 0 Y := h.2.property
    have hqk : 0 < qElement h.2.val := hh.1
    refine ⟨by positivity, (div_le_iff₀ (mul_pos hH hL)).mpr ?_⟩
    have he := (le_div_iff₀ (by positivity : 0 < T * F * q r ^ 2)).mp hh.2
    calc
      _ = cI * (qElement h.2.val * (T * F * q r ^ 2)) := by ring
      _ ≤ cI * (H * L) := mul_le_mul_of_nonneg_left he hcI
      _ = _ := by ring
  have hrow (W : ℝ → ℂ) (b : ℝ) (hc : ContDiff ℝ ∞ W)
      (hs : tsupport W ⊆ (separationWindow I).outer)
      (hb₀ : 0 ≤ b) (hd : HasCjBound m univ W b) :
      rowNorm Finset.univ (columnSum Finset.univ a x W) ≤ b * D := by
    have hW : smoothSupported (shorterWindow I) W :=
      ⟨hc, fun z hz => Ioo_subset_Icc_self (hs (subset_tsupport W hz))⟩
    have Hbound := excludedEnergy_bound_of_unit (shorterWindow I) S ξ Y X P r m N
      hunit W b hb₀ hW hd
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (mul_nonneg hb₀ hD)
    change (rowNorm (Finset.univ : Finset (outerIndices S P × rowIndices Y))
      (columnSum (Finset.univ : Finset A) a x W)) ^ 2 ≤ _
    rw [band_row_norm_sq S ξ W (4 * I.upper) Y X P r hX hPp, mul_pow, hDsq]
    exact (mul_le_mul_of_nonneg_left Hbound hnormp.le).trans_eq (by ring)
  have hrow' (W : ℝ → ℂ) (b : ℝ) (hc : ContDiff ℝ ∞ W)
      (hs : tsupport W ⊆ (separationWindow I).outer)
      (hb₀ : 0 ≤ b) (hd : HasCjBound m univ W b) :
      rowNorm Finset.univ (columnSum Finset.univ (fun h i => star (a h i)) x W) ≤ b * D := by
    have hc' : ContDiff ℝ ∞ (fun y => star (W y)) :=
      Complex.conjLIE.toContinuousLinearEquiv.contDiff.comp hc
    have hsub : Function.support (fun y => star (W y)) ⊆ Function.support W := by
      intro z hz hz0
      exact hz (by simp [show W z = 0 from hz0])
    have hs' : tsupport (fun y => star (W y)) ⊆ (separationWindow I).outer :=
      (closure_mono hsub).trans hs
    have h := hrow (fun y => star (W y)) b hc' hs' hb₀ (conj_hasCjBound hd)
    simpa only [rowNorm, conjugate_columnSum, norm_star] using h
  have hK (h : R) (_ : h ∈ (Finset.univ : Finset R)) :
      HasCjBound (2 * m + 4) (bandSamples I) (K h) (J * B ^ 2) := by
    have he := funext (bandKernel_eq f U cI T F H L X r h.1.val h.2.val)
    change HasCjBound (2 * m + 4) (bandSamples I) (bandKernel f U cI T F H L X r h.1.val h.2.val) _
    rw [he]
    exact hder (hb h) (hη h) U B hU hB hUd
  have hKs (h : R) (_ : h ∈ (Finset.univ : Finset R)) (z w : ℝ) (hh : K h (join z w) ≠ 0) :
      z ∈ (cutoffWindow I).core ∧ w ∈ (cutoffWindow I).core :=
    rescaled_kernel_support I f U hUs cI T F H L r h.2.val (hb h).1 (hb h).2 hh
  have he := hsep (Finset.univ : Finset R) (Finset.univ : Finset A)
    a (fun h i => star (a h i)) x K (J * B ^ 2) D D
    (mul_nonneg hJ (sq_nonneg B)) hD hD hK hKs hrow hrow'
  simp only [finsum_eq_sum_of_fintype]
  change _ ≤ _
  apply he.trans
  calc
    _ = C * J * B ^ 2 * D ^ 2 := by ring
    _ = C * J * B ^ 2 * ((X * P) * N) := by rw [hDsq]
    _ ≤ _ := by gcongr; linarith

private lemma sum_le_of_fiber_sums {α β : Type} [Fintype α] [Fintype β]
    (key : α → β) (a : α → ℝ) (b : β → ℝ)
    (h : ∀ y, (∑ x : {x // key x = y}, a x.val) ≤ b y) :
    (∑ x, a x) ≤ ∑ y, b y := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ) (t := Finset.univ) (g := key) (fun x _ => Finset.mem_univ _)]
  apply Finset.sum_le_sum
  intro y hy
  convert h y using 1
  exact Finset.sum_subtype (p := fun x => key x = y)
    (Finset.univ.filter (fun x => key x = y)) (fun x => by simp) a

private lemma sum_le_of_fiber_count {α β : Type} [Fintype α] [Fintype β]
    (key : α → β) (a : β → ℝ) (C : ℝ)
    (ha : ∀ y, 0 ≤ a y)
    (hc : ∀ y, (Nat.card {x // key x = y} : ℝ) ≤ C) :
    (∑ x, a (key x)) ≤ C * ∑ y, a y := by
  rw [Finset.mul_sum]
  apply sum_le_of_fiber_sums key
  intro y
  calc
    _ = ∑ _x : {x // key x = y}, a y := by
      apply Finset.sum_congr rfl
      intro x _
      rw [x.property]
    _ = (Fintype.card {x // key x = y} : ℝ) * a y := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by simpa only [Nat.card_eq_fintype_card] using hc y) (ha y)

private lemma divisor_cube_on_scale (A C₀ δ : ℝ) (hA : 1 ≤ A)
    (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D : ℝ), 2 ≤ D → ∀ r : NonzeroIdeal,
      q r ≤ A * D ^ C₀ → (idealDivisorCount r : ℝ) ^ 3 ≤ K * D ^ δ := by
  have hp : 0 < δ / C₀ := div_pos hδ (zero_lt_one.trans_le hC₀)
  obtain ⟨K, hK, h⟩ := ZCount.divisor_power_bound 3 (δ / C₀) (by norm_num) hp
  refine ⟨K * A ^ (δ / C₀), by positivity, ?_⟩
  intro D hD r hr
  have hDp : 0 < D := by linarith
  calc
    _ ≤ K * q r ^ (δ / C₀) := by
      rw [← Real.rpow_natCast _ 3]
      exact h r
    _ ≤ K * (A * D ^ C₀) ^ (δ / C₀) := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr hp.le) hK.le
    _ = _ := by
      rw [Real.mul_rpow (by linarith : 0 ≤ A) (by positivity), ← Real.rpow_mul hDp.le,
        show C₀ * (δ / C₀) = δ by field_simp]
      ring

private lemma reciprocal_on_scale (A C₀ δ : ℝ) (hA : 1 ≤ A)
    (hC₀ : 1 ≤ C₀) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (D V : ℝ), 2 ≤ D → 1 ≤ V → V ≤ A * D ^ C₀ →
      (∑ᶠ r : idealsUpTo V, (q r.val)⁻¹) ≤ K * D ^ δ := by
  obtain ⟨C, hC, hs⟩ := ZCount.reciprocal_sum_bound
  let B := 2 + A
  have hB : 0 < B := by dsimp [B]; linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg (by dsimp [B]; linarith)
  refine ⟨C * (1 + Real.log B + C₀ / δ), by positivity, ?_⟩
  intro D V hD hV hVD
  have hDp : 0 < D := by linarith
  have he := Real.one_le_rpow (by linarith : 1 ≤ D) (by linarith : 0 ≤ C₀)
  have he' := Real.one_le_rpow (by linarith : 1 ≤ D) hδ.le
  have hV' : 2 + V ≤ B * D ^ C₀ := by
    dsimp [B]
    nlinarith
  have hlog := Real.log_le_log (by linarith : 0 < 2 + V) hV'
  rw [Real.log_mul hB.ne' (Real.rpow_pos_of_pos hDp C₀).ne', Real.log_rpow hDp] at hlog
  calc
    _ ≤ C * Real.log (2 + V) := hs V hV
    _ ≤ C * (Real.log B + C₀ * Real.log D) := mul_le_mul_of_nonneg_left hlog hC.le
    _ ≤ C * (Real.log B * D ^ δ + C₀ * (D ^ δ / δ)) := by
      gcongr
      · exact le_mul_of_one_le_right hlogB he'
      · exact Real.log_le_rpow_div hDp.le hδ
    _ = C * (Real.log B + C₀ / δ) * D ^ δ := by ring
    _ ≤ _ := by gcongr; linarith

set_option maxHeartbeats 1400000 in
private lemma transformed_fiber_band
    (hfiber : fiberBoundStatement) (hreindex : reindexStatement)
    (I : CompactRatios) (m : ℕ) (Φ : ℝ → ℝ) (f : SchwartzMap ℂ ℂ)
    (CΦ cI : ℝ) (hf : FirstPoissonSpec.BandlimitedMajorant Φ f CΦ) (hcI : 0 < cI) :
    ∃ K : ℝ, 0 < K ∧
    ∀ {M : NonzeroIdeal} {hm : M.val ≤ principal 3}
      (S : Set (Ideal Integer)) (ξ : Character M hm)
      (hS : ∀ p ∈ S, Ideal.IsPrime p)
      (H L F T : ℝ), 0 < H → 0 < L → 0 < F → 0 < T →
      ∀ (U : ℝ → ℂ) (B : ℝ), ContDiff ℝ ∞ U →
        Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper) →
        0 ≤ B → HasCjBound (2 * m + 4) univ U B →
      ∀ (r : NonzeroIdeal) (P N E : ℝ), 1 ≤ P → 0 ≤ N → 0 ≤ E →
      let X := L / (q r * P)
      let Y := H * L / (T * F * q r ^ 2)
      (∀ W : ℝ → ℂ, smoothSupported (shorterWindow I) W → HasCjBound m univ W 1 →
        excludedEnergyValue S ξ W (4 * I.upper) Y X P r ≤ N) →
      ∀ {α : Type} [Fintype α]
        (a : α → transformedRows S I.upper H L F T), Function.Injective a →
        (∀ i, (a i).val.2.1 = r) →
        (∀ i, InDyadicBand P (q (a i).val.2.2)) →
        (∀ i, (idealDivisorCount (a i).val.2.2 : ℝ)^3 ≤ E) →
        (∑ i, ‖transformedRowTerm S f U I.upper cI H L F T ξ (a i)‖) ≤
          ((idealDivisorCount r : ℝ) * E) * (K * B ^ 2 * ((X * P) * N)) := by
  obtain ⟨K, hK, hsep⟩ := dyadic_twist_sum I m Φ f CΦ cI hf hcI.le
  refine ⟨K, hK, ?_⟩
  intro M hm S ξ hS H L F T hH hL hF hT U B hU hs hB hd r P N E hP hN hE
    X Y hunit α fi a ha hr hband hdiv
  have hX : 0 < X := div_pos hL (mul_pos (zero_lt_one.trans_le (idealNorm_ge_one r))
    (zero_lt_one.trans_le hP))
  let R := outerIndices S P × rowIndices Y
  let A := columnIndices S ((4 * I.upper) * X) (fun _ => True)
  letI : Fintype (outerIndices S P) :=
    ((ZCount.ideals_up_to_finite (2 * P)).subset (fun _ h => h.2.2.le)).fintype
  letI : Fintype (rowIndices Y) := (rows_finite Y (by dsimp [Y]; positivity)).fintype
  letI : Fintype R := inferInstanceAs (Fintype (outerIndices S P × rowIndices Y))
  let p (i : α) : R :=
    (⟨(a i).val.2.2, (transformed_good hreindex S I.upper H L F T cI hS hH hL hF hT hcI (a i)).2,
        hband i⟩,
      ⟨(a i).val.1.frequency, by
        have h := (a i).property.2.2
        rw [hr i] at h
        exact h⟩)
  let G (h : R) := ‖∑ᶠ i : A, ∑ᶠ j : A,
      multiplier ξ r h.1.val h.2.val i.val * star (multiplier ξ r h.1.val h.2.val j.val) *
        bandKernel f U cI T F H L X r h.1.val h.2.val (join (q i.val / X) (q j.val / X))‖
  have heq (i : α) : ‖transformedRowTerm S f U I.upper cI H L F T ξ (a i)‖ = G (p i) := by
    have hb : 1 ≤ X / (L / (q (a i).val.2.1 * q (a i).val.2.2)) := by
      rw [hr i, show X / (L / (q r * q (a i).val.2.2)) = q (a i).val.2.2 / P by
        dsimp [X]
        field_simp [ne_of_gt (zero_lt_one.trans_le (idealNorm_ge_one r))]]
      exact (le_div_iff₀ (zero_lt_one.trans_le hP)).mpr (by simpa using (hband i).1)
    rw [transformedRowTerm_enlarge I S f U hs cI H L F T X hL hX ξ (a i) hb]
    simp only [G, p, hr, A]
  have hfib (y : R) : (Nat.card {i // p i = y} : ℝ) ≤ (idealDivisorCount r : ℝ) * E := by
    let J := fiber S I.upper L r y.1.val y.2.val
    have hJ := hfiber S I.upper L r y.1.val y.2.val
    letI : Finite J := hJ.1.to_subtype
    have hkey (i : {i // p i = y}) :
        (a i.val).val.2.2 = y.1.val ∧ (a i.val).val.1.frequency = y.2.val := by
      exact ⟨congrArg (fun h : R => h.1.val) i.property,
        congrArg (fun h : R => h.2.val) i.property⟩
    let toFiber (i : {i // p i = y}) : J :=
      ⟨(a i.val).val.1, by
        have h := (a i.val).property.1
        rwa [hr i.val, (hkey i).1, (hkey i).2] at h⟩
    have hinj : Function.Injective toFiber := by
      intro i j he
      apply Subtype.ext
      apply ha
      apply Subtype.ext
      exact Prod.ext (congrArg Subtype.val he)
        (Prod.ext ((hr i.val).trans (hr j.val).symm) ((hkey i).1.trans (hkey j).1.symm))
    by_cases hne : Nonempty {i // p i = y}
    · obtain ⟨i⟩ := hne
      have hb := hdiv i.val
      rw [(hkey i).1] at hb
      have hnat := (Nat.card_le_card_of_injective toFiber hinj).trans hJ.2
      exact (by exact_mod_cast hnat : (Nat.card {i // p i = y} : ℝ) ≤
        (idealDivisorCount r : ℝ) * (idealDivisorCount y.1.val : ℝ) ^ 3).trans
        (mul_le_mul_of_nonneg_left hb (by positivity))
    · haveI : IsEmpty {i // p i = y} := not_nonempty_iff.mp hne
      simp
      positivity
  have hsum := hsep S ξ r H L F T P hH hL hF hT hP U B N hU hs hB hd hN hunit
  change (∑ᶠ h : R, G h) ≤ _ at hsum
  rw [finsum_eq_sum_of_fintype] at hsum
  calc
    _ = ∑ i : α, G (p i) := Finset.sum_congr rfl (fun i _ => heq i)
    _ ≤ ((idealDivisorCount r : ℝ) * E) * ∑ y : R, G y :=
      sum_le_of_fiber_count (α := α) (β := R) p G _ (fun _ => norm_nonneg _) hfib
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

set_option maxHeartbeats 2000000 in
theorem quadratic_bound_conditional
    (hremove : removeExclusionStatement) (hshort : shortBoundStatement)
    (hdecomp : decompositionStatement) (hdiag : diagonalBoundStatement)
    (hfiber : fiberBoundStatement) (hreindex : reindexStatement) : quadraticBoundStatement := by
  intro I moduli S M hm hS hM Φ f CΦ cI C₀ hΦ hcI₀ hC₀ m ε hε
  have hcI₁ : 1 ≤ cI := (le_max_left _ _).trans hcI₀
  have hcI : 0 < cI := zero_lt_one.trans_le hcI₁
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let A₀ := max 1 (2 * I.upper)
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  obtain ⟨Kd, hKd, hd⟩ := hdiag I S f cI C₀ hcI₁ hC₀ ε hε
  obtain ⟨Kb, hKb, hband⟩ := transformed_fiber_band hfiber hreindex I m Φ f CΦ cI hΦ hcI
  obtain ⟨Ke, hKe, hex⟩ := excluded_band_energy hremove hshort I
  obtain ⟨Kτ, hKτ, hτ⟩ := divisor_cube_on_scale A₀ C₀ δ hA₀ hC₀ hδ
  obtain ⟨Kl, hKl, hl⟩ := dyadic_index_bound A₀ C₀ δ hA₀ (by linarith) hδ
  obtain ⟨Kr, hKr, hrec⟩ := reciprocal_on_scale A₀ C₀ δ hA₀ hC₀ hδ
  letI : Finite (Additive (PrimaryResidues M hm)) := (ZFixed.representatives moduli S M hm hS hM).1
  letI : Fintype (Character M hm) := AddChar.instFintype (Additive (PrimaryResidues M hm)) ℂ
  let Cχ : ℝ := Fintype.card (Character M hm)
  let K := cI * Kτ ^ 2 * Kb * Ke
  refine ⟨Kd + Cχ * K * Kl * Kr, by positivity, ?_⟩
  intro D H L F T hD hH hL hF hHT hLFT hTD ξ₁ U B hU hs hB hdU
  have hDp : 0 < D := by linarith
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hFp : 0 < F := zero_lt_one.trans_le hF
  have hT₁ : 1 ≤ T := hH.trans hHT
  have hTp : 0 < T := zero_lt_one.trans_le hT₁
  have hS' (p : Ideal Integer) (hp : p ∈ S) := (hS.2.2.1 p hp).2
  let S₀ := 1 + shorterSupremumValue (M := M) (hm := hm) I S m H L F T
  have hS₀ : 1 ≤ S₀ := le_add_of_nonneg_right (shorterSupremum_nonneg I S m H L F T)
  have hS₀p : 0 ≤ S₀ := zero_le_one.trans hS₀
  have hSup := shorterEnergies_bddAbove (hm := hm) hS hM I m H L F T hHp.le hL hF hT₁
  let V := A₀ * L
  have hV : 1 ≤ V := one_le_mul_of_one_le_of_one_le hA₀ hL
  have hVD : V ≤ A₀ * D ^ C₀ :=
    mul_le_mul_of_nonneg_left (((le_mul_of_one_le_right hLp.le hF).trans hLFT).trans hTD)
      (zero_le_one.trans hA₀)
  let E := Nat.log 2 ⌊V⌋₊ + 1
  have hE : (E : ℝ) ≤ Kl * D ^ δ := by
    have hvn : 1 ≤ ⌊V⌋₊ := Nat.le_floor (by exact_mod_cast hV)
    simpa [E] using hl D hD ⌊V⌋₊ (by omega) ((Nat.floor_le (zero_le_one.trans hV)).trans hVD)
  let R := transformedRows S I.upper H L F T
  letI : Fintype R := (transformedRows_finite hfiber S I.upper H L F T hHp.le hLp.le hFp hTp).fintype
  letI : Fintype (idealsUpTo V) := (ZCount.ideals_up_to_finite V).fintype
  have hsize (a : R) : q a.val.2.1 ≤ V ∧ q a.val.2.2 ≤ V := by
    have hp := a.property.2.1.trans (mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) (2 * I.upper)) hLp.le)
    exact ⟨(le_mul_of_one_le_right (by positivity) (idealNorm_ge_one a.val.2.2)).trans hp,
      (le_mul_of_one_le_left (by positivity) (idealNorm_ge_one a.val.2.1)).trans hp⟩
  let key (a : R) : idealsUpTo V × Fin E :=
    (⟨a.val.2.1, (hsize a).1⟩,
      ⟨Nat.log 2 (idealNorm a.val.2.2), Nat.lt_succ_of_le (Nat.log_mono_right (Nat.le_floor (hsize a).2))⟩)
  let factor := K * (D ^ δ) ^ 2 * T * S₀ * B ^ 2
  have hfactor : 0 ≤ factor := by positivity
  let c (a : R) := cI * T * q a.val.2.1 / L ^ 2
  have hχsum (ξ : Character M hm) :
      (∑ a : R, c a * ‖transformedRowTerm S f U I.upper cI H L F T ξ a‖) ≤
        K * Kl * Kr * D ^ ε * T * S₀ * B ^ 2 := by
    have hgroup :
        (∑ a : R, c a * ‖transformedRowTerm S f U I.upper cI H L F T ξ a‖) ≤
          ∑ z : idealsUpTo V × Fin E, factor * (q z.1.val)⁻¹ := by
      apply sum_le_of_fiber_sums key
      intro z
      let r := z.1.val
      let P : ℝ := 2 ^ z.2.val
      let X := L / (q r * P)
      let Y := H * L / (T * F * q r ^ 2)
      let α := {a : R // key a = z}
      letI : Fintype α := @Subtype.fintype R (fun a => key a = z) (fun _ => Classical.propDecidable _) _
      let a : α → R := Subtype.val
      have hqr : 0 < q r := zero_lt_one.trans_le (idealNorm_ge_one r)
      have hP : 1 ≤ P := by dsimp [P]; exact one_le_pow₀ (by norm_num)
      have hr (i : α) : (a i).val.2.1 = r :=
        congrArg (fun w : idealsUpTo V × Fin E => w.1.val) i.property
      have hb (i : α) : InDyadicBand P (q (a i).val.2.2) := by
        have he := congrArg (fun w : idealsUpTo V × Fin E => w.2.val) i.property
        change Nat.log 2 (idealNorm (a i).val.2.2) = z.2.val at he
        change InDyadicBand ((2 : ℝ) ^ z.2.val) _
        rw [← he]
        exact idealNorm_dyadic (a i).val.2.2
      by_cases he : Nonempty α
      · obtain ⟨i⟩ := he
        have hcut := (a i).property.2.2
        rw [hr i] at hcut
        have hbs := band_scales hHp hLp hF hTp hHT (idealNorm_ge_one r) hP
          (show InDyadicBand (q r) (q r) from ⟨le_rfl, by linarith⟩) (hb i)
          (qElement_ge_one hcut.1) hcut.2
        rcases hbs with ⟨hX, hY, hY', hnorm, hXL, hrat, hrat', hYX, _, _⟩
        have hnorm' : X * P = L / q r := hnorm
        let N := Ke * (idealDivisorCount r : ℝ)^2 * (X * P) * S₀
        have hrGood : GoodSquarefree S r :=
          hr i ▸ (transformed_good hreindex S I.upper H L F T cI hS' hHp hLp hFp hTp hcI (a i)).1
        have hunit (W : ℝ → ℂ) (hW : smoothSupported (shorterWindow I) W)
            (hWd : HasCjBound m univ W 1) :
            excludedEnergyValue S ξ W (4 * I.upper) Y X P r ≤ N :=
          hex moduli S M hm hS hM m H L F T Y X P hSup hY hX hP hY' hXL hrat' hYX ξ W r hrGood hW hWd
        have hBnd := hband S ξ hS' H L F T hHp hLp hFp hTp U B hU hs hB hdU
          r P N (Kτ * D ^ δ) hP (by dsimp [N]; positivity) (by positivity) hunit
          a Subtype.val_injective hr hb (fun j => hτ D hD _ ((hsize (a j)).2.trans hVD))
        have hτr := hτ D hD r (z.1.property.trans hVD)
        change (∑ j : α, c (a j) * ‖transformedRowTerm S f U I.upper cI H L F T ξ (a j)‖) ≤ _
        have hc (j : α) : c (a j) = cI * T * q r / L ^ 2 := by simp [c, hr]
        simp_rw [hc, ← Finset.mul_sum]
        apply (mul_le_mul_of_nonneg_left hBnd (by positivity)).trans
        change (cI * T * q r / L ^ 2) *
          ((idealDivisorCount r : ℝ) * (Kτ * D ^ δ) * (Kb * B ^ 2 * ((X * P) * N))) ≤ _
        dsimp [N]
        rw [hnorm']
        calc
          _ = (idealDivisorCount r : ℝ)^3 *
              (cI * T / q r * (Kτ * D ^ δ) * Kb * B ^ 2 * Ke * S₀) := by
            field_simp
          _ ≤ (Kτ * D ^ δ) * (cI * T / q r * (Kτ * D ^ δ) * Kb * B ^ 2 * Ke * S₀) :=
            mul_le_mul_of_nonneg_right hτr (by positivity)
          _ = _ := by dsimp [factor, K, r]; ring
      · haveI : IsEmpty α := not_nonempty_iff.mp he
        change (∑ j : α, _) ≤ _
        simpa using (mul_nonneg hfactor (inv_nonneg.mpr hqr.le))
    have hRsum : (∑ r : idealsUpTo V, (q r.val)⁻¹) ≤ Kr * D ^ δ := by
      rw [← finsum_eq_sum_of_fintype]
      exact hrec D V hD hV hVD
    apply hgroup.trans
    calc
      _ = factor * (E : ℝ) * ∑ r : idealsUpTo V, (q r.val)⁻¹ := by
        rw [Fintype.sum_prod_type]
        simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
      _ ≤ factor * (Kl * D ^ δ) * (Kr * D ^ δ) := by gcongr
      _ = _ := by
        have heq : D ^ ε = D ^ δ * D ^ δ * D ^ δ * D ^ δ := by
          rw [show ε = δ + δ + δ + δ by dsimp [δ]; ring]
          simp only [Real.rpow_add hDp]
        rw [heq]
        dsimp [factor]
        ring
  have hmain := quadratic_le_diagonal_add_row_norms hdecomp hfiber I moduli S M hm hS hM
    Φ f CΦ cI hΦ hcI₀ H L F T hH hL hF hHT hLFT ξ₁ U hU hs
  apply hmain.trans
  change |diagonal S f U I.upper cI T H L F| +
    (∑ᶠ a : R, ∑ᶠ ξ : Character M hm,
      c a * ‖transformedRowTerm S f U I.upper cI H L F T ξ a‖) ≤ _
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  have hdi := hd D H L F T hD hH hL hF hHT hLFT hTD U B hB (bound_zero hdU)
  have hdc : Kd * D ^ ε * T * B ^ 2 ≤ Kd * D ^ ε * T * S₀ * B ^ 2 := by
    conv_lhs => rw [← mul_one (Kd * D ^ ε * T)]
    gcongr
  calc
    _ ≤ Kd * D ^ ε * T * S₀ * B ^ 2 +
      ∑ _ξ : Character M hm, K * Kl * Kr * D ^ ε * T * S₀ * B ^ 2 :=
      add_le_add (hdi.trans hdc) (Finset.sum_le_sum (fun ξ _ => hχsum ξ))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [Cχ]; ring

/-- Assemble the transfer once the two Poisson estimates have been established. -/
lemma transfer_of_poisson_bounds
    (hfirst : FirstPoissonSpec.transferStatement)
    (hsecond : quadraticBoundStatement) : ReduceZSpec.transferStatement := by
  intro I moduli S M hm hS hM C₀ hC₀ m ε hε
  obtain ⟨Φ, f, CΦ, hf⟩ := Radial.majorant
  let cI := max 1 (4 * CΦ * I.upper ^ 2)
  have hδ : 0 < ε / 2 := by linarith
  obtain ⟨K₁, hK₁, h₁⟩ := hfirst I moduli S M hm hS hM Φ f CΦ cI C₀ hf
    le_rfl hC₀ (2 * m + 4) (ε / 2) hδ
  obtain ⟨K₂, hK₂, h₂⟩ := hsecond I moduli S M hm hS hM Φ f CΦ cI C₀ hf
    le_rfl hC₀ m (ε / 2) hδ
  refine ⟨K₁ * (1 + K₂), by positivity, ?_⟩
  intro D H L F totalScale hD hH hL hF hHT hLFT hTD ξ W B hW hB hdW
  let s := shorterSupremumValue (M := M) (hm := hm) I S m H L F totalScale
  let T := totalScale * (1 + s)
  let δ := ε / 2
  have hs : 0 ≤ s := shorterSupremum_nonneg I S m H L F totalScale
  have hDpos : 0 < D := by linarith
  have hDδ : 1 ≤ D ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hT : 0 ≤ T := mul_nonneg (by linarith) (by linarith)
  have hHT' : H ≤ T := hHT.trans
    (le_mul_of_one_le_right (by linarith) (by linarith))
  have hQ (ξ₁ : Character M hm) (U : ℝ → ℂ) (hc : ContDiff ℝ ∞ U)
      (hu : Function.support U ⊆ Icc (I.lower / 2) (2 * I.upper))
      (hd : HasCjBound (2 * m + 4) univ U 1) :
      FirstPoissonSpec.quadraticFormValue S ξ₁ Φ U I.upper cI totalScale H L F ≤
        K₂ * D ^ δ * T := by
    simpa only [one_pow, mul_one, mul_assoc] using
      h₂ D H L F totalScale hD hH hL hF hHT hLFT hTD ξ₁ U 1 hc hu zero_le_one hd
  have hdW' : HasCjBound (2 * (2 * m + 4) + 4) univ W B := by
    rwa [show 2 * (2 * m + 4) + 4 = 4 * m + 12 by omega]
  have henergy := h₁ D H L F totalScale hD hH hL hF hHT hLFT hTD
    (K₂ * D ^ δ * T) hQ ξ W B hW.1 hW.2 hB hdW'
  have hmajor : H + K₂ * D ^ δ * T ≤ (1 + K₂) * (D ^ δ * T) := by
    have hb := hHT'.trans (le_mul_of_one_le_left hT hDδ)
    linarith
  calc
    _ ≤ K₁ * D ^ δ * (H + K₂ * D ^ δ * T) * B ^ 2 := henergy
    _ ≤ K₁ * D ^ δ * ((1 + K₂) * (D ^ δ * T)) * B ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmajor (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [show ε = δ + δ by dsimp [δ]; ring, Real.rpow_add hDpos]
      dsimp only [T]
      ring

theorem quadratic_bound : quadraticBoundStatement :=
  quadratic_bound_conditional Rows.remove_exclusion Rows.short_bound
    SecondPoisson.decomposition SecondPoisson.diagonalBound
    SecondPoisson.fiberBound SecondPoisson.reindex

theorem transfer : ReduceZSpec.transferStatement :=
  transfer_of_poisson_bounds FirstPoisson.transfer quadratic_bound

end
end LocalUniformity.Eisenstein.ReduceZ
