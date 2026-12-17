import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.ModulusLoss
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.Mertens
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.PSeries

open Finset
open scoped BigOperators

namespace ComplexShiftLimits

noncomputable section

private def prefixMean (N : ℕ) (F : ℕ → ℝ) : ℝ :=
  (∑ n ∈ Icc 1 N, F n) / N

private theorem mean_const {N : ℕ} (hN : 0 < N) (c : ℝ) :
    prefixMean N (fun _ => c) = c := by
  have hn : (N : ℝ) ≠ 0 := by positivity
  simp [prefixMean, Nat.card_Icc, hn]

private theorem mean_mono (N : ℕ) {F G : ℕ → ℝ} (h : ∀ n, F n ≤ G n) :
    prefixMean N F ≤ prefixMean N G :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (by positivity)

private theorem mean_add (N : ℕ) (F G : ℕ → ℝ) :
    prefixMean N (fun n => F n + G n) = prefixMean N F + prefixMean N G := by
  simp [prefixMean, sum_add_distrib, add_div]

private theorem mean_sub (N : ℕ) (F G : ℕ → ℝ) :
    prefixMean N (fun n => F n - G n) = prefixMean N F - prefixMean N G := by
  simp [prefixMean, sum_sub_distrib, sub_div]

private theorem mean_mul (N : ℕ) (c : ℝ) (F : ℕ → ℝ) :
    prefixMean N (fun n => c * F n) = c * prefixMean N F := by
  rw [prefixMean, ← mul_sum, mul_div_assoc, prefixMean]

private theorem mean_sum {ι : Type*} (N : ℕ) (s : Finset ι) (F : ι → ℕ → ℝ) :
    prefixMean N (fun n => ∑ i ∈ s, F i n) = ∑ i ∈ s, prefixMean N (F i) := by
  simp only [prefixMean, ← sum_div]
  rw [sum_comm]

private def divides (a : ℕ) (b : ℤ) (d n : ℕ) : ℝ :=
  if (d : ℤ) ∣ (a : ℤ) * (n : ℤ) + b then 1 else 0

private theorem affine_dvd_iff {a d : ℕ} (h : a.Coprime d) (b x : ℤ) :
    ((d : ℤ) ∣ (a : ℤ) * x + b) ↔ (d : ℤ) ∣ x + a.gcdA d * b := by
  have hz := Nat.gcd_eq_gcd_ab a d
  change a.gcd d = 1 at h
  rw [h, Nat.cast_one] at hz
  constructor
  · intro hx
    have hid : x + a.gcdA d * b =
        a.gcdA d * ((a : ℤ) * x + b) + (d : ℤ) * (a.gcdB d * x) := by
      linear_combination x * hz
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right _ _)
  · intro hx
    have hid : (a : ℤ) * x + b =
        (a : ℤ) * (x + a.gcdA d * b) + (d : ℤ) * (a.gcdB d * b) := by
      linear_combination b * hz
    rw [hid]
    exact dvd_add (dvd_mul_of_dvd_right hx _) (dvd_mul_right _ _)

private theorem ediv_step (x d : ℤ) (hd : 0 < d) :
    (if d ∣ x then (1 : ℤ) else 0) = x / d - (x - 1) / d := by
  have he := Int.mul_ediv_add_emod x d
  rw [mul_comm d] at he
  have hl := Int.emod_nonneg x hd.ne'
  have hu := Int.emod_lt_of_pos x hd
  simp only [Int.dvd_iff_emod_eq_zero]
  split_ifs with h
  · have hh : (x - 1) / d = x / d - 1 := by
      apply (Int.ediv_eq_iff_of_pos hd).2
      rw [sub_mul, one_mul]
      omega
    omega
  · have hh : (x - 1) / d = x / d := by
      apply (Int.ediv_eq_iff_of_pos hd).2
      omega
    omega

/-- Counting a single affine congruence differs from its uniform density by at most `1/N`. -/
private theorem mean_divides {a d N : ℕ} (b : ℤ) (hd : 0 < d) (hN : 0 < N)
    (hc : a.Coprime d) :
    |prefixMean N (divides a b d) - 1 / (d : ℝ)| ≤ 1 / (N : ℝ) := by
  let r := a.gcdA d * b
  let g : ℕ → ℤ := fun n => ((n : ℤ) + r) / (d : ℤ)
  have hstep (n : ℕ) : divides a b d (n + 1) = (g (n + 1) - g n : ℤ) := by
    unfold divides
    simp only [affine_dvd_iff hc]
    have he := ediv_step (((n + 1 : ℕ) : ℤ) + r) (d : ℤ) (by exact_mod_cast hd)
    have he' : ((n + 1 : ℕ) : ℤ) + r - 1 = (n : ℤ) + r := by push_cast; ring
    rw [he'] at he
    change (if (d : ℤ) ∣ ((n + 1 : ℕ) : ℤ) + r then 1 else 0) = _
    have heR := congrArg (fun x : ℤ => (x : ℝ)) he
    simpa only [Int.cast_ite, Int.cast_one, Int.cast_zero] using heR
  have hs : (∑ n ∈ Icc 1 N, divides a b d n) = (g N - g 0 : ℤ) := by
    rw [show Icc 1 N = Ico 1 (N + 1) by ext; simp, sum_Ico_eq_sum_range]
    simp only [Nat.add_sub_cancel]
    simp_rw [Nat.add_comm 1, hstep]
    rw [← Int.cast_sum, sum_range_sub]
  have hd' : (0 : ℝ) < d := by positivity
  have hN' : (0 : ℝ) < N := by positivity
  have hrem (n : ℕ) :
      (d : ℝ) * (g n : ℝ) + ((((n : ℤ) + r) % (d : ℤ) : ℤ) : ℝ) = n + r := by
    exact_mod_cast Int.mul_ediv_add_emod ((n : ℤ) + r) (d : ℤ)
  have hbounds (n : ℕ) :
      0 ≤ ((((n : ℤ) + r) % (d : ℤ) : ℤ) : ℝ) ∧
        ((((n : ℤ) + r) % (d : ℤ) : ℤ) : ℝ) < d := by
    constructor
    · exact_mod_cast Int.emod_nonneg ((n : ℤ) + r) (by exact_mod_cast hd.ne')
    · exact_mod_cast Int.emod_lt_of_pos ((n : ℤ) + r) (by exact_mod_cast hd)
  have hl := (hbounds N).2.le
  have hu := (hbounds 0).2.le
  have hl' := (hbounds 0).1
  have hu' := (hbounds N).1
  have h₁ := hrem N
  have h₀ := hrem 0
  norm_num at h₀
  simp only [Nat.cast_zero, zero_add] at hl' hu
  have hdiff : |(d : ℝ) * ((g N : ℝ) - (g 0 : ℝ)) - N| ≤ d := by
    rw [abs_le]
    constructor <;> nlinarith
  rw [prefixMean, hs, Int.cast_sub, show ((g N : ℝ) - (g 0 : ℝ)) / N - 1 / d =
      ((d : ℝ) * ((g N : ℝ) - (g 0 : ℝ)) - N) / (d * N) by
        field_simp]
  rw [abs_div, abs_of_pos (mul_pos hd' hN')]
  calc
    _ ≤ (d : ℝ) / (d * N) := div_le_div_of_nonneg_right hdiff (by positivity)
    _ = _ := by field_simp


private theorem divides_mul {p q a : ℕ} (h : p.Coprime q) (b : ℤ) (n : ℕ) :
    divides a b p n * divides a b q n = divides a b (p * q) n := by
  let m := (a : ℤ) * (n : ℤ) + b
  have hd : ((↑(p * q) : ℤ) ∣ m) ↔ ((p : ℤ) ∣ m) ∧ ((q : ℤ) ∣ m) := by
    rw [← Int.dvd_natAbs (a := ((p * q : ℕ) : ℤ)) (b := m),
      ← Int.dvd_natAbs (a := (p : ℤ)) (b := m), ← Int.dvd_natAbs (a := (q : ℤ)) (b := m)]
    simp only [Int.natCast_dvd_natCast]
    exact ⟨fun hm => ⟨dvd_trans (dvd_mul_right _ _) hm, dvd_trans (dvd_mul_left _ _) hm⟩,
      fun ⟨hp, hq⟩ => h.mul_dvd_of_dvd_of_dvd hp hq⟩
  simp only [divides, ← show m = (a : ℤ) * (n : ℤ) + b from rfl, hd]
  by_cases hp : (p : ℤ) ∣ m <;> by_cases hq : (q : ℤ) ∣ m <;> simp [hp, hq]

/-- The centered second moment uses the diagonal Bernoulli contribution and the errors
in the first and second moments of the indicators. -/
private theorem centeredMoment {N : ℕ} (hN : 0 < N) (s : Finset ℕ)
    (I : ℕ → ℕ → ℝ) (w c : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e)
    (hw : ∀ p, 0 ≤ w p ∧ w p ≤ 1) (hc : ∀ p ∈ s, 0 ≤ c p ∧ c p ≤ 1 / 2)
    (hsq : ∀ p n, I p n * I p n = I p n)
    (hfirst : ∀ p ∈ s, |prefixMean N (I p) - c p| ≤ e)
    (hsecond : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      |prefixMean N (fun n => I p n * I q n) - c p * c q| ≤ e) :
    prefixMean N (fun n => ((∑ p ∈ s, w p * I p n) - ∑ p ∈ s, w p * c p)^2) ≤
      (∑ p ∈ s, w p * c p) + (s.card : ℝ)^2 * (3 * e) := by
  let J := fun p n => I p n - c p
  have hpair (p q : ℕ) :
      prefixMean N (fun n => J p n * J q n) =
        prefixMean N (fun n => I p n * I q n) - c q * prefixMean N (I p) -
        c p * prefixMean N (I q) + c p * c q := by
    have h (n : ℕ) : J p n * J q n =
        I p n * I q n - c q * I p n - c p * I q n + c p * c q := by dsimp [J]; ring
    simp_rw [h, mean_add, mean_sub, mean_mul, mean_const hN]
  have hbound (p) (hp : p ∈ s) (q) (hq : q ∈ s) :
      w p * w q * prefixMean N (fun n => J p n * J q n) ≤
        (if p = q then w p * c p else 0) + 3 * e := by
    have hwp := hw p
    have hwq := hw q
    have hwprod : 0 ≤ w p * w q := mul_nonneg hwp.1 hwq.1
    have hwle : w p * w q ≤ 1 := by
      simpa using mul_le_mul hwp.2 hwq.2 hwq.1 (zero_le_one : (0 : ℝ) ≤ 1)
    have hcp := hc p hp
    have hcq := hc q hq
    have hp' := abs_le.mp (hfirst p hp)
    have hq' := abs_le.mp (hfirst q hq)
    by_cases hpq : p = q
    · subst q
      rw [ite_eq_left rfl]
      have hid : prefixMean N (fun n => J p n * J p n) =
          (1 - 2 * c p) * (prefixMean N (I p) - c p) + c p * (1 - c p) := by
        rw [hpair]
        simp_rw [hsq]
        ring
      have hdiag : prefixMean N (fun n => J p n * J p n) ≤ c p + e := by
        rw [hid]
        have hh := mul_le_mul_of_nonneg_left hp'.2 (show 0 ≤ 1 - 2 * c p by linarith)
        nlinarith [mul_nonneg hcp.1 he, sq_nonneg (c p)]
      refine (mul_le_mul_of_nonneg_left hdiag hwprod).trans ?_
      calc
        _ = w p * (w p * c p) + (w p * w p) * e := by ring
        _ ≤ 1 * (w p * c p) + 1 * e :=
          add_le_add (mul_le_mul_of_nonneg_right hwp.2 (mul_nonneg hwp.1 hcp.1))
            (mul_le_mul_of_nonneg_right hwle he)
        _ ≤ _ := by linarith
    · rw [ite_eq_right hpq]
      have hcross : prefixMean N (fun n => J p n * J q n) ≤ 3 * e := by
        rw [hpair]
        have h := (abs_le.mp (hsecond p hp q hq hpq)).2
        have hl := mul_le_mul_of_nonneg_left hp'.1 hcq.1
        have hr := mul_le_mul_of_nonneg_left hq'.1 hcp.1
        nlinarith [mul_nonneg (show 0 ≤ 1 - c p by linarith) he,
          mul_nonneg (show 0 ≤ 1 - c q by linarith) he]
      exact (mul_le_mul_of_nonneg_left hcross hwprod).trans (by
        simpa using mul_le_mul_of_nonneg_right hwle (show 0 ≤ 3 * e by positivity))
  have hexpand (n : ℕ) :
      ((∑ p ∈ s, w p * I p n) - ∑ p ∈ s, w p * c p)^2 =
        ∑ p ∈ s, ∑ q ∈ s, (w p * w q) * (J p n * J q n) := by
    rw [← sum_sub_distrib, sq, sum_mul_sum]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by dsimp [J]; ring
  simp_rw [hexpand, mean_sum, mean_mul]
  refine (sum_le_sum fun p hp => sum_le_sum fun q hq => hbound p hp q hq).trans ?_
  have hrow (p : ℕ) (hp : p ∈ s) :
      (∑ q ∈ s, ((if p = q then w p * c p else 0) + 3 * e)) =
        w p * c p + (s.card : ℝ) * (3 * e) := by
    rw [sum_add_distrib, sum_eq_single p]
    · simp [sum_const, nsmul_eq_mul]
    · intro q _ hq; simp [Ne.symm hq]
    · simp [hp]
  rw [sum_congr rfl hrow, sum_add_distrib]
  simp only [sum_const, nsmul_eq_mul]
  apply le_of_eq
  ring


private def primeWeight (f : ShiftSpec.Positive → ℂ) (p : ℕ) : ℝ :=
  1 - ‖f ⟨max p 1, by omega⟩‖

private theorem weight_bounds {f : ShiftSpec.Positive → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1)
    (p : ℕ) : 0 ≤ primeWeight f p ∧ primeWeight f p ≤ 1 :=
  ⟨sub_nonneg.mpr (hf _), sub_le_self _ (norm_nonneg _)⟩

private theorem affineNorm_bounds {a : ShiftSpec.Positive} {b : ℤ}
    {f : ShiftSpec.Positive → ℂ} (hf : ∀ m, ‖f m‖ ≤ 1) (n : ℕ) :
    0 ≤ ModulusLossSpec.affineNorm a b f n ∧ ModulusLossSpec.affineNorm a b f n ≤ 1 := by
  unfold ModulusLossSpec.affineNorm
  dsimp only
  split
  · exact ⟨norm_nonneg _, hf _⟩
  · norm_num

/-- Only prime factors occurring to the first power contribute to this bound. -/
private theorem exponential_bound (a : ShiftSpec.Positive) (b : ℤ)
    (f : ShiftSpec.Positive → ℂ) (hmul : ShiftSpec.IsMultiplicative f) (hone : f 1 = 1)
    (hf : ∀ m, ‖f m‖ ≤ 1) (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (n : ℕ) :
    ModulusLossSpec.affineNorm a b f n ≤
      Real.exp (-(∑ p ∈ s, primeWeight f p *
        (divides a b p n - divides a b (p^2) n))) := by
  unfold ModulusLossSpec.affineNorm
  dsimp only
  split <;> rename_i h
  swap
  · positivity
  let m := ((a : ℕ) * (n : ℤ) + b : ℤ).toNat
  have hpos : 0 < m := Int.pos_iff_toNat_pos.mp h
  have hm : (m : ℤ) = (a : ℕ) * (n : ℤ) + b := Int.toNat_of_nonneg h.le
  let g : ℕ → ℂ := fun k => f ⟨max k 1, by omega⟩
  have hg (k : ℕ) (hk : 0 < k) : g k = f ⟨k, hk⟩ := by
    apply congrArg f
    apply Subtype.ext
    exact max_eq_left (by omega)
  have hgmul (i j : ℕ) (hij : i.Coprime j) : g (i * j) = g i * g j := by
    by_cases hi : i = 0
    · subst i
      have hj : j = 1 := by simpa using hij
      simp [hj, g, hone]
    by_cases hj : j = 0
    · subst j
      have hi' : i = 1 := by simpa using hij
      simp [hi', g, hone]
    rw [hg i (Nat.pos_of_ne_zero hi), hg j (Nat.pos_of_ne_zero hj),
      hg (i*j) (Nat.mul_pos (Nat.pos_of_ne_zero hi) (Nat.pos_of_ne_zero hj))]
    exact hmul ⟨i, Nat.pos_of_ne_zero hi⟩ ⟨j, Nat.pos_of_ne_zero hj⟩ hij
  have hgone : g 1 = 1 := (hg 1 (by decide)).trans hone
  have hfac := Nat.multiplicative_factorization g hgmul hgone hpos.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hfac
  let z : ℕ → ℝ := fun p => if p ∈ s ∧ m.factorization p = 1 then primeWeight f p else 0
  have hz (p : ℕ) (hp : p ∈ s) :
      primeWeight f p * (divides a b p n - divides a b (p^2) n) = z p := by
    have h₁ : p ∣ m ↔ 1 ≤ m.factorization p :=
      (hs p hp).dvd_iff_one_le_factorization hpos.ne'
    have h₂ : p^2 ∣ m ↔ 2 ≤ m.factorization p :=
      (hs p hp).pow_dvd_iff_le_factorization hpos.ne'
    unfold divides z
    simp only [← hm, Int.natCast_dvd_natCast, h₁, h₂, hp, true_and]
    split_ifs <;> (try omega) <;> ring
  have hsum : (∑ p ∈ s, primeWeight f p *
        (divides a b p n - divides a b (p^2) n)) = ∑ p ∈ m.primeFactors, z p := by
    rw [sum_congr rfl hz]
    let t := s.filter (fun p => m.factorization p = 1)
    have ht : t ⊆ m.primeFactors := by
      intro p hp
      obtain ⟨hps, hpf⟩ := mem_filter.mp hp
      exact (hs p hps).mem_primeFactors
        (((hs p hps).dvd_iff_one_le_factorization hpos.ne').2 (by omega)) hpos.ne'
    have he₁ : ∑ p ∈ t, z p = ∑ p ∈ s, z p :=
      sum_subset (filter_subset _ _) (by intro p hp hpt; simp_all [t, z])
    have he₂ : ∑ p ∈ t, z p = ∑ p ∈ m.primeFactors, z p :=
      sum_subset ht (by intro p _ hpt; exact ite_eq_right (fun h => hpt (mem_filter.mpr h)))
    exact he₁.symm.trans he₂
  rw [hsum, ← sum_neg_distrib, Real.exp_sum]
  change ‖f ⟨m, hpos⟩‖ ≤ _
  rw [← hg m hpos, hfac, norm_prod]
  apply prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro p hp
  unfold z
  split_ifs with hzp
  · rw [hzp.2, pow_one]
    have h := Real.add_one_le_exp (-primeWeight f p)
    change ‖g p‖ ≤ Real.exp (-primeWeight f p)
    change - (1 - ‖g p‖) + 1 ≤ _ at h
    linarith
  · simp only [neg_zero, Real.exp_zero]
    exact hf _


private theorem smallPrimeLoss {δ : ℝ} (hδ : 0 < δ)
    (a : ShiftSpec.Positive) (b : ℤ) (N : ℕ) (hN : 0 < N)
    (f : ShiftSpec.Positive → ℂ) (hm : ShiftSpec.IsMultiplicative f) (h₁ : f 1 = 1)
    (hf : ∀ m, ‖f m‖ ≤ 1) (hmean : δ ≤ prefixMean N (ModulusLossSpec.affineNorm a b f))
    (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ ¬p ∣ (a : ℕ)) (hcard : s.card^2 ≤ N) :
    (∑ p ∈ s, primeWeight f p / (p : ℝ)) ≤
      (1 + ((∑' p : ℕ, 1 / (p : ℝ)^2) + 1) + (δ / 2) * 3 + 1 / (2 * δ)) / (δ / 2) := by
  let w := primeWeight f
  let c : ℕ → ℝ := fun p => 1 / (p : ℝ)
  let I := fun p => divides a b p
  let F := ModulusLossSpec.affineNorm a b f
  let Y := fun n => ∑ p ∈ s, w p * I p n
  let W := fun n => ∑ p ∈ s, w p * I (p^2) n
  let S := ∑ p ∈ s, w p * c p
  let K := (∑' p : ℕ, 1 / (p : ℝ)^2) + 1
  have hN' : (0 : ℝ) < N := by positivity
  have hp (p) (hp : p ∈ s) := (hs p hp).1
  have hcop (p) (hps : p ∈ s) : (a : ℕ).Coprime p :=
    ((hp p hps).coprime_iff_not_dvd.2 (hs p hps).2).symm
  have herr (p : ℕ) (hps : p ∈ s) :
      |prefixMean N (I p) - c p| ≤ 1 / (N : ℝ) :=
    mean_divides b (hp p hps).pos hN (hcop p hps)
  have hvar : prefixMean N (fun n => (Y n - S)^2) ≤ S + 3 := by
    have hh := centeredMoment hN s I w c (1 / (N : ℝ)) (by positivity)
      (weight_bounds hf)
      (fun p hps => ⟨by positivity, by
        dsimp [c]
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (hp p hps).two_le)⟩)
      (fun p n => by dsimp [I, divides]; split <;> norm_num)
      herr
      (fun p hps q hqs hpq => by
        have hcprod := (hcop p hps).mul_right (hcop q hqs)
        have h := mean_divides b (Nat.mul_pos (hp p hps).pos (hp q hqs).pos) hN hcprod
        dsimp [I, c]
        simp_rw [divides_mul ((Nat.coprime_primes (hp p hps) (hp q hqs)).2 hpq)]
        simpa [Nat.cast_mul, one_div_mul_one_div, mul_comm] using h)
    refine hh.trans (add_le_add_right ?_ S)
    have hc : (s.card : ℝ)^2 ≤ N := by exact_mod_cast hcard
    have hb : (s.card : ℝ)^2 / N ≤ 1 := (div_le_one hN').2 hc
    calc
      _ = 3 * ((s.card : ℝ)^2 / N) := by ring
      _ ≤ 3 := by linarith
  have hW : prefixMean N W ≤ K := by
    have hcard' : s.card ≤ N := by nlinarith [Nat.le_mul_self s.card]
    have hW' (p) (hps : p ∈ s) :
        prefixMean N (I (p^2)) ≤ 1 / (p : ℝ)^2 + 1 / (N : ℝ) := by
      have h := mean_divides b (pow_pos (hp p hps).pos 2) hN ((hcop p hps).pow_right 2)
      have h' := sub_le_iff_le_add.mp (abs_le.mp h).2
      simpa [I, Nat.cast_pow, add_comm] using h'
    calc
      _ = ∑ p ∈ s, w p * prefixMean N (I (p^2)) := by simp only [W, mean_sum, mean_mul]
      _ ≤ ∑ p ∈ s, (1 / (p : ℝ)^2 + 1 / (N : ℝ)) := by
        apply sum_le_sum
        intro p hps
        exact (mul_le_mul_of_nonneg_left (hW' p hps) (weight_bounds hf p).1).trans
          (by simpa using mul_le_mul_of_nonneg_right (weight_bounds hf p).2 (by positivity :
            0 ≤ 1 / (p : ℝ)^2 + 1 / (N : ℝ)))
      _ ≤ K := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one_div]
        exact add_le_add
          ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).sum_le_tsum s
            (by intro p _; positivity))
          ((div_le_one hN').2 (by exact_mod_cast hcard'))
  have hS : 0 ≤ S := sum_nonneg (fun p _ => mul_nonneg (weight_bounds hf p).1 (by positivity))
  have hpoint (n : ℕ) :
      S * F n ≤ 1 + W n + ((δ / 2) * (Y n - S)^2 + 1 / (2 * δ)) := by
    have hZ : 0 ≤ Y n - W n := by
      rw [sub_nonneg]
      apply sum_le_sum
      intro p _
      refine mul_le_mul_of_nonneg_left ?_ (weight_bounds hf p).1
      unfold I divides
      split_ifs with hsq hp
      · norm_num
      · exact False.elim (hp (dvd_trans (by rw [Nat.cast_pow]; exact dvd_pow_self _ (by decide)) hsq))
      · norm_num
      · norm_num
    have hE : F n ≤ Real.exp (-(Y n - W n)) := by
      have h := exponential_bound a b f hm h₁ hf s hp n
      simpa only [Y, W, ← sum_sub_distrib, ← mul_sub, F, w, I] using h
    have hprod : (1 + (Y n - W n)) * F n ≤ 1 := by
      have h := mul_le_mul (show 1 + (Y n - W n) ≤ Real.exp (Y n - W n) by
        simpa [add_comm] using Real.add_one_le_exp (Y n - W n)) hE
        (affineNorm_bounds hf n).1 (Real.exp_nonneg _)
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
      exact h
    have hF := affineNorm_bounds hf (a := a) (b := b) n
    have hWn : 0 ≤ W n := sum_nonneg fun p _ => mul_nonneg (weight_bounds hf p).1 (by
      unfold I divides; split <;> norm_num)
    have ha : (S - Y n) * F n ≤ |Y n - S| := by
      calc
        _ ≤ |Y n - S| * F n := mul_le_mul_of_nonneg_right (by simpa only [neg_sub] using neg_le_abs (Y n - S)) hF.1
        _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hF.2 (abs_nonneg (Y n - S))
    have hpen : |Y n - S| ≤ (δ / 2) * (Y n - S)^2 + 1 / (2 * δ) := by
      have hsq := sq_nonneg (δ * |Y n - S| - 1)
      have hsqa : |Y n - S| ^ 2 = (Y n - S)^2 := sq_abs _
      have hh : (|Y n - S| - (δ / 2) * (Y n - S)^2) * (2 * δ) ≤ 1 := by
        nlinarith only [hsq, congrArg (fun x : ℝ => δ^2 * x) hsqa]
      have hh' := (le_div_iff₀ (show 0 < 2 * δ by positivity)).2 hh
      linarith
    have hwF := mul_le_mul_of_nonneg_left hF.2 hWn
    nlinarith [ha.trans hpen, hprod]
  have htotal := mean_mono N hpoint
  simp only [mean_mul, mean_add, mean_const hN] at htotal
  have hlow := mul_le_mul_of_nonneg_left hmean hS
  have hhigh := mul_le_mul_of_nonneg_left hvar (show 0 ≤ δ / 2 by positivity)
  have hfinish : (δ / 2) * S ≤ 1 + K + δ / 2 * 3 + 1 / (2 * δ) := by
    dsimp [F] at htotal
    linarith
  have h : S ≤ (1 + K + δ / 2 * 3 + 1 / (2 * δ)) / (δ / 2) :=
    (le_div_iff₀ (show 0 < δ / 2 by positivity)).2 (by rw [mul_comm]; exact hfinish)
  simpa only [S, K, c, w, mul_one_div] using h


private theorem largePrimeLoss {C : ℝ} (hC : 0 ≤ C)
    (hM : ∀ x : ℝ, 3 ≤ x →
      |(∑ p ∈ LocalUniformity.primesUpTo x, Real.log (p : ℝ) / (p : ℝ)) -
        Real.log x| ≤ C)
    (N : ℕ) (t : Finset ℕ) (ht : ∀ p ∈ t, p.Prime ∧ p ≤ N ∧ N < p^2) :
    (∑ p ∈ t, 1 / (p : ℝ)) ≤ 2 + 2 * C / Real.log 3 := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  by_cases hN : 3 ≤ N
  swap
  · have ht' : t ⊆ Icc 1 N := fun p hp => mem_Icc.mpr ⟨(ht p hp).1.one_lt.le, (ht p hp).2.1⟩
    calc
      _ ≤ ∑ p ∈ t, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        exact div_le_one (by have := (ht p hp).1.pos; positivity) |>.2
          (by exact_mod_cast (ht p hp).1.one_lt.le)
      _ = (t.card : ℝ) := by simp
      _ ≤ N := by exact_mod_cast ((card_le_card ht').trans (by simp [Nat.card_Icc]))
      _ ≤ _ := by
        have hN' : (N : ℝ) ≤ 2 := by exact_mod_cast (show N ≤ 2 by omega)
        linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hC) hlog3.le]
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hln := Real.log_le_log (by norm_num : (0 : ℝ) < 3) hN'
  have hlogN := hlog3.trans_le hln
  have hsubset : t ⊆ LocalUniformity.primesUpTo (N : ℝ) := by
    intro p hp
    rcases ht p hp with ⟨hp', hpN, _⟩
    simpa [LocalUniformity.primesUpTo, Nat.floor_natCast, mem_filter, mem_Icc] using
      And.intro (And.intro hp'.one_lt.le hpN) hp'
  have hsum :
      Real.log (N : ℝ) * (∑ p ∈ t, 1 / (p : ℝ)) ≤
        2 * (Real.log (N : ℝ) + C) := by
    rw [mul_sum]
    calc
      _ ≤ ∑ p ∈ t, 2 * (Real.log (p : ℝ) / (p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hp0 : (0 : ℝ) < p := by have := (ht p hp).1.pos; positivity
        have hpow : (N : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast (ht p hp).2.2.le
        have h := Real.log_le_log (by positivity : (0 : ℝ) < N) hpow
        rw [Real.log_pow] at h
        simpa only [Nat.cast_ofNat, mul_div_assoc, mul_one, mul_one_div] using
          div_le_div_of_nonneg_right h hp0.le
      _ = 2 * (∑ p ∈ t, Real.log (p : ℝ) / (p : ℝ)) := (mul_sum ..).symm
      _ ≤ 2 * (∑ p ∈ LocalUniformity.primesUpTo (N : ℝ), Real.log (p : ℝ) / (p : ℝ)) := by
        gcongr
      _ ≤ _ := by linarith [(abs_le.mp (hM N hN')).2]
  calc
    _ ≤ (2 * (Real.log (N : ℝ) + C)) / Real.log (N : ℝ) :=
      (le_div_iff₀ hlogN).2 (by simpa [mul_comm] using hsum)
    _ = 2 + (2 * C) / Real.log (N : ℝ) := by rw [mul_add, add_div, mul_div_cancel_right₀ _ hlogN.ne']
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left (by positivity) hlog3 hln) _

/-- A positive affine mean of the moduli bounds the total prime modulus loss. -/
theorem modulusLoss : ModulusLossSpec.modulusLossStatement := by
  intro δ hδ a
  obtain ⟨C, hC, hM⟩ := weightedMertens
  let B := (1 + ((∑' p : ℕ, 1 / (p : ℝ)^2) + 1) + (δ / 2) * 3 + 1 / (2 * δ)) / (δ / 2)
  let D := 2 + 2 * C / Real.log 3
  have hlog : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨B + D + (a : ℕ), by dsimp [B, D]; positivity, ?_⟩
  intro b N f hmul hone hf hmean
  let P := (Icc 1 (N : ℕ)).filter Nat.Prime
  let U := P.filter (fun p => p^2 ≤ (N : ℕ))
  let T := P.filter (fun p => ¬p^2 ≤ (N : ℕ))
  let s := U.filter (fun p => ¬p ∣ (a : ℕ))
  let V := U.filter (fun p => p ∣ (a : ℕ))
  let w := fun p => primeWeight f p / (p : ℝ)
  have hsub : s ⊆ Icc 1 (Nat.sqrt N) := by
    intro p hp
    have hpu := (mem_filter.mp hp).1
    have hp' := mem_filter.mp hpu
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp'.1).1).1,
      (Nat.le_sqrt).2 (by simpa [pow_two] using hp'.2)⟩
  have hcard : s.card^2 ≤ (N : ℕ) := by
    have hsize : s.card ≤ Nat.sqrt N := by
      simpa [Nat.card_Icc] using card_le_card hsub
    exact (Nat.pow_le_pow_left hsize 2).trans (Nat.sqrt_le' _)
  have hs : ∑ p ∈ s, w p ≤ B :=
    smallPrimeLoss hδ a b N N.pos f hmul hone hf hmean s
      (fun p hp => ⟨(mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2,
        (mem_filter.mp hp).2⟩) hcard
  have ht : ∑ p ∈ T, w p ≤ D := by
    refine (sum_le_sum (fun p _ =>
      div_le_div_of_nonneg_right (weight_bounds hf p).2 (by positivity))).trans ?_
    apply largePrimeLoss hC hM
    intro p hp
    have hpP := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨hpP.2, (mem_Icc.mp hpP.1).2, lt_of_not_ge (mem_filter.mp hp).2⟩
  have hv : ∑ p ∈ V, w p ≤ (a : ℕ) := by
    have hvsub : V ⊆ Icc 1 (a : ℕ) := by
      intro p hp
      have hp' := (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      exact mem_Icc.mpr ⟨hp'.one_lt.le, Nat.le_of_dvd a.pos (mem_filter.mp hp).2⟩
    calc
      _ ≤ ∑ p ∈ V, (1 : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hp' := (mem_Icc.mp (hvsub hp)).1
        have hc : (1 : ℝ) ≤ p := by exact_mod_cast hp'
        exact (div_le_one (by linarith : (0 : ℝ) < p)).2 ((weight_bounds hf p).2.trans hc)
      _ = (V.card : ℝ) := by simp
      _ ≤ (a : ℕ) := by exact_mod_cast ((card_le_card hvsub).trans (by simp [Nat.card_Icc]))
  change ∑ p ∈ P, w p ≤ _
  have hsplit₁ : (∑ p ∈ U, w p) + (∑ p ∈ T, w p) = ∑ p ∈ P, w p :=
    sum_filter_add_sum_filter_not _ _ _
  have hsplit₂ : (∑ p ∈ V, w p) + (∑ p ∈ s, w p) = ∑ p ∈ U, w p :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hsplit₁, ← hsplit₂]
  linarith

end
end ComplexShiftLimits
