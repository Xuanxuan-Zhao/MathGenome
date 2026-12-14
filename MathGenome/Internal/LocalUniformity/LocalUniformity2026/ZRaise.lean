import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.ZRaise
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZBinomial
import Batteries.Tactic.OpenPrivate

namespace LocalUniformity.Eisenstein.ZRaise

open SieveNormSpec UniqueFactorizationMonoid
open scoped BigOperators
noncomputable section

open private mulIdeal idealNorm_mul quadratic_num_mul from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZQuadratic
open private principal_nonzero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private valuation_eq_count from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Eis
open private ideal_odd quadratic_sq_on_unit from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSieveNorm
open private not_unit_residue from MathGenome.Internal.LocalUniformity.LocalUniformity2026.ZSymbols

private theorem norm_pos (I : NonzeroIdeal) : 0 < idealNorm I := by
  let := Symbols.finite_residue I
  exact Nat.card_pos

private def rationalIdeal (p : ℕ) (hp : p.Prime) : NonzeroIdeal :=
  ⟨principal (p : Integer), (principal_nonzero _).2 (Nat.cast_ne_zero.mpr hp.ne_zero)⟩

private theorem rationalNorm (p : ℕ) (hp : p.Prime) :
    idealNorm (rationalIdeal p hp) = p ^ 2 := by
  apply Nat.cast_injective (R := ℝ)
  have h := Eis.norm_index (p : Integer) (Nat.cast_ne_zero.mpr hp.ne_zero)
  change ((idealNorm (rationalIdeal p hp) : ℕ) : ℝ) = _
  change (Nat.card (Integer ⧸ principal (p : Integer)) : ℝ) = _
  rw [h, (embedding_norm (p : Integer)).1, (embedding_norm (p : Integer)).2]
  simp

private theorem valuation_count (P : Ideal Integer) (I : NonzeroIdeal) :
    idealValuation P I = (normalizedFactors I.val).count P := valuation_eq_count P I

private theorem valuation_mul (P : Ideal Integer) (I J : NonzeroIdeal) :
    idealValuation P (mulIdeal I J) = idealValuation P I + idealValuation P J := by
  classical
  simp only [valuation_count, mulIdeal, normalizedFactors_mul I.property J.property,
    Multiset.count_add]

private theorem valuation_prime (P Q : NonzeroIdeal) (hq : Q.val.IsPrime) :
    idealValuation P.val Q = if P = Q then 1 else 0 := by
  classical
  rw [valuation_count, normalizedFactors_irreducible
    (Ideal.prime_of_isPrime Q.property hq).irreducible, normalize_eq]
  by_cases h : P = Q
  · subst Q
    simp
  · have h' : P.val ≠ Q.val := fun he => h (Subtype.ext he)
    simp [h, h']

private theorem prime_mod_three (p : ℕ) (hp : p.Prime) (h3 : 3 < p) :
    p % 3 = 1 ∨ p % 3 = 2 := by
  have hn : ¬ 3 ∣ p := fun hd => by
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  omega

private theorem rational_squarefree (p : ℕ) (hp : p.Prime) (h3 : 3 < p) (P : Ideal Integer) :
    idealValuation P (rationalIdeal p hp) ≤ 1 := by
  classical
  by_cases hP : P ≠ ⊥
  · let T : NonzeroIdeal := ⟨P, hP⟩
    change idealValuation T.val _ ≤ 1
    rcases prime_mod_three p hp h3 with hs | hi
    · obtain ⟨_, _, _, _, _, _, Q, R, hne, hQ, hR, he, _⟩ := Residue.split p hp hs
      have he' : rationalIdeal p hp = mulIdeal Q R := Subtype.ext he
      rw [he', valuation_mul, valuation_prime T Q hQ.isPrime, valuation_prime T R hR.isPrime]
      by_cases hT : T = Q
      · subst Q
        simp [hne]
      · simp only [hT, ite_false, zero_add]
        split <;> omega
    · obtain ⟨_, Q, he, hQ, _⟩ := Residue.inert p hp hi
      have he' : rationalIdeal p hp = Q := Subtype.ext he.symm
      rw [he', valuation_prime T Q hQ.isPrime]
      split <;> omega
  · have he : P = ⊥ := not_not.mp hP
    simp [he, idealValuation]

private theorem norm_dvd_of_le (I J : NonzeroIdeal) (h : I.val ≤ J.val) :
    idealNorm J ∣ idealNorm I := by
  obtain ⟨A, hA⟩ := Ideal.dvd_iff_le.mpr h
  have hA0 : A ≠ ⊥ := fun he => I.property (by simpa [he] using hA)
  let K : NonzeroIdeal := ⟨A, hA0⟩
  have he : I = mulIdeal J K := Subtype.ext hA
  rw [he, idealNorm_mul]
  exact dvd_mul_right _ _

private theorem dvd_norm_of_mem (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (I : NonzeroIdeal) (P : Ideal Integer) (hP : P.IsPrime) (hle : I.val ≤ P)
    (hm : (p : Integer) ∈ P) : p ∣ idealNorm I := by
  rcases prime_mod_three p hp h3 with hs | hi
  · obtain ⟨_, _, _, _, _, _, Q, R, _, _, _, _, hQ, hR, hall, _⟩ := Residue.split p hp hs
    rcases hall P hP hm with rfl | rfl
    · rw [← hQ]
      exact norm_dvd_of_le I Q hle
    · rw [← hR]
      exact norm_dvd_of_le I R hle
  · obtain ⟨_, Q, _, _, hQ, hall, _⟩ := Residue.inert p hp hi
    rw [hall P hP hm] at hle
    exact (show p ∣ idealNorm Q by rw [hQ]; exact dvd_pow_self p (by decide)).trans
      (norm_dvd_of_le I Q hle)

private theorem amplified_good {S : Set (Ideal Integer)} {moduli}
    (hs : ValidExclusions moduli S) (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hpS : ∀ P : NonzeroIdeal, P.val ∈ S → ¬ p ∣ idealNorm P)
    (I : NonzeroIdeal) (hi : IsGood S I.val) :
    IsGood S (mulIdeal (rationalIdeal p hp) I).val := by
  intro P hPS hle
  obtain ⟨hP0, hP⟩ := hs.2.2.1 P hPS
  rcases hP.mul_le.mp hle with h | h
  · exact hpS ⟨P, hP0⟩ hPS (dvd_norm_of_mem p hp h3 ⟨P, hP0⟩ P hP le_rfl
      (h (Ideal.mem_span_singleton_self _)))
  · exact hi P hPS h

private theorem amplified_squarefree (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (I : NonzeroIdeal) (hi : ∀ P, idealValuation P I ≤ 1) (hpi : ¬ p ∣ idealNorm I)
    (P : Ideal Integer) : idealValuation P (mulIdeal (rationalIdeal p hp) I) ≤ 1 := by
  have ha := rational_squarefree p hp h3 P
  have hb := hi P
  rw [valuation_mul]
  by_contra! hn
  have hpa : 1 ≤ idealValuation P (rationalIdeal p hp) := by omega
  have hpb : 1 ≤ idealValuation P I := by omega
  have hcount := hpa
  rw [valuation_count] at hcount
  have hmem := Multiset.count_pos.mp (Nat.zero_lt_of_lt hcount)
  obtain ⟨hP, hle⟩ := (Ideal.mem_normalizedFactors_iff (rationalIdeal p hp).property).mp hmem
  have hP0 : P ≠ ⊥ := by
    intro he
    rw [he] at hle
    exact (rationalIdeal p hp).property (le_bot_iff.mp hle)
  have hIP : I.val ≤ P := by
    simpa using (Eis.valuation_le_iff P I hP hP0 1).mp hpb
  exact hpi (dvd_norm_of_mem p hp h3 I P hP hIP (hle (Ideal.mem_span_singleton_self _)))

private def amplifiedRow {S : Set (Ideal Integer)} {moduli}
    (hs : ValidExclusions moduli S) {M : ℝ} (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hpS : ∀ P : NonzeroIdeal, P.val ∈ S → ¬ p ∣ idealNorm P)
    (m : {m : Band S M // ¬ p ∣ idealNorm m.val}) :
    Band S (M * (p : ℝ)^2) := by
  refine ⟨mulIdeal (rationalIdeal p hp) m.val.val, ?_, ?_, ?_⟩
  · exact amplified_good hs p hp h3 hpS _ m.val.property.1
  · exact amplified_squarefree p hp h3 _ m.val.property.2.1 m.property
  · change _ ≤ (idealNorm _ : ℝ) ∧ (idealNorm _ : ℝ) < _
    rw [idealNorm_mul, rationalNorm, Nat.cast_mul, Nat.cast_pow, mul_comm ((p : ℝ)^2)]
    exact ⟨mul_le_mul_of_nonneg_right m.val.property.2.2.1 (sq_nonneg _),
      by
        simpa only [mul_assoc] using
          (mul_lt_mul_of_pos_right m.val.property.2.2.2 (show 0 < (p : ℝ)^2 by positivity))⟩

private theorem amplifiedRow_injective {S : Set (Ideal Integer)} {moduli}
    (hs : ValidExclusions moduli S) {M : ℝ} (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hpS : ∀ P : NonzeroIdeal, P.val ∈ S → ¬ p ∣ idealNorm P) :
    Function.Injective (amplifiedRow hs (M := M) p hp h3 hpS) := by
  intro m n he
  have hf := congrArg (fun x : Band S (M * (p : ℝ)^2) => x.val.val) he
  change (rationalIdeal p hp).val * m.val.val.val =
    (rationalIdeal p hp).val * n.val.val.val at hf
  exact Subtype.ext (Subtype.ext (Subtype.ext
    (mul_left_cancel₀ (rationalIdeal p hp).property hf)))

private theorem entry_amplified {S : Set (Ideal Integer)} {moduli}
    (hs : ValidExclusions moduli S) {M N : ℝ} (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hpS : ∀ P : NonzeroIdeal, P.val ∈ S → ¬ p ∣ idealNorm P)
    (m : {m : Band S M // ¬ p ∣ idealNorm m.val}) (n : Band S N) :
    entry (amplifiedRow hs p hp h3 hpS m) n =
      quadraticSymbol n.val (normalizedGenerator (rationalIdeal p hp)) * entry m.val n := by
  change quadraticSymbol n.val (normalizedGenerator (mulIdeal (rationalIdeal p hp) m.val.val)) = _
  rw [Eis.normalized_generator_mul _ _ _ rfl]
  exact quadratic_num_mul _ (ideal_odd hs n.property.1) _ _

private theorem twist_norm {S : Set (Ideal Integer)} {moduli}
    (hs : ValidExclusions moduli S) {N : ℝ} (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (n : Band S N) (hn : ¬ p ∣ idealNorm n.val) :
    ‖quadraticSymbol n.val (normalizedGenerator (rationalIdeal p hp))‖ = 1 := by
  have hu : IsUnit (Ideal.Quotient.mk n.val.val (normalizedGenerator (rationalIdeal p hp))) := by
    by_contra h
    obtain ⟨P, hP, hle, hm⟩ := (not_unit_residue _ _).mp h
    apply hn (dvd_norm_of_mem p hp h3 n.val P.val hP hle ?_)
    have hgen := (Eis.normalized_generator_spec (rationalIdeal p hp)).1.1
    have hspan := (Ideal.span_singleton_le_iff_mem (I := P.val)).mpr hm
    change principal _ ≤ P.val at hspan
    rw [hgen] at hspan
    exact hspan (Ideal.mem_span_singleton_self _)
  have he := congrArg norm (quadratic_sq_on_unit hs n.property.1 _ hu)
  simp only [norm_pow, norm_one] at he
  nlinarith [norm_nonneg (quadraticSymbol n.val (normalizedGenerator (rationalIdeal p hp)))]

private theorem card_dvd_primes_le (P : Finset ℕ) (d : ℕ) (hd : 0 < d)
    (D t : ℝ) (hD : 1 < D) (_ht : 0 < t) (hdD : (d : ℝ) ≤ D)
    (hP : ∀ p ∈ P, p.Prime ∧ D ^ t ≤ (p : ℝ))
    (k : ℕ) (hk : 1 ≤ t * k) :
    (P.filter fun p => p ∣ d).card ≤ k := by
  let F := P.filter fun p => p ∣ d
  have hsub : F ⊆ d.primeFactors := fun p h => by
    obtain ⟨hp, hpd⟩ := Finset.mem_filter.mp h
    exact (hP p hp).1.mem_primeFactors hpd hd.ne'
  have hprod : (∏ p ∈ F, p) ∣ d :=
    (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd d)
  have hle : (∏ p ∈ F, (p : ℝ)) ≤ D := by
    rw [← Nat.cast_prod]
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hd hprod)).trans hdD
  have hlower : D ^ (t * (F.card : ℝ)) ≤ ∏ p ∈ F, (p : ℝ) := by
    rw [Real.rpow_mul (zero_le_one.trans hD.le), Real.rpow_natCast, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (by linarith) _)
      (fun p h => (hP p (Finset.mem_filter.mp h).1).2)
  have hexp : t * (F.card : ℝ) ≤ 1 := by
    apply (Real.rpow_le_rpow_left_iff hD).mp
    simpa using hlower.trans hle
  exact_mod_cast (show (F.card : ℝ) ≤ k by nlinarith)

/-- Taking the prime interval at `max T Y` handles bounded row enlargements
with the same comparison interval as the large scales. -/
private theorem prime_window (A : ℕ) (k : ℕ) :
    ∃ R : CompactRatios, ∀ Y : ℝ, 1 ≤ Y →
      ∃ P : Finset ℕ, 16 * k < P.card ∧
        ∀ p ∈ P, p.Prime ∧ A < p ∧ Real.sqrt Y ≤ (p : ℝ) ∧
          (p : ℝ)^2 / Y^2 ∈ Set.Icc R.lower R.upper := by
  obtain ⟨a, c, Y₀, ha, ha1, hc, hY₀, hcount⟩ :=
    LocalUniformity.ZBinomial.primes_in_proportional_interval
  let T : ℝ := max Y₀ (max ((1 / a)^2) (max (((A : ℝ) + 1) / a)
    ((2 * ((16 * k : ℕ) + 1 : ℝ) / c)^2)))
  have hT : 1 < T := hY₀.trans_le (le_max_left _ _)
  have hT₁ : (1 / a)^2 ≤ T := (le_max_left _ _).trans (le_max_right _ _)
  have hT₂ : ((A : ℝ) + 1) / a ≤ T :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hT₃ : (2 * ((16 * k : ℕ) + 1 : ℝ) / c)^2 ≤ T :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨⟨a^2, T^2, by positivity, by nlinarith⟩, ?_⟩
  intro Y hY
  let Z := max T Y
  have hTZ : T ≤ Z := le_max_left _ _
  have hYZ : Y ≤ Z := le_max_right _ _
  have hZ : 1 < Z := hT.trans_le hTZ
  have hZ0 : 0 ≤ Z := by linarith
  have hS : 0 < Real.sqrt Z := Real.sqrt_pos.2 (by linarith)
  have hSsq := Real.sq_sqrt hZ0
  let P := (primesUpTo Z).filter fun (p : ℕ) => a * Z ≤ (p : ℝ)
  refine ⟨P, ?_, ?_⟩
  · have hcar := hcount Z ((le_max_left _ _).trans hTZ)
    have hlog : 0 < Real.log Z := Real.log_pos hZ
    have hlog' : Real.log Z ≤ 2 * Real.sqrt Z := by
      have h := Real.log_le_sub_one_of_pos hS
      have he : Real.log Z = 2 * Real.log (Real.sqrt Z) := by
        conv_lhs => rw [← hSsq]
        rw [Real.log_pow]
        norm_num
      linarith
    have hlarge : 2 * ((16 * k : ℕ) + 1 : ℝ) / c ≤ Real.sqrt Z := by
      apply (Real.le_sqrt (by positivity) hZ0).mpr
      exact hT₃.trans hTZ
    have hlarge' := (div_le_iff₀ hc).mp hlarge
    have hK : ((16 * k : ℕ) + 1 : ℝ) ≤ c * Z / Real.log Z := by
      apply (le_div_iff₀ hlog).mpr
      calc
        _ ≤ ((16 * k : ℕ) + 1 : ℝ) * (2 * Real.sqrt Z) :=
          mul_le_mul_of_nonneg_left hlog' (by positivity)
        _ ≤ c * Z := by
          nlinarith [mul_le_mul_of_nonneg_right hlarge' hS.le]
    have hh : ((16 * k : ℕ) + 1 : ℝ) ≤ (P.card : ℝ) := hK.trans hcar
    exact_mod_cast hh
  · intro p hp
    obtain ⟨hpZ, hpA⟩ := Finset.mem_filter.mp hp
    obtain ⟨hprime, hpupper⟩ : p.Prime ∧ (p : ℝ) ≤ Z := by
      change p ∈ (Finset.Icc 1 ⌊Z⌋₊).filter Nat.Prime at hpZ
      obtain ⟨hh, hh'⟩ := Finset.mem_filter.mp hpZ
      exact ⟨hh', (Nat.le_floor_iff hZ0).mp (Finset.mem_Icc.mp hh).2⟩
    have hpmin : (A : ℝ) + 1 ≤ (p : ℝ) := by
      have hh := (div_le_iff₀ ha).mp (hT₂.trans hTZ)
      linarith
    have hsqrt : Real.sqrt Z ≤ a * Z := by
      have hh : 1 / a ≤ Real.sqrt Z :=
        (Real.le_sqrt (by positivity) hZ0).mpr (hT₁.trans hTZ)
      have hh' := (div_le_iff₀ ha).mp hh
      nlinarith [mul_le_mul_of_nonneg_right hh' hS.le]
    have hYZ' : Z ≤ T * Y := by
      apply max_le
      · exact le_mul_of_one_le_right (by linarith) hY
      · exact le_mul_of_one_le_left (by linarith) hT.le
    refine ⟨hprime, by exact_mod_cast (show (A : ℝ) < p by linarith), ?_, ?_, ?_⟩
    · exact (Real.sqrt_le_sqrt hYZ).trans (hsqrt.trans hpA)
    · apply (le_div_iff₀ (by positivity : 0 < Y^2)).mpr
      have hh : a * Y ≤ (p : ℝ) :=
        (mul_le_mul_of_nonneg_left hYZ ha.le).trans hpA
      calc
        a^2 * Y^2 = (a * Y)^2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) hh 2
    · apply (div_le_iff₀ (by positivity : 0 < Y^2)).mpr
      calc
        (p : ℝ)^2 ≤ (T * Y)^2 := pow_le_pow_left₀ (by positivity) (hpupper.trans hYZ') 2
        _ = _ := by ring

private def badMass {ι : Type} [Fintype ι] (d : ι → ℕ) (w : ι → ℝ) (p : ℕ) : ℝ :=
  ∑ i, if p ∣ d i then w i else 0

private theorem total_badMass {ι : Type} [Fintype ι] (P : Finset ℕ) (d : ι → ℕ)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (k : ℕ)
    (hcount : ∀ i, (P.filter fun p => p ∣ d i).card ≤ k) :
    ∑ p ∈ P, badMass d w p ≤ (k : ℝ) * ∑ i, w i := by
  classical
  unfold badMass
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcount i)) (hw i)

private theorem exists_small_badMass {ι κ : Type} [Fintype ι] [Fintype κ]
    (P : Finset ℕ) (d : ι → ℕ) (e : κ → ℕ)
    (v : ι → ℝ) (w : κ → ℝ) (hv : ∀ i, 0 ≤ v i) (hw : ∀ j, 0 ≤ w j)
    (k : ℕ) (hP : 16 * k < P.card) (b X : ℝ) (hb : 0 ≤ b) (hX : 0 < X)
    (hvX : ∑ i, v i ≤ X) (hwX : b * ∑ j, w j = X)
    (hd : ∀ i, (P.filter fun p => p ∣ d i).card ≤ k)
    (he : ∀ j, (P.filter fun p => p ∣ e j).card ≤ k) :
    ∃ p ∈ P, badMass d v p + b * badMass e w p ≤ X / 8 := by
  have ha := total_badMass P d v hv k hd
  have hc := mul_le_mul_of_nonneg_left (total_badMass P e w hw k he) hb
  have htotal : ∑ p ∈ P, (badMass d v p + b * badMass e w p) ≤ 2 * k * X := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hc' : b * ∑ p ∈ P, badMass e w p ≤ (k : ℝ) * X := by
      calc
        _ ≤ b * ((k : ℝ) * ∑ j, w j) := hc
        _ = (k : ℝ) * X := by rw [mul_left_comm, hwX]
    calc
      _ ≤ (k : ℝ) * X + (k : ℝ) * X :=
        add_le_add (ha.trans (mul_le_mul_of_nonneg_left hvX (Nat.cast_nonneg _))) hc'
      _ = _ := by ring
  by_contra! h
  have hlow : (P.card : ℝ) * (X / 8) ≤
      ∑ p ∈ P, (badMass d v p + b * badMass e w p) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun p hp => (h p hp).le
  have hcard : 16 * (k : ℝ) < P.card := by exact_mod_cast hP
  nlinarith [mul_lt_mul_of_pos_right hcard hX]

private theorem norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  calc
    _ ≤ (‖a‖ + ‖b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

/-- Transfer the rows and columns whose ideal norms are prime to `p`.
The row injection preserves the values after a unit-modulus column twist. -/
private theorem trimmed_bound {moduli : Finset (Ideal Integer)} {S : Set (Ideal Integer)}
    (hs : ValidExclusions moduli S) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    [Fintype (Band S M)] [Fintype (Band S N)]
    (p : ℕ) (hp : p.Prime) (h3 : 3 < p)
    (hpS : ∀ P : NonzeroIdeal, P.val ∈ S → ¬ p ∣ idealNorm P)
    (z : Band S N → ℂ) :
    (∑ m : Band S M, ‖∑ n : Band S N, z n * entry m n‖ ^ 2) ≤
      2 * sieveBoundValue S (M * (p : ℝ)^2) N * (∑ n, ‖z n‖ ^ 2) +
      2 * sieveBoundValue S M N * badMass (fun n => idealNorm n.val) (fun n => ‖z n‖^2) p +
      badMass (fun m : Band S M => idealNorm m.val)
        (fun m => ‖∑ n : Band S N, z n * entry m n‖^2) p := by
  classical
  let L := M * (p : ℝ)^2
  have hL : 1 ≤ L := by
    have hpp : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
    calc
      1 ≤ M := hM
      _ ≤ L := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hpp)
  let := ZSieveNorm.finite_band S L
  let := Fintype.ofFinite (Band S L)
  let zBad (n : Band S N) : ℂ := if p ∣ idealNorm n.val then z n else 0
  let zKeep (n : Band S N) : ℂ := if p ∣ idealNorm n.val then 0 else z n
  let w (n : Band S N) := zKeep n * (starRingEnd ℂ) (quadraticSymbol n.val (normalizedGenerator (rationalIdeal p hp)))
  let F (m : Band S M) (u : Band S N → ℂ) := ‖∑ n : Band S N, u n * entry m n‖ ^ 2
  have hbad : (∑ m, F m zBad) ≤
      sieveBoundValue S M N * badMass (fun n => idealNorm n.val) (fun n => ‖z n‖^2) p := by
    have h := (ZSieveNorm.least_bound S M N hM hN).1.2 zBad
    simpa only [outputMass, mass, finsum_eq_sum_of_fintype, zBad, F, badMass, apply_ite (norm ·),
      apply_ite (· ^ 2), norm_zero, zero_pow (by decide : 2 ≠ 0)] using h
  have hkeep : (∑ m : Band S M with ¬ p ∣ idealNorm m.val, F m zKeep) ≤
      sieveBoundValue S L N * (∑ n, ‖z n‖ ^ 2) := by
    let f := amplifiedRow hs (M := M) p hp h3 hpS
    have hf := amplifiedRow_injective hs (M := M) p hp h3 hpS
    let g (m : Band S L) := ‖∑ n : Band S N, w n * entry m n‖^2
    have hsum : (∑ m : {m : Band S M // ¬ p ∣ idealNorm m.val}, F m.val zKeep) ≤
        ∑ m, g m := by
      apply Finset.sum_le_sum_of_injOn f hf.injOn (Finset.subset_univ _)
      · intro m _
        apply le_of_eq
        dsimp only [F, g]
        congr 2
        apply Finset.sum_congr rfl
        intro n _
        change zKeep n * entry m.val n = w n * entry (amplifiedRow hs p hp h3 hpS m) n
        rw [entry_amplified hs p hp h3 hpS]
        by_cases hn : p ∣ idealNorm n.val
        · simp [w, zKeep, hn]
        · have hnorm := twist_norm hs p hp h3 n hn
          dsimp only [w]
          rw [mul_assoc (zKeep n), ← mul_assoc ((starRingEnd ℂ) _), Complex.conj_mul', hnorm]
          norm_num
      · intro m _ _
        exact sq_nonneg _
    have hw : (∑ n, ‖w n‖^2) ≤ ∑ n, ‖z n‖^2 := by
      apply Finset.sum_le_sum
      intro n _
      by_cases hn : p ∣ idealNorm n.val
      · simp [w, zKeep, hn]
      · simp [w, zKeep, hn, twist_norm hs p hp h3 n hn]
    have hB := (ZSieveNorm.least_bound S L N hL hN).1
    have hg : (∑ m, g m) ≤ sieveBoundValue S L N * (∑ n, ‖w n‖^2) := by
      simpa only [g, outputMass, mass, finsum_eq_sum_of_fintype] using hB.2 w
    have ht := hsum.trans (hg.trans (mul_le_mul_of_nonneg_left hw hB.1))
    have hfilter := Finset.sum_subtype_eq_sum_filter
      (s := (Finset.univ : Finset (Band S M))) (p := fun m => ¬ p ∣ idealNorm m.val)
      (fun m => F m zKeep)
    rw [Finset.subtype_univ] at hfilter
    rw [← hfilter]
    exact ht
  have hpoint (m : Band S M) : F m z ≤ 2 * F m zKeep + 2 * F m zBad := by
    have hz (n : Band S N) : z n = zKeep n + zBad n := by
      by_cases hn : p ∣ idealNorm n.val <;> simp [zKeep, zBad, hn]
    have he : (∑ n : Band S N, z n * entry m n) =
        (∑ n : Band S N, zKeep n * entry m n) + ∑ n : Band S N, zBad n * entry m n := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ => by rw [← add_mul, ← hz]
    simpa only [F, he] using
      norm_add_sq_le (∑ n : Band S N, zKeep n * entry m n) (∑ n : Band S N, zBad n * entry m n)
  have hkeepBad : (∑ m : Band S M with ¬ p ∣ idealNorm m.val, F m zBad) ≤ ∑ m, F m zBad :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => sq_nonneg _
  change (∑ m, F m z) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun m : Band S M => p ∣ idealNorm m.val)]
  have hh := Finset.sum_le_sum (s := Finset.univ.filter (fun m : Band S M => ¬ p ∣ idealNorm m.val))
    (fun m _ => hpoint m)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hh
  simp only [badMass, ← Finset.sum_filter]
  change _ ≤ _ + ∑ m : Band S M with p ∣ idealNorm m.val, F m z
  simp only [badMass, ← Finset.sum_filter] at hbad
  dsimp only [L] at hkeep
  linarith only [hh, hkeep, hkeepBad, hbad]

theorem raise_bound : ZRaiseSpec.raiseStatement := by
  classical
  intro moduli S hs η C hη
  let t := η / 4
  have ht : 0 < t := by dsimp [t]; positivity
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / t)
  have hk' : 1 ≤ t * k := by
    have h := (div_le_iff₀ ht).mp hk
    linarith
  let := Set.finite_coe_iff.mpr hs.2.1
  let normS (P : {P : Ideal Integer // P ∈ S}) : ℕ :=
    idealNorm ⟨P.val, (hs.2.2.1 P.val P.property).1⟩
  obtain ⟨A₀, hA₀⟩ := ((Set.finite_range normS).bddAbove)
  let A := max A₀ 3
  obtain ⟨R, hR⟩ := prime_window A k
  refine ⟨R, 8, by norm_num, ?_⟩
  intro M N M' hM hN hlarge _
  let D := 2 * M * N
  have hD : 2 ≤ D := by
    have hh := mul_le_mul hM hN (by norm_num) (by linarith : 0 ≤ M)
    dsimp [D]
    nlinarith
  have hD1 : 1 < D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hscale : D ^ η ≤ M' / M := by
    apply (le_div_iff₀ hM0).mpr
    simpa only [mul_comm (D ^ η) M] using hlarge
  have hratio : 1 ≤ M' / M :=
    (Real.one_le_rpow (by linarith) hη.le).trans hscale
  let Y := Real.sqrt (M' / M)
  have hY : 1 ≤ Y := (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa using hratio)
  have hYsq : Y^2 = M' / M := Real.sq_sqrt (by linarith)
  have hM' : 0 < M' := (div_pos_iff.mp (zero_lt_one.trans_le hratio)).resolve_right
    (fun hh => (not_lt_of_ge hM0.le) hh.2) |>.1
  have hlower : D ^ t ≤ Real.sqrt Y := by
    have he : D ^ t = Real.sqrt (Real.sqrt (D ^ η)) := by
      simp only [Real.sqrt_eq_rpow, ← Real.rpow_mul hD0, t]
      congr 1
      ring
    rw [he]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hscale)
  obtain ⟨P, hP, hpwindow⟩ := hR Y hY
  have hL (p : ℕ) (hp : p ∈ P) : 1 ≤ M * (p : ℝ)^2 := by
    have hh : (1 : ℝ) ≤ p := by exact_mod_cast (hpwindow p hp).1.one_lt.le
    exact hM.trans (le_mul_of_one_le_right hM0.le (one_le_pow₀ hh))
  have hBand (p : ℕ) (hp : p ∈ P) : InCompactBand R M' (M * (p : ℝ)^2) := by
    refine ⟨hM', ?_⟩
    have he : (M * (p : ℝ)^2) / M' = (p : ℝ)^2 / Y^2 := by
      rw [hYsq]
      field_simp
    exact he ▸ (hpwindow p hp).2.2.2
  let b := sieveBoundValue S M N
  have hbLeast := ZSieveNorm.least_bound S M N hM hN
  have hb₀ : 0 ≤ b := hbLeast.1.1
  by_cases hb : b = 0
  · obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hP)
    refine ⟨_, hL p hp, hBand p hp, ?_⟩
    change b ≤ _
    rw [hb]
    exact mul_nonneg (by norm_num) (ZSieveNorm.least_bound S _ N (hL p hp) hN).1.1
  have hbpos : 0 < b := lt_of_le_of_ne hb₀ (Ne.symm hb)
  -- The least bound supplies a vector attaining more than half of the optimal ratio.
  have he : ¬ IsBound S M N (b / 2) := fun h =>
    (not_le_of_gt (show b / 2 < b by linarith)) (hbLeast.2 h)
  have hz : ∃ z : Band S N → ℂ, (b / 2) * mass z < outputMass (M := M) z := by
    by_contra! hh
    exact he ⟨by positivity, hh⟩
  obtain ⟨z, hz⟩ := hz
  let := ZSieveNorm.finite_band S M
  let := ZSieveNorm.finite_band S N
  let := Fintype.ofFinite (Band S M)
  let := Fintype.ofFinite (Band S N)
  let v (m : Band S M) := ‖∑ n : Band S N, z n * entry m n‖^2
  let w (n : Band S N) := ‖z n‖^2
  let X := b * ∑ n, w n
  have hupper : ∑ m, v m ≤ X := by
    simpa only [X, v, w, outputMass, mass, finsum_eq_sum_of_fintype] using hbLeast.1.2 z
  have hstrict : X / 2 < ∑ m, v m := by
    simpa only [X, v, w, outputMass, mass, finsum_eq_sum_of_fintype, div_mul_eq_mul_div] using hz
  have hX : 0 < X := by linarith
  have hd (I : NonzeroIdeal) (hI : (idealNorm I : ℝ) ≤ D) :
      (P.filter fun p => p ∣ idealNorm I).card ≤ k :=
    card_dvd_primes_le P _ (norm_pos I) _ _ hD1 ht hI
      (fun p hp => ⟨(hpwindow p hp).1, hlower.trans (hpwindow p hp).2.2.1⟩) k hk'
  have hrow (m : Band S M) : (idealNorm m.val : ℝ) ≤ D :=
    m.property.2.2.2.le.trans (le_mul_of_one_le_right (by positivity) hN)
  have hcol (n : Band S N) : (idealNorm n.val : ℝ) ≤ D := by
    have hh := mul_le_mul_of_nonneg_left hM (show 0 ≤ 2 * N by positivity)
    exact n.property.2.2.2.le.trans (by dsimp [D]; linarith)
  obtain ⟨p, hp, hbad⟩ := exists_small_badMass P
    (fun m : Band S M => idealNorm m.val) (fun n : Band S N => idealNorm n.val)
    v w (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) k hP b X hb₀ hX hupper rfl
    (fun m => hd m.val (hrow m)) (fun n => hd n.val (hcol n))
  have hpA := (hpwindow p hp).2.1
  have hp3 : 3 < p := (le_max_right A₀ 3).trans_lt hpA
  have hpS (Q : NonzeroIdeal) (hQ : Q.val ∈ S) : ¬ p ∣ idealNorm Q := by
    intro h
    have hQ' : idealNorm Q ≤ A₀ := hA₀ (Set.mem_range_self (f := normS) ⟨Q.val, hQ⟩)
    exact (not_le_of_gt ((le_max_left A₀ 3).trans_lt hpA)) ((Nat.le_of_dvd (norm_pos Q) h).trans hQ')
  have htrim := trimmed_bound hs hM hN p (hpwindow p hp).1 hp3 hpS z
  have hvnonneg : 0 ≤ badMass (fun m : Band S M => idealNorm m.val) v p :=
    Finset.sum_nonneg fun m _ => by split <;> positivity
  have hmass : 0 < ∑ n, w n := by
    by_contra! h
    exact (not_le_of_gt hX) (mul_nonpos_of_nonneg_of_nonpos hb₀ h)
  refine ⟨_, hL p hp, hBand p hp, ?_⟩
  apply le_of_lt
  refine lt_of_mul_lt_mul_right ?_ hmass.le
  change X < (8 * sieveBoundValue S (M * (p : ℝ)^2) N) * ∑ n, w n
  change (∑ m, v m) ≤
    2 * sieveBoundValue S (M * (p : ℝ)^2) N * (∑ n, w n) +
    2 * b * badMass (fun n : Band S N => idealNorm n.val) w p +
    badMass (fun m : Band S M => idealNorm m.val) v p at htrim
  linarith only [hstrict, htrim, hbad, hvnonneg]

end
end LocalUniformity.Eisenstein.ZRaise
