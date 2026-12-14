import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Pieces
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Dil
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.TerminalData
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.Field.GeomSum

open Filter Classical
open scoped BigOperators

namespace LocalUniformity.Pieces

open TerminalDataSpec PiecesSpec
noncomputable section

def coefficient : PiecesSpec.coefficientType := @PiecesSpec.coefficient
def characterCoefficient : PiecesSpec.characterCoefficientType := @PiecesSpec.characterCoefficient

private theorem conjugate_char {Q : ℕ} [NeZero Q] (χ : DirichletCharacter ℂ Q)
    (b : (ZMod Q)ˣ) : conjugate (χ b) = χ ((b : ZMod Q)⁻¹) := by
  rw [conjugate, MulChar.star_apply', ZMod.inv_coe_unit]
  exact (MulChar.inv_apply χ (b : ZMod Q)).trans (congrArg χ (Ring.inverse_unit b))

private theorem unitAverage_norm_le {Q : ℕ} [NeZero Q] (f : (ZMod Q)ˣ → ℂ)
    (χ : DirichletCharacter ℂ Q) (hf : ∀ b, ‖f b‖ ≤ 1) :
    ‖(∑ b : (ZMod Q)ˣ, f b * conjugate (χ b)) / (Q.totient : ℂ)‖ ≤ 1 := by
  have hq : (0 : ℝ) < Q.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hq, one_mul]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _b : (ZMod Q)ˣ, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro b _
      have hb : ‖χ (b : ZMod Q)‖ = 1 :=
        Complex.norm_eq_one_of_mem_rootsOfUnity (MulChar.apply_mem_rootsOfUnity b)
      simpa [norm_mul, conjugate, hb] using hf b
    _ = Q.totient := by simp [ZMod.card_units_eq_totient]

private theorem synthesis {Q : ℕ} [NeZero Q] (Ω : Finset ℝ) (c : ZMod Q → ℝ → ℂ)
    (d : ℕ) (χ : DirichletCharacter ℂ Q) (u : ℝ) :
    PiecesSpec.characterCoefficient Ω c d χ u =
      ∑ τ ∈ Ω, PiecesSpec.coefficient c d χ τ *
        Complex.exp ((τ : ℂ) * Complex.I * (Real.log u : ℂ)) := by
  simp only [PiecesSpec.characterCoefficient, PiecesSpec.coefficient, spectrumValue,
    Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro τ _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem coefficient_bounds : PiecesSpec.coefficientBoundsStatement := by
  intro Q _ Ω c hc d χ
  exact ⟨fun τ hτ => unitAverage_norm_le _ χ (fun b => hc.1 _ _ hτ),
    fun u hu => unitAverage_norm_le _ χ (fun b => hc.2 _ _ hu),
    fun u _ => synthesis Ω c d χ u⟩

private theorem invert_characters {Q : ℕ} [NeZero Q] (f : ZMod Q → ℂ)
    (b : (ZMod Q)ˣ) :
    (∑ χ : DirichletCharacter ℂ Q,
        ((∑ e : (ZMod Q)ˣ, f e * conjugate (χ e)) / (Q.totient : ℂ)) * χ b) =
      f b := by
  have hq : (Q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne Q))).ne'
  calc
    _ = (∑ e : (ZMod Q)ˣ, f e * ∑ χ : DirichletCharacter ℂ Q,
        χ ((e : ZMod Q)⁻¹) * χ b) / (Q.totient : ℂ) := by
      simp only [conjugate_char, ← Finset.sum_div, Finset.mul_sum, Finset.sum_mul,
        div_mul_eq_mul_div, mul_assoc]
      rw [Finset.sum_comm]
    _ = f b := by
      simp only [DirichletCharacter.sum_char_inv_mul_char_eq ℂ (n := Q) (Units.isUnit _),
        Units.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      exact mul_div_cancel_right₀ _ hq

private theorem mem_samples {x y : ℝ} {n : ℕ} :
    n ∈ samples x y ↔ 0 < n ∧ x < (n : ℝ) ∧ (n : ℝ) ≤ y := by
  simp only [samples, initialSegment, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hn, hny⟩, hxn⟩
    exact ⟨hn, hxn, (Nat.le_floor_iff' (Nat.ne_of_gt hn)).mp hny⟩
  · rintro ⟨hn, hxn, hny⟩
    exact ⟨⟨hn, (Nat.le_floor_iff' hn.ne').mpr hny⟩, hxn⟩

private theorem factorization_prime_product {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p)
    (k : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ S, q ^ k q).factorization p = if p ∈ S then k p else 0 := by
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hS q hq).ne_zero)]
  calc
    _ = ∑ q ∈ S, if q = p then k q else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [(hS q hq).factorization_pow, Finsupp.single_apply]
    _ = _ := Finset.sum_ite_eq' _ _ _

private theorem modulusPart_pos (Q n : ℕ) : 0 < modulusPart Q n :=
  Finset.prod_pos fun _ hp => pow_pos (Nat.pos_of_mem_primeFactors hp) _

private theorem modulusPart_supported (Q n : ℕ) :
    IsSupportedOnModulus Q (modulusPart Q n) := by
  refine ⟨modulusPart_pos Q n, fun p hp => ?_⟩
  have hne : (modulusPart Q n).factorization p ≠ 0 :=
    Finsupp.mem_support_iff.mp (show p ∈ (modulusPart Q n).factorization.support from hp)
  unfold modulusPart at hne
  rw [factorization_prime_product (fun _ => Nat.prime_of_mem_primeFactors)] at hne
  split at hne
  · assumption
  · contradiction

private theorem modulusPart_dvd (Q : ℕ) {n : ℕ} (hn : 0 < n) :
    modulusPart Q n ∣ n := by
  apply (Nat.factorization_le_iff_dvd (modulusPart_pos Q n).ne' hn.ne').mp
  intro p
  unfold modulusPart
  rw [factorization_prime_product (fun _ => Nat.prime_of_mem_primeFactors)]
  split <;> simp

private theorem coprime_quotient {Q : ℕ} (hQ : Q ≠ 0) {n : ℕ} (hn : 0 < n) :
    ∃ m : ℕ, 0 < m ∧ m.Coprime Q ∧ n = modulusPart Q n * m := by
  obtain ⟨m, hm⟩ := modulusPart_dvd Q hn
  have hmpos : 0 < m := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz] at hm
    omega
  refine ⟨m, hmpos, ?_, hm⟩
  by_contra hc
  obtain ⟨p, hp, hpm, hpQ⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
  have hpf := hp.mem_primeFactors hpQ hQ
  have hpos : 0 < m.factorization p :=
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (hp.mem_primeFactors hpm hmpos.ne'))
  have he := congrArg (fun a : ℕ => a.factorization p) hm
  rw [Nat.factorization_mul (modulusPart_pos Q n).ne' hmpos.ne', Finsupp.add_apply] at he
  conv_rhs at he => lhs; unfold modulusPart; rw [factorization_prime_product
    (fun _ => Nat.prime_of_mem_primeFactors), ite_eq_left hpf]
  omega

private theorem modulusPart_mul {Q d m : ℕ} (hd : IsSupportedOnModulus Q d)
    (hm : 0 < m) (hcop : m.Coprime Q) : modulusPart Q (d * m) = d := by
  unfold modulusPart
  calc
    _ = ∏ p ∈ Q.primeFactors, p ^ d.factorization p := by
      apply Finset.prod_congr rfl
      intro p hp
      have hzero : m.factorization p = 0 := by
        by_contra h
        have hpm : p ∈ m.primeFactors := Finsupp.mem_support_iff.mpr h
        exact (Finset.disjoint_left.mp hcop.disjoint_primeFactors hpm hp)
      rw [Nat.factorization_mul hd.1.ne' hm.ne', Finsupp.add_apply, hzero, add_zero]
    _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      symm
      refine Finset.prod_subset hd.2 fun p _ hp => ?_
      rw [show d.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd.1.ne').symm

private theorem coprime_of_supported {Q d e : ℕ} (hd : IsSupportedOnModulus Q d)
    (he : e.Coprime Q) : e.Coprime d := by
  by_contra h
  obtain ⟨p, hp, hpe, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  exact (Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p, hp, hpe, Nat.dvd_of_mem_primeFactors (hd.2 (hp.mem_primeFactors hpd hd.1.ne'))⟩) he

private theorem b₁_gt_C {t : TerminalParameters} (ht : IsAdmissible t) : t.C < t.b₁ := by
  obtain ⟨hg, hC, _, hb, _⟩ := ht
  have hr : rho = 1 / 96 := by norm_num [rho, WidthSpec.rho0, WidthSpec.delta, min_def]
  rw [hr] at hb
  unfold G₀ at hb
  linarith

private theorem mem_band {t : TerminalParameters} {X : ℝ} {j : Fin 2} {p : ℕ}
    (hp : p ∈ band t X j) : p.Prime ∧
      SpScaleSpec.L X ^ (if j = 0 then t.b₁ else t.b₂) < (p : ℝ) := by
  unfold band at hp
  split at hp <;> rename_i hj
  · simp only [hj, ite_true]
    exact ⟨(mem_completePrimeBand _ _ _ |>.mp hp).1, (mem_completePrimeBand _ _ _ |>.mp hp).2.1⟩
  · simp only [hj, ite_false]
    exact ⟨(mem_completePrimeBand _ _ _ |>.mp hp).1, (mem_completePrimeBand _ _ _ |>.mp hp).2.1⟩

private theorem band_coprime_modulus {t : TerminalParameters} {X : ℝ} {Q : ℕ}
    (ht : IsAdmissible t) (hL : 1 ≤ SpScaleSpec.L X) (hQ : IsModulus t X Q)
    {j : Fin 2} {p : ℕ} (hp : p ∈ band t X j) : p.Coprime Q := by
  have hb : t.C ≤ if j = 0 then t.b₁ else t.b₂ := by
    have h₁ := b₁_gt_C ht
    obtain ⟨_, _, _, _, _, h₁₂, h₂₃, _⟩ := ht
    split <;> linarith
  have hlt := lt_of_le_of_lt (hQ.2.trans (Real.rpow_le_rpow_of_exponent_le hL hb))
    (mem_band hp).2
  exact (mem_band hp).1.coprime_iff_not_dvd.mpr fun h =>
    (not_le_of_gt hlt) (by exact_mod_cast Nat.le_of_dvd hQ.1 h)

private theorem weight_dilate {t : TerminalParameters} {X P : ℝ} {ν : ℕ → ℝ} {Q d : ℕ}
    (ht : IsAdmissible t) (hL : 1 ≤ SpScaleSpec.L X) (hQ : IsModulus t X Q)
    (hd : IsSupportedOnModulus Q d) (m : ℕ) :
    coprimeW t X P ν Q (d * m) = coprimeW t X P ν Q m := by
  have bandEq (j : Fin 2) : bandMark t X j (d * m) = bandMark t X j m :=
    bandWeight_coprime_dilation _ _ _ (fun _ hp =>
      coprime_of_supported hd (band_coprime_modulus ht hL hQ hp))
  unfold coprimeW
  rw [bandEq, bandEq]
  congr 2
  unfold coprimeW₀ weightedAverage
  apply Finset.sum_congr rfl
  intro ps _
  dsimp only
  by_cases he : (∏ i, ps i).Coprime Q
  · simp [(coprime_of_supported hd he).dvd_mul_left]
  · simp [he]

private theorem archimedeanTwist_mul (τ : ℝ) {d m : ℕ} (hd : 0 < d) (hm : 0 < m) :
    archimedeanTwist τ (d * m) = archimedeanTwist τ d * archimedeanTwist τ m := by
  unfold archimedeanTwist
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hd.ne') (by exact_mod_cast hm.ne'),
    Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem sum_modulus_parts {E : Type*} [AddCommMonoid E]
    {Q : ℕ} (hQ : Q ≠ 0) (L x y : ℝ) (f : ℕ → E) :
    (∑ n ∈ (samples x y).filter (fun n => (modulusPart Q n : ℝ) ≤ L), f n) =
      ∑ d ∈ (initialSegment ⌊L⌋₊).filter (IsSupportedOnModulus Q),
        ∑ m ∈ (samples (x / d) (y / d)).filter (fun m => m.Coprime Q), f (d * m) := by
  rw [Finset.sum_sigma' ((initialSegment ⌊L⌋₊).filter (IsSupportedOnModulus Q))
    (fun d => (samples (x / d) (y / d)).filter (fun m => m.Coprime Q))
    (fun d m => f (d * m))]
  symm
  refine Finset.sum_bij (fun dm _ => dm.1 * dm.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨d, m⟩ hdm
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, mem_samples] at hdm
    obtain ⟨⟨hd, hs⟩, ⟨hm, hx, hy⟩, hc⟩ := hdm
    have hdp : (0 : ℝ) < d := by exact_mod_cast hs.1
    rw [Finset.mem_filter, mem_samples, modulusPart_mul hs hm hc, Nat.cast_mul]
    exact ⟨⟨Nat.mul_pos hs.1 hm, by simpa [mul_comm] using (div_lt_iff₀ hdp).mp hx,
      by simpa [mul_comm] using (le_div_iff₀ hdp).mp hy⟩,
      (Nat.le_floor_iff' hs.1.ne').mp (Finset.mem_Icc.mp hd).2⟩
  · rintro ⟨d, m⟩ hdm ⟨e, n⟩ hen heq
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, mem_samples] at hdm hen
    have hd := modulusPart_mul hdm.1.2 hdm.2.1.1 hdm.2.2
    have he := modulusPart_mul hen.1.2 hen.2.1.1 hen.2.2
    change d * m = e * n at heq
    change modulusPart Q (d * m) = d at hd
    change modulusPart Q (e * n) = e at he
    have hde : d = e := by rw [← hd, ← he, heq]
    subst e
    have hmn := Nat.eq_of_mul_eq_mul_left hdm.1.2.1 heq
    subst n
    rfl
  · intro n hn
    rw [Finset.mem_filter, mem_samples] at hn
    obtain ⟨m, hm, hc, heq⟩ := coprime_quotient hQ hn.1.1
    let d := modulusPart Q n
    have hs : IsSupportedOnModulus Q d := modulusPart_supported Q n
    have hdp : (0 : ℝ) < d := by exact_mod_cast hs.1
    change n = d * m at heq
    refine ⟨⟨d, m⟩, ?_, heq.symm⟩
    rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_filter, mem_samples]
    have hx := hn.1.2.1
    have hy := hn.1.2.2
    rw [heq, Nat.cast_mul] at hx hy
    exact ⟨⟨Finset.mem_Icc.mpr ⟨hs.1, (Nat.le_floor_iff' hs.1.ne').mpr hn.2⟩, hs⟩,
      ⟨hm, (div_lt_iff₀ hdp).mpr (by simpa [mul_comm] using hx),
        (le_div_iff₀ hdp).mpr (by simpa [mul_comm] using hy)⟩, hc⟩

private theorem sum_piece_characters {Q : ℕ} [NeZero Q] (Ω : Finset ℝ)
    (c : ZMod Q → ℝ → ℂ) (r : ArithmeticSequence) (w : ℕ → ℝ)
    (α : ℂ) (d m : ℕ) (hd : 0 < d) (hm : 0 < m) (hc : m.Coprime Q) :
    (∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
      α * archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ *
        (r m * χ (m : ZMod Q) * (w m : ℂ) * archimedeanTwist τ m)) =
          (α * r m) * (w m : ℂ) * spectrumValue Ω c ((d * m : ℕ) : ZMod Q) (↑(d * m : ℕ)) := by
  rw [Finset.sum_comm]
  simp only [spectrumValue, Nat.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro τ _
  have hunit := (ZMod.isUnit_iff_coprime m Q).mpr hc
  have hi := invert_characters (fun b : ZMod Q => c ((d : ZMod Q) * b) τ) hunit.unit
  rw [hunit.unit_spec] at hi
  change (∑ χ : DirichletCharacter ℂ Q,
    PiecesSpec.coefficient c d χ τ * χ (m : ZMod Q)) = _ at hi
  calc
    _ = (α * r m) * (w m : ℂ) * archimedeanTwist τ (d * m) *
        ∑ χ : DirichletCharacter ℂ Q, PiecesSpec.coefficient c d χ τ * χ (m : ZMod Q) := by
      rw [Finset.mul_sum, archimedeanTwist_mul τ hd hm]
      apply Finset.sum_congr rfl
      intro χ _
      ring
    _ = _ := by rw [hi]; simp only [archimedeanTwist, Nat.cast_mul]; ring

theorem piece_expansion : PiecesSpec.pieceExpansionStatement := by
  intro t X Y h P ν r a Q _ Ω c x ht hL hQ _ hr
  dsimp only
  rw [sum_modulus_parts (NeZero.ne Q)]
  apply Finset.sum_congr rfl
  intro d hd
  have hs := (Finset.mem_filter.mp hd).2
  have hDil := Dil.dilationOfProduct _ r a d hr.2 hs.1 (fun p hp hpd => by
    have hpQ := Nat.dvd_of_mem_primeFactors (hs.2 (hp.mem_primeFactors hpd hs.1.ne'))
    have hle := Nat.le_of_dvd hQ.1.1 hpQ
    refine (show (p : ℝ) ≤ Q by exact_mod_cast hle).trans (hQ.1.2.trans ?_)
    apply Real.rpow_le_rpow_of_exponent_le hL
    have := ht.2.2.2.2.2.2.2.2.1
    linarith)
  let Wd := coprimeW t X P ν Q
  let U := samples (x / d) ((x + pieceLength t X h) / d)
  change (∑ m ∈ U.filter (fun m => m.Coprime Q), r (d * m) * (Wd (d * m) : ℂ) *
    spectrumValue Ω c (↑(d * m : ℕ)) (↑(d * m : ℕ))) = _
  have hzero (χ : DirichletCharacter ℂ Q) (m : ℕ) (hc : ¬ m.Coprime Q) :
      χ (m : ZMod Q) = 0 := MulChar.map_nonunit χ ((ZMod.isUnit_iff_coprime m Q).not.mpr hc)
  calc
    _ = ∑ m ∈ U.filter (fun m => m.Coprime Q),
        ∑ χ : DirichletCharacter ℂ Q, ∑ τ ∈ Ω,
          DilSpec.dilationCoefficient a d * archimedeanTwist τ d * PiecesSpec.coefficient c d χ τ *
            (r m * χ (m : ZMod Q) * (Wd m : ℂ) * archimedeanTwist τ m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hmpos := (mem_samples.mp (Finset.mem_filter.mp hm).1).1
      dsimp only [Wd]
      rw [hDil.2 m hmpos, weight_dilate ht hL hQ.1 hs]
      symm
      exact sum_piece_characters Ω c r Wd _ d m hs.1 hmpos (Finset.mem_filter.mp hm).2
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro χ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      rw [Finset.mul_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _)
        (fun m hm hmc => by simp [hzero χ m (fun hc => hmc (Finset.mem_filter.mpr ⟨hm, hc⟩))])


private def multipleWeight (e n : ℕ) : ℝ := if e ∣ n then (e : ℝ) else 0

private theorem multipleWeight_nonneg (e n : ℕ) : 0 ≤ multipleWeight e n := by
  unfold multipleWeight
  split <;> positivity

private theorem multipleWeight_mul {e f : ℕ} (h : e.Coprime f) (n : ℕ) :
    multipleWeight e n * multipleWeight f n = multipleWeight (e * f) n := by
  have heq : e * f ∣ n ↔ e ∣ n ∧ f ∣ n := ⟨fun h =>
    ⟨(dvd_mul_right e f).trans h, (dvd_mul_left f e).trans h⟩,
    fun ⟨he, hf⟩ => h.mul_dvd_of_dvd_of_dvd he hf⟩
  simp only [multipleWeight, heq, Nat.cast_mul]
  by_cases he : e ∣ n <;> by_cases hf : f ∣ n <;> simp [he, hf]

private theorem multipleWeight_sum_le {N e : ℕ}
    {S : Finset ℕ} (hS : S ⊆ initialSegment N) :
    ∑ n ∈ S, multipleWeight e n ≤ N := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg hS (fun n _ _ => multipleWeight_nonneg e n)).trans ?_
  have hcard : ((initialSegment N).filter fun n => e ∣ n).card = N / e := by
    have hI : initialSegment N = Finset.Ioc 0 N := by
      ext n
      simp [initialSegment, Nat.succ_le_iff]
    rw [hI, Nat.Ioc_filter_dvd_card_eq_div]
  simp only [multipleWeight]
  rw [← Finset.sum_filter, Finset.sum_const, hcard, nsmul_eq_mul, ← Nat.cast_mul]
  exact_mod_cast Nat.div_mul_le_self N e

private theorem multipleWeight_intersection {N e d : ℕ} (hd : 0 < d)
    (hc : e.Coprime d) {S : Finset ℕ} (hS : S ⊆ initialSegment N) :
    ∑ n ∈ S.filter (fun n => d ∣ n), multipleWeight e n ≤ (N : ℝ) / d := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  rw [Finset.sum_mul, Finset.sum_filter]
  calc
    _ = ∑ n ∈ S, multipleWeight (e * d) n := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← multipleWeight_mul hc]
      by_cases hdn : d ∣ n <;> simp [multipleWeight, hdn]
    _ ≤ N := multipleWeight_sum_le hS

private abbrev draws (P : ℝ) (s : ℕ) : Finset (Fin s → ℕ) :=
  Fintype.piFinset fun _ => SpecdefSpec.dyadicPrimeBand P

private def drawProduct {s : ℕ} (ps : Fin s → ℕ) : ℕ := ∏ i, ps i
private def drawMass {s : ℕ} (ν : ℕ → ℝ) (ps : Fin s → ℕ) : ℝ := ∏ i, ν (ps i)

private theorem draw_mem {P : ℝ} {s : ℕ} {ps : Fin s → ℕ}
    (hps : ps ∈ draws P s) (i : Fin s) : (ps i).Prime ∧ P ≤ (ps i : ℝ) ∧ (ps i : ℝ) ≤ 2 * P := by
  have hi := Fintype.mem_piFinset.mp hps i
  obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hi
  have hh := (mem_primesUpTo _ _).mp hp
  exact ⟨hh.1, hl, hh.2⟩

private theorem drawMass_nonneg {P : ℝ} {ν : ℕ → ℝ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    {s : ℕ} {ps : Fin s → ℕ} (hps : ps ∈ draws P s) : 0 ≤ drawMass ν ps :=
  Finset.prod_nonneg fun i _ => hν.1 _ (Fintype.mem_piFinset.mp hps i)

private theorem sum_drawMass {P : ℝ} {ν : ℕ → ℝ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) (s : ℕ) :
    ∑ ps ∈ draws P s, drawMass ν ps = 1 := by
  simp [drawMass, ← Finset.prod_univ_sum, hν.2]

private theorem band_law_nonneg {S : Finset ℕ} (p : ℕ) : 0 ≤ harmonicLaw S p := by
  unfold harmonicLaw harmonicMass
  positivity

private theorem band_law_sum_le_one {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ∑ p ∈ S, harmonicLaw S p ≤ 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp
  · exact (harmonicLaw_isProbabilityWeight S hn hS).2.le

private theorem bandMark_sum (t : TerminalParameters) (X : ℝ) (j : Fin 2) (n : ℕ) :
    bandMark t X j n = ∑ p ∈ band t X j, harmonicLaw (band t X j) p * multipleWeight p n := by
  change (harmonicMass (band t X j))⁻¹ * _ = _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hpn : p ∣ n
  · have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (mem_band hp).1.ne_zero
    simp [multipleWeight, harmonicLaw, hpn, mul_inv_rev, div_eq_mul_inv, hp0]
  · simp [multipleWeight, hpn]

private theorem bands_separated {t : TerminalParameters} {X P : ℝ}
    (ht : IsAdmissible t) (hL : 2 ≤ SpScaleSpec.L X)
    (hP : P ≤ SpScaleSpec.L X ^ (1 / 10 : ℝ))
    {ps : Fin t.sStar → ℕ} (hps : ps ∈ draws P t.sStar)
    {p q : ℕ} (hp : p ∈ band t X 0) (hq : q ∈ band t X 1) :
    (drawProduct ps).Coprime q ∧ (drawProduct ps * q).Coprime p := by
  have h₁ := b₁_gt_C ht
  obtain ⟨_, hC, _, _, _, hb₁, hb₂, _⟩ := ht
  let L := SpScaleSpec.L X
  have hsmall : 2 * P ≤ L ^ t.b₁ := calc
    2 * P ≤ 2 * L ^ (1 / 10 : ℝ) := by gcongr
    _ ≤ L * L ^ (1 / 10 : ℝ) := by
      exact mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg (by positivity) _)
    _ = L ^ (1 + 1 / 10 : ℝ) := by rw [Real.rpow_add (by linarith), Real.rpow_one]
    _ ≤ L ^ t.b₁ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hlo : L ^ t.b₁ < (p : ℝ) := by simpa using (mem_band hp).2
  have hqlo : L ^ t.b₂ < (q : ℝ) := by simpa using (mem_band hq).2
  have hp_hi : (p : ℝ) ≤ L ^ t.B₁ :=
    (mem_completePrimeBand _ _ _ |>.mp (show p ∈ SpecdefSpec.logPrimeBand X t.b₁ t.B₁ from by
      simpa [band] using hp)).2.2
  have hpq : p < q := by
    exact_mod_cast hp_hi.trans_lt ((Real.rpow_le_rpow_of_exponent_le (by linarith) hb₂.le).trans_lt hqlo)
  have hdraw (a : ℕ) (ha : Nat.Prime a) (hpa : p ≤ a) : (drawProduct ps).Coprime a := by
    apply Nat.coprime_prod_left_iff.mpr
    intro i _
    have hia : ps i < a := lt_of_lt_of_le (by
      exact_mod_cast (draw_mem hps i).2.2.trans_lt (hsmall.trans_lt hlo)) hpa
    exact (Nat.coprime_primes (draw_mem hps i).1 ha).mpr hia.ne
  exact ⟨hdraw q (mem_band hq).1 hpq.le, Nat.coprime_mul_iff_left.mpr
    ⟨hdraw p (mem_band hp).1 le_rfl, (Nat.coprime_primes (mem_band hq).1
      (mem_band hp).1).mpr hpq.ne'⟩⟩

private def mixedWeight (t : TerminalParameters) (X P : ℝ) (ν : ℕ → ℝ)
    (J : (Fin t.sStar → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ ps ∈ draws P t.sStar, (drawMass ν ps * J ps) *
    ∑ q ∈ band t X 1, harmonicLaw (band t X 1) q *
      ∑ p ∈ band t X 0, harmonicLaw (band t X 0) p *
        multipleWeight (drawProduct ps * q * p) n

private theorem mixedWeight_eq {t : TerminalParameters} {X P : ℝ}
    (ht : IsAdmissible t) (hL : 2 ≤ SpScaleSpec.L X)
    (hP : P ≤ SpScaleSpec.L X ^ (1 / 10 : ℝ))
    (ν : ℕ → ℝ) (J : (Fin t.sStar → ℕ) → ℝ) (n : ℕ) :
    mixedWeight t X P ν J n =
      (∑ ps ∈ draws P t.sStar, (drawMass ν ps * J ps) * multipleWeight (drawProduct ps) n) *
      bandMark t X 1 n * bandMark t X 0 n := by
  rw [bandMark_sum t X 1, bandMark_sum t X 0]
  unfold mixedWeight
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ps hps
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  obtain ⟨h₁, h₂⟩ := bands_separated ht hL hP hps hp hq
  rw [← multipleWeight_mul h₂, ← multipleWeight_mul h₁]
  ring

private theorem sum_mixedWeight_le
    {t : TerminalParameters} {X P : ℝ} {ν : ℕ → ℝ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    (J : (Fin t.sStar → ℕ) → ℝ) (hJ : ∀ ps, 0 ≤ J ps)
    (S : Finset ℕ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ ps ∈ draws P t.sStar, J ps ≠ 0 → ∀ q ∈ band t X 1, ∀ p ∈ band t X 0,
      ∑ n ∈ S, multipleWeight (drawProduct ps * q * p) n ≤ K) :
    ∑ n ∈ S, mixedWeight t X P ν J n ≤ K * ∑ ps ∈ draws P t.sStar, drawMass ν ps * J ps := by
  unfold mixedWeight
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro ps hps
  rw [Finset.sum_comm]
  by_cases hzero : J ps = 0
  · simp [hzero]
  have ha : 0 ≤ drawMass ν ps * J ps := mul_nonneg (drawMass_nonneg hν hps) (hJ ps)
  have hband (j : Fin 2) : ∑ p ∈ band t X j, harmonicLaw (band t X j) p ≤ 1 :=
    band_law_sum_le_one (fun _ hp => (mem_band hp).1)
  calc
    _ ≤ ∑ q ∈ band t X 1, ∑ p ∈ band t X 0,
        (drawMass ν ps * J ps * (harmonicLaw (band t X 1) q *
          harmonicLaw (band t X 0) p)) * K := by
      apply Finset.sum_le_sum
      intro q hq
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro p hp
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h ps hps hzero q hq p hp)
        (mul_nonneg (mul_nonneg ha (band_law_nonneg q)) (band_law_nonneg p))
    _ = (∑ q ∈ band t X 1, harmonicLaw (band t X 1) q) *
        (∑ p ∈ band t X 0, harmonicLaw (band t X 0) p) * (K * (drawMass ν ps * J ps)) := by
      simp only [Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := by
      apply mul_le_of_le_one_left (mul_nonneg hK ha)
      exact (mul_le_of_le_one_right (Finset.sum_nonneg fun _ _ => band_law_nonneg _)
        (hband 0)).trans (hband 1)

private theorem rad_rpow_bound {Q : ℕ} (hQ : Q ≠ 0) (δ : ℝ) (hδ : 0 < δ) :
    (∏ p ∈ Q.primeFactors, (p : ℝ) ^ δ) ≤ (Q : ℝ) ^ δ := by
  have hdvd : (∏ p ∈ Q.primeFactors, p) ∣ Q := Nat.prod_primeFactors_dvd Q
  have hc : ((∏ p ∈ Q.primeFactors, p : ℕ) : ℝ) ≤ Q := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hdvd
  rw [Real.finsetProd_rpow Q.primeFactors (fun p : ℕ => (p : ℝ)) (fun _ _ => Nat.cast_nonneg _) δ, ← Nat.cast_prod]
  exact Real.rpow_le_rpow (by positivity) hc hδ.le

/-- A fixed local factor bound has subpower growth over the prime divisors of a modulus. -/
private theorem four_pow_card_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ Q : ℕ, 0 < Q →
      (4 : ℝ) ^ Q.primeFactors.card ≤ K * (Q : ℝ) ^ δ := by
  let T : ℕ := ⌈(4 : ℝ) ^ δ⁻¹⌉₊
  refine ⟨4 ^ T, by positivity, fun Q hQ => ?_⟩
  let U := Q.primeFactors.filter (fun p => p < T)
  have hU : U.card ≤ T := by
    simpa using Finset.card_le_card (show U ⊆ Finset.range T from fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  have hpt (p : ℕ) (hp : p ∈ Q.primeFactors) :
      (4 : ℝ) ≤ (if p < T then 4 else 1) * (p : ℝ) ^ δ := by
    by_cases hpT : p < T
    · rw [ite_eq_left hpT]
      have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.pos_of_mem_primeFactors hp)
      exact le_mul_of_one_le_right (by norm_num) (Real.one_le_rpow hp1 hδ.le)
    · rw [ite_eq_right hpT, one_mul, ← Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 4) hδ.ne']
      exact Real.rpow_le_rpow (by positivity)
        ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_of_not_gt hpT)) hδ.le
  calc
    _ = ∏ _p ∈ Q.primeFactors, (4 : ℝ) := by simp
    _ ≤ ∏ p ∈ Q.primeFactors, (if p < T then 4 else 1) * (p : ℝ) ^ δ :=
      Finset.prod_le_prod₀ (fun _ _ => by norm_num) hpt
    _ = 4 ^ U.card * ∏ p ∈ Q.primeFactors, (p : ℝ) ^ δ := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
      simp [U]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ (by norm_num) hU)
      (rad_rpow_bound hQ.ne' δ hδ) (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)

private theorem drawMass_coordinate {P : ℝ} {ν : ℕ → ℝ} {s : ℕ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν)
    (A : Finset ℕ) (hA : A ⊆ SpecdefSpec.dyadicPrimeBand P) (i : Fin s) :
    ∑ ps ∈ (draws P s).filter (fun ps => ps i ∈ A), drawMass ν ps = ∑ p ∈ A, ν p := by
  classical
  rw [← Fintype.piFinset_update_eq_filter_piFinset_mem _ _ hA]
  simp only [drawMass, ← Finset.prod_univ_sum]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  simp only [Function.update_self]
  have hrest : (∏ j ∈ (Finset.univ : Finset (Fin s)).erase i,
    ∑ p ∈ Function.update (fun _ => SpecdefSpec.dyadicPrimeBand P) i A j, ν p) = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    exact hν.2
  rw [hrest, one_mul]

private theorem badDraw_mass {P : ℝ} {ν : ℕ → ℝ} {s Q : ℕ}
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) :
    ∑ ps ∈ draws P s, drawMass ν ps * (if (drawProduct ps).Coprime Q then 0 else 1) ≤
      (s : ℝ) * ∑ p ∈ (SpecdefSpec.dyadicPrimeBand P).filter (fun p => p ∣ Q), ν p := by
  let A := (SpecdefSpec.dyadicPrimeBand P).filter (fun p => p ∣ Q)
  calc
    _ ≤ ∑ ps ∈ draws P s, ∑ i : Fin s, if ps i ∈ A then drawMass ν ps else 0 := by
      apply Finset.sum_le_sum
      intro ps hps
      by_cases hc : (drawProduct ps).Coprime Q
      · rw [ite_eq_left hc, mul_zero]
        exact Finset.sum_nonneg fun i _ => by
          split <;> first | exact drawMass_nonneg hν hps | exact le_rfl
      · have ⟨i, hi⟩ : ∃ i, ps i ∈ A := by
          unfold drawProduct at hc
          simp only [Nat.coprime_prod_left_iff, Finset.mem_univ, true_implies, not_forall] at hc
          obtain ⟨i, hi⟩ := hc
          exact ⟨i, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mp hps i,
            not_not.mp (mt (draw_mem hps i).1.coprime_iff_not_dvd.mpr hi)⟩⟩
        rw [ite_eq_right hc, mul_one]
        exact (show drawMass ν ps = (if ps i ∈ A then drawMass ν ps else 0) by simp [hi]).le.trans
          (Finset.single_le_sum (f := fun j => if ps j ∈ A then drawMass ν ps else 0)
            (fun j _ => by split <;>
            first | exact drawMass_nonneg hν hps | exact le_rfl) (Finset.mem_univ i))
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter, drawMass_coordinate hν A (Finset.filter_subset _ _)]
      simp [A, nsmul_eq_mul]

private theorem coprimeW_eq_mixed {t : TerminalParameters} {X P : ℝ}
    (ht : IsAdmissible t) (hL : 2 ≤ SpScaleSpec.L X)
    (hP : P ≤ SpScaleSpec.L X ^ (1 / 10 : ℝ)) (ν : ℕ → ℝ) (Q n : ℕ) :
    coprimeW t X P ν Q n =
      mixedWeight t X P ν (fun ps => if (drawProduct ps).Coprime Q then 1 else 0) n := by
  rw [mixedWeight_eq ht hL hP]
  unfold coprimeW coprimeW₀ weightedAverage
  congr 2
  apply Finset.sum_congr rfl
  intro ps _
  unfold drawProduct drawMass multipleWeight
  split_ifs <;> simp_all [smul_eq_mul]

private theorem deletion_eq_mixed {t : TerminalParameters} {X P : ℝ}
    (ht : IsAdmissible t) (hL : 2 ≤ SpScaleSpec.L X)
    (hP : P ≤ SpScaleSpec.L X ^ (1 / 10 : ℝ)) (ν : ℕ → ℝ)
    (hν : IsProbabilityWeight (SpecdefSpec.dyadicPrimeBand P) ν) (Q n : ℕ) :
    |W t X P ν n - coprimeW t X P ν Q n| =
      mixedWeight t X P ν (fun ps => if (drawProduct ps).Coprime Q then 0 else 1) n := by
  have heq : W t X P ν n - coprimeW t X P ν Q n =
      mixedWeight t X P ν (fun ps => if (drawProduct ps).Coprime Q then 0 else 1) n := by
    rw [coprimeW_eq_mixed ht hL hP, mixedWeight_eq ht hL hP, mixedWeight_eq ht hL hP]
    change ((∑ ps ∈ draws P t.sStar, drawMass ν ps * multipleWeight (drawProduct ps) n) *
      bandMark t X 1 n * bandMark t X 0 n) - _ = _
    rw [← sub_mul, ← sub_mul, ← Finset.sum_sub_distrib]
    congr 2
    apply Finset.sum_congr rfl
    intro ps _
    split_ifs <;> ring
  rw [heq, abs_of_nonneg]
  apply Finset.sum_nonneg
  intro ps hps
  apply mul_nonneg (mul_nonneg (drawMass_nonneg hν hps) (by dsimp only; split <;> norm_num))
  apply Finset.sum_nonneg
  intro q _
  apply mul_nonneg (band_law_nonneg q)
  exact Finset.sum_nonneg fun p _ => mul_nonneg (band_law_nonneg p) (multipleWeight_nonneg _ _)

private theorem card_le_four_pow (n : ℕ) : (n : ℝ) ≤ (4 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    rw [Nat.cast_succ, pow_succ]
    linarith

theorem coprime_deletion : PiecesSpec.coprimeDeletionStatement := by
  intro ι F t X Y h P ν hData ε hε
  obtain ⟨ht, ⟨hX, _⟩, hνData⟩ := hData
  obtain ⟨_, _, _, _, _, _, hP, hCap⟩ := hνData
  obtain ⟨A, hA, hCap⟩ := hCap (ε / 2) (by positivity)
  have hC : 0 < t.C := lt_of_lt_of_le (by norm_num) ht.2.1
  let δ := ε / (2 * t.C)
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK, hKbound⟩ := four_pow_card_bound δ hδ
  refine ⟨(t.sStar : ℝ) * A * K, by
    have hs : 2 ≤ t.sStar := ht.2.2.2.2.2.2.2.2.2.2.2.1
    positivity, ?_⟩
  have hL := (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 2
  filter_upwards [hL, hP, hCap] with i hL hP hCap
  intro Q N hQ S hS
  let L := SpScaleSpec.L (X i)
  let B := SpecdefSpec.dyadicPrimeBand (P i)
  let D := B.filter (fun p => p ∣ Q)
  let J := fun ps : Fin t.sStar → ℕ => if (drawProduct ps).Coprime Q then (0 : ℝ) else 1
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hmass : ∀ p ∈ D, ν i p ≤ A * L ^ (-t.aStar + ε / 2) := by
    intro p hp
    have hpB := (Finset.mem_filter.mp hp).1
    have hpl := (Finset.mem_filter.mp hpB).2
    have hpL : L ^ t.aStar ≤ (p : ℝ) := hP.1.trans hpl
    have hνp := hP.2.2.1 p hpB
    have hprod := (mul_le_mul_of_nonneg_right hpL hνp).trans (hCap p hpB)
    have hLpow := Real.rpow_pos_of_pos hLp t.aStar
    have hh : ν i p ≤ (A * L ^ (ε / 2)) / L ^ t.aStar :=
      (le_div_iff₀ hLpow).mpr (by simpa [mul_comm] using hprod)
    simpa only [mul_div_assoc, ← Real.rpow_sub hLp, show ε / 2 - t.aStar = -t.aStar + ε / 2 by ring]
      using hh
  have hD : D.card ≤ Q.primeFactors.card := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨hpB, hpQ⟩ := Finset.mem_filter.mp hp
    have hpPrime := ((mem_primesUpTo _ _).mp (Finset.mem_filter.mp hpB).1).1
    exact hpPrime.mem_primeFactors hpQ (Nat.ne_of_gt hQ.1)
  have hcard : (D.card : ℝ) ≤ K * L ^ (ε / 2) := calc
    _ ≤ (Q.primeFactors.card : ℝ) := by exact_mod_cast hD
    _ ≤ (4 : ℝ) ^ Q.primeFactors.card := card_le_four_pow _
    _ ≤ K * (Q : ℝ) ^ δ := hKbound Q hQ.1
    _ ≤ K * L ^ (ε / 2) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      have he : t.C * δ = ε / 2 := by dsimp [δ]; field_simp
      rw [← he, Real.rpow_mul hLp.le]
      exact Real.rpow_le_rpow (by positivity) hQ.2 hδ.le
  calc
    _ = ∑ n ∈ S, mixedWeight t (X i) (P i) (ν i) J n := by
      apply Finset.sum_congr rfl
      intro n _
      exact deletion_eq_mixed ht hL hP.2.1 (ν i) hP.2.2 Q n
    _ ≤ (N : ℝ) * ∑ ps ∈ draws (P i) t.sStar, drawMass (ν i) ps * J ps :=
      sum_mixedWeight_le hP.2.2 J (fun _ => by dsimp [J]; split <;> norm_num)
        S N (by positivity) (fun _ _ _ _ _ _ _ => multipleWeight_sum_le hS)
    _ ≤ (N : ℝ) * ((t.sStar : ℝ) * ∑ p ∈ D, ν i p) :=
      mul_le_mul_of_nonneg_left (badDraw_mass hP.2.2) (by positivity)
    _ ≤ _ := by
      have hb : ∑ p ∈ D, ν i p ≤ K * L ^ (ε / 2) * (A * L ^ (-t.aStar + ε / 2)) :=
        (Finset.sum_le_sum hmass).trans (by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard (by positivity))
      have hprod := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg t.sStar)) (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
      convert hprod using 1
      rw [show -t.aStar + ε = ε / 2 + (-t.aStar + ε / 2) by ring, Real.rpow_add hLp]
      ring

private theorem supported_product {Q d : ℕ} (hd : IsSupportedOnModulus Q d) :
    (∏ p : Q.primeFactors, (p : ℕ) ^ d.factorization p) = d := by
  rw [Finset.prod_coe_sort (f := fun p : ℕ => p ^ d.factorization p)]
  calc
    _ = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
      symm
      apply Finset.prod_subset hd.2
      intro p _ hp
      rw [show d.factorization p = 0 from Finsupp.notMem_support_iff.mp hp, pow_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd.1.ne').symm

private theorem prime_geometric_bound {p : ℕ} (hp : p.Prime) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((p : ℝ) ^ (-(3 / 4 : ℝ))) ^ k ≤ 4 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have ht : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 3 / 4 := by
    apply (Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 3 / 4)
      (by norm_num : (0 : ℝ) < 4)).mp
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [show -(3 / 4 : ℝ) * 4 = -(3 : ℝ) by norm_num, Real.rpow_neg,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl, show (4 : ℝ) = ((4 : ℕ) : ℝ) from rfl,
      Real.rpow_natCast]
  have hle := (Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hp₂
    (by norm_num : -(3 / 4 : ℝ) ≤ 0)).trans ht
  have hpos : 0 < (p : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  induction N with
  | zero => simp
  | succ n ih =>
    rw [geom_sum_succ]
    have hh := mul_le_mul hle ih (Finset.sum_nonneg fun _ _ => pow_nonneg hpos.le _) (by norm_num)
    linarith

private theorem rankin_sum (Q N : ℕ) :
    ∑ d ∈ (initialSegment N).filter (IsSupportedOnModulus Q), (d : ℝ) ^ (-(3 / 4 : ℝ)) ≤
      (4 : ℝ) ^ Q.primeFactors.card := by
  let A := (initialSegment N).filter (IsSupportedOnModulus Q)
  let K : Finset (Q.primeFactors → ℕ) := Fintype.piFinset fun _ => Finset.range (N + 1)
  let k (d : ℕ) (p : Q.primeFactors) := d.factorization p
  let g (v : Q.primeFactors → ℕ) : ℝ :=
    ∏ p : Q.primeFactors, ((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ) * (v p : ℝ))
  have hg (d : ℕ) (hd : d ∈ A) : g (k d) = (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
    dsimp [g, k]
    simp_rw [mul_comm (-(3 / 4 : ℝ)), Real.rpow_natCast_mul (Nat.cast_nonneg _)]
    rw [Real.finsetProd_rpow _ _ (fun p _ => by positivity) _]
    have hh := congrArg (fun n : ℕ => (n : ℝ)) (supported_product (Finset.mem_filter.mp hd).2)
    simp only [Nat.cast_prod, Nat.cast_pow] at hh
    simpa only [Finset.prod_coe_sort_eq_attach] using
      (congrArg (fun z : ℝ => z ^ (-(3 / 4 : ℝ))) hh)
  have hsub : A.image k ⊆ K := by
    intro v hv
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hv
    apply Fintype.mem_piFinset.mpr
    intro p
    have hp := Nat.prime_of_mem_primeFactors p.property
    have hn := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
    rw [Finset.mem_range]
    change d.factorization p.val < N + 1
    rw [Nat.factorization_def d hp]
    exact Nat.lt_succ_of_le ((Nat.padicValNat_le_self _).trans hn)
  have hinj : Set.InjOn k A := by
    intro d hd e he heq
    rw [← supported_product (Finset.mem_filter.mp hd).2,
      ← supported_product (Finset.mem_filter.mp he).2]
    apply Finset.prod_congr rfl
    intro p _
    exact congrArg (fun v : ℕ => p.val ^ v) (congrFun heq p)
  calc
    _ = ∑ d ∈ A, g (k d) := Finset.sum_congr rfl fun d hd => (hg d hd).symm
    _ = ∑ v ∈ A.image k, g v := (Finset.sum_image hinj).symm
    _ ≤ ∑ v ∈ K, g v := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun v _ _ => Finset.prod_nonneg fun p _ => by positivity)
    _ = ∏ p : Q.primeFactors, ∑ k ∈ Finset.range (N + 1),
          (((p : ℕ) : ℝ) ^ (-(3 / 4 : ℝ))) ^ k := by
      simp only [g, K, Real.rpow_mul_natCast (Nat.cast_nonneg _), Finset.sum_prod_piFinset]
    _ ≤ ∏ _p : Q.primeFactors, (4 : ℝ) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity)
        (fun p _ => prime_geometric_bound (Nat.prime_of_mem_primeFactors p.property) _)
    _ = _ := by simp

private theorem multipleWeight_tail {Q e N : ℕ} (L : ℝ) (hL : 0 < L)
    (hc : e.Coprime Q) {S : Finset ℕ} (hS : S ⊆ initialSegment N) :
    ∑ n ∈ S.filter (fun n => L < (modulusPart Q n : ℝ)), multipleWeight e n ≤
      (N : ℝ) * L ^ (-(1 / 4 : ℝ)) * (4 : ℝ) ^ Q.primeFactors.card := by
  let D := ((initialSegment N).filter (IsSupportedOnModulus Q)).filter (fun d : ℕ => L < (d : ℝ))
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ n ∈ S, ∑ d ∈ D, if d ∣ n then multipleWeight e n else 0 := by
      apply Finset.sum_le_sum
      intro n hn
      have hn' := Finset.mem_Icc.mp (hS hn)
      have hdn := modulusPart_dvd Q hn'.1
      have hds := modulusPart_supported Q n
      by_cases ht : L < (modulusPart Q n : ℝ)
      · have hd : modulusPart Q n ∈ D :=
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hds.1, (Nat.le_of_dvd hn'.1 hdn).trans hn'.2⟩, hds⟩, ht⟩
        simpa only [ht, hdn, ite_true] using
          (Finset.single_le_sum (f := fun d => if d ∣ n then multipleWeight e n else 0)
            (fun d (_ : d ∈ D) => by
            split <;> first | exact multipleWeight_nonneg e n | exact le_rfl) hd)
      · rw [ite_eq_right ht]
        exact Finset.sum_nonneg fun d _ => by
          split <;> first | exact multipleWeight_nonneg e n | exact le_rfl
    _ = ∑ d ∈ D, ∑ n ∈ S.filter (fun n => d ∣ n), multipleWeight e n := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]
    _ ≤ ∑ d ∈ D, (N : ℝ) / d := by
      apply Finset.sum_le_sum
      intro d hd
      have hs := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      exact multipleWeight_intersection hs.1 (coprime_of_supported hs hc) hS
    _ ≤ ∑ d ∈ D, (N : ℝ) * L ^ (-(1 / 4 : ℝ)) * (d : ℝ) ^ (-(3 / 4 : ℝ)) := by
      apply Finset.sum_le_sum
      intro d hd
      have hLd := (Finset.mem_filter.mp hd).2
      have hdp : (0 : ℝ) < d := hL.trans hLd
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one]
      have heq : (-1 : ℝ) = -(1 / 4 : ℝ) + -(3 / 4 : ℝ) := by norm_num
      rw [heq, Real.rpow_add hdp]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hL hLd.le (by norm_num : -(1 / 4 : ℝ) ≤ 0))
        (Real.rpow_nonneg hdp.le _)) (Nat.cast_nonneg N)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => Real.rpow_nonneg (Nat.cast_nonneg d) _)).trans (rankin_sum Q N)

theorem modulus_tail : PiecesSpec.modulusTailStatement := by
  intro ι F t X Y h P ν hData ε hε
  obtain ⟨ht, ⟨hX, _⟩, hνData⟩ := hData
  obtain ⟨_, _, _, _, _, _, hP, _⟩ := hνData
  have hC : 0 < t.C := lt_of_lt_of_le (by norm_num) ht.2.1
  let δ := ε / t.C
  have hδ : 0 < δ := by positivity
  obtain ⟨K, hK, hKbound⟩ := four_pow_card_bound δ hδ
  refine ⟨K, hK, ?_⟩
  have hL := (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop 2
  filter_upwards [hL, hP] with i hL hP
  intro Q N hQ S hS
  let L := SpScaleSpec.L (X i)
  let J := fun ps : Fin t.sStar → ℕ => if (drawProduct ps).Coprime Q then (1 : ℝ) else 0
  have hLp : 0 < L := lt_of_lt_of_le (by norm_num) hL
  have hmass : ∑ ps ∈ draws (P i) t.sStar, drawMass (ν i) ps * J ps ≤ 1 := by
    rw [← sum_drawMass hP.2.2 t.sStar]
    refine Finset.sum_le_sum fun ps hps => ?_
    apply mul_le_of_le_one_right (drawMass_nonneg hP.2.2 hps)
    dsimp [J]
    split <;> norm_num
  let K' := (N : ℝ) * L ^ (-(1 / 4 : ℝ)) * (4 : ℝ) ^ Q.primeFactors.card
  have hK' : 0 ≤ K' := by positivity
  calc
    _ = ∑ n ∈ S.filter (fun n => L < (modulusPart Q n : ℝ)),
        mixedWeight t (X i) (P i) (ν i) J n := by
      apply Finset.sum_congr rfl
      intro n _
      exact coprimeW_eq_mixed ht hL hP.2.1 (ν i) Q n
    _ ≤ K' * ∑ ps ∈ draws (P i) t.sStar, drawMass (ν i) ps * J ps := by
      apply sum_mixedWeight_le hP.2.2 J (fun _ => by dsimp [J]; split <;> norm_num) _ K' hK'
      intro ps hps hJ q hq p hp
      have he : (drawProduct ps).Coprime Q := by
        by_contra he
        simp [J, he] at hJ
      have hL₁ : 1 ≤ SpScaleSpec.L (X i) := le_trans (by norm_num) hL
      have hbq := band_coprime_modulus ht hL₁ hQ hq
      have hbp := band_coprime_modulus ht hL₁ hQ hp
      exact multipleWeight_tail L hLp
        (Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨he, hbq⟩, hbp⟩) hS
    _ ≤ K' := mul_le_of_le_one_right hK' hmass
    _ ≤ _ := by
      have hcard : (4 : ℝ) ^ Q.primeFactors.card ≤ K * L ^ ε := by
        refine (hKbound Q hQ.1).trans (mul_le_mul_of_nonneg_left ?_ hK.le)
        have he : t.C * δ = ε := by dsimp [δ]; field_simp
        rw [← he, Real.rpow_mul hLp.le]
        exact Real.rpow_le_rpow (by positivity) hQ.2 hδ.le
      unfold K'
      rw [Real.rpow_add hLp]
      calc
        _ ≤ (N : ℝ) * L ^ (-(1 / 4 : ℝ)) * (K * L ^ ε) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
        _ = _ := by ring

end
end LocalUniformity.Pieces
