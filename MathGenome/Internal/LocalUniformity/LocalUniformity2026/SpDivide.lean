import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.SpDivide
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bands
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpGridtests
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSeparated
import Batteries.Tactic.OpenPrivate

open Filter
open scoped BigOperators

namespace LocalUniformity.SpDivide

open SpDivideSpec SpecdefSpec GridDSpec SpScaleSpec

noncomputable section

universe w u v

open private masked_one_bounded constant_test correlation_ge correlation_bound terminal_atom_divide
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.SpSeparated

private theorem mem_logPrimeBand {X b B : ℝ} {p : ℕ} :
    p ∈ logPrimeBand X b B ↔ p.Prime ∧ L X ^ b < (p : ℝ) ∧ (p : ℝ) ≤ L X ^ B :=
  mem_completePrimeBand _ _ _

private theorem intermediateWeight_mul_prime {X P b B : ℝ} {p : ℕ}
    {ν : ℕ → ℝ} {s : ℕ} {second : Option (ℝ × ℝ)}
    (hL : 1 ≤ L X) (hP : 2 * P ≤ L X ^ b)
    (hsecond : match second with | none => True | some (b', B') => B < b' ∧ b' < B')
    (hp : p ∈ logPrimeBand X b B) (n : ℕ) :
    intermediateWeight X P ν s second (p * n) = intermediateWeight X P ν s second n := by
  obtain ⟨hpPrime, hpLo, hpHi⟩ := mem_logPrimeBand.mp hp
  have hcop q (hq : q ∈ dyadicPrimeBand P) : q.Coprime p := by
    have hq' := (mem_primesUpTo _ _).mp (Finset.mem_filter.mp hq).1
    apply (Nat.coprime_primes hq'.1 hpPrime).mpr
    intro heq
    subst q
    exact (not_lt_of_ge (hq'.2.trans hP)) hpLo
  have hinit := primeDrawWeight_coprime_dilation (dyadicPrimeBand P) ν s p n hcop
  cases second with
  | none => exact hinit
  | some band =>
    obtain ⟨b', B'⟩ := band
    have hcop' q (hq : q ∈ logPrimeBand X b' B') : q.Coprime p := by
      obtain ⟨hq', hqLo, _⟩ := mem_logPrimeBand.mp hq
      apply (Nat.coprime_primes hq' hpPrime).mpr
      intro heq
      subst q
      exact (not_lt_of_ge (hpHi.trans (Real.rpow_le_rpow_of_exponent_le hL hsecond.1.le))) hqLo
    have hband := bandWeight_coprime_dilation (logPrimeBand X b' B') p n hcop'
    change initialWeight P ν s (p * n) * bandWeight (logPrimeBand X b' B') (p * n) =
      initialWeight P ν s n * bandWeight (logPrimeBand X b' B') n
    rw [show initialWeight P ν s (p * n) = initialWeight P ν s n from hinit, hband]

private theorem sum_divisor_samples (I : ShortInterval) {p : ℕ} (hp : 0 < p)
    (F : ℤ → ℂ) :
    (∑ n ∈ I.integers, if 0 < n ∧ p ∣ n.toNat then F n else 0) =
      ∑ n ∈ (I.divide p).integers, if 0 < n then F ((p : ℤ) * n) else 0 := by
  classical
  simp only [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun n _ => (p : ℤ) * n) ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hn0⟩ := Finset.mem_filter.mp hn
    have hpz : (0 : ℤ) < p := by exact_mod_cast hp
    refine Finset.mem_filter.mpr ⟨?_, mul_pos hpz hn0, ?_⟩
    · rw [mem_integers, Int.cast_mul, Int.cast_natCast]
      simpa only [mul_comm] using
        (mem_divide I p n (by exact_mod_cast hp)).mp ((mem_integers _ _).mp hn)
    · rw [Int.toNat_mul hpz.le hn0.le, Int.toNat_natCast]
      exact dvd_mul_right _ _
  · intro n _ m _ heq
    exact mul_left_cancel₀ (by exact_mod_cast hp.ne') heq
  · intro n hn
    obtain ⟨hn, hn0, hdvd⟩ := Finset.mem_filter.mp hn
    obtain ⟨m, hm⟩ := hdvd
    have hmul : n = (p : ℤ) * (m : ℤ) := by
      calc
        n = (n.toNat : ℤ) := (Int.toNat_of_nonneg hn0.le).symm
        _ = (p : ℤ) * (m : ℤ) := by exact_mod_cast hm
    have hm0 : (0 : ℤ) < m := by
      by_contra! h
      rw [hmul] at hn0
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) h)) hn0
    refine ⟨(m : ℤ), Finset.mem_filter.mpr ⟨?_, hm0⟩, hmul.symm⟩
    rw [mem_integers, mem_divide _ _ _ (by exact_mod_cast hp)]
    have h := (mem_integers _ _).mp hn
    simpa only [hmul, Int.cast_mul, Int.cast_natCast, mul_comm] using h
  · intros
    rfl

theorem divideIdentity : divideIdentityStatement := by
  classical
  intro X P b B ν s second I ρ α A hL hb hB hP hsecond hrel
  let R := logPrimeBand X b B
  let W := intermediateWeight X P ν s second
  let mass : ℂ := (harmonicMass R : ℂ)
  have hcalc (n : ℤ) :
      (intervalWeight (terminalWeight X P ν s b B second) n : ℂ) *
          (zeroExtend ρ n * conjugate (A n)) =
        ∑ p ∈ R, if 0 < n ∧ p ∣ n.toNat then
          mass⁻¹ * ((W n.toNat : ℂ) * (ρ n.toNat * conjugate (A n))) else 0 := by
    by_cases hn : 0 < n
    · simp only [intervalWeight, hn, zeroExtend, ite_true, true_and, terminalWeight, W, logPrimeBandWeight, bandWeight, R, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_sum, mass]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro p hp
      split_ifs <;> simp_all
      ring
    · simp [intervalWeight, hn]
  rw [weightedBias, ShortInterval.average]
  simp_rw [hcalc]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 := (mem_logPrimeBand.mp hp).1.pos
  rw [sum_divisor_samples I hp0]
  have hterm (n : ℤ) :
      (if 0 < n then mass⁻¹ * ((W ((p : ℤ) * n).toNat : ℂ) *
          (ρ ((p : ℤ) * n).toNat * conjugate (A ((p : ℤ) * n)))) else 0) =
        (mass⁻¹ * α p) * ((intervalWeight W n : ℂ) *
          (zeroExtend ρ n * conjugate (dilateTest p A n))) := by
    by_cases hn : 0 < n
    · simp only [hn, ite_true, intervalWeight, zeroExtend, dilateTest,
        Int.toNat_mul (Int.natCast_nonneg p) hn.le, Int.toNat_natCast]
      have hW : W (p * n.toNat) = W n.toNat := intermediateWeight_mul_prime hL hP hsecond hp _
      rw [(hrel p hp).2 _ (Int.pos_iff_toNat_pos.mp hn), hW]
      ring
    · simp [intervalWeight, zeroExtend, hn]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  unfold weightedBias ShortInterval.average
  change _ / (I.length : ℂ) =
    α p / ((p : ℂ) * mass) *
      ((∑ n ∈ (I.divide (p : ℝ)).integers,
        (intervalWeight W n : ℂ) * (zeroExtend ρ n * conjugate (dilateTest p A n))) /
        ((I.length / (p : ℝ) : ℝ) : ℂ))
  rw [Complex.ofReal_div, Complex.ofReal_natCast]
  by_cases hmass : mass = 0
  · simp [hmass]
  by_cases hlen : I.length = 0
  · simp [hlen]
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  have hlen' : (I.length : ℂ) ≠ 0 := by exact_mod_cast hlen
  generalize (∑ n ∈ (I.divide (p : ℝ)).integers,
      (intervalWeight W n : ℂ) * (zeroExtend ρ n * conjugate (dilateTest p A n))) = z
  field_simp

theorem badMass : badMassStatement.{u,v} := by
  classical
  intro G k d M basis v X b B U hL hU hg hlen hno
  have hb : 0 < L X ^ b := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  unfold harmonicMass
  simp only [one_div]
  apply SpGridtests.badDividedPrimeMass (L X ^ b) (L X ^ B) _ hU hb hg hlen hno
  intro p hp
  have hm := Finset.mem_filter.mp (show p ∈ badPrimes basis v (logPrimeBand X b B) U from hp)
  obtain ⟨hprime, hlo, hhi⟩ := mem_logPrimeBand.mp hm.1
  exact ⟨hprime, hlo.le, hhi, hm.2⟩

private theorem tendsto_L {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) : Tendsto (fun i => L (X i)) l atTop :=
  Real.tendsto_log_atTop.comp hX

private theorem tendsto_tStar {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) : Tendsto (fun i => tStar (X i)) l atTop :=
  Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (tendsto_L hX))

private theorem eventually_absorb_constant {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (A C : ℝ) (hA : 0 < A) (hC : 0 < C) :
    ∀ᶠ i in l, C * Real.exp (-(tStar (X i) ^ (A + 1))) ≤ Real.exp (-(tStar (X i) ^ A)) := by
  filter_upwards [(tendsto_tStar hX).eventually_ge_atTop (max 1 (1 + Real.log C))] with i hi
  have ht : 1 ≤ tStar (X i) := (le_max_left _ _).trans hi
  have ht' : 1 + Real.log C ≤ tStar (X i) := (le_max_right _ _).trans hi
  have hpow : 1 ≤ tStar (X i) ^ A := Real.one_le_rpow ht hA.le
  rw [← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp,
    Real.rpow_add (zero_lt_one.trans_le ht), Real.rpow_one]
  nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr ht)]

private theorem eventual_separated_at_all_primes
    (hsep : SpSeparatedSpec.separatedStatement.{w,u,v})
    {ι : Type w} (l : Filter ι) (X P Y : ι → ℝ) (ν : ι → ℕ → ℝ)
    (a b B : ℝ) (s : ℕ) (second : Option (ℝ × ℝ)) (scale : ℝ)
    (hX : Tendsto X l atTop) (hY : IsLogarithmicScale l X Y)
    (hw : IsTerminalWeightData l a b B s second X P ν) (hscale : 0 < scale)
    (D k M : ℕ) (H F u v A : ℝ) (hH : 0 < H) (hF : 0 < F) (hu : 0 < u)
    (huv : u ≤ v) (hA : 0 < A) :
    ∀ᶠ i in l, ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ L (X i) ^ B →
      let R : ShortInterval := ⟨0, scale * Y i / p⟩
      ∀ ell : ℝ, L (X i) ^ u ≤ ell → ell ≤ L (X i) ^ v →
      ∀ (m : ℕ) (I : Fin m → ShortInterval), SpSeparatedSpec.IsSeparated R ell H M I →
      (∑ j, SpSeparatedSpec.separatedCorrelation.{u,v} D k (spectralEnvelope F (X i))
        ell (intermediateWeight (X i) (P i) (ν i) s second) (I j)) / R.length ≤
        Real.exp (-(tStar (X i) ^ A)) := by
  classical
  let Good (i : ι) (p : ℕ) : Prop :=
    let R : ShortInterval := ⟨0, scale * Y i / p⟩
    ∀ ell : ℝ, L (X i) ^ u ≤ ell → ell ≤ L (X i) ^ v →
    ∀ (m : ℕ) (I : Fin m → ShortInterval), SpSeparatedSpec.IsSeparated R ell H M I →
    (∑ j, SpSeparatedSpec.separatedCorrelation.{u,v} D k (spectralEnvelope F (X i))
        ell (intermediateWeight (X i) (P i) (ν i) s second) (I j)) / R.length ≤
      Real.exp (-(tStar (X i) ^ A))
  change ∀ᶠ i in l, ∀ p : ℕ, 1 ≤ p → (p : ℝ) ≤ L (X i) ^ B → Good i p
  let Fails (i : ι) := ∃ p : ℕ, 1 ≤ p ∧ (p : ℝ) ≤ L (X i) ^ B ∧ ¬ Good i p
  let prime (i : ι) : ℕ := if h : Fails i then h.choose else 1
  have hprime i (hi : Fails i) : 1 ≤ prime i ∧ (prime i : ℝ) ≤ L (X i) ^ B ∧ ¬ Good i (prime i) := by
    simpa only [prime, dite_eq_left hi] using hi.choose_spec
  let R (i : ι) : ShortInterval := ⟨0, scale * Y i / prime i⟩
  have hR : SpWeightSpec.IsLongInterval l X R := by
    obtain ⟨K, hK, hYK⟩ := hY
    have hb := hw.2.2.1
    have hB := hw.2.2.2.1
    refine ⟨⟨K + B + 1, by linarith, ?_⟩, Eventually.of_forall fun _ => le_rfl⟩
    filter_upwards [hYK, (tendsto_L hX).eventually_ge_atTop (max 1 (max scale scale⁻¹)),
      hX.eventually_ge_atTop 1] with i hi hLi hXi
    have hL1 : 1 ≤ L (X i) := (le_max_left _ _).trans hLi
    have hL0 : 0 < L (X i) := zero_lt_one.trans_le hL1
    have hscale1 : scale ≤ L (X i) := (le_max_left _ _).trans ((le_max_right _ _).trans hLi)
    have hscale2 : (L (X i))⁻¹ ≤ scale := by
      apply inv_le_of_inv_le₀ hscale
      exact (le_max_right _ _).trans ((le_max_right _ _).trans hLi)
    have hp : 1 ≤ (prime i : ℝ) ∧ (prime i : ℝ) ≤ L (X i) ^ B := by
      by_cases hf : Fails i
      · exact ⟨by exact_mod_cast (hprime i hf).1, (hprime i hf).2.1⟩
      · simpa [prime, hf] using Real.one_le_rpow hL1 (by linarith : 0 ≤ B)
    have hp0 : 0 < (prime i : ℝ) := zero_lt_one.trans_le hp.1
    have hy0 : 0 ≤ Y i / X i := (Real.rpow_nonneg hL0.le _).trans hi.1
    change L (X i) ^ (-(K + B + 1)) ≤ scale * Y i / (prime i : ℝ) / X i ∧
      scale * Y i / (prime i : ℝ) / X i ≤ L (X i) ^ (K + B + 1)
    rw [show scale * Y i / (prime i : ℝ) / X i =
      scale * (Y i / X i) / (prime i : ℝ) by ring]
    constructor
    · rw [le_div_iff₀ hp0]
      calc
        L (X i) ^ (-(K + B + 1)) * (prime i : ℝ) ≤
            L (X i) ^ (-(K + B + 1)) * L (X i) ^ B :=
          mul_le_mul_of_nonneg_left hp.2 (Real.rpow_nonneg hL0.le _)
        _ = (L (X i))⁻¹ * L (X i) ^ (-K) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_neg_one, ← Real.rpow_add hL0]
          congr 1
          ring
        _ ≤ scale * (Y i / X i) :=
          mul_le_mul hscale2 hi.1 (Real.rpow_nonneg hL0.le _) hscale.le
    · calc
        scale * (Y i / X i) / (prime i : ℝ) ≤ scale * (Y i / X i) :=
          div_le_self (mul_nonneg hscale.le hy0) hp.1
        _ ≤ L (X i) * L (X i) ^ K := mul_le_mul hscale1 hi.2 hy0 hL0.le
        _ ≤ L (X i) ^ (K + B + 1) := by
          nth_rw 1 [← Real.rpow_one (L (X i))]
          rw [← Real.rpow_add hL0]
          apply Real.rpow_le_rpow_of_exponent_le hL1
          linarith
  obtain ⟨C, hC, hbound⟩ :=
    hsep l X P ν a b B s second R hX hw hR D k M H F u v hH hF hu huv (A + 1) (by positivity)
  filter_upwards [hbound, eventually_absorb_constant hX A C hA hC] with i hi hi'
  by_contra h
  push Not at h
  have hf : Fails i := h
  apply (hprime i hf).2.2
  intro ell helo hehi m I hI
  exact (hi ell helo hehi m I hI _ (by simp)).trans hi'


private theorem corr_le_sep {D k : ℕ} {Q ell : ℝ} {W : ℕ → ℝ} {I J : ShortInterval}
    (hJI : J.points ⊆ I.points) {A : IntegerSequence}
    (hQ : 1 ≤ Q) (hA : SpSeparatedSpec.IsTest.{u,v} D k Q ell A) :
    ‖∑ n ∈ J.integers, ((intervalWeight W n - 1 : ℝ) : ℂ) * A n‖ ≤
      SpSeparatedSpec.separatedCorrelation.{u,v} D k Q ell W I := by
  refine (correlation_ge hA).trans (le_ciSup
    (f := fun K : {J : ShortInterval // J.points ⊆ I.points} =>
      SpSeparatedSpec.correlation.{u,v} D k Q ell W K.val.integers) ?_ ⟨J, hJI⟩)
  refine ⟨∑ n ∈ I.integers, |intervalWeight W n - 1|, ?_⟩
  rintro _ ⟨K, rfl⟩
  refine (correlation_bound D k Q ell W K.val.integers hQ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _)
  intro n hn
  exact (mem_integers _ _).mpr (K.property ((mem_integers _ _).mp hn))

private theorem integerCount_le (I : ShortInterval) (hI : 0 ≤ I.length) :
    (I.integers.card : ℝ) ≤ I.length + 1 := by
  have hfloor : ⌊I.v⌋ ≤ ⌊I.v + I.length⌋ := Int.floor_mono (by linarith)
  have hcard : (I.integers.card : ℤ) = ⌊I.v + I.length⌋ - ⌊I.v⌋ := by
    simp only [ShortInterval.integers, Int.card_Ioc]
    exact Int.toNat_of_nonneg (sub_nonneg.mpr hfloor)
  have hcast : (I.integers.card : ℝ) = (⌊I.v + I.length⌋ : ℝ) - (⌊I.v⌋ : ℝ) := by
    exact_mod_cast hcard
  rw [hcast]
  linarith [Int.floor_le (I.v + I.length), Int.lt_floor_add_one I.v]

private theorem meanWeight_eq (J : ShortInterval) (W : ℕ → ℝ) :
    meanWeight J W = (∑ n ∈ J.integers, intervalWeight W n) / J.length := by
  simp [meanWeight, ShortInterval.average, Complex.div_ofReal_re]

private theorem excess_le_separated (D k : ℕ) (Q : ℝ) (W : ℕ → ℝ)
    (J : ShortInterval) (hJ : 4 ≤ J.length) (hQ : 1 ≤ Q) :
    (if 2 < meanWeight J W then meanWeight J W else 0) ≤
      3 * SpSeparatedSpec.separatedCorrelation.{0,0} D k Q J.length W J / J.length := by
  have hc := corr_le_sep (W := W) (I := J) (J := J) (Set.Subset.rfl) hQ
    (constant_test.{0,0} D k Q J.length hQ)
  simp only [mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs] at hc
  have hJ0 : 0 < J.length := by linarith
  split_ifs with hmass
  · rw [meanWeight_eq] at hmass ⊢
    rw [lt_div_iff₀ hJ0] at hmass
    apply div_le_div_of_nonneg_right _ hJ0.le
    have hcount := integerCount_le J hJ0.le
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hc
    linarith [le_abs_self ((∑ n ∈ J.integers, intervalWeight W n) - (J.integers.card : ℝ))]
  · positivity [le_trans (abs_nonneg _) hc]

private theorem divided_isSeparated {m : ℕ} (I : Fin m → ShortInterval)
    (Y h lo hi p : ℝ) (hY : 0 < Y) (hh : 0 < h) (hlo : 0 < lo) (hp : 0 < p)
    (hdisj : Pairwise fun i j => Disjoint (I i).points (I j).points)
    (hlist : ∀ j, lo * Y ≤ (I j).v ∧ (I j).v ≤ hi * Y ∧ (I j).length = h) :
    SpSeparatedSpec.IsSeparated ⟨0, (hi + 1) * Y / p⟩ (h / p) 1 1 (fun j => (I j).divide p) := by
  constructor
  · intro j
    obtain ⟨hleft, hright, hlen⟩ := hlist j
    change (_ ∧ (I j).v / p ≤ 0 + (hi + 1) * Y / p) ∧
      0 ≤ (I j).length / p ∧ (I j).length / p ≤ 1 * (h / p)
    refine ⟨⟨div_nonneg ((mul_pos hlo hY).le.trans hleft) hp.le, ?_⟩, ?_, ?_⟩
    · rw [zero_add, div_le_div_iff_of_pos_right hp]
      linarith
    · rw [hlen]
      positivity
    · simp [hlen]
  · intro x
    apply Finset.card_le_one.mpr
    intro i hi' j hj'
    by_contra hne
    have hnot := Set.disjoint_left.mp (hdisj hne)
    have hi'' := (Finset.mem_filter.mp hi').2
    have hj'' := (Finset.mem_filter.mp hj').2
    change x < (I i).v / p ∧ (I i).v / p ≤ x + h / p at hi''
    change x < (I j).v / p ∧ (I j).v / p ≤ x + h / p at hj''
    have hij : (I j).v < (I i).v + h := by
      rw [← div_lt_div_iff_of_pos_right hp, add_div]
      linarith [hi''.1, hj''.2]
    have hji : (I i).v < (I j).v + h := by
      rw [← div_lt_div_iff_of_pos_right hp, add_div]
      linarith [hj''.1, hi''.2]
    apply hnot (a := min ((I i).v + h) ((I j).v + h))
    · change (I i).v < _ ∧ _ ≤ (I i).v + (I i).length
      rw [(hlist i).2.2]
      exact ⟨lt_min (by linarith) hji, min_le_left _ _⟩
    · change (I j).v < _ ∧ _ ≤ (I j).v + (I j).length
      rw [(hlist j).2.2]
      exact ⟨lt_min hij (by linarith), min_le_right _ _⟩

private theorem eventually_divided_lengths {ι : Type*}
    (l : Filter ι) (X Y h : ι → ℝ) (b B hLo : ℝ)
    (hscale : IsTerminalScale l B X Y h) (hB : 0 ≤ B) (hlo : 0 < hLo) :
    ∃ v : ℝ, 1 ≤ v ∧ ∀ᶠ i in l, 0 < Y i ∧ 4 ≤ L (X i) ∧
      ∀ h' : ℝ, hLo * h i ≤ h' → h' ≤ h i / hLo →
      ∀ p ∈ logPrimeBand (X i) b B, L (X i) ^ (1 : ℝ) ≤ h' / (p : ℝ) ∧
        h' / (p : ℝ) ≤ L (X i) ^ v := by
  obtain ⟨hX, ⟨J, _, hJ⟩, K, hK, hlength⟩ := hscale
  refine ⟨K + 1, by linarith, ?_⟩
  filter_upwards [hJ, hlength, hX.eventually_ge_atTop 1,
    (tendsto_L hX).eventually_ge_atTop (max 4 hLo⁻¹)] with i hi hlen hX1 hLi
  have hL4 := (le_max_left _ _).trans hLi
  have hL1 : 1 ≤ L (X i) := by linarith
  have hL0 : 0 < L (X i) := by linarith
  have hhLo := (le_max_right _ _).trans hLi
  refine ⟨?_, hL4, ?_⟩
  · simpa only [zero_mul] using (lt_div_iff₀ (zero_lt_one.trans_le hX1)).mp
      ((Real.rpow_pos_of_pos hL0 (-J)).trans_le hi.1)
  ·
    intro h' hh₁ hh₂ p hp
    have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast (mem_logPrimeBand.mp hp).1.pos
    have hp0 := zero_lt_one.trans_le hp1
    have hh : 0 < h i := (Real.rpow_pos_of_pos hL0 _).trans_le hlen.1
    have hh' : 0 < h' := (mul_pos hlo hh).trans_le hh₁
    constructor
    · rw [le_div_iff₀ hp0]
      calc
        L (X i) ^ (1 : ℝ) * (p : ℝ) ≤ L (X i) ^ (1 : ℝ) * L (X i) ^ B :=
          mul_le_mul_of_nonneg_left (mem_logPrimeBand.mp hp).2.2 (Real.rpow_nonneg hL0.le _)
        _ ≤ L (X i) ^ (-1 : ℝ) * L (X i) ^ (10 * B + 2) := by
          rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
          exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ ≤ hLo * h i := by
          rw [Real.rpow_neg_one]
          exact mul_le_mul (inv_le_of_inv_le₀ hlo hhLo) hlen.1
            (Real.rpow_nonneg hL0.le _) hlo.le
        _ ≤ h' := hh₁
    · calc
        h' / (p : ℝ) ≤ h' := div_le_self hh'.le hp1
        _ ≤ h i / hLo := hh₂
        _ ≤ L (X i) ^ K * L (X i) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul hlen.2 hhLo (inv_nonneg.mpr hlo.le) (Real.rpow_nonneg hL0.le _)
        _ = L (X i) ^ (K + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]

theorem excessMass : excessMassStatement.{w} := by
  classical
  intro ι l X P Y h ν a b B s second lo hi hLo hscale hw hlo hhi hhLo A hA
  have hB : 0 ≤ B := by linarith [hw.2.2.1, hw.2.2.2.1]
  have hhi' : 0 < hi + 1 := by linarith
  obtain ⟨v, hv, hlength⟩ := eventually_divided_lengths l X Y h b B hLo hscale hB hhLo
  have hbound := eventual_separated_at_all_primes SpSeparated.separated.{w,0,0} l X P Y ν a b B s second (hi + 1)
    hscale.1 hscale.2.1 hw hhi' 0 0 1 1 1 1 v A one_pos one_pos one_pos hv hA
  refine ⟨3 * (hi + 1), by positivity, ?_⟩
  filter_upwards [hlength, hbound, (tendsto_tStar hscale.1).eventually_ge_atTop 1,
    (tendsto_L hscale.1).eventually_ge_atTop 1,
    hscale.2.2.choose_spec.2] with i hiLen hiBound ht hL hlen
  intro h' hh₁ hh₂ m I hdisj hlist
  let R := logPrimeBand (X i) b B
  let W := intermediateWeight (X i) (P i) (ν i) s second
  let err := Real.exp (-(tStar (X i) ^ A))
  let C := 3 * (hi + 1)
  have hh : 0 < h' :=
    (mul_pos hhLo ((Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _).trans_le hlen.1)).trans_le hh₁
  have hN : 0 < N (Y i) h' := div_pos hiLen.1 hh
  have hQ : 1 ≤ spectralEnvelope 1 (X i) := by
    unfold spectralEnvelope
    apply Real.one_le_exp
    exact Real.rpow_nonneg (zero_le_one.trans ht) _
  change (∑ p ∈ R, harmonicLaw R p * ∑ j,
      if 2 < meanWeight ((I j).divide p) W then meanWeight ((I j).divide p) W else 0) /
    N (Y i) h' ≤ C * err
  by_cases hR : R.Nonempty
  · have hlaw := harmonicLaw_isProbabilityWeight R hR (fun p hp => (mem_logPrimeBand.mp hp).1)
    rw [div_le_iff₀ hN]
    calc
      _ ≤ ∑ p ∈ R, harmonicLaw R p * (C * err * N (Y i) h') := by
        apply Finset.sum_le_sum
        intro p hp
        apply mul_le_mul_of_nonneg_left _ (hlaw.1 p hp)
        obtain ⟨hmin, hmax⟩ := hiLen.2.2 h' hh₁ hh₂ p hp
        have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_logPrimeBand.mp hp).1.pos
        have hell : 4 ≤ h' / (p : ℝ) := hiLen.2.1.trans (by simpa only [Real.rpow_one] using hmin)
        have hsep' := divided_isSeparated I (Y i) h' lo hi p hiLen.1 hh hlo hp0 hdisj hlist
        have hcorr := hiBound p (mem_logPrimeBand.mp hp).1.pos (mem_logPrimeBand.mp hp).2.2 (h' / (p : ℝ)) hmin hmax m _ hsep'
        have hRlen : 0 < (hi + 1) * Y i / (p : ℝ) := div_pos (mul_pos hhi' hiLen.1) hp0
        change (∑ j, SpSeparatedSpec.separatedCorrelation.{0,0} 0 0 (spectralEnvelope 1 (X i))
          (h' / (p : ℝ)) W ((I j).divide p)) / ((hi + 1) * Y i / (p : ℝ)) ≤ err at hcorr
        rw [div_le_iff₀ hRlen] at hcorr
        have hden : 0 < h' / (p : ℝ) := div_pos hh hp0
        calc
          _ ≤ ∑ j, 3 * SpSeparatedSpec.separatedCorrelation.{0,0} 0 0 (spectralEnvelope 1 (X i))
              (h' / (p : ℝ)) W ((I j).divide p) / (h' / (p : ℝ)) := by
            apply Finset.sum_le_sum
            intro j _
            have heq : ((I j).divide (p : ℝ)).length = h' / (p : ℝ) := by
              simp [ShortInterval.divide, (hlist j).2.2]
            simpa only [heq] using excess_le_separated 0 0 _ W ((I j).divide p) (heq.symm ▸ hell) hQ
          _ ≤ 3 * (err * ((hi + 1) * Y i / (p : ℝ))) / (h' / (p : ℝ)) := by
            rw [← Finset.sum_div, ← Finset.mul_sum]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcorr (by norm_num)) hden.le
          _ = C * err * N (Y i) h' := by
            unfold C N
            field_simp [hp0.ne']
      _ = _ := by rw [← Finset.sum_mul, hlaw.2, one_mul]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hR]
    simp only [Finset.sum_empty, zero_div]
    exact mul_nonneg (mul_nonneg (by norm_num) hhi'.le) (Real.exp_nonneg _)

private theorem weighted_cauchy_schwarz {S : Finset ℤ}
    (W : ℤ → ℝ) (ρ H : IntegerSequence)
    (hw : ∀ n ∈ S, 0 ≤ W n) (hρ : ∀ n ∈ S, ‖ρ n‖ ≤ 1) :
    ‖∑ n ∈ S, (W n : ℂ) * ρ n * H n‖ ^ 2 ≤
      (∑ n ∈ S, W n) * ∑ n ∈ S, W n * ‖H n‖ ^ 2 := by
  have hle : ‖∑ n ∈ S, (W n : ℂ) * ρ n * H n‖ ≤ ∑ n ∈ S, W n * ‖H n‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw n hn)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (hw n hn) (hρ n hn))
      (norm_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans ?_
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S hw
  · exact fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)
  · intro n _
    exact (by ring : (W n * ‖H n‖)^2 = W n * (W n * ‖H n‖^2)).le

private theorem phase_aligned_gram {ι : Type*}
    (S : Finset ℤ) (V : Finset ι) (W : ℤ → ℝ) (ρ : IntegerSequence)
    (B : ι → IntegerSequence) (hw : ∀ n ∈ S, 0 ≤ W n) (hρ : ∀ n ∈ S, ‖ρ n‖ ≤ 1) :
    (∑ i ∈ V, ‖∑ n ∈ S, (W n : ℂ) * ρ n * conjugate (B i n)‖) ^ 2 ≤
      (∑ n ∈ S, W n) *
        ∑ i ∈ V, ∑ j ∈ V, ‖∑ n ∈ S, (W n : ℂ) * (B i n * conjugate (B j n))‖ := by
  let C i := ∑ n ∈ S, (W n : ℂ) * ρ n * conjugate (B i n)
  let c i := conjugate (C i) / (‖C i‖ : ℂ)
  let H n := ∑ i ∈ V, c i * conjugate (B i n)
  have hc i : c i * C i = (‖C i‖ : ℂ) := by
    by_cases h : C i = 0
    · simp [h]
    · have hz : (‖C i‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h)
      dsimp [c]
      rw [div_mul_eq_mul_div, mul_comm (conjugate _), show
        C i * conjugate (C i) = (‖C i‖ : ℂ)^2 from Complex.mul_conj' _]
      field_simp
  have hcBound i : ‖c i‖ ≤ 1 := by
    dsimp [c]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    rw [show ‖conjugate (C i)‖ = ‖C i‖ from Complex.norm_conj _]
    exact div_self_le_one _
  have hsum : (∑ i ∈ V, (‖C i‖ : ℂ)) = ∑ n ∈ S, (W n : ℂ) * ρ n * H n := by
    simp_rw [← hc, C, Finset.mul_sum, H, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hgram :
      (∑ n ∈ S, (W n : ℂ) * (H n * conjugate (H n))) =
        ∑ i ∈ V, ∑ j ∈ V, (conjugate (c i) * c j) *
          ∑ n ∈ S, (W n : ℂ) * (B i n * conjugate (B j n)) := by
    have hH n : conjugate (H n) = ∑ i ∈ V, conjugate (c i) * B i n := by
      simp only [H, conjugate, star_sum, star_mul', star_star]
    simp_rw [hH, H, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have henergy :
      (∑ n ∈ S, W n * ‖H n‖ ^ 2) ≤
        ∑ i ∈ V, ∑ j ∈ V, ‖∑ n ∈ S, (W n : ℂ) * (B i n * conjugate (B j n))‖ := by
    rw [← Real.norm_of_nonneg
      (Finset.sum_nonneg fun n hn => mul_nonneg (hw n hn) (sq_nonneg _)),
      ← Complex.norm_real]
    push_cast
    simp_rw [← Complex.mul_conj']
    change ‖∑ n ∈ S, (W n : ℂ) * (H n * conjugate (H n))‖ ≤ _
    rw [hgram]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_mul, show ‖conjugate (c i)‖ = ‖c i‖ from Complex.norm_conj _]
    exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (hcBound i) (norm_nonneg _) (hcBound j))
  change (∑ i ∈ V, ‖C i‖) ^ 2 ≤ _
  rw [← Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg (C i)), ← Complex.norm_real]
  push_cast
  rw [hsum]
  exact (weighted_cauchy_schwarz W ρ H hw hρ).trans
    (mul_le_mul_of_nonneg_left henergy (Finset.sum_nonneg hw))

private theorem divided_atom {D k d : ℕ} {G : NilpotentLieGroup.{u,v}}
    {M : FilteredNilmanifold G (d * filtrationStretch D k d)}
    (basis : AdaptedIntegralBasis M d) (v : WindowTest M) (Q : ℝ) (p : ℕ)
    (hp : 0 < p) (hLen : 0 < v.window.length) (hd : d ≠ 0) (hdD : d ≤ D)
    (hLayer : ∀ j, M.layer j = characteristicLayer G D k d j)
    (hBasis : basis.structureConstantsHeightAtMost Q)
    (hg : M.IsAdapted v.g) (hLip : basis.LipschitzObservable v.observable)
    (hLipQ : basis.lipschitzNorm v.observable ≤ Q) (hF : ∀ z, ‖v.observable z‖ ≤ 1)
    (hsmooth : IsSmoothMask Q v.smoothMask) (hperiod : IsPeriodicMask Q v.periodicMask) :
    IsTerminalAtom.{u,v} D k d Q (v.window.divide (p : ℝ)) (dilateTest p v.test) := by
  apply terminal_atom_divide hp
  let f : IntegerSequence := fun n =>
    v.observable (QuotientGroup.mk (v.g (n : ℝ)) : M.Quotient)
  refine ⟨hLen, v.smoothMask, v.periodicMask, f, hsmooth, hperiod, ?_, fun _ _ => rfl⟩
  simp only [IsTerminalNilsequence, hd, ite_false]
  exact ⟨hdD, G, M, basis, v.g, v.observable, hLayer, hBasis, hg, hLip, hLipQ, hF, fun _ => rfl⟩

private theorem maskedTest_mono {D k : ℕ} {Q U ell : ℝ} {A : IntegerSequence}
    (h : SpSeparatedSpec.IsMaskedTest.{u,v} D k Q ell A) (hle : Q ≤ U) :
    SpSeparatedSpec.IsMaskedTest.{u,v} D k U ell A := by
  obtain ⟨m, v, f, K, r, hm, hlip, hnorm, ⟨hv, q, hq, hqQ, hper⟩, hf, heq⟩ := h
  refine ⟨m, v, f, K, r, hm, hlip, hnorm.trans hle, ⟨hv, q, hq, hqQ.trans hle, hper⟩, ?_, heq⟩
  unfold IsTerminalNilsequence at hf ⊢
  by_cases hr : r = 0
  · simp only [hr, ite_true] at hf ⊢
    obtain ⟨c, hc, hcQ, heqf⟩ := hf
    exact ⟨c, hc, hcQ.trans hle, heqf⟩
  · simp only [hr, ite_false] at hf ⊢
    obtain ⟨hrD, N, M, basis, g, F, hLayer, hbasis, hg, hLip, hLipQ, hF, heqf⟩ := hf
    have hbasis' : basis.structureConstantsHeightAtMost U := by
      intro i j n
      obtain ⟨a, ha, hheight⟩ := hbasis i j n
      exact ⟨a, ha, hheight.trans hle⟩
    exact ⟨hrD, N, M, basis, g, F, hLayer, hbasis', hg, hLip, hLipQ.trans hle, hF, heqf⟩

private theorem primeDrawWeight_nonnegative (band : Finset ℕ) (ν : ℕ → ℝ)
    (hnonneg : ∀ p ∈ band, 0 ≤ ν p) (s n : ℕ) : 0 ≤ primeDrawWeight band ν s n := by
  unfold primeDrawWeight weightedAverage
  apply Finset.sum_nonneg
  intro ps hps
  rw [smul_eq_mul]
  apply mul_nonneg (Finset.prod_nonneg fun j _ => hnonneg _ ((Fintype.mem_piFinset.mp hps) j))
  dsimp only
  split_ifs <;> positivity

private theorem bandWeight_nonnegative (band : Finset ℕ) (n : ℕ) : 0 ≤ bandWeight band n := by
  unfold bandWeight harmonicMass
  exact mul_nonneg (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => by positivity))
    (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)

private theorem intermediateWeight_nonnegative (X P : ℝ) (ν : ℕ → ℝ) (s : ℕ)
    (second : Option (ℝ × ℝ)) (hν : ∀ p ∈ dyadicPrimeBand P, 0 ≤ ν p) (n : ℕ) :
    0 ≤ intermediateWeight X P ν s second n := by
  have h := primeDrawWeight_nonnegative _ _ hν s n
  cases second with
  | none => exact h
  | some band => exact mul_nonneg h (bandWeight_nonnegative _ n)

private theorem weightedBias_le_meanWeight (I : ShortInterval) (W : ℕ → ℝ)
    (ρ : ArithmeticSequence) (A : IntegerSequence)
    (hI : 0 < I.length) (hW : ∀ n, 0 ≤ W n) (hρ : OneBounded ρ)
    (hA : ∀ n ∈ I.integers, ‖A n‖ ≤ 1) :
    ‖weightedBias I W ρ A‖ ≤ meanWeight I W := by
  rw [weightedBias, ShortInterval.average, meanWeight_eq, norm_div, Complex.norm_real,
    Real.norm_of_nonneg hI.le]
  apply div_le_div_of_nonneg_right _ hI.le
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  by_cases hn0 : 0 < n
  · have hw := hW n.toNat
    simp only [intervalWeight, hn0, ite_true, norm_mul, zeroExtend,
      show ‖conjugate (A n)‖ = ‖A n‖ from Complex.norm_conj _, Complex.norm_real,
      Real.norm_of_nonneg hw]
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hw (norm_nonneg _)) (hA n hn)).trans
      (mul_le_of_le_one_right hw (hρ _ (Int.pos_iff_toNat_pos.mp hn0)))
  · simp [intervalWeight, hn0]

/-- A harmonic average retains mass after throwing out high-weight windows
and the divided obstructions on the remaining windows. -/
private theorem retain_successes {ι : Type*} (V : Finset ι) (R : Finset ℕ)
    (μ : ℕ → ℝ) (A w : ι → ℕ → ℝ) (bad : ι → ℕ → Prop)
    (δ : ℝ) (hδ : 0 < δ) (hμ : IsProbabilityWeight R μ)
    (hA : ∀ i ∈ V, ∀ p ∈ R, A i p ≤ w i p)
    (hbias : ∀ i ∈ V, δ ≤ ∑ p ∈ R, μ p * A i p)
    (hexcess : (∑ p ∈ R, μ p * ∑ i ∈ V, if 2 < w i p then w i p else 0) ≤
      δ * (V.card : ℝ) / 4)
    [∀ i p, Decidable (bad i p)]
    (hbad : ∀ i ∈ V, (∑ p ∈ R, if bad i p then μ p else 0) ≤ δ / 8) :
    δ * (V.card : ℝ) / 8 ≤
      ∑ i ∈ V, ∑ p ∈ R, if w i p ≤ 2 ∧ δ / 4 ≤ A i p ∧ ¬ bad i p then μ p else 0 := by
  classical
  let S i p : ℝ := if w i p ≤ 2 ∧ δ / 4 ≤ A i p ∧ ¬ bad i p then μ p else 0
  let H i p : ℝ := if 2 < w i p then w i p else 0
  let B i p : ℝ := if bad i p then μ p else 0
  have hle i (hi : i ∈ V) p (hp : p ∈ R) :
      μ p * A i p ≤ μ p * H i p + 2 * B i p + μ p * (δ / 4) + 2 * S i p := by
    have hm := hμ.1 p hp
    have ha := hA i hi p hp
    by_cases hW : 2 < w i p
    · have hpos : 0 ≤ B i p := by unfold B; split_ifs <;> positivity
      have hs : S i p = 0 := by simp [S, not_le.mpr hW]
      simp only [H, hW, ite_true, hs, mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left ha hm, mul_nonneg hm hδ.le]
    · have hW' := le_of_not_gt hW
      by_cases hb : bad i p
      · simp only [H, hW, ite_false, B, hb, ite_true, S, not_true_eq_false, and_false,
          mul_zero, zero_add, add_zero]
        nlinarith [mul_le_mul_of_nonneg_left (ha.trans hW') hm, mul_nonneg hm hδ.le]
      · by_cases hgood : δ / 4 ≤ A i p
        · simp only [H, hW, ite_false, B, hb, S, hW', hgood, not_false_eq_true, and_self,
            ite_true, mul_zero, add_zero, zero_add]
          nlinarith [mul_le_mul_of_nonneg_left (ha.trans hW') hm, mul_nonneg hm hδ.le]
        · simp only [H, hW, ite_false, B, hb, S, hgood, false_and, and_false,
            mul_zero, add_zero, zero_add]
          exact mul_le_mul_of_nonneg_left (le_of_not_ge hgood) hm
  have hsum := Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun p hp => hle i hi p hp
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hμ.2, one_mul,
    Finset.sum_const, nsmul_eq_mul] at hsum
  have hexcess' : (∑ i ∈ V, ∑ p ∈ R, μ p * H i p) ≤ δ * (V.card : ℝ) / 4 := by
    rw [Finset.sum_comm]
    simpa only [H, Finset.mul_sum] using hexcess
  have hbad' : (∑ i ∈ V, ∑ p ∈ R, B i p) ≤ (V.card : ℝ) * (δ / 8) := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hbad)
  have hbias' : (V.card : ℝ) * δ ≤ ∑ i ∈ V, ∑ p ∈ R, μ p * A i p := by
    simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hbias)
  change δ * (V.card : ℝ) / 8 ≤ ∑ i ∈ V, ∑ p ∈ R, S i p
  linarith

private theorem mem_fullBin {p : ℕ} {T : ℝ} :
    p ∈ fullBin T ↔ p.Prime ∧ T ≤ (p : ℝ) ∧ (p : ℝ) < 2 * T := by
  simp only [fullBin, dyadicPrimeBand, Finset.mem_filter]
  rw [mem_primesUpTo]
  constructor
  · rintro ⟨⟨⟨hp, _⟩, hT⟩, hpT⟩
    exact ⟨hp, hT, hpT⟩
  · rintro ⟨hp, hT, hpT⟩
    exact ⟨⟨⟨hp, hpT.le⟩, hT⟩, hpT⟩

private theorem pow_log_bin {p : ℕ} (hp : 0 < p) :
    (2 : ℝ) ^ Nat.log 2 p ≤ (p : ℝ) ∧ (p : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 p := by
  exact ⟨by exact_mod_cast Nat.pow_log_le_self 2 hp.ne',
    by simpa only [pow_succ'] using
      (show (p : ℝ) < (2 : ℝ) ^ (Nat.log 2 p).succ by
        exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < (2 : ℕ)) p)⟩

/-- The endpoint bins are kept whole. The harmonic mass of those whole bins
bounds the denominator used in the pigeonhole argument. -/
private theorem select_full_bin {ι : Type*} (V : Finset ι) (R : Finset ℕ)
    (good : Finset (ι × ℕ)) (hgood : good ⊆ V ×ˢ R)
    (lo hi D K : ℝ) (hK : 0 < K) (hD : 0 < D)
    (hp : ∀ p ∈ R, p.Prime ∧ lo ≤ (p : ℝ) ∧ (p : ℝ) ≤ hi)
    (hmass : D ≤ ∑ e ∈ good, (e.2 : ℝ)⁻¹)
    (hmassFull : (∑ j ∈ R.image (Nat.log 2), harmonicMass (fullBin ((2 : ℝ) ^ j))) ≤ K) :
    ∃ j : ℕ,
      let T := (2 : ℝ) ^ j
      let hits := good.filter (fun e => Nat.log 2 e.2 = j)
      lo / 2 ≤ T ∧ T ≤ hi ∧
        (∀ e ∈ hits, e.2 ∈ R ∧ e.2 ∈ fullBin T) ∧
        D / (2 * K) * ((fullBin T).card : ℝ) ≤ (hits.card : ℝ) := by
  classical
  let bins := R.image (Nat.log 2)
  let hits (j : ℕ) := good.filter (fun e => Nat.log 2 e.2 = j)
  have hbin (j : ℕ) (e : ι × ℕ) (he : e ∈ hits j) : e.2 ∈ R ∧ e.2 ∈ fullBin ((2 : ℝ) ^ j) := by
    obtain ⟨he, hj⟩ := Finset.mem_filter.mp he
    have hR := (Finset.mem_product.mp (hgood he)).2
    have hprime := (hp e.2 hR).1
    exact ⟨hR, mem_fullBin.mpr ⟨hprime, hj ▸ (pow_log_bin hprime.pos).1,
      hj ▸ (pow_log_bin hprime.pos).2⟩⟩
  suffices ∃ j ∈ bins, D / (2 * K) * ((fullBin ((2 : ℝ) ^ j)).card : ℝ) ≤ (hits j).card by
    obtain ⟨j, hj, h⟩ := this
    obtain ⟨p, hpR, rfl⟩ := Finset.mem_image.mp hj
    have hT := pow_log_bin (hp p hpR).1.pos
    refine ⟨Nat.log 2 p, ?_, hT.1.trans (hp p hpR).2.2, hbin _, h⟩
    linarith [(hp p hpR).2.1, hT.2]
  by_contra! h
  have hNonempty : bins.Nonempty := by
    have hgood' : good.Nonempty := by
      by_contra! h
      rw [h, Finset.sum_empty] at hmass
      linarith
    obtain ⟨e, he⟩ := hgood'
    exact ⟨Nat.log 2 e.2, Finset.mem_image_of_mem _ (Finset.mem_product.mp (hgood he)).2⟩
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := good) (t := bins) (g := fun e : ι × ℕ => Nat.log 2 e.2)
    (fun e he => Finset.mem_image_of_mem _ (Finset.mem_product.mp (hgood he)).2)
    (fun e => (e.2 : ℝ)⁻¹)
  apply (not_lt_of_ge hmass)
  calc
    _ = ∑ j ∈ bins, ∑ e ∈ hits j, (e.2 : ℝ)⁻¹ := hfiber.symm
    _ < ∑ j ∈ bins, (D / K) * harmonicMass (fullBin ((2 : ℝ) ^ j)) := by
      apply Finset.sum_lt_sum_of_nonempty hNonempty
      intro j hj
      let T : ℝ := (2 : ℝ) ^ j
      have hT : 0 < T := by positivity
      have hbinMass : ((fullBin T).card : ℝ) * T⁻¹ ≤ 2 * harmonicMass (fullBin T) := by
        rw [harmonicMass, Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
        apply Finset.sum_le_sum
        intro p hp
        have hlt := (mem_fullBin.mp hp).2.2
        have hp0 := zero_lt_one.trans_le (by exact_mod_cast (mem_fullBin.mp hp).1.pos : 1 ≤ (p : ℝ))
        have hrec := one_div_le_one_div_of_le hp0 hlt.le
        simp only [one_div] at hrec
        have heq : (2 * T)⁻¹ = T⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
        rw [heq] at hrec
        simp only [one_div]
        linarith
      calc
        _ ≤ ∑ _e ∈ hits j, T⁻¹ := by
          apply Finset.sum_le_sum
          intro e he
          exact (inv_le_inv₀ (by exact_mod_cast (mem_fullBin.mp (hbin j e he).2).1.pos) hT).2
            (mem_fullBin.mp (hbin j e he).2).2.1
        _ = ((hits j).card : ℝ) * T⁻¹ := by simp
        _ < (D / (2 * K) * ((fullBin T).card : ℝ)) * T⁻¹ :=
          mul_lt_mul_of_pos_right (h j hj) (inv_pos.mpr hT)
        _ ≤ D / K * harmonicMass (fullBin T) := by
          calc
            _ = (D / (2 * K)) * (((fullBin T).card : ℝ) * T⁻¹) := by ring
            _ ≤ (D / (2 * K)) * (2 * harmonicMass (fullBin T)) :=
              mul_le_mul_of_nonneg_left hbinMass (by positivity)
            _ = _ := by ring
    _ ≤ D := by
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left hmassFull (by positivity)).trans_eq
        (div_mul_cancel₀ _ hK.ne')

private theorem eventually_envelope_le_logPower {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (E ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in l, spectralEnvelope E (X i) ≤ L (X i) ^ ε := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_L hX)
  have hpow := ((isLittleO_log_rpow_rpow_atTop E (s := 1) one_pos).comp_tendsto hlog).bound hε
  filter_upwards [hpow, (tendsto_L hX).eventually_gt_atTop 1] with i hi hL
  have hL0 : 0 < L (X i) := zero_lt_one.trans hL
  have ht : (tStar (X i)) ^ E ≤ ε * Real.log (L (X i)) := by
    change ‖tStar (X i) ^ E‖ ≤ ε * ‖Real.log (L (X i)) ^ (1 : ℝ)‖ at hi
    rw [Real.rpow_one, Real.norm_of_nonneg (Real.log_nonneg hL.le)] at hi
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hi)
  rw [spectralEnvelope, Real.rpow_def_of_pos hL0, mul_comm (Real.log (L (X i)))]
  exact Real.exp_le_exp.mpr ht

private theorem eventual_band_mass_bounds (hMass : SpWeightSpec.harmonicMassStatement) {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (b B : ℝ) (hb : 0 < b) (hB : b < B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ i in l,
      c ≤ harmonicMass (logPrimeBand (X i) b B) ∧
      harmonicMass (logPrimeBand (X i) b B) ≤ C := by
  have hM := (hMass b B hb hB).comp_tendsto hX
  obtain ⟨K, hK⟩ := hM.bound
  let M := Real.log (B / b)
  have hM0 : 0 < M := Real.log_pos ((one_lt_div hb).mpr hB)
  refine ⟨M / 2, 2 * M, by positivity, by positivity, ?_⟩
  filter_upwards [hK, (Real.tendsto_log_atTop.comp (tendsto_L hX)).eventually_ge_atTop
    (max 1 (2 * |K| / M))] with i hi hlog
  have hlog₀ : 0 < Real.log (L (X i)) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  have hlog' := (le_max_right _ _).trans hlog
  have h : |harmonicMass (logPrimeBand (X i) b B) - M| ≤ M / 2 := by
    have h' : |harmonicMass (logPrimeBand (X i) b B) - M| ≤
        K * (Real.log (L (X i)))⁻¹ := by
      simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlog₀), M] using hi
    refine h'.trans ?_
    rw [← div_eq_mul_inv, div_le_iff₀ hlog₀]
    have h'' := (div_le_iff₀ hM0).mp hlog'
    change 2 * |K| ≤ Real.log (L (X i)) * M at h''
    linarith [le_abs_self K]
  exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩

private theorem log_of_mem_fullBin {p j : ℕ} (hp : p ∈ fullBin ((2 : ℝ) ^ j)) :
    Nat.log 2 p = j := by
  have hp' := mem_fullBin.mp hp
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · exact_mod_cast hp'.2.1
  · rw [pow_succ']
    exact_mod_cast hp'.2.2

private theorem full_bin_harmonic_bound {X b B : ℝ} (hL : 2 ≤ L X)
    (hb : 0 < b) (hB : b < B) (hlo : 4 ≤ L X ^ (b / 2)) :
    (∑ j ∈ (logPrimeBand X b B).image (Nat.log 2), harmonicMass (fullBin ((2 : ℝ) ^ j))) ≤
      harmonicMass (logPrimeBand X (b / 2) (B + 1)) := by
  classical
  let R := logPrimeBand X b B
  let bins := R.image (Nat.log 2)
  let bin j := fullBin ((2 : ℝ) ^ j)
  have hL0 : 0 < L X := by linarith
  change (∑ j ∈ bins, ∑ p ∈ bin j, (1 : ℝ) / p) ≤ harmonicMass _
  rw [← Finset.sum_biUnion]
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro p hp
    obtain ⟨j, hj, hpj⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨q, hq, hqj⟩ := Finset.mem_image.mp hj
    have hq' := mem_logPrimeBand.mp hq
    have hT := pow_log_bin hq'.1.pos
    rw [hqj] at hT
    have hp' := mem_fullBin.mp hpj
    refine mem_logPrimeBand.mpr ⟨hp'.1, ?_, ?_⟩
    · have hmul : 2 * L X ^ (b / 2) ≤ L X ^ b := by
        have heq : L X ^ b = L X ^ (b / 2) * L X ^ (b / 2) := by
          rw [← Real.rpow_add hL0]
          congr 1
          ring
        rw [heq]
        have hp : 0 ≤ L X ^ (b / 2) := Real.rpow_nonneg hL0.le _
        nlinarith
      linarith [hq'.2.1, hT.2, hp'.2.1]
    · rw [Real.rpow_add hL0, Real.rpow_one]
      have h := mul_le_mul (hT.1.trans hq'.2.2) hL (by norm_num : (0 : ℝ) ≤ 2)
        (Real.rpow_nonneg hL0.le B)
      linarith [hp'.2.2]
  · intro j _ k _ hjk
    apply Finset.disjoint_left.mpr
    intro p hpj hpk
    exact hjk ((log_of_mem_fullBin hpj).symm.trans (log_of_mem_fullBin hpk))

private theorem eventual_full_bin_card (hCard : PrimeEstimatesSpec.dyadicPrimesStatement) {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (b : ℝ) (hb : 0 < b) :
    ∀ᶠ i in l, ∀ j : ℕ, L (X i) ^ b / 2 ≤ (2 : ℝ) ^ j →
      L (X i) ^ (b / 4) ≤ ((fullBin ((2 : ℝ) ^ j)).card : ℝ) := by
  obtain ⟨c, C, P₀, hc, hC, hP₀, hcount⟩ := hCard
  have hc' := ((isLittleO_log_rpow_atTop (r := 1 / 4) (by norm_num)).bound hc)
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hc'
  have hrpow := (tendsto_rpow_atTop hb).comp (tendsto_L hX)
  have hrpow' := (tendsto_rpow_atTop (show 0 < b / 2 by linarith)).comp (tendsto_L hX)
  filter_upwards [hrpow.eventually_ge_atTop (2 * max P₀ T₀), hrpow'.eventually_ge_atTop 2,
    (tendsto_L hX).eventually_ge_atTop 1] with i hi hi' hL
  intro j hj
  let T : ℝ := (2 : ℝ) ^ j
  have hT₀' : max P₀ T₀ ≤ T := by
    change 2 * max P₀ T₀ ≤ L (X i) ^ b at hi
    change L (X i) ^ b / 2 ≤ T at hj
    linarith
  have hT₂ : 2 ≤ T := hP₀.trans ((le_max_left _ _).trans hT₀')
  have hT0 : 0 < T := by linarith
  have hlog : 0 < Real.log T := Real.log_pos (by linarith)
  have hlog' : Real.log T ≤ c * T ^ (1 / 4 : ℝ) := by
    simpa only [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg (Real.rpow_nonneg hT0.le _)] using
      hT₀ T ((le_max_right _ _).trans hT₀')
  have hbin : fullBin T = dyadicPrimeBand T := by
    ext p
    simp only [fullBin, Finset.mem_filter, and_iff_left_iff_imp]
    intro hp
    have hp' := (mem_primesUpTo _ _).mp (Finset.mem_filter.mp hp).1
    refine lt_of_le_of_ne hp'.2 ?_
    intro heq
    have hj0 : j ≠ 0 := by intro heq; simp [T, heq] at hT₂
    have hpEq : p = 2 ^ (j + 1) := by
      have h : (p : ℝ) = (2 : ℝ) ^ (j + 1) := by simpa only [T, pow_succ'] using heq
      exact_mod_cast h
    have hpD : p ∣ 2 ^ (j + 1) := hpEq ▸ (dvd_rfl : p ∣ p)
    have hpTwo : p = 2 := Nat.prime_eq_prime_of_dvd_pow hp'.1 Nat.prime_two hpD
    rw [hpTwo, Nat.cast_ofNat] at heq
    linarith
  have hcount' := (hcount T ((le_max_left _ _).trans hT₀')).1
  change _ ≤ ((dyadicPrimeBand T).card : ℝ) at hcount'
  have h1 : T ^ (3 / 4 : ℝ) ≤ c * (T / Real.log T) := by
    rw [← mul_div_assoc, le_div_iff₀ hlog]
    calc
      _ ≤ T ^ (3 / 4 : ℝ) * (c * T ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog' (Real.rpow_nonneg hT0.le _)
      _ = c * T := by
        rw [mul_left_comm, ← Real.rpow_add hT0]
        norm_num
  have hpow : L (X i) ^ (b / 4) ≤ T ^ (3 / 4 : ℝ) := by
    have hmul : L (X i) ^ (b / 2) ≤ T := by
      change 2 ≤ L (X i) ^ (b / 2) at hi'
      have hp' : L (X i) ^ b = (L (X i) ^ (b / 2)) ^ 2 := by
        rw [← Real.rpow_two, ← Real.rpow_mul (zero_le_one.trans hL)]
        congr 1
        ring
      rw [hp'] at hj
      exact (show L (X i) ^ (b / 2) ≤ (L (X i) ^ (b / 2)) ^ 2 / 2 by
        nlinarith [mul_le_mul_of_nonneg_right hi' (Real.rpow_nonneg (zero_le_one.trans hL) (b / 2))]).trans hj
    calc
      L (X i) ^ (b / 4) = (L (X i) ^ (b / 2)) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_mul (zero_le_one.trans hL)]
        congr 1
        ring
      _ ≤ T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (Real.rpow_nonneg (zero_le_one.trans hL) _) hmul (by norm_num)
      _ ≤ T ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hbin]
  exact hpow.trans (h1.trans hcount')

/-- Retain many indices with large score after removing an explicitly bounded
exceptional set. -/
private theorem retain_large_scores {ι : Type*} (S : Finset ι) (ok : ι → Prop)
    [DecidablePred ok] (score : ι → ℝ) (A B T K : ℝ)
    (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hscore : ∀ i ∈ S, score i ≤ B)
    (hSum : A ≤ ∑ i ∈ S, score i)
    (hbad : ((S.filter fun i => ¬ ok i).card : ℝ) ≤ K) :
    A ≤ T * (S.card : ℝ) + B * K + B * ((S.filter fun i => ok i ∧ T ≤ score i).card : ℝ) := by
  classical
  have hpt i (hi : i ∈ S) : score i ≤
      T + (if ¬ ok i then B else 0) + (if ok i ∧ T ≤ score i then B else 0) := by
    have hh := hscore i hi
    by_cases h : ok i
    · by_cases hs : T ≤ score i <;> simp [h, hs] <;> linarith
    · simp [h]
      linarith
  have h := Finset.sum_le_sum hpt
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul] at h
  linarith [mul_le_mul_of_nonneg_left hbad hB]

private theorem card_repeated_label {ι κ κ₂ : Type*} (V : Finset ι) (f : ι → κ) (g : ι → κ₂)
    [DecidableEq κ] [DecidableEq κ₂] (c d : ℕ)
    (hf : ∀ x, (V.filter fun y => f y = x).card ≤ c)
    (hg : ∀ x, (V.filter fun y => g y = x).card ≤ d) :
    ((V ×ˢ V).filter fun e => ¬ (f e.1 ≠ f e.2 ∧ g e.1 ≠ g e.2)).card ≤
      V.card * (c + d) := by
  classical
  let R i := V.filter fun j => f i = f j ∨ g i = g j
  have hR : ∀ i, (R i).card ≤ c + d := by
    intro i
    have hsub : R i ⊆ (V.filter fun y => f y = f i) ∪ (V.filter fun y => g y = g i) := by
      intro j hj
      obtain ⟨hj, heq | heq⟩ := Finset.mem_filter.mp hj
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, heq.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, heq.symm⟩)
    exact (Finset.card_le_card hsub).trans
      (Finset.card_union_le _ _ |>.trans (Nat.add_le_add (hf _) (hg _)))
  let pair (i : ι) : ι ↪ ι × ι := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  have heq : ((V ×ˢ V).filter fun e => ¬ (f e.1 ≠ f e.2 ∧ g e.1 ≠ g e.2)) =
      V.biUnion (fun i => (R i).map (pair i)) := by
    ext e
    rcases e with ⟨i,j⟩
    simp only [R, pair, Finset.mem_filter, Finset.mem_product, not_and_or, not_not,
      Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hi,hj⟩, heq⟩
      exact ⟨i, hi, j, ⟨hj, heq⟩, rfl⟩
    · rintro ⟨a, ha, b, ⟨hb, heq⟩, hab⟩
      change (a,b) = (i,j) at hab
      cases hab
      exact ⟨⟨ha,hb⟩, heq⟩
  rw [heq]
  refine Finset.card_biUnion_le.trans ?_
  rw [← Nat.nsmul_eq_mul V.card (c + d), ← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => by rw [Finset.card_map]; exact hR i

private theorem unweighted_overlap_bound (I J : ShortInterval) (A B : IntegerSequence)
    (hA : ∀ n ∈ I.integers, ‖A n‖ ≤ 1) (hB : ∀ n ∈ J.integers, ‖B n‖ ≤ 1) :
    ‖overlapProduct I J A B‖ ≤ max 0 (overlapLength I J) + 1 := by
  let K : ShortInterval := ⟨max I.v J.v, max 0 (overlapLength I J)⟩
  have hsub : I.integers ∩ J.integers ⊆ K.integers := by
    intro n hn
    obtain ⟨hI,hJ⟩ := Finset.mem_inter.mp hn
    have hI' := (mem_integers _ _).mp hI
    have hJ' := (mem_integers _ _).mp hJ
    apply (mem_integers _ _).mpr
    change max I.v J.v < (n : ℝ) ∧ (n : ℝ) ≤ K.v + K.length
    refine ⟨max_lt hI'.1 hJ'.1, ?_⟩
    calc
      (n : ℝ) ≤ min (I.v + I.length) (J.v + J.length) := le_min hI'.2 hJ'.2
      _ = K.v + overlapLength I J := by dsimp [K, overlapLength]; ring
      _ ≤ K.v + K.length := add_le_add_right
        (show overlapLength I J ≤ K.length from le_max_right _ _) K.v
  unfold overlapProduct
  calc
    _ ≤ ∑ n ∈ I.integers ∩ J.integers, ‖A n * conjugate (B n)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ I.integers ∩ J.integers, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hI,hJ⟩ := Finset.mem_inter.mp hn
      rw [norm_mul, show ‖conjugate (B n)‖ = ‖B n‖ from Complex.norm_conj _]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hB n hJ)).trans (hA n hI)
    _ ≤ (K.integers.card : ℝ) := by
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast Finset.card_le_card hsub
    _ ≤ _ := integerCount_le K (le_max_left _ _)

private theorem cell_edges {ι κ κ₂ : Type*} (cell : ShortInterval) (V : Finset ι)
    (J : ι → ShortInterval) (A : ι → IntegerSequence) (W : ℤ → ℝ) (ρ : IntegerSequence)
    (f : ι → κ) (g : ι → κ₂) [DecidableEq κ] [DecidableEq κ₂]
    (ell q : ℝ) (hq : 1 ≤ q) (hEll : 48 * q ^ 2 ≤ ell) (hLen : cell.length = 2 * ell)
    (hsize : 144 * q ^ 2 ≤ (V.card : ℝ))
    (hf : ∀ x, (V.filter fun i => f i = x).card ≤ 1)
    (hg : ∀ x, (V.filter fun i => g i = x).card ≤ 2)
    (hJ : ∀ i ∈ V, (J i).integers ⊆ cell.integers)
    (hA : ∀ i ∈ V, ∀ n ∈ (J i).integers, ‖A i n‖ ≤ 1)
    (hW : ∀ n ∈ cell.integers, 0 ≤ W n)
    (hρ : ∀ n ∈ cell.integers, ‖ρ n‖ ≤ 1)
    (hWsize : (∑ n ∈ cell.integers, W n) ≤ 3 * ell)
    (hbias : ∀ i ∈ V, ell / q ≤ ‖∑ n ∈ (J i).integers, (W n : ℂ) * ρ n * conjugate (A i n)‖)
    (hE : ∀ i ∈ V, ∀ j ∈ V,
      ‖∑ n ∈ (J i).integers ∩ (J j).integers,
        ((W n - 1 : ℝ) : ℂ) * (A i n * conjugate (A j n))‖ ≤ ell / (12 * q ^ 2)) :
    ∃ edges : Finset (ι × ι), ((V.card : ℝ) ^ 2) / (144 * q ^ 2) ≤ (edges.card : ℝ) ∧
      ∀ e ∈ edges, e.1 ∈ V ∧ e.2 ∈ V ∧ f e.1 ≠ f e.2 ∧ g e.1 ≠ g e.2 ∧
        ell / (48 * q ^ 2) ≤ overlapLength (J e.1) (J e.2) ∧
        ell / (24 * q ^ 2) ≤ ‖overlapProduct (J e.1) (J e.2) (A e.1) (A e.2)‖ := by
  classical
  let m : ℝ := V.card
  let S := cell.integers
  let B i n := if n ∈ (J i).integers then A i n else 0
  let gram i j := ∑ n ∈ S, (W n : ℂ) * (B i n * conjugate (B j n))
  let F i j := overlapProduct (J i) (J j) (A i) (A j)
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hq₂ : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hell₀ : 0 < ell := by linarith
  have hsum : m * (ell / q) ≤ ∑ i ∈ V, ‖∑ n ∈ S, (W n : ℂ) * ρ n * conjugate (B i n)‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro i hi
    have heq : (∑ n ∈ S, (W n : ℂ) * ρ n * conjugate (B i n)) =
        ∑ n ∈ (J i).integers, (W n : ℂ) * ρ n * conjugate (A i n) := by
      rw [← Finset.sum_subset (hJ i hi)]
      · apply Finset.sum_congr rfl
        intro n hn
        simp [B, hn]
      · intro n _ hn
        simp [B, hn, conjugate]
    rw [heq]
    exact hbias i hi
  have hgram₀ : 0 ≤ ∑ i ∈ V, ∑ j ∈ V, ‖gram i j‖ := by positivity
  have hgram : m ^ 2 * ell / (3 * q ^ 2) ≤ ∑ i ∈ V, ∑ j ∈ V, ‖gram i j‖ := by
    have h := (pow_le_pow_left₀ (by positivity) hsum 2).trans
      (phase_aligned_gram S V W ρ B hW hρ)
    change (m * (ell / q)) ^ 2 ≤ (∑ n ∈ S, W n) * (∑ i ∈ V, ∑ j ∈ V, ‖gram i j‖) at h
    have h' := h.trans (mul_le_mul_of_nonneg_right hWsize hgram₀)
    rw [div_le_iff₀ (by positivity : 0 < 3 * q ^ 2)]
    exact le_of_mul_le_mul_right (by
      calc
        m ^ 2 * ell * (ell / q ^ 2) = (m * (ell / q)) ^ 2 := by field_simp
        _ ≤ 3 * ell * (∑ i ∈ V, ∑ j ∈ V, ‖gram i j‖) := h'
        _ = (∑ i ∈ V, ∑ j ∈ V, ‖gram i j‖) * (3 * q ^ 2) * (ell / q ^ 2) := by field_simp) (by positivity)
  have hdiff i (hi : i ∈ V) j (hj : j ∈ V) :
      ‖gram i j - F i j‖ ≤ ell / (12 * q ^ 2) := by
    have hsub : (J i).integers ∩ (J j).integers ⊆ S :=
      fun n hn => hJ i hi (Finset.mem_inter.mp hn).1
    have heq : gram i j = ∑ n ∈ (J i).integers ∩ (J j).integers,
        (W n : ℂ) * (A i n * conjugate (A j n)) := by
      dsimp [gram]
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro n hn
        obtain ⟨hn₁,hn₂⟩ := Finset.mem_inter.mp hn
        simp [B, hn₁, hn₂]
      · intro n _ hn
        rw [Finset.mem_inter, not_and_or] at hn
        rcases hn with hn | hn <;> simp [B, hn, conjugate]
    rw [heq]
    change ‖_ - ∑ n ∈ (J i).integers ∩ (J j).integers, A i n * conjugate (A j n)‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    convert hE i hi j hj using 2
    apply Finset.sum_congr rfl
    intro n _
    push_cast
    ring
  have hscoreSum : m ^ 2 * ell / (4 * q ^ 2) ≤ ∑ e ∈ V ×ˢ V, ‖F e.1 e.2‖ := by
    have hle i (hi : i ∈ V) j (hj : j ∈ V) : ‖gram i j‖ ≤ ‖F i j‖ + ell / (12 * q ^ 2) := by
      have hh := norm_sub_le (gram i j - F i j) (-F i j)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at hh
      linarith [hdiff i hi j hj]
    have h := hgram.trans (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => hle i hi j hj)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h
    rw [Finset.sum_product]
    change m ^ 2 * ell / (4 * q ^ 2) ≤ _
    have heq : m ^ 2 * ell / (3 * q ^ 2) =
        m ^ 2 * ell / (4 * q ^ 2) + m * (m * (ell / (12 * q ^ 2))) := by
      field_simp
      <;> ring
    rw [heq] at h
    linarith
  let ok (e : ι × ι) := f e.1 ≠ f e.2 ∧ g e.1 ≠ g e.2
  let score (e : ι × ι) := ‖F e.1 e.2‖
  let T := ell / (24 * q ^ 2)
  let edges := (V ×ˢ V).filter fun e => ok e ∧ T ≤ score e
  have hbScore e (he : e ∈ V ×ˢ V) : score e ≤ 3 * ell := by
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp he
    have hsub : (J e.1).integers ∩ (J e.2).integers ⊆ S :=
      fun n hn => hJ e.1 hi (Finset.mem_inter.mp hn).1
    have hcard : (((J e.1).integers ∩ (J e.2).integers).card : ℝ) ≤ S.card := by
      exact_mod_cast Finset.card_le_card hsub
    change ‖F e.1 e.2‖ ≤ _
    have hterm n (hn : n ∈ (J e.1).integers ∩ (J e.2).integers) :
        ‖A e.1 n * conjugate (A e.2 n)‖ ≤ 1 := by
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_inter.mp hn
      rw [norm_mul, show ‖conjugate (A e.2 n)‖ = ‖A e.2 n‖ from Complex.norm_conj _]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hA e.2 hj n hn₂)).trans (hA e.1 hi n hn₁)
    have hh := (norm_sum_le ((J e.1).integers ∩ (J e.2).integers)
      (fun n => A e.1 n * conjugate (A e.2 n))).trans (Finset.sum_le_sum hterm)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hh
    have hc := integerCount_le cell (by rw [hLen]; positivity)
    change ‖F e.1 e.2‖ ≤ _ at hh
    change _ ≤ (cell.integers.card : ℝ) at hcard
    linarith
  have hbad : (((V ×ˢ V).filter fun e => ¬ ok e).card : ℝ) ≤ 3 * m := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, m, mul_comm (_ : ℝ) 3] using
      (show (((V ×ˢ V).filter fun e => ¬ ok e).card : ℝ) ≤ ((V.card * 3 : ℕ) : ℝ) by
        exact_mod_cast card_repeated_label V f g 1 2 hf hg)
  have hc := retain_large_scores (V ×ˢ V) ok score _ (3 * ell) T (3 * m)
    (by positivity) (by positivity) hbScore hscoreSum hbad
  change m ^ 2 * ell / (4 * q ^ 2) ≤ T * (((V ×ˢ V).card : ℕ) : ℝ) +
    3 * ell * (3 * m) + 3 * ell * (edges.card : ℝ) at hc
  simp only [Finset.card_product, Nat.cast_mul] at hc
  change m ^ 2 * ell / (4 * q ^ 2) ≤ T * (m * m) +
    3 * ell * (3 * m) + 3 * ell * (edges.card : ℝ) at hc
  have hlarge : 144 * q ^ 2 ≤ m := hsize
  have hsmall : 3 * ell * (3 * m) ≤ m ^ 2 * ell / (16 * q ^ 2) := by
    rw [le_div_iff₀ (by positivity : 0 < 16 * q ^ 2)]
    nlinarith [mul_le_mul_of_nonneg_left hlarge (show 0 ≤ m * ell from by positivity)]
  have hedges : m ^ 2 / (144 * q ^ 2) ≤ (edges.card : ℝ) := by
    unfold T at hc
    rw [div_le_iff₀ (by positivity : 0 < 144 * q ^ 2)]
    by_contra! hn
    have hmul := mul_lt_mul_of_pos_right hn (show 0 < ell from hell₀)
    field_simp at hc hsmall
    nlinarith
  refine ⟨edges, hedges, ?_⟩
  intro e he
  obtain ⟨he', hOK, hScore⟩ := Finset.mem_filter.mp he
  obtain ⟨hi,hj⟩ := Finset.mem_product.mp he'
  refine ⟨hi, hj, hOK.1, hOK.2, ?_, hScore⟩
  have hbound := unweighted_overlap_bound (J e.1) (J e.2) (A e.1) (A e.2)
    (hA e.1 hi) (hA e.2 hj)
  have hTwo : 1 ≤ ell / (48 * q ^ 2) := (le_div_iff₀ (by positivity)).mpr (by simpa using hEll)
  have hT : T = 2 * (ell / (48 * q ^ 2)) := by unfold T; ring
  change T ≤ ‖F e.1 e.2‖ at hScore
  rw [hT] at hScore
  change ‖F e.1 e.2‖ ≤ max 0 _ + 1 at hbound
  rcases le_total (overlapLength (J e.1) (J e.2)) 0 with hn | hp
  · rw [max_eq_left hn] at hbound
    linarith
  · rw [max_eq_right hp] at hbound
    linarith

private theorem interval_left_gap {I J : ShortInterval} (hdisj : Disjoint I.points J.points)
    (hI : 0 < I.length) (hJ : 0 < J.length) (hle : I.v ≤ J.v) :
    I.v + I.length ≤ J.v := by
  by_contra! h
  have hpoint : min (I.v + I.length) (J.v + J.length) ∈ I.points →
      min (I.v + I.length) (J.v + J.length) ∉ J.points := fun hx => Set.disjoint_left.mp hdisj hx
  exact hpoint ⟨lt_min (by linarith) (by linarith), min_le_left _ _⟩
    ⟨lt_min h (by linarith), min_le_right _ _⟩

private theorem divided_vertex_unique {m : ℕ} (I : Fin m → ShortInterval)
    (members : Finset (Fin m × ℕ)) (T h Y lo x : ℝ)
    (hT : 0 < T) (hh : 0 < h) (hY : 0 < lo * Y)
    (hLarge : 4 * T * h ≤ lo * Y)
    (hbin : ∀ e ∈ members, e.2 ∈ fullBin T)
    (hlo : ∀ i, lo * Y ≤ (I i).v)
    (hmem : ∀ e ∈ members, (I e.1).v / (e.2 : ℝ) ∈ Set.Ico x (x + h / T)) :
    ∀ i, (members.filter fun e => e.1 = i).card ≤ 1 := by
  classical
  intro i
  apply Finset.card_le_one.mpr
  rintro ⟨j,p⟩ hj ⟨k,q⟩ hk
  obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp hj
  obtain ⟨hk, hk'⟩ := Finset.mem_filter.mp hk
  change j = i at hj'
  change k = i at hk'
  subst j
  subst k
  congr 1
  have hgap (p q : ℕ) (hp : (i,p) ∈ members) (hq : (i,q) ∈ members) (hpq : p < q) : False := by
    have hp' := mem_fullBin.mp (hbin (i,p) hp)
    have hq' := mem_fullBin.mp (hbin (i,q) hq)
    have hp0 : 0 < (p : ℝ) := hT.trans_le hp'.2.1
    have hq0 : 0 < (q : ℝ) := hT.trans_le hq'.2.1
    have hprod : 0 ≤ (p : ℝ) * (q : ℝ) := by positivity
    have hdiff : (1 : ℝ) ≤ (q : ℝ) - (p : ℝ) := by
      rw [le_sub_iff_add_le, add_comm]
      exact_mod_cast hpq
    have hbig : h / T ≤ (I i).v / (p : ℝ) - (I i).v / (q : ℝ) := by
      rw [div_sub_div _ _ hp0.ne' hq0.ne', le_div_iff₀ (mul_pos hp0 hq0),
        mul_comm (p : ℝ) (I i).v, ← mul_sub]
      calc
        _ ≤ h / T * (2 * T * (2 * T)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hp'.2.2.le hq'.2.2.le hq0.le (by positivity))
            (by positivity)
        _ = 4 * T * h := by field_simp; ring
        _ ≤ (I i).v := hLarge.trans (hlo i)
        _ ≤ (I i).v * ((q : ℝ) - (p : ℝ)) :=
          le_mul_of_one_le_right (hY.le.trans (hlo i)) hdiff
    linarith [(hmem (i,p) hp).2, (hmem (i,q) hq).1]
  rcases lt_trichotomy p q with h | h | h
  · exact (hgap p q hj hk h).elim
  · exact h
  · exact (hgap q p hk hj h).elim

private theorem divided_prime_multiplicity {m : ℕ} (I : Fin m → ShortInterval)
    (members : Finset (Fin m × ℕ)) (T h x : ℝ)
    (hT : 0 < T) (hh : 0 < h)
    (hbin : ∀ e ∈ members, e.2 ∈ fullBin T)
    (hLen : ∀ i, (I i).length = h)
    (hdisj : Pairwise fun i j => Disjoint (I i).points (I j).points)
    (hmem : ∀ e ∈ members, (I e.1).v / (e.2 : ℝ) ∈ Set.Ico x (x + h / T)) :
    ∀ p, (members.filter fun e => e.2 = p).card ≤ 2 := by
  classical
  intro p
  let code (e : Fin m × ℕ) : Bool := decide ((I e.1).v / (p : ℝ) < x + (h / T) / 2)
  have hcard := Finset.card_le_card_of_injOn code
    (s := members.filter fun e => e.2 = p) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ?_
  · simpa using hcard
  · rintro ⟨i,r⟩ hi ⟨j,s⟩ hj hcode
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp (show (i,r) ∈ members.filter _ from hi)
    obtain ⟨hj, hj'⟩ := Finset.mem_filter.mp (show (j,s) ∈ members.filter _ from hj)
    change r = p at hi'
    change s = p at hj'
    subst r
    subst s
    congr 1
    by_contra hne
    have hp := mem_fullBin.mp (hbin (i,p) hi)
    have hp0 := hT.trans_le hp.2.1
    have hhalf : (h / T) / 2 ≤ h / (p : ℝ) := by
      rw [div_div]
      exact div_le_div_of_nonneg_left hh.le hp0 (by simpa only [mul_comm] using hp.2.2.le)
    have hclose : |(I i).v / (p : ℝ) - (I j).v / (p : ℝ)| < (h / T) / 2 := by
      have ha := hmem (i,p) hi
      have hb := hmem (j,p) hj
      have hiff : (I i).v / (p : ℝ) < x + (h / T) / 2 ↔
          (I j).v / (p : ℝ) < x + (h / T) / 2 := by
        simpa only [code, decide_eq_decide] using hcode
      rw [abs_lt]
      by_cases hmid : (I i).v / (p : ℝ) < x + (h / T) / 2
      · have h' := hiff.mp hmid
        exact ⟨by linarith [ha.1], by linarith [hb.1]⟩
      · have h' : ¬ (I j).v / (p : ℝ) < x + (h / T) / 2 := fun hhj => hmid (hiff.mpr hhj)
        exact ⟨by linarith [ha.2, hb.2, le_of_not_gt hmid], by linarith [ha.2, hb.2, le_of_not_gt h']⟩
    rw [abs_lt] at hclose
    rcases le_total (I i).v (I j).v with h | h
    · have hg := interval_left_gap (hdisj hne) (by rwa [hLen]) (by rwa [hLen]) h
      rw [hLen, ← div_le_div_iff_of_pos_right hp0, add_div] at hg
      linarith [hclose.1]
    · have hg := interval_left_gap (hdisj (Ne.symm hne)) (by rwa [hLen]) (by rwa [hLen]) h
      rw [hLen, ← div_le_div_iff_of_pos_right hp0, add_div] at hg
      linarith [hclose.2]

private theorem grid_cells_separated (ell : ℝ) (N : ℕ) (R : ShortInterval) (hell : 0 < ell)
    (hR : 0 ≤ -R.v ∧ (N : ℝ) * ell ≤ R.v + R.length) :
    SpSeparatedSpec.IsSeparated R ell 2 1
      (fun j : Fin N => ⟨(j : ℝ) * ell, 2 * ell⟩) := by
  constructor
  · intro j
    have hj (j : Fin N) : (j : ℝ) ≤ N := by exact_mod_cast j.isLt.le
    change (_ ∧ (j : ℝ) * ell ≤ R.v + R.length) ∧ _
    exact ⟨⟨by linarith [mul_nonneg (Nat.cast_nonneg j.val) hell.le],
      (mul_le_mul_of_nonneg_right (hj j) hell.le).trans hR.2⟩, by positivity, le_rfl⟩
  · intro x
    apply Finset.card_le_one.mpr
    intro i hi j hj
    by_contra hne
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    change x < (i : ℝ) * ell ∧ (i : ℝ) * ell ≤ x + ell at hi'
    change x < (j : ℝ) * ell ∧ (j : ℝ) * ell ≤ x + ell at hj'
    rcases lt_or_gt_of_ne (show i.val ≠ j.val by exact fun h => hne (Fin.ext h)) with h | h
    · have hj'' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hj'' hell.le, hi'.1, hj'.2]
    · have hi'' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast h
      nlinarith [mul_le_mul_of_nonneg_right hi'' hell.le, hj'.1, hi'.2]

private theorem biased_bin {G : NilpotentLieGroup.{u,v}} {k d m : ℕ}
    {M : FilteredNilmanifold G k} (basis : AdaptedIntegralBasis M d)
    (V : Fin m → WindowTest M) (X Y h b B U P : ℝ) (ν : ℕ → ℝ) (s : ℕ)
    (second : Option (ℝ × ℝ)) (ρ α : ArithmeticSequence)
    (Q lo hi c K : ℝ) (hQ : 1 ≤ Q) (hc : 0 < c) (hK : 0 < K)
    (hL : 1 ≤ L X) (hb : 1 < b) (hB : b < B) (hP : 2 * P ≤ L X ^ b)
    (hsecond : match second with | none => True | some (b', B') => B < b' ∧ b' < B')
    (hρ : OneBounded ρ) (hα : PrimeRelation (logPrimeBand X b B) ρ α)
    (hν : ∀ p ∈ dyadicPrimeBand P, 0 ≤ ν p)
    (hV : IsEnlargedBiasedList basis lo hi Y h Q (terminalWeight X P ν s b B second) ρ V)
    (hAnorm : ∀ i p, p ∈ logPrimeBand X b B → ∀ n ∈ ((V i).window.divide (p : ℝ)).integers,
      ‖dilateTest p (V i).test n‖ ≤ 1)
    (hU : 1 ≤ U) (hgrid : gridConstant k * U * (L X ^ B) ^ 2 ≤ h)
    (hobs : ∀ i, ¬ UnitGridObstruction M basis.basis (V i).g (V i).window U)
    (hmass : c ≤ harmonicMass (logPrimeBand X b B))
    (hKmass : ∑ j ∈ (logPrimeBand X b B).image (Nat.log 2), harmonicMass (fullBin ((2 : ℝ) ^ j)) ≤ K)
    (hBad : (2 * U) ^ (4 * d) / L X ^ b ≤ c * Q⁻¹ / 8)
    (hExcess : let R := logPrimeBand X b B
      let W := intermediateWeight X P ν s second
      (∑ p ∈ R, harmonicLaw R p * ∑ i,
        let w := meanWeight ((V i).window.divide (p : ℝ)) W
        if 2 < w then w else 0) ≤ Q⁻¹ * (N Y h / Q) / 4) :
    ∃ j : ℕ, let T := (2 : ℝ) ^ j
      let bin := fullBin T
      let W := intermediateWeight X P ν s second
      let J := fun (e : Fin m × ℕ) => (V e.1).window.divide (e.2 : ℝ)
      L X ^ b / 2 ≤ T ∧ T ≤ L X ^ B ∧
      ∃ success : Finset (Fin m × ℕ),
        N Y h * (bin.card : ℝ) / ((16 * K / c) * Q ^ 2) ≤ (success.card : ℝ) ∧
        ∀ ip ∈ success, ip.2 ∈ logPrimeBand X b B ∧ ip.2 ∈ bin ∧
          meanWeight (J ip) W ≤ 2 ∧ Q⁻¹ / 4 ≤ ‖weightedBias (J ip) W ρ (dilateTest ip.2 (V ip.1).test)‖ ∧
          ¬ UnitGridObstruction M basis.basis
            (FilteredNilmanifold.dilate (ip.2 : ℝ) (V ip.1).g) (J ip) U := by
  classical
  let R := logPrimeBand X b B
  let W := intermediateWeight X P ν s second
  let M₀ := harmonicMass R
  let δ := Q⁻¹
  have hQ0 : 0 < Q := zero_lt_one.trans_le hQ
  have hδ : 0 < δ := inv_pos.mpr hQ0
  have hM₀ : 0 < M₀ := hc.trans_le hmass
  have hN0 : 0 < N Y h := div_pos hV.2.1 hV.1
  have hR : R.Nonempty := by
    by_contra! hn
    simp [M₀, hn, harmonicMass] at hM₀
  have hprime p (hp : p ∈ R) := (mem_logPrimeBand.mp hp).1
  have hμ := harmonicLaw_isProbabilityWeight R hR hprime
  let J (i : Fin m) (p : ℕ) := (V i).window.divide (p : ℝ)
  let A i p := dilateTest p (V i).test
  let Wmass i p := meanWeight (J i p) W
  let Bias i p := ‖weightedBias (J i p) W ρ (A i p)‖
  let bad (i : Fin m) (p : ℕ) := UnitGridObstruction M basis.basis
    (FilteredNilmanifold.dilate (p : ℝ) (V i).g) (J i p) U
  have hWi n := intermediateWeight_nonnegative X P ν s second hν n
  have hAi i p (hp : p ∈ R) : Bias i p ≤ Wmass i p := by
    apply weightedBias_le_meanWeight _ _ _ _ ?_ hWi hρ (hAnorm i p hp)
    change 0 < (V i).window.length / (p : ℝ)
    rw [(hV.2.2.2.2.2 i).2.2.1]
    exact div_pos hV.1 (by exact_mod_cast (hprime p hp).pos)
  have hBias i : δ ≤ ∑ p ∈ R, harmonicLaw R p * Bias i p := by
    have horig := (hV.2.2.2.2.2 i).2.2.2.2.2.2.2.2.2.2
    have hid := divideIdentity X P b B ν s second (V i).window ρ α (V i).test
      hL hb hB hP hsecond hα
    change _ ≤ ‖weightedBias (V i).window (terminalWeight X P ν s b B second) ρ (V i).test‖ at horig
    rw [hid] at horig
    refine horig.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_))
    have hp₀ : 0 < (p : ℝ) := by exact_mod_cast (hprime p hp).pos
    rw [norm_mul, norm_div, norm_mul, ← Complex.ofReal_natCast, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hp₀.le, Real.norm_of_nonneg hM₀.le]
    change (‖α p‖ / ((p : ℝ) * M₀)) * Bias i p ≤
      (1 / ((p : ℝ) * M₀)) * Bias i p
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (hα p hp).1 (mul_nonneg hp₀.le hM₀.le)) (norm_nonneg _)
  have hbadlaw i : (∑ p ∈ R, if bad i p then harmonicLaw R p else 0) ≤ δ / 8 := by
    rw [← Finset.sum_filter]
    change (∑ p ∈ badPrimes basis (V i) R U, (1 : ℝ) / ((p : ℝ) * M₀)) ≤ _
    simp only [← one_div_mul_one_div, ← Finset.sum_mul]
    change harmonicMass (badPrimes basis (V i) R U) * (1 / M₀) ≤ _
    have hBnd := badMass basis (V i) X b B U hL hU (hV.2.2.2.2.2 i).2.2.2.1
      ((hV.2.2.2.2.2 i).2.2.1 ▸ hgrid) (hobs i)
    have hh : harmonicMass (badPrimes basis (V i) R U) ≤ c * δ / 8 := hBnd.trans hBad
    rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hM₀]
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hmass hδ.le])
  have hExt : (∑ p ∈ R, harmonicLaw R p * ∑ i : Fin m,
      if 2 < Wmass i p then Wmass i p else 0) ≤ δ * (Finset.univ : Finset (Fin m)).card / 4 := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact hExcess.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV.2.2.1 hδ.le) (by norm_num))
  have hretain := retain_successes Finset.univ R (harmonicLaw R) Bias Wmass bad δ hδ hμ
    (fun i _ p hp => hAi i p hp) (fun i _ => hBias i) hExt (fun i _ => hbadlaw i)
  let good := ((Finset.univ : Finset (Fin m)) ×ˢ R).filter
    (fun e => Wmass e.1 e.2 ≤ 2 ∧ δ / 4 ≤ Bias e.1 e.2 ∧ ¬ bad e.1 e.2)
  have hgood : good ⊆ (Finset.univ : Finset (Fin m)) ×ˢ R := Finset.filter_subset ..
  have hmassGood : c * N Y h / (8 * Q ^ 2) ≤ ∑ e ∈ good, (e.2 : ℝ)⁻¹ := by
    rw [← Finset.sum_product (f := fun e : Fin m × ℕ => if Wmass e.1 e.2 ≤ 2 ∧
      δ / 4 ≤ Bias e.1 e.2 ∧ ¬ bad e.1 e.2 then harmonicLaw R e.2 else 0),
      ← Finset.sum_filter] at hretain
    change δ * ((Finset.univ : Finset (Fin m)).card : ℝ) / 8 ≤ ∑ e ∈ good, harmonicLaw R e.2 at hretain
    simp only [harmonicLaw, one_div, mul_inv, ← Finset.sum_mul] at hretain
    rw [← div_eq_mul_inv, le_div_iff₀ hM₀] at hretain
    simp only [Finset.card_univ, Fintype.card_fin] at hretain
    have hh := hV.2.2.1
    have hterm : N Y h / Q ≤ (m : ℝ) := hh
    have hleft : c * N Y h / (8 * Q ^ 2) = (δ * (N Y h / Q) / 8) * c := by
      unfold δ
      field_simp
      <;> ring
    rw [hleft]
    exact (mul_le_mul
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hterm hδ.le) (by norm_num))
      hmass hc.le (by positivity)).trans hretain
  obtain ⟨j, hlo, hhi, hhits, hcount⟩ := select_full_bin Finset.univ R good hgood
    (L X ^ b) (L X ^ B) (c * N Y h / (8 * Q ^ 2)) K hK (by positivity)
    (fun p hp => ⟨hprime p hp, (mem_logPrimeBand.mp hp).2.1.le, (mem_logPrimeBand.mp hp).2.2⟩)
    hmassGood hKmass
  refine ⟨j, hlo, hhi, good.filter (fun e => Nat.log 2 e.2 = j), ?_, ?_⟩
  · convert hcount using 1
    field_simp
    <;> ring
  · intro e he
    obtain ⟨hR, hbin⟩ := hhits e he
    exact ⟨hR, hbin, (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2⟩

private theorem dense_cells {ι β : Type*} [DecidableEq β]
    (success : Finset ι) (cells : Finset β) (loc : ι → β)
    (hMaps : ∀ e ∈ success, loc e ∈ cells)
    (N varpi q H : ℝ) (hN : 0 < N) (hv : 0 < varpi) (hq : 0 < q) (hH : 0 < H)
    (hCells : (cells.card : ℝ) ≤ H * N)
    (hTotal : N * varpi / q ≤ (success.card : ℝ))
    (hinCell : ∀ z ∈ cells, ((success.filter fun e => loc e = z).card : ℝ) ≤ 2 * varpi)
    (acceptable : β → Prop) [DecidablePred acceptable]
    (hBad : ((cells.filter fun z => ¬ acceptable z).card : ℝ) ≤ N / (8 * q)) :
    N / (4 * q) ≤ ((cells.filter fun z => acceptable z ∧
      varpi / (4 * H * q) ≤ ((success.filter fun e => loc e = z).card : ℝ)).card : ℝ) := by
  classical
  let C z : ℝ := (success.filter fun e => loc e = z).card
  have hsum : ∑ z ∈ cells, C z = (success.card : ℝ) := by
    simp only [C, Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
    exact Finset.sum_fiberwise_of_maps_to hMaps (fun _ => (1 : ℝ))
  have hs : N * varpi / q ≤ ∑ z ∈ cells, C z := hsum ▸ hTotal
  have ha := retain_large_scores cells acceptable C (N * varpi / q) (2 * varpi)
    (varpi / (4 * H * q)) (N / (8 * q)) (by positivity) (by positivity)
    hinCell hs hBad
  have hsmall : varpi / (4 * H * q) * (cells.card : ℝ) ≤ varpi * N / (4 * q) := by
    calc
      _ ≤ varpi / (4 * H * q) * (H * N) := mul_le_mul_of_nonneg_left hCells (by positivity)
      _ = _ := by field_simp
  have hlarge : (2 * varpi) * (N / (8 * q)) = varpi * N / (4 * q) := by ring
  rw [hlarge] at ha
  have heq : varpi * N / (4 * q) + varpi * N / (4 * q) + 2 * varpi * (N / (4 * q)) =
      N * varpi / q := by ring
  rw [← heq] at ha
  change N / (4 * q) ≤ ((cells.filter fun z => acceptable z ∧ varpi / (4 * H * q) ≤ C z).card : ℝ)
  by_contra! hn
  linarith [mul_lt_mul_of_pos_left hn (show 0 < 2 * varpi by positivity)]

private theorem subinterval_intersection (I J : ShortInterval) :
    ∃ K : ShortInterval, K.points = I.points ∩ J.points ∧ K.integers = I.integers ∩ J.integers := by
  let K : ShortInterval := ⟨max I.v J.v, max 0 (overlapLength I J)⟩
  have heq : K.points = I.points ∩ J.points := by
    ext x
    simp only [K, ShortInterval.points, Set.mem_Ioc, Set.mem_inter_iff]
    change (max I.v J.v < x ∧ x ≤ max I.v J.v + max 0 (overlapLength I J)) ↔ _
    by_cases hn : overlapLength I J ≤ 0
    · rw [max_eq_left hn, add_zero]
      constructor
      · exact fun h => (not_lt_of_ge h.2 h.1).elim
      · intro h
        have h1 := max_lt h.1.1 h.2.1
        have h2 := le_min h.1.2 h.2.2
        unfold overlapLength at hn
        linarith
    · rw [max_eq_right (le_of_not_ge hn)]
      unfold overlapLength
      rw [add_sub_cancel]
      simp only [max_lt_iff, le_min_iff]
      tauto
  refine ⟨K, heq, ?_⟩
  ext n
  rw [Finset.mem_inter, mem_integers, mem_integers, mem_integers, heq, Set.mem_inter_iff]

private theorem cell_mass_le (D k : ℕ) (Q ell q : ℝ) (W : ℕ → ℝ)
    (cell : ShortInterval) (hLen : cell.length = 2 * ell) (hQ : 1 ≤ Q)
    (hq : 1 ≤ q) (hEll : 48 * q ^ 2 ≤ ell)
    (hc : SpSeparatedSpec.separatedCorrelation.{u,v} D k Q ell W cell ≤ ell / (12 * q ^ 2)) :
    (∑ n ∈ cell.integers, intervalWeight W n) ≤ 3 * ell := by
  have h := corr_le_sep (W := W) (I := cell) (J := cell) (Set.Subset.rfl) hQ
    (constant_test.{u,v} D k Q ell hQ)
  simp only [mul_one, ← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  have hh : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hel : 0 < ell := by linarith
  have hdiv : ell / (12 * q ^ 2) ≤ ell / 12 :=
    div_le_div_of_nonneg_left hel.le (by norm_num) (by linarith)
  have hcount := integerCount_le cell (by rw [hLen]; positivity)
  linarith [le_abs_self ((∑ n ∈ cell.integers, intervalWeight W n) - (cell.integers.card : ℝ))]

private theorem subset_double_cell {J : ShortInterval} {x ell : ℝ}
    (hJ : J.v ∈ Set.Ico x (x + ell)) (hLen : J.length ≤ ell) :
    J.points ⊆ (⟨x, 2 * ell⟩ : ShortInterval).points := by
  intro t ht
  exact ⟨hJ.1.trans_lt ht.1, by linarith [hJ.2, ht.2]⟩

private theorem cell_output {m : ℕ} (I : Fin m → ShortInterval)
    (success : Finset (Fin m × ℕ)) (W : ℕ → ℝ) (ρ : ArithmeticSequence)
    (A : (Fin m × ℕ) → IntegerSequence) (D k : ℕ) (T Y h lo hi Qsep q Qout : ℝ)
    (hT : 0 < T) (hh : 0 < h) (hY : 0 < Y) (hlo : 0 < lo) (hhi : lo ≤ hi)
    (hN : 1 ≤ N Y h) (hLarge : 4 * T * h ≤ lo * Y)
    (hQ : 1 ≤ Qsep) (hq : 1 ≤ q) (hqout : 144 * q ^ 2 + 4 * (hi + 1) * q ≤ Qout)
    (hdisj : Pairwise fun j k => Disjoint (I j).points (I k).points)
    (hlist : ∀ i, lo * Y ≤ (I i).v ∧ (I i).v ≤ hi * Y ∧ (I i).length = h)
    (hw : ∀ n, 0 ≤ W n) (hρ : OneBounded ρ)
    (hbin : ∀ e ∈ success, e.2 ∈ fullBin T)
    (hTotal : N Y h * ((fullBin T).card : ℝ) / q ≤ (success.card : ℝ))
    (hvars : 144 * q ^ 2 ≤ (fullBin T).card / (4 * (hi + 1) * q))
    (hEll : 48 * q ^ 2 ≤ h / T)
    (hatom : ∀ e ∈ success, ∃ A', SpSeparatedSpec.IsMaskedTest.{u,v} D k Qsep (h / T) A' ∧
      ∀ n ∈ ((I e.1).divide (e.2 : ℝ)).integers, A' n = A e n)
    (hbias : ∀ e ∈ success, 2 / q ≤
      ‖weightedBias ((I e.1).divide (e.2 : ℝ)) W ρ (A e)‖)
    (herr : ∀ (R : ShortInterval) (M : ℕ) (cells : Fin M → ShortInterval),
      R = ⟨0, (hi + 1) * Y / T⟩ →
      SpSeparatedSpec.IsSeparated R (h / T) 2 1 cells →
      (∑ j, SpSeparatedSpec.separatedCorrelation.{u,v} D k Qsep (h / T) W (cells j)) / R.length ≤
        1 / (96 * (hi + 1) * q ^ 3)) :
    let ell := h / T
    let varpi := ((fullBin T).card : ℝ)
    let J e := (I e.1).divide (e.2 : ℝ)
    ∃ (cells : Finset ℤ) (members : ℤ → Finset (Fin m × ℕ)),
        N Y h / Qout ≤ (cells.card : ℝ) ∧
        ∀ z ∈ cells,
          members z ⊆ success ∧ varpi / Qout ≤ ((members z).card : ℝ) ∧
          (∀ ip ∈ members z, (J ip).v ∈ Set.Ico ((z : ℝ) * ell) (((z : ℝ) + 1) * ell)) ∧
          (∀ p : ℕ, ((members z).filter fun ip => ip.2 = p).card ≤ 2) ∧
          ∃ edges : Finset ((Fin m × ℕ) × (Fin m × ℕ)),
            (((members z).card : ℝ) ^ 2) / Qout ≤ (edges.card : ℝ) ∧
            ∀ e ∈ edges, e.1 ∈ members z ∧ e.2 ∈ members z ∧
              e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
              ell / Qout ≤ overlapLength (J e.1) (J e.2) ∧
              ell / Qout ≤ ‖overlapProduct (J e.1) (J e.2) (A e.1) (A e.2)‖ := by
  classical
  let ell := h / T
  let c := N Y h
  let varpi := ((fullBin T).card : ℝ)
  let H := hi + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hell : 0 < ell := div_pos hh hT
  have hc : 0 < c := zero_lt_one.trans_le hN
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq2 : 1 ≤ q ^ 2 := one_le_pow₀ hq
  have hQout' : 144 * q ^ 2 ≤ Qout := by nlinarith [mul_nonneg (show 0 ≤ H by positivity) hq0.le]
  have hQout0 : 0 < Qout := by linarith
  have hQout'' : 4 * H * q ≤ Qout := by nlinarith
  have hv : 0 < varpi := by
    change 144 * q ^ 2 ≤ varpi / (4 * H * q) at hvars
    have h := (le_div_iff₀ (by positivity : 0 < 4 * H * q)).mp hvars
    exact (by positivity : 0 < 144 * q ^ 2 * (4 * H * q)).trans_le h
  let J (e : Fin m × ℕ) := (I e.1).divide (e.2 : ℝ)
  let M := ⌊hi * c⌋₊ + 1
  let loc (e : Fin m × ℕ) := ⌊(J e).v / ell⌋₊
  let domain := Finset.range M
  let members (z : ℕ) := success.filter (fun e => loc e = z)
  let double (z : ℕ) : ShortInterval := ⟨(z : ℝ) * ell, 2 * ell⟩
  let R : ShortInterval := ⟨0, H * Y / T⟩
  let err (z : ℕ) := SpSeparatedSpec.separatedCorrelation.{u,v} D k Qsep ell W (double z)
  let accept z := err z ≤ ell / (12 * q ^ 2)
  let good := domain.filter fun z => accept z ∧ varpi / (4 * H * q) ≤ ((members z).card : ℝ)
  have hleft e (he : e ∈ success) : 0 ≤ (J e).v :=
    div_nonneg ((mul_pos hlo hY).le.trans (hlist e.1).1)
      (hT.le.trans (mem_fullBin.mp (hbin e he)).2.1)
  have hloc : ∀ e ∈ success, loc e ∈ domain := by
    intro e he
    have hp := (mem_fullBin.mp (hbin e he)).2.1
    have hnonneg := hleft e he
    have hhiY : (J e).v ≤ hi * Y / T :=
      (div_le_div_of_nonneg_left ((mul_pos hlo hY).le.trans (hlist e.1).1) hT hp).trans
        (div_le_div_of_nonneg_right (hlist e.1).2.1 hT.le)
    have hnorm : (J e).v / ell ≤ hi * c := by
      rw [div_le_iff₀ hell]
      have heq : hi * c * ell = hi * Y / T := by unfold c N ell; field_simp
      rwa [heq]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hnorm))
  have hM : (M : ℝ) ≤ H * c := by
    have hpos : 0 ≤ hi * c := mul_nonneg (hlo.le.trans hhi) hc.le
    dsimp [M]
    push_cast
    nlinarith [Nat.floor_le hpos]
  have hboundR : ∑ z ∈ domain, err z ≤ c * ell / (96 * q ^ 3) := by
    have hshort := grid_cells_separated ell M R hell ⟨by norm_num [R], ?_⟩
    · have h := herr R M (fun j => double j.val) rfl hshort
      have hRlen : R.length = H * c * ell := by unfold R c N ell; field_simp
      have hp : 0 < R.length := by rw [hRlen]; positivity
      rw [div_le_iff₀ hp, hRlen] at h
      rw [← Fin.sum_univ_eq_sum_range]
      change (∑ j : Fin M, SpSeparatedSpec.separatedCorrelation.{u,v} D k Qsep ell W (double j.val)) ≤ _
      change _ ≤ 1 / (96 * H * q ^ 3) * (H * c * ell) at h
      exact h.trans_eq (by field_simp)
    · change _ ≤ 0 + H * Y / T
      calc
        _ ≤ H * c * ell := mul_le_mul_of_nonneg_right hM hell.le
        _ = _ := by unfold c N ell; field_simp; ring
  have hErr0 z : 0 ≤ err z :=
    (norm_nonneg _).trans (corr_le_sep (W := W) (I := double z) (J := double z)
      (Set.Subset.rfl) hQ (constant_test.{u,v} D k Qsep ell hQ))
  have hBad : ((domain.filter fun z => ¬ accept z).card : ℝ) ≤ c / (8 * q) := by
    have h := Finset.sum_le_sum fun z (hz : z ∈ domain.filter fun z => ¬ accept z) =>
      le_of_lt (not_le.mp (Finset.mem_filter.mp hz).2)
    have hs : ((domain.filter fun z => ¬ accept z).card : ℝ) * (ell / (12 * q ^ 2)) ≤
        c * ell / (96 * q ^ 3) := by
      have ht : ((domain.filter fun z => ¬ accept z).card : ℝ) * (ell / (12 * q ^ 2)) ≤
          ∑ z ∈ domain.filter (fun z => ¬ accept z), err z := by
        simpa only [Finset.sum_const, nsmul_eq_mul] using h
      refine ht.trans ?_
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
        (fun z _ _ => hErr0 z)).trans hboundR
    rw [← le_div_iff₀ (by positivity : 0 < ell / (12 * q ^ 2))] at hs
    exact hs.trans_eq (by field_simp; ring)
  have hmem z e (he : e ∈ members z) :
      (J e).v ∈ Set.Ico ((z : ℝ) * ell) ((z : ℝ) * ell + ell) := by
    obtain ⟨he, hc'⟩ := Finset.mem_filter.mp he
    change ⌊(J e).v / ell⌋₊ = z at hc'
    have hlow := Nat.floor_le (div_nonneg (hleft e he) hell.le)
    have hhigh := Nat.lt_floor_add_one ((J e).v / ell)
    rw [hc'] at hlow hhigh
    rw [le_div_iff₀ hell] at hlow
    rw [div_lt_iff₀ hell, add_mul, one_mul] at hhigh
    exact ⟨hlow, hhigh⟩
  have hPrime z : ∀ p, ((members z).filter fun e => e.2 = p).card ≤ 2 :=
    divided_prime_multiplicity I (members z) T h ((z : ℝ) * ell) hT hh
      (fun e he => hbin e (Finset.mem_filter.mp he).1)
      (fun i => (hlist i).2.2) hdisj (hmem z)
  have hcap z (_ : z ∈ domain) : ((members z).card : ℝ) ≤ 2 * varpi := by
    have hMaps e (he : e ∈ members z) : e.2 ∈ fullBin T := hbin e (Finset.mem_filter.mp he).1
    rw [Finset.card_eq_sum_card_fiberwise hMaps]
    simp only [Nat.cast_sum]
    refine (Finset.sum_le_sum fun p (_ : p ∈ fullBin T) =>
      (show (((members z).filter fun e => e.2 = p).card : ℝ) ≤ 2 by exact_mod_cast hPrime z p)).trans_eq ?_
    simp [varpi, mul_comm]
  have hGood := dense_cells success domain loc hloc c varpi q H hc hv hq0
    (zero_lt_one.trans_le hH) (by simpa [domain] using hM) hTotal hcap accept hBad
  let toInt : ℕ ↪ ℤ := ⟨Int.ofNat, Int.ofNat_injective⟩
  refine ⟨good.map toInt, fun z => members z.toNat, ?_, ?_⟩
  · rw [Finset.card_map]
    exact (div_le_div_of_nonneg_left hc.le (by positivity) (by nlinarith : 4 * q ≤ Qout)).trans hGood
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hz
    obtain ⟨hjRange, hAccept, hDense⟩ := Finset.mem_filter.mp hj
    change err j ≤ ell / (12 * q ^ 2) at hAccept
    change varpi / (4 * H * q) ≤ ((members j).card : ℝ) at hDense
    simp only [toInt, Function.Embedding.coeFn_mk, Int.ofNat_eq_natCast, Int.toNat_natCast, Int.cast_natCast]
    refine ⟨Finset.filter_subset .., (div_le_div_of_nonneg_left hv.le (by positivity) hQout'').trans hDense,
      ?_, hPrime j, ?_⟩
    · intro e he
      simpa only [add_mul, one_mul] using hmem j e he
    have hVert := divided_vertex_unique I (members j) T h Y lo ((j : ℝ) * ell)
      hT hh (mul_pos hlo hY) hLarge (fun e he => hbin e (Finset.mem_filter.mp he).1)
      (fun i => (hlist i).1) (hmem j)
    have hlen e (he : e ∈ members j) : ell / 2 ≤ (J e).length ∧ (J e).length ≤ ell := by
      have hp := (mem_fullBin.mp (hbin e (Finset.mem_filter.mp he).1)).2
      change ell / 2 ≤ (I e.1).length / (e.2 : ℝ) ∧ (I e.1).length / (e.2 : ℝ) ≤ ell
      rw [(hlist e.1).2.2]
      exact ⟨by rw [show ell / 2 = h / (2 * T) by unfold ell; ring]
                exact div_le_div_of_nonneg_left hh.le (hT.trans_le hp.1) hp.2.le,
        div_le_div_of_nonneg_left hh.le hT hp.1⟩
    have hsub e (he : e ∈ members j) : (J e).points ⊆ (double j).points :=
      subset_double_cell (hmem j e he) (hlen e he).2
    have hA e (he : e ∈ members j) n (hn : n ∈ (J e).integers) : ‖A e n‖ ≤ 1 := by
      obtain ⟨A', hA', heq⟩ := hatom e (Finset.mem_filter.mp he).1
      rw [← heq n hn]
      exact masked_one_bounded hA' n
    have hWgt n (_ : n ∈ (double j).integers) : 0 ≤ intervalWeight W n := by
      unfold intervalWeight
      split_ifs <;> simp [hw]
    have hρ' n (_ : n ∈ (double j).integers) : ‖zeroExtend ρ n‖ ≤ 1 := by
      unfold zeroExtend
      split_ifs with hn
      · exact hρ _ (Int.pos_iff_toNat_pos.mp hn)
      · norm_num
    have hBias' e (he : e ∈ members j) :
        ell / q ≤ ‖∑ n ∈ (J e).integers,
          (intervalWeight W n : ℂ) * zeroExtend ρ n * conjugate (A e n)‖ := by
      have hg := hbias e (Finset.mem_filter.mp he).1
      have hpos : 0 < (J e).length := (by positivity : 0 < ell / 2).trans_le (hlen e he).1
      rw [weightedBias, ShortInterval.average, norm_div, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, le_div_iff₀ hpos] at hg
      simp_rw [mul_assoc]
      calc
        ell / q = (2 / q) * (ell / 2) := by ring
        _ ≤ (2 / q) * (J e).length := mul_le_mul_of_nonneg_left (hlen e he).1 (by positivity)
        _ ≤ _ := hg
    have hRep e (he : e ∈ members j) f (hf : f ∈ members j) :
        ‖∑ n ∈ (J e).integers ∩ (J f).integers,
          ((intervalWeight W n - 1 : ℝ) : ℂ) * (A e n * conjugate (A f n))‖ ≤
            ell / (12 * q ^ 2) := by
      obtain ⟨J', hJ', hInts⟩ := subinterval_intersection (J e) (J f)
      obtain ⟨a, ha, hae⟩ := hatom e (Finset.mem_filter.mp he).1
      obtain ⟨b, hb, hbe⟩ := hatom f (Finset.mem_filter.mp hf).1
      have hTest : SpSeparatedSpec.IsTest.{u,v} D k Qsep ell (fun n => a n * conjugate (b n)) :=
        Or.inr ⟨a, b, ha, hb, false, true, fun _ => rfl⟩
      have hsubset : J'.points ⊆ (double j).points := by
        rw [hJ']
        exact Set.inter_subset_left.trans (hsub e he)
      have hh := (corr_le_sep (W := W) hsubset hQ hTest).trans hAccept
      rw [hInts] at hh
      convert hh using 2
      apply Finset.sum_congr rfl
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_inter.mp hn
      rw [hae _ hn₁, hbe _ hn₂]
    obtain ⟨edges, hEdges, hE⟩ := cell_edges (double j) (members j) J A
      (intervalWeight W) (zeroExtend ρ) Prod.fst Prod.snd ell q hq hEll rfl
      (hvars.trans hDense) hVert (hPrime j)
      (fun e he n hn => (mem_integers _ _).mpr (hsub e he ((mem_integers _ _).mp hn)))
      hA hWgt hρ' (cell_mass_le D k Qsep ell q W (double j) rfl hQ hq hEll hAccept) hBias' hRep
    refine ⟨edges, (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hQout').trans hEdges, ?_⟩
    intro e he
    obtain ⟨he₁,he₂,h₁,h₂,hlen,hval⟩ := hE e he
    exact ⟨he₁, he₂, h₁, h₂,
      (div_le_div_of_nonneg_left hell.le (by positivity) (by nlinarith : 48 * q ^ 2 ≤ Qout)).trans hlen,
      (div_le_div_of_nonneg_left hell.le (by positivity) (by nlinarith : 24 * q ^ 2 ≤ Qout)).trans hval⟩

private theorem eventually_envelope_dominates {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) {F E C : ℝ} (hF : 0 ≤ F) (hE : F < E) (hC : 0 < C)
    (n : ℕ) :
    ∀ᶠ i in l, C * spectralEnvelope F (X i) ^ n ≤ spectralEnvelope E (X i) := by
  have hpow := (tendsto_rpow_atTop (sub_pos.mpr hE)).comp (tendsto_tStar hX)
  filter_upwards [(tendsto_tStar hX).eventually_ge_atTop 1,
    hpow.eventually_ge_atTop ((n : ℝ) + |Real.log C|)] with i ht hgap
  let t := tStar (X i)
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htF : 1 ≤ t ^ F := Real.one_le_rpow ht hF
  unfold spectralEnvelope
  rw [← Real.exp_nat_mul, ← Real.exp_log hC, ← Real.exp_add, Real.exp_le_exp]
  change Real.log C + n * t ^ F ≤ t ^ E
  rw [show E = F + (E-F) by ring, Real.rpow_add ht0]
  change (n : ℝ) + |Real.log C| ≤ t ^ (E - F) at hgap
  nlinarith [mul_le_mul_of_nonneg_left hgap (zero_le_one.trans htF),
    mul_nonneg (sub_nonneg.mpr htF) (abs_nonneg (Real.log C)), le_abs_self (Real.log C)]

private theorem eventually_Y_ge_constant_logPower {ι : Type*} {l : Filter ι} {X Y : ι → ℝ}
    (hX : Tendsto X l atTop) (hY : IsLogarithmicScale l X Y) (C K : ℝ) :
    ∀ᶠ i in l, C * L (X i) ^ K ≤ Y i := by
  obtain ⟨J, _, hJ⟩ := hY
  have htop := (tendsto_exp_div_rpow_atTop (K + J)).comp (tendsto_L hX)
  filter_upwards [hJ, htop.eventually_ge_atTop C, hX.eventually_ge_atTop 1,
    (tendsto_L hX).eventually_ge_atTop 1] with i hi hh hx hL
  have hx0 := zero_lt_one.trans_le hx
  have hL0 := zero_lt_one.trans_le hL
  change C ≤ Real.exp (L (X i)) / L (X i) ^ (K + J) at hh
  rw [L, Real.exp_log hx0] at hh
  have hh' : C * L (X i) ^ (K + J) ≤ X i := (le_div_iff₀ (by positivity)).mp hh
  have hy := (le_div_iff₀ hx0).mp hi.1
  calc
    C * L (X i) ^ K = (C * L (X i) ^ (K + J)) * L (X i) ^ (-J) := by
      rw [mul_assoc, ← Real.rpow_add hL0]
      congr 2
      ring
    _ ≤ X i * L (X i) ^ (-J) := mul_le_mul_of_nonneg_right hh' (Real.rpow_nonneg hL0.le _)
    _ ≤ Y i := by linarith

private theorem eventually_grid_and_bad {ι : Type*} {l : Filter ι} {X : ι → ℝ}
    (hX : Tendsto X l atTop) (b B F E c : ℝ) (hc : 0 < c) (hb : 1 < b) (hB : b < B)
    (k d : ℕ) :
    ∀ᶠ i in l, gridConstant k * spectralEnvelope E (X i) * (L (X i) ^ B) ^ 2
          ≤ L (X i) ^ (10 * B + 1) ∧
      (2 * spectralEnvelope E (X i)) ^ (4 * d) / L (X i) ^ b ≤
        c * (spectralEnvelope F (X i))⁻¹ / 8 := by
  let ε := b / (16 * ((d : ℝ) + 1))
  have hε : 0 < ε := by unfold ε; positivity [show 0 < b by linarith]
  have hpow := (tendsto_rpow_atTop (show 0 < b / 2 by linarith)).comp (tendsto_L hX)
  filter_upwards [eventually_envelope_le_logPower hX E ε hε,
    eventually_envelope_le_logPower hX E 1 one_pos,
    eventually_envelope_le_logPower hX F (b / 4) (by linarith),
    hpow.eventually_ge_atTop (8 * 2 ^ (4 * d) / c),
    (tendsto_L hX).eventually_ge_atTop (max 1 (gridConstant k))] with i hU hU' hQ hpower hLi
  let L₀ := L (X i)
  let U := spectralEnvelope E (X i)
  let Q := spectralEnvelope F (X i)
  have hL1 : 1 ≤ L₀ := (le_max_left _ _).trans hLi
  have hL0 : 0 < L₀ := zero_lt_one.trans_le hL1
  have hCg : gridConstant k ≤ L₀ := (le_max_right _ _).trans hLi
  have hCg0 : 0 ≤ gridConstant k := (by norm_num : (0 : ℝ) ≤ 16).trans (le_max_left _ _)
  have hU0 : 0 < U := Real.exp_pos _
  have hQ0 : 0 < Q := Real.exp_pos _
  constructor
  · change gridConstant k * U * (L₀ ^ B) ^ 2 ≤ _
    calc
      _ ≤ L₀ * L₀ * (L₀ ^ B)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hCg (by simpa only [Real.rpow_one] using hU') hU0.le hL0.le) (sq_nonneg _)
      _ = L₀ ^ (2 + 2 * B) := by
        rw [Real.rpow_add hL0, Real.rpow_two, mul_comm 2 B, Real.rpow_mul hL0.le,
          Real.rpow_two, pow_two L₀]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
  · change (2 * U) ^ (4 * d) / L₀ ^ b ≤ c * Q⁻¹ / 8
    have hn : (4 * d : ℕ) * ε ≤ b / 4 := by
      change ((4 * d : ℕ) : ℝ) * ε ≤ b / 4
      unfold ε
      push_cast
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16 * ((d : ℝ) + 1))]
      nlinarith [hε]
    have hUp : U ^ (4 * d) ≤ L₀ ^ (b / 4) := by
      calc
        _ ≤ (L₀ ^ ε) ^ (4 * d) := pow_le_pow_left₀ hU0.le hU _
        _ = L₀ ^ (((4 * d : ℕ) : ℝ) * ε) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm]
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 hn
    have hM : 8 * 2 ^ (4 * d) ≤ c * L₀ ^ (b / 2) := by
      change 8 * 2 ^ (4 * d) / c ≤ L₀ ^ (b / 2) at hpower
      have h := (div_le_iff₀ hc).mp hpower
      simpa only [mul_comm c] using h
    have hmain : 8 * (2 * U) ^ (4 * d) * Q ≤ c * L₀ ^ b := by
      calc
        _ = 8 * 2 ^ (4 * d) * (U ^ (4 * d) * Q) := by rw [mul_pow]; ring
        _ ≤ (c * L₀ ^ (b / 2)) * (L₀ ^ (b / 4) * L₀ ^ (b / 4)) :=
          mul_le_mul hM (mul_le_mul hUp hQ hQ0.le (Real.rpow_nonneg hL0.le _))
            (by positivity) (by positivity)
        _ = c * L₀ ^ b := by
          rw [mul_assoc, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
          congr 2
          ring
    rw [← div_eq_mul_inv c, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

set_option maxHeartbeats 800000 in
theorem comparison : comparisonStatement.{w,u,v} := by
  classical
  intro ι l X P Y h ν ρ α a b B s D k d second lo hi hLo F hscale hw hρ hlo hhi hhLo hF hd hdD
  have hwfull := hw
  obtain ⟨ha, ha', hb, hbB, hs, hsecond, hpData, hν⟩ := hw
  have hb0 : 0 < b := by linarith
  have hB0 : 0 < B := by linarith
  let H := hi + 1
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hH0 := zero_lt_one.trans_le hH
  obtain ⟨c, C₀, hc, hC₀, hBandM⟩ := eventual_band_mass_bounds SpWeight.harmonicMass hscale.1 b B hb0 hbB
  obtain ⟨_, K, _, hK, hExpandedM⟩ := eventual_band_mass_bounds SpWeight.harmonicMass hscale.1 (b / 2) (B + 1)
    (by linarith) (by linarith)
  obtain ⟨kLen, hkLen, hLength⟩ := hscale.2.2
  obtain ⟨C₁, hC₁, hExcess⟩ := excessMass l X P Y h ν a b B s second lo hi hLo
    hscale hwfull hlo hhi hhLo (F + 1) (by positivity)
  have hSep := eventual_separated_at_all_primes SpSeparated.separated.{w,u,v} l X P Y ν a b B s second H
    hscale.1 hscale.2.1 hwfull hH0 D k 1 2 (F + 1) 1 (kLen + 1) (F + 2)
      (by norm_num) (by positivity) one_pos (by linarith) (by positivity)
  refine ⟨F + 2, by positivity, ?_⟩
  intro E hE
  let ε := min (1 / 8 : ℝ) (b / 24)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  let M₁ := max (16 * K / c) 8
  have hM₁ : 0 < M₁ := (by norm_num : (0 : ℝ) < 8).trans_le (le_max_right _ _)
  have hlogGrow (a' : ℝ) (ha' : 0 < a') := (tendsto_rpow_atTop ha').comp (tendsto_L hscale.1)
  filter_upwards [
    hρ, hpData, hBandM, hExpandedM, hLength, hExcess, hSep,
    eventual_full_bin_card PrimeEstimates.dyadicPrimes hscale.1 b hb0,
    eventually_grid_and_bad hscale.1 b B F E c hc hb hbB (d * filtrationStretch D k d) d,
    eventually_envelope_dominates hscale.1 hF.le (show F < F + 1 by linarith) hM₁ 2,
    eventually_envelope_dominates hscale.1 hF.le (show F < F + 1 by linarith) (show 0 < 4 * C₁ by positivity) 2,
    eventually_envelope_dominates hscale.1 (show 0 ≤ F + 1 by linarith)
      (show F + 1 < F + 2 by linarith) (show 0 < 96 * H by positivity) 3,
    eventually_envelope_dominates hscale.1 (show 0 ≤ F + 1 by linarith)
      (show F + 1 < F + 2 by linarith) (show 0 < 144 + 4 * H by positivity) 2,
    eventually_envelope_le_logPower hscale.1 (F + 1) ε hε,
    eventually_Y_ge_constant_logPower hscale.1 hscale.2.1 (max (4 / lo) 1) (kLen + 1 + B),
    (tendsto_tStar hscale.1).eventually_ge_atTop 1,
    (tendsto_L hscale.1).eventually_ge_atTop (max 2 hLo⁻¹),
    (hlogGrow (b / 2) (by linarith)).eventually_ge_atTop 4,
    (hlogGrow (b - 1 / 10) (by linarith)).eventually_ge_atTop 2,
    (hlogGrow (b / 8) (by linarith)).eventually_ge_atTop (576 * H),
    (hlogGrow (1 / 2) (by norm_num)).eventually_ge_atTop 48
  ] with i hiρ hiP hiM hiM' hiLen hiExc hiSep hiCard hiGrid hdom hExcDom hSepDom hOutDom
    hQLog hYbig ht hLi hBinLo hPLo hVarpiConst hEllConst
  intro h' hh₁ hh₂ G M basis m V hLayers hV hNo
  let L₀ := L (X i)
  let Q := spectralEnvelope F (X i)
  let q := spectralEnvelope (F + 1) (X i)
  let U := spectralEnvelope E (X i)
  let Qout := spectralEnvelope (F + 2) (X i)
  let R := logPrimeBand (X i) b B
  let W := intermediateWeight (X i) (P i) (ν i) s second
  let I (j : Fin m) := (V j).window
  have hL₂ : 2 ≤ L₀ := (le_max_left _ _).trans hLi
  have hL1 : 1 ≤ L₀ := by linarith
  have hL0 : 0 < L₀ := by linarith
  have hQ : 1 ≤ Q := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hq : 1 ≤ q := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hU : 1 ≤ U := Real.one_le_exp (Real.rpow_nonneg (zero_le_one.trans ht) _)
  have hQ0 := zero_lt_one.trans_le hQ
  have hq0 := zero_lt_one.trans_le hq
  have hQout0 : 0 < Qout := Real.exp_pos _
  have hfor j := hV.2.2.2.2.2 j
  have hlist : ∀ j, lo * Y i ≤ (I j).v ∧ (I j).v ≤ hi * Y i ∧ (I j).length = h' :=
    fun j => ⟨(hfor j).1, (hfor j).2.1, (hfor j).2.2.1⟩
  have hdisj := hV.2.2.2.2.1
  have hh : 0 < h' := hV.1
  have hY : 0 < Y i := hV.2.1
  have hhBounds : L₀ ^ (10 * B + 1) ≤ h' ∧ h' ≤ L₀ ^ (kLen + 1) := by
    have hinv : hLo⁻¹ ≤ L₀ := (le_max_right _ _).trans hLi
    have hLoL : L₀⁻¹ ≤ hLo := inv_le_of_inv_le₀ hhLo hinv
    constructor
    · calc
        _ = L₀⁻¹ * L₀ ^ (10 * B + 2) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hL0]; congr 1; ring
        _ ≤ hLo * h i := mul_le_mul hLoL hiLen.1 (Real.rpow_nonneg hL0.le _) hhLo.le
        _ ≤ _ := hh₁
    · refine hh₂.trans ?_
      rw [div_eq_mul_inv, Real.rpow_add hL0, Real.rpow_one]
      exact mul_le_mul hiLen.2 hinv (inv_nonneg.mpr hhLo.le) (Real.rpow_nonneg hL0.le _)
  have hPdisj : 2 * P i ≤ L₀ ^ b := by
    calc
      _ ≤ 2 * L₀ ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hiP.2.1 (by norm_num)
      _ ≤ L₀ ^ (b - 1 / 10) * L₀ ^ (1 / 10 : ℝ) :=
        mul_le_mul_of_nonneg_right hPLo (Real.rpow_nonneg hL0.le _)
      _ = _ := by rw [← Real.rpow_add hL0]; congr 1; ring
  have hνnonneg := hiP.2.2.1
  have hats j p (hp : p ∈ R) :
      IsTerminalAtom.{u,v} D k d Q ((I j).divide (p : ℝ)) (dilateTest p (V j).test) := by
    obtain ⟨_, _, hjLen, hg, hLip, hLipQ, hObs, hSmooth, hPeriod, _⟩ := hfor j
    exact divided_atom basis (V j) Q p (mem_logPrimeBand.mp hp).1.pos
      (hjLen.symm ▸ hh) hd.ne' hdD hLayers hV.2.2.2.1 hg hLip hLipQ hObs hSmooth hPeriod
  have hanorm j p (hp : p ∈ R) n (hn : n ∈ ((I j).divide (p : ℝ)).integers) :
      ‖dilateTest p (V j).test n‖ ≤ 1 := by
    obtain ⟨A', hA, heq⟩ := SpSeparated.restriction.{u,v} D k d Q 1 ((I j).divide p) _ one_pos (hats j p hp)
    rw [← heq n hn]
    exact masked_one_bounded hA n
  have hExcess' : (∑ p ∈ R, harmonicLaw R p * ∑ j : Fin m,
      let w := meanWeight ((I j).divide (p : ℝ)) W
      if 2 < w then w else 0) ≤ Q⁻¹ * (N (Y i) h' / Q) / 4 := by
    have h := hiExc h' hh₁ hh₂ m I hdisj hlist
    change _ / N (Y i) h' ≤ C₁ * Real.exp (-(tStar (X i) ^ (F + 1))) at h
    have hUnnorm := (div_le_iff₀ (show 0 < N (Y i) h' from div_pos hY hh)).mp h
    have h₁ : C₁ * Real.exp (-(tStar (X i) ^ (F + 1))) ≤ Q⁻¹ * Q⁻¹ / 4 := by
      have h₂ : Real.exp (-(tStar (X i) ^ (F + 1))) = q⁻¹ := Real.exp_neg _
      rw [h₂, ← div_eq_mul_inv]
      have h₃ : C₁ / q ≤ 1 / (4 * Q ^ 2) := by
        rw [div_le_div_iff₀ hq0 (by positivity)]
        simpa only [one_mul, mul_comm, mul_left_comm, mul_assoc] using hExcDom
      exact h₃.trans_eq (by field_simp)
    exact hUnnorm.trans ((mul_le_mul_of_nonneg_right h₁ (div_nonneg hY.le hh.le : 0 ≤ N (Y i) h')).trans_eq (by unfold N; ring))
  have hMassFull := (full_bin_harmonic_bound hL₂ hb0 hbB hBinLo).trans hiM'.2
  obtain ⟨j, hBinMin, hBinMax, success, hSuccess, hSuccessProp⟩ :=
    biased_bin basis V (X i) (Y i) h' b B U (P i) (ν i) s second (ρ i) (α i)
      Q lo hi c K hQ hc hK hL1 hb hbB hPdisj hsecond hiρ.1 hiρ.2 hνnonneg hV hanorm hU
      (hiGrid.1.trans hhBounds.1) hNo hiM.1 hMassFull hiGrid.2 hExcess'
  let T : ℝ := (2 : ℝ) ^ j
  let ell := h' / T
  have hT : 0 < T := by positivity
  have hT₁ : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hell : 0 < ell := div_pos hh hT
  have hEllLo : L₀ ≤ ell := by
    rw [le_div_iff₀ hT]
    calc
      _ ≤ L₀ * L₀ ^ B := mul_le_mul_of_nonneg_left hBinMax hL0.le
      _ ≤ L₀ ^ (10 * B + 1) := by
        nth_rw 1 [← Real.rpow_one L₀]
        rw [← Real.rpow_add hL0]
        exact Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
      _ ≤ _ := hhBounds.1
  have hEllHi : ell ≤ L₀ ^ (kLen + 1) := (div_le_self hh.le hT₁).trans hhBounds.2
  have hLarge : 4 * T * h' ≤ lo * Y i := by
    have hlower : 4 / lo * L₀ ^ (kLen + 1 + B) ≤ Y i :=
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hL0.le _)).trans hYbig
    calc
      _ ≤ 4 * L₀ ^ B * L₀ ^ (kLen + 1) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hBinMax (by norm_num)) hhBounds.2 hh.le (by positivity)
      _ = lo * ((4 / lo) * L₀ ^ (kLen + 1 + B)) := by
        rw [show L₀ ^ (kLen + 1 + B) = L₀ ^ (kLen + 1) * L₀ ^ B from Real.rpow_add hL0 _ _]
        field_simp
        <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlower hlo.le
  have hN : 1 ≤ N (Y i) h' := by
    have hne : h' ≤ Y i := by
      calc
        _ ≤ L₀ ^ (kLen + 1) := hhBounds.2
        _ ≤ L₀ ^ (kLen + 1 + B) := Real.rpow_le_rpow_of_exponent_le hL1 (by linarith)
        _ ≤ _ := by
          simpa only [one_mul] using
            (mul_le_mul_of_nonneg_right (le_max_right (4 / lo) 1) (Real.rpow_nonneg hL0.le _)).trans hYbig
    exact (one_le_div hh).mpr hne
  have hdomQ : 8 * Q ≤ q := by
    change M₁ * Q ^ 2 ≤ q at hdom
    have h₁ : 8 ≤ M₁ := le_max_right _ _
    nlinarith only [hdom, mul_le_mul_of_nonneg_right h₁ (sq_nonneg Q),
      mul_nonneg hQ0.le (sub_nonneg.mpr hQ)]
  have hOut : 144 * q ^ 2 + 4 * H * q ≤ Qout := by
    change (144 + 4 * H) * q ^ 2 ≤ Qout at hOutDom
    have h₁ : q ≤ q ^ 2 := le_self_pow₀ hq (by norm_num)
    nlinarith only [hOutDom, mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4 * H by positivity)]
  have hQbin : (16 * K / c) * Q ^ 2 ≤ q :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg Q)).trans hdom
  have hQp (n : ℕ) : q ^ n ≤ L₀ ^ (ε * n) :=
    (pow_le_pow_left₀ hq0.le hQLog n).trans_eq (by rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le])
  have hellSize : 48 * q ^ 2 ≤ ell := by
    have hbound : q ^ 2 ≤ L₀ ^ (1 / 2 : ℝ) :=
      (hQp 2).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h := min_le_left (1 / 8 : ℝ) (b / 24)
        change ε ≤ 1 / 8 at h
        norm_num; linarith only [h]))
    calc
      _ ≤ L₀ ^ (1 / 2 : ℝ) * L₀ ^ (1 / 2 : ℝ) :=
        mul_le_mul hEllConst hbound (sq_nonneg _) (Real.rpow_nonneg hL0.le _)
      _ = L₀ := by rw [← Real.rpow_add hL0]; norm_num
      _ ≤ ell := hEllLo
  have hvarpi : 144 * q ^ 2 ≤ (fullBin T).card / (4 * H * q) := by
    rw [le_div_iff₀ (by positivity)]
    have hbound : q ^ 3 ≤ L₀ ^ (b / 8) :=
      (hQp 3).trans (Real.rpow_le_rpow_of_exponent_le hL1 (by
        have h := min_le_right (1 / 8 : ℝ) (b / 24)
        change ε ≤ b / 24 at h
        norm_num; linarith only [h]))
    calc
      _ = (576 * H) * q ^ 3 := by ring
      _ ≤ L₀ ^ (b / 8) * L₀ ^ (b / 8) :=
        mul_le_mul hVarpiConst hbound (by positivity) (Real.rpow_nonneg hL0.le _)
      _ = L₀ ^ (b / 4) := by rw [← Real.rpow_add hL0]; congr 1; ring
      _ ≤ _ := hiCard j hBinMin
  let J (e : Fin m × ℕ) := (I e.1).divide (e.2 : ℝ)
  let A (e : Fin m × ℕ) := dilateTest e.2 (V e.1).test
  have hmasked e (he : e ∈ success) :
      ∃ A', SpSeparatedSpec.IsMaskedTest.{u,v} D k q ell A' ∧ ∀ n ∈ (J e).integers, A' n = A e n := by
    obtain ⟨hR, hbin, _, _, _⟩ := hSuccessProp e he
    obtain ⟨A', hA', heq⟩ := SpSeparated.restriction.{u,v} D k d Q ell (J e) (A e) hell (hats e.1 e.2 hR)
    have hp := (mem_fullBin.mp hbin).2
    have hJlen : ell / 2 ≤ (J e).length := by
      change ell / 2 ≤ (I e.1).length / (e.2 : ℝ)
      rw [(hlist e.1).2.2, show ell / 2 = h' / (2 * T) by unfold ell; ring]
      exact div_le_div_of_nonneg_left hh.le (hT.trans_le hp.1) hp.2.le
    have hJ0 : 0 < (J e).length := (by positivity : 0 < ell / 2).trans_le hJlen
    refine ⟨A', maskedTest_mono hA' (max_le ?_ ?_), heq⟩
    · linarith only [hQ, hdomQ]
    · rw [div_le_iff₀ hJ0]
      calc
        Q * ell = (2 * Q) * (ell / 2) := by ring
        _ ≤ q * (ell / 2) := mul_le_mul_of_nonneg_right
          (by linarith only [hQ, hdomQ]) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left hJlen hq0.le
  have hw₀ := intermediateWeight_nonnegative (X i) (P i) (ν i) s second hνnonneg
  have hCount : N (Y i) h' * ((fullBin T).card : ℝ) / q ≤ (success.card : ℝ) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hQbin).trans hSuccess
  have hqOut : q ≤ Qout := by
    have h := le_self_pow₀ hq (show (2 : ℕ) ≠ 0 by norm_num)
    have hHq : 0 ≤ 4 * H * q := by positivity
    linarith only [h, hHq, hOut, hq]
  have hbiasScale : 2 / q ≤ Q⁻¹ / 4 := by
    rw [show Q⁻¹ / 4 = 1 / (4 * Q) by field_simp,
      div_le_div_iff₀ hq0 (show 0 < 4 * Q by positivity)]
    linarith only [hdomQ]
  have hErrForCells (R' : ShortInterval) (n : ℕ) (cells : Fin n → ShortInterval)
      (hR' : R' = ⟨0, H * Y i / T⟩)
      (hCells : SpSeparatedSpec.IsSeparated R' ell 2 1 cells) :
      (∑ z, SpSeparatedSpec.separatedCorrelation.{u,v} D k q ell W (cells z)) / R'.length ≤
        1 / (96 * H * q ^ 3) := by
    let t : ℕ := 2 ^ j
    have htT : (t : ℝ) = T := by simp [t, T]
    have ht1 : 1 ≤ t := Nat.one_le_pow j 2 (by decide)
    have hr : R' = ⟨0, H * Y i / (t : ℝ)⟩ := by rw [htT, hR']
    have hUpper : (t : ℝ) ≤ L (X i) ^ B := by rw [htT]; exact hBinMax
    have hbnd := hiSep t ht1 hUpper ell (by simpa only [Real.rpow_one] using hEllLo) hEllHi n cells
      ((hr ▸ hCells) : SpSeparatedSpec.IsSeparated ⟨0, H * Y i / (t : ℝ)⟩ ell 2 1 cells)
    change _ / (⟨0, H * Y i / (t : ℝ)⟩ : ShortInterval).length ≤ _ at hbnd
    rw [← hr] at hbnd
    apply hbnd.trans
    have htarget : 0 < 96 * H * q ^ 3 := by positivity
    apply (le_div_iff₀ htarget).mpr
    change 96 * H * q ^ 3 ≤ Qout at hSepDom
    have hEq : Real.exp (-(tStar (X i) ^ (F + 2))) = Qout⁻¹ := Real.exp_neg _
    rw [hEq]
    exact (mul_le_mul_of_nonneg_left hSepDom (inv_nonneg.mpr hQout0.le)).trans_eq
      (inv_mul_cancel₀ hQout0.ne')
  obtain ⟨cells, members, hcells⟩ := cell_output I success W (ρ i) A D k T (Y i) h' lo hi q q Qout
    hT hh hY hlo hhi hN hLarge hq hq hOut hdisj hlist hw₀ hiρ.1
    (fun e he => (hSuccessProp e he).2.1) hCount hvarpi hellSize hmasked
    (fun e he => hbiasScale.trans (hSuccessProp e he).2.2.2.1) hErrForCells
  refine ⟨j, hBinMin, hBinMax, success, ?_, ?_, cells, members, hcells⟩
  · exact (div_le_div_of_nonneg_left (by positivity) hq0 hqOut).trans hCount
  · intro e he
    obtain ⟨hR, hbin, hmean, hBias, hn⟩ := hSuccessProp e he
    refine ⟨hR, hbin, hmean, ?_, hn⟩
    have hqQout : 4 * Q ≤ Qout := by linarith only [hQ, hdomQ, hqOut]
    have hInv := (inv_le_inv₀ hQout0 (show 0 < 4 * Q by positivity)).2 hqQout
    rw [show (4 * Q)⁻¹ = Q⁻¹ / 4 by rw [mul_inv, div_eq_mul_inv, mul_comm]] at hInv
    exact hInv.trans hBias

end

end LocalUniformity.SpDivide
