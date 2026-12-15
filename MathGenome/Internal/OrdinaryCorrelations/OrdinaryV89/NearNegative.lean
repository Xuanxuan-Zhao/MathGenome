import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.NearNegative
import MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativePrimes
import Batteries.Tactic.OpenPrivate

open Filter Finset
open scoped BigOperators ComplexConjugate

namespace OrdinaryV89

noncomputable section

open private twist_norm_le from MathGenome.Internal.OrdinaryCorrelations.OrdinaryV89.NegativeSeries

private lemma re_mul_conj_le (w v : ℂ) (hv : ‖v‖ ≤ 1) :
    (w * conj v).re ≤ ‖w‖ := by
  calc
    _ ≤ ‖w * conj v‖ := Complex.re_le_norm _
    _ = ‖w‖ * ‖v‖ := by rw [norm_mul, Complex.norm_conj]
    _ ≤ ‖w‖ := mul_le_of_le_one_right (norm_nonneg _) hv

-- Expanding the square of u + v - 2w proves the estimate on the entire
-- closed disk, including the zero values of a character at bad primes.
private lemma disk_distance_le (u v w : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) :
    1 - (v * conj u).re ≤ 2 * (1 - (w * conj u).re) + 2 * (1 - (w * conj v).re) := by
  have bound (z : ℂ) (hz : ‖z‖ ≤ 1) : z.re * z.re + z.im * z.im ≤ 1 := by
    rw [← Complex.normSq_apply, ← Complex.sq_norm]
    simpa using (pow_le_pow_left₀ (norm_nonneg z) hz 2)
  have hr := sq_nonneg (u.re + v.re - 2 * w.re)
  have hi := sq_nonneg (u.im + v.im - 2 * w.im)
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [bound u hu, bound v hv, bound w hw, hr, hi]

private lemma character_changeLevel_apply {q m : ℕ} [NeZero q] [NeZero m]
    (χ : DirichletCharacter ℂ q) (h : q ∣ m) (n : ℕ) (hn : IsUnit (n : ZMod m)) :
    characterSequence (DirichletCharacter.changeLevel h χ) n = characterSequence χ n := by
  unfold characterSequence LocalUniformity.characterSequence
  rw [← hn.unit_spec, DirichletCharacter.changeLevel_eq_cast_of_dvd,
    hn.unit_spec, ZMod.cast_natCast h]

private lemma product_twist {q r : ℕ} [NeZero q] [NeZero r] [NeZero (q * r)]
    (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r) (t β : ℝ) (n : ℕ) :
    characterTwist (DirichletCharacter.changeLevel (dvd_mul_right q r) χ *
        DirichletCharacter.changeLevel (dvd_mul_left r q) (star ψ)) (t - β) n =
      characterTwist χ t n * star (characterTwist ψ β n) := by
  let χ' := DirichletCharacter.changeLevel (dvd_mul_right q r) χ
  let ψ' := DirichletCharacter.changeLevel (dvd_mul_left r q) (star ψ)
  have hchar : characterSequence (χ' * ψ') n =
      characterSequence χ n * star (characterSequence ψ n) := by
    by_cases hn : IsUnit (n : ZMod (q * r))
    · change characterSequence χ' n * characterSequence ψ' n = _
      rw [character_changeLevel_apply χ _ n hn, character_changeLevel_apply (star ψ) _ n hn]
      rfl
    · have hbad : ¬ IsUnit (n : ZMod q) ∨ ¬ IsUnit (n : ZMod r) := by
        simpa only [ZMod.isUnit_iff_coprime, Nat.coprime_mul_iff_right, not_and_or] using hn
      rw [characterSequence_eq_zero (χ' * ψ') n hn]
      rcases hbad with hq | hr
      · simp [characterSequence_eq_zero χ n hq]
      · simp [characterSequence_eq_zero ψ n hr]
  rw [conjugate_characterTwist]
  change characterSequence (χ' * ψ') n * LocalUniformity.archimedeanTwist (t - β) n =
    (characterSequence χ n * LocalUniformity.archimedeanTwist t n) *
      (star (characterSequence ψ n) * LocalUniformity.archimedeanTwist (-β) n)
  rw [hchar]
  have hphase : LocalUniformity.archimedeanTwist (t - β) n =
      LocalUniformity.archimedeanTwist t n * LocalUniformity.archimedeanTwist (-β) n := by
    unfold LocalUniformity.archimedeanTwist
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hphase]
  ac_rfl

theorem d_of_nearNegative : NearNegativeSpec.nearNegativeStatement := by
  intro b hb _ r _ ψ β hsum
  let f (p : ℕ) : ℝ := if p.Prime then
    (1 + (b p * star (characterTwist ψ β p)).re) / (p : ℝ) else 0
  let C := ∑' p, f p
  have hf (p : ℕ) : 0 ≤ f p := by
    by_cases hp : p.Prime
    · have h := (re_mul_conj_le (-b p) (characterTwist ψ β p) (twist_norm_le ψ β p)).trans
        (by simpa only [norm_neg] using hb p hp.pos)
      simp only [neg_mul, Complex.neg_re] at h
      simp only [f, ite_eq_left hp]
      change 0 ≤ (1 + (b p * conj (characterTwist ψ β p)).re) / (p : ℝ)
      exact div_nonneg (by linarith) (Nat.cast_nonneg p)
    · simp [f, hp]
  change DAtHeight 1 b
  apply (dAtHeight_iff_uniform 1 b).2
  intro q _ χ M
  let : NeZero (q * r) := ⟨mul_ne_zero (NeZero.ne q) (NeZero.ne r)⟩
  let ξ : DirichletCharacter ℂ (q * r) :=
    DirichletCharacter.changeLevel (dvd_mul_right q r) χ *
      DirichletCharacter.changeLevel (dvd_mul_left r q) (star ψ)
  have hLiouville := (dAtHeight_iff_uniform 2 liouville).1
    (liouville_dAtHeight 2 (by norm_num)) (q * r) ξ (2 * C + 2 * M)
  filter_upwards [hLiouville, eventually_ge_atTop (|β| + 2)] with X hX hlarge
  intro t ht
  rw [Real.rpow_one] at ht
  have hheight : |t - β| ≤ X ^ (2 : ℝ) := by
    rw [Real.rpow_two]
    have hβ := abs_nonneg β
    have htriangle : |t - β| ≤ |t| + |β| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le t (-β)
    exact htriangle.trans (by nlinarith [sq_nonneg (X - 1)])
  have hbound : pretentiousDistanceSq liouville (characterTwist ξ (t - β)) X ≤
      2 * (∑ p ∈ LocalUniformity.primesUpTo X, f p) +
      2 * pretentiousDistanceSq b (characterTwist χ t) X := by
    simp only [LocalUniformity.pretentiousDistanceSq, LocalUniformity.conjugate,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hprime := ((LocalUniformity.mem_primesUpTo X p).1 hp).1
    have hproduct : characterTwist ξ (t - β) p =
        characterTwist χ t p * star (characterTwist ψ β p) :=
      product_twist χ ψ t β p
    rw [show liouville p = -1 from LocalUniformity.Arith.liouville_prime p hprime, hproduct]
    simp only [f, hprime, ite_true]
    change (1 - (-1 * conj (characterTwist χ t p * conj (characterTwist ψ β p))).re) /
        (p : ℝ) ≤
      2 * ((1 + (b p * conj (characterTwist ψ β p)).re) / (p : ℝ)) +
      2 * ((1 - (b p * conj (characterTwist χ t p)).re) / (p : ℝ))
    simp only [neg_one_mul, Complex.neg_re, Complex.conj_re, sub_neg_eq_add]
    have h := disk_distance_le (-characterTwist ψ β p) (characterTwist χ t p) (b p)
      (by simpa only [norm_neg] using twist_norm_le ψ β p)
      (twist_norm_le χ t p) (hb p hprime.pos)
    have h' := div_le_div_of_nonneg_right h (Nat.cast_nonneg p)
    simpa only [map_neg, mul_neg, Complex.neg_re, sub_neg_eq_add, add_div, mul_div_assoc]
      using h'
  have hpartial : ∑ p ∈ LocalUniformity.primesUpTo X, f p ≤ C :=
    hsum.sum_le_tsum _ (fun p _ => hf p)
  linarith [hX (t - β) hheight]

theorem d_of_divergentRadialDefects : NearNegativeSpec.divergentRadialDefectsStatement := by
  classical
  intro b hb _ hdiv
  let f (p : ℕ) : ℝ := if p.Prime then (1 - ‖b p‖) / (p : ℝ) else 0
  have hf (p : ℕ) : 0 ≤ f p := by
    by_cases hp : p.Prime
    · simpa [f, hp] using div_nonneg (sub_nonneg.mpr (hb p hp.pos)) (Nat.cast_nonneg p)
    · simp [f, hp]
  change DAtHeight 1 b
  apply (dAtHeight_iff_uniform 1 b).2
  intro q _ χ M
  have hlarge : ∃ s : Finset ℕ, M < ∑ p ∈ s, f p := by
    by_contra! h
    exact hdiv (summable_of_sum_le hf h)
  obtain ⟨s, hs⟩ := hlarge
  filter_upwards [eventually_ge_atTop ((s.sup id : ℕ) : ℝ)] with X hX
  intro t _
  have hsubset : s.filter Nat.Prime ⊆ LocalUniformity.primesUpTo X := by
    intro p hp
    obtain ⟨hps, hprime⟩ := Finset.mem_filter.mp hp
    exact (LocalUniformity.mem_primesUpTo X p).2 ⟨hprime,
      (by exact_mod_cast (le_sup (f := id) hps) : (p : ℝ) ≤ (s.sup id : ℕ)) |>.trans hX⟩
  calc
    M ≤ ∑ p ∈ s, f p := hs.le
    _ = ∑ p ∈ s.filter Nat.Prime, f p := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [hp, f]
    _ ≤ ∑ p ∈ LocalUniformity.primesUpTo X, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun p _ _ => hf p)
    _ ≤ pretentiousDistanceSq b (characterTwist χ t) X := by
      unfold pretentiousDistanceSq LocalUniformity.pretentiousDistanceSq
      apply Finset.sum_le_sum
      intro p hp
      simp only [f, ((LocalUniformity.mem_primesUpTo X p).1 hp).1, ite_true,
        LocalUniformity.conjugate]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_left (re_mul_conj_le (b p) _ (twist_norm_le χ t p)) 1)
        (Nat.cast_nonneg p)

end
end OrdinaryV89
