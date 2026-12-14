import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeSteps
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeWeight
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.DistinguishedFactors

open scoped BigOperators
open private interval_cast_inj cyclicExtend_apply cyclicExtend_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
open private wordIntegers wordIntegers_card twice_wordLength_lt primeBandCount_pos
  from MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeWeight

namespace LocalUniformity.PrimeSteps

open PrimeWeightSpec

noncomputable section

private def progressionIndicator (S A H : ℕ) (z : ZMod S) : ℂ :=
  if z ∈ (initialSegment H).image (fun j => ((A * j : ℕ) : ZMod S)) then 1 else 0

set_option maxHeartbeats 800000 in
private theorem word_average_eq {S k A C H : ℕ} [NeZero S] {B : Fin (k + 1) → ℕ}
    (hB : PrimeWordCoefficients A B C) (hH : PrimeBandAdmissible H)
    (hLS : primeWordLength C H < S) (b : IntegerSequence) (f : ZMod S → ℂ)
    (hf : ∀ n ∈ initialSegment (primeWordLength C H), f (n : ZMod S) = b (n : ℤ)) :
    finiteAverage (primeBand H) (fun p => finiteAverage (initialSegment H) (fun j =>
      ∏ i, b (↑(A * j + B i * p) : ℤ))) =
    ((S : ℂ) / (H : ℂ)) * finiteAverage Finset.univ (fun xy : ZMod S × ZMod S =>
      f xy.1 * weight S H xy.2 * progressionIndicator S A H (xy.1 + (-(B 0 : ZMod S)) * xy.2) *
        ∏ i : Fin k, f (xy.1 + ((B i.succ : ZMod S) - (B 0 : ZMod S)) * xy.2)) := by
  classical
  have hC : A + 2 * B 0 ≤ C := by
    have hb : B 0 ≤ (Finset.univ : Finset (Fin (k + 1))).sup B :=
      Finset.le_sup (f := B) (Finset.mem_univ 0)
    have h := hB.2.2.2.2.2
    omega
  have hpL {p : ℕ} (hp : p ∈ primeBand H) : p < S := by
    have hp' := (PrimeBand.mem_primes H p).mp hp
    have hc : 2 ≤ C := by have := hB.2.2.1 0; omega
    exact (hp'.2.2.trans (Nat.mul_le_mul_right H hc)).trans_lt hLS
  have hjL {j : ℕ} (hj : j ∈ initialSegment H) : A * j < S := by
    have hj' := (Finset.mem_Icc.mp hj).2
    exact ((Nat.mul_le_mul_left A hj').trans (Nat.mul_le_mul_right H (by omega))).trans_lt hLS
  let t := (primeBand H) ×ˢ (initialSegment H)
  let e (pj : ℕ × ℕ) : ZMod S × ZMod S :=
    ((↑(A * pj.2 + B 0 * pj.1) : ZMod S), (pj.1 : ZMod S))
  have he : Set.InjOn e t := by
    rintro ⟨p, j⟩ hs ⟨p', j'⟩ hs' heq
    obtain ⟨hp, hj⟩ := Finset.mem_product.mp hs
    obtain ⟨hp', hj'⟩ := Finset.mem_product.mp hs'
    have hpEq : p = p' := by
      have hh := congrArg (fun z : ZMod S × ZMod S => z.2.val) heq
      simpa only [e, ZMod.val_natCast_of_lt (hpL hp), ZMod.val_natCast_of_lt (hpL hp')] using hh
    subst p'
    have hjEq : A * j = A * j' := by
      have hh := congrArg (fun z : ZMod S × ZMod S => (z.1 - (B 0 : ZMod S) * z.2).val) heq
      simpa only [e, Nat.cast_add, Nat.cast_mul, add_sub_cancel_right,
        ← Nat.cast_mul, ZMod.val_natCast_of_lt (hjL hj), ZMod.val_natCast_of_lt (hjL hj')] using hh
    have hjj := Nat.eq_of_mul_eq_mul_left hB.2.1 hjEq
    subst j'
    rfl
  let F (xy : ZMod S × ZMod S) : ℂ :=
    f xy.1 * weight S H xy.2 * progressionIndicator S A H (xy.1 + (-(B 0 : ZMod S)) * xy.2) *
      ∏ i : Fin k, f (xy.1 + ((B i.succ : ZMod S) - (B 0 : ZMod S)) * xy.2)
  have hvanish (xy : ZMod S × ZMod S) (hxy : xy ∉ t.image e) : F xy = 0 := by
    by_cases hp : xy.2.val ∈ primeBand H
    · by_cases hj : xy.1 + (-(B 0 : ZMod S)) * xy.2 ∈
          (initialSegment H).image (fun j => ((A * j : ℕ) : ZMod S))
      · obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hj
        exfalso
        apply hxy
        refine Finset.mem_image.mpr ⟨(xy.2.val, j), Finset.mem_product.mpr ⟨hp, hj⟩, ?_⟩
        apply Prod.ext
        · dsimp only [e, Prod.snd, Prod.fst]
          simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
          rw [← Nat.cast_mul, heq]
          ring
        · exact ZMod.natCast_zmod_val xy.2
      · dsimp only [F, progressionIndicator]
        rw [ite_eq_right hj, mul_zero, zero_mul]
    · simp [F, weight, hp]
  let G (pj : ℕ × ℕ) : ℂ := ∏ i, b (↑(A * pj.2 + B i * pj.1) : ℤ)
  have hterm (pj : ℕ × ℕ) (hpj : pj ∈ t) :
      F (e pj) = ((S : ℂ) / (primeBandCount H : ℂ)) * G pj := by
    obtain ⟨hp, hj⟩ := Finset.mem_product.mp hpj
    have hword i := PrimeBand.wordIndex_mem hB hH.1 i pj.2 pj.1 hj hp
    have hind : progressionIndicator S A H ((e pj).1 + (-(B 0 : ZMod S)) * (e pj).2) = 1 := by
      have har : (e pj).1 + (-(B 0 : ZMod S)) * (e pj).2 = ((A * pj.2 : ℕ) : ZMod S) := by
        simp only [e, Nat.cast_add, Nat.cast_mul]
        ring
      rw [har, progressionIndicator, ite_eq_left (Finset.mem_image.mpr ⟨pj.2, hj, rfl⟩)]
    have harg (i : Fin k) :
        (e pj).1 + ((B i.succ : ZMod S) - (B 0 : ZMod S)) * (e pj).2 =
          ((A * pj.2 + B i.succ * pj.1 : ℕ) : ZMod S) := by
      simp only [e, Nat.cast_add, Nat.cast_mul]
      ring
    have hweight : weight S H (e pj).2 = (S : ℂ) / (primeBandCount H : ℂ) := by
      simp only [e, weight, ZMod.val_natCast_of_lt (hpL hp), ite_eq_left hp]
    change f (e pj).1 * weight S H (e pj).2 *
      progressionIndicator S A H ((e pj).1 + (-(B 0 : ZMod S)) * (e pj).2) * _ = _
    dsimp only [G]
    rw [hind, hweight, Fin.prod_univ_succ]
    simp_rw [harg, hf _ (hword _)]
    rw [show f (e pj).1 = b (↑(A * pj.2 + B 0 * pj.1) : ℤ) from hf _ (hword 0)]
    ring
  have hsum : ∑ xy, F xy = ((S : ℂ) / (primeBandCount H : ℂ)) * ∑ pj ∈ t, G pj := by
    rw [← Finset.sum_subset (Finset.subset_univ (t.image e))
      (fun xy _ hxy => hvanish xy hxy), Finset.sum_image he, Finset.mul_sum]
    exact Finset.sum_congr rfl hterm
  rw [show finiteAverage (primeBand H) (fun p => finiteAverage (initialSegment H) (fun j =>
      ∏ i, b (↑(A * j + B i * p) : ℤ))) = finiteAverage t G by
    exact (Finset.expect_product (primeBand H) (initialSegment H) G).symm]
  change finiteAverage t G = _ * finiteAverage Finset.univ F
  simp only [finiteAverage, Finset.expect_eq_sum_div_card, hsum, Finset.card_univ,
    Fintype.card_prod, ZMod.card, t, Finset.card_product]
  have hcard : (initialSegment H).card = H := by
    simp [initialSegment, Nat.card_Icc]
  rw [hcard]
  have hS0 : (S : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne S
  have hH0 : (H : ℂ) ≠ 0 := by exact_mod_cast (by have := hH.1; omega : H ≠ 0)
  have hp0 : ((primeBand H).card : ℂ) ≠ 0 := by
    exact_mod_cast (primeBandCount_pos hH).ne'
  unfold primeBandCount
  push_cast
  field_simp

private theorem natCast_isUnit_of_dvd {d m : ℕ} (hd : d ∣ m) :
    IsUnit (d : ZMod (m + 1)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact (Nat.coprime_add_iff_right hd).2 (Nat.coprime_one_right d)

private theorem difference_isUnit {k L : ℕ} (B : Fin (k + 1) → ℕ) (i : Fin k) :
    IsUnit ((B i.succ : ZMod (modulus k B L)) - (B 0 : ZMod (modulus k B L))) := by
  let z : ℤ := (B i.succ : ℤ) - (B 0 : ℤ)
  have hd : z.natAbs ∣ 4 * multiplier k B * L := by
    have hp : z.natAbs ∣ ∏ i : Fin k, Int.natAbs ((B i.succ : ℤ) - (B 0 : ℤ)) :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hp _) _) _
  have hu : IsUnit (z.natAbs : ZMod (modulus k B L)) := natCast_isUnit_of_dvd hd
  have hu' : IsUnit (z : ZMod (modulus k B L)) := by
    obtain he | he := Int.natAbs_eq z
    · rw [he, Int.cast_natCast]
      exact hu
    · rw [he, Int.cast_neg, Int.cast_natCast]
      exact hu.neg
  simpa only [z, Int.cast_sub, Int.cast_natCast] using hu'

theorem primeSteps : PrimeStepsSpec.primeStepsStatement := by
  intro k A B C hB
  obtain ⟨D, hD, hweight⟩ := PrimeWeight.uniformBound k A B C hB
  let U := 4 * multiplier k B * C + 1
  refine ⟨(U : ℝ) * (D + 1), mul_pos (by dsimp [U]; positivity) (by linarith), ?_⟩
  intro H hH
  dsimp only
  intro b hb
  classical
  let L := primeWordLength C H
  let I := wordInterval L
  let S := modulus k B L
  let f := BoxSpec.cyclicExtend S I.integers b
  have hsmall : 2 * I.integers.card < S := twice_wordLength_lt hB
  have hLS : L < S := by
    rw [wordIntegers_card] at hsmall
    omega
  have hinj := interval_cast_inj I hsmall
  have hcast (n : ℕ) (hn : n ∈ initialSegment L) : f (n : ZMod S) = b (n : ℤ) := by
    have hn' := Finset.mem_Icc.mp hn
    have hi : (n : ℤ) ∈ I.integers := by
      rw [wordIntegers, Finset.mem_Ioc]
      exact ⟨by exact_mod_cast (show 0 < n by omega), by exact_mod_cast hn'.2⟩
    simpa only [Int.cast_natCast] using cyclicExtend_apply (f := b) hinj hi
  have hfb (y : ZMod S) : ‖f y‖ ≤ 1 := by
    by_cases hy : ∃ n ∈ I.integers, (n : ZMod S) = y
    · obtain ⟨n, hn, rfl⟩ := hy
      change ‖Box.cyclicExtend S I.integers b (n : ZMod S)‖ ≤ 1
      rw [cyclicExtend_apply hinj hn]
      exact hb n hn
    · change ‖Box.cyclicExtend S I.integers b y‖ ≤ 1
      rw [cyclicExtend_eq_zero b hy, norm_zero]
      norm_num
  have hfirst : IsUnit (-(B 0 : ZMod S)) := by
    apply IsUnit.neg
    apply natCast_isUnit_of_dvd
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (dvd_mul_right (B 0) _) _) _
  let c : Fin (k + 1) → (ZMod S)ˣ :=
    Fin.cases hfirst.unit (fun i => (difference_isUnit (L := L) B i).unit)
  let g : Fin (k + 1) → ZMod S → ℂ := Fin.cases (progressionIndicator S A H) (fun _ => f)
  have hgb : ∀ i z, ‖g i z‖ ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun _ => hfb) i
    intro z
    change ‖progressionIndicator S A H z‖ ≤ 1
    unfold progressionIndicator
    split <;> simp
  have htwo := DistinguishedFactors.twoDistinguishedFactors S (k + 1) (by omega)
    c f (weight S H) g hgb
  let F (xy : ZMod S × ZMod S) : ℂ :=
    f xy.1 * weight S H xy.2 * progressionIndicator S A H (xy.1 + (-(B 0 : ZMod S)) * xy.2) *
      ∏ i : Fin k, f (xy.1 + ((B i.succ : ZMod S) - (B 0 : ZMod S)) * xy.2)
  have hF : (fun xy : ZMod S × ZMod S => f xy.1 * weight S H xy.2 *
      ∏ i, g i (xy.1 + (c i : ZMod S) * xy.2)) = F := by
    funext xy
    rw [Fin.prod_univ_succ]
    simp only [c, g, Fin.cases_zero, Fin.cases_succ, IsUnit.unit_spec, F, mul_assoc]
  rw [hF] at htwo
  rw [word_average_eq hB hH hLS b f hcast, norm_mul, norm_div, Complex.norm_natCast,
    Complex.norm_natCast]
  have hSform : S = 4 * multiplier k B * C * H + 1 := by
    simp [S, L, modulus, primeWordLength, Nat.mul_assoc, Nat.succ_eq_add_one]
  have hSH : S ≤ U * H := by
    rw [hSform]
    dsimp only [U]
    rw [Nat.add_mul, one_mul]
    have := hH.1
    omega
  have hratio : (S : ℝ) / H ≤ U := by
    apply (div_le_iff₀ (by exact_mod_cast (show 0 < H by have := hH.1; omega))).2
    exact_mod_cast hSH
  have hf0 : 0 ≤ CubeSpec.groupGowers (k + 2) f :=
    Real.rpow_nonneg (Box.groupCube_nonneg f (by omega)).2 _
  have hext := PrimeWeight.wordExtensionBound k A B C H hB hH b
  have hint0 : 0 ≤ CubeSpec.intervalGowers (k + 2) I b := hf0.trans hext
  calc
    _ ≤ (U : ℝ) * (CubeSpec.groupGowers (k + 2) f *
        CubeSpec.groupGowers (k + 2) (weight S H)) :=
      mul_le_mul hratio htwo (norm_nonneg _) (by positivity)
    _ ≤ (U : ℝ) * (CubeSpec.intervalGowers (k + 2) I b * D) :=
      mul_le_mul_of_nonneg_left
        (calc
          _ ≤ CubeSpec.groupGowers (k + 2) f * D :=
            mul_le_mul_of_nonneg_left (hweight H hH) hf0
          _ ≤ _ := mul_le_mul_of_nonneg_right hext hD) (by positivity)
    _ ≤ (U : ℝ) * (D + 1) * CubeSpec.intervalGowers (k + 2) I b := by
      rw [mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hint0) (by positivity)

end
end LocalUniformity.PrimeSteps
