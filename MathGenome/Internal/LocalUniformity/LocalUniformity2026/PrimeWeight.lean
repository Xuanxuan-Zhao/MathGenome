import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.PrimeWeight
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.PrimeBand
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.UpperSieve

open scoped BigOperators
open private interval_cast_inj cyclicExtend_apply cyclicExtend_eq_zero from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Box

namespace LocalUniformity.PrimeWeight

open SieveWeightSpec

noncomputable section

abbrev multiplier : PrimeWeightSpec.multiplierType := PrimeWeightSpec.multiplier
abbrev modulus : PrimeWeightSpec.modulusType := PrimeWeightSpec.modulus
abbrev weight : PrimeWeightSpec.weightType := PrimeWeightSpec.weight
abbrev wordInterval : PrimeWeightSpec.wordIntervalType := PrimeWeightSpec.wordInterval

private theorem multiplier_pos {k A C : ℕ} {B : Fin (k + 1) → ℕ}
    (hB : PrimeWordCoefficients A B C) : 0 < multiplier k B := by
  unfold multiplier PrimeWeightSpec.multiplier
  refine Nat.mul_pos (hB.2.2.1 0) (Finset.prod_pos fun i _ => ?_)
  refine Nat.pos_of_ne_zero (fun h => ?_)
  have hsub : ((B i.succ : ℤ) - (B 0 : ℤ)) = 0 := Int.natAbs_eq_zero.mp h
  have h := sub_eq_zero.mp hsub
  have he := hB.2.2.2.1 (by exact_mod_cast h : B i.succ = B 0)
  exact Fin.succ_ne_zero i he

private theorem coefficient_pos {k A C : ℕ} {B : Fin (k + 1) → ℕ}
    (hB : PrimeWordCoefficients A B C) : 0 < C :=
  hB.2.1.trans_le ((Nat.le_add_right _ _).trans hB.2.2.2.2.2)

private theorem wordIntegers (L : ℕ) : (wordInterval L).integers = Finset.Ioc 0 (L : ℤ) := by
  simp [wordInterval, PrimeWeightSpec.wordInterval, ShortInterval.integers]

private theorem wordIntegers_card (L : ℕ) : (wordInterval L).integers.card = L := by
  rw [wordIntegers, Int.card_Ioc, sub_zero, Int.toNat_natCast]

private theorem twice_wordLength_lt {k A C H : ℕ} {B : Fin (k + 1) → ℕ}
    (hB : PrimeWordCoefficients A B C) :
    2 * (wordInterval (primeWordLength C H)).integers.card <
      modulus k B (primeWordLength C H) := by
  rw [wordIntegers_card]
  have hm := multiplier_pos hB
  change 2 * primeWordLength C H < (4 * multiplier k B * primeWordLength C H).succ
  have hh : 2 ≤ 4 * multiplier k B := by omega
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hh)

theorem wordCubeLift : PrimeWeightSpec.wordCubeLiftStatement := by
  intro k A B C H hB _
  dsimp only
  intro x h hx
  exact Box.intervalCube_lift _ (twice_wordLength_lt hB) x h hx

private theorem groupGowers_le {G : Type*} [Fintype G] [AddCommGroup G] {r : ℕ}
    (hr : 0 < r) (f : G → ℂ) {D : ℝ} (hD : 0 ≤ D) (hf : ∀ x, ‖f x‖ ≤ D) :
    CubeSpec.groupGowers r f ≤ D := by
  have hmean : (CubeSpec.groupCubeMean (j := r) (fun _ => f)).re ≤ D ^ (2 ^ r : ℕ) := by
    have hconj (ω : CubeVertex r) (z : ℂ) : ‖CubeSpec.conjugateAt ω z‖ = ‖z‖ := by
      simp [CubeSpec.conjugateAt, conjugate, apply_ite]
    have hcorn (c : G × (Fin r → G)) :
        ‖CubeSpec.cornerProduct (fun _ => f) c.1 c.2‖ ≤ D ^ (2 ^ r : ℕ) := by
      rw [CubeSpec.cornerProduct, norm_prod]
      simp_rw [hconj]
      calc
        _ ≤ ∏ _ω : CubeVertex r, D :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hf _)
        _ = _ := by simp [Fintype.card_finset]
    have habs := Complex.abs_re_le_norm (CubeSpec.groupCubeMean (j := r) (fun _ => f))
    refine (le_abs_self _).trans (habs.trans ?_)
    change ‖𝔼 c : G × (Fin r → G), CubeSpec.cornerProduct (fun _ => f) c.1 c.2‖ ≤ _
    exact (RCLike.norm_expect_le (K := ℂ)).trans
      (Finset.expect_le Finset.univ_nonempty fun c _ => hcorn c)
  unfold CubeSpec.groupGowers
  have hpow :=
    Real.rpow_le_rpow (Box.groupCube_nonneg f hr).2 hmean
      (inv_nonneg.mpr (by positivity : 0 ≤ (2 : ℝ) ^ r))
  rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_pow,
    Real.pow_rpow_inv_natCast hD (by positivity)] at hpow
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hpow

theorem wordExtensionBound : PrimeWeightSpec.wordExtensionBoundStatement := by
  intro k A B C H hB hH
  dsimp only
  intro b
  let L := primeWordLength C H
  let I := wordInterval L
  let S := modulus k B L
  change CubeSpec.groupGowers (k + 2) (BoxSpec.cyclicExtend S I.integers b) ≤
    CubeSpec.intervalGowers (k + 2) I b
  have hL : 0 < L := Nat.mul_pos (coefficient_pos hB) (by have := hH.1; omega)
  have hI : I.integers.Nonempty := by
    rw [← Finset.card_pos, wordIntegers_card]
    exact hL
  have hS : 2 * I.integers.card < S := twice_wordLength_lt hB
  have hone (y : ZMod S) : ‖BoxSpec.cyclicExtend S I.integers (fun _ => 1) y‖ ≤ 1 := by
    classical
    by_cases hy : ∃ n ∈ I.integers, (n : ZMod S) = y
    · obtain ⟨n, hn, rfl⟩ := hy
      have hinj : Set.InjOn (fun n : ℤ => (n : ZMod S)) I.integers := by
        exact interval_cast_inj I hS
      change ‖Box.cyclicExtend S I.integers (fun _ => 1) (n : ZMod S)‖ ≤ 1
      rw [cyclicExtend_apply hinj hn]
      simp
    · change ‖Box.cyclicExtend S I.integers (fun _ => 1) y‖ ≤ 1
      rw [cyclicExtend_eq_zero (fun _ => 1) hy]
      simp
  have hr : 0 < k + 2 := by omega
  rw [Box.intervalGowers_cyclicExtend I b hr hI hS]
  have hnon : 0 ≤ CubeSpec.intervalGowers (k + 2) I b :=
    Real.rpow_nonneg (Box.intervalCube_nonneg I b hr).2 _
  exact mul_le_of_le_one_left hnon (groupGowers_le hr _ zero_le_one hone)

private def cubeRows (r : ℕ) :
    Rows (Fintype.card (CubeVertex r)) (r + 1) :=
  fun i => Fin.cases 1 (fun j => if j ∈ (Fintype.equivFin (CubeVertex r)).symm i then 1 else 0)

private theorem cubeRows_hypotheses (r : ℕ) : RowHypotheses (cubeRows r) := by
  constructor
  · intro i
    exact ⟨0, by simp [cubeRows]⟩
  · intro i j hij
    have hne : (Fintype.equivFin (CubeVertex r)).symm i ≠
        (Fintype.equivFin (CubeVertex r)).symm j :=
      fun h => hij ((Fintype.equivFin (CubeVertex r)).symm.injective h)
    have hdiff : ∃ l : Fin r,
        ¬ (l ∈ (Fintype.equivFin (CubeVertex r)).symm i ↔
          l ∈ (Fintype.equivFin (CubeVertex r)).symm j) := by
      by_contra! h
      exact hne (Finset.ext h)
    obtain ⟨l, hl⟩ := hdiff
    refine ⟨0, l.succ, ?_⟩
    simp only [cubeRows, Fin.cases_zero, Fin.cases_succ, one_mul, mul_one]
    split_ifs <;> simp_all

private def boxCubeEquiv (S r : ℕ) [NeZero S] :
    (Fin (r + 1) → Fin S) ≃ ZMod S × (Fin r → ZMod S) :=
  (Fin.consEquiv (fun _ : Fin (r + 1) => Fin S)).symm.trans
    ((ZMod.finEquiv S).toEquiv.prodCongr (Equiv.piCongrRight fun _ => (ZMod.finEquiv S).toEquiv))

private theorem boxCubeEquiv_coords {S r : ℕ} [NeZero S]
    (z : Fin (r + 1) → Fin S) :
    boxCubeEquiv S r z = ((↑(z 0).val : ZMod S), fun i => ((z i.succ).val : ZMod S)) := by
  cases S with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ S =>
    simp only [boxCubeEquiv, Equiv.trans_apply, Equiv.prodCongr_apply]
    apply Prod.ext
    · exact (Fin.ext (ZMod.val_natCast_of_lt (z 0).isLt)).symm
    · funext i
      exact (Fin.ext (ZMod.val_natCast_of_lt (z i.succ).isLt)).symm

private theorem cubeWrap {S r : ℕ} [NeZero S] (z : Fin (r + 1) → Fin S) :
    ∃ t : Fin (Fintype.card (CubeVertex r)) → Fin (r + 1),
      ∀ i,
        affineValue (cubeRows r) (fun i => -((t i).val : ℤ) * (S : ℤ))
          (fun j => (z j).val) i =
        (CubeSpec.position (boxCubeEquiv S r z).1 (boxCubeEquiv S r z).2
          ((Fintype.equivFin (CubeVertex r)).symm i)).val := by
  let e := (Fintype.equivFin (CubeVertex r)).symm
  let a (i : Fin (Fintype.card (CubeVertex r))) := (z 0).val + ∑ j ∈ e i, (z j.succ).val
  have ha (i) : a i < (r + 1) * S := by
    have hs : (∑ j ∈ e i, (z j.succ).val) ≤ (e i).card * S := by
      simpa [nsmul_eq_mul] using (e i).sum_le_card_nsmul (fun j => (z j.succ).val) S
        (fun j _ => (z j.succ).isLt.le)
    have hcard : (e i).card ≤ r := card_finset_fin_le _
    rw [Nat.add_mul, one_mul]
    exact Nat.add_lt_add_of_lt_of_le (z 0).isLt (hs.trans (Nat.mul_le_mul_right S hcard))
      |>.trans_le (Nat.add_comm S (r * S)).le
  let t (i : Fin (Fintype.card (CubeVertex r))) : Fin (r + 1) :=
    ⟨a i / S, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero (NeZero.ne S))).mpr (ha i)⟩
  refine ⟨t, fun i => ?_⟩
  have hpos :
      CubeSpec.position (boxCubeEquiv S r z).1 (boxCubeEquiv S r z).2 (e i) =
        (a i : ZMod S) := by
    simp [a, CubeSpec.position, boxCubeEquiv_coords, Nat.cast_add, Nat.cast_sum]
  rw [show (Fintype.equivFin (CubeVertex r)).symm i = e i from rfl, hpos, ZMod.val_natCast]
  have hlin : (∑ j : Fin (r + 1), cubeRows r i j * ((z j).val : ℤ)) = (a i : ℤ) := by
    rw [Fin.sum_univ_succ]
    simp only [cubeRows, Fin.cases_zero, Fin.cases_succ, one_mul, ite_mul, zero_mul]
    change (z 0).val + (∑ j : Fin r, if j ∈ e i then ((z j.succ).val : ℤ) else 0) = _
    rw [← Finset.sum_filter]
    simp [a, Nat.cast_sum]
  unfold affineValue
  rw [hlin]
  have hdiv : ((a i % S : ℕ) : ℤ) + (S : ℤ) * ((a i / S : ℕ) : ℤ) = (a i : ℤ) := by
    exact_mod_cast Nat.mod_add_div (a i) S
  push_cast at hdiv
  dsimp [t]
  linear_combination -hdiv

private def primeCubeProportion (r S H : ℕ) [NeZero S] : ℝ := by
  classical
  exact 𝔼 c : ZMod S × (Fin r → ZMod S),
    if ∀ ω : CubeVertex r, (CubeSpec.position c.1 c.2 ω).val ∈ primeBand H then 1 else 0

private theorem primeCubeProportion_le (r : ℕ) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ (S H : ℕ) [NeZero S], 2 ≤ S →
      ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊ ≤ H →
      primeCubeProportion r S H ≤ E / (Real.log (S : ℝ)) ^ Fintype.card (CubeVertex r) := by
  classical
  let m := Fintype.card (CubeVertex r)
  let T := Fin m → Fin (r + 1)
  let τ (t : T) (S : ℕ) (i : Fin m) : ℤ := -((t i).val : ℤ) * (S : ℤ)
  obtain ⟨q₀, E, _, hE, hsieve⟩ := UpperSieve.avoidingLinearCongruences
    m (r + 1) (cubeRows r) (cubeRows_hypotheses r)
  refine ⟨(Fintype.card T : ℝ) * E, by positivity, ?_⟩
  intro S H _ hS hcut
  let R : ℕ := ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊
  let sift (t : T) (z : Fin (r + 1) → Fin S) : ℝ :=
    if ∀ q ∈ sievePrimes q₀ R, ∀ i, ¬ (q : ℤ) ∣
      affineValue (cubeRows r) (τ t S) (fun j => (z j).val) i then 1 else 0
  have hterm (z : Fin (r + 1) → Fin S) :
      (if ∀ ω : CubeVertex r,
        (CubeSpec.position (boxCubeEquiv S r z).1 (boxCubeEquiv S r z).2 ω).val ∈ primeBand H
        then (1 : ℝ) else 0) ≤ ∑ t : T, sift t z := by
    split_ifs with hall
    · obtain ⟨t, ht⟩ := cubeWrap z
      have ht1 : sift t z = 1 := by
        dsimp [sift]
        apply ite_eq_left
        intro q hq i hdiv
        have hq' := Finset.mem_filter.mp hq
        have hqR := (Finset.mem_Ioc.mp hq'.1).2
        have hdiv' : (q : ℤ) ∣ affineValue (cubeRows r)
            (fun i => -((t i).val : ℤ) * (S : ℤ)) (fun j => (z j).val) i := hdiv
        rw [ht i] at hdiv'
        have hp := (PrimeBand.mem_primes H _).mp (hall ((Fintype.equivFin (CubeVertex r)).symm i))
        have hd := Int.natCast_dvd_natCast.mp hdiv'
        exact ((Nat.prime_dvd_prime_iff_eq hq'.2 hp.1).mp hd).not_lt
          (lt_of_le_of_lt (hqR.trans hcut) hp.2.1)
      rw [← ht1]
      exact Finset.single_le_sum (f := fun t => sift t z)
        (fun t _ => by dsimp [sift]; split_ifs <;> norm_num) (Finset.mem_univ t)
    · exact Finset.sum_nonneg fun t _ => by dsimp [sift]; split_ifs <;> norm_num
  unfold primeCubeProportion
  rw [← Fintype.expect_equiv (boxCubeEquiv S r) _ _ (fun _ => rfl)]
  calc
    _ ≤ 𝔼 z : Fin (r + 1) → Fin S, ∑ t : T, sift t z :=
      Finset.expect_le_expect fun z _ => hterm z
    _ = ∑ t : T, 𝔼 z : Fin (r + 1) → Fin S, sift t z := by
      simp only [Finset.expect, Finset.smul_sum]
      exact Finset.sum_comm
    _ ≤ ∑ _t : T, E / (Real.log (S : ℝ)) ^ m :=
      Finset.sum_le_sum fun t _ => hsieve (τ t S) S hS
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
      rfl

private theorem weight_mean {r S H : ℕ} [NeZero S] :
    (CubeSpec.groupCubeMean (j := r) (fun _ => weight S H)).re =
      ((S : ℝ) / (primeBandCount H : ℝ)) ^ Fintype.card (CubeVertex r) *
        primeCubeProportion r S H := by
  classical
  let a : ℝ := (S : ℝ) / (primeBandCount H : ℝ)
  let p (c : ZMod S × (Fin r → ZMod S)) : ℝ :=
    if ∀ ω : CubeVertex r, (CubeSpec.position c.1 c.2 ω).val ∈ primeBand H then 1 else 0
  have hw (y : ZMod S) :
      weight S H y = if y.val ∈ primeBand H then (a : ℂ) else 0 := by
    simp [weight, PrimeWeightSpec.weight, a]
  have hc (c : ZMod S × (Fin r → ZMod S)) :
      CubeSpec.cornerProduct (fun _ => weight S H) c.1 c.2 =
        ((a ^ Fintype.card (CubeVertex r) * p c : ℝ) : ℂ) := by
    by_cases hp : ∀ ω : CubeVertex r, (CubeSpec.position c.1 c.2 ω).val ∈ primeBand H
    · have hstar : star (a : ℂ) = (a : ℂ) := Complex.conj_ofReal a
      simp only [p, ite_eq_left hp, mul_one, CubeSpec.cornerProduct, hw, ite_eq_left (hp _),
        CubeSpec.conjugateAt, conjugate, hstar, ite_self,
        Finset.prod_const, Finset.card_univ, Complex.ofReal_pow]
    · push Not at hp
      obtain ⟨ω, hω⟩ := hp
      rw [show p c = 0 from ite_eq_right (fun h => hω (h ω)), mul_zero, Complex.ofReal_zero]
      apply Finset.prod_eq_zero (Finset.mem_univ ω)
      simp [hw, hω, CubeSpec.conjugateAt, conjugate]
  change (𝔼 c : ZMod S × (Fin r → ZMod S),
    CubeSpec.cornerProduct (fun _ => weight S H) c.1 c.2).re =
      a ^ Fintype.card (CubeVertex r) * (𝔼 c, p c)
  simp_rw [hc]
  rw [Finset.mul_expect]
  rw [← show ((𝔼 c, a ^ Fintype.card (CubeVertex r) * p c : ℝ) : ℂ) =
    𝔼 c, ((a ^ Fintype.card (CubeVertex r) * p c : ℝ) : ℂ) by
      simp only [Fintype.expect_eq_sum_div_card, Complex.ofReal_div, Complex.ofReal_sum,
        Complex.ofReal_natCast]]
  simp only [Complex.ofReal_re]

private theorem primeBandCount_pos {H : ℕ} (hH : PrimeBandAdmissible H) :
    (0 : ℝ) < primeBandCount H := by
  have hH' : (1 : ℝ) < H := by exact_mod_cast (by have := hH.1; omega : 1 < H)
  have hl := Real.log_pos hH'
  exact (div_pos (mul_pos (Real.log_pos (by norm_num)) (by linarith)) (by positivity)).trans_le hH.2

private theorem weight_norm_le_modulus {S H : ℕ} (hH : PrimeBandAdmissible H)
    (y : ZMod S) : ‖weight S H y‖ ≤ (S : ℝ) := by
  have hc : (1 : ℝ) ≤ primeBandCount H := by
    have hc' : (0 : ℕ) < primeBandCount H := by exact_mod_cast primeBandCount_pos hH
    exact_mod_cast hc'
  unfold weight PrimeWeightSpec.weight
  split_ifs
  · rw [norm_div, Complex.norm_natCast, Complex.norm_natCast]
    simpa using div_le_div_of_nonneg_left (Nat.cast_nonneg S : (0 : ℝ) ≤ S)
      zero_lt_one hc
  · simp

private theorem weight_ratio_le {S H U : ℕ} (hH : PrimeBandAdmissible H)
    (hHS : H ≤ S) (hSU : S ≤ U * H) :
    (S : ℝ) / (primeBandCount H : ℝ) ≤ (2 * (U : ℝ) / Real.log 2) * Real.log (S : ℝ) := by
  have hH' : (1 : ℝ) < H := by exact_mod_cast (by have := hH.1; omega : 1 < H)
  have hH0 : (0 : ℝ) < H := by linarith
  have hlog := Real.log_pos hH'
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSU' : (S : ℝ) ≤ (U : ℝ) * H := by exact_mod_cast hSU
  have hl : Real.log (H : ℝ) ≤ Real.log (S : ℝ) := Real.log_le_log hH0 (by exact_mod_cast hHS)
  have hden : 0 < Real.log 2 * (H : ℝ) / (2 * Real.log (H : ℝ)) := by positivity
  calc
    _ ≤ ((U : ℝ) * H) / (primeBandCount H : ℝ) :=
      div_le_div_of_nonneg_right hSU' (primeBandCount_pos hH).le
    _ ≤ ((U : ℝ) * H) / (Real.log 2 * H / (2 * Real.log (H : ℝ))) :=
      div_le_div_of_nonneg_left (by positivity) hden hH.2
    _ = (2 * (U : ℝ) / Real.log 2) * Real.log (H : ℝ) := by
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (by positivity)

private theorem cutoff_le {S H U : ℕ} (hS : 1 ≤ S) (hH : 1 ≤ H)
    (hSU : S ≤ U * H) (hUH : U ≤ H) :
    ⌊(S : ℝ) ^ (1 / 12 : ℝ)⌋₊ ≤ H := by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hsquare : (S : ℝ) ≤ (H : ℝ) ^ 2 := by
    rw [sq]
    exact_mod_cast hSU.trans (Nat.mul_le_mul_right H hUH)
  have hpow : (S : ℝ) ≤ (H : ℝ) ^ (12 : ℝ) :=
    hsquare.trans (by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hH' (by norm_num))
  have hroot := Real.rpow_le_rpow (by positivity : (0 : ℝ) ≤ S) hpow
    (by norm_num : (0 : ℝ) ≤ 1 / 12)
  rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ H)] at hroot
  norm_num at hroot
  exact Nat.floor_le_of_le hroot

theorem uniformBound : PrimeWeightSpec.uniformBoundStatement := by
  intro k A B C hB
  let r := k + 2
  let m := Fintype.card (CubeVertex r)
  let U := 4 * multiplier k B * C + 1
  let Q : ℝ := 2 * (U : ℝ) / Real.log 2
  obtain ⟨E, hE, hcount⟩ := primeCubeProportion_le r
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨max ((U : ℝ) ^ 2) ((Q ^ m * E) ^ ((m : ℝ)⁻¹)),
    le_max_of_le_left (sq_nonneg _), ?_⟩
  intro H hH
  dsimp only
  let S := modulus k B (primeWordLength C H)
  change CubeSpec.groupGowers r (weight S H) ≤ _
  have hH1 : 1 ≤ H := by have := hH.1; omega
  have hSform : S = (U - 1) * H + 1 := by
    simp [S, U, PrimeWeightSpec.modulus, primeWordLength, Nat.mul_assoc, Nat.succ_eq_add_one]
  have hSupper : S ≤ U * H := by
    rw [hSform, Nat.sub_mul, one_mul]
    dsimp [U]
    rw [Nat.add_mul, one_mul, Nat.add_sub_cancel]
    omega
  have hHS : H ≤ S := by
    have hp : 0 < 4 * multiplier k B * C :=
      Nat.mul_pos (Nat.mul_pos (by decide) (multiplier_pos hB)) (coefficient_pos hB)
    rw [hSform]
    apply Nat.le_add_right_of_le
    simpa [U] using Nat.mul_le_mul_right H (Nat.succ_le_of_lt hp)
  have hS2 : 2 ≤ S := hH.1.trans hHS
  by_cases hlarge : U ≤ H
  · have hlogS : 0 < Real.log (S : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < S))
    have hR := cutoff_le (by omega : 1 ≤ S) hH1 hSupper hlarge
    have ha : 0 ≤ (S : ℝ) / (primeBandCount H : ℝ) := by positivity
    have hr := weight_ratio_le hH hHS hSupper
    have hP : primeCubeProportion r S H ≤ E / (Real.log (S : ℝ)) ^ m :=
      hcount S H hS2 hR
    have hp : (CubeSpec.groupCubeMean (j := r) (fun _ => weight S H)).re ≤ Q ^ m * E := by
      rw [weight_mean]
      calc
        _ ≤ ((S : ℝ) / (primeBandCount H : ℝ)) ^ m *
            (E / Real.log (S : ℝ) ^ m) := mul_le_mul_of_nonneg_left hP (pow_nonneg ha _)
        _ ≤ (Q * Real.log (S : ℝ)) ^ m * (E / Real.log (S : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hr _) (by positivity)
        _ = _ := by rw [mul_pow]; field_simp
    have hm : (m : ℝ) = 2 ^ r := by simp [m, Fintype.card_finset]
    apply le_max_of_le_right
    unfold CubeSpec.groupGowers
    rw [← hm]
    exact Real.rpow_le_rpow (Box.groupCube_nonneg _ (by dsimp [r]; omega)).2 hp (by positivity)
  · have hsmall : (S : ℝ) ≤ (U : ℝ) ^ 2 := by
      rw [sq]
      exact_mod_cast hSupper.trans (Nat.mul_le_mul_left U (by omega : H ≤ U))
    exact le_max_of_le_left
      ((groupGowers_le (by dsimp [r]; omega) _ (by positivity) (weight_norm_le_modulus hH)).trans hsmall)

end
end LocalUniformity.PrimeWeight
