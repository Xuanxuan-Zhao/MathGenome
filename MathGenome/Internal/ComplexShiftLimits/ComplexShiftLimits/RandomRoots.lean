import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.RandomRoots
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.ExceptionalPairs
import MathGenome.Internal.ComplexShiftLimits.ComplexShiftLimits.NoiseSymmetry
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.PSeries

open Filter MeasureTheory
open scoped Topology BigOperators ComplexConjugate ENNReal

namespace ComplexShiftLimits.RandomRoots

open RandomRootsSpec ExceptionalPairsSpec
open ShiftLimits (torusLaw_eq_product_iff_moments)
open ShiftLimits.ProcessSpec (circleHaar)

noncomputable section

local instance (d : Model) : IsProbabilityMeasure (law d) := by unfold law; infer_instance

private def shiftedNat (n : ℕ) (h : ℤ) : ℕ := ((n : ℤ) + h).toNat

private def monomial {H : Finset ℤ} (a : H → ℤ) (n : ℕ) (x : ℕ → Circle) : ℂ :=
  ∏ h : H, ((ShiftSpec.ofPrimeValues x) (shiftedNat n h.val) : ℂ) ^ a h

private def exponentSum {H : Finset ℤ} (a : H → ℤ) (n m p : ℕ) : ℤ :=
  ∑ h : H, a h * (((shiftedNat n h.val).factorization p : ℤ) -
    ((shiftedNat m h.val).factorization p : ℤ))

private def pairPrimes (H : Finset ℤ) (n m : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun h : H =>
    (shiftedNat n h.val).primeFactors ∪ (shiftedNat m h.val).primeFactors

private theorem phase_product (x : ℕ → Circle) (k : ℕ) (P : Finset ℕ)
    (hP : k.primeFactors ⊆ P) :
    ((ShiftSpec.ofPrimeValues x) k : ℂ) = ∏ p ∈ P, (x p : ℂ) ^ k.factorization p := by
  change (↑(k.factorization.prod fun p v => x p ^ v) : ℂ) = _
  unfold Finsupp.prod
  change Circle.coeHom (∏ p ∈ k.factorization.support, x p ^ k.factorization p) = _
  rw [map_prod, Nat.support_factorization]
  change (∏ p ∈ k.primeFactors, ((x p ^ k.factorization p : Circle) : ℂ)) = _
  simp only [Circle.coe_pow]
  apply Finset.prod_subset hP
  intro p _ hp
  rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
  rw [hp, pow_zero]

private theorem pair_monomial {H : Finset ℤ} (a : H → ℤ) (n m : ℕ) (x : ℕ → Circle) :
    monomial a n x * conj (monomial a m x) =
      ShiftLimits.MomentsSpec.circleMonomial (pairPrimes H n m) (exponentSum a n m) x := by
  classical
  let P := pairPrimes H n m
  have hn (h : H) : (shiftedNat n h.val).primeFactors ⊆ P :=
    fun p hp => Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, Finset.mem_union_left _ hp⟩
  have hm (h : H) : (shiftedNat m h.val).primeFactors ⊆ P :=
    fun p hp => Finset.mem_biUnion.mpr ⟨h, Finset.mem_univ _, Finset.mem_union_right _ hp⟩
  unfold monomial ShiftLimits.MomentsSpec.circleMonomial
  have hx (p : ℕ) : conj (x p : ℂ) = (x p : ℂ)⁻¹ :=
    (Circle.coe_inv_eq_conj (x p)).symm.trans (Circle.coe_inv (x p))
  simp only [fun h : H => phase_product x _ P (hn h), fun h : H => phase_product x _ P (hm h),
    ← Finset.prod_zpow, map_prod, map_zpow₀, map_pow, hx]
  rw [Finset.prod_comm (t := P), Finset.prod_comm (t := P), ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Finset.prod_mul_distrib]
  unfold exponentSum
  have hnz : (x p : ℂ) ≠ 0 := by simp
  have hsum (S : Finset H) (b : H → ℤ) :
      (x p : ℂ) ^ (∑ h ∈ S, b h) = ∏ h ∈ S, (x p : ℂ) ^ b h := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hnz, ih]
  rw [hsum]
  apply Finset.prod_congr rfl
  intro h _
  rw [mul_sub, zpow_sub₀ hnz, mul_comm (a h) ((shiftedNat n h.val).factorization p : ℤ),
    mul_comm (a h) ((shiftedNat m h.val).factorization p : ℤ)]
  simp only [zpow_mul, zpow_natCast, inv_pow, inv_zpow, div_eq_mul_inv]

private theorem haarMoment {k : ℤ} (hk : k ≠ 0) :
    (∫ z : Circle, (z : ℂ) ^ k ∂(circleHaar : Measure Circle)) = 0 := by
  let c := Circle.exp (Real.pi / (k : ℝ))
  have hc : c ^ k ≠ 1 := by
    dsimp [c]
    rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hk)]
    exact Circle.exp_pi_ne_one
  have hc' : (c : ℂ) ^ k ≠ 1 := by
    intro he
    exact hc (Circle.coe_eq_one.mp ((Circle.coe_zpow c k).trans he))
  let μ := (circleHaar : Measure Circle)
  let : μ.IsMulLeftInvariant := by change (Measure.haarMeasure _).IsMulLeftInvariant; infer_instance
  have h := integral_mul_left_eq_self (μ := μ) (fun z : Circle => (z : ℂ) ^ k) c
  simp only [Circle.coe_mul, mul_zpow, integral_const_mul] at h
  by_contra hz
  exact hc' ((mul_eq_right₀ hz).mp h)

private theorem primeMoment {d : Model} {p : ℕ} (hp : p.Prime) {k : ℤ}
    (hk : Exceptional d k) : (∫ z : Circle, (z : ℂ) ^ k ∂primeLaw d p) = 0 := by
  rw [primeLaw.eq_def, ite_eq_left hp]
  cases d with
  | none => exact haarMoment hk
  | some rf =>
    obtain ⟨r, F⟩ := rf
    exact (NoiseSymmetry.rootKernel_moment r (F p) k).trans (ite_eq_right hk)

private theorem pairIntegral_zero {d : Model} {H : Finset ℤ} {a : H → ℤ} {n m p : ℕ}
    (hp : p.Prime) (he : Exceptional d (exponentSum a n m p)) :
    (∫ x, monomial a n x * conj (monomial a m x) ∂law d) = 0 := by
  classical
  have hp' : p ∈ pairPrimes H n m := by
    by_contra h
    have hz (j : H) : (shiftedNat n j.val).factorization p = 0 ∧
        (shiftedNat m j.val).factorization p = 0 := by
      have hn : p ∉ (shiftedNat n j.val).primeFactors ∪ (shiftedNat m j.val).primeFactors :=
        fun hj => h (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
      simpa only [Finset.mem_union, not_or, ← Nat.support_factorization,
        Finsupp.notMem_support_iff] using hn
    have hz' : exponentSum a n m p = 0 := by simp [exponentSum, hz]
    rw [hz'] at he
    cases d with
    | none => exact he rfl
    | some rf => exact he (dvd_zero _)
  let μ : ProbabilityMeasure (ℕ → Circle) := ⟨law d, inferInstance⟩
  let ν (i : ℕ) : ProbabilityMeasure Circle := ⟨primeLaw d i, inferInstance⟩
  have hm := (torusLaw_eq_product_iff_moments μ ν).mp rfl
    (pairPrimes H n m) (exponentSum a n m)
  rw [integral_congr_ae (Filter.Eventually.of_forall (pair_monomial a n m))]
  change (∫ x, ShiftLimits.MomentsSpec.circleMonomial _ _ x ∂law d) = 0
  exact hm.trans (Finset.prod_eq_zero hp' (primeMoment hp he))


private theorem outside_product {H : Finset ℤ} (h₀ : H) {n m p : ℕ}
    (_hp : p.Prime) (hpL : ¬ p ∣ exceptionalProduct H h₀.val n)
    (hm : ∀ h ∈ H, 0 < (m : ℤ) + h) (a : H → ℤ) (hdiv : p ∣ shiftedNat m h₀.val) :
    exponentSum a n m p = -(a h₀ * ((shiftedNat m h₀.val).factorization p : ℤ)) := by
  classical
  have hn (h : H) : (shiftedNat n h.val).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    exact hpL (dvd_mul_of_dvd_left (hd.trans (Finset.dvd_prod_of_mem _ h.property)) _)
  have hz (h : H) (hh : h ≠ h₀) : (shiftedNat m h.val).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have hcast (j : H) : (shiftedNat m j.val : ℤ) = m + j.val :=
      Int.toNat_of_nonneg (hm _ j.property).le
    have hd₁ := Int.natCast_dvd_natCast.mpr hd
    have hd₀ := Int.natCast_dvd_natCast.mpr hdiv
    rw [hcast h] at hd₁
    rw [hcast h₀] at hd₀
    have hdif := dvd_sub hd₁ hd₀
    have heq : (m : ℤ) + h.val - (m + h₀.val) = h.val - h₀.val := by ring
    rw [heq] at hdif
    have hdif' : p ∣ (h.val - h₀.val).natAbs :=
      Int.natAbs_dvd_natAbs.mpr hdif
    have hj : h.val ∈ H.erase h₀.val :=
      Finset.mem_erase.mpr ⟨fun he => hh (Subtype.ext he), h.property⟩
    have hprod := Finset.dvd_prod_of_mem (fun j : ℤ => (j - h₀.val).natAbs) hj
    exact hpL (dvd_mul_of_dvd_right (hdif'.trans hprod) _)
  rw [exponentSum, ← Finset.sum_erase_add _ _ (Finset.mem_univ h₀)]
  have he : ∑ h ∈ Finset.univ.erase h₀, a h *
      (↑((shiftedNat n h.val).factorization p) - ↑((shiftedNat m h.val).factorization p)) = 0 := by
    apply Finset.sum_eq_zero
    intro h hh
    simp [hn h, hz h (Finset.mem_erase.mp hh).1]
  rw [he]
  simp [hn, mul_neg]

private theorem finiteOrder {r : ℕ+} {k : ℤ} (hk : ¬ ((r : ℕ) : ℤ) ∣ k) :
    ∃ s : ℕ, 2 ≤ s ∧ ∀ v : ℕ, ((r : ℕ) : ℤ) ∣ -(k * (v : ℤ)) → s ∣ v := by
  let x : ZMod (r : ℕ) := k
  have hx : x ≠ 0 := fun h => hk ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  let s := addOrderOf x
  have hsd : s ∣ (r : ℕ) := by
    apply addOrderOf_dvd_of_nsmul_eq_zero
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  refine ⟨s, ?_, ?_⟩
  · have hs : s ≠ 1 := fun he => hx (AddMonoid.addOrderOf_eq_one_iff.mp he)
    have hpos : 0 < s := Nat.pos_of_dvd_of_pos hsd r.pos
    omega
  · intro v hv
    apply addOrderOf_dvd_of_nsmul_eq_zero
    have hh : ((-(k * (v : ℤ)) : ℤ) : ZMod (r : ℕ)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hv
    simpa [x, nsmul_eq_mul, mul_comm] using hh

private def survives {H : Finset ℤ} (d : Model) (a : H → ℤ) (n m : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ¬ Exceptional d (exponentSum a n m p)

private def survivingPoints (d : Model) {H : Finset ℤ} (a : H → ℤ) (N n : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Icc 1 N).filter fun m => (∀ h ∈ H, 0 < (m : ℤ) + h) ∧ survives d a n m

private theorem surviving_count {d : Model} {H : Finset ℤ} {a : H → ℤ} (h₀ : H)
    (he : Exceptional d (a h₀)) (ε : ℝ) (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (N n : ℕ), 1 ≤ n → n ≤ N → (∀ h ∈ H, 0 < (n : ℤ) + h) →
      ((survivingPoints d a N n).card : ℝ) ≤
        C * (N : ℝ) ^ (1 / 2 + ε) := by
  classical
  cases d with
  | none =>
    obtain ⟨C, hC, hB⟩ := exceptionalPairsZeroBound H h₀.val h₀.property ε hε
    refine ⟨C, hC, fun N n hn hnN hpos => le_trans ?_ (hB N n hn hnN hpos)⟩
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmN, hmpos, hms⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmN, hmpos, fun p hp hpL => ?_⟩
    by_cases hd : p ∣ shiftedNat m h₀.val
    · have hh := not_not.mp (hms p hp)
      change exponentSum a n m p = 0 at hh
      rw [outside_product h₀ hp hpL hmpos a hd, neg_eq_zero, mul_eq_zero] at hh
      exact_mod_cast hh.resolve_left he
    · exact Nat.factorization_eq_zero_of_not_dvd hd
  | some rf =>
    obtain ⟨r, F⟩ := rf
    obtain ⟨s, hs, horder⟩ := finiteOrder he
    obtain ⟨C, hC, hB⟩ := exceptionalPairsBound H h₀.val h₀.property s hs ε hε
    refine ⟨C, hC, fun N n hn hnN hpos => le_trans ?_ (hB N n hn hnN hpos)⟩
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro m hm
    obtain ⟨hmN, hmpos, hms⟩ := Finset.mem_filter.mp hm
    refine Finset.mem_filter.mpr ⟨hmN, hmpos, fun p hp hpL => ?_⟩
    by_cases hd : p ∣ shiftedNat m h₀.val
    · have hh := not_not.mp (hms p hp)
      change ((r : ℕ) : ℤ) ∣ exponentSum a n m p at hh
      rw [outside_product h₀ hp hpL hmpos a hd] at hh
      exact horder _ hh
    · change s ∣ (shiftedNat m h₀.val).factorization p
      rw [Nat.factorization_eq_zero_of_not_dvd hd]
      exact dvd_zero _

private theorem continuous_phase (k : ℕ) :
    Continuous fun x : ℕ → Circle => ((ShiftSpec.ofPrimeValues x) k : ℂ) := by
  simp_rw [fun x : ℕ → Circle => phase_product x k k.primeFactors (Finset.Subset.refl _)]
  exact continuous_finsetProd _ fun i _ => (continuous_subtype_val.comp (continuous_apply i)).pow _

private theorem continuous_monomial {H : Finset ℤ} (a : H → ℤ) (n : ℕ) :
    Continuous (monomial a n) :=
  continuous_finsetProd _ fun h _ => (continuous_phase (shiftedNat n h.val)).zpow₀ (a h)
    (fun x => Or.inl (by simp))

@[simp] private theorem norm_monomial {H : Finset ℤ} (a : H → ℤ) (n : ℕ) (x : ℕ → Circle) :
    ‖monomial a n x‖ = 1 := by simp [monomial, norm_prod, norm_zpow]

private def good (H : Finset ℤ) (n : ℕ) : Prop :=
  ∀ h ∈ H, 0 < (n : ℤ) + h

private theorem bad_count (H : Finset ℤ) (N : ℕ) [DecidablePred (good H)] :
    ((Finset.Icc 1 N).filter (fun n => ¬ good H n)).card ≤ H.sup (fun h => (-h).toNat) := by
  classical
  let D := H.sup fun h => (-h).toNat
  have hb : ((Finset.Icc 1 N).filter (fun n => ¬ good H n)) ⊆ Finset.Icc 1 D := by
    intro n hn
    obtain ⟨hN, hh⟩ := Finset.mem_filter.mp hn
    change ¬ ∀ h ∈ H, 0 < (n : ℤ) + h at hh
    push Not at hh
    obtain ⟨h, hH, hn⟩ := hh
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hN).1,
      (show n ≤ (-h).toNat by omega).trans (Finset.le_sup (f := fun h : ℤ => (-h).toNat) hH)⟩
  simpa [Nat.card_Icc] using Finset.card_le_card hb

private theorem norm_pair_sum {d : Model} {H : Finset ℤ} (a : H → ℤ)
    (h₀ : H) (he : Exceptional d (a h₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ (N : ℕ), 0 < N → ∀ w : ℕ → ℂ, (∀ n, ‖w n‖ ≤ 1) →
      let b (n : ℕ) (x : ℕ → Circle) := w n * monomial a n x
      (∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 N,
        ‖∫ x, b n x * conj (b m x) ∂law d‖) ≤ C * (N : ℝ) ^ (3 / 2 + ε) := by
  classical
  let D := H.sup fun h => (-h).toNat
  obtain ⟨C, hC, hcount⟩ := surviving_count h₀ he ε hε
  refine ⟨C + 2 * D, by positivity, ?_⟩
  intro N hN w hw b
  let I := Finset.Icc 1 N
  let P := I.filter (good H)
  let B := I.filter fun n => ¬ good H n
  let K n m := ‖∫ x, b n x * conj (b m x) ∂law d‖
  change ∑ n ∈ I, ∑ m ∈ I, K n m ≤ _
  have hK n m : K n m ≤ 1 := by
    have h : ∀ᵐ x ∂law d, ‖b n x * conj (b m x)‖ ≤ 1 :=
      Filter.Eventually.of_forall fun x => by
        simp only [b, norm_mul, norm_monomial, mul_one, Complex.norm_conj]
        exact (mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)).trans (by simpa using hw m)
    simpa [K] using norm_integral_le_of_norm_le_const h
  have hzero n m (h : ¬ survives d a n m) : K n m = 0 := by
    unfold survives at h
    push Not at h
    obtain ⟨p, hp, he'⟩ := h
    have hexp : (fun x => b n x * conj (b m x)) =
        (fun x => (w n * conj (w m)) * (monomial a n x * conj (monomial a m x))) := by
      funext x
      simp only [b, map_mul]
      ring
    simp [K, hexp, integral_const_mul, pairIntegral_zero hp he']
  have hcardI : I.card = N := by simp [I, Nat.card_Icc]
  have hcardB : (B.card : ℝ) ≤ D := Nat.cast_le.mpr (bad_count H N)
  have hsum n : ∑ m ∈ I, K n m ≤ (N : ℝ) := by
    simpa [hcardI] using (Finset.sum_le_sum fun m (_ : m ∈ I) => hK n m)
  have hsumP n (hn : n ∈ P) :
      ∑ m ∈ I, K n m ≤ C * (N : ℝ) ^ (1 / 2 + ε) + D := by
    obtain ⟨hnI, hnG⟩ := Finset.mem_filter.mp hn
    rw [← Finset.sum_filter_add_sum_filter_not I (good H) (K n)]
    apply add_le_add
    · let S := P.filter (survives d a n)
      have hfilter : ∑ m ∈ P, K n m = ∑ m ∈ S, K n m := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro m hm hnot
        exact hzero n m fun hs => hnot (Finset.mem_filter.mpr ⟨hm, hs⟩)
      have hsubset : S ⊆ survivingPoints d a N n := by
        intro m hm
        obtain ⟨hmP, hmS⟩ := Finset.mem_filter.mp hm
        obtain ⟨hmI, hmG⟩ := Finset.mem_filter.mp hmP
        exact Finset.mem_filter.mpr ⟨hmI, hmG, hmS⟩
      rw [hfilter]
      calc
        ∑ m ∈ S, K n m ≤ (S.card : ℝ) := by
          simpa using (Finset.sum_le_sum fun m (_ : m ∈ S) => hK n m)
        _ ≤ _ := (Nat.cast_le.mpr (Finset.card_le_card hsubset)).trans
          (hcount N n (Finset.mem_Icc.mp hnI).1 (Finset.mem_Icc.mp hnI).2 hnG)
    · exact (by simpa using (Finset.sum_le_sum fun m (_ : m ∈ B) => hK n m) :
        ∑ m ∈ B, K n m ≤ (B.card : ℝ)).trans hcardB
  rw [← Finset.sum_filter_add_sum_filter_not I (good H) (fun n => ∑ m ∈ I, K n m)]
  have hPcard : (P.card : ℝ) ≤ N :=
    Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans_eq hcardI)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hR : 1 ≤ (N : ℝ) ^ (1 / 2 + ε) := Real.one_le_rpow hN1 (by positivity)
  have hP : ∑ n ∈ P, ∑ m ∈ I, K n m ≤ N * (C * (N : ℝ) ^ (1 / 2 + ε) + D) := calc
    _ ≤ (P.card : ℝ) * (C * (N : ℝ) ^ (1 / 2 + ε) + D) := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using (Finset.sum_le_sum hsumP)
    _ ≤ _ := by gcongr
  have hB : ∑ n ∈ B, ∑ m ∈ I, K n m ≤ D * (N : ℝ) := calc
    _ ≤ (B.card : ℝ) * (N : ℝ) := by
      simpa using (Finset.sum_le_sum fun n (_ : n ∈ B) => hsum n)
    _ ≤ _ := by gcongr
  refine (add_le_add hP hB).trans ?_
  have hpow : (N : ℝ) ^ (3 / 2 + ε) = N * (N : ℝ) ^ (1 / 2 + ε) := by
    rw [show (3 / 2 + ε : ℝ) = 1 + (1 / 2 + ε) by ring,
      Real.rpow_add (by positivity : (0 : ℝ) < N) 1 _, Real.rpow_one]
  rw [hpow]
  have hDN : 0 ≤ (D : ℝ) * N := by positivity
  nlinarith [mul_nonneg hDN (sub_nonneg.mpr hR)]

theorem secondMoment : RandomRootsSpec.secondMoment := by
  classical
  intro d H a hex ε hε
  obtain ⟨h₀, he⟩ := hex
  obtain ⟨C, hC, hbound⟩ := norm_pair_sum a h₀ he hε
  refine ⟨C, hC, ?_⟩
  intro N hN w hw
  let I := Finset.Icc 1 N
  let b (n : ℕ) (x : ℕ → Circle) := w n * monomial a n x
  let S (x : ℕ → Circle) := ∑ n ∈ I, b n x
  have hcont (n : ℕ) : Continuous (b n) := continuous_const.mul (continuous_monomial a n)
  have hint n m : Integrable (fun x => b n x * conj (b m x)) (law d) :=
    ((hcont n).mul (Complex.continuous_conj.comp (hcont m))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfull : (fun x => ((‖S x‖ ^ 2 : ℝ) : ℂ)) =
      (fun x => ∑ n ∈ I, ∑ m ∈ I, b n x * conj (b m x)) := by
    funext x
    rw [Complex.sq_norm, ← Complex.mul_conj]
    simp only [S, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hmain : (∫ x, ‖S x‖ ^ 2 ∂law d) ≤ C * (N : ℝ) ^ (3 / 2 + ε) := by
    calc
      _ ≤ |∫ x, ‖S x‖ ^ 2 ∂law d| := le_abs_self _
      _ = ‖∫ x, ((‖S x‖ ^ 2 : ℝ) : ℂ) ∂law d‖ := by
        rw [integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ n ∈ I, ∑ m ∈ I, ‖∫ x, b n x * conj (b m x) ∂law d‖ := by
        rw [hfull, integral_finsetSum _ (fun n _ => integrable_finsetSum _ fun m _ => hint n m)]
        simp_rw [integral_finsetSum _ (fun m _ => hint _ m)]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => norm_sum_le _ _)
      _ ≤ _ := hbound N hN w hw
  change (∫ x, ‖S x / (N : ℂ)‖ ^ 2 ∂law d) ≤ _
  simp_rw [norm_div, div_pow, Complex.norm_natCast]
  rw [integral_div]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  apply (div_le_div_of_nonneg_right hmain (by positivity)).trans
  rw [← Real.rpow_natCast (N : ℝ) 2]
  push_cast
  rw [mul_div_assoc, ← Real.rpow_sub hNr]
  ring_nf
  exact le_rfl

private theorem continuous_average {H : Finset ℤ} (a : H → ℤ) (w : ℕ → ℂ) (N : ℕ) :
    Continuous (average H a w N) :=
  (continuous_finsetSum _ fun n _ => continuous_const.mul (continuous_monomial a n)).div_const _

private theorem ae_fourth_power {d : Model} {H : Finset ℤ} (a : H → ℤ)
    (he : ∃ h, Exceptional d (a h)) (w : ℕ → ℂ) (hw : ∀ n, ‖w n‖ ≤ 1) :
    ∀ᵐ x ∂law d, Tendsto (fun j : ℕ => average H a w ((j + 1) ^ 4) x) atTop (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := secondMoment d H a he (1 / 8) (by norm_num)
  let f (j : ℕ) (x : ℕ → Circle) := ‖average H a w ((j + 1) ^ 4) x‖ ^ 2
  have hf (j : ℕ) : Continuous (f j) := (continuous_average a w _).norm.pow 2
  have hfi (j : ℕ) : Integrable (f j) (law d) :=
    (hf j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpow (j : ℕ) : (((j + 1) ^ 4 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) + 1 / 8) =
      ((j + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ) := by
    push_cast
    rw [← Real.rpow_natCast_mul (by positivity) 4]
    norm_num
  have hsum : Summable (fun j : ℕ => C * (((j + 1 : ℕ) : ℝ) ^ (-3 / 2 : ℝ))) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by norm_num))).mul_left C)
  have hlin : (∫⁻ x, ∑' j, ENNReal.ofReal (f j x) ∂law d) ≠ ∞ := by
    rw [lintegral_tsum (fun j => (hf j).measurable.ennreal_ofReal.aemeasurable)]
    refine ne_of_lt ((ENNReal.tsum_le_tsum fun j => ?_).trans_lt hsum.tsum_ofReal_lt_top)
    rw [← ofReal_integral_eq_lintegral_ofReal (hfi j) (Filter.Eventually.of_forall fun x => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal ((hb ((j + 1) ^ 4) (by positivity) w hw).trans_eq
      (congrArg (C * ·) (hpow j)))
  filter_upwards [ae_lt_top' (Measurable.tsum fun j => (hf j).measurable.ennreal_ofReal).aemeasurable hlin]
    with x hx
  have hnn := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hreal : Tendsto (fun j => f j x) atTop (𝓝 0) := by
    have hh := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hnn
    change Tendsto (fun j => (ENNReal.ofReal (f j x)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) at hh
    rw [ENNReal.toReal_zero] at hh
    exact hh.congr fun j => ENNReal.toReal_ofReal (sq_nonneg _)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hsq := (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp hreal
  simpa [f, Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsq

private def prefixSum (b : ℕ → ℂ) (N : ℕ) := ∑ n ∈ Finset.Icc 1 N, b n

private theorem prefix_norm {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1) (N : ℕ) :
    ‖prefixSum b N‖ ≤ N := by
  refine (norm_sum_le _ _).trans ?_
  simpa [Nat.card_Icc] using (Finset.sum_le_sum fun n (_ : n ∈ Finset.Icc 1 N) => hb n)

private theorem prefix_growth {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1)
    {M N : ℕ} (hMN : M ≤ N) :
    ‖prefixSum b N‖ ≤ ‖prefixSum b M‖ + ((N : ℝ) - M) := by
  classical
  let S := Finset.Icc 1 N \ Finset.Icc 1 M
  have hsub : Finset.Icc 1 M ⊆ Finset.Icc 1 N := Finset.Icc_subset_Icc le_rfl hMN
  have hs : (S.card : ℝ) = (N : ℝ) - M := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Icc, Nat.card_Icc]
    simp [Nat.cast_sub hMN]
  have he : (∑ n ∈ S, b n) + prefixSum b M = prefixSum b N := Finset.sum_sdiff hsub
  rw [← he, add_comm (∑ n ∈ S, b n), ← hs]
  refine (norm_add_le _ _).trans (add_le_add_right ((norm_sum_le _ _).trans ?_) _)
  simpa using (Finset.sum_le_sum fun n (_ : n ∈ S) => hb n)

private theorem interpolate_fourth_power {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1)
    (h : Tendsto (fun j : ℕ => prefixSum b ((j + 1) ^ 4) / (((j + 1) ^ 4 : ℕ) : ℂ)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => prefixSum b N / (N : ℂ)) atTop (𝓝 0) := by
  let J (N : ℕ) := Nat.nthRoot 4 N
  have hJlo (N : ℕ) : J N ^ 4 ≤ N := Nat.pow_nthRoot_le (Or.inl (by decide))
  have hJhi (N : ℕ) : N < (J N + 1) ^ 4 := Nat.lt_pow_nthRoot_add_one (by decide) N
  have hJ : Tendsto J atTop atTop := by
    refine tendsto_atTop.2 fun k => eventually_atTop.2 ⟨(k + 1) ^ 4, ?_⟩
    intro N hN
    by_contra! hh
    exact (not_lt_of_ge hN) ((hJhi N).trans_le (Nat.pow_le_pow_left (by omega) _))
  have ha : Tendsto (fun N => ‖prefixSum b (J N ^ 4) / ((J N ^ 4 : ℕ) : ℂ)‖) atTop (𝓝 0) := by
    have hj : Tendsto (fun N => J N - 1) atTop atTop := by
      refine tendsto_atTop.2 fun k => ((tendsto_atTop.1 hJ (k + 1))).mono fun n hn => by omega
    have hc := (tendsto_zero_iff_norm_tendsto_zero.mp h).comp hj
    refine hc.congr' ?_
    filter_upwards [tendsto_atTop.1 hJ 1] with N hn
    dsimp [Function.comp_def]
    rw [Nat.sub_add_cancel hn]
  have hgap : Tendsto (fun N => 15 / (J N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hJ)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa only [zero_add] using ha.add hgap)
  filter_upwards [tendsto_atTop.1 hJ 1] with N hJN
  let j := J N
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hJN
  have hj : (0 : ℝ) < j := by linarith
  have hM : (0 : ℝ) < ((j ^ 4 : ℕ) : ℝ) := by push_cast; positivity
  have hl : ((j ^ 4 : ℕ) : ℝ) ≤ N := by exact_mod_cast hJlo N
  have hu : (N : ℝ) ≤ ((j : ℝ) + 1) ^ 4 := by exact_mod_cast (hJhi N).le
  have hN : (0 : ℝ) < N := hM.trans_le hl
  rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
  refine (div_le_div_of_nonneg_right (prefix_growth hb (hJlo N)) hN.le).trans ?_
  rw [add_div]
  apply add_le_add (div_le_div_of_nonneg_left (norm_nonneg _) hM hl)
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hl) hM hl).trans ?_
  change ((N : ℝ) - ((j ^ 4 : ℕ) : ℝ)) / ((j ^ 4 : ℕ) : ℝ) ≤ 15 / (j : ℝ)
  push_cast
  rw [div_le_div_iff₀ (by positivity) hj]
  have hg : (N : ℝ) * j ≤ ((j : ℝ) + 1) ^ 4 * j :=
    mul_le_mul_of_nonneg_right hu hj.le
  nlinarith [mul_nonneg (sub_nonneg.mpr hj1) (show (0 : ℝ) ≤ (j : ℝ)^3 by positivity),
    mul_nonneg (sub_nonneg.mpr hj1) (show (0 : ℝ) ≤ (j : ℝ)^2 by positivity),
    mul_nonneg (sub_nonneg.mpr hj1) hj.le]

theorem cancellation : RandomRootsSpec.cancellation := by
  classical
  intro d B hB hbound
  let : Countable B := hB.to_subtype
  refine ae_all_iff.2 fun H => ae_all_iff.2 fun a => ?_
  by_cases he : ∃ h : H, Exceptional d (a h)
  · have hh : ∀ᵐ x ∂law d, ∀ w : B,
        Tendsto (fun j : ℕ => average H a w.val ((j + 1) ^ 4) x) atTop (𝓝 0) :=
      ae_all_iff.2 fun w => ae_fourth_power a he w.val (hbound _ w.property)
    filter_upwards [hh] with x hx _ w hw
    let b n := w n * monomial a n x
    exact interpolate_fourth_power (b := b) (fun n => by simpa [b, norm_mul] using hbound w hw n)
      (hx ⟨w, hw⟩)
  · exact Filter.Eventually.of_forall fun _ hh => (he hh).elim

/-- A moving prefix, normalized by the full cutoff, is small even when its endpoint
stays bounded. -/
private theorem movingPrefix {b : ℕ → ℂ} (hb : ∀ n, ‖b n‖ ≤ 1)
    (h : Tendsto (fun N : ℕ => prefixSum b N / (N : ℂ)) atTop (𝓝 0))
    (K : ℕ → ℕ) (hK : ∀ n, K n ≤ n) :
    Tendsto (fun N : ℕ => prefixSum b (K N) / (N : ℂ)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero, tendsto_order]
  refine ⟨fun e he => Filter.Eventually.of_forall fun _ => he.trans_le (norm_nonneg _), ?_⟩
  intro e he
  have hnorm := tendsto_zero_iff_norm_tendsto_zero.mp h
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hnorm).2 e he)
  have hdiv : Tendsto (fun n : ℕ => (M : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_order.mp hdiv).2 e he, eventually_ge_atTop 1] with N hsmall hN
  simp only [norm_div, Complex.norm_natCast]
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  by_cases hMN : max M 1 ≤ K N
  · have hpos : (0 : ℝ) < (K N : ℝ) := by exact_mod_cast (le_max_right M 1).trans hMN
    have hle : (K N : ℝ) ≤ N := by exact_mod_cast hK N
    have hm := hM (K N) ((le_max_left M 1).trans hMN)
    simp only [norm_div, Complex.norm_natCast] at hm
    exact (div_le_div_of_nonneg_left (norm_nonneg _) hpos hle).trans_lt hm
  · have hle : K N ≤ M := by omega
    exact ((div_le_div_of_nonneg_right ((prefix_norm hb _).trans (Nat.cast_le.mpr hle))
      hNr.le)).trans_lt hsmall

private def endpoint (closed : Bool) (t : ℝ) (N : ℕ) : ℕ :=
  min N (if closed then ⌊t * (N : ℝ)⌋.toNat else ⌈t * (N : ℝ)⌉₊ - 1)

private theorem le_endpoint (closed : Bool) (t : ℝ) {n N : ℕ}
    (hn : 1 ≤ n) (hnN : n ≤ N) :
    n ≤ endpoint closed t N ↔
      if closed then (n : ℝ) / N ≤ t else (n : ℝ) / N < t := by
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hn.trans hnN
  cases closed
  · simp only [endpoint, Bool.false_eq_true, ite_false, le_min_iff, hnN, true_and,
      div_lt_iff₀ hN, ← Nat.lt_ceil]
    omega
  · simp only [endpoint, ite_true, le_min_iff, hnN, true_and, div_le_iff₀ hN]
    calc
      n ≤ ⌊t * (N : ℝ)⌋.toNat ↔ (n : ℤ) ≤ ⌊t * (N : ℝ)⌋ := by omega
      _ ↔ ((n : ℤ) : ℝ) ≤ t * (N : ℝ) := Int.le_floor
      _ ↔ _ := by simp

private theorem prefixSum_eq_filter (b : ℕ → ℂ) {K N : ℕ} (h : K ≤ N) :
    prefixSum b K = ∑ n ∈ Finset.Icc 1 N, if n ≤ K then b n else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold prefixSum
  congr 1
  ext n
  simp only [Finset.mem_filter, Finset.mem_Icc]
  omega

private def residueWeight (qc : ℕ × ℕ) (n : ℕ) : ℂ :=
  if n % qc.1 = qc.2 % qc.1 then 1 else 0

theorem intervalCancellation : RandomRootsSpec.intervalCancellation := by
  classical
  let B := Set.range residueWeight
  have hb (qc : ℕ × ℕ) (n : ℕ) : ‖residueWeight qc n‖ ≤ 1 := by
    unfold residueWeight
    split <;> simp
  have hB : ∀ w ∈ B, ∀ n, ‖w n‖ ≤ 1 := by
    rintro w ⟨qc, rfl⟩
    exact hb qc
  intro d
  filter_upwards [cancellation d B (Set.countable_range _) hB]
    with x hx H a he q c _ l u leftClosed rightClosed
  let b n := residueWeight (q, c) n * monomial a n x
  have hb' : ∀ n, ‖b n‖ ≤ 1 := by simpa [b, norm_mul] using hb (q, c)
  have ht : Tendsto (fun N : ℕ => prefixSum b N / (N : ℂ)) atTop (𝓝 0) :=
    hx H a he _ ⟨(q, c), rfl⟩
  let U := endpoint rightClosed (u : ℝ)
  let L := endpoint (!leftClosed) (l : ℝ)
  have hU (N) : U N ≤ N := min_le_left _ _
  have hL (N) : min (L N) (U N) ≤ N := (min_le_right _ _).trans (hU N)
  have hh := (movingPrefix hb' ht U hU).sub (movingPrefix hb' ht _ hL)
  rw [sub_self] at hh
  apply hh.congr
  intro N
  rw [← sub_div, prefixSum_eq_filter b (hU N), prefixSum_eq_filter b (hL N),
    ← Finset.sum_sub_distrib]
  change _ = (∑ n ∈ Finset.Icc 1 N,
    intervalWeight q c l u leftClosed rightClosed N n * monomial a n x) / (N : ℂ)
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  obtain ⟨hn, hnN⟩ := Finset.mem_Icc.mp hn
  have hupper := le_endpoint rightClosed (u : ℝ) hn hnN
  have hlower : ¬ n ≤ L N ↔
      if leftClosed then (l : ℝ) ≤ (n : ℝ) / N else (l : ℝ) < (n : ℝ) / N := by
    rw [le_endpoint (!leftClosed) (l : ℝ) hn hnN]
    cases leftClosed <;> simp
  change n ≤ U N ↔ _ at hupper
  simp only [intervalWeight, ← hupper, ← hlower, le_min_iff]
  by_cases hu : n ≤ U N <;> by_cases hl : n ≤ L N <;>
    simp [hu, hl, b, residueWeight]

end
end ComplexShiftLimits.RandomRoots
