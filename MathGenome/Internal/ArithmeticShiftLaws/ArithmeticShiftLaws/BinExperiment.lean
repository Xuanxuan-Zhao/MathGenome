import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeParts
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.BinExperiment
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.Option

open scoped ENNReal

namespace ArithmeticShiftLaws

noncomputable section

open Classical

abbrev colourMass := BinExperimentSpec.colourMass
abbrev IsBinWindow := BinExperimentSpec.IsBinWindow
abbrev binWeight := BinExperimentSpec.binWeight
abbrev binMass := BinExperimentSpec.binMass
abbrev binConditional := BinExperimentSpec.binConditional
abbrev binJoint := BinExperimentSpec.binJoint
abbrev primeContribution := @BinExperimentSpec.primeContribution

private theorem tsum_coordinate_product {ι : Type} [Fintype ι] (f : ι → ℕ → ℝ≥0∞) :
    (∑' n : ι → ℕ, ∏ i, f i (n i)) = ∏ i, ∑' k, f i k := by
  revert f
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ f : ι → ℕ → ℝ≥0∞,
    (∑' n : ι → ℕ, ∏ i, f i (n i)) = ∏ i, ∑' k, f i k) ?_ ?_ ?_ ι
  · intro α β _ e ih f
    let inst : Fintype α := Fintype.ofEquiv β e.symm
    let ee : (α → ℕ) ≃ (β → ℕ) := Equiv.arrowCongr e (Equiv.refl ℕ)
    rw [← ee.tsum_eq]
    calc
      (∑' n : α → ℕ, ∏ i : β, f i (ee n i)) = ∑' n : α → ℕ, ∏ i : α, f (e i) (n i) :=
        tsum_congr fun n => (Fintype.prod_equiv e _ _ (fun i => by simp [ee])).symm
      _ = ∏ i : α, ∑' k, f (e i) k := ih (f ∘ e)
      _ = ∏ i : β, ∑' k, f i k :=
        Fintype.prod_equiv e (fun i => ∑' k, f (e i) k) (fun i => ∑' k, f i k) (fun _ => rfl)
  · intro f
    simp [tsum_fintype]
  · intro α _ ih f
    rw [← Equiv.piOptionEquivProd.symm.tsum_eq]
    simp only [Fintype.prod_option, Equiv.piOptionEquivProd_symm_apply]
    rw [ENNReal.tsum_prod (f := fun a (n : α → ℕ) => f none a * ∏ i, f (some i) (n i))]
    simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ih]

private abbrev supportedIntegers (Q : Finset ℕ) :=
  ↥({m : ℕ | 0 < m ∧ SupportedOnPrimes m Q} : Set ℕ)

private theorem supported_product_pos {Q : Finset ℕ} (hQ : IsPrimeSet Q) (e : Q → ℕ) :
    0 < ∏ p : Q, p.val ^ e p :=
  Finset.prod_pos fun p _ => pow_pos (hQ p p.property).pos _

private def exponentEquiv (Q : Finset ℕ) (hQ : IsPrimeSet Q) :
    (Q → ℕ) ≃ supportedIntegers Q where
  toFun e := ⟨∏ p : Q, p.val ^ e p, supported_product_pos hQ e, by
    intro q hq hd
    obtain ⟨p, _, hp⟩ := (hq.prime.dvd_finsetProd_iff (fun p : Q => p.val ^ e p)).mp hd
    have he := (Nat.prime_dvd_prime_iff_eq hq (hQ p p.property)).mp (hq.dvd_of_dvd_pow hp)
    exact he ▸ p.property⟩
  invFun m p := primeExponent p m.val
  left_inv e := by
    funext p
    change (∏ q : Q, q.val ^ e q).factorization p.val = e p
    rw [Nat.factorization_prod_apply (S := (Finset.univ : Finset Q))
      (g := fun q : Q => q.val ^ e q) (fun q _ => pow_ne_zero _ (hQ q q.property).ne_zero)]
    rw [Finset.sum_eq_single p]
    · exact Nat.factorization_pow_self (hQ p p.property)
    · intro q _ hqp
      rw [(hQ q q.property).factorization_pow, Finsupp.single_eq_of_ne]
      exact fun h => hqp (Subtype.ext h.symm)
    · simp
  right_inv m := by
    apply Subtype.ext
    change (∏ p : Q, p.val ^ primeExponent p m.val) = m.val
    rw [Q.prod_coe_sort (fun q : ℕ => q ^ primeExponent q m.val)]
    exact (primeParts_unique Q m.val m.val 1 hQ m.property.1 (mul_one _)
      m.property.2 (fun p hp => (hQ p hp).not_dvd_one)).1.symm

private theorem colourMass_product {Q : Finset ℕ} (hQ : IsPrimeSet Q) (e : Q → ℕ) :
    colourMass Q (exponentEquiv Q hQ e).val =
      ∏ p : Q, (1 - (p.val : ℝ≥0∞)⁻¹) * ((p.val : ℝ≥0∞)⁻¹)^e p := by
  have h : 0 < (exponentEquiv Q hQ e).val ∧
      CoreSpec.SupportedOnPrimes (exponentEquiv Q hQ e).val Q := (exponentEquiv Q hQ e).property
  simp only [colourMass, BinExperimentSpec.colourMass, ite_eq_left h]
  change (∏ p ∈ Q, (1 - (p : ℝ≥0∞)⁻¹)) / ↑(∏ p : Q, p.val ^ e p) = _
  rw [Nat.cast_prod, ← Q.prod_coe_sort (fun p : ℕ => (1 - (p : ℝ≥0∞)⁻¹)),
    Finset.prod_mul_distrib, div_eq_mul_inv]
  congr 1
  rw [ENNReal.prod_inv_distrib]
  · simp only [Nat.cast_pow, ENNReal.inv_pow]
  · intro p _ q _ _
    exact Or.inr (ENNReal.natCast_ne_top _)

theorem colourExponents : BinExperimentSpec.colourExponentsStatement := by
  intro Q hQ E
  let f (m : ℕ) := if ∀ p : Q, primeExponent p m ∈ E p then colourMass Q m else 0
  change (∑' m, f m) = _
  have hs : (∑' m : supportedIntegers Q, f m.val) = ∑' m, f m := by
    rw [tsum_subtype]
    apply tsum_congr
    intro m
    by_cases hm : m ∈ {m | 0 < m ∧ SupportedOnPrimes m Q}
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      have hz : ¬ (0 < m ∧ CoreSpec.SupportedOnPrimes m Q) := hm
      simp only [f, colourMass, BinExperimentSpec.colourMass, ite_eq_right hz, ite_self]
  rw [← hs, ← (exponentEquiv Q hQ).tsum_eq]
  rw [← tsum_coordinate_product]
  apply tsum_congr
  intro e
  have he (p : Q) : primeExponent p (exponentEquiv Q hQ e).val = e p :=
    congrFun ((exponentEquiv Q hQ).left_inv e) p
  simp only [f, he, colourMass_product hQ]
  split_ifs with h
  · exact Finset.prod_congr rfl fun p _ => (ite_eq_left (h p)).symm
  · push Not at h
    obtain ⟨p, hp⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)).symm

private theorem geometric_mass_sum {r : ℝ≥0∞} (hr : r < 1) :
    (∑' j : ℕ, (1 - r) * r ^ j) = 1 := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.mul_inv_cancel]
  · exact (tsub_pos_of_lt hr).ne'
  · exact ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)

private theorem inv_prime_lt_one {p : ℕ} (hp : p.Prime) : (p : ℝ≥0∞)⁻¹ < 1 := by
  rw [ENNReal.inv_lt_one]
  exact_mod_cast hp.one_lt

theorem colourMass_tsum (Q : Finset ℕ) (hQ : IsPrimeSet Q) : ∑' m, colourMass Q m = 1 := by
  have h := colourExponents Q hQ (fun _ => Set.univ)
  simp only [Set.mem_univ, implies_true, ite_true] at h
  rw [h]
  exact Finset.prod_eq_one fun p _ => geometric_mass_sum (inv_prime_lt_one (hQ p p.property))

theorem colourLaw : BinExperimentSpec.colourLawStatement := by
  intro Q hQ
  exact ⟨⟨colourMass Q, ENNReal.summable.hasSum_iff.mpr (colourMass_tsum Q hQ)⟩, fun _ => rfl⟩

private theorem geometric_mass_tail {r : ℝ≥0∞} (hr : r < 1) (j : ℕ) :
    (∑' k : ℕ, if j ≤ k then (1 - r) * r ^ k else 0) = r ^ j := by
  let e : ℕ ≃ ↥(Set.Ici j) :=
    { toFun := fun k => ⟨k + j, Nat.le_add_left j k⟩
      invFun := fun k => k.val - j
      left_inv := fun k => Nat.add_sub_cancel k j
      right_inv := fun k => Subtype.ext (Nat.sub_add_cancel k.property) }
  have ht : (∑' k : Set.Ici j, (1 - r) * r ^ k.val) =
      ∑' k : ℕ, if j ≤ k then (1 - r) * r ^ k else 0 := by
    simpa only [Set.indicator_apply, Set.mem_Ici] using
      tsum_subtype (Set.Ici j) (fun k : ℕ => (1 - r) * r ^ k)
  rw [← ht, ← e.tsum_eq]
  change (∑' k : ℕ, (1 - r) * r ^ (k + j)) = _
  simp only [pow_add, ← mul_assoc, ENNReal.tsum_mul_right, geometric_mass_sum hr, one_mul]

theorem colourExponentTail : BinExperimentSpec.colourExponentTailStatement := by
  intro Q hQ p hp j
  let q : Q := ⟨p, hp⟩
  let E (s : Q) : Set ℕ := if s = q then Set.Ici j else Set.univ
  have h := colourExponents Q hQ E
  have hE (m : ℕ) : (∀ s : Q, primeExponent s m ∈ E s) ↔ j ≤ primeExponent p m := by
    constructor
    · intro hm
      simpa [E, q] using hm q
    · intro hm s
      by_cases hsq : s = q
      · subst s
        simpa [E, q] using hm
      · simp [E, hsq]
  simp_rw [hE] at h
  rw [h, Finset.prod_eq_single q]
  · simpa [E, q] using geometric_mass_tail (inv_prime_lt_one (hQ p hp)) j
  · intro s _ hs
    simpa [E, hs] using geometric_mass_sum (inv_prime_lt_one (hQ s s.property))
  · simp

private theorem colourMass_mul_prime (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    (p : ℕ) (hp : p ∈ Q) (k : ℕ) :
    colourMass Q (p * k) = (p : ℝ≥0∞)⁻¹ * colourMass Q k := by
  have hprime := hQ p hp
  have he : (0 < p * k ∧ SupportedOnPrimes (p * k) Q) ↔
      (0 < k ∧ SupportedOnPrimes k Q) := by
    constructor
    · intro ⟨hk, hs⟩
      refine ⟨Nat.pos_of_ne_zero (right_ne_zero_of_mul hk.ne'), ?_⟩
      exact fun q hq hd => hs q hq (dvd_mul_of_dvd_right hd p)
    · intro ⟨hk, hs⟩
      refine ⟨Nat.mul_pos hprime.pos hk, ?_⟩
      intro q hq hd
      rcases hq.dvd_mul.mp hd with hd | hd
      · exact (Nat.prime_dvd_prime_iff_eq hq hprime).mp hd ▸ hp
      · exact hs q hq hd
  simp only [BinExperimentSpec.colourMass, he]
  split_ifs
  · rw [Nat.cast_mul, div_eq_mul_inv, ENNReal.mul_inv, div_eq_mul_inv]
    · ac_rfl
    · exact Or.inr (ENNReal.natCast_ne_top _)
    · exact Or.inl (ENNReal.natCast_ne_top _)
  · simp

theorem colourDivide : BinExperimentSpec.colourDivideStatement := by
  intro Q hQ p hp k
  have hpos := (hQ p hp).pos
  rw [tsum_eq_single (p * k)]
  · rw [ite_eq_left ⟨dvd_mul_right p k, Nat.mul_div_cancel_left k hpos⟩]
    exact colourMass_mul_prime Q hQ p hp k
  · intro m hm
    refine ite_eq_right (fun ⟨hd, he⟩ => hm ?_)
    simpa [he, mul_comm] using (Nat.div_mul_cancel hd).symm

theorem colourDivideGivenDvd : BinExperimentSpec.colourDivideGivenDvdStatement := by
  intro Q hQ p hp
  have hprime := hQ p hp
  have hdvd : (∑' m : ℕ, if p ∣ m then colourMass Q m else 0) = (p : ℝ≥0∞)⁻¹ := by
    rw [← pow_one ((p : ℝ≥0∞)⁻¹), ← colourExponentTail Q hQ p hp 1]
    apply tsum_congr
    intro m
    by_cases hm : m = 0
    · subst m
      simp [colourMass, BinExperimentSpec.colourMass]
    · simp only [CoreSpec.primeExponent, hprime.dvd_iff_one_le_factorization hm, colourMass]
      by_cases h : 1 ≤ m.factorization p <;> simp [h]
  dsimp only
  have hne : ((p : ℝ≥0∞)⁻¹) ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top _)
  refine ⟨hdvd, hdvd.symm ▸ pos_iff_ne_zero.mpr hne, fun k => ?_⟩
  rw [colourDivide Q hQ p hp, hdvd, mul_comm, ENNReal.mul_div_cancel_right hne]
  exact ENNReal.inv_ne_top.mpr (by exact_mod_cast hprime.ne_zero)

private def binWindow (x : ℝ) : ℝ :=
  Real.smoothTransition (x + 1) - Real.smoothTransition x

private theorem binWindow_zero_left {x : ℝ} (hx : x ≤ -1) : binWindow x = 0 := by
  simp [binWindow, Real.smoothTransition.zero_of_nonpos (show x + 1 ≤ 0 by linarith),
    Real.smoothTransition.zero_of_nonpos (show x ≤ 0 by linarith)]

private theorem binWindow_zero_right {x : ℝ} (hx : 1 ≤ x) : binWindow x = 0 := by
  simp [binWindow, Real.smoothTransition.one_of_one_le hx,
    Real.smoothTransition.one_of_one_le (show 1 ≤ x + 1 by linarith)]

theorem exists_binWindow : BinExperimentSpec.exists_binWindowStatement := by
  refine ⟨binWindow, ?_, ?_, ?_, ?_⟩
  · unfold binWindow
    have h : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => x + 1) := contDiff_id.add contDiff_const
    exact (Real.smoothTransition.contDiff.comp h).sub Real.smoothTransition.contDiff
  · intro x
    exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
  · intro x hx
    refine ⟨?_, ?_⟩
    · exact le_of_not_ge fun h => hx (binWindow_zero_left h)
    · exact le_of_not_ge fun h => hx (binWindow_zero_right h)
  · intro x
    let b : ℤ := ⌊x⌋
    have hlo : (b : ℝ) ≤ x := Int.floor_le x
    have hhi : x < (b : ℝ) + 1 := Int.lt_floor_add_one x
    let s : Finset ℤ := {b, b + 1}
    have hs : HasSum (fun c : ℤ => binWindow (x - c)) (∑ c ∈ s, binWindow (x - c)) := by
      apply hasSum_sum_of_ne_finset_zero
      intro c hc
      have hcb : c ≠ b ∧ c ≠ b + 1 := by simpa [s] using hc
      rcases (show c + 1 ≤ b ∨ b + 2 ≤ c by omega) with hc | hc
      · have hcast : (c : ℝ) + 1 ≤ b := by exact_mod_cast hc
        apply binWindow_zero_right
        linarith
      · have hcast : (b : ℝ) + 2 ≤ c := by exact_mod_cast hc
        apply binWindow_zero_left
        linarith
    convert hs using 1
    have hb : b ∉ ({b + 1} : Finset ℤ) := by simp
    simp only [s, Finset.sum_insert hb, Finset.sum_singleton, Int.cast_add,
      Int.cast_one, binWindow]
    rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x - (b : ℝ) + 1),
      Real.smoothTransition.zero_of_nonpos (by linarith : x - ((b : ℝ) + 1) ≤ 0),
      show x - ((b : ℝ) + 1) + 1 = x - b by ring]
    ring

theorem binWeight_tsum {w : ℝ → ℝ} (hw : IsBinWindow w) (m : ℕ) :
    ∑' b, binWeight w m b = 1 := by
  have h := hw.2.2.2 (Real.log m)
  simp only [BinExperimentSpec.binWeight, ← ENNReal.ofReal_tsum_of_nonneg
    (fun _ => hw.2.1 _) h.summable, h.tsum_eq, ENNReal.ofReal_one]

private theorem binMass_tsum (Q : Finset ℕ) (hQ : IsPrimeSet Q)
    {w : ℝ → ℝ} (hw : IsBinWindow w) : ∑' b, binMass Q w b = 1 := by
  change (∑' b : ℤ, ∑' m : ℕ, colourMass Q m * binWeight w m b) = 1
  rw [ENNReal.tsum_comm]
  simp_rw [ENNReal.tsum_mul_left, binWeight_tsum hw, mul_one]
  exact colourMass_tsum Q hQ

private theorem binMass_ne_top (Q : Finset ℕ) (hQ : IsPrimeSet Q) {w : ℝ → ℝ}
    (hw : IsBinWindow w) (b : ℤ) : binMass Q w b ≠ ∞ := by
  have h := ENNReal.le_tsum (f := binMass Q w) b
  rw [binMass_tsum Q hQ hw] at h
  exact ne_of_lt (h.trans_lt ENNReal.one_lt_top)

private theorem binConditional_tsum (Q : Finset ℕ) (hQ : IsPrimeSet Q) {w : ℝ → ℝ}
    (hw : IsBinWindow w) (b : ℤ) : ∑' m, binConditional Q w b m = 1 := by
  by_cases hb : binMass Q w b = 0
  · simp [BinExperimentSpec.binConditional, hb]
  · simp only [BinExperimentSpec.binConditional, ite_eq_right hb, div_eq_mul_inv, ENNReal.tsum_mul_right]
    change binMass Q w b * (binMass Q w b)⁻¹ = 1
    exact ENNReal.mul_inv_cancel hb (binMass_ne_top Q hQ hw b)

private theorem binMass_mul_conditional (Q : Finset ℕ) (hQ : IsPrimeSet Q) {w : ℝ → ℝ}
    (hw : IsBinWindow w) (b : ℤ) (m : ℕ) :
    binMass Q w b * binConditional Q w b m = colourMass Q m * binWeight w m b := by
  by_cases hb : binMass Q w b = 0
  · rw [hb, zero_mul]
    exact ((ENNReal.tsum_eq_zero.mp hb) m).symm
  · simp only [binConditional, BinExperimentSpec.binConditional, ite_eq_right hb]
    rw [mul_comm, ENNReal.div_mul_cancel hb (binMass_ne_top Q hQ hw b)]

theorem binLaw : BinExperimentSpec.binLawStatement := by
  intro Q w hQ hw
  have hmar (m : ℕ) (b : ℤ) :
      (∑' m', binJoint Q w m b m') = colourMass Q m * binWeight w m b := by
    simp only [BinExperimentSpec.binJoint, ← mul_assoc, ENNReal.tsum_mul_left,
      binConditional_tsum Q hQ hw b, mul_one, binMass_mul_conditional Q hQ hw]
  refine ⟨binWeight_tsum hw, binConditional_tsum Q hQ hw, hmar, ?_⟩
  refine ⟨⟨fun t => binJoint Q w t.1 t.2.1 t.2.2, ENNReal.summable.hasSum_iff.mpr ?_⟩,
    fun _ _ _ => rfl⟩
  calc
    (∑' t : ℕ × ℤ × ℕ, binJoint Q w t.1 t.2.1 t.2.2) =
        ∑' (m : ℕ) (t : ℤ × ℕ), binJoint Q w m t.1 t.2 :=
      ENNReal.tsum_prod (f := fun m (t : ℤ × ℕ) => binJoint Q w m t.1 t.2)
    _ = ∑' (m : ℕ) (b : ℤ) (m' : ℕ), binJoint Q w m b m' :=
      tsum_congr fun _ => ENNReal.tsum_prod
    _ = 1 := by
      simp_rw [hmar, ENNReal.tsum_mul_left, binWeight_tsum hw, mul_one, colourMass_tsum Q hQ]

theorem bin_log_distance : BinExperimentSpec.bin_log_distanceStatement := by
  intro Q w hQ hw m b m' hj
  have hm : colourMass Q m * binWeight w m b ≠ 0 := by
    rw [← binMass_mul_conditional Q hQ hw]
    intro h
    apply hj
    simp only [BinExperimentSpec.binJoint, ← mul_assoc, h, zero_mul]
  have hm' : colourMass Q m' * binWeight w m' b ≠ 0 := by
    rw [← binMass_mul_conditional Q hQ hw]
    intro h
    apply hj
    rw [BinExperimentSpec.binJoint, mul_comm (binConditional Q w b m),
      ← mul_assoc, h, zero_mul]
  have supported (n : ℕ) (hn : colourMass Q n * binWeight w n b ≠ 0) :
      0 < n ∧ Real.log (n : ℝ) - b ∈ Set.Icc (-1 : ℝ) 1 := by
    constructor
    · by_contra! h
      exact hn (by simp [BinExperimentSpec.colourMass, h])
    · apply hw.2.2.1
      intro hz
      exact hn (by simp [BinExperimentSpec.binWeight, hz])
  obtain ⟨hpos, hlo, hhi⟩ := supported m hm
  obtain ⟨hpos', hlo', hhi'⟩ := supported m' hm'
  exact ⟨hpos, hpos', abs_le.mpr ⟨by linarith, by linarith⟩⟩

end
end ArithmeticShiftLaws
