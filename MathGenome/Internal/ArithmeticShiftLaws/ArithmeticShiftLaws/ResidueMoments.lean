import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ResidueMoments
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.CountModel
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.ResidueLimits
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.PrimeEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory
open scoped BigOperators ENNReal

namespace ArithmeticShiftLaws

open ResidueMomentsSpec

noncomputable section

/-- In a prefix of length `L`, enumerate a residue class by `a.val + m * j`. -/
private theorem range_residue_card (m L : ℕ) [NeZero m] (a : ZMod m) :
    ((Finset.range L).filter (fun n : ℕ => (n : ZMod m) = a)).card =
      (L + (m - 1 - a.val)) / m := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have ha := ZMod.val_lt a
  have hcast (n : ℕ) : (n : ZMod m) = a ↔ n % m = a.val := by
    have he := ZMod.natCast_eq_natCast_iff' n a.val m
    rwa [ZMod.natCast_zmod_val, Nat.mod_eq_of_lt ha] at he
  have hlt (j : ℕ) : j < (L + (m - 1 - a.val)) / m ↔ a.val + m * j < L := by
    rw [Nat.lt_div_iff_mul_lt hm, Nat.mul_comm j m]
    omega
  rw [← Finset.card_range ((L + (m - 1 - a.val)) / m)]
  symm
  refine Finset.card_bij' (fun j _ => a.val + m * j) (fun n _ => n / m) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt j |>.mp
      (Finset.mem_range.mp hj)), (hcast _).mpr (by simp [Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt ha])⟩
  · intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hL, hc⟩
    apply Finset.mem_range.mpr
    apply (hlt _).mpr
    rw [← (hcast _).mp hc, Nat.mod_add_div]
    exact Finset.mem_range.mp hL
  · intro j _
    simp [Nat.add_mul_div_left, hm, Nat.div_eq_of_lt ha]
  · intro n hn
    rw [← (hcast _).mp (Finset.mem_filter.mp hn).2, Nat.mod_add_div]

private theorem range_residue_error (m L : ℕ) [NeZero m] (a : ZMod m) :
    |(((Finset.range L).filter (fun n : ℕ => (n : ZMod m) = a)).card : ℝ) -
      (L : ℝ) / m| ≤ 1 := by
  rw [range_residue_card]
  let b := L + (m - 1 - a.val)
  change |(↑(b / m) : ℝ) - (L : ℝ) / m| ≤ 1
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hrem := Nat.mod_lt b hm
  have hdiv := Nat.mod_add_div b m
  have hb : b = L + (m - 1 - a.val) := rfl
  have hi : m * (b / m) ≤ L + m := by omega
  have lo : L ≤ m * (b / m) + m := by omega
  have hiR : (m : ℝ) * (b / m : ℕ) ≤ (L : ℝ) + m := by exact_mod_cast hi
  have loR : (L : ℝ) ≤ (m : ℝ) * (b / m : ℕ) + m := by exact_mod_cast lo
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add]
  constructor
  · have h : (L : ℝ) / m ≤ (↑(b / m) : ℝ) + 1 := by
      apply (div_le_iff₀ hmR).2
      linarith [loR]
    linarith
  · have h : (↑(b / m) : ℝ) ≤ ((L : ℝ) + m) / m := by
      apply (le_div_iff₀ hmR).2
      linarith [hiR]
    rwa [add_div, div_self hmR.ne', add_comm] at h

private theorem interval_residue_error (m A B : ℕ) [NeZero m] (a : ZMod m) :
    |(((Finset.Icc A B).filter (fun n : ℕ => (n : ZMod m) = a)).card : ℝ) -
      ((Finset.Icc A B).card : ℝ) / m| ≤ 1 := by
  have hcard : ((Finset.range (B+1-A)).filter (fun n : ℕ => (n : ZMod m) = a - A)).card =
      ((Finset.Icc A B).filter (fun n : ℕ => (n : ZMod m) = a)).card := by
    refine Finset.card_bij' (fun j _ => A + j) (fun n _ => n - A) ?_ ?_ ?_ ?_
    · intro j hj
      rcases Finset.mem_filter.mp hj with ⟨hj, he⟩
      rw [Finset.mem_range] at hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (by omega),
        by rw [Nat.cast_add, he]; abel⟩
    · intro n hn
      rcases Finset.mem_filter.mp hn with ⟨hn, he⟩
      rcases Finset.mem_Icc.mp hn with ⟨hA,hB⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      apply eq_sub_of_add_eq
      rw [← Nat.cast_add, Nat.sub_add_cancel hA, he]
    · intro j _
      omega
    · intro n hn
      have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
      omega
  rw [← hcard, Nat.card_Icc]
  exact range_residue_error m (B+1-A) (a - A)

private def positionSet (N : ℕ) (I : Set ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 N).filter (fun n => (n : ℝ) / N ∈ I)

private theorem positionSet_interval (N : ℕ) (I : Set ℝ) (hI : Set.OrdConnected I)
    (hN : 0 < N) (h : (positionSet N I).Nonempty) :
    ∃ A B, positionSet N I = Finset.Icc A B := by
  classical
  let P := positionSet N I
  refine ⟨P.min' h, P.max' h, ?_⟩
  have hmin := P.min'_mem h
  have hmax := P.max'_mem h
  change P.min' h ∈ positionSet N I at hmin
  change P.max' h ∈ positionSet N I at hmax
  simp only [positionSet, Finset.mem_filter, Finset.mem_Icc] at hmin hmax
  ext n
  rw [Finset.mem_Icc]
  constructor
  · intro hn
    exact ⟨P.min'_le _ hn, P.le_max' _ hn⟩
  · intro ⟨hl, hr⟩
    rw [positionSet, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hmin.1.1.trans hl, hr.trans hmax.1.2⟩, hI.out hmin.2 hmax.2 ?_⟩
    exact ⟨div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity),
      div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)⟩

private theorem positionSet_growth (I : Set ℝ) (hI : Set.OrdConnected I)
    (hsub : I ⊆ Set.Ioo 0 1) (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
    ∀ᶠ N : ℕ in atTop, 0 < N ∧ (positionSet N I).Nonempty ∧
      (v-u)/2 * N ≤ ((positionSet N I).card : ℝ) := by
  classical
  have hu0 : 0 < u := (hsub hu).1
  have hv1 : v < 1 := (hsub hv).2
  have hv0 := hu0.trans huv
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (4 / (v-u)))
  filter_upwards [eventually_ge_atTop M] with N hN
  have hbig : max 1 (4/(v-u)) < (N : ℝ) :=
    hM.trans_le (by exact_mod_cast hN)
  have hN0 : 0 < (N : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt hbig)
  have hgap : 4 < (v-u) * N := by
    have h := (div_lt_iff₀ (sub_pos.mpr huv)).mp ((le_max_right _ _).trans_lt hbig)
    rwa [mul_comm] at h
  let A := ⌈u * (N : ℝ)⌉₊
  let B := ⌊v * (N : ℝ)⌋₊
  have hA : u * N ≤ (A : ℝ) := Nat.le_ceil _
  have hA' : (A : ℝ) < u * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hB : (B : ℝ) ≤ v * N := Nat.floor_le (by positivity)
  have hB' : v * N < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hAB : A ≤ B := by
    exact_mod_cast (show (A : ℝ) ≤ B by linarith)
  have hsubset : Finset.Icc A B ⊆ positionSet N I := by
    intro n hn
    rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
    have hlo' : (A : ℝ) ≤ n := by exact_mod_cast hlo
    have hhi' : (n : ℝ) ≤ B := by exact_mod_cast hhi
    have hn0 : 0 < n := by
      exact_mod_cast ((mul_pos hu0 hN0).trans_le (hA.trans hlo'))
    have hnN : n ≤ N := by
      exact_mod_cast (show (n : ℝ) ≤ N from hhi'.trans (hB.trans
        (by simpa using mul_le_mul_of_nonneg_right hv1.le hN0.le)))
    rw [positionSet, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hn0, hnN⟩, hI.out hu hv
      ⟨(le_div_iff₀ hN0).2 (hA.trans hlo'), (div_le_iff₀ hN0).2 (hhi'.trans hB)⟩⟩
  refine ⟨by exact_mod_cast hN0, ⟨A, hsubset (Finset.mem_Icc.mpr ⟨le_rfl,hAB⟩)⟩, ?_⟩
  have hc : ((Finset.Icc A B).card : ℝ) ≤ ((positionSet N I).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsubset
  rw [Nat.card_Icc, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at hc
  linarith

private theorem sample_filter (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ) :
    countSampleSet N q a I = (positionSet N I).filter (fun n : ℕ => (n : ZMod q.val) = a) := by
  classical
  ext n
  simp only [mem_countSampleSet, positionSet, Finset.mem_filter, Finset.mem_Icc]
  tauto

open scoped Classical in
private theorem sample_real (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (h : (countSampleSet N q a I).Nonempty) (E : Set ℕ) :
    (countSampleLaw N q a I).toMeasure.real E =
      (((countSampleSet N q a I).filter (· ∈ E)).card : ℝ) /
        ((countSampleSet N q a I).card : ℝ) := by
  classical
  unfold countSampleLaw CountModelSpec.countSampleLaw
  erw [dite_eq_left h]
  change (Measure.uniformOfFinset (countSampleSet N q a I) E).toReal = _
  simp only [Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    ENNReal.toReal_natCast]

/-- Combine the fixed progression and the constraints at distinct primes into one class. -/
private theorem joint_residue_class (q : ℕ+) (a : ZMod q.val) (T : Finset Nat.Primes)
    (R : PrimeResidues) (hT : ∀ p ∈ T, ¬ p.val ∣ q.val) :
    ∃ b : ZMod (q.val * ∏ p ∈ T, p.val), ∀ n : ℕ,
      (n : ZMod (q.val * ∏ p ∈ T, p.val)) = b ↔
        (n : ZMod q.val) = a ∧ ∀ p ∈ T, (n : ZMod p.val) = R p := by
  classical
  let m : Option T → ℕ := fun i => i.elim q.val (fun p => p.val.val)
  let d : (i : Option T) → ZMod (m i)
    | none => a
    | some p => R p.val
  let : ∀ i, NeZero (m i) := fun i => ⟨by
    cases i with
    | none => exact q.ne_zero
    | some p => exact p.val.prop.ne_zero⟩
  have hm : Pairwise (fun i j => (m i).Coprime (m j)) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some p => exact (p.val.prop.coprime_iff_not_dvd.mpr (hT p p.prop)).symm
    | some p =>
      cases j with
      | none => exact p.val.prop.coprime_iff_not_dvd.mpr (hT p p.prop)
      | some p' =>
        apply (Nat.coprime_primes p.val.prop p'.val.prop).mpr
        intro he
        exact hij (congrArg some (Subtype.ext (Subtype.ext he)))
  obtain ⟨e, he⟩ := ResidueLimits.coprimeCRT m hm
  let b := e.symm d
  have hb (n : ℕ) : (n : ZMod (∏ i, m i)) = b ↔ ∀ i, (n : ZMod (m i)) = d i := by
    have hc (i : Option T) : e (n : ZMod (∏ i, m i)) i = (n : ZMod (m i)) := by
      rw [he, map_natCast]
    constructor
    · intro hn i
      rw [← hc, hn, RingEquiv.apply_symm_apply]
    · intro hn
      apply e.injective
      rw [RingEquiv.apply_symm_apply]
      funext i
      rw [hc, hn i]
  have hp : (∏ i, m i) = q.val * ∏ p ∈ T, p.val := by
    rw [Fintype.prod_option]
    congr 1
    exact Finset.prod_coe_sort T (f := fun p : Nat.Primes => p.val)
  have hc (n : ℕ) : (∀ i, (n : ZMod (m i)) = d i) ↔
      (n : ZMod q.val) = a ∧ ∀ p ∈ T, (n : ZMod p.val) = R p := by
    constructor
    · intro h
      exact ⟨h none, fun p hP => h (some ⟨p,hP⟩)⟩
    · intro h i
      cases i with
      | none => exact h.1
      | some p => exact h.2 p p.prop
  rw [← hp]
  exact ⟨b, fun n => (hb n).trans (hc n)⟩

private abbrev PrimeTest := Σ p : Nat.Primes, ZMod p.val

private def testPrimes (L : List PrimeTest) : Finset Nat.Primes := by
  classical
  exact (L.map Sigma.fst).toFinset

private theorem mem_testPrimes (L : List PrimeTest) (p : Nat.Primes) :
    p ∈ testPrimes L ↔ ∃ x ∈ L, x.1 = p := by
  simp [testPrimes]

private theorem cylinder_consistent (L : List PrimeTest) (R : PrimeResidues)
    (hR : R ∈ modelCylinder L) :
    modelCylinder L = Set.pi (testPrimes L : Set Nat.Primes) (fun p => {R p}) := by
  ext U
  constructor
  · intro h p hp
    obtain ⟨⟨t,b⟩, ht, rfl⟩ := (mem_testPrimes L p).mp hp
    exact (h ⟨t,b⟩ ht).trans (hR ⟨t,b⟩ ht).symm
  · intro h x hx
    exact (h x.1 ((mem_testPrimes L x.1).mpr ⟨x,hx,rfl⟩)).trans (hR x hx)

private theorem modelCylinder_real (L : List PrimeTest) {R : PrimeResidues}
    (hR : R ∈ modelCylinder L) :
    independentPrimeResidues.toMeasure.real (modelCylinder L) =
      (1 : ℝ) / (↑(∏ p ∈ testPrimes L, p.val) : ℝ) := by
  rw [cylinder_consistent L R hR]
  change (Measure.infinitePi (fun p => (uniformPrimeResidue p).toMeasure)
    (Set.pi (testPrimes L : Set Nat.Primes) (fun p => {R p}))).toReal = _
  rw [Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.singleton _)]
  rw [ENNReal.toReal_prod, one_div, Nat.cast_prod, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro p _
  change ((uniformPrimeResidue p).toMeasure {R p}).toReal = _
  rw [uniformPrimeResidue_singleton, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem residueCylinderComparisonWithSize (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (hI : Set.OrdConnected I) (hsub : I ⊆ Set.Ioo 0 1)
    (hex : ∃ u ∈ I, ∃ v ∈ I, u < v) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      δ * N ≤ ((countSampleSet N q a I).card : ℝ) ∧
      (countSampleSet N q a I).Nonempty ∧
      ∀ L : List PrimeTest, (∀ x ∈ L, ¬ x.1.val ∣ q.val) →
        |(countSampleLaw N q a I).toMeasure.real (integerCylinder L) -
          independentPrimeResidues.toMeasure.real (modelCylinder L)| ≤ C / N := by
  classical
  obtain ⟨u,hu,v,hv,huv⟩ := hex
  let δ := (v-u) / (4 * (q.val : ℝ))
  have hq : (0 : ℝ) < q.val := by exact_mod_cast q.pos
  have hδ : 0 < δ := div_pos (sub_pos.mpr huv) (by positivity)
  obtain ⟨M,hM⟩ := exists_nat_gt (1/δ)
  refine ⟨δ, 2/δ, hδ, by positivity, ?_⟩
  filter_upwards [positionSet_growth I hI hsub u v hu hv huv, eventually_ge_atTop M]
    with N ⟨hN,hP,hgrow⟩ hNM
  obtain ⟨A,B,hAB⟩ := positionSet_interval N I hI hN hP
  let P := Finset.Icc A B
  change positionSet N I = P at hAB
  rw [hAB] at hgrow
  have hs : countSampleSet N q a I = P.filter (fun n : ℕ => (n : ZMod q.val) = a) := by
    rw [sample_filter, hAB]
  have herr : |((countSampleSet N q a I).card : ℝ) - (P.card : ℝ) / q.val| ≤ 1 := by
    rw [hs]
    exact interval_residue_error q.val A B a
  have hNreal : (0 : ℝ) < N := by exact_mod_cast hN
  have hlarge : 1 < δ * N := by
    have hm : 1 / δ < (N : ℝ) := hM.trans_le (by exact_mod_cast hNM)
    simpa [mul_comm] using (div_lt_iff₀ hδ).mp hm
  have hlower' : 2 * (δ * N) ≤ (P.card : ℝ) / q.val := by
    apply (le_div_iff₀ hq).mpr
    calc
      2 * (δ * N) * (q.val : ℝ) = (v-u)/2 * N := by dsimp [δ]; field_simp; ring
      _ ≤ _ := hgrow
  have hlower : δ * N ≤ ((countSampleSet N q a I).card : ℝ) := by
    have := (abs_le.mp herr).1
    linarith
  have hcell : (countSampleSet N q a I).Nonempty := Finset.card_pos.mp (by
    exact_mod_cast (show 0 < ((countSampleSet N q a I).card : ℝ) by linarith))
  refine ⟨hlower, hcell, ?_⟩
  intro L hL
  by_cases h : (modelCylinder L).Nonempty
  · obtain ⟨R,hR⟩ := h
    let D := ∏ p ∈ testPrimes L, p.val
    have hD : 0 < D := Finset.prod_pos (fun p _ => p.prop.pos)
    let : NeZero (q.val * D) := ⟨mul_ne_zero q.ne_zero (ne_of_gt hD)⟩
    obtain ⟨b,hb⟩ := joint_residue_class q a (testPrimes L) R
      (fun p hp => by obtain ⟨x,hx,rfl⟩ := (mem_testPrimes L p).mp hp; exact hL x hx)
    have hcyl : (countSampleSet N q a I).filter (· ∈ integerCylinder L) =
        P.filter (fun n : ℕ => (n : ZMod (q.val * D)) = b) := by
      ext n
      rw [Finset.mem_filter, hs, Finset.mem_filter, Finset.mem_filter, hb, ← and_assoc]
      change (n ∈ P ∧ (↑n : ZMod q.val) = a) ∧
        (fun p : Nat.Primes => (n : ZMod p.val)) ∈ modelCylinder L ↔ _
      rw [cylinder_consistent L R hR]
      rfl
    rw [sample_real N q a I hcell, hcyl, modelCylinder_real L hR]
    let X : ℝ := ((P.filter (fun n : ℕ => (n : ZMod (q.val * D)) = b)).card : ℝ)
    let Y : ℝ := ((countSampleSet N q a I).card : ℝ)
    let Z : ℝ := (P.card : ℝ) / q.val
    have hY : 0 < Y := by dsimp [Y]; exact_mod_cast hcell.card_pos
    have hDreal : (0 : ℝ) < D := by exact_mod_cast hD
    have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
    have hXZ : |X - Z / (D : ℝ)| ≤ 1 := by
      simpa only [X, Z, Nat.cast_mul, div_div] using interval_residue_error (q.val * D) A B b
    have hdiff : |X - Y / (D : ℝ)| ≤ 2 := calc
      _ = |(X - Z / (D : ℝ)) + (-(Y - Z) / (D : ℝ))| := by congr 1; ring
      _ ≤ |X - Z / (D : ℝ)| + |-(Y - Z) / (D : ℝ)| := abs_add_le _ _
      _ ≤ 1 + 1 := by
        rw [abs_div, abs_neg, abs_of_pos hDreal]
        exact add_le_add hXZ ((div_le_iff₀ hDreal).mpr (by simpa using herr.trans hD1))
      _ = 2 := by norm_num
    change |X / Y - 1 / (D : ℝ)| ≤ 2 / δ / N
    rw [show X / Y - 1 / (D : ℝ) = (X - Y / (D : ℝ)) / Y by field_simp,
      abs_div, abs_of_pos hY, div_div]
    exact (div_le_div_of_nonneg_right hdiff hY.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (mul_pos hδ hNreal) hlower)
  · have hempty : modelCylinder L = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    have hempty' : integerCylinder L = ∅ := by
      apply Set.not_nonempty_iff_eq_empty.mp
      rintro ⟨n,hn⟩
      exact h ⟨fun p => (n : ZMod p.val), hn⟩
    rw [hempty, hempty']
    simp only [measureReal_empty, sub_zero, abs_zero]
    positivity

theorem residueCylinderComparison : residueCylinderComparisonStatement := by
  intro q a I hI hsub hcell
  obtain ⟨_, C, _, hC, h⟩ := residueCylinderComparisonWithSize q a I hI hsub hcell
  exact ⟨C,hC,h.mono (fun _ hN => hN.2)⟩

/-- A finite weighted sum of cylinder indicators. Lists retain repeated summands,
so multiplication expands ordered prime choices with their full multiplicities. -/
private abbrev Expansion := List (ℝ × List PrimeTest)

private def testValue (R : PrimeResidues) (L : List PrimeTest) : ℝ :=
  Set.indicator (modelCylinder L) (fun _ => 1) R

private def expansionValue (E : Expansion) (R : PrimeResidues) : ℝ :=
  (E.map (fun w => w.1 * testValue R w.2)).sum

private def expansionWeight (E : Expansion) : ℝ := (E.map (fun w => |w.1|)).sum

private def allowed (q : ℕ+) (E : Expansion) : Prop :=
  ∀ w ∈ E, ∀ p ∈ w.2, ¬ p.1.val ∣ q.val

private def expandMul (E F : Expansion) : Expansion :=
  E.flatMap fun e => F.map fun f => (e.1 * f.1, e.2 ++ f.2)

private theorem testValue_append (R : PrimeResidues) (L K : List PrimeTest) :
    testValue R (L ++ K) = testValue R L * testValue R K := by
  classical
  have he : R ∈ modelCylinder (L ++ K) ↔ R ∈ modelCylinder L ∧ R ∈ modelCylinder K := by
    simp only [modelCylinder, Set.mem_ofPred_eq, List.mem_append]
    constructor
    · exact fun h => ⟨fun a ha => h a (Or.inl ha), fun a ha => h a (Or.inr ha)⟩
    · exact fun h a ha => ha.elim (h.1 a) (h.2 a)
  by_cases hL : R ∈ modelCylinder L <;> by_cases hK : R ∈ modelCylinder K <;>
    simp [testValue, he, hL, hK]

private theorem expansionValue_append (E F : Expansion) (R : PrimeResidues) :
    expansionValue (E ++ F) R = expansionValue E R + expansionValue F R := by
  simp [expansionValue]

private theorem expansionWeight_append (E F : Expansion) :
    expansionWeight (E ++ F) = expansionWeight E + expansionWeight F := by
  simp [expansionWeight]

private theorem expansionValue_mul (E F : Expansion) (R : PrimeResidues) :
    expansionValue (expandMul E F) R = expansionValue E R * expansionValue F R := by
  induction E with
  | nil => simp [expandMul, expansionValue]
  | cons e E ih =>
    change expansionValue ((F.map (fun f => (e.1 * f.1, e.2 ++ f.2))) ++ expandMul E F) R = _
    rw [expansionValue_append, ih]
    have hs : expansionValue (F.map (fun f => (e.1 * f.1, e.2 ++ f.2))) R =
        (e.1 * testValue R e.2) * expansionValue F R := by
      clear ih
      induction F with
      | nil => simp [expansionValue]
      | cons f F ih =>
        simp only [List.map_cons, expansionValue, List.sum_cons, testValue_append] at *
        rw [ih]
        ring
    rw [hs]
    simp only [expansionValue, List.map_cons, List.sum_cons]
    ring

private theorem expansionWeight_nonneg (E : Expansion) : 0 ≤ expansionWeight E := by
  induction E with
  | nil => simp [expansionWeight]
  | cons e E ih =>
    exact add_nonneg (abs_nonneg _) ih

private theorem expansionValue_bound (E : Expansion) (R : PrimeResidues) :
    |expansionValue E R| ≤ expansionWeight E := by
  classical
  induction E with
  | nil => simp [expansionValue, expansionWeight]
  | cons w E ih =>
    change |w.1 * testValue R w.2 + expansionValue E R| ≤ |w.1| + expansionWeight E
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    by_cases h : R ∈ modelCylinder w.2 <;> simp [testValue, h]

private theorem expansionWeight_mul (E F : Expansion) :
    expansionWeight (expandMul E F) = expansionWeight E * expansionWeight F := by
  induction E with
  | nil => simp [expandMul, expansionWeight]
  | cons e E ih =>
    change expansionWeight ((F.map (fun f => (e.1 * f.1, e.2 ++ f.2))) ++ expandMul E F) = _
    rw [expansionWeight_append, ih]
    have hs : expansionWeight (F.map (fun f => (e.1 * f.1, e.2 ++ f.2))) =
        |e.1| * expansionWeight F := by
      clear ih
      induction F with
      | nil => simp [expansionWeight]
      | cons f F ih =>
        simp only [expansionWeight, List.map_cons, List.sum_cons, abs_mul] at *
        rw [ih, mul_add]
    rw [hs]
    simp only [expansionWeight, List.map_cons, List.sum_cons, add_mul]

private theorem allowed_mul {q : ℕ+} {E F : Expansion}
    (hE : allowed q E) (hF : allowed q F) : allowed q (expandMul E F) := by
  intro w hw p hp
  simp only [expandMul, List.mem_flatMap, List.mem_map] at hw
  obtain ⟨e,he,f,hf,rfl⟩ := hw
  exact (List.mem_append.mp hp).elim (hE e he p) (hF f hf p)

private theorem measurable_modelCylinder (L : List PrimeTest) : MeasurableSet (modelCylinder L) := by
  induction L with
  | nil => simp [modelCylinder]
  | cons a L ih =>
    have h : modelCylinder (a :: L) = (fun R : PrimeResidues => R a.1) ⁻¹' {a.2} ∩ modelCylinder L := by
      ext R
      simp only [modelCylinder, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_singleton_iff, List.mem_cons]
      exact ⟨fun h => ⟨h a (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩,
        fun h b hb => hb.elim (fun he => he ▸ h.1) (h.2 b)⟩
    rw [h]
    exact (measurable_pi_apply _ (MeasurableSet.singleton _)).inter ih

private theorem expansion_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → PrimeResidues)
    (hm : ∀ L, MeasurableSet (f ⁻¹' modelCylinder L)) (E : Expansion) :
    (∫ x, expansionValue E (f x) ∂μ) =
      (E.map (fun w => w.1 * μ.real (f ⁻¹' modelCylinder w.2))).sum := by
  have hfun (L : List PrimeTest) :
      (fun x => testValue (f x) L) =
        Set.indicator (f ⁻¹' modelCylinder L) (fun _ => (1 : ℝ)) := rfl
  have hint (E : Expansion) : Integrable (fun x => expansionValue E (f x)) μ := by
    induction E with
    | nil => simp [expansionValue]
    | cons w E ih =>
      have hj : Integrable (fun x => testValue (f x) w.2) μ := by
        rw [hfun]
        exact (integrable_const _).indicator (hm _)
      exact (hj.const_mul w.1).add ih
  induction E with
  | nil => simp [expansionValue]
  | cons w E ih =>
    change (∫ x, w.1 * testValue (f x) w.2 + expansionValue E (f x) ∂μ) =
      w.1 * μ.real (f ⁻¹' modelCylinder w.2) + _
    have hj : Integrable (fun x => testValue (f x) w.2) μ := by
      rw [hfun]
      exact (integrable_const _).indicator (hm _)
    have hi : (∫ x, testValue (f x) w.2 ∂μ) = μ.real (f ⁻¹' modelCylinder w.2) := by
      rw [hfun]
      exact integral_indicator_one (hm _)
    rw [integral_add (hj.const_mul _) (hint E), ih, integral_const_mul, hi]
    rfl

private theorem expansion_comparison (N : ℕ) (q : ℕ+) (a : ZMod q.val) (I : Set ℝ)
    (D : ℝ)
    (hc : ∀ L : List PrimeTest, (∀ x ∈ L, ¬x.1.val ∣ q.val) →
      |(countSampleLaw N q a I).toMeasure.real (integerCylinder L) -
        independentPrimeResidues.toMeasure.real (modelCylinder L)| ≤ D)
    (E : Expansion) (hE : allowed q E) :
    |(∫ n : ℕ, expansionValue E (fun p => (n : ZMod p.val)) ∂(countSampleLaw N q a I).toMeasure) -
      ∫ R, expansionValue E R ∂independentPrimeResidues.toMeasure| ≤ expansionWeight E * D := by
  have hm := expansion_integral independentPrimeResidues.toMeasure id
    (fun L => by simpa using measurable_modelCylinder L) E
  simp only [id_eq, Set.preimage_id_eq] at hm
  rw [expansion_integral _ (fun (n : ℕ) p => (n : ZMod p.val))
      (fun _ => MeasurableSet.of_discrete), hm]
  clear hm
  change |(E.map (fun w => w.1 * (countSampleLaw N q a I).toMeasure.real
    (integerCylinder w.2))).sum -
      (E.map (fun w => w.1 * independentPrimeResidues.toMeasure.real
        (modelCylinder w.2))).sum| ≤ _
  induction E with
  | nil => simp [expansionWeight]
  | cons w E ih =>
    simp only [List.map_cons, List.sum_cons]
    have htail : allowed q E := fun z hz => hE z (List.mem_cons_of_mem _ hz)
    have hhead := hc w.2 (hE w List.mem_cons_self)
    rw [add_sub_add_comm, ← mul_sub]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ |w.1| * D + expansionWeight E * D := by
        rw [abs_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hhead (abs_nonneg _)) (ih htail)
      _ = _ := (add_mul _ _ _).symm

private def expandSum {ι : Type*} (U : Finset ι) (e : ι → Expansion) : Expansion :=
  U.toList.flatMap e

private theorem expansionValue_sum {ι : Type*} (U : Finset ι) (e : ι → Expansion)
    (R : PrimeResidues) :
    expansionValue (expandSum U e) R = ∑ i ∈ U, expansionValue (e i) R := by
  rw [← Finset.sum_map_toList]
  unfold expandSum
  generalize U.toList = L
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, expansionValue_append, ih]

private theorem expansionWeight_sum {ι : Type*} (U : Finset ι) (e : ι → Expansion) :
    expansionWeight (expandSum U e) = ∑ i ∈ U, expansionWeight (e i) := by
  rw [← Finset.sum_map_toList]
  unfold expandSum
  generalize U.toList = L
  induction L with
  | nil => rfl
  | cons a L ih => simp [List.flatMap_cons, expansionWeight_append, ih]

private theorem allowed_sum {ι : Type*} (q : ℕ+) (U : Finset ι) (e : ι → Expansion)
    (h : ∀ i ∈ U, allowed q (e i)) : allowed q (expandSum U e) := by
  intro w hw p hp
  obtain ⟨i,hi,hw⟩ := List.mem_flatMap.mp hw
  exact h i (Finset.mem_toList.mp hi) w hw p hp

private def primitiveRoot (s : ℚ) (p : Nat.Primes) : ZMod p.val :=
  - (ScaleReadingsSpec.primitiveIntercept s : ZMod p.val) /
    ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ZMod p.val)

private theorem primitiveRoot_test (s : ℚ) (p : Nat.Primes)
    (hs : ¬p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ)) (R : PrimeResidues) :
    testValue R [⟨p,primitiveRoot s p⟩] = modelPrimeHit s p R := by
  classical
  let : Fact p.val.Prime := ⟨p.prop⟩
  let A : ZMod p.val := ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ZMod p.val)
  let b : ZMod p.val := (ScaleReadingsSpec.primitiveIntercept s : ZMod p.val)
  have hA : A ≠ 0 := fun h => hs ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have he : A * R p + b = 0 ↔ R p = -b / A := by
    rw [add_eq_zero_iff_eq_neg, eq_div_iff hA, mul_comm A]
  rw [modelPrimeHit_eq]
  have hm : R ∈ modelCylinder [⟨p,primitiveRoot s p⟩] ↔
      R p = primitiveRoot s p := by simp [modelCylinder]
  have hc : R ∈ modelCylinder [⟨p,primitiveRoot s p⟩] ↔ A * R p + b = 0 :=
    hm.trans he.symm
  by_cases hz : A * R p + b = 0
  · have hh := hc.mpr hz
    exact (Set.indicator_of_mem hh _).trans (ite_eq_left hz).symm
  · have hh := fun h => hz (hc.mp h)
    exact (Set.indicator_of_notMem hh _).trans (ite_eq_right hz).symm

private theorem modelPrimeHit_nat (s : ℚ) (p : Nat.Primes) (n : ℕ) :
    modelPrimeHit s p (fun p => (n : ZMod p.val)) = primitivePrimeHit s p n := by
  rw [modelPrimeHit_eq]
  unfold primitivePrimeHit CountModelSpec.primitivePrimeHit
  simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd, ScaleReadingsSpec.primitiveArgument,
    Int.cast_add, Int.cast_mul, Int.cast_natCast]

private def hitExpansion (s : ℚ) (p : Nat.Primes) (w : ℝ) : Expansion :=
  [(w, [⟨p, primitiveRoot s p⟩])]

private def centeredExpansion (s : ℚ) (p : Nat.Primes) (w : ℝ) : Expansion :=
  hitExpansion s p w ++ [(-(w / (p.val : ℝ)), [])]

private theorem hitExpansion_value (s : ℚ) (p : Nat.Primes) (w : ℝ)
    (hs : ¬p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ)) (R : PrimeResidues) :
    expansionValue (hitExpansion s p w) R = w * modelPrimeHit s p R := by
  simp [hitExpansion, expansionValue, primitiveRoot_test s p hs R]

private theorem centeredExpansion_value (s : ℚ) (p : Nat.Primes) (w : ℝ)
    (hs : ¬p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ)) (R : PrimeResidues) :
    expansionValue (centeredExpansion s p w) R = w * (modelPrimeHit s p R - 1 / (p.val : ℝ)) := by
  rw [centeredExpansion, expansionValue_append, hitExpansion_value _ _ _ hs]
  have he : testValue R [] = 1 := by simp [testValue, modelCylinder]
  simp [expansionValue, he, div_eq_mul_inv, sub_eq_add_neg]
  ring

private theorem centeredExpansion_weight (s : ℚ) (p : Nat.Primes) (w : ℝ) :
    expansionWeight (centeredExpansion s p w) ≤ 2 * |w| := by
  have hp : (1 : ℝ) ≤ p.val := by exact_mod_cast p.prop.pos
  simp only [centeredExpansion, hitExpansion, expansionWeight, List.cons_append,
    List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    abs_neg, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ p.val by positivity), two_mul]
  exact add_le_add_right ((div_le_iff₀ (by positivity : 0 < (p.val : ℝ))).mpr
    (le_mul_of_one_le_right (abs_nonneg _) hp)) _

private theorem hitExpansion_allowed (s : ℚ) (p : Nat.Primes) (q : ℕ+) (w : ℝ)
    (hp : ¬p.val ∣ q.val) : allowed q (hitExpansion s p w) := by
  intro e he t ht
  simp only [hitExpansion, List.mem_singleton] at he
  subst e
  obtain rfl := List.mem_singleton.mp ht
  exact hp

private theorem centeredExpansion_allowed (s : ℚ) (p : Nat.Primes) (q : ℕ+) (w : ℝ)
    (hp : ¬p.val ∣ q.val) : allowed q (centeredExpansion s p w) := by
  intro e he t ht
  rcases List.mem_append.mp he with he | he
  · exact hitExpansion_allowed s p q w hp e he t ht
  · obtain rfl := List.mem_singleton.mp he
    exact nomatch ht

private theorem prime_finset_card_le (T : Finset Nat.Primes) (y : ℝ)
    (hy : 0 ≤ y) (hT : ∀ p ∈ T, (p.val : ℝ) ≤ y) : (T.card : ℝ) ≤ y := by
  classical
  have hc : T.card ≤ (Finset.range ⌊y⌋₊).card := by
    apply Finset.card_le_card_of_injOn (fun p : Nat.Primes => p.val - 1)
    · intro p hp
      change p.val - 1 ∈ Finset.range ⌊y⌋₊
      have h := Nat.le_floor (hT p hp)
      have := p.prop.pos
      exact Finset.mem_range.mpr (by omega)
    · intro p _ t _ h
      apply Subtype.ext
      have := p.prop.pos
      have := t.prop.pos
      change p.val - 1 = t.val - 1 at h
      omega
  rw [Finset.card_range] at hc
  exact (show (T.card : ℝ) ≤ ⌊y⌋₊ by exact_mod_cast hc).trans (Nat.floor_le hy)

private theorem reciprocal_lower (N : ℕ) (hN : 2 ≤ N) :
    (1 : ℝ) / 2 ≤ CountRowsSpec.countPrimeReciprocalSum N := by
  unfold CountRowsSpec.countPrimeReciprocalSum
  have h := Finset.single_le_sum (f := fun p : ℕ => (1 : ℝ) / p)
    (s := (Finset.range (N+1)).filter Nat.Prime) (a := 2)
    (fun p _ => by positivity)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩)
  exact h

private theorem reciprocal_eq_primesUpTo (N : ℕ) :
    CountRowsSpec.countPrimeReciprocalSum N =
      ∑ p ∈ LocalUniformity.primesUpTo (N : ℝ), (1 : ℝ) / p := by
  unfold CountRowsSpec.countPrimeReciprocalSum LocalUniformity.primesUpTo
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, Nat.floor_natCast]
  exact ⟨fun ⟨h,hp⟩ => ⟨⟨hp.pos, by omega⟩,hp⟩, fun ⟨h,hp⟩ => ⟨by omega,hp⟩⟩

private theorem reciprocal_le_log :
    ∀ᶠ N : ℕ in atTop, CountRowsSpec.countPrimeReciprocalSum N ≤ Real.log (N : ℝ) := by
  obtain ⟨b,c,hc,h⟩ := PrimeEstimates.reciprocalMertens
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1/2 by norm_num))
  filter_upwards [eventually_ge_atTop (3 : ℕ),
    hlog.eventually_ge_atTop (max 1 (2 * (b+c))), hlog.eventually hsmall]
    with N hN ht ht'
  let t := Real.log (N : ℝ)
  change max 1 (2 * (b+c)) ≤ t at ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hm := (abs_le.mp (h (N : ℝ) (by exact_mod_cast hN))).2
  rw [← reciprocal_eq_primesUpTo] at hm
  change CountRowsSpec.countPrimeReciprocalSum N - Real.log t - b ≤ c / t at hm
  have hlogLE : Real.log t ≤ 1/2 * t := by
    change ‖Real.log t‖ ≤ 1/2 * ‖t‖ at ht'
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0.le] at ht'
    exact (le_abs_self _).trans ht'
  have hdiv : c / t ≤ c := (div_le_iff₀ ht0).2 (le_mul_of_one_le_right hc ht1)
  have hb := (le_max_right (1 : ℝ) (2 * (b+c))).trans ht
  linarith

/-- The logarithm of the band endpoint is bounded by a constant times
`log (log N)`, while the logarithm of the truncation is at least `(log N) ^ (3/4)`
for sufficiently large `N`. -/
private theorem band_below_truncation (θ : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      (BitDataSpec.bitBase N) ^ Real.exp θ ≤ countTruncationLevel N := by
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 3/4 by norm_num)).bound
    (show 0 < (Real.exp θ)⁻¹ from inv_pos.mpr (Real.exp_pos _))
  filter_upwards [eventually_ge_atTop (2 : ℕ), hlog.eventually_ge_atTop 3,
    hlog.eventually hsmall, reciprocal_le_log] with N hN hlog3 hsmall hBle
  let t := Real.log (N : ℝ)
  let B := CountRowsSpec.countPrimeReciprocalSum N
  have hB : 0 < B := (by norm_num : (0 : ℝ) < 1/2).trans_le (reciprocal_lower N hN)
  have ht : 0 < t := (by norm_num : (0 : ℝ) < 3).trans_le hlog3
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hquarter : B ^ (1/4 : ℝ) ≤ t ^ (1/4 : ℝ) :=
    Real.rpow_le_rpow hB.le hBle (by norm_num)
  have hdivide : t ^ (3/4 : ℝ) ≤ t * (1 / B ^ (1/4 : ℝ)) := calc
    _ = t / t ^ (1/4 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one t]
      rw [← Real.rpow_sub ht]
      norm_num
    _ ≤ t / B ^ (1/4 : ℝ) := div_le_div_of_nonneg_left ht.le (by positivity) hquarter
    _ = _ := by ring
  have hlogle : Real.log t * Real.exp θ ≤ t ^ (3/4 : ℝ) := by
    change ‖Real.log t‖ ≤ (Real.exp θ)⁻¹ * ‖t ^ (3/4 : ℝ)‖ at hsmall
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ t)),
      abs_of_nonneg (by positivity : 0 ≤ t ^ (3/4 : ℝ)), ← div_eq_inv_mul] at hsmall
    exact (le_div_iff₀ (Real.exp_pos _)).1 hsmall
  change (max 3 t) ^ Real.exp θ ≤ CountModelSpec.countTruncationLevel N
  rw [max_eq_right hlog3, CountModelSpec.countTruncationLevel, ite_eq_left hB]
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_rpow ht, Real.log_rpow hNr]
  change Real.exp θ * Real.log t ≤ (1 / B ^ (1/4 : ℝ)) * t
  rw [mul_comm (Real.exp θ), mul_comm (1 / B ^ (1/4 : ℝ))]
  exact hlogle.trans hdivide

private abbrev bandPrimes (θ : ℝ) (N : ℕ) :=
  (CountRowsSpec.poissonPrimeBand θ N).subtype Nat.Prime

private theorem band_prime_bounds (θ : ℝ) (N : ℕ) (p : Nat.Primes) (hp : p ∈ bandPrimes θ N) :
    BitDataSpec.bitBase N < (p.val : ℝ) ∧
      (p.val : ℝ) ≤ (BitDataSpec.bitBase N) ^ Real.exp θ := by
  have hh := Finset.mem_subtype.mp hp
  unfold CountRowsSpec.poissonPrimeBand BitDataSpec.primeBand at hh
  rcases Finset.mem_filter.mp hh with ⟨hr,_,hl⟩
  have hpos : 0 ≤ (BitDataSpec.bitBase N) ^ Real.exp θ :=
    Real.rpow_nonneg ((by norm_num : (0 : ℝ) ≤ 3).trans (le_max_left _ _)) _
  have hle := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  exact ⟨hl, (show (p.val : ℝ) ≤ ⌊(BitDataSpec.bitBase N) ^ Real.exp θ⌋₊ by
    exact_mod_cast hle).trans (Nat.floor_le hpos)⟩

private theorem band_allowed_eventually (q : ℕ+) (S : Finset ℚ) (θ : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ p ∈ bandPrimes θ N,
      ¬p.val ∣ q.val ∧ ∀ s ∈ S, ¬p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ) := by
  let M := max q.val (S.sup (fun s => (ScaleReadingsSpec.primitiveSlope s : ℕ)))
  have ht : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (M : ℝ)] with N hN p hp
  have hlt : (M : ℝ) < p.val := (hN.trans (le_max_right _ _)).trans_lt (band_prime_bounds θ N p hp).1
  have hlt' : M < p.val := by exact_mod_cast hlt
  refine ⟨fun h => ?_, fun s hs h => ?_⟩
  · exact (not_le_of_gt ((le_max_left _ _).trans_lt hlt')) (Nat.le_of_dvd q.pos h)
  · have hh : (ScaleReadingsSpec.primitiveSlope s : ℕ) ≤ M :=
      (Finset.le_sup (f := fun s => (ScaleReadingsSpec.primitiveSlope s : ℕ)) hs).trans
        (le_max_right _ _)
    exact (not_le_of_gt (hh.trans_lt hlt')) (Nat.le_of_dvd (ScaleReadingsSpec.primitiveSlope s).pos h)

private def factorExpansion (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) : Expansion :=
  match f with
  | .inl v =>
    expandSum (retainedCountPrimes N q S (if omitBand then some θ else none)) fun p =>
      expandSum S fun s => centeredExpansion s p (v s / Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N))
  | .inr s => expandSum (bandPrimes θ N) fun p => hitExpansion s p 1

private def factorBound (S : Finset ℚ) (f : (ℚ → ℝ) ⊕ ℚ) : ℝ :=
  match f with
  | .inl v => ∑ s ∈ S, 4 * |v s|
  | .inr _ => 1

private theorem factorBound_nonneg (S : Finset ℚ) (f : (ℚ → ℝ) ⊕ ℚ) :
    0 ≤ factorBound S f := by
  cases f <;> unfold factorBound
  · exact Finset.sum_nonneg (fun _ _ => by positivity)
  · positivity

private theorem modelFactor_expansion (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (R : PrimeResidues)
    (hband : ∀ p ∈ bandPrimes θ N, ∀ s, f = .inr s →
      ¬p.val ∣ (ScaleReadingsSpec.primitiveSlope s : ℕ)) :
    expansionValue (factorExpansion N q S θ omitBand f) R = modelFactor N q S θ omitBand f R := by
  classical
  cases f with
  | inl v =>
    simp only [factorExpansion, modelFactor, expansionValue_sum,
      CountModelSpec.modelTruncatedCountSum, CountModelSpec.modelPrimeContribution,
      CountModelSpec.countPrimeContribution, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    apply Finset.sum_congr rfl
    intro s hs
    have hps := (mem_retainedCountPrimes.mp hp).2.1.2.1 s hs
    rw [centeredExpansion_value s p _ hps]
    unfold modelPrimeHit CountModelSpec.modelPrimeHit
    ring
  | inr s =>
    simp only [factorExpansion, modelFactor, expansionValue_sum,
      CountModelSpec.modelPoissonPrimeCount, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p hp
    rw [hitExpansion_value s p 1 (hband p hp s rfl), one_mul]
    simp [modelPrimeHit, CountModelSpec.modelPrimeHit, CountModelSpec.primitivePrimeHit,
      Nat.cast_ite]

open scoped Classical in
private theorem integerFactor_model (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (n : ℕ) :
    integerFactor N q S θ omitBand f n =
      if ∀ s, f = .inr s → 0 < ScaleReadingsSpec.primitiveArgument s n then
        modelFactor N q S θ omitBand f (fun p => (n : ZMod p.val)) else 0 := by
  classical
  cases f with
  | inl v =>
    have hg : ∀ s, (Sum.inl v : (ℚ → ℝ) ⊕ ℚ) = .inr s →
        0 < ScaleReadingsSpec.primitiveArgument s n := fun _ h => nomatch h
    rw [ite_eq_left hg]
    simp only [modelFactor, integerFactor, CountModelSpec.modelTruncatedCountSum,
      CountModelSpec.truncatedCountSum, CountModelSpec.modelPrimeContribution,
      CountModelSpec.countPrimeContribution]
    congr 1
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (fun x : ℝ => v s * (x - 1 / (p.val : ℝ))) (modelPrimeHit_nat s p n).symm
  | inr s =>
    have hc : (∀ t, (Sum.inr s : (ℚ → ℝ) ⊕ ℚ) = .inr t →
        0 < ScaleReadingsSpec.primitiveArgument t n) ↔
        0 < ScaleReadingsSpec.primitiveArgument s n :=
      ⟨fun h => h s rfl, fun h _ he => Sum.inr.inj he ▸ h⟩
    let z := ScaleReadingsSpec.primitiveArgument s n
    by_cases hz : 0 < z
    · rw [ite_eq_left (hc.mpr hz)]
      simp only [integerFactor, CoreSpec.signedExtension, modelFactor,
        CountRowsSpec.poissonPrimeCount, CountModelSpec.modelPoissonPrimeCount]
      have hz' : z.toNat ≠ 0 := by omega
      change (if 0 < z then (↑(if z.toNat = 0 then (0 : ℕ) else
          ∑ p ∈ CountRowsSpec.poissonPrimeBand θ N, if p ∣ z.toNat then (1 : ℕ) else 0) : ℝ)
          else 0) = _
      rw [ite_eq_left hz, ite_eq_right hz', Nat.cast_sum, Nat.cast_sum]
      let f' (p : ℕ) : ℝ :=
        ↑(if (p : ℤ) ∣ ScaleReadingsSpec.primitiveArgument s (↑(n : ZMod p).val : ℤ)
          then (1 : ℕ) else 0)
      change _ = ∑ p ∈ bandPrimes θ N, f' p.val
      have hp (p : ℕ) (hp : p ∈ CountRowsSpec.poissonPrimeBand θ N) : Nat.Prime p :=
        (Finset.mem_filter.mp hp).2.1
      rw [Finset.sum_subtype_of_mem f' hp]
      apply Finset.sum_congr rfl
      intro p hm
      let t : Nat.Primes := ⟨p,hp p hm⟩
      have hh := modelPrimeHit_nat s t n
      have hzCast : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz.le
      have hd : p ∣ z.toNat ↔ (p : ℤ) ∣ z := calc
        _ ↔ (p : ℤ) ∣ (z.toNat : ℤ) := Int.natCast_dvd_natCast.symm
        _ ↔ _ := by rw [hzCast]
      simp only [f', Nat.cast_ite, Nat.cast_one, Nat.cast_zero, hd]
      simpa only [modelPrimeHit, CountModelSpec.modelPrimeHit, CountModelSpec.primitivePrimeHit]
        using hh.symm
    · rw [ite_eq_right (fun h => hz (hc.mp h))]
      exact ite_eq_right hz

private theorem factorExpansion_allowed (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (hband : ∀ p ∈ bandPrimes θ N, ¬p.val ∣ q.val) :
    allowed q (factorExpansion N q S θ omitBand f) := by
  cases f with
  | inl v =>
    apply allowed_sum
    intro p hp
    apply allowed_sum
    intro s _
    exact centeredExpansion_allowed s p q _ (mem_retainedCountPrimes.mp hp).2.1.1
  | inr s =>
    apply allowed_sum
    intro p hp
    exact hitExpansion_allowed s p q 1 (hband p hp)

private theorem factorExpansion_bound (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool)
    (f : (ℚ → ℝ) ⊕ ℚ) (hN : 2 ≤ N)
    (hband : ∀ p ∈ bandPrimes θ N, (p.val : ℝ) ≤ countTruncationLevel N) :
    expansionWeight (factorExpansion N q S θ omitBand f) ≤ factorBound S f * countTruncationLevel N := by
  have hy : 0 ≤ countTruncationLevel N := by
    unfold countTruncationLevel CountModelSpec.countTruncationLevel
    split_ifs <;> positivity
  cases f with
  | inl v =>
    let d := Real.sqrt (CountRowsSpec.countPrimeReciprocalSum N)
    have hd : (1 : ℝ)/2 ≤ d := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [reciprocal_lower N hN]
    have hdpos : 0 < d := (by norm_num : (0 : ℝ) < 1/2).trans_le hd
    let P := retainedCountPrimes N q S (if omitBand then some θ else none)
    change expansionWeight (expandSum P fun p =>
      expandSum S fun s => centeredExpansion s p (v s / d)) ≤ _
    simp only [expansionWeight_sum]
    have hP := prime_finset_card_le P (countTruncationLevel N) hy
      (fun p hp => (mem_retainedCountPrimes.mp hp).1)
    calc
      _ ≤ ∑ _ ∈ P, factorBound S (.inl v) := by
        apply Finset.sum_le_sum
        intro p _
        apply Finset.sum_le_sum
        intro s _
        refine (centeredExpansion_weight _ _ _).trans ?_
        rw [abs_div, abs_of_pos hdpos]
        have hh : |v s| / d ≤ 2 * |v s| := (div_le_iff₀ hdpos).2 (by
          nlinarith [mul_nonneg (abs_nonneg (v s)) (sub_nonneg.mpr hd)])
        nlinarith
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ)]
        exact mul_le_mul_of_nonneg_left hP (factorBound_nonneg _ _)
  | inr s =>
    rw [factorExpansion, expansionWeight_sum]
    simp only [hitExpansion, expansionWeight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, abs_one,
      Finset.sum_const, nsmul_eq_mul, mul_one, factorBound, one_mul]
    exact prime_finset_card_le _ _ hy hband

private def momentExpansion (N : ℕ) (q : ℕ+) (S : Finset ℚ) (θ : ℝ) (omitBand : Bool) :
    List ((ℚ → ℝ) ⊕ ℚ) → Expansion
  | [] => [(1, [])]
  | f :: F => expandMul (factorExpansion N q S θ omitBand f) (momentExpansion N q S θ omitBand F)

theorem residueMixedMoments : residueMixedMomentsStatement := by
  classical
  intro q a I hI hsub hcell S θ _ omitBand F hF
  obtain ⟨δ,C,hδ,hC,hc⟩ := residueCylinderComparisonWithSize q a I hI hsub hcell
  let K := (F.map (factorBound S)).prod
  have hK : 0 ≤ K := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hx
    exact factorBound_nonneg S f
  let M := 1 + S.sup (fun s => (ScaleReadingsSpec.primitiveIntercept s).natAbs)
  have hpos (s : ℚ) (hs : s ∈ S) (n : ℕ) (hn : M ≤ n) :
      0 < ScaleReadingsSpec.primitiveArgument s n := by
    let b := ScaleReadingsSpec.primitiveIntercept s
    have hb : b.natAbs < n :=
      (Nat.lt_succ_of_le (Finset.le_sup (f := fun t =>
        (ScaleReadingsSpec.primitiveIntercept t).natAbs) hs)).trans_le (by simpa [M, Nat.add_comm] using hn)
    have hb' : (b.natAbs : ℤ) < n := by exact_mod_cast hb
    have hneg : -b ≤ (b.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -b))
    have ha : (1 : ℤ) ≤ ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ℤ) := by
      exact_mod_cast (ScaleReadingsSpec.primitiveSlope s).pos
    have hm : (n : ℤ) ≤ ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ℤ) * n :=
      le_mul_of_one_le_left (by positivity) ha
    change 0 < ((ScaleReadingsSpec.primitiveSlope s : ℕ) : ℤ) * n + b
    linarith
  let U : Set ℕ := {n | ∀ f ∈ F, ∀ s, f = .inr s → 0 < ScaleReadingsSpec.primitiveArgument s n}
  have hU : Uᶜ ⊆ (Finset.range M : Set ℕ) := by
    intro n hn
    apply Finset.mem_range.mpr
    apply lt_of_not_ge
    intro hm
    exact hn (fun f hf s he => hpos s (hF s (he ▸ hf)) n hm)
  refine ⟨(C + M/δ)*K, mul_nonneg (add_nonneg hC (by positivity)) hK, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (2 : ℕ), band_below_truncation θ,
    band_allowed_eventually q S θ] with N ⟨hsize,hcellN,hcount⟩ hN hband hgood
  let E := momentExpansion N q S θ omitBand F
  have hband' (p : Nat.Primes) (hp : p ∈ bandPrimes θ N) :
      (p.val : ℝ) ≤ countTruncationLevel N := (band_prime_bounds θ N p hp).2.trans hband
  have hEy : allowed q E ∧
      expansionWeight E ≤ K * countTruncationLevel N ^ F.length ∧
      ∀ R : PrimeResidues, expansionValue E R =
        (F.map (fun f => modelFactor N q S θ omitBand f R)).prod := by
    dsimp [E,K]
    clear E K hK U hU
    induction F with
    | nil =>
      refine ⟨?_, ?_, ?_⟩
      · intro w hw p hp
        obtain rfl := List.mem_singleton.mp hw
        exact nomatch hp
      · simp [momentExpansion, expansionWeight]
      · intro R
        simp [momentExpansion, expansionValue, testValue, modelCylinder]
    | cons f F ih =>
      obtain ⟨ha,hw,hv⟩ := ih (fun s hs => hF s (List.mem_cons_of_mem _ hs))
      refine ⟨allowed_mul (factorExpansion_allowed N q S θ omitBand f
        (fun p hp => (hgood p hp).1)) ha, ?_, ?_⟩
      · rw [momentExpansion, expansionWeight_mul, List.length_cons, pow_succ, List.map_cons, List.prod_cons]
        calc
          _ ≤ (factorBound S f * countTruncationLevel N) *
              ((F.map (factorBound S)).prod * countTruncationLevel N ^ F.length) :=
            mul_le_mul (factorExpansion_bound _ _ _ _ _ _ hN hband') hw
              (expansionWeight_nonneg _) ((expansionWeight_nonneg (factorExpansion N q S θ omitBand f)).trans
                (factorExpansion_bound N q S θ omitBand f hN hband'))
          _ = _ := by ring
      · intro R
        rw [momentExpansion, expansionValue_mul, hv, List.map_cons, List.prod_cons,
          modelFactor_expansion N q S θ omitBand f R]
        intro p hp s hs
        exact (hgood p hp).2 s (hF s (hs ▸ List.mem_cons_self))
  obtain ⟨ha,hw,hv⟩ := hEy
  let μ := (countSampleLaw N q a I).toMeasure
  let g : ℕ → ℝ := fun n => expansionValue E (fun p => (n : ZMod p.val))
  have hi (n : ℕ) : (F.map (fun f => integerFactor N q S θ omitBand f n)).prod =
      U.indicator g n := by
    by_cases hn : n ∈ U
    · rw [Set.indicator_of_mem hn]
      change _ = expansionValue E (fun p => (n : ZMod p.val))
      rw [hv]
      congr 1
      apply List.map_congr_left
      intro f hf
      rw [integerFactor_model, ite_eq_left (hn f hf)]
    · rw [Set.indicator_of_notMem hn]
      have hneg : ¬ ∀ f ∈ F, ∀ s, f = .inr s → 0 < ScaleReadingsSpec.primitiveArgument s n := hn
      push Not at hneg
      obtain ⟨f,hf,s,he,hs⟩ := hneg
      apply List.prod_eq_zero
      refine List.mem_map.mpr ⟨f,hf,?_⟩
      rw [integerFactor_model, ite_eq_right (fun h => (not_lt_of_ge hs) (h s he))]
  have hprob : μ.real Uᶜ ≤ M / (δ * N) := by
    have hcard : (((countSampleSet N q a I).filter (· ∈ Uᶜ)).card : ℝ) ≤ M := by
      exact_mod_cast (Finset.card_le_card (show
        (countSampleSet N q a I).filter (· ∈ Uᶜ) ⊆ Finset.range M from
          fun n hn => hU (Finset.mem_filter.mp hn).2)).trans_eq (Finset.card_range M)
    have hsize' : 0 < δ * (N : ℝ) := mul_pos hδ (by exact_mod_cast (show 0 < N by omega))
    change (countSampleLaw N q a I).toMeasure.real Uᶜ ≤ _
    rw [sample_real N q a I hcellN Uᶜ]
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) hsize' hsize)
    apply div_le_div_of_nonneg_right _ (by positivity)
    convert hcard using 2
    congr 1
    ext n
    simp
  have hg : ∀ n, ‖g n‖ ≤ K * countTruncationLevel N ^ F.length := by
    intro n
    rw [Real.norm_eq_abs]
    exact (expansionValue_bound _ _).trans hw
  have hInt : Integrable g μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable _ (Eventually.of_forall hg)
  have hUmeas : MeasurableSet U := MeasurableSet.of_discrete
  have hdiscard := norm_integral_sub_setIntegral_le (Eventually.of_forall hg) hUmeas hInt
  rw [Real.norm_eq_abs, abs_sub_comm] at hdiscard
  simp_rw [hi, ← hv]
  change |(∫ n, U.indicator g n ∂μ) -
    ∫ R, expansionValue E R ∂independentPrimeResidues.toMeasure| ≤ _
  rw [integral_indicator hUmeas]
  calc
    _ ≤ |(∫ n in U, g n ∂μ) - ∫ n, g n ∂μ| +
        |(∫ n, g n ∂μ) - ∫ R, expansionValue E R ∂independentPrimeResidues.toMeasure| :=
      abs_sub_le _ _ _
    _ ≤ μ.real Uᶜ * (K * countTruncationLevel N ^ F.length) +
          expansionWeight E * (C / N) := by
      exact add_le_add hdiscard (expansion_comparison N q a I (C / N) hcount E ha)
    _ ≤ (M / (δ * N)) * (K * countTruncationLevel N ^ F.length) +
          (K * countTruncationLevel N ^ F.length) * (C / N) :=
      add_le_add (mul_le_mul_of_nonneg_right hprob ((expansionWeight_nonneg _).trans hw))
        (mul_le_mul_of_nonneg_right hw (by positivity))
    _ = _ := by rw [← div_div]; ring

end

end ArithmeticShiftLaws
