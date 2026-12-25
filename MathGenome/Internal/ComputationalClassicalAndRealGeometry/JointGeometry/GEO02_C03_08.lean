import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_08_Powers
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_08_Separate
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_03
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_08

open scoped TensorProduct

namespace JointGeometry

open MvPolynomial Finsupp Groebner

private theorem support_single_variable_sum {K σ : Type*} [Field K]
    (j : σ) (D : ℕ) (c : ℕ → K) {a : σ →₀ ℕ}
    (ha : a ∈ (∑ k ∈ Finset.range D, monomial (single j k) (c k)).support) :
    ∃ k < D, a = single j k := by
  classical
  obtain ⟨k, hk, ham⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum ha)
  exact ⟨k, Finset.mem_range.mp hk,
    Finset.mem_singleton.mp (support_monomial_subset ham)⟩

private theorem support_univariate_substitution {K σ : Type*} [Field K]
    (j : σ) (D : ℕ) (q : Polynomial K) (hq : q.natDegree < D) {a : σ →₀ ℕ}
    (ha : a ∈ (q.toMvPolynomial j).support) :
    ∃ k < D, a = single j k := by
  have he : q.toMvPolynomial j = ∑ k ∈ Finset.range D, monomial (single j k) (q.coeff k) := by
    conv_lhs => rw [q.as_sum_range_C_mul_X_pow' hq]
    simp only [map_sum, map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial]
  rw [he] at ha
  exact support_single_variable_sum j D q.coeff ha

private theorem eq_zero_of_bounded_last_powers {K σ : Type*} [Field K]
    (I : Ideal (MvPolynomial σ K)) (j : σ) {D : ℕ}
    (b : Module.Basis (Fin D) K (MvPolynomial σ K ⧸ I))
    (hb : ∀ k, b k = Ideal.Quotient.mk I (X j) ^ (k : ℕ))
    {r : MvPolynomial σ K} (hr : r ∈ I)
    (hs : ∀ a ∈ r.support, ∃ k < D, a = single j k) : r = 0 := by
  classical
  let S := ↥r.support
  have ha (a : S) : (a.val j) < D ∧ a.val = single j (a.val j) := by
    obtain ⟨k, hk, he⟩ := hs a.val a.property
    have hj : a.val j = k := by rw [he, single_eq_same]
    exact ⟨hj ▸ hk, hj.symm ▸ he⟩
  let idx (a : S) : Fin D := ⟨a.val j, (ha a).1⟩
  have hinj : Function.Injective idx := by
    intro a a' he
    apply Subtype.ext
    exact (ha a).2.trans ((congrArg (single j) (congrArg Fin.val he)).trans (ha a').2.symm)
  have hsum : ∑ a : S, r.coeff a.val • b (idx a) = 0 := by
    have he : Ideal.Quotient.mk I r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hr
    conv_lhs at he => rw [r.as_sum, map_sum, ← Finset.sum_attach]
    convert he using 1
    apply Finset.sum_congr rfl
    intro a _
    rw [hb, ← map_pow]
    change Ideal.Quotient.mk I (r.coeff a.val • (X j : MvPolynomial σ K) ^ (a.val j)) =
      Ideal.Quotient.mk I (monomial a.val (r.coeff a.val))
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul_X_pow_eq_monomial,
      congrArg (fun d => monomial d (r.coeff a.val)) (ha a).2]
  have hcoeff := (Fintype.linearIndependent_iff.mp
    (b.linearIndependent.comp idx hinj)) (fun a => r.coeff a.val) hsum
  by_contra hne
  obtain ⟨a, ham⟩ := MvPolynomial.support_nonempty.mpr hne
  exact (MvPolynomial.mem_support_iff.mp ham) (hcoeff ⟨a, ham⟩)

private theorem lex_single_lt {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    {i j : σ} (hij : i < j) (k : ℕ) :
    MonomialOrder.lex.toSyn (single j k) < MonomialOrder.lex.toSyn (single i 1) := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  exact ⟨i, fun l hl => by simp [single_eq_of_ne hl.ne, single_eq_of_ne (hl.trans hij).ne],
    by simp [single_eq_of_ne hij.ne]⟩

private theorem lex_single_lt_single {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (i : σ) {k D : ℕ} (hk : k < D) :
    MonomialOrder.lex.toSyn (single i k) < MonomialOrder.lex.toSyn (single i D) := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  exact ⟨i, fun l hl => by simp [single_eq_of_ne hl.ne], by simpa using hk⟩

private theorem shapeList_isReducedGroebnerBasis {K : Type*} [Field K]
    (n D : ℕ) (I : Ideal (MvPolynomial (Fin (n + 1)) K))
    (p : Polynomial K) (h : Fin (n + 1) → Polynomial K)
    (hD : 0 < D) (hp : p.Monic) (hpdeg : p.natDegree = D)
    (hh : ∀ i, i ≠ Fin.last n → (h i).natDegree < D)
    (b : Module.Basis (Fin D) K (MvPolynomial (Fin (n + 1)) K ⧸ I))
    (hb : ∀ k, b k = Ideal.Quotient.mk I (X (Fin.last n)) ^ (k : ℕ))
    (hmem : ∀ i : Fin (n + 1), (if i = Fin.last n then p.toMvPolynomial (Fin.last n)
      else X i - (h i).toMvPolynomial (Fin.last n)) ∈ I) :
    isReducedGroebnerBasis MonomialOrder.lex I
      (List.ofFn fun i : Fin (n + 1) => if i = Fin.last n then p.toMvPolynomial (Fin.last n)
        else X i - (h i).toMvPolynomial (Fin.last n)) := by
  classical
  let last := Fin.last n
  let m : MonomialOrder (Fin (n + 1)) := MonomialOrder.lex
  let g (i : Fin (n + 1)) := if i = last then p.toMvPolynomial last
    else X i - (h i).toMvPolynomial last
  let G := List.ofFn g
  let exp (i : Fin (n + 1)) := if i = last then D else 1
  have hexp (i) : 0 < exp i := by by_cases hi : i = last <;> simp [exp, hi, hD]
  let tail (i : Fin (n + 1)) := if i = last then
      ∑ k ∈ Finset.range D, monomial (single last k) (p.coeff k)
    else -(h i).toMvPolynomial last
  have htail (i) (a) (ha : a ∈ (tail i).support) : ∃ k < D, a = single last k := by
    by_cases hi : i = last
    · simp only [tail, ite_eq_left hi] at ha
      exact support_single_variable_sum last D p.coeff ha
    · simp only [tail, ite_eq_right hi, MvPolynomial.support_neg] at ha
      exact support_univariate_substitution last D (h i) (hh i hi) ha
  have hsplit (i) : g i = monomial (single i (exp i)) 1 + tail i := by
    by_cases hi : i = last
    · subst i
      simp only [g, exp, tail, ite_eq_left rfl]
      conv_lhs => rw [hp.as_sum]
      simp only [hpdeg, map_add, map_pow, map_sum, map_mul, Polynomial.toMvPolynomial_C,
        Polynomial.toMvPolynomial_X, X_pow_eq_monomial, C_mul_monomial, mul_one]
    · simp [g, exp, tail, hi, sub_eq_add_neg, MvPolynomial.X]
  have hlt (i) (k) (hk : k < D) :
      m.toSyn (single last k) < m.toSyn (single i (exp i)) := by
    by_cases hi : i = last
    · subst i
      simpa [m, exp] using lex_single_lt_single last hk
    · have hi' : i < last := lt_of_le_of_ne (Fin.le_last i) hi
      simpa [m, exp, hi] using lex_single_lt hi' k
  have hhead (i) : m.degree (g i) = single i (exp i) ∧
      m.leadingCoeff (g i) = 1 ∧ g i - m.leadingTerm (g i) = tail i := by
    have hd : m.degree (monomial (single i (exp i)) (1 : K)) = single i (exp i) := by
      simp [MonomialOrder.degree_monomial]
    have hsm : m.toSyn (m.degree (tail i)) <
        m.toSyn (m.degree (monomial (single i (exp i)) (1 : K))) := by
      rw [hd]
      apply (m.degree_lt_iff ?_).mpr
      · intro a ha
        obtain ⟨k, hk, rfl⟩ := htail i a ha
        exact hlt i k hk
      · have hz : (0 : Fin (n + 1) →₀ ℕ) = single last 0 := by simp
        rw [hz]
        exact hlt i 0 hD
    have hdeg : m.degree (g i) = single i (exp i) := by
      rw [hsplit, m.degree_add_of_lt hsm, hd]
    have hc : m.leadingCoeff (g i) = 1 := by
      rw [hsplit, m.leadingCoeff_add_of_lt hsm, m.leadingCoeff_monomial]
    exact ⟨hdeg, hc, by rw [MonomialOrder.leadingTerm, hdeg, hc, hsplit i, add_sub_cancel_left]⟩
  let index (j : Fin G.length) : Fin (n + 1) := Fin.cast List.length_ofFn j
  have hget (j : Fin G.length) : G.get j = g (index j) := by
    exact List.getElem_ofFn j.isLt
  have hall : ∀ f ∈ G, f ≠ 0 ∧ f ∈ I := by
    intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    refine ⟨m.leadingCoeff_ne_zero_iff.mp ?_, hmem i⟩
    rw [(hhead i).2.1]
    exact one_ne_zero
  have hstandard (a : Fin (n + 1) →₀ ℕ) :
      (∀ j : Fin G.length, ¬ m.degree (G.get j) ≤ a) ↔ ∃ k < D, a = single last k := by
    constructor
    · intro ha
      have hlt' (i : Fin (n + 1)) : a i < exp i := by
        let j : Fin G.length := Fin.cast List.length_ofFn.symm i
        have hej : index j = i := Fin.ext rfl
        simpa only [hget, (hhead _).1, Finsupp.single_le_iff, not_le, hej] using ha j
      refine ⟨a last, by simpa [exp] using hlt' last, ?_⟩
      ext i
      by_cases hi : i = last
      · subst i
        simp
      · rw [single_eq_of_ne hi]
        have hzero : a i < 1 := by simpa [exp, hi] using hlt' i
        omega
    · rintro ⟨k, hk, rfl⟩ j
      rw [hget, (hhead _).1, Finsupp.single_le_iff]
      by_cases hi : index j = last
      · simpa [hi, exp] using (not_le.mpr hk)
      · simp [exp, hi, single_eq_of_ne hi]
  have hgb : isGroebnerBasis m I G := by
    apply (isGroebnerBasis_iff_zeroRemainder m I G hall).mpr
    intro f hf states q r ht
    obtain ⟨he, hs, _⟩ := divisionTraceCorrect m G ht
    have hsum : (∑ j, q j * G.get j) ∈ I :=
      I.sum_mem fun j _ => I.mul_mem_left _ (hall _ (List.get_mem _ _)).2
    have hr := I.sub_mem hf hsum
    rw [he, add_sub_cancel_left] at hr
    exact eq_zero_of_bounded_last_powers I last b hb hr
      (fun a ha => (hstandard a).mp (hs a ha))
  refine ⟨hgb, ?_, ?_, ?_⟩
  · intro f hf
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    exact (hhead i).2.1
  · intro i j hij
    have hne : index j ≠ index i := fun he => hij (Fin.ext (congrArg Fin.val he).symm)
    rw [hget, hget, (hhead _).1, (hhead _).1, Finsupp.single_le_iff, single_eq_of_ne hne]
    exact Nat.not_le_of_lt (hexp _)
  · intro f hf a ha hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    rw [(hhead i).2.2] at ha
    rw [← hgb.2] at hm
    obtain ⟨j, hj⟩ := (monomial_mem_leadingMonomialIdeal_iff m G a).mp hm
    exact (hstandard a).mpr (htail i a ha) j hj

/-- The reduced lexicographic shape basis and its univariate quotient presentation. -/
theorem separatingCoordinateShapeBasis : Specs.JointGeometry.separatingCoordinateShapeBasis := by
  intro K _ n I
  dsimp only
  intro hfin hpos hred hsep
  classical
  let B := MvPolynomial (Fin (n + 1)) K ⧸ I
  let D := Module.finrank K B
  let last := Fin.last n
  let x : B := Ideal.Quotient.mk I (X last)
  obtain ⟨⟨b, hb⟩, hh, p, hp, hpdeg, hpsep, hprel, e, he⟩ :=
    separatingCoordinatePowerBasis K (Fin (n + 1)) I last hfin hpos hred hsep
  let h (i : Fin (n + 1)) : Polynomial K := if hi : i = last then 0 else (hh i hi).choose
  have hh' (i) (hi : i ≠ last) : (h i).natDegree < D ∧
      Polynomial.aeval x (h i) = Ideal.Quotient.mk I (X i) ∧
      ∀ q : Polynomial K, q.natDegree < D →
        Polynomial.aeval x q = Ideal.Quotient.mk I (X i) → q = h i := by
    have hspec := (hh i hi).choose_spec
    simpa only [h, dite_eq_right hi] using
      And.intro hspec.1.1 (And.intro hspec.1.2 (fun q hq hq' => hspec.2 q ⟨hq, hq'⟩))
  let g (i : Fin (n + 1)) := if i = last then p.toMvPolynomial last
    else X i - (h i).toMvPolynomial last
  have hquot (q : Polynomial K) :
      Ideal.Quotient.mk I (q.toMvPolynomial last) = Polynomial.aeval x q := by
    exact (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ K I) (X last) q).symm
  have hmem (i) : g i ∈ I := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    by_cases hi : i = last
    · simp only [g, ite_eq_left hi, hquot]
      exact hprel
    · simp only [g, ite_eq_right hi, map_sub, hquot, (hh' i hi).2.1, sub_self]
  have hgb := shapeList_isReducedGroebnerBasis n D I p h hpos hp hpdeg
    (fun i hi => (hh' i hi).1) b hb hmem
  refine ⟨p, h, hp, hpdeg, hpsep, ⟨e, he⟩, hh', hgb, ?_⟩
  intro a
  change (∀ f ∈ I, MvPolynomial.aeval a f = 0) ↔
    Polynomial.aeval (a last) p = 0 ∧
    ∀ i, i ≠ last → a i = Polynomial.aeval (a last) (h i)
  constructor
  · intro ha
    refine ⟨?_, fun i hi => ?_⟩
    · simpa only [g, ite_eq_left rfl, MvPolynomial.aeval_toMvPolynomial] using ha _ (hmem last)
    · apply sub_eq_zero.mp
      simpa only [g, ite_eq_right hi, map_sub, MvPolynomial.aeval_X,
        MvPolynomial.aeval_toMvPolynomial] using ha _ (hmem i)
  · rintro ⟨ha, hcoords⟩ f hf
    have hspan := span_eq_of_isGroebnerBasis _ _ _ hgb.1
    rw [← hspan] at hf
    have hle : Ideal.span {v | v ∈ List.ofFn g} ≤ RingHom.ker (MvPolynomial.aeval a).toRingHom := by
      apply Ideal.span_le.mpr
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      change MvPolynomial.aeval a (g i) = 0
      by_cases hi : i = last
      · simpa only [g, ite_eq_left hi, MvPolynomial.aeval_toMvPolynomial] using ha
      · simp only [g, ite_eq_right hi, map_sub, MvPolynomial.aeval_X,
          MvPolynomial.aeval_toMvPolynomial, hcoords i hi, sub_self]
    exact hle hf

/-- Apply the infinite-field separator to the points of the geometrically reduced quotient. -/
theorem infiniteFieldSeparatingCoordinate : Specs.JointGeometry.infiniteFieldSeparatingCoordinate := by
  intro K _ _ n I
  dsimp only
  intro hfin hpos hred
  classical
  let V := MvPolynomial.zeroLocus (AlgebraicClosure K) I
  let D := Module.finrank K (MvPolynomial (Fin (n + 1)) K ⧸ I)
  obtain ⟨hV, hcard, _⟩ := geometricQuotientSplitsByEvaluation K (Fin (n + 1)) I hfin hpos hred
  let : Fintype V := hV.fintype
  let e : V ≃ Fin D := Fintype.equivFinOfCardEq (Nat.card_eq_fintype_card.symm.trans hcard)
  obtain ⟨c, _, hc, A, hA⟩ := separatingLinearCoordinates K (n + 1) D (Nat.succ_pos n) hpos
    (fun k => (e.symm k).val) (Subtype.val_injective.comp e.symm.injective)
  have hA' (i : Fin (n + 1)) :
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) K) (Fin.last n) i = c i := hA i
  refine ⟨A, fun a b hab => e.injective (hc ?_)⟩
  simpa only [Equiv.symm_apply_apply, hA'] using hab

end JointGeometry
