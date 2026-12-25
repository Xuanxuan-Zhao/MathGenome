import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_05_Bounded
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.TermDegreeCertificate

open OrderedRing MvPolynomial BoundedCertificate
open Specs.JointGeometry.GEO02
open Encodable (sortedUniv fintypeEquivFin)

open private inputTerms_polynomial witnessTerms_polynomial
  signSystem_map_id bindWitnesses_realize
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula

open private polynomial_cons polynomial_mul
  polynomial_pow polynomial_prod
  zeroTest_realize from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_D03_01_Formula

def boundedTermTest : TermTestType := @termTest

def boundedTermMatrix : TermMatrixType := @termMatrix

def zeroGeneratorMatrix : ZeroMatrixType := @zeroMatrix

noncomputable def zeroGeneratorData : ZeroDataType := @zeroData

private theorem allTests_realize {R : Type*} [CommRing R] [LT R] (c : ℚ →+* R)
    (x : Fin a → R) (l : List (Formula ℚ a)) :
    (allTests l).realize c x ↔ ∀ f ∈ l, f.realize c x := by
  induction l with
  | nil => simp [allTests, Formula.realize, Formula.interpret]
  | cons f l ih =>
    change (f.realize c x ∧ (allTests l).realize c x) ↔ _
    rw [ih]
    simp

private theorem anyTests_realize {R : Type*} [CommRing R] [LT R] (c : ℚ →+* R)
    (x : Fin a → R) (l : List (Formula ℚ a)) :
    (anyTests l).realize c x ↔ ∃ f ∈ l, f.realize c x := by
  induction l with
  | nil => simp [anyTests, Formula.realize, Formula.interpret]
  | cons f l ih =>
    change (f.realize c x ∨ (anyTests l).realize c x) ↔ _
    rw [ih]
    simp

private theorem degreeTest_realize {R : Type*} [CommRing R] [LT R]
    (c : ℚ →+* R) (x : Fin a → R) (B : ℕ) (s : Sparse n a) :
    (degreeTest B s).realize c x ↔ (s.polynomial c x).totalDegree ≤ B := by
  classical
  let high (d : Fin n →₀ ℕ) := B < ∑ i, d i
  have coeff_filter (d : Fin n →₀ ℕ) (l : Sparse n a) :
      (Sparse.polynomial c x (l.filter (fun r => B < ∑ i, r.1 i))).coeff d =
        if high d then (l.polynomial c x).coeff d else 0 := by
    induction l with
    | nil => simp [Sparse.polynomial]
    | cons r l ih =>
      obtain ⟨e, t⟩ := r
      by_cases he : Finsupp.equivFunOnFinite.symm e = d
      · have he' : ∑ i, e i = ∑ i, d i := by
          apply Finset.sum_congr rfl
          exact fun i _ => DFunLike.congr_fun he i
        by_cases hd : high d <;>
          simp [he', high, hd, polynomial_cons, ih, coeff_monomial, he]
      · by_cases h : B < ∑ i, e i <;>
          simp [h, polynomial_cons, ih, coeff_monomial, he]
  rw [degreeTest, zeroTest_realize]
  have deg_sum (d : Fin n →₀ ℕ) : d.sum (fun _ e => e) = ∑ i, d i := by
    rw [Finsupp.sum_fintype]
    intros
    rfl
  simp only [MvPolynomial.totalDegree, Finset.sup_le_iff, deg_sum]
  constructor
  · intro h d hd
    by_contra! hdeg
    have hz := coeff_filter d s
    rw [h, ite_eq_left hdeg] at hz
    exact (mem_support_iff.mp hd) (by simpa using hz.symm)
  · intro h
    ext d
    rw [coeff_filter]
    by_cases hd : high d
    · rw [ite_eq_left hd, AddMonoidAlgebra.coeff_zero]
      by_contra! hn
      exact (not_lt_of_ge (h d (mem_support_iff.mpr hn))) hd
    · simp [hd]

theorem zero_matrix_correct : ZeroMatrixCorrect := by
  intro R _ _ _ n ng nh nu nf p L j x
  rw [zeroMatrix, zeroTest_realize]
  cases j <;> rfl

theorem zero_certificate : ZeroCertificate := by
  intro R _ n ng nh nu nf S j hj
  classical
  have hfirst : (zeroData j).monoidProduct S = 0 := by
    unfold SignCertificateData.monoidProduct
    cases j with
    | inl i =>
      apply mul_eq_zero_of_left
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [zeroData, show S.strict i = 0 from hj]
    | inr i =>
      apply mul_eq_zero_of_right
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [zeroData, show S.nonzero i = 0 from hj]
  simp only [SignCertificateData.IsCertificate, SignCertificateData.TermDegreesLE, signSystem_map_id]
  have hpre : (zeroData (R := R) (n := n) (nf := nf) j).preorderingTerm S = 0 := by
    change (∑ s : Finset (Fin (ng + nh)),
      (∑ t : Fin 0, (Fin.elim0 t : MvPolynomial (Fin n) R) ^ 2) * S.squarefreeProduct s) = 0
    simp only [Fin.sum_univ_zero, zero_mul, Finset.sum_const_zero]
  rw [hfirst, hpre]
  simp [SignCertificateData.equalitySummand, zeroData]

theorem term_matrix_correct : TermMatrixCorrect := by
  intro R _ _ _ n ng nh nu nf p B L b y
  dsimp only
  rw [termMatrix, allTests_realize]
  simp only [List.cons_append, List.forall_mem_cons, List.mem_append, or_imp, forall_and,
    List.forall_mem_map, Encodable.mem_sortedUniv, true_implies, Prod.forall]
  rw [show _ ↔ _ from matrix_correct L b y]
  unfold SignCertificateData.TermDegreesLE
  rw [signSystem_map_id]
  classical
  have hgen (i : Fin (ng + nh)) :
      (Fin.append (inputTerms (witnessCount n ng nh nf B) ∘ L.weak)
        (inputTerms (witnessCount n ng nh nf B) ∘ L.strict) i).polynomial (Rat.castHom R) y =
      (L.system (y ∘ Fin.castAdd (witnessCount n ng nh nf B))).preorderingGenerators i := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa only [Fin.append_left, Function.comp_apply, SignSystem.preorderingGenerators,
        Layout.system] using inputTerms_polynomial (L.weak i) y
    · simpa only [Fin.append_right, Function.comp_apply, SignSystem.preorderingGenerators,
        Layout.system] using inputTerms_polynomial (L.strict i) y
  simp only [degreeTest_realize, polynomial_mul, polynomial_pow,
    polynomial_prod _ _ _ (Encodable.sortedUniv_nodup _),
    polynomial_prod _ _ _ (Finset.sort_nodup _ _),
    Encodable.sortedUniv_toFinset, Finset.sort_toFinset, inputTerms_polynomial, hgen,
    SignCertificateData.monoidProduct, SignSystem.squarefreeProduct,
    SignCertificateData.equalitySummand, Layout.system, decode]
  rfl

theorem term_test_witnesses : TermTestWitnesses := by
  intro R _ _ _ n ng nh nu nf p B L x
  change ((anyTests _).realize _ x ∨ (anyTests _).realize _ x) ↔ _
  have realize_indexed {ι : Type} [Fintype ι] [Encodable ι] (f : ι → Formula ℚ p) :
      (anyTests ((sortedUniv ι).map f)).realize (Rat.castHom R) x ↔
        ∃ i, (f i).realize (Rat.castHom R) x := by
    rw [anyTests_realize]
    constructor
    · rintro ⟨g, hg, ht⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hg
      exact ⟨i, ht⟩
    · rintro ⟨i, hi⟩
      exact ⟨f i, List.mem_map.mpr ⟨i, Encodable.mem_sortedUniv i, rfl⟩, hi⟩
  simp only [realize_indexed, bindWitnesses_realize]



private theorem sparse_zero_isQF (s : Sparse n a) : s.zeroTest.IsQF := by
  have aux (l : Sparse n a) :
      (l.foldr (fun (e, _) t => .conj (.atom .zero (s.coefficient e)) t)
        (.verum : Formula ℚ a)).IsQF := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      obtain ⟨e, t⟩ := r
      simpa [Formula.IsQF, Formula.isQF] using ih
  exact aux s

private theorem allTests_isQF (l : List (Formula ℚ a)) (h : ∀ f ∈ l, f.IsQF) :
    (allTests l).IsQF := by
  induction l with
  | nil => rfl
  | cons f l ih =>
    have hf := h f List.mem_cons_self
    have hl := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    simpa [allTests, Formula.IsQF, Formula.isQF, (show f.isQF = true from hf)] using hl

theorem zero_matrix_isQF (L : Layout n ng nh nu nf p) (j : ZeroIndex nh nu) :
    (zeroMatrix L j).IsQF := sparse_zero_isQF _

theorem term_matrix_isQF (L : Layout n ng nh nu nf p) (b : Exponents nh nu B) :
    (termMatrix L B b).IsQF := by
  unfold termMatrix
  apply allTests_isQF
  simp only [List.cons_append, List.forall_mem_cons, List.mem_append, or_imp, forall_and,
    List.forall_mem_map]
  exact ⟨matrix_isQF L b, sparse_zero_isQF _, fun _ _ => sparse_zero_isQF _,
    fun _ _ => sparse_zero_isQF _⟩

section Normalize

variable {R : Type*} [Field R]

private theorem degree_pow_of_ne_zero {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (m : ℕ) :
    (p ^ m).totalDegree = m * p.totalDegree := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, totalDegree_mul_of_isDomain (pow_ne_zero _ hp) hp, ih, Nat.succ_mul]

private theorem totalDegree_scale (a : R) (p : MvPolynomial (Fin n) R) :
    (C a * p).totalDegree ≤ p.totalDegree := by
  simpa using totalDegree_mul (C a) p

private theorem strip_constants {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin n) R)
    (h : ∀ i, g i ≠ 0) (e : ι → ℕ) :
    ∃ a : R, a ≠ 0 ∧
      (∏ i, g i ^ (2 * e i)) =
        C (a ^ 2) * ∏ i, g i ^ (2 * (if (g i).totalDegree = 0 then 0 else e i)) := by
  classical
  let f : ι → R := fun i => if (g i).totalDegree = 0 then (g i).coeff 0 ^ e i else 1
  have hf (i) : f i ≠ 0 := by
    by_cases hg : (g i).totalDegree = 0
    · have hc : (g i).coeff 0 ≠ 0 := by
        intro hz
        exact h i (by simpa only [hz, map_zero] using totalDegree_eq_zero_iff_eq_C.mp hg)
      simp [f, hg, pow_ne_zero _ hc]
    · simp [f, hg]
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.mpr (fun i _ => hf i), ?_⟩
  rw [map_pow, map_prod, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hg : (g i).totalDegree = 0
  · simp only [f, hg, ite_true, mul_zero, pow_zero, mul_one, ← map_pow, ← pow_mul]
    conv_lhs => rw [totalDegree_eq_zero_iff_eq_C.mp hg]
    rw [Nat.mul_comm, map_pow]
  · simp [f, hg]

private theorem normalized_exponent_le {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin n) R)
    (hg : ∀ i, g i ≠ 0) (e : ι → ℕ) (i : ι)
    (hc : (g i).totalDegree = 0 → e i = 0)
    (hB : (∏ i, g i ^ (2 * e i)).totalDegree ≤ B) : e i ≤ B := by
  classical
  by_cases h : (g i).totalDegree = 0
  · simp [hc h]
  have hp : (∏ i, g i ^ (2 * e i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hg j)
  have hd : g i ^ (2 * e i) ∣ ∏ i, g i ^ (2 * e i) :=
    Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have hb := (totalDegree_le_of_dvd_of_isDomain hd hp).trans hB
  rw [degree_pow_of_ne_zero (hg i)] at hb
  have hpos : 1 ≤ (g i).totalDegree := Nat.one_le_iff_ne_zero.mpr h
  have := Nat.mul_le_mul_left (2 * e i) hpos
  omega

private theorem normalize_monoid (S : SignSystem R n ng nh nu nf)
    (c : SignCertificateData R n ng nh nu nf)
    (hnz : ∀ j : ZeroIndex nh nu, Sum.elim S.strict S.nonzero j ≠ 0)
    (hc : c.IsCertificate S (RingHom.id R)) (hB : c.TermDegreesLE S (RingHom.id R) B) :
    ∃ d : SignCertificateData R n ng nh nu nf,
      d.IsCertificate S (RingHom.id R) ∧ d.TermDegreesLE S (RingHom.id R) B ∧
      (∀ j, d.strictExponent j ≤ B) ∧ (∀ k, d.nonzeroExponent k ≤ B) := by
  classical
  unfold SignCertificateData.IsCertificate at hc ⊢
  unfold SignCertificateData.TermDegreesLE at hB ⊢
  rw [signSystem_map_id] at hc hB ⊢
  obtain ⟨a, ha, hstrict⟩ := strip_constants S.strict (fun j => hnz (.inl j)) c.strictExponent
  obtain ⟨b, hb, hnonzero⟩ := strip_constants S.nonzero (fun k => hnz (.inr k)) c.nonzeroExponent
  let u := a * b
  let d : SignCertificateData R n ng nh nu nf :=
    { strictExponent := fun j => if (S.strict j).totalDegree = 0 then 0 else c.strictExponent j
      nonzeroExponent := fun k => if (S.nonzero k).totalDegree = 0 then 0 else c.nonzeroExponent k
      squareCount := c.squareCount
      square := fun s t => C u⁻¹ * c.square s t
      multiplier := fun l => C (u⁻¹ ^ 2) * c.multiplier l }
  have hu : u ≠ 0 := mul_ne_zero ha hb
  have hinv : C (u⁻¹ ^ 2) * C (u ^ 2) = (1 : MvPolynomial (Fin n) R) := by
    rw [← map_mul, ← mul_pow, inv_mul_cancel₀ hu, one_pow, map_one]
  have hmono : c.monoidProduct S = C (u ^ 2) * d.monoidProduct S := by
    unfold SignCertificateData.monoidProduct
    rw [hstrict, hnonzero, show u ^ 2 = a ^ 2 * b ^ 2 by exact mul_pow _ _ _ , map_mul]
    dsimp only [d]
    ac_rfl
  have hfirst : d.monoidProduct S = C (u⁻¹ ^ 2) * c.monoidProduct S := by
    rw [hmono, ← mul_assoc, hinv, one_mul]
  have hsq (s : Finset (Fin (ng + nh))) (t : Fin (c.squareCount s)) :
      d.square s t ^ 2 = C (u⁻¹ ^ 2) * (c.square s t ^ 2) := by
    simp only [d, mul_pow, map_pow]
  have hpre : d.preorderingTerm S = C (u⁻¹ ^ 2) * c.preorderingTerm S := by
    simp only [SignCertificateData.preorderingTerm, hsq]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [← Finset.mul_sum, mul_assoc]
  have heq (l) : d.equalitySummand S l = C (u⁻¹ ^ 2) * c.equalitySummand S l := by
    simp only [SignCertificateData.equalitySummand, d, mul_assoc]
  have hdeg := (totalDegree_scale (u⁻¹ ^ 2) (c.monoidProduct S)).trans hB.1
  rw [← hfirst] at hdeg
  have hdegBoth : (∏ j : ZeroIndex nh nu,
      Sum.elim S.strict S.nonzero j ^ (2 * Sum.elim d.strictExponent d.nonzeroExponent j)
      ).totalDegree ≤ B := by
    simpa only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
      SignCertificateData.monoidProduct] using hdeg
  refine ⟨d, ?_, ⟨hdeg, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only at hc ⊢
    simp_rw [heq]
    rw [hfirst, hpre, ← Finset.mul_sum, ← mul_add, ← mul_add, hc, mul_zero]
  · intro s t
    rw [hsq, mul_assoc]
    exact (totalDegree_scale _ _).trans (hB.2.1 s t)
  · intro l
    rw [heq]
    exact (totalDegree_scale _ _).trans (hB.2.2 l)
  · intro j
    exact normalized_exponent_le _ hnz _ (.inl j) (by
      intro h
      change (S.strict j).totalDegree = 0 at h
      simp [d, h]) hdegBoth
  · intro k
    exact normalized_exponent_le _ hnz _ (.inr k) (by
      intro h
      change (S.nonzero k).totalDegree = 0 at h
      simp [d, h]) hdegBoth

end Normalize


section Encode

variable {R : Type*} [Field R]

private theorem pad_squares {m k : ℕ} (hm : m ≤ k)
    (q : Fin m → MvPolynomial (Fin n) R) (P : MvPolynomial (Fin n) R → Prop)
    (hP : ∀ i, P (q i)) (h0 : P 0) :
    ∃ r : Fin k → MvPolynomial (Fin n) R, (∀ i, P (r i)) ∧ (∑ i, r i ^ 2) = ∑ i, q i ^ 2 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  let r : Fin (m + l) → MvPolynomial (Fin n) R := Fin.addCases q (fun _ => 0)
  refine ⟨r, fun i => Fin.addCases (motive := fun j => P (r j)) ?_ ?_ i, ?_⟩
  · intro j
    simpa [r] using hP j
  · intro j
    simpa [r] using h0
  · rw [Fin.sum_univ_add]
    simp [r]

/-- Compress in the degree space allowed by this particular weight. The
common array layout is filled out with zeros after compression. -/
private theorem compress_weighted [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (w : MvPolynomial (Fin n) R)
    (p : Fin m → MvPolynomial (Fin n) R)
    (h : ∀ i, (p i ^ 2 * w).totalDegree ≤ B) :
    ∃ q : SquareIndex n B → MvPolynomial (Fin n) R,
      (∀ i, (q i).totalDegree ≤ B ∧ (q i ^ 2 * w).totalDegree ≤ B) ∧
      (∑ i, p i ^ 2) * w = (∑ i, q i ^ 2) * w := by
  classical
  by_cases hw : w = 0
  · exact ⟨0, by simp [hw], by simp [hw]⟩
  have key (i) (hp : p i ≠ 0) : 2 * (p i).totalDegree + w.totalDegree ≤ B := by
    simpa [totalDegree_mul_of_isDomain (pow_ne_zero 2 hp) hw, degree_pow_of_ne_zero hp] using h i
  by_cases hdeg : w.totalDegree ≤ B
  · let D := (B - w.totalDegree) / 2
    have hp (i) : (p i).totalDegree ≤ D := by
      by_cases hi : p i = 0
      · simp [hi]
      have := key i hi
      dsimp [D]
      omega
    obtain ⟨r, hr, hrSum⟩ := BoundedGram.compressSquares p hp
    have hDB : D ≤ B := by dsimp [D]; omega
    have hdim := Nat.choose_le_choose n (Nat.add_le_add_left hDB n)
    have hr' (i) : (r i).totalDegree ≤ B ∧ (r i ^ 2 * w).totalDegree ≤ B := by
      refine ⟨(hr i).trans hDB, ?_⟩
      refine (totalDegree_mul _ _).trans (Nat.add_le_add_right (totalDegree_pow _ _) _ |>.trans ?_)
      have := hr i
      dsimp [D] at this
      omega
    obtain ⟨q, hq, hqSum⟩ := pad_squares hdim r
      (fun v => v.totalDegree ≤ B ∧ (v ^ 2 * w).totalDegree ≤ B) hr' (by simp)
    exact ⟨q, hq, by rw [hqSum, hrSum]⟩
  · have hp (i) : p i = 0 := by
      by_contra hi
      have := key i hi
      omega
    exact ⟨0, by simp, by simp [hp]⟩

private theorem bounded_multiplier (f v : MvPolynomial (Fin n) R) (h : (v * f).totalDegree ≤ B) :
    ∃ u : MvPolynomial (Fin n) R, u * f = v * f ∧ u.totalDegree ≤ B - f.totalDegree := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf], by simp⟩
  by_cases hv : v = 0
  · exact ⟨0, by simp [hv], by simp⟩
  refine ⟨v, rfl, ?_⟩
  rw [totalDegree_mul_of_isDomain hv hf] at h
  omega

private abbrev PolynomialSlot (n ng nh nf B : ℕ) :=
  (Finset (Fin (ng + nh)) × SquareIndex n B) ⊕ Fin nf

private theorem encode_polynomials [CharZero R]
    (x : Fin p → R) (f : PolynomialSlot n ng nh nf B → MvPolynomial (Fin n) R)
    (hf : ∀ j, (f j).totalDegree ≤ B) :
    ∃ y : Fin (p + witnessCount n ng nh nf B) → R,
      y ∘ Fin.castAdd (witnessCount n ng nh nf B) = x ∧
      ∀ j, (witnessTerms n ng nh nf B p j).polynomial (Rat.castHom R) y = f j := by
  let w : WitnessSlot n ng nh nf B → R := fun (j, e) => (f j).coeff (BoundedGram.exponent e)
  let y := Fin.append x (w ∘ fintypeEquivFin.symm)
  refine ⟨y, funext (Fin.append_left _ _), fun j => ?_⟩
  rw [witnessTerms_polynomial]
  have hw (e : BoundedGram.Index n B) :
      y (Fin.natAdd p (fintypeEquivFin ((j, e) : WitnessSlot n ng nh nf B))) =
        (f j).coeff (BoundedGram.exponent e) := by
    simp [y, w]
  simp_rw [hw]
  exact BoundedGram.coefficientExpansion _ (hf j)

private theorem encode_normalized [LinearOrder R] [IsStrictOrderedRing R] [IsRealClosed R]
    (S : SignSystem R n ng nh nu nf)
    (d : SignCertificateData R n ng nh nu nf)
    (hc : d.IsCertificate S (RingHom.id R)) (hB : d.TermDegreesLE S (RingHom.id R) B)
    (hs : ∀ j, d.strictExponent j ≤ B) (hn : ∀ k, d.nonzeroExponent k ≤ B)
    (x : Fin p → R) :
    ∃ (b : Exponents nh nu B) (y : Fin (p + witnessCount n ng nh nf B) → R),
      y ∘ Fin.castAdd (witnessCount n ng nh nf B) = x ∧
      (decode n ng nh nu nf B p b y).IsCertificate S (RingHom.id R) ∧
      (decode n ng nh nu nf B p b y).TermDegreesLE S (RingHom.id R) B := by
  classical
  simp only [SignCertificateData.IsCertificate, SignCertificateData.TermDegreesLE,
    signSystem_map_id] at hB hc ⊢
  choose q hq hqSum using fun s => compress_weighted (S.squarefreeProduct s) (d.square s) (hB.2.1 s)
  choose v hv hvB using fun l => bounded_multiplier (S.equalities l) (d.multiplier l) (hB.2.2 l)
  let f : PolynomialSlot n ng nh nf B → MvPolynomial (Fin n) R :=
    Sum.elim (fun st => q st.1 st.2) v
  have hf (j) : (f j).totalDegree ≤ B := by
    cases j with
    | inl st => exact (hq st.1 st.2).1
    | inr l => exact (hvB l).trans (Nat.sub_le _ _)
  obtain ⟨y, hy, hyDecode⟩ := encode_polynomials x f hf
  let b : Exponents nh nu B :=
    (fun j => ⟨d.strictExponent j, Nat.lt_succ_of_le (hs j)⟩,
      fun k => ⟨d.nonzeroExponent k, Nat.lt_succ_of_le (hn k)⟩)
  let c := decode n ng nh nu nf B p b y
  have hfirst : c.monoidProduct S = d.monoidProduct S := rfl
  have hsq (s : Finset (Fin (ng + nh))) (t : SquareIndex n B) : c.square s t = q s t :=
    hyDecode (.inl (s, t))
  have hm (l : Fin nf) : c.multiplier l = v l := hyDecode (.inr l)
  have hpre : c.preorderingTerm S = d.preorderingTerm S := by
    unfold SignCertificateData.preorderingTerm
    apply Finset.sum_congr rfl
    intro s _
    change (∑ t : SquareIndex n B, c.square s t ^ 2) * S.squarefreeProduct s = _
    simp only [hsq, ← hqSum s]
  have heq (l : Fin nf) : c.equalitySummand S l = d.equalitySummand S l := by
    rw [SignCertificateData.equalitySummand, hm]
    exact hv l
  refine ⟨b, y, hy, ?_, ?_⟩
  · change c.monoidProduct S + c.preorderingTerm S + ∑ l, c.equalitySummand S l = 0
    simpa only [hfirst, hpre, heq] using hc
  · change (c.monoidProduct S).totalDegree ≤ B ∧ _ ∧ _
    refine ⟨hfirst ▸ hB.1, fun s t => ?_, fun l => ?_⟩
    · change (c.square s t ^ 2 * S.squarefreeProduct s).totalDegree ≤ B
      simpa only [hsq s t] using (hq s t).2
    · rw [heq]
      exact hB.2.2 l

end Encode

theorem term_test_correct : TermTestCorrect := by
  intro R _ _ _ _ n ng nh nu nf p B L x
  rw [term_test_witnesses]
  constructor
  · rintro (⟨j, hj⟩ | ⟨b, y, hy, ht⟩)
    · obtain ⟨hc, hd⟩ := zero_certificate (L.system x) j ((zero_matrix_correct L j x).mp hj)
      refine ⟨zeroData j, hc, ?_⟩
      exact ⟨hd.1.trans (Nat.zero_le _), fun s t => (hd.2.1 s t).trans (Nat.zero_le _),
        fun l => (hd.2.2 l).trans (Nat.zero_le _)⟩
    · have hxy := funext hy
      exact ⟨_, by simpa only [Function.comp_def, hxy] using (term_matrix_correct L b y).mp ht⟩
  · rintro ⟨c, hc, hB⟩
    let S := L.system x
    by_cases hz : ∃ j : ZeroIndex nh nu, Sum.elim S.strict S.nonzero j = 0
    · obtain ⟨j, hj⟩ := hz
      exact Or.inl ⟨j, (zero_matrix_correct L j x).mpr hj⟩
    · have hnz (j : ZeroIndex nh nu) : Sum.elim S.strict S.nonzero j ≠ 0 := fun h => hz ⟨j, h⟩
      obtain ⟨d, hd, hdB, hs, hn⟩ := normalize_monoid S c hnz hc hB
      obtain ⟨b, y, hy, hyc, hyB⟩ := encode_normalized S d hd hdB hs hn x
      refine Or.inr ⟨b, y, fun i => congrFun hy i, (term_matrix_correct L b y).mpr ?_⟩
      simpa only [hy] using And.intro hyc hyB

end JointGeometry.TermDegreeCertificate
