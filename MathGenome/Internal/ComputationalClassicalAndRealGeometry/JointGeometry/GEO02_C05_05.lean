import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Recombine
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Prime
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_02
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Batteries.Tactic.OpenPrivate

namespace JointGeometry.GEO02.RationalFactorization

open Polynomial Specs.GEO02.RationalFactorization
open Specs.GEO02.Recombine Specs.GEO02.Hensel
open JointGeometry.GEO02.Recombine (checkedDivideSigned checkedDivideSigned_correct)

open private coeff_ofCoefficients coeff_centered from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Recombine
open private coefficientMul coefficientMul_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_03

/-- Interpret a signed coefficient list using the executable polynomial constructor. -/
private def integerValue (f : IntegerCode) : Polynomial ℤ :=
  Specs.GEO02.GoodPrime.toPolynomial f

private theorem integerValue_eq (f : IntegerCode) : integerValue f = integerPolynomial f := by
  simp only [integerValue, Specs.GEO02.GoodPrime.toPolynomial, integerPolynomial,
    ofCoefficients, Polynomial.ofFn_eq_sum_monomial,
    List.getD_eq_getElem?_getD]
  exact Fin.sum_univ_eq_sum_range (fun i => monomial i (f[i]?.getD 0)) f.length

private theorem coeff_integerPolynomial (f : IntegerCode) (i : ℕ) :
    (integerPolynomial f).coeff i = f[i]?.getD 0 :=
  coeff_ofCoefficients f i

private theorem coeff_list_ofFn {R : Type*} [Semiring R] [DecidableEq R] (a : List R) (i : ℕ) :
    (Polynomial.ofFn a.length (fun j => a.getD j 0)).coeff i = a[i]?.getD 0 := by
  by_cases hi : i < a.length
  · rw [ofFn_coeff_eq_val_of_lt _ hi, List.getD_eq_getElem?_getD]
  · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hi), List.getElem?_eq_none (by omega)]
    rfl

private theorem coeff_encode {R : Type*} [Semiring R]
    (p : Polynomial R) (i : ℕ) :
    ((List.ofFn (fun j : Fin (p.natDegree + 1) => p.coeff j))[i]?.getD 0) =
      p.coeff i := by
  by_cases hi : i < p.natDegree + 1
  · rw [List.getElem?_ofFn, dite_eq_left hi]
    rfl
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), List.getElem?_eq_none]
    · rfl
    · simpa using Nat.le_of_not_gt hi

private def doubleBound (f : IntegerCode) : ℕ :=
  let F := integerValue f
  2 * (F.leadingCoeff.natAbs *
    (1 + (1 + (Finset.range F.natDegree).sup (fun i => (F.coeff i).natAbs))) ^ F.natDegree)

private theorem doubleBound_eq (f : IntegerCode) :
    doubleBound f = 2 * bound (integerPolynomial f) := by
  simp [doubleBound, integerValue_eq, bound]

/-- Level `k` uses the modulus `p^(k+1)`, strictly larger than twice the bound. -/
private def liftLevel (p : ℕ) (f : IntegerCode) : ℕ :=
  Nat.log p (doubleBound f)

private theorem liftLevel_sufficient (f : IntegerCode) {p : ℕ} (hp : p.Prime) :
    2 * bound (integerPolynomial f) < p ^ (liftLevel p f + 1) := by
  rw [← doubleBound_eq]
  exact Nat.lt_pow_succ_log_self hp.one_lt (doubleBound f)

private def signedCandidate {p k n : ℕ} (G : Fin n → Polynomial (Coeff p k))
    (s : Finset (Fin n)) (b : ℕ) : IntegerCode :=
  let one : Polynomial (Coeff p k) := Polynomial.ofFn 1 fun _ => 1
  let U := s.sort.foldr (fun i acc => coefficientMul (G i) acc) one
  List.ofFn fun i : Fin (U.natDegree + 1) =>
    (((b : Coeff p k) * U.coeff i).valMinAbs)

private theorem subsetProduct_eq {R : Type*} [CommSemiring R] [DecidableEq R] {n : ℕ}
    (G : Fin n → Polynomial R) (s : Finset (Fin n)) :
    s.sort.foldr (fun i acc => coefficientMul (G i) acc) (Polynomial.ofFn 1 fun _ => 1) =
      ∏ i ∈ s, G i := by
  have h₁ : (Polynomial.ofFn 1 fun _ => (1 : R)) = 1 := by
    rw [ofFn_eq_sum_monomial]
    simp [monomial_zero_left]
  have hfold (l : List (Fin n)) :
      l.foldr (fun i acc => coefficientMul (G i) acc) (Polynomial.ofFn 1 fun _ => 1) =
        (l.map G).prod := by
    induction l with
    | nil => exact h₁
    | cons i l ih => rw [List.foldr_cons, coefficientMul_eq, ih, List.map_cons, List.prod_cons]
  rw [hfold, ← List.prod_toFinset G (s.sort_nodup (· ≤ ·)), Finset.sort_toFinset]

private theorem signedCandidate_eq {p k n : ℕ} (G : Fin n → Polynomial (Coeff p k))
    (s : Finset (Fin n)) (b : ℕ) :
    integerPolynomial (signedCandidate G s b) = candidate G s (b : ℤ) := by
  simp only [signedCandidate]
  rw [subsetProduct_eq]
  ext i
  rw [coeff_integerPolynomial, candidate, coeff_centered, coeff_C_mul]
  by_cases hi : i < (∏ j ∈ s, G j).natDegree + 1
  · rw [List.getElem?_ofFn, dite_eq_left hi]
    simp
  · have hz : (∏ j ∈ s, G j).coeff i = 0 :=
      coeff_eq_zero_of_natDegree_lt (by omega)
    rw [List.getElem?_ofFn, dite_eq_right hi, hz]
    simp [ZMod.valMinAbs_zero]

private def orderedIndices (n a : ℕ) : List (Finset (Fin n) × ℕ) :=
  (((List.finRange n).sublists.map List.toFinset).flatMap fun s =>
    (List.range (a + 1)).map fun b => (s, b)).filter
      (fun x => decide (x ∈ recombinationIndices n a))

private theorem mem_orderedIndices {n a : ℕ} (x : Finset (Fin n) × ℕ) :
    x ∈ orderedIndices n a ↔ x ∈ recombinationIndices n a := by
  rw [orderedIndices, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
  intro hx
  have hb : x.2 ∈ List.range (a + 1) := by
    have h := (Finset.mem_filter.mp hx).1
    exact List.mem_range.mpr (Finset.mem_range.mp (Finset.mem_product.mp h).2)
  have hs : x.1 ∈ (List.finRange n).sublists.map List.toFinset := by
    refine List.mem_map.mpr ⟨(List.finRange n).filter (fun i => decide (i ∈ x.1)), ?_, ?_⟩
    · exact List.mem_sublists.mpr List.filter_sublist
    · ext i
      simp
  exact List.mem_flatMap.mpr ⟨x.1, hs, List.mem_map.mpr ⟨x.2, hb, rfl⟩⟩

private def tryCandidate {p k n : ℕ} (f : IntegerCode) (G : Fin n → Polynomial (Coeff p k))
    (x : Finset (Fin n) × ℕ) : Split :=
  let g := signedCandidate G x.1 x.2
  (checkedDivideSigned f g).map fun q => (g, q)

/-- Examine each subset and leading-coefficient divisor, stopping at the first
quotient whose exact product identity is verified. -/
def recombine {p k n : ℕ} (f : IntegerCode) (G : Fin n → Polynomial (Coeff p k)) : Split :=
  (orderedIndices n (integerValue f).leadingCoeff.natAbs).findSome? (tryCandidate f G)

set_option maxHeartbeats 1000000 in
theorem recombine_correct {p k n : ℕ} [Fact p.Prime] (f : IntegerCode)
    (g : Fin n → Polynomial (ZMod p)) (G : Fin n → Polynomial (Coeff p k))
    (h : Part f) (large : 2 * bound (integerPolynomial f) < p ^ (k + 1))
    (good : GoodFactors (integerPolynomial f) g)
    (lift : IsFactorization (normalized (p ^ (k + 1)) (integerPolynomial f)) g G) :
    RecombinationResult f G (recombine f G) := by
  let F := integerPolynomial f
  have shape (x : Finset (Fin n) × ℕ)
      (hx : x ∈ recombinationIndices n F.leadingCoeff.natAbs) :
      integerPolynomial (signedCandidate G x.1 x.2) ≠ 0 := by
    rw [signedCandidate_eq]
    have ha := JointGeometry.GEO02.Recombine.candidateShape F g G h.2.2.1 h.2.1
      large good lift x.1 x.2
      ((JointGeometry.GEO02.Recombine.mem_recombinationIndices h.2.1 _ _).mp hx)
    exact fun hz => by simpa [hz] using ha.2.2.1
  unfold recombine
  rw [integerValue_eq]
  change RecombinationResult f G ((orderedIndices n F.leadingCoeff.natAbs).findSome? _)
  cases he : (orderedIndices n F.leadingCoeff.natAbs).findSome? (tryCandidate f G) with
  | none =>
    intro s b hs
    have hm := List.findSome?_eq_none_iff.mp he (s, b) (mem_orderedIndices _ |>.mpr hs)
    have hn := shape (s, b) hs
    have hc := (checkedDivideSigned_correct f (signedCandidate G s b)).2 hn
    intro hd
    have ht := hc.1.mp (show integerPolynomial (signedCandidate G s b) ∣ F by
      rwa [signedCandidate_eq])
    change (checkedDivideSigned f (signedCandidate G s b)).map
      (fun q => (signedCandidate G s b, q)) = none at hm
    cases htest : checkedDivideSigned f (signedCandidate G s b) with
    | none => simp only [htest, Option.isSome_none, Bool.false_eq_true] at ht
    | some q => simp only [htest, Option.map_some, Option.some_ne_none] at hm
  | some result =>
    obtain ⟨x, hx, hr⟩ := List.exists_of_findSome?_eq_some he
    have hx' := (mem_orderedIndices x).mp hx
    obtain ⟨s, b⟩ := x
    change (checkedDivideSigned f (signedCandidate G s b)).map
      (fun q => (signedCandidate G s b, q)) = some result at hr
    cases hq : checkedDivideSigned f (signedCandidate G s b) with
    | none =>
      rw [hq, Option.map_none] at hr
      cases hr
    | some q =>
      rw [hq, Option.map_some, Option.some.injEq] at hr
      cases hr
      have hn := shape (s, b) hx'
      exact ⟨s, b, hx', signedCandidate_eq _ _ _,
        (checkedDivideSigned_correct f (signedCandidate G s b)).2 hn |>.2 q hq⟩

open private unit_of_good modulus_gt_one normalized_monic_degree normalized_residue
  good_residueFactors from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Recombine

private def normalizedValue (N : ℕ) (f : IntegerCode) : Polynomial (ZMod N) :=
  let F := integerValue f
  let c := (F.leadingCoeff : ZMod N)⁻¹
  Polynomial.ofFn (F.natDegree + 1) fun i => c * (F.coeff i : ZMod N)

private theorem normalizedValue_eq (N : ℕ) (f : IntegerCode) :
    normalizedValue N f = normalized N (integerPolynomial f) := by
  ext i
  simp only [normalizedValue]
  rw [integerValue_eq]
  simp only [normalized, coeff_C_mul, coeff_map]
  by_cases hi : i < (integerPolynomial f).natDegree + 1
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    rfl
  · have hz := coeff_eq_zero_of_natDegree_lt (p := integerPolynomial f) (n := i) (by omega)
    rw [ofFn_coeff_eq_zero_of_ge _ (by omega), hz, map_zero, mul_zero]

private def goodPrimeFor (f : IntegerCode) (h : Part f) : ℕ :=
  let he := integerValue_eq f
  JointGeometry.GEO02.GoodPrime.goodPrime (integerValue f)
    (he.symm ▸ h.2.2.1) (he.symm ▸ h.1) (he.symm ▸ h.2.1) (he.symm ▸ h.2.2.2)

private theorem goodPrimeFor_correct (f : IntegerCode) (h : Part f) :
    Specs.GEO02.GoodPrime.Good (integerPolynomial f) (goodPrimeFor f h) := by
  rw [← integerValue_eq f]
  unfold goodPrimeFor
  apply JointGeometry.GEO02.GoodPrime.goodPrime_spec

/-- Lift the modular factors by successive Hensel steps, then recombine at the
smallest positive exponent for which the modulus exceeds twice the bound. -/
def liftAndRecombine {p n : ℕ} [Fact p.Prime] (f : IntegerCode)
    (g : Fin n → Polynomial (ZMod p)) : Split :=
  let k := liftLevel p f
  let G := JointGeometry.GEO02.Hensel.liftFactors g (k := k) (normalizedValue _ f)
  recombine f G

theorem liftAndRecombine_correct {p n : ℕ} [Fact p.Prime] (f : IntegerCode)
    (g : Fin n → Polynomial (ZMod p)) (hf : Part f)
    (hp : Specs.GEO02.GoodPrime.Good (integerPolynomial f) p)
    (hg : GoodFactors (integerPolynomial f) g) :
    ModularSplit f (liftAndRecombine f g) := by
  let k := liftLevel p f
  let F := integerPolynomial f
  let A := normalizedValue (p ^ (k + 1)) f
  let G := JointGeometry.GEO02.Hensel.liftFactors g (k := k) A
  have hN : 1 < p ^ (k + 1) := modulus_gt_one
  letI : Fact (1 < p ^ (k + 1)) := ⟨hN⟩
  have hA : A = normalized (p ^ (k + 1)) F := normalizedValue_eq _ _
  have hu : IsUnit (F.leadingCoeff : Coeff p k) := unit_of_good hg.1
  have ha : A.Monic := hA.symm ▸ (normalized_monic_degree F hu).1
  have hr : A.map (residue p k) = ∏ i, g i := by
    rw [hA, normalized_residue F hu, hg.2.2.2]
  have hl := JointGeometry.GEO02.Hensel.liftFactors_exact A g ha (good_residueFactors hg) hr
  change IsFactorization A g G at hl
  rw [hA] at hl
  have hb := liftLevel_sufficient f hp.1
  exact ⟨p, k, n, hp, hb, g, G, hg, hl, recombine_correct f g G hf hb hg hl⟩

/-- A successful modular call gives two primitive square-free parts of smaller
positive degree. An exhausted call certifies irreducibility over the rationals. -/
theorem modularSplit_correct (f : IntegerCode) (hf : Part f) (result : Split)
    (hsplit : ModularSplit f result) :
    match result with
    | none => Irreducible (rationalImage (integerPolynomial f))
    | some (g, q) =>
      Part g ∧ Part q ∧
      (integerPolynomial g).natDegree < (integerPolynomial f).natDegree ∧
      (integerPolynomial q).natDegree < (integerPolynomial f).natDegree ∧
      integerPolynomial f = integerPolynomial g * integerPolynomial q := by
  obtain ⟨p, k, n, hp, hb, g, G, hgood, hlift, hr⟩ := hsplit
  letI : Fact p.Prime := ⟨hp.1⟩
  let F := integerPolynomial f
  cases result with
  | none =>
    apply JointGeometry.GEO02.Recombine.irreducibleOfExhaustion F g G
      hf.1 hf.2.2.1 hf.2.1 hb hgood hlift
    intro s b hab
    have he : ((b.toNat : ℕ) : ℤ) = b := Int.toNat_of_nonneg hab.2.2.1.le
    have hx : (s, b.toNat) ∈ recombinationIndices n F.leadingCoeff.natAbs :=
      (JointGeometry.GEO02.Recombine.mem_recombinationIndices hf.2.1 s b.toNat).mpr
        (by rwa [he])
    simpa only [he] using hr s b.toNat hx
  | some pair =>
    obtain ⟨a, b⟩ := pair
    obtain ⟨s, c, hc, ha, hprod⟩ := hr
    let A := integerPolynomial a
    let B := integerPolynomial b
    have hca := JointGeometry.GEO02.Recombine.candidateShape F g G hf.2.2.1 hf.2.1
      hb hgood hlift s c
      ((JointGeometry.GEO02.Recombine.mem_recombinationIndices hf.2.1 _ _).mp hc)
    have hAdeg : 0 < A.natDegree ∧ A.natDegree < F.natDegree := by
      change 0 < (integerPolynomial a).natDegree ∧ (integerPolynomial a).natDegree < F.natDegree
      rw [ha]
      exact hca.2.2
    have hApos : 0 < A.leadingCoeff := by
      change 0 < (integerPolynomial a).leadingCoeff
      rw [ha, hca.1]
      exact (JointGeometry.GEO02.Recombine.mem_recombinationIndices hf.2.1 _ _ |>.mp hc).2.2.1
    change F = A * B at hprod
    have hBpos : 0 < B.leadingCoeff := by
      apply pos_of_mul_pos_right ?_ hApos.le
      rw [← leadingCoeff_mul, ← hprod]
      exact hf.2.1
    have hdeg : F.natDegree = A.natDegree + B.natDegree := by
      rw [hprod, natDegree_mul (leadingCoeff_ne_zero.mp hApos.ne') (leadingCoeff_ne_zero.mp hBpos.ne')]
    have hAdvd : A ∣ F := ⟨B, hprod⟩
    have hBdvd : B ∣ F := ⟨A, by rw [hprod, mul_comm]⟩
    have hratsq : Squarefree (rationalImage F) := hf.2.2.2
    change Part a ∧ Part b ∧ A.natDegree < F.natDegree ∧ B.natDegree < F.natDegree ∧ F = A * B
    have hBd : 0 < B.natDegree := by omega
    exact ⟨⟨Polynomial.isPrimitive_of_dvd hf.1 hAdvd, hApos, hAdeg.1,
        Squarefree.squarefree_of_dvd (map_dvd (mapRingHom (Int.castRingHom ℚ)) hAdvd) hratsq⟩,
      ⟨Polynomial.isPrimitive_of_dvd hf.1 hBdvd, hBpos, hBd,
        Squarefree.squarefree_of_dvd (map_dvd (mapRingHom (Int.castRingHom ℚ)) hBdvd) hratsq⟩,
      hAdeg.2, by omega, hprod⟩


private def words {α : Type*} (alphabet : List α) : ℕ → List (List α)
  | 0 => [[]]
  | d + 1 => alphabet.flatMap fun a => (words alphabet d).map (a :: ·)

private theorem mem_words {α : Type*} (alphabet : List α) (d : ℕ) (l : List α) :
    l ∈ words alphabet d ↔ l.length = d ∧ ∀ a ∈ l, a ∈ alphabet := by
  induction d generalizing l with
  | zero => cases l <;> simp [words]
  | succ d ih =>
    cases l with
    | nil => simp [words, List.mem_flatMap]
    | cons a l => simp [words, List.mem_flatMap, ih, and_assoc, and_left_comm]

private def residueAlphabet (p : ℕ) : List (ZMod p) :=
  (List.range p).map fun (a : ℕ) => (a : ZMod p)

private theorem mem_residueAlphabet {p : ℕ} [NeZero p] (a : ZMod p) :
    a ∈ residueAlphabet p := by
  rw [residueAlphabet, List.mem_map]
  refine ⟨a.val, List.mem_range.mpr a.val_lt, ?_⟩
  exact ZMod.natCast_zmod_val a

private def monicFromCoeffs {p : ℕ} (l : List (ZMod p)) : Polynomial (ZMod p) :=
  Polynomial.ofFn (l.length + 1) fun i =>
    if i.val = l.length then 1 else l.getD i 0

private theorem monicFromCoeffs_spec {p : ℕ} [Fact p.Prime] (l : List (ZMod p)) :
    (monicFromCoeffs l).Monic ∧ (monicFromCoeffs l).natDegree = l.length := by
  have hc : (monicFromCoeffs l).coeff l.length = 1 := by
    rw [monicFromCoeffs, ofFn_coeff_eq_val_of_lt _ (Nat.lt_succ_self _)]
    simp only [ite_true]
  have hd : (monicFromCoeffs l).natDegree = l.length := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (hc.symm ▸ one_ne_zero)
    unfold monicFromCoeffs
    exact Nat.le_of_lt_succ (ofFn_natDegree_lt (by omega) _)
  exact ⟨by rw [Monic, leadingCoeff, hd, hc], hd⟩

private def monicCandidates (p d : ℕ) : List (Polynomial (ZMod p)) :=
  (words (residueAlphabet p) d).map monicFromCoeffs

private theorem mem_monicCandidates {p d : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) :
    f ∈ monicCandidates p d ↔ f.Monic ∧ f.natDegree = d := by
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
    obtain ⟨hm, hd⟩ := monicFromCoeffs_spec l
    exact ⟨hm, hd.trans ((mem_words _ _ _).mp hl).1⟩
  · rintro ⟨hm, rfl⟩
    let l := List.ofFn (fun i : Fin f.natDegree => f.coeff i)
    have hlen : l.length = f.natDegree := List.length_ofFn
    refine List.mem_map.mpr ⟨l, (mem_words _ _ _).mpr
      ⟨hlen, fun a _ => mem_residueAlphabet a⟩, ?_⟩
    ext i
    unfold monicFromCoeffs
    by_cases hlt : i < l.length + 1
    · rw [ofFn_coeff_eq_val_of_lt _ hlt]
      by_cases heq : i = l.length
      · rw [ite_eq_left heq, heq, hlen, coeff_natDegree, hm.leadingCoeff]
      · rw [ite_eq_right heq, List.getD_eq_getElem?_getD]
        have hi : i < f.natDegree := by omega
        change (List.ofFn (fun j : Fin f.natDegree => f.coeff j))[i]?.getD 0 = _
        rw [List.getElem?_ofFn, dite_eq_left hi]
        rfl
    · rw [ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_gt hlt),
        coeff_eq_zero_of_natDegree_lt (by omega)]

private def residuePairs {p : ℕ} (f : Polynomial (ZMod p)) :
    List (Polynomial (ZMod p) × Polynomial (ZMod p)) :=
  ((List.range f.natDegree).filter (· != 0)).flatMap fun d =>
    (monicCandidates p d).flatMap fun a =>
      (monicCandidates p (f.natDegree - d)).map fun b => (a, b)

private theorem mem_residuePairs {p : ℕ} [Fact p.Prime] (f a b : Polynomial (ZMod p)) :
    (a, b) ∈ residuePairs f ↔ a.Monic ∧ b.Monic ∧
      0 < a.natDegree ∧ 0 < b.natDegree ∧ a.natDegree + b.natDegree = f.natDegree := by
  simp only [residuePairs, List.mem_flatMap, List.mem_filter, List.mem_range,
    bne_iff_ne, ne_eq, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨d, ⟨hd, hdz⟩, a', ha', b', hb', rfl, rfl⟩
    have ha := (mem_monicCandidates _).mp ha'
    have hb := (mem_monicCandidates _).mp hb'
    exact ⟨ha.1, hb.1, by omega, by omega, by omega⟩
  · rintro ⟨ha, hb, hda, hdb, hd⟩
    refine ⟨a.natDegree, ⟨by omega, by omega⟩,
      a, (mem_monicCandidates _).mpr ⟨ha, rfl⟩,
      b, (mem_monicCandidates _).mpr ⟨hb, by omega⟩, rfl, rfl⟩

private def residueSplit {p : ℕ} (f : Polynomial (ZMod p)) :
    Option (Polynomial (ZMod p) × Polynomial (ZMod p)) :=
  (residuePairs f).find? fun (a, b) => decide (coefficientMul a b = f)

private theorem residueSplit_some {p : ℕ} [Fact p.Prime] {f a b : Polynomial (ZMod p)}
    (h : residueSplit f = some (a, b)) :
    a.Monic ∧ b.Monic ∧ a.natDegree < f.natDegree ∧ b.natDegree < f.natDegree ∧ a * b = f := by
  have hm := (mem_residuePairs f a b).mp (List.mem_of_find?_eq_some h)
  have he := List.find?_some h
  change decide (coefficientMul a b = f) = true at he
  rw [decide_eq_true_eq, coefficientMul_eq] at he
  exact ⟨hm.1, hm.2.1, by omega, by omega, he⟩

private theorem residueSplit_none {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hm : f.Monic) (hd : 0 < f.natDegree) (h : residueSplit f = none) : Irreducible f := by
  refine hm.irreducible_iff_natDegree.mpr ⟨hm.natDegree_pos.mp hd, ?_⟩
  intro a b ha hb hab
  by_contra! hz
  have hsum := ha.natDegree_mul hb
  rw [hab] at hsum
  have hmem := (mem_residuePairs f a b).mpr ⟨ha, hb, by omega, by omega, hsum.symm⟩
  have hx := List.find?_eq_none.mp h _ hmem
  change ¬ decide (coefficientMul a b = f) = true at hx
  simp [coefficientMul_eq, hab] at hx

/-- A finite-field factoring routine using exhaustive monic splits. -/
def residueFactorFuel {p : ℕ} : ℕ → Polynomial (ZMod p) → Option (List (Polynomial (ZMod p)))
  | 0, _ => none
  | fuel + 1, f =>
    if f.natDegree = 0 then some []
    else
      match residueSplit f with
      | none => some [f]
      | some (a, b) => do
        let left ← residueFactorFuel fuel a
        let right ← residueFactorFuel fuel b
        pure (left ++ right)

theorem residueFactorFuel_correct {p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
    (hm : f.Monic) {fuel : ℕ} (hf : f.natDegree < fuel) :
    ∃ l, residueFactorFuel fuel f = some l ∧ l.prod = f ∧
      ∀ a ∈ l, a.Monic ∧ Irreducible a := by
  induction fuel generalizing f with
  | zero => omega
  | succ fuel ih =>
    rw [residueFactorFuel]
    split
    · rename_i hz
      refine ⟨[], rfl, ?_, by simp⟩
      exact (eq_one_of_monic_natDegree_zero hm hz).symm
    · rename_i hn
      cases hs : residueSplit f with
      | none =>
        exact ⟨[f], rfl, by simp, by
          simpa using And.intro hm (residueSplit_none hm (Nat.pos_of_ne_zero hn) hs)⟩
      | some pair =>
        obtain ⟨a, b⟩ := pair
        obtain ⟨ha, hb, hda, hdb, he⟩ := residueSplit_some hs
        obtain ⟨l, hl, hla, hli⟩ := ih ha (by omega)
        obtain ⟨r, hr, hrb, hri⟩ := ih hb (by omega)
        refine ⟨l ++ r, by simp [hl, hr], by rw [List.prod_append, hla, hrb, he], ?_⟩
        exact fun c hc => (List.mem_append.mp hc).elim (hli c) (hri c)

private theorem nodup_squarefree_prod {R : Type*} [CommMonoid R] (l : List R)
    (hf : Squarefree l.prod) (hu : ∀ a ∈ l, ¬ IsUnit a) : l.Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons]
    have hsq : Squarefree (a * l.prod) := hf
    constructor
    · intro ha
      exact hu a (by simp) (hsq a (mul_dvd_mul_left a (List.dvd_prod ha)))
    · exact ih (Squarefree.squarefree_of_dvd (dvd_mul_left _ _) hsq)
        (fun a ha => hu a (List.mem_cons_of_mem _ ha))


open private map_eq_scalar_normalized from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Recombine

/-- Choose a good prime, factor the monic reduction, lift, and check integer
recombinations. The precondition supplies the termination proof for prime search. -/
def modularSplit : SplitAlgorithm := fun f h =>
  let p := goodPrimeFor f h
  letI : Fact p.Prime := ⟨(goodPrimeFor_correct f h).1⟩
  let A := normalizedValue p f
  let l := (residueFactorFuel (A.natDegree + 1) A).getD []
  liftAndRecombine f l.get

set_option maxHeartbeats 1000000 in
theorem modularSplit_exact (f : IntegerCode) (hf : Part f) :
    ModularSplit f (modularSplit f hf) := by
  let p := goodPrimeFor f hf
  have hp := goodPrimeFor_correct f hf
  letI : Fact p.Prime := ⟨hp.1⟩
  let F := integerPolynomial f
  let A := normalizedValue p f
  have hA : A = normalized p F := normalizedValue_eq p f
  have hne : (F.leadingCoeff : ZMod p) ≠ 0 :=
    mt (ZMod.intCast_zmod_eq_zero_iff_dvd F.leadingCoeff p).mp hp.2.1
  have hu : IsUnit (F.leadingCoeff : ZMod p) := isUnit_iff_ne_zero.mpr hne
  have hm : A.Monic := hA.symm ▸ (normalized_monic_degree F hu).1
  have hs : Squarefree A := by
    have hs := hp.2.2.2
    change Squarefree (F.map (Int.castRingHom (ZMod p))) at hs
    rw [map_eq_scalar_normalized F hu, ← hA] at hs
    exact hs.of_mul_right
  obtain ⟨l, hres, hprod, hirr⟩ := residueFactorFuel_correct hm (Nat.lt_succ_self A.natDegree)
  have hnodup := nodup_squarefree_prod l (hprod.symm ▸ hs) fun a ha =>
    (hirr a ha).2.not_isUnit
  have hgood : GoodFactors F l.get := by
    refine ⟨hne, fun i => hirr _ (List.get_mem _ _), hnodup.injective_get, ?_⟩
    simpa only [List.get_eq_getElem, Fin.prod_univ_getElem, ← hA] using hprod
  have hout : modularSplit f hf = liftAndRecombine f l.get := by
    change (let l' := (residueFactorFuel (A.natDegree + 1) A).getD []
      liftAndRecombine f l'.get) = _
    rw [hres]
    rfl
  rw [hout]
  exact liftAndRecombine_correct f l.get hf hp hgood

/-- Recurse on both factors of each successful split, with the degree bound
providing enough fuel on every branch. -/
def integerFactorFuel (split : SplitAlgorithm)
    (exactSplit : ∀ f hf, ModularSplit f (split f hf)) :
    ℕ → (f : IntegerCode) → Part f → Option (List IntegerCode)
  | 0, _, _ => none
  | fuel + 1, f, hf =>
    match he : split f hf with
    | none => some [f]
    | some (a, b) => do
      let h := modularSplit_correct f hf (some (a, b)) (he ▸ exactSplit f hf)
      let left ← integerFactorFuel split exactSplit fuel a h.1
      let right ← integerFactorFuel split exactSplit fuel b h.2.1
      pure (left ++ right)

theorem integerFactorFuel_correct (split : SplitAlgorithm)
    (exactSplit : ∀ f hf, ModularSplit f (split f hf)) (fuel : ℕ)
    (f : IntegerCode) (hf : Part f) (hbound : (integerPolynomial f).natDegree < fuel) :
    ∃ l, integerFactorFuel split exactSplit fuel f hf = some l ∧
      (l.map integerPolynomial).prod = integerPolynomial f ∧
      (∀ a ∈ l, Part a ∧ Irreducible (rationalImage (integerPolynomial a))) ∧
      SplitTree split f l := by
  induction fuel generalizing f with
  | zero => omega
  | succ fuel ih =>
    rw [integerFactorFuel]
    split
    · rename_i he
      have hi : Irreducible (rationalImage (integerPolynomial f)) :=
        modularSplit_correct f hf none (he ▸ exactSplit f hf)
      exact ⟨[f], rfl, by simp, by simpa using And.intro hf hi, .leaf hf he⟩
    · rename_i a b he
      have hs := modularSplit_correct f hf (some (a, b)) (he ▸ exactSplit f hf)
      obtain ⟨l, hl, hla, hli, hlt⟩ := ih a hs.1 (by have := hs.2.2.1; omega)
      obtain ⟨r, hr, hrb, hri, hrt⟩ := ih b hs.2.1 (by have := hs.2.2.2.1; omega)
      refine ⟨l ++ r, ?_, ?_, ?_, .branch hf he hlt hrt⟩
      · dsimp only
        rw [hl, hr]
        rfl
      · rw [List.map_append, List.prod_append, hla, hrb, ← hs.2.2.2.2]
      · exact fun c hc => (List.mem_append.mp hc).elim (hli c) (hri c)


private theorem rationalImage_lc_ne_zero {f : Polynomial ℤ} (hf : f ≠ 0) :
    (f.leadingCoeff : ℚ) ≠ 0 := by
  exact_mod_cast (leadingCoeff_ne_zero.mpr hf)

private theorem monicImage_monic {f : Polynomial ℤ} (hf : f ≠ 0) : (monicImage f).Monic := by
  rw [monicImage, mul_comm]
  have hmap : (rationalImage f).leadingCoeff = (f.leadingCoeff : ℚ) := by
    exact leadingCoeff_map_of_injective (f := Int.castRingHom ℚ) Int.cast_injective f
  rw [← hmap]
  exact monic_mul_leadingCoeff_inv ((Polynomial.map_ne_zero_iff Int.cast_injective).mpr hf)

private theorem associated_monicImage (f : Polynomial ℤ) (hf : f ≠ 0) :
    Associated (rationalImage f) (monicImage f) := by
  have hu : IsUnit (C ((f.leadingCoeff : ℚ)⁻¹)) := isUnit_C.mpr
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (rationalImage_lc_ne_zero hf)))
  unfold monicImage
  exact (associated_unit_mul_left (rationalImage f) (C ((f.leadingCoeff : ℚ)⁻¹)) hu).symm

private def monicCode (f : IntegerCode) : RationalCode :=
  let F := integerValue f
  List.ofFn fun i : Fin (F.natDegree + 1) => (F.coeff i : ℚ) / (F.leadingCoeff : ℚ)

private theorem rationalPolynomial_monicCode (f : IntegerCode) :
    rationalPolynomial (monicCode f) = monicImage (integerPolynomial f) := by
  ext i
  rw [rationalPolynomial, coeff_list_ofFn, monicImage, coeff_C_mul, coeff_map]
  simp only [monicCode]
  rw [integerValue_eq]
  change (List.ofFn (fun j : Fin ((integerPolynomial f).natDegree + 1) =>
    ((integerPolynomial f).coeff j : ℚ) / ((integerPolynomial f).leadingCoeff : ℚ)))[i]?.getD 0 =
      ((integerPolynomial f).leadingCoeff : ℚ)⁻¹ * ((integerPolynomial f).coeff i : ℚ)
  rw [List.getElem?_ofFn]
  split
  · simp only [Option.getD_some, div_eq_mul_inv, mul_comm]
  · rename_i hi
    rw [Option.getD_none, coeff_eq_zero_of_natDegree_lt (by omega), Int.cast_zero, mul_zero]

private theorem monicImage_mul (a b : Polynomial ℤ) :
    monicImage (a * b) = monicImage a * monicImage b := by
  simp only [monicImage, rationalImage, leadingCoeff_mul, Int.cast_mul, mul_inv_rev, map_mul, Polynomial.map_mul]
  ac_rfl

private theorem monicImage_list_prod (l : List IntegerCode) :
    monicImage (l.map integerPolynomial).prod = (l.map fun a => monicImage (integerPolynomial a)).prod := by
  induction l with
  | nil => simp [monicImage, rationalImage]
  | cons a l ih => simp only [List.map_cons, List.prod_cons, monicImage_mul, ih]

private abbrev TaggedLeaves := List (List IntegerCode × ℕ)

private def outputFactors (leaves : TaggedLeaves) : List (RationalCode × ℕ) :=
  leaves.flatMap fun (fs, m) => fs.map fun a => (monicCode a, m)

private noncomputable def semanticFactors (leaves : TaggedLeaves) : List (Polynomial ℚ × ℕ) :=
  leaves.flatMap fun (fs, m) => fs.map fun a => (monicImage (integerPolynomial a), m)

private theorem semantic_outputFactors (leaves : TaggedLeaves) :
    (outputFactors leaves).map (fun (g, m) => (rationalPolynomial g, m)) =
      semanticFactors leaves := by
  simp [outputFactors, semanticFactors, List.map_flatMap, List.map_map, Function.comp_def,
    rationalPolynomial_monicCode]

private def factorPartsFuel (split : SplitAlgorithm)
    (exactSplit : ∀ f hf, ModularSplit f (split f hf)) (fuel : ℕ) :
    (parts : Parts) → (∀ x ∈ parts, Part x.1) → Option TaggedLeaves
  | [], _ => some []
  | (f, m) :: ps, h => do
    let block ← integerFactorFuel split exactSplit fuel f (h (f, m) List.mem_cons_self)
    let more ← factorPartsFuel split exactSplit fuel ps (fun x hx => h x (List.mem_cons_of_mem _ hx))
    pure ((block, m) :: more)

private def BlockCorrect (split : SplitAlgorithm) (x : IntegerCode × ℕ)
    (y : List IntegerCode × ℕ) : Prop :=
  SplitTree split x.1 y.1 ∧ x.2 = y.2 ∧
    (y.1.map integerPolynomial).prod = integerPolynomial x.1 ∧
    ∀ a ∈ y.1, Part a ∧ Irreducible (rationalImage (integerPolynomial a))

private theorem factorPartsFuel_correct (split : SplitAlgorithm)
    (exactSplit : ∀ f hf, ModularSplit f (split f hf)) (fuel : ℕ) (parts : Parts)
    (h : ∀ x ∈ parts, Part x.1)
    (hb : ∀ x ∈ parts, (integerPolynomial x.1).natDegree < fuel) :
    ∃ out, factorPartsFuel split exactSplit fuel parts h = some out ∧
      List.Forall₂ (BlockCorrect split) parts out := by
  induction parts with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons x parts ih =>
    obtain ⟨a, m⟩ := x
    have ha := h (a, m) (by simp)
    obtain ⟨l, hl, hprod, hg, ht⟩ :=
      integerFactorFuel_correct split exactSplit fuel a ha (hb (a, m) (by simp))
    obtain ⟨ls, hs, hc⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    refine ⟨(l, m) :: ls, ?_, .cons ⟨ht, rfl, hprod, hg⟩ hc⟩
    simp only [factorPartsFuel, hl, hs]
    rfl

private theorem block_facts (split : SplitAlgorithm) {x : IntegerCode × ℕ}
    {y : List IntegerCode × ℕ} (hx : Part x.1) (h : BlockCorrect split x y) :
    let fs := y.1.map fun a => monicImage (integerPolynomial a)
    fs.prod = monicImage (integerPolynomial x.1) ∧ fs.Nodup ∧
    (∀ a ∈ fs, a.Monic ∧ Irreducible a ∧ a ∣ rationalImage (integerPolynomial x.1)) := by
  let fs := y.1.map fun a => monicImage (integerPolynomial a)
  have hx0 := leadingCoeff_ne_zero.mp hx.2.1.ne'
  have hprod : fs.prod = monicImage (integerPolynomial x.1) := by
    rw [← h.2.2.1, monicImage_list_prod]
  have hs : Squarefree fs.prod := by
    rw [hprod]
    exact (associated_monicImage _ hx0).squarefree_iff.mp hx.2.2.2
  have hgood (a) (ha : a ∈ fs) : a.Monic ∧ Irreducible a := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have hh := h.2.2.2 b hb
    have h0 := leadingCoeff_ne_zero.mp hh.1.2.1.ne'
    exact ⟨monicImage_monic h0, (associated_monicImage _ h0).irreducible hh.2⟩
  exact ⟨hprod, nodup_squarefree_prod fs hs fun a ha => (hgood a ha).2.not_isUnit,
    fun a ha => ⟨(hgood a ha).1, (hgood a ha).2,
      ((hprod ▸ List.dvd_prod ha : a ∣ monicImage (integerPolynomial x.1))).trans
        (associated_monicImage _ hx0).symm.dvd⟩⟩


open private weighted_emultiplicity from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_02

private theorem block_origin {split : SplitAlgorithm} {parts : Parts} {leaves : TaggedLeaves}
    (h : List.Forall₂ (BlockCorrect split) parts leaves)
    (hp : ∀ x ∈ parts, Part x.1 ∧ 0 < x.2) (z : Polynomial ℚ × ℕ)
    (hz : z ∈ semanticFactors leaves) :
    ∃ x ∈ parts, z.1.Monic ∧ Irreducible z.1 ∧ 0 < z.2 ∧
      z.1 ∣ rationalImage (integerPolynomial x.1) := by
  induction h with
  | nil => simp [semanticFactors] at hz
  | @cons x y xs ys hxy htail ih =>
    change z ∈ (y.1.map fun a => (monicImage (integerPolynomial a), y.2)) ++ semanticFactors ys at hz
    rcases List.mem_append.mp hz with hz | hz
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      obtain ⟨hx, hm⟩ := hp x (by simp)
      have hb := (block_facts split hx hxy).2.2 _ (List.mem_map_of_mem ha)
      exact ⟨x, by simp, hb.1, hb.2.1, hxy.2.1 ▸ hm, hb.2.2⟩
    · obtain ⟨x', hx', hh⟩ := ih (fun x hx => hp x (List.mem_cons_of_mem _ hx)) hz
      exact ⟨x', List.mem_cons_of_mem _ hx', hh⟩

private theorem assembled_product {split : SplitAlgorithm} {parts : Parts} {leaves : TaggedLeaves}
    (h : List.Forall₂ (BlockCorrect split) parts leaves) :
    ((semanticFactors leaves).map fun (a, m) => a ^ m).prod =
      (parts.map fun (g, m) => monicImage (integerPolynomial g) ^ m).prod := by
  induction h with
  | nil => rfl
  | @cons x y xs ys hxy htail ih =>
    have hprod : ((y.1.map fun a => monicImage (integerPolynomial a) ^ y.2)).prod =
        monicImage (integerPolynomial x.1) ^ x.2 := by
      calc
        _ = ((y.1.map fun a => monicImage (integerPolynomial a)).prod) ^ y.2 :=
          List.prod_map_hom y.1 (fun a => monicImage (integerPolynomial a)) (powMonoidHom y.2)
        _ = _ := by rw [← monicImage_list_prod, hxy.2.2.1, ← hxy.2.1]
    change (((y.1.map fun a => (monicImage (integerPolynomial a), y.2)) ++
      semanticFactors ys).map fun (a, m) => a ^ m).prod = _
    rw [List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons, List.map_map]
    exact congrArg (· * _) hprod

private theorem assembled_nodup {split : SplitAlgorithm} {parts : Parts} {leaves : TaggedLeaves}
    (h : List.Forall₂ (BlockCorrect split) parts leaves)
    (hp : ∀ x ∈ parts, Part x.1 ∧ 0 < x.2)
    (hc : parts.Pairwise (fun x y =>
      IsCoprime (rationalImage (integerPolynomial x.1)) (rationalImage (integerPolynomial y.1)))) :
    ((semanticFactors leaves).map Prod.fst).Nodup := by
  induction h with
  | nil => simp [semanticFactors]
  | @cons x y xs ys hxy htail ih =>
    let fs := y.1.map fun a => monicImage (integerPolynomial a)
    have hblock := block_facts split (hp x (by simp)).1 hxy
    have htailp : ∀ a ∈ xs, Part a.1 ∧ 0 < a.2 := fun a ha => hp a (List.mem_cons_of_mem _ ha)
    rw [List.pairwise_cons] at hc
    have heq : ((semanticFactors (y :: ys)).map Prod.fst) =
        fs ++ ((semanticFactors ys).map Prod.fst) := by
      simp [semanticFactors, fs, List.map_map, Function.comp_def]
    rw [heq, List.nodup_append]
    refine ⟨hblock.2.1, ih htailp hc.2, ?_⟩
    intro a ha a' hz he
    subst a'
    obtain ⟨z, hz', heq'⟩ := List.mem_map.mp hz
    rw [← heq'] at ha
    obtain ⟨x', hx', _, hi, _, hd⟩ := block_origin htail htailp z hz'
    exact hi.not_isUnit ((hc.1 x' hx').isUnit_of_dvd' (hblock.2.2 z.1 ha).2.2 hd)

private theorem assemble_correct {split : SplitAlgorithm} {parts : Parts} {leaves : TaggedLeaves}
    {f : Polynomial ℚ} (hf : f ≠ 0) (hp : PartsCorrect f parts)
    (h : List.Forall₂ (BlockCorrect split) parts leaves) :
    Correct f (f.leadingCoeff, outputFactors leaves) := by
  let groups := semanticFactors leaves
  let product := (groups.map fun (g, m) => g ^ m).prod
  have hp' : f = C f.leadingCoeff * product := hp.2.2.2.trans
    (congrArg (C f.leadingCoeff * ·) (assembled_product h).symm)
  have hn := assembled_nodup h hp.1 hp.2.2.1
  have hg (x : Polynomial ℚ × ℕ) (hx : x ∈ groups) :
      x.1.Monic ∧ Irreducible x.1 ∧ 0 < x.2 := by
    obtain ⟨_, _, hm, hi, hn, _⟩ := block_origin h hp.1 x hx
    exact ⟨hm, hi, hn⟩
  unfold Correct
  rw [semantic_outputFactors]
  refine ⟨rfl, ?_, hn, hp'⟩
  intro x hx
  obtain ⟨hm, hi, hd⟩ := hg x hx
  refine ⟨hm, hi, hd, ?_⟩
  have hcounts := (weighted_emultiplicity hi hm groups hn (fun a ha =>
    ⟨(hg a ha).1, (hg a ha).2.1⟩)).1 x.2 hx
  change emultiplicity x.1 product = (x.2 : ℕ∞) at hcounts
  have hu : IsUnit (C f.leadingCoeff) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hf))
  have hmultip : emultiplicity x.1 f = (x.2 : ℕ∞) := by
    rw [hp', emultiplicity_mul hi.prime, emultiplicity_eq_zero.mpr
      (fun hd => hi.not_isUnit (isUnit_of_dvd_unit hd hu)), zero_add, hcounts]
  exact ENat.natCast_inj.mp (hmultip.symm.trans
    (FiniteMultiplicity.of_prime_left hi.prime hf).emultiplicity_eq_multiplicity)

private theorem degree_zero_output {f : Polynomial ℚ} (hf : f ≠ 0) (hd : f.natDegree = 0)
    {out : Output} (h : Correct f out) : out.2 = [] := by
  cases he : out.2 with
  | nil => rfl
  | cons x xs =>
    have hm := h.2.1 (rationalPolynomial x.1, x.2) (by rw [he]; simp)
    have hfdvd : rationalPolynomial x.1 ∣ f := by
      rw [h.2.2.2, he, List.map_cons, List.map_cons, List.prod_cons]
      exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt hm.2.2.1)) _) _
    have hp := natDegree_le_of_dvd hfdvd hf
    have hn : 0 < (rationalPolynomial x.1).natDegree :=
      hm.1.natDegree_pos.mpr fun he => hm.2.1.not_isUnit (he.symm ▸ isUnit_one)
    omega

private abbrev Preprocessor := (f : RationalCode) → rationalPolynomial f ≠ 0 → Parts

private def assemble (prep : Preprocessor)
    (exactPrep : ∀ f hf, PartsCorrect (rationalPolynomial f) (prep f hf))
    (fuel : ℕ) (f : RationalCode) (hf : rationalPolynomial f ≠ 0) : Option Output := do
  let parts := prep f hf
  let leaves ← factorPartsFuel modularSplit modularSplit_exact fuel parts
    (fun x hx => ((exactPrep f hf).1 x hx).1)
  pure ((rationalPolynomial f).leadingCoeff, outputFactors leaves)

private def partFuel (parts : Parts) : ℕ :=
  parts.toFinset.sup (fun x => (integerValue x.1).natDegree) + 1

private theorem assemble_exact (prep : Preprocessor)
    (exactPrep : ∀ f hf, PartsCorrect (rationalPolynomial f) (prep f hf))
    (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    ∃ out, assemble prep exactPrep (partFuel (prep f hf)) f hf = some out ∧
      ExactVia (prep f hf) modularSplit f out ∧
      ((rationalPolynomial f).natDegree = 0 → out.2 = []) := by
  let parts := prep f hf
  let fuel := partFuel parts
  have hb (x) (hx : x ∈ parts) : (integerPolynomial x.1).natDegree < fuel := by
    rw [← integerValue_eq]
    let deg := fun x : IntegerCode × ℕ => (integerValue x.1).natDegree
    change deg x < parts.toFinset.sup deg + 1
    exact Nat.lt_succ_of_le (Finset.le_sup (f := deg) (List.mem_toFinset.mpr hx))
  obtain ⟨leaves, hl, hc⟩ := factorPartsFuel_correct modularSplit modularSplit_exact fuel parts
    (fun x hx => ((exactPrep f hf).1 x hx).1) hb
  let out : Output := ((rationalPolynomial f).leadingCoeff, outputFactors leaves)
  have hout : Correct (rationalPolynomial f) out :=
    assemble_correct hf (exactPrep f hf) hc
  refine ⟨out, ?_, ⟨hout, leaves, ?_, semantic_outputFactors leaves⟩,
    fun hd => degree_zero_output hf hd hout⟩
  · unfold assemble
    change (factorPartsFuel modularSplit modularSplit_exact fuel parts _ >>= _) = _
    rw [hl]
    rfl
  · exact hc.imp fun _ _ h => ⟨h.1, h.2.1⟩

private def integerCode (f : Polynomial ℤ) : IntegerCode :=
  List.ofFn fun i : Fin (f.natDegree + 1) => f.coeff i

private theorem integerPolynomial_integerCode (f : Polynomial ℤ) :
    integerPolynomial (integerCode f) = f := by
  ext i
  exact (coeff_integerPolynomial _ i).trans (coeff_encode f i)

private theorem monicImage_degree {f : Polynomial ℤ} (hf : f ≠ 0) :
    (monicImage f).natDegree = f.natDegree := by
  rw [monicImage, natDegree_C_mul_of_isUnit
    (isUnit_iff_ne_zero.mpr (inv_ne_zero (rationalImage_lc_ne_zero hf))),
    natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective]

private theorem positive_primitive_representative (g : Polynomial ℚ) (hm : g.Monic) :
    ∃ a : IntegerCode, (integerPolynomial a).IsPrimitive ∧
      0 < (integerPolynomial a).leadingCoeff ∧ monicImage (integerPolynomial a) = g := by
  let T : Polynomial ℤ := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g
  obtain ⟨d, hd, hT⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) g
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  change rationalImage T = d • g at hT
  have hT' : rationalImage T = C (d : ℚ) * g := by
    rw [hT, ← Int.cast_smul_eq_zsmul ℚ, smul_eq_C_mul]
  have hassoc : Associated g (rationalImage T) := by
    rw [hT']
    exact (associated_unit_mul_left g (C (d : ℚ)) (isUnit_C.mpr (isUnit_iff_ne_zero.mpr hd0))).symm
  have hnonzero : T ≠ 0 := by
    intro he
    rw [show T = 0 from he, rationalImage, Polynomial.map_zero] at hT'
    exact hm.ne_zero (by
      have := (mul_eq_zero.mp hT'.symm).resolve_left (C_ne_zero.mpr hd0)
      exact this)
  let U : Polynomial ℤ := T.primPart
  have hcontent : IsUnit (C (T.content : ℚ)) := by
    apply isUnit_C.mpr
    apply isUnit_iff_ne_zero.mpr
    exact_mod_cast (mt content_eq_zero_iff.mp hnonzero)
  have hU : Associated (rationalImage U) (rationalImage T) := by
    rw [show rationalImage T = C (T.content : ℚ) * rationalImage U by
      unfold U rationalImage
      have he := congrArg (Polynomial.map (Int.castRingHom ℚ)) T.eq_C_content_mul_primPart
      simpa only [Polynomial.map_mul, Polynomial.map_C, Int.coe_castRingHom] using he]
    exact (associated_unit_mul_left (rationalImage U) (C (T.content : ℚ)) hcontent).symm
  let V : Polynomial ℤ := if 0 < U.leadingCoeff then U else -U
  have hVassoc : Associated U V := by
    dsimp only [V]
    split
    · rfl
    · exact Associated.neg_right .rfl
  have hVpos : 0 < V.leadingCoeff := by
    dsimp only [V]
    split <;> rename_i hs
    · exact hs
    · rw [leadingCoeff_neg]
      have hn := leadingCoeff_ne_zero.mpr T.primPart_ne_zero
      change U.leadingCoeff ≠ 0 at hn
      omega
  have hVprim : V.IsPrimitive := Polynomial.isPrimitive_of_dvd T.isPrimitive_primPart
    hVassoc.symm.dvd
  have hVr : Associated (rationalImage U) (rationalImage V) :=
    hVassoc.map (mapRingHom (Int.castRingHom ℚ))
  refine ⟨integerCode V, ?_⟩
  rw [integerPolynomial_integerCode]
  refine ⟨hVprim, hVpos, eq_of_monic_of_associated
    (monicImage_monic (leadingCoeff_ne_zero.mp hVpos.ne')) hm ?_⟩
  exact (associated_monicImage V (leadingCoeff_ne_zero.mp hVpos.ne')).symm.trans
    (hVr.symm.trans (hU.trans hassoc.symm))

private theorem associated_list_prod {A R : Type*} [CommMonoid R] (l : List A)
    (f g : A → R) (h : ∀ x ∈ l, Associated (f x) (g x)) :
    Associated (l.map f).prod (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h a List.mem_cons_self).mul_mul (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem product_squarefree_parts (f : Polynomial ℚ) (hf : f ≠ 0) :
    ∃ parts : Parts, PartsCorrect f parts ∧
      Squarefree (parts.map fun x => rationalImage (integerPolynomial x.1)).prod := by
  classical
  let nf := UniqueFactorizationMonoid.normalizedFactors f
  let s := nf.toFinset
  let e := nf.count
  let t := s.image e
  let block := fun m => s.filter (fun g => e g = m)
  let P := fun m => ∏ g ∈ block m, g
  have hirr {g : Polynomial ℚ} (hg : g ∈ s) : Irreducible g ∧ g.Monic :=
    let h := (Polynomial.mem_normalizedFactors_iff hf).mp (Multiset.mem_toFinset.mp hg)
    ⟨h.1, h.2.1⟩
  have hcop : Set.Pairwise (↑s : Set (Polynomial ℚ)) IsRelPrime := by
    intro a ha b hb hne
    have haa := hirr ha
    have hbb := hirr hb
    exact haa.1.isRelPrime_iff_not_dvd.mpr fun hd =>
      hne (eq_of_monic_of_associated haa.2 hbb.2 (haa.1.associated_of_dvd hbb.1 hd))
  have htotal : Squarefree (∏ a ∈ s, a) :=
    Finset.squarefree_prod_of_pairwise_isCoprime hcop (fun a ha => (hirr ha).1.squarefree)
  have hmonic m : (P m).Monic :=
    monic_prod_of_monic _ _ fun g hg => (hirr (Finset.mem_filter.mp hg).1).2
  have hdegree m (hm : m ∈ t) : 0 < (P m).natDegree := by
    obtain ⟨a, has, ham⟩ := Finset.mem_image.mp hm
    have hab : a ∈ block m := Finset.mem_filter.mpr ⟨has, ham⟩
    have hd : a ∣ P m := Finset.dvd_prod_of_mem _ hab
    exact (hmonic m).natDegree_pos.mpr fun he =>
      (hirr has).1.not_isUnit (isUnit_of_dvd_one (he ▸ hd))
  have hpos m (hm : m ∈ t) : 0 < m := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
  have hsquare m : Squarefree (P m) :=
    Squarefree.squarefree_of_dvd (Finset.prod_dvd_prod_of_subset (block m) s id (Finset.filter_subset _ _)) htotal
  have hpair {m n : ℕ} (hne : m ≠ n) : IsCoprime (P m) (P n) := by
    apply IsRelPrime.isCoprime
    apply IsRelPrime.prod_left
    intro a ha
    apply IsRelPrime.prod_right
    intro b hb
    obtain ⟨has, ham⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbs, hbn⟩ := Finset.mem_filter.mp hb
    exact hcop has hbs fun he => hne (ham.symm.trans ((congrArg e he).trans hbn))
  have hnorm m := positive_primitive_representative (P m) (hmonic m)
  choose rep hrep using hnorm
  let I := t.sort
  let parts : Parts := I.map fun m => (rep m, m)
  have hprod : (∏ m ∈ t, P m ^ m) = nf.prod := by
    simp only [P, ← Finset.prod_pow]
    have he := Finset.prod_fiberwise_of_maps_to
      (s := s) (t := t) (g := e) (fun a ha => Finset.mem_image_of_mem e ha) (fun a => a ^ e a)
    rw [Finset.prod_multiset_count]
    refine Eq.trans ?_ he
    apply Finset.prod_congr rfl
    intro m _
    exact Finset.prod_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]
  have hall : (∏ m ∈ t, P m) = ∏ a ∈ s, a :=
    Finset.prod_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem e ha) id
  have hassoc m : Associated (rationalImage (integerPolynomial (rep m))) (P m) := by
    rw [← (hrep m).2.2]
    exact associated_monicImage _ (leadingCoeff_ne_zero.mp (hrep m).2.1.ne')
  have hindex : I.Nodup := Finset.sort_nodup _ _
  have hmem m (hm : m ∈ I) : m ∈ t := (Finset.mem_sort _).mp hm
  have hweighted :
      (parts.map fun (a, m) => monicImage (integerPolynomial a) ^ m).prod = nf.prod := by
    change ((I.map _).map _).prod = _
    rw [List.map_map]
    simp only [Function.comp_def, (hrep _).2.2]
    exact (by
      rw [← List.prod_toFinset _ hindex]
      simpa only [I, Finset.sort_toFinset] using hprod)
  refine ⟨parts, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hx
    have hr := hrep m
    refine ⟨⟨hr.1, hr.2.1, ?_, (hassoc m).squarefree_iff.mpr (hsquare m)⟩, hpos m (hmem m hm)⟩
    have hdeg := hdegree m (hmem m hm)
    rwa [← hr.2.2, monicImage_degree (leadingCoeff_ne_zero.mp hr.2.1.ne')] at hdeg
  · simpa [parts, List.map_map, Function.comp_def] using hindex
  · rw [List.pairwise_map]
    exact hindex.imp fun {m n} hmn =>
      isRelPrime_iff_isCoprime.mp fun z hz₁ hz₂ =>
        (hpair hmn).isUnit_of_dvd' (hz₁.trans (hassoc m).dvd) (hz₂.trans (hassoc n).dvd)
  · rw [hweighted]
    exact (leadingCoeff_mul_prod_normalizedFactors f).symm
  · change Squarefree (((I.map _).map _).prod)
    rw [List.map_map]
    apply (associated_list_prod I _ P (fun m _ => hassoc m)).squarefree_iff.mpr
    rw [← List.prod_toFinset _ hindex, show I.toFinset = t from Finset.sort_toFinset _ _, hall]
    exact htotal


open private test_iff from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_05_Prime

private def coefficientConstant {R : Type*} [Semiring R] [DecidableEq R] (r : R) : Polynomial R :=
  Polynomial.ofFn 1 fun _ => r

private theorem coefficientConstant_eq {R : Type*} [Semiring R] [DecidableEq R] (r : R) :
    coefficientConstant r = C r := by
  rw [coefficientConstant, ofFn_eq_sum_monomial]
  simp [monomial_zero_left]

private def coefficientPower {R : Type*} [CommSemiring R] [DecidableEq R] (a : Polynomial R) :
    ℕ → Polynomial R
  | 0 => coefficientConstant 1
  | m + 1 => coefficientMul (coefficientPower a m) a

private theorem coefficientPower_eq {R : Type*} [CommSemiring R] [DecidableEq R]
    (a : Polynomial R) (m : ℕ) : coefficientPower a m = a ^ m := by
  induction m with
  | zero => simp [coefficientPower, coefficientConstant_eq]
  | succ m ih => rw [coefficientPower, coefficientMul_eq, ih, pow_succ]

private def mulList {A R : Type*} [CommSemiring R] [DecidableEq R] (f : A → Polynomial R)
    (l : List A) : Polynomial R :=
  l.foldr (fun a acc => coefficientMul (f a) acc) (coefficientConstant 1)

private theorem mulList_eq {A R : Type*} [CommSemiring R] [DecidableEq R] (f : A → Polynomial R)
    (l : List A) : mulList f l = (l.map f).prod := by
  induction l with
  | nil => simp [mulList, coefficientConstant_eq]
  | cons a l ih =>
    change coefficientMul (f a) (mulList f l) = _
    rw [coefficientMul_eq, ih, List.map_cons, List.prod_cons]

private abbrev basicPart (x : IntegerCode × ℕ) : Prop :=
  let A := integerValue x.1
  (Finset.range (A.natDegree + 1)).gcd A.coeff = 1 ∧
    0 < A.leadingCoeff ∧ 0 < A.natDegree ∧ 0 < x.2

private theorem basicPart_iff (x : IntegerCode × ℕ) :
    basicPart x ↔ (integerPolynomial x.1).IsPrimitive ∧
      0 < (integerPolynomial x.1).leadingCoeff ∧ 0 < (integerPolynomial x.1).natDegree ∧ 0 < x.2 := by
  simp only [basicPart, integerValue_eq, ← content_eq_gcd_range_succ, isPrimitive_iff_content_eq_one]

private def rationalPartsProduct (f : Polynomial ℚ) (parts : Parts) : Polynomial ℚ :=
  coefficientMul (coefficientConstant f.leadingCoeff)
    (mulList (fun (a, m) => coefficientPower (rationalPolynomial (monicCode a)) m) parts)

private theorem rationalPartsProduct_eq (f : Polynomial ℚ) (parts : Parts) :
    rationalPartsProduct f parts =
      C f.leadingCoeff * (parts.map fun (a, m) => monicImage (integerPolynomial a) ^ m).prod := by
  rw [rationalPartsProduct, coefficientMul_eq, coefficientConstant_eq, mulList_eq]
  congr 2
  exact List.map_congr_left fun (a, m) _ => by
    change coefficientPower (rationalPolynomial (monicCode a)) m = _
    rw [coefficientPower_eq, rationalPolynomial_monicCode]

private def integerPartsProduct (parts : Parts) : Polynomial ℤ :=
  mulList (fun x => integerValue x.1) parts

private theorem rationalImage_partsProduct (parts : Parts) :
    rationalImage (integerPartsProduct parts) =
      (parts.map fun x => rationalImage (integerPolynomial x.1)).prod := by
  simp only [integerPartsProduct, mulList_eq, integerValue_eq, rationalImage]
  exact (List.prod_map_hom parts (fun x => integerPolynomial x.1)
    (mapRingHom (Int.castRingHom ℚ))).symm

private abbrev DecompositionCertificate := Parts × Specs.GEO02.GoodPrime.Certificate

/-- Check a square-free decomposition using coefficient arithmetic. A single
Bézout identity for the unweighted product certifies that all parts are
square-free and that they are pairwise coprime. -/
private def verifyParts (f : RationalCode) (w : DecompositionCertificate) : Bool :=
  decide ((∀ i : Fin w.1.length, basicPart (w.1.get i)) ∧
    (w.1.map Prod.snd).Nodup ∧ rationalPartsProduct (rationalPolynomial f) w.1 = rationalPolynomial f) &&
    Specs.GEO02.GoodPrime.test (integerPartsProduct w.1) w.2

private theorem squarefree_of_integerBezout_test (f : Polynomial ℤ)
    (w : Specs.GEO02.GoodPrime.Certificate)
    (h : Specs.GEO02.GoodPrime.test f w = true) : Squarefree (rationalImage f) := by
  obtain ⟨hc, he⟩ := (test_iff f w).mp h
  have hcr : (w.2.2 : ℚ) ≠ 0 := by exact_mod_cast hc
  have hmap := congrArg (Polynomial.map (Int.castRingHom ℚ)) he
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← Polynomial.derivative_map,
    Int.coe_castRingHom] at hmap
  apply PerfectField.separable_iff_squarefree.mp
  rw [Polynomial.separable_def]
  refine ⟨C ((w.2.2 : ℚ)⁻¹) * rationalImage (Specs.GEO02.GoodPrime.toPolynomial w.1),
    C ((w.2.2 : ℚ)⁻¹) * rationalImage (Specs.GEO02.GoodPrime.toPolynomial w.2.1), ?_⟩
  simp only [rationalImage, mul_assoc, ← mul_add, hmap, ← C_mul, inv_mul_cancel₀ hcr, C_1]

private theorem squarefree_list_product {A : Type*} (f : A → Polynomial ℚ) (l : List A)
    (h : Squarefree (l.map f).prod) :
    (∀ a ∈ l, Squarefree (f a)) ∧ l.Pairwise (fun a b => IsCoprime (f a) (f b)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, squarefree_mul_iff] at h
    have ht := ih h.2.2
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, ht.2⟩⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.2.1
      · exact ht.1 b hb
    · intro b hb
      exact IsRelPrime.isCoprime fun d h₁ h₂ =>
        h.1 h₁ (h₂.trans (List.dvd_prod (List.mem_map_of_mem hb)))

private theorem verifyParts_sound (f : RationalCode) (w : DecompositionCertificate)
    (hw : verifyParts f w = true) : PartsCorrect (rationalPolynomial f) w.1 := by
  obtain ⟨hcheck, hbezout⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨hbasic, hnodup, hprod⟩ := of_decide_eq_true hcheck
  have hs := squarefree_of_integerBezout_test _ _ hbezout
  rw [rationalImage_partsProduct] at hs
  obtain ⟨hpart, hpair⟩ := squarefree_list_product _ _ hs
  refine ⟨?_, hnodup, hpair, ?_⟩
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨hp, ha, hd, hm⟩ := (basicPart_iff _).mp (hbasic i)
    exact ⟨⟨hp, ha, hd, hpart _ hx⟩, hm⟩
  · rw [← rationalPartsProduct_eq]
    exact hprod.symm

private theorem verifyParts_exists (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    ∃ w, verifyParts f w = true := by
  obtain ⟨parts, hp, hsq⟩ := product_squarefree_parts (rationalPolynomial f) hf
  rw [← rationalImage_partsProduct] at hsq
  obtain ⟨u, v, c, hc, hbezout⟩ := JointGeometry.GEO02.GoodPrime.integerBezout _ hsq
  let w : DecompositionCertificate := (parts, integerCode u, integerCode v, c)
  refine ⟨w, Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩⟩
  · refine ⟨?_, hp.2.1, (rationalPartsProduct_eq _ _).trans hp.2.2.2.symm⟩
    intro i
    obtain ⟨h, hm⟩ := hp.1 (parts.get i) (List.get_mem _ _)
    exact (basicPart_iff _).mpr ⟨h.1, h.2.1, h.2.2.1, hm⟩
  · rw [test_iff]
    change c ≠ 0 ∧ integerValue (integerCode u) * integerPartsProduct parts +
      integerValue (integerCode v) * (integerPartsProduct parts).derivative = C c
    rw [integerValue_eq, integerValue_eq, integerPolynomial_integerCode, integerPolynomial_integerCode]
    exact ⟨hc, hbezout⟩

private def decompositionAt (f : RationalCode) (n : ℕ) : Option DecompositionCertificate :=
  (Encodable.decode n).filter (verifyParts f)

private theorem decomposition_exists (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    ∃ n, (decompositionAt f n).isSome = true := by
  obtain ⟨w, hw⟩ := verifyParts_exists f hf
  refine ⟨Encodable.encode w, ?_⟩
  unfold decompositionAt
  rw [Encodable.encodek, Option.filter_some, ite_eq_left hw]
  rfl

private def searchParts (f : RationalCode) (hf : rationalPolynomial f ≠ 0) : Parts :=
  let h := decomposition_exists f hf
  let n := Nat.find h
  ((decompositionAt f n).get (Nat.find_spec h)).1

private theorem searchParts_correct (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    PartsCorrect (rationalPolynomial f) (searchParts f hf) := by
  let n := Nat.find (decomposition_exists f hf)
  have he := Nat.find_spec (decomposition_exists f hf)
  let w := (decompositionAt f n).get he
  have hw : w ∈ decompositionAt f n := (Option.some_get he).symm
  exact verifyParts_sound f w (Option.mem_filter_iff.mp hw).2

/-- Constants have no nonconstant parts. For other inputs, search the finite codes
for a certified primitive square-free decomposition. -/
def preprocess : Preprocessor := fun f hf =>
  if (rationalPolynomial f).natDegree = 0 then [] else searchParts f hf

theorem preprocess_correct (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    PartsCorrect (rationalPolynomial f) (preprocess f hf) := by
  unfold preprocess
  split
  · rename_i hd
    refine ⟨by simp, by simp, by simp, ?_⟩
    simpa [leadingCoeff, hd] using eq_C_of_natDegree_eq_zero hd
  · exact searchParts_correct f hf

theorem exactFactorization : Specs.GEO02.RationalFactorization.exactFactorization := by
  refine ⟨preprocess, modularSplit, assemble preprocess preprocess_correct,
    preprocess_correct, modularSplit_exact, ?_⟩
  intro f hf
  exact ⟨partFuel (preprocess f hf), assemble_exact preprocess preprocess_correct f hf⟩

private theorem factor_isSome (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    (assemble preprocess preprocess_correct (partFuel (preprocess f hf)) f hf).isSome = true := by
  obtain ⟨out, he, _⟩ := assemble_exact preprocess preprocess_correct f hf
  rw [he]
  rfl

/-- Factor a nonzero rational polynomial stored as a list of exact rational coefficients. -/
def factor (f : RationalCode) (hf : rationalPolynomial f ≠ 0) : Output :=
  (assemble preprocess preprocess_correct (partFuel (preprocess f hf)) f hf).get (factor_isSome f hf)

theorem factor_correct (f : RationalCode) (hf : rationalPolynomial f ≠ 0) :
    ExactVia (preprocess f hf) modularSplit f (factor f hf) ∧
      ((rationalPolynomial f).natDegree = 0 → (factor f hf).2 = []) := by
  obtain ⟨out, he, hcorrect⟩ := assemble_exact preprocess preprocess_correct f hf
  have h := Option.some_get (factor_isSome f hf)
  change some (factor f hf) = _ at h
  exact (Option.some.inj (h.trans he)).symm ▸ hcorrect

/-- Every rational polynomial has an input coefficient code. -/
def rationalCode (f : Polynomial ℚ) : RationalCode :=
  List.ofFn (fun i : Fin (f.natDegree + 1) => f.coeff i)

theorem rationalPolynomial_rationalCode (f : Polynomial ℚ) :
    rationalPolynomial (rationalCode f) = f := by
  ext i
  exact (coeff_list_ofFn _ i).trans (coeff_encode f i)

end JointGeometry.GEO02.RationalFactorization
