import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C05_02_Split
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_02_Fixed
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear

import Batteries.Tactic.OpenPrivate
namespace JointGeometry.Berlekamp

open Polynomial
open Specs.GEO02.UnitDivision Specs.GEO02.Arithmetic
open Specs.GEO02.Xgcd hiding Code
open GEO02.IncrementalLinear hiding Valid
open GEO02.FieldLinear
open Specs.JointGeometry.Berlekamp.Split

open private division_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
open private lookup_raw add_spec nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private terms term terms_raw terms_perm terms_normalize normalize_valid le_trans le_total
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01
open private prod_factors from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C05_02_Fixed
open private value_add value_neg from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_IncrementalLinear
open private vector_ofFn from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FieldLinear

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u
variable {K : Type u} [Field K] {E : EffectiveField K} {o : StorageOrder 1}

abbrev computeSplit := @splitStep

local notation "P" => denote (F := E)
local notation "V" => Valid (F := E) o
local notation "D" => Specs.GEO02.Arithmetic.natDegree

private theorem coordinates_mk {f : K[X]} (hf : f.Monic) (p : K[X]) (i : Fin f.natDegree) :
    coordinates hf (AdjoinRoot.mk f p) i = (p %ₘ f).coeff i := by
  change (AdjoinRoot.powerBasisAux' hf).equivFun (AdjoinRoot.mk f p) i = _
  exact congrFun ((AdjoinRoot.powerBasisAux' hf).equivFun_apply _) i

private theorem basis_mk {f : K[X]} (hf : f.Monic) (j : Fin f.natDegree) :
    AdjoinRoot.powerBasisAux' hf j = AdjoinRoot.mk f (X ^ (j : ℕ)) := by
  have h := (AdjoinRoot.powerBasis' hf).basis_eq_pow j
  change AdjoinRoot.powerBasisAux' hf j = (AdjoinRoot.root f) ^ (j : ℕ) at h
  simpa only [map_pow, AdjoinRoot.mk_X] using h

theorem powerMatrix_exact : powerMatrixExact.{u} := by
  intro K _ _ f hf x
  let b := AdjoinRoot.powerBasisAux' hf
  have hx : ∑ j : Fin f.natDegree, coordinates hf x j • b j = x := b.sum_equivFun x
  have he (i j : Fin f.natDegree) :
      coordinates hf (qPower f (b j)) i = powerMatrix f i j := by
    have hh : qPower f (b j) = AdjoinRoot.mk f (X ^ ((j : ℕ) * Fintype.card K)) := by
      calc
        qPower f (b j) = (b j : Quotient f) ^ Fintype.card K := qPower_apply _ _
        _ = _ := by
          rw [show b j = _ from basis_mk hf j]
          exact ((AdjoinRoot.mk f).map_pow _ _).symm.trans (congrArg _ (pow_mul ..).symm)
    exact (congrArg (fun y => coordinates hf y i) hh).trans (coordinates_mk hf _ _)
  let L : Quotient f →ₗ[K] (Fin f.natDegree → K) :=
    (coordinates hf).toLinearMap.comp (qPower f)
  have hL : L x = ∑ j : Fin f.natDegree, coordinates hf x j • L (b j) := by
    conv_lhs => rw [← hx]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => L.map_smul _ _
  funext i
  change (powerMatrix f).mulVecLin (coordinates hf x) i = L x i
  rw [hL]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, L, LinearMap.comp_apply,
    LinearEquiv.coe_coe, he, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private theorem singleton_spec (n : ℕ) (c : Code E) :
    V (singletonTerm E n c) ∧ P (singletonTerm E n c) = monomial n (value c) := by
  by_cases h : isZero E.toEffectiveRing c = true
  · have hz : value c = 0 := (Specs.GEO02.Xgcd.isZero_iff E c).mp h
    simpa [singletonTerm, consNonzero, h, hz] using (nil_spec (E := E.toEffectiveRing) (order := o))
  · simp only [singletonTerm, consNonzero, h, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_⟩
    · have hn : E.toScalarCoding.value c.val ≠ 0 :=
        fun h0 => h ((Specs.GEO02.Xgcd.isZero_iff E c).2 h0)
      simpa [Valid, storage, Entry.raw, SparseStorage.Valid] using And.intro c.property hn
    · simp only [denote, storage, Entry.raw, SparseStorage.denoteUnivariate, SparseStorage.denote,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        MvPolynomial.uniqueAlgEquiv_monomial, exponent_apply, value]

private theorem value_one (E : EffectiveField K) : value (GEO02.FieldLinear.one E) = 1 := by
  simp [value, GEO02.FieldLinear.one, ScalarCoding.value, E.one_correct]

private theorem lookup_correct {r : CodedPolynomial E} (hr : V r) (i : ℕ) :
    value (lookup E.toEffectiveRing (fun _ => i) r) = (P r).coeff i := by
  unfold value
  rw [lookup_raw]
  exact (GEO02.Arithmetic.univariateExact E.toEffectiveRing o _ _ hr hr).2.2.2.2 i

private theorem remainder_exact {p f : CodedPolynomial E}
    (hp : V p) (hf : V f) (hm : (P f).Monic) :
    let qr := Specs.GEO02.Xgcd.divideEntries E o p f
    V qr.2 ∧ (P p) %ₘ (P f) = P qr.2 := by
  let qr := Specs.GEO02.Xgcd.divideEntries E o p f
  have h := division_spec (F := E) (o := o) (a := p) (b := f) hp hf hm.ne_zero
  change V qr.1 ∧ V qr.2 ∧ P p = P qr.1 * P f + P qr.2 ∧
    (P qr.2).degree < (P f).degree at h
  obtain ⟨_, hr, hEq, hDeg⟩ := h
  have hsum : P qr.2 + P f * P qr.1 = P p :=
    (add_comm _ _).trans ((congrArg (fun x => x + P qr.2) (mul_comm _ _)).trans hEq.symm)
  exact ⟨hr, (div_modByMonic_unique (f := P p) (g := P f) (P qr.1) (P qr.2) hm ⟨hsum, hDeg⟩).2⟩

theorem codedFixedMatrix_exact : codedFixedMatrixExact.{u} := by
  intro K _ _ E o f hf hm i j
  let p := singletonTerm E ((j : ℕ) * Fintype.card K) (GEO02.FieldLinear.one E)
  let qr := Specs.GEO02.Xgcd.divideEntries E o p f
  obtain ⟨hp, hp'⟩ := singleton_spec (o := o) ((j : ℕ) * Fintype.card K) (GEO02.FieldLinear.one E)
  change denote (F := E) p = _ at hp'
  rw [value_one, monomial_one_right_eq_X_pow] at hp'
  have h := remainder_exact (E := E) (o := o) (p := p) (f := f) hp hf hm
  change Valid (F := E) o qr.2 ∧ (denote (F := E) p) %ₘ (denote (F := E) f) =
    denote (F := E) qr.2 at h
  obtain ⟨hr, hrem⟩ := h
  simp only [matrix, codedFixedMatrix, vector_ofFn]
  let c := lookup E.toEffectiveRing (fun _ => (i : ℕ)) qr.2
  change value (if i = j then (add c (neg (GEO02.FieldLinear.one E)).1).1 else c) = _
  have hc : value c = (denote (F := E) qr.2).coeff i := lookup_correct (o := o) hr _
  rw [← hp', hrem]
  by_cases hij : i = j
  · rw [ite_eq_left hij, ite_eq_left hij, value_add, value_neg, value_one, hc, sub_eq_add_neg]
  · rw [ite_eq_right hij, ite_eq_right hij, hc, sub_zero]

private theorem relation_spec {n : ℕ} (v : Vector (Code E) n) :
    V (relationPolynomial E o v) ∧
      P (relationPolynomial E o v) = ∑ i : Fin n, monomial i (vectorValue v i) := by
  let xs : List (Entry E.toEffectiveRing 1) := List.ofFn fun i : Fin n =>
    (fun _ => (i : ℕ), v[i])
  let ys := xs.mergeSort (storageLE o)
  have hs : ys.Pairwise (fun a b => storageLE o a b = true) :=
    List.pairwise_mergeSort (le_trans (order := o)) (le_total (order := o)) xs
  refine ⟨normalize_valid ys hs, ?_⟩
  change MvPolynomial.uniqueAlgEquiv K (Fin 1)
    (SparseStorage.denote E.toScalarCoding ((ys.foldr (normalizeStep E.toEffectiveRing) []).map Entry.raw)) = _
  rw [← terms_raw, terms_normalize, terms_perm (List.mergeSort_perm xs _)]
  simp only [terms, xs, List.map_ofFn, List.sum_ofFn, map_sum, Function.comp_apply, term,
    MvPolynomial.uniqueAlgEquiv_monomial, exponent_apply, vectorValue, value]

private theorem nonscalar_iff {n : ℕ} (v : Vector (Code E) n) :
    nonscalar v = true ↔ ∃ i : Fin n, 0 < (i : ℕ) ∧ vectorValue v i ≠ 0 := by
  simp only [nonscalar, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true']
  apply exists_congr
  intro i
  rw [← Bool.not_eq_true, (testZero v[i]).1.property]
  rfl


private theorem distinctCodes_spec (xs : List (Code E)) :
    ((distinctCodes xs).map value).Nodup ∧
      ∀ a : K, a ∈ (distinctCodes xs).map value ↔ a ∈ xs.map value := by
  induction xs with
  | nil => simp [distinctCodes]
  | cons c cs ih =>
    have htest : (distinctCodes cs).any (scalarEqual c) = true ↔
        value c ∈ (distinctCodes cs).map value := by
      simp only [List.any_eq_true, List.mem_map]
      exact exists_congr fun a => and_congr_right fun _ => by
        exact ((E.equal.run (c.val, a.val) ⟨c.property, a.property⟩).property).trans eq_comm
    by_cases h : (distinctCodes cs).any (scalarEqual c) = true
    · refine ⟨by simpa [distinctCodes, h] using ih.1, ?_⟩
      intro a
      simp only [distinctCodes, h, ite_true, List.map_cons, List.mem_cons]
      constructor
      · exact fun ha => Or.inr ((ih.2 _).mp ha)
      · rintro (rfl | ha)
        · exact htest.mp h
        · exact (ih.2 _).mpr ha
    · simp only [distinctCodes, h, Bool.false_eq_true, ite_false, List.map_cons, List.nodup_cons,
        List.mem_cons]
      exact ⟨⟨mt htest.mpr h, ih.1⟩, fun a => or_congr Iff.rfl (ih.2 a)⟩

private theorem enum_spec (S : ScalarEnumeration E.toScalarCoding) :
    ((enumCodes S).map value).Nodup ∧ ∀ a : K, ∃ c ∈ enumCodes S, value c = a := by
  have h := distinctCodes_spec (E := E)
    (S.codes.attach.map fun a => ⟨a.val, S.valid a.val a.property⟩)
  refine ⟨h.1, fun a => List.mem_map.mp ((h.2 a).mpr ?_)⟩
  obtain ⟨c, hc, he⟩ := S.covers a
  apply List.mem_map.mpr
  refine ⟨⟨c, S.valid c hc⟩, List.mem_map.mpr ⟨⟨c, hc⟩, by simp, rfl⟩, ?_⟩
  simp [value, ScalarCoding.value, he]

private theorem bucket_exact {s p : CodedPolynomial E} (hs : V s) (hp : V p) (a : Code E) :
    V (codedBucket E o s p a) ∧ IsMonicGcd (P s) (P p - C (value a)) (P (codedBucket E o s p a)) := by
  obtain ⟨hn, he⟩ := singleton_spec (o := o) 0 (neg a).1
  obtain ⟨hsub, hEq⟩ := add_spec hp hn
  change P (addEntries E.toEffectiveRing o p (singletonTerm E 0 (neg a).1)) =
    P p + P (singletonTerm E 0 (neg a).1) at hEq
  rw [he, monomial_zero_left, value_neg, map_neg, ← sub_eq_add_neg] at hEq
  have h := GEO02.Xgcd.xgcdExact E o s
    (addEntries E.toEffectiveRing o p (singletonTerm E 0 (neg a).1)) hs hsub
  refine ⟨h.1, ?_⟩
  rw [← hEq]
  exact h.2.2.2.2.2.1

private theorem irreducible_of_fixed_dim_one [Fintype K] {f : K[X]} (hf : f.Monic)
    (hs : Squarefree f) (hd : Module.finrank K (fixedSpace f) = 1) : Irreducible f := by
  classical
  rw [finrank_fixedSpace hf hs] at hd
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hd
  have hp := prod_factors hf hs
  rw [hg, Finset.prod_singleton] at hp
  have : g ∈ factors f := by simp [hg]
  exact hp ▸ ((mem_factors hf).mp this).1

private theorem bucket_partition [Fintype K] {f p : K[X]} (hf : f.Monic) (hs : Squarefree f)
    (hu : Ideal.Quotient.mk (Ideal.span {f}) p ∈ fixedSpace f)
    (hn : ∀ a : K, Ideal.Quotient.mk (Ideal.span {f}) p ≠ algebraMap K (Quotient f) a)
    (d : K → K[X]) (hd : ∀ a, IsMonicGcd f (p - C a) (d a)) :
    (∀ a b, a ≠ b → IsCoprime (d a) (d b)) ∧ (∏ a, d a) = f ∧
    (∃ a b, d a ≠ 1 ∧ d b ≠ 1 ∧ d a ≠ d b) ∧
    ∀ a, d a ≠ 1 → (d a).Monic ∧ Squarefree (d a) ∧
        0 < (d a).natDegree ∧ (d a).natDegree < f.natDegree := by
  classical
  obtain ⟨crt, hcrt, e, he⟩ := fixed_coordinates hf hs
  let c := e.symm ⟨Ideal.Quotient.mk _ p, hu⟩
  have hc (i : factors f) :
      AdjoinRoot.mk (i : K[X]) p = algebraMap K (Quotient (i : K[X])) (c i) := by
    have h := he c i
    rw [show e c = ⟨Ideal.Quotient.mk _ p, hu⟩ from e.apply_symm_apply _] at h
    exact (hcrt p i).symm.trans h
  have hdiv (i : factors f) (a : K) : (i : K[X]) ∣ d a ↔ c i = a := by
    have hprime := Ideal.isPrime_span_singleton_of_prime ((mem_factors hf).mp i.property).1.prime
    let _ : (Ideal.span {(i : K[X])}).IsPrime := hprime
    have ha : (i : K[X]) ∣ p - C a ↔ c i = a := by
      rw [← AdjoinRoot.mk_eq_zero, map_sub, hc]
      change algebraMap K (Quotient (i : K[X])) (c i) -
        algebraMap K (Quotient (i : K[X])) a = 0 ↔ c i = a
      exact sub_eq_zero.trans (algebraMap K (Quotient (i : K[X]))).injective.eq_iff
    exact ⟨fun h => ha.mp (h.trans (hd a).2.2.2.1),
      fun h => (hd a).2.2.2.2 _ ((mem_factors hf).mp i.property).2.2 (ha.mpr h)⟩
  have hnc (a : K) : ∃ i, c i ≠ a := by
    by_contra! h
    apply hn a
    apply crt.injective
    funext i
    rw [hcrt, ← h i]
    exact (hc i).trans (congrFun (crt.commutes (c i)) i).symm
  have hne (a : K) : d a ≠ 0 := fun hz => hf.ne_zero (((hd a).1.mp hz).1)
  have hm (a : K) : (d a).Monic := (hd a).2.1 (hne a)
  have hsf (a : K) : Squarefree (d a) := hs.squarefree_of_dvd (hd a).2.2.1
  have hcop (a b : K) (hab : a ≠ b) : IsCoprime (d a) (d b) := by
    apply isCoprime_of_irreducible_dvd (fun h => hne a h.1)
    intro z hz hza hzb
    let y := normalize z
    have hyi : Irreducible y := (associated_normalize z).irreducible_iff.mp hz
    have hym : y.Monic := Polynomial.monic_normalize hz.ne_zero
    have hya : y ∣ d a := normalize_dvd_iff.mpr hza
    have hyb : y ∣ d b := normalize_dvd_iff.mpr hzb
    let i : factors f := ⟨y, (mem_factors hf).mpr ⟨hyi, hym, hya.trans (hd a).2.2.1⟩⟩
    exact hab (((hdiv i a).mp hya).symm.trans ((hdiv i b).mp hyb))
  have hprod (a : K) : ∏ i ∈ (Finset.univ.filter fun i : factors f => c i = a),
      (i : K[X]) = d a := by
    rw [← prod_factors (hm a) (hsf a)]
    refine Finset.prod_bij (s := Finset.univ.filter fun i : factors f => c i = a)
      (t := factors (d a)) (f := fun i => (i : K[X])) (g := id) (fun i _ => (i : K[X])) ?_ ?_ ?_ ?_
    · intro i hi
      exact (mem_factors (hm a)).mpr ⟨((mem_factors hf).mp i.property).1,
        ((mem_factors hf).mp i.property).2.1, (hdiv i a).mpr (Finset.mem_filter.mp hi).2⟩
    · exact fun i _ j _ h => Subtype.ext h
    · intro y hy
      have hy' := (mem_factors (hm a)).mp hy
      let i : factors f := ⟨y, (mem_factors hf).mpr ⟨hy'.1, hy'.2.1,
        hy'.2.2.trans (hd a).2.2.1⟩⟩
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, (hdiv i a).mp hy'.2.2⟩, rfl⟩
    · intros
      rfl
  refine ⟨hcop, ?_, ?_, ?_⟩
  · simp_rw [← hprod]
    rw [Finset.prod_fiberwise Finset.univ c]
    exact (Finset.prod_coe_sort (factors f) id).trans (prod_factors hf hs)
  · obtain ⟨i, _⟩ := hnc 0
    obtain ⟨j, hij⟩ := hnc (c i)
    have hn1 (i : factors f) : d (c i) ≠ 1 := by
      intro hz
      have h := (hdiv i (c i)).mpr rfl
      rw [hz] at h
      exact ((mem_factors hf).mp i.property).1.not_isUnit (isUnit_of_dvd_one h)
    refine ⟨c i, c j, hn1 i, hn1 j, fun hz => hn1 j ?_⟩
    have h := hcop _ _ hij.symm
    rw [hz] at h
    exact (hm _).eq_one_of_isUnit (h.isUnit_of_dvd (dvd_refl _))
  · intro a ha
    refine ⟨hm a, hsf a, Nat.pos_of_ne_zero fun hz => ha ((hm a).natDegree_eq_zero.mp hz), ?_⟩
    refine lt_of_le_of_ne (Polynomial.natDegree_le_of_dvd (hd a).2.2.1 hf.ne_zero) ?_
    intro hdeg
    have heq := eq_of_monic_of_dvd_of_natDegree_le (hm a) hf (hd a).2.2.1 hdeg.ge
    obtain ⟨i, hi⟩ := hnc a
    apply hi
    apply (hdiv i a).mp
    rw [← heq]
    exact ((mem_factors hf).mp i.property).2.2


private theorem coordinates_sum {f : K[X]} (hf : f.Monic) (v : Fin f.natDegree → K) :
    coordinates hf (AdjoinRoot.mk f (∑ i : Fin f.natDegree, monomial i (v i))) = v := by
  have h := (AdjoinRoot.powerBasisAux' hf).equivFun.apply_symm_apply v
  exact h

private theorem coordinates_constant {f : K[X]} (hf : f.Monic) (hd : 0 < f.natDegree)
    (a : K) (i : Fin f.natDegree) (hi : 0 < (i : ℕ)) :
    coordinates hf (algebraMap K (Quotient f) a) i = 0 := by
  change coordinates hf (AdjoinRoot.mk f (C a)) i = 0
  rw [coordinates_mk, (modByMonic_eq_self_iff hf).mpr, coeff_C]
  · simp [Nat.ne_of_gt hi]
  · exact (degree_C_le).trans_lt (by simpa [degree_eq_natDegree hf.ne_zero] using hd)

private theorem kernel_bridge [Fintype K] {f : K[X]} (hf : f.Monic)
    (x : Quotient f) :
    coordinates hf x ∈ LinearMap.ker (powerMatrix f - 1).mulVecLin ↔ x ∈ fixedSpace f := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec]
  change (powerMatrix f).mulVecLin (coordinates hf x) - coordinates hf x = 0 ↔ _
  rw [powerMatrix_exact hf x, sub_eq_zero, (coordinates hf).injective.eq_iff]
  simp [fixedSpace, sub_eq_zero]

private theorem fixed_dim_positive [Fintype K] {f : K[X]} (hf : f.Monic)
    (hs : Squarefree f) (hd : 0 < f.natDegree) :
    0 < Module.finrank K (fixedSpace f) := by
  classical
  rw [finrank_fixedSpace hf hs, Finset.card_pos]
  by_contra! h
  have h' := prod_factors hf hs
  rw [h, Finset.prod_empty] at h'
  simp [← h'] at hd

private theorem analyzed_kernel [Fintype K] {f : K[X]} (hf : f.Monic)
    (hd : 0 < f.natDegree) {n : ℕ} (hn : n = f.natDegree)
    (A : CodedMatrix E n n)
    (hA : ∀ i j, matrix A i j =
      (((X : K[X]) ^ ((j : ℕ) * Fintype.card K)) %ₘ f).coeff i -
        (if i = j then 1 else 0)) :
    let a := analyze A
    a.nullity = Module.finrank K (fixedSpace f) ∧
      (∀ j, Ideal.Quotient.mk _ (∑ i : Fin n,
        monomial i (vectorValue (a.relations j) i)) ∈ fixedSpace f) ∧
      (∀ j, nonscalar (a.relations j) = true → ∀ z : K,
        Ideal.Quotient.mk _ (∑ i : Fin n, monomial i (vectorValue (a.relations j) i)) ≠
          algebraMap K (Quotient f) z) ∧
      (1 < a.nullity → ∃ j, nonscalar (a.relations j) = true) := by
  subst n
  let a := analyze A
  let v := vectorValue ∘ a.relations
  have hma : matrix A = powerMatrix f - 1 := by
    ext i j
    rw [hA, Matrix.sub_apply, Matrix.one_apply]
    rfl
  obtain ⟨_, _, _, hli, hspan, _⟩ := analyze_correct A
  change LinearIndependent K v at hli
  change Submodule.span K (Set.range v) = LinearMap.ker (matrix A).mulVecLin at hspan
  have hker : (fixedSpace f).map (coordinates hf).toLinearMap =
      LinearMap.ker (matrix A).mulVecLin := by
    ext y
    rw [hma, Submodule.mem_map]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (kernel_bridge hf x).mpr hx
    · intro hy
      refine ⟨(coordinates hf).symm y, (kernel_bridge hf _).mp ?_, (coordinates hf).apply_symm_apply y⟩
      rwa [(coordinates hf).apply_symm_apply]
  have hdim : a.nullity = Module.finrank K (fixedSpace f) := by
    have h := (coordinates hf).ofSubmodules _ _ hker
    rw [h.finrank_eq, ← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  refine ⟨hdim, ?_, ?_, ?_⟩
  · intro j
    change AdjoinRoot.mk f _ ∈ fixedSpace f
    apply (kernel_bridge hf _).mp
    rw [coordinates_sum, ← hma, ← hspan]
    exact Submodule.subset_span (Set.mem_range_self j)
  · intro j hj z hz
    obtain ⟨i, hi, hvi⟩ := (nonscalar_iff _).mp hj
    apply hvi
    have h := congrArg (fun x => coordinates hf x i) hz
    change coordinates hf (AdjoinRoot.mk f _) i = _ at h
    rwa [coordinates_sum, coordinates_constant hf hd z i hi] at h
  · intro hlarge
    by_contra! hall
    let z : Fin f.natDegree := ⟨0, hd⟩
    let L : K →ₗ[K] (Fin f.natDegree → K) := LinearMap.toSpanSingleton K _ (Pi.single z 1)
    have hL : L ∘ (fun j => v j z) = v := by
      funext j i
      by_cases h : i = z
      · subst i
        simp [L]
      · have hi : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun hz => h (Fin.ext hz)
        have hv : v j i = 0 := by
          by_contra hne
          exact hall j ((nonscalar_iff _).mpr ⟨i, hi, hne⟩)
        simp [L, Pi.single_eq_of_ne h, hv]
    have hli' : LinearIndependent K (fun j => v j z) := by
      apply LinearIndependent.of_comp L
      rw [hL]
      exact hli
    have hb := hli'.fintype_card_le_finrank
    have hb' : a.nullity ≤ 1 := by simpa only [Fintype.card_fin, Module.finrank_self] using hb
    exact (Nat.not_lt_of_ge hb') hlarge


private theorem pieces_exact [Fintype K] (S : ScalarEnumeration E.toScalarCoding)
    {s p : CodedPolynomial E} (hs : V s) (hp : V p) (hm : (P s).Monic)
    (hsf : Squarefree (P s))
    (hu : Ideal.Quotient.mk _ (P p) ∈ fixedSpace (P s))
    (hn : ∀ a : K, Ideal.Quotient.mk (Ideal.span {P s}) (P p) ≠
        algebraMap K (Quotient (P s)) a) :
    let pieces := ((enumCodes S).map (codedBucket E o s p)).filter
      fun g => decide (0 < D (storage g))
    let ps := pieces.map (denote (F := E))
    (∀ t ∈ pieces, V t) ∧
    (∀ t : K[X], t ∈ ps ↔ t ≠ 1 ∧ ∃ a : K, IsMonicGcd (P s) (P p - C a) t) ∧
    ps.Pairwise IsCoprime ∧ ps.prod = P s ∧ 2 ≤ ps.length ∧
    ∀ t ∈ ps, t.Monic ∧ Squarefree t ∧ 0 < t.natDegree ∧ t.natDegree < (P s).natDegree := by
  classical
  let B := codedBucket E o s p
  let cs := enumCodes S
  let l := cs.map value
  let keep (g : CodedPolynomial E) := decide (0 < D (storage g))
  let pieces := (cs.map B).filter keep
  let ps := pieces.map (denote (F := E))
  obtain ⟨hnd, hcov⟩ := enum_spec S
  have hex (a : K) : ∃ t, IsMonicGcd (P s) (P p - C a) t := by
    obtain ⟨c, _, rfl⟩ := hcov a
    exact ⟨P (B c), (bucket_exact hs hp c).2⟩
  choose d hd using hex
  have hB (c : Code E) : P (B c) = d (value c) :=
    GEO02.Xgcd.gcdUnique _ _ _ _ (bucket_exact hs hp c).2 (hd _)
  have hkeep (c : Code E) : keep (B c) = true ↔ d (value c) ≠ 1 := by
    have hc := (bucket_exact hs hp c).1
    have hcd := (GEO02.Arithmetic.univariateDegreeExact E.toEffectiveRing o _ hc).1
    have hne : d (value c) ≠ 0 := fun hz => hm.ne_zero (((hd _).1.mp hz).1)
    change D (storage (B c)) = (P (B c)).natDegree at hcd
    rw [show keep (B c) = decide (0 < D (storage (B c))) from rfl, decide_eq_true_eq,
      hcd, hB, Nat.pos_iff_ne_zero]
    exact not_congr (((hd (value c)).2.1 hne).natDegree_eq_zero)
  have hps : ps = (l.filter fun a => decide (d a ≠ 1)).map d := by
    simp only [ps, pieces, l, List.filter_map, List.map_map]
    have hpred : (keep ∘ B) = (fun a => decide (d a ≠ 1)) ∘ value := by
      funext c
      exact Bool.eq_iff_iff.mpr (by simpa using hkeep c)
    rw [hpred]
    exact List.map_inj_left.mpr fun c _ => hB c
  have hl : ∀ a : K, a ∈ l := fun a => by
    obtain ⟨c, hc, rfl⟩ := hcov a
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  have hmem (t : K[X]) : t ∈ ps ↔ t ≠ 1 ∧ ∃ a, d a = t := by
    simp only [hps, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨a, ⟨_, ha⟩, rfl⟩
      exact ⟨ha, a, rfl⟩
    · rintro ⟨ht, a, rfl⟩
      exact ⟨a, ⟨hl a, ht⟩, rfl⟩
  obtain ⟨hcop, hprod, ⟨a, b, ha, hb, hab⟩, hdeg⟩ := bucket_partition hm hsf hu hn d hd
  have hpa := (hmem _).mpr ⟨ha, a, rfl⟩
  have hpb := (hmem _).mpr ⟨hb, b, rfl⟩
  change (∀ t ∈ pieces, V t) ∧ _ ∧ ps.Pairwise IsCoprime ∧ ps.prod = _ ∧
    2 ≤ ps.length ∧ _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
    exact (bucket_exact hs hp c).1
  · intro t
    rw [hmem]
    refine and_congr_right fun _ => ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a, hd a⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, GEO02.Xgcd.gcdUnique _ _ _ _ (hd a) ha⟩
  · rw [hps, List.pairwise_map]
    exact ((List.nodup_iff_pairwise_ne.mp hnd).filter _).imp (fun h => hcop _ _ h)
  · have hset : l.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a => List.mem_toFinset.mpr (hl a)
    rw [hps, ← List.prod_toFinset d (hnd.filter _), List.toFinset_filter, hset]
    exact (Finset.prod_filter_of_ne fun _ _ h => h).trans hprod
  · by_contra! h
    have hlen : ps.length = 1 := by have := List.length_pos_of_mem hpa; omega
    obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp hlen
    rw [ht] at hpa hpb
    simp only [List.mem_singleton] at hpa hpb
    exact hab (hpa.trans hpb.symm)
  · intro t ht
    obtain ⟨ht', a, rfl⟩ := (hmem t).mp ht
    exact hdeg a ht'

theorem splitStep_exact : splitStepExact.{u} := by
  intro K _ _ E o S s hs f hm hsf hpos
  let A := codedFixedMatrix E o s
  let a := analyze A
  have hn : D (storage s) = f.natDegree :=
    (GEO02.Arithmetic.univariateDegreeExact E.toEffectiveRing o _ hs).1
  obtain ⟨hrank, hfixed, hnon, hex⟩ :=
    analyzed_kernel hm hpos hn A (codedFixedMatrix_exact E o s hs hm)
  have ha : analyze (codedFixedMatrix E o s) = a := rfl
  by_cases h : a.nullity = 1
  · simp only [splitStep, ha, h, ite_true]
    have hdim := hrank.symm.trans h
    exact ⟨irreducible_of_fixed_dim_one hm hsf hdim, hdim⟩
  · simp only [splitStep, ha, h, ite_false]
    have hlarge : 1 < a.nullity := by
      have hpos' : 0 < a.nullity := hrank.symm ▸ fixed_dim_positive hm hsf hpos
      exact lt_of_le_of_ne (Nat.succ_le_of_lt hpos') (Ne.symm h)
    obtain ⟨j, hj⟩ := hex hlarge
    cases he : (List.finRange a.nullity).find? (fun j => nonscalar (a.relations j)) with
    | none =>
      exact False.elim (List.find?_eq_none.mp he j (List.mem_finRange j) hj)
    | some k =>
      dsimp only [Option.map_some]
      have hk := List.find?_some he
      let p := relationPolynomial E o (a.relations k)
      have ⟨hp, hp'⟩ := relation_spec (E := E) (o := o) (a.relations k)
      have hu : Ideal.Quotient.mk _ (denote (F := E) p) ∈ fixedSpace f := by
        change Ideal.Quotient.mk _ (denote (F := E) (relationPolynomial E o (a.relations k))) ∈ _
        rw [hp']
        exact hfixed k
      have hn' : ∀ z : K, Ideal.Quotient.mk (Ideal.span {f}) (denote (F := E) p) ≠
          algebraMap K (Quotient f) z := by
        intro z
        change Ideal.Quotient.mk _ (denote (F := E) (relationPolynomial E o (a.relations k))) ≠ _
        rw [hp']
        exact hnon k hk z
      exact ⟨hp, hu, hn', pieces_exact S hs hp hm hsf hu hn'⟩

end JointGeometry.Berlekamp
