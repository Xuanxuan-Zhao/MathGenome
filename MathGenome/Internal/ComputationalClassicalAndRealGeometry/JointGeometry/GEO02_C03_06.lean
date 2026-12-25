import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_05_Standard
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C03_06_Rows
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_06

namespace JointGeometry.MultiplicationMatrices

open MvPolynomial Groebner MultiplicationRows
open Specs.GEO02.Division Specs.GEO02.MultiplicationMatrices

universe u v

variable {n : ℕ} {K : Type u} [Field K]
  {m : MonomialOrder.{0, v} (Fin n)} (E : EffectiveField K) (c : Comparison m)

local notation "P" => MvPolynomial (Fin n) K
local notation "S" => Stored E c.toStorageOrder

private def oneCode : CoefficientCode E := ⟨E.oneCode, ⟨1, E.one_correct⟩⟩

private def variableProduct (i : Fin n) (a : Exponent n) : S :=
  CodedDivision.mul E c (CodedDivision.single E c (Pi.single i 1) (oneCode E))
    (CodedDivision.single E c a (oneCode E))

private theorem denote_variableProduct (i : Fin n) (a : Exponent n) :
    denote (variableProduct E c i a) = X i * monomial (Exponent.toFinsupp a) 1 := by
  simp [variableProduct, oneCode, ScalarCoding.value, E.one_correct, Exponent.toFinsupp, X]

private def columnRemainder (G : List S) (hne : ∀ g ∈ G, denote g ≠ 0) (i : Fin n) (a : Exponent n) : S :=
  (CodedDivision.divide E c G (variableProduct E c i a) hne).2.2

private def coefficient (r : S) (a : Exponent n) : CoefficientCode E :=
  ⟨GEO02.Arithmetic.coefficient E.toEffectiveRing a r.val,
    (GEO02.Arithmetic.coefficientExact E.toEffectiveRing c.toStorageOrder r.val a r.property).1⟩

private theorem value_coefficient (r : S) (a : Exponent n) :
    E.toScalarCoding.value (coefficient E c r a).val =
      (denote r).coeff (Exponent.toFinsupp a) :=
  (GEO02.Arithmetic.coefficientExact E.toEffectiveRing c.toStorageOrder r.val a r.property).2

private def codedMatrices (G : List S) (hne : ∀ g ∈ G, denote g ≠ 0)
    (s : Finset (Exponent n)) :
    Fin n → Matrix (↥s) (↥s) (CoefficientCode E) := fun i =>
  let columns := fun j : ↥s => columnRemainder E c G hne i j.val
  fun k j => coefficient E c (columns j) k.val

/-- Enumerate the standard exponents and compute matrix columns by coded division. -/
def compute : Procedure E c := fun G hne =>
  (enumerateStandardExponents (G.map fun g => (CodedDivision.leader E c g).1)).map fun s =>
    ⟨s, codedMatrices E c G hne s⟩

private theorem leaders_eq (G : List S) :
    G.map (fun g => (CodedDivision.leader E c g).1) =
      (G.map (denote (E := E) (o := c.toStorageOrder))).map (fun g j => m.degree g j) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro g _
  funext j
  exact congrArg (fun a : Fin n →₀ ℕ => a j) (CodedDivision.leader_degree E c g)

private theorem columnRemainder_spec (G : List S) (hne : ∀ g ∈ G, denote g ≠ 0)
    (I : Ideal P) (hG : isGroebnerBasis m I (G.map denote))
    (i : Fin n) (a : Exponent n) :
    let r := denote (columnRemainder E c G hne i a)
    Ideal.Quotient.mk I r = Ideal.Quotient.mk I (X i * monomial (Exponent.toFinsupp a) 1) ∧
    ∀ d ∈ r.support, d ∈ standardExponents m I := by
  let polys := G.map (denote (E := E) (o := c.toStorageOrder))
  let f := variableProduct E c i a
  let out := CodedDivision.divide E c G f hne
  have hcheck : CodedDivision.checkOutput E c G f out.2.1 out.2.2 = true :=
    (CodedDivision.divide_correct E c G f hne).2
  obtain ⟨hidentity, hsupport, _⟩ :=
    (CodedDivision.output_check E c G f out.2.1 out.2.2).mp hcheck
  have hsum : (∑ k : Fin polys.length,
      denote (out.2.1 (k.cast (List.length_map _))) * polys.get k) ∈ I :=
    I.sum_mem fun k _ => I.mul_mem_left _
      (hG.1 _ (List.get_mem polys k)).2
  refine ⟨?_, ?_⟩
  · change Ideal.Quotient.mk I (denote out.2.2) = _
    rw [← denote_variableProduct E c i a]
    change _ = Ideal.Quotient.mk I (denote f)
    rw [hidentity, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hsum, zero_add]
  · intro d hd hmem
    change monomial d (1 : K) ∈ initialIdeal m I at hmem
    have he : leadingMonomialIdeal m polys = initialIdeal m I := hG.2
    rw [← he] at hmem
    obtain ⟨k, hk⟩ := (monomial_mem_leadingMonomialIdeal_iff m polys d).mp hmem
    exact hsupport d hd k hk

private theorem repr_eq_coeff {I : Ideal P} {s : Finset (Exponent n)}
    (b : Module.Basis (↥s) K (P ⧸ I))
    (hb : ∀ j, b j = Ideal.Quotient.mk I (monomial (Exponent.toFinsupp j.val) 1))
    (r : P) (hr : ∀ d ∈ r.support, Exponent.toFinsupp.symm d ∈ s) (k : ↥s) :
    b.repr (Ideal.Quotient.mk I r) k = r.coeff (Exponent.toFinsupp k.val) := by
  classical
  let q := Ideal.Quotient.mkₐ K I
  let L := b.repr.toLinearMap.comp q.toLinearMap
  change L r k = _
  have hterm (d : Fin n →₀ ℕ) (hd : d ∈ r.support) :
      L (monomial d (r.coeff d)) k =
        (monomial d (r.coeff d)).coeff (Exponent.toFinsupp k.val) := by
    let j : ↥s := ⟨Exponent.toFinsupp.symm d, hr d hd⟩
    have hj : Exponent.toFinsupp j.val = d := Equiv.apply_symm_apply _ _
    have hmono : L (monomial d (r.coeff d)) = r.coeff d • b.repr (b j) := by
      change b.repr (q (monomial d (r.coeff d))) = _
      have hs : monomial d (r.coeff d) = r.coeff d • monomial d (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hs, map_smul, map_smul, hb j, hj]
      rfl
    have heq : (d = Exponent.toFinsupp k.val) ↔ j = k := by
      rw [← hj, Equiv.apply_eq_iff_eq]
      exact Subtype.ext_iff.symm
    rw [hmono, Finsupp.smul_apply, b.repr_self_apply, coeff_monomial]
    by_cases h : j = k <;> simp [h, heq]
  calc
    L r k = ∑ d ∈ r.support, L (monomial d (r.coeff d)) k := by
      conv_lhs => rw [r.as_sum]
      rw [map_sum, Finsupp.finsetSum_apply]
    _ = ∑ d ∈ r.support, (monomial d (r.coeff d)).coeff (Exponent.toFinsupp k.val) :=
      Finset.sum_congr rfl hterm
    _ = r.coeff (Exponent.toFinsupp k.val) := by
      rw [← coeff_sum, ← r.as_sum]

theorem compute_correct : Correct (compute E c) := by
  intro G hne I hG hfinite
  let polys := G.map (denote (E := E) (o := c.toStorageOrder))
  have hsne : enumerateStandardExponents (G.map fun g => (CodedDivision.leader E c g).1) ≠ none := by
    rw [leaders_eq E c G]
    exact fun hn => (enumerateStandardExponents_eq_none_iff m I polys hG).mp hn hfinite
  obtain ⟨s, hs⟩ := Option.ne_none_iff_exists'.mp hsne
  have hs' := hs
  rw [leaders_eq E c G] at hs'
  have hstd := (enumerateStandardExponents_eq_some m I polys hG s hs').1
  have hindex (a : Exponent n) : a ∈ s ↔ Exponent.toFinsupp a ∈ standardExponents m I :=
    hstd (Exponent.toFinsupp a)
  let e : (↥s) ≃ standardExponents m I := Exponent.toFinsupp.subtypeEquiv hindex
  obtain ⟨b₀, hb₀⟩ := existsStandardMonomialBasis m I polys hG
  let b := b₀.reindex e.symm
  have hb (j : ↥s) : b j = Ideal.Quotient.mk I (monomial (Exponent.toFinsupp j.val) 1) := by
    rw [Module.Basis.reindex_apply]
    exact hb₀ (e j)
  let out : MatrixTable n E := ⟨s, codedMatrices E c G hne s⟩
  have hmatrix (i : Fin n) : out.decode i = coordinateMatrix b i := by
    ext k j
    change E.toScalarCoding.value (coefficient E c (columnRemainder E c G hne i j.val) k.val).val = _
    rw [value_coefficient, coordinateMatrix, Algebra.leftMulMatrix_eq_repr_mul, hb j, ← map_mul]
    obtain ⟨hq, hr⟩ := columnRemainder_spec E c G hne I hG i j.val
    rw [← hq]
    exact (repr_eq_coeff b hb _ (fun d hd => (hstd d).mpr (hr d hd)) k).symm
  refine ⟨out, by simp only [compute, hs, Option.map_some, out], hindex, b, hb, hmatrix, ?_, ?_⟩
  · intro i j
    rw [hmatrix i, hmatrix j]
    exact coordinateMatricesCommute b i j
  · intro a
    simp only [hmatrix]
    exact solutionIffEigenrow b a

theorem effectiveMultiplicationMatrices :
    Specs.GEO02.MultiplicationMatrices.effectiveMultiplicationMatrices.{u, v} := by
  intro n K _ m E c
  exact ⟨compute E c, compute_correct E c⟩

end JointGeometry.MultiplicationMatrices
