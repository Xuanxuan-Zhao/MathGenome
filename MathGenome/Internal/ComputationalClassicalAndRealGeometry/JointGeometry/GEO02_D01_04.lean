import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D01_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_01_Average
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D01_04_Trace
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_02
import Mathlib.LinearAlgebra.Basis.VectorSpace

namespace JointGeometry.GEO02.Invariants

open scoped PowerSeries

noncomputable section

private local instance {k : Type*} [Field k] (n d : ℕ) :
    Module.Finite k (degreePiece k n d) :=
  Module.Finite.of_fg (MvPolynomial.homogeneousSubmodule_fg (Fin n) k d)

private theorem degreeReynolds_eq_sum {k : Type*} [Field k] {n : ℕ}
    {G : Type*} [Group G] [Fintype G] (A : MatrixRepresentation k n G) (d : ℕ) :
    degreeReynolds A d = ((Fintype.card G : k)⁻¹) • ∑ g : G, degreeSubstitution (A g) d := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change reynolds A x.val = (⇑(((Fintype.card G : k)⁻¹) •
    ∑ g : G, degreeSubstitution (A g) d) x).val
  simp only [reynolds_apply, LinearMap.smul_apply, LinearMap.sum_apply, Submodule.coe_smul,
    Submodule.coe_sum, degreeSubstitution_apply_val]

theorem molienIdentity : Specs.GEO02.D01_04.molienIdentity := by
  intro k _ _ n G _ _ A
  classical
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htrace (d : ℕ) :
      LinearMap.trace k (degreePiece k n d) (degreeReynolds A d) =
        (hilbertCoefficient A d : k) := by
    have hproj : LinearMap.IsProj (degreeFixed A d) (degreeReynolds A d) := by
      refine ⟨fun f => reynolds_mem_fixed A f.val, fun f hf => Subtype.ext ?_⟩
      exact reynolds_of_fixed A (isUnit_iff_ne_zero.mpr hcard) hf
    let _ : Module.Free k (degreeFixed A d) :=
      Module.Free.of_basis (Module.Basis.ofVectorSpace k (degreeFixed A d))
    let _ : Module.Free k (LinearMap.ker (degreeReynolds A d)) :=
      Module.Free.of_basis (Module.Basis.ofVectorSpace k (LinearMap.ker (degreeReynolds A d)))
    exact hproj.trace
  apply PowerSeries.ext
  intro d
  rw [hilbertSeries, PowerSeries.coeff_mk, ← htrace, degreeReynolds_eq_sum,
    map_smul, map_sum, PowerSeries.coeff_C_mul, map_sum, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  rw [← traceSeries A g, PowerSeries.coeff_mk]

theorem hilbertSeriesCheck : Specs.GEO02.D01_04.hilbertSeriesCheck := by
  intro k _ _ n G _ A B hle hgraded hseries
  have hdegree (d : ℕ) : Specs.GEO02.D01_04.candidateDegree B d = degreeFixed A d := by
    apply Submodule.eq_of_le_of_finrank_eq (fun _ hf => hle hf)
    have h := congrArg (PowerSeries.coeff d) hseries
    exact Nat.cast_injective (R := k) (by simpa [Specs.GEO02.D01_04.candidateHilbertSeries,
      hilbertSeries, hilbertCoefficient] using h)
  refine ⟨hdegree, le_antisymm hle ?_⟩
  intro f hf
  rw [← MvPolynomial.sum_homogeneousComponent f]
  apply B.sum_mem
  intro d hd
  let fd : degreePiece k n d := ⟨_, MvPolynomial.homogeneousComponent_mem d f⟩
  change fd ∈ Specs.GEO02.D01_04.candidateDegree B d
  rw [hdegree]
  change fd.val ∈ fixedSubalgebra A
  intro g
  change substitution (A g) (MvPolynomial.homogeneousComponent d f) =
    MvPolynomial.homogeneousComponent d f
  -- A degree-preserving substitution commutes with homogeneous components.
  have hfix := (mem_fixedSubalgebra A f).mp hf g
  have hsum : (∑ i ∈ Finset.range (f.totalDegree + 1),
      substitution (A g) (MvPolynomial.homogeneousComponent i f)) = f := by
    rw [← map_sum, MvPolynomial.sum_homogeneousComponent, hfix]
  have h := congrArg (MvPolynomial.homogeneousComponent d) hsum
  rw [map_sum] at h
  simp_rw [MvPolynomial.homogeneousComponent_of_mem
    (substitution_mem_degree (A g) _ (MvPolynomial.homogeneousComponent_mem _ f))] at h
  simpa [eq_comm, Finset.mem_range.mp hd] using h

end

end JointGeometry.GEO02.Invariants

namespace JointGeometry.GEO02.Invariants

open JointGeometry Specs.GEO02.D01_04
open Specs.GEO02.UnitDivision (Entries addEntries mulEntries negEntries)
open Specs.GEO02.Xgcd (Code Valid denote oneEntries)
open scoped PowerSeries

open private add_spec mul_spec neg_spec nil_spec from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_03
open private one_denote one_valid from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_Xgcd
open private exponent_apply from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01_Storage
open private neg_value from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_C01_01

universe u v

variable {k : Type u} [Field k] {F : EffectiveField k} {o : StorageOrder 1}

abbrev molienEntries : molienEntriesType.{u,v} := @Specs.GEO02.D01_04.molienEntries

local notation "V" => Valid (F := F) o
local notation "P" => denote (F := F)
local notation "E" => F.toEffectiveRing

private theorem entries_nil : V ([] : Entries E) ∧ P ([] : Entries E) = 0 :=
  nil_spec

private theorem entries_add {a b : Entries E} (ha : V a) (hb : V b) :
    V (addEntries E o a b) ∧ P (addEntries E o a b) = P a + P b :=
  add_spec ha hb

private theorem entries_mul {a b : Entries E} (ha : V a) (hb : V b) :
    V (mulEntries E o a b) ∧ P (mulEntries E o a b) = P a * P b :=
  mul_spec ha hb

private theorem entries_neg {a : Entries E} (ha : V a) :
    V (negEntries E a) ∧ P (negEntries E a) = -P a :=
  neg_spec ha

private theorem monomialEntries_spec (d : ℕ) (a : Code F) :
    V (monomialEntries F d a) ∧
      P (monomialEntries F d a) = Polynomial.monomial d (F.toScalarCoding.value a.val) := by
  by_cases h : Specs.GEO02.Arithmetic.isZero E a = true
  · have hzero := (Specs.GEO02.Xgcd.isZero_iff F a).mp h
    simpa [monomialEntries, h, hzero] using (entries_nil (F := F) (o := o))
  · have hne : F.toScalarCoding.value a.val ≠ 0 :=
      fun hzero => h ((Specs.GEO02.Xgcd.isZero_iff F a).mpr hzero)
    rw [monomialEntries, ite_eq_right h]
    constructor
    · simpa [Valid, Specs.GEO02.UnitDivision.storage, Specs.GEO02.Arithmetic.Entry.raw,
        SparseStorage.Valid] using And.intro a.property hne
    · simp only [denote, Specs.GEO02.UnitDivision.storage, Specs.GEO02.Arithmetic.Entry.raw,
        SparseStorage.denoteUnivariate, SparseStorage.denote, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, MvPolynomial.uniqueAlgEquiv_monomial, exponent_apply]

private theorem sumEntries_spec (xs : List (Entries E)) (hx : ∀ x ∈ xs, V x) :
    V (sumEntries F o xs) ∧ P (sumEntries F o xs) = (xs.map P).sum := by
  induction xs with
  | nil => exact entries_nil
  | cons x xs ih =>
    obtain ⟨hv, he⟩ := ih fun y hy => hx y (List.mem_cons_of_mem _ hy)
    obtain ⟨hv', he'⟩ := entries_add (hx x (List.mem_cons_self ..)) hv
    refine ⟨hv', ?_⟩
    change P (addEntries E o x (sumEntries F o xs)) = P x + (xs.map P).sum
    rw [he', he]

private theorem sum_finRange {M : Type*} [AddCommMonoid M] {m : ℕ} (f : Fin m → M) :
    ((List.finRange m).map f).sum = ∑ i, f i := (Fin.sum_univ_def f).symm

private theorem determinantEntries_spec {n : ℕ} (M : Fin n → Fin n → Entries E)
    (hM : ∀ i j, V (M i j)) :
    V (determinantEntries F o n M) ∧
      P (determinantEntries F o n M) = (Matrix.of fun i j => P (M i j)).det := by
  induction n with
  | zero => exact ⟨one_valid, one_denote.trans Matrix.det_fin_zero.symm⟩
  | succ n ih =>
    let term (j : Fin (n + 1)) := mulEntries E o (M 0 j)
      (determinantEntries F o n fun i l => M i.succ (j.succAbove l))
    let signed (j : Fin (n + 1)) := if Even j.val then term j else negEntries E (term j)
    have hterm (j : Fin (n + 1)) : V (signed j) ∧
        P (signed j) = (-1) ^ j.val * P (M 0 j) *
          (Matrix.of fun i l => P (M i.succ (j.succAbove l))).det := by
      obtain ⟨hminor, eminor⟩ := ih (fun i l => M i.succ (j.succAbove l)) fun i l => hM _ _
      obtain ⟨ht, et⟩ := entries_mul (hM 0 j) hminor
      change V (term j) at ht
      change P (term j) = _ at et
      rw [eminor] at et
      by_cases hj : Even j.val
      · simpa [signed, hj, neg_one_pow_eq_ite] using And.intro ht et
      · obtain ⟨hn, en⟩ := entries_neg ht
        simpa [signed, hj, neg_one_pow_eq_ite, et] using And.intro hn en
    change V (sumEntries F o ((List.finRange _).map signed)) ∧
      P (sumEntries F o ((List.finRange _).map signed)) = _
    obtain ⟨hs, es⟩ := sumEntries_spec ((List.finRange _).map signed) (by
      intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      exact (hterm j).1)
    refine ⟨hs, ?_⟩
    rw [es, List.map_map, sum_finRange, Matrix.det_succ_row_zero]
    exact Finset.sum_congr rfl fun j _ => (hterm j).2

private theorem denominatorEntries_spec {n : ℕ} {G : Type v} [Group G]
    (input : MatrixGroupInput k n G F) (s : Fin input.codes.length) :
    V (denominatorEntries F o input s) ∧
    P (denominatorEntries F o input s) =
      molienDenominator (input.representation (input.index.symm s)) := by
  let M := input.representation (input.index.symm s)
  let A : Matrix (Fin n) (Fin n) (Entries E) := fun i j =>
    let c : Code F := ⟨input.codes.get s i j, M i j, by
      simpa only [M, Equiv.apply_symm_apply] using input.decode_correct (input.index.symm s) i j⟩
    addEntries E o (if i = j then oneEntries F else [])
      (monomialEntries F 1 (Specs.GEO02.Arithmetic.negCode E c))
  have hA (i j : Fin n) : V (A i j) ∧
      P (A i j) = ((1 : Matrix (Fin n) (Fin n) (Polynomial k)) -
        (Polynomial.X : Polynomial k) • M.map Polynomial.C) i j := by
    let c : Code F := ⟨input.codes.get s i j, M i j, by
      simpa only [M, Equiv.apply_symm_apply] using input.decode_correct (input.index.symm s) i j⟩
    have hc : F.toScalarCoding.value c.val = M i j := by
      simp only [ScalarCoding.value, c]
      rw [show F.toScalarCoding.decode (input.codes.get s i j) = some (M i j) from
        by simpa only [M, Equiv.apply_symm_apply] using input.decode_correct (input.index.symm s) i j]
      rfl
    have hid : V (if i = j then oneEntries F else []) ∧
        P (if i = j then oneEntries F else []) = (1 : Matrix (Fin n) (Fin n) (Polynomial k)) i j := by
      by_cases h : i = j
      · simpa [h, Matrix.one_apply] using
          (show V (oneEntries F) ∧ P (oneEntries F) = 1 from ⟨one_valid, one_denote⟩)
      · simpa [h, Matrix.one_apply] using (entries_nil (F := F) (o := o))
    obtain ⟨ht, et⟩ := monomialEntries_spec (F := F) (o := o) 1
      (Specs.GEO02.Arithmetic.negCode E c)
    obtain ⟨ha, ea⟩ := entries_add hid.1 ht
    refine ⟨ha, ?_⟩
    change P (addEntries E o _ _) = _
    rw [ea, hid.2, et, neg_value, hc, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      pow_one, map_neg, neg_mul, sub_eq_add_neg]
    rw [mul_comm (Polynomial.C (M i j)) Polynomial.X]
  obtain ⟨hdet, edet⟩ := determinantEntries_spec A fun i j => (hA i j).1
  refine ⟨hdet, edet.trans ?_⟩
  apply congrArg Matrix.det
  exact Matrix.ext fun i j => (hA i j).2

private theorem sumReciprocalEntries_spec (qs : List (Entries E))
    (hq : ∀ q ∈ qs, V q ∧ (P q).coeff 0 = 1) :
    let (p, r) := sumReciprocalEntries F o qs
    V p ∧ V r ∧ (P r).coeff 0 = 1 ∧
      (((qs.map fun q => (↑(P q) : PowerSeries k)⁻¹).sum) *
        (↑(P r) : PowerSeries k)) = ↑(P p) := by
  induction qs with
  | nil =>
    change V ([] : Entries E) ∧ V (oneEntries F) ∧ (P (oneEntries F)).coeff 0 = 1 ∧
      (0 : PowerSeries k) * ↑(P (oneEntries F)) = ↑(P ([] : Entries E))
    rw [(entries_nil (F := F) (o := o)).2, one_denote]
    exact ⟨entries_nil.1, one_valid, by simp, by simp⟩
  | cons q qs ih =>
    let p := (sumReciprocalEntries F o qs).1
    let r := (sumReciprocalEntries F o qs).2
    let s := (qs.map fun q => (↑(P q) : PowerSeries k)⁻¹).sum
    obtain ⟨hp, hr, hr0, hs⟩ : V p ∧ V r ∧ (P r).coeff 0 = 1 ∧
        s * (↑(P r) : PowerSeries k) = ↑(P p) :=
      ih fun a ha => hq a (List.mem_cons_of_mem _ ha)
    obtain ⟨hv, hv0⟩ := hq q (List.mem_cons_self ..)
    obtain ⟨hqp, eqp⟩ := entries_mul hv hp
    obtain ⟨hqr, eqr⟩ := entries_mul hv hr
    obtain ⟨hnum, enum⟩ := entries_add hr hqp
    change V (addEntries E o r (mulEntries E o q p)) ∧ V (mulEntries E o q r) ∧ _
    refine ⟨hnum, hqr, ?_, ?_⟩
    · rw [eqr, Polynomial.mul_coeff_zero, hr0, hv0, one_mul]
    · change ((↑(P q) : PowerSeries k)⁻¹ + s) * ↑(P (mulEntries E o q r)) =
        ↑(P (addEntries E o r (mulEntries E o q p)))
      rw [eqr, enum, eqp, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_mul]
      have hq0 : PowerSeries.constantCoeff (↑(P q) : PowerSeries k) ≠ 0 := by
        rw [Polynomial.constantCoeff_coe, hv0]
        exact one_ne_zero
      calc
        _ = (((↑(P q) : PowerSeries k)⁻¹ * ↑(P q)) * ↑(P r)) +
            ↑(P q) * (s * ↑(P r)) := by ring
        _ = _ := by rw [PowerSeries.inv_mul_cancel _ hq0, one_mul, hs]

theorem molienEntriesExact : Specs.GEO02.D01_04.molienEntriesExact := by
  intro k _ _ F o n G _ input
  let := input.fintype
  let qs := (List.finRange input.codes.length).map (denominatorEntries F o input)
  let p := (sumReciprocalEntries F o qs).1
  let r := (sumReciprocalEntries F o qs).2
  let m := sumEntries F o (List.replicate input.codes.length (oneEntries F))
  let q := mulEntries F.toEffectiveRing o m r
  let s := (qs.map fun a => (↑(denote (F := F) a) : PowerSeries k)⁻¹).sum
  let c : k := input.codes.length
  have hcard : Fintype.card G = input.codes.length :=
    (Fintype.card_congr input.index).trans (Fintype.card_fin _)
  have hc : c ≠ 0 := by
    change (input.codes.length : k) ≠ 0
    rw [← hcard]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  obtain ⟨hp, hr, hr0, hs⟩ : Valid o p ∧ Valid o r ∧ (denote (F := F) r).coeff 0 = 1 ∧
      s * (↑(denote (F := F) r) : PowerSeries k) = ↑(denote (F := F) p) :=
    sumReciprocalEntries_spec qs fun a ha => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hv, he⟩ := denominatorEntries_spec input i
      exact ⟨hv, he.symm ▸ molienDenominator_coeff_zero _⟩
  obtain ⟨hm, em⟩ := sumEntries_spec (F := F) (o := o)
    (List.replicate input.codes.length (oneEntries F))
    (fun _ h => (List.eq_of_mem_replicate h).symm ▸ one_valid)
  have em' : denote (F := F) m = Polynomial.C c := by
    rw [em, List.map_replicate, one_denote, List.sum_replicate, nsmul_one, ← Polynomial.C_eq_natCast]
  obtain ⟨hq, eq⟩ := entries_mul hm hr
  change denote (F := F) q = _ at eq
  rw [em'] at eq
  have hq0 : (denote (F := F) q).coeff 0 = c := by
    rw [eq, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, hr0, mul_one]
  have hsum : s = ∑ g : G, (↑(molienDenominator (input.representation g)) : PowerSeries k)⁻¹ := by
    dsimp only [s, qs]
    rw [List.map_map, sum_finRange, ← Equiv.sum_comp input.index.symm]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Function.comp_apply, (denominatorEntries_spec (o := o) input i).2]
  change Valid o p ∧ Valid o q ∧ (denote (F := F) q).coeff 0 = c ∧
    IsUnit ((denote (F := F) q).coeff 0) ∧
    (↑(denote (F := F) p) : PowerSeries k) * (↑(denote (F := F) q) : PowerSeries k)⁻¹ =
      hilbertSeries input.representation
  refine ⟨hp, hq, hq0, isUnit_iff_ne_zero.mpr (hq0.symm ▸ hc), ?_⟩
  symm
  apply (PowerSeries.eq_mul_inv_iff_mul_eq
    (by rw [Polynomial.constantCoeff_coe, hq0]; exact hc)).mpr
  rw [molienIdentity, hcard, ← hsum, eq, Polynomial.coe_mul, Polynomial.coe_C, ← hs]
  calc
    _ = (PowerSeries.C c⁻¹ * PowerSeries.C c) * (s * ↑(denote (F := F) r)) := by ring
    _ = _ := by rw [← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]

end JointGeometry.GEO02.Invariants
