import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.MiddleGluingCoordinates
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.MiddleGluingScalar
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Bch
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.BchPolynomial
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word
import MathGenome.Internal.LocalUniformity.LocalUniformity2026.RationalOps
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Vandermonde

open scoped BigOperators Matrix LocalUniformity.BchPolynomialSpec
open LieAlgebrasAndRepresentations

namespace LocalUniformity.MiddleGluing

noncomputable section

open MiddleGluingSpec
abbrev stageSpace := @MiddleGluingCoordinatesSpec.stageSpace
abbrev StageMatrices := @MiddleGluingCoordinatesSpec.StageMatrices
open MiddleGluingScalar (matrixPreservesCommonDenominators)

/-- Recover a uniform bound on coefficients from values at the first
`k + 1` integers in the normalized variable. -/
theorem coefficientsBoundFromSamples (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : Fin (k + 1) → ℝ) (R : ℝ), 0 ≤ R →
      (∀ t : Fin (k + 1), |∑ i : Fin (k + 1), (t.val : ℝ) ^ (i : ℕ) * a i| ≤ R) →
      ∀ i, |a i| ≤ C * R := by
  let v (i : Fin (k + 1)) := (i.val : ℝ)
  let M := Matrix.vandermonde v
  let C : ℝ := 1 + ∑ i, ∑ j, |M⁻¹ i j|
  have hC : 0 ≤ ∑ i, ∑ j, |M⁻¹ i j| := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : Function.Injective v := fun i j h => Fin.ext (Nat.cast_injective h)
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hv)
  refine ⟨C, by change 0 < 1 + _; linarith, ?_⟩
  intro a R hR hSample i
  let y := M *ᵥ a
  have hy (j) : |y j| ≤ R := hSample j
  have hrec : M⁻¹ *ᵥ y = a := by
    change M⁻¹ *ᵥ (M *ᵥ a) = a
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM, Matrix.one_mulVec]
  have hci : (∑ j, |M⁻¹ i j|) ≤ C := by
    have h := Finset.single_le_sum
      (f := fun i => ∑ j, |M⁻¹ i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    dsimp [C]
    linarith
  calc
    |a i| = |∑ j, M⁻¹ i j * y j| := congrArg (fun a : Fin (k + 1) → ℝ => |a i|) hrec.symm
    _ ≤ ∑ j, |M⁻¹ i j * y j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |M⁻¹ i j| * R := Finset.sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hy j) (abs_nonneg _)
    _ ≤ C * R := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hci hR

/-- Evaluate a polynomial represented by a finite array of coefficients. -/
def evalArray {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Fin (k + 1) → V) (t : ℝ) : V :=
  ∑ i, t ^ i.val • X i

private theorem evalArray_add {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X Y : Fin (k + 1) → V) (t : ℝ) :
    evalArray (X + Y) t = evalArray X t + evalArray Y t := by
  simp [evalArray, smul_add, Finset.sum_add_distrib]

private theorem evalArray_injective {k d : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (b : Module.Basis (Fin d) ℝ V) :
    Function.Injective (evalArray (k := k) (V := V)) := by
  intro X Y h
  obtain ⟨C, _, hC⟩ := coefficientsBoundFromSamples k
  funext i
  apply b.repr.injective
  ext j
  have hzero (t : Fin (k + 1)) :
      ∑ s : Fin (k + 1), (t.val : ℝ) ^ s.val * (b.repr (X s) j - b.repr (Y s) j) = 0 := by
    have hh := congrArg (fun f => b.repr (f (t.val : ℝ)) j) h
    have hsum (a : Fin (k + 1) → V) :
        b.repr (evalArray a (t.val : ℝ)) j =
          ∑ s : Fin (k + 1), (t.val : ℝ) ^ s.val * b.repr (a s) j := by
      simp [evalArray, map_sum, Finsupp.smul_apply, Finsupp.finsetSum_apply]
    change b.repr (evalArray X (t.val : ℝ)) j = b.repr (evalArray Y (t.val : ℝ)) j at hh
    rw [hsum, hsum] at hh
    simp only [mul_sub, Finset.sum_sub_distrib, hh, sub_self]
  have hb := hC (fun s => b.repr (X s) j - b.repr (Y s) j) 0 le_rfl
    (fun t => by rw [hzero, abs_zero]) i
  exact sub_eq_zero.mp (by simpa using hb)

/-- The ordinary coefficients of the substitution `t ↦ a * t + b`. -/
def affineArray {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (X : Fin (k + 1) → V) (i : Fin (k + 1)) : V :=
  ∑ v, (a ^ i.val * b ^ (v.val - i.val) * (v.val.choose i.val : ℝ)) • X v

theorem evalArray_affine {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (a b : ℝ) (X : Fin (k + 1) → V) (t : ℝ) :
    evalArray (affineArray a b X) t = evalArray X (a * t + b) := by
  simp only [evalArray, affineArray, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  have hh (i : ℕ) : i < k + 1 → (i > v.val) →
      t ^ i • ((a ^ i * b ^ (v.val - i) * (v.val.choose i : ℝ)) • X v) = 0 := by
    intro _ hi
    simp [Nat.choose_eq_zero_of_lt hi]
  change (∑ i : Fin (k + 1),
    t ^ i.val • ((a ^ i.val * b ^ (v.val - i.val) * (v.val.choose i.val : ℝ)) • X v))
      = (a * t + b) ^ v.val • X v
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    t ^ i • ((a ^ i * b ^ (v.val - i) * (v.val.choose i : ℝ)) • X v))]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt v.isLt))
    (fun i hi hnot => hh i (Finset.mem_range.mp hi)
      (by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hnot))]
  rw [add_pow, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_smul, mul_pow]
  congr 1
  ring

private theorem projectedAffineFormula {k d : ℕ}
    (q : ℕ → (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (X : ℕ → Fin d → ℝ)
    (hcompat : ∀ i v, i ≤ v → q i (q v (X v)) = q i (X v))
    (p r : ℕ) (i : Fin (k + 1)) (a : Fin d) :
    q i.val (affineArray (k := k) p r (fun v => X v.val) i) a =
      (p : ℝ) ^ i.val * q i.val (X i.val) a +
        ∑ v ∈ Finset.Ioc i.val k,
          (v.choose i.val : ℝ) * (p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) *
            q i.val (q v (X v)) a := by
  simp only [affineArray, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun v : ℕ =>
    ((p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) * (v.choose i.val : ℝ)) * q i.val (X v) a)]
  let f (v : ℕ) :=
    ((p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) * (v.choose i.val : ℝ)) * q i.val (X v) a
  change (∑ v ∈ Finset.range (k + 1), f v) = _
  have hsub : Finset.Icc i.val k ⊆ Finset.range (k + 1) := by
    intro v hv
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hv).2)
  rw [← Finset.sum_subset hsub (fun v hv hnot => by
    have hvk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
    have hv' : v < i.val := by
      by_contra hn
      exact hnot (Finset.mem_Icc.mpr ⟨Nat.le_of_not_gt hn, hvk⟩)
    simp [f, Nat.choose_eq_zero_of_lt hv'])]
  have hIcc : Finset.Icc i.val k = insert i.val (Finset.Ioc i.val k) := by
    ext v
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]
    have hik := Nat.lt_succ_iff.mp i.isLt
    omega
  rw [hIcc, Finset.sum_insert (by simp), show f i.val = (p : ℝ) ^ i.val * q i.val (X i.val) a by
    simp [f]]
  congr 1
  apply Finset.sum_congr rfl
  intro v hv
  rw [hcompat i.val v (Finset.mem_Ioc.mp hv).1.le]
  dsimp [f]
  ring

theorem coeffRescale {k : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (X : Fin (k + 1) → V) (H t : ℝ) :
    evalArray X (H * t) = evalArray (fun j => H ^ j.val • X j) t := by
  simp only [evalArray, mul_pow, smul_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

private theorem rationalProjectionOntoRange {I J : Type} [Fintype I] [Fintype J]
    (A : Matrix I J ℚ) (M : ℕ) (hM : 1 ≤ M) (hA : RationalOpsSpec.MatrixBounded M A) :
    ∃ E : Matrix I I ℚ,
      RationalOpsSpec.MatrixBounded
        (RationalOpsSpec.sumBound (Fintype.card J)
          (M * RationalOpsSpec.inverseBound (Fintype.card J) M)) E ∧
      let a := (A.map (Rat.castHom ℝ)).mulVecLin
      let e := (E.map (Rat.castHom ℝ)).mulVecLin
      LinearMap.range e = LinearMap.range a ∧ ∀ x ∈ LinearMap.range a, e x = x := by
  obtain ⟨S, hS, hASA, _⟩ := RationalOps.section A M hM hA
  let E := A * S
  have hInv : 1 ≤ RationalOpsSpec.inverseBound (Fintype.card J) M := by
    have hp : 0 < M := Nat.zero_lt_of_lt hM
    unfold RationalOpsSpec.inverseBound RationalOpsSpec.detBound
    exact Nat.succ_le_of_lt (by positivity)
  refine ⟨E, RationalOps.matrixProduct A S M _ hM hInv hA hS, ?_⟩
  intro a e
  let z := (S.map (Rat.castHom ℝ)).mulVecLin
  have he : e = a ∘ₗ z := by
    simp only [e, a, E, Matrix.map_mul, Matrix.mulVecLin_mul, z]
  have hea : e ∘ₗ a = a := by
    have H := congrArg (fun U : Matrix I J ℚ => (U.map (Rat.castHom ℝ)).mulVecLin) hASA
    simpa only [E, a, e, Matrix.map_mul, Matrix.mulVecLin_mul, ← LinearMap.comp_assoc, z] using H
  have hfix : ∀ x ∈ LinearMap.range a, e x = x := by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.congr_fun hea x
  refine ⟨le_antisymm ?_ ?_, hfix⟩
  · rw [he]
    exact LinearMap.range_comp_le_range _ _
  · intro x hx
    exact ⟨x, hfix x hx⟩

section Filtration

open MiddleGluingSpec BchSpec

universe u v

variable {N : NilpotentLieGroup.{u,v}} {k : ℕ} {F : FilteredLieGroup N k}

private theorem stageSpace_decreasing (B : GradedSubgroup F) (L : LieFiltration N k) (j : ℕ) :
    Antitone (stageSpace B L j) := by
  intro a b hab
  exact sup_le_sup (B.decreasing hab) (L.decreasing (max_le_max_right j hab))

theorem stageSpace_le_layer (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j i : ℕ) :
    stageSpace B L j i ≤ (L.layer i).toSubmodule := by
  apply sup_le
  · intro X hX
    have hm := B.layer_le i hX
    rwa [← hL i] at hm
  · exact L.decreasing (le_max_left i j)

/-- Two families of at most the ambient dimension span the stage layer:
one from the graded middle subgroup and one from the ambient filtration tail. -/
private theorem stageSpace_rationalGenerators
    {M : FilteredNilmanifold N k} {d : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (Q : ℝ) (hQ : 1 ≤ Q) (hB : B.HeightAtMost Y.basis Q) (j : ℕ) (i : Fin (k + 1)) :
    ∃ W : Fin d ⊕ Fin d → N.Algebra,
      Submodule.span ℝ (Set.range W) = stageSpace B L j i ∧
      ∀ a b, RationalEntryHeightAtMost (Y.basis.repr (W a) b) Q := by
  classical
  obtain ⟨U, hU, hUq⟩ := hB i
  obtain ⟨m, _, hm⟩ := Y.adapted_tail (max (i : ℕ) j)
  let V (a : Fin d) : N.Algebra := if m ≤ (a : ℕ) then Y.basis a else 0
  have hv : Submodule.span ℝ (Set.range V) = basisTail (fun a => Y.basis a) m := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      by_cases ha : m ≤ (a : ℕ)
      · rw [show V a = Y.basis a from ite_eq_left ha]
        exact Submodule.subset_span ⟨a, ha, rfl⟩
      · simp [V, ha]
    · apply Submodule.span_le.mpr
      rintro _ ⟨a, ha, rfl⟩
      exact Submodule.subset_span ⟨a, ite_eq_left ha⟩
  have htail : basisTail (fun a => Y.basis a) m = (L.layer (max (i : ℕ) j)).toSubmodule :=
    SetLike.coe_injective (hm.symm.trans (hL _).symm)
  refine ⟨Sum.elim U V, ?_, ?_⟩
  · unfold stageSpace MiddleGluingCoordinatesSpec.stageSpace
    rw [← hU, ← htail, ← hv, ← Submodule.span_union]
    congr 1
    ext X
    constructor
    · rintro ⟨(a | a), rfl⟩
      · exact Or.inl ⟨a, rfl⟩
      · exact Or.inr ⟨a, rfl⟩
    · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact ⟨Sum.inl a, rfl⟩
      · exact ⟨Sum.inr a, rfl⟩
  · rintro (a | a) b
    · exact hUq a b
    · change RationalEntryHeightAtMost (Y.basis.repr (V a) b) Q
      by_cases ha : m ≤ (a : ℕ)
      · by_cases hab : a = b
        · subst b
          refine ⟨1, ?_, ?_⟩
          · simp [V, ha]
          · simpa [rationalHeight] using hQ
        · refine ⟨0, ?_, ?_⟩
          · simp [V, ha, hab]
          · simpa [rationalHeight] using hQ
      · refine ⟨0, ?_, ?_⟩
        · simp [V, ha]
        · simpa [rationalHeight] using hQ

/-- In ambient basis coordinates the stage subspace has a rational
projection with a bound that depends polynomially on log-height and dimension
after taking logarithms. -/
private theorem stageRationalProjection
    {M : FilteredNilmanifold N k} {d : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (Q : ℕ) (hQ : 1 ≤ Q) (hB : B.HeightAtMost Y.basis Q) (j : ℕ) (i : Fin (k + 1)) :
    ∃ E : Matrix (Fin d) (Fin d) ℚ,
      RationalOpsSpec.MatrixBounded
        (RationalOpsSpec.sumBound (d + d) (Q * RationalOpsSpec.inverseBound (d + d) Q)) E ∧
      let e := (E.map (Rat.castHom ℝ)).mulVecLin
      LinearMap.range e = (stageSpace B L j i).map Y.basis.equivFun.toLinearMap ∧
      ∀ x, e (Y.basis.equivFun x) = Y.basis.equivFun x ↔ x ∈ stageSpace B L j i := by
  obtain ⟨W, hW, hRat⟩ := stageSpace_rationalGenerators Y B L hL Q (by exact_mod_cast hQ) hB j i
  choose q hq hsize using hRat
  let A : Matrix (Fin d) (Fin d ⊕ Fin d) ℚ := fun b a => q a b
  have hA : RationalOpsSpec.MatrixBounded Q A := fun b a => by
    exact_mod_cast hsize a b
  have hcol (a : Fin d ⊕ Fin d) : (A.map (Rat.castHom ℝ)).col a = Y.basis.equivFun (W a) := by
    funext b
    exact hq a b
  have hrange : LinearMap.range (A.map (Rat.castHom ℝ)).mulVecLin =
      (stageSpace B L j i).map Y.basis.equivFun.toLinearMap := by
    rw [Matrix.range_mulVecLin, ← hW, Submodule.map_span, ← Set.range_comp]
    congr 1
    exact congrArg Set.range (funext hcol)
  obtain ⟨E, hE, he, hfix⟩ := rationalProjectionOntoRange A Q hQ hA
  rw [hrange] at he hfix
  refine ⟨E, by simpa using hE, he, fun x => ?_⟩
  constructor
  · intro hx
    have hm : Y.basis.equivFun x ∈ LinearMap.range (E.map (Rat.castHom ℝ)).mulVecLin :=
      ⟨Y.basis.equivFun x, hx⟩
    rw [he] at hm
    obtain ⟨y, hy, hyx⟩ := hm
    exact Y.basis.equivFun.injective hyx ▸ hy
  · intro hx
    exact hfix _ ⟨x, hx, rfl⟩

theorem stageSpace_succ_le (B : GradedSubgroup F) (L : LieFiltration N k)
    (j i : ℕ) : stageSpace B L (j + 1) i ≤ stageSpace B L j i :=
  sup_le_sup_left (show (L.layer (max i (j + 1))).toSubmodule ≤
    (L.layer (max i j)).toSubmodule from L.decreasing (max_le_max_left i (Nat.le_succ j))) _

theorem stageMatricesExist
    {M : FilteredNilmanifold N k} {d : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (Q : ℕ) (hQ : 1 ≤ Q) (hB : B.HeightAtMost Y.basis Q) (j : ℕ) :
    let Q' := MiddleGluingCoordinatesSpec.stageMatrixHeight d Q
    Nonempty (StageMatrices Y.basis B L j Q') := by
  classical
  let R := RationalOpsSpec.sumBound (d + d) (Q * RationalOpsSpec.inverseBound (d + d) Q)
  choose E hE using fun i => stageRationalProjection Y B L hL Q hQ hB j i
  choose F₀ hF using fun i => stageRationalProjection Y B L hL Q hQ hB (j + 1) i
  let f (i : Fin (k + 1)) := ((F₀ i).map (Rat.castHom ℝ)).mulVecLin
  let A (i : Fin (k + 1)) : Matrix (Fin d) (Fin d) ℚ := 1 - F₀ i
  have hA (i : Fin (k + 1)) :
      ((A i).map (Rat.castHom ℝ)).mulVecLin = LinearMap.id - f i := by
    change (((1 - F₀ i).map (Rat.castHom ℝ)).mulVecLin) = _
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    ext x a
    simp [f]
  have hfmem (i : Fin (k + 1)) (x : Fin d → ℝ) :
      Y.basis.equivFun.symm (f i x) ∈ stageSpace B L (j + 1) i := by
    have hm : f i x ∈ LinearMap.range (f i) := ⟨x, rfl⟩
    rw [(hF i).2.1] at hm
    obtain ⟨z, hz, he⟩ := hm
    rwa [← he, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  have hA0 (i : Fin (k + 1)) (X : N.Algebra) :
      ((A i).map (Rat.castHom ℝ)).mulVecLin (Y.basis.equivFun X) = 0 ↔
        X ∈ stageSpace B L (j + 1) i := by
    rw [hA, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, eq_comm]
    exact (hF i).2.2 X
  refine ⟨⟨A, E, ?_, ?_, hA0, ?_, fun i X => ((hE i).2.2 X).2, ?_, ?_, ?_⟩⟩
  · intro i a b
    have hunit : RationalOpsSpec.height ((1 : Matrix (Fin d) (Fin d) ℚ) a b) = 1 := by
      by_cases h : a = b <;> simp [RationalOpsSpec.height, Matrix.one_apply, h]
    exact ((RationalOps.arithmetic _ _).2.2.1).trans
      (by rw [hunit, one_mul]; exact Nat.mul_le_mul_left _ ((hF i).1 a b))
  · intro i a b
    exact ((hE i).1 a b).trans (by unfold MiddleGluingCoordinatesSpec.stageMatrixHeight; omega)
  · intro i x
    have hm : ((E i).map (Rat.castHom ℝ)).mulVecLin x ∈
        LinearMap.range (((E i).map (Rat.castHom ℝ)).mulVecLin) := ⟨x, rfl⟩
    rw [(hE i).2.1] at hm
    obtain ⟨z, hz, he⟩ := hm
    rwa [← he, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  · intro i X hX
    rw [hA, LinearMap.sub_apply, LinearMap.id_apply, map_sub, LinearEquiv.symm_apply_apply]
    exact Submodule.sub_mem _ hX (stageSpace_succ_le B L j i (hfmem i _))
  · intro i x
    have h := (hA0 i (Y.basis.equivFun.symm (f i x))).2 (hfmem i x)
    rw [LinearEquiv.apply_symm_apply] at h
    simp only [hA, LinearMap.sub_apply, LinearMap.id_apply] at h ⊢
    rw [map_sub, h, sub_zero]
  · intro i v hiv x
    have h := (hA0 i (Y.basis.equivFun.symm (f v x))).2
      (stageSpace_decreasing B L (j + 1) (show i.val ≤ v.val from hiv) (hfmem v x))
    rw [LinearEquiv.apply_symm_apply] at h
    rw [hA v, LinearMap.sub_apply, LinearMap.id_apply, map_sub, h, sub_zero]

private theorem stageSpace_one (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (i : ℕ) :
    stageSpace B L 1 i = (L.layer i).toSubmodule := by
  apply le_antisymm (stageSpace_le_layer B L hL 1 i)
  cases i with
  | zero => simp [MiddleGluingCoordinatesSpec.stageSpace, L.layer_zero, L.layer_one]
  | succ i =>
    unfold stageSpace MiddleGluingCoordinatesSpec.stageSpace
    rw [max_eq_left (Nat.succ_pos i)]
    exact le_sup_right

private theorem stageSpace_last (B : GradedSubgroup F) (L : LieFiltration N k) (i : ℕ) :
    stageSpace B L (k + 1) i = B.space i := by
  have h : k < max i (k + 1) := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  simp [MiddleGluingCoordinatesSpec.stageSpace, L.trivial _ h]

private theorem lie_mem_stageSpace_succ (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    {j i m : ℕ} {X Y : N.Algebra}
    (hX : X ∈ stageSpace B L j i) (hY : Y ∈ stageSpace B L j m) :
    ⁅X, Y⁆ ∈ stageSpace B L (j + 1) (i + m) := by
  obtain ⟨a, ha, x, hx, rfl⟩ := Submodule.mem_sup.mp hX
  obtain ⟨b, hb, y, hy, rfl⟩ := Submodule.mem_sup.mp hY
  have bracket_cross (s t : ℕ) (U V : N.Algebra)
      (hU : U ∈ L.layer s) (hV : V ∈ L.layer (max t j)) :
      ⁅U, V⁆ ∈ L.layer (max (s + t) (j + 1)) := by
    have hU' : U ∈ L.layer 1 := by rw [L.layer_one]; trivial
    have hs' : U ∈ L.layer (max s 1) := by
      rcases le_total s 1 with hs | hs
      · simpa only [max_eq_right hs] using hU'
      · simpa only [max_eq_left hs] using hU
    apply L.decreasing (max_le _ _) (L.bracket_mem _ _ hs' hV)
    · exact Nat.add_le_add (le_max_left s 1) (le_max_left t j)
    · have hh := Nat.add_le_add (le_max_right s 1) (le_max_right t j)
      omega
  have la : a ∈ L.layer i := by rw [show a ∈ L.layer i ↔ a ∈ F.lieLayer i from
      Set.ext_iff.mp (hL i) a]; exact B.layer_le i ha
  have lb : b ∈ L.layer m := by rw [show b ∈ L.layer m ↔ b ∈ F.lieLayer m from
      Set.ext_iff.mp (hL m) b]; exact B.layer_le m hb
  have lx : x ∈ L.layer i := L.decreasing (le_max_left i j) hx
  have hBB : ⁅a, b⁆ ∈ stageSpace B L (j + 1) (i + m) :=
    Submodule.mem_sup_left (B.bracket_mem ha hb)
  have hBY : ⁅a, y⁆ ∈ stageSpace B L (j + 1) (i + m) :=
    Submodule.mem_sup_right (bracket_cross i m a y la hy)
  have hXB : ⁅x, b⁆ ∈ stageSpace B L (j + 1) (i + m) := by
    rw [← lie_skew, add_comm i m]
    exact Submodule.neg_mem _ (Submodule.mem_sup_right (bracket_cross m i b x lb hx))
  have hXY : ⁅x, y⁆ ∈ stageSpace B L (j + 1) (i + m) :=
    Submodule.mem_sup_right (bracket_cross i m x y lx hy)
  simp only [add_lie, lie_add]
  exact Submodule.add_mem _ (Submodule.add_mem _ hBB hXB) (Submodule.add_mem _ hBY hXY)

/-- The logarithms whose individual coefficients belong to the stage subspaces. -/
private def stagePolynomials (B : GradedSubgroup F) (L : LieFiltration N k)
    (j : ℕ) : Submodule ℝ (ℝ → N.Algebra) :=
  Submodule.span ℝ {f | ∃ (i : ℕ) (X : N.Algebra), X ∈ stageSpace B L j i ∧
    f = fun t => t ^ i • X}

private theorem mem_stagePolynomials_iff (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) (X : ℝ → N.Algebra) :
    X ∈ stagePolynomials B L j ↔
      ∃ a : Fin (k + 1) → N.Algebra,
        (∀ i : Fin (k + 1), a i ∈ stageSpace B L j i) ∧
        X = fun t => ∑ i : Fin (k + 1), t ^ (i : ℕ) • a i := by
  classical
  let U := Submodule.pi Set.univ (fun i : Fin (k + 1) => stageSpace B L j i)
  let ev : (Fin (k + 1) → N.Algebra) →ₗ[ℝ] (ℝ → N.Algebra) :=
    { toFun := fun a t => ∑ i : Fin (k + 1), t ^ (i : ℕ) • a i
      map_add' := fun a b => funext fun t => by
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c a => funext fun t => by
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _ }
  have hspace : stagePolynomials B L j = U.map ev := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro f ⟨i, W, hW, rfl⟩
      by_cases hi : i < k + 1
      · let a : Fin (k + 1) := ⟨i, hi⟩
        refine ⟨fun z => if z = a then W else 0, ?_, ?_⟩
        · intro z _
          change (if z = a then W else 0) ∈ stageSpace B L j (z : ℕ)
          split_ifs with hz
          · subst z
            exact hW
          · exact Submodule.zero_mem _
        · funext t
          simp [ev, smul_ite, a, Finset.sum_ite_eq']
      · have hw : W ∈ L.layer i := stageSpace_le_layer B L hL j i hW
        rw [L.trivial i (by omega), LieSubalgebra.mem_bot] at hw
        subst W
        change (fun t : ℝ => t ^ i • (0 : N.Algebra)) ∈ U.map ev
        simp only [smul_zero]
        exact (U.map ev).zero_mem
    · rintro f ⟨a, ha, rfl⟩
      have he : ev a = ∑ i : Fin (k + 1), fun t => t ^ (i : ℕ) • a i := by
        funext t
        simp [ev, Finset.sum_apply]
      rw [he]
      exact Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨i, a i, ha i (Set.mem_univ _), rfl⟩
  rw [hspace]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, fun i => ha i (Set.mem_univ _), rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, fun i _ => ha i, rfl⟩

private theorem stagePolynomials_step_le (B : GradedSubgroup F) (L : LieFiltration N k)
    (j : ℕ) : stagePolynomials B L (j + 1) ≤ stagePolynomials B L j := by
  apply Submodule.span_mono
  rintro f ⟨i, X, hX, rfl⟩
  have h : stageSpace B L (j + 1) i ≤ stageSpace B L j i :=
    sup_le_sup_left (show (L.layer (max i (j + 1))).toSubmodule ≤
      (L.layer (max i j)).toSubmodule from L.decreasing (max_le_max_left i (Nat.le_succ j))) _
  exact ⟨i, X, h hX, rfl⟩

private theorem lie_mem_stagePolynomials_succ (B : GradedSubgroup F)
    (L : LieFiltration N k) (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    {j : ℕ} {X Y : ℝ → N.Algebra}
    (hX : X ∈ stagePolynomials B L j) (hY : Y ∈ stagePolynomials B L j) :
    (fun t => ⁅X t, Y t⁆) ∈ stagePolynomials B L (j + 1) := by
  let W := stagePolynomials B L (j + 1)
  change (fun t => ⁅X t, Y t⁆) ∈ W
  refine Submodule.span_induction₂
    (p := fun X Y _ _ => (fun t => ⁅X t, Y t⁆) ∈ W) ?_ ?_ ?_ ?_ ?_ ?_ ?_ hX hY
  · rintro _ _ ⟨i, U, hU, rfl⟩ ⟨m, V, hV, rfl⟩
    apply Submodule.subset_span
    refine ⟨i + m, ⁅U, V⁆, lie_mem_stageSpace_succ B L hL hU hV, ?_⟩
    funext t
    simp only [smul_lie, lie_smul, pow_add, mul_smul]
    exact smul_comm _ _ _
  · intro Y _
    simp only [Pi.zero_apply, zero_lie]
    change (0 : ℝ → N.Algebra) ∈ W
    exact W.zero_mem
  · intro X _
    simp only [Pi.zero_apply, lie_zero]
    change (0 : ℝ → N.Algebra) ∈ W
    exact W.zero_mem
  · intro X Y Z _ _ _ hx hy
    simp only [Pi.add_apply, add_lie]
    change ((fun t => ⁅X t, Z t⁆) + (fun t => ⁅Y t, Z t⁆)) ∈ W
    exact W.add_mem hx hy
  · intro X Y Z _ _ _ hy hz
    simp only [Pi.add_apply, lie_add]
    change ((fun t => ⁅X t, Y t⁆) + (fun t => ⁅X t, Z t⁆)) ∈ W
    exact W.add_mem hy hz
  · intro a X Y _ _ hh
    simp only [Pi.smul_apply, smul_lie]
    change (a • (fun t => ⁅X t, Y t⁆)) ∈ W
    exact W.smul_mem a hh
  · intro a X Y _ _ hh
    simp only [Pi.smul_apply, lie_smul]
    change (a • (fun t => ⁅X t, Y t⁆)) ∈ W
    exact W.smul_mem a hh

local instance {V : Type*} [LieRing V] : LieRing (ℝ → V) where
  bracket X Y := fun t => ⁅X t, Y t⁆
  add_lie X Y Z := funext fun t => add_lie (X t) (Y t) (Z t)
  lie_add X Y Z := funext fun t => lie_add (X t) (Y t) (Z t)
  lie_self X := funext fun t => lie_self (X t)
  leibniz_lie X Y Z := funext fun t => leibniz_lie (X t) (Y t) (Z t)

local instance {V : Type*} [LieRing V] [LieAlgebra ℝ V] : LieAlgebra ℝ (ℝ → V) where
  lie_smul a X Y := funext fun t => lie_smul a (X t) (Y t)

/-- The Lie algebra at one step, with its degree-dependent coefficients. -/
private def stageLieSubalgebra (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) : LieSubalgebra ℝ (ℝ → N.Algebra) :=
  { stagePolynomials B L j with
    lie_mem' := fun hX hY =>
      stagePolynomials_step_le B L j (lie_mem_stagePolynomials_succ B L hL hX hY) }

/-- The next stage is an ideal in the current one and its quotient is abelian. -/
private def nextStageIdeal (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) : LieIdeal ℝ (stageLieSubalgebra B L hL j) :=
  { (stagePolynomials B L (j + 1)).comap (stageLieSubalgebra B L hL j).incl.toLinearMap with
    lie_mem := fun {X Y} _ =>
      lie_mem_stagePolynomials_succ B L hL X.property Y.property }

private theorem lie_mem_nextStageIdeal (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) (X Y : stageLieSubalgebra B L hL j) :
    ⁅X, Y⁆ ∈ nextStageIdeal B L hL j :=
  lie_mem_stagePolynomials_succ B L hL X.property Y.property

/-- Point evaluation on the coefficient Lie algebra. -/
private def stageEvaluation (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j : ℕ) (t : ℝ) :
    stageLieSubalgebra B L hL j →ₗ⁅ℝ⁆ N.Algebra where
  toFun X := X.val t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

private theorem stage_nilpotent (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    let A := stageLieSubalgebra B L hL j
    LieModule.lowerCentralSeries ℝ A A s = ⊥ := by
  intro A
  apply le_antisymm _ bot_le
  intro X hX
  rw [LieSubmodule.mem_bot]
  apply Subtype.ext
  funext t
  let f := stageEvaluation B L hL j t
  have hmap := lieModule_lcs_map_le (g := f.toLinearMap)
    (fun (a b : A) => (f.map_lie a b).symm) s
  have hm := hmap (Submodule.mem_map_of_mem (f := f.toLinearMap) hX)
  change f X ∈ N.lowerCentral (s + 1) at hm
  rw [hs, LieSubmodule.mem_bot] at hm
  exact hm

private def stageQuotient (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j : ℕ) :
    let A := stageLieSubalgebra B L hL j
    A →ₗ⁅ℝ⁆ (A ⧸ nextStageIdeal B L hL j) :=
  { (nextStageIdeal B L hL j).toSubmodule.mkQ with
    map_lie' := rfl }

/-- The logarithm of a product projects to the sum of the logarithms on
each successive stage quotient. -/
private theorem stageQuotient_law (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X Y : stageLieSubalgebra B L hL j) :
    stageQuotient B L hL j (BchPolynomialSpec.lawValue s X Y) =
      stageQuotient B L hL j X + stageQuotient B L hL j Y := by
  let A := stageLieSubalgebra B L hL j
  let I := nextStageIdeal B L hL j
  let q := stageQuotient B L hL j
  change q (BchPolynomialSpec.lawValue s X Y) = q X + q Y
  have hab (x y : A ⧸ I) : ⁅x, y⁆ = 0 := by
    obtain ⟨x, rfl⟩ := I.toSubmodule.mkQ_surjective x
    obtain ⟨y, rfl⟩ := I.toSubmodule.mkQ_surjective y
    change ⁅q x, q y⁆ = 0
    rw [← q.map_lie]
    exact (Submodule.Quotient.mk_eq_zero I.toSubmodule).2
      (lie_mem_nextStageIdeal B L hL j x y)
  have hnil : LieModule.lowerCentralSeries ℝ (A ⧸ I) (A ⧸ I) 1 = ⊥ := by
    rw [show (1 : ℕ) = 0 + 1 by rfl, LieModule.lowerCentralSeries_succ,
      LieModule.lowerCentralSeries_zero]
    apply le_antisymm _ bot_le
    exact (LieSubmodule.lie_le_iff _ _ _).2 (by simp [hab])
  rw [BchPolynomial.naturality s 1 (stage_nilpotent B L hL j s hs) hnil q]
  have h0 : BchPolynomialSpec.lawValue 0 (q X) (q Y) = 0 := by
    simpa [BchPolynomialSpec.lawValue, NilpotentBCH.product, NilpotentBCH.truncatedPolynomial]
      using (BchPolynomial.firstTerms (q X) (q Y)).1
  change NilpotentBCH.product (k := ℚ) (0 + 1) (q X) (q Y) = _
  rw [NilpotentBCH.product_succ, show NilpotentBCH.product (k := ℚ) 0 (q X) (q Y) = 0 from h0,
    zero_add]
  exact (BchPolynomial.firstTerms (q X) (q Y)).2.1

private theorem stage_affine (B : GradedSubgroup F) (L : LieFiltration N k)
    (j : ℕ) (a b : ℝ) {X : ℝ → N.Algebra} (hX : X ∈ stagePolynomials B L j) :
    (fun t => X (a * t + b)) ∈ stagePolynomials B L j := by
  let f : (ℝ → N.Algebra) →ₗ[ℝ] (ℝ → N.Algebra) :=
    { toFun := fun X t => X (a * t + b)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpre : stagePolynomials B L j ≤ (stagePolynomials B L j).comap f := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, Y, hY, rfl⟩
    change (fun t => (a * t + b) ^ i • Y) ∈ stagePolynomials B L j
    let Z (m : ℕ) : N.Algebra := (a ^ m * b ^ (i - m) * (i.choose m : ℝ)) • Y
    have hexpand : (fun t => (a * t + b) ^ i • Y) =
        ∑ m ∈ Finset.range (i + 1), fun t => t ^ m • Z m := by
      funext t
      simp only [Finset.sum_apply, Z]
      rw [add_pow, Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro m _
      rw [smul_smul, mul_pow]
      congr 1
      ring
    rw [hexpand]
    apply Submodule.sum_mem
    intro m hm
    have hmi : m ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact Submodule.subset_span
      ⟨m, Z m, Submodule.smul_mem _ _ (stageSpace_decreasing B L j hmi hY), rfl⟩
  exact hpre hX

private theorem stage_eval_law (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (X Y : stageLieSubalgebra B L hL j) (t : ℝ) :
    N.exp ((BchPolynomialSpec.lawValue s X Y).val t) = N.exp (X.val t) * N.exp (Y.val t) := by
  have hnat := BchPolynomial.naturality s s (stage_nilpotent B L hL j s hs)
    (show LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ from hs)
    (stageEvaluation B L hL j t) X Y
  exact (congrArg N.exp hnat).trans (BchPolynomial.exponential N s hs (X.val t) (Y.val t))

private theorem exp_zero_and_neg (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) :
    N.exp 0 = 1 ∧ ∀ X : N.Algebra, N.exp (-X) = (N.exp X)⁻¹ := by
  have h := BchPolynomial.group s (show LieModule.lowerCentralSeries ℝ N.Algebra N.Algebra s = ⊥ from hs)
  have hz : N.exp 0 = 1 := by
    have he := BchPolynomial.exponential N s hs 0 0
    rw [(h.2.1 0).1] at he
    exact (mul_left_cancel (show N.exp 0 * 1 = N.exp 0 * N.exp 0 by simpa using he)).symm
  refine ⟨hz, fun X => ?_⟩
  have he := BchPolynomial.exponential N s hs (-X) X
  rw [(h.2.2 X).1, hz] at he
  exact eq_inv_of_mul_eq_one_left he.symm

/-- The stage group of exponential polynomial maps with pointwise multiplication. -/
def stageGroup (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) : Subgroup (ℝ → N.G) where
  carrier := {g | ∃ X : stageLieSubalgebra B L hL j, g = fun t => N.exp (X.val t)}
  one_mem' := ⟨0, funext fun _ => (exp_zero_and_neg s hs).1.symm⟩
  mul_mem' := by
    rintro g h ⟨X, rfl⟩ ⟨Y, rfl⟩
    exact ⟨BchPolynomialSpec.lawValue s X Y,
      funext fun t => (stage_eval_law B L hL j s hs X Y t).symm⟩
  inv_mem' := by
    rintro g ⟨X, rfl⟩
    exact ⟨-X, funext fun t => ((exp_zero_and_neg s hs).2 (X.val t)).symm⟩

/-- Affine grid substitution acts on every stage as a group homomorphism. -/
def stageRestriction (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (p r : ℕ) :
    stageGroup B L hL j s hs →* stageGroup B L hL j s hs where
  toFun g := ⟨restrictGrid p r g.val, by
    obtain ⟨X, hX⟩ := g.property
    refine ⟨⟨fun t => X.val ((p : ℝ) * t + (r : ℝ)),
      stage_affine B L j p r X.property⟩, ?_⟩
    funext t
    simp only [restrictGrid, hX, add_comm]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem mem_stageGroup_iff (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (g : ℝ → N.G) :
    g ∈ stageGroup B L hL j s hs ↔
      ∃ a : Fin (k + 1) → N.Algebra,
        (∀ i : Fin (k + 1), a i ∈ stageSpace B L j i) ∧
        ∀ t : ℝ, g t = N.exp (∑ i : Fin (k + 1), t ^ (i : ℕ) • a i) := by
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨a, ha, hX⟩ := (mem_stagePolynomials_iff B L hL j X.val).1 X.property
    exact ⟨a, ha, fun t => congrArg N.exp (congrFun hX t)⟩
  · rintro ⟨a, ha, hg⟩
    refine ⟨⟨_, (mem_stagePolynomials_iff B L hL j _).2 ⟨a, ha, rfl⟩⟩, funext hg⟩

theorem mem_firstStage_iff (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (g : ℝ → N.G) :
    g ∈ stageGroup B L hL 1 s hs ↔ F.IsAdapted g := by
  rw [mem_stageGroup_iff]
  constructor
  · rintro ⟨a, ha, hg⟩
    refine ⟨⟨a, ?_⟩, (funext hg).symm⟩
    intro i
    rw [← hL]
    change a i ∈ (L.layer i).toSubmodule
    rw [← stageSpace_one B L hL]
    exact ha i
  · rintro ⟨X, rfl⟩
    refine ⟨X.coefficient, fun i => ?_, fun t => rfl⟩
    rw [stageSpace_one B L hL]
    change X.coefficient i ∈ (L.layer i : Set N.Algebra)
    rw [hL]
    exact X.mem_layer i

theorem mem_lastStage_iff (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥) (g : ℝ → N.G) :
    g ∈ stageGroup B L hL (k + 1) s hs ↔ B.Contains g := by
  simp only [mem_stageGroup_iff, stageSpace_last, GradedSubgroup.Contains]

section StageProjection

variable (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i) (j s : ℕ)
    (hs : N.lowerCentral (s + 1) = ⊥)

def stageLog (g : stageGroup B L hL j s hs) : stageLieSubalgebra B L hL j :=
  g.property.choose

private theorem stageLog_spec (g : stageGroup B L hL j s hs) (t : ℝ) :
    N.exp ((stageLog B L hL j s hs g).val t) = g.val t :=
  (congrFun g.property.choose_spec t).symm

private theorem stageLog_unique (hExp : Function.Injective N.exp)
    (g : stageGroup B L hL j s hs) (X : stageLieSubalgebra B L hL j)
    (hX : ∀ t, N.exp (X.val t) = g.val t) :
    stageLog B L hL j s hs g = X := by
  apply Subtype.ext
  funext t
  exact hExp ((stageLog_spec B L hL j s hs g t).trans (hX t).symm)

/-- Quotient of the current polynomial stage by the next one, computed in
logarithmic coordinates and written multiplicatively for use with grid maps. -/
private def stageProjection (hExp : Function.Injective N.exp) :
    let A := stageLieSubalgebra B L hL j
    stageGroup B L hL j s hs →* Multiplicative (A ⧸ nextStageIdeal B L hL j) where
  toFun g := Multiplicative.ofAdd (stageQuotient B L hL j (stageLog B L hL j s hs g))
  map_one' := by
    have h := stageLog_unique B L hL j s hs hExp 1 0 (fun _ => (exp_zero_and_neg s hs).1)
    change stageQuotient B L hL j (stageLog B L hL j s hs 1) = 0
    rw [h, map_zero]
  map_mul' g h := by
    let X := stageLog B L hL j s hs g
    let Y := stageLog B L hL j s hs h
    have he : stageLog B L hL j s hs (g * h) = BchPolynomialSpec.lawValue s X Y := by
      apply stageLog_unique B L hL j s hs hExp
      intro t
      rw [stage_eval_law B L hL j s hs, stageLog_spec B L hL j s hs g,
        stageLog_spec B L hL j s hs h]
      rfl
    change Multiplicative.ofAdd (stageQuotient B L hL j (stageLog B L hL j s hs (g * h))) =
      Multiplicative.ofAdd (stageQuotient B L hL j X + stageQuotient B L hL j Y)
    rw [he, stageQuotient_law B L hL j s hs]

private theorem stageProjection_eq_one_iff (hExp : Function.Injective N.exp)
    (g : stageGroup B L hL j s hs) :
    stageProjection B L hL j s hs hExp g = 1 ↔
      g.val ∈ stageGroup B L hL (j + 1) s hs := by
  let X := stageLog B L hL j s hs g
  change stageQuotient B L hL j X = 0 ↔ _
  change (nextStageIdeal B L hL j).toSubmodule.mkQ X = 0 ↔ _
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  constructor
  · intro hx
    exact ⟨⟨X.val, hx⟩, funext fun t => (stageLog_spec B L hL j s hs g t).symm⟩
  · rintro ⟨Y, hY⟩
    let Z : stageLieSubalgebra B L hL j :=
      ⟨Y.val, stagePolynomials_step_le B L j Y.property⟩
    have he : X = Z := stageLog_unique B L hL j s hs hExp g Z (fun t => (congrFun hY t).symm)
    rw [he]
    exact Y.property

def stageCoefficientArray (X : stageLieSubalgebra B L hL j) :
    Fin (k + 1) → N.Algebra :=
  ((mem_stagePolynomials_iff B L hL j X.val).1 X.property).choose

theorem stageCoefficientArray_mem (X : stageLieSubalgebra B L hL j) (i : Fin (k + 1)) :
    stageCoefficientArray B L hL j X i ∈ stageSpace B L j i :=
  ((mem_stagePolynomials_iff B L hL j X.val).1 X.property).choose_spec.1 i

private theorem stageCoefficientArray_eval (X : stageLieSubalgebra B L hL j) :
    evalArray (stageCoefficientArray B L hL j X) = X.val :=
  ((mem_stagePolynomials_iff B L hL j X.val).1 X.property).choose_spec.2.symm

private def stageCoefficientMap {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra) :
    stageLieSubalgebra B L hL j →ₗ[ℝ] (Fin (k + 1) → N.Algebra) where
  toFun := stageCoefficientArray B L hL j
  map_add' X Z := by
    apply evalArray_injective Y
    funext t
    rw [evalArray_add, stageCoefficientArray_eval, stageCoefficientArray_eval,
      stageCoefficientArray_eval]
    rfl
  map_smul' c X := by
    apply evalArray_injective Y
    funext t
    rw [stageCoefficientArray_eval]
    change c • X.val t = evalArray (fun i => c • stageCoefficientArray B L hL j X i) t
    conv_lhs => rw [← congrFun (stageCoefficientArray_eval B L hL j X) t]
    simp only [evalArray, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

private theorem stageCoefficientArray_next_iff {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (X : stageLieSubalgebra B L hL j) :
    X ∈ nextStageIdeal B L hL j ↔
      ∀ i : Fin (k + 1), stageCoefficientArray B L hL j X i ∈ stageSpace B L (j + 1) i := by
  change X.val ∈ stagePolynomials B L (j + 1) ↔ _
  rw [mem_stagePolynomials_iff B L hL]
  constructor
  · rintro ⟨a, ha, hx⟩
    have he := evalArray_injective Y ((stageCoefficientArray_eval B L hL j X).trans hx)
    rwa [he]
  · intro h
    exact ⟨_, h, (stageCoefficientArray_eval B L hL j X).symm⟩

/-- The quotient's coefficient representation in any collection of linear
projections that kills the next stage. -/
private def quotientCoefficientMap {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (q : Fin (k + 1) → N.Algebra →ₗ[ℝ] (Fin d → ℝ))
    (hq : ∀ (i : Fin (k + 1)) (X : N.Algebra), X ∈ stageSpace B L (j + 1) i → q i X = 0) :
    (stageLieSubalgebra B L hL j ⧸ nextStageIdeal B L hL j) →ₗ[ℝ]
      (Fin (k + 1) → Fin d → ℝ) := by
  let D : stageLieSubalgebra B L hL j →ₗ[ℝ] (Fin (k + 1) → Fin d → ℝ) :=
    LinearMap.pi fun i => q i ∘ₗ (LinearMap.proj i ∘ₗ stageCoefficientMap B L hL j Y)
  exact (nextStageIdeal B L hL j).toSubmodule.liftQ D (by
    intro X hX
    apply LinearMap.mem_ker.mpr
    funext i
    exact hq i _ ((stageCoefficientArray_next_iff B L hL j Y X).1 hX i))

private theorem quotientCoefficientMap_apply {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (q : Fin (k + 1) → N.Algebra →ₗ[ℝ] (Fin d → ℝ))
    (hq : ∀ (i : Fin (k + 1)) (X : N.Algebra), X ∈ stageSpace B L (j + 1) i → q i X = 0)
    (X : stageLieSubalgebra B L hL j) (i : Fin (k + 1)) :
    quotientCoefficientMap B L hL j Y q hq (stageQuotient B L hL j X) i =
      q i (stageCoefficientArray B L hL j X i) := rfl

private theorem stageCoefficientArray_restrict {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (hExp : Function.Injective N.exp) (p r : ℕ) (g : stageGroup B L hL j s hs) :
    stageCoefficientArray B L hL j
        (stageLog B L hL j s hs (stageRestriction B L hL j s hs p r g)) =
      affineArray p r (stageCoefficientArray B L hL j (stageLog B L hL j s hs g)) := by
  apply evalArray_injective Y
  funext t
  rw [evalArray_affine, stageCoefficientArray_eval, stageCoefficientArray_eval]
  apply hExp
  rw [stageLog_spec, stageLog_spec]
  change g.val ((r : ℝ) + (p : ℝ) * t) = g.val ((p : ℝ) * t + (r : ℝ))
  rw [add_comm]

end StageProjection

section CoordinateHom

variable {d Q : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (T : StageMatrices Y B L j Q)

def stageCoordinates (g : stageGroup B L hL j s hs) :
    Fin (k + 1) → Fin d → ℝ :=
  fun i => ((T.project i).map (Rat.castHom ℝ)).mulVecLin
    (Y.equivFun (stageCoefficientArray B L hL j (stageLog B L hL j s hs g) i))

def stageCoordinateHom (hExp : Function.Injective N.exp) :
    stageGroup B L hL j s hs →* Multiplicative (Fin (k + 1) → Fin d → ℝ) := by
  let q (i : Fin (k + 1)) :=
    ((T.project i).map (Rat.castHom ℝ)).mulVecLin ∘ₗ Y.equivFun.toLinearMap
  let A := quotientCoefficientMap B L hL j Y q
    (fun i X hX => (T.project_zero i X).2 hX)
  exact A.toAddMonoidHom.toMultiplicative.comp (stageProjection B L hL j s hs hExp)

theorem stageCoordinateHom_apply (hExp : Function.Injective N.exp)
    (g : stageGroup B L hL j s hs) :
    stageCoordinateHom Y B L hL j s hs T hExp g =
      Multiplicative.ofAdd (stageCoordinates Y B L hL j s hs T g) := rfl

theorem stageCoordinates_eq_zero_iff (g : stageGroup B L hL j s hs)
    (hExp : Function.Injective N.exp) :
    stageCoordinates Y B L hL j s hs T g = 0 ↔
      g.val ∈ stageGroup B L hL (j + 1) s hs := by
  rw [← stageProjection_eq_one_iff B L hL j s hs hExp g]
  change _ ↔ stageQuotient B L hL j (stageLog B L hL j s hs g) = 0
  change _ ↔ (nextStageIdeal B L hL j).toSubmodule.mkQ (stageLog B L hL j s hs g) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change _ ↔ stageLog B L hL j s hs g ∈ nextStageIdeal B L hL j
  rw [stageCoefficientArray_next_iff B L hL j Y]
  constructor
  · intro h i
    exact (T.project_zero i _).1 (congrFun h i)
  · intro h
    funext i
    exact (T.project_zero i _).2 (h i)

theorem stageCoordinateHom_eq_one_iff (hExp : Function.Injective N.exp)
    (g : stageGroup B L hL j s hs) :
    stageCoordinateHom Y B L hL j s hs T hExp g = 1 ↔
      g.val ∈ stageGroup B L hL (j + 1) s hs :=
  stageCoordinates_eq_zero_iff Y B L hL j s hs T g hExp

theorem stageCoordinates_grid (hExp : Function.Injective N.exp)
    (g : stageGroup B L hL j s hs) (p r : ℕ) (i : Fin (k + 1)) (a : Fin d) :
    let C (v : ℕ) : Fin d → ℝ := if hv : v < k + 1 then
      stageCoordinates Y B L hL j s hs T g ⟨v, hv⟩ else 0
    stageCoordinates Y B L hL j s hs T (stageRestriction B L hL j s hs p r g) i a =
      (p : ℝ) ^ i.val * C i.val a +
        ∑ v ∈ Finset.Ioc i.val k,
          (v.choose i.val : ℝ) * (p : ℝ) ^ i.val * (r : ℝ) ^ (v - i.val) *
            ((T.project i).map (Rat.castHom ℝ)).mulVecLin (C v) a := by
  classical
  intro C
  let X (v : ℕ) : Fin d → ℝ := if hv : v < k + 1 then
    Y.equivFun (stageCoefficientArray B L hL j (stageLog B L hL j s hs g) ⟨v, hv⟩)
      else 0
  let q (v : ℕ) := if hv : v < k + 1 then
    ((T.project ⟨v, hv⟩).map (Rat.castHom ℝ)).mulVecLin else 0
  have hC (v : ℕ) : C v = q v (X v) := by
    by_cases hv : v < k + 1
    · simp only [C, q, X, dite_eq_left hv, stageCoordinates]
    · simp only [C, q, X, dite_eq_right hv, LinearMap.zero_apply]
  have hqiv (a b : ℕ) (h : a ≤ b) :
      q a (q b (X b)) = q a (X b) := by
    by_cases hb : b < k + 1
    · have ha : a < k + 1 := lt_of_le_of_lt h hb
      simp only [q, X, dite_eq_left ha, dite_eq_left hb]
      exact T.project_compat ⟨a, ha⟩ ⟨b, hb⟩ h _
    · simp only [X, q, dite_eq_right hb, map_zero]
  have hi : i.val < k + 1 := i.isLt
  change ((T.project i).map (Rat.castHom ℝ)).mulVecLin
      (Y.equivFun (stageCoefficientArray B L hL j
        (stageLog B L hL j s hs (stageRestriction B L hL j s hs p r g)) i)) a = _
  rw [stageCoefficientArray_restrict B L hL j s hs Y hExp]
  have he : Y.equivFun
      (affineArray p r (stageCoefficientArray B L hL j (stageLog B L hL j s hs g)) i) =
      affineArray (k := k) p r (fun v => X v.val) i := by
    simp only [affineArray, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro v _
    simp only [X, dite_eq_left v.isLt]
  rw [he, ← show q i.val = ((T.project i).map (Rat.castHom ℝ)).mulVecLin from
    dite_eq_left hi, projectedAffineFormula q X hqiv]
  simp only [← hC]

end CoordinateHom

section CoordinateBounds

open MiddleGluingSpec

variable {M : FilteredNilmanifold N k} {d Q : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (T : StageMatrices Y.basis B L j Q)

theorem matrixFamilyDenominator
    (A : Fin (k + 1) → Matrix (Fin d) (Fin d) ℚ) (hQ : 1 ≤ Q)
    (hA : ∀ i, RationalOpsSpec.MatrixBounded Q (A i)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ Q ^ ((k + 1) * (d * d)) ∧
      ∀ i a b, ∃ z : ℤ, A i a b = (z : ℚ) / q := by
  obtain ⟨q, hq, hpos, hclear⟩ := RationalOps.commonDenominator
    (fun x : Fin (k + 1) × (Fin d × Fin d) => A x.1 x.2.1 x.2.2) Q hQ
      (fun x => (le_max_right _ _).trans (hA x.1 x.2.1 x.2.2))
  exact ⟨q, hpos, by simpa using hq, fun i a b => hclear (i, a, b)⟩

private theorem stageCoefficientLog (g : stageGroup B L hL j s hs) (t : ℝ) :
    N.log (g.val t) = evalArray (stageCoefficientArray B L hL j (stageLog B L hL j s hs g)) t := by
  rw [stageCoefficientArray_eval, ← stageLog_spec B L hL j s hs g t]
  exact (Bch.diffeomorphism N).1 _

theorem stageCoordinates_rational (hQ : 1 ≤ Q) {R : ℝ}
    (g : stageGroup B L hL j s hs) (hg : Y.denominatorAtMost g.val R) :
    ∃ q : ℕ, 0 < q ∧ (q : ℝ) ≤ (Q : ℝ) ^ ((k + 1) * (d * d)) * R ∧
      ∀ i a, ∃ z : ℤ, (q : ℝ) * stageCoordinates Y.basis B L hL j s hs T g i a = (z : ℝ) := by
  obtain ⟨_, q, hq, hqR, X, hX, hg⟩ := hg
  obtain ⟨r, hr, hrQ, hrepr⟩ := matrixFamilyDenominator T.project hQ T.project_bound
  have he : stageCoefficientArray B L hL j (stageLog B L hL j s hs g) = X := by
    apply evalArray_injective Y.basis
    funext t
    rw [← stageCoefficientLog B L hL j s hs g, hg]
    rfl
  refine ⟨r * q, Nat.mul_pos hr hq, ?_, fun i a => ?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul (by exact_mod_cast hrQ) hqR (Nat.cast_nonneg _) (by positivity)
  · change ∃ z : ℤ, ((r * q : ℕ) : ℝ) *
      (((T.project i).map (Rat.castHom ℝ)).mulVecLin
        (Y.basis.equivFun (stageCoefficientArray B L hL j (stageLog B L hL j s hs g) i))) a = (z : ℝ)
    rw [he]
    exact matrixPreservesCommonDenominators (T.project i) r q hr (hrepr i)
      (Y.basis.equivFun (X i)) (hX i) a

theorem stageCoordinates_smooth {H A : ℝ} (g : stageGroup B L hL j s hs)
    (hg : Y.smoothOn g.val (gridInterval H) A) :
    ∀ i a, |stageCoordinates Y.basis B L hL j s hs T g i a| ≤ ((d : ℝ) * Q * A) / H ^ i.val := by
  obtain ⟨_, hH, X, hX, hlog⟩ := hg
  let W := stageCoefficientArray B L hL j (stageLog B L hL j s hs g)
  have he : (fun i : Fin (k + 1) => H ^ i.val • W i) = X := by
    apply evalArray_injective Y.basis
    funext t
    rw [← coeffRescale, ← stageCoefficientLog B L hL j s hs g]
    have heval := hlog (H * t)
    change N.log (g.val (H * t)) = evalArray X ((H * t - 0) / H) at heval
    rwa [sub_zero, mul_div_cancel_left₀ t (show H ≠ 0 from hH.ne')] at heval
  intro i a
  have hnorm : ‖Y.basis.equivFun (W i)‖ ≤ A / H ^ i.val := by
    apply (le_div_iff₀ (pow_pos (show 0 < H from hH) _)).2
    rw [mul_comm, ← abs_of_nonneg (pow_nonneg (show 0 ≤ H from hH.le) _), ← Real.norm_eq_abs,
      ← norm_smul, ← map_smul]
    exact congrFun he i ▸ hX i
  change |((T.project i).map (Rat.castHom ℝ)).mulVecLin (Y.basis.equivFun (W i)) a| ≤ _
  calc
    _ ≤ ‖((T.project i).map (Rat.castHom ℝ)).mulVecLin (Y.basis.equivFun (W i))‖ := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm
        (((T.project i).map (Rat.castHom ℝ)).mulVecLin (Y.basis.equivFun (W i))) a)
    _ ≤ (d : ℝ) * Q * ‖Y.basis.equivFun (W i)‖ := by
      simpa using RationalOps.realSize (T.project i) Q (T.project_bound i) (Y.basis.equivFun (W i))
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hnorm (by positivity)

end CoordinateBounds

def stageOfArray (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : Fin (k + 1) → N.Algebra) (hX : ∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) :
    stageGroup B L hL j s hs :=
  ⟨fun t => N.exp (evalArray X t), (mem_stageGroup_iff B L hL j s hs _).2 ⟨X, hX, fun _ => rfl⟩⟩

theorem stageOfArray_coeff {d : ℕ} (Y : Module.Basis (Fin d) ℝ N.Algebra)
    (B : GradedSubgroup F) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = F.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (X : Fin (k + 1) → N.Algebra) (hX : ∀ i : Fin (k + 1), X i ∈ stageSpace B L j i) :
    stageCoefficientArray B L hL j
      (stageLog B L hL j s hs (stageOfArray B L hL j s hs X hX)) = X := by
  apply evalArray_injective Y
  funext t
  rw [stageCoefficientArray_eval]
  apply (Bch.diffeomorphism N).1.injective
  rw [stageLog_spec]
  rfl

section SplitStage

open MiddleGluingSpec

variable {M : FilteredNilmanifold N k} {d Q : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (T : StageMatrices Y.basis B L j Q)

theorem stageOfArray_smooth (X : Fin (k + 1) → N.Algebra)
    (hX : ∀ i : Fin (k + 1), X i ∈ stageSpace B L j i)
    {H A : ℝ} (hH : 0 < H)
    (hsize : ∀ i : Fin (k + 1), ‖Y.basis.equivFun (X i)‖ ≤ A / H ^ i.val) :
    Y.smoothOn (stageOfArray B L hL j s hs X hX).val (gridInterval H) A := by
  let G := stageOfArray B L hL j s hs X hX
  refine ⟨?_, hH, fun i => H ^ i.val • X i, ?_, ?_⟩
  · exact ⟨⟨X, fun i => by
      change X i ∈ M.lieLayer i
      rw [← hL]
      exact stageSpace_le_layer B L hL j i (hX i)⟩, rfl⟩
  · intro i
    have h := (le_div_iff₀ (pow_pos hH _)).1 (hsize i)
    change ‖Y.basis.equivFun (H ^ i.val • X i)‖ ≤ A
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hH.le _), mul_comm]
    exact h
  · intro t
    change N.log (N.exp (evalArray X t)) = evalArray (fun i => H ^ i.val • X i) ((t - 0) / H)
    rw [(Bch.diffeomorphism N).1, sub_zero, ← coeffRescale, mul_div_cancel₀ t hH.ne']

theorem stageOfArray_rational (X : Fin (k + 1) → N.Algebra)
    (hX : ∀ i : Fin (k + 1), X i ∈ stageSpace B L j i)
    {r : ℕ} (hr : 0 < r)
    (hsize : ∀ i a, ∃ z : ℤ, (r : ℝ) * (Y.basis.equivFun (X i)) a = (z : ℝ)) :
    Y.denominatorAtMost (stageOfArray B L hL j s hs X hX).val r := by
  refine ⟨?_, r, hr, le_rfl, X, hsize, fun t => (Bch.diffeomorphism N).1 _⟩
  exact ⟨⟨X, fun i => by
    change X i ∈ M.lieLayer i
    rw [← hL]
    exact stageSpace_le_layer B L hL j i (hX i)⟩, rfl⟩

end SplitStage

section MiddleMembership

open MiddleGluingSpec

variable {M : FilteredNilmanifold N k} {d Q : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (j s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥)
    (T : StageMatrices Y.basis B L j Q)

theorem middle_mem_stage {g : ℝ → N.G} (hg : B.Contains g) :
    g ∈ stageGroup B L hL j s hs := by
  obtain ⟨X, hX, hg⟩ := hg
  exact (mem_stageGroup_iff B L hL j s hs g).2 ⟨X,
    fun i => Submodule.mem_sup_left (hX i), hg⟩

end MiddleMembership

open MiddleGluingCoordinatesSpec (Stages matrixFamilyBoundsStatement
  stageSystemStatement projectedCoordinates polynomialMap realMatrix)

theorem matrixFamilyBounds : matrixFamilyBoundsStatement := by
  intro k d Q A hQ hA
  obtain ⟨q, hq, hsize, hclear⟩ := matrixFamilyDenominator A hQ hA
  refine ⟨q, hq, hsize, fun x => ⟨?_, ?_⟩⟩
  · intro i
    simpa [realMatrix] using RationalOps.realSize (A i) Q (hA i) (x i)
  · intro r hr i a
    exact matrixPreservesCommonDenominators (A i) q r hq (hclear i) (x i) (hr i) a

private def stages {M : FilteredNilmanifold N k} {d : ℕ} (Y : AdaptedIntegralBasis M d)
    (B : GradedSubgroup M.toFilteredLieGroup) (L : LieFiltration N k)
    (hL : ∀ i, (L.layer i : Set N.Algebra) = M.lieLayer i)
    (s : ℕ) (hs : N.lowerCentral (s + 1) = ⊥) : Stages B L where
  group j := stageGroup B L hL j s hs
  mem_iff j g := by
    rw [mem_stageGroup_iff]
    exact exists_congr (fun X => and_congr_right (fun _ => funext_iff.symm))
  first := mem_firstStage_iff B L hL s hs
  last := mem_lastStage_iff B L hL s hs
  middle _ _ hg := middle_mem_stage B L hL _ s hs hg
  restrict j := stageRestriction B L hL j s hs
  restrict_value _ _ _ _ := rfl
  coefficients j g := stageCoefficientArray B L hL j (stageLog B L hL j s hs g)
  coefficients_value j g := by
    funext t
    change g.val t = N.exp (evalArray
      (stageCoefficientArray B L hL j (stageLog B L hL j s hs g)) t)
    rw [stageCoefficientArray_eval, stageLog_spec]
  coefficients_mem j g := stageCoefficientArray_mem B L hL j (stageLog B L hL j s hs g)
  ofArray j := stageOfArray B L hL j s hs
  ofArray_value _ _ _ := rfl
  ofArray_coefficients j := stageOfArray_coeff Y.basis B L hL j s hs

open private lowerCentral_trivial from MathGenome.Internal.LocalUniformity.LocalUniformity2026.Word in
theorem stageSystem : stageSystemStatement.{u,v} := by
  intro N k M d Y B L hL
  have hs : N.lowerCentral (k + 1) = ⊥ := lowerCentral_trivial L
  have he : Function.Injective N.exp := (Bch.diffeomorphism N).1.injective
  refine ⟨stages Y B L hL k hs, ?_, ?_, ?_⟩
  · intro j X hX H A hH hsize
    exact stageOfArray_smooth Y B L hL j k hs X hX hH hsize
  · intro j X hX r hr hsize
    exact stageOfArray_rational Y B L hL j k hs X hX hr hsize
  · intro j Q T C
    refine ⟨stageCoordinateHom Y.basis B L hL j k hs T he, ?_, ?_, ?_, ?_, ?_⟩
    · exact stageCoordinateHom_apply Y.basis B L hL j k hs T he
    · exact stageCoordinateHom_eq_one_iff Y.basis B L hL j k hs T he
    · exact stageCoordinates_grid Y.basis B L hL j k hs T he
    · intro g H A hg
      exact stageCoordinates_smooth Y B L hL j k hs T g hg
    · intro hQ g R hg
      exact stageCoordinates_rational Y B L hL j k hs T hQ g hg

end Filtration

end

end LocalUniformity.MiddleGluing
