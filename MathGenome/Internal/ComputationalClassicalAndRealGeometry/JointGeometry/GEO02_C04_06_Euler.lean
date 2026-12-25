import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_GradedPieces
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_FreeSeries
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C04_06_Euler
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace JointGeometry.GEO02.Euler

open ModuleDefs ResolutionDefs FreeSeries
open Specs.JointGeometry.GEO02.Euler
open DirectSum

noncomputable section

variable {k : Type*} [Field k] {n r : ℕ}
variable {target : Fin r → ℤ} {N : Submodule (Polynomial k n) (FreeModule k n r)}

private theorem map_component {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (P : ℤ → AddSubgroup V) (Q : ℤ → AddSubgroup W)
    [Decomposition P] [Decomposition Q] (f : V →+ W)
    (hf : ∀ e x, x ∈ P e → f x ∈ Q e) (d : ℤ) (x : V) :
    f (decompose P x d : V) = (decompose Q (f x) d : W) := by
  classical
  induction x using DirectSum.Decomposition.inductionOn P with
  | zero => simp
  | add x y hx hy =>
    simp only [decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add, hx, hy]
  | @homogeneous e x =>
    have hx := hf e x x.property
    by_cases h : e = d
    · subst e
      rw [decompose_of_mem_same P x.property, decompose_of_mem_same Q hx]
    · rw [decompose_of_mem_ne P x.property h, decompose_of_mem_ne Q hx h]
      simp

private theorem preimage_in_piece {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    (P : ℤ → AddSubgroup V) (Q : ℤ → AddSubgroup W)
    [Decomposition P] [Decomposition Q] (f : V →+ W)
    (hf : ∀ e x, x ∈ P e → f x ∈ Q e) {d : ℤ} {x : V} {y : W}
    (hy : y ∈ Q d) (hxy : f x = y) : ∃ z ∈ P d, f z = y := by
  classical
  refine ⟨decompose P x d, (decompose P x d).property, ?_⟩
  rw [map_component P Q f hf, hxy, decompose_of_mem_same Q hy]

private abbrev freePieces (shifts : Fin r → ℤ) (d : ℤ) : AddSubgroup (FreeModule k n r) :=
  (freeDegreePiece shifts d).toAddSubgroup

private abbrev quotientPieces (target : Fin r → ℤ)
    (N : Submodule (Polynomial k n) (FreeModule k n r)) (d : ℤ) :
    AddSubgroup (FreeModule k n r ⧸ N) :=
  (quotientDegreePiece target N d).toAddSubgroup

private theorem differential_mem (R : FiniteGradedFreeResolution target N)
    (i : ℕ) (d : ℤ) (x : FreeModule k n (R.rank (i + 1)))
    (hx : x ∈ freeDegreePiece (R.shifts (i + 1)) d) :
    (R.differential i).mulVecLin x ∈ freeDegreePiece (R.shifts i) d :=
  mapsTo_degreePiece_of_isDegreeZeroMatrix (R.differential_degree_zero i) hx

private theorem augmentation_mem (R : FiniteGradedFreeResolution target N)
    (d : ℤ) (x : FreeModule k n (R.rank 0)) (hx : x ∈ freeDegreePiece (R.shifts 0) d) :
    R.augmentation x ∈ quotientDegreePiece target N d :=
  R.augmentation_degree_zero d (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)

theorem exactOnDegree : exactOnDegreeType := by
  intro k _ n r target N R d
  let G := GradedPieces.polynomialGrading k n
  let (i : ℕ) : Decomposition (freePieces (k := k) (n := n) (R.shifts i)) :=
    (GradedPieces.freeGrading G (fun _ => rfl) (R.shifts i)).decomposition
  let : Decomposition (quotientPieces target N) :=
    (GradedPieces.quotientGrading G (fun _ => rfl) target N R.homogeneous).decomposition
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, hxy⟩ := R.augmentation_surjective y
    exact preimage_in_piece (freePieces (R.shifts 0)) (quotientPieces target N)
      R.augmentation.toAddMonoidHom (augmentation_mem R) hy hxy
  · intro y hy
    constructor
    · intro h
      have hr : y ∈ LinearMap.range (R.differential 0).mulVecLin := by
        rw [R.exact_augmentation]
        exact h
      obtain ⟨x, hxy⟩ := LinearMap.mem_range.mp hr
      exact preimage_in_piece (freePieces (R.shifts 1)) (freePieces (R.shifts 0))
        (R.differential 0).mulVecLin.toAddMonoidHom (differential_mem R 0) hy hxy
    · rintro ⟨x, _, rfl⟩
      have hr := LinearMap.mem_range_self (R.differential 0).mulVecLin x
      rwa [R.exact_augmentation] at hr
  · intro i y hy
    constructor
    · intro h
      have hr : y ∈ LinearMap.range (R.differential (i + 1)).mulVecLin := by
        rw [R.exact_differential i]
        exact h
      obtain ⟨x, hxy⟩ := LinearMap.mem_range.mp hr
      exact preimage_in_piece (freePieces (R.shifts (i + 2))) (freePieces (R.shifts (i + 1)))
        (R.differential (i + 1)).mulVecLin.toAddMonoidHom (differential_mem R (i + 1)) hy hxy
    · rintro ⟨x, _, rfl⟩
      have hr := LinearMap.mem_range_self (R.differential (i + 1)).mulVecLin x
      rwa [R.exact_differential i] at hr

private def differentialOnDegree (R : FiniteGradedFreeResolution target N) (d : ℤ) (i : ℕ) :
    freeDegreePiece (k := k) (n := n) (R.shifts (i + 1)) d →ₗ[k] freeDegreePiece (k := k) (n := n) (R.shifts i) d :=
  ((R.differential i).mulVecLin.restrictScalars k).restrict (differential_mem R i d)

private def augmentationOnDegree (R : FiniteGradedFreeResolution target N) (d : ℤ) :
    freeDegreePiece (k := k) (n := n) (R.shifts 0) d →ₗ[k] quotientDegreePiece target N d :=
  (R.augmentation.restrictScalars k).restrict (augmentation_mem R d)

/-- The alternating sum telescopes when each dimension is the sum of two successive ranks. -/
private theorem sum_alternating_ranks (f b : ℕ → ℤ) (m : ℕ)
    (h : ∀ i, f i = b i + b (i + 1)) :
    (∑ i ∈ Finset.range m, (-1 : ℤ)^i * f i) + (-1 : ℤ)^m * b m = b 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, h m, pow_succ, ← ih]
    ring

theorem hilbertSeries_eq_alternating : hilbertSeries_eq_alternatingType := by
  intro k _ n r target N R d
  let A := augmentationOnDegree R d
  let D := differentialOnDegree R d
  let (i : ℕ) : Module.Finite k (freeDegreePiece (k := k) (n := n) (R.shifts i) d) :=
    GradedPieces.freeDegreePiece_finite (R.shifts i) d
  obtain ⟨hs, he₀, he⟩ := exactOnDegree R d
  have hs' : Function.Surjective A := by
    intro y
    obtain ⟨x, hx, hxy⟩ := hs y y.property
    exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
  have he₀' : LinearMap.ker A = LinearMap.range (D 0) := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    change R.augmentation y = 0 ↔ _
    rw [he₀ y y.property]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    · rintro ⟨x, hxy⟩
      exact ⟨x, x.property, congrArg Subtype.val hxy⟩
  have he' (i : ℕ) : LinearMap.ker (D i) = LinearMap.range (D (i + 1)) := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff]
    change (R.differential i).mulVecLin y = 0 ↔ _
    rw [he i y y.property]
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩
    · rintro ⟨x, hxy⟩
      exact ⟨x, x.property, congrArg Subtype.val hxy⟩
  let b : ℕ → ℤ
    | 0 => Module.finrank k (LinearMap.range A)
    | i + 1 => Module.finrank k (LinearMap.range (D i))
  have hb₀ : b 0 = hilbertSeries target N d := by
    change (Module.finrank k (LinearMap.range A) : ℤ) =
      (Module.finrank k (quotientDegreePiece target N d) : ℤ)
    rw [LinearMap.range_eq_top.mpr hs', finrank_top]
  have htop : b (R.length + 1) = 0 := by
    have hz : D R.length = 0 := by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      have hm := LinearMap.mem_range_self (R.differential R.length).mulVecLin
        (x : FreeModule k n (R.rank (R.length + 1)))
      rw [FiniteGradedFreeResolution.range_differential_eq_bot R le_rfl] at hm
      exact (Submodule.mem_bot (Polynomial k n)).mp hm
    change (Module.finrank k (LinearMap.range (D R.length)) : ℤ) = 0
    rw [LinearMap.range_eq_bot.mpr hz, finrank_bot, Nat.cast_zero]
  have hb (i : ℕ) : freeHilbertSeries k n (R.shifts i) d = b i + b (i + 1) := by
    cases i with
    | zero =>
      have h := A.finrank_range_add_finrank_ker
      rw [he₀'] at h
      dsimp only [freeHilbertSeries, freeHilbertFunction,
        Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertSeries,
        Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertFunction, b]
      exact_mod_cast h.symm
    | succ i =>
      have h := (D i).finrank_range_add_finrank_ker
      rw [he' i] at h
      dsimp only [freeHilbertSeries, freeHilbertFunction,
        Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertSeries,
        Specs.JointGeometry.GEO02.ResolutionDefs.freeHilbertFunction, b]
      exact_mod_cast h.symm
  have h := sum_alternating_ranks _ b (R.length + 1) hb
  simpa only [htop, mul_zero, add_zero, hb₀] using h.symm

private theorem oneSubShift_shiftedCoeff (P : PowerSeries ℤ) (a : ℤ) :
    oneSubShift (shiftedCoeff P a) =
      shiftedCoeff ((1 - PowerSeries.X) * P) a := by
  funext d
  change shiftedCoeff P a d - shiftedCoeff P a (d - 1) = _
  simp only [shiftedCoeff, Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff]
  by_cases h : a ≤ d
  · rw [ite_eq_left h, ite_eq_left h, sub_mul, one_mul, map_sub]
    have hc := PowerSeries.coeff_X_pow_mul' P 1 (d - a).toNat
    rw [pow_one] at hc
    rw [hc]
    by_cases h' : a ≤ d - 1
    · rw [ite_eq_left h', ite_eq_left (by omega : 1 ≤ (d - a).toNat)]
      rw [show (d - 1 - a).toNat = (d - a).toNat - 1 by omega]
    · rw [ite_eq_right h', ite_eq_right (by omega : ¬1 ≤ (d - a).toNat)]
  · simp [h, show ¬a ≤ d - 1 by omega]

/-- The shift operator realizes multiplication by the indicated power series factor
on every shifted power series, even when its shift is negative. -/
theorem oneSubShift_pow_shiftedCoeff (P : PowerSeries ℤ) (a : ℤ) (m : ℕ) :
    (oneSubShift ^ m) (shiftedCoeff P a) =
      shiftedCoeff ((1 - PowerSeries.X) ^ m * P) a := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ' oneSubShift, pow_succ' (1 - PowerSeries.X), mul_assoc]
    change oneSubShift ((oneSubShift ^ m) (shiftedCoeff P a)) = _
    rw [ih, oneSubShift_shiftedCoeff]

private theorem oneSubShift_pow_freeHilbertSeries
    (shifts : Fin r → ℤ) (d : ℤ) :
    (oneSubShift ^ n) (freeHilbertSeries k n shifts) d =
      ((Finset.univ.filter fun j => shifts j = d).card : ℤ) := by
  classical
  have h : freeHilbertSeries k n shifts =
      ∑ j, shiftedCoeff (polynomialRingSeries n) (shifts j) := by
    funext e
    simpa only [Finset.sum_apply] using freeHilbertSeries_eq k n shifts e
  have hinv : (1 - PowerSeries.X : PowerSeries ℤ)^n * polynomialRingSeries n = 1 := by
    change (1 - PowerSeries.X)^n * (PowerSeries.invOneSubPow ℤ n).val = 1
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow ℤ n).inv_val
  rw [h, map_sum]
  simp only [Finset.sum_apply, oneSubShift_pow_shiftedCoeff, hinv]
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : shifts j = d
  · subst d
    simp [shiftedCoeff, Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff, PowerSeries.coeff_one]
  · by_cases hj' : shifts j ≤ d
    · simp [shiftedCoeff, Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff,
        PowerSeries.coeff_one, hj, hj', show (d - shifts j).toNat ≠ 0 by omega]
    · simp [shiftedCoeff, Specs.JointGeometry.GEO02.FreeSeries.shiftedCoeff, hj, hj']

theorem hilbertNumerator_eq_betti : hilbertNumerator_eq_bettiType := by
  intro k _ n r target N R d
  have h : hilbertSeries target N =
      ∑ i ∈ Finset.range (R.length + 1), (-1 : ℤ)^i • freeHilbertSeries k n (R.shifts i) := by
    funext e
    simp only [Finset.sum_apply, Pi.smul_apply]
    simpa only [Int.zsmul_eq_mul] using
      hilbertSeries_eq_alternating R e
  change (oneSubShift ^ n) (hilbertSeries target N) d = _
  rw [h, map_sum]
  simp only [map_zsmul, Finset.sum_apply, Pi.smul_apply, oneSubShift_pow_freeHilbertSeries]
  simp only [Int.zsmul_eq_mul, Specs.JointGeometry.GEO02.ResolutionDefs.bettiNumber]

end

end JointGeometry.GEO02.Euler
