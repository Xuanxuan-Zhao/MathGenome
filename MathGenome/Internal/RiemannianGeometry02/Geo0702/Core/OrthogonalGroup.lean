import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.OrthogonalGroup
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Models

set_option autoImplicit false

namespace Geo0702.OrthogonalGroup

open Specs.Geo0702.Core.OrthogonalGroup
open Matrix Set
open scoped Matrix Matrix.Norms.Elementwise ContDiff Topology

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

private theorem generator_skew {r : ℕ} (p : Plane r) :
    (planeGenerator p)ᵀ = -planeGenerator p := by
  simp only [planeGenerator, transpose_sub, transpose_single]
  abel

private theorem skew_ext {r : ℕ} {A B : Mat r}
    (hA : Aᵀ = -A) (hB : Bᵀ = -B)
    (h : ∀ p : Plane r, A p.val.2 p.val.1 = B p.val.2 p.val.1) : A = B := by
  have a (i j : Fin r) : A j i = -A i j := congr_fun (congr_fun hA i) j
  have b (i j : Fin r) : B j i = -B i j := congr_fun (congr_fun hB i) j
  ext i j
  rcases lt_trichotomy i j with hij | rfl | hji
  · linarith [a i j, b i j, h ⟨(i,j), hij⟩]
  · linarith [a i i, b i i]
  · exact h ⟨(j,i), hji⟩

private theorem generator_entry {r : ℕ} (p q : Plane r) :
    planeGenerator p q.val.2 q.val.1 = if p = q then 1 else 0 := by
  have hn : ¬ (p.val.1 = q.val.2 ∧ p.val.2 = q.val.1) := by
    rintro ⟨h, k⟩
    exact (not_lt_of_ge q.property.le) (by simpa [h, k] using p.property)
  have he : (p.val.2 = q.val.2 ∧ p.val.1 = q.val.1) ↔ p = q := by
    constructor
    · rintro ⟨h, k⟩
      exact Subtype.ext (Prod.ext k h)
    · rintro rfl
      exact ⟨rfl, rfl⟩
  simp [planeGenerator, Matrix.single_apply, hn, he]

private def skewFromEntries (r : ℕ) : (Plane r → ℝ) →ₗ[ℝ] Skew r where
  toFun f := ∑ p : Plane r, f p •
    (⟨planeGenerator p, (LieAlgebra.Orthogonal.mem_so _ ℝ _).2 (generator_skew p)⟩ : Skew r)
  map_add' f g := by
    change (∑ p, (f p + g p) • _) = _
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' c f := by simp [mul_smul, Finset.smul_sum]

private def skewToEntries (r : ℕ) : Skew r →ₗ[ℝ] (Plane r → ℝ) where
  toFun A p := (A : Mat r) p.val.2 p.val.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem skew_entries_inverse (r : ℕ) (f : Plane r → ℝ) :
    skewToEntries r (skewFromEntries r f) = f := by
  classical
  funext q
  let v (p : Plane r) : Skew r :=
    ⟨planeGenerator p, (LieAlgebra.Orthogonal.mem_so _ ℝ _).2 (generator_skew p)⟩
  let L : Skew r →ₗ[ℝ] Mat r := (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype
  change L (∑ p, f p • v p) q.val.2 q.val.1 = f q
  rw [map_sum]
  simp [Matrix.sum_apply, show ∀ p, L (f p • v p) = f p • planeGenerator p from fun _ => rfl,
    generator_entry, mul_ite]

private def skewEntryEquiv (r : ℕ) : (Plane r → ℝ) ≃ₗ[ℝ] Skew r :=
  LinearEquiv.ofLinearMap (skewFromEntries r) (skewToEntries r)
    (by
      apply LinearMap.ext
      intro A
      apply Subtype.ext
      apply skew_ext
      · exact (LieAlgebra.Orthogonal.mem_so _ ℝ _).1 (skewFromEntries r (skewToEntries r A)).property
      · exact (LieAlgebra.Orthogonal.mem_so _ ℝ _).1 A.property
      · intro p
        exact congr_fun (skew_entries_inverse r (skewToEntries r A)) p)
    (LinearMap.ext (skew_entries_inverse r))

theorem planeBasis : PlaneBasis := by
  classical
  intro r
  refine ⟨(Pi.basisFun ℝ (Plane r)).map (skewEntryEquiv r), ?_⟩
  intro p
  simp [skewEntryEquiv, skewFromEntries, Pi.basisFun_apply, Pi.single_apply]

private theorem matrix_fraction {r : ℕ} {B X Y : Mat r} (h : B.det ≠ 0)
    (e : X * B = Y) : Y * B⁻¹ = X := by
  rw [← e, mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h), mul_one]

private theorem two_mul_inv {r : ℕ} {B X : Mat r}
    (e : X * B = (2 : Mat r)) : X.det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := B * ((2 : ℝ)⁻¹ • (1 : Mat r)))
  rw [← mul_assoc, e]
  have htwo : (2 : Mat r) = (2 : ℝ) • (1 : Mat r) := by norm_num [two_smul, one_add_one_eq_two]
  rw [htwo, smul_mul_assoc, Matrix.mul_smul, one_mul, smul_smul, mul_inv_cancel₀ (by norm_num), one_smul]

private theorem cayley_right {r : ℕ} (A : Mat r) (h : (1 - A).det ≠ 0) :
    cayley A * (1 - A) = 1 + A := by
  simp [cayley, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

private theorem uncayley_right {r : ℕ} (Q : Mat r) (h : (Q + 1).det ≠ 0) :
    uncayley Q * (Q + 1) = Q - 1 := by
  simp [uncayley, mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)]

theorem cayleyIdentities : CayleyIdentities := by
  intro r
  constructor
  · intro A hA h
    let Q := cayley A
    have e : Q * (1 - A) = 1 + A := cayley_right A h
    have hT : (1 - A)ᵀ = 1 + A := by
      rw [transpose_sub, transpose_one, hA, sub_neg_eq_add]
    have he : (Q + 1) * (1 - A) = 2 := by
      rw [add_mul, e, one_mul]
      rw [← one_add_one_eq_two]
      abel
    have hQ : (Q + 1).det ≠ 0 := two_mul_inv he
    refine ⟨Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, hQ, ?_⟩
    · apply (Matrix.mem_orthogonalGroup_iff' _ _).2
      apply Matrix.mul_right_injective_of_inv _ _ (Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (show ((1 - A)ᵀ).det ≠ 0 by rwa [Matrix.det_transpose])))
      apply Matrix.mul_left_injective_of_inv _ _ (Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr h))
      have et : (1 - A)ᵀ * Qᵀ = (1 + A)ᵀ := by
        simpa only [transpose_mul] using congrArg Matrix.transpose e
      change (1 - A)ᵀ * (Qᵀ * Q) * (1 - A) = (1 - A)ᵀ * 1 * (1 - A)
      calc
        (1 - A)ᵀ * (Qᵀ * Q) * (1 - A) =
            ((1 - A)ᵀ * Qᵀ) * (Q * (1 - A)) := by simp only [mul_assoc]
        _ = (1 - A)ᵀ * 1 * (1 - A) := by
          rw [et, e, hT, transpose_add, transpose_one, hA, ← sub_eq_add_neg]
          noncomm_ring
    · have ed := congrArg Matrix.det e
      rw [Matrix.det_mul, ← hT, Matrix.det_transpose] at ed
      exact (mul_eq_mul_right_iff).mp (ed.trans (one_mul _).symm) |>.resolve_right h
    · apply matrix_fraction hQ
      apply Matrix.mul_left_injective_of_inv _ _ (Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr h))
      change A * (Q + 1) * (1 - A) = (Q - 1) * (1 - A)
      rw [mul_assoc, he, sub_mul, e, one_mul]
      noncomm_ring
  · intro q h
    let Q := (q : Mat r)
    let A := uncayley Q
    have e : A * (Q + 1) = Q - 1 := uncayley_right Q h
    have he : (1 - A) * (Q + 1) = 2 := by
      rw [sub_mul, e, one_mul]
      rw [← one_add_one_eq_two]
      abel
    have hA : (1 - A).det ≠ 0 := two_mul_inv he
    refine ⟨?_, hA, ?_⟩
    · have hqt : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).1 q.property
      have et : (Q + 1)ᵀ * Aᵀ = (Q - 1)ᵀ := by
        simpa only [transpose_mul] using congrArg Matrix.transpose e
      apply Matrix.mul_right_injective_of_inv _ _ (Matrix.nonsing_inv_mul _
        (isUnit_iff_ne_zero.mpr (show ((Q + 1)ᵀ).det ≠ 0 by rwa [Matrix.det_transpose])))
      apply Matrix.mul_left_injective_of_inv _ _ (Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr h))
      change (Q + 1)ᵀ * Aᵀ * (Q + 1) = (Q + 1)ᵀ * -A * (Q + 1)
      calc
        (Q + 1)ᵀ * Aᵀ * (Q + 1) = (Q - 1)ᵀ * (Q + 1) := by rw [et]
        _ = (Q + 1)ᵀ * -(Q - 1) := by
          simp only [transpose_add, transpose_sub, transpose_one, add_mul, sub_mul,
            mul_add, mul_sub, mul_neg, mul_one, one_mul, hqt]
          abel
        _ = (Q + 1)ᵀ * -A * (Q + 1) := by rw [mul_assoc, neg_mul, e]
    · apply matrix_fraction hA
      apply Matrix.mul_left_injective_of_inv _ _ (Matrix.mul_nonsing_inv _
        (isUnit_iff_ne_zero.mpr h))
      change Q * (1 - A) * (Q + 1) = (1 + A) * (Q + 1)
      rw [mul_assoc, he, add_mul, e, one_mul]
      noncomm_ring

private def planeProjection {r : ℕ} (p : Plane r) : Mat r :=
  Matrix.single p.val.1 p.val.1 1 + Matrix.single p.val.2 p.val.2 1

private theorem plane_products {r : ℕ} (p : Plane r) :
    planeProjection p * planeProjection p = planeProjection p ∧
    planeProjection p * planeGenerator p = planeGenerator p ∧
    planeGenerator p * planeProjection p = planeGenerator p ∧
    planeGenerator p * planeGenerator p = -planeProjection p := by
  have hn := ne_of_lt p.property
  have hm := hn.symm
  unfold planeProjection planeGenerator
  simp [add_mul, mul_add, mul_sub, sub_mul, hn, hm]
  exact ⟨by abel, by abel⟩

private theorem rotation_orthogonal {r : ℕ} (p : Plane r) (t : ℝ) :
    rotate p t ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  let P := planeProjection p
  let J := planeGenerator p
  let u := Real.cos t - 1
  let v := Real.sin t
  have hP : Pᵀ = P := by simp [P, planeProjection, transpose_add, transpose_single]
  have hJ : Jᵀ = -J := generator_skew p
  obtain ⟨hPP, hPJ, hJP, hJJ⟩ := plane_products p
  change P * P = P at hPP
  change P * J = J at hPJ
  change J * P = J at hJP
  change J * J = -P at hJJ
  apply (Matrix.mem_orthogonalGroup_iff _ _).2
  change (1 + u • P + v • J) * (1 + u • P + v • J)ᵀ = 1
  simp only [transpose_add, transpose_smul, transpose_one, hP, hJ,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one,
    mul_neg, smul_neg, hPP, hPJ, hJP, hJJ]
  ext i j
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
  dsimp only [u, v, P, J]
  linear_combination (planeProjection p i j) * Real.sin_sq_add_cos_sq t

private theorem determinant_sign {r : ℕ} {Q : Mat r}
    (h : Q ∈ Matrix.orthogonalGroup (Fin r) ℝ) : Q.det = 1 ∨ Q.det = -1 := by
  have e := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff _ _).1 h)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at e
  exact (mul_eq_zero.mp (show (Q.det - 1) * (Q.det + 1) = 0 by linarith)).imp
    (fun h => by linarith) (fun h => by linarith)

theorem planeRotation : PlaneRotation := by
  intro r p
  have hd : ∀ t, (rotate p t).det ∈ ({1, -1} : Set ℝ) := by
    intro t
    simpa using determinant_sign (rotation_orthogonal p t)
  have hc : Continuous (rotate p) :=
    (continuous_const.add ((Real.continuous_cos.sub continuous_const).smul
      continuous_const)).add (Real.continuous_sin.smul continuous_const)
  refine ⟨fun t => Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨rotation_orthogonal p t, ?_⟩, ?_, ?_⟩
  · calc
      _ = (rotate p 0).det :=
        isPreconnected_univ.constant_of_mapsTo (Set.Finite.isDiscrete (by simp))
          hc.matrix_det.continuousOn (fun t _ => hd t) (mem_univ _) (mem_univ _)
      _ = 1 := by simp [rotate]
  · exact (contDiff_const.add ((Real.contDiff_cos.sub contDiff_const).smul
      contDiff_const)).add (Real.contDiff_sin.smul contDiff_const)
  · change HasDerivAt (fun t => 1 + (Real.cos t - 1) • planeProjection p +
      Real.sin t • planeGenerator p) (planeGenerator p) 0
    have hcos := ((Real.hasDerivAt_cos 0).sub_const 1).smul_const (planeProjection p)
    have hsin := (Real.hasDerivAt_sin 0).smul_const (planeGenerator p)
    have h := (hcos.const_add (1 : Mat r)).add hsin
    rw [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at h
    exact h

private theorem one_rank_ext {A B : Mat 1} (h : A 0 0 = B 0 0) : A = B := by
  ext i j
  simpa [Subsingleton.elim i 0, Subsingleton.elim j 0] using h

theorem lowRanks : LowRanks := by
  classical
  let eval : O 1 → {x : ℝ // x ∈ ({1, -1} : Set ℝ)} :=
    fun Q => ⟨(Q : Mat 1) 0 0, by
      have hd := determinant_sign Q.property
      rw [Matrix.det_fin_one] at hd
      exact hd⟩
  have hinj : Function.Injective eval := fun _ _ h =>
    Subtype.ext (one_rank_ext (congrArg Subtype.val h))
  have hsurj : Function.Surjective eval := by
    rintro ⟨x, hx⟩
    simp only [mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨1, Subtype.ext (by simp [eval])⟩
    · refine ⟨⟨-1, (Matrix.mem_orthogonalGroup_iff _ _).2 (by simp)⟩, ?_⟩
      exact Subtype.ext (by simp [eval])
  let e := Equiv.ofBijective eval ⟨hinj, hsurj⟩
  have : Finite (O 1) := Finite.of_injective eval hinj
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Nat.card_congr e, Nat.card_coe_set_eq]
    exact Set.ncard_pair (by norm_num)
  · refine ⟨fun A B => Subtype.ext (one_rank_ext ?_)⟩
    rw [← Matrix.det_fin_one (A : Mat 1), ← Matrix.det_fin_one (B : Mat 1)]
    exact ((Matrix.mem_specialOrthogonalGroup_iff.mp A.property).2).trans
      ((Matrix.mem_specialOrthogonalGroup_iff.mp B.property).2).symm

section MatrixCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {r : ℕ} {x : E} {f g : E → Mat r}

private theorem smooth_entry (hf : ContDiffAt ℝ ∞ f x) (i j : Fin r) :
    ContDiffAt ℝ ∞ (fun z => f z i j) x :=
  contDiffAt_pi.mp (contDiffAt_pi.mp hf i) j

private theorem smooth_matrix_mul (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    ContDiffAt ℝ ∞ (fun z => f z * g z) x := by
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiffAt.sum fun k _ => (smooth_entry hf i k).mul (smooth_entry hg k j)

private theorem smooth_matrix_transpose (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => (f z)ᵀ) x :=
  contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => smooth_entry hf j i

private theorem smooth_matrix_det (hf : ContDiffAt ℝ ∞ f x) :
    ContDiffAt ℝ ∞ (fun z => (f z).det) x := by
  classical
  simp only [Matrix.det_apply]
  refine ContDiffAt.sum fun σ _ => ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  apply contDiffAt_const.mul
  suffices ∀ s : Finset (Fin r),
      ContDiffAt ℝ ∞ (fun z => ∏ i ∈ s, f z (σ i) i) x from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : E => (1 : ℝ)) x)
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (smooth_entry hf _ _).mul ih

private theorem smooth_matrix_inv (hf : ContDiffAt ℝ ∞ f x) (hn : (f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => (f z)⁻¹) x := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  apply ((smooth_matrix_det hf).inv hn).smul
  refine contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => ?_
  simp only [Matrix.adjugate_apply]
  apply smooth_matrix_det
  refine contDiffAt_pi.mpr fun k => contDiffAt_pi.mpr fun l => ?_
  simp only [Matrix.updateRow_apply]
  split
  · exact contDiffAt_const
  · exact smooth_entry hf k l

private theorem smooth_cayley (hf : ContDiffAt ℝ ∞ f x) (hn : (1 - f x).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => cayley (f z)) x :=
  smooth_matrix_mul (contDiffAt_const.add hf) (smooth_matrix_inv (contDiffAt_const.sub hf) hn)

private theorem smooth_uncayley (hf : ContDiffAt ℝ ∞ f x) (hn : (f x + 1).det ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => uncayley (f z)) x :=
  smooth_matrix_mul (hf.sub contDiffAt_const) (smooth_matrix_inv (hf.add contDiffAt_const) hn)

end MatrixCalculus

private theorem orthogonal_velocity {r : ℕ} {A : Mat r} {c : ℝ → Mat r}
    (hc : c 0 = 1) (hd : HasDerivAt c A 0)
    (he : ∀ᶠ t in nhds (0 : ℝ), c t ∈ Matrix.orthogonalGroup (Fin r) ℝ) :
    Aᵀ = -A := by
  have hh : ∀ i j, HasDerivAt (fun t => c t i j) (A i j) 0 :=
    fun i j => hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hep : (fun t => c t * (c t)ᵀ) =ᶠ[nhds (0 : ℝ)] fun _ => (1 : Mat r) :=
    he.mono fun t ht => (Matrix.mem_orthogonalGroup_iff _ _).mp ht
  have hl : ∀ i j, HasDerivAt (fun t => (c t * (c t)ᵀ) i j) (A i j + A j i) 0 := by
    intro i j
    have h := HasDerivAt.sum (u := Finset.univ) fun k _ => (hh i k).mul (hh j k)
    change HasDerivAt (fun t => ∑ k : Fin r, c t i k * c t j k)
      (A i j + A j i) 0
    rw [hc, Finset.sum_add_distrib] at h
    have h1 : (∑ k : Fin r, A i k * (1 : Mat r) j k) = A i j := by
      change (A * (1 : Mat r)ᵀ) i j = A i j
      rw [transpose_one, Matrix.mul_one]
    have h2 : (∑ k : Fin r, (1 : Mat r) i k * A j k) = A j i := by
      change ((1 : Mat r) * Aᵀ) i j = A j i
      rw [Matrix.one_mul, transpose_apply]
    rw [h1, h2] at h
    simpa only [Finset.sum_fn, Pi.mul_apply] using h
  ext i j
  have hz : HasDerivAt (fun t => (c t * (c t)ᵀ) i j) 0 0 :=
    (hasDerivAt_const 0 ((1 : Mat r) i j)).congr_of_eventuallyEq
      (hep.mono fun t ht => congrFun (congrFun ht i) j)
  have h := (hl i j).unique hz
  change A j i = -A i j
  linarith

/-- The normalization by one half gives a curve with velocity exactly A. -/
private theorem cayley_half_line_deriv {r : ℕ} (A : Mat r) :
    HasDerivAt (fun t : ℝ => cayley ((t / 2) • A)) A 0 := by
  let B (t : ℝ) := (t / 2) • A
  have hBs : ContDiffAt ℝ ∞ B 0 :=
    (contDiffAt_id.div_const 2).smul contDiffAt_const
  have hB0 : B 0 = 0 := by simp [B]
  have hn0 : (1 - B 0).det ≠ 0 := by simp [hB0]
  have hn : ∀ᶠ t in nhds (0 : ℝ), (1 - B t).det ≠ 0 :=
    ((smooth_matrix_det (contDiffAt_const.sub hBs)).continuousAt.eventually_ne hn0)
  let d (t : ℝ) := A * (1 - B t)⁻¹
  have hd : ContDiffAt ℝ ∞ d 0 :=
    smooth_matrix_mul contDiffAt_const (smooth_matrix_inv (contDiffAt_const.sub hBs) hn0)
  have hd0 : d 0 = A := by simp [d, hB0]
  have hder := ((hasDerivAt_id (0 : ℝ)).smul
    (hd.differentiableAt (by norm_num)).hasDerivAt).const_add (1 : Mat r)
  simp only [id_eq, hd0, one_smul, zero_smul, zero_add] at hder
  apply hder.congr_of_eventuallyEq
  filter_upwards [hn] with t ht
  have hBt : t • A = B t + B t := by
    change t • A = (t / 2) • A + (t / 2) • A
    rw [← add_smul]
    congr 1
    ring
  change cayley (B t) = 1 + t • d t
  apply matrix_fraction ht
  simp only [add_mul, one_mul, Matrix.smul_mul, d, mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht), mul_one, hBt]
  abel

private theorem orthogonal_curve {r : ℕ} (A : Mat r) (hA : Aᵀ = -A) :
    ∃ c : ℝ → Mat r, c 0 = 1 ∧ ContDiffAt ℝ ∞ c 0 ∧ HasDerivAt c A 0 ∧
      ∀ᶠ t in nhds (0 : ℝ), c t ∈ Matrix.specialOrthogonalGroup (Fin r) ℝ := by
  let B (t : ℝ) := (t / 2) • A
  have hBs : ContDiffAt ℝ ∞ B 0 :=
    (contDiffAt_id.div_const 2).smul contDiffAt_const
  have hB0 : B 0 = 0 := by simp [B]
  have hn0 : (1 - B 0).det ≠ 0 := by simp [hB0]
  have hn : ∀ᶠ t in nhds (0 : ℝ), (1 - B t).det ≠ 0 :=
    ((smooth_matrix_det (contDiffAt_const.sub hBs)).continuousAt.eventually_ne hn0)
  refine ⟨fun t => cayley (B t), by simp [cayley, hB0], smooth_cayley hBs hn0,
    cayley_half_line_deriv A, ?_⟩
  filter_upwards [hn] with t ht
  exact ((cayleyIdentities r).1 _ (by simp [B, transpose_smul, hA]) ht).1

theorem tangentAlgebra : TangentAlgebra := by
  intro r
  refine ⟨fun A => ⟨?_, ?_⟩, fun A => ⟨orthogonal_curve A, ?_⟩, ?_⟩
  · intro h
    obtain ⟨c, h0, hs, hd, he⟩ := orthogonal_curve A h
    exact ⟨c, h0, hs, hd, he.mono fun _ h => (Matrix.mem_specialOrthogonalGroup_iff.mp h).1⟩
  · rintro ⟨c, h0, _, hd, he⟩
    exact orthogonal_velocity h0 hd he
  · rintro ⟨c, h0, _, hd, he⟩
    exact orthogonal_velocity h0 hd (he.mono fun _ h => (Matrix.mem_specialOrthogonalGroup_iff.mp h).1)
  · intro A B
    have hf (P : Mat r) : fderiv ℝ (fun Q : Mat r => Q * P) 1 =
        (LinearMap.mulRight ℝ P).toContinuousLinearMap :=
      (LinearMap.mulRight ℝ P).toContinuousLinearMap.fderiv
    rw [hf, hf]
    rfl

open SmoothManifolds.ModelData SmoothManifolds.AtlasData

private abbrev Coord (r : ℕ) := Euclidean (dim r)
private abbrev CoordModel (r : ℕ) := ModelSpace (dim r) .euclidean

private def coordPoint {r : ℕ} (x : Coord r) : CoordModel r := ⟨x, mem_univ x⟩

private def reindexCoord (r : ℕ) : Coord r ≃ₗ[ℝ] (Plane r → ℝ) :=
  LinearEquiv.funCongrLeft ℝ ℝ (Fintype.equivFin (Plane r))

private def skewCoordinates (r : ℕ) : Coord r ≃ₗ[ℝ] Skew r :=
  (reindexCoord r).trans (skewEntryEquiv r)

private def skewMatrix (r : ℕ) : Coord r →ₗ[ℝ] Mat r :=
  (LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp (skewCoordinates r).toLinearMap

private def matrixEntries (r : ℕ) : Mat r →ₗ[ℝ] Coord r :=
  (reindexCoord r).symm.toLinearMap.comp
    ({ toFun := fun A p => A p.val.2 p.val.1
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Mat r →ₗ[ℝ] (Plane r → ℝ))

private theorem coordinates_skewMatrix {r : ℕ} (x : Coord r) :
    matrixEntries r (skewMatrix r x) = x := by
  change (skewCoordinates r).symm ((skewCoordinates r) x) = x
  exact (skewCoordinates r).symm_apply_apply x

private theorem skewMatrix_coordinates {r : ℕ} {A : Mat r} (hA : Aᵀ = -A) :
    skewMatrix r (matrixEntries r A) = A := by
  let a : Skew r := ⟨A, (LieAlgebra.Orthogonal.mem_so _ ℝ _).2 hA⟩
  change (↑(skewCoordinates r ((skewCoordinates r).symm a)) : Mat r) = ↑a
  rw [LinearEquiv.apply_symm_apply]

private theorem skewMatrix_skew {r : ℕ} (x : Coord r) :
    (skewMatrix r x)ᵀ = -skewMatrix r x :=
  (LieAlgebra.Orthogonal.mem_so _ ℝ _).1 ((skewCoordinates r) x).property

private def chartParam {r : ℕ} (p : Mat r) (x : Coord r) : Mat r :=
  p * cayley (skewMatrix r x)

private def chartCoord {r : ℕ} (p q : Mat r) : Coord r :=
  matrixEntries r (uncayley (pᵀ * q))

private theorem smooth_chartParam {r : ℕ} (p : Mat r) {x : Coord r}
    (hx : (1 - skewMatrix r x).det ≠ 0) :
    ContDiffAt ℝ ∞ (chartParam p) x :=
  smooth_matrix_mul contDiffAt_const (smooth_cayley
    (skewMatrix r).toContinuousLinearMap.contDiff.contDiffAt hx)

private theorem smooth_chartCoord {r : ℕ} (p : Mat r) {q : Mat r}
    (hq : (pᵀ * q + 1).det ≠ 0) :
    ContDiffAt ℝ ∞ (chartCoord p) q := by
  have h : ContDiffAt ℝ ∞ (fun z => uncayley (pᵀ * z)) q :=
    smooth_uncayley (smooth_matrix_mul contDiffAt_const contDiffAt_id) hq
  exact h.continuousLinearMap_comp (matrixEntries r).toContinuousLinearMap

private theorem det_two_ne_zero (r : ℕ) : (2 : Mat r).det ≠ 0 :=
  two_mul_inv (B := 1) (mul_one _)

section Chart
variable {r : ℕ} {H : Submonoid (Mat r)}

private def chartSource (p : H) : Set H :=
  {q | ((p : Mat r)ᵀ * (q : Mat r) + 1).det ≠ 0}

private def chartTarget (r : ℕ) : Set (CoordModel r) :=
  {x | (1 - skewMatrix r x.val).det ≠ 0}

private theorem open_chartSource (p : H) : IsOpen (chartSource p) :=
  isOpen_ne.preimage (continuous_const.matrix_mul continuous_subtype_val |>.add continuous_const
    |>.matrix_det)

private theorem open_chartTarget (r : ℕ) : IsOpen (chartTarget r) :=
  isOpen_ne.preimage ((continuous_const.sub ((skewMatrix r).toContinuousLinearMap.continuous.comp
    continuous_subtype_val)).matrix_det)

variable (hO : H ≤ Matrix.orthogonalGroup (Fin r) ℝ)
variable (hSO : Matrix.specialOrthogonalGroup (Fin r) ℝ ≤ H)

include hO

private theorem left_orthogonal (p : H) : (p : Mat r)ᵀ * (p : Mat r) = 1 :=
  (Matrix.mem_orthogonalGroup_iff' _ _).1 (hO p.property)

private theorem right_orthogonal (p : H) : (p : Mat r) * (p : Mat r)ᵀ = 1 :=
  (Matrix.mem_orthogonalGroup_iff _ _).1 (hO p.property)

private theorem relative_orthogonal (p q : H) :
    (p : Mat r)ᵀ * (q : Mat r) ∈ Matrix.orthogonalGroup (Fin r) ℝ := by
  apply (Matrix.orthogonalGroup (Fin r) ℝ).mul_mem _ (hO q.property)
  apply (Matrix.mem_orthogonalGroup_iff _ _).2
  rw [transpose_transpose, left_orthogonal hO p]

private def ambientToChart (p : H) (q : H) : CoordModel r :=
  coordPoint (chartCoord p.val q.val)

private theorem chart_forward (p q : H) (hq : q ∈ chartSource p) :
    (skewMatrix r (ambientToChart p q).val = uncayley (p.valᵀ * q.val)) ∧
    ambientToChart p q ∈ chartTarget r ∧
    chartParam p.val (ambientToChart p q).val = q.val := by
  let Q : O r := ⟨p.valᵀ * q.val, relative_orthogonal hO p q⟩
  obtain ⟨hs, hd, he⟩ := (cayleyIdentities r).2 Q hq
  have hx : skewMatrix r (ambientToChart p q).val = uncayley (p.valᵀ * q.val) :=
    skewMatrix_coordinates hs
  refine ⟨hx, ?_, ?_⟩
  · change (1 - skewMatrix r (ambientToChart p q).val).det ≠ 0
    rw [hx]
    exact hd
  · change p.val * cayley (skewMatrix r (ambientToChart p q).val) = q.val
    rw [hx, he, ← mul_assoc, right_orthogonal hO p, one_mul]

include hSO

private theorem chart_backward (p : H) (x : CoordModel r) (hx : x ∈ chartTarget r) :
    chartParam p.val x.val ∈ H ∧
    (p.valᵀ * chartParam p.val x.val + 1).det ≠ 0 ∧
    chartCoord p.val (chartParam p.val x.val) = x.val := by
  obtain ⟨hs, hd, he⟩ := (cayleyIdentities r).1 _
    (skewMatrix_skew x.val) (show (1 - skewMatrix r x.val).det ≠ 0 from hx)
  have hq : p.valᵀ * chartParam p.val x.val = cayley (skewMatrix r x.val) := by
    rw [chartParam, ← mul_assoc, left_orthogonal hO p, one_mul]
  refine ⟨H.mul_mem p.property (hSO hs), ?_, ?_⟩
  · rwa [hq]
  · rw [chartCoord, hq, he, coordinates_skewMatrix]

private def chartToAmbient (p : H) (x : CoordModel r) : H := by
  classical
  exact if hx : x ∈ chartTarget r then ⟨chartParam p.val x.val, (chart_backward hO hSO p x hx).1⟩
    else p

private theorem chartToAmbient_val (p : H) {x : CoordModel r} (hx : x ∈ chartTarget r) :
    (chartToAmbient hO hSO p x).val = chartParam p.val x.val := by
  rw [chartToAmbient, dite_eq_left hx]

private def cayleyChart (p : H) : ModelChart (dim r) .euclidean H where
  toFun := ambientToChart p
  invFun := chartToAmbient hO hSO p
  source := chartSource p
  target := chartTarget r
  map_source' q hq := (chart_forward hO p q hq).2.1
  map_target' x hx := by
    change (p.valᵀ * (chartToAmbient hO hSO p x).val + 1).det ≠ 0
    rw [chartToAmbient_val hO hSO p hx]
    exact (chart_backward hO hSO p x hx).2.1
  left_inv' q hq := Subtype.ext
    ((chartToAmbient_val hO hSO p (chart_forward hO p q hq).2.1).trans
      (chart_forward hO p q hq).2.2)
  right_inv' x hx := by
    apply Subtype.ext
    change chartCoord p.val (chartToAmbient hO hSO p x).val = x.val
    rw [chartToAmbient_val hO hSO p hx]
    exact (chart_backward hO hSO p x hx).2.2
  open_source := open_chartSource p
  open_target := open_chartTarget r
  continuousOn_toFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    intro q hq
    have h : ContinuousAt (fun q : H => chartCoord p.val q.val) q :=
      (smooth_chartCoord p.val hq).continuousAt.comp continuous_subtype_val.continuousAt
    exact h.continuousWithinAt
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    apply ContinuousOn.congr _ (fun _ hx => chartToAmbient_val hO hSO p hx)
    intro x hx
    have h : ContinuousAt (fun x : CoordModel r => chartParam p.val x.val) x :=
      (smooth_chartParam p.val hx).continuousAt.comp continuous_subtype_val.continuousAt
    exact h.continuousWithinAt

private theorem cayley_center (p : H) : p ∈ (cayleyChart hO hSO p).source := by
  change (p.valᵀ * p.val + 1).det ≠ 0
  rw [left_orthogonal hO p, one_add_one_eq_two]
  exact det_two_ne_zero r

private theorem eventually_chartParam (p : H) {x : CoordModel r}
    (hx : x ∈ (cayleyChart hO hSO p).target) :
    (fun y => ((cayleyChart hO hSO p).symm (coordPoint y)).val) =ᶠ[nhds x.val]
      chartParam p.val := by
  have hc : Continuous (coordPoint (r := r)) := continuous_id.subtype_mk _
  have hmem : ∀ᶠ y in nhds x.val, coordPoint y ∈ chartTarget r :=
    hc.continuousAt.eventually ((open_chartTarget r).mem_nhds hx)
  exact hmem.mono fun _ hy => chartToAmbient_val hO hSO p hy

private theorem cayley_transition_smooth (p q : H) {x : CoordModel r}
    (hx : x ∈ (cayleyChart hO hSO p).target)
    (hq : (cayleyChart hO hSO p).symm x ∈ (cayleyChart hO hSO q).source) :
    ContDiffAt ℝ ∞ (fun z : Coord r =>
      (cayleyChart hO hSO q ((cayleyChart hO hSO p).symm (coordPoint z))).val) x.val := by
  change ContDiffAt ℝ ∞ (fun z : Coord r =>
    chartCoord q.val (((cayleyChart hO hSO p).symm (coordPoint z)).val)) x.val
  have hparam := (smooth_chartParam p.val hx).congr_of_eventuallyEq
    (eventually_chartParam hO hSO p hx)
  have houter : ContDiffAt ℝ ∞ (chartCoord q.val)
      (((cayleyChart hO hSO p).symm (coordPoint x.val)).val) :=
    smooth_chartCoord q.val hq
  exact houter.fun_comp x.val hparam

private theorem cayley_compatible (p q : H) :
    ContDiffCompatible ⊤ (cayleyChart hO hSO p) (cayleyChart hO hSO q) := by
  have hh (p q : H) :
      ContDiffOnModel ⊤ ((cayleyChart hO hSO p).symm.trans (cayleyChart hO hSO q))
        ((cayleyChart hO hSO p).symm.trans (cayleyChart hO hSO q)).source := by
    intro x hx
    let c := cayleyChart hO hSO p
    let d := cayleyChart hO hSO q
    have hm (y : CoordModel r) (hy : y ∈ (c.symm.trans d).source) :
        y ∈ c.target ∧ c.symm y ∈ d.source := by
      simpa only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
        mem_inter_iff, mem_preimage] using hy
    let U := coordPoint ⁻¹' (c.symm.trans d).source
    have hc : Continuous (coordPoint (r := r)) := continuous_id.subtype_mk _
    refine ⟨U, (c.symm.trans d).open_source.preimage hc, hx,
      fun z => (d (c.symm (coordPoint z))).val, ?_, fun y _ _ => rfl⟩
    intro y hy
    exact (cayley_transition_smooth hO hSO p q (hm _ hy).1 (hm _ hy).2).contDiffWithinAt
  exact ⟨hh p q, hh q p⟩

private theorem smooth_chart_inverse (p : H) {x : CoordModel r}
    (hx : x ∈ (cayleyChart hO hSO p).target) :
    ContDiffAt ℝ ∞ (fun z : Coord r => ((cayleyChart hO hSO p).symm (coordPoint z)).val) x.val :=
  (smooth_chartParam p.val hx).congr_of_eventuallyEq (eventually_chartParam hO hSO p hx)

omit hO hSO in
private theorem smooth_matrix_mulVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Mat r} {v : E → (Fin r → ℝ)}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => f z *ᵥ v z) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ ∞ (fun z => ∑ j, f z i j * v z j) x
  exact ContDiffAt.sum fun j _ => (smooth_entry hf i j).mul (contDiffAt_pi.mp hv j)

omit hO hSO in
private theorem smooth_matrix_vecMul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : E} {f : E → Mat r} {v : E → (Fin r → ℝ)}
    (hf : ContDiffAt ℝ ∞ f x) (hv : ContDiffAt ℝ ∞ v x) :
    ContDiffAt ℝ ∞ (fun z => v z ᵥ* f z) x := by
  refine contDiffAt_pi.mpr fun i => ?_
  change ContDiffAt ℝ ∞ (fun z => ∑ j, v z j * f z j i) x
  exact ContDiffAt.sum fun j _ => (contDiffAt_pi.mp hv j).mul (smooth_entry hf j i)

omit hO hSO in
private theorem chartParam_entry_fderiv {r : ℕ} (v : Coord r) (i j : Fin r) :
    fderiv ℝ (fun x => chartParam (1 : Mat r) x i j) 0 v =
      ((2 : ℝ) • skewMatrix r v) i j := by
  let F := fun x => chartParam (1 : Mat r) x i j
  have hs : ContDiffAt ℝ ∞ F 0 :=
    smooth_entry (smooth_chartParam 1 (x := 0) (by simp)) i j
  have hd := cayley_half_line_deriv ((2 : ℝ) • skewMatrix r v)
  have hline (t : ℝ) : chartParam (1 : Mat r) (t • v) =
      cayley ((t / 2) • ((2 : ℝ) • skewMatrix r v)) := by
    rw [chartParam, one_mul, map_smul, smul_smul]
    congr 2
    ring
  have hentry : HasDerivAt (fun t : ℝ => F (t • v)) (((2 : ℝ) • skewMatrix r v) i j) 0 := by
    simpa only [F, hline] using hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
  have hcomp := (hs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const v) (by simp)
  exact (by simpa only [id_eq, one_smul] using hcomp.unique hentry)

open SmoothManifolds.TangentData Filter

/-- In Cayley coordinates the differential of inclusion at the identity is
twice the skew coordinate map. -/
private def chartTangent (S : SmoothManifold (dim r) .euclidean H)
    (he : cayleyChart hO hSO (1 : H) ∈ S.smoothStructure.val) :
    TangentSpace S (1 : H) ≃ₗ[ℝ] Skew r :=
  ((SmoothManifolds.coordinateDerivationEquiv S 1 _ he
    (cayley_center hO hSO 1)).trans (skewCoordinates r)).trans
      (LinearEquiv.smulOfNeZero ℝ (Skew r) (2 : ℝ) (by norm_num))

private theorem chartTangent_entries (S : SmoothManifold (dim r) .euclidean H)
    (he : cayleyChart hO hSO (1 : H) ∈ S.smoothStructure.val) (i j : Fin r) :
    ∃ g : SmoothGerm S (1 : H),
      g.val = Germ.ofFun (fun q : H => q.val i j) ∧
        ∀ v : TangentSpace S (1 : H), (chartTangent hO hSO S he v : Mat r) i j = v.val g := by
  classical
  have hone : (1 : H).val = 1 := rfl
  let e := cayleyChart hO hSO (1 : H)
  have hp : (1 : H) ∈ e.source := cayley_center hO hSO 1
  have hzero : (e 1).val = 0 := by
    change chartCoord (1 : H).val (1 : H).val = 0
    rw [hone]
    simp [chartCoord, uncayley]
  let F := fun x : Coord r => chartParam (1 : Mat r) x i j
  let U := {x : Coord r | (1 - skewMatrix r x).det ≠ 0}
  have hU : IsOpen U := isOpen_ne.preimage
    ((continuous_const.sub (skewMatrix r).toContinuousLinearMap.continuous).matrix_det)
  have h0 : (e 1).val ∈ U := by
    rw [hzero]
    simp [U]
  have hs : ContDiffOn ℝ (⊤ : ℕ∞) F U := by
    intro x hx
    exact (smooth_entry (smooth_chartParam 1 hx) i j).contDiffWithinAt
  let g := SmoothManifolds.germOfChart S (1 : H) e he hp F ⟨U, hU, h0, hs⟩
  refine ⟨g, Germ.coe_eq.mpr ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hp] with q hq
    change chartParam (1 : Mat r) (ambientToChart (1 : H) q).val i j = q.val i j
    have hq' := (chart_forward hO (1 : H) q hq).2.2
    rw [hone] at hq'
    exact congrFun (congrFun hq' i) j
  · intro v
    rw [SmoothManifolds.derivation_coordinate_formula S 1 e he hp v g F
      ⟨⟨U, hU, h0, hs⟩, rfl⟩, hzero]
    let w : Coord r := SmoothManifolds.coordinateDerivationEquiv S 1 e he hp v
    change ((2 : ℝ) • skewMatrix r w) i j =
      ∑ k, w k * fderiv ℝ F 0 (Pi.single k 1)
    rw [← chartParam_entry_fderiv w i j]
    have hw : (∑ k : Fin (dim r), w k • Pi.single k (1 : ℝ)) = w := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    conv_lhs => rw [← hw]
    simp only [F, map_sum, map_smul, smul_eq_mul]

variable [Group H]
variable (hmul : ∀ p q : H, (p * q).val = p.val * q.val)
variable (hinv : ∀ p : H, p⁻¹.val = p.valᵀ)

include hmul hinv

private def groupAtlas : CayleyGroupAtlas r H := by
  letI : SecondCountableTopology (Mat r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → ℝ))
  let c := cayleyChart hO hSO
  have cover : IsAtlas (range c) := fun p => ⟨c p, mem_range_self p, cayley_center hO hSO p⟩
  have hc : IsContDiffAtlas ⊤ (range c) :=
    ⟨cover, by rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩; exact cayley_compatible hO hSO p q⟩
  let S : SmoothManifold (dim r) .euclidean H :=
    { topologicalManifold := ⟨inferInstance, (Topology.IsInducing.subtypeVal (t := (H : Set (Mat r)))).secondCountableTopology,
        range c, cover⟩
      smoothStructure := ⟨maximalExtension ⊤ (range c), SmoothManifolds.maximalExtension_isMaximal hc⟩ }
  have he : c 1 ∈ S.smoothStructure.val :=
    SmoothManifolds.subset_maximalExtension hc (mem_range_self 1)
  refine
    { manifold := S
      chart := c
      skewCoordinates := skewCoordinates r
      atlas_eq := rfl
      maximal_eq := rfl
      center := cayley_center hO hSO
      source_eq := fun _ => rfl
      coord := fun p q hq => (chart_forward hO p q hq).1
      param := fun p _ hx => chartToAmbient_val hO hSO p hx
      inclusion_smooth := fun p _ hx => smooth_chart_inverse hO hSO p hx
      mul_continuous := ?_
      inv_continuous := ?_
      mul_smooth := ?_
      inv_smooth := ?_
      mulVec_smooth := ?_
      vecMul_smooth := ?_
      tangent := chartTangent hO hSO S he
      tangent_entries := chartTangent_entries hO hSO S he }
  · apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def, hmul]
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  · apply Topology.IsInducing.subtypeVal.continuous_iff.mpr
    simp only [Function.comp_def, hinv]
    exact continuous_subtype_val.matrix_transpose
  · intro p q s x y hx hy hs
    change ContDiffAt ℝ ∞
      (fun z : Coord r × Coord r =>
        chartCoord s.val (((c p).symm (coordPoint z.1)) * ((c q).symm (coordPoint z.2))).val)
      (x.val, y.val)
    let f (z : Coord r × Coord r) : Mat r :=
      (((c p).symm (coordPoint z.1)) * ((c q).symm (coordPoint z.2))).val
    have hp := (smooth_chart_inverse hO hSO p hx).fun_comp (x.val, y.val) contDiffAt_fst
    have hq := (smooth_chart_inverse hO hSO q hy).fun_comp (x.val, y.val) contDiffAt_snd
    have h : ContDiffAt ℝ ∞ f (x.val, y.val) := by
      simpa only [f, hmul] using smooth_matrix_mul hp hq
    have houter : ContDiffAt ℝ ∞ (chartCoord s.val) (f (x.val, y.val)) :=
      smooth_chartCoord s.val hs
    exact houter.fun_comp (x.val, y.val) h
  · intro p q x hx hq
    change ContDiffAt ℝ ∞
      (fun z : Coord r => chartCoord q.val (((c p).symm (coordPoint z))⁻¹).val) x.val
    have h := smooth_matrix_transpose (smooth_chart_inverse hO hSO p hx)
    simp only [← hinv] at h
    have houter : ContDiffAt ℝ ∞ (chartCoord q.val) (((c p).symm x)⁻¹).val :=
      smooth_chartCoord q.val hq
    exact houter.fun_comp x.val h
  · intro p x hx v
    have hp := (smooth_chart_inverse hO hSO p hx).fun_comp (x.val, v) contDiffAt_fst
    exact smooth_matrix_mulVec hp contDiffAt_snd
  · intro p x hx v
    have hp := (smooth_chart_inverse hO hSO p hx).fun_comp (v, x.val) contDiffAt_snd
    exact smooth_matrix_vecMul hp contDiffAt_fst

end Chart

/-- The orthogonal group with its translated Cayley charts. -/
def orthogonalAtlas (r : ℕ) : CayleyGroupAtlas r (Matrix.orthogonalGroup (Fin r) ℝ) :=
  groupAtlas le_rfl Matrix.specialUnitaryGroup_le_unitaryGroup
    (fun _ _ => rfl) (fun _ => rfl)

/-- The special orthogonal group with its translated Cayley charts. -/
def specialOrthogonalAtlas (r : ℕ) :
    CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ) :=
  groupAtlas Matrix.specialUnitaryGroup_le_unitaryGroup le_rfl
    (fun _ _ => rfl) (fun _ => rfl)

theorem smoothGroups : SmoothGroups :=
  fun r => ⟨⟨orthogonalAtlas r⟩, ⟨specialOrthogonalAtlas r⟩⟩

end

end Geo0702.OrthogonalGroup
