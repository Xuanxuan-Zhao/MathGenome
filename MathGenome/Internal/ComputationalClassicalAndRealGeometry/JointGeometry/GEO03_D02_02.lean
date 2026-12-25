import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_02
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_01
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_Quadrics
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Matrix

namespace JointGeometry.Quadrics

open private JointGeometry.Projective.normalized_frame_basis from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C02_04

variable {F : Type*} [Field F]

private abbrev Vec (F : Type*) := Fin 3 → F
private abbrev coordinateVector (i : Fin 3) : Vec F := Pi.single i 1

private def normalizedRepresentatives (x : Vec F) : Fin 5 → Vec F :=
  ![coordinateVector 0, coordinateVector 1, coordinateVector 2, 1, x]

private theorem normalized_coordinates
    (p : Fin 5 → Projectivization F (Vec F))
    (hp : ∀ i : Fin 3 ↪ Fin 5, ∀ L : Submodule F (Vec F),
      Projective.IsLine L → ¬ ∀ j, p (i j) ∈ Projective.pointSet L) :
    ∃ (e : Vec F ≃ₗ[F] Vec F) (x : Vec F),
      (∀ i, x i ≠ 0) ∧ Function.Injective x ∧
      ∃ (v : Fin 5 → Vec F) (hv : ∀ i, v i ≠ 0),
        (∀ i, Projectivization.mk F (v i) (hv i) = p i) ∧
        ∀ i, e (v i) = normalizedRepresentatives x i := by
  classical
  have rank_three : Module.finrank F (Vec F) = 3 := by simp
  have line_ker (ℓ : Vec F →ₗ[F] F) (hℓ : ℓ ≠ 0) : Projective.IsLine ℓ.ker := by
    have hd := ℓ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (LinearMap.surjective hℓ),
      finrank_top, Module.finrank_self, rank_three] at hd
    change Module.finrank F ℓ.ker = 2
    omega
  have independent (i : Fin 3 ↪ Fin 5) : Projectivization.Independent (p ∘ i) := by
    rw [Projectivization.independent_iff]
    let u := Projectivization.rep ∘ p ∘ i
    have hspan : Submodule.span F (Set.range u) = ⊤ := by
      by_contra h
      obtain ⟨ℓ, hℓ, hle⟩ := (Submodule.span F (Set.range u)).exists_le_ker_of_lt_top
        (lt_top_iff_ne_top.mpr h)
      apply hp i ℓ.ker (line_ker ℓ hℓ)
      intro j
      rw [← (p (i j)).mk_rep, Projective.mem_pointSet_mk]
      exact hle (Submodule.subset_span (Set.mem_range_self j))
    exact (linearIndependent_iff_card_eq_finrank_span).mpr
      (by
        change Fintype.card (Fin 3) = Module.finrank F (Submodule.span F (Set.range u))
        rw [hspan, finrank_top, rank_three, Fintype.card_fin])
  let q : Fin 4 → Projectivization F (Vec F) := p ∘ Fin.castSucc
  have hq : Projective.IsFrame (n := 2) q :=
    ⟨by decide, rank_three, fun i => independent (i.trans Fin.castSuccEmb)⟩
  obtain ⟨b, hs, hb, hl⟩ := JointGeometry.Projective.normalized_frame_basis hq
  let e := b.equivFun
  let x := e (p 4).rep
  let v : Fin 5 → Vec F := ![b 0, b 1, b 2, ∑ i, b i, (p 4).rep]
  have hv : ∀ i, v i ≠ 0 := by
    intro i
    fin_cases i
    exacts [b.ne_zero 0, b.ne_zero 1, b.ne_zero 2, hs, (p 4).rep_nonzero]
  have hm (i) : Projectivization.mk F (v i) (hv i) = p i := by
    fin_cases i
    exacts [hb 0, hb 1, hb 2, hl, (p 4).mk_rep]
  have he (i) : e (b i) = coordinateVector i := by
    ext j
    simp [e, Module.Basis.equivFun_self, Pi.single_apply, eq_comm]
  have hsum : e (∑ i, b i) = 1 := by
    ext j
    simp [map_sum, he, Pi.single_apply]
  have hw (i) : e (v i) = normalizedRepresentatives x i := by
    fin_cases i
    exacts [he 0, he 1, he 2, hsum, rfl]
  have annihilator (i : Fin 3 ↪ Fin 5) (ℓ : Vec F →ₗ[F] F) (hℓ : ℓ ≠ 0) :
      ¬ ∀ j, ℓ (normalizedRepresentatives x (i j)) = 0 := by
    let m := ℓ.comp e.toLinearMap
    have hm₀ : m ≠ 0 := by
      intro hm₀
      apply hℓ
      apply LinearMap.ext
      intro y
      obtain ⟨z, rfl⟩ := e.surjective y
      exact LinearMap.congr_fun hm₀ z
    intro h
    apply hp i m.ker (line_ker m hm₀)
    intro j
    rw [← hm (i j), Projective.mem_pointSet_mk, LinearMap.mem_ker]
    change ℓ (e (v (i j))) = 0
    rw [hw]
    exact h j
  let coord : Fin 3 → (Vec F →ₗ[F] F) := fun j => LinearMap.proj j
  have hc (j : Fin 3) : coord j ≠ 0 := by
    intro h
    have h' := LinearMap.congr_fun h (coordinateVector j)
    simp [coord, coordinateVector] at h'
  have hd (j k : Fin 3) (hjk : j ≠ k) : coord j - coord k ≠ 0 := by
    intro h
    have h' := LinearMap.congr_fun h (coordinateVector j)
    simp [coord, coordinateVector, Ne.symm hjk] at h'
  have h0 : x 0 ≠ 0 := by
    intro hz
    apply annihilator ⟨![1, 2, 4], by decide⟩ (coord 0) (hc 0)
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  have h1 : x 1 ≠ 0 := by
    intro hz
    apply annihilator ⟨![0, 2, 4], by decide⟩ (coord 1) (hc 1)
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  have h2 : x 2 ≠ 0 := by
    intro hz
    apply annihilator ⟨![0, 1, 4], by decide⟩ (coord 2) (hc 2)
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  have h01 : x 0 ≠ x 1 := by
    intro hz
    apply annihilator ⟨![2, 3, 4], by decide⟩ _ (hd 0 1 (by decide))
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  have h02 : x 0 ≠ x 2 := by
    intro hz
    apply annihilator ⟨![1, 3, 4], by decide⟩ _ (hd 0 2 (by decide))
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  have h12 : x 1 ≠ x 2 := by
    intro hz
    apply annihilator ⟨![0, 3, 4], by decide⟩ _ (hd 1 2 (by decide))
    intro j
    fin_cases j <;> simp [coord, normalizedRepresentatives, coordinateVector, hz]
  refine ⟨e, x, ?_, ?_, v, hv, hm, hw⟩
  · intro j
    fin_cases j
    exacts [h0, h1, h2]
  · intro j k h
    fin_cases j <;> fin_cases k
    all_goals first | rfl | exact False.elim (h01 h) | exact False.elim (h01 h.symm) |
      exact False.elim (h02 h) | exact False.elim (h02 h.symm) |
      exact False.elim (h12 h) | exact False.elim (h12 h.symm)

private def offDiagonal (a b c : F) : HomogeneousQuadric F (Fin 3) :=
  ⟨!![0, c, b; c, 0, a; b, a, 0], by
    show (!![0, c, b; c, 0, a; b, a, 0] : Matrix (Fin 3) (Fin 3) F).IsSymm
    apply Matrix.IsSymm.ext
    intro i j
    fin_cases i <;> fin_cases j <;> rfl⟩

private theorem offDiagonal_eval (a b c : F) (x : Vec F) :
    homogeneousEval (offDiagonal a b c) x =
      2 * (a * (x 1 * x 2) + b * (x 2 * x 0) + c * (x 0 * x 1)) := by
  simp [QuadricsSpec.homogeneousEval, QuadricsSpec.pairing, offDiagonal,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring

private theorem offDiagonal_of_vanishes (H : HomogeneousQuadric F (Fin 3))
    (h : ∀ i, homogeneousEval H (coordinateVector i) = 0) :
    H = offDiagonal (H.val 1 2) (H.val 0 2) (H.val 0 1) := by
  have hd (i) : H.val i i = 0 := by
    simpa [QuadricsSpec.homogeneousEval, QuadricsSpec.pairing, coordinateVector] using h i
  have hs (i j) : H.val j i = H.val i j := H.property.apply i j
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first
  | exact hd _
  | rfl
  | exact hs _ _

private theorem offDiagonal_isUnit (a b c : F) (h2 : (2 : F) ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    IsNonsingular (offDiagonal a b c) := by
  have hdet : (offDiagonal a b c).val.det = 2 * a * b * c := by
    rw [Matrix.det_fin_three]
    simp [offDiagonal]
    ring
  change IsUnit (offDiagonal a b c).val
  rw [Matrix.isUnit_iff_isUnit_det, hdet, isUnit_iff_ne_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h2 ha) hb) hc

private theorem normalized_conic (h2 : (2 : F) ≠ 0) (x : Vec F)
    (hx : ∀ i, x i ≠ 0) (hi : Function.Injective x) :
    ∃ H : HomogeneousQuadric F (Fin 3), IsNonsingular H ∧
      (∀ i, homogeneousEval H (normalizedRepresentatives x i) = 0) ∧
      ∀ G : HomogeneousQuadric F (Fin 3),
        (∀ i, homogeneousEval G (normalizedRepresentatives x i) = 0) → ∃ k : F, G = k • H := by
  let u := x 1 * x 2
  let v := x 2 * x 0
  let w := x 0 * x 1
  let a := v - w
  let b := w - u
  let c := u - v
  have ha : a ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' : x 0 * x 2 = x 0 * x 1 := (mul_comm _ _).trans h
    exact (by decide : (2 : Fin 3) ≠ 1) (hi (mul_left_cancel₀ (hx 0) h'))
  have hb : b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' : x 1 * x 0 = x 1 * x 2 := (mul_comm _ _).trans h
    exact (by decide : (0 : Fin 3) ≠ 2) (hi (mul_left_cancel₀ (hx 1) h'))
  have hc : c ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have h' : x 2 * x 1 = x 2 * x 0 := (mul_comm _ _).trans h
    exact (by decide : (1 : Fin 3) ≠ 0) (hi (mul_left_cancel₀ (hx 2) h'))
  refine ⟨offDiagonal a b c, offDiagonal_isUnit _ _ _ h2 ha hb hc, ?_, ?_⟩
  · intro i
    rw [offDiagonal_eval]
    apply mul_eq_zero.mpr
    right
    fin_cases i <;> simp [normalizedRepresentatives, coordinateVector, a, b, c, u, v, w]
    ring
  · intro G hG
    let A := G.val 1 2
    let B := G.val 0 2
    let C := G.val 0 1
    have hform : G = offDiagonal A B C := by
      apply offDiagonal_of_vanishes
      intro i
      fin_cases i
      exacts [hG 0, hG 1, hG 2]
    have hsum : A + B + C = 0 := by
      have h := hG 3
      rw [hform, offDiagonal_eval] at h
      have hz := (mul_eq_zero.mp h).resolve_left h2
      simpa [normalizedRepresentatives] using hz
    have hweighted : A * u + B * v + C * w = 0 := by
      have h := hG 4
      rw [hform, offDiagonal_eval] at h
      exact (mul_eq_zero.mp h).resolve_left h2
    let k := A / a
    have hA : k * a = A := div_mul_cancel₀ _ ha
    have hB : k * b = B := by
      have hab : a * B = A * b := by
        dsimp only [a, b]
        linear_combination hweighted - w * hsum
      apply mul_left_cancel₀ ha
      rw [hab, ← hA]
      ring
    have hC : k * c = C := by
      have hs : a + b + c = 0 := by dsimp only [a, b, c]; ring
      linear_combination k * hs - hsum - (hA + hB)
    refine ⟨k, ?_⟩
    rw [hform, ← hA, ← hB, ← hC]
    -- Scalar multiplication acts entrywise.
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [offDiagonal, smul_eq_mul]

/-- Substitution by an invertible linear map acts on symmetric matrices by congruence. -/
private noncomputable def pullback (e : Vec F ≃ₗ[F] Vec F)
    (H : HomogeneousQuadric F (Fin 3)) : HomogeneousQuadric F (Fin 3) := by
  let S := LinearMap.toMatrix' e.toLinearMap
  let M := H.val
  have hm : Mᵀ = M := H.property
  refine ⟨Sᵀ * M * S, ?_⟩
  show (Sᵀ * M * S)ᵀ = Sᵀ * M * S
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hm, Matrix.transpose_transpose, Matrix.mul_assoc]

private theorem pullback_eval (e : Vec F ≃ₗ[F] Vec F)
    (H : HomogeneousQuadric F (Fin 3)) (z : Vec F) :
    homogeneousEval (pullback e H) z = homogeneousEval H (e z) := by
  let S := LinearMap.toMatrix' e.toLinearMap
  change z ⬝ᵥ ((Sᵀ * H.val * S) *ᵥ z) = (e z) ⬝ᵥ (H.val *ᵥ e z)
  simp only [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [S, LinearMap.toMatrix'_mulVec, LinearEquiv.coe_coe]

private theorem pullback_nonsingular (e : Vec F ≃ₗ[F] Vec F)
    (H : HomogeneousQuadric F (Fin 3)) (hH : IsNonsingular H) :
    IsNonsingular (pullback e H) := by
  let S := LinearMap.toMatrix' e.toLinearMap
  have hS : IsUnit S := by
    apply Matrix.mulVec_surjective_iff_isUnit.mp
    intro z
    refine ⟨e.symm z, ?_⟩
    simp [S, LinearMap.toMatrix'_mulVec]
  change IsUnit (Sᵀ * H.val * S)
  exact (((Matrix.isUnit_transpose S).mpr hS).mul hH).mul hS

/-- The five points in general position determine one nonsingular conic equation
up to multiplication by a nonzero scalar. -/
theorem fivePointConic (h2 : (2 : F) ≠ 0)
    (p : Fin 5 → Projectivization F (Fin 3 → F))
    (hp : ∀ i : Fin 3 ↪ Fin 5, ∀ L : Submodule F (Fin 3 → F),
      Projective.IsLine L → ¬ ∀ j, p (i j) ∈ Projective.pointSet L) :
    ∃ E : ProjectiveEquation F (Fin 3),
      IsNonsingular E.rep ∧ (∀ i, p i ∈ projectiveLocus E) ∧
      ∀ E' : ProjectiveEquation F (Fin 3),
        (∀ i, p i ∈ projectiveLocus E') → E' = E := by
  obtain ⟨e, x, hx, hi, v, hv, hvp, hev⟩ := normalized_coordinates p hp
  obtain ⟨H, hH, hvan, huniq⟩ := normalized_conic h2 x hx hi
  let M := pullback e H
  have hm : IsNonsingular M := pullback_nonsingular e H hH
  have hm₀ : M ≠ 0 := by
    intro hz
    change IsUnit M.val at hm
    rw [hz] at hm
    exact not_isUnit_zero hm
  let E : ProjectiveEquation F (Fin 3) := Projectivization.mk F M hm₀
  refine ⟨E, ?_, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F E.rep M E.rep_nonzero hm₀).mp E.mk_rep
    rw [← ha]
    exact hm.smul a
  · intro i
    change p i ∈ projectiveLocus (Projectivization.mk F M hm₀)
    rw [projectiveLocus_mk, ← hvp i, mem_zeroLocus_mk, pullback_eval, hev]
    exact hvan i
  · intro E' hE'
    let G := E'.rep
    have hG (i) : homogeneousEval G (v i) = 0 := by
      apply (mem_zeroLocus_mk G (v i) (hv i)).mp
      rw [hvp i]
      exact hE' i
    obtain ⟨k, hk⟩ := huniq (pullback e.symm G) (fun i => by
      rw [pullback_eval, ← hev i, LinearEquiv.symm_apply_apply]
      exact hG i)
    have hGM : G = k • M := by
      apply homogeneousEval_injective h2
      funext z
      rw [smul_homogeneousEval, pullback_eval]
      have hz := congrArg (fun N => homogeneousEval N (e z)) hk
      rwa [pullback_eval, LinearEquiv.symm_apply_apply, smul_homogeneousEval] at hz
    rw [← E'.mk_rep]
    exact (Projectivization.mk_eq_mk_iff' F G M E'.rep_nonzero hm₀).mpr ⟨k, hGM.symm⟩

end JointGeometry.Quadrics
