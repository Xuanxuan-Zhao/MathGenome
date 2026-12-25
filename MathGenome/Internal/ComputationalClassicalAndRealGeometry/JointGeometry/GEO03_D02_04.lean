import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_D02_04
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_C03_05
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO03_D02_03
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.Dual

namespace JointGeometry.Brianchon

open Matrix Projective Quadrics BrianchonSpec
open PascalSixPointSpec (oppositeMeets)

variable {F : Type*} [Field F]

private abbrev Vec (F : Type*) := Fin 3 → F
private abbrev PlaneSubspace (F : Type*) [Field F] := Submodule F (Vec F)
private abbrev Point (F : Type*) [Field F] := Projectivization F (Vec F)
private abbrev dotForm (F : Type*) [Field F] : LinearMap.BilinForm F (Vec F) :=
  dotProductBilin F F

/-- Annihilation in dual coordinates, via the dot-product pairing. -/
private abbrev annihilate (U : PlaneSubspace F) : PlaneSubspace F :=
  (dotForm F).orthogonal U

private theorem dotForm_nondegenerate : (dotForm F).Nondegenerate := by
  have hleft : ∀ x : Vec F, (∀ y : Vec F, x ⬝ᵥ y = 0) → x = 0 := by
    intro x hx
    apply (dotProductEquiv F (Fin 3)).injective
    apply LinearMap.ext
    intro y
    rw [map_zero, LinearMap.zero_apply]
    exact hx y
  exact ⟨hleft, fun x hx => hleft x fun y => (dotProduct_comm x y).trans (hx y)⟩

private theorem annihilate_twice (U : PlaneSubspace F) : annihilate (annihilate U) = U :=
  LinearMap.BilinForm.orthogonal_orthogonal dotForm_nondegenerate
    (fun x y h => (dotProduct_comm y x).trans h) U

private theorem finrank_annihilate (U : PlaneSubspace F) :
    Module.finrank F (annihilate U) = 3 - Module.finrank F U := by
  rw [LinearMap.BilinForm.finrank_orthogonal dotForm_nondegenerate]
  simp [Vec]

private theorem annihilate_le_iff (U W : PlaneSubspace F) :
    annihilate U ≤ annihilate W ↔ W ≤ U := by
  refine ⟨fun h => ?_, (dotForm F).orthogonal_le⟩
  simpa only [annihilate_twice] using (dotForm F).orthogonal_le h

private theorem mem_annihilate (U : PlaneSubspace F) (x : Vec F) :
    x ∈ annihilate U ↔ U ≤ (dotProductBilin F F x).ker := by
  change (∀ y ∈ U, y ⬝ᵥ x = 0) ↔ (∀ y ∈ U, x ⬝ᵥ y = 0)
  simp only [dotProduct_comm x]

private theorem annihilate_sup (U W : PlaneSubspace F) :
    annihilate (U ⊔ W) = annihilate U ⊓ annihilate W := by
  ext x
  simp only [Submodule.mem_inf, mem_annihilate, sup_le_iff]

private theorem annihilate_inf (U W : PlaneSubspace F) :
    annihilate (U ⊓ W) = annihilate U ⊔ annihilate W := by
  rw [← annihilate_twice (annihilate U ⊔ annihilate W), annihilate_sup,
    annihilate_twice, annihilate_twice]

private theorem annihilate_point (p : Point F) :
    annihilate p.submodule = (dotProductBilin F F p.rep).ker := by
  ext x
  rw [mem_annihilate, p.submodule_eq, Submodule.span_singleton_le_iff_mem]
  change x ⬝ᵥ p.rep = 0 ↔ p.rep ⬝ᵥ x = 0
  rw [dotProduct_comm]

private theorem concurrent_iff_dual_collinear {ι : Type*} (L : ι → PlaneSubspace F) :
    (∃ p : Point F, ∀ i, p ∈ pointSet (L i)) ↔
      ∃ M : PlaneSubspace F, IsLine M ∧ ∀ i, annihilate (L i) ≤ M := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨annihilate p.submodule, ?_, fun i => (annihilate_le_iff _ _).2 (hp i)⟩
    change Module.finrank F (annihilate p.submodule) = 2
    rw [finrank_annihilate, Projectivization.finrank_submodule]
  · rintro ⟨M, hM, hle⟩
    have hrank : Module.finrank F (annihilate M) = 1 := by
      rw [finrank_annihilate, show Module.finrank F M = 2 from hM]
    refine ⟨Projectivization.mk'' _ hrank, fun i => ?_⟩
    change (Projectivization.mk'' _ hrank).submodule ≤ L i
    rw [Projectivization.submodule_mk'', ← annihilate_le_iff, annihilate_twice]
    exact hle i

private theorem dual_diagonals (L : Fin 6 → PlaneSubspace F) (p : Fin 6 → Point F)
    (hp : ∀ i, (p i).submodule = annihilate (L i)) (i : Fin 3) :
    annihilate (diagonals L i) = oppositeMeets p i := by
  fin_cases i <;>
    simp [diagonals, vertices, oppositeMeets, annihilate_sup, annihilate_inf, hp]

private abbrev Form (F : Type*) [Field F] := HomogeneousQuadric F (Fin 3)

private noncomputable def inverseForm (H : Form F) : Form F :=
  ⟨(H : Matrix (Fin 3) (Fin 3) F)⁻¹, Matrix.IsSymm.inv H.property⟩

private theorem inverse_nonsingular {H : Form F} (hH : IsNonsingular H) :
    IsNonsingular (inverseForm H) :=
  Matrix.isUnit_nonsing_inv_iff.mpr hH

private theorem inverse_twice {H : Form F} (hH : IsNonsingular H) :
    inverseForm (inverseForm H) = H := by
  apply Subtype.ext
  exact Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hH)

private theorem nonsingular_ne_zero {H : Form F} (hH : IsNonsingular H) : H ≠ 0 := by
  intro h
  subst H
  exact not_isUnit_zero hH

private noncomputable def inverseEquation (H : Form F) (hH : IsNonsingular H) :
    ProjectiveEquation F (Fin 3) :=
  Projectivization.mk F (inverseForm H) (nonsingular_ne_zero (inverse_nonsingular hH))

private theorem tangent_iff_dual_locus (h2 : (2 : F) ≠ 0) {H : Form F}
    (hH : IsNonsingular H) (p : Point F) :
    IsTangent H (annihilate p.submodule) ↔ p ∈ projectiveLocus (inverseEquation H hH) := by
  have hdim : 3 ≤ Fintype.card (Fin 3) := by simp
  have ht (x : Vec F) (hx : x ≠ 0) (hz : homogeneousEval H x = 0) :=
    (polar_tangent h2 hdim H hH x hx hz).1
  have hloc : p ∈ projectiveLocus (inverseEquation H hH) ↔
      p.rep ⬝ᵥ ((H : Matrix (Fin 3) (Fin 3) F)⁻¹ *ᵥ p.rep) = 0 := by
    rw [inverseEquation, projectiveLocus_mk]
    change p ∈ zeroLocus (inverseForm H) ↔ homogeneousEval (inverseForm H) p.rep = 0
    simpa only [p.mk_rep] using mem_zeroLocus_mk (inverseForm H) p.rep p.rep_nonzero
  rw [hloc, annihilate_point, ← dual_tangent_equation h2 hdim H hH p.rep p.rep_nonzero]
  constructor
  · rintro ⟨x, hx, hz, heq⟩
    exact ⟨Projectivization.mk F x hx, (mem_zeroLocus_mk H x hx).2 hz,
      (ht x hx hz).trans heq⟩
  · rintro ⟨q, ⟨x, hx, rfl, hz⟩, heq⟩
    exact ⟨x, hx, hz, (ht x hx hz).symm.trans heq⟩

private theorem inverseEquation_injective {H G : Form F}
    (hH : IsNonsingular H) (hG : IsNonsingular G)
    (h : inverseEquation H hH = inverseEquation G hG) :
    ∃ a : Fˣ, a • G = H := by
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff F _ _ _ _).1 h
  refine ⟨a⁻¹, Subtype.ext ?_⟩
  have heq := congrArg (fun Q : Form F => ((Q : Matrix (Fin 3) (Fin 3) F)⁻¹)) ha
  change ((a : F) • (G : Matrix (Fin 3) (Fin 3) F)⁻¹)⁻¹ =
    (H : Matrix (Fin 3) (Fin 3) F)⁻¹⁻¹ at heq
  have hdG := (Matrix.isUnit_iff_isUnit_det _).mp hG
  have hdH := (Matrix.isUnit_iff_isUnit_det _).mp hH
  rw [show ((a : F) • (G : Matrix (Fin 3) (Fin 3) F)⁻¹) =
    a • (G : Matrix (Fin 3) (Fin 3) F)⁻¹ from rfl,
    Matrix.inv_smul' _ _ (Matrix.isUnit_nonsing_inv_det _ hdG),
    Matrix.nonsing_inv_nonsing_inv _ hdG, Matrix.nonsing_inv_nonsing_inv _ hdH] at heq
  exact heq

private theorem nonsingular_and_tangent_rep_mk {H : Form F} (hH : IsNonsingular H)
    {L : Fin 6 → PlaneSubspace F} (ht : ∀ i, IsTangent H (L i)) :
    let E : ProjectiveEquation F (Fin 3) := Projectivization.mk F H (nonsingular_ne_zero hH)
    IsNonsingular E.rep ∧ ∀ i, IsTangent E.rep (L i) := by
  dsimp
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F H (nonsingular_ne_zero hH)
  change (a : F) • H = _ at ha
  rw [← ha]
  constructor
  · change IsUnit ((a : F) • (H : Matrix (Fin 3) (Fin 3) F))
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact ((a.isUnit).pow _).mul ((Matrix.isUnit_iff_isUnit_det _).mp hH)
  · intro i
    obtain ⟨x, hx, hz, hspace⟩ := ht i
    refine ⟨x, hx, ?_, ?_⟩
    · have heval : homogeneousEval H x = 0 := hz
      exact (smul_homogeneousEval (a : F) H x).trans (by rw [heval, mul_zero])
    · exact (tangentSpace_smul_form H x _ a.ne_zero).trans hspace

/-- GEO03-D02-04, via the six-point conic criterion in the dual plane. -/
theorem brianchon : BrianchonSpec.brianchon := by
  intro F _ h2 L hline hL hgeneral
  have hrank (i) : Module.finrank F (annihilate (L i)) = 1 := by
    rw [finrank_annihilate, show Module.finrank F (L i) = 2 from hline i]
  let p : Fin 6 → Point F := fun i => Projectivization.mk'' _ (hrank i)
  have hp (i) : (p i).submodule = annihilate (L i) :=
    Projectivization.submodule_mk'' _ _
  have hp_inj : Function.Injective p := by
    intro i j hij
    apply hL
    have heq : annihilate (L i) = annihilate (L j) := by rw [← hp, ← hp, hij]
    simpa only [annihilate_twice] using congrArg annihilate heq
  have hp_general (i : Fin 3 ↪ Fin 6) (M : PlaneSubspace F) (hM : IsLine M) :
      ¬ ∀ j, p (i j) ∈ pointSet M := by
    intro hj
    apply hgeneral i
    exact (concurrent_iff_dual_collinear (L ∘ i)).2
      ⟨M, hM, fun j => by rw [Function.comp_apply, ← hp]; exact hj j⟩
  obtain ⟨hmeet, hcriterion, huniq⟩ := Pascal.sixPointConic h2 p hp_inj hp_general
  have hprimal (i) : annihilate (p i).submodule = L i := by rw [hp, annihilate_twice]
  have hdiag (i) : annihilate (diagonals L i) = oppositeMeets p i :=
    dual_diagonals L p hp i
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    have hne : i ≠ i + 1 := by fin_cases i <;> decide
    have hside := (line_through_points (p i) (p (i + 1)) (hp_inj.ne hne)).1
    have hvertex : Module.finrank F (vertices L i) = 1 := by
      rw [← annihilate_twice (vertices L i), vertices, annihilate_inf, ← hp, ← hp,
        finrank_annihilate, show Module.finrank F ↥((p i).submodule ⊔
          (p (i + 1)).submodule) = 2 from hside]
    exact ⟨Projectivization.mk'' _ hvertex, Projectivization.submodule_mk'' _ _⟩
  · intro i
    obtain ⟨q, hq⟩ := hmeet i
    change Module.finrank F (diagonals L i) = 2
    rw [← annihilate_twice (diagonals L i), hdiag, ← hq,
      finrank_annihilate, Projectivization.finrank_submodule]
  · rw [concurrent_iff_dual_collinear]
    simp only [hdiag]
    rw [hcriterion]
    constructor
    · rintro ⟨D, hD⟩
      have hd := (huniq D hD).1
      let H := inverseForm D.rep
      have hH : IsNonsingular H := inverse_nonsingular hd
      have heq : inverseEquation H hH = D := by
        unfold inverseEquation
        generalize_proofs
        exact (Projectivization.mk_eq_mk_iff F _ _ _ _).2
          ⟨1, by rw [one_smul, inverse_twice hd]⟩ |>.trans D.mk_rep
      have ht (i) : IsTangent H (L i) := by
        rw [← hprimal i]
        exact (tangent_iff_dual_locus h2 hH (p i)).2 (heq.symm ▸ hD i)
      exact ⟨_, nonsingular_and_tangent_rep_mk hH ht⟩
    · rintro ⟨E, hE, ht⟩
      refine ⟨inverseEquation E.rep hE, fun i => (tangent_iff_dual_locus h2 hE (p i)).1 ?_⟩
      rw [hprimal]
      exact ht i
  · intro E E' hE ht hE' ht'
    have lies (C : ProjectiveEquation F (Fin 3)) (hC : IsNonsingular C.rep)
        (hTC : ∀ i, IsTangent C.rep (L i)) :
        ∀ i, p i ∈ projectiveLocus (inverseEquation C.rep hC) := fun i =>
      (tangent_iff_dual_locus h2 hC (p i)).1 (hprimal i ▸ hTC i)
    have heq := ((huniq _ (lies E hE ht)).2 _ (lies E' hE' ht')).symm
    rw [← E.mk_rep, ← E'.mk_rep]
    exact (Projectivization.mk_eq_mk_iff F _ _ _ _).2
      (inverseEquation_injective hE hE' heq)

end JointGeometry.Brianchon
