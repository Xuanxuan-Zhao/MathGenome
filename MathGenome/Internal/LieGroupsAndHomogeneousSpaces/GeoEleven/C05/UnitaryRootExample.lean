import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.UnitaryRootExample
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.ClassicalGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C01.Adjoint
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Permutation
import MathGenome.Internal.LieAlgebrasAndRepresentations.LieAlgebrasAndRepresentations.RealFormsConjugations
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.UnitaryDiagonal

noncomputable section

open Matrix
open scoped ContDiff Manifold TensorProduct
open Specs.GeoEleven.MatrixModels Specs.GeoEleven.UnitaryDiagonal
open Specs.GeoEleven.C05.UnitaryRootExample

namespace GeoEleven.C05

private theorem diagonalAdjoint_apply {n : ℕ} (z : Coordinates n) (A : CMatrix n)
    (i j : Fin n) : diagonalAdjoint n z A i j = (rootRatio i j z : ℂ) * A i j := by
  rw [diagonalAdjoint, ← map_inv]
  change (diagonal (fun k => (z k : ℂ)) * A *
    diagonal (fun k => (↑((z⁻¹) k) : ℂ))) i j = _
  rw [mul_diagonal, diagonal_mul]
  simp [rootRatio, div_eq_mul_inv]
  ring

private theorem diagonalAdjoint_single {n : ℕ} (i j : Fin n) (z : Coordinates n) :
    diagonalAdjoint n z (single i j 1) = (rootRatio i j z : ℂ) • single i j 1 := by
  ext a b
  rw [diagonalAdjoint_apply]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = j
    · subst b
      simp
    · simp [single, Ne.symm hb]
  · simp [single, Ne.symm ha]

theorem diagonalAdjointRoots : diagonalAdjointRootsType := by
  intro n _hn
  refine ⟨diagonalAdjoint_single, ?_⟩
  intro χ
  constructor
  · rintro ⟨hχ, A, hA, hEig⟩
    have hex : ∃ i j, A i j ≠ 0 := by
      by_contra! hzero
      exact hA (by ext i j; simpa using hzero i j)
    obtain ⟨i, j, hij⟩ := hex
    have heq : χ = rootRatio i j := by
      funext z
      apply Subtype.ext
      have h := congrArg (fun M : CMatrix n => M i j) (hEig z)
      rw [diagonalAdjoint_apply] at h
      exact (mul_right_cancel₀ hij h).symm
    refine ⟨i, j, fun h => hχ ?_, heq⟩
    subst j
    rw [heq]
    funext z
    exact div_self' (z i)
  · rintro ⟨i, j, hij, rfl⟩
    have hχ : rootRatio i j ≠ 1 := by
      intro heq
      let z : Coordinates n := fun k => if k = i then -1 else 1
      have hh := congrArg (fun f : Coordinates n → Circle => (f z : ℂ)) heq
      norm_num [rootRatio, z, hij.symm] at hh
    refine ⟨hχ, single i j 1, ?_, ?_⟩
    · intro h
      have hh := congrArg (fun M : CMatrix n => M i j) h
      simp at hh
    · exact diagonalAdjoint_single i j

theorem latticeReflections : latticeReflectionsType := by
  intro n _hn i j hij m
  funext k
  by_cases hi : k = i
  · subst k
    simp [Pi.single_eq_of_ne hij]
  by_cases hj : k = j
  · subst k
    simp [Pi.single_eq_of_ne hij.symm]
  · simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj,
      Equiv.swap_apply_of_ne_of_ne hi hj]

attribute [local instance] LieRing.ofAssociativeRing

open LieAlgebrasAndRepresentations.RealForms in
private def negativeStarConjugation (n : ℕ) : Conjugation (CMatrix n) where
  map :=
    { toFun := fun A => -star A
      map_add' := by simp [add_comm]
      map_smul' := by
        intro r A
        change -star (r • A) = r • (-star A)
        rw [← IsScalarTower.algebraMap_smul ℂ r A, star_smul, ← smul_neg]
        simp [← IsScalarTower.algebraMap_smul ℂ]
      map_lie' := by
        intro A B
        change -star (A * B - B * A) = (-star A) * (-star B) - (-star B) * (-star A)
        simp [neg_sub] }
  antilinear := by
    intro a A
    change -star (a • A) = star a • (-star A)
    simp
  involutive := by intro A; simp

open LieAlgebrasAndRepresentations.RealForms in
theorem complexifiedUnitary : complexifiedUnitaryType := by
  intro n _hn
  have h : Specs.GeoEleven.ClassicalGroups.skewHermitian n = (negativeStarConjugation n).fixed := by
    ext A
    change star A = -A ↔ -star A = A
    rw [neg_eq_iff_eq_neg]
  rw [h]
  exact fixed_complexification (negativeStarConjugation n)

private noncomputable def blockIndex {n : ℕ} (p : Fin 2 ↪ Fin n) :
    Fin 2 ⊕ {k : Fin n // k ∉ Set.range p} ≃ Fin n := by
  classical
  exact ((Equiv.ofInjective p p.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range p))

@[simp] private theorem blockIndex_inl {n : ℕ} (p : Fin 2 ↪ Fin n) (k : Fin 2) :
    blockIndex p (Sum.inl k) = p k := by
  classical
  rfl

@[simp] private theorem blockIndex_inr {n : ℕ} (p : Fin 2 ↪ Fin n)
    (k : {k : Fin n // k ∉ Set.range p}) : blockIndex p (Sum.inr k) = k := by
  classical
  rfl

private def extendBlock {n : ℕ} (p : Fin 2 ↪ Fin n) : CMatrix 2 →* CMatrix n :=
  let B := {k : Fin n // k ∉ Set.range p}
  (reindexAlgEquiv ℂ ℂ (blockIndex p)).toMonoidHom.comp
    { toFun := fun A => fromBlocks A 0 0 (1 : Matrix B B ℂ)
      map_one' := fromBlocks_one
      map_mul' := by intro A C; simp [fromBlocks_multiply] }

private theorem extendBlock_star {n : ℕ} (p : Fin 2 ↪ Fin n) (A : CMatrix 2) :
    star (extendBlock p A) = extendBlock p (star A) := by
  change (reindex (blockIndex p) (blockIndex p) (fromBlocks A 0 0 1))ᴴ =
    reindex (blockIndex p) (blockIndex p) (fromBlocks Aᴴ 0 0 1)
  rw [reindex_apply, reindex_apply, conjTranspose_submatrix, fromBlocks_conjTranspose]
  simp

private theorem extendBlock_entries {n : ℕ} (p : Fin 2 ↪ Fin n) (A : CMatrix 2) :
    pairBlock p A (extendBlock p A) := by
  let e := blockIndex p
  have he (a b) : extendBlock p A (e a) (e b) = fromBlocks A 0 0 1 a b := by
    change (fromBlocks A 0 0 1) (e.symm (e a)) (e.symm (e b)) = _
    simp
  constructor
  · intro a b
    simpa [e] using he (Sum.inl a) (Sum.inl b)
  · intro a b
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [he]
    intro h
    cases a with
    | inl a => cases b with
      | inl b => exact (h.elim (fun h => h ⟨_, blockIndex_inl _ _⟩)
          (fun h => h ⟨_, blockIndex_inl _ _⟩)).elim
      | inr b => simpa [Matrix.one_apply, e] using
          (show p a ≠ b.val from fun eq => b.prop ⟨a, eq⟩)
    | inr a => cases b with
      | inl b => simpa [Matrix.one_apply, e] using
          (show a.val ≠ p b from fun eq => a.prop ⟨b, eq.symm⟩)
      | inr b => simp [Matrix.one_apply, e, Subtype.ext_iff]

private def unitaryBlock {n : ℕ} (p : Fin 2 ↪ Fin n) : SUValue 2 →* UValue n := by
  let f := (extendBlock p).comp (subgroupMatrixValValue (SUValue 2))
  let g : SUValue 2 →* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun A => ⟨f A, by
        apply mem_unitaryGroup_iff'.mpr
        change star (extendBlock p (subgroupMatrixValValue (SUValue 2) A)) *
          extendBlock p (subgroupMatrixValValue (SUValue 2) A) = 1
        rw [extendBlock_star, ← map_mul]
        have hA : star (subgroupMatrixValValue (SUValue 2) A) *
            subgroupMatrixValValue (SUValue 2) A = 1 :=
          (GeoEleven.MatrixModels.mem_isometrySubgroup A.val).mp A.prop.1
        rw [hA, map_one]⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun A B => Subtype.ext (map_mul f A B) }
  exact unitarySubgroupUnitsEquiv.symm.toMonoidHom.comp g

private theorem block_coroot {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (w : Circle) (A : SUValue 2) (hA : subgroupMatrixValValue (SUValue 2) A = diagonalSU2Matrix w) :
    unitaryBlock (pairEmbedding i j hij) A = diagonalCircleValue n (corootCoordinates i j w) := by
  let p := pairEmbedding i j hij
  apply (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (UValue n)).injective
  change extendBlock p (subgroupMatrixValValue (SUValue 2) A) =
    diagonal (fun k => (corootCoordinates i j w k : ℂ))
  rw [hA, diagonalSU2Matrix]
  obtain ⟨hin, hout⟩ := extendBlock_entries p
    (diagonal (fun k : Fin 2 => if k = 0 then (w : ℂ) else (↑(w⁻¹) : ℂ)))
  have hpi : p 0 = i := rfl
  have hpj : p 1 = j := rfl
  ext a b
  by_cases ha : a ∈ Set.range p <;> by_cases hb : b ∈ Set.range p
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    rw [hin]
    fin_cases a <;> fin_cases b <;>
      simp [hpi, hpj, hij, hij.symm, corootCoordinates]
  · have hs : a ≠ b := fun h => hb (h ▸ ha)
    rw [hout _ _ (Or.inr hb), diagonal_apply_ne _ hs, one_apply_ne hs]
  · have hs : a ≠ b := fun h => ha (h.symm ▸ hb)
    rw [hout _ _ (Or.inl ha), diagonal_apply_ne _ hs, one_apply_ne hs]
  · rw [hout _ _ (Or.inl ha)]
    have hai : a ≠ i := fun h => ha ⟨0, hpi.trans h.symm⟩
    have haj : a ≠ j := fun h => ha ⟨1, hpj.trans h.symm⟩
    by_cases hab : a = b
    · subst b
      simp [corootCoordinates, hai, haj]
    · simp [diagonal_apply_ne _ hab, one_apply_ne hab]

private def su2OfMatrix (B : CMatrix 2) (hB : Bᴴ * B = 1) (hdet : B.det = 1) : SUValue 2 := by
  let U : UValue 2 := unitarySubgroupUnitsEquiv.symm ⟨B, mem_unitaryGroup_iff'.mpr hB⟩
  exact ⟨U.val, (GeoEleven.MatrixModels.mem_SU U.val).mpr ⟨hB, hdet⟩⟩

private def diagonalSU2 (w : Circle) : SUValue 2 :=
  su2OfMatrix (diagonalSU2Matrix w)
    (by
      have h := (GeoEleven.MatrixModels.mem_isometrySubgroup
        (diagonalCircleValue 2 (fun k => if k = 0 then w else w⁻¹)).val).mp
        (diagonalCircleValue 2 (fun k => if k = 0 then w else w⁻¹)).prop
      change (diagonal (fun k : Fin 2 => (↑(if k = 0 then w else w⁻¹) : ℂ)))ᴴ *
        diagonal (fun k : Fin 2 => (↑(if k = 0 then w else w⁻¹) : ℂ)) = 1 at h
      have he : (fun k : Fin 2 => (↑(if k = 0 then w else w⁻¹) : ℂ)) =
          fun k => if k = 0 then (w : ℂ) else (↑(w⁻¹) : ℂ) := by
        funext k
        by_cases hk : k = 0 <;> simp [hk]
      rw [he] at h
      exact h)
    (by
      rw [diagonalSU2Matrix, det_diagonal, Fin.prod_univ_two]
      simp [Circle.coe_ne_zero])

private def signedSU2 : SUValue 2 :=
  su2OfMatrix signedReflectionMatrix
    (by
      apply Matrix.ext
      intro a b
      fin_cases a <;> fin_cases b <;>
        simp [signedReflectionMatrix, Matrix.mul_apply, Fin.sum_univ_two])
    (by norm_num [signedReflectionMatrix, det_fin_two_of])

private theorem block_reflection {n : ℕ} (i j : Fin n) (hij : i ≠ j) (z : Coordinates n) :
    let φ := unitaryBlock (pairEmbedding i j hij)
    φ signedSU2 * diagonalCircleValue n z * (φ signedSU2)⁻¹ =
      diagonalCircleValue n (z ∘ Equiv.swap i j) := by
  let p := pairEmbedding i j hij
  change unitaryBlock p signedSU2 * diagonalCircleValue n z * (unitaryBlock p signedSU2)⁻¹ = _
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (UValue n)).injective
  rw [map_mul, map_mul]
  let B := extendBlock p signedReflectionMatrix
  change B * diagonal (fun k => (z k : ℂ)) =
    diagonal (fun k => (z (Equiv.swap i j k) : ℂ)) * B
  obtain ⟨hin, hout⟩ := extendBlock_entries p signedReflectionMatrix
  have hpi : p 0 = i := rfl
  have hpj : p 1 = j := rfl
  ext a b
  rw [mul_diagonal, diagonal_mul]
  by_cases ha : a ∈ Set.range p <;> by_cases hb : b ∈ Set.range p
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    rw [show B (p a) (p b) = signedReflectionMatrix a b from hin a b]
    fin_cases a <;> fin_cases b <;>
      simp [signedReflectionMatrix, hpi, hpj]
  · have hne : a ≠ b := fun H => hb (H ▸ ha)
    rw [show B a b = (1 : CMatrix n) a b from hout a b (Or.inr hb), one_apply_ne hne, zero_mul, mul_zero]
  · have hne : a ≠ b := fun H => ha (H.symm ▸ hb)
    rw [show B a b = (1 : CMatrix n) a b from hout a b (Or.inl ha), one_apply_ne hne, zero_mul, mul_zero]
  · rw [show B a b = (1 : CMatrix n) a b from hout a b (Or.inl ha)]
    by_cases h : a = b
    · subst b
      have hai : a ≠ i := fun eq => ha ⟨0, hpi.trans eq.symm⟩
      have haj : a ≠ j := fun eq => ha ⟨1, hpj.trans eq.symm⟩
      simp [Equiv.swap_apply_of_ne_of_ne hai haj]
    · simp [one_apply_ne h]

private theorem unitaryBlock_realizesRankOneBlock {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    realizesRankOneBlock i j hij (unitaryBlock (pairEmbedding i j hij)) :=
  ⟨fun A => extendBlock_entries _ _,
    fun w => ⟨diagonalSU2 w, rfl, block_coroot i j hij w _ rfl⟩,
    ⟨signedSU2, rfl, block_reflection i j hij⟩⟩

theorem rankOneBlocks : rankOneBlocksType := by
  intro n _hn i j hij
  exact ⟨_, unitaryBlock_realizesRankOneBlock i j hij⟩

section SmoothBlock

open scoped Matrix.Norms.Operator Specs.GeoEleven.MatrixGL
open Specs.GeoEleven.IsometryMatrices

private theorem extendBlock_contDiff {n : ℕ} (p : Fin 2 ↪ Fin n) :
    ContDiff ℝ ∞ (extendBlock p) := by
  let B := {k : Fin n // k ∉ Set.range p}
  let e := blockIndex p
  let L : CMatrix 2 →ₗ[ℝ] CMatrix n :=
    { toFun := fun A => reindex e e (fromBlocks A 0 0 (0 : Matrix B B ℂ))
      map_add' := by
        intro A D
        change (reindexLinearEquiv ℝ ℂ e e) (fromBlocks (A + D) 0 0 0) =
          (reindexLinearEquiv ℝ ℂ e e) (fromBlocks A 0 0 0) + (reindexLinearEquiv ℝ ℂ e e) (fromBlocks D 0 0 0)
        rw [← (reindexLinearEquiv ℝ ℂ e e).map_add]
        apply congrArg (reindexLinearEquiv ℝ ℂ e e)
        ext i j
        cases i <;> cases j <;> simp
      map_smul' := by
        intro r A
        change (reindexLinearEquiv ℝ ℂ e e) (fromBlocks (r • A) 0 0 0) =
          r • (reindexLinearEquiv ℝ ℂ e e) (fromBlocks A 0 0 0)
        rw [← (reindexLinearEquiv ℝ ℂ e e).map_smul]
        apply congrArg (reindexLinearEquiv ℝ ℂ e e)
        ext i j
        cases i <;> cases j <;> simp }
  have h (A : CMatrix 2) : extendBlock p A = L A + extendBlock p 0 := by
    change (reindexLinearEquiv ℝ ℂ e e) (fromBlocks A 0 0 1) =
      (reindexLinearEquiv ℝ ℂ e e) (fromBlocks A 0 0 0) + (reindexLinearEquiv ℝ ℂ e e) (fromBlocks 0 0 0 1)
    rw [← (reindexLinearEquiv ℝ ℂ e e).map_add]
    apply congrArg (reindexLinearEquiv ℝ ℂ e e)
    ext i j
    cases i <;> cases j <;> simp
  rw [show (extendBlock p : CMatrix 2 → CMatrix n) =
    (fun A => L A + extendBlock p 0) from funext h]
  exact L.toContinuousLinearMap.contDiff.add
      (contDiff_const : ContDiff ℝ ∞ (fun _ : CMatrix 2 => extendBlock p 0))

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem rankOneSmooth : rankOneSmoothType := by
  intro n hn
  let R := CMatrix n
  let V := IsometryModel R
  let E := EuclideanSpace ℝ (Fin (Module.finrank ℝ (IsometryModel (CMatrix 2)) - 1))
  letI : StarModule ℝ R := realStarModule ℂ R
  letI : StarModule ℝ (CMatrix 2) := realStarModule ℂ _
  letI : T2Space Rˣ := (Units.isOpenEmbedding_val (R := R)).isEmbedding.t2Space
  letI : SecondCountableTopology Rˣ :=
    (Units.isOpenEmbedding_val (R := R)).isEmbedding.secondCountableTopology
  obtain ⟨c, hc, hm, hi, hl, _⟩ := GeoEleven.IsometryMatrices.isometryMatricesGeometry n ℂ
  obtain ⟨_, d, _, _, _, hd, hld, _, _, _, _, _, _, _, hMat, _⟩ :=
    GeoEleven.SpecialIsometries.specialUnitaryGeometry 2 (by decide)
  letI : ChartedSpace V (UValue n) := c
  letI : ChartedSpace E (SUValue 2) := d
  letI : IsManifold 𝓘(ℝ, E) ∞ (SUValue 2) := hd
  letI : T2Space (SUValue 2) :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (SUValue 2)).t2Space
  letI : SecondCountableTopology (SUValue 2) :=
    (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (SUValue 2)).secondCountableTopology
  refine ⟨c, d, hl, hld, hi, hMat, fun i j hij => ?_⟩
  let p := pairEmbedding i j hij
  let φ := unitaryBlock p
  refine ⟨φ, ?_, unitaryBlock_realizesRankOneBlock i j hij⟩
  apply GeoEleven.embeddedSubgroup_factor (UValue n) hc (fun x => (φ x).val)
    (fun x => (φ x).prop)
  apply ContMDiff.of_comp_isOpenEmbedding (Units.isOpenEmbedding_val (R := R))
  exact (extendBlock_contDiff p).contMDiff.comp hMat.1.1

private def complexifyLieEquiv {L K : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieRing K] [LieAlgebra ℝ K] (e : L ≃ₗ⁅ℝ⁆ K) :
    (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] K) :=
  let E := TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℂ ℂ) e.toLinearEquiv
  { E with
    map_lie' := by
      intro x y
      change E ⁅x, y⁆ = ⁅E x, E y⁆
      induction x using TensorProduct.inductionOn with
      | add x x' hx hx' => rw [add_lie, map_add, hx, hx', map_add, add_lie]
      | tmul a x =>
        induction y using TensorProduct.inductionOn with
        | add y y' hy hy' =>
          rw [show ⁅(a ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] L), y + y'⁆ =
              ⁅(a ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] L), y⁆ + ⁅(a ⊗ₜ[ℝ] x : ℂ ⊗[ℝ] L), y'⁆ from
            LieRing.lie_add _ _ _, map_add, hy, hy', map_add, LieRing.lie_add]
        | tmul b y => simp [E, LieAlgebra.ExtendScalars.bracket_tmul, LieEquiv.map_lie] }

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem unitaryAdjointModel : unitaryAdjointModelType := by
  intro n hn
  let R := CMatrix n
  letI : StarModule ℝ R := realStarModule ℂ R
  let V := IsometryModel R
  obtain ⟨c, _, _, hG, _⟩ := GeoEleven.unitaryMatrixGroups n hn
  letI : ChartedSpace V (UValue n) := c
  obtain ⟨_, _, hm, hi, h, e, he⟩ := hG
  letI : IsManifold 𝓘(ℝ, V) ∞ (UValue n) := hm
  letI : LieGroup 𝓘(ℝ, V) ∞ (UValue n) := h
  letI : LieGroup 𝓘(ℝ, V) (minSmoothness ℝ 3) (UValue n) :=
    LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨F, hF⟩ := complexifiedUnitary n hn
  let E := (complexifyLieEquiv e).trans F
  have hE (a : ℂ) (X : GroupLieAlgebra 𝓘(ℝ, V) (UValue n)) :
      E (a ⊗ₜ[ℝ] X) = a • (e X).val := hF a (e X)
  refine ⟨c, h, E, fun a X => (hE a X).trans (congrArg (a • ·) (he X)), ?_⟩
  intro z a X
  rw [hE, hE, he, he]
  let g := diagonalCircleValue n z
  let i : UValue n → R := fun x => x.val.val
  let D : V →L[ℝ] R := mfderiv 𝓘(ℝ, V) 𝓘(ℝ, R) i 1
  let aG := Specs.GeoEleven.Adjoint.adjointLinearValue (E := V) g
  change a • D (aG X) = diagonalAdjoint n z (a • D X)
  have hi' : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, R) ∞ i := hi.1.1
  have hAd : D (aG X) = g.val.val * D X * (g⁻¹).val.val :=
    GeoEleven.adjoint_of_unitsHom (E := V) (R := R) (UValue n).subtype
      (ContMDiff.of_comp_isOpenEmbedding (Units.isOpenEmbedding_val (R := R)) hi') g X
  rw [hAd]
  change a • (g.val.val * D X * (g⁻¹).val.val) = g.val.val * (a • D X) * (g⁻¹).val.val
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

end SmoothBlock

theorem rootCorootCoordinates : rootCorootCoordinatesType := by
  intro n _hn i j hij
  have aux (k : Fin n) (a : ℤ) (z : Coordinates n) :
      characterProduct n (Pi.single k a) z = z k ^ a := by
    unfold characterProduct
    rw [Finset.prod_eq_single k]
    · simp
    · intro l _ hl
      simp [Pi.single_eq_of_ne hl]
    · simp
  have hsub (a b : Fin n → ℤ) (z : Coordinates n) :
      characterProduct n (a - b) z = characterProduct n a z / characterProduct n b z := by
    simp [characterProduct, _root_.zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  refine ⟨?_, fun z => ?_, fun m w => ?_, fun w => ?_⟩
  · let c : Circle →* Coordinates n :=
      { toFun := corootCoordinates i j
        map_one' := by
          funext k
          simp [corootCoordinates]
        map_mul' := by
          intro a b
          funext k
          change corootCoordinates i j (a * b) k =
            corootCoordinates i j a k * corootCoordinates i j b k
          by_cases hi : k = i <;> by_cases hj : k = j <;>
            simp [corootCoordinates, hi, hj, hij.symm, mul_comm] }
    refine ⟨c, contMDiff_pi_iff.mpr (fun k => ?_), fun _ => rfl⟩
    change ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w => corootCoordinates i j w k)
    by_cases hi : k = i
    · simp only [corootCoordinates, ite_eq_left hi]
      change ContMDiff (𝓡 1) (𝓡 1) ∞ (id : Circle → Circle)
      exact contMDiff_id
    by_cases hj : k = j
    · simpa only [corootCoordinates, ite_eq_right hi, ite_eq_left hj] using
        (contMDiff_inv (𝓡 1) ∞ : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun w : Circle => w⁻¹))
    · simpa only [corootCoordinates, ite_eq_right hi, ite_eq_right hj] using
        (contMDiff_const : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : Circle => (1 : Circle)))
  · simp [rootRatio, hsub, aux]
  · unfold characterProduct
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
    rw [Finset.prod_eq_single j]
    · simp [corootCoordinates, hij.symm, _root_.zpow_sub]
    · intro k hk hkj
      have hki : k ≠ i := by simpa using hk
      simp [corootCoordinates, hki, hkj]
    · simp [hij.symm]
  · simp [rootRatio, corootCoordinates, hij.symm, pow_two, div_eq_mul_inv]

open Specs.GeoEleven.CharacterDefs
open private circleLieExp angle_unique from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.C05.TorusLattices

private theorem circleCharacterPower
    (f : Circle →* Circle) (hf : ContMDiff (𝓡 1) (𝓡 1) ∞ f) :
    ∃! m : ℤ, ∀ z : Circle, f z = z ^ m := by
  let χ : SmoothCharacterValue (EuclideanSpace ℝ (Fin 1)) Circle :=
    Additive.ofMul ⟨f, hf⟩
  obtain ⟨L, ⟨_, hL, _⟩, _⟩ :=
    GeoEleven.C05.TorusLattices.characterLinearForm
      (E := EuclideanSpace ℝ (Fin 1)) (T := Circle) χ
  let v : TangentSpace (𝓡 1) (1 : Circle) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp 0 (1 : ℝ)
  have hv : circleTangentInclusionValue v = Complex.I :=
    GeoEleven.circleTangentInclusion_exp
  have h (t : ℝ) : f (Circle.exp t) = Circle.exp (t * L v) := by
    have hx : Exponential.exp (t • v) = Circle.exp t := by
      apply circleLieExp
      rw [map_smul, hv]
      rfl
    have ht := hL (t • v)
    change f (Exponential.exp (t • v)) = Circle.exp (L (t • v)) at ht
    rw [hx] at ht
    exact ht.trans (congrArg Circle.exp (L.map_smul t (show EuclideanSpace ℝ (Fin 1) from v)))
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.mp (show Circle.exp ((2 * Real.pi) * L v) = 1 by
    rw [← h, Circle.exp_eq_one.mpr ⟨1, by simp⟩, map_one])
  have hm' : L v = (m : ℝ) := by
    apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
    simpa [mul_comm (2 * Real.pi)] using hm
  refine ⟨m, ?_, ?_⟩
  · intro z
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [h, hm', mul_comm t, Circle.exp_intCast_mul]
  · intro k hk
    have he : (k : ℝ) = L v := by
      apply angle_unique
      intro t
      rw [mul_comm t (k : ℝ), Circle.exp_intCast_mul, ← hk, h]
    exact_mod_cast he.trans hm'

private def circleCoordinate {n : ℕ} (i : Fin n) : Circle →* Coordinates n :=
  MonoidHom.mulSingle (fun _ : Fin n => Circle) i

private theorem circleCoordinate_smooth {n : ℕ} (i : Fin n) :
    ContMDiff (𝓡 1) (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) ∞ (circleCoordinate i) := by
  apply contMDiff_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [circleCoordinate, MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same]
    exact contMDiff_id
  · simpa [circleCoordinate, Pi.mulSingle_eq_of_ne h] using
      (contMDiff_const : ContMDiff (𝓡 1) (𝓡 1) ∞ (fun _ : Circle => (1 : Circle)))

private def characterFromExponents (n : ℕ) :
    (Fin n → ℤ) →+ Additive ↥(smoothCoordinateCharacters n) where
  toFun m := Additive.ofMul ⟨
    { toFun := characterProduct n m
      map_one' := by simp [characterProduct]
      map_mul' := by intro z w; simp [characterProduct, mul_zpow, Finset.prod_mul_distrib] }, by
    change ContMDiff (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) (𝓡 1) ∞ (characterProduct n m)
    unfold characterProduct
    have h (s : Finset (Fin n)) :
        ContMDiff (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) (𝓡 1) ∞
          (fun z : Coordinates n => ∏ i ∈ s, z i ^ m i) := by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using contMDiff_const
      | insert i s hi hs =>
        have hp : ContMDiff (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) (𝓡 1) ∞
            (fun z : Coordinates n => z i) := contMDiff_pi_iff.mp contMDiff_id i
        have hz : ContMDiff (ModelWithCorners.pi (fun _ : Fin n => 𝓡 1)) (𝓡 1) ∞
            (fun z : Coordinates n => z i ^ m i) := by
          cases hmi : m i with
          | ofNat k => simpa [hmi] using hp.pow k
          | negSucc k => simpa [hmi, zpow_negSucc] using (hp.pow (k + 1)).inv
        simp only [Finset.prod_insert hi]
        exact hz.mul hs
    exact h Finset.univ⟩
  map_zero' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    change characterProduct n 0 z = 1
    simp [characterProduct]
  map_add' := by
    intro a b
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    change characterProduct n (a + b) z = characterProduct n a z * characterProduct n b z
    simp [characterProduct, _root_.zpow_add, Finset.prod_mul_distrib]

private theorem characterProduct_coordinate {n : ℕ} (m : Fin n → ℤ) (i : Fin n) (z : Circle) :
    characterProduct n m (circleCoordinate i z) = z ^ m i := by
  unfold characterProduct
  rw [Finset.prod_eq_single i]
  · simp [circleCoordinate]
  · intro j _ hj
    simp [circleCoordinate, Pi.mulSingle_eq_of_ne hj]
  · simp

private theorem coordinateCharacters (n : ℕ) :
    ∃ c : (Fin n → ℤ) ≃+ Additive ↥(smoothCoordinateCharacters n),
      ∀ m z, (c m).toMul.val z = characterProduct n m z := by
  let F := characterFromExponents n
  have hpow (χ : Additive ↥(smoothCoordinateCharacters n)) (i : Fin n) :
      ∃! m : ℤ, ∀ z, χ.toMul.val (circleCoordinate i z) = z ^ m := by
    exact circleCharacterPower (χ.toMul.val.comp (circleCoordinate i))
      ((show ContMDiff _ (𝓡 1) ∞ χ.toMul.val from χ.toMul.prop).comp (circleCoordinate_smooth i))
  have hinj : Function.Injective F := by
    intro a b hab
    funext i
    obtain ⟨k, _, hk⟩ := hpow (F a) i
    have ha : a i = k := hk _ (characterProduct_coordinate a i)
    have hb : b i = k := hk _ (by rw [hab]; exact characterProduct_coordinate b i)
    exact ha.trans hb.symm
  have hsurj : Function.Surjective F := by
    intro χ
    choose k hk using fun i => (hpow χ i).exists
    refine ⟨k, ?_⟩
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    change characterProduct n k z = χ.toMul.val z
    have hz : (∏ i : Fin n, circleCoordinate i (z i)) = z := by
      funext j
      rw [Finset.prod_apply, Finset.prod_eq_single j]
      · simp [circleCoordinate]
      · intro i _ hij
        simp [circleCoordinate, Pi.mulSingle_eq_of_ne (Ne.symm hij)]
      · simp
    conv_rhs => rw [← hz, map_prod]
    exact Finset.prod_congr rfl (fun i _ => (hk i (z i)).symm)
  exact ⟨AddEquiv.ofBijective F ⟨hinj, hsurj⟩, fun _ _ => rfl⟩

theorem diagonalCharacters : diagonalCharactersType := by
  intro n _hn
  have hex : diagonalEquivType := GeoEleven.UnitaryDiagonal.diagonalEquiv
  obtain ⟨e, he, he', hv⟩ := hex n
  obtain ⟨c, hc⟩ := coordinateCharacters n
  let P := e.symm.monoidHomCongrLeft (N := Circle)
  let eχ : Additive ↥(smoothCoordinateCharacters n) ≃+ Additive ↥(smoothDiagonalCharacters n e) :=
    { toFun := fun f => Additive.ofMul ⟨P.symm f.toMul.val, by
        change P (P.symm f.toMul.val) ∈ smoothCoordinateCharacters n
        rw [P.apply_symm_apply]
        exact f.toMul.prop⟩
      invFun := fun f => Additive.ofMul ⟨P f.toMul.val, f.toMul.prop⟩
      left_inv := fun f => Subtype.ext (P.apply_symm_apply f.toMul.val)
      right_inv := fun f => Subtype.ext (P.symm_apply_apply f.toMul.val)
      map_add' := fun a b => Subtype.ext (P.symm.map_mul a.toMul.val b.toMul.val) }
  refine ⟨e, he, he', hv, c.trans eχ, ?_⟩
  intro m z
  change (c m).toMul.val (e.symm (e z)) = characterProduct n m z
  rw [e.symm_apply_apply, hc]

open Specs.GeoEleven.WeylDefs

private abbrev matrixOf {n : ℕ} := subgroupMatrixValValue (UValue n)

private theorem matrixOf_injective (n : ℕ) :
    Function.Injective (matrixOf (n := n)) :=
  (GeoEleven.MatrixModels.subgroupMatrixVal_isEmbedding (UValue n)).injective

private theorem diagonalCoordinates_separate {n : ℕ} {i j : Fin n}
    (h : ∀ z : Coordinates n, z i = z j) : i = j := by
  by_contra hij
  let z : Coordinates n := fun k => if k = i then -1 else 1
  have hh := congrArg (fun w : Circle => (w : ℂ)) (h z)
  norm_num [z, Ne.symm hij] at hh

private theorem diagonalCoordinates_permutation_injective {n : ℕ}
    {σ τ : Equiv.Perm (Fin n)} (h : ∀ z : Coordinates n, z ∘ σ.symm = z ∘ τ.symm) :
    σ = τ := by
  have hs : σ.symm = τ.symm := by
    apply Equiv.ext
    intro i
    exact diagonalCoordinates_separate (fun z => congrFun (h z) i)
  exact congrArg Equiv.symm hs

private theorem permMatrix_intertwines {n : ℕ} (σ : Equiv.Perm (Fin n))
    (z : Coordinates n) :
    permMatrixHom σ * matrixOf (diagonalCircleValue n z) =
      matrixOf (diagonalCircleValue n (z ∘ σ.symm)) * permMatrixHom σ := by
  ext i j
  change ((permMatrixHom σ : CMatrix n) * diagonal (fun k => (z k : ℂ))) i j =
    (diagonal (fun k => (z (σ.symm k) : ℂ)) * (permMatrixHom σ : CMatrix n)) i j
  rw [mul_diagonal, diagonal_mul]
  change ((σ⁻¹).permMatrix ℂ) i j * (z j : ℂ) =
    (z (σ.symm i) : ℂ) * ((σ⁻¹).permMatrix ℂ) i j
  by_cases h : σ.symm i = j
  · rw [h]
    exact mul_comm _ _
  · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, h]

private def permutationUnitary {n : ℕ} (σ : Equiv.Perm (Fin n)) : UValue n :=
  unitarySubgroupUnitsEquiv.symm ⟨permMatrixHom σ, by
    apply mem_unitaryGroup_iff'.mpr
    change ((σ⁻¹).permMatrix ℂ)ᴴ * (σ⁻¹).permMatrix ℂ = 1
    rw [conjTranspose_permMatrix, ← permMatrix_mul]
    simp⟩

private theorem permutationUnitary_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (z : Coordinates n) :
    permutationUnitary σ * diagonalCircleValue n z * (permutationUnitary σ)⁻¹ =
      diagonalCircleValue n (z ∘ σ.symm) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply matrixOf_injective n
  rw [map_mul, map_mul]
  exact permMatrix_intertwines σ z

private theorem mem_normalizer_of_coordinate_conjugation {n : ℕ}
    (g : UValue n) (σ : Equiv.Perm (Fin n))
    (hg : ∀ z : Coordinates n, g * diagonalCircleValue n z * g⁻¹ =
      diagonalCircleValue n (z ∘ σ.symm)) :
    g ∈ Subgroup.normalizer (diagonalTorusValue n : Set (UValue n)) := by
  rw [Subgroup.mem_normalizer_iff]
  intro x
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z ∘ σ.symm, (hg z).symm⟩
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ σ, ?_⟩
    have hh : g * diagonalCircleValue n (z ∘ σ) * g⁻¹ = diagonalCircleValue n z := by
      rw [hg]
      congr 1
      funext i
      simp
    exact mul_left_cancel (mul_right_cancel (hh.trans hz))

private theorem permutationUnitary_mem_normalizer {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutationUnitary σ ∈ Subgroup.normalizer (diagonalTorusValue n : Set (UValue n)) :=
  mem_normalizer_of_coordinate_conjugation _ σ (permutationUnitary_conj σ)

private theorem weylAction_faithful {n : ℕ} (hT : Specs.GeoEleven.TorusDefs.IsTorusValue (diagonalTorusValue n)) :
    Function.Injective (weylTorusActionValue hT) := by
  apply (injective_iff_map_eq_one _).mpr
  intro w hw
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ w
  apply (QuotientGroup.eq_one_iff _).mpr
  have hc : g.val ∈ Subgroup.centralizer (diagonalTorusValue n : Set (UValue n)) := by
    apply Subgroup.mem_centralizer_iff.mpr
    intro t ht
    have h := congrArg (fun f : MulAut (diagonalTorusValue n) => (f ⟨t, ht⟩).val) hw
    change (g : UValue n) * t * (g : UValue n)⁻¹ = t at h
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm
  have heq : Subgroup.centralizer (diagonalTorusValue n : Set (UValue n)) =
      diagonalTorusValue n := GeoEleven.UnitaryDiagonal.diagonalCentralizer n
  exact (congrArg (fun T : Subgroup (UValue n) => g.val ∈ T) heq).mp hc

/-- Each nonzero entry identifies an input coordinate with an output coordinate. -/
private theorem normalizer_permutation {n : ℕ}
    (hT : Specs.GeoEleven.TorusDefs.IsTorusValue (diagonalTorusValue n))
    (e : Coordinates n ≃* diagonalTorusValue n)
    (he : ∀ z, (e z).val = diagonalCircleValue n z)
    (w : WeylGroupValue (diagonalTorusValue n)) :
    ∃ σ : Equiv.Perm (Fin n), ∀ z, weylTorusActionValue hT w (e z) = e (z ∘ σ.symm) := by
  classical
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ w
  let M := matrixOf (g : UValue n)
  let f (z : Coordinates n) := e.symm (weylTorusActionValue hT (weylGroupMkValue _ g) (e z))
  have hentry (z : Coordinates n) (i j) :
      M i j * (z j : ℂ) = (f z i : ℂ) * M i j := by
    have ha : (g : UValue n) * diagonalCircleValue n z * (g : UValue n)⁻¹ =
        diagonalCircleValue n (f z) := by
      rw [← he z, ← he (f z)]
      change _ = (e (e.symm _)).val
      rw [e.apply_symm_apply]
      rfl
    have hm := congrArg (matrixOf (n := n)) ((mul_inv_eq_iff_eq_mul).mp ha)
    simp only [map_mul] at hm
    have hh := congrArg (fun B : CMatrix n => B i j) hm
    change (M * diagonal (fun k => (z k : ℂ))) i j =
      (diagonal (fun k => (f z k : ℂ)) * M) i j at hh
    simpa only [mul_diagonal, diagonal_mul] using hh
  have hrow (i : Fin n) : ∃ j, M i j ≠ 0 := by
    by_contra! hz
    have hh := congrArg (fun B : CMatrix n => B i i)
      (map_mul (matrixOf (n := n)) (g : UValue n) ((g : UValue n)⁻¹)).symm
    rw [mul_inv_cancel, map_one] at hh
    change (M * matrixOf ((g : UValue n)⁻¹)) i i = (1 : CMatrix n) i i at hh
    simp [mul_apply, hz] at hh
  have hcol (j : Fin n) : ∃ i, M i j ≠ 0 := by
    by_contra! hz
    have hh := congrArg (fun B : CMatrix n => B j j)
      (map_mul (matrixOf (n := n)) ((g : UValue n)⁻¹) (g : UValue n)).symm
    rw [inv_mul_cancel, map_one] at hh
    change (matrixOf ((g : UValue n)⁻¹) * M) j j = (1 : CMatrix n) j j at hh
    simp [mul_apply, hz] at hh
  have hcoord {i j} (hij : M i j ≠ 0) (z) : f z i = z j := by
    apply Subtype.ext
    exact (mul_right_cancel₀ hij ((mul_comm _ _).trans (hentry z i j))).symm
  choose τ hτ using hrow
  have hsurj : Function.Surjective τ := by
    intro j
    obtain ⟨i, hi⟩ := hcol j
    exact ⟨i, diagonalCoordinates_separate (fun z => (hcoord (hτ i) z).symm.trans (hcoord hi z))⟩
  let σ := Equiv.ofBijective τ ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  refine ⟨σ.symm, fun z => ?_⟩
  have hh : f z = z ∘ σ := funext fun i => hcoord (hτ i) z
  exact (e.apply_symm_apply _).symm.trans (congrArg e hh)

theorem diagonalWeyl : diagonalWeylType := by
  intro n _hn
  let hT : Specs.GeoEleven.TorusDefs.IsTorusValue (diagonalTorusValue n) :=
    (GeoEleven.UnitaryDiagonal.diagonalMaximal n).1
  have hex : diagonalEquivType := GeoEleven.UnitaryDiagonal.diagonalEquiv
  obtain ⟨e, _, _, he⟩ := hex n
  let lift (σ : Equiv.Perm (Fin n)) : WeylGroupValue (diagonalTorusValue n) :=
    weylGroupMkValue _ ⟨permutationUnitary σ, permutationUnitary_mem_normalizer σ⟩
  have hl (σ : Equiv.Perm (Fin n)) (z : Coordinates n) :
      weylTorusActionValue hT (lift σ) (e z) = e (z ∘ σ.symm) := by
    apply Subtype.ext
    change permutationUnitary σ * (e z).val * (permutationUnitary σ)⁻¹ = _
    rw [he, he, permutationUnitary_conj]
  have hf := weylAction_faithful hT
  let l : Equiv.Perm (Fin n) →* WeylGroupValue (diagonalTorusValue n) :=
    { toFun := lift
      map_one' := by
        apply hf
        apply MulEquiv.ext
        intro t
        obtain ⟨z, rfl⟩ := e.surjective t
        change weylTorusActionValue hT (lift 1) (e z) = weylTorusActionValue hT 1 (e z)
        rw [hl, map_one]
        rfl
      map_mul' := by
        intro σ τ
        apply hf
        apply MulEquiv.ext
        intro t
        obtain ⟨z, rfl⟩ := e.surjective t
        change weylTorusActionValue hT (lift (σ * τ)) (e z) =
          weylTorusActionValue hT (lift σ * lift τ) (e z)
        rw [map_mul, MulAut.mul_apply, hl, hl, hl]
        rfl }
  have hi : Function.Injective l := by
    intro σ τ hh
    apply diagonalCoordinates_permutation_injective
    intro z
    apply e.injective
    rw [← hl, ← hl]
    exact congrArg (fun w => weylTorusActionValue hT w (e z)) hh
  have hs : Function.Surjective l := by
    intro w
    obtain ⟨σ, hσ⟩ := normalizer_permutation hT e he w
    refine ⟨σ, hf ?_⟩
    apply MulEquiv.ext
    intro t
    obtain ⟨z, rfl⟩ := e.surjective t
    exact (hl σ z).trans (hσ z).symm
  let eq := (MulEquiv.ofBijective l ⟨hi, hs⟩).symm
  have ha (w : WeylGroupValue (diagonalTorusValue n)) (z : Coordinates n) :
      weylTorusActionValue hT w (e z) = e (z ∘ (eq w).symm) := by
    simpa only [show lift (eq w) = w from eq.symm_apply_apply w] using hl (eq w) z
  refine ⟨hT, e, eq, he, ha, ?_, ?_, ?_, ?_⟩
  · intro w m z
    rw [ha, e.symm_apply_apply, map_inv]
    unfold characterProduct
    apply Fintype.prod_equiv (eq w)
    intro k
    simp [Equiv.Perm.inv_def]
  · rintro rfl
    exact eq.injective.subsingleton
  · intro i j hij
    let p := pairEmbedding i j hij
    let g := unitaryBlock p signedSU2
    let σ := Equiv.swap i j
    have hσ (z : Coordinates n) : g * diagonalCircleValue n z * g⁻¹ =
        diagonalCircleValue n (z ∘ σ.symm) := block_reflection i j hij z
    let gn : Subgroup.normalizer (diagonalTorusValue n : Set (UValue n)) :=
      ⟨g, mem_normalizer_of_coordinate_conjugation g σ hσ⟩
    let w := weylGroupMkValue (diagonalTorusValue n) gn
    refine ⟨gn, extendBlock_entries p _, ?_⟩
    change eq w = σ
    apply diagonalCoordinates_permutation_injective
    intro z
    apply e.injective
    apply Subtype.ext
    rw [← ha w z, he]
    change g * (e z).val * g⁻¹ = _
    rw [he, hσ]
  · let S : Set (WeylGroupValue (diagonalTorusValue n)) := {a | (eq a).IsSwap}
    have himage : eq '' S = {σ | σ.IsSwap} := by
      ext σ
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ha
      · intro h
        exact ⟨eq.symm σ, by simpa [S] using h, eq.apply_symm_apply σ⟩
    have hm : (Subgroup.closure S).map eq.toMonoidHom = ⊤ := by
      rw [MonoidHom.map_closure]
      change Subgroup.closure (eq '' S) = ⊤
      rw [himage, Equiv.Perm.closure_isSwap]
    apply top_unique
    intro w _
    have hw : eq w ∈ (Subgroup.closure S).map eq.toMonoidHom := hm.symm ▸ Subgroup.mem_top _
    obtain ⟨v, hv, heq⟩ := hw
    exact (eq.injective heq) ▸ hv

end GeoEleven.C05
