import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SWhiteheadMoves

noncomputable section
namespace JointTopology.Surgery.Whitehead
open KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {n : ℕ}

theorem matrixClass_mul (A B : FiniteGL ℤ[G] n) :
    matrixClass (A * B) = matrixClass A * matrixClass B := by
  simp only [matrixClass, map_mul]

theorem matrixClass_signed (G : Type u) [Group G] (i : Fin n) (a : ℤˣ × G) :
    matrixClass (WhiteheadGroup.signedBasisChange G i a) = 1 := by
  rw [matrixClass, WhiteheadGroup.signedBasisChange_class, WhiteheadGroup.mk_signedClass]

theorem matrixClass_transvection (i j : Fin n) (h : i ≠ j) (a : ℤ[G]) :
    matrixClass (finiteTransvection i j h a) = 1 := by
  have he : StableGL.ofFinite n (finiteTransvection i j h a) ∈ ElementarySubgroup ℤ[G] :=
    mem_elementarySubgroup.mpr ⟨n, _, finiteTransvection_mem i j h a, rfl⟩
  have hk : KOne.of (StableGL.ofFinite n (finiteTransvection i j h a)) = 1 := by
    apply (KOne.equivElementaryQuotient ℤ[G]).injective
    rw [KOne.equivElementaryQuotient_of, map_one]
    rw [QuotientGroup.eq_one_iff]
    exact he
  rw [matrixClass, hk, map_one]

private theorem swap_factor (G : Type u) [Group G] (i j : Fin n) (h : i ≠ j) :
    permutation G (Equiv.swap i j) =
      finiteTransvection i j h 1 * (finiteTransvection j i h.symm (-1) *
      (finiteTransvection i j h 1 * WhiteheadGroup.signedBasisChange G i (-1, 1))) := by
  apply Units.ext
  apply Matrix.ext
  intro r c
  change ((Equiv.swap i j)⁻¹ : Equiv.Perm (Fin n)).permMatrix ℤ[G] r c = _
  have hs : MonoidAlgebra.single (1 : G) (-1 : ℤ) = (-1 : ℤ[G]) := by
    rw [MonoidAlgebra.single_neg]; rfl
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_apply,
    Pi.single_apply, Units.val_mul, finiteTransvection_val, WhiteheadGroup.signedBasisChange_val,
    Units.val_neg, Units.val_one, hs, add_mul, one_mul, Matrix.add_apply]
  by_cases ri : r = i
  · subst r
    by_cases ci : c = i <;> by_cases cj : c = j <;>
      simp [h, h.symm, ci, cj, eq_comm (b := c)]
  by_cases rj : r = j
  · subst r
    by_cases ci : c = i <;> by_cases cj : c = j <;>
      simp [h, h.symm, ci, cj, eq_comm (b := c)]
  simp [ri, Ne.symm ri, rj, Equiv.swap_apply_of_ne_of_ne ri rj,
    Matrix.diagonal_apply, eq_comm (a := c)]

theorem matrixClass_permutation (G : Type u) [Group G] (σ : Equiv.Perm (Fin n)) :
    matrixClass (permutation G σ) = 1 := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => simp only [permutation, map_one, matrixClass]
  | swap_mul f i j h ih =>
    rw [permutation, map_mul]
    change matrixClass (permutation G (Equiv.swap i j) * permutation G f) = 1
    rw [swap_factor G i j h]
    simp only [matrixClass_mul, matrixClass_transvection, matrixClass_signed, ih, one_mul]

theorem matrixClass_generator {B : FiniteGL ℤ[G] n} (h : generator B) :
    matrixClass B = 1 := by
  rcases h with ⟨i, a, rfl⟩ | ⟨σ, rfl⟩ | ⟨i, j, hij, a, rfl⟩
  · exact matrixClass_signed G i a
  · exact matrixClass_permutation G σ
  · exact matrixClass_transvection i j hij a

theorem matrixClass_move {X Y : Stage G} (h : move X Y) :
    matrixClass X.2 = matrixClass Y.2 := by
  rcases h with ⟨B, hb, rfl | rfl⟩ | ⟨m, hm, rfl⟩
  · simp only [matrixClass_mul, matrixClass_generator hb, one_mul]
  · simp only [matrixClass_mul, matrixClass_generator hb, mul_one]
  · simp only [matrixClass, StableGL.ofFinite_blockGL]

theorem matrixClass_reduction {X Y : Stage G} (h : reduction X Y) :
    matrixClass X.2 = matrixClass Y.2 := by
  induction h with
  | refl => rfl
  | tail _ step ih => exact ih.trans (matrixClass_move step)

theorem matrixClass_eq_one_of_reducesToIdentity {A : FiniteGL ℤ[G] n}
    (h : reducesToIdentity A) : matrixClass A = 1 := by
  obtain ⟨m, hm⟩ := h
  exact (matrixClass_reduction hm).trans (by simp only [matrixClass, map_one])

end JointTopology.Surgery.Whitehead
