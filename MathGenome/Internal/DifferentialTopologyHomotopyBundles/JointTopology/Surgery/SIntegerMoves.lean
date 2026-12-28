import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SIntegerMoves
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.DeterminantReductionPivots
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.EuclideanDomain.Int

noncomputable section
namespace JointTopology.Surgery.Whitehead
open KTheoryFoundations
open scoped MonoidAlgebra
universe u
variable {G : Type u} [Group G] {n : ℕ}

private def BothSides (B : FiniteGL ℤ[G] n) : Prop :=
  ∀ A : FiniteGL ℤ[G] n,
    reduction (G := G) ⟨n, A⟩ ⟨n, B * A⟩ ∧
    reduction (G := G) ⟨n, A⟩ ⟨n, A * B⟩

private theorem bothSides_generator {B : FiniteGL ℤ[G] n} (h : generator B) :
    BothSides B := by
  intro A
  exact ⟨Relation.ReflTransGen.single (.inl ⟨B, h, .inl rfl⟩),
    Relation.ReflTransGen.single (.inl ⟨B, h, .inr rfl⟩)⟩

private theorem bothSides_elementary {B : FiniteGL ℤ[G] n}
    (h : B ∈ FiniteElementarySubgroup ℤ[G] n) : BothSides B := by
  unfold FiniteElementarySubgroup KTheoryFoundations.Specs.ElementaryGroups.FiniteElementarySubgroup at h
  induction h using Subgroup.closure_induction'' with
  | mem x hx =>
    obtain ⟨i,j,hij,a,rfl⟩ := hx
    exact bothSides_generator (.inr (.inr ⟨i,j,hij,a,rfl⟩))
  | inv_mem x hx =>
    obtain ⟨i,j,hij,a,rfl⟩ := hx
    rw [finiteTransvection_inv]
    exact bothSides_generator (.inr (.inr ⟨i,j,hij,-a,rfl⟩))
  | one =>
    intro A
    rw [one_mul, mul_one]
    exact ⟨.refl, .refl⟩
  | mul x y _ _ hx hy =>
    intro A
    rw [mul_assoc x y A, ← mul_assoc A x y]
    exact ⟨Relation.ReflTransGen.trans (hy A).1 (hx _).1,
      Relation.ReflTransGen.trans (hx A).2 (hy _).2⟩

private theorem single_cast (z : ℤ) :
    MonoidAlgebra.single (1 : G) z = (z : ℤ[G]) := by
  rw [MonoidAlgebra.intCast_def, Int.cast_id]

/-- The indices in s are the only ones still needing sign corrections. -/
private theorem clearSigns (d : Fin n → ℤˣ) (s : Finset (Fin n))
    (A : FiniteGL ℤ[G] n)
    (h : A.val = Matrix.diagonal (fun i => if i ∈ s then ((d i : ℤ) : ℤ[G]) else 1)) :
    reduction (G := G) ⟨n,A⟩ ⟨n,1⟩ := by
  induction s using Finset.induction_on generalizing A with
  | empty =>
    have e : A = 1 := by
      apply Units.ext
      simpa [Matrix.diagonal_one] using h
    rw [e]
    exact .refl
  | @insert i s hi ih =>
    let B : FiniteGL ℤ[G] n := WhiteheadGroup.signedBasisChange G i (d i, 1)
    have hb : generator B := .inl ⟨i, (d i, 1), rfl⟩
    refine Relation.ReflTransGen.trans (bothSides_generator hb A).2 (ih (A * B) ?_)
    change A.val * (WhiteheadGroup.signedBasisChange G i (d i, 1)).val = _
    rw [h, WhiteheadGroup.signedBasisChange_val, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    by_cases hj : j = i
    · subst j
      rw [single_cast]
      rcases Int.units_eq_one_or (d i) with e | e <;> simp [hi, e]
    · simp [hj]

theorem integerReduction (G : Type u) [Group G] {n : ℕ} (A : FiniteGL ℤ n) :
    reduction (G := G) ⟨n, FiniteGL.map (Int.castRingHom ℤ[G]) n A⟩ ⟨n, 1⟩ := by
  obtain ⟨L,C,d,hL,hC,hd⟩ :=
    DeterminantReductionPivots.euclideanDiagonalReduction ℤ n A
  let f := Int.castRingHom ℤ[G]
  let F := FiniteGL.map f n
  have mapped (X : FiniteGL ℤ n) (hx : X ∈ FiniteElementarySubgroup ℤ n) :
      BothSides (F X) :=
    bothSides_elementary (FiniteGL.map_finiteElementarySubgroup f n
      (Subgroup.mem_map_of_mem (FiniteGL.map f n) hx))
  refine Relation.ReflTransGen.trans ((mapped L hL) (F A)).1 ?_
  refine Relation.ReflTransGen.trans ((mapped C hC) (F L * F A)).2 ?_
  rw [← map_mul, ← map_mul]
  apply clearSigns d Finset.univ
  apply Matrix.ext
  intro i j
  rw [show F = FiniteGL.map f n from rfl, FiniteGL.map_apply, hd]
  by_cases hij : i = j <;> simp [hij, f]

theorem trivialGroupReduction {G : Type u} [Group G] [Subsingleton G] {n : ℕ}
    (A : FiniteGL ℤ[G] n) : reduction (G := G) ⟨n, A⟩ ⟨n, 1⟩ := by
  let e : ℤ[G] ≃+* ℤ := MonoidAlgebra.uniqueRingEquiv G
  let B := FiniteGL.map e.toRingHom n A
  have h : FiniteGL.map (Int.castRingHom ℤ[G]) n B = A := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change ((e (A.val i j) : ℤ) : ℤ[G]) = A.val i j
    rw [← single_cast, ← MonoidAlgebra.uniqueRingEquiv_symm_apply]
    exact e.symm_apply_apply _
  exact h ▸ integerReduction G B

end JointTopology.Surgery.Whitehead
