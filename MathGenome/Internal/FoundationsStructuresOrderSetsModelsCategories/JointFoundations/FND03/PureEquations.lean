import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PureEquations
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.Int.Basic

namespace JointFoundations.FND03
open Module

variable {G : Type*} [AddCommGroup G] {D : AddSubgroup G}

private lemma pureInt (h : Pure D) (a : ℤ) (g : G) (hg : a • g ∈ D) :
    ∃ d : D, a • (d : G) = a • g := by
  cases a with
  | ofNat n =>
    change (n : ℤ) • g ∈ D at hg
    change ∃ d : D, (n : ℤ) • (d : G) = (n : ℤ) • g
    simp only [natCast_zsmul] at hg ⊢
    cases n with
    | zero => exact ⟨0, by simp⟩
    | succ n => exact h _ (Nat.succ_pos n) g hg
  | negSucc n =>
    have he : Int.negSucc n = -(↑(n.succ) : ℤ) := by simp [Int.negSucc_eq]
    rw [he, neg_smul, natCast_zsmul] at hg
    obtain ⟨d, hd⟩ := h _ (Nat.succ_pos n) g (D.neg_mem_iff.mp hg)
    exact ⟨d, by simp only [he, neg_smul, natCast_zsmul, hd]⟩

private lemma eval_basis {J : Type*} [Fintype J] {M : Type*} [AddCommGroup M]
    (L : (J → ℤ) →ₗ[ℤ] M) (v : J → ℤ) :
    ∑ j, v j • L (Pi.basisFun ℤ J j) = L v := by
  simpa only [Pi.basisFun_repr, map_sum, map_smul] using
    congrArg L ((Pi.basisFun ℤ J).sum_repr v)

theorem pureEquations (D : AddSubgroup G) (h : Pure D)
    {I J : Type*} [Finite I] [Fintype J] (A : I → J → ℤ) (b : I → D)
    (sol : ∃ x : J → G, ∀ i, ∑ j, A i j • x j = (b i : G)) :
    ∃ y : J → D, ∀ i, ∑ j, A i j • y j = b i := by
  classical
  obtain ⟨x, hx⟩ := sol
  let B := Pi.basisFun ℤ J
  let L := B.constr ℤ x
  have hL (i : I) : L (A i) = (b i : G) := by
    rw [← eval_basis]
    simpa only [L, B, Basis.constr_basis] using hx i
  -- Diagonalize the submodule of all rows whose evaluation lies in D.
  let N := D.toIntSubmodule.comap L
  obtain ⟨n, s⟩ := N.smithNormalForm B
  have lift (i : Fin n) : ∃ d : D, s.a i • (d : G) = s.a i • L (s.bM (s.f i)) := by
    apply pureInt h
    have hi : L (s.bN i : J → ℤ) ∈ D := (s.bN i).property
    rwa [s.snf, map_smul] at hi
  choose d hd using lift
  let T := s.bM.constr ℤ (Function.extend s.f d (fun _ => (0 : D)))
  let incl := D.subtype.toIntLinearMap
  have agree : (incl.comp T).comp N.subtype = L.comp N.subtype := by
    apply s.bN.ext
    intro i
    change incl (T (s.bN i : J → ℤ)) = L (s.bN i : J → ℤ)
    rw [s.snf, map_smul, map_smul, map_smul]
    simp only [T, Basis.constr_basis, s.f.injective.extend_apply]
    exact hd i
  refine ⟨fun j => T (B j), fun i => ?_⟩
  rw [show B = Pi.basisFun ℤ J from rfl, eval_basis]
  apply Subtype.ext
  have hi : A i ∈ N := by
    change L (A i) ∈ D
    rw [hL]
    exact (b i).property
  exact (LinearMap.congr_fun agree ⟨A i, hi⟩).trans (hL i)

end JointFoundations.FND03
