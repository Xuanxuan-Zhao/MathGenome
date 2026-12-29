import MathGenome.Internal.Specs.D05.M11.Radicals

/-! R057-D05-215. Radicals for pairings between different spaces. -/
namespace Specs.NotesR057.D05.U215
open Module Matrix

def membership : Prop :=
  ∀ {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] (B : V →ₗ[K] W →ₗ[K] K),
    (∀ x, x ∈ LinearMap.ker B ↔ ∀ y, B x y = 0) ∧
    (∀ y, y ∈ LinearMap.ker B.flip ↔ ∀ x, B x y = 0)

def coordinates : Prop :=
  ∀ {K V W I J : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype I] [Fintype J]
    (e : Basis I K V) (f : Basis J K W) (B : V →ₗ[K] W →ₗ[K] K),
    let A : Matrix I J K := fun i j => B (e i) (f j)
    (LinearMap.ker B).map e.equivFun.toLinearMap = LinearMap.ker Aᵀ.mulVecLin ∧
    (LinearMap.ker B.flip).map f.equivFun.toLinearMap = LinearMap.ker A.mulVecLin

def sameBasis.{u,v} : Prop :=
  Specs.D05.M11.Radicals.left_coordinates.{u,v} ∧ Specs.D05.M11.Radicals.right_coordinates.{u,v}

def rectangularExample : Prop :=
  ∀ (K : Type*) [Field K], ∃ B : K →ₗ[K] (K × K) →ₗ[K] K,
    (∀ x y, B x y = x * y.1) ∧ LinearMap.ker B = ⊥ ∧
    LinearMap.ker B.flip = Submodule.span K {(0, 1)}

end Specs.NotesR057.D05.U215
