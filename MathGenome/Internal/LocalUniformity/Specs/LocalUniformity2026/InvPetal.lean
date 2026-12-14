import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvRankAlgebra

namespace LocalUniformity.InvPetalSpec

open InvRankDataSpec.Filtration
open LieAlgebrasAndRepresentations.NilpotentBCH (Word)

noncomputable section

universe u v

section Directions

variable {V : Type v} [AddCommGroup V] [Module ℝ V]

/-- The first-coordinate image of the four-copy subspace. -/
def firstImage (J : Submodule ℝ (Fin 4 → V)) : Submodule ℝ V :=
  J.map (LinearMap.proj 0)

/-- The directions admitting a lift supported in the first coordinate. -/
def petalSpace (J : Submodule ℝ (Fin 4 → V)) : Submodule ℝ V :=
  J.comap (LinearMap.single ℝ (fun _ : Fin 4 => V) 0)

/-- First-coordinate directions admitting a lift supported in coordinates zero and (c). -/
def twoCoordinateImage (J : Submodule ℝ (Fin 4 → V)) (c : Fin 4) : Submodule ℝ V where
  carrier := {x | ∃ y : V, Pi.single (0 : Fin 4) x + Pi.single c y ∈ J}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x x' ⟨y, hy⟩ ⟨y', hy'⟩
    exact ⟨y + y', by simpa [Pi.single_add, add_add_add_comm] using J.add_mem hy hy'⟩
  smul_mem' := by
    rintro a x ⟨y, hy⟩
    exact ⟨a • y, by simpa [smul_add, Pi.single_smul] using J.smul_mem a hy⟩

/-- The directions admitting both lift patterns from the paper. -/
def doubleSpace (J : Submodule ℝ (Fin 4 → V)) : Submodule ℝ V :=
  twoCoordinateImage J 3 ⊓ twoCoordinateImage J 2

def firstImageType := type_of% @firstImage.{v}
def petalSpaceType := type_of% @petalSpace.{v}
def doubleSpaceType := type_of% @doubleSpace.{v}

end Directions

/-- Bounded rational spanning vectors in the indicated coordinates. A basis can be
selected from these vectors, with the same height. -/
def BoundedRational {ι : Type v} (M : ℕ) (S : Submodule ℝ (ι → ℝ)) : Prop :=
  Submodule.span ℝ
    {x | x ∈ S ∧ ∃ q : ι → ℚ, (∀ a, RationalOpsSpec.height (q a) ≤ M) ∧
      x = fun a => (q a : ℝ)} = S

def splittingStatement : Prop :=
  ∃ C : ℕ, ∀ (d M : ℕ) (J : Submodule ℝ (Fin 4 → Fin d → ℝ)), 1 ≤ M →
    BoundedRational M (J.map (LinearEquiv.curry ℝ ℝ (Fin 4) (Fin d)).symm.toLinearMap) →
    let P := petalSpace J
    let D := doubleSpace J
    let W := firstImage J
    let H := GridsSpec.budget (16 * (d + 1)) M C
    P ≤ D ∧ D ≤ W ∧ BoundedRational H P ∧ BoundedRational H D ∧ BoundedRational H W ∧
      ∃ L U : Submodule ℝ (Fin d → ℝ), Disjoint L P ∧ L ⊔ P = D ∧
        Disjoint U D ∧ U ⊔ D = W ∧ BoundedRational H L ∧ BoundedRational H U

def slots {l : ℕ} : Word (Fin l) → List (Fin l)
  | .letter j => [j]
  | .bracket a b => slots a ++ slots b

def weighted {G : NilpotentLieGroup.{u,v}} {l : ℕ} (w : Fin l → ℕ) (x : Fin l → G.Algebra) :
    Word (Fin l) → InvRankAlgebraSpec.WeightedWord G
  | .letter j => .letter (w j, x j)
  | .bracket a b => .bracket (weighted w x a) (weighted w x b)

variable {G : NilpotentLieGroup.{u,v}} {t l : ℕ}

/-- Evaluation in the last bracket layer on arbitrary representatives of the quotient inputs. -/
def lastEval (F : FilteredLieGroup G t) (w : Fin l → ℕ) (b : Word (Fin l))
    (x : ∀ j, lieLayerSpace F (w j))
    (hx : b.eval (k := ℝ) (fun j => (x j : G.Algebra)) ∈ lastBracketSpace F l) :
    lastBracketSpace F l :=
  ⟨_, hx⟩

/-- The signed bracket identity of the four copies. The list condition assigns
each input slot to exactly one leaf. -/
def SignedNull (F : FilteredLieGroup G t)
    (J : ∀ i, Submodule ℝ (Fin 4 → CoefficientSpace F i))
    (η : lastBracketSpace F l →ₗ[ℝ] ℝ) : Prop :=
  ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
    ∀ (b : Word (Fin l)), (slots b).Perm (List.finRange l) →
    ∀ (x : ∀ (c : Fin 4) j, lieLayerSpace F (w j)),
      (∀ j, (fun c => coefficientProjection F (w j) (x c j)) ∈ J (w j)) →
      ∀ (hx : ∀ c : Fin 4,
        b.eval (k := ℝ) (fun j => (x c j : G.Algebra)) ∈ lastBracketSpace F l),
        η (lastEval F w b (x 0) (hx 0)) + η (lastEval F w b (x 1) (hx 1)) -
          η (lastEval F w b (x 2) (hx 2)) - η (lastEval F w b (x 3) (hx 3)) = 0

def signedNullType := type_of% @SignedNull.{u,v}

def vanishingStatement : Prop :=
  ∀ (G : NilpotentLieGroup.{u,v}) (t l : ℕ) (F : FilteredLieGroup G t),
    0 < l → RankAtMost F l →
    ∀ (J : ∀ i, Submodule ℝ (Fin 4 → CoefficientSpace F i))
      (η : lastBracketSpace F l →ₗ[ℝ] ℝ), SignedNull F J η →
    ∀ (w : Fin l → ℕ), (∀ j, 0 < w j) → (∑ j, w j) = t →
    ∀ (b : Word (Fin l)), (slots b).Perm (List.finRange l) →
    ∀ (x : ∀ j, lieLayerSpace F (w j)),
      (∀ j, coefficientProjection F (w j) (x j) ∈ firstImage (J (w j))) →
      ((∃ j, coefficientProjection F (w j) (x j) ∈ petalSpace (J (w j))) ∨
        (∃ j k, j ≠ k ∧ coefficientProjection F (w j) (x j) ∈ doubleSpace (J (w j)) ∧
          coefficientProjection F (w k) (x k) ∈ doubleSpace (J (w k)))) →
      ∃ hx : b.eval (k := ℝ) (fun j => (x j : G.Algebra)) ∈ lastBracketSpace F l,
        η (lastEval F w b x hx) = 0

end

end LocalUniformity.InvPetalSpec
