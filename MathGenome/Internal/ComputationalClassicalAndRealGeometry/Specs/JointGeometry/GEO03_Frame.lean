import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO03_Projective
import Mathlib.LinearAlgebra.Projectivization.Independence

namespace JointGeometry.FrameSpec

set_option linter.checkUnivs false

def isFrameType :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ},
    (Fin (n + 2) → Projectivization F V) → Prop

/-- An ordered frame in projective dimension `n ≥ 1`. Each embedding selects
`n + 1` of the `n + 2` indices. Projective independence means independence of
vector representatives and is invariant under rescaling them. -/
def IsFrame : isFrameType := by
  intro F V _ _ _ n p
  exact 1 ≤ n ∧ Module.finrank F V = n + 1 ∧
    ∀ i : Fin (n + 1) ↪ Fin (n + 2), Projectivization.Independent (p ∘ i)

def isCollineationType :=
  ∀ {F V : Type*} [Field F] [AddCommGroup V] [Module F V],
    (Projectivization F V ≃ Projectivization F V) → Prop

/-- A point equivalence carrying each entire projective line onto a projective line. -/
def IsCollineation : isCollineationType := by
  intro F V _ _ _ f
  exact ∀ U : Submodule F V, ProjectiveSpec.IsLine U →
    ∃ W : Submodule F V, ProjectiveSpec.IsLine W ∧
      f '' ProjectiveSpec.pointSet U = ProjectiveSpec.pointSet W

def lineValueType := ∀ (F : Type*) [Field F], Type _

/-- The extended field of values on the projective line, with `none` at infinity. -/
def LineValue : lineValueType := fun F _ => Option F

def linePointType := ∀ {F : Type*} [Field F],
  LineValue F → Projectivization F (Fin 2 → F)

/-- Homogeneous coordinates on the projective line in the order `[1:t]` and `[0:1]`. -/
def linePoint : linePointType := by
  intro F _ t
  cases t with
  | none =>
    exact Projectivization.mk F ![0, 1] (by
      intro h
      exact one_ne_zero (congrFun h (1 : Fin 2)))
  | some t =>
    exact Projectivization.mk F ![1, t] (by
      intro h
      exact one_ne_zero (congrFun h (0 : Fin 2)))

def linePointBijective : Prop :=
  ∀ {F : Type*} [Field F], Function.Bijective (@linePoint F _)

end JointGeometry.FrameSpec
