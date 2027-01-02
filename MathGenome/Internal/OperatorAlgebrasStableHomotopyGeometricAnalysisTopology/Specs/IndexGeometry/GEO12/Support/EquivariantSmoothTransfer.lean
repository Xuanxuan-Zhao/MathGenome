import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.EquivariantIndex
import Mathlib.LinearAlgebra.Eigenspace.Basic

noncomputable section
namespace IndexGeometry.GEO12.Equivariant
open ExpandedFA.Fredholm
variable {G X Y E F : Type} [Group G] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

structure RegularModel (G : Type) [Group G] (P : X →ₗ[ℂ] Y)
    (T : E →L[ℂ] F) where
  src : Representation ℂ G X
  dst : Representation ℂ G Y
  A : Action G E
  B : Action G F
  i : X →ₗ[ℂ] E
  j : Y →ₗ[ℂ] F
  injI : Function.Injective i
  injJ : Function.Injective j
  denseI : DenseRange i
  denseJ : DenseRange j
  equivI : ∀ g x, i (src g x) = A g (i x)
  equivJ : ∀ g y, j (dst g y) = B g (j y)
  extend : ∀ x, T (i x) = j (P x)
  fred : IsFredholm T
  inter : Intertwines A B T
  regular : ∀ x, T x ∈ LinearMap.range j → x ∈ LinearMap.range i

namespace RegularModel
variable {P : X →ₗ[ℂ] Y} {T : E →L[ℂ] F} (M : RegularModel G P T)

lemma commutes (g : G) (x : X) : P (M.src g x) = M.dst g (P x) := by
  apply M.injJ
  rw [← M.extend, M.equivI, M.inter, M.extend, M.equivJ]

def onKer (g : G) : Module.End ℂ (LinearMap.ker P) :=
  (M.src g).restrict (p := LinearMap.ker P) (q := LinearMap.ker P) (by
    intro x hx
    change P (M.src g x) = 0
    rw [M.commutes, show P x = 0 from hx, map_zero])

def onCoker (g : G) : Module.End ℂ (Y ⧸ LinearMap.range P) :=
  (LinearMap.range P).liftQ ((LinearMap.range P).mkQ.comp (M.dst g)) (by
    rintro _ ⟨x,rfl⟩
    change (LinearMap.range P).mkQ (M.dst g (P x)) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact ⟨_, M.commutes g x⟩)

def smoothIndex (g : G) (z : ℂ) : ℤ :=
  (Module.finrank ℂ (Module.End.eigenspace (M.onKer g) z) : ℤ) -
    Module.finrank ℂ (Module.End.eigenspace (M.onCoker g) z)
end RegularModel

namespace Spec
def smoothComparison : Prop :=
  ∀ {G X Y E F : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {P : X →ₗ[ℂ] Y} {T : E →L[ℂ] F} (M : RegularModel G P T),
    (∃ e : LinearMap.ker P ≃ₗ[ℂ] T.ker,
      ∀ g x, e (M.onKer g x) = kernelRep M.inter g (e x)) ∧
    (∃ e : (Y ⧸ LinearMap.range P) ≃ₗ[ℂ] T.adjoint.ker,
      ∀ g x, e (M.onCoker g x) = kernelRep M.inter.adjoint g (e x)) ∧
    M.smoothIndex = index M.A M.B T M.fred M.inter

/-- Unbundled D01.02 maps and exterior conditions, independent of its implementation. -/
def smoothTransfer : Prop :=
  ∀ {G X Y E F U V H K : Type} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P : X →ₗ[ℂ] Y} {T : E →L[ℂ] F} {Q : U →ₗ[ℂ] V} {S : H →L[ℂ] K}
    (M : RegularModel G P T) (N : RegularModel G Q S)
    (a : X →ₗ[ℂ] U) (c : Y →ₗ[ℂ] V) (b : U →ₗ[ℂ] X) (d : V →ₗ[ℂ] Y),
    (∀ x, Q (a x) = c (P x)) → (∀ u, P (b u) = d (Q u)) →
    (∀ g x, a (M.src g x) = N.src g (a x)) →
    (∀ g y, c (M.dst g y) = N.dst g (c y)) →
    (∀ x, P x = 0 → b (a x) = x) → (∀ y, y - d (c y) ∈ LinearMap.range P) →
    (∀ u, Q u = 0 → a (b u) = u) → (∀ v, v - c (d v) ∈ LinearMap.range Q) →
    index M.A M.B T M.fred M.inter = index N.A N.B S N.fred N.inter
end Spec
end IndexGeometry.GEO12.Equivariant
