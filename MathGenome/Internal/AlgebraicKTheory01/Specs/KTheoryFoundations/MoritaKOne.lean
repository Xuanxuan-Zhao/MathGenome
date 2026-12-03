import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.ProjectiveAutomorphismClass
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.MatrixCornerEquivalence
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! The Morita isomorphism on stable `K₁` and its matrix-ring specialization (B08). -/

noncomputable section

universe u v w x

namespace KTheoryFoundations.Specs.MoritaKOne

open CategoryTheory MulOpposite
open AbsoluteKOne (KOne)
open MatrixCorner (MatrixRing cornerVal)
open ProjectiveAutomorphismClass (automorphismClass)
open StableLinear (FiniteGL StableGL blockGL ofFinite columnEquiv)

variable {R : Type u} {S : Type v} [Ring R] [Ring S]

/-- The linear automorphism obtained by applying a functor of right module categories. -/
def transport (F : RightModuleCat.{u,w} R ⥤ RightModuleCat.{v,x} S)
    {P : RightModuleCat.{u,w} R} (a : P ≃ₗ[Rᵐᵒᵖ] P) :
    F.obj P ≃ₗ[Sᵐᵒᵖ] F.obj P :=
  (F.mapIso a.toModuleIso).toLinearEquiv

/-- The group isomorphism acts on every finite projective automorphism by transport. -/
def Induced (F : RightModuleCat.{u,w} R ⥤ RightModuleCat.{v,x} S)
    (k : Additive (KOne R) ≃+ Additive (KOne S)) : Prop :=
  ∃ h : ∀ P : FiniteProjective.{u,w} R, IsFiniteProjective S (F.obj P.obj),
    ∀ (P : FiniteProjective.{u,w} R) (a : P.obj ≃ₗ[Rᵐᵒᵖ] P.obj),
      letI : Module.Finite Rᵐᵒᵖ P.obj := P.property.1
      letI : Module.Projective Rᵐᵒᵖ P.obj := P.property.2
      letI : Module.Finite Sᵐᵒᵖ (F.obj P.obj) := (h P).1
      letI : Module.Projective Sᵐᵒᵖ (F.obj P.obj) := (h P).2
      k (automorphismClass a) = automorphismClass (transport F a)

/-- An arbitrary equivalence of right module categories induces the specified isomorphism. -/
def MoritaInvariance : Prop :=
  ∀ {R : Type u} {S : Type v} [Ring R] [Ring S]
    (E : RightModuleCat.{u,max u w} R ≌ RightModuleCat.{v,max v x} S),
    ∃ k : Additive (KOne R) ≃+ Additive (KOne S), Induced E.functor k

/-- The block entries are indexed in row-major order by `finProdFinEquiv`. -/
def expand (R : Type u) [Ring R] (n m : ℕ) :
    FiniteGL (MatrixRing R n) m ≃* FiniteGL R (m * n) :=
  Units.mapEquiv (((Matrix.compRingEquiv (Fin m) (Fin n) R).trans
    (Matrix.reindexRingEquiv R finProdFinEquiv)).toMulEquiv)

def ExpansionEntries : Prop :=
  ∀ (R : Type u) [Ring R] (n m : ℕ) (g : FiniteGL (MatrixRing R n) m)
    (i j : Fin m) (a b : Fin n),
    (expand R n m g).val (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      g.val i j a b

/-- Stabilizing by one matrix-ring coordinate adds `n` scalar coordinates. -/
def ExpansionStabilization : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n] {m m' : ℕ} (h : m ≤ m')
    (g : FiniteGL (MatrixRing R n) m),
    expand R n m' (blockGL h g) =
      blockGL (Nat.mul_le_mul_right n h) (expand R n m g)

/-- The corner of each finite free module is identified by reading the first column
of every block. In these coordinates the transported automorphism acts by expansion. -/
def CornerFreeComparison : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n] (m : ℕ),
    let F := (MatrixCorner.equivalence.{u,u} R n).functor
    let P := (freeColumns (MatrixRing R n) m).obj
    ∃ b : F.obj P ≃ₗ[Rᵐᵒᵖ] (freeColumns R (m * n)).obj,
      (∀ (z : F.obj P) (i : Fin m) (a : Fin n),
        b z (finProdFinEquiv (i, a)) = cornerVal z i a 0) ∧
      ∀ g : FiniteGL (MatrixRing R n) m,
        (transport F (columnEquiv (MatrixRing R n) m g)).trans b =
          b.trans (columnEquiv R (m * n) (expand R n m g))

/-- Block expansion induces a stable group isomorphism, and its abelianization
is the map on `K₁` induced by the right-module corner equivalence. -/
def CornerStableComparison : Prop :=
  ∀ (R : Type u) [Ring R] (n : ℕ) [NeZero n],
    ∃ E : StableGL (MatrixRing R n) ≃* StableGL R,
      (∀ (m : ℕ) (g : FiniteGL (MatrixRing R n) m),
        E (ofFinite m g) = ofFinite (m * n) (expand R n m g)) ∧
      Induced (MatrixCorner.equivalence.{u,u} R n).functor
        E.abelianizationCongr.toAdditive

end KTheoryFoundations.Specs.MoritaKOne
