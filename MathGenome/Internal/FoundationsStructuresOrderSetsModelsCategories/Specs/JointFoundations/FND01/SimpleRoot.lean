import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial IntermediateField
namespace Specs.JointFoundations.FND01
universe u v w

def simpleRoot : Prop :=
  ∀ {F : Type u} [Field F] (p : F[X]), p.Monic → Irreducible p → 0 < p.natDegree →
    IsField (AdjoinRoot p) ∧
    aeval (AdjoinRoot.root p) p = 0 ∧
    Algebra.adjoin F ({AdjoinRoot.root p} : Set (AdjoinRoot p)) = ⊤ ∧
    ∃ B : PowerBasis F (AdjoinRoot p), B.gen = AdjoinRoot.root p ∧ B.dim = p.natDegree

def simpleEvaluation : Prop :=
  ∀ {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    (p : F[X]) (a : K), IsAlgebraic F a → minpoly F a = p →
    ∃ e : AdjoinRoot p ≃ₐ[F] F⟮a⟯, e (AdjoinRoot.root p) = AdjoinSimple.gen F a ∧
      ∀ q : F[X], (e (AdjoinRoot.mk p q) : K) = aeval a q

def simpleEmbedding : Prop :=
  ∀ {F : Type u} [Field F] {K : Type v} [Field K] [Algebra F K]
    {E : Type w} [Field E] (p : F[X]) (a : K), IsAlgebraic F a → minpoly F a = p →
    ∀ (σ : F →+* E) (b : E), (p.map σ).IsRoot b →
      ∃! τ : F⟮a⟯ →+* E, τ.comp (algebraMap F F⟮a⟯) = σ ∧ τ (AdjoinSimple.gen F a) = b

end Specs.JointFoundations.FND01
