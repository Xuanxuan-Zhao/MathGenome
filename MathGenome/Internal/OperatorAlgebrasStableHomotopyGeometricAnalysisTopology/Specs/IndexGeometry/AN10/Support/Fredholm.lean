import MathGenome.FunctionalAnalysis.Topics.ExpandedFA.Fredholm
import Mathlib.Analysis.InnerProductSpace.ProdL2

open ExpandedFA.Fredholm
open scoped Topology
namespace IndexGeometry.AN10.Fredholm.Spec
universe u v w z t

def atkinson : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (T : E →L[ℂ] F),
  IsFredholm T ↔ ∃ S : F →L[ℂ] E,
    ExpandedFA.Compactness.IsCompactLinearMap (S.comp T - ContinuousLinearMap.id ℂ E).toLinearMap ∧
    ExpandedFA.Compactness.IsCompactLinearMap (T.comp S - ContinuousLinearMap.id ℂ F).toLinearMap

def compactPerturbation : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (T : E →L[ℂ] F) (hT : IsFredholm T)
  (K : E →L[ℂ] F) (_hK : ExpandedFA.Compactness.IsCompactLinearMap K.toLinearMap),
  ∃ h : IsFredholm (T + K), fredholmIndex (T + K) h = fredholmIndex T hT

def localConstancy : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (T : E →L[ℂ] F) (hT : IsFredholm T),
  ∀ᶠ S in 𝓝 T, ∃ h : IsFredholm S, fredholmIndex S h = fredholmIndex T hT

def homotopy : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {X : Type t} [TopologicalSpace X] [PreconnectedSpace X]
  (T : X → (E →L[ℂ] F)) (_ : Continuous T) (h : ∀ x, IsFredholm (T x)) (x y : X),
  fredholmIndex (T x) (h x) = fredholmIndex (T y) (h y)

def productIndex : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {H : Type z} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (T : E →L[ℂ] F) (hT : IsFredholm T)
  (S : G →L[ℂ] H) (hS : IsFredholm S),
  ∃ h : IsFredholm (T.prodMap S),
    fredholmIndex (T.prodMap S) h = fredholmIndex T hT + fredholmIndex S hS

def equivIndex : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  (e : E ≃L[ℂ] F),
  ∃ h : IsFredholm e.toContinuousLinearMap, fredholmIndex e.toContinuousLinearMap h = 0

def transportIndex : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
  {H : Type z} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]
  (T : E →L[ℂ] F) (hT : IsFredholm T)
  (a : G ≃L[ℂ] E) (b : F ≃L[ℂ] H),
  let U := b.toContinuousLinearMap.comp (T.comp a.toContinuousLinearMap)
  ∃ h : IsFredholm U, fredholmIndex U h = fredholmIndex T hT

def cokernelAdjoint : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (T : E →L[ℂ] F) (_ : IsClosed (T.range : Set F)),
  Nonempty ((F ⧸ T.range) ≃ₗ[ℂ] T.adjoint.ker)

def hilbertIndex : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  (T : E →L[ℂ] F) (hT : IsFredholm T),
  fredholmIndex T hT = (Module.finrank ℂ T.ker : ℤ) - (Module.finrank ℂ T.adjoint.ker : ℤ)

def hilbertSumIndex : Prop :=
  ∀
  {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : Type v} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {G : Type w} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {H : Type z} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (T : E →L[ℂ] F) (hT : IsFredholm T)
  (S : G →L[ℂ] H) (hS : IsFredholm S),
  let a := WithLp.prodContinuousLinearEquiv 2 ℂ E G
  let b := (WithLp.prodContinuousLinearEquiv 2 ℂ F H).symm
  let U := b.toContinuousLinearMap.comp ((T.prodMap S).comp a.toContinuousLinearMap)
  ∃ h : IsFredholm U, fredholmIndex U h = fredholmIndex T hT + fredholmIndex S hS

end IndexGeometry.AN10.Fredholm.Spec
