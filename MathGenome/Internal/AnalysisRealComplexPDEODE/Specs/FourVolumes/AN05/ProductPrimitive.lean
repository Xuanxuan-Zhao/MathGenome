import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FormCalculus
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C01_PRODUCT_CAUCHY

open FourVolumes.AN05.FormCalculus
namespace FourVolumes.AN05.ProductPrimitive.Expected

def primitive : Prop :=
  ∀ {n p q : ℕ} (U V : Fin n → Set ℂ), (∀ i, IsOpen (U i)) →
    (∀ i, IsOpen (V i)) → (∀ i, IsCompact (closure (V i))) →
    (∀ i, closure (V i) ⊆ U i) → 1 ≤ q →
    ∀ a : FunctionForm n, HasBidegree p q a →
      SmoothFormOn (Set.univ.pi U) a → agreesOn (Set.univ.pi U) (formDelBar a) 0 →
      ∃ b : FunctionForm n, HasBidegree p (q - 1) b ∧
        SmoothFormOn (Set.univ.pi V) b ∧ agreesOn (Set.univ.pi V) (formDelBar b) a

def kernel : Prop :=
  ∀ {n p : ℕ} (U : Set (Cn n)), IsOpen U →
    ∀ a : FunctionForm n, HasBidegree p 0 a → SmoothFormOn U a →
      (agreesOn U (formDelBar a) 0 ↔ ∀ I J, HolomorphicOn (a I J) U)

end FourVolumes.AN05.ProductPrimitive.Expected
