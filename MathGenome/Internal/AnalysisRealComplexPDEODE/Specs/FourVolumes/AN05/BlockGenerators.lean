import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C06_ATTACHING
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.LongExact

open TopologicalSpace Set
namespace FourVolumes.AN05.BlockGenerators

def ProductDim {m : ℕ} (B : Set (Cn m)) (d : ℕ) : Prop :=
  (∃ Q : Block m, B = blockSet Q ∧ d = blockDim Q) ∨
  (∃ Q : PlanarBlock m, B = planarBlockSet Q ∧ d = planarBlockDim Q)

def Generated {X : TopCat.{0}} {R : Rings X} (F : Modules R) (K : Set X) : Prop :=
  ∃ (U : Opens X) (p : ℕ) (s : Fin p → Sections F U), Attaching.GeneratesOn F s K

def CartanAt (d : ℕ) (both : Bool) : Prop :=
  ∀ {m : ℕ} {X : TopCat.{0}} (e : X → Cn m), Topology.IsOpenEmbedding e →
    ∀ {P : TopCat.LocalPredicate (fun _ : X => ℂ)} (O : FunctionRingSheaf P),
    (∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x) →
    ∀ (F : Modules O.ring), coherent F → ∀ K : Set X, ProductDim (e '' K) d →
      Generated F K ∧ (both = true → ∀ q : ℕ, 0 < q →
        Subsingleton ((Godement.H (TopCat.of K) q).obj (inverseImage K (underlying F))))

def statement : Prop :=
  ∀ d : ℕ, (∀ j : ℕ, j < d → CartanAt j true) → CartanAt d false

end FourVolumes.AN05.BlockGenerators
