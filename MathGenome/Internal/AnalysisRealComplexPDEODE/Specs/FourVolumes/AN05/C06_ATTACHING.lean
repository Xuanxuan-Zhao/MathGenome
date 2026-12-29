import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Manifold
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.MultiplySlab
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactSections

open TopologicalSpace Set
namespace FourVolumes.AN05.Attaching
open Slab

variable {X : TopCat.{0}} {R : Rings X} {p : ℕ} {U : Opens X}

/-- Stalkwise generation along K, using representatives of germs. -/
def GeneratesOn (F : Modules R) (s : Fin p → Sections F U) (K : Set X) : Prop :=
  K ⊆ U ∧ ∀ (V : Opens X) (h : V ≤ U) (t : Sections F V) (x : X), x ∈ K → x ∈ V →
    ∃ (W : Opens X) (k : W ≤ V), x ∈ W ∧
      ∃ a, familyMap F s (k.trans h) a = restrict F k t

/-- Surjectivity on neighborhood germs. Finite lists of sections can be
lifted together since finitely many neighborhoods have a common shrinking. -/
def SurjectsOn (F : Modules R) (s : Fin p → Sections F U) (S : Set X) : Prop :=
  ∀ (V : Opens X), S ⊆ V → ∀ (q : ℕ) (t : Fin q → Sections F V),
    ∃ (W : Opens X) (h : W ≤ U) (k : W ≤ V), S ⊆ W ∧
      ∀ j, ∃ a, familyMap F s h a = restrict F k (t j)

/-- The open chart chooses the cutting coordinate first, rotated so the cut
is vertical. The remaining compact parameter set need not be convex. -/
def statement : Prop :=
  ∀ {n : ℕ} {X : TopCat.{0}} (e : X → Space n), Topology.IsOpenEmbedding e →
    ∀ {P : TopCat.LocalPredicate (fun _ : X => ℂ)} (O : FunctionRingSheaf P),
    (∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Space n → ℂ, DifferentiableOn ℂ g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x) →
    ∀ (F : Modules O.ring), coherent F →
    ∀ (K : Set ℂ) (T : Set (Cn n)) (c : ℝ), IsCompact K → Convex ℝ K → IsCompact T →
    ∀ (L H : Set X), e '' L = (K ∩ {z | z.re ≤ c}) ×ˢ T →
      e '' H = (K ∩ {z | c ≤ z.re}) ×ˢ T →
    ∀ (U V : Opens X) (p q : ℕ) (s : Fin p → Sections F U) (t : Fin q → Sections F V),
      GeneratesOn F s L → GeneratesOn F t H →
      SurjectsOn F s (L ∩ H) → SurjectsOn F t (L ∩ H) →
      ∃ (W : Opens X) (r : ℕ) (u : Fin r → Sections F W), GeneratesOn F u (L ∪ H)
end FourVolumes.AN05.Attaching
