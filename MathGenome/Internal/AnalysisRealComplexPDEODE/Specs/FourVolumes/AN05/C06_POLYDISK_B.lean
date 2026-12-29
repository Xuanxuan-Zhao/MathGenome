import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactLimits
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.ExhaustionSequence

open TopologicalSpace Set
namespace FourVolumes.AN05.PolydiskB

/-- Positive-degree vanishing in any open chart onto a polydisc. -/
def statement : Prop :=
  ∀ {m : ℕ} {X : TopCat.{0}} (e : X → Cn m), Topology.IsOpenEmbedding e →
    ∀ (a : Cn m) (r : Polyradius m), range e = polydisc a r →
    ∀ {P : TopCat.LocalPredicate (fun _ : X => ℂ)} (O : FunctionRingSheaf P),
    (∀ (U : Opens X) (f : U → ℂ), P.pred (U := U) f ↔
      ∃ g : Cn m → ℂ, HolomorphicOn g (e '' (U : Set X)) ∧ ∀ x : U, g (e x.val) = f x) →
    ∀ F : Modules O.ring, coherent F →
      ∀ q : ℕ, 0 < q → Subsingleton ((Godement.H X q).obj (underlying F))

end FourVolumes.AN05.PolydiskB
