import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_PARAM
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteSheaf

open Filter Topology
namespace FourVolumes.AN05.Expected

/-- Local finite generation in the original coordinates of a finite projection.
One family works simultaneously at every ambient point of U, even off Z. -/
def irreducibleIdeal : Prop :=
  ∀ {n d : ℕ} {P : Ideal (Rn n)} {b : ProjectionBase P d} (_a : ProjectionData b)
    {S : AnalyticSetGerm (0 : Cn n)}, IsZeroGermOf P S →
    ∀ Z : Set (Cn n), RepresentsGerm S Z →
    ∃ (U : Set (Cn n)) (_o : IsOpen U) (_h : (0 : Cn n) ∈ U)
      (m : ℕ) (f : Fin m → Cn n → ℂ) (hf : ∀ i, HolomorphicOn (f i) U),
      ∀ x : Cn n, ∀ hx : x ∈ U, ∀ g : germRing x,
        Germ.LiftRel (fun p c => p → c = 0)
          ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val ↔
        g ∈ Ideal.span (Set.range fun i => ambientGerm (f i) _o (hf i) x hx)

end FourVolumes.AN05.Expected
