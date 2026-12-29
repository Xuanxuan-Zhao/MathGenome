import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.D02_NULLSTELLENSATZ
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.IrreducibleIdeal
import Mathlib.RingTheory.Ideal.Quotient.Operations

open CategoryTheory Filter Topology
universe u
namespace FourVolumes.AN05.Expected

/-- One family generates the full vanishing ideals throughout a neighborhood. -/
def reducedGenerators : Prop :=
  ∀ {n : ℕ} (S : OriginGerm n) (Z : Set (Cn n)), RepresentsGerm S Z →
    ∃ (U : Set (Cn n)) (_o : IsOpen U) (_h : (0 : Cn n) ∈ U)
      (m : ℕ) (f : Fin m → Cn n → ℂ) (hf : ∀ i, HolomorphicOn (f i) U),
      ∀ x : Cn n, ∀ hx : x ∈ U, ∀ g : germRing x,
        Germ.LiftRel (fun p c => p → c = 0)
          ((fun y => y ∈ Z) : Germ (𝓝 x) Prop) g.val ↔
        g ∈ Ideal.span (Set.range fun i => ambientGerm (f i) _o (hf i) x hx)

/-- A local analytic quotient is reduced precisely when its defining ideal
is the full vanishing ideal of its underlying zero germ. -/
def reducedQuotientIff : Prop :=
  ∀ {n : ℕ} (I : Ideal (Rn n)) (S : OriginGerm n), IsZeroGermOf I S →
    (IsReduced (Rn n ⧸ I) ↔ I = germVanishingIdeal S)

/-- Existence of the ideal and reduced quotient on the subspace, and coherence
for every presentation. The quotient map is written on the ambient space. -/
def reducedIdeal : Prop :=
  ∀ {X : TopCat.{u}} {M : ComplexAtlas X} (O : HolomorphicRingSheaf M)
    (Z : Set X), ManifoldAnalyticSubset M Z →
    (∃ (J : Modules O.ring) (i : J ⟶ SheafOfModules.unit O.ring)
       (Q : Rings (TopCat.of Z)) (q : O.ring ⟶ directImage (inclusion Z) Q),
       ManifoldVanishingIdeal O Z J i ∧ ringQuotient J i q) ∧
    ∀ (J : Modules O.ring) (i : J ⟶ SheafOfModules.unit O.ring),
      ManifoldVanishingIdeal O Z J i → coherent J ∧
      ∀ (Q : Rings (TopCat.of Z)) (q : O.ring ⟶ directImage (inclusion Z) Q),
        ringQuotient J i q → coherent (SheafOfModules.unit Q)

end FourVolumes.AN05.Expected
