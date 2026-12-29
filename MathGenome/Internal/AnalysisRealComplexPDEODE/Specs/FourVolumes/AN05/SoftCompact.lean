import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CompactSections
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.CechDescent

noncomputable section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
universe u
namespace FourVolumes.AN05

/-- Extension of sections on closed subsets of a compact Hausdorff space,
expressed using their neighborhood representatives (CompactSections.comparison). -/
def soft {X : TopCat.{u}} (A : AbSheaf X) : Prop :=
  ∀ (K : Set X), IsClosed K → ∀ (U : Opens X) (h : K ⊆ U) (s : Cech.Sec A U),
    ∃ t : Cech.Sec A ⊤, ∀ x (hx : x ∈ K),
      A.presheaf.germ ⊤ x trivial t = A.presheaf.germ U x (h hx) s

def softType := type_of% (@soft.{u})

def softRestrictionType : Prop :=
  ∀ {X : TopCat.{u}} [T2Space X] [LocallyCompactSpace X] (A : AbSheaf X),
    flabby A → ∀ (K : Set X), IsCompact K → soft (inverseImage K A)

def softAcyclicType : Prop :=
  ∀ {X : TopCat.{u}} [CompactSpace X] [MetrizableSpace X] (A : AbSheaf X),
    soft A → ∀ q : ℕ, 0 < q → IsZero ((Godement.H X q).obj A)
end FourVolumes.AN05
