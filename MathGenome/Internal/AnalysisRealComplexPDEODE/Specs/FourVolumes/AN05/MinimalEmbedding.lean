import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SpaceCharts

noncomputable section
open TopologicalSpace TopCat.Presheaf
universe u
namespace FourVolumes.AN05.Minimal
variable {X : TopCat.{u}} (A : ComplexSpace X) (x : X) {m : ℕ}

abbrev St := analyticStalk A.ring x

def scalar : ℂ →+* St A x :=
  (germ A.ring.obj ⊤ x trivial).hom.comp (A.scalar ⊤)

/-- Finite sums of products of germs in the maximal ideal. -/
def Square (t : St A x) : Prop :=
  ∃ k : ℕ, ∃ p q : Fin k → St A x,
    (∀ i, ¬ IsUnit (p i)) ∧ (∀ i, ¬ IsUnit (q i)) ∧ t = ∑ i, p i * q i

/-- Representatives of a spanning family of m/m² over the residue field. -/
def Spans (s : Fin m → St A x) : Prop :=
  (∀ i, ¬ IsUnit (s i)) ∧ ∀ t : St A x, ¬ IsUnit t →
    ∃ c : Cn m, Square A x (t - ∑ i, scalar A x (c i) * s i)

def Dimension (d : ℕ) : Prop :=
  IsLeast {k : ℕ | ∃ s : Fin k → St A x, Spans A x s} d

/-- Images of the actual ambient coordinates, without centering. -/
def coords (e : AnalyticChart A.toLocalComplexSheaf m) (h : x ∈ e.domain)
    (i : Fin m) : St A x :=
  let y : e.domain := ⟨x,h⟩
  e.proj y (translateGerm 0 (e.coord y) (coordinateGerm i)) +
    scalar A x (e.coord y i)

namespace Expected

def minimal : Prop := ∀ {X : TopCat.{u}} (A : ComplexSpace X) (x : X),
  ∃ d, Dimension A x d ∧ ∃ e : AnalyticChart A.toLocalComplexSheaf d, x ∈ e.domain

def tuple : Prop := ∀ {X : TopCat.{u}} (A : ComplexSpace X) (x : X) {m : ℕ}
    (s : Fin m → St A x) (b : Cn m),
    Spans A x (fun i => s i - scalar A x (b i)) →
    ∃ e : AnalyticChart A.toLocalComplexSheaf m, ∃ h : x ∈ e.domain,
      coords A x e h = s ∧ e.coord ⟨x,h⟩ = b

end Expected
end FourVolumes.AN05.Minimal
