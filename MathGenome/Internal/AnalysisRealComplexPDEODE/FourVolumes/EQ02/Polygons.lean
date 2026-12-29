import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Polygons

noncomputable section
namespace FourVolumes.EQ02

abbrev Polygon (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : ℝ) :=
  PolygonData E a b

variable {E : Type*} [NormedAddCommGroup E]

namespace PolygonData
variable [NormedSpace ℝ E] {a b : ℝ}

/-- Maximum edge duration, with mesh zero on a singleton. -/
def mesh (p : Polygon E a b) : ℝ := Specs.meshValue p

/-- Each edge uses the field sampled at its own left endpoint. -/
def IsForwardEuler (p : Polygon E a b) (f : ℝ → E → E) : Prop :=
  Specs.eulerValue p f

end PolygonData

/-- The time-state set can in particular be a closed interval times a
closed ball in finite dimension. Only restrictions to this set matter. -/
def BoundedFieldOn (B : Set (ℝ × E)) (f : ℝ → E → E) (M : ℝ) : Prop :=
  Specs.fieldValue B f M

/-- Two-point modulus at time scale δ and state scale Mδ. -/
def eulerDelta (B : Set (ℝ × E)) (f : ℝ → E → E) (M δ : ℝ) : ℝ :=
  Specs.deltaValue B f M δ

end FourVolumes.EQ02
