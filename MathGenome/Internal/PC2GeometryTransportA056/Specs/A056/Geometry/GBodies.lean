import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GHulls
import Mathlib.Analysis.Convex.Body
import Mathlib.MeasureTheory.Integral.Bochner.Set

noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace Pointwise ENNReal
universe u
namespace A056.Geometry

def unitBody (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ConvexBody V :=
  ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _, ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

def κ (d : ℕ) : ℝ≥0∞ :=
  euclideanVolume d (unitBody (E d) : Set (E d))

def bodySupport {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : ℝ :=
  sSup ((fun x : V => ⟪x, u⟫) '' (K : Set V))

def supportFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : Set V :=
  {x ∈ K | ⟪x, u⟫ = bodySupport K u}

def translatedFace {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) (_hu : ‖u‖ = 1) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' ((fun x : V => x - bodySupport K u • u) '' supportFace K u)

def volumeCentroid {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (_h : 0 < volume (K : Set V)) : V :=
  (volume (K : Set V)).toReal⁻¹ • ∫ x in (K : Set V), x ∂volume

namespace GBodiesSpec

def unitBodyType := ∀ (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V], ConvexBody V
def unitBodyValue (V : Type u) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] : ConvexBody V :=
  ⟨Metric.closedBall 0 1, convex_closedBall _ _, isCompact_closedBall _ _, ⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

def κType := ∀ (_d : ℕ), ℝ≥0∞
def κValue (d : ℕ) : ℝ≥0∞ :=
  euclideanVolume d (unitBody (E d) : Set (E d))

def bodySupportType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_K : ConvexBody V) (_u : V), ℝ
def bodySupportValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : ℝ :=
  sSup ((fun x : V => ⟪x, u⟫) '' (K : Set V))

def supportFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_K : ConvexBody V) (_u : V), Set V
def supportFaceValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) : Set V :=
  {x ∈ K | ⟪x, u⟫ = bodySupport K u}

def translatedFaceType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (_K : ConvexBody V) (u : V) (_hu : ‖u‖ = 1), Set (ℝ ∙ u)ᗮ
def translatedFaceValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) (_hu : ‖u‖ = 1) : Set (ℝ ∙ u)ᗮ :=
  Subtype.val ⁻¹' ((fun x : V => x - bodySupport K u • u) '' supportFace K u)

def volumeCentroidType := ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (_h : 0 < volume (K : Set V)), V
def volumeCentroidValue {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (K : ConvexBody V) (_h : 0 < volume (K : Set V)) : V :=
  (volume (K : Set V)).toReal⁻¹ • ∫ x in (K : Set V), x ∂volume

def κ_eq_ω : Prop :=
  ∀ d : ℕ, κ d = ω d

def κ_zero : Prop :=
  κ 0 = 1

def volume_coordinates : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V],
    MeasurePreserving (stdOrthonormalBasis ℝ V).repr volume (euclideanVolume (Module.finrank ℝ V))

def translatedFace_image : Prop :=
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ConvexBody V) (u : V) (hu : ‖u‖ = 1),
    Subtype.val '' translatedFace K u hu = (fun x : V => x - bodySupport K u • u) '' supportFace K u

def empty_body_sum : Prop :=
  ∀ {ι : Type*} {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (K : ι → ConvexBody V),
    ((∑ i ∈ (∅ : Finset ι), K i : ConvexBody V) : Set V) = {0}

end GBodiesSpec
end A056.Geometry
