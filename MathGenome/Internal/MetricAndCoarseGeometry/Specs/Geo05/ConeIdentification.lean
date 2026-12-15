import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ConeEmbedding
import Mathlib.Topology.MetricSpace.Isometry

open Filter

namespace Geo05.ConeIdentificationSpec

universe u v

/-- Bounded changes in the original metric preserve admissibility at every index. -/
def admissibleIff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o o' : ℕ → X} {r : ℕ → ℝ},
    (∀ i, 0 < r i) → Tendsto r atTop atTop → Specs.Geo05.AtBoundedDistance o o' →
    ∀ x : ℕ → X,
      (∃ B : ℝ, ∀ i, dist (x i) (o i) / r i ≤ B) ↔
      (∃ B : ℝ, ∀ i, dist (x i) (o' i) / r i ≤ B)

/-- Characterization of a cone map by its action on representatives. For the
change of basepoints the coordinate map is the identity. -/
def ActsOnRepresentatives {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : ℕ → X} {p : ℕ → Y} {r : ℕ → ℝ} {ω : Ultrafilter ℕ} {hω : FreeUltrafilter ω}
    {hr : ∀ i, 0 < r i} {hrInf : Tendsto r atTop atTop} (f : X → Y)
    (F : ConeSpec.coneValue ω X o r hω hr hrInf → ConeSpec.coneValue ω Y p r hω hr hrInf) :
    Prop :=
  ∀ x : ConeSpec.sequenceValue X o r,
    ∃ y : ConeSpec.sequenceValue Y p r,
      (∀ i, y.val i = f (x.val i)) ∧
      F (ConeSpec.mkValue ω hω hr hrInf x) = ConeSpec.mkValue ω hω hr hrInf y

/-- The unique isometry induced by the identity on representatives preserves
the distinguished origins. -/
def basepointIsometry : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o o' : ℕ → X} {r : ℕ → ℝ}
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    Specs.Geo05.AtBoundedDistance o o' →
    letI := ConeSpec.metricValue ω X o r hω hr hrInf
    letI := ConeSpec.metricValue ω X o' r hω hr hrInf
    ∃! I : ConeSpec.coneValue ω X o r hω hr hrInf ≃ᵢ
        ConeSpec.coneValue ω X o' r hω hr hrInf,
      ActsOnRepresentatives id (⇑I) ∧
      I (ConeSpec.originValue ω o hω hr hrInf) = ConeSpec.originValue ω o' hω hr hrInf

/-- The commuting square for coordinate maps and the identity identifications. -/
def Commutes {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o o' : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) (f g : X → Y) : Prop :=
  ∀ (I : ConeSpec.coneValue ω X o r hω hr hrInf →
        ConeSpec.coneValue ω X o' r hω hr hrInf)
    (J : ConeSpec.coneValue ω Y (f ∘ o) r hω hr hrInf →
        ConeSpec.coneValue ω Y (g ∘ o') r hω hr hrInf)
    (F : ConeSpec.coneValue ω X o r hω hr hrInf →
        ConeSpec.coneValue ω Y (f ∘ o) r hω hr hrInf)
    (G : ConeSpec.coneValue ω X o' r hω hr hrInf →
        ConeSpec.coneValue ω Y (g ∘ o') r hω hr hrInf),
    ActsOnRepresentatives id I → ActsOnRepresentatives id J →
    ActsOnRepresentatives f F → ActsOnRepresentatives g G → J ∘ F = G ∘ I

/-- Simultaneous bounded changes of the source bases and the maps give bounded
changes of the image bases and a commuting square on cone classes. -/
def simultaneousChange : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o o' : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop)
    {f g : X → Y} {lam ε lam' ε' : ℝ},
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam' ε' g →
    Specs.Geo05.AtBoundedDistance o o' → Specs.Geo05.AtBoundedDistance f g →
    Specs.Geo05.AtBoundedDistance (f ∘ o) (g ∘ o') ∧
    Commutes (o := o) (o' := o') ω hω hr hrInf f g

/-- Naturality of the basepoint identifications for one quasi-isometric embedding. -/
def changeBasepoints : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o o' : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop)
    {f : X → Y} {lam ε : ℝ},
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
    Specs.Geo05.AtBoundedDistance o o' →
    Specs.Geo05.AtBoundedDistance (f ∘ o) (f ∘ o') ∧
    Commutes (o := o) (o' := o') ω hω hr hrInf f f

/-- For a fixed source base sequence, bounded-distance maps induce the same
cone map after identifying their image bases. -/
def changeMap : Prop :=
  ∀ {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop)
    {f g : X → Y} {lam ε lam' ε' : ℝ},
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam ε f →
    Specs.Geo05.IsQuasiIsometricEmbeddingWith lam' ε' g →
    Specs.Geo05.AtBoundedDistance f g →
    Specs.Geo05.AtBoundedDistance (f ∘ o) (g ∘ o) ∧
    ∀ (J : ConeSpec.coneValue ω Y (f ∘ o) r hω hr hrInf →
          ConeSpec.coneValue ω Y (g ∘ o) r hω hr hrInf)
      (F : ConeSpec.coneValue ω X o r hω hr hrInf →
          ConeSpec.coneValue ω Y (f ∘ o) r hω hr hrInf)
      (G : ConeSpec.coneValue ω X o r hω hr hrInf →
          ConeSpec.coneValue ω Y (g ∘ o) r hω hr hrInf),
      ActsOnRepresentatives id J → ActsOnRepresentatives f F →
      ActsOnRepresentatives g G → J ∘ F = G

end Geo05.ConeIdentificationSpec
