import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.ScaleMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit

open Filter
open scoped Topology

namespace Geo05.ConeSpec

universe u

def sequenceType :=
  ∀ (X : Type u) [MetricSpace X], (ℕ → X) → (ℕ → ℝ) → Type u

/-- The original-space representatives of cone points. The bound is uniform
over all indices, where `i : ℕ` represents the source index `i + 1`. -/
def sequenceValue (X : Type u) [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ) : Type u :=
  {x : ℕ → X // ∃ B : ℝ, ∀ i, dist (x i) (o i) / r i ≤ B}

private abbrev scaledOrigin {X : Type u} (o : ℕ → X) (r : ℕ → ℝ)
    (hr : ∀ i, 0 < r i) (i : ℕ) : Scaled X (r i) (hr i) :=
  Scaled.equiv X (r i) (hr i) (o i)

def sequenceEquivType :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ} (hr : ∀ i, 0 < r i),
    sequenceValue X o r ≃
      UltraDataSpec.AdmissibleSequence (fun i => Scaled X (r i) (hr i)) (scaledOrigin o r hr)

/-- The correspondence just wraps or unwraps each original coordinate. -/
noncomputable def sequenceEquivValue : sequenceEquivType.{u} :=
  fun {X} _ {_} {r} hr =>
    { toFun := fun x => ⟨fun i => Scaled.equiv X (r i) (hr i) (x.val i), x.property⟩
      invFun := fun y => ⟨fun i => (y.val i).unscaled, y.property⟩
      left_inv := fun _ => Subtype.ext (funext fun _ => rfl)
      right_inv := fun _ => Subtype.ext (funext fun _ => rfl) }

def coneType :=
  ∀ (ω : Ultrafilter ℕ) (X : Type u) [MetricSpace X] (_o : ℕ → X) (r : ℕ → ℝ),
    FreeUltrafilter ω → (∀ i, 0 < r i) → Tendsto r atTop atTop → Type u

/-- The asymptotic cone is the ultralimit of the divided metrics, with the
given point in each scaled copy as the origin. -/
noncomputable def coneValue : coneType.{u} :=
  fun ω X _ o r _ hr _ =>
    UltralimitSpec.ultralimitValue ω (fun i => Scaled X (r i) (hr i)) (scaledOrigin o r hr)

def metricType :=
  ∀ (ω : Ultrafilter ℕ) (X : Type u) [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ)
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
    MetricSpace (coneValue ω X o r hω hr hrInf)

noncomputable def metricValue : metricType.{u} :=
  fun ω X _ o r _ hr _ =>
    UltralimitSpec.ultralimitMetricValue ω (fun i => Scaled X (r i) (hr i)) (scaledOrigin o r hr)

def mkType :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ}
    (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    sequenceValue X o r → coneValue ω X o r hω hr hrInf

noncomputable def mkValue : mkType.{u} :=
  fun {_} _ {_} {_} ω _ hr _ x =>
    UltralimitSpec.ultralimitMkValue ω (sequenceEquivValue hr x)

def originType :=
  ∀ {X : Type u} [MetricSpace X] (ω : Ultrafilter ℕ) (o : ℕ → X) {r : ℕ → ℝ}
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop),
    coneValue ω X o r hω hr hrInf

noncomputable def originValue : originType.{u} :=
  fun {_} _ ω o {r} _ hr _ => UltralimitSpec.ultralimitOriginValue ω (scaledOrigin o r hr)

def mkSurjective : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    Function.Surjective (mkValue (X := X) (o := o) ω hω hr hrInf)

def originEqMk : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop),
    originValue ω o hω hr hrInf =
      mkValue ω hω hr hrInf ⟨o, ⟨0, by simp⟩⟩

def distMk : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (x y : sequenceValue X o r),
    letI := metricValue ω X o r hω hr hrInf
    dist (mkValue ω hω hr hrInf x) (mkValue ω hω hr hrInf y) =
      limUnder ω.toFilter (fun i => dist (x.val i) (y.val i) / r i)

def tendstoDist : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ} (ω : Ultrafilter ℕ)
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) (x y : sequenceValue X o r),
    letI := metricValue ω X o r hω hr hrInf
    Tendsto (fun i => dist (x.val i) (y.val i) / r i) ω.toFilter
      (𝓝 (dist (mkValue ω hω hr hrInf x) (mkValue ω hω hr hrInf y)))

end Geo05.ConeSpec
