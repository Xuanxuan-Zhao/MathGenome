import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.ScaleMetric
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.Ultralimit
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Cone

open Filter
open scoped Topology

namespace Geo05

universe u

/-- Sequences of original points with uniformly bounded divided distances to
the chosen base sequence. -/
abbrev ConeSequence (X : Type u) [MetricSpace X] (o : ℕ → X) (r : ℕ → ℝ) : Type u :=
  ConeSpec.sequenceValue X o r

variable {X : Type u} [MetricSpace X] {o : ℕ → X} {r : ℕ → ℝ}

/-- View cone representatives as admissible sequences in the scaled family. -/
noncomputable def coneSequenceEquiv (hr : ∀ i, 0 < r i) :
    ConeSequence X o r ≃ AdmissibleSequence (fun i => Scaled X (r i) (hr i))
      (fun i => Scaled.equiv X (r i) (hr i) (o i)) :=
  ConeSpec.sequenceEquivValue hr

/-- The pointed metric ultralimit of the rescalings at the chosen basepoints.
Index `i : ℕ` represents the positive integer `i + 1`. -/
noncomputable def Cone (ω : Ultrafilter ℕ) (X : Type u) [MetricSpace X]
    (o : ℕ → X) (r : ℕ → ℝ) (_hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (_hrInf : Tendsto r atTop atTop) : Type u :=
  Ultralimit ω (fun i => Scaled X (r i) (hr i)) (fun i => Scaled.equiv X (r i) (hr i) (o i))

noncomputable instance coneMetricSpace (ω : Ultrafilter ℕ) (X : Type u) [MetricSpace X]
    (o : ℕ → X) (r : ℕ → ℝ) (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i)
    (hrInf : Tendsto r atTop atTop) : MetricSpace (Cone ω X o r hω hr hrInf) :=
  ultralimitMetricSpace ω (fun i => Scaled X (r i) (hr i))
    (fun i => Scaled.equiv X (r i) (hr i) (o i))

/-- Take the cone class of a representative written in the original space. -/
noncomputable def coneMk (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) (x : ConeSequence X o r) :
    Cone ω X o r hω hr hrInf :=
  ultralimitMk ω (coneSequenceEquiv hr x)

/-- The cone basepoint is the ultralimit basepoint of the scaled family. -/
noncomputable def coneOrigin (ω : Ultrafilter ℕ) (o : ℕ → X) {r : ℕ → ℝ}
    (hω : FreeUltrafilter ω) (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) : Cone ω X o r hω hr hrInf :=
  ultralimitOrigin ω (fun i => Scaled.equiv X (r i) (hr i) (o i))

theorem coneMkSurjective (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) :
    Function.Surjective (coneMk (X := X) (o := o) ω hω hr hrInf) :=
  (ultralimitMkSurjective (fun i => Scaled.equiv X (r i) (hr i) (o i)) ω).comp
    (coneSequenceEquiv hr).surjective

theorem coneOriginEqMk (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) :
    coneOrigin ω o hω hr hrInf = coneMk ω hω hr hrInf ⟨o, ⟨0, by simp⟩⟩ :=
  rfl

theorem coneDistMk (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) (x y : ConeSequence X o r) :
    dist (coneMk ω hω hr hrInf x) (coneMk ω hω hr hrInf y) =
      limUnder ω.toFilter (fun i => dist (x.val i) (y.val i) / r i) :=
  rfl

theorem tendstoConeDist (ω : Ultrafilter ℕ) (hω : FreeUltrafilter ω)
    (hr : ∀ i, 0 < r i) (hrInf : Tendsto r atTop atTop) (x y : ConeSequence X o r) :
    Tendsto (fun i => dist (x.val i) (y.val i) / r i) ω.toFilter
      (𝓝 (dist (coneMk ω hω hr hrInf x) (coneMk ω hω hr hrInf y))) :=
  tendstoUltraDist ω (coneSequenceEquiv hr x) (coneSequenceEquiv hr y)

end Geo05
