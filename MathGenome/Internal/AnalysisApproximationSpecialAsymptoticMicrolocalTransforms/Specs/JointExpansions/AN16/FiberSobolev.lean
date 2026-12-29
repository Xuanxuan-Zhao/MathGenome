import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.PlaneFrames
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SobolevData
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.WithDensity

/-! AN16 C06. Elements are Fourier representatives in angular frequency,
with the entire squared-norm weight included in the reference measure.
The geometric applications have 1 ≤ d < n and n ≥ 2. -/
noncomputable section
open MeasureTheory Set JointExpansions.AN19
open scoped ENNReal Pointwise
namespace JointExpansions.AN16

abbrev lineBundle (n : ℕ) := {p : Direction n × E n // p.2 ∈ perp p.1}

/-- The argument r is the Euclidean norm of the offset frequency. -/
def offsetDensity (m : ℕ) (q r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (((2 * Real.pi) ^ m)⁻¹ * Real.sqrt (1 + r ^ 2) ^ (2 * q))

def planeBundleMeasure {d n : ℕ} (W : Plane d n) : Measure (planeBundle d n) :=
  (planeProbability W).bind fun V =>
    (subspaceVolume (planeOffset V)).map fun η =>
      (⟨(V, η.val), η.property⟩ : planeBundle d n)

def lineBundleMeasure (n : ℕ) : Measure (lineBundle n) :=
  (surfaceMeasure n).bind fun v =>
    (subspaceVolume (perp v)).map fun η =>
      (⟨(v, η.val), η.property⟩ : lineBundle n)

def planeSobolevMeasure {d n : ℕ} (W : Plane d n) (q : ℝ) : Measure (planeBundle d n) :=
  (planeBundleMeasure W).withDensity fun p => offsetDensity (n-d) q ‖p.val.2‖

def lineSobolevMeasure (n : ℕ) (q : ℝ) : Measure (lineBundle n) :=
  (lineBundleMeasure n).withDensity fun p => offsetDensity (n-1) q ‖p.val.2‖

def radonSobolevMeasure (n : ℕ) (q : ℝ) : Measure (Direction n × ℝ) :=
  ((surfaceMeasure n).prod offsetVolume).withDensity fun p => offsetDensity 1 q ‖p.2‖

abbrev PlaneSobolev {d n : ℕ} (W : Plane d n) (q : ℝ) : Type :=
  Lp ℂ 2 (planeSobolevMeasure W q)

abbrev LineSobolev (n : ℕ) (q : ℝ) : Type := Lp ℂ 2 (lineSobolevMeasure n q)

abbrev RadonSobolev (n : ℕ) (q : ℝ) : Type := Lp ℂ 2 (radonSobolevMeasure n q)

def antipodal {n : ℕ} (w : Direction n) : Direction n := ⟨-w.val, by simp⟩

def signedReflection {n : ℕ} : Direction n × ℝ → Direction n × ℝ :=
  Prod.map antipodal Neg.neg

theorem antipodal_preserving (n : ℕ) [NeZero n] :
    MeasurePreserving antipodal (surfaceMeasure n) (surfaceMeasure n) := by
  have hm : Measurable (@antipodal n) := continuous_subtype_val.neg.subtype_mk _ |>.measurable
  refine ⟨hm, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, surfaceMeasure, Measure.toSphere_apply' _ (hm hs),
    Measure.toSphere_apply' _ hs, euclideanVolume]
  congr 1
  rw [← (volume : Measure (E n)).measurePreserving_neg.measure_preimage_emb
    (Homeomorph.neg _).measurableEmbedding (Ioo (0 : ℝ) 1 • (Subtype.val '' s))]
  apply congrArg (volume : Measure (E n))
  ext x
  constructor
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨antipodal w, hw, rfl⟩, smul_neg r w.val⟩
  · rintro ⟨r, hr, _, ⟨w, hw, rfl⟩, h⟩
    change r • w.val = -x at h
    have he : antipodal (antipodal w) = w := Subtype.ext (neg_neg _)
    refine ⟨r, hr, _, ⟨antipodal w, show antipodal (antipodal w) ∈ s by rwa [he], rfl⟩, ?_⟩
    change r • -w.val = x
    rw [smul_neg, h, neg_neg]

theorem signedReflection_preserving (n : ℕ) [NeZero n] (q : ℝ) :
    MeasurePreserving signedReflection (radonSobolevMeasure n q) (radonSobolevMeasure n q) := by
  let : SFinite offsetVolume := by unfold offsetVolume; infer_instance
  let : IsFiniteMeasure (surfaceMeasure n) := by unfold surfaceMeasure euclideanVolume; infer_instance
  have hp : MeasurePreserving signedReflection ((surfaceMeasure n).prod offsetVolume)
      ((surfaceMeasure n).prod offsetVolume) :=
    (antipodal_preserving n).prod (volume : Measure ℝ).measurePreserving_neg
  refine ⟨hp.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hp.measurable hs, radonSobolevMeasure,
    withDensity_apply _ (hp.measurable hs), withDensity_apply _ hs]
  have hm : Measurable (fun p : Direction n × ℝ => offsetDensity 1 q ‖p.2‖) := by
    unfold offsetDensity
    fun_prop
  rw [← (hp.restrict_preimage hs).lintegral_comp hm]
  simp [signedReflection]

def radonReflection (n : ℕ) [NeZero n] (q : ℝ) :
    RadonSobolev n q →ₗᵢ[ℂ] RadonSobolev n q :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (signedReflection_preserving n q)

def evenRadon (n : ℕ) [NeZero n] (q : ℝ) : Submodule ℂ (RadonSobolev n q) :=
  LinearMap.ker ((radonReflection n q).toLinearMap - LinearMap.id)

abbrev ObjectSobolev := SobolevSpace
abbrev objectSobolevNorm := @sobolevNorm

namespace FiberSobolev.Expected
def lineBundleType := ℕ → Type

def offsetDensityType := ℕ → ℝ → ℝ → ℝ≥0∞

def planeBundleMeasureType := {d n : ℕ} → Plane d n → Measure (planeBundle d n)

def lineBundleMeasureType := (n : ℕ) → Measure (lineBundle n)

def planeSobolevMeasureType := {d n : ℕ} → Plane d n → ℝ → Measure (planeBundle d n)

def lineSobolevMeasureType := (n : ℕ) → ℝ → Measure (lineBundle n)

def radonSobolevMeasureType := (n : ℕ) → ℝ → Measure (Direction n × ℝ)

def PlaneSobolevType := {d n : ℕ} → Plane d n → ℝ → Type

def LineSobolevType := ℕ → ℝ → Type

def RadonSobolevType := ℕ → ℝ → Type

def antipodalType := {n : ℕ} → Direction n → Direction n

def signedReflectionType := {n : ℕ} → Direction n × ℝ → Direction n × ℝ

def radonReflectionType := (n : ℕ) → [NeZero n] → (q : ℝ) → RadonSobolev n q →ₗᵢ[ℂ] RadonSobolev n q

def evenRadonType := (n : ℕ) → [NeZero n] → (q : ℝ) → Submodule ℂ (RadonSobolev n q)

def ObjectSobolevType := ℕ → ℝ → Type

def objectSobolevNormType := {n : ℕ} → {s : ℝ} → SobolevSpace n s → ℝ

end FiberSobolev.Expected
end JointExpansions.AN16
