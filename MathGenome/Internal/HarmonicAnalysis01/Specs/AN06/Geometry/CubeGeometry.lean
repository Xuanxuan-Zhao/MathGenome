import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Geometry.Cubes

open MeasureTheory Set
open scoped ENNReal

namespace Specs.AN06.Geometry

def OpenCubeSetType := ∀ {d : ℕ}, CubeValue d → Set (Point d)

def openCubeSetValue : OpenCubeSetType :=
  fun Q => {x | ∀ i, |x i - Q.1 i| < (Q.2 : ℝ) / 2}

def HalfOpenCubeSetType :=
  ∀ {d : ℕ}, CubeValue d → (Fin d → Bool) → Set (Point d)

/-- A true coordinate flag includes the lower endpoint, and a false flag includes the upper
endpoint. -/
def halfOpenCubeSetValue : HalfOpenCubeSetType :=
  fun Q lower => {x | ∀ i,
    x i ∈ if lower i then
      Ico (Q.1 i - (Q.2 : ℝ) / 2) (Q.1 i + (Q.2 : ℝ) / 2)
    else
      Ioc (Q.1 i - (Q.2 : ℝ) / 2) (Q.1 i + (Q.2 : ℝ) / 2)}

def CubeDilateType := ∀ {d : ℕ} (t : ℝ), 0 < t → CubeValue d → CubeValue d

def cubeDilateValue : CubeDilateType :=
  fun t ht Q => (Q.1, ⟨t * (Q.2 : ℝ), mul_pos ht Q.2.property⟩)

def IsCompactCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d), IsCompact (cubeSetValue Q)

def MeasurableSetCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d), MeasurableSet (cubeSetValue Q)

def InteriorCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d), interior (cubeSetValue Q) = openCubeSetValue Q

def VolumeFrontierCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d), volume (frontier (cubeSetValue Q)) = 0

def VolumeCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d), volume (cubeSetValue Q) = (ENNReal.ofReal Q.2) ^ d

def VolumeCubeDilate : Prop :=
  ∀ {d : ℕ} (t : ℝ) (ht : 0 < t) (Q : CubeValue d),
    volume (cubeSetValue (cubeDilateValue t ht Q)) =
      (ENNReal.ofReal t) ^ d * volume (cubeSetValue Q)

def HalfOpenCubeSetAeEq : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d) (lower : Fin d → Bool),
    halfOpenCubeSetValue Q lower =ᵐ[(volume : Measure (Point d))] cubeSetValue Q

def VolumeHalfOpenCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d) (lower : Fin d → Bool),
    volume (halfOpenCubeSetValue Q lower) = volume (cubeSetValue Q)

def IntegralHalfOpenCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d) (lower : Fin d → Bool) (f : Point d → ℂ),
    (∫ x in halfOpenCubeSetValue Q lower, f x) = ∫ x in cubeSetValue Q, f x

def LintegralHalfOpenCubeSet : Prop :=
  ∀ {d : ℕ} (Q : CubeValue d) (lower : Fin d → Bool) (f : Point d → ℝ≥0∞),
    (∫⁻ x in halfOpenCubeSetValue Q lower, f x) = ∫⁻ x in cubeSetValue Q, f x

end Specs.AN06.Geometry
