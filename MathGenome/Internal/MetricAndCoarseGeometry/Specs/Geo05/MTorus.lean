import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Module.Seminorm.Norm
import Mathlib.Analysis.Normed.Lp.PiLp

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace Geo05.MTorusSpec

abbrev E := Fin 2 → ℝ
abbrev T := UnitAddTorus (Fin 2)

/-- All norms on the real coordinate plane, with no regularity assumption. -/
abbrev PlaneNorm := {p : Seminorm ℝ E // ∀ v, p v = 0 → v = 0}

def proj (x : E) : T := fun i => (x i : UnitAddCircle)

def haar : Measure T := Measure.pi fun _ => (AddCircle.haarAddCircle : Measure UnitAddCircle)

def dualNorm (F : PlaneNorm) (a : E) : ℝ :=
  ⨆ v : {v : E // F.1 v ≤ 1}, |∑ i, a i * v.1 i|

/-- A copy of the common torus indexed by the chosen norm. -/
@[ext] structure Flat (F : PlaneNorm) where
  toTorus : T

instance (F : PlaneNorm) : MeasurableSpace (Flat F) :=
  MeasurableSpace.comap Flat.toTorus inferInstance

def torusEquiv (F : PlaneNorm) : T ≃ᵐ Flat F where
  toFun := Flat.mk
  invFun := Flat.toTorus
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := by
    change Measurable[_, MeasurableSpace.comap (Flat.toTorus (F := F)) _] Flat.mk
    rw [measurable_comap_iff]
    exact measurable_id
  measurable_invFun := comap_measurable _

def flatMeasure (F : PlaneNorm) : Measure (Flat F) :=
  Measure.map (torusEquiv F) haar

/-- Take the infimum over all lifts of the difference on the torus. -/
def flatDist (F : PlaneNorm) (p q : Flat F) : ℝ :=
  ⨅ v : {v : E // proj v = p.toTorus - q.toTorus}, F.1 v.1

instance (F : PlaneNorm) : Dist (Flat F) := ⟨flatDist F⟩

def maxNorm : PlaneNorm :=
  ⟨normSeminorm ℝ E, fun v hv => norm_eq_zero.mp (show ‖v‖ = 0 from hv)⟩

def euclideanNorm : PlaneNorm :=
  ⟨(normSeminorm ℝ (PiLp 2 (fun _ : Fin 2 => ℝ))).comp
      (WithLp.linearEquiv 2 ℝ E).symm.toLinearMap,
    fun v hv => (WithLp.linearEquiv 2 ℝ E).symm.injective <| by
      rw [map_zero]
      exact norm_eq_zero.mp hv⟩

def LiftDistance : Prop :=
  ∀ (F : PlaneNorm) (x y : E),
    dist (torusEquiv F (proj x)) (torusEquiv F (proj y)) =
      ⨅ k : Fin 2 → ℤ, F.1 (x - y + fun i => (k i : ℝ))

def DistinctNorms : Prop := euclideanNorm ≠ maxNorm

-- Types for the bound definition values.
def EType := Type
def TType := Type
def PlaneNormType := Type
def projType := E → T
def haarType := Measure T
def dualNormType := PlaneNorm → E → ℝ
def FlatType := PlaneNorm → Type
def flatTypeValue : PlaneNorm → Type := Flat
def torusEquivType := ∀ F : PlaneNorm, T ≃ᵐ Flat F
def flatMeasureType := ∀ F : PlaneNorm, Measure (Flat F)
def flatDistType := ∀ F : PlaneNorm, Flat F → Flat F → ℝ
def maxNormType := PlaneNorm
def euclideanNormType := PlaneNorm

end Geo05.MTorusSpec
