import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.RotationMeasure
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.UniformData

/-! AN16 C05-06. In the application 1 ≤ d < n. The reference plane
is explicit throughout, so one can compare different base points. -/
noncomputable section
open MeasureTheory JointExpansions.AN19
open scoped InnerProductSpace ENNReal ContDiff Matrix
namespace JointExpansions.AN16
open RotationMeasure

structure Plane (d n : ℕ) where
  space : Submodule ℝ (E n)
  rank : Module.finrank ℝ space = d

abbrev Grassmann : ℕ → ℕ → Type :=
  Plane

def Expected.GrassmannType := ℕ → ℕ → Type

def planeProjection : {d n : ℕ} → Plane d n → E n →L[ℝ] E n :=
  fun V => V.space.starProjection

def Expected.planeProjectionType := {d n : ℕ} → Plane d n → E n →L[ℝ] E n

instance (d n : ℕ) : TopologicalSpace (Plane d n) :=
  TopologicalSpace.induced planeProjection inferInstance

instance (d n : ℕ) : MeasurableSpace (Plane d n) := borel _
instance (d n : ℕ) : BorelSpace (Plane d n) := ⟨rfl⟩

def rotatePlane : {d n : ℕ} → O n → Plane d n → Plane d n :=
  fun {d n} Q V =>
    let L := Q.val.toEuclideanLin.comp V.space.subtype
    ⟨L.range, by
      have h : Function.LeftInverse Q.valᴴ.toEuclideanLin Q.val.toEuclideanLin := by
        intro x
        rw [← LinearMap.comp_apply, Matrix.toEuclideanLin_eq_toLin_orthonormal,
          ← Matrix.toLin_mul,
          show Q.valᴴ * Q.val = 1 from Q.property.1, Matrix.toLin_one]
        rfl
      exact (LinearMap.finrank_range_of_inj (f := L)
        (h.injective.comp Subtype.val_injective)).trans V.rank⟩

def Expected.rotatePlaneType := {d n : ℕ} → O n → Plane d n → Plane d n

def planeProbability : {d n : ℕ} → Plane d n → Measure (Plane d n) :=
  fun {_d n} W => (normalized (induced n)).map (fun Q => rotatePlane Q W)

def Expected.planeProbabilityType := {d n : ℕ} → Plane d n → Measure (Plane d n)

abbrev planeOffset : {d n : ℕ} → Plane d n → Submodule ℝ (E n) :=
  fun V => V.spaceᗮ

def Expected.planeOffsetType := {d n : ℕ} → Plane d n → Submodule ℝ (E n)

abbrev planeBundle : ℕ → ℕ → Type :=
  fun d n => {p : Plane d n × E n // p.2 ∈ planeOffset p.1}

def Expected.planeBundleType := ℕ → ℕ → Type

def Td : {d n : ℕ} → (E n → ℂ) → (V : Plane d n) → planeOffset V → ℂ :=
  fun f V y =>
    ∫ z : V.space, f (y.val + z.val) ∂subspaceVolume V.space

def Expected.TdType := {d n : ℕ} → (E n → ℂ) → (V : Plane d n) → planeOffset V → ℂ

def planeIntegral : {d n : ℕ} → Plane d n → ((V : Plane d n) → planeOffset V → ℂ) → ℂ :=
  fun W f =>
    ∫ V, (∫ y, f V y ∂subspaceVolume (planeOffset V)) ∂planeProbability W

def Expected.planeIntegralType := {d n : ℕ} → Plane d n → ((V : Plane d n) → planeOffset V → ℂ) → ℂ

def planeLIntegral : {d n : ℕ} → Plane d n → ((V : Plane d n) → planeOffset V → ℝ≥0∞) → ℝ≥0∞ :=
  fun W f =>
    ∫⁻ V, (∫⁻ y, f V y ∂subspaceVolume (planeOffset V)) ∂planeProbability W

def Expected.planeLIntegralType := {d n : ℕ} → Plane d n → ((V : Plane d n) → planeOffset V → ℝ≥0∞) → ℝ≥0∞

abbrev graphModel : {d n : ℕ} → Plane d n → Type :=
  fun W => W.space →L[ℝ] planeOffset W

def Expected.graphModelType := {d n : ℕ} → Plane d n → Type

def graphPlane : {d n : ℕ} → (W : Plane d n) → graphModel W → Plane d n :=
  fun {d n} W A =>
    let L : W.space →ₗ[ℝ] E n :=
      W.space.subtype + (planeOffset W).subtype.comp A.toLinearMap
    ⟨L.range, by
      have h : Function.LeftInverse W.space.orthogonalProjectionOnto L := by
        intro x
        exact Subtype.ext (Submodule.eq_starProjection_of_mem_orthogonal'
          x.property (A x).property rfl)
      exact (LinearMap.finrank_range_of_inj h.injective).trans W.rank⟩

def Expected.graphPlaneType := {d n : ℕ} → (W : Plane d n) → graphModel W → Plane d n

abbrev planeFrame : {d n : ℕ} → (W : Plane d n) → Type :=
  fun W => (A : graphModel W) → (planeOffset W ≃ₗᵢ[ℝ] planeOffset (graphPlane W A))

def Expected.planeFrameType := {d n : ℕ} → (W : Plane d n) → Type

def planeChart : {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → (W : Plane d n) → planeFrame W → graphModel W × planeOffset W → ℂ :=
  fun g W F p => g (graphPlane W p.1) (F p.1 p.2)

def Expected.planeChartType := {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → (W : Plane d n) → planeFrame W → graphModel W × planeOffset W → ℂ

/-- Frames need only vary smoothly near the compact coordinate sets.
The map into ambient space records all moving orthonormal basis vectors. -/
def onPlaneCover : {d n : ℕ} → ((W : Plane d n) → planeFrame W → Set (graphModel W) → Prop) → Prop :=
  fun {d n} P =>
    ∃ t : Finset (Plane d n), ∃ U : (W : Plane d n) → Set (graphModel W),
      (∀ V, ∃ W ∈ t, V ∈ graphPlane W '' U W) ∧
      ∀ W ∈ t, IsOpen (U W) ∧ IsCompact (closure (U W)) ∧
        ∃ F : planeFrame W,
          (∀ A ∈ closure (U W), ∀ y : planeOffset W,
            ContDiffAt ℝ ∞ (fun B => (F B y).val) A) ∧
          P W F (closure (U W))

def Expected.onPlaneCoverType := {d n : ℕ} → ((W : Plane d n) → planeFrame W → Set (graphModel W) → Prop) → Prop

def smoothPlaneData : {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop :=
  fun g => onPlaneCover fun W F K =>
    ∀ A ∈ K, ∀ y, ContDiffAt ℝ ∞ (planeChart g W F) (A, y)

def Expected.smoothPlaneDataType := {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop

def uniformSchwartzPlane : {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop :=
  fun g => onPlaneCover fun W F K => offsetSchwartzOn K (planeChart g W F)

def Expected.uniformSchwartzPlaneType := {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop

def uniformCompactPlane : {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop :=
  fun g => ∃ r : ℝ, 0 ≤ r ∧ ∀ V y, r < ‖y‖ → g V y = 0

def Expected.uniformCompactPlaneType := {d n : ℕ} → ((V : Plane d n) → planeOffset V → ℂ) → Prop

end JointExpansions.AN16
