import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin

noncomputable section
namespace Specs.IndexGeometry.GEO12.SpinAction
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Spin
open scoped Matrix

def clifford : Prop :=
  ∀ {n : ℕ} (v w : Fin n → ℝ),
    (vectorMatrix v)ᴴ = -vectorMatrix v ∧
    vectorMatrix v * vectorMatrix w + vectorMatrix w * vectorMatrix v =
      ((-2 : ℂ) * ↑(∑ i, v i * w i)) • (1 : Mat n)

def volume : Prop :=
  ∀ n : ℕ, Even n →
    (volumeMatrix n)ᴴ = volumeMatrix n ∧ volumeMatrix n * volumeMatrix n = 1 ∧
    ∀ v : Fin n → ℝ, volumeMatrix n * vectorMatrix v = -(vectorMatrix v * volumeMatrix n)

def representation : Prop :=
  ∀ {n : ℕ} {R : Rotation n} {A : Mat n}, SpinPair n R A →
    Aᴴ * A = 1 ∧ A * Aᴴ = 1 ∧
    (∀ v, A * vectorMatrix v = vectorMatrix (R.mulVec v) * A) ∧
    (Even n → A * volumeMatrix n = volumeMatrix n * A)

def commutator : Prop :=
  ∀ {n : ℕ} (i j k : Fin n),
    generator n i * generator n j * generator n k -
      generator n k * (generator n i * generator n j) =
    (2 : ℂ) • ((if i = k then generator n j else 0) -
      (if j = k then generator n i else 0))

def changeOfFrame : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    (P : FrameLift g o false) (a b x : M), x ∈ P.U a ∩ P.U b →
    ∀ (v : Tangent M x) I J,
      diff (fun y => P.A a b y I J) x v + (spinMatrix P a x v * P.A a b x) I J =
        (P.A a b x * spinMatrix P b x v) I J

def descent : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    (P : FrameLift g o false),
    ∃ (E : SmoothBundle M ℂ) (f : SpinCoordinates E) (C : CliffordModule g E),
      Associated P f ∧ SpinMetric P f C.h ∧ SpinAction P f C.c ∧
      SpinConnection P f (fun _ _ _ => 0) C.D ∧
      (Even M.dim → ∃ G : Grading C, Chirality P f G.gamma)

end Specs.IndexGeometry.GEO12.SpinAction
