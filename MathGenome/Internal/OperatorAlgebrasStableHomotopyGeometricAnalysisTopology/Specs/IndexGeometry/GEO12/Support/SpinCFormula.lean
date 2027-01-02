import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Spin

noncomputable section
namespace IndexGeometry.GEO12.SpinC
open Geometry Spin
variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
  {L : SmoothBundle M ℂ}

abbrev LineCoords (L : SmoothBundle M ℂ) := M → ∀ x, L.fiber x ≃ₗ[ℂ] ℂ

def LineFrame (P : FrameLift g o true) (h : L.Metric) (D : L.Connection)
    (α : LocalForm M) (l : LineCoords L) : Prop :=
  (∀ a c x, x ∈ P.U a ∩ P.U c → ∀ u, l a x u = P.det a c x * l c x u) ∧
  (∀ a x, x ∈ P.U a → ∀ u v, h.h x u v = l a x u * star (l a x v)) ∧
  (∀ a u, L.SectionOn (P.U a) (fun x => (l a x).symm u)) ∧
  ∀ a x, x ∈ P.U a → ∀ v, α a x v = l a x (covD D (fun y => (l a y).symm 1) x v)

def lineCurv (D : L.Connection) (l : LineCoords L) (a x : M) (v w : Tangent M x) :=
  l a x (bundleCurvature D (extend x v) (extend x w) (fun y => (l a y).symm 1) x)
end IndexGeometry.GEO12.SpinC

namespace Specs.IndexGeometry.GEO12.SpinC
open _root_.IndexGeometry.GEO12
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Spin
open _root_.IndexGeometry.GEO12.SpinC
open scoped TensorProduct Matrix

def central : Prop :=
  ∀ {n : ℕ} {R : Rotation n} {B : Mat n} {z : ℂ}, SpinPair n R B → ‖z‖ = 1 →
    (-z) • (-B) = z • B ∧ (-z)^2 = z^2 ∧
    (z • B)ᴴ * (z • B) = 1 ∧
    ∀ v, (z • B) * vectorMatrix v = vectorMatrix (R.mulVec v) * (z • B)

def descent : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    {L : SmoothBundle M ℂ} (P : FrameLift g o true)
    (h : L.Metric) (D : L.Connection) (α : LocalForm M), Determinant P h D α →
    ∃ (E : SmoothBundle M ℂ) (f : SpinCoordinates E) (C : CliffordModule g E),
      Associated P f ∧ SpinMetric P f C.h ∧ SpinAction P f C.c ∧ SpinConnection P f α C.D

def formula : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    {E L W T : SmoothBundle M ℂ} (P : FrameLift g o true)
    (f : SpinCoordinates E) (C : CliffordModule g E)
    (m : L.Metric) (N : L.Connection) (α : LocalForm M),
    Determinant P m N α → Associated P f → SpinMetric P f C.h → SpinAction P f C.c →
    SpinConnection P f α C.D →
    ∀ (h : W.Metric) (D : W.Connection) (F : TensorFrame E W T)
      (k : T.Metric) (B : T.Connection) (a : Action T) (H : Twist C h D F k B a),
    let d := twistedDirac C h D F k B a H
    ∃ V : EndField T,
      (∀ x u v, k.h x (V x u) v = k.h x u (V x v)) ∧
      (∀ l, LineFrame P m N α l → ∀ p U, IsOpen U → ∀ t : Sec W, W.SectionOn U t →
        ∀ x ∈ U, x ∈ P.U p → ∀ b : Frame M x, orthonormal g x b → ∀ u : E.fiber x,
        V x (F x (u ⊗ₜ[ℂ] t x)) =
          ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
            a x (b i) (a x (b j) (F x (u ⊗ₜ[ℂ]
              (bundleCurvature D (extend x (b i)) (extend x (b j)) t x +
                (lineCurv N l p x (b i) (b j) / 2) • t x))))) ∧
      ∀ U, IsOpen U → ∀ s : Sec T, T.SectionOn U s →
        T.SectionOn U (fun y => V y (s y)) ∧ ∀ x ∈ U,
        d (d s) x = roughLaplacian g B s x + ((scalar g x : ℂ)/4) • s x + V x (s x)
end Specs.IndexGeometry.GEO12.SpinC
