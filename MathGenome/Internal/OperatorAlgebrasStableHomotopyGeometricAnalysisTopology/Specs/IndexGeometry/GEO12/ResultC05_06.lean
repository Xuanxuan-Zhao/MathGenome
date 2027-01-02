import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_02
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SpinCFormula

noncomputable section
namespace IndexGeometry.GEO12.C0506
open Spin Geometry Realization C05_02 ExpandedFA.Fredholm SpinC
open scoped TensorProduct
variable {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}

/-- The real quadratic form of the entire zeroth order term. -/
def Positive (g : RiemannianMetric M) (k : E.Metric) (V : EndField E) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x (u : E.fiber x),
    δ * (k.h x u u).re ≤ (k.h x (((scalar g x : ℂ)/4) • u + V x u) u).re

/-- Both smooth and closed kernels. The inclusion and operator on H¹
parametrize the graph closure, and restriction to the grading gives
the Fredholm operator from positive H¹ to negative L². -/
def Vanishes (g : RiemannianMetric M) (k : E.Metric) (D : Sec E → Sec E)
    : Prop :=
  (∀ s : E.sections, D s.val = 0 → s = 0) ∧
  ∃ Q : Psi.Action E E, (∀ s, (Q s).val = D s.val) ∧
  ∀ {d : PositiveDensity M} (ν : Sobolev.DensityMeasure d), Volume g ν →
    ∀ {A : Sobolev.Partition E Set.univ} (X : Sobolev.Scale.Model d A 1)
      (Y : Sobolev.Scale.Model d A 0)
      {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (e : Y.V ≃L[ℂ] H) (j : E.sections →ₗ[ℂ] H), L2Coordinates ν k Y e j →
    let graph := closure (Set.range (fun f => (j f,j (Q f))))
    (∀ u : H, (u,0) ∈ graph → u = 0) ∧
    (Even M.dim → ∀ (C : CliffordModule g E), C.h = k → dirac C = D →
      ∀ G : Grading C, ∃ (I L : X.V →L[ℂ] H),
        Function.Injective I ∧
        (∀ x, (Y.e.symm (e.symm (I x))).val = (X.e.symm x).val) ∧
        (∀ u v, (u,v) ∈ graph ↔ ∃ x, I x = u ∧ L x = v) ∧
        ∃ R : H →L[ℂ] H, (∀ f : E.sections,
          R (j f) = j ⟨fun x => G.gamma x (f.val x), G.smooth _ isOpen_univ _ f.property⟩) ∧
          ∃ P : domain I R 1 →L[ℂ] part R (-1),
            (∀ x, (P x).val = L x.val) ∧ ∃ hf : IsFredholm P, fredholmIndex P hf = 0)

def spin : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
    {E W T : SmoothBundle M ℂ} (P : FrameLift g o false)
    (f : SpinCoordinates E) (C : CliffordModule g E),
    Associated P f → SpinMetric P f C.h → SpinAction P f C.c →
    SpinConnection P f (fun _ _ _ => 0) C.D →
    ((∀ x, 0 < scalar g x) → Vanishes g C.h (dirac C)) ∧
    ∀ (h : W.Metric) (D : W.Connection) (F : TensorFrame E W T)
      (k : T.Metric) (B : T.Connection) (a : Action T) (H : Twist C h D F k B a),
    let d := twistedDirac C h D F k B a H
    ∃ V : EndField T,
      (∀ x u v, k.h x (V x u) v = k.h x u (V x v)) ∧
      (∀ U, IsOpen U → ∀ t : Sec W, W.SectionOn U t → ∀ x ∈ U,
        ∀ b : Frame M x, orthonormal g x b → ∀ u : E.fiber x,
        V x (F x (u ⊗ₜ[ℂ] t x)) =
          ∑ i, ∑ j ∈ Finset.univ.filter (i < ·),
            a x (b i) (a x (b j) (F x (u ⊗ₜ[ℂ]
              bundleCurvature D (extend x (b i)) (extend x (b j)) t x)))) ∧
      (Positive g k V → Vanishes g k d)

def spinC : Prop :=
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
      (Positive g k V → Vanishes g k d)
end IndexGeometry.GEO12.C0506
