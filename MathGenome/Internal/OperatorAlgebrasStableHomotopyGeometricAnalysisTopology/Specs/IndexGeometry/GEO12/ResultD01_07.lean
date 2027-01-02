import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SupertraceDensity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.ResultC05_05

noncomputable section
namespace IndexGeometry.GEO12.D01_07
open Geometry Spin Heat SupertraceDensity C05_05 MeasureTheory
open scoped Topology
attribute [local instance] C05_05.meas

def result : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {E : SmoothBundle M ℂ}
    {C : CliffordModule g E} (G : Grading C) {m r : ℕ}, M.dim = 2*m →
    ∀ (B : ∀ p, LocalSpin G m r p) (μ : Volume g), C05_02.Volume g μ.ν →
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (j : E.sections →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
      Coordinates C μ j ∧ Spectral C j T K ∧
      TendstoUniformly (fun t p => supertrace G p (K t p p))
        (fun p => density (B p).Q (B p).s) (𝓝[>] (0 : ℝ)) ∧
      Integrable (fun p => density (B p).Q (B p).s) μ.ν.μ ∧
      ∃ D J : Module.End ℂ E.sections,
        (∀ s, (D s).val = dirac C s.val) ∧
        (∀ s x, (J s).val x = G.gamma x (s.val x)) ∧
        FiniteDimensional ℂ (nullSpace D J 1) ∧ FiniteDimensional ℂ (nullSpace D J (-1)) ∧
        (((Module.finrank ℂ (nullSpace D J 1) : ℤ) -
          Module.finrank ℂ (nullSpace D J (-1)) : ℤ) : ℂ) =
            ∫ p, density (B p).Q (B p).s ∂μ.ν.μ

variable {M : Manifold} {g : RiemannianMetric M} {o : Orientation M}
  {b : Bool} {W : SmoothBundle M ℂ} {m : ℕ}

abbrev ScalarCurv (M : Manifold) := ∀ x : M, Tangent M x → Tangent M x → ℂ

/-- The determinant curvature is scalar since the determinant has rank one. -/
def Central (P : FrameLift g o b) (α : LocalForm M) (F : ScalarCurv M) : Prop :=
  if b then ∃ (L : SmoothBundle M ℂ) (h : L.Metric) (D : L.Connection),
    Determinant P h D α ∧ F = fun x u v => Matrix.trace (Characteristic.bundleMatrix D x u v)
  else α = (fun _ _ _ => 0) ∧ F = (fun _ _ _ => 0)

/-- Evaluate the Chern–Weil product in the lifted orthonormal frame, dividing
by oriented volume. In degree zero the sign of the empty frame matters. -/
def orientedDensity (P : FrameLift g o b) (hd : M.dim = 2*m)
    (D : W.Connection) (F : ScalarCurv M) (x : M) : ℂ :=
  let e := fun i : Fin (2*m) => P.e x x (Fin.cast hd.symm i)
  let R : FM (2*m) (2*m) := Matrix.of fun a d =>
    twoForm fun i j => (rm g x (e i) (e j) (e d) (e a) : ℂ)
  let A : FM (2*m) W.rank := Matrix.of fun a d =>
    twoForm fun i j => Characteristic.bundleMatrix D x (e i) (e j) a d
  let L := twoForm fun i j => F x (e i) (e j)
  let c := Characteristic.normFactor
  let ch := ∑ k ∈ Finset.range (m+1), ((Nat.factorial k : ℂ)⁻¹) • (c • A)^k
  let detLine := ∑ k ∈ Finset.range (m+1),
    ((Nat.factorial k : ℂ)⁻¹) • ((c/2) • L)^k
  (o.sign x (P.e x x) : ℂ) * top (2*m) (ahat R * detLine * ∑ i, ch i i)

def FormulaAt {E : SmoothBundle M ℂ} {C : CliffordModule g E}
    (G : Grading C) (μ : Volume g) (ρ : M → ℂ) : Prop :=
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
      (_ : CompleteSpace H) (j : E.sections →ₗ[ℂ] H) (T : ℝ → H →L[ℂ] H) (K : Kernel E),
      Coordinates C μ j ∧ Spectral C j T K ∧
      TendstoUniformly (fun t p => supertrace G p (K t p p))
        ρ (𝓝[>] (0 : ℝ)) ∧
      Integrable ρ μ.ν.μ ∧
      ∃ D J : Module.End ℂ E.sections,
        (∀ s, (D s).val = dirac C s.val) ∧
        (∀ s x, (J s).val x = G.gamma x (s.val x)) ∧
        FiniteDimensional ℂ (nullSpace D J 1) ∧ FiniteDimensional ℂ (nullSpace D J (-1)) ∧
        (((Module.finrank ℂ (nullSpace D J 1) : ℤ) -
          Module.finrank ℂ (nullSpace D J (-1)) : ℤ) : ℂ) =
            ∫ p, ρ p ∂μ.ν.μ

/-- Both lifts, with any realization of the associated spinors and ordinary
Hermitian tensor product with its product connection and induced grading. -/
def geometricResult (m : ℕ) : Prop :=
  ∀ {M : Manifold} {g : RiemannianMetric M} {o : Orientation M} {b : Bool}
    {S W E : SmoothBundle M ℂ} (P : FrameLift g o b) (hd : M.dim = 2*m)
    (α : LocalForm M) (F : ScalarCurv M), Central P α F →
    ∀ (f : SpinCoordinates S) (C : CliffordModule g S) (G : Grading C),
    Associated P f → SpinMetric P f C.h → SpinAction P f C.c →
    SpinConnection P f α C.D → Chirality P f G.gamma →
    ∀ (h : W.Metric) (D : W.Connection) (a : TensorFrame S W E)
      (B : CliffordModule g E) (J : Grading B),
    Twist C h D a B.h B.D B.c → J.gamma = twistedGamma G a →
    ∀ μ : Volume g, C05_02.Volume g μ.ν →
    FormulaAt J μ (orientedDensity P hd D F)

def twistedResult : Prop := ∀ m, geometricResult m

end IndexGeometry.GEO12.D01_07
