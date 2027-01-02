import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SignatureRadial

noncomputable section
namespace IndexGeometry.GEO12.SignatureFrameEvaluation
open Geometry Forms Characteristic SignatureRadial SupertraceDensity Getzler Equiv
open scoped Matrix
variable {M : Manifold} {n k m : ℕ}

def frameCurvature (g : RiemannianMetric M) (p : M) (b : Frame M p)
    (h : n = M.dim) (i j : Fin n) : Spin.Rotation n :=
  Matrix.of fun a d =>
    g.g p (Geometry.curvature g (extend p (b (Fin.cast h i)))
      (extend p (b (Fin.cast h j))) (extend p (b (Fin.cast h d))) p)
      (b (Fin.cast h a))

def left (i : Fin k) : Fin (2*k) := ⟨2*i.val, by omega⟩
def right (i : Fin k) : Fin (2*k) := ⟨2*i.val+1, by omega⟩

def alt (A : Fin (2*m) → Fin (2*m) → Spin.Rotation (2*m))
    (P : Spin.Rotation (2*m) → ℂ) :=
  ∑ σ : Perm (Fin (2*m)), Perm.sign σ •
    (((∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
      (-1 : ℂ)^(m-s.card) * P (∑ i ∈ s, A (σ (left i)) (σ (right i)))) /
      (Nat.factorial m : ℂ)) / 2^m)

def frameEvaluation : Prop :=
  ∀ {M : Manifold}, Closed M → ∀ (g : RiemannianMetric M) (o : Orientation M)
    (k : ℕ) (hd : M.dim = 4*k), 0 < M.dim →
    let h : 2*(2*k) = M.dim := by omega
    let L : ScalarForm M ℂ M.dim := h ▸ lForm g (2*k)
    SmoothScalar L ∧ ∀ (p : M) (b : Frame M p), orthonormal g p b → o.sign p b = 1 →
      L p b = alt (frameCurvature g p b h) (fun x => lPoly (2*k) (x.map Complex.ofReal))

end IndexGeometry.GEO12.SignatureFrameEvaluation
