import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.OpenCoreTwist

noncomputable section
open scoped Manifold ContDiff
open IndexGeometry.GEO12 IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
namespace IndexGeometry.TOP08.OpenCoreSpec
open CoreSpec NormalSpec NormalMapSpec
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

def reparametrize : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n k : ℕ} {R : Representative n A}
    {O : Set R.M} (h : Handle R O k) (ρ : SupportedRotation k),
    ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ h.disk (region k) →
    ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ h.chart (box k) →
    ∃ g : Handle R O k, g.chart = h.chart ∧
      (∀ p, g.disk p = h.disk (p.1,ρ.rot p.1 p.2)) ∧
      ContMDiffOn 𝓘(ℝ,Coord k) R.M.model ∞ g.disk (region k) ∧
      ContMDiffOn 𝓘(ℝ,Box k) R.M.model ∞ g.chart (box k) ∧
      g.disk '' region k = h.disk '' region k ∧
      (∀ x, g.disk (x,0) = h.disk (x,0)) ∧ opened g = opened h ∧ cap g = cap h ∧
      Set.EqOn (refDisk g) (refDisk h) (region k) ∧
      (∀ a : Tube R.M (k+1) (k+1),
        (∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
          h.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach a (x,v)) →
        ∀ x : Sphere (k+1), 0 ≤ x.val 0 → ∀ v : Disk (k+1),
          g.disk (((2 * (1+x.val 0))⁻¹ : ℝ) • polar x,v.val) = attach a (x,v)) ∧
      (∀ (x : Disk k) (u : Coord k),
        fderivWithin ℝ (R.b.emb ∘ g.disk) (region k) (pos (axis x)) u =
        fderivWithin ℝ (R.b.emb ∘ h.disk) (region k) (pos (axis x)) (u.1,ρ.rot x.val u.2)) ∧
      ∀ {Z : Set X} (b : Move R O Z) (x : Disk k) (L L' : FrameChange R.b.ambient),
        agrees b h (axis x) L → agrees b g (axis x) L' →
        ∀ {j : ℕ} (J : (Coord k × V j) ≃ₗ[ℝ] V R.b.ambient),
          (∀ u, J (u,0) = fderivWithin ℝ (R.b.emb ∘ h.disk) (region k) (pos (axis x)) u) →
          (∀ w, J (0,w) ∈ normal R.M R.b.emb (h.disk (pos (axis x)))) →
          L' = J.symm.trans ((twistColumns ρ x.val).symm.trans (J.trans L))

end IndexGeometry.TOP08.OpenCoreSpec
