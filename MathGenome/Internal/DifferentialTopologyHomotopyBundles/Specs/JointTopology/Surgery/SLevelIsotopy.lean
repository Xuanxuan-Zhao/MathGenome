import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SSurgery

noncomputable section
namespace JointTopology.ReorderData.Lower
open HandleData Set SmoothManifolds
universe u

structure LevelPath {d : ℕ} (M : Closed.{u} d) where
  act : ℝ → M.X → M.X
  zero : act 0 = id
  track : (ℝ × M.X) ≃ₜ (ℝ × M.X)
  eval : ∀ p, track p = (p.1, act p.1 p.2)
  product : openProduct (pair (ambient (id : ℝ → ℝ)) (charts M.smooth))
    (pair (ambient (id : ℝ → ℝ)) (charts M.smooth)) track

def extendLevelPathType : Prop :=
  ∀ {d : ℕ} {M : Closed.{u} d} {Y : Body.{u} (d+1)} (G : Face Y M) (φ : LevelPath M),
    ∃ t : Y.X ≃ₜ Y.X, openProduct (charts Y.smooth) (charts Y.smooth) t ∧
      (∀ y, t (G.map y) = G.map (φ.act 1 y)) ∧
      ∀ x ∈ boundary Y.smooth, x ∉ range G.map → t x = x

end JointTopology.ReorderData.Lower
