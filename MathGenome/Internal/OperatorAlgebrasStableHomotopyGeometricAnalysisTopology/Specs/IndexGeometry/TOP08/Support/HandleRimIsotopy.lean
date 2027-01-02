import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.HandleMiddleCollars

noncomputable section
namespace IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
open JointTopology HandleData Set Topology
open scoped unitInterval

abbrev Ann (k q : ℕ) := Rim k q × I

def annCoord {k q : ℕ} (p : Ann k q) := ((p.1.1.val, p.1.2.val), p.2.val)

def trackPlots (k q : ℕ) : Plots (Ann k q × I) :=
  ambient (fun p => (annCoord p.1, p.2.val))

structure RimIsotopy (k q : ℕ) where
  h : I → Ann k q ≃ₜ Ann k q
  start : ∀ p, h 0 p = p
  fixed : ∀ t z, h t (z, 0) = (z, 0)
  track : (Ann k q × I) ≃ₜ (Ann k q × I)
  track_eq : ∀ p, track p = (h p.2 p.1, p.2)
  smooth : ∀ p, matchesAt (trackPlots k q) (trackPlots k q) track p

def rim_isotopySpec : Prop :=
  ∀ {k q : ℕ}, 0 < k → 0 < q → ∀ {r : ℝ} (hr : 0 < r)
    (j : Rim k q × Ico (0 : ℝ) r → Ann k q),
    openProduct (ambient (fun p => ((p.1.1.val, p.1.2.val), p.2.val)))
      (ambient annCoord) j →
    (∀ z, j (z, ⟨0, le_rfl, hr⟩) = (z, 0)) →
    ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ H : RimIsotopy k q, (∀ t (p : Ann k q), ε ≤ p.2.val → H.h t p = p) ∧
        ∃ δ : ℝ, 0 < δ ∧ δ < min r ε ∧
          ∀ (z : Rim k q) (s : I) (u : Ico (0 : ℝ) r),
            s.val = u.val → s.val < δ → H.h 1 (z,s) = j (z,u)

end IndexGeometry.TOP08.HandleBlockGeometry.Trace.Middle.ReverseProfiles
