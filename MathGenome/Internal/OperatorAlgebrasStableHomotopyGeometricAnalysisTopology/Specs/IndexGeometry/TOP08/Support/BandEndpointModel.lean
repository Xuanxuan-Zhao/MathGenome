import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandPinch
noncomputable section
namespace IndexGeometry.TOP08.BandEndpointModelSpec
open Geometry Surgery JointTopology.HandleData Set NormedSpace BandPinchSpec BandArcSpec
open scoped InnerProductSpace

def result : Prop :=
  ∀ {q r : ℕ} {M : Space} (C B T : Datum M q r) (u v Y : S q)
    (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (h : ℝ), 0 < h → R u.val = v.val → Y.val = -v.val →
  ∀ (L : Collar T) (z : S r) (d : Ioo (-L.germ.width) L.germ.width), 0 < d.val →
  ∀ (A : Path (core C u) (slice L z d v))
    (Q : ∀ w, Path (core T w) (slice L z d w)),
    Continuous (fun a : S q × unitInterval => Q a.1 a.2) →
  ∀ (l τ b : ℝ), l < 0 → τ ∈ Ioo (0:ℝ) 1 → 0 < b →
  ∀ (K : S q × ℝ → M) (e : S q → ℝ) (F : V (q+1) → V (q+1)),
    ContinuousOn K (N u h ×ˢ Icc l 1) → Continuous e → Continuous F →
    (∀ a ∈ N u h, K (a,l) = core C a ∧ e a ∈ Icc l 1) →
    (∀ t : unitInterval, K (u,if t.val ≤ 1/2 then l*(1-2*t.val) else 2*t.val-1) = A t) →
    (∀ a ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = R a.val ∧
      Radial L w z (d.val + b*(1-t)) (K (a,t))) →
    F 0 = Y.val →
    (∀ a ∉ N u h, core B a = core C a) →
    (∀ (a : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p →
      (‖p‖ ∈ Icc (2*h) (3*h) → core B a = core C a) ∧
      (‖p‖ ∈ Icc h (2*h) → core B a = K (a,e a)) ∧
      (‖p‖ = 2*h → e a = l) ∧
      (‖p‖ = h → τ < e a ∧ F p = v.val + R p ∧
        (1+d.val)*‖F p‖-1 = d.val + b*(1-e a)) ∧
      (‖p‖ ≤ h → (p ≠ 0 → 0 < ⟪R p,F p⟫_ℝ) ∧
        ∃ w : S q, w.val = normalize (F p) ∧
          Radial L w z ((1+d.val)*‖F p‖-1) (core B a))) →
    core B u = slice L z d Y ∧
    ∃ (f : C(S q,M)) (H : C(unitInterval × S q,M)),
      Model C T u v R (A.trans (Q v).symm) h f ∧
      (∀ a, H (0,a) = core B a) ∧ (∀ a, H (1,a) = f a) ∧
      (∀ t a, a ∉ N u h → H (t,a) = core C a) ∧
      ∀ t, ∃ s, H (t,u) = Q Y s
end IndexGeometry.TOP08.BandEndpointModelSpec
