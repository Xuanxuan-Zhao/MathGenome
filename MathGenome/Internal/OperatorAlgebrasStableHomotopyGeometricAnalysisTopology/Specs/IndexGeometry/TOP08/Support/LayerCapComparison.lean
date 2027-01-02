import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandPinch
noncomputable section
namespace IndexGeometry.TOP08.LayerCapComparisonSpec
open Geometry Surgery JointTopology.HandleData Set NormedSpace BandPinchSpec BandArcSpec
open scoped InnerProductSpace

def result : Prop :=
  ∀ {q r : ℕ} {M : Space}, 2 ≤ q → 2 ≤ r →
  ∀ (C T : Datum M q r) (B : S q → M), Continuous B → ∀ (u v Y : S q)
    (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (h : ℝ), 0 < h → R u.val = v.val → Y.val = -v.val →
  ∀ (η d : ℝ) (hd : d ∈ Ioo (0:ℝ) η) (P : S q × Ioo (0:ℝ) η → M), Continuous P →
  ∀ (A : Path (core C u) (P (v,⟨d,hd⟩)))
    (Q : ∀ w, Path (core T w) (P (w,⟨d,hd⟩))),
    Continuous (fun a : S q × unitInterval => Q a.1 a.2) →
  ∀ (l τ b : ℝ), l < 0 → τ ∈ Ioo (0:ℝ) 1 → 0 < b →
  ∀ (K : S q × ℝ → M) (e : S q → ℝ) (F : V (q+1) → V (q+1)),
    ContinuousOn K (N u h ×ˢ Icc l 1) → Continuous e → Continuous F →
    (∀ a ∈ N u h, K (a,l) = core C a ∧ e a ∈ Icc l 1) →
    (∀ t : unitInterval, K (u,if t.val ≤ 1/2 then l*(1-2*t.val) else 2*t.val-1) = A t) →
    (∀ a ∈ N u h, ∀ t ∈ Ioc τ 1, ∃ w : S q, w.val = R a.val ∧
      ∃ s : Ioo (0:ℝ) η, s.val = d + b*(1-t) ∧ K (a,t) = P (w,s)) →
    F 0 = Y.val →
    (∀ a ∉ N u h, B a = core C a) →
    (∀ (a : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → a.val = ξ u p →
      (‖p‖ ∈ Icc (2*h) (3*h) → B a = core C a) ∧
      (‖p‖ ∈ Icc h (2*h) → B a = K (a,e a)) ∧
      (‖p‖ = 2*h → e a = l) ∧
      (‖p‖ = h → τ < e a ∧ F p = v.val + R p ∧
        (1+d)*‖F p‖-1 = d + b*(1-e a)) ∧
      (‖p‖ ≤ h → (p ≠ 0 → 0 < ⟪R p,F p⟫_ℝ) ∧
        ∃ w : S q, w.val = normalize (F p) ∧
          ∃ s : Ioo (0:ℝ) η, s.val = (1+d)*‖F p‖-1 ∧ B a = P (w,s))) →
    B u = P (Y,⟨d,hd⟩) ∧
    ∃ (f : C(S q,M)) (H : C(unitInterval × S q,M)),
      Model C T u v R (A.trans (Q v).symm) h f ∧
      (∀ a, H (0,a) = B a) ∧ (∀ a, H (1,a) = f a) ∧
      (∀ t a, a ∉ N u h → H (t,a) = core C a) ∧
      ∀ t, ∃ s, H (t,u) = Q Y s
end IndexGeometry.TOP08.LayerCapComparisonSpec
