import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandMeridians
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandRounding

noncomputable section
namespace IndexGeometry.TOP08.BandPinchSpec
open JointTopology.HandleData Geometry Surgery Set NormedSpace MeridianSpec BandRoundingSpec
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {M : Space} {q r : ℕ}

def ξ (u : S q) (p : V (q+1)) := normalize (u.val + p)

def N (u : S q) (h : ℝ) : Set (S q) :=
  {x | ∃ p : V (q+1), ⟪u.val,p⟫_ℝ = 0 ∧ ‖p‖ ≤ 3*h ∧ x.val = ξ u p}

def bubble (v : S q) (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (h : ℝ) (p : V (q+1)) :=
  let l := h^2 - ‖p‖^2
  (‖p‖^2 + l^2)⁻¹ • ((‖p‖^2 - l^2) • v.val + (2*l) • R p)

structure Model (C T : Datum M q r) (u v : S q) (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1))
    (L : Path (core C u) (core T v)) (h : ℝ) (f : C(S q,M)) : Prop where
  outside : ∀ x ∉ N u h, f x = core C x
  outer : ∀ (x : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → x.val = ξ u p →
    ‖p‖ ∈ Icc (2*h) (3*h) → ∃ y : S q, y.val = ξ u (((‖p‖-2*h)/h) • p) ∧ f x = core C y
  neck : ∀ (x : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → x.val = ξ u p →
    ‖p‖ ∈ Icc h (2*h) → ∃ t : unitInterval, t.val = (2*h-‖p‖)/h ∧ f x = L t
  innerDisk : ∀ (x : S q) (p : V (q+1)), ⟪u.val,p⟫_ℝ = 0 → x.val = ξ u p →
    ‖p‖ ≤ h → ∃ y : S q, y.val = bubble v R h p ∧ f x = core T y

def along (C : Datum M q r) {x y : S q} (a : Path x y) : Path (core C x) (core C y) :=
  a.map (show Continuous (core C) from C.embedding.continuous.comp (continuous_id.prodMk continuous_const))

def result : Prop :=
  ∀ {M : Space} {q r : ℕ}, 1 ≤ q → 1 ≤ r →
  ∀ (C B T : Datum M q r) (X Y u v : S q) (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (ε : ℤˣ),
    ⟪u.val,X.val⟫_ℝ ∈ Ioo (-1 : ℝ) 0 → v.val = -Y.val → R u.val = v.val →
    LinearMap.det R.toLinearEquiv.toLinearMap = -(ε.val : ℝ) →
  ∀ (α : Path X u) (β : Path v Y), Source α → Target R (tangent X u) β →
  ∀ (L : Path (core C u) (core T v)) (h : ℝ), 0 < h →
  ∀ (f : C(S q,M)), Model C T u v R L h f →
  ∀ (H : C(unitInterval × S q,M)), (∀ x, H (0,x) = core B x) → (∀ x, H (1,x) = f x) →
    core B X = core C X → (∀ t, H (t,X) = core C X) →
  ∀ (γ : Path (core C X) (core T Y)),
    let η := ((along C α).trans L).trans (along T β)
    (∀ previous, Adjust previous _ _ γ η → Comparison previous C B T X Y γ ε) ∧
    (η.Homotopic γ → ∀ (U : Set (S q)), u ∈ U →
      ∀ (G : Germs T) (z : S r) (d : Ioo (-G.width) G.width), 0 < d.val →
        core B u = G.radial ((Y,z),d) →
        (∃ W : Set (S q), IsOpen W ∧ Y ∈ W ∧
          (fun w => G.radial ((w,z),d)) '' W ⊆ core B '' U) →
        (∀ t, (∃ a : Ioo (-G.width) G.width, a.val ∈ Icc 0 d.val ∧
          H (t,u) = G.radial ((Y,z),a)) ∨ ∃ a : D r, H (t,u) = T.a (Y,a)) →
        BandSpec.Route C B T X Y γ U)

end IndexGeometry.TOP08.BandPinchSpec
