import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandTubes
import Mathlib.Analysis.Normed.Module.Normalize

noncomputable section
open scoped Manifold ContDiff Topology
open Set JointTopology.HandleData
namespace IndexGeometry.TOP08.MeridianSpec
open Geometry Surgery BandArcSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {M : Space} {q r n : ℕ} {I J K : Type}
open scoped InnerProductSpace
open NormedSpace

def tangent (X u : S q) : V (q+1) := normalize (X.val - ⟪u.val,X.val⟫_ℝ • u.val)

def Source {X u : S q} (α : Path X u) : Prop :=
  ∀ t, (α t).val = normalize ((1-t.val) • X.val + t.val • u.val)

def Target {v Y : S q} (R : V (q+1) ≃ₗᵢ[ℝ] V (q+1)) (e : V (q+1))
    (β : Path v Y) : Prop :=
  ∀ t, (β t).val = Real.cos (Real.pi*t.val) • v.val + Real.sin (Real.pi*t.val) • R e

variable {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

def Marked {ε : Fin n → ℤˣ} (D' : BandTubeSpec.System H ε) (k : Fin n) : Prop :=
  (H.v k).val = -(y (i k)).val ∧
  ⟪(H.u k).val,(x (j k)).val⟫_ℝ ∈ Ioo (-1 : ℝ) 0 ∧
  (D'.ends k).change (H.u k).val = (H.v k).val ∧
  ∃ (α : Path (x (j k)) (H.u k)) (β : Path (H.v k) (y (i k)))
      (p : Path (core (A (j k)) (H.u k)) ((A (j k)).a (H.u k,edge (H.w k))))
      (h : Path (slice (H.L (.inl (i k))) (H.z k) (H.d k) (y (i k))) (core (T (i k)) (y (i k)))),
    Source α ∧ Target (D'.ends k).change (tangent (x (j k)) (H.u k)) β ∧
    (∀ t, p t = (A (j k)).a (H.u k,⟨t.val • (H.w k).val,by
      rw [norm_smul,Real.norm_of_nonneg t.property.1,mem_sphere_zero_iff_norm.mp (H.w k).property,mul_one]
      exact t.property.2⟩)) ∧
    (∀ t, (∃ s ∈ Icc (0 : ℝ) (H.d k).val, Radial (H.L (.inl (i k))) (y (i k)) (H.z k) s (h t)) ∨
       ∃ a : unitInterval, ∃ b : D r, b.val = a.val • (H.z k).val ∧ h t = (T (i k)).a (y (i k),b)) ∧
    (((α.map (show Continuous (core (A (j k))) from
      (A (j k)).embedding.continuous.comp (continuous_id.prodMk continuous_const))).trans p).trans
      (H.arc k) |>.trans ((β.map (show Continuous (slice (H.L (.inl (i k))) (H.z k) (H.d k)) from
        (H.L (.inl (i k))).germ.patch.1.continuous.comp
          ((continuous_id.prodMk continuous_const).prodMk continuous_const))).trans h)).Homotopic (γ k)

def result : Prop :=
  ∀ {M : Space} {q r : ℕ}, ClosedSpace M → Nonempty (GEO12.Orientation M) →
    5 ≤ M.dim → 1 ≤ q → 1 ≤ r →
    ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
      (T : I → Datum M q r) (A : J → Datum M q r) (F : K → Datum M q r),
    let family := Sum.elim T (Sum.elim A F)
    Pairwise (fun i j => Disjoint (range (family i).a) (range (family j).a)) →
    ∀ (n : ℕ) (i : Fin n → I) (j : Fin n → J) (x : J → S q) (y : I → S q)
      (γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k))))
      (ε : Fin n → ℤˣ),
    ∀ (c : BandArcSpec.Interval) (H : BandArcSpec.System c T A F i j x y γ),
    BandTubeSpec.System H ε →
    ∃ (G : BandArcSpec.System c T A F i j x y γ) (D' : BandTubeSpec.System G ε),
      ∀ k, Marked G D' k
end IndexGeometry.TOP08.MeridianSpec
