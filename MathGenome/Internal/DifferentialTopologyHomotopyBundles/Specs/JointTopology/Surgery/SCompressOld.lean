import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderUpper

namespace JointTopology.Surgery
open HandleData SurgeryData Set
universe u

def compressOldType : Prop :=
  ∀ {d k q : ℕ} {W Y : Body.{u} (d+1)} {L M : Closed.{u} d}
    {F : Face W L} {G : Face Y M} {a : Framing L k q},
  0 < k → 0 < q → ∀ (S : Step F G a), CompactSpace W.X →
  ∀ δ r : ℝ, 0 < δ → δ < r → r < S.glue.rounding.radius →
  let R := S.glue.rounding
  let ρ := R.radius
  let B := fun (z : Rim k q) (v : ℝ) (hv : v ∈ Ioo (-ρ) 0) =>
    R.left (z, ⟨(0,v), ⟨by simpa using R.pos.trans R.small,
      abs_lt.mpr ⟨hv.1,hv.2.trans (R.pos.trans R.small)⟩⟩, le_rfl⟩)
  ∃ (l h : ℝ) (g j : Plane → ℝ) (f : W.X → W.X),
    0 < l ∧ l < h ∧ h < ρ ∧
    ContDiff ℝ (⊤ : ℕ∞) g ∧ ContDiff ℝ (⊤ : ℕ∞) j ∧
    (∀ t : ℝ, StrictMono (fun x => g (t,x)) ∧ StrictMono (fun x => j (t,x)) ∧
      (∀ x, j (t,g (t,x)) = x) ∧ (∀ x, g (t,j (t,x)) = x) ∧
      ∀ x, h ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x ∧ j (t,x) = x) ∧
    (∀ v ∈ Ioo (-ρ) 0, -g (0,-v) ∈ Ioo (-ρ) 0 ∧ -j (0,-v) ∈ Ioo (-ρ) 0) ∧
    IsDiffeomorphism W.smooth W.smooth f ∧
    (∀ x ∈ boundary W.smooth, (¬ ∃ z v hv, B z v hv = x) → f x = x) ∧
    (∀ z v hv, ∃ hw, f (B z v hv) = B z (-j (0,-v)) hw) ∧
    ∀ p : Rim k q × leftHalf ρ, p.2.val ∈ square r →
      ∃ p' : Rim k q × leftHalf ρ, p'.2.val ∈ square r ∧
        p'.2.val.1 < δ ∧ -δ < p'.2.val.2 ∧ f (R.left p') = R.left p

end JointTopology.Surgery
