import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.SReorderUpper

namespace JointTopology.CollarMotion
open HandleData SurgeryData Set
universe u

def compressCollarType : Prop :=
  ∀ {d k q : ℕ}, 0 < k → 0 < q →
  ∀ {W Y : Body.{u} (d+1)} {L M : Closed.{u} d} {F : Face W L} {G : Face Y M}
    {a : Framing L k q} (S : Step F G a), CompactSpace W.X →
  let R := S.glue.rounding
  let B := fun (z : Rim k q) (v : ℝ) (hv : v ∈ Ioo (-R.radius) 0) =>
    R.left (z,⟨(0,v),⟨by simpa using R.pos.trans R.small,
      abs_lt.mpr ⟨hv.1,hv.2.trans (R.pos.trans R.small)⟩⟩,le_rfl⟩)
  let N := {x | ∃ z v hv, B z v hv = x}
  ∀ (l h : ℝ), 0 < l → l < h → h < R.radius →
  ∀ (g j : ℝ × ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) g → ContDiff ℝ (⊤ : ℕ∞) j →
    (∀ t : ℝ, StrictMono fun x : ℝ => g (t,x)) →
    (∀ t : ℝ, StrictMono fun x : ℝ => j (t,x)) →
    (∀ t x, g (t,j (t,x)) = x) → (∀ t x, j (t,g (t,x)) = x) →
    (∀ t x, h ≤ |t| ∨ x ≤ l ∨ h ≤ x → g (t,x) = x) →
    (∀ t x, h ≤ |t| ∨ x ≤ l ∨ h ≤ x → j (t,x) = x) →
    Disjoint N (range (F.map ∘ a.a)) ∧
    ∃ e : Y.X ≃ₜ Y.X, IsDiffeomorphism Y.smooth Y.smooth e ∧
      (∀ p, e (S.glue.block p) = S.glue.block p) ∧
      (∀ x ∈ boundary W.smooth, x ∉ N → e (S.glue.old x) = S.glue.old x) ∧
      ∀ z v hv, ∃ hw : -g (0,-v) ∈ Ioo (-R.radius) 0,
        e (S.glue.old (B z v hv)) = S.glue.old (B z (-g (0,-v)) hw)

end JointTopology.CollarMotion
