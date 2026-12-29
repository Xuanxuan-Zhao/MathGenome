import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.AddSlab

open Set
open scoped Ring
namespace FourVolumes.AN05.Slab

def InvertibleHolo {n p : ℕ} (B : Space n → Mat p p) (V : Set (Space n)) : Prop :=
  (∀ x ∈ V, IsUnit (B x)) ∧
  ∀ i j, DifferentiableOn ℂ (fun x => B x i j) V ∧
    DifferentiableOn ℂ (fun x => (B x)⁻¹ʳ i j) V

def MultiplicativeSplitting : Prop :=
  ∀ {n : ℕ} (D : Set ℂ) (U : Set (Cn n)) (a b : ℝ),
    IsOpen D → Bornology.IsBounded D → Convex ℝ D → IsOpen U → a < b →
    ∀ p : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ E : Space n → Mat p p,
      BoundedHolo E ((left D b ∩ right D a) ×ˢ U) δ →
      ∃ B C : Space n → Mat p p, InvertibleHolo B (left D b ×ˢ U) ∧
        InvertibleHolo C (right D a ×ˢ U) ∧
        ∀ x ∈ (left D b ∩ right D a) ×ˢ U, 1 + E x = B x * C x

end FourVolumes.AN05.Slab
