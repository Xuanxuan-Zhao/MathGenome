import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.BVData

noncomputable section
open scoped ENNReal
namespace A056.BVData

abbrev L1Loc : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop := @A056.L1Loc

abbrev TendstoL1Loc : ∀ {n : ℕ}, Set (E n) → (ℕ → E n → ℝ) → (E n → ℝ) → Prop := @A056.TendstoL1Loc

abbrev divergence : ∀ {n : ℕ}, (E n → E n) → E n → ℝ := @A056.divergence

abbrev IsBVTest : ∀ {n : ℕ}, Set (E n) → (E n → E n) → Prop := @A056.IsBVTest

abbrev bvVariation : ∀ {n : ℕ}, (E n → ℝ) → Set (E n) → ℝ≥0∞ := @A056.bvVariation

abbrev IsBVLoc : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop := @A056.IsBVLoc

abbrev distributionalGradient : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → (E n → E n) → ℝ := @A056.distributionalGradient

abbrev RepresentsGradient : ∀ {n : ℕ}, (Ω : Set (E n)) → (E n → ℝ) → LocalVectorMeasure Ω (E n) → Prop := @A056.RepresentsGradient

abbrev HasWeakGradient : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → (E n → E n) → Prop := @A056.HasWeakGradient

abbrev MemW11 : ∀ {n : ℕ}, Set (E n) → (E n → ℝ) → Prop := @A056.MemW11

end A056.BVData
