import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Darboux

namespace Specs.FourVolumes.AN01.C05_05
open _root_.SingleVariableAnalysis.Riemann

def continuousIntegrable : Prop :=
  ∀ (f : ℝ → ℝ) {a b : ℝ}, a ≤ b → ContinuousOn f (Set.Icc a b) →
    RealIntegrable f a b

def integralLinear : Prop :=
  ∀ (n : ℕ) (α : Fin n → ℝ) (f : Fin n → ℝ → ℝ) {a b : ℝ}, a ≤ b →
    ∀ h : ∀ j, RealIntegrable (f j) a b,
    ∃ H : RealIntegrable (fun x => ∑ j, α j * f j x) a b,
      realIntegral _ H = ∑ j, α j * realIntegral (f j) (h j)

def integrableSubinterval : Prop :=
  ∀ (f : ℝ → ℝ) {a b u v : ℝ}, RealIntegrable f a b →
    a ≤ u → u ≤ v → v ≤ b → RealIntegrable f u v

def integralSplit : Prop :=
  ∀ (f : ℝ → ℝ) {a b c : ℝ} (h : RealIntegrable f a b), a ≤ c → c ≤ b →
    ∃ (hl : RealIntegrable f a c) (hr : RealIntegrable f c b),
      realIntegral f h = realIntegral f hl + realIntegral f hr

def integralBound : Prop :=
  ∀ (f : ℝ → ℝ) {a b u v : ℝ} (h : RealIntegrable f a b)
    (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b),
    |realIntegral f (RealIntegrable.subinterval h hau huv hvb)| ≤
      (v - u) * sSup ((fun x => |f x|) '' Set.Icc u v)

def integralFiniteChanges : Prop :=
  ∀ (f g : ℝ → ℝ) {a b : ℝ} (hf : RealIntegrable f a b),
    {x | x ∈ Set.Icc a b ∧ f x ≠ g x}.Finite →
    ∃ hg : RealIntegrable g a b, realIntegral g hg = realIntegral f hf

end Specs.FourVolumes.AN01.C05_05
