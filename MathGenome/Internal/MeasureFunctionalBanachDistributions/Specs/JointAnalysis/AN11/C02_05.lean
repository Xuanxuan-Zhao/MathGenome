import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.ProperConvolution

open P102.U4
open scoped Pointwise
namespace JointAnalysis.AN11.Conv
variable {d : ℕ}

def TripleProper (u v w : Dist d) : Prop :=
  ∀ K : Set (Space d), IsCompact K →
    IsCompact ((relativeSupport u ×ˢ relativeSupport v ×ˢ relativeSupport w) ∩
      (fun p : Space d × Space d × Space d => p.1 + p.2.1 + p.2.2) ⁻¹' K)

def Associated (u v w : Dist d) : Prop :=
  ∃ a b : Dist d, Convolution u v a ∧ Convolution v w b ∧
    Proper a w ∧ Proper u b ∧
    ∃! z : Dist d, Convolution a w z ∧ Convolution u b z

def InTranslate (C : Set (Space d)) (u : Dist d) : Prop :=
  ∃ a : Space d, ∀ x ∈ relativeSupport u, x - a ∈ C

namespace Expected

def pair : Prop :=
  ∀ {d : ℕ} (u v : Dist d), Proper u v →
    (∃! w, Convolution u v w) ∧ Proper v u ∧
    ∀ w, Convolution u v w →
      Convolution v u w ∧ relativeSupport w ⊆ relativeSupport u + relativeSupport v ∧
      ∀ α : MultiIndex d,
        Proper (distributionPartial α u) v ∧ Proper u (distributionPartial α v) ∧
        Convolution (distributionPartial α u) v (distributionPartial α w) ∧
        Convolution u (distributionPartial α v) (distributionPartial α w)

def assoc : Prop :=
  ∀ {d : ℕ} (u v w : Dist d), TripleProper u v w →
    Proper u v → Proper v w → Associated u v w

def compactCase : Prop :=
  ∀ {d : ℕ} (u v w : Dist d),
    (IsCompact (relativeSupport u) ∧ IsCompact (relativeSupport v) ∨
     IsCompact (relativeSupport u) ∧ IsCompact (relativeSupport w) ∨
     IsCompact (relativeSupport v) ∧ IsCompact (relativeSupport w)) →
    TripleProper u v w ∧ Proper u v ∧ Proper v w ∧ Associated u v w

/-- A convex cone is specified by closure under nonnegative scaling and addition. -/
def coneCase : Prop :=
  ∀ {d : ℕ} (u v w : Dist d) (C : Set (Space d)),
    IsClosed C → (∀ t : ℝ, 0 ≤ t → ∀ x ∈ C, t • x ∈ C) →
    (∀ x ∈ C, ∀ y ∈ C, x + y ∈ C) →
    (∀ x ∈ C, -x ∈ C → x = 0) →
    InTranslate C u → InTranslate C v → InTranslate C w →
    TripleProper u v w ∧ Proper u v ∧ Proper v w ∧ Associated u v w

end Expected
end JointAnalysis.AN11.Conv
