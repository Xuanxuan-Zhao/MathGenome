import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GermChains

open Set Filter Topology
namespace JointExpansions.AN14

/-- On every interval without an interior breakpoint the path is affine. -/
def PolygonOn (a b : ℝ) (p : ℝ → ℂ) : Prop :=
  ∃ S : Finset ℝ, ∀ x y : ℝ, a ≤ x → x < y → y ≤ b →
    (∀ z ∈ S, z ∉ Ioo x y) → ∃ A B : ℂ, ∀ t ∈ Icc x y, p t = A + t • B

def PlanePath (D : Set ℂ) (a b : ℂ) (p : ℝ → ℂ) : Prop :=
  ContinuousOn p (Icc 0 1) ∧ MapsTo p (Icc 0 1) D ∧ p 0 = a ∧ p 1 = b

def FixedHomotopy (D : Set ℂ) (a b : ℂ) (p q : ℝ → ℂ) : Prop :=
  ∃ H : ℝ × ℝ → ℂ, ContinuousOn H (Icc 0 1 ×ˢ Icc 0 1) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, PlanePath D a b (fun t => H (s,t))) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, H (0,t) = p t ∧ H (1,t) = q t

def StartsChain (a : ℂ) (f : ℂ → ℂ) (p : ℝ → ℂ) (F : ℝ → ℂ → ℂ) : Prop :=
  MerChain (Icc 0 1) p F ∧ F 0 =ᶠ[𝓝[≠] a] f

namespace Expected

def polygonRepresentative : Prop :=
  ∀ {D : Set ℂ} {a b : ℂ} {p : ℝ → ℂ}, IsOpen D → PlanePath D a b p →
    ∃ q, PlanePath D a b q ∧ PolygonOn 0 1 q ∧ FixedHomotopy D a b p q

def polygonHomotopy : Prop :=
  ∀ {D : Set ℂ} {a b : ℂ} {f : ℂ → ℂ}, IsOpen D → MeromorphicAt f a →
    (∀ c p, PlanePath D a c p → PolygonOn 0 1 p → ∃ F, StartsChain a f p F) →
    ∀ {p q F G}, PlanePath D a b p → PlanePath D a b q →
      PolygonOn 0 1 p → PolygonOn 0 1 q → FixedHomotopy D a b p q →
      StartsChain a f p F → StartsChain a f q G → F 1 =ᶠ[𝓝[≠] b] G 1

end Expected
end JointExpansions.AN14
