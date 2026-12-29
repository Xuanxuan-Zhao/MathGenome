import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.FiniteSheaf

noncomputable section
open Filter Topology TopologicalSpace
namespace FourVolumes.AN05.FiberManyVariables
open FiniteSheaf

def Matches {d r : ℕ} (B : Box d r) {U : Opens (Cn d)} (s : Family B U)
    (x : Cn d) (c : Powers B → Cn d → ℂ) : Prop :=
  (∃ V : Opens (Cn d), x ∈ V ∧ ∀ a, DifferentiableOn ℂ (c a) V) ∧
  ∀ z : locus B U, base z.val = x → ∃ g : germRing z.val,
    g.val = ((fun y : Cn (d+r) => ∑ a, c a (base y) * ∏ i, trans y i ^ (a i).val) :
      Germ (𝓝 z.val) ℂ) ∧ Ideal.Quotient.mk _ g = s z

def positiveFiber : Prop :=
  ∀ {d r : ℕ} (B : Box d r), 0 < r → (∀ i, 0 < B.deg i) →
    ∀ (U : Opens (Cn d)), U ≤ B.D → ∀ s : Family B U, Section B U s →
      ∀ x ∈ U, (∃ c, Matches B s x c) ∧
        ∀ c c', Matches B s x c → Matches B s x c' → ∀ a, c a x = c' a x

end FourVolumes.AN05.FiberManyVariables
