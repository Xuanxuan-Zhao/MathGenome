import MathGenome.Internal.FunctionalAnalysis.Specs.ExpandedFA.PartV.SchurLp

/-! R057-D16-695. Unit boxes and their triangular convolution images. -/
noncomputable section
open MeasureTheory ExpandedFA.PartV.SchurLp
open scoped ENNReal
namespace NotesR057.D16.U695

variable (𝕜 : Type*) [RCLike 𝕜]

def box (z : ℝ × ℝ) : 𝕜 :=
  (Set.Icc (0 : ℝ) 1).indicator (fun _ => (1 : 𝕜)) (z.1 - z.2)

def input (j : ℕ) : ℝ → 𝕜 :=
  (Set.Icc (3 * (j : ℝ)) (3 * j + 1)).indicator (fun _ => 1)

def triangle (j : ℕ) (x : ℝ) : 𝕜 :=
  RCLike.ofReal (max 0 (1 - |x - 3 * (j : ℝ) - 1|))

def TriangleSpec : Prop :=
  (box ℝ = fun z => Spec.boxKernel (z.1 - z.2)) ∧
  ∀ (K : Type) [RCLike K] [MeasurableSpace K] [BorelSpace K],
    Measurable (box K) ∧ KernelBounds volume volume (box K) 1 1 ∧
    (∀ (j : ℕ) (x : ℝ),
      Integrable (fun y => box K (x,y) * input K j y) volume ∧
      kernelValue volume (box K) (input K j) x = triangle K j x) ∧
    (∀ j : ℕ, triangle K j (3 * (j : ℝ) + 1) = 1 ∧
      Function.support (triangle K j) ⊆ Set.Icc (3 * (j : ℝ)) (3 * j + 2)) ∧
    (Pairwise fun i j => Disjoint (Function.support (triangle K i))
      (Function.support (triangle K j))) ∧
    ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ∞ → ∀ j : ℕ,
      (∃ h : MemLp (input K j) p volume, ‖h.toLp (input K j)‖ = 1) ∧
      MemLp (triangle K j) p volume

end NotesR057.D16.U695
