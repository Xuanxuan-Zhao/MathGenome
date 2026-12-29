import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.P201.U059.Objects
import Mathlib.Analysis.InnerProductSpace.l2Space

/-! R057-P2-01-060. Complexification of arbitrary real bases and dense families. -/
open P201 Specs.NotesR057.P201.U059
open scoped InnerProductSpace
namespace Specs.NotesR057.P201.U060

def inner_ofRealH : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (u : Hℝ Ω) (x : Hℂ Ω),
  ⟪ofRealH Ω u, x⟫_ℂ = (⟪u, reH Ω x⟫_ℝ : ℂ) + Complex.I * (⟪u, imH Ω x⟫_ℝ : ℂ)

def norm_sq_inner_ofRealH : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (u : Hℝ Ω) (x : Hℂ Ω),
  ‖⟪ofRealH Ω u, x⟫_ℂ‖ ^ 2 = ⟪u, reH Ω x⟫_ℝ ^ 2 + ⟪u, imH Ω x⟫_ℝ ^ 2

def liftBasis : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (b : HilbertBasis ℕ ℝ (Hℝ Ω)),
  ∃ e : HilbertBasis ℕ ℂ (Hℂ Ω), ∀ i, e i = ofRealH Ω (b i)

def denseSpanV : Prop := ∀ {m : ℕ} (Ω : Domain (m+1)) (v : ℕ → Vℝ Ω),
  (Submodule.span ℝ (Set.range v)).topologicalClosure = ⊤ →
  (Submodule.span ℂ (Set.range (fun i => ofRealV Ω (v i)))).topologicalClosure = ⊤

end Specs.NotesR057.P201.U060
