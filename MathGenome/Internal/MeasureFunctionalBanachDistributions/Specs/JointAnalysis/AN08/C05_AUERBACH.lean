import Mathlib.Analysis.RCLike.Lemmas

namespace JointAnalysis.AN08.Specs

def auerbachCoordinates : Prop :=
  ∀ (𝕜 E : Type*) [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] (n : ℕ) [NeZero n], Module.finrank 𝕜 E = n →
  ∃ (b : Module.Basis (Fin n) 𝕜 E) (f : Fin n → E →L[𝕜] 𝕜),
    (∀ i j, f i (b j) = if i = j then 1 else 0) ∧
    (∀ i, ‖b i‖ = 1 ∧ ‖f i‖ = 1) ∧
    ∀ a : Fin n → 𝕜,
      (Finset.univ.sup' Finset.univ_nonempty (fun i => ‖a i‖)) ≤ ‖∑ i, a i • b i‖ ∧
      ‖∑ i, a i • b i‖ ≤ ∑ i, ‖a i‖

end JointAnalysis.AN08.Specs
