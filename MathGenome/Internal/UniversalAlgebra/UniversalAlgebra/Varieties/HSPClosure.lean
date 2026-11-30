import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Varieties.OperatorReordering
import Mathlib.Order.Bounds.Defs

universe s u w

namespace UniversalAlgebra.AlgClass

variable {sig : Signature.{s}} {K L : AlgClass.{s, u} sig}

theorem le_HSP (K : AlgClass.{s, u} sig) : K ⊆ HSP K :=
  (le_P K).trans ((le_S (P K)).trans (le_H (S (P K))))

theorem HSP_isVariety (K : AlgClass.{s, u} sig) : (HSP K).IsVariety := by
  have hH : (HSP K).ClosedUnderHomomorphicImages := by
    change H (H (S (P K))) ⊆ H (S (P K))
    rw [H_idempotent]
  have hI : (HSP K).ClosedUnderIsomorphisms := by
    intro A hA
    obtain ⟨B, hB, ⟨e⟩⟩ := hA
    exact hH ⟨B, hB, e.toHom, e.toEquiv.surjective⟩
  have hS : (HSP K).ClosedUnderSubalgebras := by
    change S (HSP K) ⊆ HSP K
    calc
      S (HSP K) ⊆ H (S (S (P K))) := SH_subset_HS (S (P K))
      _ = HSP K := congrArg H (S_idempotent (P K))
  have hP : (HSP K).ClosedUnderProducts := by
    change P (HSP K) ⊆ HSP K
    calc
      P (HSP K) ⊆ H (P (S (P K))) := PH_subset_HP (S (P K))
      _ ⊆ H (S (P (P K))) := H_mono (PS_subset_SP (P K))
      _ = HSP K := congrArg (H ∘ S) (P_idempotent K)
  exact ⟨hI, hH, hS, hP⟩

theorem HSP_le (hKL : K ⊆ L) (hL : L.IsVariety) : HSP K ⊆ L := by
  obtain ⟨_, hH, hS, hP⟩ := hL
  calc
    HSP K ⊆ H (S L) := H_mono (S_mono ((P_mono hKL).trans hP))
    _ ⊆ H L := H_mono hS
    _ ⊆ L := hH

/-- One application of products, subalgebras, and homomorphic images generates a variety. -/
theorem HSP_isLeast (K : AlgClass.{s, u} sig) :
    IsLeast {L : AlgClass.{s, u} sig | K ⊆ L ∧ L.IsVariety} (HSP K) := by
  refine ⟨⟨le_HSP K, HSP_isVariety K⟩, ?_⟩
  intro L hL
  exact HSP_le hL.1 hL.2

end UniversalAlgebra.AlgClass

namespace UniversalAlgebra.SetAlgClass

variable {sig : Signature.{s}} {K L : SetAlgClass.{s, w} sig}

theorem le_HSP (K : SetAlgClass.{s, w} sig) : K ≤ HSP K :=
  (le_P K).trans ((le_S (P K)).trans (le_H (S (P K))))

theorem HSP_isVariety (K : SetAlgClass.{s, w} sig) : (HSP K).IsVariety := by
  have hH : H (HSP K) ≤ HSP K := by
    change H (H (S (P K))) ≤ H (S (P K))
    rw [H_idempotent]
  have hI : (HSP K).ClosedUnderIsomorphisms := by
    rintro A ⟨B, hB, ⟨e⟩⟩
    exact hH A ⟨B, hB, e.toHom, e.toEquiv.surjective⟩
  have hS : S (HSP K) ≤ HSP K := by
    calc
      S (HSP K) ≤ H (S (S (P K))) := SH_subset_HS (S (P K))
      _ = HSP K := congrArg H (S_idempotent (P K))
  have hP : P (HSP K) ≤ HSP K := by
    calc
      P (HSP K) ≤ H (P (S (P K))) := PH_subset_HP (S (P K))
      _ ≤ H (S (P (P K))) := H_mono (PS_subset_SP (P K))
      _ = HSP K := congrArg (H ∘ S) (P_idempotent K)
  exact ⟨hI, hH, hS, hP⟩

theorem HSP_le (hKL : K ≤ L) (hL : L.IsVariety) : HSP K ≤ L := by
  obtain ⟨_, hH, hS, hP⟩ := hL
  calc
    HSP K ≤ H (S L) := H_mono (S_mono ((P_mono hKL).trans hP))
    _ ≤ H L := H_mono hS
    _ ≤ L := hH

/-- HSP is the least variety containing the given class of set algebras. -/
theorem HSP_isLeast (K : SetAlgClass.{s, w} sig) :
    IsLeast {L : SetAlgClass.{s, w} sig | K ≤ L ∧ L.IsVariety} (HSP K) := by
  refine ⟨⟨le_HSP K, HSP_isVariety K⟩, ?_⟩
  intro L hL
  exact HSP_le hL.1 hL.2

end UniversalAlgebra.SetAlgClass
