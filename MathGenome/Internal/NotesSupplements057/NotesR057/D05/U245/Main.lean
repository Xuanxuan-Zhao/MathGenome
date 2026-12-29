import MathGenome.Internal.NotesSupplements057.Specs.NotesR057.D05.U245.Main
import MathGenome.Internal.D05.M15.InnerTensor.ExteriorMetric

/-! R057-D05-245. -/
namespace NotesR057.D05.U245
open scoped ComplexConjugate

theorem coordinate : Specs.NotesR057.D05.U245.coordinate := by
  intro F V I _ _ _ _ _ b p
  exact D05.M15.InnerTensor.ExteriorMetric.basisMetric_axioms b p

theorem negativeLine : Specs.NotesR057.D05.U245.negativeLine := by
  unfold Specs.NotesR057.D05.U245.negativeLine
  intro e h H
  have diag (x) : H x x = ((-‖e x‖ ^ 2 : ℝ) : ℂ) := by
    simp only [H, h, neg_mul, Complex.mul_conj', Complex.ofReal_neg, Complex.ofReal_pow]
  have neg (x) (hx : x ≠ 0) : (H x x).re < 0 := by
    rw [diag, Complex.ofReal_re]
    exact neg_neg_of_pos (pow_pos (norm_pos_iff.mpr (fun he => hx (e.injective (he.trans (map_zero e).symm)))) 2)
  have zero : H 0 0 = 0 := by simp [H, h]
  have noUnit (x) : H x x ≠ 1 := by
    by_cases hx : x = 0
    · rw [hx, zero]
      exact zero_ne_one
    · intro heq
      have hn := neg x hx
      rw [heq, Complex.one_re] at hn
      exact (not_lt_of_ge zero_le_one) hn
  refine ⟨?_, ?_, ?_, diag, neg, zero, noUnit, ?_⟩
  · intro u v
    simp only [H, e, exteriorPower.oneEquiv_ιMulti]
    exact (Matrix.det_fin_one (Matrix.of fun i j => h (u i) (v j))).symm
  · intro a b x y z
    simp only [H, h, map_add, map_smul, smul_eq_mul]
    ring
  · intro x y
    simp [H, h, mul_comm]
  · intro I b hb
    have : Nontrivial (⋀[ℂ]^1 ℂ) := e.toEquiv.nontrivial
    obtain ⟨i⟩ := b.index_nonempty
    exact noUnit (b i) (hb i)

end NotesR057.D05.U245
