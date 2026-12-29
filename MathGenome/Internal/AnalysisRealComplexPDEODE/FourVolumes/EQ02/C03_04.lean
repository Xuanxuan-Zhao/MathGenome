import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.C03_04
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.SmoothData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ02.VariationPartitions

open D13Unified D13Unified.Ch06.HigherVariations
namespace FourVolumes.EQ02.C03_04
open VariationSpec C03_04Spec
universe u v

set_option backward.isDefEq.respectTransparency false in
private lemma second_of_law {X Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {G : AutonomousODE Z} {z : Z} {L : X → Z}
    {g b : ℝ → X → X} {s t : ℝ} {x : X}
    (h : Law G z L g b s t x 2 (by decide)) : Second g b t x := by
  classical
  unfold Second
  intro Y A v w
  obtain ⟨_, _, hwhole, hd⟩ := h.2 ![v,w]
  -- Extend the sole partition of Fin 1 by a singleton or by insertion.
  have he := (OrderedFinpartition.extendEquiv 1).sum_comp (term g b t x ![v,w])
  rw [Fintype.sum_sigma] at he
  simp only [Fintype.sum_unique, OrderedFinpartition.default_eq, Fintype.sum_option] at he
  rw [← he] at hd
  change HasDerivAt _
    (term g b t x ![v,w] ((OrderedFinpartition.atomic 1).extend none) +
    ∑ i : Fin 1, term g b t x ![v,w] ((OrderedFinpartition.atomic 1).extend (some i))) t at hd
  have hi : (OrderedFinpartition.atomic 1).extend (some ⟨0, by exact Nat.zero_lt_one⟩) =
      oneBlock 2 (by decide) := eq_oneBlock_of_length_eq_one (by decide) _ rfl
  rw [Fin.sum_univ_one, add_comm] at hd
  erw [hi, hwhole] at hd
  have hs : term g b t x ![v,w] ((OrderedFinpartition.atomic 1).extend none) =
      iteratedFDeriv ℝ 2 (b t) (g t x) ![Y v,Y w] := by
    change term g b t x ![v,w] ((OrderedFinpartition.atomic 1).extendLeft) = _
    simp [term, OrderedFinpartition.extendLeft, OrderedFinpartition.atomic,
      Function.comp_def]
    congr 1
    funext i
    fin_cases i
    · exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := g t) (x := x) (fun _ => v)
    · exact iteratedFDeriv_one_apply (𝕜 := ℝ) (f := g t) (x := x) (fun _ => w)
  rw [hs] at hd
  exact hd

theorem smoothDependence : C03_04Spec.smoothDependence.{u,v} := by
  refine ⟨SmoothData.finiteOrder, SmoothData.smooth, VariationPartitions.equations, ?_⟩
  intro E _ _ _ P _ _ _ F hf s t ξ p ht
  obtain ⟨h, hp⟩ := VariationPartitions.equations F 2 hf 2 (by decide)
    (by simp) s t ξ p ht
  exact ⟨second_of_law h, second_of_law hp⟩

end FourVolumes.EQ02.C03_04
