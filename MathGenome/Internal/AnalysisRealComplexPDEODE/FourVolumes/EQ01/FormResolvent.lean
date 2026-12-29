import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ01.FormResolvent
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.OperatorForm
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C07_01
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

namespace FourVolumes.EQ01.FormResolvent
open Forms Triple OperatorForm
open scoped InnerProductSpace
universe u v w

private lemma diagonal {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] (z : 𝕜) (t : ℝ) (x : H) :
    RCLike.re (z + (t : 𝕜) * inner 𝕜 x x) = RCLike.re z + t * ‖x‖ ^ 2 := by
  rw [map_add, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, RCLike.ofReal_re]

theorem formResolvent : Spec.formResolventType.{u,v,w} := by
  intro 𝕜 V _ _ _ _ H _ _ _ i a α ω hα ha B
  have energy (t : ℝ) (v : V) :
      RCLike.re (shiftedForm i a t v v) = RCLike.re (a v v) + t * ‖i.val v‖ ^ 2 :=
    diagonal (a v v) t (i.val v)
  have coerc (r : ℝ) (hr : 0 < r) (v : V) :
      α * ‖v‖ ^ 2 ≤ RCLike.re (shiftedForm i a (ω + r) v v) := by
    rw [energy, add_mul, ← add_assoc]
    exact (ha v).trans (le_add_of_nonneg_right (mul_nonneg hr.le (sq_nonneg _)))
  have resolve (r : ℝ) (hr : 0 < r) :
      let L : B.domain → H := fun x => B x + ((ω + r : ℝ) : 𝕜) • (x : H)
      ∃ R : H → B.domain, Function.LeftInverse R L ∧ Function.RightInverse R L ∧
        ∀ h, ∃ v, i.val v = (R h : H) ∧ shiftedForm i a (ω + r) v = j i h := by
    intro L
    let c : 𝕜 := (ω + r : ℝ)
    choose u hu using fun h : H =>
      C07_01.lax_milgram 𝕜 V (shiftedForm i a (ω + r)) α hα (coerc r hr) (j i h)
    have liftSol (h : H) : ∃ x : B.domain, (x : H) = i.val (u h) ∧
        B x = h - c • i.val (u h) := by
      apply (B.mem_graph_iff (x := (i.val (u h), h - c • i.val (u h)))).mp
      apply (mem_part_graph_image i a _ _).mpr
      rw [map_sub, map_smul]
      exact eq_sub_of_add_eq (hu h).1
    choose R hR using liftSol
    refine ⟨R, ?_, ?_, fun h => ⟨u h, (hR h).1.symm, (hu h).1⟩⟩
    · intro x
      obtain ⟨v, hv, he⟩ := (mem_part_graph i a _ _).mp (B.mem_graph x)
      have hv' : shiftedForm i a (ω + r) v = j i (L x) := by
        change a v + c • j i (i.val v) = j i (B x + c • (x : H))
        rw [hv, he, map_add, map_smul]
      apply Subtype.ext
      exact (hR (L x)).1.trans ((congrArg i.val ((hu (L x)).2.2 v hv').symm).trans hv)
    · intro h
      change B (R h) + c • (R h : H) = h
      rw [(hR h).1, (hR h).2, sub_add_cancel]
  refine ⟨?_, ?_, resolve⟩
  · intro x
    obtain ⟨v, hv, he⟩ := (mem_part_graph i a _ _).mp (B.mem_graph x)
    have hvv : a v v = inner 𝕜 (x : H) (B x) := by
      rw [he, j_apply, hv]
      rfl
    have h := ha v
    rw [hvv, hv] at h
    change RCLike.re (inner 𝕜 (x : H) (-(B x + (ω : 𝕜) • (x : H)))) ≤ 0
    rw [inner_neg_right, map_neg, neg_nonpos, inner_add_right, inner_smul_right, diagonal]
    exact (mul_nonneg hα.le (sq_nonneg _)).trans h
  · have hz : B.domainᗮ = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro h hh
      obtain ⟨R, _, _, hR⟩ := resolve 1 one_pos
      obtain ⟨v, hv, he⟩ := hR h
      have ho : j i h v = 0 := by
        rw [j_apply, hv]
        exact (B.domain.mem_orthogonal h).mp hh _ (R h).property
      have hle := coerc 1 one_pos v
      rw [he, ho, map_zero] at hle
      have hv0 : v = 0 := by
        by_contra hn
        exact (mul_pos hα (pow_pos (norm_pos_iff.mpr hn) 2)).not_ge hle
      apply pivot_injective i
      rw [← he, hv0, map_zero, map_zero]
    rw [Submodule.dense_iff_topologicalClosure_eq_top,
      ← Submodule.orthogonal_orthogonal_eq_closure, hz]
    simp

end FourVolumes.EQ01.FormResolvent
