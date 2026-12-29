import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.Forms
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.EQ01.C03_03
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient

namespace FourVolumes.EQ01
open Forms
universe u v

private theorem separateClosedSubspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Submodule ℝ E) (hc : IsClosed (S : Set E)) (y : E) (hy : y ∉ S) :
    ∃ g : E →L[ℝ] ℝ, (∀ z ∈ S, g z = 0) ∧ g y ≠ 0 := by
  let : IsClosed (S : Set E) := hc
  have hq : S.mkQL y ≠ 0 := fun h => hy ((Submodule.Quotient.mk_eq_zero S).mp h)
  have hn := norm_ne_zero_iff.mpr hq
  obtain ⟨f, _, hf⟩ := exists_dual_vector ℝ _ hn
  refine ⟨f.comp S.mkQL, fun z hz => ?_, ?_⟩
  · have hz' : S.mkQL z = 0 := (Submodule.Quotient.mk_eq_zero S).mpr hz
    exact (congrArg f hz').trans (map_zero f)
  · exact ne_of_eq_of_ne hf hn

theorem banachNecasBabuska :
  ∀ {V : Type u} {W : Type v} [NormedAddCommGroup V] [NormedAddCommGroup W]
    [NormedSpace ℝ V] [NormedSpace ℝ W] [CompleteSpace V] [CompleteSpace W],
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ W) →
    ∀ A : Coupling V W,
    (∃ e : V ≃L[ℝ] (W →L[ℝ] ℝ), ⇑e = ⇑A) ↔
      ∃ β : ℝ, 0 < β ∧ (∀ x, β * ‖x‖ ≤ ‖A x‖) ∧
        ∀ w : W, (∀ x, A x w = 0) → w = 0 := by
  intro V W _ _ _ _ _ _ href A
  constructor
  · rintro ⟨e, he⟩
    have hb : Function.Bijective A := he ▸ e.bijective
    obtain ⟨C, hC, h⟩ := (aPrioriEstimate A).1 hb
    refine ⟨C⁻¹, inv_pos.mpr hC, fun x => (inv_mul_le_iff₀ hC).mpr (h x), ?_⟩
    intro w hw
    obtain ⟨f, _, hf⟩ := exists_dual_vector'' ℝ w
    obtain ⟨x, hx⟩ := hb.2 f
    apply norm_eq_zero.mp
    exact hf.symm.trans ((congrArg (fun g : W →L[ℝ] ℝ => g w) hx.symm).trans (hw x))
  · rintro ⟨β, hβ, h, htest⟩
    obtain ⟨hi, hc, _⟩ := (aPrioriEstimate A).2 β⁻¹
      (fun x => (le_inv_mul_iff₀ hβ).mpr (h x))
    refine ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.mpr hi)
      (LinearMap.range_eq_top.mpr ?_), rfl⟩
    intro y
    by_contra hy
    obtain ⟨g, hg, hgy⟩ := separateClosedSubspace A.toLinearMap.range hc y hy
    obtain ⟨w, rfl⟩ := href g
    have hw : w = 0 := htest w (fun x => hg (A x) ⟨x, rfl⟩)
    exact hgy (show y w = 0 by rw [hw, map_zero])

theorem rightShiftObstruction :
  let H := lp (fun _ : ℕ => ℝ) 2
  ∃ S : H →ₗᵢ[ℝ] H, (∀ x, S x 0 = 0) ∧ (∀ x n, S x (n+1) = x n) ∧
    (∀ y : H, y 0 ≠ 0 → y ∉ Set.range S) ∧ ¬ Function.Surjective S :=
  rightShiftExample ℝ

end FourVolumes.EQ01
