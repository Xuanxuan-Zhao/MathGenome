import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN11.C04_04
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import MathGenome.Internal.FourierSobolev.P102.U4.BiLipschitzPullback
import MathGenome.Internal.FourierSobolev.P102.U4.NegativeSobolev

noncomputable section
open Set TopologicalSpace MeasureTheory P102.U4
open scoped ENNReal NNReal
namespace JointAnalysis.AN11

theorem weak_composition : Expected.WeakComposition := by
  intro d Ω p hp hpfin u F hF hbound hcomp
  -- Subtract the normalized composition to see that the constant is in Lᵖ.
  obtain ⟨w, hw, _⟩ := chain_rule ℝ Ω p u (fun t => F t - F 0)
    (hF.sub contDiff_const) (by simpa only [fderiv_sub_const] using hbound)
    (.inl (sub_self _))
  have hc : MemLp (fun _ => F 0) p (volume.restrict (Ω : Set (Space d))) := by
    apply (hcomp.sub (Lp.memLp (sobolevUnderlying w))).ae_eq
    filter_upwards [hw] with x hx
    simp only [Pi.sub_apply, hx, sub_sub_cancel]
  have h := (memLp_const_iff (ne_of_gt (lt_of_lt_of_le zero_lt_one hp.out)) hpfin).mp hc
  rw [Measure.restrict_apply_univ] at h
  exact chain_rule ℝ Ω p u F hF hbound (h.imp_right Or.inl)

theorem weak_leibniz : Expected.WeakLeibniz := P102.U4.product_rule

theorem coordinate_change : Expected.CoordinateChange := by
  intro d 𝕜 _ U V L M g p _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hUV : U = V := by
      ext x
      constructor
      · intro hx
        exact (Subsingleton.elim (g.invFun x) x) ▸ g.inv_mapsTo hx
      · intro hx
        exact (Subsingleton.elim (g.toFun x) x) ▸ g.mapsTo hx
    subst V
    have hg : g.toFun = id := funext fun _ => Subsingleton.elim _ _
    refine ⟨?_, ContinuousLinearMap.id 𝕜 _, ?_, fun _ j => Fin.elim0 j⟩
    · filter_upwards with x
      unfold chartDerivative
      rw [hg]
      exact (differentiableAt_id).hasFDerivAt
    · intro u
      rw [hg]
      exact Filter.EventuallyEq.rfl
  · obtain ⟨T, hT, hD, _⟩ := bilipschitz_sobolevPullback d hd 𝕜 U V L M g p
    exact ⟨(bilipschitz_derivative d hd U V L M g).2.1, T, hT, hD⟩

theorem negative_order : Expected.NegativeOrder :=
  ⟨negative_pairing_formula, negative_divergence_formula, negative_representation⟩

end JointAnalysis.AN11
