import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_TRANSFER
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TypeFinite
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TypeCompletion
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BIDUAL_REP
import Batteries.Tactic.OpenPrivate

namespace JointAnalysis.AN08.Transfer
open Rademacher SignLaw TypeCompletion UniformSpace Filter Topology
open scoped ENNReal
universe u v

section
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem typeTransfer (hr : BM.FinitelyRepresentableIn ℝ Y X)
    {p T : ℝ} (ht : hasType X p T) : hasType Y p T :=
  typeFinite hr ht

theorem cotypeTransfer (hr : BM.FinitelyRepresentableIn ℝ Y X)
    {q : ℝ≥0∞} {C : ℝ} (ht : hasCotype X q C) : hasCotype Y q C :=
  cotypeFinite hr ht
end

theorem typeBidual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (p T : ℝ) :
    hasType X p T ↔ hasType ((X →L[ℝ] ℝ) →L[ℝ] ℝ) p T := by
  rw [hasTypeBidualCompletion X, hasTypeCompletion X]
  obtain ⟨h, k⟩ := BM.bidualRep ℝ (Completion X)
  exact ⟨typeFinite k, typeFinite h⟩

theorem cotypeBidual (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] (q : ℝ≥0∞) (C : ℝ) :
    hasCotype X q C ↔ hasCotype ((X →L[ℝ] ℝ) →L[ℝ] ℝ) q C := by
  rw [hasCotypeBidualCompletion X, hasCotypeCompletion X]
  obtain ⟨h, k⟩ := BM.bidualRep ℝ (Completion X)
  exact ⟨cotypeFinite k, cotypeFinite h⟩

open private list_le mean_le from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.TypeFinite

variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem liftNear (S : Submodule ℝ X) [IsClosed (S : Set X)]
    (y : X ⧸ S) {η : ℝ} (hη : 0 < η) :
    ∃ x : X, S.mkQ x = y ∧ ‖x‖ ≤ (1 + η) * ‖y‖ := by
  by_cases hy : y = 0
  · exact ⟨0, by simp [hy]⟩
  obtain ⟨x, hx, hb⟩ := Submodule.Quotient.norm_mk_lt y (mul_pos hη (norm_pos_iff.mpr hy))
  exact ⟨x, hx, by rw [add_mul, one_mul]; exact hb.le⟩

theorem typeQuotient [CompleteSpace X] (S : Submodule ℝ X) [IsClosed (S : Set X)]
    {p T : ℝ} (ht : hasType X p T) : hasType (X ⧸ S) p T := by
  refine ⟨ht.1, fun {n} y => ?_⟩
  have hp : 0 < p := zero_lt_one.trans_le ht.1.1
  have bound (η : ℝ) (hη : 0 < η) :
      ∃ b : ℝ, listNorm p y ≤ b ∧ b ≤ (1 + η) * listNorm p y ∧
        quadraticMean y ≤ T * b := by
    choose x hx hb using fun i => liftNear S (y i) hη
    refine ⟨listNorm p x, ?_, list_le hp (by positivity) hb, ?_⟩
    · have hc (i : Fin n) : ‖y i‖ ≤ 1 * ‖x i‖ := by
        rw [one_mul, ← hx i]
        exact Submodule.Quotient.norm_mk_le S _
      simpa only [one_mul] using list_le (x := y) (y := x) hp zero_le_one hc
    · have hc (ω : Fin n → Bool) : ‖signSum y ω‖ ≤ 1 * ‖signSum x ω‖ := by
        have he : signSum y ω = S.mkQ (signSum x ω) := by
          simp only [signSum, map_sum, map_smul, hx]
        rw [one_mul, he]
        exact Submodule.Quotient.norm_mk_le S _
      apply le_trans _ (ht.2 x)
      simpa only [one_mul] using mean_le (x := y) (y := x) zero_le_one hc
  rcases le_total T 0 with hT | hT
  · obtain ⟨b, hlo, _, hm⟩ := bound 1 one_pos
    exact hm.trans (mul_le_mul_of_nonpos_left hlo hT)
  · have lim : Tendsto (fun η : ℝ => T * ((1 + η) * listNorm p y))
        (𝓝[>] 0) (𝓝 (T * listNorm p y)) := by
      have h : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add h).mul_const
        (listNorm p y)).const_mul T
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin] with η hη
    obtain ⟨b, _, hhi, hm⟩ := bound η hη
    exact hm.trans (mul_le_mul_of_nonneg_left hhi hT)

end JointAnalysis.AN08.Transfer
