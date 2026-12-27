import MathGenome.Internal.MeasureFunctionalBanachDistributions.Specs.JointAnalysis.AN08.D01_GAUSS_SECTION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.RandomSection
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_NET
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_BM_DEF
import Mathlib.Analysis.Normed.Module.FiniteDimension

open MeasureTheory ProbabilityTheory
namespace JointAnalysis.AN08
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {k : ℕ}

private theorem sectionOfBounds (T : E k →ₗ[ℝ] X) {a b D : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hd : b ≤ D * a)
    (h : ∀ x, ‖x‖ = 1 → a ≤ ‖T x‖ ∧ ‖T x‖ ≤ b) :
    ∃ V : Submodule ℝ X, Module.finrank ℝ V = k ∧ BM.distance ℝ V (E k) ≤ D := by
  have lower (x : E k) : a * ‖x‖ ≤ ‖T x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    have l := (h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx)).1
    rw [map_smul, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      ← div_eq_inv_mul] at l
    exact (le_div_iff₀ (norm_pos_iff.mpr hx)).mp l
  have hi : Function.Injective T := by
    intro x y he
    by_contra hne
    have hp := (mul_pos ha (norm_pos_iff.mpr (sub_ne_zero.mpr hne))).trans_le (lower (x-y))
    simp [map_sub, he] at hp
  let L := LinearEquiv.ofInjective T hi
  let U := L.toContinuousLinearEquiv
  refine ⟨LinearMap.range T, L.finrank_eq.symm.trans finrank_euclideanSpace_fin, ?_⟩
  have hu : ‖U.toContinuousLinearMap‖ ≤ b :=
    ContinuousLinearMap.opNorm_le_of_unit_norm hb fun x hx => (h x hx).2
  have hv : ‖U.symm.toContinuousLinearMap‖ ≤ a⁻¹ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr ha.le)
    intro y
    change ‖U.symm y‖ ≤ a⁻¹ * ‖y‖
    rw [← div_eq_inv_mul, le_div_iff₀ ha, mul_comm]
    have hl : a * ‖U.symm y‖ ≤ ‖U (U.symm y)‖ := lower _
    rwa [U.apply_symm_apply] at hl
  unfold BM.distance
  refine le_trans (csInf_le ?_ (Set.mem_range_self U.symm)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  · exact (mul_le_mul hv hu (norm_nonneg U.toContinuousLinearMap) (inv_nonneg.mpr ha.le)).trans
      (by rw [← div_eq_inv_mul]; exact (div_le_iff₀ ha).mpr hd)

private lemma sectionConstants {δ M : ℝ} (hd : 0 < δ) (hs : δ ≤ 1 / 20) (hm : 0 < M) :
    (1 + δ) * M / (1 - δ) ≤ (1 + 3 * δ) * M ∧
    (1 - 3 * δ) * M ≤ (1 - δ) * M - δ * ((1 + δ) * M) / (1 - δ) ∧
    (1 + 3 * δ) * M ≤ (1 + 10 * δ) * ((1 - 3 * δ) * M) := by
  have hu : (1 + δ) * M / (1 - δ) ≤ (1 + 3 * δ) * M := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - δ), mul_right_comm (1 + 3 * δ)]
    apply mul_le_mul_of_nonneg_right _ hm.le
    nlinarith
  refine ⟨hu, ?_, ?_⟩
  · rw [mul_div_assoc]
    refine le_trans ?_ (sub_le_sub_left (mul_le_mul_of_nonneg_left hu hd.le) _)
    rw [← mul_assoc δ, ← sub_mul]
    apply mul_le_mul_of_nonneg_right _ hm.le
    nlinarith
  · rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hm.le
    nlinarith

theorem gaussianSection {n k : ℕ} (e : E n ≃ₗ[ℝ] X) {b ε : ℝ}
    (hb : 0 < b) (he : ∀ x, ‖e x‖ ≤ b * ‖x‖)
    (hε : 0 < ε) (hhalf : ε ≤ 1 / 2) (hk : 1 ≤ k) :
    let δ := ε / 10
    let M := ∫ x, ‖e x‖ ∂stdGaussian (E n)
    2 * (1 + 2 / δ) ^ k * Real.exp (-(δ ^ 2 * M ^ 2) / (2 * b ^ 2)) < 1 →
    ∃ V : Submodule ℝ X, Module.finrank ℝ V = k ∧
      BM.distance ℝ V (E k) ≤ 1 + ε := by
  intro δ M hsmall
  have hd : 0 < δ := by unfold δ; positivity
  have hs : δ ≤ 1 / 20 := by unfold δ; linarith
  have h1 : δ < 1 := by linarith
  obtain ⟨S, hu, hc, hcard⟩ := finiteNetControls.{0,0,0}.2 k hd h1
  have hS : S.Nonempty := by
    let i : Fin k := ⟨0, hk⟩
    obtain ⟨v, hv, _⟩ := hc (EuclideanSpace.single i 1) (by simp)
    exact ⟨v, hv⟩
  obtain ⟨hm, A, hA⟩ := randomSection (fun x => ‖e x‖)
    (fun _ => norm_nonneg _) (fun x y => by rw [map_add]; exact norm_add_le _ _)
    he hb hd S hu ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcard (by norm_num : (0 : ℝ) ≤ 2))
      (Real.exp_pos _).le).trans_lt hsmall)
  have hM : 0 < M := hm hS
  let T := e.toLinearMap.comp A.toEuclideanLin
  have hnet := netBounds T (N := (S : Set (E k))) (a := (1 - δ) * M)
    (b := (1 + δ) * M) hd h1 hu hc hA
  obtain ⟨upper, lower, ratio⟩ := sectionConstants hd hs hM
  refine sectionOfBounds T (a := (1 - 3 * δ) * M) (b := (1 + 3 * δ) * M)
    (mul_pos (by linarith) hM) (by positivity) ?_ ?_
  · rwa [show ε = 10 * δ by unfold δ; ring] -- rewrite the outer parameter
  · intro x hx
    exact ⟨lower.trans (hnet x hx).1, (hnet x hx).2.trans upper⟩

end JointAnalysis.AN08
