import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.JohnCoordinates
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_JOHN_GAUSSIAN
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_GAUSS_SECTION
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.C05_FINITE_REP
import Mathlib.Analysis.InnerProductSpace.l2Space
import Batteries.Tactic.OpenPrivate

namespace JointAnalysis.AN08
open Module
local notation "E" n:arg => EuclideanSpace ℝ (Fin n)

private lemma smallFailure {n k : ℕ} {ε a M : ℝ} (ha : 0 < a)
    (hε : 0 < ε) (hs : ε ≤ 1 / 2) (hk : 1 ≤ k)
    (hm : a * Real.sqrt (Real.log ((n : ℝ) + 1)) ≤ M)
    (h : (k : ℝ) * Real.log (1 + 20 / ε) ≤
      a ^ 2 / 400 * ε ^ 2 * Real.log ((n : ℝ) + 1)) :
    2 * (1 + 2 / (ε / 10)) ^ k *
      Real.exp (-((ε / 10) ^ 2 * M ^ 2) / (2 * (1 : ℝ) ^ 2)) < 1 := by
  have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  have hm2 := pow_le_pow_left₀ (by positivity) hm 2
  rw [mul_pow, Real.sq_sqrt hl] at hm2
  have hb : 2 < 1 + 20 / ε := by
    have : 1 < 20 / ε := (lt_div_iff₀ hε).mpr (by linarith)
    linarith
  have hlog := Real.log_lt_log (by norm_num) hb
  have hstrict := hlog.trans_le (le_mul_of_one_le_left
    (Real.log_nonneg (by linarith : (1 : ℝ) ≤ 1 + 20 / ε)) (by exact_mod_cast hk : (1 : ℝ) ≤ k))
  rw [show 2 / (ε / 10) = 20 / ε by field_simp; ring]
  apply (Real.log_lt_log_iff (by positivity) (by norm_num)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp,
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one]
  linarith only [hstrict, h, mul_le_mul_of_nonneg_left hm2 (sq_nonneg ε)]

private lemma largeAmbient (c ε : ℝ) (hc : 0 < c) (he : 0 < ε) (k : ℕ) :
    ∃ n : ℕ, 1 ≤ n ∧ (k : ℝ) * Real.log (1 + 20 / ε) ≤
      c * ε ^ 2 * Real.log ((n : ℝ) + 1) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (k * Real.log (1 + 20 / ε) / (c * ε ^ 2)))
  refine ⟨n + 1, Nat.succ_pos _, ?_⟩
  rw [← div_le_iff₀' (by positivity : 0 < c * ε ^ 2), Real.le_log_iff_exp_le (by positivity)]
  push_cast
  linarith

private lemma ambientSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hi : ¬ FiniteDimensional ℝ X) (n : ℕ) :
    ∃ U : Submodule ℝ X, FiniteDimensional ℝ U ∧ finrank ℝ U = n := by
  have hr : Cardinal.aleph0 ≤ Module.rank ℝ X :=
    le_of_not_gt (fun h => hi (Module.rank_lt_aleph0_iff.mp h))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank
    ((Cardinal.natCast_le_aleph0 (n := n)).trans hr)
  refine ⟨Submodule.span ℝ (Set.range v), ?_, by simp [finrank_span_eq_card hv]⟩
  exact Module.Finite.of_basis (Module.Basis.span hv)

open private sectionOfBounds from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN08.D01_GAUSS_SECTION

private lemma lineSection (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [Nontrivial X] {ε : ℝ} (he : 0 < ε) :
    ∃ V : Submodule ℝ X, finrank ℝ V = 1 ∧ BM.distance ℝ V (E 1) ≤ 1 + ε := by
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  let i := (OrthonormalBasis.singleton (Fin 1) ℝ).repr.symm
  let T := (LinearMap.toSpanSingleton ℝ X x).comp i.toLinearEquiv.toLinearMap
  refine sectionOfBounds T (norm_pos_iff.mpr hx) (norm_nonneg x) ?_ ?_
  · exact le_mul_of_one_le_left (norm_nonneg _) (by linarith)
  intro y hy
  change ‖x‖ ≤ ‖i y • x‖ ∧ ‖i y • x‖ ≤ ‖x‖
  have hi : ‖i y‖ = 1 := (i.norm_map y).trans hy
  rw [norm_smul, hi, one_mul]
  exact ⟨le_rfl, le_rfl⟩

/-- The probability criterion works at each positive requested dimension below the cutoff. -/
private theorem exactSections :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] {n : ℕ}, finrank ℝ X = n → 1 ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) * Real.log (1 + 20 / ε) ≤ c * ε ^ 2 * Real.log ((n : ℝ) + 1) →
      ∃ V : Submodule ℝ X, finrank ℝ V = k ∧ BM.distance ℝ V (E k) ≤ 1 + ε := by
  obtain ⟨a, ha, hmean⟩ := johnGaussian
  refine ⟨a ^ 2 / 400, by positivity, ?_⟩
  intro X _ _ _ n hn hp ε he hs k hk h
  have : NeZero n := ⟨Nat.ne_of_gt hp⟩
  obtain ⟨e, _, hj, hb⟩ := John.existsJohnCoordinates X hn
  let p := (normSeminorm ℝ X).comp e.toLinearMap
  have hz : ∀ x, p x = 0 → x = 0 := by
    intro x hx
    exact e.map_eq_zero_iff.mp (norm_eq_zero.mp (show ‖e x‖ = 0 from hx))
  apply gaussianSection e (b := 1) one_pos (fun x => by simpa using (hb x).2) he hs hk
  exact smallFailure ha he hs hk (hmean p hz hj) h

theorem dvoretzky :
    ∃ c : ℝ, 0 < c ∧ ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [FiniteDimensional ℝ X] {n : ℕ}, finrank ℝ X = n → 1 ≤ n →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ V : Submodule ℝ X,
        max 1 ⌊c * ε ^ 2 * Real.log ((n : ℝ) + 1) / Real.log (1 + 20 / ε)⌋₊ ≤
          finrank ℝ V ∧ BM.distance ℝ V (E (finrank ℝ V)) ≤ 1 + ε := by
  obtain ⟨c, hc, hsec⟩ := exactSections
  refine ⟨c, hc, ?_⟩
  intro X _ _ _ n hn hp ε he hs
  let k := ⌊c * ε ^ 2 * Real.log ((n : ℝ) + 1) / Real.log (1 + 20 / ε)⌋₊
  have line : Nontrivial X := finrank_pos_iff.mp (hn.symm ▸ hp : 0 < finrank ℝ X)
  rcases le_total k 1 with h | h
  · obtain ⟨V, hv, hd⟩ := lineSection X he
    exact ⟨V, (max_le le_rfl h).trans hv.ge, by rw [hv]; exact hd⟩
  have hl : 0 < Real.log (1 + 20 / ε) := Real.log_pos (by exact lt_add_of_pos_right _ (by positivity))
  have ln : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by simp)
  have hk : (k : ℝ) ≤ c * ε ^ 2 * Real.log ((n : ℝ) + 1) / Real.log (1 + 20 / ε) :=
    Nat.floor_le (by positivity)
  obtain ⟨V, hv, hd⟩ := hsec X hn hp ε he hs k h ((le_div_iff₀ hl).mp hk)
  exact ⟨V, (max_le h le_rfl).trans hv.ge, by rw [hv]; exact hd⟩

/-- Reverse an isomorphism and transport both ends by isometries before taking the infimum. -/
private lemma transportDistance {A B C D : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] [NormedAddCommGroup D] [NormedSpace ℝ D]
    (i : C ≃ₗᵢ[ℝ] B) (j : A ≃ₗᵢ[ℝ] D) (e : A ≃L[ℝ] B) :
    BM.distance ℝ C D ≤ BM.distance ℝ A B := by
  unfold BM.distance
  have : Nonempty (A ≃L[ℝ] B) := ⟨e⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨T, rfl⟩
  let S := (i.toContinuousLinearEquiv.trans T.symm).trans j.toContinuousLinearEquiv
  refine le_trans (csInf_le ?_ (Set.mem_range_self S)) ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨W, rfl⟩
    exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h : ‖S.toContinuousLinearMap‖ ≤ ‖T.symm.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖j (T.symm (i x))‖ ≤ _
    rw [j.norm_map]
    have hu := T.symm.toContinuousLinearMap.le_opNorm (i x)
    rw [i.norm_map] at hu
    exact hu
  have h' : ‖S.symm.toContinuousLinearMap‖ ≤ ‖T.toContinuousLinearMap‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖i.symm (T (j.symm x))‖ ≤ _
    rw [i.symm.norm_map]
    have hu := T.toContinuousLinearMap.le_opNorm (j.symm x)
    rw [j.symm.norm_map] at hu
    exact hu
  exact (mul_le_mul h h' (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem ellTwoFiniteRep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (hi : ¬ FiniteDimensional ℝ X) :
    BM.FinitelyRepresentableIn ℝ (lp (fun _ : ℕ => ℝ) 2) X := by
  intro W hw hf η hη
  let ε := min η (1 / 2)
  have he : 0 < ε := lt_min hη (by norm_num)
  have hk : 1 ≤ finrank ℝ W := finrank_pos_iff.mpr hw
  obtain ⟨c, hc, hsec⟩ := exactSections
  obtain ⟨n, hn, hbound⟩ := largeAmbient c ε hc he (finrank ℝ W)
  obtain ⟨U, hU, hu⟩ := ambientSpace X hi n
  obtain ⟨V, hv, hd⟩ := hsec U hu hn ε he (min_le_right _ _) _ hk hbound
  let j := (U.subtypeₗᵢ.comp V.subtypeₗᵢ).equivRange
  have hj := j.toLinearEquiv.finrank_eq
  have hfin := j.toLinearEquiv.finiteDimensional
  have heq := hv.symm.trans hj
  refine ⟨_, finrank_pos_iff.mp (heq ▸ hk), hfin, heq, ?_⟩
  let e : V ≃ₗ[ℝ] E (finrank ℝ W) := LinearEquiv.ofFinrankEq _ _
    (hv.trans finrank_euclideanSpace_fin.symm)
  exact (transportDistance (stdOrthonormalBasis ℝ W).repr j e.toContinuousLinearEquiv).trans
    (hd.trans (add_le_add_right (min_le_left η (1 / 2)) _))

end JointAnalysis.AN08
