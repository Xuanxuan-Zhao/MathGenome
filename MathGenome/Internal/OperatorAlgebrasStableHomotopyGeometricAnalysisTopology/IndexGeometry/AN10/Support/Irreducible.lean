import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.Irreducible
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C02.Positivity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

namespace IndexGeometry.AN10.Irreducible
open IndexGeometry.AN10.Star.Spec Complex
open scoped InnerProductSpace
universe u v
variable {A : Type u} [NonUnitalCStarAlgebra A] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {π : Representation A H}

private theorem zero_product (hi : Irreducible A H π) {S T : H →L[ℂ] H}
    (hc : ∀ a, Commute S (π a)) (h : S * T = 0) : S = 0 ∨ T = 0 := by
  have hinv : ∀ a x, x ∈ S.toLinearMap.ker → π a x ∈ S.toLinearMap.ker := by
    intro a x hx
    change S x = 0 at hx
    change (S * π a) x = 0
    rw [(hc a).eq]
    change π a (S x) = 0
    rw [hx, map_zero]
  rcases hi _ S.isClosed_ker hinv with hk | hk
  · right
    ext x
    have hx : T x ∈ S.toLinearMap.ker := by
      change (S * T) x = 0
      rw [h]
      rfl
    rw [hk] at hx
    exact hx
  · left
    ext x
    have hx : x ∈ S.toLinearMap.ker := by rw [hk]; trivial
    exact hx

private theorem selfAdjoint_scalar (hi : Irreducible A H π) (T : H →L[ℂ] H)
    (ht : IsSelfAdjoint T) (hc : ∀ a, Commute T (π a)) :
    ∃ z : ℂ, T = z • (1 : H →L[ℂ] H) := by
  have noPair : ∀ x ∈ spectrum ℝ T, ∀ y ∈ spectrum ℝ T, x < y → False := by
    intro x hx y hy hxy
    obtain ⟨r, hxr, hry⟩ := exists_between hxy
    let f := fun t : ℝ => max (r - t) 0
    let g := fun t : ℝ => max (t - r) 0
    have hf : Continuous f := by unfold f; fun_prop
    have hg : Continuous g := by unfold g; fun_prop
    have hz : cfc f T * cfc g T = 0 := by
      rw [← cfc_mul f g T hf.continuousOn hg.continuousOn, ← cfc_const_zero ℝ T]
      apply cfc_congr
      intro t _
      rcases le_total t r with h | h
      · simp [g, max_eq_right (sub_nonpos.mpr h)]
      · simp [f, max_eq_right (sub_nonpos.mpr h)]
    rcases zero_product hi (fun a => (hc a).cfc_real f) hz with h | h
    · rw [← cfc_const_zero ℝ T] at h
      have he := eqOn_of_cfc_eq_cfc h hf.continuousOn continuousOn_const ht hx
      exact (lt_max_of_lt_left (sub_pos.mpr hxr) : 0 < f x).ne' he
    · rw [← cfc_const_zero ℝ T] at h
      have he := eqOn_of_cfc_eq_cfc h hg.continuousOn continuousOn_const ht hy
      exact (lt_max_of_lt_left (sub_pos.mpr hry) : 0 < g y).ne' he
  obtain ⟨r, hr⟩ : ∃ r : ℝ, ∀ x ∈ spectrum ℝ T, x = r := by
    by_cases h : (spectrum ℝ T).Nonempty
    · obtain ⟨r, hr⟩ := h
      exact ⟨r, fun x hx => le_antisymm (le_of_not_gt (noPair r hr x hx))
        (le_of_not_gt (noPair x hx r hr))⟩
    · exact ⟨0, fun x hx => (h ⟨x, hx⟩).elim⟩
  refine ⟨r, ?_⟩
  calc
    T = cfc (fun x : ℝ => x) T := (cfc_id' ℝ T ht).symm
    _ = cfc (fun _ : ℝ => r) T := cfc_congr (fun x hx => hr x hx)
    _ = _ := by rw [cfc_const r T ht, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]

private theorem all_scalar (hi : Irreducible A H π) (T : H →L[ℂ] H)
    (h : T ∈ commutant H (Set.range π)) : ∃ z : ℂ, T = z • (1 : H →L[ℂ] H) := by
  have hc : ∀ a, Commute T (π a) := fun a => h _ ⟨a, rfl⟩
  have hs : ∀ a, Commute (star T) (π a) := by
    intro a
    have q := congrArg star (hc (star a)).eq.symm
    simp only [star_mul, map_star, star_star] at q
    exact q
  obtain ⟨r, hr⟩ := selfAdjoint_scalar hi _ (realPart T).property (by
    intro a
    rw [realPart_apply_coe]
    exact ((hc a).add_left (hs a)).smul_left _)
  obtain ⟨s, hs'⟩ := selfAdjoint_scalar hi _ (imaginaryPart T).property (by
    intro a
    rw [imaginaryPart_apply_coe]
    exact (((hc a).sub_left (hs a)).smul_left _).smul_left _)
  refine ⟨r + I * s, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T, hr, hs']
  rw [add_smul, mul_smul]

private theorem projection_positive (M : Submodule ℂ H) [M.HasOrthogonalProjection] :
    Positive (H →L[ℂ] H) M.starProjection := by
  apply (C02.Positivity.starSquare _ _).mpr
  refine ⟨M.starProjection, ?_⟩
  rw [(isSelfAdjoint_starProjection M).star_eq]
  exact M.isIdempotentElem_starProjection.eq.symm

private theorem of_projection_test
    (test : ∀ T ∈ commutant H (Set.range π), Positive (H →L[ℂ] H) T →
      ‖T‖ ≤ 1 → orderRelation (H →L[ℂ] H) T 1 → ∃ z : ℂ, T = z • (1 : H →L[ℂ] H)) :
    Irreducible A H π := by
  intro M hM hInv
  let _ : CompleteSpace M := hM.completeSpace_coe
  have hc : M.starProjection ∈ commutant H (Set.range π) := by
    rintro _ ⟨a, rfl⟩
    ext x
    change M.starProjection (π a x) = π a (M.starProjection x)
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hInv a _ (M.starProjection_apply_mem x))
    intro w hw
    rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
    apply M.starProjection_inner_eq_zero
    change star (π a) w ∈ M
    rw [← map_star]
    exact hInv _ _ hw
  have hle : orderRelation (H →L[ℂ] H) M.starProjection 1 := by
    change Positive (H →L[ℂ] H) (1 - M.starProjection)
    rw [← M.starProjection_orthogonal']
    exact projection_positive _
  obtain ⟨z, hz⟩ := test _ hc (projection_positive M) M.starProjection_norm_le hle
  by_cases hb : M = ⊥
  · exact Or.inl hb
  right
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  have hz1 : z = 1 := by
    apply smul_left_injective ℂ hne
    have he := M.starProjection_eq_self_iff.mpr hx
    rw [hz] at he
    simpa using he
  rw [hz1, one_smul] at hz
  apply top_unique
  intro y _
  rw [← M.starProjection_eq_self_iff, hz]
  rfl

theorem scalarCommutant : Spec.scalarCommutant.{u,v} := by
  intro A _ H _ _ _ π
  exact ⟨fun hi => all_scalar hi, fun h =>
    of_projection_test fun T ht _ _ _ => h T ht⟩

theorem positiveContractions : Spec.positiveContractions.{u,v} := by
  intro A _ H _ _ _ π
  exact ⟨fun hi T ht _ _ => all_scalar hi T ht, fun h =>
    of_projection_test fun T ht hp hn _ => h T ht hp hn⟩

theorem orderInterval : Spec.orderInterval.{u,v} := by
  intro A _ H _ _ _ π
  exact ⟨fun hi T ht _ _ => all_scalar hi T ht, fun h =>
    of_projection_test fun T ht hp _ hl => h T ht hp hl⟩

end IndexGeometry.AN10.Irreducible
