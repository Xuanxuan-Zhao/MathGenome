import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.AN18_C02_AFFINE_PIECES
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.BorelRemainders
import Mathlib.Topology.Compactness.Lindelof
open Set Function
namespace A056
theorem affine_pieces :
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {S : Set (E d)}, MeasurableSet S → S ⊆ U ∩ {x | DifferentiableAt ℝ f x} →
  ∀ {ι : Type} (A : ι → E d →L[ℝ] E q) (ε : ι → ℝ), (∀ i, 0 < ε i) →
  (∀ x ∈ S, ∃ i, ‖fderiv ℝ f x - A i‖ < ε i / 2) →
  ∃ P : ℕ → Set (E d), (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧
    (⋃ n, P n) = S ∧ ∀ n, (P n).Nonempty → ∃ i,
      (∀ x ∈ P n, ‖fderiv ℝ f x - A i‖ ≤ ε i) ∧
      ∀ x ∈ P n, ∀ y ∈ P n, ‖f x - f y - A i (x - y)‖ ≤ ε i * ‖x - y‖ := by
  classical
  intro d q U f hU hf S hS hsub ι A ε hε hcov
  rcases S.eq_empty_or_nonempty with rfl | ⟨x₀,h₀⟩
  · exact ⟨fun _ => ∅, by simp, fun _ _ _ => disjoint_bot_left, by simp, by simp⟩
  obtain ⟨i₀, -⟩ := hcov x₀ h₀
  letI : Nonempty ι := ⟨i₀⟩
  let D := fderiv ℝ f
  let B := fun i => Metric.ball (A i) (ε i / 2)
  have cov : D '' S ⊆ ⋃ i, B i := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hi)⟩
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof _).indexed_countable_subcover
    B (fun _ => Metric.isOpen_ball) cov
  choose R hm hu hr using fun n : ℕ =>
    exists_borel_remainder_cover hU hf (half_pos (hε (a n)))
  let T := fun p : ℕ × ℕ => (S ∩ D ⁻¹' B (a p.1)) ∩ R p.1 p.2
  let V := fun n => T (Nat.pairEquiv.symm n)
  have hv : ∀ n, MeasurableSet (V n) := fun n =>
    (hS.inter (Metric.isOpen_ball.measurableSet.preimage (borel_derivative hU hf).2)).inter
      (hm _ _)
  refine ⟨disjointed V, MeasurableSet.disjointed hv, disjoint_disjointed _, ?_, ?_⟩
  · rw [iUnion_disjointed]
    refine Subset.antisymm (iUnion_subset fun n x hx => hx.1.1) ?_
    intro x hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (ha (mem_image_of_mem D hx))
    obtain ⟨k, hk⟩ := mem_iUnion.mp (show x ∈ ⋃ k, R n k by rw [hu]; exact hsub hx)
    refine mem_iUnion.mpr ⟨Nat.pairEquiv (n,k), ?_⟩
    unfold V
    rw [Equiv.symm_apply_apply]
    exact ⟨⟨hx, hn⟩, hk⟩
  intro m _
  let p := Nat.pairEquiv.symm m
  let i := a p.1
  have sub : disjointed V m ⊆ T p := disjointed_subset V m
  have hd : ∀ x ∈ disjointed V m, ‖D x - A i‖ ≤ ε i / 2 := by
    intro x hx
    rw [← dist_eq_norm]
    exact (Metric.mem_ball.mp (sub hx).1.2).le
  refine ⟨i, fun x hx => (hd x hx).trans (half_le_self (hε i).le), ?_⟩
  intro x hx y hy
  let v := x - y
  have h₁ := hr p.1 p.2 y (sub hy).2 x (sub hx).2
  have h₂ := ((D y - A i).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hd y hy) (norm_nonneg v))
  rw [ContinuousLinearMap.sub_apply] at h₂
  rw [← sub_add_sub_cancel (f x - f y) (D y v) (A i v)]
  refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  change ε i / 2 * ‖v‖ + ε i / 2 * ‖v‖ ≤ ε i * ‖v‖
  rw [← add_mul, add_halves]

private theorem relative_tolerance {d q : ℕ} {L : ℝ} (hL : 1 < L)
    (A : E d →L[ℝ] E q) (hA : Injective A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (v : E d) (w : E q), ‖w - A v‖ ≤ ε * ‖v‖ →
      L⁻¹ * ‖A v‖ ≤ ‖w‖ ∧ ‖w‖ ≤ L * ‖A v‖ := by
  obtain ⟨K, hk, hK⟩ := A.toLinearMap.injective_iff_antilipschitz.mp hA
  have hk' := NNReal.coe_pos.mpr hk
  let δ := min (1 - L⁻¹) (L - 1)
  have hd : 0 < δ := lt_min (sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)) (sub_pos.mpr hL)
  refine ⟨δ / K, div_pos hd hk', ?_⟩
  intro v w hw
  have hv : ‖v‖ ≤ (K : ℝ) * ‖A v‖ := by
    simpa only [dist_zero_right, map_zero, ContinuousLinearMap.coe_coe] using hK.le_mul_dist v 0
  have h : ‖w - A v‖ ≤ δ * ‖A v‖ := by
    refine hw.trans ((mul_le_mul_of_nonneg_left hv (div_pos hd hk').le).trans ?_)
    rw [← mul_assoc, div_mul_cancel₀ _ hk'.ne']
  obtain ⟨lo, hi⟩ := abs_le.mp ((abs_norm_sub_norm_le w (A v)).trans h)
  have h₁ := mul_le_mul_of_nonneg_right (show δ ≤ 1 - L⁻¹ from min_le_left _ _) (norm_nonneg (A v))
  have h₂ := mul_le_mul_of_nonneg_right (show δ ≤ L - 1 from min_le_right _ _) (norm_nonneg (A v))
  rw [sub_mul, one_mul] at h₁ h₂
  constructor <;> linarith

theorem full_rank_pieces :
  ∀ {d q : ℕ} {U : Set (E d)} {f : E d → E q}, IsOpen U → LocallyLipschitzOn U f →
  ∀ {L : ℝ}, 1 < L →
  ∃ P : ℕ → Set (E d), (∀ n, MeasurableSet (P n)) ∧ Pairwise (Disjoint on P) ∧
    (⋃ n, P n) = (U ∩ {x | DifferentiableAt ℝ f x}) ∩
      {x | Function.Injective (fderiv ℝ f x)} ∧
    ∀ n, (P n).Nonempty → ∃ A : E d →L[ℝ] E q, Function.Injective A ∧
      (∀ x ∈ P n, ∀ v, L⁻¹ * ‖A v‖ ≤ ‖fderiv ℝ f x v‖ ∧ ‖fderiv ℝ f x v‖ ≤ L * ‖A v‖) ∧
      ∀ x ∈ P n, ∀ y ∈ P n,
        L⁻¹ * ‖A (x-y)‖ ≤ ‖f x - f y‖ ∧ ‖f x - f y‖ ≤ L * ‖A (x-y)‖ := by
  classical
  intro d q U f hU hf L hL
  let I := {A : E d →L[ℝ] E q // Injective A}
  choose ε hε hrel using fun i : I => relative_tolerance hL i.val i.property
  let S := (U ∩ {x | DifferentiableAt ℝ f x}) ∩ {x | Injective (fderiv ℝ f x)}
  obtain ⟨hm, hd⟩ := borel_derivative hU hf
  have hS : MeasurableSet S :=
    hm.inter (ContinuousLinearMap.isOpen_injective.measurableSet.preimage hd)
  have cov : ∀ x ∈ S, ∃ i : I, ‖fderiv ℝ f x - i.val‖ < ε i / 2 := by
    intro x hx
    let i : I := ⟨fderiv ℝ f x, hx.2⟩
    refine ⟨i, ?_⟩
    change ‖i.val - i.val‖ < ε i / 2
    rw [sub_self, norm_zero]
    exact half_pos (hε i)
  obtain ⟨P, m, dis, u, est⟩ :=
    affine_pieces hU hf hS inter_subset_left (fun i : I => i.val) ε hε cov
  refine ⟨P, m, dis, u, ?_⟩
  intro n hn
  obtain ⟨i, der, sec⟩ := est n hn
  refine ⟨i.val, i.property, ?_, fun x hx y hy => hrel i (x-y) _ (sec x hx y hy)⟩
  intro x hx v
  apply hrel i v
  exact ((fderiv ℝ f x - i.val).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (der x hx) (norm_nonneg v))

end A056
