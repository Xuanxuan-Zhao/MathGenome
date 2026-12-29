import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.D02_GREEDY_CONVERGENCE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FiniteProjection
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped InnerProductSpace
namespace JointExpansions.AN13
universe u v

theorem greedyHilbert :
  ∀ {𝕂 : Type u} [RCLike 𝕂] {X : Type v} [NormedAddCommGroup X]
    [InnerProductSpace 𝕂 X] [CompleteSpace X] {F : Set X} {γ : ℝ}
    {V : ℕ → Submodule 𝕂 X} {f : ℕ → X}, IsWeakGreedy F γ V f →
    ∀ N K : ℕ, (∀ i : Fin K, 0 < subspaceError F (V (N + i.val))) →
    ∃ L : X →L[𝕂] EuclideanSpace 𝕂 (Fin K),
      (∀ x, ‖L x‖ ≤ ‖x‖) ∧ (∀ x ∈ V N, L x = 0) ∧
      (∀ i j : Fin K, i < j → L (f (N + i.val)) j = 0) ∧
      (∀ i : Fin K, γ * subspaceError F (V (N + i.val)) ≤ ‖L (f (N + i.val)) i‖) ∧
      (∀ i : Fin K, ‖L (f (N + i.val))‖ ≤ subspaceError F (V N)) ∧
      ∃ p e : Fin K → X, Orthonormal 𝕂 e ∧
        (∀ i, IsBest (f (N + i.val)) (V (N + i.val) : Set X) (p i)) ∧
        (∀ i, e i = (↑‖f (N + i.val) - p i‖ : 𝕂)⁻¹ • (f (N + i.val) - p i)) ∧
        ∀ x i, L x i = ⟪e i, x⟫_𝕂 := by
  intro 𝕂 _ X _ _ _ F γ V f run N K pos
  have runs := (greedy_convergence 𝕂 F γ run.1 run.2.1 run.2.2.1 run.2.2.2.1).2.2.2.2 V f run
  obtain ⟨hne, hc, hg, _, _, step⟩ := run
  have upper (W : Submodule 𝕂 X) (x : X) (hx : x ∈ F) :
      Metric.infDist x (W : Set X) ≤ subspaceError F W := by
    obtain ⟨y, _, hy⟩ := hc.exists_isMaxOn hne
      (Metric.continuous_infDist_pt (W : Set X)).continuousOn
    unfold subspaceError Specs.JointExpansions.AN13.subspaceError
    refine le_ciSup (f := fun z : F => Metric.infDist (z : X) (W : Set X)) ?_ ⟨x, hx⟩
    exact ⟨Metric.infDist y (W : Set X), by rintro _ ⟨z, rfl⟩; exact hy z.property⟩
  have nest : Monotone V := by
    apply monotone_nat_of_le_succ
    intro j
    obtain ⟨x, hx⟩ := hne
    rcases (Metric.infDist_nonneg.trans (upper (V j) x hx)).eq_or_lt with h | h
    · exact ((step j).2 h.symm).symm.le
    · rw [((step j).1 h).2.2]
      exact le_sup_left
  let n (i : Fin K) := N + i.val
  have chosen (i : Fin K) := (step (n i)).1 (pos i)
  have proj (j : ℕ) (x : X) :=
    letI := (runs.1 j).1
    hilbertSubspaceProjection 𝕂 X (V j) (V j).closed_of_finiteDimensional x
  choose p hp using fun i : Fin K => (proj (n i) (f (n i))).1.exists
  let r (i : Fin K) := f (n i) - p i
  let e (i : Fin K) := (↑‖r i‖ : 𝕂)⁻¹ • r i
  have lb (i : Fin K) : γ * subspaceError F (V (n i)) ≤ ‖r i‖ :=
    (chosen i).2.1.trans_eq (hp i).2.symm
  have nz (i : Fin K) : ‖r i‖ ≠ 0 := ((mul_pos hg (pos i)).trans_le (lb i)).ne'
  have orth (i : Fin K) (x : X) (hx : x ∈ V (n i)) : ⟪e i, x⟫_𝕂 = 0 := by
    unfold e r
    rw [inner_smul_left, (((proj (n i) (f (n i))).2 (p i)).1.mp (hp i)).2 x hx, mul_zero]
  have earlier (i j : Fin K) (h : i < j) : f (n i) ∈ V (n j) := by
    apply nest (show n i + 1 ≤ n j from Nat.add_lt_add_left h N)
    rw [(chosen i).2.2]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))
  have cross (i j : Fin K) (h : i < j) : ⟪e j, e i⟫_𝕂 = 0 := by
    apply orth
    exact (V (n j)).smul_mem _ ((V (n j)).sub_mem (earlier i j h)
      (nest (Nat.add_le_add_left (Fin.le_iff_val_le_val.mp h.le) N) (hp i).1))
  have he : Orthonormal 𝕂 e := by
    constructor
    · intro i
      unfold e
      rw [norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (nz i)]
    · intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact inner_eq_zero_symm.mp (cross i j h)
      · exact cross j i h
  let L : X →L[𝕂] EuclideanSpace 𝕂 (Fin K) :=
    (EuclideanSpace.equiv (Fin K) 𝕂).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun i => innerSL 𝕂 (e i))
  have bound (x : X) : ‖L x‖ ≤ ‖x‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq]
    have eq := (finiteProjection 𝕂 X e he Finset.univ x).2.2
    exact sub_nonneg.mp (eq ▸ sq_nonneg _)
  have vanish (x : X) (hx : x ∈ V N) : L x = 0 := by
    ext i
    exact orth i x (nest (Nat.le_add_right N i.val) hx)
  refine ⟨L, bound, vanish, fun i j h => orth j _ (earlier i j h), ?_, ?_,
    p, e, he, hp, fun _ => rfl, fun _ _ => rfl⟩
  · intro i
    change _ ≤ ‖⟪e i, f (n i)⟫_𝕂‖
    have d : ⟪e i, f (n i)⟫_𝕂 = ⟪e i, r i⟫_𝕂 := by
      unfold r
      rw [inner_sub_right, orth i _ (hp i).1, sub_zero]
    rw [d]
    unfold e
    rw [inner_smul_left, map_inv₀, RCLike.conj_ofReal, inner_self_eq_norm_sq_to_K,
      pow_two, inv_mul_cancel_left₀ (RCLike.ofReal_ne_zero.mpr (nz i)),
      RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    exact lb i
  · intro i
    obtain ⟨q, hq⟩ := (proj N (f (n i))).1.exists
    have b := bound (f (n i) - q)
    rw [map_sub, vanish q hq.1, sub_zero, hq.2] at b
    exact b.trans (upper _ _ (chosen i).1)

end JointExpansions.AN13
