import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.Greedy
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.EllipsoidCompact
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

open Filter Topology
namespace JointExpansions.AN13
universe u v

variable {𝕜 : Type u} [RCLike 𝕜] {H : Type v} [NormedAddCommGroup H]
  [InnerProductSpace 𝕜 H] {ι : Type}

private theorem spanDim {e : ι → H} (he : Orthonormal 𝕜 e) (t : Finset ι) :
    Module.finrank 𝕜 (Submodule.span 𝕜 (e '' (t : Set ι))) = t.card := by
  rw [Set.image_eq_range]
  exact (finrank_span_eq_card (he.linearIndependent.comp (fun i : t => i.val)
    Subtype.val_injective)).trans (Fintype.card_coe t)

private theorem radiusVector (W V : Submodule 𝕜 H) [FiniteDimensional 𝕜 V]
    (hd : Module.finrank 𝕜 V < Module.finrank 𝕜 W) {r : ℝ} (hr : 0 < r) :
    ∃ y ∈ W, ‖y‖ = r ∧ Metric.infDist y (V : Set H) = r := by
  let L := V.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  have hk : LinearMap.ker L ≠ ⊥ := fun h =>
    hd.not_ge (LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h))
  obtain ⟨x, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hp : V.orthogonalProjectionOnto (x : H) = 0 := hx
  have hn : 0 < ‖(x : H)‖ := norm_pos_iff.mpr fun h => hne (Subtype.ext h)
  let c := ((r / ‖(x : H)‖ : ℝ) : 𝕜)
  have hnorm : ‖c • (x : H)‖ = r := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
  refine ⟨_, W.smul_mem c x.property, hnorm, ?_⟩
  rw [← V.dist_starProjection_eq_infDist, Submodule.starProjection_apply,
    map_smul, hp, smul_zero, Submodule.coe_zero, dist_zero_right, hnorm]

private theorem ballInDiagonal {e : ι → H} (he : Orthonormal 𝕜 e)
    (a : ι → ℝ) (t : Finset ι) {r : ℝ} (hr : 0 < r) (ht : ∀ i ∈ t, r ≤ a i)
    {y : H} (hy : y ∈ Submodule.span 𝕜 (e '' (t : Set ι))) (hn : ‖y‖ ≤ r) :
    y ∈ (fun x : ι → 𝕜 => ∑' j, ((a j : 𝕜) * x j) • e j) ''
      {x | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1} := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' 𝕜).mp hy
  let x := fun i => if i ∈ t then c i / (a i : 𝕜) else 0
  have hz (i) (hi : i ∉ t) : ‖x i‖ ^ 2 = 0 := by simp [x, hi]
  refine ⟨x, ⟨summable_of_ne_finset_zero hz, ?_⟩, ?_⟩
  · have hsq : ‖y‖ ^ 2 = ∑ i ∈ t, ‖c i‖ ^ 2 := by
      rw [← hc, @InnerProductSpace.norm_sq_eq_re_inner 𝕜 H, he.inner_sum c c t, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [RCLike.conj_mul]
      norm_cast
    rw [tsum_eq_sum hz]
    calc
      _ ≤ ∑ i ∈ t, ‖c i‖ ^ 2 / r ^ 2 := by
        refine Finset.sum_le_sum fun i hi => ?_
        simp only [x, ite_eq_left hi, norm_div, RCLike.norm_ofReal,
          abs_of_pos (hr.trans_le (ht i hi)), div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hr)
          (pow_le_pow_left₀ hr.le (ht i hi) _)
      _ ≤ 1 := by
        rw [← Finset.sum_div, ← hsq, div_le_one (sq_pos_of_pos hr)]
        exact pow_le_pow_left₀ (norm_nonneg _) hn _
  · dsimp only
    rw [tsum_eq_sum (f := fun i => ((a i : 𝕜) * x i) • e i) (s := t) (fun i hi => by simp [x, hi]), ← hc]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : (a i : 𝕜) ≠ 0 := by exact_mod_cast (hr.trans_le (ht i hi)).ne'
    simp [x, hi, mul_div_cancel₀ _ h]

private theorem diagonalWidth {e : ι → H} (he : Orthonormal 𝕜 e)
    (a : ι → ℝ) (n : ℕ) (r : ℝ) (s : Finset ι) (hs : s.card ≤ n)
    (large : 0 < r → ∃ t : Finset ι, n < t.card ∧ ∀ i ∈ t, r ≤ a i) (hr : 0 ≤ r) :
    let B := {x : ι → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : ι → 𝕜) (j : ι) => ((a j : 𝕜) * x j) • e j
    let F := (fun x => ∑' j, f x j) '' B
    IsCompact F → (∀ x ∈ B, ‖(∑' j, f x j) - ∑ j ∈ s, f x j‖ ≤ r) →
    kolmogorovWidth 𝕜 F n = r := by
  intro B f F hF tail
  have hzero : (fun _ : ι => (0 : 𝕜)) ∈ B := by simp [B]
  haveI : Nonempty F := Set.nonempty_coe_sort.mpr (Set.Nonempty.image _ ⟨_, hzero⟩)
  let U := Submodule.span 𝕜 (e '' (s : Set ι))
  let A := {V : Submodule 𝕜 H // FiniteDimensional 𝕜 V ∧ Module.finrank 𝕜 V ≤ n}
  let u : A := ⟨U, Module.Finite.span_of_finite 𝕜 (s.finite_toSet.image e),
    (spanDim he s).le.trans hs⟩
  haveI : Nonempty A := ⟨u⟩
  let err := fun V : A => ⨆ y : F, Metric.infDist (y : H) (V.val : Set H)
  have hn (V : A) : 0 ≤ err V := Real.iSup_nonneg fun _ => Metric.infDist_nonneg
  change (⨅ V, err V) = r
  apply le_antisymm
  · refine (ciInf_le (show BddBelow (Set.range err) from
      ⟨0, Set.forall_mem_range.mpr hn⟩) u).trans ?_
    apply ciSup_le
    rintro ⟨y, x, hx, rfl⟩
    have hp : ∑ j ∈ s, f x j ∈ U :=
      U.sum_mem fun i hi => U.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    refine (Metric.infDist_le_dist_of_mem hp).trans ?_
    rw [dist_eq_norm]
    exact tail x hx
  · apply le_ciInf
    intro V
    rcases hr.eq_or_lt with h | h
    · exact h ▸ hn V
    obtain ⟨t, ht, ha⟩ := large h
    haveI : FiniteDimensional 𝕜 V.val := V.property.1
    obtain ⟨y, hy, hnorm, hd⟩ := radiusVector (Submodule.span 𝕜 (e '' (t : Set ι))) V.val
      ((V.property.2.trans_lt ht).trans_le (spanDim he t).ge) h
    have hmem : y ∈ F := ballInDiagonal he a t h ha hy hnorm.le
    obtain ⟨M, hM⟩ := hF.bddAbove_image continuous_norm.continuousOn
    have hb : BddAbove (Set.range fun z : F => Metric.infDist (z : H) (V.val : Set H)) := by
      refine ⟨M, Set.forall_mem_range.mpr fun z => ?_⟩
      refine (Metric.infDist_le_dist_of_mem V.val.zero_mem).trans ?_
      rw [dist_zero_right]
      exact hM ⟨_, z.property, rfl⟩
    exact hd.ge.trans (le_ciSup hb (⟨y, hmem⟩ : F))

theorem ellipsoidWidth :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (e : ℕ → H) (a : ℕ → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a → Tendsto a atTop (𝓝 0) →
    let B := {x : ℕ → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : ℕ → 𝕜) (j : ℕ) => ((a j : 𝕜) * x j) • e j
    let F := (fun x => ∑' j, f x j) '' B
    IsCompact F ∧ ∀ n : ℕ, kolmogorovWidth 𝕜 F n = a n
 := by
  intro 𝕜 H _ _ _ _ e a he ha hm hl B f F
  obtain ⟨tail, hc⟩ := ellipsoidCompact 𝕜 H e a he ha hm hl
  refine ⟨hc, fun n => diagonalWidth he a n (a n) (Finset.range n)
    (Finset.card_range n).le ?_ (ha n) hc (fun x hx => (tail x hx).2 n)⟩
  exact fun _ => ⟨Finset.range (n+1), by simp,
    fun i hi => hm (Nat.le_of_lt_succ (Finset.mem_range.mp hi))⟩

theorem finiteEllipsoidWidth :
  ∀ (𝕜 : Type u) (H : Type v) [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] (m : ℕ) (e : Fin m → H) (a : Fin m → ℝ),
    Orthonormal 𝕜 e → (∀ j, 0 ≤ a j) → Antitone a →
    let B := {x : Fin m → 𝕜 | Summable (fun j => ‖x j‖ ^ 2) ∧ (∑' j, ‖x j‖ ^ 2) ≤ 1}
    let f := fun (x : Fin m → 𝕜) (j : Fin m) => ((a j : 𝕜) * x j) • e j
    let F := (fun x => ∑' j, f x j) '' B
    IsCompact F ∧ ∀ n : ℕ, kolmogorovWidth 𝕜 F n = if h : n < m then a ⟨n, h⟩ else 0 := by
  intro 𝕜 H _ _ _ _ m e a he ha hm B f F
  obtain ⟨tail, hc⟩ := finiteEllipsoidCompact 𝕜 H m e a he ha hm
  refine ⟨hc, fun n => diagonalWidth he a n (if h : n < m then a ⟨n, h⟩ else 0)
    (Finset.univ.filter fun i : Fin m => i.val < n) ?_ ?_ ?_ hc
    (fun x hx => (tail x hx).2 n)⟩
  · rw [Fin.card_filter_val_lt]
    exact min_le_right _ _
  · split
    · intro _
      refine ⟨Finset.univ.filter (fun i : Fin m => i.val < n + 1), ?_, ?_⟩
      · rw [Fin.card_filter_val_lt]
        exact lt_min (by assumption) (Nat.lt_succ_self n)
      · exact fun i hi => hm (Fin.le_def.mpr (Nat.le_of_lt_succ (Finset.mem_filter.mp hi).2))
    · exact fun h => False.elim (lt_irrefl _ h)
  · split
    · exact ha _
    · exact le_rfl

end JointExpansions.AN13
