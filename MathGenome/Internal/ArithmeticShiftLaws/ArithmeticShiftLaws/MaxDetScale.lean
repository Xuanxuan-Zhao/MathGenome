import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.MaxDetScale
import MathGenome.Internal.ArithmeticShiftLaws.ArithmeticShiftLaws.BinConcentration
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped BigOperators ENNReal InnerProductSpace
open Set Matrix

namespace ArithmeticShiftLaws.MaxDetScale

open BalancedColour.Specs BinExperimentSpec BandDetectionSpec

noncomputable section

abbrev SpansAfterDeletion := @MaxDetScaleSpec.SpansAfterDeletion
abbrev rowSet := @MaxDetScaleSpec.rowSet
abbrev rowOf := @MaxDetScaleSpec.rowOf
abbrev rowMul := @MaxDetScaleSpec.rowMul
abbrev matrixMul := @MaxDetScaleSpec.matrixMul
abbrev IsMaxDet := @MaxDetScaleSpec.IsMaxDet
abbrev ExcludesScaledRows := @MaxDetScaleSpec.ExcludesScaledRows

open MaxDetScaleSpec (Row)

private theorem compactRowsFor {d : ℕ} (Q : Finset ℕ) (labels : ℕ → Row d)
    (hQ : ∀ p ∈ Q, 0 < p)
    (hspan : Submodule.span ℝ (Set.range fun p : Q => labels p.val) = ⊤) :
    IsCompact {u : Row d | ∃ c : ℝ, |c| ≤ 1 ∧
      (∑ p ∈ Q, |⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / (p : ℝ)) ≤ 1} := by
  classical
  let res (p : Q) : (Row d × ℝ) →ₗ[ℝ] ℝ :=
    ((innerSL ℝ (labels p.val)).toLinearMap.comp (LinearMap.fst ℝ _ _)) -
      Real.log (p.val : ℝ) • LinearMap.snd ℝ _ _
  let L : (Row d × ℝ) →ₗ[ℝ] (ℝ × (Q → ℝ)) :=
    (LinearMap.snd ℝ _ _).prod (LinearMap.pi res)
  have hres (x : Row d × ℝ) (p : Q) :
      (L x).2 p = ⟪x.1, labels p.val⟫_ℝ - x.2 * Real.log (p.val : ℝ) := by
    change ⟪labels p.val, x.1⟫_ℝ - Real.log (p.val : ℝ) * x.2 = _
    rw [real_inner_comm, mul_comm]
  have hL : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro x hx
    have hx' : L x = 0 := hx
    have hc : x.2 = 0 := congrArg Prod.fst hx'
    have hr (p : Q) : ⟪x.1, labels p.val⟫_ℝ = 0 := by
      have hp := congrArg (fun y : ℝ × (Q → ℝ) => y.2 p) hx'
      change (L x).2 p = 0 at hp
      simpa [hres, hc] using hp
    have hle : Submodule.span ℝ (Set.range fun p : Q => labels p.val) ≤
        (innerSL ℝ x.1).toLinearMap.ker := by
      rw [Submodule.span_le]
      rintro _ ⟨p, rfl⟩
      exact hr p
    have hz : x.1 ∈ (innerSL ℝ x.1).toLinearMap.ker :=
      hle (by rw [hspan]; trivial)
    have hx₁ : x.1 = 0 := inner_self_eq_zero.mp hz
    exact (Submodule.mem_bot ℝ).mpr (Prod.ext hx₁ hc)
  obtain ⟨K, _, hK⟩ := L.injective_iff_antilipschitz.mp hL
  have hemb := hK.isClosedEmbedding L.toContinuousLinearMap.uniformContinuous
  let S : Set (ℝ × (Q → ℝ)) :=
    {y | |y.1| ≤ 1 ∧ (∑ p : Q, |y.2 p| ^ 2 / (p.val : ℝ)) ≤ 1}
  have hSclosed : IsClosed S := by
    apply IsClosed.inter
    · exact isClosed_le continuous_fst.abs continuous_const
    · exact isClosed_le (f := fun y : ℝ × (Q → ℝ) =>
        ∑ p : Q, |y.2 p| ^ 2 / (p.val : ℝ)) (by fun_prop) continuous_const
  have hS : IsCompact S := by
    have hslope : IsCompact (Icc (-1 : ℝ) 1) := isCompact_Icc
    have hbox : IsCompact (Set.pi Set.univ fun p : Q =>
        Icc (-(Real.sqrt (p.val : ℝ))) (Real.sqrt (p.val : ℝ))) :=
      isCompact_univ_pi fun _ => isCompact_Icc
    refine (hslope.prod hbox).of_isClosed_subset hSclosed ?_
    rintro y ⟨hc, hy⟩
    refine ⟨abs_le.mp hc, fun p _ => abs_le.mp ?_⟩
    have hp : 0 < (p.val : ℝ) := by exact_mod_cast hQ p p.property
    have hbound : |y.2 p| ^ 2 / (p.val : ℝ) ≤ 1 :=
      (Finset.single_le_sum (f := fun q : Q => |y.2 q| ^ 2 / (q.val : ℝ))
        (fun q _ => by positivity) (Finset.mem_univ p)).trans hy
    have hsq := (div_le_iff₀ hp).mp hbound
    rw [one_mul, ← Real.sq_sqrt hp.le] at hsq
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have him := (hemb.isCompact_preimage hS).image
    (continuous_fst : Continuous (Prod.fst : Row d × ℝ → Row d))
  have hsum_eq (u : Row d) (c : ℝ) :
      (∑ p ∈ Q, |⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / (p : ℝ)) =
        ∑ p : Q, |⟪u, labels p.val⟫_ℝ - c * Real.log p.val| ^ 2 / (p.val : ℝ) :=
    Finset.sum_subtype Q (fun _ => Iff.rfl)
      (fun p : ℕ => |⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / (p : ℝ))
  convert him using 1
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_preimage, Prod.exists, S]
  constructor
  · rintro ⟨c, hc, hsum⟩
    refine ⟨u, c, ⟨hc, ?_⟩, rfl⟩
    simp only [hres]
    rwa [← hsum_eq]
  · rintro ⟨_, c, ⟨hc, hsum⟩, rfl⟩
    refine ⟨c, hc, ?_⟩
    simp only [hres] at hsum
    rwa [← hsum_eq] at hsum

theorem rowSetGeometry : MaxDetScaleSpec.rowSetGeometryStatement := by
  classical
  intro d P labels H hP hH hspan
  constructor
  · let I := {J : (↑P.powerset : Set (Finset ℕ)) // bandMass J.val ≤ H}
    have hU : rowSet P labels H =
        ⋃ J : I, {u : Row d | ∃ c : ℝ, |c| ≤ 1 ∧
          (∑ p ∈ P \ J.val.val, |⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / (p : ℝ)) ≤ 1} := by
      ext u
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨c, J, hc, hJ, hmass, hsum⟩
        exact ⟨⟨⟨J, Finset.mem_powerset.mpr hJ⟩, hmass⟩, c, hc, hsum⟩
      · rintro ⟨J, c, hc, hsum⟩
        exact ⟨c, J.val.val, hc, Finset.mem_powerset.mp J.val.property, J.property, hsum⟩
    change IsCompact (rowSet P labels H)
    rw [hU]
    exact isCompact_iUnion fun J => compactRowsFor _ labels
      (fun p hp => (hP p (Finset.mem_sdiff.mp hp).1).pos)
      (hspan _ (Finset.mem_powerset.mp J.val.property) J.property)
  · let f (u : Row d) : ℝ := ∑ p ∈ P, |⟪u, labels p⟫_ℝ| ^ 2 / (p : ℝ)
    have hf : Continuous f := by unfold f; fun_prop
    have hopen : IsOpen {u | f u < 1} := isOpen_lt hf continuous_const
    have hzero : (0 : Row d) ∈ {u | f u < 1} := by simp [f]
    refine mem_interior.mpr ⟨_, ?_, hopen, hzero⟩
    intro u hu
    exact ⟨0, ∅, by simp, Finset.empty_subset _, by simpa [bandMass] using hH,
      by simpa [f] using (show f u < 1 from hu).le⟩

private theorem detRowCombination {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (j : Fin d) (v : Row d) (s : ℝ) :
    (B.updateRow j (fun i => (s • rowMul v B) i)).det = (s * v j) * B.det := by
  have heq : (fun i => (s • rowMul v B) i) = ∑ k : Fin d, (s * v k) • B k := by
    ext i
    simp [rowMul, MaxDetScaleSpec.rowMul, Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]
  rw [heq, Matrix.det_updateRow_sum, smul_eq_mul]

private theorem existsLargeCoord {d : ℕ} (hd : 0 < d) (v : Row d) (hv : ‖v‖ = 1) :
    ∃ j, 1 < |(2 * Real.sqrt (d : ℝ)) * v j| := by
  by_contra! h
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs := Real.sq_sqrt hd'.le
  have hterm (j : Fin d) : (v j) ^ 2 ≤ (4 * (d : ℝ))⁻¹ := by
    have hj : ((2 * Real.sqrt (d : ℝ)) * v j) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      nlinarith [h j, abs_nonneg ((2 * Real.sqrt (d : ℝ)) * v j)]
    rw [mul_pow] at hj
    have he : (2 * Real.sqrt (d : ℝ)) ^ 2 = 4 * (d : ℝ) := by nlinarith only [hs]
    rw [he] at hj
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith only [hj]
  have hb := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) (fun j _ => hterm j)
  rw [← EuclideanSpace.real_norm_sq_eq, hv, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hb
  field_simp at hb
  linarith

theorem maxDet : MaxDetScaleSpec.maxDetStatement := by
  classical
  intro d U hd hU h0
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (fun _ => r / 2)
  have hD (i : Fin d) : rowOf D i ∈ U := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right]
    have he : rowOf D i = PiLp.single 2 i (r / 2) := by
      ext j
      simp [rowOf, MaxDetScaleSpec.rowOf, D, Matrix.diagonal_apply, PiLp.single_apply, eq_comm]
    rw [he, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hdet : D.det ≠ 0 := by
    simp [D, Matrix.det_diagonal, hr.ne']
  let V : Set (Matrix (Fin d) (Fin d) ℝ) := {B | ∀ i, rowOf B i ∈ U}
  have hV : IsCompact V := by
    let e (v : Fin d → Row d) : Matrix (Fin d) (Fin d) ℝ := fun i j => v i j
    have he : Continuous e := by
      exact continuous_pi fun i => continuous_pi fun j =>
        (PiLp.continuous_apply 2 _ j).comp (continuous_apply i)
    convert (isCompact_univ_pi fun _ : Fin d => hU).image he using 1
    ext B
    constructor
    · intro hB
      exact ⟨fun i => rowOf B i, fun i _ => hB i, rfl⟩
    · rintro ⟨v, hv, rfl⟩ i
      exact hv i (Set.mem_univ i)
  obtain ⟨B, hB, hmax⟩ := hV.exists_isMaxOn (f := fun B => |B.det|) ⟨D, hD⟩
    continuous_id.matrix_det.abs.continuousOn
  refine ⟨⟨B, hB, fun B' hB' => hmax hB'⟩, ?_⟩
  intro B hB
  have hBdet : B.det ≠ 0 := abs_pos.mp ((abs_pos.mpr hdet).trans_le (hB.2 D hD))
  refine ⟨hBdet, ?_⟩
  intro v hv hmem
  obtain ⟨j, hj⟩ := existsLargeCoord hd v hv
  let W := B.updateRow j (fun i => ((2 * Real.sqrt (d : ℝ)) • rowMul v B) i)
  have hW (i : Fin d) : rowOf W i ∈ U := by
    by_cases hi : i = j
    · subst i
      have he : rowOf W j = (2 * Real.sqrt (d : ℝ)) • rowMul v B := by
        ext k
        simp [W, rowOf, MaxDetScaleSpec.rowOf]
      rwa [he]
    · simpa [W, rowOf, MaxDetScaleSpec.rowOf, Matrix.updateRow_ne hi] using hB.1 i
  have hle := hB.2 W hW
  change |(B.updateRow j _).det| ≤ _ at hle
  rw [detRowCombination, abs_mul] at hle
  exact (not_le_of_gt (lt_mul_of_one_lt_left (abs_pos.mpr hBdet) hj)) hle

private theorem inner_matrixMul {d : ℕ} (v x : Row d) (B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪v, matrixMul B x⟫_ℝ = ⟪rowMul v B, x⟫_ℝ := by
  simp only [PiLp.inner_apply, Real.inner_apply, matrixMul, MaxDetScaleSpec.matrixMul,
    rowMul, MaxDetScaleSpec.rowMul, Matrix.mulVec, Matrix.vecMul,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem scaledRow_mem {d : ℕ} (P : Finset ℕ) (labels : ℕ → Row d) (u : Row d)
    {C H t η c : ℝ} (hC : 1 ≤ C) (hH : C ≤ H)
    (ht : 0 < t) (hη : 0 < η) (hscale : t * η * C = 1) (hc : |c| ≤ C * η)
    (hclip : (∑ p ∈ P, min 1 (|⟪u, labels p⟫_ℝ - c * Real.log p| ^ 2 / η ^ 2) /
      (p : ℝ)) ≤ C) :
    t • u ∈ rowSet P labels H := by
  classical
  let e (p : ℕ) := |⟪u, labels p⟫_ℝ - c * Real.log p|
  let L (p : ℕ) := min 1 (e p ^ 2 / η ^ 2) / (p : ℝ)
  let J := P.filter (fun p => η < e p)
  have hJ : J ⊆ P := Finset.filter_subset _ _
  have hnonneg (p : ℕ) : 0 ≤ L p := by dsimp [L]; positivity
  have hCpos : 0 < C := by linarith
  refine ⟨t * c, J, ?_, hJ, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos ht]
    calc
      t * |c| ≤ t * (C * η) := mul_le_mul_of_nonneg_left hc ht.le
      _ = 1 := by rw [mul_comm C η, ← mul_assoc, hscale]
  · have heq : bandMass J = ∑ p ∈ J, L p := by
      apply Finset.sum_congr rfl
      intro p hp
      have hep : η < e p := (Finset.mem_filter.mp hp).2
      have hsq : η ^ 2 ≤ e p ^ 2 := by nlinarith [abs_nonneg (⟪u, labels p⟫_ℝ - c * Real.log p)]
      have hratio : 1 ≤ e p ^ 2 / η ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hη)).mpr (by simpa using hsq)
      simp only [L, min_eq_left hratio]
    rw [heq]
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hJ (fun p _ _ => hnonneg p)).trans hclip).trans hH
  · have heq : ∀ p ∈ P \ J,
        |⟪t • u, labels p⟫_ℝ - (t * c) * Real.log p| ^ 2 / (p : ℝ) =
          (t * η) ^ 2 * L p := by
      intro p hp
      have hep : e p ≤ η := le_of_not_gt fun h =>
        (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hp).1, h⟩)
      have hsq : e p ^ 2 ≤ η ^ 2 := by gcongr
      have he : ⟪t • u, labels p⟫_ℝ - (t * c) * Real.log p =
          t * (⟪u, labels p⟫_ℝ - c * Real.log p) := by rw [real_inner_smul_left]; ring
      rw [he, abs_mul, abs_of_pos ht]
      change (t * e p) ^ 2 / (p : ℝ) = _
      unfold L
      rw [min_eq_right ((div_le_iff₀ (sq_pos_of_pos hη)).mpr (by simpa using hsq))]
      field_simp
    rw [Finset.sum_congr rfl heq, ← Finset.mul_sum]
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset (s := P) (t := J))
      (fun p _ _ => hnonneg p)).trans hclip
    have htc : t * η = 1 / C := (eq_div_iff hCpos.ne').mpr hscale
    have hunit : (t * η) ^ 2 * C ≤ 1 := by
      rw [htc]
      field_simp
      nlinarith
    exact (mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans hunit

theorem spread : MaxDetScaleSpec.spreadStatement := by
  classical
  intro d k hd hk
  obtain ⟨A, K, hA, hK, hconc⟩ := BinConcentration.binConcentration d k hd hk
  refine ⟨A, K, hA, hK, ?_⟩
  intro α R δ hα hα' hδ w hw
  obtain ⟨C₀, _, N₀, hN₀, hconc⟩ := hconc α R δ hα hα' hδ w hw
  let C := max 1 C₀
  have hC : 1 ≤ C := le_max_left ..
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  let t := 2 * Real.sqrt (d : ℝ)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have ht : 0 < t := mul_pos (by norm_num) (Real.sqrt_pos.2 hd')
  let η := (t * C)⁻¹
  have hη : 0 < η := inv_pos.mpr (mul_pos ht hCpos)
  have hscale : t * η * C = 1 := by
    dsimp [η]
    field_simp
  refine ⟨C, hC, N₀, hN₀, η, rfl, hη, ?_⟩
  intro N hN D hD hR labels P a H hH hspan U
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime :=
    (Finset.mem_filter.mp hp).2.1
  obtain ⟨hbalanced, hconc⟩ := hconc N hN D hD hR labels
  obtain ⟨hcompact, hinterior⟩ := rowSetGeometry d P labels H hP (hCpos.le.trans hH.le) hspan
  obtain ⟨hex, hmax⟩ := maxDet d U hd hcompact hinterior
  refine ⟨hbalanced, hex, ?_⟩
  intro B hB
  obtain ⟨hdet, hexclude⟩ := hmax B hB
  refine ⟨hdet, hexclude, ?_⟩
  intro colour hcolour i v hv F
  by_contra! hsmall
  have eBall :
      (∑' q : ℕ × ℤ × ℕ,
        if |⟪v, matrixMul B (F q.2.2 - F q.1)⟫_ℝ| ≤ η then
          binJoint (colourPrimes colour i) w q.1 q.2.1 q.2.2 else 0) =
      (∑' q : ℕ × ℤ × ℕ,
        if |⟪rowMul v B, F q.1 - F q.2.2⟫_ℝ| ≤ η then
          binJoint (colourPrimes colour i) w q.1 q.2.1 q.2.2 else 0) := by
    congr 1
    funext q
    rw [inner_matrixMul, inner_sub_right, abs_sub_comm, ← inner_sub_right]
  rw [eBall] at hsmall
  obtain ⟨c, hc, hclip⟩ := hconc colour hcolour i (rowMul v B) η hη hsmall
  exact hexclude v hv (scaledRow_mem P labels _
    hC hH.le ht hη hscale (hc.trans (mul_le_mul_of_nonneg_right (le_max_right ..) hη.le))
    (hclip.trans (le_max_right ..)))

end
end ArithmeticShiftLaws.MaxDetScale
