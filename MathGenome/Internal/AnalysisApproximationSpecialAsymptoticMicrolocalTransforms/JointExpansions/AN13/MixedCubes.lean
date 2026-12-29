import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.MixedCubes
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts

open MeasureTheory
open scoped Classical NNReal
namespace JointExpansions.AN13.Grid
variable {m d j : ℕ}

private theorem boundedBox (q : Cube m) : Bornology.IsBounded (box q) := by
  have hc : IsCompact (Set.Icc (0 : Fin m → ℝ) 1) := isCompact_Icc
  apply (hc.image (show Continuous (WithLp.toLp 2 : (Fin m → ℝ) → Point m) by
    fun_prop)).isBounded.subset
  intro x hx
  have h := box_subset_omega q hx
  exact ⟨x.ofLp, ⟨fun i => (h i).1, fun i => (h i).2.le⟩, rfl⟩

private theorem closeRows {φ : Point m → ℝ} {L : ℝ≥0}
    (hl : LipschitzOnWith L φ (omega m)) {k l : Index (m+1) j}
    (hk : Mixed (graphStep φ) ⟨j,k⟩) (hl' : Mixed (graphStep φ) ⟨j,l⟩)
    (he : ∀ i : Fin m, k i.castSucc = l i.castSucc) :
    (k (Fin.last m)).val < (l (Fin.last m)).val + columnBound m L := by
  obtain ⟨x,hx,h0⟩ := nonempty_of_measure_ne_zero hk.1.ne'
  obtain ⟨y,hy,h1⟩ := nonempty_of_measure_ne_zero hl'.2.ne'
  simp [graphStep] at h0 h1
  let q : Cube m := ⟨j,fun i => k i.castSucc⟩
  have a : horizontal x ∈ box q := fun i => hx i.castSucc
  have b : horizontal y ∈ box q := by
    intro i
    simpa only [q, horizontal, he, WithLp.ofLp_toLp] using hy i.castSucc
  have hd := hl.dist_le_mul _ (box_subset_omega q a) _ (box_subset_omega q b)
  rw [Real.dist_eq] at hd
  have hb := (le_abs_self _).trans (hd.trans (mul_le_mul_of_nonneg_left
    ((Metric.dist_le_diam_of_mem (boundedBox q) a b).trans (boxGeometry q).2.2) L.coe_nonneg))
  change _ ≤ (L : ℝ) * (Real.sqrt m / 2^j) at hb
  rw [← mul_div_assoc] at hb
  have hpos : (0 : ℝ) < 2^j := by positivity
  have hc := div_le_div_of_nonneg_right (Nat.le_ceil ((L : ℝ) * Real.sqrt m)) hpos.le
  have hu := (hx (Fin.last m)).1
  have hv := (hy (Fin.last m)).2
  dsimp only at hu hv
  suffices H : ((k (Fin.last m)).val : ℝ) / 2^j <
      ((l (Fin.last m)).val + (columnBound m L : ℝ)) / 2^j by
    exact_mod_cast (div_lt_div_iff_of_pos_right hpos).mp H
  simp only [columnBound, Nat.cast_add, Nat.cast_ofNat, add_div] at hv ⊢
  linarith [div_le_div_of_nonneg_right (show (1 : ℝ) ≤ 3 by norm_num) hpos.le]

theorem mixedCount : Expected.mixedCount := by
  intro m _ φ L _ hl j
  let s := Finset.univ.filter fun k : Index (m+1) j => Mixed (graphStep φ) ⟨j,k⟩
  have hs : mixedGrid (graphStep φ) j ⊆ s.image (fun k => (⟨j,k⟩ : Cube (m+1))) := by
    intro q h
    obtain ⟨hg,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hg
    exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,hm⟩,rfl⟩
  refine (Finset.card_le_card hs).trans (Finset.card_image_le.trans ?_)
  let A := columnBound m L
  have ha : 0 < A := by unfold A columnBound; omega
  let code : Index (m+1) j → Fin A × Index m j := fun k =>
    (⟨(k (Fin.last m)).val % A, Nat.mod_lt _ ha⟩, fun i => k i.castSucc)
  have ht : (Finset.univ : Finset (Fin A × Index m j)).card = A * 2^(j*m) := by
    simp [Index, pow_mul]
  refine (Finset.card_le_card_of_injOn code (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _) ?_).trans ht.le
  intro k hk l hL he
  have hkl : ∀ i : Fin m, k i.castSucc = l i.castSucc :=
    congrFun (congrArg Prod.snd he)
  have hmod : (k (Fin.last m)).val ≡ (l (Fin.last m)).val [MOD A] :=
    congrArg (fun z : Fin A × Index m j => z.1.val) he
  funext i
  refine Fin.lastCases ?_ hkl i
  apply Fin.ext
  apply hmod.eq_of_abs_lt
  have h := (Finset.mem_filter.mp hk).2
  have g := (Finset.mem_filter.mp hL).2
  have h₁ := closeRows hl h g hkl
  have h₂ := closeRows hl g h (fun i => (hkl i).symm)
  rw [abs_lt]
  unfold A
  omega

theorem refineMixedFrom (f : Point d → ℝ) (n : ℕ) (q : Cube d) :
    ∃ t : Tree d,
      (∀ r ∈ splitsFrom t q, Mixed f r ∧ r.level < q.level + n) ∧
      (∀ r ∈ leavesFrom t q, r.level ≤ q.level + n ∧
        (Mixed f r → r.level = q.level + n)) := by
  induction n generalizing q with
  | zero => exact ⟨.leaf, by simp [splitsFrom], by simp [leavesFrom]⟩
  | succ n ih =>
    by_cases hm : Mixed f q
    · choose t ht using fun b : Bits d => ih (child q b)
      refine ⟨.split t, ?_, ?_⟩
      · intro r hr
        rw [splitsFrom, Finset.mem_insert] at hr
        rcases hr with rfl | hr
        · exact ⟨hm, by omega⟩
        obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hr
        simpa only [child, Nat.add_assoc, Nat.add_comm 1] using (ht b).1 r hb
      · intro r hr
        rw [leavesFrom] at hr
        obtain ⟨b,_,hb⟩ := Finset.mem_biUnion.mp hr
        simpa only [child, Nat.add_assoc, Nat.add_comm 1] using (ht b).2 r hb
    · exact ⟨.leaf, by simp [splitsFrom], by simp [leavesFrom, hm]⟩

private theorem memMixedGrid {f : Point d → ℝ} {q : Cube d}
    (h : Mixed f q) : q ∈ mixedGrid f q.level := by
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨q.index, Finset.mem_univ _, rfl⟩, h⟩

private theorem geometricBound (hm : 1 ≤ m) (A J : ℕ) :
    ∑ j ∈ Finset.range J, A * 2^(j*m) ≤ A * 2^(J*m) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, Nat.succ_mul, pow_add, ← mul_assoc]
    have h : 2 ≤ (2:ℕ)^m := by
      simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hm)
    exact (Nat.add_le_add_right ih _).trans (by
      rw [← mul_two]
      exact Nat.mul_le_mul_left _ h)

theorem mixedRefinement : Expected.mixedRefinement := by
  intro m hm φ L hφ hl J
  let f := graphStep φ
  let A := columnBound m L
  have hc : ∀ j, (mixedGrid f j).card ≤ A * 2^(j*m) := mixedCount hm φ L hφ hl
  obtain ⟨t,hs,ht⟩ := refineMixedFrom f J (root (m+1))
  simp only [root, Nat.zero_add] at hs ht
  refine ⟨t, hs, ht, ?_, ?_⟩
  · have hsub : splits t ⊆ (Finset.range J).biUnion (mixedGrid f) := by
      intro q hq
      obtain ⟨hq',hj⟩ := hs q hq
      exact Finset.mem_biUnion.mpr ⟨q.level, Finset.mem_range.mpr hj, memMixedGrid hq'⟩
    have hb : (splits t).card ≤ A * 2^(J*m) :=
      (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum (fun i _ => hc i)).trans (geometricBound hm A J)))
    rw [(leafPartition t).2.2, add_mul, one_mul, mul_assoc]
    exact Nat.add_le_add (Nat.succ_le_of_lt (by positivity)) (Nat.mul_le_mul_left _ hb)
  · let s := (leaves t).filter (Mixed f)
    have he (q : Cube (m+1)) (hq : q ∈ s) : q.level = J := by
      obtain ⟨hq',h⟩ := Finset.mem_filter.mp hq
      exact (ht q hq').2 h
    have hsub : s ⊆ mixedGrid f J := by
      intro q hq
      rw [← he q hq]
      exact memMixedGrid (Finset.mem_filter.mp hq).2
    have hb := (Finset.card_le_card hsub).trans (hc J)
    calc
      _ = ∑ _q ∈ s, (1 : ℝ) / 2^(J*(m+1)) := by
        apply Finset.sum_congr rfl
        intro q hq
        rw [Measure.real, (boxGeometry q).2.1, he q hq, ENNReal.toReal_ofReal (by positivity)]
      _ = (s.card : ℝ) * (1 / 2^(J*(m+1))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((A : ℝ) * 2^(J*m)) * (1 / 2^(J*(m+1))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
      _ = (A : ℝ) / 2^J := by
        rw [Nat.mul_succ, pow_add]
        field_simp

end JointExpansions.AN13.Grid
