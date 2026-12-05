import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.DerivativeSublevel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Real

open Set MeasureTheory
open scoped ENNReal

namespace AN06.Oscillation

/-- A finite-length set contains a prescribed number of separated points
when the intervals about the chosen points cannot yet cover the set. -/
private theorem exists_separated_finset {E : Set ℝ} {δ : ℝ} (hδ : 0 < δ)
    (n : ℕ) (hE : 2 * (n : ℝ) * δ < volume.real E) :
    ∃ S : Finset ℝ, S.card = n ∧ (↑S : Set ℝ) ⊆ E ∧
      (↑S : Set ℝ).Pairwise (fun x y => δ ≤ |x - y|) := by
  classical
  induction n with
  | zero =>
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    have hcost : 2 * (n : ℝ) * δ ≤ 2 * (↑(n + 1) : ℝ) * δ := by
      gcongr
      exact Nat.le_succ n
    obtain ⟨S, hcard, hsubset, hsep⟩ := ih (hcost.trans_lt hE)
    let J (x : ℝ) := Ioo (x - δ) (x + δ)
    have hcover : volume.real (⋃ x ∈ S, J x) ≤ 2 * (n : ℝ) * δ := by
      calc
        _ ≤ ∑ x ∈ S, volume.real (J x) := measureReal_biUnion_finset_le S J
        _ = _ := by
          have hlen (x : ℝ) : volume.real (J x) = 2 * δ := by
            change volume.real (Ioo (x - δ) (x + δ)) = 2 * δ
            rw [Real.volume_real_Ioo_of_le (by linarith)]
            ring
          simp_rw [hlen, Finset.sum_const, nsmul_eq_mul, hcard]
          ring
    have hfin : volume (⋃ x ∈ S, J x) ≠ ∞ := by
      apply ne_of_lt
      refine (measure_biUnion_finset_le (μ := volume) S J).trans_lt ?_
      exact ENNReal.sum_lt_top.mpr (fun x _ => by simp [J])
    have hnot : ¬ E ⊆ ⋃ x ∈ S, J x := by
      intro h
      exact (not_lt_of_ge ((measureReal_mono h hfin).trans hcover)) (hcost.trans_lt hE)
    obtain ⟨x, hx, hxout⟩ := not_subset.mp hnot
    have hdist (y : ℝ) (hy : y ∈ S) : δ ≤ |x - y| := by
      apply le_of_not_gt
      intro hlt
      apply hxout
      have hxy := abs_lt.mp hlt
      exact mem_biUnion hy ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
    have hxS : x ∉ S := by
      intro hxS
      have : δ ≤ 0 := by simpa using hdist x hxS
      exact hδ.not_ge this
    refine ⟨insert x S, by rw [Finset.card_insert_of_notMem hxS, hcard], ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hsubset hy
    · intro y hy z hz hyz
      simp only [Finset.mem_coe, Finset.mem_insert] at hy hz
      rcases hy with rfl | hy <;> rcases hz with rfl | hz
      · exact (hyz rfl).elim
      · exact hdist _ hz
      · rw [abs_sub_comm]
        exact hdist _ hy
      · exact hsep hy hz hyz

/-- Repeated mean value estimates on two separated blocks of sample points. -/
private theorem exists_small_derivative {a b δ η : ℝ} (hδ : 0 < δ)
    (F : ℕ → ℝ → ℝ) (m : ℕ)
    (hcont : ∀ k ≤ m, ContinuousOn (F k) (Icc a b))
    (hderiv : ∀ k < m, ∀ t ∈ Ioo a b, HasDerivAt (F k) (F (k + 1) t) t)
    {c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) (x : Fin (2 ^ m) → ℝ)
    (hx : ∀ i, x i ∈ Icc c d)
    (hsep : ∀ i j, i < j → δ ≤ x j - x i)
    (hsmall : ∀ i, |F 0 (x i)| ≤ η) :
    ∃ t ∈ Icc c d, (0 < m → t ∈ Ioo c d) ∧ δ ^ m * |F m t| ≤ 2 ^ m * η := by
  induction m generalizing c d with
  | zero =>
    let i : Fin (2 ^ (0 : ℕ)) := ⟨0, by decide⟩
    exact ⟨x i, hx i, by omega, by simpa using hsmall i⟩
  | succ m ih =>
    have hN : 0 < 2 ^ m := by positivity
    have hdouble : 2 ^ (m + 1) = 2 ^ m * 2 := pow_succ 2 m
    let left (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
      ⟨i, by have := i.isLt; omega⟩
    let right (i : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
      ⟨2 ^ m + i, by have := i.isLt; omega⟩
    let last : Fin (2 ^ m) := ⟨2 ^ m - 1, by omega⟩
    let first : Fin (2 ^ m) := ⟨0, hN⟩
    have hleft (i j : Fin (2 ^ m)) (h : i < j) : left i < left j := h
    have hright (i j : Fin (2 ^ m)) (h : i < j) : right i < right j :=
      Fin.lt_def.mpr (Nat.add_lt_add_left h _)
    have hleft_le (i : Fin (2 ^ m)) : x (left i) ≤ x (left last) := by
      rcases lt_or_ge i last with h | h
      · have := hsep _ _ (hleft i last h)
        linarith
      · have hi : i = last := Fin.ext (by
          have := i.isLt
          change 2 ^ m - 1 ≤ (i : ℕ) at h
          change (i : ℕ) = 2 ^ m - 1
          omega)
        rw [hi]
    have hright_le (i : Fin (2 ^ m)) : x (right first) ≤ x (right i) := by
      rcases lt_or_ge first i with h | h
      · have := hsep _ _ (hright first i h)
        linarith
      · have hi : i = first := Fin.ext (by change (i : ℕ) ≤ 0 at h; exact Nat.eq_zero_of_le_zero h)
        rw [hi]
    have hgap : δ ≤ x (right first) - x (left last) := by
      apply hsep
      change 2 ^ m - 1 < 2 ^ m + 0
      omega
    have hc (k : ℕ) (hk : k ≤ m) := hcont k (Nat.le_succ_of_le hk)
    have hd (k : ℕ) (hk : k < m) := hderiv k (Nat.lt_succ_of_lt hk)
    obtain ⟨u, hu, _, hFu⟩ :=
      ih hc hd hac ((hx (left last)).2.trans hdb) (x ∘ left)
        (fun i => ⟨(hx (left i)).1, hleft_le i⟩)
        (fun i j hij => hsep _ _ (hleft i j hij)) (fun i => hsmall (left i))
    obtain ⟨v, hv, _, hFv⟩ :=
      ih hc hd (hac.trans (hx (right first)).1) hdb (x ∘ right)
        (fun i => ⟨hright_le i, (hx (right i)).2⟩)
        (fun i j hij => hsep _ _ (hright i j hij)) (fun i => hsmall (right i))
    have huvδ : δ ≤ v - u := by linarith [hu.2, hv.1]
    have huv : u < v := by linarith
    obtain ⟨t, ht, hFt⟩ := exists_hasDerivAt_eq_slope (F m) (F (m + 1)) huv
      ((hc m le_rfl).mono (Icc_subset_Icc (hac.trans hu.1) (hv.2.trans hdb)))
      (fun z hz => hderiv m (Nat.lt_succ_self m) z
        ⟨(hac.trans hu.1).trans_lt hz.1, hz.2.trans_le (hv.2.trans hdb)⟩)
    have ht' : t ∈ Ioo c d := ⟨hu.1.trans_lt ht.1, ht.2.trans_le hv.2⟩
    refine ⟨t, Ioo_subset_Icc_self ht', fun _ => ht', ?_⟩
    have hstep : δ * |F (m + 1) t| ≤ |F m v| + |F m u| := by
      calc
        _ ≤ (v - u) * |F (m + 1) t| := mul_le_mul_of_nonneg_right huvδ (abs_nonneg _)
        _ = |F m v - F m u| := by
          rw [hFt, abs_div, abs_of_pos (sub_pos.mpr huv), mul_div_cancel₀]
          exact sub_ne_zero.mpr huv.ne'
        _ ≤ _ := abs_sub _ _
    calc
      δ ^ (m + 1) * |F (m + 1) t| = δ ^ m * (δ * |F (m + 1) t|) := by
        rw [pow_succ, mul_assoc]
      _ ≤ δ ^ m * (|F m v| + |F m u|) := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ ≤ 2 ^ (m + 1) * η := by
        rw [mul_add, pow_succ]
        linarith

/-- A derivative lower bound controls the Lebesgue length of a sublevel set
with a constant depending only on the order of differentiation. -/
theorem derivativeSublevel : Specs.AN06.Oscillation.derivativeSublevelType := by
  intro m hm
  let C : ℝ := 8 * (2 : ℝ) ^ m
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b g μ η hg hμ hη hbound
  let E := {t ∈ Icc a b | |g t| ≤ η}
  let s := volume.real E
  change s ≤ C * (η / μ) ^ (1 / (m : ℝ))
  by_cases hs : 0 < s
  swap
  · exact (le_of_not_gt hs).trans (by positivity)
  have hab : a < b := by
    by_contra! h
    have hsle : s ≤ volume.real (Icc a b) :=
      measureReal_mono (fun _ hx => hx.1) (by simp)
    rw [Real.volume_real_Icc, max_eq_right (sub_nonpos.mpr h)] at hsle
    exact hs.not_ge hsle
  let δ : ℝ := s / (4 * (2 : ℝ) ^ m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hCδ : C * (δ / 2) = s := by
    dsimp [C, δ]
    field_simp
    ring
  have hcost : 2 * ((2 ^ m : ℕ) : ℝ) * δ < s := by
    push_cast
    have hhalf : 2 * (2 : ℝ) ^ m * δ = s / 2 := by
      rw [← hCδ]
      dsimp [C]
      ring
    linarith
  obtain ⟨S, hS, hSE, hsep⟩ := exists_separated_finset hδ (2 ^ m) hcost
  let x := S.orderEmbOfFin hS
  have hx (i : Fin (2 ^ m)) : x i ∈ E := hSE (S.orderEmbOfFin_mem hS i)
  let F (k : ℕ) := iteratedDerivWithin k g (Icc a b)
  have hu := uniqueDiffOn_Icc hab
  have hcont (k : ℕ) (hk : k ≤ m) : ContinuousOn (F k) (Icc a b) :=
    hg.continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hk) hu
  have hderiv (k : ℕ) (hk : k < m) (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt (F k) (F (k + 1) t) t := by
    have ht' := Ioo_subset_Icc_self ht
    have hd := hg.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) hu t ht'
    change HasDerivAt (F k) (iteratedDerivWithin (k + 1) g (Icc a b) t) t
    rw [iteratedDerivWithin_succ]
    exact hd.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  obtain ⟨t, _, ht, htbound⟩ := exists_small_derivative hδ F m hcont hderiv
    (c := a) (d := b) le_rfl le_rfl x (fun i => (hx i).1)
    (fun i j hij => by
      have hlt := x.strictMono hij
      have h : δ ≤ |x j - x i| :=
        hsep (S.orderEmbOfFin_mem hS j) (S.orderEmbOfFin_mem hS i) hlt.ne.symm
      rwa [abs_of_pos (sub_pos.mpr hlt)] at h)
    (fun i => by simpa [F] using (hx i).2)
  have hμδ : δ ^ m * μ ≤ (2 : ℝ) ^ m * η :=
    (mul_le_mul_of_nonneg_left (hbound t (ht hm)) (by positivity)).trans htbound
  have hpow : (δ / 2) ^ m ≤ η / μ := by
    rw [div_pow, le_div_iff₀ hμ, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rwa [mul_comm η]
  have hroot := Real.rpow_le_rpow (show 0 ≤ (δ / 2) ^ m by positivity) hpow
    (show 0 ≤ (1 / (m : ℝ)) by positivity)
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hm.ne'] at hroot
  rw [← hCδ]
  exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hroot) hC.le

end AN06.Oscillation
