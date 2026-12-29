import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.DyadicFlow

noncomputable section
open MeasureTheory Set Metric
open scoped ENNReal
namespace A056.Dyadic
variable {n : ℕ} {K : Set (E n)} {s : ℝ}

def raw (s : ℝ) (n : ℕ) : OuterMeasure (E n) :=
  OuterMeasure.ofFunction (diameterCost s) (by simp [diameterCost])

lemma content_eq : HContent s ∞ K = c s * raw s n K := by
  simp [HContent, raw, OuterMeasure.ofFunction_apply]

lemma raw_pos (hs : 0 < s) (h : 0 < H s K) : 0 < raw s n K := by
  by_contra! hz
  have hm : Measure.hausdorffMeasure s K = 0 := by
    rw [← nonpos_iff_eq_zero, Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun r hr => ?_
    by_contra! hpos
    have hlt := hz.trans_lt (lt_min hpos (ENNReal.rpow_pos_of_nonneg hr hs.le))
    simp only [raw, OuterMeasure.ofFunction_apply, iInf_lt_iff] at hlt
    obtain ⟨U, hU, hh⟩ := hlt
    obtain ⟨hsmall, hr'⟩ := lt_min_iff.mp hh
    have hu : ∀ i, ediam (U i) ≤ r := by
      intro i
      rcases (U i).eq_empty_or_nonempty with hi | hi
      · simp [hi]
      apply (ENNReal.rpow_le_rpow_iff hs).mp
      exact (le_iSup (fun _ : (U i).Nonempty => ediam (U i) ^ s) hi).trans
        ((ENNReal.le_tsum (f := fun k => diameterCost s (U k)) i).trans hr'.le)
    apply not_le_of_gt hsmall
    exact iInf_le_of_le U (iInf_le_of_le hU (iInf_le _ hu))
  simp [H, hm] at h

lemma Cube.sub (Q : Cube n) (u : Fin n → Bool) : (Q.child u).region ⊆ Q.region := by
  intro x hx i
  have h := hx i
  have := Q.pos
  simp only [child] at h
  split at h <;> constructor <;> linarith

lemma Cube.cover (Q : Cube n) : Q.region ⊆ ⋃ u, (Q.child u).region := by
  intro x hx
  refine mem_iUnion.mpr ⟨fun i => decide (Q.base i + Q.side / 2 ≤ x i), fun i => ?_⟩
  have h := hx i
  simp only [child, decide_eq_true_eq]
  split <;> constructor <;> linarith

lemma Cube.unique (Q : Cube n) {u v : Fin n → Bool} {x : E n}
    (hu : x ∈ (Q.child u).region) (hv : x ∈ (Q.child v).region) : u = v := by
  funext i
  have a := hu i
  have b := hv i
  cases h : u i <;> cases k : v i <;> simp_all only [child, Bool.false_eq_true,
    ↓reduceIte] <;> exfalso <;> linarith

lemma cube_bound (hs : 0 < s) (Q : Cube n) :
    raw s n (K ∩ Q.region) ≤ (n : ℝ≥0∞) ^ (s/2) * Q.capacity s := by
  apply (measure_mono inter_subset_right : raw s n (K ∩ Q.region) ≤ raw s n Q.region).trans
  unfold raw
  apply (OuterMeasure.ofFunction_le _).trans
  refine iSup_le fun _ => ?_
  rw [show s/2 = 1/2 * s by ring, ENNReal.rpow_mul, Cube.capacity, ← ENNReal.mul_rpow_of_nonneg _ _ hs.le]
  apply ENNReal.rpow_le_rpow _ hs.le
  refine ediam_le fun x hx y hy => ?_
  rw [edist_dist, EuclideanSpace.dist_eq, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hp := Q.pos
  rw [← Real.sqrt_sq hp.le, ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _ : Fin n, Q.side ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [hx i, hy i]
    _ = _ := by simp


lemma fits_mono {μ ν : Measure (E n)} (j : ℕ) (Q : Cube n)
    (h : Fits μ s j Q) (hle : ∀ A ⊆ Q.region, ν A ≤ μ A) : Fits ν s j Q := by
  induction j generalizing Q with
  | zero => exact (hle _ Subset.rfl).trans (by simpa [Fits] using h : μ Q.region ≤ Q.capacity s)
  | succ j ih =>
    rw [Fits] at h ⊢
    exact ⟨(hle _ Subset.rfl).trans h.1, fun u =>
      ih _ (h.2 u) fun A ha => hle A (ha.trans (Q.sub u))⟩

def Result (K : Set (E n)) (s : ℝ) (j : ℕ) (Q : Cube n) (μ : Measure (E n)) : Prop :=
  (∃ F : Set (E n), F.Finite ∧ F ⊆ K ∩ Q.region ∧ μ Fᶜ = 0) ∧
  μ univ ≤ Q.capacity s ∧ IsLeast {t | Cut K s j Q t} (μ univ) ∧ Fits μ s j Q ∧
  raw s n (K ∩ Q.region) ≤ (n : ℝ≥0∞) ^ (s/2) * μ univ

lemma cap_fin (hs : 0 < s) (Q : Cube n) : Q.capacity s ≠ ∞ :=
  (ENNReal.rpow_lt_top_of_nonneg hs.le ENNReal.ofReal_ne_top).ne

lemma construct (hs : 0 < s) (j : ℕ) (Q : Cube n) :
    ∃ μ, Result K s j Q μ := by
  classical
  induction j generalizing Q with
  | zero =>
    rcases (K ∩ Q.region).eq_empty_or_nonempty with h | ⟨x,hx⟩
    · refine ⟨0, ⟨∅, finite_empty, empty_subset _, by simp⟩, by simp, ?_, ?_, ?_⟩
      · exact ⟨by simp [Cut,h], fun t _ => by simp⟩
      · simp [Fits]
      · simp [h]
    · refine ⟨Q.capacity s • Measure.dirac x,
        ⟨{x}, finite_singleton _, singleton_subset_iff.mpr hx, by simp⟩, ?_⟩
      have he : K ∩ Q.region ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x,hx⟩
      simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_univ x),
        smul_eq_mul, mul_one, Fits, Measure.dirac_apply_of_mem hx.2]
      exact ⟨le_rfl, ⟨by simp [Cut], fun t ht => le_of_eq (by simpa [Cut, he, eq_comm] using ht)⟩,
        le_rfl, cube_bound hs Q⟩
  | succ j ih =>
    choose μ hμ using fun u => ih (Q.child u)
    choose F hF using fun u => (hμ u).1
    let ν := Measure.sum μ
    have hν (A : Set (E n)) : ν A = ∑ u, μ u A := by
      rw [Measure.sum_apply_of_countable, tsum_fintype]
    have hf : ν univ ≠ ∞ := by
      rw [hν]
      exact ENNReal.sum_ne_top.mpr fun u _ =>
        ne_of_lt ((hμ u).2.1.trans_lt (lt_top_iff_ne_top.mpr (cap_fin hs _)))
    let m := min (Q.capacity s) (ν univ)
    let a := m / ν univ
    have ha : a ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
    have mass : (a • ν) univ = m := by
      rw [Measure.smul_apply, smul_eq_mul, mul_comm]
      exact ENNReal.mul_div_cancel' (fun e => by simp [m,e]) (fun e => (hf e).elim)
    have mono (A : Set (E n)) : (a • ν) A ≤ ν A := by
      rw [Measure.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_left' ha
    refine ⟨a • ν, ⟨⋃ u, F u, finite_iUnion (fun u => (hF u).1), ?_, ?_⟩, ?_⟩
    · exact iUnion_subset fun u x hx =>
        ⟨((hF u).2.1 hx).1, Q.sub u ((hF u).2.1 hx).2⟩
    · apply nonpos_iff_eq_zero.mp
      apply (mono _).trans
      rw [hν]
      exact le_of_eq (Finset.sum_eq_zero fun u _ =>
        measure_mono_null (compl_subset_compl.mpr (subset_iUnion F u)) (hF u).2.2)
    rw [mass]
    refine ⟨min_le_left _ _, ?_, ?_, ?_⟩
    · constructor
      · change Cut K s (j+1) Q m
        rw [Cut]
        rcases min_choice (Q.capacity s) (ν univ) with e | e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr ⟨fun u => μ u univ, fun u => (hμ u).2.2.1.1,
            e.trans (hν _)⟩)
      · intro t ht
        change Cut K s (j+1) Q t at ht
        rw [Cut] at ht
        rcases ht with ⟨he,rfl⟩ | rfl | ⟨w,hw,rfl⟩
        · apply (min_le_right _ _).trans
          rw [hν]
          apply le_of_eq
          apply Finset.sum_eq_zero
          intro u _
          have hE : K ∩ (Q.child u).region = ∅ :=
            subset_empty_iff.mp ((inter_subset_inter (Subset.refl K) (Q.sub u)).trans he.subset)
          apply nonpos_iff_eq_zero.mp
          apply (hμ u).2.2.1.2
          change Cut K s j (Q.child u) 0
          cases j <;> simp [Cut,hE]
        · exact min_le_left _ _
        · apply (min_le_right _ _).trans
          rw [hν]
          exact Finset.sum_le_sum fun u _ => (hμ u).2.2.1.2 (hw u)
    · rw [Fits]
      refine ⟨(measure_mono (subset_univ _)).trans (mass.le.trans (min_le_left _ _)), ?_⟩
      intro u
      apply fits_mono _ _ (hμ u).2.2.2.1
      intro A hA
      apply (mono A).trans
      rw [hν, Finset.sum_eq_single u]
      · intro v _ hv
        apply measure_mono_null _ (hF v).2.2
        exact fun x hx hfx => hv (Q.unique ((hF v).2.1 hfx).2 (hA hx))
      · simp
    · unfold m
      rcases min_choice (Q.capacity s) (ν univ) with e | e
      · rw [e]
        exact cube_bound hs Q
      rw [e, hν, Finset.mul_sum]
      have hc : K ∩ Q.region ⊆ ⋃ u, K ∩ (Q.child u).region := by
        rintro x ⟨hx,hy⟩
        obtain ⟨u,hu⟩ := mem_iUnion.mp (Q.cover hy)
        exact mem_iUnion.mpr ⟨u,hx,hu⟩
      apply (measure_mono hc).trans
      apply (measure_iUnion_le _).trans
      rw [tsum_fintype]
      exact Finset.sum_le_sum fun u _ => (hμ u).2.2.2.2

theorem flow (n : ℕ) (s : ℝ) (hs : 0 < s) (hsn : s ≤ n) (K : Set (E n))
    (_hK : IsCompact K) (h : 0 < H s K) (Q : Cube n) (hq : K ⊆ Q.region) :
    0 < HContent s ∞ K ∧ ∀ j : ℕ, ∃ μ : Measure (E n),
      (∃ F : Set (E n), F.Finite ∧ F ⊆ K ∧ μ Fᶜ = 0) ∧
      0 < μ univ ∧ μ univ ≤ Q.capacity s ∧
      (n : ℝ≥0∞) ^ (-s / 2) * (HContent s ∞ K / c s) ≤ μ univ ∧
      IsLeast {t | Cut K s j Q t} (μ univ) ∧ Fits μ s j Q := by
  have hc : c s ≠ 0 := by
    intro he
    simp [H, he] at h
  have hr := raw_pos hs h
  rw [content_eq]
  refine ⟨ENNReal.mul_pos hc hr.ne', fun j => ?_⟩
  obtain ⟨μ, ⟨F,hf,hsub,hzero⟩, hcap, hmin, hfit, hb⟩ :=
    construct (K := K) hs j Q
  rw [inter_eq_self_of_subset_left hq] at hb
  refine ⟨μ, ⟨F,hf,hsub.trans inter_subset_left,hzero⟩, ?_, hcap, ?_, hmin,hfit⟩
  · by_contra! he
    rw [nonpos_iff_eq_zero.mp he, mul_zero] at hb
    exact hr.not_ge hb
  · have hn : (n : ℝ≥0∞) ≠ 0 := by
      have hn' : 0 < n := by exact_mod_cast hs.trans_le hsn
      positivity
    have hd : c s * raw s n K / c s ≤ raw s n K :=
      ENNReal.div_le_of_le_mul (le_of_eq (mul_comm _ _))
    apply (mul_le_mul_right (hd.trans hb) _).trans
    rw [← mul_assoc, ← ENNReal.rpow_add _ _ hn (by finiteness),
      show -s / 2 + s / 2 = 0 by ring, ENNReal.rpow_zero, one_mul]

end A056.Dyadic
