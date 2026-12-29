import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.FlatGraph
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.GridFacts

open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Grid.Flat
variable {d : ℕ}

private theorem rect (s : Fin d → Set ℝ) (hs : ∀ j, MeasurableSet (s j)) :
    volume {x : Point d | ∀ j, x j ∈ s j} = ∏ j, volume (s j) := by
  have h := (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi hs).nullMeasurableSet
  rw [volume_pi, Measure.pi_pi] at h
  simpa [Set.preimage, Set.mem_pi] using h

private theorem slice (i : Fin d) (s : Fin d → Set ℝ) (hs : ∀ j, MeasurableSet (s j))
    (t : Set ℝ) (ht : MeasurableSet t) (sub : t ⊆ s i) :
    volume {x : Point d | (∀ j, x j ∈ s j) ∧ x i ∈ t} =
      volume t * ∏ j ∈ Finset.univ.erase i, volume (s j) := by
  let u := Function.update s i t
  have hu : ∀ j, MeasurableSet (u j) := by
    intro j
    by_cases e : j = i
    · subst j; simpa [u] using ht
    · simpa [u, e] using hs j
  have eq : {x : Point d | (∀ j, x j ∈ s j) ∧ x i ∈ t} =
      {x : Point d | ∀ j, x j ∈ u j} := by
    ext x
    constructor
    · rintro ⟨a,b⟩ j
      by_cases e : j = i
      · subst j; simpa [u] using b
      · simpa [u,e] using a j
    · intro a
      have b : x i ∈ t := by simpa [u] using a i
      refine ⟨fun j => ?_, b⟩
      by_cases e : j = i
      · subst j; exact sub b
      · simpa [u,e] using a j
  rw [eq, rect u hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [u]
  · exact Finset.prod_congr rfl fun j hj => by simp [u, (Finset.mem_erase.mp hj).1]

private theorem rem3 (J : ℕ) : 2^J % 3 = 1 ∨ 2^J % 3 = 2 := by
  induction J with
  | zero => decide
  | succ J ih => rw [pow_succ, Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> decide

private theorem cutIndex (i : Fin d) (q : Cube d) :
    cut i q ↔ (q.index i).val = 2^q.level / 3 := by
  simp only [cut, Set.mem_Ico, div_le_iff₀ (by positivity : 0 < (2:ℝ)^q.level),
    lt_div_iff₀ (by positivity : 0 < (2:ℝ)^q.level)]
  have h : ((2^q.level / 3 : ℕ) : ℝ) ≤ 1/3 * 2^q.level ∧
      (1:ℝ)/3 * 2^q.level < ((2^q.level / 3 : ℕ) : ℝ) + 1 := by
    have a : 3 * ((2^q.level / 3 : ℕ) : ℝ) ≤ 2^q.level := by
      exact_mod_cast Nat.mul_div_le (2^q.level) 3
    have b : (2:ℝ)^q.level < 3 * (((2^q.level / 3 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (show 2^q.level < 3 * (2^q.level / 3 + 1) by omega)
    constructor <;> linarith
  rw [← Nat.floor_eq_iff (by positivity), (Nat.floor_eq_iff (by positivity)).mpr h, eq_comm]

theorem sides (i : Fin d) (q : Cube d) (hc : cut i q) :
    volume (box q) / 3 ≤ volume {x ∈ box q | x i < 1/3} ∧
    volume (box q) / 3 ≤ volume {x ∈ box q | 1/3 < x i} := by
  let N := (2 : ℝ)^q.level
  let k : ℝ := (q.index i).val
  let a := k/N
  let b := (k+1)/N
  have hn : 0 < N := by unfold N; positivity
  have h : 3*k + 1 ≤ N ∧ N ≤ 3*k + 2 := by
    unfold k N
    rw [(cutIndex i q).mp hc]
    have := rem3 q.level
    exact_mod_cast (show 3*(2^q.level/3)+1 ≤ 2^q.level ∧
      2^q.level ≤ 3*(2^q.level/3)+2 by omega)
  have ha : (b-a)/3 ≤ 1/3-a := by unfold a b; field_simp; linarith
  have hb : (b-a)/3 ≤ b-1/3 := by unfold a b; field_simp; linarith
  have hab : a < b := div_lt_div_of_pos_right (by linarith) hn
  let s := fun j => Set.Ico ((q.index j).val / N) (((q.index j).val + 1 : ℝ) / N)
  have hs : ∀ j, MeasurableSet (s j) := fun _ => measurableSet_Ico
  have aux (t : Set ℝ) (ht : MeasurableSet t) (sub : t ⊆ Set.Ico a b)
      (hv : ENNReal.ofReal ((b-a)/3) ≤ volume t) :
      volume (box q) / 3 ≤ volume {x ∈ box q | x i ∈ t} := by
    change volume {x : Point d | ∀ j, x j ∈ s j} / 3 ≤
      volume {x : Point d | (∀ j, x j ∈ s j) ∧ x i ∈ t}
    rw [rect s hs, slice i s hs t ht sub, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      mul_comm, mul_div_assoc, mul_comm]
    gcongr
    change volume (Set.Ico a b) / 3 ≤ volume t
    rw [Real.volume_Ico]
    simpa [ENNReal.ofReal_div_of_pos] using hv
  constructor
  · refine (aux (Set.Ioo a (1/3)) measurableSet_Ioo
      (fun x hx => ⟨hx.1.le, by linarith [hx.2]⟩)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal ha)).trans ?_
    exact measure_mono fun x hx => ⟨hx.1, hx.2.2⟩
  · refine (aux (Set.Ioo (1/3) b) measurableSet_Ioo
      (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
      (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_le_ofReal hb)).trans ?_
    exact measure_mono fun x hx => ⟨hx.1, hx.2.1⟩

theorem layerVolume (i : Fin d) (J : ℕ) :
    volume (layer i J) = ENNReal.ofReal (1 / (2 : ℝ)^J) := by
  classical
  let k : ℕ := 2^J / 3
  let N := (2:ℝ)^J
  let t := Set.Ico ((k:ℝ)/N) ((k+1:ℝ)/N)
  have hn : 0 < N := by unfold N; positivity
  have ht : t ⊆ Set.Ico (0:ℝ) 1 := by
    have hk : (k:ℝ)+1 ≤ N := by
      unfold k N
      have : 0 < (2:ℕ)^J := by positivity
      exact_mod_cast (show 2^J/3+1 ≤ 2^J by omega)
    intro x hx
    exact ⟨le_trans (by positivity) hx.1, hx.2.trans_le ((div_le_one hn).mpr hk)⟩
  have eq : layer i J = {x ∈ omega d | x i ∈ t} := by
    ext x
    simp only [layer, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, ⟨hq,hc⟩, hx⟩
      refine ⟨box_subset_omega q hx, ?_⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
      have a := hx i
      rw [(cutIndex i _).mp hc] at a
      exact a
    · rintro ⟨hx,htx⟩
      obtain ⟨q,hq,hxq⟩ := ((gridPartition d J).2.1 x).mp hx
      refine ⟨q, ⟨hq,(cutIndex i q).mpr ?_⟩, hxq⟩
      obtain ⟨l,_,rfl⟩ := Finset.mem_image.mp hq
      have a := hxq i
      change (l i).val = k
      change x i ∈ Set.Ico ((l i).val / N) (((l i).val+1:ℝ)/N) at a
      unfold t at htx
      simp only [Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn] at a htx
      have h0 := (Nat.cast_nonneg _).trans a.1
      exact ((Nat.floor_eq_iff h0).mpr a).symm.trans ((Nat.floor_eq_iff h0).mpr htx)
  rw [eq]
  simp only [omega, Set.mem_ofPred_eq]
  rw [slice i (fun _ => Set.Ico (0:ℝ) 1) (fun _ => measurableSet_Ico) t measurableSet_Ico ht]
  simp [t, Real.volume_Ico, add_div, N]

private theorem cellBound (i : Fin d) (q : Cube d) (hc : cut i q)
    (p : ℝ) (hp : 0 < p) {K : Type} [RCLike K] (g : Point d → K)
    (c : K) (hg : ∀ᵐ x ∂volume.restrict (box q), g x = c) :
    ENNReal.ofReal (1/2) ^ p * ENNReal.ofReal (1/3) * volume (box q) ≤
      ∫⁻ x in box q, ‖(if 1/3 < x i then (1 : K) else 0) - g x‖ₑ ^ p := by
  have aux (s : Set (Point d)) (hs : MeasurableSet s) (sub : s ⊆ box q)
      (hv : volume (box q) / 3 ≤ volume s)
      (he : ∀ x ∈ s, 1/2 ≤ ‖(if 1/3 < x i then (1 : K) else 0) - c‖) :
      ENNReal.ofReal (1/2) ^ p * ENNReal.ofReal (1/3) * volume (box q) ≤
      ∫⁻ x in box q, ‖(if 1/3 < x i then (1 : K) else 0) - g x‖ₑ ^ p := by
    refine le_trans ?_ (lintegral_mono_set sub)
    calc
      _ ≤ ENNReal.ofReal (1/2) ^ p * volume s := by
        rw [mul_assoc]
        gcongr
        simpa [ENNReal.ofReal_div_of_pos, div_eq_mul_inv, mul_comm] using hv
      _ = ∫⁻ _x in s, ENNReal.ofReal (1/2) ^ p := (setLIntegral_const _ _).symm
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae_restrict_of_subset sub hg] with x hx e
        rw [e, ← ofReal_norm]
        exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (he x hx)) hp.le
  have hm : Measurable (fun x : Point d => x i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  by_cases h : 1/2 ≤ ‖c‖
  · apply aux _ ((boxGeometry q).1.inter (measurableSet_lt hm (measurable_const (a := (1/3:ℝ)))))
      Set.inter_subset_left (sides i q hc).1
    intro x hx
    have a : x i < 1/3 := hx.2
    rw [ite_eq_right (not_lt.mpr a.le), zero_sub, norm_neg]; exact h
  · have a := norm_add_le (1-c) c
    rw [sub_add_cancel, norm_one] at a
    have b : 1/2 ≤ ‖1-c‖ := by linarith
    apply aux _ ((boxGeometry q).1.inter (measurableSet_lt (measurable_const (a := (1/3:ℝ))) hm))
      Set.inter_subset_left (sides i q hc).2
    intro x hx
    have e : 1/3 < x i := hx.2
    rw [ite_eq_left e]; exact b

private theorem rootIdentity (J : ℕ) (p : ℝ) (hp : 0 < p) :
    ENNReal.ofReal ((1/2 : ℝ) * (3 : ℝ)^(-1/p) * (2 : ℝ)^(-(J : ℝ)/p)) =
    (ENNReal.ofReal (1/2) ^ p * ENNReal.ofReal (1/3) *
      ENNReal.ofReal (1 / (2:ℝ)^J)) ^ (1/p : ℝ) := by
  have h : 0 ≤ 1/p := by positivity
  rw [ENNReal.mul_rpow_of_nonneg _ _ h, ENNReal.mul_rpow_of_nonneg _ _ h,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) h,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
  have e : -(J:ℝ)/p = -((J:ℝ)*(1/p)) := by ring
  rw [neg_div, Real.rpow_neg_eq_inv_rpow, e, Real.rpow_neg (by positivity),
    Real.rpow_mul (by positivity), Real.rpow_natCast, ← Real.inv_rpow (by positivity)]
  simp only [one_div]

theorem lower {d : ℕ} (i : Fin d) (J : ℕ) (p : ℝ) (hp : 1 ≤ p)
    {K : Type} [RCLike K] (g : Point d → K)
    (hg : ∀ q ∈ fullGrid d J, ∃ c, ∀ᵐ x ∂volume.restrict (box q), g x = c) :
    ENNReal.ofReal ((1/2 : ℝ) * (3 : ℝ)^(-1/p) * (2 : ℝ)^(-(J : ℝ)/p)) ≤
      eLpNorm (fun x => (if 1/3 < x i then (1 : K) else 0) - g x)
        (ENNReal.ofReal p) (domainMeasure d) := by
  classical
  have hp0 : 0 < p := by linarith
  let f := fun x : Point d => (if 1/3 < x i then (1 : K) else 0) - g x
  by_cases hf : AEStronglyMeasurable f (domainMeasure d)
  · rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
        ENNReal.ofReal_ne_top hf, ENNReal.toReal_ofReal hp0.le, rootIdentity J p hp0,
        ← layerVolume i J]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    have sub : layer i J ⊆ omega d := by
      intro x hx
      obtain ⟨q,_,hxq⟩ := Set.mem_iUnion₂.mp hx
      exact box_subset_omega q hxq
    unfold domainMeasure
    refine le_trans ?_ (lintegral_mono_set sub)
    let s := (fullGrid d J).filter (cut i)
    have eq : layer i J = ⋃ q ∈ s, box q := by
      ext x
      simp [layer,s]
    have hd : (s : Set (Cube d)).PairwiseDisjoint box :=
      Set.Pairwise.mono (fun _ h => (Finset.mem_filter.mp h).1) (gridPartition d J).2.2
    have hm : ∀ q ∈ s, MeasurableSet (box q) := fun q _ => (boxGeometry q).1
    rw [eq, measure_biUnion_finset hd hm, lintegral_biUnion_finset hd hm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro q hq
    obtain ⟨hq',hc⟩ := Finset.mem_filter.mp hq
    obtain ⟨c,hc'⟩ := hg q hq'
    exact cellBound i q hc p hp0 g c hc'
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top

end JointExpansions.AN13.Grid.Flat
