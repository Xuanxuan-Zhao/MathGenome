import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.D01_ADAPTIVE_INTERFACE
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.MixedCubes
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN13.FlatGraph
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Average
open MeasureTheory
open scoped Classical NNReal ENNReal
namespace JointExpansions.AN13.Grid
variable {d : ℕ} {K : Type} [RCLike K]

theorem uniformObstruction : Expected.uniformObstruction := by
  refine ⟨@Flat.lower, ?_⟩
  intro d i J p hp K _ g hg
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Fin.pos i))
  have hp' : p ≠ 0 := by linarith
  rw [(gridPartition d J).1, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    Nat.cast_mul, show (J:ℝ) * d * (-1 / (p * d)) = -(J:ℝ)/p by field_simp]
  exact Flat.lower i J p hp g hg

private theorem cellError (t : Tree d) (q : Cube d) (hq : q ∈ leaves t)
    (f : Point d → ℝ) (g : Point d → K) (A B : K)
    (hb : ∀ x, (f x = 0 ∧ g x = A) ∨ (f x = 1 ∧ g x = A+B))
    (hg : AEStronglyMeasurable g (domainMeasure d)) :
    ∀ᵐ x ∂volume.restrict (box q),
      ‖(g - leafAverages t g) x‖ ≤ if Mixed f q then ‖B‖ else 0 := by
  have hv : 0 < volume (box q) ∧ volume (box q) < ∞ := by
    rw [(boxGeometry q).2.1]
    exact ⟨ENNReal.ofReal_pos.mpr (by positivity), ENNReal.ofReal_lt_top⟩
  have hi : IntegrableOn g (box q) := by
    apply Integrable.mono' (integrableOn_const (C := ‖A‖ + ‖B‖) hv.2.ne)
      (hg.mono_measure (Measure.restrict_mono_set _ (box_subset_omega q)))
    filter_upwards with x
    rcases hb x with h|h
    · rw [h.2]; exact le_add_of_nonneg_right (norm_nonneg _)
    · rw [h.2]; exact norm_add_le _ _
  have hm := (boxGeometry q).1
  have pure : ¬ Mixed f q → ∃ c, ∀ᵐ x ∂volume.restrict (box q), g x = c := by
    intro h
    unfold Mixed at h
    simp only [not_and_or, not_lt, nonpos_iff_eq_zero] at h
    rcases h with h|h
    · refine ⟨A+B, (ae_restrict_iff' hm).mpr (ae_iff.mpr (measure_mono_null ?_ h))⟩
      intro x hx
      simp only [Set.mem_ofPred_eq, not_forall, exists_prop] at hx
      exact ⟨hx.1, ((hb x).resolve_right (fun e => hx.2 e.2)).1⟩
    · refine ⟨A, (ae_restrict_iff' hm).mpr (ae_iff.mpr (measure_mono_null ?_ h))⟩
      intro x hx
      simp only [Set.mem_ofPred_eq, not_forall, exists_prop] at hx
      exact ⟨hx.1, ((hb x).resolve_left (fun e => hx.2 e.2)).1⟩
  have hav (x : Point d) (hx : x ∈ box q) : leafAverages t g x = ⨍ y in box q, g y := by
    unfold leafAverages cellAverages
    rw [Finset.sum_eq_single_of_mem q hq, Set.indicator_of_mem hx, setAverage_eq]
    · rfl
    intro r hr hne
    exact Set.indicator_of_notMem (fun hrx => Set.disjoint_left.mp ((leafPartition t).2.1 hr hq hne) hrx hx) _
  split_ifs with h
  · filter_upwards [ae_restrict_mem hm] with x hx
    rw [Pi.sub_apply, hav x hx]
    have e := average_sub (integrableOn_const (C := g x) hv.2.ne) hi
    rw [setAverage_const hv.1.ne' hv.2.ne] at e
    rw [← e, setAverage_eq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hp : 0 < volume.real (box q) := ENNReal.toReal_pos hv.1.ne' hv.2.ne
    rw [inv_mul_le_iff₀ hp, mul_comm]
    apply norm_setIntegral_le_of_norm_le_const hv.2
    intro y _
    simp only [Pi.sub_apply]
    rcases hb x with a|a <;> rcases hb y with b|b <;> simp [a.2,b.2]
  · obtain ⟨c,hc⟩ := pure h
    filter_upwards [ae_restrict_mem hm,hc] with x hx ex
    rw [Pi.sub_apply, hav x hx, average_congr (show g =ᵐ[volume.restrict (box q)] fun _ => c from hc),
      setAverage_const hv.1.ne' hv.2.ne, ex, sub_self, norm_zero]

private theorem treeError (t : Tree d) (f : Point d → ℝ) (g : Point d → K) (A B : K)
    (hb : ∀ x, (f x = 0 ∧ g x = A) ∨ (f x = 1 ∧ g x = A+B))
    (hg : AEStronglyMeasurable g (domainMeasure d))
    (p : ℝ) (hp : 1 ≤ p) (V : ℝ)
    (hv : (∑ q ∈ (leaves t).filter (Mixed f), volume.real (box q)) ≤ V) :
    eLpNorm (g - leafAverages t g) (ENNReal.ofReal p) (domainMeasure d) ≤
      ENNReal.ofReal (‖B‖ * V^(1/p)) := by
  have hp0 : 0 < p := by linarith
  have hv0 : 0 ≤ V := le_trans (Finset.sum_nonneg fun _ _ => measureReal_nonneg) hv
  have ha : AEStronglyMeasurable (leafAverages t g) (domainMeasure d) := by
    unfold leafAverages cellAverages
    exact Finset.aestronglyMeasurable_fun_sum _ fun q _ =>
      aestronglyMeasurable_const.indicator (boxGeometry q).1
  have e : omega d = ⋃ q ∈ leaves t, box q := by
    ext x
    simp only [Set.mem_iUnion, (leafPartition t).1, exists_prop]
  have hr : 0 ≤ 1/p := by positivity
  have er : ENNReal.ofReal (‖B‖ * V^(1/p)) =
      (ENNReal.ofReal ‖B‖ ^ p * ENNReal.ofReal V) ^ (1/p : ℝ) := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ hr, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
      ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hv0 hr, ENNReal.ofReal_mul (norm_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
    ENNReal.ofReal_ne_top (hg.sub ha), ENNReal.toReal_ofReal hp0.le, er]
  apply ENNReal.rpow_le_rpow _ hr
  refine le_trans ?_ (mul_le_mul_right (ENNReal.ofReal_le_ofReal hv) _)
  unfold domainMeasure
  rw [e, lintegral_biUnion_finset (leafPartition t).2.1 (fun q _ => (boxGeometry q).1),
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg), Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro q hq
  have H := cellError t q hq f g A B hb hg
  refine (lintegral_mono_ae (g := fun _ => ENNReal.ofReal (if Mixed f q then ‖B‖ else 0) ^ p) ?_).trans ?_
  · filter_upwards [H] with x hx
    rw [← ofReal_norm]
    exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hp0.le
  · rw [setLIntegral_const, Measure.real, ENNReal.ofReal_toReal (by rw [(boxGeometry q).2.1]; finiteness)]
    split_ifs <;> simp [ENNReal.zero_rpow_of_pos hp0]

theorem adaptiveStep : Expected.adaptiveStep := by
  intro c _ n hn
  let J := n-1
  let f := fun x : Point 1 => if c < x 0 then (1 : ℝ) else 0
  obtain ⟨t,hs,ht⟩ := refineMixedFrom f J (root 1)
  simp only [root, Nat.zero_add] at hs ht
  have unique (q r : Cube 1) (hq : Mixed f q) (hr : Mixed f r)
      (he : q.level = r.level) : q = r := by
    let z : Point 1 := WithLp.toLp 2 fun _ => c
    have mem (u : Cube 1) (h : Mixed f u) : z ∈ box u := by
      obtain ⟨x,hx,h0⟩ := nonempty_of_measure_ne_zero h.1.ne'
      obtain ⟨y,hy,h1⟩ := nonempty_of_measure_ne_zero h.2.ne'
      simp [f] at h0 h1
      intro i
      rw [Subsingleton.elim i 0]
      exact ⟨(hx 0).1.trans h0, h1.trans (hy 0).2⟩
    have grid (u : Cube 1) : u ∈ fullGrid 1 u.level :=
      Finset.mem_image.mpr ⟨u.index, Finset.mem_univ _, rfl⟩
    by_contra h
    exact Set.disjoint_left.mp ((gridPartition 1 q.level).2.2 (grid q)
      (show r ∈ fullGrid 1 q.level by rw [he]; exact grid r) h) (mem q hq) (mem r hr)
  have hc : (splits t).card ≤ J := by
    rw [← Finset.card_range J]
    exact Finset.card_le_card_of_injOn Cube.level
      (fun q h => Finset.mem_range.mpr (hs q h).2)
      (fun q h r k e => unique q r (hs q h).1 (hs r k).1 e)
  refine ⟨t, ?_, ?_⟩
  · rw [(leafPartition t).2.2]
    dsimp [J] at hc
    omega
  intro p hp K _ A B g
  have hm : MeasurableSet {x : Point 1 | c < x 0} :=
    measurableSet_lt measurable_const (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).measurable
  have hg : AEStronglyMeasurable g (domainMeasure 1) :=
    aestronglyMeasurable_const.add (aestronglyMeasurable_const.indicator hm)
  have he : (2:ℝ)^(-(J:ℝ)/p) = (1/(2:ℝ)^J)^(1/p) := by
    rw [show -(J:ℝ)/p = -((J:ℝ)*(1/p)) by ring, Real.rpow_neg (by norm_num),
      Real.rpow_natCast_mul (by norm_num), one_div (2^J : ℝ), Real.inv_rpow (by positivity)]
  rw [he]
  apply treeError t f g A B _ hg p hp
  · let s := (leaves t).filter (Mixed f)
    have lev (q : Cube 1) (h : q ∈ s) : q.level = J := by
      obtain ⟨a,b⟩ := Finset.mem_filter.mp h
      exact (ht q a).2 b
    have card : s.card ≤ 1 := Finset.card_le_one.mpr fun q h r k =>
      unique q r (Finset.mem_filter.mp h).2 (Finset.mem_filter.mp k).2
        ((lev q h).trans (lev r k).symm)
    calc
      _ = ∑ _q ∈ s, (1:ℝ)/2^J := by
        apply Finset.sum_congr rfl
        intro q h
        rw [Measure.real, (boxGeometry q).2.1, lev q h, mul_one, ENNReal.toReal_ofReal (by positivity)]
      _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast card)
  · intro x
    simp only [f,g]
    split <;> simp

private theorem graphMeasurable {m : ℕ} {φ : Point m → ℝ} {L : ℝ≥0}
    (hl : LipschitzOnWith L φ (omega m)) :
    AEStronglyMeasurable (graphStep φ) (domainMeasure (m+1)) := by
  have h : Continuous (horizontal (m := m)) := by
    unfold horizontal
    fun_prop
  have hm : Set.MapsTo horizontal (omega (m+1)) (omega m) :=
    fun _ hx i => hx i.castSucc
  have hc : ContinuousOn (fun x : Point (m+1) => x (Fin.last m) - φ (horizontal x))
      (omega (m+1)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin (m+1) => ℝ) (Fin.last m)).continuousOn.sub
      (hl.continuousOn.comp h.continuousOn hm)
  obtain ⟨u,hu,he⟩ := continuousOn_iff'.mp hc (Set.Ioi 0) isOpen_Ioi
  have ho : MeasurableSet (omega (m+1)) := by
    have e : omega (m+1) = box (root (m+1)) := by ext; simp [omega,box,root]
    rw [e]
    exact (boxGeometry _).1
  apply (aestronglyMeasurable_const (b := (1 : ℝ)) |>.indicator hu.measurableSet).congr
  filter_upwards [ae_restrict_mem ho] with x hx
  have hx' := Set.ext_iff.mp he x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, sub_pos, hx, and_true] at hx'
  simp [graphStep, Set.indicator, hx']

private theorem budget {m D n : ℕ} (hm : 1 ≤ m) (hD : 0 < D) :
    ∃ J : ℕ, (J = 0 ∨ D * 2^(J*m) ≤ n) ∧ n ≤ D * 2^m * (2^J)^m := by
  by_cases h : D ≤ n
  · obtain ⟨J,hj,hk⟩ := exists_nat_pow_near ((Nat.le_div_iff_mul_le hD).mpr
      (show 1 * D ≤ n by simpa)) (show 1 < (2:ℕ)^m by exact one_lt_pow₀ (by decide) (by omega))
    refine ⟨J, Or.inr ?_, ?_⟩
    · rw [Nat.mul_comm, Nat.mul_comm J, pow_mul]
      exact (Nat.le_div_iff_mul_le hD).mp hj
    · have h' := (Nat.div_lt_iff_lt_mul hD).mp hk
      rw [pow_succ, ← pow_mul, Nat.mul_comm m J, pow_mul] at h'
      exact h'.le.trans (by apply le_of_eq; ring)
  · exact ⟨0, Or.inl rfl, by
      simp only [pow_zero,one_pow,mul_one]
      exact (le_of_not_ge h).trans (Nat.le_mul_of_pos_right _ (by positivity))⟩

private theorem rate {m D n J : ℕ} (hm : 1 ≤ m) (hD : 0 < D) (hn : 1 ≤ n)
    (h : n ≤ D * 2^m * (2^J)^m) (p A : ℝ) (hp : 1 ≤ p) (ha : 0 ≤ A) :
    (A / 2^J)^(1/p) ≤ A^(1/p) * ((D:ℝ) * 2^m)^(1/(p*m)) * (n:ℝ)^(-1/(p*m)) := by
  have hp0 : 0 < p := by linarith
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  have hr : (n:ℝ)^(1/(p*m)) ≤ ((D:ℝ) * 2^m)^(1/(p*m)) * ((2:ℝ)^J)^(1/p) := by
    have h' : (n:ℝ) ≤ D * (2:ℝ)^m * ((2:ℝ)^J)^m := by exact_mod_cast h
    have h'' := Real.rpow_le_rpow (Nat.cast_nonneg _) h' (show 0 ≤ 1/(p*m) by positivity)
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
      show (m:ℝ) * (1/(p*m)) = 1/p by field_simp] at h''
    exact h''
  rw [Real.div_rpow ha (by positivity), neg_div, Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

theorem adaptiveGraph : Expected.adaptiveGraph := by
  intro m hm p hp L
  let A := columnBound m L
  let D := 1 + (2^(m+1)-1) * A
  have hD : 0 < D := by unfold D; omega
  have ha : 0 < A := by unfold A columnBound; omega
  refine ⟨(A:ℝ)^(1/p) * ((D:ℝ)*2^m)^(1/(p*m)), by positivity, ?_⟩
  intro φ hφ hl n hn
  obtain ⟨J,hj,hk⟩ := budget (n := n) hm hD
  obtain ⟨t,hs,_,ht,hv⟩ := mixedRefinement hm φ L hφ hl J
  refine ⟨t, ?_, ?_⟩
  · rcases hj with rfl|hj
    · have e : splits t = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q h =>
        (Nat.not_lt_zero _) (hs q h).2
      simpa [(leafPartition t).2.2,e] using hn
    exact ht.trans hj
  · have hb : ∀ x, (graphStep φ x = 0 ∧ graphStep φ x = 0) ∨
        (graphStep φ x = 1 ∧ graphStep φ x = 0+1) := by
      intro x
      unfold graphStep
      split <;> simp
    refine (treeError t _ _ 0 1 hb (graphMeasurable hl) p hp _ hv).trans ?_
    rw [norm_one,one_mul]
    exact ENNReal.ofReal_le_ofReal (rate hm hD hn hk p A hp (by positivity))

/-- Any faster power fails at arbitrarily fine uniform levels, even for the same flat graph. -/
theorem noFasterUniformRate (i : Fin d) (p : ℝ) (hp : 1 ≤ p)
    (s C : ℝ) (hs : 1/(p*d) < s) (hC : 0 < C) (N : ℕ) :
    ∃ J ≥ N, ∀ (g : Point d → K),
      (∀ q ∈ fullGrid d J, ∃ c, ∀ᵐ x ∂volume.restrict (box q), g x = c) →
      ENNReal.ofReal (C * ((fullGrid d J).card : ℝ)^(-s)) <
        eLpNorm (fun x => (if 1/3 < x i then (1 : K) else 0) - g x)
          (ENNReal.ofReal p) (domainMeasure d) := by
  let a := (1/2 : ℝ) * (3 : ℝ)^(-1/p)
  let b := ((2:ℝ)^d)^(1/(p*d)-s)
  have hb : b < 1 := Real.rpow_lt_one_of_one_lt_of_neg
    (one_lt_pow₀ (by norm_num) (Fin.pos i).ne') (sub_neg.mpr hs)
  have hb0 : 0 < b := by unfold b; positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (show 0 < a/C by unfold a; positivity) hb
  let J := k + N
  have hj : b^J < a/C := lt_of_le_of_lt
    (pow_le_pow_of_le_one hb0.le hb.le (show k ≤ J by unfold J; omega)) hk
  refine ⟨J, Nat.le_add_left _ _, ?_⟩
  intro g hg
  refine lt_of_lt_of_le ?_ (uniformObstruction.2 i J p hp g hg)
  rw [(gridPartition d J).1, Nat.cast_pow, Nat.cast_ofNat, Nat.mul_comm J, pow_mul,
    ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  have he : (((2:ℝ)^d)^J)^(-s) = b^J * (((2:ℝ)^d)^J)^(-1/(p*d)) := by
    unfold b
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm (1/(p*d)-s),
      Real.rpow_natCast_mul (by positivity), ← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [he, ← mul_assoc, mul_comm C]
  exact mul_lt_mul_of_pos_right ((lt_div_iff₀ hC).mp hj) (by positivity)

end JointExpansions.AN13.Grid
