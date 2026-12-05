import MathGenome.Internal.HarmonicAnalysis01.AN06.Geometry.DyadicStopping
import MathGenome.Internal.HarmonicAnalysis01.AN06.Maximal.DyadicDifferentiation
import MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.ReverseHolder
import Batteries.Tactic.OpenPrivate

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AN06.Weighted

open AN06.Geometry Specs.AN06.Geometry

noncomputable section

open private cube_volume_ne_zero cube_volume_ne_top weight_cube_ne_zero weight_cube_ne_top
  from MathGenome.Internal.HarmonicAnalysis01.AN06.Weighted.SubsetsDoublingDuality

variable {d : ℕ} {p : ℝ} {w : Point d → ℝ}

private theorem dyadicBox_subset_cubeSet (Q : Cube d) : dyadicBox Q ⊆ cubeSet Q := by
  intro x hx i
  have hi := (mem_dyadicBox Q x).mp hx i
  change Q.1 i - (Q.2 : ℝ) / 2 ≤ x i ∧
    x i < Q.1 i - (Q.2 : ℝ) / 2 + (Q.2 : ℝ) at hi
  exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩

private theorem weightMeasure_dyadicBox (hw : IsWeight w) (Q : Cube d) :
    weightMeasure w (dyadicBox Q) = weightMeasure w (cubeSet Q) := by
  apply measure_congr
  rw [hw.ae_weightMeasure_eq]
  exact dyadicBox_ae_eq Q

private theorem volume_dyadicBox_eq (Q : Cube d) :
    volume (dyadicBox Q) = volume (cubeSet Q) :=
  measure_congr (dyadicBox_ae_eq Q)

private theorem lintegral_enorm_dyadicBox (hw : IsWeight w) (Q : Cube d) :
    (∫⁻ x in dyadicBox Q, ‖w x‖ₑ) = weightMeasure w (dyadicBox Q) := by
  rw [lintegral_enorm_of_ae_nonneg (ae_restrict_of_ae (hw.2.2.mono fun _ hx => hx.le)),
    weightMeasure_apply]

private theorem dyadicAbsAverage_eq_weightAverage (hw : IsWeight w) (Q : Cube d) :
    dyadicAbsAverage w Q = weightAverage w Q := by
  change (∫⁻ x in dyadicBox Q, ‖w x‖ₑ) / volume (dyadicBox Q) = _
  rw [lintegral_enorm_dyadicBox hw, weightMeasure_dyadicBox hw, volume_dyadicBox_eq,
    weightAverage_eq_measure_div]

private theorem lintegral_enorm_dyadicBox_eq_mul (hw : IsWeight w) (Q : Cube d) :
    (∫⁻ x in dyadicBox Q, ‖w x‖ₑ) = dyadicAbsAverage w Q * volume (dyadicBox Q) := by
  rw [lintegral_enorm_dyadicBox hw, weightMeasure_dyadicBox hw, dyadicAbsAverage_eq_weightAverage hw,
    weightAverage_eq_measure_div, volume_dyadicBox_eq,
    ENNReal.div_mul_cancel (cube_volume_ne_zero Q) (cube_volume_ne_top Q)]

private def stoppingScale (d : ℕ) : ℝ≥0 := 2 * 2 ^ d

private theorem one_lt_stoppingScale (d : ℕ) : 1 < stoppingScale d :=
  one_lt_two.trans_le (by
    simpa only [stoppingScale, mul_one] using
      mul_le_mul_right (one_le_pow₀ (by norm_num : (1 : ℝ≥0) ≤ 2)) (2 : ℝ≥0))

private def stoppingLoss (p : ℝ) (w : Point d → ℝ) : ℝ≥0∞ :=
  (apCharacteristic p w + 1)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ p

private theorem stoppingLoss_pos (hw : IsAp p w) : 0 < stoppingLoss p w := by
  unfold stoppingLoss
  exact ENNReal.mul_pos
    (ENNReal.inv_ne_zero.mpr (ENNReal.add_ne_top.mpr ⟨hw.2.2.ne, ENNReal.one_ne_top⟩))
    (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'

private theorem stoppingLoss_le_one (hw : IsAp p w) : stoppingLoss p w ≤ 1 := by
  have hK : (apCharacteristic p w + 1)⁻¹ ≤ 1 := by
    simpa only [inv_one] using ENNReal.inv_le_inv.mpr
      (show 1 ≤ apCharacteristic p w + 1 from le_add_self)
  have hpow : ((2 : ℝ≥0∞)⁻¹) ^ p ≤ 1 := by
    rw [← ENNReal.one_rpow p]
    exact ENNReal.rpow_le_rpow (by norm_num) (zero_le_one.trans hw.1)
  simpa only [stoppingLoss, one_mul] using mul_le_mul' hK hpow

private theorem stoppingContraction_lt_one (hw : IsAp p w) : 1 - stoppingLoss p w < 1 := by
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (stoppingLoss_pos hw).ne'

/-- A subset of at most half the volume of a dyadic box has strictly
smaller weight, uniformly over the box. -/
private theorem weightMeasure_le_of_volume_le_half (hw : IsAp p w) (Q : Cube d)
    {E : Set (Point d)} (hE : MeasurableSet E) (hsub : E ⊆ dyadicBox Q)
    (hhalf : volume E ≤ (2 : ℝ≥0∞)⁻¹ * volume (dyadicBox Q)) :
    weightMeasure w E ≤ (1 - stoppingLoss p w) * weightMeasure w (dyadicBox Q) := by
  have hs : E ⊆ cubeSet Q := hsub.trans (dyadicBox_subset_cubeSet Q)
  let V := volume (cubeSet Q)
  let W := weightMeasure w (cubeSet Q)
  have hV : V ≠ ⊤ := cube_volume_ne_top Q
  have hW : W ≠ ⊤ := weight_cube_ne_top hw.2.1 Q
  have hVhalf : (2 : ℝ≥0∞)⁻¹ * V + (2 : ℝ≥0∞)⁻¹ * V = V := by
    rw [← add_mul, ← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hsumV : volume (cubeSet Q \ E) + volume E = V := by
    rw [measure_sdiff hs hE.nullMeasurableSet (ne_top_of_le_ne_top hV (measure_mono hs)),
      tsub_add_cancel_of_le (measure_mono hs)]
  have hcomp : (2 : ℝ≥0∞)⁻¹ * V ≤ volume (cubeSet Q \ E) := by
    apply (ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top hV (measure_mono hs))).mp
    rw [hsumV]
    rw [volume_dyadicBox_eq] at hhalf
    exact (add_le_add_right hhalf _).trans_eq hVhalf
  have hratio : (2 : ℝ≥0∞)⁻¹ ≤ volume (cubeSet Q \ E) / V :=
    (ENNReal.le_div_iff_mul_le (Or.inl (cube_volume_ne_zero Q)) (Or.inl hV)).2 hcomp
  have hloss : stoppingLoss p w * W ≤ weightMeasure w (cubeSet Q \ E) := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl (weight_cube_ne_zero hw.2.1 Q)) (Or.inl hW)).1
    refine le_trans ?_ (hw.subset_bound Q ((measurableSet_cubeSet Q).diff hE) sdiff_subset)
    exact mul_le_mul' (ENNReal.inv_le_inv.mpr le_self_add)
      (ENNReal.rpow_le_rpow hratio (zero_le_one.trans hw.1))
  rw [weightMeasure_dyadicBox hw.2.1]
  have hsumW : weightMeasure w (cubeSet Q \ E) + weightMeasure w E = W := by
    rw [measure_sdiff hs hE.nullMeasurableSet (ne_top_of_le_ne_top hW (measure_mono hs)),
      tsub_add_cancel_of_le (measure_mono hs)]
  have hsplit : (1 - stoppingLoss p w) * W + stoppingLoss p w * W = W := by
    rw [← add_mul, tsub_add_cancel_of_le (stoppingLoss_le_one hw), one_mul]
  apply (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top
    (ne_top_of_le_ne_top ENNReal.one_ne_top (stoppingLoss_le_one hw)) hW)).mp
  rw [hsplit]
  exact (add_le_add_right hloss _).trans_eq ((add_comm _ _).trans hsumW)

section Grid

variable (G : DyadicGrid d) (hG : IsDyadicGrid G)

local notation "B" => (fun q : G.Index => dyadicBox (G.cube q))

private def descendantLevelSet (q : G.Index) (w : Point d → ℝ) (t : ℝ≥0) :
    Set (Point d) :=
  {x | (t : ℝ≥0∞) < dyadicMaximalOn G (dyadicDescendants G q) w x}

include hG in
private theorem measurableSet_descendantLevelSet (q : G.Index) (t : ℝ≥0) :
    MeasurableSet (descendantLevelSet G q w t) :=
  measurableSet_lt measurable_const (measurable_dyadicMaximalOn G hG _ _)

include hG in
private theorem descendantLevelSet_subset_box (q : G.Index) (t : ℝ≥0) :
    descendantLevelSet G q w t ⊆ B q := by
  intro x hx
  obtain ⟨s, ⟨n, hn⟩, hxs, _⟩ := (lt_dyadicMaximalOn_iff G _ _ _ _).1 hx
  exact hn ▸ (dyadicAncestor_spec G hG s n).2 hxs

include hG in
private theorem volume_descendantLevelSet_le (q : G.Index) {t : ℝ≥0} (ht : 0 < t) :
    volume (descendantLevelSet G q w t) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ x in B q, ‖w x‖ₑ := by
  obtain ⟨hpart, _, hsum⟩ := dyadicMaximalOn_descendants_stopping G hG q w t ht
  exact hpart.2.2.2.ge.trans hsum

include hG in
private theorem descendantLevelSet_inter_stoppingBox
    (hw : IsAp p w) (q R : G.Index) {t : ℝ≥0}
    (hR : R ∈ dyadicStoppingCubes G (dyadicDescendants G q) w t) :
    descendantLevelSet G q w (stoppingScale d * t) ∩ B R ⊆
      descendantLevelSet G R w (stoppingScale d * t) := by
  have ht_le : (t : ℝ≥0∞) ≤ (↑(stoppingScale d * t) : ℝ≥0∞) := by
    exact_mod_cast (le_mul_of_one_le_left (by positivity : 0 ≤ t) (one_lt_stoppingScale d).le)
  have hmax := (dyadicStoppingCubes_iff_maximal G hG hw.2.1.1 _ _ _ R).mp hR
  intro x hx
  obtain ⟨s, hs, hxs, hst⟩ := (lt_dyadicMaximalOn_iff G _ _ _ _).1 hx.1
  have hlevel : G.level s ≤ G.level R := by
    by_contra! hlt
    have hi : (B R ∩ B s).Nonempty := ⟨x, hx.2, hxs⟩
    have heq := dyadicAncestor_of_inter G hG R s hlt.le hi
    have hsub := (dyadicAncestor_spec G hG R (G.level s - G.level R).toNat).2
    rw [heq] at hsub
    have hne : s ≠ R := fun he => hlt.ne (congrArg G.level he).symm
    exact (ht_le.trans_lt hst).not_ge (hmax.2.2 s hs hsub hne)
  have hsR := dyadicAncestor_of_inter G hG s R hlevel ⟨x, hxs, hx.2⟩
  exact (lt_dyadicMaximalOn_iff G _ _ _ _).2 ⟨s, ⟨_, hsR⟩, hxs, hst⟩

private theorem stoppingScale_mul_half (t : ℝ≥0) (v : ℝ≥0∞) :
    (2 : ℝ≥0∞) ^ d * t * v = ((2 : ℝ≥0∞)⁻¹ * v) * ↑(stoppingScale d * t) := by
  simp only [stoppingScale, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
  rw [mul_assoc (2 : ℝ≥0∞), mul_assoc (2 : ℝ≥0∞)⁻¹ v, mul_left_comm v 2,
    ← mul_assoc (2 : ℝ≥0∞)⁻¹ 2, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul,
    mul_comm v]

include hG in
private theorem volume_descendantLevelSet_inter_stoppingBox_le_half
    (hw : IsAp p w) (q R : G.Index) {t : ℝ≥0} (ht : 0 < t)
    (hR : R ∈ dyadicStoppingCubes G (dyadicDescendants G q) w t)
    (havgR : dyadicAbsAverage w (G.cube R) ≤ (2 : ℝ≥0∞) ^ d * t) :
    volume (descendantLevelSet G q w (stoppingScale d * t) ∩ B R) ≤
      (2 : ℝ≥0∞)⁻¹ * volume (B R) := by
  have hAt : 0 < stoppingScale d * t := mul_pos (zero_lt_one.trans (one_lt_stoppingScale d)) ht
  refine (measure_mono (descendantLevelSet_inter_stoppingBox G hG hw q R hR)).trans
    ((volume_descendantLevelSet_le G hG R hAt).trans ?_)
  rw [← ENNReal.div_eq_inv_mul]
  apply (ENNReal.div_le_iff (ENNReal.coe_pos.mpr hAt).ne' ENNReal.coe_ne_top).mpr
  calc
    (∫⁻ x in B R, ‖w x‖ₑ) = dyadicAbsAverage w (G.cube R) * volume (B R) :=
      lintegral_enorm_dyadicBox_eq_mul hw.2.1 (G.cube R)
    _ ≤ (2 : ℝ≥0∞) ^ d * ↑t * volume (B R) := mul_le_mul_left havgR _
    _ = _ := stoppingScale_mul_half t (volume (B R))

include hG in
private theorem weightMeasure_descendantLevelSet_step
    (hw : IsAp p w) (q : G.Index) {t : ℝ≥0} (ht : 0 < t)
    (havgq : dyadicAbsAverage w (G.cube q) ≤ t) :
    weightMeasure w (descendantLevelSet G q w (stoppingScale d * t)) ≤
      (1 - stoppingLoss p w) * weightMeasure w (descendantLevelSet G q w t) := by
  classical
  let S := dyadicDescendants G q
  let T := dyadicStoppingCubes G S w t
  let E := descendantLevelSet G q w (stoppingScale d * t)
  have hE : MeasurableSet E := measurableSet_descendantLevelSet G hG q _
  obtain ⟨hpart, hupper, _⟩ := dyadicMaximalOn_descendants_stopping G hG q w t ht
  obtain ⟨hcount, hdisj, hcover, _⟩ := hpart
  let : Countable T := hcount.to_subtype
  have hsub : E ⊆ descendantLevelSet G q w t := by
    intro x hx
    have h : t ≤ stoppingScale d * t :=
      le_mul_of_one_le_left (by positivity : 0 ≤ t) (one_lt_stoppingScale d).le
    exact (ENNReal.coe_le_coe.mpr h).trans_lt hx
  have hcover' : (⋃ R : T, B R.1) = descendantLevelSet G q w t := hcover
  have hEcover : (⋃ R : T, E ∩ B R.1) = E := by
    rw [← inter_iUnion, hcover', inter_eq_left.mpr hsub]
  have hsum : (∑' R : T, weightMeasure w (B R.1)) =
      weightMeasure w (descendantLevelSet G q w t) := by
    rw [← hcover', measure_iUnion (f := fun R : T => B R.1)
      (fun i j hij => hdisj i.2 j.2 (fun he => hij (Subtype.ext he)))
      (fun R => measurableSet_dyadicBox (G.cube R.1))]
  calc
    weightMeasure w E = weightMeasure w (⋃ R : T, E ∩ B R.1) :=
      congrArg (weightMeasure w) hEcover.symm
    _ ≤ ∑' R : T, weightMeasure w (E ∩ B R.1) := measure_iUnion_le _
    _ ≤ ∑' R : T, (1 - stoppingLoss p w) * weightMeasure w (B R.1) := by
      apply ENNReal.tsum_le_tsum
      intro R
      have hne : R.1 ≠ q := by
        intro h
        have hgt := R.2.2.1
        rw [h] at hgt
        exact hgt.not_ge havgq
      have hhalf := volume_descendantLevelSet_inter_stoppingBox_le_half
        G hG hw q R.1 ht R.2 (hupper R.1 R.2 hne)
      exact weightMeasure_le_of_volume_le_half hw (G.cube R.1)
        (hE.inter (measurableSet_dyadicBox (G.cube R.1))) inter_subset_right hhalf
    _ = _ := by rw [ENNReal.tsum_mul_left, hsum]


include hG in
private theorem weightMeasure_descendantLevelSet_pow (hw : IsAp p w) (q : G.Index)
    {a : ℝ≥0} (ha : 0 < a) (havg : dyadicAbsAverage w (G.cube q) ≤ a) (k : ℕ) :
    weightMeasure w (descendantLevelSet G q w (stoppingScale d ^ k * a)) ≤
      (1 - stoppingLoss p w) ^ k * weightMeasure w (B q) := by
  induction k with
  | zero =>
      simpa only [pow_zero, one_mul] using
        (measure_mono (μ := weightMeasure w) (descendantLevelSet_subset_box G hG (w := w) q a))
  | succ k ih =>
      have hAk : 1 ≤ stoppingScale d ^ k := one_le_pow₀ (one_lt_stoppingScale d).le
      have hka : a ≤ stoppingScale d ^ k * a :=
        le_mul_of_one_le_left ha.le hAk
      have hpos : 0 < stoppingScale d ^ k * a := ha.trans_le hka
      have havgk : dyadicAbsAverage w (G.cube q) ≤ (↑(stoppingScale d ^ k * a) : ℝ≥0∞) :=
        havg.trans (ENNReal.coe_le_coe.mpr hka)
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact (weightMeasure_descendantLevelSet_step G hG hw q hpos havgk).trans
        (mul_le_mul_right ih _)

include hG in
private theorem ae_ofReal_le_dyadicMaximalOn_descendants (hw : IsWeight w) (q : G.Index) :
    ∀ᵐ x ∂(weightMeasure w).restrict (B q),
      ENNReal.ofReal (w x) ≤ dyadicMaximalOn G (dyadicDescendants G q) w x := by
  let : NeZero d := ⟨hw.1.ne'⟩
  have he : ∀ᵐ x ∂weightMeasure w, AN06.Maximal.IsLebesguePoint w hw.2.1 x := by
    rw [hw.ae_weightMeasure_eq]
    exact (AN06.Maximal.ae_dyadic_differentiation w hw.2.1).mono fun _ hx => hx.1
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem (measurableSet_dyadicBox (G.cube q))]
    with x hx hxq
  obtain ⟨hconv, hancestor⟩ :=
    AN06.Maximal.dyadic_grid_differentiation_at_lebesguePoint w hw.2.1 x hx G hG
  let s (n : ℕ) := dyadicContaining G hG (G.level q - (n : ℤ)) x
  have hlim : Tendsto (fun n => dyadicAbsAverage w (G.cube (s n))) atTop
      (𝓝 (ENNReal.ofReal (w x))) := by
    simp_rw [dyadicAbsAverage_of_nonneg w hw.2.1 (hw.2.2.mono fun _ hz => hz.le)]
    exact (ENNReal.continuous_ofReal.tendsto (w x)).comp (hconv (G.level q)).2
  apply le_of_tendsto hlim
  exact Eventually.of_forall fun n => le_of_not_gt fun hn => by
    have hmem := (dyadicContaining_spec G hG (G.level q - (n : ℤ)) x).2
    have hdesc : s n ∈ dyadicDescendants G q := ⟨n, hancestor q hxq n⟩
    exact lt_irrefl _ ((lt_dyadicMaximalOn_iff G _ w x _).mpr ⟨s n, hdesc, hmem, hn⟩)

end Grid

/-- A geometric bound on level set measures controls a positive moment. -/
private theorem lintegral_rpow_le_of_geometric_tails {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (u : α → ℝ≥0∞) (E : ℕ → Set α) {A a : ℝ≥0} {ρ : ℝ≥0∞} {ε : ℝ}
    (hA : 1 < A) (ha : 0 < a) (hε : 0 < ε) (hu : ∀ x, u x ≠ ⊤)
    (hE : ∀ k, MeasurableSet (E k))
    (hcover : ∀ᵐ x ∂μ, ∀ k : ℕ, (↑(A ^ k * a) : ℝ≥0∞) < u x → x ∈ E k)
    (htail : ∀ k : ℕ, μ (E k) ≤ ρ ^ k * μ univ) :
    (∫⁻ x, u x ^ ε ∂μ) ≤
      (1 + (A : ℝ≥0∞) ^ ε * ∑' k : ℕ, ((A : ℝ≥0∞) ^ ε * ρ) ^ k) *
        (a : ℝ≥0∞) ^ ε * μ univ := by
  classical
  let t (k : ℕ) : ℝ≥0∞ := ↑(A ^ k * a)
  let F (k : ℕ) : α → ℝ≥0∞ := (E k).indicator (fun _ => t (k + 1) ^ ε)
  have hex (x : α) : ∃ k, u x ≤ t k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((u x).toNNReal / a) hA
    refine ⟨k, ?_⟩
    rw [← ENNReal.coe_toNNReal (hu x)]
    exact ENNReal.coe_le_coe.mpr ((div_lt_iff₀ ha).mp hk).le
  have hmajor : ∀ᵐ x ∂μ, u x ^ ε ≤ (a : ℝ≥0∞) ^ ε + ∑' k, F k x := by
    filter_upwards [hcover] with x hx
    let n := Nat.find (hex x)
    have hn : u x ≤ t n := Nat.find_spec (hex x)
    cases heq : n with
    | zero =>
        rw [heq] at hn
        have ha' : u x ≤ (a : ℝ≥0∞) := by simpa [t] using hn
        exact (ENNReal.rpow_le_rpow ha' hε.le).trans le_self_add
    | succ k =>
        rw [heq] at hn
        have hprev : t k < u x := lt_of_not_ge (Nat.find_min (hex x)
          (show k < n by rw [heq]; exact Nat.lt_succ_self k))
        have hxE := hx k hprev
        have hterm : t (k + 1) ^ ε ≤ ∑' j, F j x := by
          simpa only [F, indicator_of_mem hxE] using
            (ENNReal.le_tsum (f := fun j => F j x) k)
        exact (ENNReal.rpow_le_rpow hn hε.le).trans (hterm.trans le_add_self)
  have hF (k : ℕ) : Measurable (F k) := Measurable.indicator measurable_const (hE k)
  let b := (A : ℝ≥0∞) ^ ε
  let m := (a : ℝ≥0∞) ^ ε * μ univ
  have hterm (k : ℕ) : t (k + 1) ^ ε * μ (E k) ≤ (b * m) * (b * ρ) ^ k := by
    refine (mul_le_mul_right (htail k) _).trans_eq ?_
    simp only [t, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.mul_rpow_of_nonneg _ _ hε.le,
      ← ENNReal.rpow_natCast_mul, mul_comm ((k + 1 : ℕ) : ℝ) ε, ENNReal.rpow_mul_natCast]
    simp only [pow_succ', mul_pow, b, m]
    ac_rfl
  calc
    (∫⁻ x, u x ^ ε ∂μ) ≤ ∫⁻ x, (a : ℝ≥0∞) ^ ε + ∑' k, F k x ∂μ :=
      lintegral_mono_ae hmajor
    _ = m + ∑' k, t (k + 1) ^ ε * μ (E k) := by
      rw [lintegral_add_left measurable_const, lintegral_const,
        lintegral_tsum (fun k => (hF k).aemeasurable)]
      simp only [F, lintegral_indicator_const (hE _), m]
    _ ≤ m + ∑' k, (b * m) * (b * ρ) ^ k := add_le_add_right (ENNReal.tsum_le_tsum hterm) _
    _ = _ := by
      rw [ENNReal.tsum_mul_left]
      change m + (b * m) * (∑' k : ℕ, (b * ρ) ^ k) =
        (1 + b * (∑' k : ℕ, (b * ρ) ^ k)) * (a : ℝ≥0∞) ^ ε * μ univ
      rw [mul_assoc (1 + b * _), ← show m = (a : ℝ≥0∞) ^ ε * μ univ from rfl, add_mul, one_mul]
      congr 1
      ac_rfl

private theorem setLIntegral_power_eq_weighted_moment (hw : IsWeight w) (Q : Cube d)
    {ε : ℝ} (hε : 0 < ε) :
    (∫⁻ x in cubeSet Q, ENNReal.ofReal (w x ^ (1 + ε))) =
      ∫⁻ x in dyadicBox Q, (ENNReal.ofReal (w x)) ^ ε ∂weightMeasure w := by
  have hf := hw.2.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hg : AEMeasurable (fun x => (ENNReal.ofReal (w x)) ^ ε) volume :=
    ENNReal.continuous_rpow_const.measurable.comp_aemeasurable hf
  have hμ := setLIntegral_withDensity_eq_lintegral_mul₀ hf hg (measurableSet_dyadicBox Q)
  rw [← (setLIntegral_congr (f := fun x => ENNReal.ofReal (w x ^ (1 + ε))) (dyadicBox_ae_eq Q))]
  rw [weightMeasure, hμ]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hw.2.2] with x hx
  simp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_rpow_of_nonneg hx.le (by linarith : 0 ≤ 1 + ε),
    ENNReal.rpow_add_of_nonneg (x := ENNReal.ofReal (w x)) (y := 1) (z := ε) zero_le_one hε.le, ENNReal.rpow_one]

private theorem exists_pos_rpow_mul_lt_one {A : ℝ≥0} (hA : 1 < A)
    {ρ : ℝ≥0∞} (hρ : ρ < 1) :
    ∃ ε : ℝ, 0 < ε ∧ (A : ℝ≥0∞) ^ ε * ρ < 1 := by
  have hρtop : ρ ≠ ⊤ := (hρ.trans ENNReal.one_lt_top).ne
  have hρreal : ρ.toReal < 1 := by
    simpa only [ENNReal.toReal_one] using
      (ENNReal.toReal_lt_toReal hρtop ENNReal.one_ne_top).2 hρ
  let f (ε : ℝ) := (A : ℝ) ^ ε * ρ.toReal
  have hf : Continuous f :=
    (Real.continuous_const_rpow (NNReal.coe_pos.mpr (zero_lt_one.trans hA)).ne').mul
      continuous_const
  have h0 : f 0 < 1 := by simpa [f] using hρreal
  have hnear : ∀ᶠ ε in 𝓝 (0 : ℝ), f ε < 1 := (hf.tendsto 0) (Iio_mem_nhds h0)
  have hright : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hlt⟩ := (hright.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have htop : (A : ℝ≥0∞) ^ ε * ρ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hε.le ENNReal.coe_ne_top) hρtop
  refine ⟨ε, hε, (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mp ?_⟩
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal, ENNReal.toReal_one]
  exact hlt

private theorem weightAverage_rpow_le (hw : IsAp p w) (Q : Cube d)
    {ε : ℝ} (hε : 0 < ε) :
    weightAverage (fun x => w x ^ (1 + ε)) Q ≤
      (1 + (stoppingScale d : ℝ≥0∞) ^ ε *
        ∑' k : ℕ, ((stoppingScale d : ℝ≥0∞) ^ ε * (1 - stoppingLoss p w)) ^ k) *
        weightAverage w Q ^ (1 + ε) := by
  let G := topDyadicGrid Q
  have hG : IsDyadicGrid G := top_isDyadicGrid Q
  let q : G.Index := (0, fun _ => 0)
  have hq : G.cube q = Q := topDyadicGrid_root Q
  let a := (weightAverage w Q).toNNReal
  have ha : 0 < a := ENNReal.toNNReal_pos (hw.2.1.weightAverage_pos Q).ne'
    (hw.2.1.weightAverage_lt_top Q).ne
  have haeq : (a : ℝ≥0∞) = weightAverage w Q :=
    ENNReal.coe_toNNReal (hw.2.1.weightAverage_lt_top Q).ne
  have havg : dyadicAbsAverage w (G.cube q) ≤ (a : ℝ≥0∞) := by
    rw [hq, dyadicAbsAverage_eq_weightAverage hw.2.1, haeq]
  let E (k : ℕ) := descendantLevelSet G q w (stoppingScale d ^ k * a)
  let μ := (weightMeasure w).restrict (dyadicBox (G.cube q))
  have hcover : ∀ᵐ x ∂μ, ∀ k : ℕ,
      (↑(stoppingScale d ^ k * a) : ℝ≥0∞) < ENNReal.ofReal (w x) → x ∈ E k :=
    (ae_ofReal_le_dyadicMaximalOn_descendants G hG hw.2.1 q).mono fun x hx k hlt =>
      hlt.trans_le hx
  have htail (k : ℕ) : μ (E k) ≤ (1 - stoppingLoss p w) ^ k * μ univ := by
    rw [show μ univ = weightMeasure w (dyadicBox (G.cube q)) from Measure.restrict_apply_univ _]
    exact (Measure.restrict_apply_le _ _).trans
      (weightMeasure_descendantLevelSet_pow G hG hw q ha havg k)
  have hmoment := lintegral_rpow_le_of_geometric_tails μ (fun x => ENNReal.ofReal (w x)) E
    (one_lt_stoppingScale d) ha hε (fun _ => ENNReal.ofReal_ne_top)
    (fun k => measurableSet_descendantLevelSet G hG q (stoppingScale d ^ k * a)) hcover htail
  have hμ : μ = (weightMeasure w).restrict (dyadicBox Q) := by simp only [μ, hq]
  rw [hμ, Measure.restrict_apply_univ, weightMeasure_dyadicBox hw.2.1, haeq,
    ← setLIntegral_power_eq_weighted_moment hw.2.1 Q hε] at hmoment
  let D : ℝ≥0∞ := 1 + (stoppingScale d : ℝ≥0∞) ^ ε *
    ∑' k : ℕ, ((stoppingScale d : ℝ≥0∞) ^ ε * (1 - stoppingLoss p w)) ^ k
  change weightAverage (fun x => w x ^ (1 + ε)) Q ≤ D * weightAverage w Q ^ (1 + ε)
  calc
    _ ≤ (D * weightAverage w Q ^ ε * weightMeasure w (cubeSet Q)) / volume (cubeSet Q) :=
      ENNReal.div_le_div_right hmoment _
    _ = _ := by
      rw [mul_div_assoc, ← weightAverage_eq_measure_div, mul_assoc,
        ENNReal.rpow_add_of_nonneg (x := weightAverage w Q) (y := 1) (z := ε) zero_le_one hε.le,
        ENNReal.rpow_one, mul_comm (weightAverage w Q) (weightAverage w Q ^ ε)]

/-- Reverse Hölder self-improvement for every Muckenhoupt class, including
the endpoint class (A_1). -/
theorem IsAp.reverseHolder (hw : IsAp p w) :
    ∃ (r : ℝ) (C : ℝ≥0), 1 < r ∧
      ∀ Q : Cube d, (weightAverage (fun x => w x ^ r) Q) ^ (1 / r) ≤
        (C : ℝ≥0∞) * weightAverage w Q := by
  let A := stoppingScale d
  let ρ := 1 - stoppingLoss p w
  obtain ⟨ε, hε, hrate⟩ :=
    exists_pos_rpow_mul_lt_one (one_lt_stoppingScale d) (stoppingContraction_lt_one hw)
  let r : ℝ := 1 + ε
  have hr : 1 < r := lt_add_of_pos_right _ hε
  have hr' : 0 < r := zero_lt_one.trans hr
  let D : ℝ≥0∞ := 1 + (A : ℝ≥0∞) ^ ε * ∑' k : ℕ, ((A : ℝ≥0∞) ^ ε * ρ) ^ k
  have hD : D ≠ ⊤ := ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg hε.le ENNReal.coe_ne_top)
      (tsum_geometric_lt_top.mpr hrate).ne⟩
  let C : ℝ≥0∞ := D ^ (1 / r)
  have hC : C ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.mpr hr'.le) hD
  refine ⟨r, C.toNNReal, hr, fun Q => ?_⟩
  have h := ENNReal.rpow_le_rpow (weightAverage_rpow_le hw Q hε) (one_div_nonneg.mpr hr'.le)
  change (weightAverage (fun x => w x ^ r) Q) ^ (1 / r) ≤
    (D * weightAverage w Q ^ r) ^ (1 / r) at h
  rw [ENNReal.coe_toNNReal hC]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hr'.le)] at h
  have hroot : (weightAverage w Q ^ r) ^ (1 / r) = weightAverage w Q := by
    rw [one_div, ENNReal.rpow_rpow_inv hr'.ne']
  rw [hroot] at h
  exact h

end

end AN06.Weighted
