import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Histories.HiGrowthLate
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiGrowthEarly
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiPacking
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.EnThick
import Mathlib.Data.Finset.Sort

noncomputable section

namespace YeChenII

open Set Filter
open HiGrowthLateSpec (historyLateExceptionalScale_type historyLateExceptionalCount_type)
open scoped ENNReal

open private sphericalDist_nonneg sphericalDist_comm from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.SphereMetric
open private boundary_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Geometry.Thickness
open private thick_compl_nonempty from MathGenome.Internal.RationalMapsRigidity.YeChenII.Histories.HiRatios

abbrev IsLateExceptionalHistoryStep : HiGrowthLateSpec.IsLateExceptionalHistoryStep_type :=
  @HiGrowthLateSpec.IsLateExceptionalHistoryStep

theorem historyLateExceptionalScale : historyLateExceptionalScale_type := by
  intro d f F hF η ε D hη hε hD
  obtain ⟨b, hb, hcompare⟩ := thick_radiusComparable hF D hD
  obtain ⟨l, hl, hlog⟩ := thick_logDistance hF
  obtain ⟨_, H, _, hH, hthick⟩ := hF.2
  let M := H * Real.exp (D / l)
  have hM : 0 < M := mul_pos hH (Real.exp_pos _)
  refine ⟨ε / M, b, M * b, div_pos hε hM, hb, mul_pos hM hb, ?_⟩
  intro N U h hU m s hc i c hce hlate
  let V := U i.succ.val
  let x := h.mark i.succ
  let y := c.val
  have hV : V ∈ F := hU (mem_range_self _)
  have hx : x ∈ V := h.mem_level i.succ
  obtain ⟨hy, hd⟩ := hce
  have hcomponent : y ∈ connectedComponentIn V x := by
    by_contra hn
    have htop : CoverdefsSpec.hyperbolicDistance V x y = ⊤ := by
      simp [CoverdefsSpec.hyperbolicDistance, CoverdefsSpec.chartLengthDistance, hn]
    rw [htop] at hd
    exact (not_le_of_gt ENNReal.ofReal_lt_top) hd
  have hδx := boundary_pos (hthick V hV).1 (thick_compl_nonempty hF hV) hx
  have hδy := boundary_pos (hthick V hV).1 (thick_compl_nonempty hF hV) hy
  let δ := min (CoverdefsSpec.boundaryDistance V x) (CoverdefsSpec.boundaryDistance V y)
  have hδ : 0 < δ := lt_min hδx hδy
  let t := DiskSpec.sphericalDist x y / δ
  have ht : 0 ≤ t := div_nonneg (sphericalDist_nonneg _ _) hδ.le
  have hlogBound : l * Real.log (1 + t) ≤ D :=
    (ENNReal.ofReal_le_ofReal_iff hD).mp ((hlog V hV x hx y hcomponent).trans hd)
  have harg : 1 + t ≤ Real.exp (D / l) := by
    apply (Real.log_le_log_iff (by linarith : 0 < 1 + t) (Real.exp_pos _)).mp
    rw [Real.log_exp]
    exact (le_div_iff₀ hl).mpr (by rwa [mul_comm])
  have hphysical : DiskSpec.sphericalDist x y ≤ M * CoverdefsSpec.coveringRadius V x := by
    calc
      _ ≤ Real.exp (D / l) * δ :=
        (div_le_iff₀ hδ).mp (show t ≤ Real.exp (D / l) by linarith)
      _ ≤ Real.exp (D / l) * (H * CoverdefsSpec.coveringRadius V x) :=
        mul_le_mul_of_nonneg_left
          ((min_le_left _ _).trans ((hthick V hV).2 x hx).2) (Real.exp_nonneg _)
      _ = _ := by dsimp [M]; ring
  obtain ⟨hsep, hunit⟩ := (hc.2.2 i.succ (by simp) c).2 hlate
  have hupper : CoverdefsSpec.coveringRadius V x ≤ b * (s c).val :=
    (hcompare V hV x hx y hy hd).1.trans (mul_le_mul_of_nonneg_left hunit hb.le)
  refine ⟨?_, hupper, ?_⟩
  · change ε / M * (s c).val ≤ CoverdefsSpec.coveringRadius V x
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hM).mpr (by rw [mul_comm _ M]; exact hsep.trans hphysical)
  · change DiskSpec.sphericalDist y x ≤ M * b * (s c).val
    rw [sphericalDist_comm y x, mul_assoc]
    exact hphysical.trans (mul_le_mul_of_nonneg_left hupper hM.le)

/-- An increasing enumeration of a cell loses at least one factor per gap. -/
private theorem card_le_of_width_drop {α : Type*} [LinearOrder α] (J : Finset α)
    (w : α → ℝ) {r q : ℝ} {B : ℕ} (hr : 0 ≤ r) (hBpos : 0 < B) (hB : r ^ B < q)
    (hpos : ∀ x ∈ J, 0 < w x)
    (hcompare : ∀ x ∈ J, ∀ y ∈ J, x < y → q * w x ≤ w y ∧ w y ≤ r * w x) :
    J.card ≤ B := by
  by_contra! hlarge
  let time := J.orderEmbOfCardLe (Nat.succ_le_of_lt hlarge)
  have ht (k : Fin (B + 1)) : time k ∈ J := J.orderEmbOfCardLe_mem _ _
  have hdecrease (k : Fin (B + 1)) : w (time k) ≤ r ^ k.val * w (time 0) := by
    refine Fin.induction (by simp) (fun i ih => ?_) k
    have hi := time.strictMono (show i.castSucc < i.succ by simp)
    calc
      _ ≤ r * w (time i.castSucc) := (hcompare _ (ht _) _ (ht _) hi).2
      _ ≤ r * (r ^ i.val * w (time 0)) := mul_le_mul_of_nonneg_left ih hr
      _ = _ := by rw [Fin.val_succ, pow_succ]; ring
  have hlast := hdecrease (Fin.last B)
  change w (time (Fin.last B)) ≤ r ^ B * w (time 0) at hlast
  have hlastpos : (0 : Fin (B + 1)) < Fin.last B := hBpos
  have hlow := (hcompare _ (ht 0) _ (ht _) (time.strictMono hlastpos)).1
  exact (not_lt_of_ge (hlow.trans hlast)) (mul_lt_mul_of_pos_right hB (hpos _ (ht 0)))

theorem historyLateExceptionalCount : historyLateExceptionalCount_type := by
  classical
  intro d f F hF η ε D hη hε hD
  by_cases hdegree : 2 ≤ d
  · obtain ⟨labels, hlabels, _⟩ := rat_total_ramification hdegree f
    obtain ⟨a, b, C, ha, hb, hC, hscale⟩ :=
      historyLateExceptionalScale f F hF η ε D hη hε hD
    obtain ⟨K, θ, q, _, hq, hpacking⟩ := historyPacking f F hF η ε C a b hη hε hC ha hb
    obtain ⟨e, he, hloss⟩ := historyExceptionalLoss D hD
    obtain ⟨_, _, hratios⟩ := historyWidthRatios f F hF η ε hη hε
    let r := 1 - e
    have hr : 0 < r := sub_pos.mpr he.2
    have hr' : r < 1 := sub_lt_self _ he.1
    obtain ⟨B, hB⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').eventually
      (gt_mem_nhds hq)).exists
    change r ^ B < q at hB
    have hB' : r ^ (B + 1) < q :=
      (pow_le_pow_of_le_one hr.le hr'.le (Nat.le_succ B)).trans_lt hB
    refine ⟨labels.card * (K * (B + 1)), ?_⟩
    intro N U h hU m s hc
    obtain ⟨hpos, hratio⟩ := hratios h hU m s hc
    let w := HistorySpec.historyWidth h
    have hmono : Antitone w := Fin.antitone_iff_succ_le.mpr fun i =>
      (div_le_one (hpos i.castSucc)).mp (hratio i).2
    obtain ⟨_, hcells⟩ := hpacking h hU m s hc
    let E (c : HistoryCriticalPoint f) : Finset (Fin N) :=
      Finset.univ.filter fun i =>
        IsExceptionalHistoryLabel h D i c ∧ m c ≤ (i.succ.val : ℕ∞)
    have hlabelBound (c : HistoryCriticalPoint f) : (E c).card ≤ K * (B + 1) := by
      let succ : Fin N ↪ Fin (N + 1) := ⟨Fin.succ, Fin.succ_injective _⟩
      let I := (E c).map succ
      have hmem (i : ↥(E c)) :
          IsExceptionalHistoryLabel h D i.val c ∧ m c ≤ (i.val.succ.val : ℕ∞) :=
        (Finset.mem_filter.mp i.property).2
      obtain ⟨cell, hcell⟩ := hcells c.val (s c).val (s c).property I (by
        intro j hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
        obtain ⟨hlo, hup, hdist⟩ := hscale h hU m s hc i c
          (hmem ⟨i, hi⟩).1 (hmem ⟨i, hi⟩).2
        exact ⟨hdist, hlo, hup⟩)
      let liftTime (i : ↥(E c)) : ↥I :=
        ⟨i.val.succ, Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩⟩
      let color (i : ↥(E c)) := cell (liftTime i)
      have hcard : (Finset.univ : Finset ↥(E c)).card ≤
          (B + 1) * (Finset.univ : Finset (Fin K)).card := by
        refine Finset.card_le_mul_card_image_of_maps_to (f := color)
          (fun _ _ => Finset.mem_univ _) (B + 1) ?_
        intro k _
        apply card_le_of_width_drop _ (fun i : ↥(E c) => w i.val.succ) hr.le (Nat.succ_pos B) hB'
        · exact fun i _ => hpos i.val.succ
        intro i hi j hj hij
        have heq : color i = color j :=
          (Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm
        have hij' : i.val.succ < j.val.succ := Fin.succ_lt_succ_iff.mpr hij
        have hlower := (hcell (liftTime i) (liftTime j) heq).2 hij'
        have hdrop :=
          (div_le_iff₀ (hpos j.val.castSucc)).mp
            (hloss f F hF η ε hη hε h hU m s hc j.val c (hmem j).1)
        have horder : i.val.succ ≤ j.val.castSucc := by
          change i.val.val + 1 ≤ j.val.val
          exact Nat.succ_le_of_lt hij
        exact ⟨(le_div_iff₀ (hpos i.val.succ)).mp hlower,
          hdrop.trans (mul_le_mul_of_nonneg_left (hmono horder) hr.le)⟩
      simpa [Nat.mul_comm] using hcard
    let Eall := Finset.univ.filter (fun i : Fin N => IsLateExceptionalHistoryStep h D m i)
    let byLabel (p : ↥labels) := E ⟨p.val, (hlabels p.val).mp p.property⟩
    have hcover : Eall ⊆ labels.attach.biUnion byLabel := by
      intro i hi
      obtain ⟨c, hce, hlate⟩ := (Finset.mem_filter.mp hi).2
      let p : ↥labels := ⟨c.val, (hlabels c.val).mpr c.property⟩
      exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_attach _ _, by
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hce, hlate⟩⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact (Finset.card_le_card hcover).trans (by
      simpa using Finset.card_biUnion_le_card_mul labels.attach byLabel (K * (B + 1))
        (fun p _ => hlabelBound ⟨p.val, (hlabels p.val).mp p.property⟩))
  · refine ⟨0, ?_⟩
    intro N U h
    exact False.elim (hdegree h.degree_ge_two)

end YeChenII
