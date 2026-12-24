import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MShiftRadii
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSmallRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CHeight
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MSmallRadius
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MVanishingData
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter
open scoped BigOperators Topology ENNReal

namespace YeChenExp

open Specs.YeChenExp.MShiftRadii
open Specs.YeChenExp.CEnergyDef (intervalEnergy)
open private lag_piece_data radius_ratio_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CGain

private theorem centralRadius_le_of_depth
    {c : ℂ} {Γ : Set ℂ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) {i j : ℕ} (hij : i ≤ j) :
    centralRadius c Γ j ≤ centralRadius c Γ i := by
  have hi : PuzzlePieceDefined c Γ i 0 := havoid i
  have hj : PuzzlePieceDefined c Γ j 0 := havoid j
  have hmi : 0 ∈ centralPiece c Γ i := mem_connectedComponentIn hi
  have hmj : 0 ∈ centralPiece c Γ j := mem_connectedComponentIn hj
  obtain ⟨hdi, hsi, hpi⟩ := puzzlePiece_domain hΓ hi
  obtain ⟨hdj, hsj, hpj⟩ := puzzlePiece_domain hΓ hj
  have hsub : centralPiece c Γ j ⊆ centralPiece c Γ i :=
    puzzlePiece_nested hΓ hij ⟨0, hmj, hmi⟩
  have hpos := conformalRadius_pos (isRiemannComponent_of_domain hdi.2.1 hsi hpi hmi)
  exact (div_le_one hpos).mp
    (radius_ratio_bounds hdj.2.1 hsj hpj hdi.2.1 hsi hpi hsub hmj).2

/-- The shallower comparison piece exists at the same mark, and its
conformal radius is at least that of the deeper piece. -/
theorem shifted_piece_comparison
    {c x : ℂ} {Γ : Set ℂ} {q m j T : ℕ} (hΓ : PuzzleBoundary c Γ)
    (hadm : PuzzleAdmissible c Γ x q m) (hT : T ≤ j) (hjq : j ≤ q) :
    let y := lagPoint c x q j
    let V := puzzlePiece c Γ (m + (j - T)) y
    let s := lagRadius c Γ x q m j / conformalRadius V y
    PuzzlePieceDefined c Γ (m + (j - T)) y ∧
      lagPiece c Γ x q m j ⊆ V ∧ (0 < s ∧ s ≤ 1) := by
  intro y V s
  have hdepth : m + (j - T) ≤ m + j := by omega
  have hdef : PuzzlePieceDefined c Γ (m + (j - T)) y :=
    fun hz => hadm j hjq (puzzleBoundaryAt_mono hΓ hdepth hz)
  have hmem : y ∈ lagPiece c Γ x q m j := mem_connectedComponentIn (hadm j hjq)
  have hsub : lagPiece c Γ x q m j ⊆ V :=
    puzzlePiece_nested hΓ hdepth ⟨y, hmem, mem_connectedComponentIn hdef⟩
  obtain ⟨hi, hsi, hpi, _⟩ := lag_piece_data hΓ hadm hjq
  obtain ⟨ho, hso, hpo⟩ := puzzlePiece_domain hΓ hdef
  exact ⟨hdef, hsub, radius_ratio_bounds hi hsi hpi ho.2.1 hso hpo hsub hmem⟩

/-- The first-third energy limit ensures the selected interval starts before
the middle third, even when the right endpoint is trimmed by the shift. -/
theorem shifted_radius_interval_of_thirds
    (thirds : Specs.YeChenExp.MThirds.vanishing_width_thirds_type)
    {c : ℂ} {μ : ℂ → ℂ} {Γ : Set ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {m : ℕ} {x : ℕ → ℂ} {q : ℕ → ℕ} {ζ : ℂ}
    (hhist : Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ) :
    ∃ (a b T l h : ℕ → ℕ) (C : ℝ), 0 < C ∧
      (∀ᶠ n in freeFilter U,
        (1 ≤ a n ∧ 1 ≤ T n ∧ a n + T n ≤ l n ∧ l n ≤ h n ∧ h n ≤ b n ∧
          b n < q n ∧ relativeWidth c Γ (x n) (q n) m (a n) ≤ 1) ∧
        ∀ j, a n ≤ j → j ≤ b n → (lagHeight c Γ (x n) (q n) m j).toReal ^ 2 ≤ C) ∧
      Tendsto (fun n => intervalEnergy c Γ (x n) (q n) m (a n + T n) (l n - 1 - T n))
        (freeFilter U) atTop := by
  obtain ⟨_, _, C, _, _, hC, a, b, T, l, h, hind, hfirst, _, _⟩ :=
    thirds c μ Γ U r m x q ζ hhist
  refine ⟨a, b, T, l, h, C, hC, ?_, hfirst⟩
  filter_upwards [hind, hfirst.eventually_ge_atTop 1] with n hn hE
  obtain ⟨ha, _, hlh, hhb, hbq, hT, _, hW, _, _, _, _, hblock, _⟩ := hn
  have hal : a n + T n ≤ l n := by
    by_contra! hlt
    have hempty : Finset.Icc (a n + T n) (l n - 1 - T n) = ∅ := by
      exact Finset.Icc_eq_empty_iff.mpr (by omega)
    change (1 : ℝ) ≤ ∑ j ∈ Finset.Icc (a n + T n) (l n - 1 - T n),
      (lagHeight c Γ (x n) (q n) m j).toReal ^ 2 at hE
    rw [hempty, Finset.sum_empty] at hE
    exact zero_lt_one.not_ge hE
  refine ⟨⟨ha, hT, hal, hlh, hhb.le, hbq, hW⟩, fun j haj hjb => ?_⟩
  have hsingle := hblock j j haj le_rfl hjb (by omega)
  change Specs.YeChenExp.CEnergyDef.intervalEnergy c Γ (x n) (q n) m j j ≤ C at hsingle
  change (Specs.YeChenExp.CHeightDef.lagHeight c Γ (x n) (q n) m j).toReal ^ 2 ≤ C
  simpa only [Specs.YeChenExp.CEnergyDef.intervalEnergy, Finset.Icc_self,
    Finset.sum_singleton] using hsingle

/-- The exact one-step identity and the bounded-height gain, at a shift
whose shallower depth is nonnegative on the whole truncated segment. -/
private theorem shifted_radius_step (M : ℝ) :
    ∃ k > 0, ∀ {c x : ℂ} {Γ : Set ℂ} {q m L T j : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      T ≤ L → L ≤ j → j < q →
      let V := fun i => puzzlePiece c Γ (m + (i - T)) (lagPoint c x q i)
      let s := fun i => lagRadius c Γ x q m i / conformalRadius (V i) (lagPoint c x q i)
      let u := (lagHeight c Γ x q m j).toReal
      let v := (green (V j) 0 (lagPoint c x q j)).toReal
      Real.log (s (j + 1) / s j) = H v - H u ∧
        (v ≤ M → s (j + 1) - s j ≥ k * (1 - s j) * u ^ 2) := by
  obtain ⟨k, hk, hstep⟩ := puzzle_radius_gain_step M
  refine ⟨k, hk, ?_⟩
  intro c x Γ q m L T j hΓ hadm hTL hLj hjq V s u v
  have hmark (i : ℕ) : lagPoint c x (q - L) i = lagPoint c x q (L + i) := by
    simp only [lagPoint, Specs.YeChenExp.CPuzzleDef.lagPoint]
    rw [show q - L - i = q - (L + i) by omega]
  have hinner : PuzzleAdmissible c Γ x (q - L) (m + L) := by
    intro i hi
    rw [show Specs.YeChenExp.CPuzzleDef.lagPoint c x (q - L) i = _ from hmark i, Nat.add_assoc]
    exact hadm (L + i) (by omega)
  have houter : PuzzleAdmissible c Γ x (q - L) (m + (L - T)) := by
    intro i hi
    exact fun hz => hinner i hi (puzzleBoundaryAt_mono hΓ (by omega) hz)
  have hV (i : ℕ) : lagPiece c Γ x (q - L) (m + (L - T)) i = V (L + i) := by
    simp only [lagPiece, Specs.YeChenExp.CPuzzleDef.lagPiece, V]
    rw [show Specs.YeChenExp.CPuzzleDef.lagPoint c x (q - L) i = _ from hmark i,
      show m + (L - T) + i = m + (L + i - T) by omega]
  have hU (i : ℕ) : lagPiece c Γ x (q - L) (m + L) i = lagPiece c Γ x q m (L + i) := by
    simp only [lagPiece, Specs.YeChenExp.CPuzzleDef.lagPiece]
    rw [show Specs.YeChenExp.CPuzzleDef.lagPoint c x (q - L) i = _ from hmark i, Nat.add_assoc]
  have hs (i : ℕ) :
      lagRadius c Γ x (q - L) (m + L) i /
        lagRadius c Γ x (q - L) (m + (L - T)) i = s (L + i) := by
    change conformalRadius (lagPiece c Γ x (q - L) (m + L) i) (lagPoint c x (q - L) i) /
      conformalRadius (lagPiece c Γ x (q - L) (m + (L - T)) i) (lagPoint c x (q - L) i) = _
    rw [hV, hU, hmark]
    rfl
  let i := j - L
  have hi : i < q - L := by omega
  have hLj' : L + i = j := by omega
  have hsucc : L + (i + 1) = j + 1 := by omega
  have hinnerHeight : (lagHeight c Γ x (q - L) (m + L) i).toReal = u := by
    unfold lagHeight
    rw [hU, hmark, hLj']
    rfl
  have houterHeight : (lagHeight c Γ x (q - L) (m + (L - T)) i).toReal = v := by
    unfold lagHeight
    rw [hV, hmark, hLj']
  let ratio := fun t => lagRadius c Γ x (q - L) (m + L) t /
    lagRadius c Γ x (q - L) (m + (L - T)) t
  have h := (hstep hΓ houter hinner (show m + (L - T) ≤ m + L by omega) hi).2
  change Real.log (ratio (i + 1) / ratio i) =
      H (lagHeight c Γ x (q - L) (m + (L - T)) i).toReal -
        H (lagHeight c Γ x (q - L) (m + L) i).toReal ∧
      ((lagHeight c Γ x (q - L) (m + (L - T)) i).toReal ≤ M →
        ratio (i + 1) - ratio i ≥
          k * (1 - ratio i) * (lagHeight c Γ x (q - L) (m + L) i).toReal ^ 2) at h
  dsimp only [ratio] at h
  rwa [hs, hs, hinnerHeight, houterHeight, hLj', hsucc] at h

/-- Compare the two depth systems on the orbit starting at the mark of lag
`L`. The truncated segment has terminal depths `m + L` and `m + L - T`. -/
private theorem shifted_radius_gain (M : ℝ) :
    ∃ k > 0, ∀ {c x : ℂ} {Γ : Set ℂ} {q m L T b : ℕ},
      PuzzleBoundary c Γ → PuzzleAdmissible c Γ x q m →
      T ≤ L → L ≤ b → b ≤ q →
      let V := fun j => puzzlePiece c Γ (m + (j - T)) (lagPoint c x q j)
      let s := fun j => lagRadius c Γ x q m j / conformalRadius (V j) (lagPoint c x q j)
      (∀ j ∈ Finset.Ico L b, (green (V j) 0 (lagPoint c x q j)).toReal ≤ M) →
      0 ≤ 1 - s b ∧
        1 - s b ≤ Real.exp (-k * ∑ j ∈ Finset.Ico L b, (lagHeight c Γ x q m j).toReal ^ 2) := by
  obtain ⟨k, hk, hstep⟩ := shifted_radius_step M
  refine ⟨k, hk, ?_⟩
  intro c x Γ q m L T b hΓ hadm hTL hLb hb V s hv
  have horder (j : ℕ) (hjL : L ≤ j) (hjq : j ≤ q) : 0 < s j ∧ s j ≤ 1 := by
    exact (shifted_piece_comparison hΓ hadm (hTL.trans hjL) hjq).2.2
  have hg (j : ℕ) (hj : j ∈ Finset.Ico L b) :
      s (j + 1) - s j ≥ k * (1 - s j) * (lagHeight c Γ x q m j).toReal ^ 2 := by
    obtain ⟨hjL, hjb⟩ := Finset.mem_Ico.mp hj
    exact (hstep hΓ hadm hTL hjL (hjb.trans_le hb)).2 (hv j hj)
  have hacc := (radius_gain_accumulate (s := s)
    (u := fun j => (lagHeight c Γ x q m j).toReal) hLb hk
    (horder L le_rfl (hLb.trans hb)).1.le
    (fun j hj => (horder j (Finset.mem_Icc.mp hj).1
      ((Finset.mem_Icc.mp hj).2.trans hb)).2) hg).1
  refine ⟨sub_nonneg.mpr (horder b hLb hb).2, hacc.trans ?_⟩
  exact mul_le_of_le_one_left (Real.exp_pos _).le
    (sub_le_self _ (horder L le_rfl (hLb.trans hb)).1.le)

private theorem shifted_piece_height_le
    {c x : ℂ} {Γ : Set ℂ} {q m j T : ℕ} (hΓ : PuzzleBoundary c Γ)
    (havoid : CentralOrbitAvoids c Γ) (hadm : PuzzleAdmissible c Γ x q m)
    (hT : T ≤ j) (hjq : j ≤ q) (hne : lagPoint c x q j ≠ 0) :
    let V := puzzlePiece c Γ (m + (j - T)) (lagPoint c x q j)
    PuzzlePieceDefined c Γ (m + (j - T)) (lagPoint c x q j) ∧
      lagPiece c Γ x q m j ⊆ V ∧
      (green V 0 (lagPoint c x q j)).toReal ≤
        Real.sqrt (centralRadius c Γ (m + (j - T)) / ‖lagPoint c x q j‖) := by
  intro V
  have hshallow : PuzzleAdmissible c Γ x (q - j) (m + (j - T)) := by
    intro i hi
    have hmark : lagPoint c x (q - j) i = lagPoint c x q (j + i) := by
      simp only [lagPoint, Specs.YeChenExp.CPuzzleDef.lagPoint]
      rw [show q - j - i = q - (j + i) by omega]
    rw [show Specs.YeChenExp.CPuzzleDef.lagPoint c x (q - j) i = _ from hmark]
    exact fun hz => hadm (j + i) (by omega) (puzzleBoundaryAt_mono hΓ (by omega) hz)
  have hmark : lagPoint c x (q - j) 0 = lagPoint c x q j := by
    simp [lagPoint, Specs.YeChenExp.CPuzzleDef.lagPoint]
  obtain ⟨hdefined, hsub, _⟩ := shifted_piece_comparison hΓ hadm hT hjq
  refine ⟨hdefined, hsub, ?_⟩
  have hh := lagHeight_le_sqrt hΓ hshallow (Nat.zero_le _)
    (show lagPoint c x (q - j) 0 ≠ 0 by rwa [hmark])
    (show PuzzlePieceDefined c Γ (m + (j - T) + 0) 0 by
      rw [Nat.add_zero]
      exact havoid _)
  change (green (puzzlePiece c Γ (m + (j - T) + 0) (lagPoint c x (q - j) 0)) 0
    (lagPoint c x (q - j) 0)).toReal ≤
      Real.sqrt (centralRadius c Γ (m + (j - T) + 0) / ‖lagPoint c x (q - j) 0‖) at hh
  rwa [Nat.add_zero, hmark] at hh

/-- Uniform control of the shallower central radii by the marked moduli
on intervals with the hypotheses of the first-third comparison. -/
def shifted_mark_radius_bound : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ) (a b T l h : ℕ → ℕ),
    Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
    (∀ᶠ n in freeFilter U,
      1 ≤ a n ∧ 1 ≤ T n ∧ a n + T n ≤ l n ∧ l n ≤ h n ∧ h n ≤ b n ∧
      b n < q n ∧ relativeWidth c Γ (x n) (q n) m (a n) ≤ 1) →
    Tendsto (fun n => intervalEnergy c Γ (x n) (q n) m (a n + T n) (l n - 1 - T n))
      (freeFilter U) atTop →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U,
      ∀ j, a n + T n ≤ j → j ≤ b n →
        centralRadius c Γ (m + (j - T n)) ≤ C * ‖lagPoint c (x n) (q n) j‖

/-- A uniform bound on the central radius in units of each mark's modulus
suffices for the accumulated shifted-radius estimate. -/
theorem shifted_radius_estimate_of_mark_radius_bound (hcentral : shifted_mark_radius_bound) :
    shifted_radius_estimate_type := by
  intro c μ Γ U r m x q ζ a b T l h hhist F E hindices henergy
  have hrelative : RelativeOrbitHistory c μ Γ U r x q ζ := hhist.1
  have hΓ := hrelative.2.1
  have havoid := centralOrbitAvoids_of_recurs c Γ hΓ hrelative.1.2
  have hr := hrelative.2.2.1.1
  obtain ⟨c₁, hc₁, hmarks⟩ := hrelative.2.2.2.2.2.2.1
  obtain ⟨C, hC, hbound⟩ := hcentral c μ Γ U r m x q ζ a b T l h hhist hindices henergy
  obtain ⟨k, hk, hgain⟩ := shifted_radius_gain (Real.sqrt C)
  have hmono : ∀ n, E n (a n + T n) (l n - 1 - T n) ≤ E n (a n + T n) (l n - 1) := by
    intro n
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
    · intros
      exact sq_nonneg _
  have henergy' : Tendsto (fun n => E n (a n + T n) (l n - 1)) F atTop :=
    tendsto_atTop.mpr fun A =>
      (tendsto_atTop.mp henergy A).mono fun n hn => le_trans hn (hmono n)
  refine ⟨Real.sqrt C, k, Real.sqrt_pos.mpr hC, hk, ?_, ?_⟩
  · filter_upwards [hindices, hbound, hmarks,
      eventually_central_admissible c μ Γ U r m x q ζ hrelative] with n hn hRn hmark hadm
    obtain ⟨ha, hT, hTal, hlh, hhb, hbq, _⟩ := hn
    have hpieces (j : ℕ) (hlo : a n + T n ≤ j) (hhi : j ≤ b n) :
        let V := puzzlePiece c Γ (m + (j - T n)) (lagPoint c (x n) (q n) j)
        PuzzlePieceDefined c Γ (m + (j - T n)) (lagPoint c (x n) (q n) j) ∧
          lagPiece c Γ (x n) (q n) m j ⊆ V ∧
          (green V 0 (lagPoint c (x n) (q n) j)).toReal ≤ Real.sqrt C := by
      have hN := hmark j (by omega) (by omega)
      have hpos := (mul_pos hc₁ (hr n)).trans_le hN
      obtain ⟨hdef, hsub, hh⟩ := shifted_piece_height_le hΓ havoid hadm.2
        (show T n ≤ j by omega) (show j ≤ q n by omega) (norm_pos_iff.mp hpos)
      exact ⟨hdef, hsub, hh.trans (Real.sqrt_le_sqrt ((div_le_iff₀ hpos).mpr (hRn j hlo hhi)))⟩
    refine ⟨hpieces, fun j hlj hjh => ?_⟩
    obtain ⟨hnonneg, hjgain⟩ :=
      hgain (L := a n + T n) (T := T n) hΓ hadm.2 (by omega)
        (hTal.trans hlj) (by omega)
        (fun i hi => by
          obtain ⟨hlo, hij⟩ := Finset.mem_Ico.mp hi
          exact (hpieces i hlo (hij.le.trans (hjh.trans hhb))).2.2)
    refine ⟨hnonneg, hjgain.trans (Real.exp_le_exp.mpr ?_)⟩
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hk.le)
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hi
      exact Finset.mem_Ico.mpr ⟨hlo, by omega⟩
    · intros
      exact sq_nonneg _
  · exact Real.tendsto_exp_atBot.comp (henergy'.const_mul_atTop_of_neg (neg_neg_of_pos hk))

/-- Reduction to the upper central-radius bound of the small-width estimate.
Only the radius at the initial lag of the chosen interval is needed. -/
private theorem shifted_radius_estimate_of_central_bound
    (hcentral : ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
      (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ) (a : ℕ → ℕ),
      Specs.YeChenExp.MVanishingData.VanishingWidthHistory c μ Γ U r m x q ζ →
      (∀ᶠ n in freeFilter U, 1 ≤ a n ∧ a n ≤ q n ∧
        relativeWidth c Γ (x n) (q n) m (a n) ≤ 1) →
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, centralRadius c Γ (m + a n) ≤ C * r n) :
    shifted_radius_estimate_type := by
  apply shifted_radius_estimate_of_mark_radius_bound
  intro c μ Γ U r m x q ζ a b T l h hhist hindices _
  have hrelative : RelativeOrbitHistory c μ Γ U r x q ζ := hhist.1
  have hΓ := hrelative.2.1
  have havoid := centralOrbitAvoids_of_recurs c Γ hΓ hrelative.1.2
  obtain ⟨c₁, hc₁, hmarks⟩ := hrelative.2.2.2.2.2.2.1
  obtain ⟨C, hC, hbound⟩ := hcentral c μ Γ U r m x q ζ a hhist
    (hindices.mono fun n ⟨ha, _, hTal, hlh, hhb, hbq, hW⟩ => ⟨ha, by omega, hW⟩)
  refine ⟨C / c₁, div_pos hC hc₁, ?_⟩
  filter_upwards [hindices, hbound, hmarks] with n hn hRn hmark
  intro j hlo hhi
  have hN := hmark j (by omega) (hhi.trans_lt hn.2.2.2.2.2.1)
  calc
    centralRadius c Γ (m + (j - T n)) ≤ centralRadius c Γ (m + a n) :=
      centralRadius_le_of_depth hΓ havoid (by omega)
    _ ≤ C * r n := hRn
    _ = (C / c₁) * (c₁ * r n) := by field_simp
    _ ≤ (C / c₁) * ‖lagPoint c (x n) (q n) j‖ :=
      mul_le_mul_of_nonneg_left hN (div_nonneg hC.le hc₁.le)

/-- The upper estimate from (15.4), isolated from the lower estimate and
the divergence of the segment length. -/
def small_width_upper_radius_bound : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (Γ : Set ℂ) (U : FreeUltrafilter)
    (r : ℕ → ℝ) (m : ℕ) (x : ℕ → ℂ) (q : ℕ → ℕ) (ζ : ℂ),
    VanishingWidthHistory c μ Γ U r m x q ζ →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in freeFilter U, ∀ i : ℕ,
      1 ≤ i → i ≤ q n → relativeWidth c Γ (x n) (q n) m i ≤ 1 →
      centralRadius c Γ (m + i) ≤ C * r n

/-- The upper estimate from (15.4) alone suffices for the shifted comparison. -/
theorem shifted_radius_estimate_of_small_width_upper_radius
    (hupper : small_width_upper_radius_bound) : shifted_radius_estimate_type := by
  apply shifted_radius_estimate_of_central_bound
  intro c μ Γ U r m x q ζ a hhist ha
  obtain ⟨C, hC, hbounds⟩ := hupper c μ Γ U r m x q ζ hhist
  refine ⟨C, hC, ?_⟩
  filter_upwards [ha, hbounds] with n hn hbound
  exact hbound (a n) hn.1 hn.2.1 hn.2.2

theorem small_width_upper_radius_of_small_width_radius
    (hradius : Specs.YeChenExp.MSmallRadius.small_width_radius_type) :
    small_width_upper_radius_bound := by
  intro c μ Γ U r m x q ζ hhist
  obtain ⟨_, _, C, _, hC, hbounds⟩ := hradius c μ Γ U r m x q ζ hhist
  refine ⟨C, hC, hbounds.mono ?_⟩
  intro n hn i hi hiq hW
  exact (hn i hi hiq hW).2

/-- Apply the comparison using the uniform radius estimate at small width. -/
theorem shifted_radius_estimate_conditional
    (small_width_radius : Specs.YeChenExp.MSmallRadius.small_width_radius_type) :
    shifted_radius_estimate_type :=
  shifted_radius_estimate_of_small_width_upper_radius
    (small_width_upper_radius_of_small_width_radius small_width_radius)

end YeChenExp

theorem _root_.«YeChenExp».«shifted_radius_estimate» : _root_.«Specs».«YeChenExp».«MShiftRadii».«shifted_radius_estimate_type» :=
  @_root_.«YeChenExp».«shifted_radius_estimate_conditional» (@_root_.«YeChenExp».«small_width_radius»)
