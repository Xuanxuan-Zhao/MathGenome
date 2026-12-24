import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LCommonShift
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CRecognize
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntrySupport
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import Mathlib.Analysis.Asymptotics.Lemmas

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSecondWidth
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
open Filter Function MeasureTheory Set
open scoped Asymptotics Topology

namespace CommonShiftProof

open YeChenExp (firstEntryRecordBounds rescaledLagPoint_firstEntry)

open Specs.YeChenExp
open Base CPuzzleDef CWidthDef LEntries Limits LMarkedBranches Scales
open Specs.YeChenExp.LCommonShift

private theorem eventually_rows {U V : FreeUltrafilter} {P : ℕ × ℕ → Prop}
    (h : ∀ k, ∀ᶠ n in freeFilter U, P (k, n)) :
    ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p :=
  eventually_curry_iff.mpr (Eventually.of_forall h)

/-- Positive extended-real row limits give a lower bound on each row.
The bound need not be uniform in the outer index. -/
private theorem row_width_bounds {U V : FreeUltrafilter} {e : ℕ × ℕ → ℝ}
    (h : ∀ k, ∃ u : EReal, 0 < u ∧
      Tendsto (fun n => (e (k, n) : EReal)) (freeFilter U) (𝓝 u)) :
    (∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), 0 < e p) ∧
    ∀ {A : Type*} [SeminormedAddCommGroup A] {g : ℕ × ℕ → A},
      (∀ k, Tendsto (fun n => g (k, n)) (freeFilter U) (𝓝 0)) →
      g =o[jointFilter (freeFilter V) (freeFilter U)] e := by
  have lower (k : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, δ < e (k, n) := by
    obtain ⟨u, hu, hlim⟩ := h k
    obtain ⟨δ, hδ, hδu⟩ := EReal.exists_between_coe_real hu
    exact ⟨δ, EReal.coe_pos.mp hδ,
      (hlim.eventually (eventually_gt_nhds hδu)).mono fun n hn => EReal.coe_lt_coe_iff.mp hn⟩
  refine ⟨eventually_rows fun k => ?_, ?_⟩
  · obtain ⟨δ, hδ, hk⟩ := lower k
    exact hk.mono fun _ hn => hδ.trans hn
  · intro A _ g hg
    refine Asymptotics.IsLittleO.of_bound fun ε hε => eventually_rows fun k => ?_
    obtain ⟨δ, hδ, hk⟩ := lower k
    have hsmall := (hg k).eventually (Metric.ball_mem_nhds (0 : A) (mul_pos hε hδ))
    filter_upwards [hk, hsmall] with n hn hg'
    simpa only [Real.norm_eq_abs, abs_of_pos (hδ.trans hn)] using
      (mem_ball_zero_iff.mp hg').le.trans (mul_le_mul_of_nonneg_left hn.le hε.le)

/-- Any lag of a source in `E` has a piece at the indicated depth. -/
private theorem source_admissible {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    (hE : FirstEntrySource c Γ μ E) {x : ℂ} (hx : x ∈ E) (q m : ℕ) :
    PuzzleAdmissible c Γ x q m := by
  intro i hi
  have h := (hE.2.2.2.2.1 x hx).2.2.1 (m + q)
  change (Exp.f c)^[m + i] ((Exp.f c)^[q - i] x) ∉ Γ
  rw [← iterate_add_apply, Nat.add_assoc, Nat.add_comm i, Nat.sub_add_cancel hi]
  exact h

private theorem marked_lag_floor {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ}
    {U : FreeUltrafilter} {r : ℕ → ℝ} {α : ℝ} (hc : c ≠ 0)
    (hr : IsScale U r) (hE : FirstEntrySource c Γ μ E)
    (hα : IsEntryRadius c U r α) {x : ℕ → ℂ} (hx : ∀ n, x n ∈ E) :
    ∀ᶠ n in freeFilter U,
      ∀ i, 1 ≤ i → i ≤ orbitFirstEntryTime c r α n (x n) →
        α * r n ≤ ‖lagPoint c (x n) (orbitFirstEntryTime c r α n (x n)) i‖ := by
  obtain ⟨δ, hδ, H⟩ := firstEntryRecordBounds hc hE hα 1 zero_lt_one
  filter_upwards [hr.2.eventually (eventually_lt_nhds hδ)] with n hn i hi hiQ
  exact (H n (hr.1 n) hn (x n) (hx n)).1 _ (by omega) |>.le

/-- Both terminal widths are negligible on the effective marked width scale. -/
private theorem terminal_width_bounds
    (hInf : Specs.YeChenExp.LInfimum.markedWidthInfimum_type)
    (hSecond : Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (hReg : MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (hx : IsMarkedEntrySequence c U r α E ν w x)
    (T : ℕ × ℕ → ℕ) {q : ℕ × ℕ → ℕ} {x' : ℕ × ℕ → ℂ} {b : ℝ}
    (hx' : ∀ p, x' p ∈ E) (hb : 0 < b) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let W n := relativeWidth c Γ (x n) (Q n) m
    let e (p : ℕ × ℕ) := W p.2 (T p)
    let a (p : ℕ × ℕ) := rescaledLagPoint c (x p.2) (r p.2) (Q p.2) 0
    let a' (p : ℕ × ℕ) := rescaledLagPoint c (x' p) (r p.2) (q p) 0
    (∀ k, (fun n => T (k, n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ T (k, n) ∧ T (k, n) ≤ Q n) →
    Tendsto e F (𝓝 0) →
    (fun p => a' p - w) =o[F] e →
    (∀ᶠ p in F, ∀ i ≤ q p, b * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) →
    (∀ᶠ p in F, 0 < e p) ∧ (fun p => a p - w) =o[F] e ∧
    (fun p => W p.2 (Q p.2)) =o[F] e ∧
    (fun p => relativeWidth c Γ (x' p) (q p) m (q p)) =o[F] e ∧
    Tendsto q F atTop := by
  dsimp only
  intro hT he ha' hav
  obtain ⟨hQ, hL, _, _⟩ := hInf hReg hΓ hr hE hα hν m hx
  obtain ⟨hpos, hrow⟩ := row_width_bounds (U := U) (V := V)
    (e := fun p => relativeWidth c Γ (x p.2) (orbitFirstEntryTime c r α p.2 (x p.2)) m (T p)) (fun k =>
    ⟨_, hL (fun n => T (k, n)) (hT k)⟩)
  have ha : Tendsto (fun n =>
      rescaledLagPoint c (x n) (r n) (orbitFirstEntryTime c r α n (x n)) 0 - w)
      (freeFilter U) (𝓝 0) := by
    simpa only [rescaledLagPoint_firstEntry, sub_self] using hx.2.2.sub_const w
  obtain ⟨hq, _, hwidth'⟩ :=
    hSecond hReg hΓ hr hE hα hν m hx T hT he q x' b hx' hb ha' hav
  exact ⟨hpos, hrow (fun _ => ha), hrow (fun _ => hQ), hwidth', hq⟩


open CInverse LSmallCrossing

/-- The factor-two crossing, with the inverse branches still written in
their relative terminal coordinate. -/
private def TerminalCrossing (c : ℂ) (Γ : Set ℂ)
    (x : (ℕ × ℕ) → ℂ) (q : (ℕ × ℕ) → ℕ) (m : ℕ)
    (F : Filter (ℕ × ℕ)) (e : (ℕ × ℕ) → ℝ)
    (h : (ℕ × ℕ) → ℕ → ℂ → ℂ) (I D : (ℕ × ℕ) → ℕ) (δ : ℝ) : Prop :=
  let y p := lagPoint c (x p) (q p)
  let W p := relativeWidth c Γ (x p) (q p) m
  let τ p := relativeTerminal (y p 0)
  let inv p := relativeTerminalInv (y p 0)
  let H p := affineInverseBranch (inv p) (h p (D p))
  let A p := affineForwardIterate c (D p) (τ p) (inv p)
  (∀ᶠ p in F,
    1 ≤ I p ∧ 0 < D p ∧ I p + D p < q p ∧
    PuzzleActive c Γ (x p) (q p) m (I p) ∧
    PuzzleActive c Γ (x p) (q p) m (I p + D p) ∧
    e p / 4 ≤ W p (I p) ∧ W p (I p) ≤ e p / 2 ∧
    e p / 4 ≤ W p (I p + D p) ∧ W p (I p + D p) ≤ e p / 2 ∧
    h p 0 = τ p ∧
    (∀ j ≤ I p + D p, IsLagInverse c (lagPiece c Γ (x p) (q p) m j)
      j (y p j) (τ p) ((2 * δ) * e p) (h p j)) ∧
    (∀ j ≤ I p + D p, ∀ t ≤ j, EqOn ((Exp.f c)^[j - t] ∘ h p j) (h p t)
      (disk 0 ((2 * δ) * e p))) ∧
    ∀ j ≤ I p, EqOn (h p (j + D p)) (h p j ∘ H p) (disk 0 (δ * e p))) ∧
  Tendsto (fun p => (D p : ℝ) / (I p : ℝ)) F (𝓝 0) ∧
  TendstoUniformlyOn (fun p z => H p ((e p : ℂ) * z) / (e p : ℂ))
    id F (Metric.closedBall 0 δ) ∧
  TendstoUniformlyOn (fun p z => A p ((e p : ℂ) * z) / (e p : ℂ))
    id F (Metric.closedBall 0 δ)

private theorem terminal_crossing
    (hSmall : smallCrossing_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (hReg : MRegime.MRegime c μ) (hΓ : PuzzleBoundary c Γ) (hr : IsScale U r)
    (hE : FirstEntrySource c Γ μ E) (hα : IsEntryRadius c U r α)
    (hν : IsEntryDistributionLimit c U r α E ν)
    {w : ℂ} (hw : w ∈ entrySupport ν) (m : ℕ) {b : ℝ} (hb : 0 < b)
    {x : (ℕ × ℕ) → ℂ} {q : (ℕ × ℕ) → ℕ} {e : (ℕ × ℕ) → ℝ} :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let y p := lagPoint c (x p) (q p)
    (∀ᶠ p in F, 1 ≤ q p ∧ PuzzleAdmissible c Γ (x p) (q p) m ∧
      0 < e p ∧ relativeWidth c Γ (x p) (q p) m (q p) < e p / 4 ∧
      ∀ j, 1 ≤ j → j ≤ q p → b * r p.2 ≤ ‖y p j‖) →
    Tendsto (fun p => y p 0 / (r p.2 : ℂ)) F (𝓝 w) →
    Tendsto e F (𝓝 0) →
    ∃ h I D δ, 0 < δ ∧ TerminalCrossing c Γ x q m F e h I D δ := by
  intro F y hhist ha he
  let P := Nat.pairEquiv
  let F' := historyFilter U (some V)
  have hP : Tendsto P F F' := tendsto_map
  have hN : Tendsto P.symm F' F := by
    change map P.symm (map P F) ≤ F
    rw [map_map]
    simp
  let xN n := x (P.symm n)
  let qN n := q (P.symm n)
  let vN n := e (P.symm n) / 4
  have hhN : ∀ᶠ n in F', 1 ≤ qN n ∧ PuzzleAdmissible c Γ (xN n) (qN n) m ∧
      0 < vN n ∧ relativeWidth c Γ (xN n) (qN n) m (qN n) < vN n ∧
      ∀ j, 1 ≤ j → j ≤ qN n →
        b * r (innerIndex (some V) n) ≤ ‖lagPoint c (xN n) (qN n) j‖ := by
    filter_upwards [hN.eventually hhist] with n hn
    exact ⟨hn.1, hn.2.1, div_pos hn.2.2.1 (by norm_num), hn.2.2.2⟩
  have haN : Tendsto (fun n => lagPoint c (xN n) (qN n) 0 /
      (r (innerIndex (some V) n) : ℂ)) F' (𝓝 w) := ha.comp hN
  have hvN : Tendsto vN F' (𝓝 0) := by
    simpa only [zero_div, Function.comp_def, vN] using (he.comp hN).div_const 4
  obtain ⟨_, _, pN, aN, lN, K, δ, _, hδ, hband, _, _, _, _, _, _,
    hN', IN, DN, hdata, hshort, hconv⟩ :=
    hSmall hReg hΓ hr hE hα hν w hw (some V) m b xN qN vN hb hhN haN hvN
  refine ⟨hN' ∘ P, IN ∘ P, DN ∘ P, δ / 4, div_pos hδ (by norm_num), ?_⟩
  have hqN (p : ℕ × ℕ) : qN (P p) = q p := by simp [qN]
  have hxN (p : ℕ × ℕ) : xN (P p) = x p := by simp [xN]
  have heN (p : ℕ × ℕ) : vN (P p) = e p / 4 := by simp [vN]
  have hradius (p : ℕ × ℕ) : δ * (e p / 4) = δ / 4 * e p := by ring
  have hradius₂ (p : ℕ × ℕ) : (2 * δ) * (e p / 4) = (2 * (δ / 4)) * e p := by ring
  refine ⟨?_, hshort.comp hP, ?_⟩
  · filter_upwards [hP.eventually hband, hP.eventually hdata] with p hp hd
    simp only [hxN, hqN, heN, hradius, hradius₂] at hp hd
    obtain ⟨_, _, _, hlt, _, _, _, hmem⟩ := hp
    obtain ⟨hz, hinv, hcoh, hI, hID, hA, hAD, hD, _, _, hshift⟩ := hd
    obtain ⟨hI₁, _, hIlo, hIhi⟩ := (hmem _).mpr hI
    obtain ⟨_, hIDq, hIDlo, hIDhi⟩ := (hmem _).mpr hID
    have hjl := (Finset.mem_Icc.mp hID).2
    simp only [comp_apply]
    refine ⟨hI₁, hD, hIDq, hA, hAD, hIlo, ?_, hIDlo, ?_, hz,
      fun j hj => hinv j (hj.trans hjl), fun j hj => hcoh j (hj.trans hjl), ?_⟩
    · exact hIhi.trans_eq (by ring)
    · exact hIDhi.trans_eq (by ring)
    · exact hshift
  · have four := hconv 4 (by norm_num)
    simp only [show max (1 : ℝ) 4 = 4 by norm_num, Metric.tendstoUniformlyOn_iff] at four ⊢
    constructor <;> intro ε hε
    · filter_upwards [hP.eventually (four.1 ε hε)] with p hp z hz
      simpa only [comp_apply, hxN, hqN, heN, show ∀ t : ℝ, 4 * (t / 4) = t by intro t; ring]
        using hp z hz
    · filter_upwards [hP.eventually (four.2 ε hε)] with p hp z hz
      simpa only [comp_apply, hxN, hqN, heN, show ∀ t : ℝ, 4 * (t / 4) = t by intro t; ring]
        using hp z hz


/-- Uniform convergence to the identity survives affine coordinate changes
whose slopes and inverse slopes are bounded and whose centers are inside
half the original disk. -/
private theorem uniform_affine_change {ι : Type*} {F : Filter ι}
    {G : ι → ℂ → ℂ} {t s : ι → ℂ} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (hcoord : ∀ᶠ p in F, ‖t p‖ ≤ R / 2 ∧ ‖s p‖ ≤ M ∧ 1 / M ≤ ‖s p‖)
    (hG : TendstoUniformlyOn G id F (Metric.closedBall 0 R)) :
    TendstoUniformlyOn (fun p z => (G p (t p + s p * z) - t p) / s p)
      id F (Metric.closedBall 0 (R / (2 * M))) := by
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
  intro ε hε
  filter_upwards [hcoord, hG (ε / M) (div_pos hε hM)] with p hp hclose
  intro z hz
  have hz' : ‖z‖ ≤ R / (2 * M) := mem_closedBall_zero_iff.mp hz
  have hs : 0 < ‖s p‖ := (one_div_pos.mpr hM).trans_le hp.2.2
  have hmem : t p + s p * z ∈ Metric.closedBall 0 R := by
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖t p + s p * z‖ ≤ ‖t p‖ + ‖s p‖ * ‖z‖ := by
        simpa only [norm_mul] using norm_add_le (t p) (s p * z)
      _ ≤ R / 2 + M * (R / (2 * M)) :=
        add_le_add hp.1 (mul_le_mul hp.2.1 hz' (norm_nonneg _) hM.le)
      _ = R := by field_simp; ring
  have hdiff : (G p (t p + s p * z) - t p) / s p - z =
      (G p (t p + s p * z) - (t p + s p * z)) / s p := by
    field_simp [norm_pos_iff.mp hs]
    ring
  have h := hclose _ hmem
  rw [dist_comm, dist_eq_norm, id_eq] at h ⊢
  rw [hdiff, norm_div]
  exact (div_lt_iff₀ hs).mpr
    (h.trans_le (by simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hp.2.2 hε.le))

private theorem compact_of_uniform_closedBall {ι : Type*} {F : Filter ι}
    {G : ι → ℂ → ℂ} {R ρ : ℝ} (hρ : ρ ≤ R)
    (hG : TendstoUniformlyOn G id F (Metric.closedBall 0 R)) :
    CompactConvergesOn F (fun _ => disk 0 ρ) (disk 0 ρ) G id := by
  intro K _ hK
  refine ⟨Eventually.of_forall (fun _ => hK), hG.mono ?_⟩
  exact hK.trans (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hρ))

private theorem common_minimum_lags {ι : Type*} {F : Filter ι}
    {I₁ D₁ I₂ D₂ : ι → ℕ}
    (h₁ : Tendsto (fun p => (D₁ p : ℝ) / (I₁ p : ℝ)) F (𝓝 0))
    (h₂ : Tendsto (fun p => (D₂ p : ℝ) / (I₂ p : ℝ)) F (𝓝 0))
    (hp : ∀ᶠ p in F, 0 < I₁ p ∧ 0 < I₂ p ∧ 0 < D₁ p ∧ 0 < D₂ p) :
    ∀ᶠ p in F, 0 < min (D₁ p) (D₂ p) ∧ min (D₁ p) (D₂ p) < min (I₁ p) (I₂ p) := by
  filter_upwards [hp, h₁.eventually (eventually_lt_nhds zero_lt_one),
    h₂.eventually (eventually_lt_nhds zero_lt_one)] with p h hp₁ hp₂
  have hlt₁ : D₁ p < I₁ p := by
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast h.1 : 0 < (I₁ p : ℝ))).mp hp₁ |>.trans_eq
      (one_mul _)
  have hlt₂ : D₂ p < I₂ p := by
    exact_mod_cast (div_lt_iff₀ (by exact_mod_cast h.2.1 : 0 < (I₂ p : ℝ))).mp hp₂ |>.trans_eq
      (one_mul _)
  exact ⟨lt_min h.2.2.1 h.2.2.2,
    lt_min ((min_le_left _ _).trans_lt hlt₁) ((min_le_right _ _).trans_lt hlt₂)⟩

/-- Picking the smaller of two return lengths preserves the common forward
limit, even when different histories supply the shorter length on different
indices. -/
private theorem uniform_minimum_time {ι : Type*} {F : Filter ι}
    {A : ι → ℕ → ℂ → ℂ} {D₁ D₂ : ι → ℕ} {S : Set ℂ}
    (h₁ : TendstoUniformlyOn (fun p => A p (D₁ p)) id F S)
    (h₂ : TendstoUniformlyOn (fun p => A p (D₂ p)) id F S) :
    TendstoUniformlyOn (fun p => A p (min (D₁ p) (D₂ p))) id F S := by
  rw [Metric.tendstoUniformlyOn_iff] at h₁ h₂ ⊢
  intro ε hε
  filter_upwards [h₁ ε hε, h₂ ε hε] with p hp₁ hp₂ z hz
  rcases le_total (D₁ p) (D₂ p) with hp | hp
  · simpa only [min_eq_left hp] using hp₁ z hz
  · simpa only [min_eq_right hp] using hp₂ z hz

private theorem eventual_terminal_below_quarter {ι : Type*} {F : Filter ι}
    {W e : ι → ℝ} (h : W =o[F] e) (he : ∀ᶠ p in F, 0 < e p) :
    ∀ᶠ p in F, W p < e p / 4 := by
  filter_upwards [h.bound (show (0 : ℝ) < 1 / 8 by norm_num), he] with p hW hep
  have hb : |W p| ≤ (1 / 8) * e p := by
    simpa only [Real.norm_eq_abs, abs_of_pos hep] using hW
  linarith [le_abs_self (W p)]

private theorem tendsto_mark_of_littleO {ι : Type*} {F : Filter ι}
    {a : ι → ℂ} {w : ℂ} {e : ι → ℝ} (he : Tendsto e F (𝓝 0))
    (ha : (fun p => a p - w) =o[F] e) : Tendsto a F (𝓝 w) := by
  simpa only [sub_add_cancel, zero_add] using (ha.trans_tendsto he).add_const w

private theorem scaled_mark_tendsto_zero {ι : Type*} {F : Filter ι}
    {a : ι → ℂ} {w : ℂ} {e : ι → ℝ} (ha : (fun p => a p - w) =o[F] e) :
    Tendsto (fun p => (a p - w) / (e p : ℂ)) F (𝓝 0) := by
  have h : (fun p => a p - w) =o[F] (fun p => (e p : ℂ)) :=
    Asymptotics.IsLittleO.of_bound (fun _ hε => by
      simpa only [Complex.norm_real] using ha.bound hε)
  exact h.tendsto_div_nhds_zero


open CHistoryDef

private noncomputable def terminalAffine (y : ℂ) : ℂ ≃ᵃ[ℂ] ℂ :=
  if hy : y = 0 then AffineEquiv.refl ℂ ℂ
  else
    let A : ℂ →ᵃ[ℂ] ℂ :=
      { toFun := relativeTerminal y
        linear := LinearMap.lsmul ℂ ℂ y
        map_vadd' := by
          intro p v
          change y * (1 + (v + p)) = y * v + y * (1 + p)
          ring }
    let hi := YeChenExp.relativeTerminal_inverse y hy
    AffineEquiv.ofBijective (show Bijective A from ⟨hi.1.injective, hi.2.surjective⟩)

private theorem terminalAffine_apply {y : ℂ} (hy : y ≠ 0) :
    (terminalAffine y : ℂ → ℂ) = relativeTerminal y := by
  unfold terminalAffine
  rw [dite_eq_right hy]
  rfl

private theorem terminalAffine_symm {y : ℂ} (hy : y ≠ 0) :
    ((terminalAffine y).symm : ℂ → ℂ) = relativeTerminalInv y := by
  funext z
  have h := congrFun (terminalAffine_apply hy) ((terminalAffine y).symm z)
  rw [AffineEquiv.apply_symm_apply] at h
  exact ((YeChenExp.relativeTerminal_inverse y hy).1 _).symm.trans
    (congrArg (relativeTerminalInv y) h.symm)

/-- Apply recognition in one history at the lag selected by the two
histories. The forward limit in this terminal chart is the recognition input. -/
private theorem recognize_terminal {c : ℂ} {Γ : Set ℂ}
    {x : (ℕ × ℕ) → ℂ} {q : (ℕ × ℕ) → ℕ} {m : ℕ}
    {F : Filter (ℕ × ℕ)} {e : (ℕ × ℕ) → ℝ}
    {h : (ℕ × ℕ) → ℕ → ℂ → ℂ} {I D d : (ℕ × ℕ) → ℕ} {δ R : ℝ}
    (hc : c ≠ 0) (hΓ : PuzzleBoundary c Γ) (hδ : 0 < δ) (hR : 0 < R)
    (hcross : TerminalCrossing c Γ x q m F e h I D δ)
    (hdata : ∀ᶠ p in F, 0 < e p ∧ lagPoint c (x p) (q p) 0 ≠ 0 ∧
      PuzzleAdmissible c Γ (x p) (q p) m ∧ 0 < d p ∧ d p < I p ∧ d p ≤ D p) :
    let y p := lagPoint c (x p) (q p) 0
    let A p := affineForwardIterate c (d p) (relativeTerminal (y p)) (relativeTerminalInv (y p))
    let H p := affineInverseBranch (relativeTerminalInv (y p)) (h p (d p))
    TendstoUniformlyOn (fun p z => A p ((e p : ℂ) * z) / (e p : ℂ))
      id F (Metric.closedBall 0 R) →
    ∃ s > 0,
      CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s)
        (fun p z => H p ((e p : ℂ) * z) / (e p : ℂ)) id ∧
      ∀ᶠ p in F, ∀ j ≤ I p - d p,
        EqOn (h p (j + d p)) (h p j ∘ H p) (disk 0 (s * e p)) := by
  intro y A H hA
  let τ p := terminalAffine (y p)
  have hτ : ∀ᶠ p in F, (τ p : ℂ → ℂ) = relativeTerminal (y p) ∧
       ((τ p).symm : ℂ → ℂ) = relativeTerminalInv (y p) :=
    hdata.mono fun p hp => ⟨terminalAffine_apply hp.2.1, terminalAffine_symm hp.2.1⟩
  have hscaled {j : (ℕ × ℕ) → ℕ} :
      (fun p z => normalizedBranch (τ p) (h p) (j p) ((e p : ℂ) * z) / (e p : ℂ))
        =ᶠ[F] (fun p z => affineInverseBranch (relativeTerminalInv (y p))
          (h p (j p)) ((e p : ℂ) * z) / (e p : ℂ)) := by
    filter_upwards [hτ] with p hp
    funext z
    simp only [normalizedBranch, affineInverseBranch, hp.2]
  have hforward :
      (fun p z => affineForwardIterate c (d p) (τ p) (τ p).symm ((e p : ℂ) * z) / (e p : ℂ))
        =ᶠ[F] (fun p z => A p ((e p : ℂ) * z) / (e p : ℂ)) := by
    filter_upwards [hτ] with p hp
    simp only [A, hp.1, hp.2]
  have hne : ∃ z w, Exp.f c z ≠ Exp.f c w := by
    use 0, 1
    simp only [Exp.f, Complex.exp_zero, mul_one]
    intro heq
    have he := mul_left_cancel₀ hc (show c * 1 = c * Complex.exp (1 : ℂ) by simpa using heq)
    have hreal := congrArg Complex.re he
    simp only [← Complex.ofReal_one, Complex.ofReal_re] at hreal
    exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne hreal
  have hdiff : Differentiable ℂ (Exp.f c) :=
    fun z => (YeChenExp.hasDerivAt_f c z).differentiableAt
  have hgood :
      ∀ᶠ p in F, 0 < e p ∧ PuzzleAdmissible c Γ (x p) (q p) m ∧
        PuzzleActive c Γ (x p) (q p) m (I p) ∧
        PuzzleActive c Γ (x p) (q p) m (I p + D p) ∧
        0 < D p ∧ 1 ≤ d p ∧ d p < I p ∧
        IsAffineInverseHistory (Exp.f c) (τ p) ((2 * δ) * e p) (I p + D p) (h p) ∧
        (∀ j ≤ I p + D p, h p j 0 = lagPoint c (x p) (q p) j ∧
          MapsTo (h p j) (disk 0 ((2 * δ) * e p)) (lagPiece c Γ (x p) (q p) m j)) ∧
        ∀ j ≤ I p, EqOn (h p (j + D p))
          (h p j ∘ normalizedBranch (τ p) (h p) (D p)) (disk 0 (δ * e p)) := by
    filter_upwards [hcross.1, hdata, hτ] with p hP hp ht
    obtain ⟨_, hpD, _, hI, hID, _, _, _, _, hzero, hinv, hcoh, hshift⟩ := hP
    refine ⟨hp.1, hp.2.2.1, hI, hID, hpD, hp.2.2.2.1, hp.2.2.2.2.1, ?_, ?_, ?_⟩
    · exact ⟨hdiff, hne, mul_pos (mul_pos two_pos hδ) hp.1, ⟨fun j hj => (hinv j hj).2.2.1, hcoh⟩,
        fun z _ => congrFun (hzero.trans ht.1.symm) z⟩
    · exact fun j hj => ⟨(hinv j hj).2.1, (hinv j hj).2.2.2.1⟩
    · simpa only [normalizedBranch, affineInverseBranch, ht.2] using hshift
  have huniform := (Metric.tendstoUniformlyOn_iff.mp hcross.2.2.1)
  have hknown :
      CompactConvergesOn F (fun _ => disk 0 δ) (disk 0 δ)
        (fun p z => normalizedBranch (τ p) (h p) (D p) ((e p : ℂ) * z) / (e p : ℂ)) id :=
    compact_of_uniform_closedBall le_rfl (by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [huniform ε hε, hscaled (j := D)] with p hp heq z hz
      exact (congrArg (dist (id z)) (congrFun heq z)).trans_lt (hp z hz))
  have hshort : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R)
      (fun p z => affineForwardIterate c (d p) (τ p) (τ p).symm ((e p : ℂ) * z) / (e p : ℂ)) id :=
    compact_of_uniform_closedBall le_rfl (by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hA ε hε, hforward] with p hp heq z hz
    exact (congrArg (dist (id z)) (congrFun heq z)).trans_lt (hp z hz))
  obtain ⟨s, hs, hlim, hresult⟩ :=
    YeChenExp.recognize_shorter_inverse_branch F c Γ x q (fun _ => m) I D d e τ h (2 * δ) δ
      hΓ (by positivity) hδ hgood hknown (Or.inr ⟨hdata.mono fun _ hp => hp.2.2.2.2.2, R, hR, hshort⟩)
  refine ⟨s, hs, ?_, ?_⟩
  · intro K hK hsub
    obtain ⟨hdom, hunif⟩ := hlim hK hsub
    refine ⟨hdom, Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif ε hε, hscaled (j := d)]
      with p hp heq z hz
    exact (congrArg (dist (id z)) (congrFun heq z)).symm.trans_lt (hp z hz)
  · filter_upwards [hresult, hτ] with p hp htp
    simpa only [H, normalizedBranch, affineInverseBranch, htp.2] using hp.1


private noncomputable def rescalePhysical (r : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  g ((r : ℂ) * z) / (r : ℂ)

private noncomputable def terminalScale (y : ℂ) (e : ℝ) (g : ℂ → ℂ) (z : ℂ) : ℂ :=
  relativeTerminalInv y (g (relativeTerminal y ((e : ℂ) * z))) / (e : ℂ)

private theorem common_scale_eq {r e : ℝ} {y w a : ℂ} (hr : r ≠ 0) (he : e ≠ 0)
    (ha : a ≠ 0) (hy : y = (r : ℂ) * a) (g : ℂ → ℂ) (z : ℂ) :
    (rescalePhysical r g (w + (e : ℂ) * z) - w) / (e : ℂ) =
      (terminalScale y e g ((w - a) / ((e : ℂ) * a) + a⁻¹ * z) -
        (w - a) / ((e : ℂ) * a)) / a⁻¹ := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  subst y
  unfold rescalePhysical terminalScale relativeTerminal relativeTerminalInv
  rw [show (r : ℂ) * a * (1 + (e : ℂ) * ((w - a) / ((e : ℂ) * a) + a⁻¹ * z)) =
      (r : ℂ) * (w + (e : ℂ) * z) by field_simp; ring]
  field_simp
  ring

private theorem terminal_scale_eq {r e : ℝ} {y w a : ℂ} (hr : r ≠ 0) (he : e ≠ 0)
    (ha : a ≠ 0) (hy : y = (r : ℂ) * a) (g : ℂ → ℂ) (z : ℂ) :
    terminalScale y e g z =
      (((rescalePhysical r g (w + (e : ℂ) * ((a - w) / (e : ℂ) + a * z)) - w) /
        (e : ℂ)) - (a - w) / (e : ℂ)) / a := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  subst y
  unfold rescalePhysical terminalScale relativeTerminal relativeTerminalInv
  rw [show (r : ℂ) * (w + (e : ℂ) * ((a - w) / (e : ℂ) + a * z)) =
      (r : ℂ) * a * (1 + (e : ℂ) * z) by field_simp; ring]
  field_simp
  ring

private theorem norm_bounds_of_limit {ι : Type*} {F : Filter ι} {s : ι → ℂ}
    {s₀ : ℂ} (hs : s₀ ≠ 0) (hlim : Tendsto s F (𝓝 s₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ p in F, ‖s p‖ ≤ M ∧ 1 / M ≤ ‖s p‖ := by
  let M := max (‖s₀‖ + 1) (2 / ‖s₀‖)
  have hs₀ : 0 < ‖s₀‖ := norm_pos_iff.mpr hs
  have hM : 0 < M := (by positivity : 0 < ‖s₀‖ + 1).trans_le (le_max_left _ _)
  refine ⟨M, hM, ?_⟩
  filter_upwards [hlim.norm.eventually (eventually_lt_nhds (lt_add_of_pos_right _ zero_lt_one)),
    hlim.norm.eventually (eventually_gt_nhds (by linarith : ‖s₀‖ / 2 < ‖s₀‖))]
    with p h₁ h₂
  refine ⟨h₁.le.trans (le_max_left _ _), ?_⟩
  have hM' : 2 / ‖s₀‖ ≤ M := le_max_right _ _
  have hbound : 1 / M ≤ ‖s₀‖ / 2 := by
    apply (div_le_iff₀ hM).mpr
    have h2 := (div_le_iff₀ hs₀).mp hM'
    linarith only [h2]
  exact hbound.trans h₂.le

private theorem uniform_to_common_chart {F : Filter (ℕ × ℕ)} {r e : (ℕ × ℕ) → ℝ}
    {y a : (ℕ × ℕ) → ℂ} {w : ℂ} {g : (ℕ × ℕ) → ℂ → ℂ} {R : ℝ}
    (hw : w ≠ 0) (hR : 0 < R) (he : Tendsto e F (𝓝 0))
    (ha : (fun p => a p - w) =o[F] e)
    (hdata : ∀ᶠ p in F, r p ≠ 0 ∧ 0 < e p ∧ y p = (r p : ℂ) * a p)
    (hG : TendstoUniformlyOn (fun p => terminalScale (y p) (e p) (g p))
      id F (Metric.closedBall 0 R)) :
    ∃ ρ > 0, TendstoUniformlyOn (widthChartMap w e (fun p => rescalePhysical (r p) (g p)))
      id F (Metric.closedBall 0 ρ) := by
  have hmark := tendsto_mark_of_littleO he ha
  have ht₀ := scaled_mark_tendsto_zero ha
  have ht : Tendsto (fun p => (w - a p) / ((e p : ℂ) * a p)) F (𝓝 0) := by
    have H := ht₀.neg.div hmark hw
    change Tendsto (fun p => (-((a p - w) / (e p : ℂ))) / a p) F (𝓝 ((-0) / w)) at H
    simpa only [zero_div, neg_zero, ← neg_div, neg_sub, div_div] using H
  have hnonzero := hmark.eventually (isOpen_compl_singleton.mem_nhds (show w ∈ ({0} : Set ℂ)ᶜ from hw))
  obtain ⟨M, hM, hMbound⟩ := norm_bounds_of_limit (inv_ne_zero hw) (hmark.inv₀ hw)
  have hcoords : ∀ᶠ p in F, ‖(w - a p) / ((e p : ℂ) * a p)‖ ≤ R / 2 ∧
      ‖(a p)⁻¹‖ ≤ M ∧ 1 / M ≤ ‖(a p)⁻¹‖ := by
    filter_upwards [ht.norm.eventually (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < R / 2)),
      hMbound] with p hp hMp
    exact ⟨hp, hMp⟩
  have hu := uniform_affine_change hR hM hcoords hG
  refine ⟨R / (2 * M), by positivity, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, hdata, hnonzero]
    with p hp hd hn z hz
  rw [widthChartMap, common_scale_eq hd.1 hd.2.1.ne' hn hd.2.2]
  exact hp z hz

private theorem uniform_to_terminal_chart {F : Filter (ℕ × ℕ)} {r e : (ℕ × ℕ) → ℝ}
    {y a : (ℕ × ℕ) → ℂ} {w : ℂ} {g : (ℕ × ℕ) → ℂ → ℂ} {R : ℝ}
    (hw : w ≠ 0) (hR : 0 < R) (he : Tendsto e F (𝓝 0))
    (ha : (fun p => a p - w) =o[F] e)
    (hdata : ∀ᶠ p in F, r p ≠ 0 ∧ 0 < e p ∧ y p = (r p : ℂ) * a p)
    (hG : TendstoUniformlyOn (widthChartMap w e (fun p => rescalePhysical (r p) (g p)))
      id F (Metric.closedBall 0 R)) :
    ∃ ρ > 0, TendstoUniformlyOn (fun p => terminalScale (y p) (e p) (g p))
      id F (Metric.closedBall 0 ρ) := by
  have hmark := tendsto_mark_of_littleO he ha
  have ht := scaled_mark_tendsto_zero ha
  have hnonzero := hmark.eventually (isOpen_compl_singleton.mem_nhds (show w ∈ ({0} : Set ℂ)ᶜ from hw))
  obtain ⟨M, hM, hMbound⟩ := norm_bounds_of_limit hw hmark
  have hcoords : ∀ᶠ p in F, ‖(a p - w) / (e p : ℂ)‖ ≤ R / 2 ∧
      ‖a p‖ ≤ M ∧ 1 / M ≤ ‖a p‖ := by
    filter_upwards [ht.norm.eventually (eventually_le_nhds (by rw [norm_zero]; positivity : ‖(0 : ℂ)‖ < R / 2)),
      hMbound] with p hp hMp
    exact ⟨hp, hMp⟩
  have hu := uniform_affine_change hR hM hcoords hG
  refine ⟨R / (2 * M), by positivity, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε, hdata, hnonzero]
    with p hp hd hn z hz
  rw [terminal_scale_eq hd.1 hd.2.1.ne' hn hd.2.2]
  exact hp z hz


/-- Obtain both crossings with the same positive orbit floor and the same
width scale. -/
private theorem prepare_crossings
    (hInf : Specs.YeChenExp.LInfimum.markedWidthInfimum_type)
    (hSecond : Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type)
    (hSmall : Specs.YeChenExp.LSmallCrossing.smallCrossing_type) :
  ∀ {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U V : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ},
    MRegime.MRegime c μ → PuzzleBoundary c Γ → IsScale U r →
    FirstEntrySource c Γ μ E → IsEntryRadius c U r α →
    IsEntryDistributionLimit c U r α E ν →
    ∀ (m : ℕ) {w : ℂ} {x : ℕ → ℂ},
      IsMarkedEntrySequence c U r α E ν w x →
      ∀ (T : ℕ × ℕ → ℕ),
        let l := freeFilter U
        let F := jointFilter (freeFilter V) l
        let X (p : ℕ × ℕ) := x p.2
        let Q (p : ℕ × ℕ) := orbitFirstEntryTime c r α p.2 (X p)
        let W p := relativeWidth c Γ (X p) (Q p) m
        let e p := W p (T p)
        let a p := rescaledLagPoint c (X p) (r p.2) (Q p) 0
        (∀ h, (fun n => T (h, n)) ∈ effectiveTimes c U r ∧
          ∀ᶠ n in l, 1 ≤ T (h, n) ∧ T (h, n) ≤ Q (h, n)) →
        Tendsto e F (𝓝 0) →
        ∀ (q : ℕ × ℕ → ℕ) (x' : ℕ × ℕ → ℂ) (b : ℝ),
          (∀ p, x' p ∈ E) → 0 < b →
          let a' p := rescaledLagPoint c (x' p) (r p.2) (q p) 0
          let W' p := relativeWidth c Γ (x' p) (q p) m
          (fun p => a' p - w) =o[F] e →
          (∀ᶠ p in F, ∀ i ≤ q p, b * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) →
          (∀ᶠ p in F, 0 < e p) ∧ (fun p => a p - w) =o[F] e ∧
          (fun p => W p (Q p)) =o[F] e ∧ (fun p => W' p (q p)) =o[F] e ∧
          (∀ᶠ p in F,
            PuzzleAdmissible c Γ (X p) (Q p) m ∧ PuzzleAdmissible c Γ (x' p) (q p) m ∧
            (∀ i, 1 ≤ i → i ≤ Q p →
              min b (α / 2) * r p.2 ≤ ‖lagPoint c (X p) (Q p) i‖) ∧
            (∀ i, 1 ≤ i → i ≤ q p →
              min b (α / 2) * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖)) ∧
          ∃ (h h' : (ℕ × ℕ) → ℕ → ℂ → ℂ)
            (I₁ D₁ I₂ D₂ : (ℕ × ℕ) → ℕ) (δ₁ δ₂ : ℝ), 0 < δ₁ ∧ 0 < δ₂ ∧
            TerminalCrossing c Γ X Q m F e h I₁ D₁ δ₁ ∧
            TerminalCrossing c Γ x' q m F e h' I₂ D₂ δ₂ := by
  intro c Γ E μ U V r α ν hReg hΓ hr hE hα hν m w x hx T l F X Q W e a hT he q x' b hx' hb
    a' W' ha' hav
  obtain ⟨hpos, ha, hW, hW', hq⟩ :=
    terminal_width_bounds hInf hSecond hReg hΓ hr hE hα hν m hx T hx' hb hT he ha' hav
  have hαpos : 0 < α := zero_lt_one.trans hα.1.1
  have hmin : 0 < min b (α / 2) := lt_min hb (by positivity)
  have hQ : ∀ᶠ p in F, 1 ≤ Q p := eventually_rows fun k =>
    Eventually.of_forall fun n => (YeChenExp.firstEntryTime hE hr hα n (x n) (hx.2.1 n)).1
  have hfloor : ∀ᶠ p in F, ∀ i, 1 ≤ i → i ≤ Q p →
      α * r p.2 ≤ ‖lagPoint c (X p) (Q p) i‖ :=
    eventually_rows (fun _ => marked_lag_floor hReg.1.1 hr hE hα hx.2.1)
  have hcontrol : ∀ᶠ p in F,
      PuzzleAdmissible c Γ (X p) (Q p) m ∧ PuzzleAdmissible c Γ (x' p) (q p) m ∧
      (∀ i, 1 ≤ i → i ≤ Q p →
        min b (α / 2) * r p.2 ≤ ‖lagPoint c (X p) (Q p) i‖) ∧
      (∀ i, 1 ≤ i → i ≤ q p →
        min b (α / 2) * r p.2 ≤ ‖lagPoint c (x' p) (q p) i‖) := by
    filter_upwards [hfloor, hav] with p hp hp'
    refine ⟨source_admissible hE (hx.2.1 p.2) (Q p) m,
      source_admissible hE (hx' p) (q p) m, ?_, ?_⟩
    · intro i hi hiQ
      have hle : min b (α / 2) ≤ α := (min_le_right _ _).trans (by linarith)
      exact (mul_le_mul_of_nonneg_right hle (hr.1 p.2).le).trans (hp i hi hiQ)
    · intro i _ hiq
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hr.1 p.2).le).trans (hp' i hiq)
  have hwQ := eventual_terminal_below_quarter hW hpos
  have hwq := eventual_terminal_below_quarter hW' hpos
  have hhist : ∀ᶠ p in F, 1 ≤ Q p ∧ PuzzleAdmissible c Γ (X p) (Q p) m ∧
      0 < e p ∧ W p (Q p) < e p / 4 ∧
      ∀ j, 1 ≤ j → j ≤ Q p → min b (α / 2) * r p.2 ≤ ‖lagPoint c (X p) (Q p) j‖ := by
    filter_upwards [hQ, hcontrol, hpos, hwQ] with p hp hcp hep hw
    exact ⟨hp, hcp.1, hep, hw, hcp.2.2.1⟩
  have hhist' : ∀ᶠ p in F, 1 ≤ q p ∧ PuzzleAdmissible c Γ (x' p) (q p) m ∧
      0 < e p ∧ W' p (q p) < e p / 4 ∧
      ∀ j, 1 ≤ j → j ≤ q p → min b (α / 2) * r p.2 ≤ ‖lagPoint c (x' p) (q p) j‖ := by
    filter_upwards [hq.eventually_ge_atTop 1, hcontrol, hpos, hwq] with p hp hcp hep hw
    exact ⟨hp, hcp.2.1, hep, hw, hcp.2.2.2⟩
  obtain ⟨h, I₁, D₁, δ₁, hδ₁, H₁⟩ :=
    terminal_crossing hSmall hReg hΓ hr hE hα hν hx.1 m hmin hhist (tendsto_mark_of_littleO he ha) he
  obtain ⟨h', I₂, D₂, δ₂, hδ₂, H₂⟩ :=
    terminal_crossing hSmall hReg hΓ hr hE hα hν hx.1 m hmin hhist' (tendsto_mark_of_littleO he ha') he
  exact ⟨hpos, ha, hW, hW', hcontrol, h, h', I₁, D₁, I₂, D₂, δ₁, δ₂, hδ₁, hδ₂, H₁, H₂⟩


open private inverse_on_inner_disk from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CPropagate

private theorem uniform_of_compact_smaller {ι : Type*} {F : Filter ι} {G : ι → ℂ → ℂ}
    {R ρ : ℝ} (hρ : ρ < R)
    (h : CompactConvergesOn F (fun _ => disk 0 R) (disk 0 R) G id) :
    TendstoUniformlyOn G id F (Metric.closedBall 0 ρ) :=
  (h (isCompact_closedBall _ _) (fun _ hz => Metric.mem_ball.mpr
    ((Metric.mem_closedBall.mp hz).trans_lt hρ))).2

private theorem eventual_displacement {F : Filter (ℕ × ℕ)} {w : ℂ}
    {e : (ℕ × ℕ) → ℝ} {G : (ℕ × ℕ) → ℂ → ℂ} {R ε : ℝ}
    (he : ∀ᶠ p in F, 0 < e p) (hε : 0 < ε)
    (h : TendstoUniformlyOn (widthChartMap w e G) id F (Metric.closedBall 0 R)) :
    ∀ᶠ p in F, ∀ z ∈ disk w (R * e p), ‖G p z - z‖ ≤ ε * e p := by
  filter_upwards [he, Metric.tendstoUniformlyOn_iff.mp h ε hε] with p hep hp z hz
  let t := (z - w) / (e p : ℂ)
  have hmem : t ∈ Metric.closedBall 0 R := by
    apply mem_closedBall_zero_iff.mpr
    change ‖(z - w) / (e p : ℂ)‖ ≤ R
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep]
    exact (div_le_iff₀ hep).mpr (by
      simpa only [Base.disk, Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hz).le)
  have hE : (e p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hep.ne'
  have ht : w + (e p : ℂ) * t = z := by
    change w + (e p : ℂ) * ((z - w) / (e p : ℂ)) = z
    rw [mul_div_cancel₀ _ hE]
    ring
  have hD := hp t hmem
  rw [dist_comm, dist_eq_norm, id_eq, widthChartMap, ht] at hD
  change ‖(G p z - w) / (e p : ℂ) - (z - w) / (e p : ℂ)‖ < ε at hD
  rw [← sub_div] at hD
  have hEq : G p z - w - (z - w) = G p z - z := by ring
  rw [hEq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep] at hD
  exact ((div_lt_iff₀ hep).mp hD).le

private theorem common_inverse_agrees {F : Filter (ℕ × ℕ)} {w : ℂ}
    {e : (ℕ × ℕ) → ℝ} {G₁ G₂ A : (ℕ × ℕ) → ℂ → ℂ} {R : ℝ}
    (hR : 0 < R) (he : ∀ᶠ p in F, 0 < e p)
    (hG₁ : TendstoUniformlyOn (widthChartMap w e G₁) id F (Metric.closedBall 0 R))
    (hG₂ : TendstoUniformlyOn (widthChartMap w e G₂) id F (Metric.closedBall 0 R))
    (hdata : ∀ᶠ p in F, let B := disk w (R * e p)
      UnivalentOn B (G₁ p) ∧ EqOn (A p ∘ G₁ p) id B ∧ EqOn (A p ∘ G₂ p) id B) :
    ∀ᶠ p in F, EqOn (G₁ p) (G₂ p) (disk w ((R / 4) * e p)) := by
  have hε : 0 < R / 100 := by positivity
  filter_upwards [he, hdata, eventual_displacement he hε hG₁,
    eventual_displacement he hε hG₂] with p hep hp h₁ h₂
  have han : AnalyticOnNhd ℂ (G₁ p) (disk w (R * e p)) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hp.1.1.2 z hz).differentiableWithinAt)
      Metric.isOpen_ball
  have h₁' : ∀ z ∈ disk w (R * e p), ‖G₁ p z - z‖ ≤ R * e p / 100 := by
    intro z hz
    simpa only [show R * e p / 100 = R / 100 * e p by ring] using h₁ z hz
  have hinj := (inverse_on_inner_disk (mul_pos hR hep) han hp.1.2 h₁' (fun z hz =>
    hp.2.1 hz)).1
  intro z hz
  have hzB : z ∈ disk w (R * e p) := Metric.ball_subset_ball (by nlinarith) hz
  have hclose {g : ℂ → ℂ} (hg : ‖g z - z‖ ≤ R / 100 * e p) :
      g z ∈ Metric.ball w (7 * (R * e p) / 8) := by
    apply Metric.mem_ball.mpr
    have ht := dist_triangle (g z) z w
    rw [dist_eq_norm (g z) z] at ht
    have hz' := Metric.mem_ball.mp hz
    linarith only [ht, hg, hz', mul_pos hR hep]
  exact hinj (hclose (h₁ z hzB)) (hclose (h₂ z hzB)) ((hp.2.1 hzB).trans (hp.2.2 hzB).symm)


private theorem common_disk_in_terminal {F : Filter (ℕ × ℕ)} {r e : (ℕ × ℕ) → ℝ}
    {y a : (ℕ × ℕ) → ℂ} {w : ℂ} {s : ℝ}
    (hw : w ≠ 0) (hs : 0 < s) (he : Tendsto e F (𝓝 0))
    (ha : (fun p => a p - w) =o[F] e)
    (hdata : ∀ᶠ p in F, r p ≠ 0 ∧ 0 < e p ∧ y p = (r p : ℂ) * a p) :
    ∃ ρ > 0, ∀ᶠ p in F, a p ∈ disk w (ρ * e p) ∧
      MapsTo (fun z => relativeTerminalInv (y p) ((r p : ℂ) * z))
        (disk w (ρ * e p)) (disk 0 (s * e p)) := by
  let ρ := s * ‖w‖ / 4
  have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  refine ⟨ρ, hρ, ?_⟩
  have ha' := (tendsto_mark_of_littleO he ha).norm.eventually
    (eventually_gt_nhds (by linarith : ‖w‖ / 2 < ‖w‖))
  filter_upwards [hdata, ha', ha.bound (show 0 < ρ / 2 by positivity)] with p hd hp hdist
  have hdist' : ‖a p - w‖ ≤ (ρ / 2) * e p := by
    simpa only [Real.norm_eq_abs, abs_of_pos hd.2.1] using hdist
  have ha₀ : 0 < ‖a p‖ := by linarith
  refine ⟨Metric.mem_ball.mpr ?_, ?_⟩
  · rw [dist_eq_norm]
    linarith [mul_pos hρ hd.2.1]
  · intro z hz
    have heq : relativeTerminalInv (y p) ((r p : ℂ) * z) = (z - a p) / a p := by
      have hr₀ := Complex.ofReal_ne_zero.mpr hd.1
      rw [relativeTerminalInv, hd.2.2]
      field_simp [norm_pos_iff.mp ha₀]
    apply mem_ball_zero_iff.mpr
    change ‖relativeTerminalInv (y p) ((r p : ℂ) * z)‖ < s * e p
    rw [heq, norm_div]
    apply (div_lt_iff₀ ha₀).mpr
    have hz' := Metric.mem_ball.mp hz
    have ht := dist_triangle z w (a p)
    rw [dist_eq_norm z (a p), dist_comm w (a p), dist_eq_norm (a p) w] at ht
    have hfac : 2 * ρ = s * (‖w‖ / 2) := by dsimp [ρ]; ring
    calc
      ‖z - a p‖ ≤ dist z w + ‖a p - w‖ := ht
      _ < 2 * ρ * e p := by linarith [mul_pos hρ hd.2.1]
      _ ≤ s * e p * ‖a p‖ := by
        rw [hfac, mul_comm s (‖w‖ / 2), mul_assoc]
        exact mul_le_mul_of_nonneg_right hp.le (mul_nonneg hs.le hd.2.1.le) |>.trans_eq (by ring)

private theorem terminal_scale_branch {y : ℂ} {e : ℝ} (hy : y ≠ 0) (h : ℂ → ℂ) :
    terminalScale y e (h ∘ relativeTerminalInv y) =
      fun z => affineInverseBranch (relativeTerminalInv y) h ((e : ℂ) * z) / (e : ℂ) := by
  funext z
  unfold terminalScale affineInverseBranch
  simp only [comp_apply, (YeChenExp.relativeTerminal_inverse y hy).1 _]

private theorem transport_branches {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ}
    {x : (ℕ × ℕ) → ℂ} {q : (ℕ × ℕ) → ℕ} {m : ℕ}
    {p : ℕ × ℕ} {h : ℕ → ℂ → ℂ} {L : ℕ} {w : ℂ} {R s : ℝ}
    (hr : r p.2 ≠ 0)
    (hy : lagPoint c (x p) (q p) 0 ≠ 0) :
    let a := rescaledLagPoint c (x p) (r p.2) (q p) 0
    let y := lagPoint c (x p) (q p)
    let τ := relativeTerminal (y 0)
    let inv := relativeTerminalInv (y 0)
    let ψ := fun z => inv ((r p.2 : ℂ) * z)
    let γ := fun j => rescalePhysical (r p.2) (h j ∘ inv)
    let B := disk w R
    MapsTo ψ B (disk 0 s) →
    h 0 = τ →
    (∀ j ≤ L, IsLagInverse c (lagPiece c Γ (x p) (q p) m j) j (y j) τ s (h j)) →
    (∀ j ≤ L, ∀ t ≤ j, EqOn ((Exp.f c)^[j - t] ∘ h j) (h t) (disk 0 s)) →
    γ 0 = id ∧
    ∀ j ≤ L,
      UnivalentOn B (γ j) ∧ γ j a = rescaledLagPoint c (x p) (r p.2) (q p) j ∧
      MapsTo (fun z => (r p.2 : ℂ) * γ j z) B (lagPiece c Γ (x p) (q p) m j) ∧
      ∀ t ≤ j, EqOn (pairIterate c r p (j - t) ∘ γ j) (γ t) B := by
  intro a y τ inv ψ γ B hmaps hzero hinv hcoh
  have hrC := Complex.ofReal_ne_zero.mpr hr
  have hτ := YeChenExp.relativeTerminal_inverse (y 0) hy
  have hbranch (j : ℕ) (z : ℂ) : γ j z = h j (ψ z) / (r p.2 : ℂ) := rfl
  have hpoint (j : ℕ) (z : ℂ) : (r p.2 : ℂ) * γ j z = h j (ψ z) := by
    rw [hbranch, mul_div_cancel₀ _ hrC]
  refine ⟨?_, ?_⟩
  · funext z
    rw [hbranch, hzero, show τ (ψ z) = (r p.2 : ℂ) * z from hτ.2 _, mul_comm (r p.2 : ℂ)]
    exact mul_div_cancel_right₀ z hrC
  · intro j hj
    obtain ⟨_, hmark, hu, hp, _⟩ := hinv j hj
    have hψ : Differentiable ℂ ψ := by
      dsimp only [ψ, inv, relativeTerminalInv]
      fun_prop
    have hψinj : Injective ψ := fun z t heq =>
      mul_left_cancel₀ hrC (hτ.2.injective heq)
    have hDa : ψ a = 0 := by
      change relativeTerminalInv (y 0) ((r p.2 : ℂ) * (y 0 / (r p.2 : ℂ))) = 0
      rw [mul_div_cancel₀ _ hrC]
      simp [relativeTerminalInv]
    refine ⟨⟨⟨Metric.isOpen_ball, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · intro z hz
      exact ((hu.1.2 _ (hmaps hz)).comp z (hψ z)).div_const _
    · intro z hz t ht hEq
      apply hψinj
      apply hu.2 (hmaps hz) (hmaps ht)
      exact (hpoint j z).symm.trans ((congrArg ((r p.2 : ℂ) * ·) hEq).trans (hpoint j t))
    · rw [hbranch, hDa, hmark]
      rfl
    · intro z hz
      simpa only [hpoint] using hp (hmaps hz)
    · intro t ht z hz
      have hEq := hcoh j hj t ht (hmaps hz)
      change (Exp.f c)^[j - t] (h j (ψ z)) = h t (ψ z) at hEq
      change (Exp.f c)^[j - t] ((r p.2 : ℂ) * γ j z) / (r p.2 : ℂ) = γ t z
      rw [hpoint, hEq, hbranch]

private theorem transport_shift {r : ℝ} {y : ℂ} {h : ℕ → ℂ → ℂ}
    {j d : ℕ} {B : Set ℂ} {s : ℝ} (hr : r ≠ 0) :
    let inv := relativeTerminalInv y
    let ψ := fun z => inv ((r : ℂ) * z)
    let γ := fun k => rescalePhysical r (h k ∘ inv)
    MapsTo ψ B (disk 0 s) →
    EqOn (h (j + d)) (h j ∘ affineInverseBranch inv (h d)) (disk 0 s) →
    EqOn (γ (j + d)) (γ j ∘ γ d) B := by
  intro inv ψ γ hmap H z hz
  have hrC := Complex.ofReal_ne_zero.mpr hr
  have hEq := H (hmap hz)
  change h (j + d) (ψ z) = h j (inv (h d (ψ z))) at hEq
  change h (j + d) (ψ z) / (r : ℂ) = h j (inv ((r : ℂ) * (h d (ψ z) / (r : ℂ)))) / (r : ℂ)
  rw [mul_div_cancel₀ _ hrC, hEq]


private noncomputable def planeBranch (c : ℂ) (r : ℕ → ℝ) (x : (ℕ × ℕ) → ℂ)
    (q : (ℕ × ℕ) → ℕ) (h : (ℕ × ℕ) → ℕ → ℂ → ℂ) (p : ℕ × ℕ) (j : ℕ) : ℂ → ℂ :=
  rescalePhysical (r p.2) (h p j ∘ relativeTerminalInv (lagPoint c (x p) (q p) 0))

private theorem uniform_congr_eventually {ι : Type*} {F : Filter ι} {G H : ι → ℂ → ℂ}
    {S : Set ℂ} (h : G =ᶠ[F] H) (hG : TendstoUniformlyOn G id F S) :
    TendstoUniformlyOn H id F S := by
  rw [Metric.tendstoUniformlyOn_iff] at hG ⊢
  intro ε hε
  filter_upwards [h, hG ε hε] with p hp hdist
  simpa only [hp] using hdist

private theorem chart_data {F : Filter (ℕ × ℕ)} {r : ℕ → ℝ}
    {x : (ℕ × ℕ) → ℂ} {q : (ℕ × ℕ) → ℕ} {c w : ℂ} {e : (ℕ × ℕ) → ℝ}
    (hr : ∀ n, 0 < r n) (hw : w ≠ 0) (he : Tendsto e F (𝓝 0))
    (hpos : ∀ᶠ p in F, 0 < e p)
    (ha : (fun p => rescaledLagPoint c (x p) (r p.2) (q p) 0 - w) =o[F] e) :
    ∀ᶠ p in F, let y := lagPoint c (x p) (q p) 0
      let a := rescaledLagPoint c (x p) (r p.2) (q p) 0
      r p.2 ≠ 0 ∧ 0 < e p ∧ y = (r p.2 : ℂ) * a ∧ y ≠ 0 := by
  have hmark := tendsto_mark_of_littleO he ha
  have hnonzero := hmark.eventually (isOpen_compl_singleton.mem_nhds (show w ∈ ({0} : Set ℂ)ᶜ from hw))
  filter_upwards [hpos, hnonzero] with p hp ha'
  have hr₀ := (hr p.2).ne'
  have heq : lagPoint c (x p) (q p) 0 =
      (r p.2 : ℂ) * rescaledLagPoint c (x p) (r p.2) (q p) 0 := by
    rw [rescaledLagPoint, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀)]
  exact ⟨hr₀, hp, heq, heq ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr₀) ha'⟩

private theorem crossing_mono {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ}
    {m : ℕ} {w : ℂ} {F : Filter (ℕ × ℕ)} {e : (ℕ × ℕ) → ℝ}
    {x : (ℕ × ℕ) → ℂ} {q I D : (ℕ × ℕ) → ℕ}
    {γ : (ℕ × ℕ) → ℕ → ℂ → ℂ} {ρ s : ℝ}
    (h : CrossingBranches c Γ r m w F e x q I D γ ρ) (hs : 0 < s) (hle : s ≤ ρ)
    (he : ∀ᶠ p in F, 0 < e p)
    (ha : (fun p => rescaledLagPoint c (x p) (r p.2) (q p) 0 - w) =o[F] e) :
    CrossingBranches c Γ r m w F e x q I D γ s := by
  have hball : disk (0 : ℂ) s ⊆ disk 0 ρ := Metric.ball_subset_ball hle
  refine ⟨?_, h.2.1, ?_, ?_⟩
  · filter_upwards [he, h.1, ha.bound (show 0 < s / 2 by positivity)] with p hep hp hdist
    obtain ⟨hI, hD, hq, had, hact, hact', h₁, h₂, h₃, h₄, _, hz, hb⟩ := hp
    have hsub : disk w (s * e p) ⊆ disk w (ρ * e p) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hle hep.le)
    refine ⟨hI, hD, hq, had, hact, hact', h₁, h₂, h₃, h₄, ?_, hz, ?_⟩
    · apply Metric.mem_ball.mpr
      rw [dist_eq_norm]
      rw [Real.norm_eq_abs, abs_of_pos hep] at hdist
      linarith [mul_pos hs hep]
    · intro j hj
      obtain ⟨hjU, hjm, hjmap, hjcoh⟩ := hb j hj
      exact ⟨⟨⟨Metric.isOpen_ball, fun z hz => hjU.1.2 z (hsub hz)⟩, hjU.2.mono hsub⟩,
        hjm, hjmap.mono_left hsub, fun t ht => (hjcoh t ht).mono hsub⟩
  · intro K hK hk
    exact ⟨Eventually.of_forall (fun _ => hk), (h.2.2.1 hK (hk.trans hball)).2⟩
  · intro K hK hk
    exact ⟨Eventually.of_forall (fun _ => hk), (h.2.2.2 hK (hk.trans hball)).2⟩

/-- Move the branch family and both short inverse maps to the common
rescaled plane. -/
private theorem assemble_chart {c : ℂ} {Γ : Set ℂ} {r : ℕ → ℝ}
    {x : (ℕ × ℕ) → ℂ} {q I D d : (ℕ × ℕ) → ℕ} {m : ℕ} {w : ℂ}
    {F : Filter (ℕ × ℕ)} {e : (ℕ × ℕ) → ℝ} {h : (ℕ × ℕ) → ℕ → ℂ → ℂ}
    {δ s R : ℝ} (hw : w ≠ 0) (hδ : 0 < δ) (hs : 0 < s) (hR : 0 < R)
    (he : Tendsto e F (𝓝 0))
    (hcross : TerminalCrossing c Γ x q m F e h I D δ) :
    let y p := lagPoint c (x p) (q p) 0
    let a p := rescaledLagPoint c (x p) (r p.2) (q p) 0
    let H p j := affineInverseBranch (relativeTerminalInv (y p)) (h p j)
    let γ := planeBranch c r x q h
    (∀ᶠ p in F, r p.2 ≠ 0 ∧ 0 < e p ∧ y p = (r p.2 : ℂ) * a p ∧ y p ≠ 0) →
    (∀ᶠ p in F, PuzzleAdmissible c Γ (x p) (q p) m) →
    (fun p => a p - w) =o[F] e →
    TendstoUniformlyOn (widthChartMap w e (fun p => pairIterate c r p (D p)))
      id F (Metric.closedBall 0 R) →
    CompactConvergesOn F (fun _ => disk 0 s) (disk 0 s)
      (fun p z => H p (d p) ((e p : ℂ) * z) / (e p : ℂ)) id →
    (∀ᶠ p in F, ∀ j ≤ I p - d p, EqOn (h p (j + d p)) (h p j ∘ H p (d p)) (disk 0 (s * e p))) →
    ∃ ρ > 0, CrossingBranches c Γ r m w F e x q I D γ ρ ∧
      TendstoUniformlyOn (widthChartMap w e (fun p => γ p (d p))) id F (Metric.closedBall 0 ρ) ∧
      ∀ᶠ p in F, ∀ j ≤ I p - d p, EqOn (γ p (j + d p)) (γ p j ∘ γ p (d p)) (disk w (ρ * e p)) := by
  intro y a H γ hdata had ha hF hlim hshift
  have hreal : ∀ᶠ p in F, r p.2 ≠ 0 ∧ 0 < e p ∧ y p = (r p.2 : ℂ) * a p :=
    hdata.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hevt (J : (ℕ × ℕ) → ℕ) :
      (fun p z => H p (J p) ((e p : ℂ) * z) / (e p : ℂ)) =ᶠ[F]
        (fun p => terminalScale (y p) (e p) (h p (J p) ∘ relativeTerminalInv (y p))) :=
    hdata.mono fun p hp => (terminal_scale_branch hp.2.2.2 _).symm
  obtain ⟨ρD, hρD, hDlim⟩ :=
    uniform_to_common_chart hw hδ he ha hreal (uniform_congr_eventually (hevt D) hcross.2.2.1)
  obtain ⟨ρd, hρd, hdlim⟩ :=
    uniform_to_common_chart hw (show 0 < s / 2 by positivity) he ha hreal
      (uniform_congr_eventually (hevt d) (uniform_of_compact_smaller (by linarith : s / 2 < s) hlim))
  obtain ⟨ρB, hρB, hmaps⟩ :=
    common_disk_in_terminal hw (lt_min (by positivity : 0 < 2 * δ) hs) he ha hreal
  let ρ := min ρB (min ρD (min ρd R))
  have hρ : 0 < ρ := lt_min hρB (lt_min hρD (lt_min hρd hR))
  have hρ_B : ρ ≤ ρB := min_le_left _ _
  have hρ_D : ρ ≤ ρD := le_trans (min_le_right _ _) (min_le_left _ _)
  have hρ_d : ρ ≤ ρd := le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_R : ρ ≤ R := le_trans (min_le_right _ _) ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨ρ, hρ, ⟨?_, hcross.2.1, compact_of_uniform_closedBall hρ_D hDlim,
    compact_of_uniform_closedBall hρ_R hF⟩,
    hdlim.mono (Metric.closedBall_subset_closedBall hρ_d), ?_⟩
  · filter_upwards [hdata, hcross.1, had, hmaps, ha.bound (show 0 < ρ / 2 by positivity)]
      with p hp hC hAdm hmap hclose
    obtain ⟨hI, hD, hq, hact, hact', h₁, h₂, h₃, h₄, hzero, hinv, hcoh, _⟩ := hC
    have hsub : disk w (ρ * e p) ⊆ disk w (ρB * e p) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hρ_B hp.2.1.le)
    have hmap' := (hmap.2.mono_left hsub).mono_right
      (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hp.2.1.le))
    obtain ⟨hγzero, hγ⟩ := transport_branches hp.1 hp.2.2.2 hmap' hzero hinv hcoh
    refine ⟨hI, hD, hq.le, hAdm, hact, hact', h₁, h₂, h₃, h₄, ?_, hγzero, hγ⟩
    apply Metric.mem_ball.mpr
    rw [dist_eq_norm]
    rw [Real.norm_eq_abs, abs_of_pos hp.2.1] at hclose
    linarith [mul_pos hρ hp.2.1]
  · filter_upwards [hdata, hshift, hmaps] with p hp hP hmap j hj
    have hsub : disk w (ρ * e p) ⊆ disk w (ρB * e p) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hρ_B hp.2.1.le)
    have hmap' := (hmap.2.mono_left hsub).mono_right
      (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_right _ _) hp.2.1.le))
    exact transport_shift hp.1 hmap' (hP j hj)

open private B_bounds from MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.CWidthLoss

private theorem relativeWidth_antitone (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) :
    Antitone (relativeWidth c Γ x q m) := by
  intro i j hij
  unfold relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro k hk
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ico.mp hk
    exact Finset.mem_Ico.mpr ⟨hlo, hhi.trans_le hij⟩
  · intro k _
    exact (B_bounds (t := (CHeightDef.lagHeight c Γ x q m k).toReal) ENNReal.toReal_nonneg).1.le
  · intro k _ _
    exact (B_bounds (t := (CHeightDef.lagHeight c Γ x q m k).toReal) ENNReal.toReal_nonneg).2

end CommonShiftProof

namespace YeChenExp

open CommonShiftProof Specs.YeChenExp Specs.YeChenExp.LCommonShift

theorem commonShift_conditional
    (hInf : Specs.YeChenExp.LInfimum.markedWidthInfimum_type)
    (hSecond : Specs.YeChenExp.LSecondWidth.secondHistoryWidth_type)
    (hSmall : Specs.YeChenExp.LSmallCrossing.smallCrossing_type) :
    Specs.YeChenExp.LCommonShift.commonShift_type := by
  intro c Γ E μ U V r α ν hReg hΓ hr hE hα hν m w x hx T l F X Q W e a hT he q x' b hx' hb a' W' ha' hav
  obtain ⟨hepos, ha, hW, hW', hctrl, h₁, h₂, I₁, D₁, I₂, D₂, δ₁, δ₂, hδ₁, hδ₂, H₁, H₂⟩ :=
    prepare_crossings hInf hSecond hSmall hReg hΓ hr hE hα hν m hx T hT he q x' b hx' hb ha' hav
  refine ⟨hepos, ha, hW, hW', hctrl.mono (fun _ hp => hp.2.2), ?_⟩
  have hw : w ≠ 0 := by
    have hnorm := (entrySupportCircle hReg.1.1 hE hr hα hν).2.2.2 hx.1
    intro heq
    change ‖w‖ = α at hnorm
    have hαpos := zero_lt_one.trans hα.1.1
    rw [heq, norm_zero] at hnorm
    linarith
  let y₁ p := CPuzzleDef.lagPoint c (X p) (Q p) 0
  let y₂ p := CPuzzleDef.lagPoint c (x' p) (q p) 0
  have hdata₁ := chart_data hr.1 hw he hepos ha
  have hdata₂ := chart_data hr.1 hw he hepos ha'
  have hrel₁ : ∀ᶠ p in F, r p.2 ≠ 0 ∧ 0 < e p ∧ y₁ p = (r p.2 : ℂ) * a p :=
    hdata₁.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hrel₂ : ∀ᶠ p in F, r p.2 ≠ 0 ∧ 0 < e p ∧ y₂ p = (r p.2 : ℂ) * a' p :=
    hdata₂.mono fun _ hp => ⟨hp.1, hp.2.1, hp.2.2.1⟩
  have hf₁ : ∃ R > 0, TendstoUniformlyOn (widthChartMap w e (fun p => pairIterate c r p (D₁ p)))
      id F (Metric.closedBall 0 R) :=
    uniform_to_common_chart hw hδ₁ he ha hrel₁ (g := fun p => (Exp.f c)^[D₁ p]) H₁.2.2.2
  have hf₂ : ∃ R > 0, TendstoUniformlyOn (widthChartMap w e (fun p => pairIterate c r p (D₂ p)))
      id F (Metric.closedBall 0 R) :=
    uniform_to_common_chart hw hδ₂ he ha' hrel₂ (g := fun p => (Exp.f c)^[D₂ p]) H₂.2.2.2
  obtain ⟨R₁, hR₁, hf₁⟩ := hf₁
  obtain ⟨R₂, hR₂, hf₂⟩ := hf₂
  let R := min R₁ R₂
  have hR : 0 < R := lt_min hR₁ hR₂
  have hf₁' := hf₁.mono (Metric.closedBall_subset_closedBall (min_le_left R₁ R₂))
  have hf₂' := hf₂.mono (Metric.closedBall_subset_closedBall (min_le_right R₁ R₂))
  let d p := min (D₁ p) (D₂ p)
  let k p := min (I₁ p) (I₂ p)
  have hd : ∀ᶠ p in F, 0 < d p ∧ d p < k p :=
    common_minimum_lags H₁.2.1 H₂.2.1 (by
      filter_upwards [H₁.1, H₂.1] with p hp₁ hp₂
      exact ⟨hp₁.1, hp₂.1, hp₁.2.1, hp₂.2.1⟩)
  have hforward : TendstoUniformlyOn (widthChartMap w e (fun p => pairIterate c r p (d p)))
      id F (Metric.closedBall 0 R) :=
    uniform_minimum_time
      (A := fun p j z => (pairIterate c r p j (w + (e p : ℂ) * z) - w) / (e p : ℂ)) hf₁' hf₂'
  obtain ⟨S₁, hS₁, hfor₁⟩ :=
    uniform_to_terminal_chart (g := fun p => (Exp.f c)^[d p]) hw hR he ha hrel₁ hforward
  obtain ⟨S₂, hS₂, hfor₂⟩ :=
    uniform_to_terminal_chart (g := fun p => (Exp.f c)^[d p]) hw hR he ha' hrel₂ hforward
  have hr₁ : ∀ᶠ p in F, 0 < e p ∧ y₁ p ≠ 0 ∧ CPuzzleDef.PuzzleAdmissible c Γ (X p) (Q p) m ∧
      0 < d p ∧ d p < I₁ p ∧ d p ≤ D₁ p := by
    filter_upwards [hdata₁, hctrl, hd] with p hp hc hd'
    exact ⟨hp.2.1, hp.2.2.2, hc.1, hd'.1, hd'.2.trans_le (min_le_left _ _), min_le_left _ _⟩
  have hr₂ : ∀ᶠ p in F, 0 < e p ∧ y₂ p ≠ 0 ∧ CPuzzleDef.PuzzleAdmissible c Γ (x' p) (q p) m ∧
      0 < d p ∧ d p < I₂ p ∧ d p ≤ D₂ p := by
    filter_upwards [hdata₂, hctrl, hd] with p hp hc hd'
    exact ⟨hp.2.1, hp.2.2.2, hc.2.1, hd'.1, hd'.2.trans_le (min_le_right _ _), min_le_right _ _⟩
  obtain ⟨s₁, hs₁, hinv₁, hshift₁⟩ := recognize_terminal hReg.1.1 hΓ hδ₁ hS₁ H₁ hr₁ hfor₁
  obtain ⟨s₂, hs₂, hinv₂, hshift₂⟩ := recognize_terminal hReg.1.1 hΓ hδ₂ hS₂ H₂ hr₂ hfor₂
  obtain ⟨ρ₁, hρ₁, hC₁, hU₁, hshift₁'⟩ := assemble_chart hw hδ₁ hs₁ hR₁ he H₁
    hdata₁ (hctrl.mono fun _ hp => hp.1) ha hf₁ hinv₁ hshift₁
  obtain ⟨ρ₂, hρ₂, hC₂, hU₂, hshift₂'⟩ := assemble_chart hw hδ₂ hs₂ hR₂ he H₂
    hdata₂ (hctrl.mono fun _ hp => hp.2.1) ha' hf₂ hinv₂ hshift₂
  let γ₁ := planeBranch c r X Q h₁
  let γ₂ := planeBranch c r x' q h₂
  let ρ := min ρ₁ ρ₂
  have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  have hC₁' := crossing_mono hC₁ hρ (min_le_left ρ₁ ρ₂) hepos ha
  have hC₂' := crossing_mono hC₂ hρ (min_le_right ρ₁ ρ₂) hepos ha'
  have hU₁' := hU₁.mono (Metric.closedBall_subset_closedBall (min_le_left ρ₁ ρ₂))
  have hU₂' := hU₂.mono (Metric.closedBall_subset_closedBall (min_le_right ρ₁ ρ₂))
  have hagree : ∀ᶠ p in F, EqOn (γ₁ p (d p)) (γ₂ p (d p)) (disk w ((ρ / 4) * e p)) := by
    apply common_inverse_agrees (A := fun p => pairIterate c r p (d p)) hρ hepos hU₁' hU₂'
    filter_upwards [hd, hC₁'.1, hC₂'.1] with p hp hp₁ hp₂
    have hle₁ : d p ≤ I₁ p + D₁ p := by
      have := hp.2.trans_le (min_le_left (I₁ p) (I₂ p))
      omega
    have hle₂ : d p ≤ I₂ p + D₂ p := by
      have := hp.2.trans_le (min_le_right (I₁ p) (I₂ p))
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hz₁, hb₁⟩ := hp₁
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hz₂, hb₂⟩ := hp₂
    have hcoh₁ := (hb₁ _ hle₁).2.2.2 0 (Nat.zero_le _)
    have hcoh₂ := (hb₂ _ hle₂).2.2.2 0 (Nat.zero_le _)
    rw [Nat.sub_zero, hz₁] at hcoh₁
    rw [Nat.sub_zero, hz₂] at hcoh₂
    exact ⟨(hb₁ _ hle₁).1, hcoh₁, hcoh₂⟩
  let s := min (ρ / 4) R
  have hs : 0 < s := lt_min (by positivity) hR
  have hsr : s ≤ ρ := (min_le_left _ _).trans (by linarith)
  refine ⟨I₁, D₁, I₂, D₂, γ₁, γ₂, s, hs,
    crossing_mono hC₁' hs hsr hepos ha, crossing_mono hC₂' hs hsr hepos ha',
    compact_of_uniform_closedBall (min_le_right _ _) hforward,
    compact_of_uniform_closedBall hsr hU₁', ?_⟩
  filter_upwards [hepos, hd, hagree, hshift₁', hshift₂', hC₁'.1, hC₂'.1] with p
    hep hdp hag hsh₁ hsh₂ hp₁ hp₂
  have hsub : disk w (s * e p) ⊆ disk w (ρ * e p) :=
    Metric.ball_subset_ball (mul_le_mul_of_nonneg_right hsr hep.le)
  obtain ⟨_, _, _, _, _, _, hw₁lo, hw₁hi, _, _, _, _, hb₁⟩ := hp₁
  obtain ⟨_, _, _, _, _, _, hw₂lo, hw₂hi, _, _, _, _, hb₂⟩ := hp₂
  have hk₁ : k p ≤ I₁ p := min_le_left _ _
  have hk₂ : k p ≤ I₂ p := min_le_right _ _
  have hld₁ : d p ≤ I₁ p + D₁ p := by have := hdp.2.trans_le hk₁; omega
  have hld₂ : d p ≤ I₂ p + D₂ p := by have := hdp.2.trans_le hk₂; omega
  refine ⟨hdp.1, hdp.2, hw₁lo.trans (relativeWidth_antitone c Γ (X p) (Q p) m hk₁),
    hw₂lo.trans (relativeWidth_antitone c Γ (x' p) (q p) m hk₂), ?_, ?_, ?_⟩
  · rcases le_total (I₁ p) (I₂ p) with h | h
    · exact (min_le_left _ _).trans (by simpa only [k, min_eq_left h] using hw₁hi)
    · exact (min_le_right _ _).trans (by simpa only [k, min_eq_right h] using hw₂hi)
  · intro j hj z hz
    have heq := hag (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hep.le) hz)
    have h1 := (hb₁ _ hld₁).2.2.2 _ hj (hsub hz)
    have h2 := (hb₂ _ hld₂).2.2.2 _ hj (hsub hz)
    exact h1.symm.trans ((congrArg (pairIterate c r p (d p - j)) heq).trans h2)
  · intro j hj
    refine ⟨(hsh₁ j (hj.trans (Nat.sub_le_sub_right hk₁ _))).mono
        (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (hsr.trans (min_le_left _ _)) hep.le)), ?_⟩
    intro z hz
    have heq := hag (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (min_le_left _ _) hep.le) hz)
    have hsh := hsh₂ j (hj.trans (Nat.sub_le_sub_right hk₂ _))
      (Metric.ball_subset_ball (mul_le_mul_of_nonneg_right (hsr.trans (min_le_right _ _)) hep.le) hz)
    exact hsh.trans (congrArg (γ₂ p j) heq.symm)

end YeChenExp

theorem _root_.«YeChenExp».«commonShift» : _root_.«Specs».«YeChenExp».«LCommonShift».«commonShift_type» :=
  @_root_.«YeChenExp».«commonShift_conditional» (@_root_.«YeChenExp».«markedWidthInfimum») (@_root_.«YeChenExp».«secondHistoryWidth») (@_root_.«YeChenExp».«smallCrossing»)
