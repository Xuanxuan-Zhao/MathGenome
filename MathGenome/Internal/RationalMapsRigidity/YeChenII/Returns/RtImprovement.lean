import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtImprovement
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtBalance
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpDirection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRelative
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpStraight
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpDirection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtBalance
open Filter Set Function
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (S disk UnitPhase)
open RatdefsSpec (Rat)
local notation "ratIterate" => RatdefsSpec.ratIterate
local notation "oppositeChart" => RtOppDataSpec.oppositeChart
open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open LimitSpec (FreeUltrafilter freeFilter chartInverse)
open RtOppDataSpec RtRelativeSpec RtExtendShortSpec RtImprovementSpec

open private rect_antitone rect_move rect_open rect_convex opposite_chart_univalent
  rat_prefix_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtEarliest
open private return_displacement_data from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtExtendShort
open private a₀_tendsto mark_bounds a₀_small budget_subset_chart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom

namespace OppositeImprovementProof

private theorem free_on_frequent {l : Filter ℕ} (hl : l ≤ atTop) {Q : ℕ → Prop}
    (hQ : ∃ᶠ n in l, Q n) :
    ∃ u : FreeUltrafilter, freeFilter u ≤ l ∧ ∀ᶠ n in freeFilter u, Q n := by
  let _ : (l ⊓ 𝓟 {n | Q n}).NeBot := frequently_iff_neBot.mp hQ
  obtain ⟨u, hu⟩ := (l ⊓ 𝓟 {n | Q n}).exists_ultrafilter_le
  refine ⟨⟨u, (hu.trans inf_le_left).trans hl⟩, hu.trans inf_le_left, ?_⟩
  exact le_principal_iff.mp (hu.trans inf_le_right)

private theorem coefficient_mono {l k : Filter ℕ} (hl : l ≤ k)
    {U : ℕ → Set ℂ} {P : ℕ → ℂ → ℂ} {V : Set ℂ} {ν : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 k U P V ν) :
    CoefficientTendstoLocallyL1 l U P V ν :=
  ⟨fun K hK hKV => hl (h.1 K hK hKV), fun K hK hKV =>
    let hK' := h.2 K hK hKV
    ⟨hK'.1, hl hK'.2.1, hK'.2.2.mono_left hl⟩⟩

private theorem initial_mono {d : ℕ} {hd : 2 ≤ d} {f : Rat d}
    {μ : SphereCoefficient univ} {ν : UnitPhase} {I : ℕ → OppositeInitialData}
    {l k : Filter ℕ} [l.NeBot] (hl : l ≤ k) (hI : OppositeInitialSequence hd f μ k ν I) :
    OppositeInitialSequence hd f μ l ν I :=
  ⟨inferInstance, hI.2.1, hl hI.2.2.1, hI.2.2.2.1.mono_left hl,
    hI.2.2.2.2.1.mono_left hl, hI.2.2.2.2.2.1.mono_left hl,
    hI.2.2.2.2.2.2.1.mono_left hl, coefficient_mono hl hI.2.2.2.2.2.2.2⟩

private def Balanced {d : ℕ} (f : Rat d) (I : OppositeInitialData) (A : OppositeChoice)
    (s : ℕ) (b₁ : ℝ) : Prop :=
  0 < s ∧ A.a ≤ b₁ ∧ b₁ ≤ 2 * A.a ∧
    ChartPowerNearTranslation f s (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A (-(A.b + Real.sqrt A.a))) (-(A.sign * b₁ : ℝ) : ℂ)
      (2 * A.a ^ 6)

private theorem balanced_eventually (balance : RtBalanceSpec.balanceOppositeSteps_type)
    {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ} {ν : UnitPhase}
    {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice}
    (hI : OppositeInitialSequence hd f μ atTop ν I)
    (hA : ∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n)) :
    ∃ (s : ℕ → ℕ) (b₁ : ℕ → ℝ), ∀ᶠ n in atTop, Balanced f (I n) (A n) (s n) (b₁ n) := by
  classical
  have hex : ∀ᶠ n in atTop, ∃ s b₁, Balanced f (I n) (A n) s b₁ := by
    by_contra h
    obtain ⟨u, hu, hbad⟩ := free_on_frequent le_rfl (not_eventually.mp h)
    have _ : (freeFilter u).NeBot := inferInstanceAs u.val.toFilter.NeBot
    obtain ⟨_, _, _, _, hb⟩ := balance u (initial_mono hu hI) (hu hA)
    have he := (hb.and ((show ∀ᶠ n in freeFilter u, IsOppositeChoice f (I n) (A n) from hu hA).and hbad)).exists
    obtain ⟨n, hn, ha, hnBad⟩ := he
    obtain ⟨B, _, k, b₁, _, _, _, _, _, _, _, _, _, hlo, hhi, hprefix, herr⟩ := hn
    obtain ⟨⟨hsub, hmap, hact⟩, _⟩ := hprefix k le_rfl
    exact hnBad ⟨_, b₁, by have := ha.2.2.2.2.2.2.1; omega, hlo, hhi, hsub,
      fun z hz => ⟨_, hmap hz, hact z hz, by simpa only [sub_neg_eq_add] using herr z hz⟩⟩
  let pair (n : ℕ) := if h : ∃ x : ℕ × ℝ, Balanced f (I n) (A n) x.1 x.2 then
      h.choose else (1, 1)
  refine ⟨fun n => (pair n).1, fun n => (pair n).2, ?_⟩
  filter_upwards [hex] with n hn
  have hp : ∃ x : ℕ × ℝ, Balanced f (I n) (A n) x.1 x.2 := by
    obtain ⟨s, b, hb⟩ := hn
    exact ⟨(s, b), hb⟩
  simpa only [pair, dite_eq_left hp] using hp.choose_spec

private theorem exp_eventually_le_pow {l : Filter ℕ} {a : ℕ → ℝ}
    (ha : ∀ᶠ n in l, 0 < a n) (ha₀ : Tendsto a l (𝓝 0)) {K c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (m : ℕ) :
    ∀ᶠ n in l, K * Real.exp (-c / Real.sqrt (a n)) ≤ δ * (a n) ^ m := by
  have hr : Tendsto (fun n => Real.sqrt (a n)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ha₀
  have hx : Tendsto (fun n => c / Real.sqrt (a n)) l atTop :=
    by
      have hpos : Tendsto (fun n => Real.sqrt (a n)) l (𝓝[>] (0 : ℝ)) :=
        tendsto_nhdsWithin_iff.mpr ⟨hr, ha.mono fun _ h => Real.sqrt_pos.mpr h⟩
      simpa only [div_eq_mul_inv, Pi.inv_apply] using hpos.inv_tendsto_nhdsGT_zero.const_mul_atTop hc
  have hl := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * m)).comp hx
  have hk := hl.const_mul K
  rw [mul_zero] at hk
  filter_upwards [ha, hk.eventually (ge_mem_nhds (mul_pos hδ (pow_pos hc _)))] with n hn h
  have hrn := Real.sqrt_pos.mpr hn
  change K * ((c / Real.sqrt (a n)) ^ (2 * m) * Real.exp (-(c / Real.sqrt (a n)))) ≤
    δ * c ^ (2 * m) at h
  have hpow : Real.sqrt (a n) ^ (2 * m) = a n ^ m := by
    rw [pow_mul, Real.sq_sqrt hn.le]
  rw [div_pow, hpow, ← neg_div] at h
  have hpos := pow_pos hn m
  have hcpos := pow_pos hc (2 * m)
  have hm := mul_le_mul_of_nonneg_right h (div_nonneg hpos.le hcpos.le)
  convert hm using 1 <;> field_simp

private theorem direction_along (direction : OpDirectionSpec.oppositeStepDirection_type)
    {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg} {μ : SphereCoefficient univ}
    (F : FreeUltrafilter) (ρ : ℝ) (P : ℕ → ℂ → S) (center : ℕ → ℂ)
    (p q : ℕ → ℕ) (U V : ℕ → ℂ → ℂ) (d : ℕ → ℂ) (t e : ℕ → ℝ) (ν : ℂ)
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ) (hρ : 0 < ρ)
    (hν : ν ≠ 0)
    (hgood : ∀ᶠ n in freeFilter F,
      DiskSpec.PlaneSphereUnivalentOn (disk (center n) ρ) (P n) ∧
        0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0)
    (he : Tendsto e (freeFilter F) (𝓝 0))
    (hL : Tendsto (fun n => max ‖d n‖ |t n|) (freeFilter F) (𝓝 0))
    (hstep : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in freeFilter F, ∀ z ∈ disk (center n) (ρ / 2),
      U n z ∈ disk (center n) ρ ∧ V n z ∈ disk (center n) ρ ∧
      ratIterate f (p n) (P n z) = P n (U n z) ∧
      ratIterate f (q n) (P n z) = P n (V n z) ∧
      ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ ∧
      ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n|)
    (hfield : CoefficientTendstoLocallyL1 (freeFilter F)
      (fun n => disk 0 (ρ / max ‖d n‖ |t n|))
      (fun n => planeSphereBeltramiPull
        (fun z => P n (center n + ((max ‖d n‖ |t n| : ℝ) : ℂ) * z)) μ)
      univ (fun _ => ν)) :
    LimitSpec.ScaleIsBigO (freeFilter F) (fun n => |(d n).im| / ‖d n‖) e := by
  classical
  let l := freeFilter F
  let _ : l.NeBot := inferInstanceAs F.val.toFilter.NeBot
  let G n := DiskSpec.PlaneSphereUnivalentOn (disk (center n) ρ) (P n) ∧
    0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0
  obtain ⟨k, hk⟩ := hgood.exists
  let g n := if G n then n else k
  have hid : g =ᶠ[l] id := hgood.mono fun n hn => ite_eq_left hn
  have hG (n : ℕ) : G (g n) := by
    by_cases hn : G n
    · simpa only [g, ite_eq_left hn] using hn
    · simpa only [g, ite_eq_right hn] using hk
  have hg : Tendsto g l l := tendsto_id.congr' hid.symm
  obtain ⟨C, hC, hstep⟩ := hstep
  have hf := direction (hd := hd) F ρ (P ∘ g) (center ∘ g) (p ∘ g) (q ∘ g)
    (U ∘ g) (V ∘ g) (d ∘ g) (t ∘ g) (e ∘ g) ν hμ hρ hG
    (he.comp hg) (hL.comp hg) ⟨C, hC, hg.eventually hstep⟩ hν
    ⟨fun K hK hKV => hg.eventually (hfield.1 K hK hKV),
      fun K hK hKV =>
        let hz := hfield.2 K hK hKV
        ⟨hz.1, hg.eventually hz.2.1, hz.2.2.comp hg⟩⟩
  refine ⟨hgood.mono fun n hn => hn.2.2.2.2.2.1, ?_⟩
  obtain ⟨C', hC'⟩ := Asymptotics.isBigO_iff_isBigOWith.mp hf.2
  refine Asymptotics.IsBigO.of_bound C' ?_
  filter_upwards [hC'.bound, hid] with n hn heq
  simpa only [comp_apply, show g n = n from heq] using hn

private theorem inverse_derivative {D V : Set ℂ} {Ψ : ℂ → ℂ}
    (hΨ : DiskSpec.UnivalentOn D Ψ) (hsub : V ⊆ Ψ '' D)
    {w : ℂ} (hw : w ∈ V) (hne : deriv Ψ (chartInverse D Ψ w) ≠ 0) :
    HasDerivAt (chartInverse D Ψ) (deriv Ψ (chartInverse D Ψ w))⁻¹ w := by
  let x := chartInverse D Ψ w
  have hx : x ∈ D := invFunOn_mem (hsub hw)
  have heq : Ψ x = w := invFunOn_eq (hsub hw)
  have hdiff : DifferentiableOn ℂ Ψ D := fun t ht => (hΨ.1.2 t ht).differentiableWithinAt
  have hstrict := ((hdiff.analyticAt (hΨ.1.1.mem_nhds hx)).hasStrictDerivAt)
  have hinv : HasStrictDerivAt (chartInverse D Ψ) (deriv Ψ x)⁻¹ (Ψ x) := by
    apply hstrict.to_local_left_inverse hne
    filter_upwards [hΨ.1.1.mem_nhds hx] with y hy
    exact hΨ.2.leftInvOn_invFunOn hy
  rw [heq] at hinv
  exact hinv.hasDerivAt

private theorem inverse_near_identity {D V : Set ℂ} {Ψ : ℂ → ℂ} {E F : ℝ}
    (hΨ : DiskSpec.UnivalentOn D Ψ) (hV : IsOpen V) (hsub : V ⊆ Ψ '' D)
    (hE : ∀ z ∈ D, ‖Ψ z - z‖ ≤ E)
    (hF : ∀ z ∈ D, ‖deriv Ψ z - 1‖ ≤ F) (hsmall : F ≤ 1 / 2) :
    DiskSpec.UnivalentOn V (chartInverse D Ψ) ∧
      ∀ w ∈ V, ‖chartInverse D Ψ w - w‖ ≤ E ∧
        ‖deriv (chartInverse D Ψ) w - 1‖ ≤ 2 * F := by
  let X := chartInverse D Ψ
  have hright (w : ℂ) (hw : w ∈ V) : Ψ (X w) = w := invFunOn_eq (hsub hw)
  have hx (w : ℂ) (hw : w ∈ V) : X w ∈ D := invFunOn_mem (hsub hw)
  have hlow (w : ℂ) (hw : w ∈ V) : 1 / 2 ≤ ‖deriv Ψ (X w)‖ := by
    have ht := norm_le_insert (deriv Ψ (X w)) (1 : ℂ)
    rw [norm_one] at ht
    have hb := hF (X w) (hx w hw)
    linarith
  have hder (w : ℂ) (hw : w ∈ V) :
      HasDerivAt X (deriv Ψ (X w))⁻¹ w :=
    inverse_derivative hΨ hsub hw (norm_pos_iff.mp (by linarith [hlow w hw]))
  refine ⟨⟨⟨hV, fun w hw => (hder w hw).differentiableAt⟩, ?_⟩, ?_⟩
  · intro w hw v hv he
    exact (hright w hw).symm.trans ((congrArg Ψ he).trans (hright v hv))
  · intro w hw
    refine ⟨?_, ?_⟩
    · calc
        ‖X w - w‖ = ‖Ψ (X w) - X w‖ := by rw [hright w hw, norm_sub_rev]
        _ ≤ E := hE _ (hx w hw)
    · rw [(hder w hw).deriv]
      let u := deriv Ψ (X w)
      have hu : 0 < ‖u‖ := by linarith [hlow w hw]
      have hun : u ≠ 0 := norm_pos_iff.mp hu
      change ‖u⁻¹ - 1‖ ≤ 2 * F
      rw [show u⁻¹ - 1 = (1 - u) / u by field_simp, norm_div, norm_sub_rev]
      apply (div_le_iff₀ hu).mpr
      have hF₀ : 0 ≤ F := (norm_nonneg _).trans (hF (X w) (hx w hw))
      exact (hF _ (hx w hw)).trans (by nlinarith [mul_nonneg hF₀ (sub_nonneg.mpr (hlow w hw))])

private theorem geometry_after_straightening {A B : OppositeChoice}
    {E : ℝ}
    (hr : Real.sqrt B.a < Real.sqrt A.a / 1000)
    (henlarge : 8 * B.b + 5 * Real.sqrt B.a ≤ Real.sqrt A.a)
    (he : E ≤ Real.sqrt A.a)
    (hminus : ‖B.zMinus - A.zMinus‖ ≤ E)
    (hplus : ‖B.zPlus - A.zPlus‖ ≤ E) :
    oppositeRectangle B (-(8 * B.b + 5 * Real.sqrt B.a)) ⊆
      oppositeRectangle A (15 * Real.sqrt A.a) := by
  intro z hz
  have hm := abs_le.mp ((Complex.abs_im_le_norm _).trans hminus)
  have hp := abs_le.mp ((Complex.abs_im_le_norm _).trans hplus)
  simp only [Complex.sub_im] at hm hp
  change |z.re| < _ ∧ _ < z.im ∧ z.im < _ at hz ⊢
  exact ⟨by linarith [hz.1], by linarith [hz.2.1, hm.1], by linarith [hz.2.2, hp.2]⟩

private theorem old_marks_in_trim {d : ℕ} {f : Rat d} {μ : SphereCoefficient univ}
    {ν : UnitPhase} {I : OppositeInitialData} {A : OppositeChoice}
    (hI : IsOppositeInitialData f μ ν I) (hA : IsOppositeChoice f I A)
    (hsmall : I.a₀ < 1 / 10000) :
    A.zMinus ∈ oppositeRectangle A (15 * Real.sqrt A.a) ∧
      A.zPlus ∈ oppositeRectangle A (15 * Real.sqrt A.a) := by
  obtain ⟨hmr, hpr, hmi, hpi⟩ := mark_bounds hI hA hsmall
  have hr := Real.sqrt_pos.mpr hA.1
  have him : A.zMinus.im < A.zPlus.im := by
    linarith [(abs_lt.mp hmi).2, (abs_lt.mp hpi).1]
  constructor
  · change |A.zMinus.re| < _ ∧ _ < A.zMinus.im ∧ A.zMinus.im < _
    exact ⟨by linarith, by linarith, by linarith⟩
  · change |A.zPlus.re| < _ ∧ _ < A.zPlus.im ∧ A.zPlus.im < _
    exact ⟨by linarith, by linarith, by linarith⟩

private theorem marked_le_two_steps {d : ℕ} {f : Rat d} {μ : SphereCoefficient univ}
    {ν : UnitPhase} {I : OppositeInitialData} {A : OppositeChoice}
    (hI : IsOppositeInitialData f μ ν I) (hA : IsOppositeChoice f I A)
    (hsmall : I.a₀ < 1 / 10000)
    {z : ℂ} (hz : disk z (1 / 4) ⊆ oppositeRectangle A 0)
    (hc : A.change z = I.cStar) :
    ∃ h : I.cStar ∈ chartReturnDomain f A.exactTime I.domain I.chart,
      markedDisplacement f I A.exactTime h ≤ 2 * A.a := by
  obtain ⟨ha, ha₀, hba, hb₀, hsign, _, _, hCs, hbudget, _, _, _, _, hder, hstep, _⟩ := hA
  let w := z + (A.sign * A.a : ℝ)
  have hnorm : ‖w - z‖ = A.a := by
    simp only [w, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos ha]
    rcases hsign with h | h <;> simp [h]
  have hz0 : z ∈ oppositeRectangle A 0 := hz (Metric.mem_ball_self (by norm_num))
  have hw0 : w ∈ oppositeRectangle A 0 := hz (by
    change dist w z < 1 / 4
    rw [dist_eq_norm, hnorm]
    linarith)
  have hr := Real.sqrt_nonneg A.a
  obtain ⟨hU, hmap, hact⟩ := hstep
  have hzV : z ∈ oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a)) :=
    rect_antitone A (by linarith) hz0
  have hzI : I.cStar ∈ I.domain := hc ▸ (hU hzV).2
  have hwI : A.change w ∈ I.domain := (hmap hzV).2
  have heq : ratIterate f A.exactTime (I.chart I.cStar) = I.chart (A.change w) := by
    simpa only [RtOppDataSpec.oppositeChart, comp_apply, hc, w] using hact z hzV
  let h : I.cStar ∈ chartReturnDomain f A.exactTime I.domain I.chart :=
    ⟨hzI, _, hwI, heq.symm⟩
  refine ⟨h, ?_⟩
  change ‖chartInverse I.domain I.chart (ratIterate f A.exactTime (I.chart I.cStar)) -
    I.cStar‖ ≤ 2 * A.a
  rw [heq, show chartInverse I.domain I.chart (I.chart (A.change w)) = A.change w from
    hI.1.2.leftInvOn_invFunOn hwI, ← hc]
  let V := oppositeRectangle A (-(8 * A.b + 5 * Real.sqrt A.a))
  have hZ : z ∈ V := rect_antitone A (by linarith) hz0
  have hW : w ∈ V := rect_antitone A (by linarith) hw0
  have hLip := (rect_convex A (-(8 * A.b + 5 * Real.sqrt A.a))).norm_image_sub_le_of_norm_deriv_le
    (fun x hx => hCs.1.2 x (hbudget hx)) (C := 2) (fun x hx => by
      have hh := (max_le_iff.mp (hder x hx)).2
      have ht := norm_add_le (deriv A.change x - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at ht
      linarith) hZ hW
  simpa only [hnorm] using hLip


private theorem near_translation_in_coords {d : ℕ} {f : Rat d}
    {U W : Set ℂ} {P : ℂ → S} {p : ℕ} {v : ℂ} {ε : ℝ}
    (hP : InjOn P U) (h : ChartPowerNearTranslation f p U P W v ε) {z : ℂ}
    (hz : z ∈ W) :
    let w := chartInverse U P (ratIterate f p (P z))
    w ∈ U ∧ ratIterate f p (P z) = P w ∧ ‖w - (z + v)‖ ≤ ε := by
  obtain ⟨w, hw, he, hb⟩ := h.2 z hz
  have he' : chartInverse U P (ratIterate f p (P z)) = w := by
    rw [he]
    exact hP.leftInvOn_invFunOn hw
  dsimp only
  rw [he']
  exact ⟨hw, he, by convert hb using 1 <;> abel⟩

private theorem direction_small_angle (direction : OpDirectionSpec.oppositeStepDirection_type)
    {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg} {μ : SphereCoefficient univ}
    (ρ : ℝ) (P : ℕ → ℂ → S) (center : ℕ → ℂ)
    (p q : ℕ → ℕ) (U V : ℕ → ℂ → ℂ) (d : ℕ → ℂ) (t a : ℕ → ℝ) (ν : ℂ)
    (hμ : FieldsSpec.NormalizedJuliaField hd f μ) (hρ : 0 < ρ)
    (hν : ν ≠ 0)
    (hgood : ∀ᶠ n in atTop,
      DiskSpec.PlaneSphereUnivalentOn (disk (center n) ρ) (P n) ∧
        0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < a n ∧ t n * (d n).re ≤ 0)
    (ha : Tendsto a atTop (𝓝 0))
    (hL : Tendsto (fun n => max ‖d n‖ |t n|) atTop (𝓝 0))
    (hstep : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ z ∈ disk (center n) (ρ / 2),
      U n z ∈ disk (center n) ρ ∧ V n z ∈ disk (center n) ρ ∧
      ratIterate f (p n) (P n z) = P n (U n z) ∧
      ratIterate f (q n) (P n z) = P n (V n z) ∧
      ‖U n z - (z + d n)‖ ≤ C * a n ^ 5 * ‖d n‖ ∧
      ‖V n z - (z + (t n : ℂ))‖ ≤ C * a n ^ 5 * |t n|)
    (hfield : CoefficientTendstoLocallyL1 atTop
      (fun n => disk 0 (ρ / max ‖d n‖ |t n|))
      (fun n => planeSphereBeltramiPull
        (fun z => P n (center n + ((max ‖d n‖ |t n| : ℝ) : ℂ) * z)) μ)
      univ (fun _ => ν)) :
    ∀ᶠ n in atTop, |(d n).im| ≤ ((a n) ^ 4 / 4) * ‖d n‖ := by
  by_contra h
  obtain ⟨F, hF, hbad⟩ := free_on_frequent le_rfl (not_eventually.mp h)
  have _ : (freeFilter F).NeBot := inferInstanceAs F.val.toFilter.NeBot
  obtain ⟨C, hC, hsteps⟩ := hstep
  have ht : Tendsto (fun n => a n ^ 5) (freeFilter F) (𝓝 0) := by
    simpa using (ha.pow 5).mono_left hF
  have hdir := direction_along direction F ρ P center p q U V d t (fun n => a n ^ 5)
    ν hμ hρ hν (hF (hgood.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, pow_pos h.2.2.2.2.2.1 _, h.2.2.2.2.2.2⟩))
    ht (hL.mono_left hF) ⟨C, hC, hF hsteps⟩ (coefficient_mono hF hfield)
  obtain ⟨M, hM⟩ := Asymptotics.isBigO_iff_isBigOWith.mp hdir.2
  have hMa : Tendsto (fun n => M * a n) (freeFilter F) (𝓝 0) := by
    simpa using (ha.mono_left hF).const_mul M
  have he := hMa.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨n, hn, hbadn, hnMa, hout⟩ := ((show ∀ᶠ n in freeFilter F, _ from hF hgood).and (hbad.and (he.and hM.bound))).exists
  apply hbadn
  have hm := norm_pos_iff.mpr hn.2.2.2.1
  have ha' := hn.2.2.2.2.2.1
  rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hm.le),
    Real.norm_of_nonneg (pow_nonneg ha'.le _)] at hout
  exact (div_le_iff₀ hm).mp (hout.trans (by
    have hmul := mul_le_mul_of_nonneg_right hnMa (pow_nonneg ha'.le 4)
    convert hmul using 1 <;> ring))

private theorem select_comparison_step {d : ℕ} {f : Rat d}
    {I : OppositeInitialData} {A : OppositeChoice} {s : ℕ} {b₁ : ℝ}
    (hA : IsOppositeChoice f I A) (hs : Balanced f I A s b₁) (m : ℂ) :
    ∃ (q : ℕ) (t : ℝ), 0 < q ∧ A.a ≤ |t| ∧ |t| ≤ 2 * A.a ∧ t * m.re ≤ 0 ∧
      ChartPowerNearTranslation f q (oppositeChartDomain I A) (oppositeChart I A)
        (oppositeRectangle A 0) (t : ℂ) (2 * A.a ^ 6) := by
  have ha := hA.1
  have hb := hA.2.2.1
  have hr := Real.sqrt_nonneg A.a
  have hsabs : |A.sign| = 1 := by
    rcases hA.2.2.2.2.1 with h | h <;> simp [h]
  by_cases h : A.sign * m.re ≤ 0
  · let t := A.sign * A.a
    have ht : |t| = A.a := by rw [abs_mul, hsabs, one_mul, abs_of_pos ha]
    have hsub := rect_antitone A (show -(6 * A.b + 4 * Real.sqrt A.a) ≤ 0 by linarith)
    obtain ⟨hd, hm, he⟩ := hA.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    refine ⟨A.exactTime, t, hA.2.2.2.2.2.1, ht.ge, by rw [ht]; linarith,
      ?_, hsub.trans hd, ?_⟩
    · convert mul_nonpos_of_nonpos_of_nonneg h ha.le using 1 <;> dsimp [t] <;> ring
    · intro z hz
      refine ⟨z + (t : ℂ), hm (hsub hz), he z (hsub hz), ?_⟩
      rw [add_sub_cancel_left, sub_self, norm_zero]
      positivity
  · obtain ⟨hq, hlo, hhi, hnear⟩ := hs
    let t := -(A.sign * b₁)
    have ht : |t| = b₁ := by rw [abs_neg, abs_mul, hsabs, one_mul, abs_of_nonneg (ha.le.trans hlo)]
    have hsub := rect_antitone A (show -(A.b + Real.sqrt A.a) ≤ 0 by linarith)
    refine ⟨s, t, hq, by rw [ht]; exact hlo, by rw [ht]; exact hhi,
      ?_, hsub.trans hnear.1, fun z hz => ?_⟩
    · have hprod := mul_nonneg (le_of_not_ge h) (ha.le.trans hlo)
      dsimp [t]
      nlinarith only [hprod]
    · simpa only [t, Complex.ofReal_neg] using hnear.2 z (hsub hz)


private theorem straight_rectangle {A : OppositeChoice} {s : ℝ} :
    RtRectangleDefSpec.placedRectangle
      ⟨0, (A.zMinus.im + A.zPlus.im) / 2⟩ ⟨1, norm_one⟩
      (3 / 2 + 14 * Real.sqrt A.a)
      ((A.zPlus.im - A.zMinus.im) / 2 + 10 * Real.sqrt A.a) s =
    oppositeRectangle A (10 * Real.sqrt A.a + s) := by
  let c : ℂ := ⟨0, (A.zMinus.im + A.zPlus.im) / 2⟩
  have hc₁ : c.re = 0 := rfl
  have hc₂ : c.im = (A.zMinus.im + A.zPlus.im) / 2 := rfl
  ext z
  change (∃ w ∈ RtRectangleDefSpec.trimmedRectangle _ _ s, c + 1 * w = z) ↔ _
  simp only [one_mul]
  constructor
  · rintro ⟨w, hw, rfl⟩
    change |w.re| < _ ∧ |w.im| < _ at hw
    change |(c + w).re| < _ ∧ _ < (c + w).im ∧ (c + w).im < _
    rw [Complex.add_re, Complex.add_im, hc₁, hc₂, zero_add]
    exact ⟨by linarith [hw.1], by linarith [(abs_lt.mp hw.2).1],
      by linarith [(abs_lt.mp hw.2).2]⟩
  · intro hz
    refine ⟨z - c, ?_, by abel⟩
    change |z.re| < _ ∧ _ < z.im ∧ z.im < _ at hz
    change |(z - c).re| < _ ∧ |(z - c).im| < _
    rw [Complex.sub_re, Complex.sub_im, hc₁, hc₂, sub_zero]
    exact ⟨by linarith [hz.1], abs_lt.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

private theorem real_step_error {a : ℝ} {m w z : ℂ} (ha : 0 < a)
    (ha₁ : a ≤ 1) (hm : m ≠ 0)
    (hangle : |m.im| ≤ (a ^ 4 / 4) * ‖m‖)
    (herr : ‖w - z - m‖ ≤ (a ^ 4 / 4) * ‖m‖) :
    0 < |m.re| ∧ ‖w - z - (m.re : ℂ)‖ ≤ a ^ 4 * |m.re| := by
  have ha4 : a ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ ha.le ha₁ 4
  have hm₂ : ‖m‖ ≤ 2 * |m.re| := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    have hh := mul_le_mul_of_nonneg_right ha4 (norm_nonneg m)
    have hb : |m.im| ≤ ‖m‖ / 4 := hangle.trans (by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right (by simpa using hh) (by norm_num))
    linarith [norm_nonneg m]
  refine ⟨by linarith [norm_pos_iff.mpr hm], ?_⟩
  have heq : m - (m.re : ℂ) = (m.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  calc
    ‖w - z - (m.re : ℂ)‖ = ‖(w - z - m) + (m - (m.re : ℂ))‖ := by
      congr 1 <;> abel
    _ ≤ ‖w - z - m‖ + |m.im| := by
      simpa [heq, norm_mul, Complex.norm_I, Complex.norm_real] using
        norm_add_le (w - z - m) (m - (m.re : ℂ))
    _ ≤ a ^ 4 * |m.re| := by
      have ht := mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ a ^ 4 / 4 by positivity)
      linarith

private theorem straightens_return
    {d : ℕ} {f : Rat d} {μ : SphereCoefficient univ} {ν : UnitPhase}
    {I : OppositeInitialData} {A : OppositeChoice} {p : ℕ} {m : ℂ}
    {r₀ C : ℝ}
    (hstraight : ∀ center phase X Y r step ε P,
      RtRectangleDefSpec.PlacedRectangleSmallStep center phase (1 / 2) 3 r₀ X Y r step ε P →
      ∃ Ψ : ℂ → ℂ,
        DiskSpec.UnivalentOn (RtRectangleDefSpec.placedRectangle center phase X Y (4 * r)) Ψ ∧
        RtRectangleDefSpec.placedRectangle center phase X Y (5 * r) ⊆
          Ψ '' RtRectangleDefSpec.placedRectangle center phase X Y (4 * r) ∧
        MapsTo P (RtRectangleDefSpec.placedRectangle center phase X Y (5 * r))
          (RtRectangleDefSpec.placedRectangle center phase X Y (4 * r)) ∧
        (∀ z ∈ RtRectangleDefSpec.placedRectangle center phase X Y (5 * r),
          Ψ (P z) = Ψ z + RtRectangleDefSpec.rectangleStepVector phase step) ∧
        (∀ z ∈ RtRectangleDefSpec.placedRectangle center phase X Y (4 * r),
          ‖Ψ z - z‖ ≤ C * ε / r ^ 2 ∧ ‖deriv Ψ z - 1‖ ≤ C * ε / r ^ 3))
    (hI : IsOppositeInitialData f μ ν I) (hA : IsOppositeChoice f I A)
    (hsmall : I.a₀ < 1 / 10000)
    (hrsmall : Real.sqrt A.a / 4 < r₀)
    (hε : A.a ^ 4 ≤ (Real.sqrt A.a / 4) ^ 5)
    (hm : m ≠ 0) (hmag : ‖m‖ ≤ 2 * oppositeReturnGamma * A.a)
    (hangle : |m.im| ≤ (A.a ^ 4 / 4) * ‖m‖)
    (hnear : ChartPowerNearTranslation f p (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A (10 * Real.sqrt A.a)) m ((A.a ^ 4 / 4) * ‖m‖)) :
    let r := Real.sqrt A.a
    let U := oppositeChartDomain I A
    let P := oppositeChart I A
    let M z := chartInverse U P (ratIterate f p (P z))
    0 < |m.re| ∧
    ∃ Ψ : ℂ → ℂ, DiskSpec.UnivalentOn (oppositeRectangle A (11 * r)) Ψ ∧
      oppositeRectangle A (13 * r) ⊆ Ψ '' oppositeRectangle A (11 * r) ∧
      MapsTo M (oppositeRectangle A (12 * r)) (oppositeRectangle A (11 * r)) ∧
      (∀ z ∈ oppositeRectangle A (12 * r), Ψ (M z) = Ψ z + (m.re : ℂ)) ∧
      ∀ z ∈ oppositeRectangle A (11 * r),
        ‖Ψ z - z‖ ≤ C * A.a ^ 4 / (r / 4) ^ 2 ∧
        ‖deriv Ψ z - 1‖ ≤ C * A.a ^ 4 / (r / 4) ^ 3 := by
  intro r U P M
  have ha := hA.1
  have hAs := hA.2.1
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hrsq : r ^ 2 = A.a := Real.sq_sqrt ha.le
  have hr₁ : r < 1 / 100 := by nlinarith
  have ha₁ : A.a ≤ 1 := by linarith
  have hchart := opposite_chart_univalent I A hI.1 hA.2.2.2.2.2.2.2.1
  have hcoord :
      ∀ z ∈ oppositeRectangle A (10 * r), M z ∈ U ∧
        ratIterate f p (P z) = P (M z) ∧ ‖M z - (z + m)‖ ≤ (A.a ^ 4 / 4) * ‖m‖ :=
    fun _ hz => near_translation_in_coords hchart.2 hnear hz
  have hdiff := return_displacement_data hchart
    (rat_prefix_holomorphic f p hchart.1) (rect_open A (10 * r)) hnear.1
    (fun z hz => ⟨M z, (hcoord z hz).1, (hcoord z hz).2.1.symm⟩)
  have hM : DiskSpec.HolomorphicOn (oppositeRectangle A (10 * r)) M := by
    refine ⟨rect_open A _, fun z hz => ?_⟩
    have hh := ((hdiff.add differentiableOn_id) z hz).differentiableAt ((rect_open A _).mem_nhds hz)
    convert hh using 1
    ext u
    simp [M, U, P]
  have hmre : 0 < |m.re| := (real_step_error ha ha₁ (w := m) (z := 0) hm hangle (by simpa using (show 0 ≤ A.a ^ 4 / 4 * ‖m‖ by positivity))).1
  refine ⟨hmre, ?_⟩
  let c : ℂ := ⟨0, (A.zMinus.im + A.zPlus.im) / 2⟩
  let X := 3 / 2 + 14 * r
  let Y := (A.zPlus.im - A.zMinus.im) / 2 + 10 * r
  let phase : UnitPhase := ⟨1, norm_one⟩
  have hrect (s : ℝ) : RtRectangleDefSpec.placedRectangle c phase X Y s =
      oppositeRectangle A (10 * r + s) := straight_rectangle
  obtain ⟨_, _, hm₀, hp₀⟩ := mark_bounds hI hA hsmall
  have hml := abs_lt.mp hm₀
  have hpl := abs_lt.mp hp₀
  have hinput : RtRectangleDefSpec.PlacedRectangleSmallStep c phase (1 / 2) 3 r₀ X Y
      (r / 4) m.re (A.a ^ 4) M := by
    refine ⟨⟨by norm_num, by dsimp [X]; linarith, by dsimp [X]; linarith,
      by dsimp [Y]; linarith, by dsimp [Y]; linarith⟩, ?_, ?_, ?_⟩
    · refine ⟨by positivity, hrsmall, hmre, ?_, by positivity, hε⟩
      have hh := (Complex.abs_re_le_norm m).trans hmag
      have hgamma : 2 * oppositeReturnGamma ≤ (1 : ℝ) / 16 := by
        norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma]
      rw [div_pow, hrsq]
      exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_right hgamma ha.le])
    · simpa only [hrect, add_zero] using hM
    · intro z hz
      rw [hrect, add_zero] at hz
      have he : ‖M z - z - m‖ ≤ (A.a ^ 4 / 4) * ‖m‖ := by
        convert (hcoord z hz).2.2 using 1 <;> abel
      simpa [RtRectangleDefSpec.rectangleStepVector, phase] using
        (real_step_error ha ha₁ hm hangle he).2
  obtain ⟨Ψ, hΨ, him, hmaps, hconj, hclose⟩ := hstraight c phase X Y _ _ _ M hinput
  simp only [hrect, show 10 * r + 4 * (r / 4) = 11 * r by ring] at hΨ him hmaps hconj hclose
  have hsub := rect_antitone A (show 10 * r + 5 * (r / 4) ≤ 12 * r by linarith)
  refine ⟨Ψ, hΨ, (rect_antitone A (by linarith)).trans him,
    fun z hz => hmaps (hsub hz), fun z hz => ?_, hclose⟩
  simpa [RtRectangleDefSpec.rectangleStepVector, phase] using hconj z (hsub hz)


private theorem choice_from_straightening {d : ℕ} {f : Rat d}
    {μ : SphereCoefficient univ} {ν : UnitPhase}
    {I : OppositeInitialData} {A : OppositeChoice} {p q : ℕ} {m : ℂ} {t E F : ℝ}
    (hI : IsOppositeInitialData f μ ν I) (hA : IsOppositeChoice f I A)
    (hsmall : I.a₀ < 1 / 10000)
    (hp : 0 < p) (hq : 0 < q)
    (hmre : 0 < |m.re|) (hm : |m.re| ≤ 2 * oppositeReturnGamma * A.a)
    (htlo : A.a ≤ |t|) (hthi : |t| ≤ 2 * A.a) (htm : t * m.re ≤ 0)
    (hE : E ≤ A.a / 8) (hF : F ≤ A.a / 16)
    (hnear : ChartPowerNearTranslation f p (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A (10 * Real.sqrt A.a)) m ((A.a ^ 4 / 4) * ‖m‖))
    (hopp : ChartPowerNearTranslation f q (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A 0) (t : ℂ) (2 * A.a ^ 6))
    {Ψ : ℂ → ℂ}
    (hΨ : DiskSpec.UnivalentOn (oppositeRectangle A (11 * Real.sqrt A.a)) Ψ)
    (him : oppositeRectangle A (13 * Real.sqrt A.a) ⊆
      Ψ '' oppositeRectangle A (11 * Real.sqrt A.a))
    (hmaps : MapsTo (fun z => chartInverse (oppositeChartDomain I A) (oppositeChart I A)
      (ratIterate f p (oppositeChart I A z))) (oppositeRectangle A (12 * Real.sqrt A.a))
      (oppositeRectangle A (11 * Real.sqrt A.a)))
    (hconj : ∀ z ∈ oppositeRectangle A (12 * Real.sqrt A.a),
      Ψ (chartInverse (oppositeChartDomain I A) (oppositeChart I A)
        (ratIterate f p (oppositeChart I A z))) = Ψ z + (m.re : ℂ))
    (hclose : ∀ z ∈ oppositeRectangle A (11 * Real.sqrt A.a), ‖Ψ z - z‖ ≤ E ∧
      ‖deriv Ψ z - 1‖ ≤ F) :
    ∃ B : OppositeChoice, IsOppositeChoice f I B ∧ B.a = |m.re| ∧ B.b = |t| ∧
      Real.sqrt B.a < Real.sqrt A.a / 1000 ∧
      oppositeRectangle B (-(8 * B.b + 5 * Real.sqrt B.a)) ⊆
        oppositeRectangle A (15 * Real.sqrt A.a) := by
  let a := A.a
  let r := Real.sqrt a
  let ap := |m.re|
  let bp := |t|
  let rp := Real.sqrt ap
  let sig : ℝ := if 0 ≤ m.re then 1 else -1
  let D := oppositeRectangle A (11 * r)
  let V := oppositeRectangle A (13 * r)
  let U := oppositeChartDomain I A
  let P := oppositeChart I A
  let Ξ := chartInverse D Ψ
  let B : OppositeChoice := ⟨ap, bp, sig, V, A.change ∘ Ξ, Ψ A.zMinus, Ψ A.zPlus, p, q⟩
  have ha : 0 < a := hA.1
  have ha₀ : a ≤ I.a₀ := hA.2.1
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  have hrsq : r ^ 2 = a := Real.sq_sqrt ha.le
  have hr₀ : r < 1 / 100 := by nlinarith
  have hap : 0 < ap := hmre
  have hrp : 0 < rp := Real.sqrt_pos.mpr hap
  have hrap : rp ^ 2 = ap := Real.sq_sqrt hap.le
  have hgamma : 2 * oppositeReturnGamma = (2 : ℝ) / 10^8 := by
    norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma]
  have hquarter : ap ≤ a / 4 := by nlinarith only [hm, ha, hgamma]
  have hrestart : 8 * ap ≤ bp := by nlinarith only [hm, ha, htlo, hgamma]
  have hrnew : rp < r / 1000 := by
    by_contra! h
    have hsq := mul_le_mul h h (by positivity) hrp.le
    nlinarith only [hsq, hrap, hrsq, hm, hgamma, ha]
  have har : 3 * a ≤ r / 2 := by nlinarith only [hrsq, mul_nonneg hr.le (sub_nonneg.mpr hr₀.le), hr]
  have hEr : E ≤ r / 4 := by linarith
  have hEnlarge : 8 * bp + 5 * rp ≤ r := by
    nlinarith only [hthi, hrnew, hrsq, mul_nonneg hr.le (sub_nonneg.mpr hr₀.le), hr]
  have hsign : sig = 1 ∨ sig = -1 := by dsimp [sig]; split <;> simp
  have hsig : sig * ap = m.re := by
    dsimp [sig, ap]
    split <;> rename_i h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have ht : t = -(sig * bp) := by
    have htn : t ≠ 0 := abs_pos.mp (ha.trans_le htlo)
    dsimp [sig, bp]
    split <;> rename_i h
    · have hpm : 0 < m.re := lt_of_le_of_ne h (Ne.symm (abs_pos.mp hmre))
      have ht' := nonpos_of_mul_nonpos_left htm hpm
      simp [abs_of_nonpos ht']
    · have ht' : 0 ≤ t := nonneg_of_mul_nonpos_left htm (lt_of_not_ge h)
      simp [abs_of_nonneg ht']
  have hDsub : D ⊆ oppositeRectangle A (-(8 * A.b + 5 * r)) :=
    rect_antitone A (by linarith [hA.2.2.1])
  have hDU : D ⊆ U := (rect_antitone A (show 10 * r ≤ 11 * r by linarith)).trans hnear.1
  have hInvD (z : ℂ) (hz : z ∈ V) : Ξ z ∈ D := invFunOn_mem (him hz)
  have hInvR (z : ℂ) (hz : z ∈ V) : Ψ (Ξ z) = z := invFunOn_eq (him hz)
  have hInvL (z : ℂ) (hz : z ∈ D) : Ξ (Ψ z) = z := hΨ.2.leftInvOn_invFunOn hz
  obtain ⟨hInv, hInvClose⟩ := inverse_near_identity hΨ (rect_open A _) him
    (fun z hz => (hclose z hz).1) (fun z hz => (hclose z hz).2) (by linarith)
  obtain ⟨hminus, hplus⟩ := old_marks_in_trim hI hA hsmall
  have hminusD : A.zMinus ∈ D := rect_antitone A (by linarith) hminus
  have hplusD : A.zPlus ∈ D := rect_antitone A (by linarith) hplus
  have hminusE : ‖B.zMinus - A.zMinus‖ ≤ E := (hclose _ hminusD).1
  have hplusE : ‖B.zPlus - A.zPlus‖ ≤ E := (hclose _ hplusD).1
  have hsubB := geometry_after_straightening hrnew hEnlarge (hEr.trans (by linarith))
    hminusE hplusE
  have hBC : DiskSpec.UnivalentOn B.changeDomain B.change := by
    have hOld := hA.2.2.2.2.2.2.2.1
    have hmaps' : MapsTo Ξ V A.changeDomain := fun z hz => (hDU (hInvD z hz)).1
    refine ⟨⟨rect_open A _, fun z hz =>
      (hOld.1.2 _ (hmaps' hz)).comp z (hInv.1.2 z hz)⟩,
      hOld.2.comp hInv.2 hmaps'⟩
  have hBU : V ⊆ oppositeChartDomain I B := fun z hz =>
    ⟨hz, (hDU (hInvD z hz)).2⟩
  have hmarks : B.zMinus ∈ oppositeRectangle B 0 ∧ B.zPlus ∈ oppositeRectangle B 0 := by
    obtain ⟨hmr, hpr, hmi, hpi⟩ := mark_bounds hI hA hsmall
    have hmr' := (Complex.abs_re_le_norm _).trans hminusE
    have hpr' := (Complex.abs_re_le_norm _).trans hplusE
    have hmi' := abs_le.mp ((Complex.abs_im_le_norm _).trans hminusE)
    have hpi' := abs_le.mp ((Complex.abs_im_le_norm _).trans hplusE)
    rw [Complex.sub_re] at hmr' hpr'
    simp only [Complex.sub_im] at hmi' hpi'
    have hrm : |B.zMinus.re| < 3 / 2 := by
      have hh := abs_add_le (B.zMinus.re - A.zMinus.re) A.zMinus.re
      rw [sub_add_cancel] at hh
      linarith
    have hrp' : |B.zPlus.re| < 3 / 2 := by
      have hh := abs_add_le (B.zPlus.re - A.zPlus.re) A.zPlus.re
      rw [sub_add_cancel] at hh
      linarith
    have hsep : B.zMinus.im < B.zPlus.im := by
      linarith [(abs_lt.mp hmi).2, (abs_lt.mp hpi).1, hmi'.2, hpi'.1]
    change (|B.zMinus.re| < 3 / 2 + 24 * rp - 0 ∧ _ ∧ _) ∧
      (|B.zPlus.re| < 3 / 2 + 24 * rp - 0 ∧ _ ∧ _)
    exact ⟨⟨by linarith, by change B.zMinus.im - 20 * rp + 0 < _; linarith,
      by change _ < B.zPlus.im + 20 * rp - 0; linarith⟩,
      ⟨by linarith, by change B.zMinus.im - 20 * rp + 0 < _; linarith,
      by change _ < B.zPlus.im + 20 * rp - 0; linarith⟩⟩
  have hnewbudget :
      ∀ z ∈ oppositeRectangle B (-(8 * bp + 5 * rp)),
        max ‖B.change z - z‖ ‖deriv B.change z - 1‖ ≤ I.a₀ - ap := by
    intro z hz
    have hzV : z ∈ V := rect_antitone A (by linarith) (hsubB hz)
    have hx := hInvD z hzV
    have hb := max_le_iff.mp (hA.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ (hDsub hx))
    have hcd := hA.2.2.2.2.2.2.2.1.1.2 _ (hDU hx).1
    have hCnorm : ‖deriv A.change (Ξ z)‖ ≤ 2 := by
      have h := norm_add_le (deriv A.change (Ξ z) - 1) (1 : ℂ)
      rw [sub_add_cancel, norm_one] at h
      linarith [hb.2]
    have hder : deriv B.change z = deriv A.change (Ξ z) * deriv Ξ z :=
      (hcd.hasDerivAt.comp z (hInv.1.2 z hzV).hasDerivAt).deriv
    refine max_le_iff.mpr ⟨?_, ?_⟩
    · change ‖A.change (Ξ z) - z‖ ≤ _
      calc
        ‖A.change (Ξ z) - z‖ ≤ ‖A.change (Ξ z) - Ξ z‖ + ‖Ξ z - z‖ := norm_sub_le_norm_sub_add_norm_sub ..
        _ ≤ I.a₀ - ap := by linarith [hb.1, (hInvClose z hzV).1]
    · rw [hder, show deriv A.change (Ξ z) * deriv Ξ z - 1 =
        deriv A.change (Ξ z) * (deriv Ξ z - 1) + (deriv A.change (Ξ z) - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have hmul := mul_le_mul hCnorm (hInvClose z hzV).2 (norm_nonneg _) (by norm_num)
      linarith [hb.2]
  let W := oppositeRectangle B (-(6 * bp + 4 * rp))
  have hW (z : ℂ) (hz : z ∈ W) : z ∈ oppositeRectangle A (15 * r) :=
    hsubB (rect_antitone B (by linarith [ha, htlo]) hz)
  have hWV : W ⊆ V := fun z hz => rect_antitone A (by linarith) (hW z hz)
  have hinput (z : ℂ) (hz : z ∈ W) : Ξ z ∈ oppositeRectangle A (14 * r) :=
    rect_antitone A (by linarith) (rect_move (hW z hz) (hInvClose z (hWV hz)).1)
  have hstep : ChartPowerOn f p (oppositeChartDomain I B) (oppositeChart I B)
      W (fun z => z + (sig * ap : ℝ)) := by
    refine ⟨hWV.trans hBU, ?_, ?_⟩
    · intro z hz
      apply hBU
      apply rect_antitone A (show 13 * r ≤ 15 * r - ap by linarith)
      apply rect_move (hW z hz)
      rw [hsig, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs]
    · intro z hz
      let x := Ξ z
      let w := chartInverse U P (ratIterate f p (P x))
      have hx : x ∈ oppositeRectangle A (12 * r) := rect_antitone A (by linarith) (hinput z hz)
      have hw : w ∈ D := hmaps hx
      have he := hconj x hx
      change Ψ w = Ψ x + (m.re : ℂ) at he
      rw [hInvR z (hWV hz), ← hsig] at he
      change ratIterate f p (P x) = P (Ξ (z + (sig * ap : ℝ)))
      rw [← he, hInvL w hw]
      have hx₁ := rect_antitone A (show 10 * r ≤ 12 * r by linarith) hx
      exact (near_translation_in_coords
        (opposite_chart_univalent I A hI.1 hA.2.2.2.2.2.2.2.1).2 hnear hx₁).2.1
  have hop : ChartPowerNearTranslation f q (oppositeChartDomain I B) (oppositeChart I B)
      W (-(sig * bp : ℝ) : ℂ) (I.η * bp) := by
    refine ⟨hWV.trans hBU, ?_⟩
    intro z hz
    let x := Ξ z
    have hx := hinput z hz
    obtain ⟨w, _, hw, he⟩ := hopp.2 x (rect_antitone A (by linarith) hx)
    have ha₁ : a ≤ 1 := by linarith
    have hsmallpow : 2 * a ^ 6 ≤ a := by
      have hh : a ^ 5 ≤ 1 / 2 := by
        have hb : a ^ 5 ≤ (1 / 2 : ℝ) ^ 5 := pow_le_pow_left₀ ha.le (by linarith) _
        norm_num at hb
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right hh ha.le]
    have hlen : ‖w - x‖ ≤ 3 * a := by
      have hh := norm_add_le (w - x - (t : ℂ)) (t : ℂ)
      rw [sub_add_cancel, Complex.norm_real, Real.norm_eq_abs] at hh
      linarith
    have hwD : w ∈ D := rect_antitone A (by linarith) (rect_move hx hlen)
    have hxD : x ∈ D := hInvD z (hWV hz)
    have hwV : Ψ w ∈ V := by
      apply rect_antitone A (show 13 * r ≤ (14 * r - 3 * a) - E by linarith)
      exact rect_move (rect_move hx hlen) (hclose w hwD).1
    refine ⟨Ψ w, hBU hwV, ?_, ?_⟩
    · change ratIterate f q (P x) = P (Ξ (Ψ w))
      rwa [hInvL w hwD]
    · let G : ℂ → ℂ := fun u => Ψ u - u
      have hLip : ‖G w - G x‖ ≤ F * ‖w - x‖ :=
        Convex.norm_image_sub_le_of_norm_deriv_le
          (fun u hu => (hΨ.1.2 u hu).sub differentiableAt_id)
          (fun u hu => by
            have hh : deriv G u = deriv Ψ u - 1 :=
              ((hΨ.1.2 u hu).hasDerivAt.sub (hasDerivAt_id u)).deriv
            rw [hh]
            exact (hclose u hu).2) (rect_convex A _) hxD hwD
      rw [← Complex.ofReal_neg, ← ht, ← hInvR z (hWV hz)]
      change ‖Ψ w - Ψ x - (t : ℂ)‖ ≤ I.η * bp
      rw [show Ψ w - Ψ x - (t : ℂ) = (w - x - (t : ℂ)) + (G w - G x) by dsimp [G]; abel]
      refine (norm_add_le _ _).trans ?_
      have hLip' := mul_le_mul hF hlen (norm_nonneg _) (by positivity : 0 ≤ a / 16)
      have haη := ha₀.trans hI.2.2.2.1
      have hη := mul_le_mul haη htlo ha.le (ha.le.trans haη)
      have ha5 : a ^ 4 ≤ 1 / 4 := by
        have hh := pow_le_pow_left₀ ha.le (show a ≤ 1 / 2 by linarith) 4
        norm_num at hh
        linarith
      have h6 := mul_le_mul_of_nonneg_right ha5 (sq_nonneg a)
      nlinarith only [he, hLip, hLip', hη, h6]
  refine ⟨B, ⟨hap, hquarter.trans (by linarith), hrestart, hthi.trans (by linarith [hA.2.2.1, hA.2.2.2.1]),
    hsign, hp, hq, hBC, fun z hz => rect_antitone A (by linarith) (hsubB hz),
    hmarks.1, hmarks.2, ?_, ?_, hnewbudget, hstep, hop⟩, rfl, rfl, hrnew, hsubB⟩
  · change A.change (Ξ (Ψ A.zMinus)) = I.cMinus
    rw [hInvL _ hminusD]
    exact hA.2.2.2.2.2.2.2.2.2.2.2.1
  · change A.change (Ξ (Ψ A.zPlus)) = I.cPlus
    rw [hInvL _ hplusD]
    exact hA.2.2.2.2.2.2.2.2.2.2.2.2.1


open private center_in_trim from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtRelative
open private rectangle_subset_budget from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom

private theorem angle_of_return (direction : OpDirectionSpec.oppositeStepDirection_type)
    {d : ℕ} {hd : 2 ≤ d} {f : Rat d} {μ : SphereCoefficient univ} {ν : UnitPhase}
    {I : ℕ → OppositeInitialData} {A : ℕ → OppositeChoice}
    (hI : OppositeInitialSequence hd f μ atTop ν I)
    (hA : ∀ᶠ n in atTop, IsOppositeChoice f (I n) (A n))
    {p q : ℕ → ℕ} {m : ℕ → ℂ} {t : ℕ → ℝ}
    (hdata : ∀ᶠ n in atTop,
      0 < p n ∧ 0 < q n ∧ m n ≠ 0 ∧ ‖m n‖ ≤ 2 * oppositeReturnGamma * (A n).a ∧
        (A n).a ≤ |t n| ∧ |t n| ≤ 2 * (A n).a ∧ t n * (m n).re ≤ 0)
    (hnear : ∀ᶠ n in atTop, ChartPowerNearTranslation f (p n) (oppositeChartDomain (I n) (A n))
      (oppositeChart (I n) (A n)) (oppositeRectangle (A n) (10 * Real.sqrt (A n).a))
      (m n) ((A n).a ^ 5 * ‖m n‖))
    (hopp : ∀ᶠ n in atTop, ChartPowerNearTranslation f (q n) (oppositeChartDomain (I n) (A n))
      (oppositeChart (I n) (A n)) (oppositeRectangle (A n) 0) (t n : ℂ) (2 * (A n).a ^ 6)) :
    ∀ᶠ n in atTop, |(m n).im| ≤ ((A n).a ^ 4 / 4) * ‖m n‖ := by
  let z n := chartInverse (A n).changeDomain (A n).change (I n).cStar
  let a n := (A n).a
  let U n := oppositeChartDomain (I n) (A n)
  let P n := oppositeChart (I n) (A n)
  let L n := max ‖m n‖ |t n|
  let R n := oppositeRectangle (A n)
  let M n w := chartInverse (U n) (P n) (ratIterate f (p n) (P n w))
  let N n w := chartInverse (U n) (P n) (ratIterate f (q n) (P n w))
  let ρ : ℝ := 1 / 10
  have ha : Tendsto a atTop (𝓝 0) := squeeze_zero' (hA.mono fun _ h => h.1.le)
    (hA.mono fun _ h => h.2.1) (a₀_tendsto hI)
  have hgamma : 2 * oppositeReturnGamma ≤ (1 : ℝ) := by
    norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma]
  have hLpos : ∀ᶠ n in atTop, 0 < L n :=
    (hA.and hdata).mono fun _ ⟨h, hh⟩ => (h.1.trans_le hh.2.2.2.2.1).trans_le (le_max_right _ _)
  have hL : Tendsto L atTop (𝓝 0) := by
    apply squeeze_zero' (hLpos.mono fun _ h => h.le) ?_ (show Tendsto (fun n => 2 * a n) atTop (𝓝 0) by simpa using ha.const_mul 2)
    filter_upwards [hA, hdata] with n h hn
    exact max_le ((hn.2.2.2.1).trans (by nlinarith [mul_le_mul_of_nonneg_right hgamma h.1.le]))
      hn.2.2.2.2.2.1
  have hcent := centralGoodCenter hI hA
  have hraw : ∀ᶠ n in atTop, disk (z n) ρ ⊆ R n (10 * Real.sqrt (a n)) := by
    filter_upwards [hA, hcent, a₀_small hI] with n hn hc hs y hy
    have hr := Real.sqrt_nonneg (a n)
    have hsq : Real.sqrt (a n) ^ 2 = a n := Real.sq_sqrt hn.1.le
    have hrs : Real.sqrt (a n) < 1 / 100 := by
      nlinarith [hn.2.1]
    have hcenter : z n ∈ R n (6 * (1 / 28)) := center_in_trim (by norm_num)
      (by simpa only [show (7 : ℝ) * (1 / 28) = 1 / 4 by norm_num] using hc.2.1)
    have hy' : ‖y - z n‖ ≤ ρ := by
      rw [← dist_eq_norm]
      exact (show dist y (z n) < ρ from hy).le
    exact rect_antitone (A n) (by dsimp [ρ]; linarith) (rect_move hcenter hy')
  have hu : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (U n) (P n) :=
    (hI.2.2.1.and hA).mono fun n ⟨hi, hj⟩ =>
      opposite_chart_univalent (I n) (A n) hi.1 hj.2.2.2.2.2.2.2.1
  have hdom : ∀ᶠ n in atTop, disk (z n) ρ ⊆ U n :=
    (hraw.and hnear).mono fun _ ⟨h, hh⟩ => h.trans hh.1
  have hgood : ∀ᶠ n in atTop, DiskSpec.PlaneSphereUnivalentOn (disk (z n) ρ) (P n) ∧
      0 < p n ∧ 0 < q n ∧ m n ≠ 0 ∧ t n ≠ 0 ∧ 0 < a n ∧ t n * (m n).re ≤ 0 := by
    filter_upwards [hA, hu, hdom, hdata] with n hn hup hsub hd'
    obtain ⟨hp, hq, hm, _, ht, _, htm⟩ := hd'
    exact ⟨⟨⟨Metric.isOpen_ball, fun y hy => hup.1.2 y (hsub hy)⟩, hup.2.mono hsub⟩,
      hp, hq, hm, abs_pos.mp (hn.1.trans_le ht), hn.1, htm⟩
  have hzarg : ∀ᶠ n in atTop, 0 < L n ∧ 0 < (1 : ℝ) / 4 ∧
      disk (z n) (1 / 4) ⊆ oppositeRectangle (A n) (-(8 * (A n).b + 5 * Real.sqrt (A n).a)) ∧
      (A n).change (z n) ∈ RtRectangleDefSpec.trimmedRectangle 5 5 0 \ (I n).exceptional := by
    filter_upwards [hLpos, hcent, hA] with n h hc hn
    exact ⟨h, by norm_num, hc.2.1.trans (rectangle_subset_budget hn), hc.2.2⟩
  have hzoom := goodCenterZoom hI hA hzarg hL
    (show Tendsto (fun n => L n / (1 / 4)) atTop (𝓝 0) by simpa using hL.div_const (1 / 4))
  have hfield : CoefficientTendstoLocallyL1 atTop (fun n => disk 0 (ρ / L n))
      (fun n => planeSphereBeltramiPull (fun w => P n (z n + (L n : ℂ) * w)) μ)
      univ (fun _ => (ν : ℂ)) := by
    refine ⟨?_, hzoom.2⟩
    intro K hK _
    obtain ⟨b, hb, hKb⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    filter_upwards [hLpos, hL.eventually (gt_mem_nhds (show 0 < ρ / b by positivity))]
      with n hn hnb w hw
    have hh := hKb hw
    change dist w 0 < b at hh
    change dist w 0 < _
    rw [lt_div_iff₀ hn]
    exact (mul_lt_mul_of_pos_right hh hn).trans (by
      have ht := (lt_div_iff₀ hb).mp hnb
      linarith)
  have hν : (ν : ℂ) ≠ 0 := norm_pos_iff.mp (by rw [ν.property]; norm_num)
  apply direction_small_angle direction ρ P z p q M N m t a (ν : ℂ)
    hI.2.1 (by norm_num [ρ]) hν hgood ha hL ?_ hfield
  refine ⟨2, by norm_num, ?_⟩
  filter_upwards [hA, hraw, hu, hdata, hnear, hopp, a₀_small hI]
    with n hA' hraw' hu' hn hnear' hopp' hsmall w hw
  have ha' : 0 < a n := hA'.1
  have ha₁ : a n < 1 / 10000 := hA'.2.1.trans_lt hsmall
  have hle : 10 * Real.sqrt (a n) ≥ 0 := by positivity
  have hwρ : w ∈ disk (z n) ρ := Metric.ball_subset_ball (by norm_num [ρ]) hw
  have hx := hraw' hwρ
  obtain ⟨_, hM, hMe⟩ := near_translation_in_coords hu'.2 hnear' hx
  obtain ⟨_, hN, hNe⟩ := near_translation_in_coords hu'.2 hopp'
    (rect_antitone (A n) hle hx)
  have hm₀ : ‖m n‖ ≤ a n := hn.2.2.2.1.trans
    (by nlinarith only [mul_le_mul_of_nonneg_right hgamma ha'.le])
  have hv : |t n| ≤ 2 * a n := hn.2.2.2.2.2.1
  have htlo : a n ≤ |t n| := hn.2.2.2.2.1
  have hae : a n ^ 5 ≤ 1 := by simpa using pow_le_pow_left₀ ha'.le (show a n ≤ 1 by linarith) 5
  have hay : 2 * a n ^ 6 ≤ a n := by
    have hh := pow_le_pow_left₀ ha'.le (show a n ≤ 1 / 2 by linarith) 5
    norm_num at hh
    nlinarith only [mul_le_mul_of_nonneg_right hh ha'.le, ha']
  change ‖M n w - (w + m n)‖ ≤ a n ^ 5 * ‖m n‖ at hMe
  change ‖N n w - (w + (t n : ℂ))‖ ≤ 2 * a n ^ 6 at hNe
  have hMdist : dist (M n w) w ≤ 3 * a n := by
    rw [dist_eq_norm]
    have hh := norm_add_le (M n w - (w + m n)) (m n)
    rw [show M n w - (w + m n) + m n = M n w - w by abel] at hh
    have he := hMe.trans (by simpa using mul_le_mul_of_nonneg_right hae (norm_nonneg (m n)))
    exact hh.trans (by linarith)
  have hNdist : dist (N n w) w ≤ 3 * a n := by
    rw [dist_eq_norm]
    have hh := norm_add_le (N n w - (w + (t n : ℂ))) (t n : ℂ)
    rw [show N n w - (w + (t n : ℂ)) + (t n : ℂ) = N n w - w by abel,
      Complex.norm_real, Real.norm_eq_abs] at hh
    linarith
  have hwz : dist w (z n) < ρ / 2 := hw
  refine ⟨?_, ?_, hM, hN, ?_, ?_⟩
  · change dist (M n w) (z n) < ρ
    have ht := dist_triangle (M n w) w (z n)
    dsimp [ρ] at hwz ⊢
    linarith
  · change dist (N n w) (z n) < ρ
    have ht := dist_triangle (N n w) w (z n)
    dsimp [ρ] at hwz ⊢
    linarith
  · exact hMe.trans (by nlinarith only [mul_nonneg (pow_nonneg ha'.le 5) (norm_nonneg (m n))])
  · have ht := mul_le_mul_of_nonneg_left htlo (show 0 ≤ 2 * a n ^ 5 by positivity)
    exact hNe.trans (by nlinarith only [ht])


private theorem power_near_from_propagation {d : ℕ} {f : Rat d}
    {A : OppositeChoice} {U : Set ℂ} {P : ℂ → S} {m : ℂ} {p : ℕ} {C e : ℝ}
    (hprop : PropagatedReturn f U P (oppositeRectangle A (4 * Real.sqrt A.a)) A.a C p m)
    (herr : ∀ z ∈ oppositeRectangle A (10 * Real.sqrt A.a),
      ‖chartInverse U P (ratIterate f p (P z)) - z - m‖ ≤ e) :
    ChartPowerNearTranslation f p U P (oppositeRectangle A (10 * Real.sqrt A.a)) m e := by
  have hsub := rect_antitone A (show 4 * Real.sqrt A.a ≤ 10 * Real.sqrt A.a by
    linarith [Real.sqrt_nonneg A.a])
  refine ⟨fun z hz => (hprop.1 (hsub hz)).1, fun z hz => ?_⟩
  have hi : ratIterate f p (P z) ∈ P '' U := (hprop.1 (hsub hz)).2
  exact ⟨chartInverse U P _, invFunOn_mem hi, (invFunOn_eq hi).symm, herr _ hz⟩

private theorem straightening_budget {a r C : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hsq : r ^ 2 = a) (hε : r ^ 3 ≤ 1 / 1024) (hE : 16 * C * r ^ 4 ≤ 1 / 8)
    (hF : 64 * C * r ^ 3 ≤ 1 / 16) :
    a ^ 4 ≤ (r / 4) ^ 5 ∧ C * a ^ 4 / (r / 4) ^ 2 ≤ a / 8 ∧
      C * a ^ 4 / (r / 4) ^ 3 ≤ a / 16 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← hsq]
    nlinarith only [mul_le_mul_of_nonneg_right hε (pow_nonneg hr.le 5)]
  · calc
      C * a ^ 4 / (r / 4) ^ 2 = (16 * C * r ^ 4) * a := by
        rw [← hsq]
        field_simp
        ring
      _ ≤ a / 8 := by nlinarith only [mul_le_mul_of_nonneg_right hE ha.le]
  · calc
      C * a ^ 4 / (r / 4) ^ 3 = (64 * C * r ^ 3) * a := by
        rw [← hsq]
        field_simp
        ring
      _ ≤ a / 16 := by nlinarith only [mul_le_mul_of_nonneg_right hF ha.le]

end OppositeImprovementProof

open OppositeImprovementProof

theorem improveOppositeChoice_conditional
    (direction : OpDirectionSpec.oppositeStepDirection_type)
    (balance : RtBalanceSpec.balanceOppositeSteps_type) :
    improveOppositeChoice_type := by
  classical
  intro d hd f μ ν I A hI hA
  let a n := (A n).a
  let r n := Real.sqrt (a n)
  let U n := oppositeChartDomain (I n) (A n)
  let P n := oppositeChart (I n) (A n)
  let R n := oppositeRectangle (A n)
  obtain ⟨s, b₁, hbal⟩ := balanced_eventually balance hI hA
  obtain ⟨q, p, m, C, K, c, _, _, hc, hret, _, _, hest⟩ :=
    relative_opposite_returns hd f μ ν I A s b₁ hI hA hbal
  have ha : Tendsto a atTop (𝓝 0) := squeeze_zero' (hA.mono fun _ h => h.1.le)
    (hA.mono fun _ h => h.2.1) (a₀_tendsto hI)
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa [r, Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ha
  have hnear_of {e : ℕ → ℝ}
      (he : ∀ᶠ n in atTop, K * Real.exp (-c / r n) ≤ e n) :
      ∀ᶠ n in atTop, ChartPowerNearTranslation f (p n) (U n) (P n) (R n (10 * r n))
        (m n) (e n * ‖m n‖) := by
    filter_upwards [he, hret, hest] with n hen hn he'
    apply power_near_from_propagation hn.2.1
    intro z hz
    exact (he'.2 z hz).trans (by
      have hh := mul_le_mul_of_nonneg_right hen (norm_nonneg (m n))
      convert hh using 1 <;> ring)
  have hnear : ∀ᶠ n in atTop, ChartPowerNearTranslation f (p n) (U n) (P n) (R n (10 * r n))
      (m n) ((a n) ^ 5 * ‖m n‖) := hnear_of (by
    have he := exp_eventually_le_pow (hA.mono fun _ h => h.1) ha (K := K) hc
      (show (0 : ℝ) < 1 by norm_num) 5
    simpa only [r, one_mul] using he)
  have hnear' : ∀ᶠ n in atTop, ChartPowerNearTranslation f (p n) (U n) (P n) (R n (10 * r n))
      (m n) ((a n) ^ 4 / 4 * ‖m n‖) := hnear_of (by
    have he := exp_eventually_le_pow (hA.mono fun _ h => h.1) ha (K := K) hc
      (show (0 : ℝ) < 1 / 4 by norm_num) 4
    exact he.mono fun _ hh => hh.trans (by ring_nf; exact le_rfl))
  let Comp n j t := 0 < j ∧ a n ≤ |t| ∧ |t| ≤ 2 * a n ∧ t * (m n).re ≤ 0 ∧
    ChartPowerNearTranslation f j (U n) (P n) (R n 0) (t : ℂ) (2 * (a n) ^ 6)
  let compare (n : ℕ) := if h : ∃ pair : ℕ × ℝ, Comp n pair.1 pair.2 then h.choose else (1, 1)
  let j n := (compare n).1
  let t n := (compare n).2
  have hcompare : ∀ᶠ n in atTop, Comp n (j n) (t n) := by
    filter_upwards [hA, hbal] with n hn hbn
    obtain ⟨k, v, h⟩ := select_comparison_step hn hbn (m n)
    have hex : ∃ pair : ℕ × ℝ, Comp n pair.1 pair.2 := ⟨(k, v), h⟩
    simpa only [j, t, compare, dite_eq_left hex] using hex.choose_spec
  have hdata : ∀ᶠ n in atTop, 0 < p n ∧ 0 < j n ∧ m n ≠ 0 ∧
      ‖m n‖ ≤ 2 * oppositeReturnGamma * a n ∧
      a n ≤ |t n| ∧ |t n| ≤ 2 * a n ∧ t n * (m n).re ≤ 0 := by
    filter_upwards [hret, hest, hcompare] with n hn he hcomp
    exact ⟨hn.1.1.1, hcomp.1, he.1, hn.2.2.1, hcomp.2.1, hcomp.2.2.1, hcomp.2.2.2.1⟩
  have hangle := angle_of_return direction hI hA hdata hnear
    (hcompare.mono fun _ h => h.2.2.2.2)
  obtain ⟨r₀, C', hr₀, _, hstraight⟩ := opStraight (1 / 2) 3 (by norm_num) (by norm_num)
  have hεlim : Tendsto (fun n => r n ^ 3) atTop (𝓝 0) := by simpa using hr.pow 3
  have hElim : Tendsto (fun n => 16 * C' * r n ^ 4) atTop (𝓝 0) :=
    by simpa using (hr.pow 4).const_mul (16 * C')
  have hFlim : Tendsto (fun n => 64 * C' * r n ^ 3) atTop (𝓝 0) :=
    by simpa using (hr.pow 3).const_mul (64 * C')
  have hrlim : Tendsto (fun n => r n / 4) atTop (𝓝 0) := by simpa using hr.div_const 4
  let Outcome n B := IsOppositeChoice f (I n) B ∧
    B.a ≤ 2 * oppositeReturnGamma * a n ∧ Real.sqrt B.a < r n / 1000 ∧
    a n ≤ B.b ∧ B.b ≤ 2 * a n ∧
    oppositeRectangle B (-(8 * B.b + 5 * Real.sqrt B.a)) ⊆ R n (15 * r n) ∧
    2 * B.a < a n / 2
  have hex : ∀ᶠ n in atTop, ∃ B, Outcome n B := by
    filter_upwards [hI.2.2.1, hA, a₀_small hI, hdata, hnear', hcompare, hangle,
      hrlim.eventually (gt_mem_nhds hr₀),
      hεlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 1024 by norm_num)),
      hElim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 8 by norm_num)),
      hFlim.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))]
      with n hin han hsmall hn hret' hcomp hang hrn hε hE hF
    have hap : 0 < a n := han.1
    obtain ⟨hε', hE', hF'⟩ := straightening_budget hap (Real.sqrt_pos.mpr hap)
      (Real.sq_sqrt hap.le) hε hE hF
    obtain ⟨hmre, Ψ, hΨ, him, hmaps, hconj, hclose⟩ :=
      straightens_return hstraight hin han hsmall hrn hε' hn.2.2.1 hn.2.2.2.1 hang hret'
    have hmag := (Complex.abs_re_le_norm _).trans hn.2.2.2.1
    obtain ⟨B, hB, hBa, hBb, hBr, hBrect⟩ := choice_from_straightening
      hin han hsmall hn.1 hcomp.1 hmre hmag hcomp.2.1 hcomp.2.2.1 hcomp.2.2.2.1
      hE' hF' hret' hcomp.2.2.2.2 hΨ him hmaps hconj hclose
    refine ⟨B, hB, by rwa [hBa], hBr, by rw [hBb]; exact hcomp.2.1,
      by rw [hBb]; exact hcomp.2.2.1, hBrect, ?_⟩
    have hgamma : 4 * oppositeReturnGamma < (1 : ℝ) / 2 := by
      norm_num [oppositeReturnGamma, RtOppDataSpec.oppositeReturnGamma]
    rw [hBa]
    nlinarith only [mul_lt_mul_of_pos_right hgamma hap, hmag]
  let B n := if h : ∃ B, Outcome n B then h.choose else A n
  have hB : ∀ᶠ n in atTop, Outcome n (B n) := by
    filter_upwards [hex] with n hn
    simpa only [B, dite_eq_left hn] using hn.choose_spec
  filter_upwards [hB, hI.2.2.1, a₀_small hI, centralGoodCenter hI (hB.mono fun _ h => h.1)]
    with n hBn hin hsmall hcenter
  obtain ⟨h, hm⟩ := marked_le_two_steps hin hBn.1 hsmall hcenter.2.1 hcenter.1
  exact ⟨B n, hBn.1, hBn.2.1, hBn.2.2.1, hBn.2.2.2.1, hBn.2.2.2.2.1,
    hBn.2.2.2.2.2.1, h, hm, hBn.2.2.2.2.2.2⟩

end YeChenII

theorem _root_.«YeChenII».«improveOppositeChoice» : _root_.«YeChenII».«RtImprovementSpec».«improveOppositeChoice_type» :=
  @_root_.«YeChenII».«improveOppositeChoice_conditional» (@_root_.«YeChenII».«oppositeStepDirection») (@_root_.«YeChenII».«balanceOppositeSteps»)
