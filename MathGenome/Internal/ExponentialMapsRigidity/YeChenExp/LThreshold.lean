import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LThreshold
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LEntryBounds
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LMarkedBranches
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.MRescale
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Order.Field

import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LInfimum
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSeparated
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallCrossing
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.LSmallReturns
open Filter Function Set MeasureTheory
open scoped ENNReal Topology BigOperators

namespace YeChenExp

open Specs.YeChenExp
open Specs.YeChenExp.LThreshold Specs.YeChenExp.LSeparated
open Specs.YeChenExp.LInfimum Specs.YeChenExp.LSmallCrossing Specs.YeChenExp.LSmallReturns
open Specs.YeChenExp.CPuzzleDef Specs.YeChenExp.CWidthDef Specs.YeChenExp.CHeightDef
open Specs.YeChenExp.CInverse Specs.YeChenExp.LEntries Specs.YeChenExp.Limits
open Specs.YeChenExp.LMarkedBranches Specs.YeChenExp.Scales

private theorem liftInner {U V : FreeUltrafilter} {P : ℕ → Prop}
    (h : ∀ᶠ n in freeFilter U, P n) :
    ∀ᶠ p in jointFilter (freeFilter V) (freeFilter U), P p.2 :=
  eventually_curry_iff.mpr (Eventually.of_forall fun _ => h)

private theorem real_zero_of_bounds {ι : Type*} {F : Filter ι} {g : ι → ℝ}
    (hn : ∀ᶠ p in F, 0 ≤ g p)
    (hb : ∀ ε > 0, ∀ᶠ p in F, g p < ε) :
    Tendsto g F (𝓝 0) :=
  tendsto_order.2 ⟨fun _ h => hn.mono fun _ hp => h.trans_le hp, hb⟩

private theorem width_antitone (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m : ℕ) :
    Antitone (relativeWidth c Γ x q m) := by
  intro i j hij
  unfold relativeWidth
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  have bounds (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ Specs.YeChenExp.CLossDef.B t ∧ Specs.YeChenExp.CLossDef.B t ≤ 1 := by
    change 0 ≤ (if t = 0 then 1 else t / Real.sinh t) ∧
      (if t = 0 then 1 else t / Real.sinh t) ≤ 1
    by_cases he : t = 0
    · simp [he]
    · rw [ite_eq_right he]
      have hp := lt_of_le_of_ne ht (Ne.symm he)
      have hs := Real.sinh_pos_iff.mpr hp
      exact ⟨(div_pos hp hs).le, (div_le_one hs).mpr (Real.self_le_sinh_iff.mpr ht)⟩
  apply Finset.prod_le_prod_of_subset_of_le_one₀
  · intro t ht
    exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht).1, (Finset.mem_Ico.mp ht).2.trans_le hij⟩
  · exact fun t _ => (bounds _ ENNReal.toReal_nonneg).1
  · exact fun t _ _ => (bounds _ ENNReal.toReal_nonneg).2

private theorem width_nonneg (c : ℂ) (Γ : Set ℂ) (x : ℂ) (q m i : ℕ) :
    0 ≤ relativeWidth c Γ x q m i := by
  unfold relativeWidth
  apply mul_nonneg ENNReal.toReal_nonneg
  apply Finset.prod_nonneg
  intro j _
  change 0 ≤ (if (lagHeight c Γ x q m j).toReal = 0 then 1 else
    (lagHeight c Γ x q m j).toReal / Real.sinh (lagHeight c Γ x q m j).toReal)
  split
  · exact zero_le_one
  · exact div_nonneg ENNReal.toReal_nonneg (Real.sinh_nonneg_iff.mpr ENNReal.toReal_nonneg)

private theorem lagPoint_suffix (c x : ℂ) {q t j : ℕ} (ht : t ≤ q) (hj : j ≤ t) :
    lagPoint c (lagPoint c x q t) t j = lagPoint c x q j := by
  change (Exp.f c)^[t - j] ((Exp.f c)^[q - t] x) = (Exp.f c)^[q - j] x
  rw [← Function.iterate_add_apply, show t - j + (q - t) = q - j by omega]

private theorem width_suffix (c : ℂ) (Γ : Set ℂ) (x : ℂ) {q t j : ℕ} (m : ℕ)
    (ht : t ≤ q) (hj : j ≤ t) :
    relativeWidth c Γ (lagPoint c x q t) t m j = relativeWidth c Γ x q m j := by
  have eqHeight (k : ℕ) (hk : k ≤ t) :
      lagHeight c Γ (lagPoint c x q t) t m k = lagHeight c Γ x q m k := by
    change Geometry.green (puzzlePiece c Γ (m + k) (lagPoint c (lagPoint c x q t) t k)) 0
      (lagPoint c (lagPoint c x q t) t k) =
        Geometry.green (puzzlePiece c Γ (m + k) (lagPoint c x q k)) 0 (lagPoint c x q k)
    rw [lagPoint_suffix c x ht hk]
  unfold relativeWidth
  rw [eqHeight 0 (Nat.zero_le _)]
  congr 1
  apply Finset.prod_congr rfl
  intro k hk
  rw [eqHeight k ((Finset.mem_Ico.mp hk).2.le.trans hj)]

-- The two stages are kept separate so the scale-selection argument uses
-- only the marked-history estimates and the exact crossing interface.
private theorem threshold_before_crossing
    (infimum : markedWidthInfimum_type) (separated : effectiveReturnDistancesSeparated_type)
    (returns : smallReturns_type)
    {c : ℂ} {Γ E : Set ℂ} {μ : ℂ → ℂ} {U : FreeUltrafilter}
    {r : ℕ → ℝ} {α : ℝ} {ν : ProbabilityMeasure ℂ}
    (reg : MRegime.MRegime c μ) (boundary : PuzzleBoundary c Γ) (scale : IsScale U r)
    (source : FirstEntrySource c Γ μ E) (radius : IsEntryRadius c U r α)
    (distribution : IsEntryDistributionLimit c U r α E ν)
    (m : ℕ) {w : ℂ} {x : ℕ → ℂ} (marked : IsMarkedEntrySequence c U r α E ν w x)
    (V : FreeUltrafilter) (l : ℕ × ℕ → ℕ) (u : ℕ × ℕ → ℝ) :
    let F := jointFilter (freeFilter V) (freeFilter U)
    let Q n := orbitFirstEntryTime c r α n (x n)
    let W n := relativeWidth c Γ (x n) (Q n) m
    let Δ n j := ‖rescaledLagPoint c (x n) (r n) (Q n) j - rescaledFirstEntry c r α n (x n)‖
    let e (p : ℕ × ℕ) := W p.2 (l p)
    let eStar h := limUnder (freeFilter U) (fun n => (e (h, n) : EReal))
    (∀ h, (fun n => l (h, n)) ∈ effectiveTimes c U r ∧
      ∀ᶠ n in freeFilter U, 1 ≤ l (h, n) ∧ l (h, n) ≤ Q n) →
    Tendsto (fun p => Δ p.2 (l p)) F (𝓝 0) →
    (∀ᶠ p in F, 0 < u p ∧ ∀ j, 1 ≤ j → j < l p → u p ≤ Δ p.2 j) →
    (∀ i ∈ effectiveTimes c U r, ∀ᶠ p in F, i p.2 < l p) ∧
    Tendsto (fun p => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) ∧
    Tendsto e F (𝓝 0) ∧
    (∀ h, 0 < eStar h ∧
      Tendsto (fun n => (e (h,n) : EReal)) (freeFilter U) (𝓝 (eStar h))) ∧
    (∀ᶠ h in freeFilter V, eStar h < ⊤) ∧
    Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) ∧ Tendsto u F (𝓝 0) := by
  intro F Q W Δ e eStar hrow hΔ hu
  have : NeBot (freeFilter U) := U.1.neBot
  have : NeBot (freeFilter V) := V.1.neBot
  have hlag : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun h => (hrow h).2)
  have hpass (i : ℕ → ℕ) (hi : i ∈ effectiveTimes c U r) :
      ∀ᶠ p in F, i p.2 < l p := by
    let j n := max 1 (i n)
    have hj : j ∈ effectiveTimes c U r := by
      rcases hi with ⟨δ, hδ, hcut⟩
      have ht : ∀ᶠ n in freeFilter U, δ * r n < ‖Exp.a c 1‖ := by
        apply (scale.2.const_mul δ).eventually_lt_const
        rw [mul_zero]
        exact norm_pos_iff.mpr (by simpa [Exp.a, Exp.f] using boundary.1)
      refine ⟨δ, hδ, (hcut.and ht).mono fun n hn => ?_⟩
      by_cases h : 1 ≤ i n
      · simpa [j, max_eq_right h] using hn.1
      · change ENNReal.ofReal (δ * r n) ≤ Exp.b c (max 1 (i n))
        rw [max_eq_left (show i n ≤ 1 by omega)]
        change ENNReal.ofReal (δ * r n) ≤
          (Finset.Icc 1 1).inf (fun j => ENNReal.ofReal ‖Exp.a c j‖)
        simpa using ENNReal.ofReal_le_ofReal hn.2.le
    have hpos : ∀ᶠ n in freeFilter U, 1 ≤ j n := Eventually.of_forall fun _ => le_max_left ..
    obtain ⟨hlim, hconv⟩ := separated reg boundary scale source radius distribution m marked j hj hpos
    obtain ⟨ε, hε, hεlim⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : EReal) <
        limUnder (freeFilter U) (fun n => (minimumReturnDistance c (x n) (r n) (Q n) (j n) : EReal)) := by
      rcases EReal.lt_iff_exists_real_btwn.mp hlim with ⟨ε, ha, hb⟩
      exact ⟨ε, by exact_mod_cast ha, hb⟩
    have hsep := liftInner (V := V) (hconv.eventually_const_lt hεlim)
    filter_upwards [hsep, hΔ.eventually_lt_const hε, hlag] with p hp hsmall hlp
    by_contra! hle
    have hlmem : l p ∈ Finset.Icc 1 (j p.2) :=
      Finset.mem_Icc.mpr ⟨hlp.1, hle.trans (le_max_right 1 _)⟩
    have hmin : minimumReturnDistance c (x p.2) (r p.2) (Q p.2) (j p.2) ≤ Δ p.2 (l p) := by
      unfold minimumReturnDistance Δ
      rw [dite_eq_left (le_max_left 1 (i p.2))]
      have hmin := Finset.inf'_le
        (fun j => ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) j -
          rescaledLagPoint c (x p.2) (r p.2) (Q p.2) 0‖) hlmem
      exact hmin.trans_eq (congrArg (fun z => ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (l p) - z‖)
        (rescaledLagPoint_firstEntry c r α p.2 (x p.2)))
    exact (not_lt_of_ge hmin) (hsmall.trans (EReal.coe_lt_coe_iff.mp hp))
  have hb : Tendsto (fun p : ℕ × ℕ => (Exp.b c (l p)).toReal / r p.2) F (𝓝 0) := by
    refine real_zero_of_bounds (Eventually.of_forall fun p =>
      div_nonneg ENNReal.toReal_nonneg (scale.1 p.2).le) fun ε hε => ?_
    let i := cutoffTime c r ε
    have hi : i ∈ effectiveTimes c U r := ⟨ε, hε, Eventually.of_forall fun n =>
      (cutoffTime_isGreatest c r ε n reg.2 (scale.1 n) hε).1⟩
    filter_upwards [hpass i hi] with p hp
    apply (div_lt_iff₀ (scale.1 p.2)).2
    have hlt : Exp.b c (l p) < ENNReal.ofReal (ε * r p.2) :=
      lt_of_not_ge fun hn => hp.not_ge ((le_cutoffTime_iff c r ε p.2 (l p)
        reg.2 (scale.1 p.2) hε).2 hn)
    simpa [ENNReal.toReal_ofReal (mul_nonneg hε.le (scale.1 p.2).le)] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt
  obtain ⟨hWQ, hwidth, hiInf, _⟩ := infimum reg boundary scale source radius distribution m marked
  have he : Tendsto e F (𝓝 0) := by
    refine real_zero_of_bounds (Eventually.of_forall fun p => width_nonneg c Γ _ _ m _) fun ε hε => ?_
    have hlt : (⨅ i : {i ∈ effectiveTimes c U r | ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ Q n},
        limUnder (freeFilter U) (fun n => (W n (i.val n) : EReal))) < (ε : EReal) := by
      have hiInf' : (⨅ i : {i ∈ effectiveTimes c U r | ∀ᶠ n in freeFilter U, 1 ≤ i n ∧ i n ≤ Q n},
          limUnder (freeFilter U) (fun n => (W n (i.val n) : EReal))) = 0 := hiInf
      rw [hiInf']
      exact_mod_cast hε
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp hlt
    have hsmall := liftInner (V := V) ((hwidth i.val i.property).2.eventually_lt_const hi)
    filter_upwards [hpass i.val i.property.1, hsmall] with p hp hs
    exact (width_antitone c Γ _ _ m hp.le).trans_lt (EReal.coe_lt_coe_iff.mp hs)
  have hstar (h : ℕ) : 0 < eStar h ∧
      Tendsto (fun n => (e (h,n) : EReal)) (freeFilter U) (𝓝 (eStar h)) :=
    hwidth (fun n => l (h,n)) ⟨(hrow h).1, (hrow h).2⟩
  have hfinite : ∀ᶠ h in freeFilter V, eStar h < ⊤ := by
    have hone := eventually_curry_iff.mp (he.eventually_lt_const zero_lt_one)
    filter_upwards [hone] with h hh
    apply lt_of_le_of_lt _ (EReal.coe_lt_top (1 : ℝ))
    apply le_of_tendsto (hstar h).2
    exact hh.mono fun n hn => EReal.coe_le_coe_iff.mpr hn.le
  have hratioW : Tendsto (fun p => W p.2 (Q p.2) / e p) F (𝓝 0) := by
    have hδ (h : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in freeFilter U, δ < e (h,n) := by
      obtain ⟨δ, hp, hl⟩ := EReal.lt_iff_exists_real_btwn.mp (hstar h).1
      exact ⟨δ, by exact_mod_cast hp, ((hstar h).2.eventually_const_lt hl).mono
        fun n hn => EReal.coe_lt_coe_iff.mp hn⟩
    have hn : ∀ᶠ p in F, 0 ≤ W p.2 (Q p.2) / e p :=
      Eventually.of_forall fun p => div_nonneg (width_nonneg c Γ _ _ m _) (width_nonneg c Γ _ _ m _)
    refine real_zero_of_bounds hn fun ε hε => eventually_curry_iff.mpr ?_
    apply Eventually.of_forall
    intro h
    obtain ⟨δ, hp, hδ⟩ := hδ h
    filter_upwards [hδ, hWQ.eventually_lt_const (mul_pos hε hp)] with n hd hn
    exact (div_lt_iff₀ (hp.trans hd)).mpr (hn.trans (mul_lt_mul_of_pos_left hd hε))
  have huz : Tendsto u F (𝓝 0) := by
    let η (h : ℕ) : ℝ := ((h : ℝ) + 1)⁻¹
    have ηpos (h : ℕ) : 0 < η h := inv_pos.mpr (by positivity)
    have ηanti : Antitone η := by
      intro a b hab
      exact (inv_le_inv₀ (by positivity : 0 < (b : ℝ) + 1)
        (by positivity : 0 < (a : ℝ) + 1)).mpr (by exact_mod_cast Nat.succ_le_succ hab)
    have ηzero : Tendsto η atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    obtain ⟨_, D, γ, d, hd, hD, hγ, hconv, _, _⟩ :=
      returns reg boundary scale source radius distribution m marked V η ηpos ηanti ηzero
    have hzero : (0 : ℂ) ∈ Base.disk 0 d := Metric.mem_ball_self hd
    have hnormalized := (hconv.tendsto_at hzero).norm
    have hnormalized' : Tendsto (fun p : ℕ × ℕ =>
        ‖γ p (rescaledFirstEntry c r α p.2 (x p.2)) - rescaledFirstEntry c r α p.2 (x p.2)‖ / η p.1)
        F (𝓝 0) := by
      simpa only [mul_zero, add_zero, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (ηpos _), id_eq, norm_zero] using hnormalized
    refine real_zero_of_bounds (hu.mono fun _ hp => hp.1.le) fun ε hε => ?_
    have hsmall : ∀ᶠ p in F, Δ p.2 (D p.1 p.2) < ε := by
      have hη : ∀ᶠ p : ℕ × ℕ in F, η p.1 < ε :=
        eventually_curry_iff.mpr (((ηzero.mono_left V.2).eventually_lt_const hε).mono
          fun _ hh => Eventually.of_forall fun _ => hh)
      filter_upwards [hnormalized'.eventually_lt_const zero_lt_one, hγ, hη] with p hp hg hv
      rw [hg.2.1] at hp
      exact ((div_lt_iff₀ (ηpos p.1)).mp hp).trans_le (by linarith)
    obtain ⟨h, hsmallrow⟩ := (eventually_curry_iff.mp hsmall).exists
    filter_upwards [hpass (D h) (hD h).2.1,
      liftInner (V := V) (((hD h).2.2).mono fun _ hp => hp.1),
      liftInner (V := V) hsmallrow, hu] with p hp hpos hlt hthr
    exact (hthr.2 _ hpos hp).trans_lt hlt
  exact ⟨hpass, hb, he, hstar, hfinite, hratioW, huz⟩

/-- Conditional form of the threshold estimates, using the four frozen
marked-history results as explicit premises. -/
theorem closestReturnThreshold_conditional
    (infimum : markedWidthInfimum_type)
    (separated : effectiveReturnDistancesSeparated_type)
    (crossing : smallCrossing_type)
    (returns : smallReturns_type) :
    closestReturnThreshold_type := by
  intro c Γ E μ U r α ν reg boundary scale source radius distribution m w x marked V l u
    F Q W Δ e eStar hrow hΔ hu
  obtain ⟨hpass, hb, he, hstar, hfinite, hratioW, huz⟩ :=
    threshold_before_crossing infimum separated returns reg boundary scale source radius
      distribution m marked V l u (fun h => ⟨(hrow h).1,
        (hrow h).2.mono fun _ hp => ⟨hp.1, hp.2.1⟩⟩) hΔ
      (hu.mono fun _ hp => ⟨hp.1, hp.2.2⟩)
  refine ⟨hpass, hb, he, hstar, hfinite, hratioW, huz, ?_⟩
  have hlag : ∀ᶠ p in F, 1 ≤ l p ∧ l p ≤ Q p.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun h =>
      (hrow h).2.mono fun _ hp => ⟨hp.1, hp.2.1⟩)
  have hepos : ∀ᶠ p in F, 0 < e p := eventually_curry_iff.mpr
    (Eventually.of_forall fun h => ((hstar h).2.eventually_const_lt (hstar h).1).mono
      fun n hn => by exact_mod_cast hn)
  let v (p : ℕ × ℕ) := e p + u p
  have hvz : Tendsto v F (𝓝 0) := by
    change Tendsto e F (𝓝 0) at he
    change Tendsto u F (𝓝 0) at huz
    have hadd := he.add huz
    rw [zero_add] at hadd
    exact hadd
  have hα : 0 < α := zero_lt_one.trans radius.1.1
  have hentry := firstEntryTime (U := U) source scale radius
  have hpre : ∀ᶠ n in freeFilter U, ∀ j < Q n, α * r n < ‖(Exp.f c)^[j] (x n)‖ := by
    obtain ⟨δ, hd, hall⟩ := firstEntryRecordBounds (U := U) boundary.1 source radius 1 zero_lt_one
    exact (scale.2.eventually_lt_const hd).mono fun n hn =>
      (hall n (scale.1 n) hn (x n) (marked.2.1 n)).1
  let fpair : ℕ × ℕ → ℕ := Nat.pairEquiv
  let q (k : ℕ) := l (Nat.unpair k)
  let z (k : ℕ) := lagPoint c (x (Nat.unpair k).2) (Q (Nat.unpair k).2) (q k)
  let v' (k : ℕ) := v (Nat.unpair k)
  let J := historyFilter U (some V)
  let R (k : ℕ) := r (Nat.unpair k).2
  have hmap : Tendsto fpair F J := le_rfl
  have hpair (p : ℕ × ℕ) : Nat.unpair (fpair p) = p :=
    Nat.pairEquiv.symm_apply_apply p
  have hunpack {P : ℕ → Prop} (h : ∀ᶠ k in J, P k) : ∀ᶠ p in F, P (fpair p) :=
    hmap.eventually h
  have hadm : ∀ᶠ k in J, 1 ≤ q k ∧ PuzzleAdmissible c Γ (z k) (q k) m ∧
      0 < v' k ∧ relativeWidth c Γ (z k) (q k) m (q k) < v' k ∧
      ∀ j, 1 ≤ j → j ≤ q k → α * R k ≤ ‖lagPoint c (z k) (q k) j‖ := by
    change ∀ᶠ k in map fpair F, _
    rw [eventually_map]
    filter_upwards [hlag, hepos, hu, liftInner (V := V) hpre] with p hl hpe hup hprev
    simp only [q, z, v', R, hpair]
    refine ⟨hl.1, ?_, add_pos hpe hup.1, ?_, ?_⟩
    · intro j hj
      change PuzzlePieceDefined c Γ (m + j) (lagPoint c (lagPoint c (x p.2) (Q p.2) (l p)) (l p) j)
      rw [lagPoint_suffix c _ hl.2 hj]
      have hav := (source.2.2.2.2.1 (x p.2) (marked.2.1 p.2)).2.2.1
      change (Exp.f c)^[m + j] ((Exp.f c)^[Q p.2 - j] (x p.2)) ∉ Γ
      rw [← Function.iterate_add_apply]
      exact hav _
    · rw [width_suffix c Γ _ m hl.2 le_rfl]
      exact lt_add_of_pos_right _ hup.1
    · intro j hj hjl
      rw [lagPoint_suffix c _ hl.2 hjl]
      exact (hprev (Q p.2 - j) (by omega)).le
  have hz : Tendsto (fun k => lagPoint c (z k) (q k) 0 / (R k : ℂ)) J (𝓝 w) := by
    change Tendsto _ (map fpair F) _
    rw [tendsto_map'_iff]
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) F (freeFilter U) := by
      intro A hA
      exact liftInner (V := V) (P := fun n => n ∈ A) hA
    refine (marked.2.2.comp hsnd).congr' ?_
    filter_upwards [hlag] with p hl
    simp only [z, q, R, Function.comp_apply, hpair, lagPoint_suffix c _ hl.2 (Nat.zero_le _)]
    exact (rescaledLagPoint_firstEntry c r α p.2 (x p.2)).symm
  have hv' : Tendsto v' J (𝓝 0) := by
    change Tendsto _ (map fpair F) _
    rw [tendsto_map'_iff]
    simpa only [Function.comp_def, v', hpair] using hvz
  obtain ⟨_, _, p0, a0, t0, K, d, _, hd, hband, _, _, _, _, _, _, h, I, D,
    hshift, _, hmaps⟩ :=
    crossing reg boundary scale source radius distribution w marked.1 (some V) m α z q v'
      hα hadm hz hv'
  let H (k : ℕ) := affineInverseBranch (relativeTerminalInv (lagPoint c (z k) (q k) 0)) (h k (D k))
  have hnorm := (((hmaps 1 zero_lt_one).1).tendsto_at
    (show (0 : ℂ) ∈ Metric.closedBall 0 (d / max 1 1) from
      Metric.mem_closedBall_self (by positivity))).norm
  have hH : Tendsto (fun k => ‖H k 0‖ / v' k) J (𝓝 0) := by
    have hpos := hadm.mono fun _ hk => hk.2.2.1
    have hc : (fun k => ‖H k 0 / ((v' k : ℝ) : ℂ)‖) =ᶠ[J] fun k => ‖H k 0‖ / v' k := by
      filter_upwards [hpos] with k hk
      simp [abs_of_pos hk]
    apply (Tendsto.congr' hc)
    simpa only [one_mul, mul_zero, id_eq, norm_zero] using hnorm
  let s (p : ℕ × ℕ) := ‖H (fpair p) 0‖ / v p
  have hs : Tendsto s F (𝓝 0) := by
    simpa only [Function.comp_def, v', hpair, s] using hH.comp hmap
  have hreturn : ∀ᶠ p in F, u p ≤ α * (v p * s p) := by
    filter_upwards [hunpack hband, hunpack hshift, hlag, hu, hepos] with p hbn hsh hl hup hp
    let k := fpair p
    rcases hsh with ⟨_, hinverse, _, _, hID, _, _, hDpos, _, _, _⟩
    have hIDle := (Finset.mem_Icc.mp hID).2
    have hDle : D k ≤ t0 k :=
      (Nat.le_add_left (D (fpair p)) (I (fpair p))).trans hIDle
    have hDlt : D k < l p := by
      have ht : t0 k < q k := hbn.2.2.2.1
      simpa only [q, k, hpair] using hDle.trans_lt ht
    have hmark := (hinverse (D k) hDle).2.1
    have hmark' : h k (D k) 0 = lagPoint c (x p.2) (Q p.2) (D k) := by
      simpa only [z, q, k, hpair, lagPoint_suffix c _ hl.2 (hDlt.le)] using hmark
    let y := lagPoint c (x p.2) (Q p.2) 0
    have hter : lagPoint c (z k) (q k) 0 = y := by
      simp only [z, q, k, hpair, lagPoint_suffix c _ hl.2 (Nat.zero_le _), y]
    have hQpos := (hentry p.2 (x p.2) (marked.2.1 p.2)).1
    have hy : y ≠ 0 := by
      change (Exp.f c)^[Q p.2 - 0] (x p.2) ≠ 0
      rw [Nat.sub_zero, show Q p.2 = (Q p.2 - 1) + 1 by omega, Function.iterate_succ_apply']
      exact f_ne_zero boundary.1 _
    have hra : (r p.2 : ℂ) ≠ 0 := by exact_mod_cast (scale.1 p.2).ne'
    have hnormEq : Δ p.2 (D k) = ‖y / (r p.2 : ℂ)‖ * ‖H k 0‖ := by
      change ‖rescaledLagPoint c (x p.2) (r p.2) (Q p.2) (D k) -
        rescaledFirstEntry c r α p.2 (x p.2)‖ =
          ‖y / (r p.2 : ℂ)‖ * ‖(h k (D k) 0 - lagPoint c (z k) (q k) 0) /
            lagPoint c (z k) (q k) 0‖
      rw [hmark', hter, ← norm_mul]
      congr 1
      rw [← rescaledLagPoint_firstEntry c r α p.2 (x p.2)]
      unfold rescaledLagPoint
      change _ / (r p.2 : ℂ) - y / (r p.2 : ℂ) =
        y / (r p.2 : ℂ) * ((_ - y) / y)
      field_simp
    have hna : ‖y / (r p.2 : ℂ)‖ ≤ α := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (scale.1 p.2)]
      exact (div_le_iff₀ (scale.1 p.2)).mpr
        (by change ‖(Exp.f c)^[Q p.2 - 0] (x p.2)‖ ≤ α * r p.2
            rw [Nat.sub_zero]
            exact (hentry p.2 (x p.2) (marked.2.1 p.2)).2.1)
    have hvp : 0 < v p := add_pos hp hup.1
    calc
      u p ≤ Δ p.2 (D k) := hup.2.2 _ hDpos hDlt
      _ = ‖y / (r p.2 : ℂ)‖ * ‖H k 0‖ := hnormEq
      _ ≤ α * ‖H k 0‖ := mul_le_mul_of_nonneg_right hna (norm_nonneg _)
      _ = α * (v p * s p) := by dsimp [s, k]; rw [mul_div_cancel₀ _ hvp.ne']
  refine real_zero_of_bounds ((hu.and hepos).mono fun p hp => div_nonneg hp.1.1.le hp.2.le)
    fun ε hε => ?_
  have hε' : 0 < ε / (1 + ε) := by positivity
  have has : Tendsto (fun p => α * s p) F (𝓝 0) := by simpa using hs.const_mul α
  filter_upwards [has.eventually_lt_const hε', hreturn, hu, hepos] with p hsp hret hup hep
  have hvp : 0 < v p := add_pos hep hup.1
  apply (div_lt_iff₀ hep).mpr
  have hh : u p < (ε / (1 + ε)) * v p := by
    rw [mul_comm (v p) (s p), ← mul_assoc] at hret
    exact hret.trans_lt (mul_lt_mul_of_pos_right hsp hvp)
  have hmul := (lt_div_iff₀ (by positivity : 0 < 1 + ε)).mp
    (show u p < ε * v p / (1 + ε) by simpa only [div_mul_eq_mul_div] using hh)
  dsimp [v] at hmul
  nlinarith

end YeChenExp

theorem _root_.«YeChenExp».«closestReturnThreshold» : _root_.«Specs».«YeChenExp».«LThreshold».«closestReturnThreshold_type» :=
  @_root_.«YeChenExp».«closestReturnThreshold_conditional» (@_root_.«YeChenExp».«markedWidthInfimum») (@_root_.«YeChenExp».«effectiveReturnDistancesSeparated») (@_root_.«YeChenExp».«smallCrossing») (@_root_.«YeChenExp».«smallReturns»)
