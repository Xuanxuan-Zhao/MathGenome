import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.RtBalance
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.OpDirection
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtGoodZoom
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtStrip
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.SpecialFunctions.Exp

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.OpDirection
open Set Filter Function
open scoped Topology

noncomputable section

namespace YeChenII

open DiskSpec (S disk PlaneSphereUnivalentOn)
open RtOppDataSpec RtStripSpec
open LimitSpec (chartInverse compDomain)
open RatdefsSpec (Rat)
open GermSpec (Holomorphic Model)
open private inverse_holomorphic from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.CompactConvergence
open private holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

namespace BalanceProof

private theorem rectangle_open (A : OppositeChoice) (s : ℝ) :
    IsOpen (oppositeRectangle A s) :=
  (isOpen_lt Complex.continuous_re.abs continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

private theorem rectangle_move {A : OppositeChoice} {s t : ℝ} {z w : ℂ}
    (hz : z ∈ oppositeRectangle A s) (hw : ‖w - z‖ ≤ s - t) :
    w ∈ oppositeRectangle A t := by
  have hr := (Complex.abs_re_le_norm (w - z)).trans hw
  have hi := (Complex.abs_im_le_norm (w - z)).trans hw
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  have h := (abs_add_le (w.re - z.re) z.re).trans (add_le_add_left hr _)
  rw [sub_add_cancel] at h
  obtain ⟨hx, hy, hy'⟩ := hz
  have hi' := abs_le.mp hi
  exact ⟨by linarith, by linarith [hi'.1], by linarith [hi'.2]⟩

private theorem rectangle_subset {A : OppositeChoice} {s t : ℝ} (h : t ≤ s) :
    oppositeRectangle A s ⊆ oppositeRectangle A t :=
  fun _ hz => rectangle_move hz (by simpa using sub_nonneg.mpr h)

private theorem chart_univalent {deg : ℕ} {f : Rat deg} {μ : CoefficientSpec.SphereCoefficient univ}
    {ν : DiskSpec.UnitPhase} {I : OppositeInitialData} {A : OppositeChoice}
    (hi : IsOppositeInitialData f μ ν I) (ha : IsOppositeChoice f I A) :
    PlaneSphereUnivalentOn (oppositeChartDomain I A) (oppositeChart I A) := by
  let U := oppositeChartDomain I A
  have hc : Holomorphic (M := .plane) (N := .plane) A.changeDomain A.change :=
    ha.2.2.2.2.2.2.2.1.1
  have hp : Holomorphic (M := .plane) (N := .sphere) I.domain I.chart := hi.1.1
  have hco := (Germs.holomorphic_iff (M := .plane) (N := .plane) _ _).mp hc
  have hU : IsOpen U := (continuousOn_of_forall_continuousAt fun z hz => (hco.2 z hz).1)
    |>.isOpen_inter_preimage hco.1
      ((Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _).mp hp).1
  refine ⟨Germs.holomorphic_comp (M := .plane) (N := .plane) (P := .sphere)
    (holomorphic_restrict hc hU fun z hz => hz.1) hp (fun z hz => hz.2), ?_⟩
  intro z hz w hw eq
  exact ha.2.2.2.2.2.2.2.1.2 hz.1 hw.1 (hi.1.2 hz.2 hw.2 eq)

private theorem chart_near_holomorphic {deg : ℕ} {f : Rat deg} {j : ℕ} {U V : Set ℂ}
    {P : ℂ → S} {v : ℂ} {ε : ℝ} (hP : PlaneSphereUnivalentOn U P) (hV : IsOpen V)
    (h : ChartPowerNearTranslation f j U P V v ε) :
    ∃ B : ℂ → ℂ, ChartPowerOn f j U P V B ∧ DifferentiableOn ℂ B V ∧
      ∀ z ∈ V, ‖B z - z - v‖ ≤ ε := by
  let F := RatdefsSpec.ratIterate f j ∘ P
  let B := chartInverse U P ∘ F
  have hB (z : ℂ) (hz : z ∈ V) : B z ∈ U ∧ F z = P (B z) ∧ ‖B z - z - v‖ ≤ ε := by
    obtain ⟨w, hw, heq, hnorm⟩ := h.2 z hz
    have hb : B z = w := by
      change invFunOn P U (RatdefsSpec.ratIterate f j (P z)) = w
      rw [heq]
      exact hP.2.leftInvOn_invFunOn hw
    rw [hb]
    exact ⟨hw, heq, hnorm⟩
  have hi : Holomorphic (M := .sphere) (N := .plane) (P '' U) (chartInverse U P) :=
    inverse_holomorphic hP.1 hP.2
  obtain ⟨g, hg⟩ := rat_iterate f j
  have hg' : Holomorphic (M := .sphere) (N := .sphere) univ g.val := rat_holomorphic g
  rw [hg] at hg'
  have hf : Holomorphic (M := .plane) (N := .sphere) V F :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .sphere)
      (holomorphic_restrict hP.1 hV h.1) hg' (mapsTo_univ _ _)
  have hBH : DiskSpec.HolomorphicOn V B :=
    Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane) hf hi
      (fun z hz => ⟨B z, (hB z hz).1, (hB z hz).2.1.symm⟩)
  exact ⟨B, ⟨h.1, fun z hz => (hB z hz).1, fun z hz => (hB z hz).2.1⟩,
    fun z hz => let ⟨_, hder⟩ := hBH.2 z hz; hder.differentiableAt.differentiableWithinAt,
    fun z hz => (hB z hz).2.2⟩

private theorem iterate_add {deg : ℕ} (f : Rat deg) (j k : ℕ) (x : S) :
    RatdefsSpec.ratIterate f (j + k) x = RatdefsSpec.ratIterate f k (RatdefsSpec.ratIterate f j x) := by
  rw [Nat.add_comm]
  exact Function.iterate_add_apply f.val k j x

private theorem norm_signed {σ : ℝ} (hs : σ = 1 ∨ σ = -1) (x : ℝ) :
    ‖((σ * x : ℝ) : ℂ)‖ = |x| := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
  rcases hs with rfl | rfl <;> simp

private theorem periodic_displacement {deg : ℕ} {f : Rat deg} {I : OppositeInitialData}
    {A : OppositeChoice} {B : ℂ → ℂ}
    (ha : IsOppositeChoice f I A)
    (hP : PlaneSphereUnivalentOn (oppositeChartDomain I A) (oppositeChart I A))
    (hη : I.η ≤ 1 / 4)
    (hB : ChartPowerOn f A.oppositeTime (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a))) B)
    (herr : ∀ z ∈ oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a)),
      ‖B z - z + (A.sign * A.b : ℝ)‖ ≤ I.η * A.b) :
    PeriodicOn A.a (oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)))
      (fun z => B z - z) := by
  intro z hz hza
  change B (z + (A.a : ℂ)) - (z + (A.a : ℂ)) = B z - z
  let W := oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a))
  let V := oppositeRectangle A (-(6 * A.b + 4 * Real.sqrt A.a))
  let t : ℂ := (A.sign * A.a : ℝ)
  have hb : 0 < A.b := by linarith [ha.1, ha.2.2.1]
  have hr := Real.sqrt_nonneg A.a
  have hsub : W ⊆ V := rectangle_subset (by linarith)
  have ht : ChartPowerOn f A.exactTime (oppositeChartDomain I A) (oppositeChart I A) V
      (fun z => z + t) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩ := ha
    exact ht
  have step (x : ℂ) (hx : x ∈ W) (hxt : x + t ∈ W) : B (x + t) = B x + t := by
    have hBV : B x ∈ V := by
      refine rectangle_move hx ?_
      have hn := norm_sub_le (B x - x + ((A.sign * A.b : ℝ) : ℂ)) ((A.sign * A.b : ℝ) : ℂ)
      rw [add_sub_cancel_right, norm_signed ha.2.2.2.2.1, abs_of_pos hb] at hn
      exact (hn.trans (add_le_add_left (herr x (hsub hx)) _)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hη hb.le])
    apply hP.2 (hB.2.1 (hsub hxt)) (ht.2.1 hBV)
    have hxT : RatdefsSpec.ratIterate f A.exactTime (oppositeChart I A x) =
        oppositeChart I A (x + t) := ht.2.2 x (hsub hx)
    have hBxT : RatdefsSpec.ratIterate f A.exactTime (oppositeChart I A (B x)) =
        oppositeChart I A (B x + t) := ht.2.2 (B x) hBV
    change oppositeChart I A (B (x + t)) = oppositeChart I A (B x + t)
    rw [← hB.2.2 _ (hsub hxt), ← hxT, ← hBxT, ← hB.2.2 _ (hsub hx)]
    rw [← iterate_add, ← iterate_add, Nat.add_comm A.exactTime A.oppositeTime]
  rcases ha.2.2.2.2.1 with hs | hs
  · have he : t = (A.a : ℂ) := by simp [t, hs]
    have h := step z hz (show z + t ∈ W by rwa [he])
    rw [he] at h
    rw [h]
    abel
  · have he : t = -(A.a : ℂ) := by simp [t, hs]
    have hcancel : z + (A.a : ℂ) + t = z := by rw [he]; abel
    have h := step (z + (A.a : ℂ)) hza (by rwa [hcancel])
    rw [hcancel, he] at h
    linear_combination -h

private theorem mem_strip {lo hi : ℝ} {z : ℂ} :
    z ∈ RtStripSpec.strip lo hi ↔ lo < z.im ∧ z.im < hi := by
  simp [RtEndChartSpec.strip, RtEndChartSpec.height]

private theorem strip_horizontal {lo hi : ℝ} {z : ℂ}
    (hz : z ∈ RtStripSpec.strip lo hi) (t : ℝ) :
    z + (t : ℂ) ∈ RtStripSpec.strip lo hi := by
  rwa [mem_strip, Complex.add_im, Complex.ofReal_im, add_zero, ← mem_strip]

private theorem mean_bound {a lo hi M : ℝ} {G : ℂ → ℂ} {z : ℂ} (ha : 0 < a)
    (hz : z ∈ RtStripSpec.strip lo hi) (hG : ∀ w ∈ RtStripSpec.strip lo hi, ‖G w‖ ≤ M) :
    ‖mean a G z‖ ≤ M := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => G (z + (t : ℂ))) (a := 0) (b := a)
    (fun t _ => hG _ (strip_horizontal hz t))
  rw [sub_zero, abs_of_pos ha] at h
  rw [mean, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  simpa [field] using (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr ha.le))

private theorem period_mean_decay {A : OppositeChoice} {B : ℂ → ℂ} {η : ℝ}
    (ha : 0 < A.a) (ha₁ : A.a ≤ 1) (hb : 0 < A.b) (hη : η ≤ 1)
    (z₀ : ℂ) (hz₀ : z₀ ∈ oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)))
    (hB : DifferentiableOn ℂ B (oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a))))
    (hperiod : PeriodicOn A.a (oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)))
      (fun z => B z - z))
    (herr : ∀ z ∈ oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)),
      ‖B z - z + (A.sign * A.b : ℝ)‖ ≤ η * A.b) :
    let a := A.a
    let b := A.b
    let r := Real.sqrt a
    let W := oppositeRectangle A (-(4 * b + 3 * r))
    let lo := A.zMinus.im - 20 * r - (4 * b + 3 * r)
    let hi := A.zPlus.im + 20 * r + (4 * b + 3 * r)
    ∃ dB : ℂ, (∀ z ∈ W, z + (a : ℂ) ∈ W → mean a (fun w => B w - w) z = dB) ∧
      ‖dB + (A.sign * b : ℝ)‖ ≤ η * b ∧
      ∀ z ∈ W, lo + r ≤ z.im → z.im ≤ hi - r →
        ‖B z - z - dB‖ ≤ 4 * b * Real.exp (-(2 * Real.pi) / r) := by
  dsimp only
  let a := A.a
  let b := A.b
  let r := Real.sqrt a
  let s := -(4 * b + 3 * r)
  let lo := A.zMinus.im - 20 * r + s
  let hi := A.zPlus.im + 20 * r - s
  let H := 3 / 2 + 24 * r - s
  let W := oppositeRectangle A s
  let v : ℂ := (A.sign * b : ℝ)
  let E := fun z => B z - z + v
  have hW : W = rectangle (-H) H lo hi := by
    ext z
    change (|z.re| < H ∧ lo < z.im ∧ z.im < hi) ↔
      z ∈ RtStripSpec.strip lo hi ∧ -H < z.re ∧ z.re < H
    rw [mem_strip, abs_lt]
    tauto
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have hwidth : a < H - (-H) := by dsimp [H, s]; linarith
  have hsub : W ⊆ RtStripSpec.strip lo hi := fun z hz => by rw [hW] at hz; exact hz.1
  have hE : DifferentiableOn ℂ E W :=
    (hB.sub differentiableOn_id).add (differentiableOn_const _)
  obtain ⟨G, hG, hper, heq, hshift⟩ :=
    periodicRectangleExtension a (-H) H lo hi E ha hwidth (hW ▸ hE)
      (hW ▸ fun z hz hz' => congrArg (· + v) (hperiod z hz hz'))
  have hbound : ∀ z ∈ RtStripSpec.strip lo hi, ‖G z‖ ≤ η * b := by
    intro z hz
    obtain ⟨j, hj, hj'⟩ := hshift z hz
    rw [hj']
    apply herr
    change _ ∈ W
    rwa [hW]
  let dB := mean a G z₀ - v
  refine ⟨dB, ?_, ?_, ?_⟩
  · intro z hz hz'
    change z ∈ W at hz
    change z + (a : ℂ) ∈ W at hz'
    have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) a) : z + (t : ℂ) ∈ W := by
      rw [hW] at hz hz' ⊢
      have hx := hz'.2.2
      simp only [Complex.add_re, Complex.ofReal_re] at hx
      refine ⟨strip_horizontal hz.1 t, ?_, ?_⟩
      · simp only [Complex.add_re, Complex.ofReal_re]; linarith [ht.1, hz.2.1]
      · simp only [Complex.add_re, Complex.ofReal_re]; linarith [ht.2]
    have hInt : IntervalIntegrable (fun t : ℝ => B (z + (t : ℂ)) - (z + (t : ℂ)))
        MeasureTheory.volume 0 a := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ha.le]
      exact ((hB.sub differentiableOn_id).continuousOn.comp
        (by fun_prop) hseg)
    have he : ∫ t in (0 : ℝ)..a, G (z + (t : ℂ)) =
        ∫ t in (0 : ℝ)..a, B (z + (t : ℂ)) - (z + (t : ℂ)) + v := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ha.le]
      intro t ht
      apply heq
      rw [← hW]
      exact hseg t ht
    have hm := periodicStripMean a lo hi G ha hG hper z (hsub hz) z₀ (hsub hz₀)
    change mean a (fun w => B w - w) z = mean a G z₀ - v
    rw [← hm]
    simp only [mean, he, intervalIntegral.integral_add hInt intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_add]
    have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    rw [← mul_assoc, inv_mul_cancel₀ ha', one_mul, add_sub_cancel_right]
  · change ‖mean a G z₀ - v + v‖ ≤ η * b
    simpa using mean_bound ha (hsub hz₀) hbound
  · intro z hz hl hu
    have hAz : r ^ 2 = a := Real.sq_sqrt ha.le
    have har : a ≤ r := by nlinarith [Real.sqrt_le_sqrt ha₁, Real.sqrt_one]
    have hdiv : r / a = 1 / r := by
      rw [← hAz]
      field_simp
    have hdec := periodicStripDecay a lo hi b G ha hG hper
      (fun w hw => (hbound w hw).trans (by nlinarith)) r z har hl (by linarith)
    rw [periodicStripMean a lo hi G ha hG hper z (hsub hz) z₀ (hsub hz₀),
      heq (show z ∈ rectangle (-H) H lo hi from hW ▸ hz), hdiv] at hdec
    change ‖B z - z - (mean a G z₀ - v)‖ ≤ 4 * b * Real.exp (-(2 * Real.pi) / r)
    rw [show B z - z - (mean a G z₀ - v) = E z - mean a G z₀ by dsimp [E]; ring]
    simpa [div_eq_mul_inv] using hdec

private theorem real_part_opposite {d : ℂ} {σ b ε : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hb : 0 < b) (hε : ε ≤ 1 / 4) (hd : ‖d + (σ * b : ℝ)‖ ≤ ε * b) :
    3 * b / 4 ≤ |d.re| ∧ |d.re| ≤ 5 * b / 4 ∧ d.re = -σ * |d.re| := by
  have h := (Complex.abs_re_le_norm (d + (σ * b : ℝ))).trans
    (hd.trans (mul_le_mul_of_nonneg_right hε hb.le))
  simp only [Complex.add_re, Complex.ofReal_re] at h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rcases hσ with hs | hs
  · rw [hs] at hl hu ⊢
    rw [abs_of_neg (by linarith : d.re < 0)]
    constructor
    · linarith
    · constructor <;> linarith
  · rw [hs] at hl hu ⊢
    rw [abs_of_pos (by linarith : 0 < d.re)]
    constructor
    · linarith
    · constructor <;> linarith

private theorem append_exact {deg : ℕ} {f : Rat deg} {I : OppositeInitialData}
    {A : OppositeChoice} {B : ℂ → ℂ} {dB : ℂ}
    (ha : IsOppositeChoice f I A) (hη : I.η ≤ 1 / 4)
    (hB : ChartPowerOn f A.oppositeTime (oppositeChartDomain I A) (oppositeChart I A)
      (oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a))) B)
    (herr : ∀ z ∈ oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)),
      ‖B z - z + (A.sign * A.b : ℝ)‖ ≤ I.η * A.b)
    (hd : ‖dB + (A.sign * A.b : ℝ)‖ ≤ I.η * A.b)
    (him : |dB.im| ≤ A.a ^ 6)
    (hdec : ∀ z ∈ oppositeRectangle A (-(A.b + Real.sqrt A.a)),
      ‖B z - z - dB‖ ≤ A.a ^ 6) :
    let a := A.a
    let b := A.b
    let σ := A.sign
    let r := Real.sqrt a
    let W := oppositeRectangle A (-(4 * b + 3 * r))
    let Wstart := oppositeRectangle A (-(b + r))
    let U := oppositeChartDomain I A
    let P := oppositeChart I A
    ∃ (nB : ℕ) (b₁ : ℝ),
      (nB : ℤ) = ⌊|dB.re| / a⌋ - 1 ∧
      b₁ = |dB.re| - nB * a ∧ a ≤ b₁ ∧ b₁ ≤ 2 * a ∧
      (∀ k : ℕ, k ≤ nB →
        ChartPowerOn f (A.oppositeTime + k * A.exactTime) U P Wstart
          (fun z => B z + (k * (σ * a) : ℝ)) ∧
        ∀ z ∈ Wstart, B z + (k * (σ * a) : ℝ) ∈ W ∧
          ‖B z + (k * (σ * a) : ℝ) - z‖ < 3 * b) ∧
      ∀ z ∈ Wstart, ‖B z + (nB * (σ * a) : ℝ) - z + (σ * b₁ : ℝ)‖ ≤ 2 * a ^ 6 := by
  dsimp only
  let a := A.a
  let b := A.b
  let r := Real.sqrt a
  let σ := A.sign
  let W := oppositeRectangle A (-(4 * b + 3 * r))
  let Wstart := oppositeRectangle A (-(b + r))
  let V := oppositeRectangle A (-(6 * b + 4 * r))
  let U := oppositeChartDomain I A
  let P := oppositeChart I A
  have hap : 0 < a := ha.1
  have hb : 0 < b := by linarith [ha.2.2.1]
  have hσ : σ = 1 ∨ σ = -1 := ha.2.2.2.2.1
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  obtain ⟨hlo, hhi, hsign⟩ := real_part_opposite hσ hb hη hd
  let nB := (⌊|dB.re| / a⌋ - 1 : ℤ).toNat
  let b₁ := |dB.re| - nB * a
  have hfloor : (1 : ℤ) ≤ ⌊|dB.re| / a⌋ :=
    Int.le_floor.mpr (by apply (le_div_iff₀ hap).2; push_cast; linarith [ha.2.2.1])
  have hn : (nB : ℤ) = ⌊|dB.re| / a⌋ - 1 :=
    Int.toNat_of_nonneg (by omega)
  have hn' : (nB : ℝ) = (⌊|dB.re| / a⌋ : ℤ) - 1 := by exact_mod_cast hn
  have hle := (le_div_iff₀ hap).mp (Int.floor_le (|dB.re| / a))
  have hlt := (div_lt_iff₀ hap).mp (Int.lt_floor_add_one (|dB.re| / a))
  have hb₁ : a ≤ b₁ ∧ b₁ ≤ 2 * a := by
    dsimp [b₁]
    rw [hn']
    constructor <;> nlinarith
  have hWV : W ⊆ V := rectangle_subset (by linarith)
  have hSW : Wstart ⊆ W := rectangle_subset (by linarith)
  have ht : ChartPowerOn f A.exactTime U P V (fun z => z + (σ * a : ℝ)) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, ht, _⟩ := ha
    exact ht
  have hprefix (k : ℕ) (hk : k ≤ nB) (z : ℂ) (hz : z ∈ Wstart) :
      B z + (k * (σ * a) : ℝ) ∈ W ∧ ‖B z + (k * (σ * a) : ℝ) - z‖ < 3 * b := by
    have hkn : (k : ℝ) * a ≤ (nB : ℝ) * a :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hap.le
    have hnorm : ‖B z + (k * (σ * a) : ℝ) - z‖ < 3 * b := by
      have heq : B z + (k * (σ * a) : ℝ) - z =
          (B z - z + (σ * b : ℝ)) + (σ * ((k : ℝ) * a - b) : ℝ) := by push_cast; ring
      have hsmall : |(k : ℝ) * a - b| ≤ b := by
        apply abs_le.mpr
        constructor
        · nlinarith
        · linarith [hb₁.1]
      rw [heq]
      apply (norm_add_le _ _).trans_lt
      rw [norm_signed hσ]
      linarith [herr z (hSW hz), mul_le_mul_of_nonneg_right hη hb.le]
    exact ⟨rectangle_move hz (by linarith), hnorm⟩
  refine ⟨nB, b₁, hn, rfl, hb₁.1, hb₁.2, ?_, ?_⟩
  · intro k hk
    refine ⟨⟨hSW.trans hB.1, fun z hz => ht.1 (hWV (hprefix k hk z hz).1), ?_⟩, hprefix k hk⟩
    intro z hz
    induction k with
    | zero => simpa using hB.2.2 z (hSW hz)
    | succ k ih =>
      have hk' : k ≤ nB := Nat.le_of_succ_le hk
      have heq : B z + ((k + 1 : ℕ) * (σ * a) : ℝ) =
          B z + (k * (σ * a) : ℝ) + (σ * a : ℝ) := by push_cast; ring
      rw [show A.oppositeTime + (k + 1) * A.exactTime =
        A.oppositeTime + k * A.exactTime + A.exactTime by ring, iterate_add, ih hk']
      change RatdefsSpec.ratIterate f A.exactTime (P (B z + (k * (σ * a) : ℝ))) =
        P (B z + ((k + 1 : ℕ) * (σ * a) : ℝ))
      rw [heq]
      exact ht.2.2 _ (hWV (hprefix k hk' z hz).1)
  · intro z hz
    have hv : (dB.re : ℂ) + (nB * (σ * a) : ℝ) + (σ * b₁ : ℝ) = 0 := by
      rw [hsign]
      dsimp [b₁]
      push_cast
      ring
    have hv' := Complex.re_add_im dB
    have heq : B z + (nB * (σ * a) : ℝ) - z + (σ * b₁ : ℝ) =
        (B z - z - dB) + ((dB.im : ℂ) * Complex.I) := by
      linear_combination hv - hv'
    rw [heq]
    apply (norm_add_le _ _).trans
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    linarith [hdec z hz]

open CoefficientSpec (SphereCoefficient CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open LimitSpec (FreeUltrafilter freeFilter ScaleIsBigO)
open FieldsSpec (NormalizedJuliaField)

private theorem direction_eventually {deg : ℕ} {hd : 2 ≤ deg} {f : Rat deg}
    {μ : SphereCoefficient univ} (direction : OpDirectionSpec.oppositeStepDirection_type)
    (F : FreeUltrafilter) [NeBot (freeFilter F)] {r : ℝ} {P : ℕ → ℂ → S} {center : ℕ → ℂ}
    {p q : ℕ → ℕ} {U V : ℕ → ℂ → ℂ} {d : ℕ → ℂ} {t e : ℕ → ℝ} {ν : ℂ}
    (hf : NormalizedJuliaField hd f μ) (hr : 0 < r)
    (hgood : ∀ᶠ n in freeFilter F, PlaneSphereUnivalentOn (disk (center n) r) (P n) ∧
      0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0)
    (he : Tendsto e (freeFilter F) (𝓝 0))
    (hL : Tendsto (fun n => max ‖d n‖ |t n|) (freeFilter F) (𝓝 0))
    (herr : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in freeFilter F, ∀ z ∈ disk (center n) (r / 2),
      U n z ∈ disk (center n) r ∧ V n z ∈ disk (center n) r ∧
      RatdefsSpec.ratIterate f (p n) (P n z) = P n (U n z) ∧
      RatdefsSpec.ratIterate f (q n) (P n z) = P n (V n z) ∧
      ‖U n z - (z + d n)‖ ≤ C * e n * ‖d n‖ ∧
      ‖V n z - (z + (t n : ℂ))‖ ≤ C * e n * |t n|)
    (hν : ν ≠ 0)
    (hconv : CoefficientTendstoLocallyL1 (freeFilter F)
      (fun n => disk 0 (r / max ‖d n‖ |t n|))
      (fun n => planeSphereBeltramiPull
        (fun z => P n (center n + (max ‖d n‖ |t n| : ℝ) * z)) μ) univ (fun _ => ν)) :
    ScaleIsBigO (freeFilter F) (fun n => |(d n).im| / ‖d n‖) e := by
  classical
  let good n := PlaneSphereUnivalentOn (disk (center n) r) (P n) ∧
      0 < p n ∧ 0 < q n ∧ d n ≠ 0 ∧ t n ≠ 0 ∧ 0 < e n ∧ t n * (d n).re ≤ 0
  obtain ⟨n₀, hn₀⟩ := hgood.exists
  let idx n := if good n then n else n₀
  have hi : ∀ n, good (idx n) := by intro n; dsimp [idx]; split <;> assumption
  have hidx : ∀ᶠ n in freeFilter F, idx n = n :=
    hgood.mono fun n hn => ite_eq_left hn
  have equal {X : Type} (g : ℕ → X) : g ∘ idx =ᶠ[freeFilter F] g :=
    hidx.mono fun n hn => congrArg g hn
  obtain ⟨C, hC, herr⟩ := herr
  have hf' := direction F r (P ∘ idx) (center ∘ idx) (p ∘ idx) (q ∘ idx)
    (U ∘ idx) (V ∘ idx) (d ∘ idx) (t ∘ idx) (e ∘ idx) ν hf hr hi
    (he.congr' (equal e).symm) (hL.congr' (equal _).symm)
  have hf'' := hf' ⟨C, hC, by filter_upwards [herr, hidx] with n hn hi; simpa [hi] using hn⟩ hν
  have hc : CoefficientTendstoLocallyL1 (freeFilter F)
      ((fun n => disk 0 (r / max ‖d n‖ |t n|)) ∘ idx)
      ((fun n => planeSphereBeltramiPull
        (fun z => P n (center n + (max ‖d n‖ |t n| : ℝ) * z)) μ) ∘ idx)
      univ (fun _ => ν) := by
    constructor
    · intro K hK hKu
      filter_upwards [hconv.1 K hK hKu, hidx] with n hn hi
      simpa [hi] using hn
    · intro K hK hKu
      obtain ⟨hint, hevent, htend⟩ := hconv.2 K hK hKu
      refine ⟨hint, ?_, htend.congr' (equal _).symm⟩
      filter_upwards [hevent, hidx] with n hn hi
      simpa [hi] using hn
  have hres := hf'' hc
  exact ⟨hgood.mono fun _ hn => hn.2.2.2.2.2.1,
    hres.2.congr' (equal (fun n => |(d n).im| / ‖d n‖)) (equal e)⟩

private theorem exponential_small {l : Filter ℕ} {a : ℕ → ℝ}
    (ha : ∀ᶠ n in l, 0 < a n) (ht : Tendsto a l (𝓝 0)) :
    let ε := fun n => Real.exp (-(2 * Real.pi) / Real.sqrt (a n))
    Tendsto ε l (𝓝 0) ∧ ∀ M : ℝ, ∀ᶠ n in l, M * ε n ≤ a n ^ 6 := by
  dsimp only
  have hs : Tendsto (fun n => Real.sqrt (a n)) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
  have hi : Tendsto (fun n => (Real.sqrt (a n))⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hs, ha.mono fun n hn => Real.sqrt_pos.2 hn⟩)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hix : Tendsto (fun n => (2 * Real.pi) / Real.sqrt (a n)) l atTop := by
    simpa only [div_eq_mul_inv] using hi.const_mul_atTop hπ
  constructor
  · convert Real.tendsto_exp_neg_atTop_nhds_zero.comp hix using 1
    ext n
    simp [div_eq_mul_inv]
  · intro M
    have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 12).comp hix).const_mul
      (M / (2 * Real.pi) ^ (12 : ℕ))
    rw [mul_zero] at h
    have hh := h.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [ha, hh] with n hn hex
    have hr : 0 < √(a n) := Real.sqrt_pos.2 hn
    have heq : M / (2 * Real.pi) ^ (12 : ℕ) *
        ((2 * Real.pi / √(a n)) ^ (12 : ℕ) * Real.exp (-(2 * Real.pi / √(a n)))) =
        M * Real.exp (-(2 * Real.pi) / √(a n)) / (a n) ^ (6 : ℕ) := by
      rw [show (a n) ^ (6 : ℕ) = (√(a n)) ^ (12 : ℕ) by
        rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, Real.sq_sqrt hn.le]]
      simp only [div_pow, neg_div]
      field_simp
    change _ * (_ ^ (12 : ℕ) * _) < 1 at hex
    rw [heq] at hex
    exact (div_lt_iff₀ (pow_pos hn _)).mp hex |>.le.trans (by simp)

private theorem select_eventually {α β : Type*} [Nonempty β] {l : Filter α} {p : α → β → Prop}
    (h : ∀ᶠ n in l, ∃ x, p n x) : ∃ g : α → β, ∀ᶠ n in l, p n (g n) := by
  classical
  exact ⟨fun n => if hn : ∃ x, p n x then hn.choose else Classical.arbitrary β,
    h.mono fun n hn => by simpa only [dite_eq_left hn] using hn.choose_spec⟩

private theorem into_vertical_trim {A : OppositeChoice} {z : ℂ} {s : ℝ}
    (hz : z ∈ oppositeRectangle A s) (hb : 0 ≤ A.b) (hs : -(A.b + Real.sqrt A.a) ≤ s) :
    z ∈ oppositeRectangle A (-(4 * A.b + 3 * Real.sqrt A.a)) ∧
    A.zMinus.im - 20 * Real.sqrt A.a - (4 * A.b + 3 * Real.sqrt A.a) + Real.sqrt A.a ≤ z.im ∧
    z.im ≤ A.zPlus.im + 20 * Real.sqrt A.a + (4 * A.b + 3 * Real.sqrt A.a) - Real.sqrt A.a := by
  have hr := Real.sqrt_nonneg A.a
  have hw := rectangle_subset (t := -(4 * A.b + 3 * Real.sqrt A.a)) (by linarith) hz
  obtain ⟨-, hl, hu⟩ := hz
  exact ⟨hw, by linarith, by linarith⟩

end BalanceProof

open BalanceProof
open CoefficientSpec (CoefficientTendstoLocallyL1 planeSphereBeltramiPull)
open LimitSpec (freeFilter)

/-- Balancing of the opposite powers conditional on the direction estimate. -/
theorem balanceOppositeSteps_conditional
    (direction : OpDirectionSpec.oppositeStepDirection_type) :
    RtBalanceSpec.balanceOppositeSteps_type := by
  classical
  intro deg hd f μ F ν I A hI hA
  let l := freeFilter F
  let : NeBot l := hI.1
  let a := fun n => (A n).a
  let b := fun n => (A n).b
  let σ := fun n => (A n).sign
  let r := fun n => Real.sqrt (a n)
  let ε := fun n => Real.exp (-(2 * Real.pi) / r n)
  let W := fun n => oppositeRectangle (A n) (-(4 * b n + 3 * r n))
  let V := fun n => oppositeRectangle (A n) (-(6 * b n + 4 * r n))
  let P := fun n => oppositeChart (I n) (A n)
  let D := fun n => oppositeChartDomain (I n) (A n)
  let center := fun n => chartInverse (A n).changeDomain (A n).change (I n).cStar
  let T : ℕ → ℂ → ℂ := fun n z => z + (σ n * a n : ℝ)
  have hcenter := centralGoodCenter hI hA
  have hpos : ∀ᶠ n in l, 0 < a n ∧ 0 < b n :=
    hA.mono fun n hn => ⟨hn.1, by linarith [hn.1, hn.2.2.1]⟩
  have hb₀ := hI.2.2.2.1
  have hb : Tendsto b l (𝓝 0) :=
    squeeze_zero' (hpos.mono fun _ hn => hn.2.le) (hA.mono fun _ hn => hn.2.2.2.1) hb₀
  have ha : Tendsto a l (𝓝 0) :=
    squeeze_zero' (hpos.mono fun _ hn => hn.1.le)
      (show ∀ᶠ n in l, a n ≤ b n / 8 from
        hA.mono fun _ hn => by dsimp [a,b]; linarith [hn.2.2.1])
      (by simpa using hb.div_const 8)
  have hsmall := hA.and (hI.2.2.1.and (hpos.and
    ((ha.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))).and
      (hI.2.2.2.2.1.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))))))
  have hexp := exponential_small (hpos.mono fun _ hn => hn.1) ha
  have hdata :
      ∀ᶠ n in l, ∃ (Bd : (ℂ → ℂ) × ℂ),
        ChartPowerOn f (A n).oppositeTime (D n) (P n) (V n) Bd.1 ∧
        DifferentiableOn ℂ Bd.1 (V n) ∧
        (∀ z ∈ V n, ‖Bd.1 z - z + (σ n * b n : ℝ)‖ ≤ (I n).η * b n) ∧
        PeriodicOn (a n) (W n) (fun z => Bd.1 z - z) ∧
        (∀ z ∈ W n, z + (a n : ℂ) ∈ W n → mean (a n) (fun w => Bd.1 w - w) z = Bd.2) ∧
        ‖Bd.2 + (σ n * b n : ℝ)‖ ≤ (I n).η * b n ∧
        (∀ z ∈ W n, (A n).zMinus.im - 20 * r n - (4 * b n + 3 * r n) + r n ≤ z.im →
          z.im ≤ (A n).zPlus.im + 20 * r n + (4 * b n + 3 * r n) - r n →
          ‖Bd.1 z - z - Bd.2‖ ≤ 4 * b n * ε n) := by
    filter_upwards [hsmall, hcenter] with n hn hc
    obtain ⟨hAn, hIn, ⟨han, hbn⟩, ha₁, hη⟩ := hn
    have hP := chart_univalent hIn hAn
    have hWV : W n ⊆ V n := rectangle_subset (by linarith [Real.sqrt_nonneg (a n)])
    have hBW : ChartPowerNearTranslation f (A n).oppositeTime (D n) (P n) (V n)
        (-(σ n * b n : ℝ) : ℂ) ((I n).η * b n) := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hB⟩ := hAn
      exact hB
    obtain ⟨B, hB, hhol, hnorm⟩ := chart_near_holomorphic hP (rectangle_open (A n) (-(6 * b n + 4 * r n))) hBW
    have herr : ∀ z ∈ V n, ‖B z - z + (σ n * b n : ℝ)‖ ≤ (I n).η * b n := by
      intro z hz
      simpa only [sub_neg_eq_add, Complex.ofReal_neg] using hnorm z hz
    have hper := periodic_displacement hAn hP hη.le hB herr
    have hcw : center n ∈ W n :=
      rectangle_subset (show -(4 * b n + 3 * r n) ≤ 0 by linarith [Real.sqrt_nonneg (a n)]) (hc.2.1 (by
        change dist (center n) (center n) < 1 / 4
        norm_num))
    obtain ⟨m, hmean, hm, hdec⟩ := period_mean_decay han ha₁.le hbn (by linarith)
      (center n) hcw (hhol.mono hWV) hper (fun z hz => herr z (hWV hz))
    exact ⟨(B, m), hB, hhol, herr, hper, hmean, hm, hdec⟩
  obtain ⟨Bd, hBd⟩ := select_eventually hdata
  let B := fun n => (Bd n).1
  let d := fun n => (Bd n).2
  let t := fun n => σ n * a n
  let L := fun n => max ‖d n‖ |t n|
  have hbounds : ∀ᶠ n in l, 0 < L n ∧ L n ≤ 2 * b n ∧ 3 * b n / 4 ≤ ‖d n‖ ∧
      d n ≠ 0 ∧ t n ≠ 0 ∧ t n * (d n).re ≤ 0 := by
    filter_upwards [hsmall, hBd] with n hn hdn
    obtain ⟨hAn, -, ⟨han, hbn⟩, -, hη⟩ := hn
    have hσ : σ n = 1 ∨ σ n = -1 := hAn.2.2.2.2.1
    have hclose : ‖d n + (σ n * b n : ℝ)‖ ≤ (I n).η * b n := hdn.2.2.2.2.2.1
    obtain ⟨hl, -, hsign⟩ := real_part_opposite hσ hbn hη.le hclose
    have hlow := hl.trans (Complex.abs_re_le_norm (d n))
    have hnorm := norm_sub_le (d n + (σ n * b n : ℝ)) ((σ n * b n : ℝ) : ℂ)
    rw [add_sub_cancel_right, norm_signed hσ, abs_of_pos hbn] at hnorm
    have ht : |t n| = a n := by rcases hσ with h | h <;> simp [t, h, abs_of_pos han]
    have hs : d n ≠ 0 := by intro h; rw [h, norm_zero] at hlow; linarith
    have htn : t n ≠ 0 := abs_pos.mp (ht ▸ han)
    refine ⟨lt_of_lt_of_le (norm_pos_iff.mpr hs) (le_max_left ..), max_le ?_ ?_,
      hlow, hs, htn, ?_⟩
    · linarith [mul_le_mul_of_nonneg_right hη.le hbn.le]
    · rw [ht]; linarith [hAn.2.2.1]
    · change (σ n * a n) * (d n).re ≤ 0
      rw [hsign]
      rcases hσ with h | h <;> rw [h] <;> nlinarith [abs_nonneg (d n).re]
  have hL : Tendsto L l (𝓝 0) := squeeze_zero'
    (hbounds.mono fun _ hn => hn.1.le) (hbounds.mono fun _ hn => hn.2.1) (by simpa using hb.const_mul 2)
  have hzoom := goodCenterZoom (s := L) (m := fun _ => 1 / 4) (z := center) hI hA
    (by
      filter_upwards [hbounds, hcenter, hpos] with n hl hc hp
      exact ⟨hl.1, by norm_num, hc.2.1.trans (rectangle_subset (by
        linarith [Real.sqrt_nonneg (a n), hp.2])), hc.2.2⟩)
    hL (by simpa using hL.div_const (1 / 4))
  have hconv : CoefficientTendstoLocallyL1 l (fun n => disk 0 ((1 / 8) / L n))
      (fun n => planeSphereBeltramiPull (fun z => P n (center n + (L n : ℂ) * z)) μ)
      univ (fun _ => (ν : ℂ)) := by
    refine ⟨?_, hzoom.2⟩
    intro K hK _
    obtain ⟨M, hM, hKM⟩ := hK.isBounded.subset_ball_lt 0 (0 : ℂ)
    filter_upwards [hbounds, hL.eventually (gt_mem_nhds
      (show (0 : ℝ) < (1 / 8) / M by positivity))] with n hn hln z hz
    change dist z 0 < (1 / 8) / L n
    have hmz : dist z 0 < M := hKM hz
    exact hmz.trans ((lt_div_iff₀ hn.1).2 (by simpa [mul_comm] using (lt_div_iff₀ hM).1 hln))
  have hdir := direction_eventually (r := 1 / 8) (P := P) (center := center)
    (p := fun n => (A n).oppositeTime) (q := fun n => (A n).exactTime)
    (U := B) (V := T) (d := d) (t := t) (e := ε) (ν := (ν : ℂ)) direction F hI.2.1 (by norm_num)
  have hbig : LimitSpec.ScaleIsBigO l (fun n => |(d n).im| / ‖d n‖) ε := by
    apply hdir _ hexp.1 hL _ (fun heq => by simpa [heq] using ν.property) hconv
    · filter_upwards [hsmall, hcenter, hbounds] with n hn hc hbn
      obtain ⟨hAn, hIn, -, -, -⟩ := hn
      have hT : ChartPowerOn f (A n).exactTime (D n) (P n) (V n) (T n) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩ := hAn
        exact hT
      have hsub : disk (center n) (1 / 8) ⊆ D n := fun z hz =>
        hT.1 (rectangle_subset (by linarith [Real.sqrt_nonneg (a n), hAn.1, hAn.2.2.1])
          (hc.2.1 (show dist z (center n) < 1 / 4 from
            (show dist z (center n) < 1 / 8 from hz).trans (by norm_num))))
      have hP := chart_univalent hIn hAn
      exact ⟨⟨holomorphic_restrict (M := .plane) (N := .sphere) hP.1 Metric.isOpen_ball hsub, hP.2.mono hsub⟩,
        hAn.2.2.2.2.2.2.1, hAn.2.2.2.2.2.1, hbn.2.2.2.1, hbn.2.2.2.2.1,
        Real.exp_pos _, hbn.2.2.2.2.2⟩
    · refine ⟨8, by norm_num, ?_⟩
      filter_upwards [hsmall, hBd, hcenter, hbounds, hb.eventually
        (gt_mem_nhds (show (0 : ℝ) < 1 / 32 by norm_num))] with n hn hdn hc hbn hbs z hz
      obtain ⟨hAn, -, ⟨han, hbpos⟩, -, hη⟩ := hn
      have hzR := hc.2.1 (show dist z (center n) < 1 / 4 from
        (show dist z (center n) < (1 / 8) / 2 from hz).trans (by norm_num))
      have ⟨hzW, hzlo, hzhi⟩ := into_vertical_trim hzR hbpos.le (by
        linarith [Real.sqrt_nonneg (a n)] : -(b n + r n) ≤ 0)
      have hzV : z ∈ V n := rectangle_subset (by linarith [Real.sqrt_nonneg (a n)]) hzW
      have hT : ChartPowerOn f (A n).exactTime (D n) (P n) (V n) (T n) := by
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT, _⟩ := hAn
        exact hT
      have hβ := hdn.2.2.1 z hzV
      have hβ' : ‖B n z - z‖ ≤ 5 * b n / 4 := by
        have he := norm_sub_le (B n z - z + (σ n * b n : ℝ)) ((σ n * b n : ℝ) : ℂ)
        rw [add_sub_cancel_right, norm_signed hAn.2.2.2.2.1, abs_of_pos hbpos] at he
        linarith [mul_le_mul_of_nonneg_right hη.le hbpos.le]
      have ht' : ‖T n z - z‖ = a n := by
        change ‖z + (σ n * a n : ℝ) - z‖ = a n
        rw [add_sub_cancel_left, norm_signed hAn.2.2.2.2.1, abs_of_pos han]
      have image_disk (w : ℂ) (hw : ‖w - z‖ ≤ 5 * b n / 4) :
          w ∈ disk (center n) (1 / 8) := by
        change dist w (center n) < 1 / 8
        have hz' : dist z (center n) < (1 / 8) / 2 := hz
        have hh := dist_triangle w z (center n)
        rw [dist_eq_norm w z] at hh
        linarith
      have hdec := hdn.2.2.2.2.2.2 z hzW hzlo hzhi
      have heq : B n z - (z + d n) = B n z - z - d n := by abel
      exact ⟨image_disk _ hβ', image_disk _ (ht'.trans_le (by linarith [hAn.2.2.1])),
        hdn.1.2.2 z hzV, hT.2.2 z hzV,
        by rw [heq]; exact hdec.trans (by nlinarith [hbn.2.2.1, Real.exp_pos (-(2 * Real.pi) / r n)]),
        by simp only [T, t, sub_self, norm_zero]; exact
          mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (abs_nonneg _)⟩
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hbig.2
  refine ⟨4, 2 * Real.pi, by norm_num, by positivity, ?_⟩
  filter_upwards [hsmall, hBd, hbounds, hC, hexp.2 (2 * max C 0), hexp.2 4,
    hb.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hdn hbn hCn hε hε' hb₁
  obtain ⟨hAn, -, ⟨han, hbpos⟩, -, hη⟩ := hn
  have hdnpos : 0 < ‖d n‖ := norm_pos_iff.mpr hbn.2.2.2.1
  have hap : |(d n).im| / ‖d n‖ ≤ max C 0 * ε n := by
    change ‖|(d n).im| / ‖d n‖‖ ≤ C * ‖ε n‖ at hCn
    rw [Real.norm_of_nonneg (div_nonneg (abs_nonneg _) hdnpos.le),
      Real.norm_of_nonneg (show 0 ≤ ε n from (Real.exp_pos _).le)] at hCn
    exact hCn.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.exp_pos _).le)
  have him : |(d n).im| ≤ a n ^ 6 := by
    have hh := (div_le_iff₀ hdnpos).mp hap
    have hnorm : ‖d n‖ ≤ 2 := (le_max_left ‖d n‖ |t n|).trans (hbn.2.1.trans (by linarith))
    have hcoeff : 0 ≤ max C 0 * ε n := mul_nonneg (le_max_right C 0) (Real.exp_pos _).le
    calc
      |(d n).im| ≤ (max C 0 * ε n) * ‖d n‖ := hh
      _ ≤ (max C 0 * ε n) * 2 := mul_le_mul_of_nonneg_left hnorm hcoeff
      _ = (2 * max C 0) * ε n := by ring
      _ ≤ a n ^ 6 := hε
  have hWV : W n ⊆ V n := rectangle_subset (by linarith [Real.sqrt_nonneg (a n)])
  have hBW : ChartPowerOn f (A n).oppositeTime (D n) (P n) (W n) (B n) :=
    ⟨hWV.trans hdn.1.1, fun z hz => hdn.1.2.1 (hWV hz), fun z hz => hdn.1.2.2 z (hWV hz)⟩
  have herr : ∀ z ∈ W n, ‖B n z - z + (σ n * b n : ℝ)‖ ≤ (I n).η * b n :=
    fun z hz => hdn.2.2.1 z (hWV hz)
  have hdec : ∀ z ∈ oppositeRectangle (A n) (-(b n + r n)), ‖B n z - z - d n‖ ≤ a n ^ 6 := by
    intro z hz
    have ⟨hw, hlo, hhi⟩ := into_vertical_trim hz hbpos.le le_rfl
    exact (hdn.2.2.2.2.2.2 z hw hlo hhi).trans (by
      change 4 * b n * ε n ≤ a n ^ 6
      have h := mul_le_mul_of_nonneg_right hb₁.le (Real.exp_pos (-(2 * Real.pi) / r n)).le
      nlinarith)
  obtain ⟨N, b₁, hN, hb₁, hbl, hbu, hpre, hlast⟩ :=
    append_exact hAn hη.le hBW herr hdn.2.2.2.2.2.1 him hdec
  exact ⟨B n, d n, N, b₁, hBW, hdn.2.1.mono hWV, hdn.2.2.2.1,
    hdn.2.2.2.2.1, hdn.2.2.2.2.2.1, fun z hz => hdn.2.2.2.2.2.2 z hz.1 hz.2.1 hz.2.2,
    him, hN, hb₁, hbl, hbu, hpre, hlast⟩

end YeChenII

theorem _root_.«YeChenII».«balanceOppositeSteps» : _root_.«YeChenII».«RtBalanceSpec».«balanceOppositeSteps_type» :=
  @_root_.«YeChenII».«balanceOppositeSteps_conditional» (@_root_.«YeChenII».«oppositeStepDirection»)
