import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02
import MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.WaveClosed
import Mathlib.Analysis.Fourier.Inversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalStationary
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.PrincipalTails
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseConversion
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_03
import Batteries.Tactic.OpenPrivate

import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalSlice
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalStationary
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PrincipalTails
noncomputable section
open Filter Topology TopologicalSpace MeasureTheory
open scoped ContDiff Real
namespace JointExpansions.AN19.Principal
open Conversion
variable {i k N : ℕ} {U : Opens (Base i k)} {K : Principal.Kernel U} {χ : TestFunction U ℂ ⊤}
  {W : Set (Base i k)} {S : Base i k → ℝ} {b c : Base i k → ℂ}
  {s : ℝ} {h : ℕ → Base i k → ℂ}

theorem Reduced.unique (hb : Reduced K χ W S b) (hc : Reduced K χ W S c) :
    Set.EqOn b c W := by
  rintro ⟨x,η⟩ hp
  obtain ⟨F,hF,f⟩ := hb η
  obtain ⟨G,hG,g⟩ := hc η
  have e : F = G := by
    apply Measure.eq_of_ae_eq (μ := volume) _ hF.1 hG.1
    apply ae_eq_of_integral_contDiff_smul_eq hF.1.locallyIntegrable hG.1.locallyIntegrable
    intro u hu hcu
    obtain ⟨v,hv,ev⟩ := hF.2 u hu hcu
    obtain ⟨w,hw,ew⟩ := hG.2 u hu hcu
    rw [← ev, ← ew, TestFunction.ext (fun z => (hv z).trans (hw z).symm)]
  apply mul_left_cancel₀ _ (((f x hp).symm.trans (congrFun e x)).trans (g x hp))
  unfold phaseFactor
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)

theorem SeriesOn.limit (hb : SeriesOn W s b h) {p} (hp : p ∈ W) :
    Tendsto (fun r : ℝ => (r ^ (-s) : ℝ) • b (dilate p r)) atTop (𝓝 (h 0 p)) := by
  obtain ⟨C,_,hc⟩ := hb.2.2 {p} (Set.singleton_subset_iff.mpr hp) isCompact_singleton 1 0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C / ε)] with r hr hcr
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have h1 := hc r hr p rfl
  simp only [Mixed.Localization.jetNorm, norm_iteratedFDeriv_zero, Finset.range_one,
    Finset.sum_singleton, Nat.cast_zero, sub_zero, Nat.cast_one] at h1
  rw [dist_eq_norm]
  calc
    _ = ‖(r ^ (-s) : ℝ) • (b (dilate p r) - (r ^ s : ℝ) • h 0 p)‖ := by
      rw [smul_sub, smul_smul, ← Real.rpow_add hr', neg_add_cancel, Real.rpow_zero, one_smul]
    _ ≤ r ^ (-s) * (C * r ^ (s-1)) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C / r := by
      rw [mul_left_comm, ← Real.rpow_add hr', show -s + (s-1) = -1 by ring,
        Real.rpow_neg_one, div_eq_mul_inv]
    _ < ε := (div_lt_iff₀ hr').mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hcr)

theorem SeriesOn.shift (hb : SeriesOn W s b h) (hw : IsOpen W)
    (hz : ∀ p ∈ W, h 0 p = 0) : SeriesOn W (s-1) b (fun j => h (j+1)) := by
  refine ⟨hb.1, fun j => ⟨(hb.2.1 (j+1)).1, ?_⟩, ?_⟩
  · intro p hp r hr
    dsimp only
    rw [(hb.2.1 (j+1)).2 p hp r hr, Nat.cast_add, Nat.cast_one,
      show s - ((j : ℝ)+1) = s-1-j by ring]
  intro L hl hL l j
  obtain ⟨C,hc,e⟩ := hb.2.2 L hl hL (l+1) j
  refine ⟨C,hc,?_⟩
  intro R hR p hp
  specialize e R hR p hp
  rw [Nat.cast_add, Nat.cast_one, show s - ((l : ℝ)+1) = s-1-l by ring] at e
  unfold Mixed.Localization.jetNorm at *
  refine le_trans (le_of_eq (congrArg norm (Filter.EventuallyEq.eq_of_nhds
    (Filter.EventuallyEq.iteratedFDeriv ℝ ?_ j)))) e
  filter_upwards [hw.mem_nhds (hl hp)] with x hx
  simp only [Finset.sum_range_succ', hz x hx, smul_zero, add_zero, Nat.cast_add, Nat.cast_one]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [show s - ((n : ℝ)+1) = s-1-n by ring]

theorem intrinsic_conditional : Expected.intrinsic := by
  intro i k U K χ W S m σ hw hσ
  obtain ⟨b,h,rb,eb,eq⟩ := hσ
  have same : ∀ c, Reduced K χ W S c → ∀ p ∈ W, ∀ᶠ r : ℝ in atTop,
      dilate p r ∈ W ∧ b (dilate p r) = c (dilate p r) := by
    intro c rc p hp
    filter_upwards [eventually_gt_atTop 0] with r hr
    have hd : dilate p r ∈ W := (hw.2 p hp).2 r hr
    exact ⟨hd, rb.unique rc hd⟩
  have ord : phaseOrder (i+k) k (m-1) = phaseOrder (i+k) k m - 1 := by
    unfold phaseOrder
    ring
  constructor
  · rintro τ ⟨c,g,rc,ec,et⟩ p hp
    rw [eq hp, et hp]
    apply tendsto_nhds_unique_of_eventuallyEq (eb.limit hp) (ec.limit hp)
    filter_upwards [same c rc p hp] with r hr using congrArg _ hr.2
  constructor
  · intro hz
    refine ⟨h 1,b,fun j => h (j+1),rb,?_,fun _ _ => rfl⟩
    rw [ord]
    exact eb.shift hw.1 (fun p hp => (eq hp).symm.trans (hz p hp))
  rintro ⟨τ,c,g,rc,ec,_⟩ p hp
  rw [eq hp]
  rw [ord] at ec
  have low := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).smul (ec.limit hp)
  rw [zero_smul] at low
  apply tendsto_nhds_unique_of_eventuallyEq (eb.limit hp) low
  filter_upwards [same c rc p hp, eventually_gt_atTop 0] with r hr hr'
  rw [hr.2, smul_smul, ← Real.rpow_add hr']
  ring_nf

theorem Frame.ne (A : Frame) : A.coeff 1 ≠ 0 := by
  have hd : 0 < density A.φ A.q := inv_pos.mpr (abs_pos.mpr A.reg)
  have ha := A.pos
  unfold Frame.coeff Conversion.transition
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    one_ne_zero) (Complex.exp_ne_zero _)) (Complex.ofReal_ne_zero.mpr (by positivity))

theorem Frame.linear (A : Frame) (a : ℂ) : A.coeff a = A.coeff 1 * a := by
  unfold Frame.coeff Conversion.transition
  ring

theorem transitions_conditional : Expected.transitions := by
  refine ⟨?_, ?_, fun S q hs => (Conversion.mixedPhase S q hs).2.2⟩
  · intro A B C
    refine ⟨?_, ?_, ?_⟩
    · have hd : 0 ≤ density B.φ B.q := inv_nonneg.mpr (abs_nonneg _)
      rw [Real.sqrt_div (mul_nonneg B.pos.le hd), Real.sqrt_mul B.pos.le,
        Real.sqrt_mul A.pos.le, mul_sub, sub_div, Complex.exp_sub]
      simp only [change, Frame.coeff, Conversion.transition, Complex.ofReal_inv,
        Complex.ofReal_mul, mul_one, div_eq_mul_inv, mul_inv_rev]
      ring
    · intro a
      rw [A.linear a, B.linear a, ← mul_assoc, change, div_mul_cancel₀ _ A.ne]
    · rw [change, change, change, div_mul_div_cancel₀ B.ne]
  · intro i k N Ω φ hφ q hq hJ r hr a
    exact (((Conversion.conversion hφ q hq).2.2 r hr).2.2 hJ).2 a

open private weightRatio from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

theorem expansionTop {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {V : Set Z} {a : Z × E N → ℂ} {μ : ℝ} {χ : E N → ℂ} {h : ℕ → Z × E N → ℂ}
    (hχ : SymbolCutoff χ)
    (hh : ∀ j, ContDiffOn ℝ ∞ (h j) (V ×ˢ {t | t ≠ 0}) ∧
      ∀ x ∈ V, ∀ t : E N, t ≠ 0 → ∀ r : ℝ, 0 < r →
        h j (x, r • t) = (r ^ (μ - j) : ℝ) • h j (x,t))
    (he : ∀ k : ℕ, 0 < k → phaseSymbol V (μ - k)
      (fun q => a q - ∑ j ∈ Finset.range k, χ q.2 * h j q)) :
    ∀ z ∈ V, ∀ t : E N, t ≠ 0 →
      Tendsto (fun r : ℝ => (r ^ (-μ) : ℝ) • a (z,r • t)) atTop (𝓝 (h 0 (z,t))) := by
  obtain ⟨L,hL⟩ := hχ.2.2
  intro z hz t ht
  obtain ⟨C,hC,hb⟩ := (he 1 Nat.zero_lt_one).2 {z} (Set.singleton_subset_iff.mpr hz)
    isCompact_singleton [] []
  obtain ⟨D,hD⟩ := weightRatio (K := {((0 : E 0),t)}) isCompact_singleton
    (by rintro p rfl; exact ht) (μ-1)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (L / ‖t‖),
    eventually_gt_atTop (C*D/ε)] with r hr hl hd
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have cut := hL (r • t) (by
    rw [norm_smul,Real.norm_of_nonneg hr'.le]
    exact (div_lt_iff₀ (norm_pos_iff.mpr ht)).mp hl)
  have e := hb (z,r • t) ⟨rfl,Set.mem_univ _⟩
  simp only [List.map_nil, List.append_nil, partials, List.foldr_nil, Finset.range_one,
    Finset.sum_singleton, cut, one_mul, List.length_nil, Nat.cast_zero, Nat.cast_one,
    sub_zero] at e
  have hom := (hh 0).2 z hz t ht r hr'
  simp only [Nat.cast_zero,sub_zero] at hom
  rw [hom] at e
  have bound : (rho (r • t) / r) ^ (μ-1) ≤ D := hD r hr (0,t) rfl
  rw [Real.div_rpow (show 0 ≤ rho (r • t) from Real.sqrt_nonneg _) hr'.le] at bound
  have bd := (div_le_iff₀ (Real.rpow_pos_of_pos hr' _)).mp bound
  rw [dist_eq_norm]
  calc
    _ = ‖(r ^ (-μ) : ℝ) • (a (z,r • t) - (r ^ μ : ℝ) • h 0 (z,t))‖ := by
      rw [smul_sub, smul_smul, ← Real.rpow_add hr', neg_add_cancel, Real.rpow_zero, one_smul]
    _ ≤ r ^ (-μ) * (C * (D * r ^ (μ-1))) := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (e.trans (mul_le_mul_of_nonneg_left bd hC)) (by positivity)
    _ = C*D/r := by
      rw [← mul_assoc C D, mul_left_comm, ← Real.rpow_add hr',
        show -μ + (μ-1) = -1 by ring, Real.rpow_neg_one, div_eq_mul_inv]
    _ < ε := (div_lt_iff₀ hr').mpr (by rw [mul_comm ε r]; exact (div_lt_iff₀ hε).mp hd)

theorem radialTop {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {V : Set Z} {a : Z × E N → ℂ} {μ : ℝ} (ha : classicalPhaseAmplitude V μ a) :
    ∃ a₀ : Z × E N → ℂ, ∀ z ∈ V, ∀ t : E N, t ≠ 0 →
      Tendsto (fun r : ℝ => (r ^ (-μ) : ℝ) • a (z,r • t)) atTop (𝓝 (a₀ (z,t))) := by
  obtain ⟨_,χ,h,hχ,hh,he⟩ := ha
  exact ⟨h 0,expansionTop hχ hh he⟩

variable {Ω : Set (Space i k N)} {φ : Space i k N → ℝ}
    {a : Space i k N → ℂ} {m : ℝ} {Q : Base i k → Space i k N}

theorem inputTop (ha : phaseRepresentation U Ω φ m a K) :
    ∃ a₀ : Space i k N → ℂ, ∀ q ∈ Ω, Tendsto (fun r : ℝ =>
      (r ^ (-phaseOrder (i+k) N m) : ℝ) • a (q.1,r • q.2)) atTop (𝓝 (a₀ q)) := by
  obtain ⟨a₀,h₀⟩ := radialTop ha.2.2.2.1
  have dim : Module.finrank ℝ (Base i k) = i+k := by
    rw [Module.finrank_prod]
    simp [E]
  rw [dim] at h₀
  exact ⟨a₀,fun q hq => h₀ q.1 (ha.1 hq).1 q.2 ((ha.2.1.1.1.2 q hq).1)⟩

theorem criticalVanishing (hc : Chart Ω φ χ W Q) (a₀ : Space i k N → ℂ)
    (hs : Section K χ W (generating Q) m
      (fun p => Conversion.transition φ (Q p) (a₀ (Q p)))) :
    (∀ q ∈ criticalSet Ω φ, a₀ q = 0) ↔ ∃ τ, Section K χ W (generating Q) (m-1) τ := by
  rw [← (intrinsic_conditional K χ W _ m _ hc.1 hs).2]
  constructor
  · intro hz p hp
    simp [Conversion.transition, hz _ (hc.2.2.1 p hp).1]
  intro hz q hq
  obtain ⟨y,hy,eq⟩ := hc.2.2.2 q hq
  have hn := (hc.2.2.1 _ hy).2.2.2.1
  have e := hz _ hy
  rw [eq] at hn e
  have hd : 0 < density φ q := inv_pos.mpr (abs_pos.mpr hn)
  simpa only [Conversion.transition, mul_eq_zero, Complex.exp_ne_zero,
    Complex.ofReal_eq_zero, (Real.sqrt_pos.2 hd).ne', or_false] using e

/-- Identify any stationary expansion in the scaled variables with the
critical half-density, before choosing a representative outside W. -/
theorem ofStationaryExpansion (conv : Conversion.Expected.conversion)
    (hφ : NondegeneratePhase Ω φ) (hc : Chart Ω φ χ W Q)
    (a₀ : Space i k N → ℂ) (rb : Reduced K χ W (generating Q) b)
    (eb : SeriesOn W (Reduction.order (phaseOrder (i+k) N m) N k 0) b h)
    (lead : ∀ p ∈ W, h 0 p = a₀ (Q p) *
      Complex.exp (Complex.I * π * ↑(sig (H φ (Q p))) / 4) /
        ↑(Real.sqrt |(H φ (Q p)).det|)) :
    Section K χ W (generating Q) m (fun p => Conversion.transition φ (Q p) (a₀ (Q p))) := by
  have ord : Reduction.order (phaseOrder (i+k) N m) N k 0 = phaseOrder (i+k) k m := by
    unfold Reduction.order phaseOrder
    push_cast
    ring
  rw [ord] at eb
  refine ⟨b,h,rb,eb,?_⟩
  intro p hp
  have hq := hc.2.2.1 p hp
  have e := (((conv hφ _ hq.1).2.2 1 zero_lt_one).2.2 hq.2.2.2.1).2 (a₀ (Q p))
  rw [lead p hp]
  simpa only [one_smul, Prod.mk.eta, Real.one_rpow, Complex.ofReal_one, one_mul] using e

section Gluing
open Mixed.Localization
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Coefficients of an asymptotic expansion are intrinsic even before
proving uniformity or differentiating in the chart variables. -/
def RayExpansion (s : ℝ) (f : ℝ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, Tendsto (fun R : ℝ => (R ^ (-(s - n)) : ℝ) •
    (f R - ∑ j ∈ Finset.range n, (R ^ (s - j) : ℝ) • a j)) atTop (𝓝 (a n))

theorem RayExpansion.unique {f : ℝ → ℂ} {a d : ℕ → ℂ}
    (ha : RayExpansion s f a) (hd : RayExpansion s f d) : a = d := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    apply tendsto_nhds_unique_of_eventuallyEq (ha n) (hd n)
    filter_upwards with R
    have e : ∑ j ∈ Finset.range n, (R ^ (s - j) : ℝ) • a j =
        ∑ j ∈ Finset.range n, (R ^ (s - j) : ℝ) • d j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [ih j (Finset.mem_range.mp hj)]
    rw [e]

theorem RayExpansion.rescale {f : ℝ → ℂ} {a : ℕ → ℂ}
    (ha : RayExpansion s f a) {r : ℝ} (hr : 0 < r) :
    RayExpansion s (fun R => f (R*r)) (fun j => (r ^ (s - j) : ℝ) • a j) := by
  intro n
  have ht : Tendsto (fun R : ℝ => R*r) atTop atTop :=
    (tendsto_mul_const_atTop_of_pos hr).mpr tendsto_id
  apply ((tendsto_const_nhds (x := (r ^ (s-n) : ℝ))).smul ((ha n).comp ht)).congr'
  filter_upwards [eventually_gt_atTop 0] with R hR
  simp only [Function.comp_apply,Real.mul_rpow hR.le hr.le,smul_smul]
  rw [mul_left_comm,← Real.rpow_add hr, add_neg_cancel,Real.rpow_zero,mul_one]

variable {V : Set X} {F : ℝ → X → ℂ} {d : ℕ → X → ℂ} {x : X}

theorem PatchExpansion.toRayExpansion (he : PatchExpansion V F s d) (hx : x ∈ V) :
    RayExpansion s (fun R => F R x) (fun n => d n x) := by
  intro n
  obtain ⟨C,_,hC⟩ := he.2 (n+1) 0
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_gt_atTop (C/ε)] with R hR hεR
  have hr := zero_lt_one.trans_le hR
  have e := hC R hR x hx
  simp only [jetNorm,norm_iteratedFDeriv_zero,Nat.cast_add,Nat.cast_one] at e
  rw [dist_eq_norm]
  calc
    _ = ‖(R ^ (-(s-n)) : ℝ) • errorTerm F s d (n+1) R x‖ := by
      conv_rhs => rw [errorTerm,Finset.sum_range_succ,← sub_sub,smul_sub,smul_smul,
        ← Real.rpow_add hr,neg_add_cancel,Real.rpow_zero,one_smul]
    _ ≤ R ^ (-(s-n)) * (C * R ^ (s - (n+1:ℝ))) := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left e (by positivity)
    _ = C/R := by
      rw [mul_left_comm,← Real.rpow_add hr,show -(s-n)+(s-(n+1:ℝ)) = -1 by ring,
        Real.rpow_neg_one,div_eq_mul_inv]
    _ < ε := (div_lt_iff₀ hr).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hε).mp hεR)

theorem JetBound.of_compact_cover {L : Set X} (hk : IsCompact L) {j : ℕ}
    (hl : ∀ x ∈ L, ∃ V ∈ 𝓝 x, JetBound V F s j) : JetBound L F s j := by
  apply hk.induction_on (p := fun V => JetBound V F s j)
  · exact ⟨0,le_rfl,by simp⟩
  · rintro V T hst ⟨C,hC,h⟩
    exact ⟨C,hC,fun R hr x hx => h R hr x (hst hx)⟩
  · rintro V T ⟨C,hC,h⟩ ⟨D,hD,g⟩
    refine ⟨max C D,le_max_of_le_left hC,?_⟩
    intro R hr x hx
    have hp := Real.rpow_nonneg (zero_le_one.trans hr) s
    rcases hx with hv|ht
    · exact (h R hr x hv).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    · exact (g R hr x ht).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)
  · intro x hx
    obtain ⟨V,hv,h⟩ := hl x hx
    exact ⟨V,mem_nhdsWithin_of_mem_nhds hv,h⟩

theorem PatchExpansion.congr_coefficients {d' : ℕ → X → ℂ} (he : PatchExpansion V F s d)
    (hv : IsOpen V) (eq : ∀ n, Set.EqOn (d' n) (d n) V) :
    PatchExpansion V F s d' := by
  refine ⟨fun n => (he.1 n).congr (eq n),?_⟩
  intro l j
  obtain ⟨C,hC,h⟩ := he.2 l j
  refine ⟨C,hC,?_⟩
  intro R hR y hy
  have e : errorTerm F s d' l R =ᶠ[𝓝 y] errorTerm F s d l R := by
    filter_upwards [hv.mem_nhds hy] with z hz
    unfold errorTerm
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [eq n hz]
  unfold jetNorm
  rw [(e.iteratedFDeriv ℝ j).eq_of_nhds]
  exact h R hR y hy

/-- Retain the same coefficients when the difference has bounds of every order.
The two estimates need only hold on their respective neighborhoods. -/
theorem PatchExpansion.of_rapid_difference {G : ℝ → X → ℂ} {T : Set X}
    (he : PatchExpansion V G s d) (hv : IsOpen V)
    (hf : ∀ R : ℝ, 1 ≤ R → ContDiffOn ℝ ∞ (F R) V)
    (hg : ∀ R : ℝ, 1 ≤ R → ContDiffOn ℝ ∞ (G R) V)
    (hr : ∀ (t : ℝ) (j : ℕ), JetBound T (fun R y => F R y - G R y) t j) :
    PatchExpansion (V ∩ T) F s d := by
  refine ⟨fun n => (he.1 n).mono Set.inter_subset_left, ?_⟩
  intro l j
  obtain ⟨A, hA, ha⟩ := hr (s-l) j
  obtain ⟨B, hB, hb⟩ := he.2 l j
  refine ⟨A+B, add_nonneg hA hB, ?_⟩
  intro R hR y hy
  have h₁ : ContDiffAt ℝ ∞ (fun z => F R z - G R z) y :=
    ((hf R hR).sub (hg R hR)).contDiffAt (hv.mem_nhds hy.1)
  have h₂ : ContDiffOn ℝ ∞ (errorTerm G s d l R) V :=
    (hg R hR).sub (ContDiffOn.sum fun n _ =>
      (contDiffOn_const (c := (R ^ (s-n) : ℝ))).smul (he.1 n))
  have splitError : errorTerm F s d l R =
      (fun z => F R z - G R z) + errorTerm G s d l R := by
    funext z
    exact (sub_add_sub_cancel _ _ _).symm
  rw [splitError, jetNorm, iteratedFDeriv_add_apply (h₁.of_le (by simp))
    ((h₂.contDiffAt (hv.mem_nhds hy.1)).of_le (by simp)), add_mul]
  exact (norm_add_le _ _).trans (add_le_add (ha R hR y hy.2) (hb R hR y hy.1))

def LocalExpansion (W : Set X) (F : ℝ → X → ℂ) (s : ℝ) (top : X → ℂ) : Prop :=
  ∀ x ∈ W, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ W ∧ ∃ d,
    PatchExpansion V F s d ∧ d 0 x = top x

theorem LocalExpansion.glue {D : Set X} {top : X → ℂ}
    (hl : LocalExpansion D F s top) :
    ∃ d, Set.EqOn (d 0) top D ∧ (∀ n, ContDiffOn ℝ ∞ (d n) D) ∧
      (∀ x ∈ D, RayExpansion s (fun R => F R x) (fun n => d n x)) ∧
      ∀ L ⊆ D, IsCompact L → ∀ l j, JetBound L (errorTerm F s d l) (s-l) j := by
  classical
  have ex : ∀ x, ∃ a : ℕ → ℂ, x ∈ D → RayExpansion s (fun R => F R x) a := by
    intro y
    by_cases hy : y ∈ D
    · obtain ⟨_,_,hv,_,c,hc,_⟩ := hl y hy
      exact ⟨_,fun _ => hc.toRayExpansion hv⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose a ha using ex
  let d := fun n x => a x n
  have localSeries : ∀ x ∈ D, ∃ V, IsOpen V ∧ x ∈ V ∧ PatchExpansion V F s d ∧
      d 0 x = top x := by
    intro y hy
    obtain ⟨V,hv,hyv,hs,c,hc,ht⟩ := hl y hy
    have eq : ∀ n, Set.EqOn (d n) (c n) V := fun n z hz =>
      congrFun ((ha z (hs hz)).unique (hc.toRayExpansion hz)) n
    exact ⟨V,hv,hyv,hc.congr_coefficients hv eq,(eq 0 hyv).trans ht⟩
  refine ⟨d,?_,?_,ha,?_⟩
  · intro y hy
    obtain ⟨_,_,hv,_,ht⟩ := localSeries y hy
    exact ht
  · intro n y hy
    obtain ⟨V,hv,hyv,he,_⟩ := localSeries y hy
    exact ((he.1 n).contDiffAt (hv.mem_nhds hyv)).contDiffWithinAt
  · intro L hL hk l j
    apply JetBound.of_compact_cover hk
    intro y hy
    obtain ⟨V,hv,hyv,he,_⟩ := localSeries y (hL hy)
    exact ⟨V,hv.mem_nhds hyv,he.2 l j⟩

theorem seriesOfLocal {top : Base i k → ℂ} (hw : PhaseCone W)
    (hb : ContDiffOn ℝ ∞ b W)
    (hl : LocalExpansion W (fun R x => b (dilate x R)) s top) :
    ∃ h, SeriesOn W s b h ∧ Set.EqOn (h 0) top W := by
  obtain ⟨d,ht,hc,hr,hb'⟩ := hl.glue
  refine ⟨d,⟨hb, fun n => ⟨hc n,?_⟩,hb'⟩,ht⟩
  intro p hp r hpos
  have h₁ := hr (dilate p r) ((hw.2 p hp).2 r hpos)
  have h₂ := (hr p hp).rescale hpos
  have e : (fun R => b (dilate (dilate p r) R)) = (fun R => b (dilate p (R*r))) := by
    funext R
    simp [dilate,smul_smul]
  rw [e] at h₁
  exact congrFun (h₁.unique h₂) n

end Gluing

open private existsCut from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

/-- Reduce the localized kernel and identify the principal section in the
chosen mixed chart. Each center uses a single cutoff for both estimates. -/
theorem principal_conditional
    (reduce : SliceExpected.chartReduction) (smooth : SliceExpected.nearSmooth)
    (stationary : Expected.stationaryContribution) (tail : TailsExpected.tails) :
    Expected.principal := by
  intro i k N U Ω φ a K m ha χ W Q hc
  obtain ⟨a₀, ht⟩ := inputTop ha
  obtain ⟨ρ, hρ⟩ := existsCut N
  obtain ⟨hb, htail⟩ := tail hc ha hρ
  refine ⟨a₀, ht, ?_⟩
  have hl : LocalExpansion W (fun R q => amplitude φ a χ ρ (generating Q) (dilate q R))
      (Reduction.order (phaseOrder (i+k) N m) N k 0)
      (fun p => a₀ (Q p) * Complex.exp (Complex.I * π * ↑(sig (H φ (Q p))) / 4) /
        ↑(Real.sqrt |(H φ (Q p)).det|)) := by
    intro p hp
    obtain ⟨β, hβ, hone, V, hv, hpv, hV, d, he, hd⟩ := stationary ha hc a₀ ht p hp
    obtain ⟨T, hT, hpt, _, hr⟩ := htail p hp β hβ hone
    refine ⟨V ∩ T, hv.inter hT, ⟨hpv, hpt⟩, Set.inter_subset_left.trans hV, d,
      he.of_rapid_difference hv ?_ (fun _ hR => (smooth hc ha hβ hR).mono hV) hr, hd⟩
    intro R hR
    have hdil : ContDiff ℝ ∞ (fun q : Base i k => dilate q R) :=
      contDiff_fst.prodMk (contDiff_snd.const_smul R)
    exact hb.comp hdil.contDiffOn (fun q hq => (hc.1.2 q (hV hq)).2 R (zero_lt_one.trans_le hR))
  obtain ⟨h, hs, he⟩ := seriesOfLocal hc.1 hb hl
  exact ofStationaryExpansion Conversion.conversion ha.2.1 hc a₀ (reduce hc ha hρ) hs (fun _ hp => he hp)

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

section PullSymbol
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {O : Opens Y} {V : Opens X} {Ω : Set (Y × E N)}
    {φ : Y × E N → ℝ} {a : Y × E N → ℂ} {μ : ℝ}

open private boundedJets jets jets.common jets.mul asPartial partialSmooth from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells
open private fixedJets from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedLocalization

/-- The frequency derivatives with frequency held fixed afterwards. -/
def fixedFrequency (a : X × E N → ℂ) (w : List (E N)) (t : E N) (x : X) :=
  partials (w.map (fun u => ((0:X),u))) a (x,t)

lemma smoothFixed (ha : ContDiffOn ℝ ∞ a ((O : Set Y) ×ˢ Set.univ))
    (w : List (E N)) (t : E N) : ContDiffOn ℝ ∞ (fixedFrequency a w t) O :=
  (partialSmooth (O.isOpen.prod isOpen_univ) ha _).comp
    (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx => ⟨hx,trivial⟩)

lemma baseWord (ha : ContDiffOn ℝ ∞ a ((O : Set Y) ×ˢ Set.univ))
    (v : List Y) (w : List (E N)) (t : E N) (y : Y) (hy : y ∈ O) :
    partials v (fixedFrequency a w t) y =
    partials (v.map (fun x => (x,(0:E N))) ++ w.map (fun u => ((0:Y),u))) a (y,t) := by
  induction v generalizing y with
  | nil => rfl
  | cons z v ih =>
    let l := v.map (fun x => (x,(0:E N))) ++ w.map (fun u => ((0:Y),u))
    have d := ((partialSmooth (O.isOpen.prod isOpen_univ) ha l).contDiffAt
      ((O.isOpen.prod isOpen_univ).mem_nhds (show (y,t) ∈ _ from ⟨hy,trivial⟩))).differentiableAt (by simp)
    have e : partials v (fixedFrequency a w t) =ᶠ[𝓝 y] fun x => partials l a (x,t) :=
      (O.isOpen.eventually_mem hy).mono ih
    have h := (d.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk
      (hasFDerivAt_const t y (𝕜 := ℝ)))).congr_of_eventuallyEq e
    exact DFunLike.congr_fun h.fderiv z

variable {e : X → Y} {g : X → ℂ}
def weightedPull (e : X → Y) (g : X → ℂ) (a : Y × E N → ℂ) (q : X × E N) :=
  g q.1 * a (e q.1,q.2)

lemma fixedFrequency_pull (he : ContDiffOn ℝ ∞ e V) (hm : Set.MapsTo e V O)
    (hg : ContDiffOn ℝ ∞ g V) (ha : ContDiffOn ℝ ∞ a ((O : Set Y) ×ˢ Set.univ))
    (w : List (E N)) (t : E N) (x : X) (hx : x ∈ V) :
    fixedFrequency (weightedPull e g a) w t x = g x * fixedFrequency a w t (e x) := by
  induction w generalizing t x with
  | nil => rfl
  | cons z w ih =>
    let f := partials (w.map (fun u => ((0:Y),u))) a
    have d := ((partialSmooth (O.isOpen.prod isOpen_univ) ha (w.map (fun u => ((0:Y),u)))).contDiffAt
      ((O.isOpen.prod isOpen_univ).mem_nhds (show (e x,t) ∈ _ from ⟨hm hx,trivial⟩))).differentiableAt (by simp)
    have de := (he.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have dg := (hg.contDiffAt (V.isOpen.mem_nhds hx)).differentiableAt (by simp)
    have eq : partials (w.map (fun u => ((0:X),u))) (weightedPull e g a) =ᶠ[𝓝 (x,t)]
        fun p => g p.1 * f (e p.1,p.2) := by
      filter_upwards [continuousAt_fst.eventually (V.isOpen.eventually_mem hx)] with p hp
      exact ih p.2 p.1 hp
    have d' := ((dg.hasFDerivAt.comp (x,t) hasFDerivAt_fst).mul
      (d.hasFDerivAt.comp (x,t) ((de.hasFDerivAt.comp (x,t) hasFDerivAt_fst).prodMk
        hasFDerivAt_snd))).congr_of_eventuallyEq eq
    change fderiv ℝ (partials (w.map (fun u => ((0:X),u))) (weightedPull e g a)) (x,t) ((0:X),z) = g x * fderiv ℝ f (e x,t) (0,z)
    rw [d'.fderiv]
    simp [f]

/-- Normalize the frequency derivatives before applying uniform boundedness
to families of derivatives in the base variable. -/
lemma fixedBounds [FiniteDimensional ℝ Y] (ha : phaseSymbol O μ a)
    {K : Set Y} (hs : K ⊆ O) (hk : IsCompact K) (w : List (E N)) (n : ℕ) :
    jets K n (fun t => (rho t ^ (μ - w.length))⁻¹ • fixedFrequency a w t) := by
  intro j _
  let F := fun t : E N => (rho t ^ (μ - w.length))⁻¹ • fixedFrequency a w t
  have b : ∀ v : Fin j → Y, ∃ C, ∀ i : E N × K,
      ‖iteratedFDeriv ℝ j (F i.1) i.2.val v‖ ≤ C := by
    intro v
    obtain ⟨C,hC,h⟩ := ha.2 K hs hk (List.ofFn v) w
    refine ⟨C,?_⟩
    rintro ⟨t,⟨x,hx⟩⟩
    have d := (smoothFixed ha.1 w t).contDiffAt (O.isOpen.mem_nhds (hs hx))
    have ht : 0 < rho t := by unfold rho; positivity
    change ‖iteratedFDeriv ℝ j ((rho t ^ (μ - w.length))⁻¹ • fixedFrequency a w t) x v‖ ≤ C
    rw [iteratedFDeriv_const_smul_apply (d.of_le (by simp)), smul_apply,
      norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity),mul_comm]
    have eq := asPartial O.isOpen (smoothFixed ha.1 w t) v (hs hx)
    dsimp only at eq
    rw [eq,baseWord ha.1 _ _ _ _ (hs hx)]
    exact h (x,t) ⟨hx,trivial⟩
  obtain ⟨C,hC⟩ := boundedJets (fun i : E N × K => iteratedFDeriv ℝ j (F i.1) i.2.val) b
  exact ⟨max C 0, le_max_right _ _, fun t x hx =>
    (hC (t,⟨x,hx⟩)).trans (le_max_left _ _)⟩

lemma pullJets {ι : Type} {K : Set X} (hs : K ⊆ V) (hk : IsCompact K)
    (he : ContDiffOn ℝ ∞ e V) (hm : Set.MapsTo e V O)
    {F : ι → Y → ℂ} (hf : ∀ i, ContDiffOn ℝ ∞ (F i) O) {n : ℕ}
    (h : jets (e '' K) n F) : jets K n (fun i => F i ∘ e) := by
  obtain ⟨C,hC⟩ := jets.common h
  have hb (i : ℕ) : ∃ D : ℝ, ∀ x ∈ K, ‖iteratedFDeriv ℝ i e x‖ ≤ D :=
    hk.exists_bound_of_continuousOn fun x hx =>
      ((he.contDiffAt (V.isOpen.mem_nhds (hs hx))).iteratedFDeriv_right (m := ∞)
        (by simp)).continuousAt.continuousWithinAt
  choose D hD using hb
  let B := 1 + ∑ i ∈ Finset.range (n+1), |D i|
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have bp := zero_lt_one.trans_le hB
  intro j hj
  refine ⟨j.factorial * (max C 0) * B ^ j,by positivity,fun t x hx => ?_⟩
  rw [← iteratedFDerivWithin_of_isOpen _ V.isOpen (hs hx)]
  apply norm_iteratedFDerivWithin_comp_le (hf t) he (by simp)
    O.isOpen.uniqueDiffOn V.isOpen.uniqueDiffOn hm (hs hx)
  · intro i hi
    rw [iteratedFDerivWithin_of_isOpen _ O.isOpen (hm (hs hx))]
    exact (hC t _ (Set.mem_image_of_mem _ hx) _ (hi.trans hj)).trans (le_max_left _ _)
  intro i hi hij
  rw [iteratedFDerivWithin_of_isOpen _ V.isOpen (hs hx)]
  exact (hD i x hx).trans ((le_abs_self _).trans ((Finset.single_le_sum
    (f := fun k => |D k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr
      (show i < n + 1 by omega))).trans ((le_add_of_nonneg_left zero_le_one).trans
        (le_self_pow₀ hB (by omega : i ≠ 0)))))

lemma symbolPullback [FiniteDimensional ℝ Y] (he : ContDiffOn ℝ ∞ e V)
    (hm : Set.MapsTo e V O) (hg : ContDiffOn ℝ ∞ g V) (ha : phaseSymbol O μ a) :
    phaseSymbol V μ (weightedPull e g a) := by
  have hd : ContDiffOn ℝ ∞ (weightedPull e g a) ((V : Set X) ×ˢ Set.univ) :=
    (hg.comp contDiffOn_fst fun _ h => h.1).mul (ha.1.comp
      ((he.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd)
      fun _ h => ⟨hm h.1,trivial⟩)
  refine ⟨hd,?_⟩
  intro K hs hk v w
  let F := fun t : E N => (rho t ^ (μ - w.length))⁻¹ • fixedFrequency a w t
  have hf (t) : ContDiffOn ℝ ∞ (F t) O := (smoothFixed ha.1 w t).const_smul ((rho t ^ (μ - w.length))⁻¹)
  have hj := fixedBounds ha (hm.mono_left hs |>.image_subset) (hk.image_of_continuousOn
    (he.continuousOn.mono hs)) w v.length
  have h := jets.mul (fixedJets hk V.isOpen hs hg v.length)
    (pullJets hs hk he hm hf hj) V.isOpen hs (fun _ => hg) (fun i => (hf i).comp he hm)
  obtain ⟨C,hC,hb⟩ := h v.length le_rfl
  let A := ∏ j : Fin v.length, ‖v.get j‖
  have hA : 0 ≤ A := Finset.prod_nonneg fun _ _ => norm_nonneg _
  refine ⟨C*A,mul_nonneg hC hA,?_⟩
  rintro ⟨x,t⟩ ⟨hx,_⟩
  let f := fixedFrequency (weightedPull e g a) w t
  have eq : (rho t ^ (μ - w.length))⁻¹ • f =ᶠ[𝓝 x] fun z => g z * F t (e z) := by
    filter_upwards [V.isOpen.eventually_mem (hs hx)] with z hz
    simp only [Pi.smul_apply,f,F,fixedFrequency_pull he hm hg ha.1 w t z hz,mul_smul_comm]
  have df := smoothFixed (O := V) hd w t
  have hv := asPartial V.isOpen df v.get (hs hx)
  dsimp only at hv
  rw [List.ofFn_get,baseWord hd _ _ _ _ (hs hx)] at hv
  have hr : 0 < rho t := by unfold rho; positivity
  have h' := hb t x hx
  change ‖iteratedFDeriv ℝ v.length (fun z => g z * F t (e z)) x‖ ≤ C at h'
  rw [← (eq.iteratedFDeriv ℝ v.length).eq_of_nhds,
      iteratedFDeriv_const_smul_apply ((df.contDiffAt (V.isOpen.mem_nhds (hs hx))).of_le (by simp)),
      norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)] at h'
  rw [← hv]
  exact ((iteratedFDeriv ℝ v.length f x).le_opNorm _).trans
    ((mul_le_mul_of_nonneg_right h' hA).trans_eq (by dsimp only; ring))

lemma classicalPullback [FiniteDimensional ℝ Y] (he : ContDiffOn ℝ ∞ e V)
    (hm : Set.MapsTo e V O) (hg : ContDiffOn ℝ ∞ g V)
    (ha : classicalPhaseAmplitude O μ a) :
    classicalPhaseAmplitude V μ (weightedPull e g a) := by
  obtain ⟨ha,χ,b,hχ,hb,hr⟩ := ha
  refine ⟨symbolPullback he hm hg ha,χ,fun j => weightedPull e g (b j),hχ,fun j =>
    ⟨(hg.comp contDiffOn_fst fun _ h => h.1).mul ((hb j).1.comp
      ((he.comp contDiffOn_fst (fun _ h => h.1)).prodMk contDiffOn_snd)
      (fun _ h => ⟨hm h.1,h.2⟩)),?_⟩,?_⟩
  · intro x hx t ht r hpos
    simp [weightedPull,(hb j).2 _ (hm hx) t ht r hpos,mul_left_comm (g _)]
  intro j hj
  convert symbolPullback he hm hg (hr j hj) using 1
  funext q
  simp only [weightedPull,mul_sub,Finset.mul_sum,mul_left_comm (g _)]

end PullSymbol

section CoordinatePhase
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {O : Opens Y} {V : Opens X} {Ω : Set (Y × E N)}
    {φ : Y × E N → ℝ} {a : Y × E N → ℂ} {μ : ℝ}


def via (e : X → Y) (q : X × E N) := (e q.1,q.2)

def domain (V : Opens X) (Ω : Set (Y × E N)) (e : X → Y) :=
  {q : X × E N | q.1 ∈ V ∧ via e q ∈ Ω}

lemma phaseRestrict {Γ : Set (Y × E N)} (h : NondegeneratePhase Ω φ)
    (hs : Γ ⊆ Ω) (hg : PhaseCone Γ) : NondegeneratePhase Γ φ :=
  ⟨⟨hg,h.1.2.1.mono hs,fun q hq => h.1.2.2 q (hs hq)⟩,fun q hq => h.2 q ⟨hs hq.1,hq.2⟩⟩

variable {e : X → Y}
lemma domainCone (he : ContDiffOn ℝ ∞ e V) (h : PhaseCone Ω) : PhaseCone (domain V Ω e) := by
  refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun q hq => ⟨(h.2 _ hq.2).1,
    fun r hr => ⟨hq.1,(h.2 _ hq.2).2 _ hr⟩⟩⟩
  intro q hq
  have d : ContinuousAt (via (N := N) e) q :=
    ((he.contDiffAt (V.isOpen.mem_nhds hq.1)).continuousAt.comp continuousAt_fst).prodMk_nhds
      continuousAt_snd
  exact (continuousAt_fst.eventually (V.isOpen.eventually_mem hq.1)).and
    (d.eventually (h.1.eventually_mem hq.2))

lemma phasePull (he : ContDiffOn ℝ ∞ e V) (h : IsPhase Ω φ) :
    IsPhase (domain V Ω e) (φ ∘ via e) :=
  ⟨domainCone he h.1,h.2.1.comp ((he.comp contDiffOn_fst fun _ h => h.1).prodMk
    contDiffOn_snd) fun _ h => h.2,fun _ hq => h.2.2 _ hq.2⟩

lemma viaDeriv (he : ContDiffOn ℝ ∞ e V) {q : X × E N} (hq : q.1 ∈ V) :
    HasFDerivAt (via (N := N) e)
      ((fderiv ℝ e q.1).prodMap (ContinuousLinearMap.id ℝ (E N))) q :=
  ((((he.contDiffAt (V.isOpen.mem_nhds hq)).differentiableAt
    (by simp)).hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd)

lemma phasePartial_pull (he : ContDiffOn ℝ ∞ e V) (h : IsPhase Ω φ)
    {q : X × E N} (hq : q ∈ domain V Ω e) (j : Fin N) :
    phasePartial (φ ∘ via e) j q = phasePartial φ j (via e q) := by
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hq.2)).differentiableAt (by simp)).hasFDerivAt
  unfold phasePartial
  rw [(hd.comp q (viaDeriv he hq.1)).fderiv]
  simp

lemma viaCritical (he : ContDiffOn ℝ ∞ e V) (h : IsPhase Ω φ) (q : X × E N) :
    q ∈ criticalSet (domain V Ω e) (φ ∘ via e) ↔ q.1 ∈ V ∧ via e q ∈ criticalSet Ω φ := by
  constructor
  · intro hq
    exact ⟨hq.1.1,hq.1.2,fun j => (phasePartial_pull he h hq.1 j).symm.trans (hq.2 j)⟩
  rintro ⟨hx,hq⟩
  exact ⟨⟨hx,hq.1⟩,fun j => (phasePartial_pull he h ⟨hx,hq.1⟩ j).trans (hq.2 j)⟩

open private baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

lemma viaLift (he : ContDiffOn ℝ ∞ e V) (h : IsPhase Ω φ)
    {q : X × E N} (hq : q ∈ domain V Ω e) (v : X) :
    (phaseLift (φ ∘ via e) q).2 v =
      (phaseLift φ (via e q)).2 (fderiv ℝ e q.1 v) := by
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hq.2)).differentiableAt (by simp)).hasFDerivAt
  rw [baseEq (phasePull he h) hq,baseEq h hq.2,(hd.comp q (viaDeriv he hq.1)).fderiv]
  rfl

lemma nondegeneratePull (he : ContDiffOn ℝ ∞ e V)
    (hs : ∀ x ∈ V, Function.Surjective (fderiv ℝ e x)) (h : NondegeneratePhase Ω φ) :
    NondegeneratePhase (domain V Ω e) (φ ∘ via e) := by
  refine ⟨phasePull he h.1,?_⟩
  intro q hq
  have hp := (viaCritical he h.1 q).mp hq
  obtain ⟨hi,hn⟩ := h.2 _ hp.2
  constructor
  · let T := (fderiv ℝ e q.1).prodMap (ContinuousLinearMap.id ℝ (E N))
    let F := (ContinuousLinearMap.compL ℝ (X × E N) (Y × E N) ℝ).flip T
    have hinj : Function.Injective F := by
      intro g f eq
      apply ContinuousLinearMap.ext
      rintro ⟨y,t⟩
      obtain ⟨x,rfl⟩ := hs _ hp.1 y
      exact DFunLike.congr_fun eq (x,t)
    have eq : (fun j => fderiv ℝ (phasePartial (φ ∘ via e) j) q) =
        F.toLinearMap ∘ (fun j => fderiv ℝ (phasePartial φ j) (via e q)) := by
      funext j
      have hd : ContDiffAt ℝ ∞ (phasePartial φ j) (via e q) :=
        ((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hp.2.1)).fderiv_right (by simp)).clm_apply
          contDiffAt_const
      have ev : phasePartial (φ ∘ via e) j =ᶠ[𝓝 q] (phasePartial φ j) ∘ via e :=
        ((domainCone he h.1.1).1.eventually_mem hq.1).mono fun _ h' => phasePartial_pull he h.1 h' j
      exact (((hd.differentiableAt (by simp)).hasFDerivAt.comp q
        (viaDeriv he hp.1)).congr_of_eventuallyEq ev).fderiv
    rw [eq]
    exact hi.map' F.toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  intro hz
  apply hn
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨x,rfl⟩ := hs _ hp.1 y
  rw [← viaLift he h.1 hq.1,hz]
  rfl

lemma derivativeEquiv (f : OpenPartialHomeomorph X Y)
    (hf : ContDiffOn ℝ ∞ f f.source) (hi : ContDiffOn ℝ ∞ f.symm f.target)
    {x : X} (hx : x ∈ f.source) :
    Function.Bijective (fderiv ℝ f x) := by
  have h := ((hf.contDiffAt (f.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have g := ((hi.contDiffAt (f.open_target.mem_nhds (f.map_source hx))).differentiableAt
    (by simp)).hasFDerivAt
  have l : Function.LeftInverse (fderiv ℝ f.symm (f x)) (fderiv ℝ f x) :=
    fun v => DFunLike.congr_fun ((g.comp x h).unique ((hasFDerivAt_id x).congr_of_eventuallyEq
      (f.eventually_left_inverse hx))) v
  have h' : HasFDerivAt f (fderiv ℝ f x) (f.symm (f x)) := by rwa [f.left_inv hx]
  have r : Function.RightInverse (fderiv ℝ f.symm (f x)) (fderiv ℝ f x) :=
    fun v => DFunLike.congr_fun ((h'.comp (f x) g).unique
      ((hasFDerivAt_id (f x)).congr_of_eventuallyEq (f.eventually_right_inverse (f.map_source hx)))) v
  exact ⟨l.injective,r.surjective⟩

lemma liftAngular (f : OpenPartialHomeomorph X Y) (hs : f.source = V)
    (ht : ∀ q ∈ Ω, q.1 ∈ f.target) (ha : angularLocalization Ω a)
    {b : X × E N → ℂ} (hb : ∀ q, b q ≠ 0 → q.1 ∈ V ∧ a (via f q) ≠ 0) :
    angularLocalization (domain V Ω f) b := by
  obtain ⟨L,hk,hl,ha'⟩ := ha
  have reg : ContinuousOn (via (N := N) f.symm) L :=
    (f.continuousOn_symm.comp continuousOn_fst fun _ h => ht _ (hl h)).prodMk continuousOn_snd
  refine ⟨via f.symm '' L,hk.image_of_continuousOn reg,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨hs.subset (f.map_target (ht q (hl hq))),by simpa [via,f.right_inv (ht q (hl hq))] using hl hq⟩
  let d : X × E N → X × E N := fun q => (q.1,‖q.2‖⁻¹ • q.2)
  intro q hq hn
  have hd : ContinuousAt d q := continuousAt_fst.prodMk_nhds
    ((continuousAt_snd.norm.inv₀ (norm_ne_zero_iff.mpr hn)).smul continuousAt_snd)
  change d q ∈ _
  by_contra hbad
  refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [continuousAt_snd.eventually (isOpen_ne.eventually_mem hn),
    hd.eventually ((hk.image_of_continuousOn reg).isClosed.isOpen_compl.eventually_mem hbad)]
    with z hz hm
  by_contra hne
  obtain ⟨hx,ha⟩ := hb z hne
  apply hm
  refine ⟨_,ha' _ (subset_tsupport _ ha) hz,?_⟩
  simp [via,d,f.left_inv (show z.1 ∈ f.source by rwa [hs])]
end CoordinatePhase

section LinearCoordinates
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {O : Opens Y} {V : Opens X} {Ω : Set (Y × E N)}
    {φ : Y × E N → ℝ} {a : Y × E N → ℂ} {μ : ℝ}

def preOpen (O : Opens Y) (E : X ≃L[ℝ] Y) : Opens X :=
  ⟨E ⁻¹' (O : Set Y),O.isOpen.preimage E.continuous⟩

open ContDiffMapSupportedIn in
lemma linearTests (O : Opens Y) (e : X ≃L[ℝ] Y) :
    ∃ T : TestFunction O ℂ ⊤ →L[ℂ] TestFunction (preOpen O e) ℂ ⊤, ∀ v x, T v x = v (e x) := by
  let F : TestFunction O ℂ ⊤ → TestFunction (preOpen O e) ℂ ⊤ :=
    fun v => ⟨v ∘ e,v.contDiff.comp e.contDiff,
      HasCompactSupport.intro (e.toHomeomorph.isCompact_preimage.mpr v.hasCompactSupport)
        (fun x h => show v (e x) = 0 from image_eq_zero_of_notMem_tsupport h),
      (tsupport_comp_subset_preimage v e.continuous).trans (Set.preimage_mono v.tsupport_subset)⟩
  have hc (K : Compacts Y) (hk : (K : Set Y) ⊆ O) :
      Continuous (F ∘ TestFunction.ofSupportedIn hk) := by
    let L : Compacts X := ⟨e ⁻¹' (K : Set Y), e.toHomeomorph.isCompact_preimage.mpr K.isCompact⟩
    let T : ContDiffMapSupportedIn Y ℂ ⊤ K →ₗ[ℂ] ContDiffMapSupportedIn X ℂ ⊤ L :=
      { toFun := fun f => ⟨f ∘ e, f.contDiff.comp e.contDiff, fun _ hx => f.zero_on_compl hx⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have ct : Continuous T := by
      refine WithSeminorms.continuous_of_isBounded (ContDiffMapSupportedIn.withSeminorms ..) (ContDiffMapSupportedIn.withSeminorms ..)
        T (.of_real fun j => ?_)
      refine ⟨{j}, ‖e.toContinuousLinearMap‖ ^ j, fun f =>
        ((T f).seminorm_top_le_iff ℂ (mul_nonneg (by positivity) (apply_nonneg ..)) j).mpr ?_⟩
      intro x _
      change ‖iteratedFDeriv ℝ j (f ∘ e.toContinuousLinearMap) x‖ ≤ _
      rw [e.toContinuousLinearMap.iteratedFDeriv_comp_right f.contDiff x (by simp),mul_comm]
      apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Finset.sup_singleton]
      exact mul_le_mul_of_nonneg_right (ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm_top ℂ) (by positivity)
    have hs : (L : Set X) ⊆ preOpen O e := fun _ hx => hk hx
    exact (TestFunction.ofSupportedInCLM ℂ hs).continuous.comp ct
  exact ⟨TestFunction.mkCLM ℂ F (fun _ _ => rfl) (fun _ _ => rfl) hc,fun _ _ => rfl⟩

lemma linearPhase (e : X ≃L[ℝ] Y) (hs : Ω ⊆ (O : Set Y) ×ˢ Set.univ)
    (h : NondegeneratePhase Ω φ) :
    NondegeneratePhase (via e ⁻¹' Ω) (φ ∘ via e) := by
  have h1 : domain (preOpen O e) Ω e = via e ⁻¹' Ω :=
    Set.ext fun _ => ⟨fun h => h.2,fun h => ⟨(hs h).1,h⟩⟩
  rw [← h1]
  exact nondegeneratePull e.contDiff.contDiffOn (fun x _ => by
    rw [e.hasFDerivAt.fderiv]; exact e.surjective) h

lemma linearAngular (e : X ≃L[ℝ] Y) (ha : angularLocalization Ω a) :
    angularLocalization (via e ⁻¹' Ω) (a ∘ via e) := by
  obtain ⟨K,hk,hs,ht⟩ := ha
  have hc : Continuous (via (N := N) e) := (e.continuous.comp continuous_fst).prodMk continuous_snd
  have hi : Continuous (via (N := N) e.symm) :=
    (e.symm.continuous.comp continuous_fst).prodMk continuous_snd
  refine ⟨via e.symm '' K,hk.image hi,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact show via e (via e.symm q) ∈ Ω from by simpa [via] using hs hq
  intro q hq hn
  refine ⟨_,ht _ (tsupport_comp_subset_preimage a hc hq) hn,?_⟩
  simp [via]

lemma linearClassical [FiniteDimensional ℝ Y] (e : X ≃L[ℝ] Y) (ha : classicalPhaseAmplitude O μ a) :
    classicalPhaseAmplitude (preOpen O e) μ (a ∘ via e) := by
  have h := classicalPullback e.contDiff.contDiffOn
    (show Set.MapsTo e (preOpen O e) O from fun _ h => h) (contDiffOn_const (c := (1:ℂ))) ha
  rw [show weightedPull e (fun _ => 1) a = a ∘ via e from by funext q; simp [weightedPull,via]] at h
  exact h

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

omit [FiniteDimensional ℝ X] in
lemma volumeScale (e : X ≃L[ℝ] Y) :
    ∃ c : ℝ, 0 < c ∧ Measure.map e volume = ENNReal.ofReal c • volume := by
  let ν := Measure.map e volume
  have : ν.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let c := ν.addHaarScalarFactor volume
  have hc : 0 < c := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure ν volume
  refine ⟨c,by exact_mod_cast hc,?_⟩
  rw [ENNReal.ofReal_coe_nnreal]
  exact Measure.isAddLeftInvariant_eq_smul ν volume

theorem existsDistribution (hs : Ω ⊆ (O : Set Y) ×ˢ Set.univ) (hp : NondegeneratePhase Ω φ)
    (hl : angularLocalization Ω a)
    (ha : classicalPhaseAmplitude O (phaseOrder (Module.finrank ℝ Y) N μ) a) :
    ∃ K, phaseRepresentation O Ω φ μ a K := by
  let d := Module.finrank ℝ Y
  have dim : Module.finrank ℝ (E d) = Module.finrank ℝ Y := by simp [E,d]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  obtain ⟨c,hc,hmap⟩ := volumeScale e
  obtain ⟨T,hT⟩ := linearTests O e
  obtain ⟨L,hL,_⟩ := phaseWavefront.2 (U := preOpen O e) (m := μ)
    (fun x h => ⟨(hs (show via e x ∈ Ω from h)).1,trivial⟩) (linearPhase e hs hp) (linearAngular e hl)
    (dim.symm ▸ linearClassical e ha)
  refine ⟨(↑c : ℂ)⁻¹ • L.comp T,hs,hp,hl,ha,?_⟩
  intro χ hχ v
  apply ((hL.2.2.2.2 χ hχ (T v)).const_mul (↑c : ℂ)⁻¹).congr'
  filter_upwards with ε
  let G := fun y => phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a χ ε y * v y
  have eq : (∫ x, phaseCutoffKernel (if N = 0 then fun _ => 0 else φ ∘ via e)
      (a ∘ via e) χ ε x * T v x) = ∫ y, G y ∂Measure.map e volume := by
    erw [e.toHomeomorph.measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards with x
    rw [hT]
    dsimp only [G,phaseCutoffKernel]
    rw [dim]
    split <;> rfl
  rw [eq,hmap,integral_smul_measure,ENNReal.toReal_ofReal hc.le,Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne')]

end LinearCoordinates

section Volume
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {O : Opens Y} {V : Opens X} {Ω : Set (Y × E N)}
    {φ : Y × E N → ℝ} {a : Y × E N → ℂ} {μ : ℝ}

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

omit [FiniteDimensional ℝ Y] [Measure.IsAddHaarMeasure (volume : Measure Y)] in
lemma detFromVolume (B : Y ≃L[ℝ] X) {c : ℝ} (hc : 0 < c)
    (hm : Measure.map B volume = ENNReal.ofReal c • volume)
    {T : X →L[ℝ] Y} (ht : Function.Bijective T) {d : ℝ} (hd : 0 < d)
    (h : Measure.map T volume = ENNReal.ofReal d⁻¹ • volume) :
    c * |(B.toContinuousLinearMap.comp T).det| = d := by
  let L := B.toContinuousLinearMap.comp T
  have hn : L.toLinearMap.det ≠ 0 :=
    (LinearEquiv.ofBijective L.toLinearMap (B.bijective.comp ht)).isUnit_det'.ne_zero
  have e : Measure.map L.toLinearMap volume = ENNReal.ofReal (d⁻¹*c) • volume := by
    change Measure.map (B ∘ T) volume = _
    rw [← Measure.map_map B.continuous.measurable T.continuous.measurable,h,
      Measure.map_smul _ B.continuous.measurable.aemeasurable,hm,smul_smul,
      ENNReal.ofReal_mul (by positivity)]
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv] at e
  have e' := congrArg (fun μ : Measure X => μ (Metric.ball 0 1)) e
  simp only [Measure.smul_apply,smul_eq_mul] at e'
  have eq := (ENNReal.mul_left_inj (Metric.measure_ball_pos volume (0:X) one_pos).ne'
    measure_ball_lt_top.ne).mp e'
  have h' := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp eq
  change c * |L.toLinearMap.det| = d
  have p := (abs_pos.mpr hn).ne'
  field_simp at h'
  linarith

omit [FiniteDimensional ℝ Y] in
lemma chartIntegral (e : OpenPartialHomeomorph X Y)
    (he : ContDiffOn ℝ ∞ e e.source) (hi : ContDiffOn ℝ ∞ e.symm e.target)
    {D : X → ℝ} (hp : ∀ x ∈ e.source, 0 < D x)
    (hv : ∀ x ∈ e.source, Measure.map (fderiv ℝ e x) volume = ENNReal.ofReal (D x)⁻¹ • volume)
    (B : Y ≃L[ℝ] X) (F : Y → ℂ) :
    (∫ y in e.target, F y) = ∫ x in e.source, D x • F (e x) := by
  obtain ⟨c,hc,hm⟩ := volumeScale B
  let L := fun x => B.toContinuousLinearMap.comp (fderiv ℝ e x)
  have d (x) (hx : x ∈ e.source) : HasFDerivWithinAt (B ∘ e) (L x) e.source x :=
    (B.hasFDerivAt.comp x ((he.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt).hasFDerivWithinAt
  have inj : Set.InjOn (B ∘ e) e.source := fun _ hx _ hy eq => e.injOn hx hy (B.injective eq)
  have hB : MeasurableEmbedding B := B.toHomeomorph.measurableEmbedding
  have eq := hB.setIntegral_map (μ := volume) (fun x => F (B.symm x)) (B '' e.target)
  simp only [Set.preimage_image_eq _ B.injective,B.symm_apply_apply] at eq
  rw [← eq,hm,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_ofReal hc.le,
    ← e.image_source_eq_target,← Set.image_comp,
    integral_image_eq_integral_abs_det_fderiv_smul volume e.open_source.measurableSet d inj,
    ← integral_smul]
  apply setIntegral_congr_fun e.open_source.measurableSet
  intro x hx
  have h := detFromVolume B hc hm (derivativeEquiv e he hi hx) (hp x hx) (hv x hx)
  simp only [smul_smul,Function.comp_apply,L,h,B.symm_apply_apply]

end Volume

section Readings
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasureSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}


lemma leadingExists [FiniteDimensional ℝ Z] (ha : phaseRepresentation O Ω φ m a K) :
    ∃ a₀, Leading Ω m a a₀ := by
  obtain ⟨a₀,h₀⟩ := radialTop ha.2.2.2.1
  exact ⟨a₀,fun q hq => h₀ _ (ha.1 hq).1 _ (ha.2.1.1.1.2 q hq).1⟩

namespace Branch
variable (A : Branch O Ω φ)

lemma smoothBase : ContDiffOn ℝ ∞ A.e A.V := A.smooth.mono A.src.symm.subset

lemma mapsBase : Set.MapsTo A.e A.V O :=
  fun _ hx => A.tgt (A.e.map_source (A.src.symm.subset hx))

lemma baseSurj (x) (hx : x ∈ A.V) : Function.Surjective (fderiv ℝ A.e x) :=
  (derivativeEquiv A.e A.smooth A.inverse (A.src.symm.subset hx)).2

lemma critical (h : IsPhase Ω φ) {p} (hp : p ∈ A.W) : A.point p ∈ criticalSet Ω φ :=
  ((viaCritical A.smoothBase h _).mp (A.chart.2.2.1 p hp).1).2

lemma coversCritical (h : IsPhase Ω φ) (q) (hq : q ∈ criticalSet Ω φ) :
    ∃ p ∈ A.W, A.point p = q := by
  have ht := A.covers q hq.1
  let u := via A.e.symm q
  have hu : via A.e u = q := by simp [via,u,A.e.right_inv ht]
  have hc := (viaCritical A.smoothBase h u).mpr
    ⟨A.src.subset (A.e.map_target ht),hu.symm ▸ hq⟩
  obtain ⟨y,hy,eq⟩ := A.chart.2.2.2 u hc
  exact ⟨_,hy,(congrArg (via A.e) eq).trans hu⟩

include A in
lemma liftInjective (h : IsPhase Ω φ) :
    Set.InjOn (phaseLift φ) (criticalSet Ω φ) := by
  intro q hq q' hq' he
  obtain ⟨p,hp,rfl⟩ := A.coversCritical h _ hq
  obtain ⟨r,hr,rfl⟩ := A.coversCritical h _ hq'
  obtain ⟨h₁,h₂,h₃,_⟩ := A.chart.2.2.1 p hp
  obtain ⟨h₁',h₂',h₃',_⟩ := A.chart.2.2.1 r hr
  have eq : (A.Q p).1 = (A.Q r).1 := A.e.injOn (A.src.symm.subset h₁.1.1)
    (A.src.symm.subset h₁'.1.1) (congrArg Prod.fst he)
  have e : p = r := by
    apply Prod.ext (h₂.symm.trans ((congrArg Prod.fst eq).trans h₂'))
    have e' : ∀ y, inner ℝ y p.2 = inner ℝ y r.2 := by
      intro y
      rw [← h₃ y,← h₃' y]
      exact (viaLift A.smoothBase h h₁.1 (0,y)).trans (Eq.trans
        (by change (phaseLift φ (A.point p)).2 (fderiv ℝ A.e (A.Q p).1 (0,y)) =
              (phaseLift φ (A.point r)).2 (fderiv ℝ A.e (A.Q r).1 (0,y))
            rw [he,eq]) (viaLift A.smoothBase h h₁'.1 (0,y)).symm)
    exact ext_inner_left ℝ e'
  rw [e]

lemma uniquePull {L L' : Principal.Kernel A.V} (h : A.Pull K L) (h' : A.Pull K L') :
    L = L' := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w, hw, hw', ew⟩ := h v
  obtain ⟨t, ht, ht', et⟩ := h' v
  rw [ew,et]
  congr 1
  apply TestFunction.ext
  intro z
  by_cases hz : z ∈ A.e.target
  · have hx := A.src.subset (A.e.map_target hz)
    have eq := mul_right_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (A.positive _ hx)).ne')
      ((hw _ hx).trans (ht _ hx).symm)
    rwa [A.e.right_inv hz] at eq
  rw [hw' z hz,ht' z hz]

theorem unique {σ τ} (h : A.Reads K m σ) (h' : A.Reads K m τ) :
    Set.EqOn σ τ A.W := by
  obtain ⟨L,hl,hs⟩ := h
  obtain ⟨L',hl',hs'⟩ := h'
  rw [← A.uniquePull hl hl'] at hs'
  exact (intrinsic_conditional _ _ _ _ _ _ A.chart.1 hs).1 _ hs'

lemma dualTest (v : TestFunction A.V ℂ ⊤) :
    ∃ w : TestFunction O ℂ ⊤, (∀ x ∈ A.V, w (A.e x) * ↑(Real.sqrt (A.D x)) = v x) ∧
      (∀ z ∉ A.e.target, w z = 0) := by
  classical
  let g := fun x => v x / ↑(Real.sqrt (A.D x))
  let f := A.e.target.indicator (g ∘ A.e.symm)
  have hg : ContDiffOn ℝ ∞ g A.V := by
    simp only [g,div_eq_mul_inv]
    exact v.contDiff.contDiffOn.mul ((Complex.ofRealCLM.contDiff.contDiffOn.comp
      (A.regular.sqrt fun x hx => (A.positive x hx).ne') (Set.mapsTo_univ _ _)).inv
      (fun x hx => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (A.positive x hx)).ne'))
  have hs : tsupport f ⊆ A.e '' tsupport v := by
    refine closure_minimal ?_ (v.hasCompactSupport.isCompact.image_of_continuousOn
      (A.e.continuousOn.mono (v.tsupport_subset.trans A.src.symm.subset))).isClosed
    intro z hz
    change f z ≠ 0 at hz
    by_cases ht : z ∈ A.e.target
    · refine ⟨_,subset_tsupport v ?_,A.e.right_inv ht⟩
      intro he
      exact hz (by simp [f,g,ht,show v (A.e.symm z) = 0 from he])
    exact (hz (Set.indicator_of_notMem ht _)).elim
  have hsub : tsupport f ⊆ A.e.target := hs.trans (Set.image_subset_iff.mpr
    (fun _ hx => A.e.map_source (A.src.symm.subset (v.tsupport_subset hx))))
  have hf : ContDiff ℝ ∞ f := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z ∈ tsupport f
    · have hm : Set.MapsTo A.e.symm A.e.target A.V :=
        fun _ hx => A.src.subset (A.e.map_target hx)
      apply ((hg.comp A.inverse hm).contDiffAt
        (A.e.open_target.mem_nhds (hsub hz))).congr_of_eventuallyEq
      filter_upwards [A.e.open_target.eventually_mem (hsub hz)] with x hx
      exact Set.indicator_of_mem hx _
    exact (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hz)
  have hk := v.hasCompactSupport.isCompact.image_of_continuousOn
    (A.e.continuousOn.mono (v.tsupport_subset.trans A.src.symm.subset))
  refine ⟨⟨f,hf,hk.of_isClosed_subset (isClosed_tsupport _) hs,hsub.trans A.tgt⟩,?_,
    fun _ hx => Set.indicator_of_notMem hx _⟩
  intro x hx
  have ht := A.src.symm.subset hx
  change f (A.e x) * _ = _
  simp only [f, Set.indicator_of_mem (A.e.map_source ht),Function.comp_apply,
    A.e.left_inv ht,g]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (A.positive x hx)).ne')

end Branch
end Readings

namespace Branch
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}

variable [Measure.IsAddHaarMeasure (volume : Measure Z)] (A : Branch O Ω φ)

open Classical in
def weight (x : Base A.i A.k) : ℂ := (A.V : Set (Base A.i A.k)).indicator (fun t => ↑(Real.sqrt (A.D t))) x

omit [FiniteDimensional ℝ Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma weight_value {x} (hx : x ∈ A.V) : A.weight x = ↑(Real.sqrt (A.D x)) :=
  Set.indicator_of_mem hx _

lemma coordinateKernel (ha : phaseRepresentation O Ω φ m a K)
    (B : Z ≃L[ℝ] Base A.i A.k) :
    ∃ L : Principal.Kernel A.V, A.Pull K L ∧ phaseRepresentation A.V
      (domain A.V Ω A.e) (φ ∘ via A.e) m (weightedPull A.e A.weight a) L := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Base A.i A.k)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E A.i)).prod
      (volume : Measure (E A.k))))
  have dim := B.toLinearEquiv.finrank_eq
  have hg : ContDiffOn ℝ ∞ A.weight A.V :=
    (Complex.ofRealCLM.contDiff.contDiffOn.comp (A.regular.sqrt
      fun x hx => (A.positive x hx).ne') (Set.mapsTo_univ _ _)).congr
        (fun _ hx => A.weight_value hx)
  have hc := classicalPullback A.smoothBase A.mapsBase hg ha.2.2.2.1
  rw [dim] at hc
  have hl : angularLocalization (domain A.V Ω A.e) (weightedPull A.e A.weight a) := by
    apply liftAngular A.e A.src A.covers ha.2.2.1
    intro q hq
    obtain ⟨hg, hn⟩ := mul_ne_zero_iff.mp hq
    exact ⟨by
      by_contra h
      exact hg (Set.indicator_of_notMem h _),hn⟩
  obtain ⟨L,hL⟩ := existsDistribution (O := A.V) (μ := m) (Ω := domain A.V Ω A.e)
    (fun _ h => ⟨h.1,trivial⟩) (nondegeneratePull A.smoothBase A.baseSurj ha.2.1) hl hc
  refine ⟨L,?_,hL⟩
  intro v
  obtain ⟨w,hw,hz⟩ := A.dualTest v
  refine ⟨w,hw,hz,?_⟩
  obtain ⟨χ,hχ⟩ := existsCut N
  apply tendsto_nhds_unique_of_eventuallyEq (hL.2.2.2.2 χ hχ v) (ha.2.2.2.2 χ hχ w)
  filter_upwards with ε
  let G := phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a χ ε
  let F := phaseCutoffKernel (if N = 0 then fun _ => 0 else φ ∘ via A.e)
    (weightedPull A.e A.weight a) χ ε
  have val (x : Base A.i A.k) : F x = A.weight x * G (A.e x) := by
    dsimp only [F,G,phaseCutoffKernel,weightedPull]
    rw [dim,mul_left_comm (A.weight x),← integral_const_mul (A.weight x)]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    split <;> simp [via,mul_left_comm,mul_comm]
  have eq := chartIntegral A.e A.smooth A.inverse (D := A.D)
    (fun _ hx => A.positive _ (A.src.subset hx))
    (fun _ hx => A.volume_change _ (A.src.subset hx)) B (fun z => G z * w z)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => by rw [hz z h,mul_zero]),
    A.src] at eq
  change (∫ x, F x * v x) = ∫ y, G y * w y
  rw [eq,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (A.V : Set (Base A.i A.k))) (f := fun x => F x * v x)
    (fun x h => mul_eq_zero_of_right _ (v.zero_on_compl h))]
  apply setIntegral_congr_fun A.V.isOpen.measurableSet
  intro x hx
  dsimp only
  rw [val,A.weight_value hx,← hw x hx,Complex.real_smul]
  have sq : (↑(Real.sqrt (A.D x)) : ℂ)^2 = ↑(A.D x) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (A.positive x hx).le]
  linear_combination (G (A.e x) * w (A.e x)) * sq

omit [FiniteDimensional ℝ Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma formulaEmpty (hp : IsPhase Ω φ) (h : ¬ (A.V : Set (Base A.i A.k)).Nonempty) :
    A.Formula K m a₀ := by
  have hv : ∀ x, x ∉ A.V := fun x hx => h ⟨x,hx⟩
  have hw : ∀ p, p ∉ A.W := fun p hp => hv _ (A.chart.2.2.1 p hp).1.1.1
  refine ⟨A.coversCritical hp,⟨0,0,?_,0,0,?_,?_,fun _ _ => rfl⟩,fun _ _ p h => (hw p h).elim⟩
  · intro v
    refine ⟨0,fun x hx => (hv x hx).elim,fun _ _ => rfl,?_⟩
    simp
  · intro η
    refine ⟨0,⟨continuous_const,?_⟩,fun x h => (hw _ h).elim⟩
    intro u _ _
    refine ⟨0,fun z => ?_,?_⟩
    · rw [show A.χ z = 0 from A.χ.zero_on_compl (hv z),zero_mul,zero_mul]
      rfl
    · simp
  refine ⟨contDiffOn_const,fun _ => ⟨contDiffOn_const,fun p h => (hw _ h).elim⟩,?_⟩
  exact fun _ hs _ _ _ => ⟨0,le_rfl,fun _ _ _ h => (hw _ (hs h)).elim⟩

/-- In a base chart the dual test and the pulled-back amplitude contribute
one square root of the Jacobian each. -/
theorem formula (pr : Expected.principal) (ha : phaseRepresentation O Ω φ m a K)
    (ht : Leading Ω m a a₀) : A.Formula K m a₀ := by
  by_cases h : (A.V : Set (Base A.i A.k)).Nonempty
  case neg => exact A.formulaEmpty ha.2.1.1 h
  obtain ⟨x,hx⟩ := h
  let B := (LinearEquiv.ofBijective (fderiv ℝ A.e x).toLinearMap
    (derivativeEquiv A.e A.smooth A.inverse (A.src.symm.subset hx))).symm.toContinuousLinearEquiv
  obtain ⟨L,hl,hr⟩ := A.coordinateKernel ha B
  obtain ⟨b₀,hb,hs⟩ := pr hr _ _ _ A.chart
  have recd : A.Reads K m (fun p => Conversion.transition (φ ∘ via A.e)
      (A.Q p) (b₀ (A.Q p))) := ⟨L,hl,hs⟩
  refine ⟨A.coversCritical ha.2.1.1,⟨_,recd⟩,?_⟩
  intro σ hσ p hp
  have hq := (A.chart.2.2.1 p hp).1.1
  have hdim : Module.finrank ℝ Z = A.i + A.k :=
    B.toLinearEquiv.finrank_eq.trans (by rw [Module.finrank_prod]; simp [E])
  have ht' := ht (A.point p) hq.2
  rw [hdim] at ht'
  have val : b₀ (A.Q p) = ↑(Real.sqrt (A.D (A.Q p).1)) * a₀ (A.point p) := by
    apply tendsto_nhds_unique_of_eventuallyEq (hb (A.Q p) hq)
      (ht'.const_mul (↑(Real.sqrt (A.D (A.Q p).1)) : ℂ))
    filter_upwards with r
    simp only [weightedPull,A.weight_value hq.1,point,Complex.real_smul,mul_left_comm]
  exact (A.unique hσ recd hp).trans
    (congrArg (Conversion.transition (φ ∘ via A.e) (A.Q p)) val)

end Branch

section Localization
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {a b : Z × E N → ℂ} {m : ℝ}

def unitPoint (q : Z × E N) := (q.1,‖q.2‖⁻¹ • q.2)

omit [NormedAddCommGroup Z] [NormedSpace ℝ Z] in
lemma unitScale {r : ℝ} (hr : 0 < r) (q : Z × E N) :
    unitPoint (q.1,r • q.2) = unitPoint q := by
  simp [unitPoint,norm_smul,Real.norm_of_nonneg hr.le,smul_smul,hr.ne']

lemma smoothUnit {q : Z × E N} (hn : q.2 ≠ 0) : ContDiffAt ℝ ∞ unitPoint q :=
  contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hn).inv
    (norm_ne_zero_iff.mpr hn)).smul contDiffAt_snd)

lemma multiplierEuclidean {d : ℕ} {U : Opens (E d)} {f g : E d × E N → ℂ}
    (hf : classicalPhaseAmplitude U m f) {M : E d × E N → ℂ} (hm : ContDiff ℝ ∞ M)
    (hg : ContDiffOn ℝ ∞ g ((U : Set (E d)) ×ˢ Set.univ))
    {T : ℝ} (he : ∀ q, T < ‖q.2‖ → g q = M (unitPoint q) * f q) :
    classicalPhaseAmplitude U m g := by
  obtain ⟨h,χ,c,hχ,hc,hr⟩ := hf
  let b := fun j q => M (unitPoint q) * c j q
  have hb (j) : ContDiffOn ℝ ∞ (b j) ((U : Set (E d)) ×ˢ {t | t ≠ 0}) :=
    (show ContDiffOn ℝ ∞ (M ∘ unitPoint) _ from fun _ hx =>
      (hm.contDiffAt.comp _ (smoothUnit hx.2)).contDiffWithinAt).mul (hc j).1
  refine ⟨Reduction.transferSymbol hg h hm he,χ,b,hχ,fun j => ⟨hb j,?_⟩,?_⟩
  · intro x hx t ht r hp
    simp [b,unitScale hp (x,t),(hc j).2 _ hx t ht r hp,mul_left_comm]
  intro n hn
  apply Reduction.transferSymbol _ (hr n hn) hm (T := T)
  · intro q hq
    rw [he q hq]
    change _ = M (unitPoint q) * _
    simp only [b,mul_sub,Finset.mul_sum,mul_left_comm (M _)]
  refine hg.sub (ContDiffOn.sum fun j _ => ?_)
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : q.2 = 0
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have hlim : Tendsto Prod.snd (𝓝 q) (𝓝 (0:E N)) := ht ▸ continuousAt_snd
    filter_upwards [hlim.eventually hχ.2.1] with z hz
    simp [hz]
  exact (hχ.1.contDiffAt.comp _ contDiffAt_snd).mul
    ((hb j).contDiffAt ((U.isOpen.prod isOpen_ne).mem_nhds ⟨hq.1,ht⟩))

variable [FiniteDimensional ℝ Z]

lemma multiplier (ha : classicalPhaseAmplitude O m a) {M : Z × E N → ℂ}
    (hm : ContDiff ℝ ∞ M) (hb : ContDiffOn ℝ ∞ b ((O : Set Z) ×ˢ Set.univ))
    {T : ℝ} (he : ∀ q, T < ‖q.2‖ → b q = M (unitPoint q) * a q) :
    classicalPhaseAmplitude O m b := by
  let d := Module.finrank ℝ Z
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show Module.finrank ℝ (E d) = Module.finrank ℝ Z by simp [E,d])
  have hd : ContDiff ℝ ∞ (via (N := N) e) :=
    (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
  have h := multiplierEuclidean (linearClassical e ha) (hm.comp hd)
    (hb.comp hd.contDiffOn (show Set.MapsTo (via e)
      ((preOpen O e : Set (E d)) ×ˢ Set.univ) _ from fun _ hx => ⟨hx.1,trivial⟩))
    (T := T) (fun q hq => he (via e q) hq)
  have eq : preOpen (preOpen O e) e.symm = O := by
    ext x
    change e (e.symm x) ∈ O ↔ _
    rw [e.apply_symm_apply]
    rfl
  have h' := linearClassical e.symm h
  rw [eq,show (b ∘ via e) ∘ via e.symm = b from by funext q; simp [via]] at h'
  exact h'

open private compactPiece waveInt wave weight from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma cutoffDifference {d : ℕ} {U : Opens (E d)} {Λ : Set (E d × E N)}
    {f : E d × E N → ℝ} {g h : E d × E N → ℂ}
    (hg : Shells.data U Λ f m g) (hh : Shells.data U Λ f m h)
    (hd : Shells.data U Λ f m (g-h)) (χ : E N → ℂ) (hc : Continuous χ)
    (hk : HasCompactSupport χ) (v : TestSpace U) :
    Shells.piece f (g-h) χ 1 v = Shells.piece f g χ 1 v - Shells.piece f h χ 1 v := by
  rw [compactPiece hg hc hk v,compactPiece hh hc hk v,compactPiece hd hc hk v,
    ← mul_sub,← integral_sub (waveInt hg hc hk v) (waveInt hh hc hk v)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  simp only [weight,Pi.sub_apply,sub_mul,mul_sub]

variable [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
  {K L : LocalKernel O}

omit [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma euclideanData {d : ℕ} (e : E d ≃L[ℝ] Z) (hn : N ≠ 0)
    (hs : Ω ⊆ (O : Set Z) ×ˢ Set.univ) (hp : NondegeneratePhase Ω φ)
    (hl : angularLocalization Ω a) (ha : classicalPhaseAmplitude O m a) :
    Shells.data (preOpen O e) (via e ⁻¹' Ω) (φ ∘ via e) m (a ∘ via e) :=
  ⟨fun q h => ⟨(hs (show via e q ∈ Ω from h)).1,trivial⟩,linearPhase e hs hp,
    linearAngular e hl,(linearClassical e ha).1,fun h => (hn h).elim⟩

lemma differenceRep (hn : N ≠ 0) (ha : phaseRepresentation O Ω φ m a K)
    (hb : phaseRepresentation O Γ φ m b L) (hs : Γ ⊆ Ω)
    (hl : angularLocalization Ω (a-b))
    (hc : classicalPhaseAmplitude O (phaseOrder (Module.finrank ℝ Z) N m) (a-b)) :
    phaseRepresentation O Ω φ m (a-b) (K-L) := by
  refine ⟨ha.1,ha.2.1,hl,hc,?_⟩
  intro χ hχ v
  let d := Module.finrank ℝ Z
  have dim : Module.finrank ℝ (E d) = Module.finrank ℝ Z := by simp [E,d]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  obtain ⟨c,hc',hm⟩ := volumeScale e
  obtain ⟨T,hT⟩ := linearTests O e
  have hlb : angularLocalization Ω b := by
    obtain ⟨J,hj,hh,ht⟩ := hb.2.2.1
    exact ⟨J,hj,hh.trans hs,ht⟩
  apply ((ha.2.2.2.2 χ hχ v).sub (hb.2.2.2.2 χ hχ v)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  let ψ := fun t => χ (ε • t)
  have hψ : Continuous ψ := hχ.1.continuous.comp (continuous_id.const_smul ε)
  have hk : HasCompactSupport ψ :=
    hχ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hp.ne')
  have eq (g : Z × E N → ℂ) :
      Shells.piece (φ ∘ via e) (g ∘ via e) ψ 1 (T v) =
      (↑c : ℂ) * (∫ x, phaseCutoffKernel φ g χ ε x * v x) := by
    have h' : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have eq' := h'.integral_map (μ := volume) (fun x => phaseCutoffKernel φ g χ ε x * v x)
    rw [hm,integral_smul_measure,ENNReal.toReal_ofReal hc'.le,Complex.real_smul] at eq'
    rw [eq',Shells.piece]
    apply integral_congr_ae
    filter_upwards with x
    simp only [phaseCutoffKernel,dim,ψ,inv_one,one_smul,hT,Function.comp_apply,via]
  have sub := cutoffDifference (euclideanData e hn ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1)
    (euclideanData e hn ha.1 ha.2.1 hlb hb.2.2.2.1)
    (euclideanData e hn ha.1 ha.2.1 hl hc) ψ hψ hk (T v)
  simp only [ite_eq_right hn]
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc'.ne')
  rw [mul_sub,← eq a,← eq b,← eq (a-b)]
  exact sub.symm

end Localization

section Localization
lemma interiorCutoff {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {V : Set X} (ho : IsOpen V) {x} (hx : x ∈ V) :
    ∃ (f : X → ℝ) (U : Set X), ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      tsupport f ⊆ V ∧ (∀ y, f y ∈ Set.Icc (0:ℝ) 1) ∧
      IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ ∀ y ∈ U, f y = 1 := by
  obtain ⟨K,hk,hxk,hkv⟩ := exists_compact_between isCompact_singleton ho
    (Set.singleton_subset_iff.mpr hx)
  obtain ⟨L,hl,hxl,hlk⟩ := exists_compact_between isCompact_singleton isOpen_interior hxk
  obtain ⟨f,hf,hm,hs,he⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    isOpen_interior hl.isClosed hlk
  have ht : tsupport f ⊆ K := closure_minimal (hs.subset.trans interior_subset) hk.isClosed
  exact ⟨f,interior L,hf,hk.of_isClosed_subset (isClosed_tsupport _) ht,ht.trans hkv,
    fun y => hm (Set.mem_range_self y),isOpen_interior,hxl rfl,
    interior_subset.trans (hlk.trans (interior_subset.trans hkv)),
    fun y hy => (he y).mp (interior_subset hy)⟩

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}

variable [Measure.IsAddHaarMeasure (volume : Measure Z)]

/-- Localization in the input phase, with a separate smooth cutoff at frequency zero. -/
theorem localizeAmplitude (ha : phaseRepresentation O Ω φ m a K) (hs : Γ ⊆ Ω)
    (hg : PhaseCone Γ) {q} (hq : q ∈ Γ) :
    ∃ b L, LocalPart O Ω Γ φ m a K q b L := by
  have hn := (hg.2 q hq).1
  have hn' : N ≠ 0 := by
    rintro rfl
    exact hn (Subsingleton.elim _ _)
  have hdir : unitPoint q ∈ Γ :=
    (hg.2 q hq).2 _ (inv_pos.mpr (norm_pos_iff.mpr hn))
  obtain ⟨f,U,hf,hk,ht,hf',ho,hu,hsub,h₁⟩ := interiorCutoff hg.1 hdir
  obtain ⟨χ,T,hχ,hkχ,_,hχ',ht',h0,_,h₀⟩ :=
    interiorCutoff isOpen_univ (Set.mem_univ (0:E N))
  obtain ⟨R,hR⟩ := hkχ.isCompact.isBounded.exists_norm_le
  have large (x : E N) (hx : R < ‖x‖) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx.not_ge (hR x h)
  let ρ := fun z : Z × E N => (1 - χ z.2) * f (unitPoint z)
  have smooth : ContDiff ℝ ∞ ρ := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    by_cases hz : z.2 = 0
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [continuousAt_snd.eventually (ht'.eventually_mem
        (show z.2 ∈ T by rwa [hz]))] with p hp
      simp [ρ,h₀ p.2 hp]
    exact (contDiffAt_const.sub (hχ.contDiffAt.comp z contDiffAt_snd)).mul
      (hf.contDiffAt.comp z (smoothUnit hz))
  let b := fun z => ρ z • a z
  have hb : ContDiffOn ℝ ∞ b ((O : Set Z) ×ˢ Set.univ) :=
    smooth.contDiffOn.smul ha.2.2.2.1.1.1
  have hfC := Complex.ofRealCLM.contDiff.comp hf
  have hc := multiplier ha.2.2.2.1 hfC hb (T := R) (by
    intro z hz
    simp [b,ρ,large _ hz])
  have hrem := multiplier ha.2.2.2.1 ((contDiff_const (c := (1:ℂ))).sub hfC)
    (ha.2.2.2.1.1.1.sub hb) (T := R) (by
      intro z hz
      simp [b,ρ,large _ hz,sub_mul])
  have hl : angularLocalization Γ b := by
    refine ⟨_,hk.isCompact,ht,?_⟩
    intro z hz hne
    change unitPoint z ∈ _
    by_contra h
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    filter_upwards [(smoothUnit hne).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)] with x hx
    simp [b,ρ,show f (unitPoint x) = 0 from hx]
  have hl' : angularLocalization Ω (a-b) := by
    obtain ⟨L,hL,hL',h⟩ := ha.2.2.1
    have sub : tsupport (a-b) ⊆ tsupport a := by
      apply closure_mono
      intro z hz
      by_contra he
      have : a z = 0 := not_not.mp he
      exact hz (by simp [b,this])
    exact ⟨_,hL,hL',fun z hz => h z (sub hz)⟩
  obtain ⟨L,hL⟩ := existsDistribution (hs.trans ha.1) (phaseRestrict ha.2.1 hs hg) hl hc
  let G := Γ ∩ unitPoint ⁻¹' U
  have hcone : PhaseCone G := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun z hz => ⟨(hg.2 _ hz.1).1,fun r hr =>
      ⟨(hg.2 _ hz.1).2 r hr,?_⟩⟩⟩
    · intro z hz
      exact inter_mem (hg.1.mem_nhds hz.1)
        ((smoothUnit (hg.2 z hz.1).1).continuousAt.preimage_mem_nhds (ho.mem_nhds hz.2))
    change unitPoint (_,_) ∈ U
    rw [unitScale hr]
    exact hz.2
  refine ⟨b,L,hs,hq,hL,differenceRep hn' ha hL hs hl' hrem,ρ,smooth,?_,
    G,Set.inter_subset_left,hcone,⟨hq,hu⟩,max R 0 + 1,by positivity,?_⟩
  · intro x
    have h₁ := hχ' x.2
    have h₂ := hf' (unitPoint x)
    exact ⟨⟨mul_nonneg (sub_nonneg.mpr h₁.2) h₂.1,
      (mul_le_of_le_one_left h₂.1 (sub_le_self _ h₁.1)).trans h₂.2⟩,rfl⟩
  intro x hx hr
  simp [ρ,h₁ _ hx.2,large x.2 (by linarith [le_max_left R 0])]

omit [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)] in
lemma LocalPart.top {b L q} (h : LocalPart O Ω Γ φ m a K q b L) (ht : Leading Ω m a a₀)
    {b₀} (hb : Leading Γ m b b₀) : b₀ q = a₀ q := by
  obtain ⟨hs,hq,hrep,_,ρ,_,he,G,_,hg,hq',R,_,hr⟩ := h
  have hn := norm_pos_iff.mpr (hrep.2.1.1.1.2 _ hq).1
  apply tendsto_nhds_unique_of_eventuallyEq (hb q hq) (ht q (hs hq))
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (R / ‖q.2‖)] with r hpos hR
  rw [(he _).2,hr _ (by
      exact (hg.2 q hq').2 r hpos)
      (by rw [norm_smul,Real.norm_of_nonneg hpos.le]; exact ((div_lt_iff₀ hn).mp hR).le),one_smul]

end Localization

namespace Adapted
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

open private baseEq scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry

def covector (n : ℕ) : (E n →L[ℝ] ℝ) →L[ℝ] E n :=
  (InnerProductSpace.toDual ℝ (E n)).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma covector_pair (u : E N →L[ℝ] ℝ) (v : E N) :
    inner ℝ v (covector N u) = u v := by
  rw [real_inner_comm]
  exact InnerProductSpace.toDual_symm_apply

lemma covector_inj (n : ℕ) : Function.Injective (covector n) :=
  (InnerProductSpace.toDual ℝ (E n)).symm.injective

def secondBlock (i k N : ℕ) : E k →L[ℝ] Space i k N :=
  (ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)

def freqBlock (i k N : ℕ) : E N →L[ℝ] Space i k N := ContinuousLinearMap.inr ℝ _ _

def readY (i k N : ℕ) : (Space i k N →L[ℝ] ℝ) →L[ℝ] E k :=
  (covector k).comp ((secondBlock i k N).precomp ℝ)

def readTheta (i k N : ℕ) : (Space i k N →L[ℝ] ℝ) →L[ℝ] E N :=
  (covector N).comp ((freqBlock i k N).precomp ℝ)

/-- Ambient coordinates, including the transverse defining variables. -/
def full (φ : Space i k N → ℝ) (x : Space i k N) : Space i k N :=
  ((x.1.1,readY i k N (fderiv ℝ φ x)),readTheta i k N (fderiv ℝ φ x))

lemma smoothFull (h : ContDiffAt ℝ ∞ φ q) : ContDiffAt ℝ ∞ (full φ) q := by
  have hd := h.fderiv_right (m := ∞) (by simp)
  exact (contDiffAt_fst.fst.prodMk ((readY i k N).contDiff.contDiffAt.comp q hd)).prodMk
    ((readTheta i k N).contDiff.contDiffAt.comp q hd)

lemma readCovector (h : IsPhase Ω φ) (hq : q ∈ Ω) (y : E k) :
    (phaseLift φ q).2 (0,y) = inner ℝ y (full φ q).1.2 := by
  rw [baseEq h hq]
  exact (covector_pair ((fderiv ℝ φ q).comp (secondBlock i k N)) y).symm

lemma readCritical : q ∈ criticalSet Ω φ ↔ q ∈ Ω ∧ (full φ q).2 = 0 := by
  have h (j : Fin N) : (full φ q).2 j = phasePartial φ j q := by
    have e := covector_pair ((fderiv ℝ φ q).comp (freqBlock i k N)) (EuclideanSpace.single j 1)
    rw [EuclideanSpace.inner_single_left] at e
    simp at e
    exact e
  exact and_congr_right fun _ => ⟨fun hc => by ext j; exact (h j).trans (hc j),
    fun he j => by rw [← h,he]; rfl⟩

def zoom (q : Space i k N) (r : ℝ) : Space i k N := (q.1,r • q.2)

lemma scaleFull (h : IsPhase Ω φ) (hq : q ∈ Ω) {r : ℝ} (hr : 0 < r) :
    (full φ (zoom q r)).1 = dilate (full φ q).1 r := by
  refine Prod.ext rfl ?_
  apply ext_inner_left ℝ
  intro y
  change inner ℝ y (full φ (zoom q r)).1.2 = inner ℝ y (r • (full φ q).1.2)
  unfold zoom
  rw [real_inner_smul_right,← readCovector h ((h.1.2 _ hq).2 r hr),← readCovector h hq,
    baseEq h hq,baseEq h ((h.1.2 _ hq).2 r hr)]
  simpa only [smul_zero] using! scaleDiff h hq hr ((0,y),0)

lemma scaleCritical (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    {r : ℝ} (hr : 0 < r) : zoom q r ∈ criticalSet Ω φ :=
  ((phaseGeometry h).2.2.2 q hq).2.2.2.1 r hr |>.1

lemma fullDet (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    (hi : Function.Injective (fderiv ℝ (full φ) q)) : (jac φ q).det ≠ 0 := by
  have hd := (((h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hq.1)).fderiv_right
    (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  let T := (ContinuousLinearMap.fst ℝ (E i) (E k)).comp
    (ContinuousLinearMap.fst ℝ (Base i k) (E N))
  have df := (T.hasFDerivAt (x := q) |>.prodMk
    ((readY i k N).hasFDerivAt.comp q hd)).prodMk
      ((readTheta i k N).hasFDerivAt.comp q hd)
  rw [(Conversion.conversion h _ hq).1]
  intro he
  obtain ⟨v,hv,hm⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  let u := ∑ j, v j • axis (m := i) j
  have eq (j : Idx k N) : AN15.hess φ q u (axis j) = 0 := by
    have e := congrFun hm j
    simp only [Matrix.mulVec,dotProduct,H,Pi.zero_apply] at e
    simpa only [u,map_sum,sum_apply,map_smul,smul_apply,smul_eq_mul,
      mul_comm] using e
  have hy : (AN15.hess φ q u).comp (secondBlock i k N) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin k) ℝ).sum_repr y,map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, EuclideanSpace.basisFun_apply]; exact smul_eq_zero_of_right _ (eq (.inl j))
  have ht : (AN15.hess φ q u).comp (freqBlock i k N) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr y,map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, EuclideanSpace.basisFun_apply]; exact smul_eq_zero_of_right _ (eq (.inr j))
  have hu : T u = 0 := by
    simp [u,T,Fintype.sum_sum_type,axis,Prod.fst_sum]
  have hz : u = 0 := by
    apply hi
    rw [map_zero]
    have d : fderiv ℝ (full φ) q = _ := df.fderiv
    rw [d]
    change ((T u,covector k ((AN15.hess φ q u).comp (secondBlock i k N))),
      covector N ((AN15.hess φ q u).comp (freqBlock i k N))) = 0
    rw [hu,hy,ht,map_zero,map_zero]
    rfl
  apply hv
  funext j
  cases j with
  | inl j =>
    have e := congrArg (fun z : Space i k N => z.1.2 j) hz
    simpa [u,Fintype.sum_sum_type,axis,Prod.fst_sum,Prod.snd_sum,Pi.single_apply] using e
  | inr j =>
    have e := congrArg (fun z : Space i k N => z.2 j) hz
    simpa [u,Fintype.sum_sum_type,axis,Prod.snd_sum,Pi.single_apply] using e

end Adapted

namespace Adapted
open private chooseProjection from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.MixedCoordinates
open private baseEq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
open Module
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {i k N : ℕ} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ} {q : Z × E N}

/-- Project a cotangent vector to the retained base variables and
the momentum dual to the other variables. -/
def proj (e : Base i k ≃L[ℝ] Z) : Mixed.Cot Z →L[ℝ] Base i k :=
  ((ContinuousLinearMap.fst ℝ (E i) (E k)).comp (e.symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.fst ℝ Z (Z →L[ℝ] ℝ)))).prod
    ((covector k).comp (((e.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ (E i) (E k))).precomp ℝ).comp
        (ContinuousLinearMap.snd ℝ Z (Z →L[ℝ] ℝ))))

theorem splitPlane {T : Submodule ℝ (Mixed.Cot Z)}
    (iso : ∀ v ∈ T, ∀ w ∈ T, v.2 w.1 - w.2 v.1 = 0) :
    ∃ (i k : ℕ) (e : Base i k ≃L[ℝ] Z), ∀ v ∈ T, proj e v = 0 → v = 0 := by
  obtain ⟨I,J,A,_,h,_,hz,hi⟩ := chooseProjection iso
  obtain ⟨a⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show finrank ℝ (E (finrank ℝ I)) = finrank ℝ I by simp [E])
  obtain ⟨b⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (show finrank ℝ (E (finrank ℝ J)) = finrank ℝ J by simp [E])
  let e := (a.prodCongr b).trans (Submodule.prodEquivOfIsCompl I J h).toContinuousLinearEquiv
  have ey (y) : e (0,y) = (b y : Z) := by
    change (a 0 : Z) + (b y : Z) = _
    simp
  refine ⟨_,_,e,fun v hv he => hi v hv ?_⟩
  refine Prod.ext ?_ (ContinuousLinearMap.ext fun j => ?_)
  · have h1 : (e.symm v.1).1 = 0 := congrArg Prod.fst he
    change A v.1 = 0
    have eq : e (0,(e.symm v.1).2) = v.1 := by
      rw [← h1,Prod.mk.eta,e.apply_symm_apply]
    rw [← eq,ey,hz]
  · have h2 : v.2.comp (e.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) = 0 := by
      apply covector_inj (finrank ℝ J)
      rw [map_zero]
      exact congrArg Prod.snd he
    obtain ⟨y,rfl⟩ := b.surjective j
    change v.2 (b y) = 0
    rw [← ey]
    exact DFunLike.congr_fun h2 y

def thetaDual (φ : Z × E N → ℝ) (p : Z × E N) :=
  (fderiv ℝ φ p).comp (ContinuousLinearMap.inr ℝ Z (E N))

omit [FiniteDimensional ℝ Z] in
lemma coordinatesVia (h : IsPhase Ω φ) (e : Base i k ≃L[ℝ] Z)
    {p : Space i k N} (hp : via e p ∈ Ω) :
    full (φ ∘ via e) p =
      (proj e (phaseLift φ (via e p)),covector N (thetaDual φ (via e p))) := by
  let T := e.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  have hd := ((h.2.1.contDiffAt (h.1.1.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have eq : fderiv ℝ (φ ∘ via e) p = (fderiv ℝ φ (via e p)).comp T.toContinuousLinearMap :=
    (hd.comp p T.hasFDerivAt).fderiv
  unfold full
  rw [eq,show phaseLift φ (via e p) = ((via e p).1,
      (fderiv ℝ φ (via e p)).comp (ContinuousLinearMap.inl ℝ Z (E N))) from
        Prod.ext rfl (baseEq h hp)]
  refine Prod.ext (Prod.ext ?_ rfl) ?_
  · change p.1.1 = (e.symm (e p.1)).1
    rw [e.symm_apply_apply]
  change covector N (((fderiv ℝ φ (via e p)).comp T.toContinuousLinearMap).comp
    (freqBlock i k N)) = covector N (thetaDual φ (via e p))
  congr 1
  apply ContinuousLinearMap.ext
  intro t
  change fderiv ℝ φ (via e p) (e 0,t) = fderiv ℝ φ (via e p) (0,t)
  rw [map_zero]

/-- The full projection has an invertible differential in an adapted splitting.
The tangent plane is taken on the given sheet of the immersion. -/
theorem chooseSplit (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ) :
    ∃ (i k : ℕ) (e : Base i k ≃L[ℝ] Z),
      Function.Injective (fderiv ℝ (full (φ ∘ via e)) (via e.symm q)) := by
  obtain ⟨hs,_,hl,hg⟩ := phaseGeometry h
  obtain ⟨_,_,_,_,hi,hi'⟩ := hg q hq
  let B := (ContinuousLinearMap.coeLM ℝ).comp (fderiv ℝ (thetaDual φ) q).toLinearMap
  let L := fderiv ℝ (phaseLift φ) q
  let T := (LinearMap.ker B).map L.toLinearMap
  have iso : ∀ v ∈ T, ∀ w ∈ T, v.2 w.1 - w.2 v.1 = 0 := by
    rintro _ ⟨v,hv,rfl⟩ _ ⟨w,hw,rfl⟩
    exact sub_eq_zero.mpr ((hi' v hv).2 w hw)
  obtain ⟨i,k,e,he⟩ := splitPlane iso
  let P := e.prodCongr (ContinuousLinearEquiv.refl ℝ (E N))
  let p := via e.symm q
  have ep : via e p = q := by simp [p,via]
  have ep' : P p = q := ep
  have dL := ((hl.contDiffAt (h.1.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  have dG : HasFDerivAt (thetaDual φ) (fderiv ℝ (thetaDual φ) q) q :=
    ((hs.contDiffAt (h.1.1.1.mem_nhds hq.1)).differentiableAt (by simp)).hasFDerivAt
  let D := ((proj e).comp L).prod ((covector N).comp (fderiv ℝ (thetaDual φ) q))
  let F := fun x => (proj e (phaseLift φ x),covector N (thetaDual φ x))
  have hd : HasFDerivAt F D (P p) := by
    rw [ep']
    exact ((proj e).hasFDerivAt.comp q dL).prodMk ((covector N).hasFDerivAt.comp q dG)
  have ev : full (φ ∘ via e) =ᶠ[𝓝 p] F ∘ P := by
    filter_upwards [P.continuous.continuousAt.eventually (h.1.1.1.eventually_mem
      (show P p ∈ Ω from ep'.symm ▸ hq.1))] with x hx
    exact coordinatesVia h.1 e hx
  refine ⟨i,k,e,?_⟩
  rw [((hd.comp p P.hasFDerivAt).congr_of_eventuallyEq ev).fderiv]
  suffices hinj : Function.Injective D from hinj.comp P.injective
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  have hB : u ∈ LinearMap.ker B := by
    have hv : fderiv ℝ (thetaDual φ) q u = 0 := by
      apply covector_inj N
      rw [map_zero]
      exact congrArg Prod.snd hu
    change (ContinuousLinearMap.coeLM ℝ) (fderiv ℝ (thetaDual φ) q u) = 0
    rw [hv,map_zero]
  have hl' := he (L u) ⟨u,hB,rfl⟩ (congrArg Prod.fst hu)
  exact hi hB (Submodule.zero_mem _) (hl'.trans (map_zero L).symm)

end Adapted

namespace Adapted
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

lemma etaNe (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    {U} (ho : IsOpen U) (hu : q ∈ U) (hi : Set.InjOn (full φ) U) :
    (full φ q).1.2 ≠ 0 := by
  intro hz
  have hc : Continuous (zoom q) := continuous_const.prodMk (continuous_id.smul continuous_const)
  have ev : ∀ᶠ r in 𝓝[>] (1:ℝ), zoom q r ∈ U :=
    (hc.continuousAt.eventually (ho.eventually_mem (show zoom q 1 ∈ U by
      simpa [zoom]))).filter_mono nhdsWithin_le_nhds
  obtain ⟨r,hr,hr'⟩ := (ev.and self_mem_nhdsWithin).exists
  have hp : 1 < r := hr'
  have hs := zero_lt_one.trans hp
  have eq : full φ (zoom q r) = full φ q := by
    refine Prod.ext ((scaleFull h.1 hq.1 hs).trans ?_) ?_
    · exact Prod.ext rfl (show r • (full φ q).1.2 = (full φ q).1.2 by rw [hz,smul_zero])
    exact (readCritical.mp (scaleCritical h hq hs)).2.trans (readCritical.mp hq).2.symm
  have he : r • q.2 = q.2 := congrArg Prod.snd (hi hr hu eq)
  exact hp.ne' (smul_left_injective ℝ (h.1.1.2 q hq.1).1 (he.trans (one_smul ℝ q.2).symm))

/-- Local inversion of (x, φ_y, φ_θ) before making the chart conic. -/
lemma localInverse (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    (hi : Function.Injective (fderiv ℝ (full φ) q)) (hx : q.1 ∈ V) :
    (full φ q).1.2 ≠ 0 ∧ ∃ (χ : TestFunction V ℂ ⊤) (g : Base i k → Space i k N)
      (U : Set (Space i k N)) (W : Set (Base i k)), IsOpen U ∧ q ∈ U ∧
      IsOpen W ∧ (full φ q).1 ∈ W ∧
      (∀ p ∈ W, ContDiffAt ℝ ∞ g p ∧ g p ∈ criticalSet Ω φ ∧ g p ∈ U ∧
        (full φ (g p)).1 = p ∧ (jac φ (g p)).det ≠ 0 ∧ ∀ᶠ z in 𝓝 (g p).1, χ z = 1) ∧
      (∀ z ∈ U, z ∈ criticalSet Ω φ → g (full φ z).1 = z) := by
  have hs := smoothFull (h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hq.1))
  let D := (fderiv ℝ (full φ) q).toLinearMap
  have hinj : Function.Injective D := hi
  let L := (LinearEquiv.ofBijective D ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (full φ) L.toContinuousLinearMap q :=
    (hs.differentiableAt (by simp)).hasFDerivAt
  let e := hs.toOpenPartialHomeomorph (full φ) hd (by simp)
  have he : q ∈ e.source := hs.mem_toOpenPartialHomeomorph_source hd _
  obtain ⟨f,B,hf,hk,hfV,_,ho,hb,_,h1⟩ := interiorCutoff V.isOpen hx
  let χ : TestFunction V ℂ ⊤ := ⟨Complex.ofRealCLM ∘ f,Complex.ofRealCLM.contDiff.comp hf,
    hk.comp_left (map_zero _),(tsupport_comp_subset (map_zero _) f).trans hfV⟩
  let g := fun p : Base i k => e.symm (p,0)
  have ht : ((full φ q).1,0) = full φ q := by
    exact Prod.ext rfl (readCritical.mp hq).2.symm
  have ht' : ((full φ q).1,0) ∈ e.target := ht.symm ▸ (show full φ q ∈ e.target from e.map_source he)
  have hg : Tendsto g (𝓝 (full φ q).1) (𝓝 q) := by
    have ha := ((e.symm.continuousAt ht').comp (f := fun p : Base i k => (p,(0:E N)))
      (continuousAt_id.prodMk_nhds continuousAt_const)).tendsto
    simpa only [Function.comp_apply,ht, show e.symm (full φ q) = q from e.left_inv he] using! ha
  have inv : ∀ᶠ x in 𝓝 q, (fderiv ℝ (full φ) x).IsInvertible :=
    (hs.fderiv_right (m := 1) (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem
        (show (fderiv ℝ (full φ) q).IsInvertible from ⟨L,rfl⟩))
  have ev : ∀ᶠ p in 𝓝 (full φ q).1, (p,(0:E N)) ∈ e.target :=
    ((continuousAt_id.prodMk_nhds continuousAt_const :
      ContinuousAt (fun p : Base i k => (p,(0:E N))) (full φ q).1)).eventually
      (e.open_target.eventually_mem ht')
  obtain ⟨W,hW,hwo,hw⟩ := mem_nhds_iff.mp (ev.and (hg.eventually
    (inv.and ((h.1.1.1.eventually_mem hq.1).and (continuousAt_fst.eventually
      (ho.eventually_mem hb))))))
  refine ⟨etaNe h hq e.open_source he e.injOn,χ,g,e.source,W,e.open_source,he,hwo,hw,?_,?_⟩
  · intro p hp
    obtain ⟨htp,⟨l,el⟩,hu,hb'⟩ := hW hp
    have eq : full φ (g p) = (p,0) := e.right_inv htp
    have hc := readCritical.mpr (show g p ∈ Ω ∧ (full φ (g p)).2 = 0 from
      ⟨hu,congrArg Prod.snd eq⟩)
    have hdg := smoothFull (h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hu))
    have dl : HasFDerivAt (full φ) l.toContinuousLinearMap (g p) := by
      rw [el]
      exact (hdg.differentiableAt (by simp)).hasFDerivAt
    refine ⟨(e.contDiffAt_symm htp dl hdg).comp p (f := fun p => (p,0))
      (contDiffAt_id.prodMk contDiffAt_const), hc,e.map_target htp,congrArg Prod.fst eq,
      fullDet h hc (by rw [← el]; exact l.injective),?_⟩
    filter_upwards [ho.eventually_mem hb'] with z hz
    exact (congrArg Complex.ofReal (h1 _ hz)).trans Complex.ofReal_one
  intro z hz hc
  change e.symm ((full φ z).1,0) = z
  rw [← (readCritical.mp hc).2,Prod.mk.eta]
  exact e.left_inv hz

end Adapted

namespace Adapted
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}


def ratio (R : ℝ) (p : Base i k) := R / ‖p.2‖

lemma ratioSmooth (R : ℝ) {p : Base i k} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (ratio R) p :=
  contDiffAt_const.div (contDiffAt_snd.norm ℝ hp) (norm_ne_zero_iff.mpr hp)

lemma ratioScale (R : ℝ) (p : Base i k) {r : ℝ} (hr : 0 < r) :
    ratio R (dilate p r) * r = ratio R p := by
  simp only [dilate,ratio,norm_smul,Real.norm_of_nonneg hr.le,div_mul_eq_div_div]
  field_simp

lemma normScale (R : ℝ) (p : Base i k) {r : ℝ} (hr : 0 < r) :
    dilate (dilate p r) (ratio R (dilate p r)) = dilate p (ratio R p) :=
  Prod.ext rfl ((smul_smul _ _ _).trans (congrArg (· • p.2) (ratioScale R p hr)))

theorem conicChart (h : NondegeneratePhase Ω φ) (hq : q ∈ criticalSet Ω φ)
    (hi : Function.Injective (fderiv ℝ (full φ) q)) (hx : q.1 ∈ V) :
    ∃ Δ ⊆ Ω, PhaseCone Δ ∧ q ∈ Δ ∧ ∃ χ : TestFunction V ℂ ⊤, ∃ W Q, Chart Δ φ χ W Q := by
  obtain ⟨hn,χ,g,U,M,hu,hqu,hm,hqm,hg,hinv⟩ := localInverse h hq hi hx
  let R := ‖(full φ q).1.2‖
  have hr : 0 < R := norm_pos_iff.mpr hn
  let n := fun p : Base i k => dilate p (ratio R p)
  let W := {p : Base i k | p.2 ≠ 0 ∧ n p ∈ M}
  have pos (p) (hp : p ∈ W) : 0 < ratio R p := div_pos hr (norm_pos_iff.mpr hp.1)
  have sm (p : Base i k) (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ n p :=
    contDiffAt_fst.prodMk ((ratioSmooth R hp).smul contDiffAt_snd)
  have hw : PhaseCone W := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun p hp => ⟨hp.1,?_⟩⟩
    · intro p hp
      exact (continuousAt_snd.eventually (eventually_ne_nhds hp.1)).and
        ((sm p hp.1).continuousAt.eventually (hm.eventually_mem hp.2))
    intro r hpos
    refine ⟨smul_ne_zero hpos.ne' hp.1,?_⟩
    change dilate (dilate p r) (ratio R (dilate p r)) ∈ M
    rw [normScale R p hpos]
    exact hp.2
  let m := fun x => (full φ x).1
  let Δ := {x | x ∈ Ω ∧ m x ∈ W ∧ zoom x (ratio R (m x)) ∈ U}
  have hd : PhaseCone Δ := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_, fun x hx => ⟨(h.1.1.2 _ hx.1).1,?_⟩⟩
    · intro x hx
      have cm : ContinuousAt m x :=
        (smoothFull (h.1.2.1.contDiffAt (h.1.1.1.mem_nhds hx.1))).continuousAt.fst
      have cz : ContinuousAt (fun z => zoom z (ratio R (m z))) x :=
        continuousAt_fst.prodMk_nhds
          (((ratioSmooth R hx.2.1.1).continuousAt.comp cm).smul continuousAt_snd)
      exact (h.1.1.1.eventually_mem hx.1).and
        ((cm.eventually (hw.1.eventually_mem hx.2.1)).and (cz.eventually (hu.eventually_mem hx.2.2)))
    intro r hpos
    have e : m (zoom x r) = dilate (m x) r := scaleFull h.1 hx.1 hpos
    refine ⟨(h.1.1.2 _ hx.1).2 r hpos,?_,?_⟩
    · change m (zoom x r) ∈ W
      rw [e]
      exact (hw.2 _ hx.2.1).2 r hpos
    change zoom (zoom x r) (ratio R (m (zoom x r))) ∈ U
    rw [e]
    simp only [zoom,smul_smul,ratioScale R _ hpos]
    exact hx.2.2
  have heq : ratio R (m q) = 1 := div_self hr.ne'
  have hq' : q ∈ Δ :=
    ⟨hq.1,⟨hn,show n (m q) ∈ M by simpa [n,heq,dilate] using! hqm⟩,
      by simpa only [heq,zoom,one_smul,Prod.mk.eta] using hqu⟩
  let Q := fun p => zoom (g (n p)) (ratio R p)⁻¹
  refine ⟨Δ,fun _ hx => hx.1,hd,hq',χ,W,Q,hw,?_,?_,?_⟩
  · intro p hp
    have d := (hg _ hp.2).1.comp p (sm p hp.1)
    exact (d.fst.prodMk (((ratioSmooth R hp.1).inv (pos _ hp).ne').smul
      d.snd)).contDiffWithinAt
  · intro p hp
    obtain ⟨_,hc,hs,eq,hj,hχ⟩ := hg _ hp.2
    have hp' := inv_pos.mpr (pos _ hp)
    have hQ : Q p ∈ criticalSet Ω φ := scaleCritical h hc hp'
    have hproj : (full φ (Q p)).1 = p := by
      refine (scaleFull h.1 hc.1 hp').trans ?_
      rw [eq]
      simp [n,dilate,inv_smul_smul₀ (pos _ hp).ne']
    have hm' : m (Q p) = p := hproj
    have hD : Q p ∈ Δ := by
      refine ⟨hQ.1,hm'.symm ▸ hp,?_⟩
      rw [hm']
      simpa [Q,zoom,smul_inv_smul₀ (pos _ hp).ne'] using hs
    refine ⟨⟨hD,hQ.2⟩,show (full φ (Q p)).1.1 = p.1 from congrArg Prod.fst hproj,fun y => ?_,?_,hχ⟩
    · rw [readCovector h.1 hQ.1,hproj]
    have hd' := (((Conversion.conversion h _ hc).2.2 _ hp').2.2 hj).1
    change 0 < Real.sqrt (density φ (Q p)) at hd'
    simpa [density] using hd'
  intro z hz
  let p := m z
  have hp : p ∈ W := hz.1.2.1
  have hc : z ∈ criticalSet Ω φ := ⟨hz.1.1,hz.2⟩
  have eq : g (n p) = zoom z (ratio R p) := by
    have hh := hinv _ hz.1.2.2 (scaleCritical h hc (pos p hp))
    rw [scaleFull h.1 hc.1 (pos p hp)] at hh
    exact hh
  refine ⟨p.2,hp,?_⟩
  change Q p = z
  simp [Q,eq,zoom,inv_smul_smul₀ (pos p hp).ne']

end Adapted

section NewBranch
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}


variable [Measure.IsAddHaarMeasure (volume : Measure Z)]

theorem branchAround (hu : Ω ⊆ (O : Set Z) ×ˢ Set.univ)
    (h : NondegeneratePhase Ω φ) {q} (hq : q ∈ criticalSet Ω φ) :
    ∃ Γ ⊆ Ω, PhaseCone Γ ∧ q ∈ Γ ∧ Nonempty (Branch O Γ φ) := by
  obtain ⟨i,k,e,hi⟩ := Adapted.chooseSplit h hq
  let V := preOpen O e
  let p := via e.symm q
  have he : via e p = q := by simp [p,via]
  have hd : domain V Ω e = via e ⁻¹' Ω :=
    Set.ext fun _ => ⟨fun h => h.2,fun h => ⟨(hu h).1,h⟩⟩
  have hp : p ∈ criticalSet (via e ⁻¹' Ω) (φ ∘ via e) := by
    rw [← hd,viaCritical e.contDiff.contDiffOn h.1]
    exact ⟨(hu (show via e p ∈ Ω from he.symm ▸ hq.1)).1,he.symm ▸ hq⟩
  obtain ⟨Δ,hs,hg,hp',χ,W,Q,hc⟩ := Adapted.conicChart (V := V)
    (linearPhase e hu h) hp hi (hu hp.1).1
  let Γ := via e.symm ⁻¹' Δ
  have sub : Γ ⊆ Ω := by
    intro z hz
    simpa [via] using (show via e (via e.symm z) ∈ Ω from hs hz)
  have cone : PhaseCone Γ :=
    ⟨hg.1.preimage ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd),
      fun _ hz => ⟨(hg.2 _ hz).1,fun r hr => (hg.2 _ hz).2 r hr⟩⟩
  let f := e.toHomeomorph.toOpenPartialHomeomorph.restrOpen (V : Set (Base i k)) V.isOpen
  have src : f.source = V := Set.univ_inter _
  have tgt : f.target = O := by
    rw [← f.image_source_eq_target,src]
    exact Set.image_preimage_eq _ e.surjective
  have : Measure.IsAddHaarMeasure (volume : Measure (Base i k)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E i)).prod (volume : Measure (E k))))
  obtain ⟨c,hc',hm⟩ := volumeScale e
  refine ⟨Γ,sub,cone,hp',⟨⟨i,k,V,f,src,tgt.subset,
    fun z hz => tgt.symm.subset (hu (sub hz)).1,e.contDiff.contDiffOn,e.symm.contDiff.contDiffOn,
    fun _ => c⁻¹,contDiffOn_const,fun _ _ => inv_pos.mpr hc',?_,χ,W,Q,?_⟩⟩⟩
  · intro x _
    change Measure.map (fderiv ℝ e x) volume = ENNReal.ofReal (c⁻¹)⁻¹ • volume
    rw [e.hasFDerivAt.fderiv,inv_inv]
    exact hm
  change Chart (domain V Γ e) (φ ∘ via e) χ W Q
  have eq : domain V Γ e = Δ := by
    ext z
    have el : via e.symm (via e z) = z := by simp [via]
    change z.1 ∈ V ∧ via e.symm (via e z) ∈ Δ ↔ _
    rw [el]
    exact ⟨And.right, fun hz => ⟨(hu (hs hz)).1,hz⟩⟩
  rwa [eq]

theorem localizeAt (ha : phaseRepresentation O Ω φ m a K)
    {P : Set (Z × E N)} (hs : P ⊆ Ω) (hc : PhaseCone P) {q}
    (hq : q ∈ criticalSet P φ) :
    ∃ Γ ⊆ P, ∃ b L, LocalPart O Ω Γ φ m a K q b L ∧ Nonempty (Branch O Γ φ) := by
  obtain ⟨Γ,hg,hΓ,hq',A⟩ := branchAround (hs.trans ha.1) (phaseRestrict ha.2.1 hs hc) hq
  obtain ⟨b,L,hL⟩ := localizeAmplitude ha (hg.trans hs) hΓ hq'
  exact ⟨Γ,hg,b,L,hL,A⟩

theorem localPrincipal_conditional
    (reduce : SliceExpected.chartReduction) (smooth : SliceExpected.nearSmooth)
    (stationary : Expected.stationaryContribution) (tail : TailsExpected.tails) :
    Expected.localPrincipal := by
  have pr : Expected.principal := principal_conditional reduce smooth stationary tail
  intro Z _ _ _ _ _ _ N O Ω φ m a K ha
  obtain ⟨a₀,ht⟩ := leadingExists ha
  refine ⟨a₀,ht,fun A => A.formula pr ha ht,?_⟩
  intro q hq P hs hc hp
  obtain ⟨Γ,hg,b,L,hL,⟨A⟩⟩ := localizeAt ha hs hc (show q ∈ criticalSet P φ from ⟨hp,hq.2⟩)
  obtain ⟨b₀,hb⟩ := leadingExists hL.2.2.1
  exact ⟨Γ,hg,b,L,hL,A,b₀,hb,hL.top ht hb,A.formula pr hL.2.2.1 hb⟩

end NewBranch

/-! ## Detecting one sheet by a partial Fourier transform

We compare two representations by localizing both to one mixed chart. Their
difference can also be written using the complementary amplitudes. The two
descriptions exclude wavefront directions over the same mixed ray. -/

namespace Detection
open JointAnalysis.AN11 (wavefrontSet IsOpenCone RapidDecayOn)
open private piece rays from MathGenome.Internal.MeasureFunctionalBanachDistributions.JointAnalysis.AN11.D03_02
variable {d : ℕ} {U : Opens (E d)}

lemma waveSub (A B : DistributionSpace U) :
    wavefrontSet (A - B) ⊆ wavefrontSet A ∪ wavefrontSet B := by
  rintro ⟨x,ξ⟩ ⟨hx,hξ,hs⟩
  by_contra! h
  have ha : (x,ξ) ∉ wavefrontSet A := fun ha => h (Or.inl ha)
  have hb : (x,ξ) ∉ wavefrontSet B := fun hb => h (Or.inr hb)
  simp only [wavefrontSet,Set.mem_ofPred_eq] at ha hb
  have ha := Classical.byContradiction (fun h => ha ⟨hx,hξ,h⟩)
  have hb := Classical.byContradiction (fun h => hb ⟨hx,hξ,h⟩)
  obtain ⟨a,ha,V,hv,hV,ra⟩ := ha
  obtain ⟨b,hb,W,hw,hW,rb⟩ := hb
  obtain ⟨P,hP,hpo,hxp⟩ := mem_nhds_iff.mp ((U.isOpen.eventually_mem hx).and (ha.and hb))
  obtain ⟨f,S,hf,hk,ht,_,ho,hxS,_,hf'⟩ := interiorCutoff hpo hxp
  have hsub := (tsupport_comp_subset (map_zero Complex.ofRealCLM) f).trans ht
  let χ : TestSpace U := ⟨Complex.ofRealCLM ∘ f,Complex.ofRealCLM.contDiff.comp hf,
    hk.comp_left (map_zero _),fun _ h => (hP (hsub h)).1⟩
  let u := fun z : E d => ‖z‖⁻¹ • z
  have hn := norm_pos_iff.mpr hξ
  have hu : u ξ ∈ V ∩ W := ⟨hv.2.2 _ hV _ (inv_pos.mpr hn),hw.2.2 _ hW _ (inv_pos.mpr hn)⟩
  obtain ⟨r,hr,hsub'⟩ := Metric.mem_nhds_iff.mp ((hv.1.inter hw.1).mem_nhds hu)
  let D := {z : E d | z ≠ 0 ∧ u z ∈ Metric.ball (u ξ) (r/2)}
  let M := Metric.closedBall (u ξ) (r/2) ∩ Metric.sphere 0 1
  have hm : IsClosed M := Metric.isClosed_closedBall.inter Metric.isClosed_sphere
  have hm' : M ⊆ V ∩ W := Set.inter_subset_left.trans
    ((Metric.closedBall_subset_ball (by linarith : r/2 < r)).trans hsub')
  have hD : IsOpenCone D := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun h => h.1 rfl,?_⟩
    · intro z hz
      have hc : ContinuousAt u z :=
        (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hz.1)).smul continuousAt_id
      exact (eventually_ne_nhds hz.1).and (hc.eventually (Metric.isOpen_ball.eventually_mem hz.2))
    intro z hz t ht
    refine ⟨smul_ne_zero ht.ne' hz.1,?_⟩
    rw [show u (t • z) = u z by simp [u,norm_smul,Real.norm_of_nonneg ht.le,smul_smul,ht.ne']]
    exact hz.2
  have rA := piece A a χ (fun _ h => (hP (hsub h)).2.1) hv ra hm Set.inter_subset_right
    (hm'.trans Set.inter_subset_left)
  have rB := piece B b χ (fun _ h => (hP (hsub h)).2.2) hw rb hm Set.inter_subset_right
    (hm'.trans Set.inter_subset_right)
  apply hs
  refine ⟨χ,?_,D,hD,⟨hξ,Metric.mem_ball_self (by positivity)⟩,?_⟩
  · filter_upwards [ho.eventually_mem hxS] with z hz
    exact (congrArg Complex.ofReal (hf' _ hz)).trans Complex.ofReal_one
  intro n
  obtain ⟨C,hC⟩ := rA n
  obtain ⟨E,hE⟩ := rB n
  refine ⟨C+E,fun ζ hζ => ?_⟩
  have hp := norm_pos_iff.mpr hζ.1
  have hM : ζ ∈ rays M :=
    ⟨u ζ,⟨Metric.ball_subset_closedBall hζ.2,by simp [u,norm_smul,hp.ne']⟩,
      ‖ζ‖,hp,(smul_inv_smul₀ hp.ne' ζ).symm⟩
  rw [add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hC ζ hM) (hE ζ hM))

open private partialSmooth asPartial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma essentialGone {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {N : ℕ} {g : Z × E N → ℂ} {G : Set (Z × E N)}
    (h : PhaseCone G) {R : ℝ} (hz : ∀ z ∈ G, R ≤ ‖z.2‖ → g z = 0)
    {q} (hq : q ∈ G) (hc : ContDiffOn ℝ ∞ g G) [FiniteDimensional ℝ Z] :
    q ∉ phaseEssentialSupport g := by
  intro hh
  have hn : unitPoint q ∈ G := (h.2 q hq).2 _ (inv_pos.mpr (norm_pos_iff.mpr (h.2 q hq).1))
  obtain ⟨K,hk,hq',hs⟩ := exists_compact_between isCompact_singleton h.1
    (Set.singleton_subset_iff.mpr hn)
  let V := {z : Z × E N | z.2 ≠ 0 ∧ unitPoint z ∈ interior K}
  have hv : PhaseCone V := by
    refine ⟨isOpen_iff_mem_nhds.mpr ?_,fun z h => ⟨h.1,?_⟩⟩
    · intro z h
      exact (continuousAt_snd.eventually (eventually_ne_nhds h.1)).and
        ((smoothUnit h.1).continuousAt.eventually (isOpen_interior.eventually_mem h.2))
    intro r hr
    exact ⟨smul_ne_zero hr.ne' h.1,by rw [unitScale hr]; exact h.2⟩
  have sub : V ⊆ G := by
    intro z hz
    have hn := norm_pos_iff.mpr hz.1
    simpa [unitPoint,smul_inv_smul₀ hn.ne'] using
      (h.2 _ (hs (interior_subset hz.2))).2 _ hn
  apply hh.2
  refine ⟨V,hv,⟨(h.2 q hq).1,hq' rfl⟩,?_⟩
  intro m v w
  let L := (fun p : (Z × E N) × ℝ => (p.1.1,p.2 • p.1.2)) '' (K ×ˢ Set.Icc 1 R)
  have hl : IsCompact L := (hk.prod isCompact_Icc).image (by fun_prop)
  have hL : L ⊆ G := by
    rintro _ ⟨⟨z,r⟩,⟨hz,hr⟩,rfl⟩
    exact (h.2 _ (hs hz)).2 _ (zero_lt_one.trans_le hr.1)
  let l := v.map (fun x => (x,(0:E N))) ++ w.map (fun t => ((0:Z),t))
  let s := m - (w.length:ℝ)
  have hp (z : Z × E N) : 0 < rho z.2 := by unfold rho; positivity
  have cr : Continuous (fun z : Z × E N => rho z.2 ^ s) :=
    (show Continuous (fun z : Z × E N => rho z.2) by unfold rho; fun_prop).rpow_const
      (fun x => Or.inl (hp x).ne')
  obtain ⟨C,hC⟩ := hl.exists_bound_of_continuousOn
    ((((partialSmooth h.1 hc l).continuousOn.norm).div cr.continuousOn (fun z _ =>
      (Real.rpow_pos_of_pos (hp z) s).ne')).mono hL)
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro z hz'
  change ‖partials l g z‖ ≤ max C 0 * rho z.2 ^ s
  by_cases hr : R < ‖z.2‖
  · have eq : g =ᶠ[𝓝 z] (fun _ => (0:ℂ)) := by
      filter_upwards [h.1.eventually_mem (sub hz'.1),
        continuousAt_snd.norm.eventually (lt_mem_nhds hr)] with p h₁ h₂
      exact hz _ h₁ h₂.le
    have e := asPartial h.1 hc l.get (sub hz'.1)
    dsimp only at e
    rw [List.ofFn_get,(eq.iteratedFDeriv ℝ l.length).eq_of_nhds] at e
    simp [← e,
      mul_nonneg (le_max_right C 0) (Real.rpow_nonneg (hp z).le s)]
  have hzL : z ∈ L := ⟨(unitPoint z,‖z.2‖),⟨interior_subset hz'.1.2,hz'.2,not_lt.mp hr⟩,by
    simp [unitPoint,smul_inv_smul₀ (norm_ne_zero_iff.mpr hz'.1.1)]⟩
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (hp z) s)]
  exact (le_abs_self _).trans ((hC z hzL).trans (le_max_left _ _))
end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

section
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {N : ℕ} {O : Opens Y} {Ω : Set (Y × E N)}
    {φ : Y × E N → ℝ} {a : Y × E N → ℂ} {μ : ℝ}

lemma linearCrit (e : X ≃L[ℝ] Y) (hs : Ω ⊆ (O : Set Y) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (q : X × E N) :
    q ∈ criticalSet (via e ⁻¹' Ω) (φ ∘ via e) ↔ via e q ∈ criticalSet Ω φ := by
  have eq : domain (preOpen O e) Ω e = via e ⁻¹' Ω :=
    Set.ext fun _ => ⟨fun h => h.2,fun h => ⟨(hs h).1,h⟩⟩
  rw [← eq,viaCritical e.contDiff.contDiffOn h]
  exact ⟨And.right,fun h => ⟨(hs h.1).1,h⟩⟩

lemma linearLift (e : X ≃L[ℝ] Y) (h : IsPhase Ω φ) {q : X × E N}
    (hq : via e q ∈ Ω) (v : X) :
    (phaseLift (φ ∘ via e) q).2 v = (phaseLift φ (via e q)).2 (e v) := by
  rw [viaLift (V := ⊤) e.contDiff.contDiffOn h ⟨trivial,hq⟩,e.hasFDerivAt.fderiv]
  rfl

lemma linearInjective (e : X ≃L[ℝ] Y) (hs : Ω ⊆ (O : Set Y) ×ˢ Set.univ)
    (h : IsPhase Ω φ) (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ)) :
    Set.InjOn (phaseLift (φ ∘ via e)) (criticalSet (via e ⁻¹' Ω) (φ ∘ via e)) := by
  intro u hu v hv he
  have hu' := (linearCrit e hs h u).mp hu
  have hv' := (linearCrit e hs h v).mp hv
  have h1 : u.1 = v.1 := by exact (congrArg Prod.fst he : (phaseLift _ u).1 = (phaseLift _ v).1)
  have h2 : via e u = via e v := by
    apply hi hu' hv'
    refine Prod.ext (congrArg e h1) ?_
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [← linearLift e h hu'.1,← linearLift e h hv'.1,he]
  exact Prod.ext h1 (show (via e u).2 = (via e v).2 from congrArg Prod.snd h2)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
  [MeasureSpace X] [BorelSpace X] [Measure.IsAddHaarMeasure (volume : Measure X)]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

omit [FiniteDimensional ℝ X] in
theorem reindex (O : Opens Y) (e : X ≃L[ℝ] Y) :
    ∃ (T : TestFunction (preOpen O e) ℂ ⊤ →L[ℂ] TestFunction O ℂ ⊤) (c : ℝ),
      (∀ v y, T v y = v (e.symm y)) ∧ 0 < c ∧ Measure.map e volume = ENNReal.ofReal c • volume := by
  obtain ⟨c,hc,hm⟩ := volumeScale e
  have h : preOpen (preOpen O e) e.symm = O := by
    ext y
    change e (e.symm y) ∈ O ↔ _
    rw [e.apply_symm_apply]
    rfl
  have test := linearTests (preOpen O e) e.symm
  rw [h] at test
  obtain ⟨T,hT⟩ := test
  exact ⟨T,c,hT,hc,hm⟩

omit [Measure.IsAddHaarMeasure (volume : Measure X)]
  [Measure.IsAddHaarMeasure (volume : Measure Y)] in
lemma changeRep {e : X ≃L[ℝ] Y}
    {T : TestFunction (preOpen O e) ℂ ⊤ →L[ℂ] TestFunction O ℂ ⊤}
    {c : ℝ} (hT : ∀ v y, T v y = v (e.symm y)) (hc : 0 < c)
    (hm : Measure.map e volume = ENNReal.ofReal c • volume)
    {K : LocalKernel O} (ha : phaseRepresentation O Ω φ μ a K) :
    phaseRepresentation (preOpen O e) (via e ⁻¹' Ω) (φ ∘ via e) μ (a ∘ via e)
      ((c:ℂ) • K.comp T) := by
  have dim := e.toLinearEquiv.finrank_eq
  refine ⟨fun _ h => ⟨(ha.1 h).1,trivial⟩,linearPhase e ha.1 ha.2.1,
    linearAngular e ha.2.2.1,?_,?_⟩
  · rw [dim]
    exact linearClassical e ha.2.2.2.1
  intro χ hχ v
  apply ((ha.2.2.2.2 χ hχ (T v)).const_mul (↑c : ℂ)).congr'
  filter_upwards with ε
  let G := fun y => phaseCutoffKernel (if N = 0 then fun _ => 0 else φ) a χ ε y * T v y
  have eq : (∫ x, phaseCutoffKernel (if N = 0 then fun _ => 0 else φ ∘ via e)
      (a ∘ via e) χ ε x * v x) = ∫ y, G y ∂Measure.map e volume := by
    erw [e.toHomeomorph.measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [G,phaseCutoffKernel]
    rw [dim,hT,show e.symm (e.toHomeomorph x) = x from e.symm_apply_apply x]
    split <;> rfl
  rw [eq,hm,integral_smul_measure,ENNReal.toReal_ofReal hc.le,Complex.real_smul]

end

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}

variable {d : ℕ} {D : E d ≃L[ℝ] Z}
  {T : TestFunction (preOpen O D) ℂ ⊤ →L[ℂ] TestFunction O ℂ ⊤}
  {c : ℝ}

lemma waveLift (hT : ∀ v y, T v y = v (D.symm y)) (hc : 0 < c)
    (hm : Measure.map D volume = ENNReal.ofReal c • volume)
    (ha : phaseRepresentation O Ω φ m a K) {z ξ : E d}
    (hw : (z,ξ) ∈ wavefrontSet ((c:ℂ) • K.comp T)) :
    ∃ q ∈ criticalSet Ω φ, q.1 = D z ∧
      (∀ y, (phaseLift φ q).2 y = inner ℝ (D.symm y) ξ) ∧
      (z,q.2) ∈ phaseEssentialSupport (a ∘ via D) := by
  have h := changeRep hT hc hm ha
  obtain ⟨L,_,hu,hw'⟩ := phaseWavefront.2 (m := m) h.1 h.2.1 h.2.2.1 h.2.2.2.1
  rw [hu _ h] at hw
  obtain ⟨p,⟨hp,he⟩,hz,hl⟩ := hw' hw
  change p.1 = z at hz
  subst z
  refine ⟨via D p,(linearCrit D ha.1 ha.2.1.1 p).mp hp,rfl,?_,he⟩
  intro y
  have hy := hl (D.symm y)
  rwa [linearLift D ha.2.1.1 hp.1,D.apply_symm_apply] at hy

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

/-- Include the limiting horizontal directions so the set on the unit sphere is closed. -/
def directions (D : E d ≃L[ℝ] Base i k) (η : E k) : Set (E d) :=
  Metric.sphere 0 1 ∩ {ξ | ∃ t : ℝ, 0 ≤ t ∧
    ∀ y, inner ℝ (D.symm (0,y)) ξ = t * inner ℝ y η}

lemma directionsClosed {η : E k} (hη : η ≠ 0) : IsClosed (directions D η) := by
  apply Metric.isClosed_sphere.inter
  let t := fun ξ => inner ℝ (D.symm (0,η)) ξ / inner ℝ η η
  have ht : Continuous t := by unfold t; fun_prop
  have ht' : {ξ | ∃ r : ℝ, 0 ≤ r ∧ ∀ y, inner ℝ (D.symm (0,y)) ξ = r * inner ℝ y η} =
      {ξ | 0 ≤ t ξ} ∩ ⋂ y, {ξ | inner ℝ (D.symm (0,y)) ξ = t ξ * inner ℝ y η} := by
    ext ξ
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    refine ⟨?_,fun h => ⟨t ξ,h⟩⟩
    rintro ⟨r,hr,he⟩
    have eq : t ξ = r := by
      unfold t
      rw [he,mul_div_cancel_right₀ _ (real_inner_self_pos.mpr hη).ne']
    simp only [eq,hr,he,and_self,implies_true]
  rw [ht']
  exact (isClosed_le continuous_const ht).inter
    (isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop))

lemma chartFiber (h : NondegeneratePhase Δ φ) (ch : Chart Δ φ χ W Q)
    {p} (hp : p ∈ W) {z ξ} (hx : (D z).1 = p.1) (hξ : ξ ∈ directions D p.2)
    {s} (hs : s ∈ criticalSet Δ φ) (hz : s.1 = D z)
    (hy : ∀ y, (phaseLift φ s).2 y = inner ℝ (D.symm y) ξ) :
    ∃ t : ℝ, 0 < t ∧ s = Adapted.zoom (Q p) t := by
  have fullEq (r : Base i k) (hr : r ∈ W) : (Adapted.full φ (Q r)).1 = r := by
    obtain ⟨hr',he,hu,_⟩ := ch.2.2.1 r hr
    refine Prod.ext he (ext_inner_left ℝ fun y => ?_)
    exact (Adapted.readCovector h.1 hr'.1 y).symm.trans (hu y)
  obtain ⟨_,t,ht,he⟩ := hξ
  obtain ⟨y,hr,hq⟩ := ch.2.2.2 _ hs
  have ey : y = t • p.2 := by
    apply ext_inner_left ℝ
    intro w
    have hh := (ch.2.2.1 _ hr).2.2.1 w
    rw [hq,hy,he] at hh
    rw [real_inner_smul_right]
    exact hh.symm
  have ht' : 0 < t := ht.lt_of_ne (by
    rintro rfl
    exact (ch.1.2 _ hr).1 (ey.trans (zero_smul ..)))
  have hq' := (ch.2.2.1 _ hp).1
  obtain ⟨v,hv,ev⟩ := ch.2.2.2 _ (Adapted.scaleCritical h hq' ht')
  have hh := fullEq _ hv
  rw [ev,Adapted.scaleFull h.1 hq'.1 ht',fullEq p hp] at hh
  refine ⟨t,ht',hq.symm.trans ((congrArg Q ?_).trans ev)⟩
  exact (show (s.1.1,y) = dilate p t by rw [hz,hx,ey]; rfl).trans hh

lemma noResidual (hT : ∀ v y, T v y = v (D.symm y)) (hc : 0 < c)
    (hm : Measure.map D volume = ENNReal.ofReal c • volume)
    (hl : LocalPart V Ω Δ φ m a K q u L)
    (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ))
    {z ξ} {s} (hs : s ∈ criticalSet Δ φ) (hz : s.1 = D z)
    (hy : ∀ y, (phaseLift φ s).2 y = inner ℝ (D.symm y) ξ)
    (hr : ∃ t : ℝ, 0 < t ∧ s = Adapted.zoom q t) :
    (z,ξ) ∉ wavefrontSet ((c:ℂ) • (K-L).comp T) := by
  intro hw
  have ha := hl.2.2.2.1
  obtain ⟨w,hw',hwz,hwξ,he⟩ := waveLift hT hc hm ha hw
  have eq : w = s := hi hw' ⟨hl.1 hs.1,hs.2⟩
    (Prod.ext (hwz.trans hz.symm) (ContinuousLinearMap.ext fun y =>
      (hwξ y).trans (hy y).symm))
  subst w
  obtain ⟨ρ,_,hb,G,hg,hG,hq,R,_,hf⟩ := hl.2.2.2.2
  have hs' : s ∈ G := by
    obtain ⟨t,ht,rfl⟩ := hr
    exact (hG.2 _ hq).2 t ht
  have heq : via D (z,s.2) = s := Prod.ext hz.symm rfl
  have hcon : PhaseCone (via D ⁻¹' G) :=
    ⟨hG.1.preimage ((D.continuous.comp continuous_fst).prodMk continuous_snd),
      fun _ h => ⟨(hG.2 _ h).1,fun r h' => (hG.2 _ h).2 r h'⟩⟩
  refine essentialGone hcon (R := R) ?_ (show via D (z,s.2) ∈ G by rwa [heq]) ?_ he
  · intro x hx hr
    change a (via D x) - u (via D x) = 0
    rw [(hb _).2,hf _ hx hr,one_smul,sub_self]
  exact (linearClassical D ha.2.2.2.1).1.1.mono fun _ hx =>
    ⟨(ha.1 (hl.1 (hg hx))).1,trivial⟩

/-- A wavefront point would have a preimage on the local sheet and a second
preimage on a discarded part of the same phase. Injectivity rules this out. -/
theorem noWave (hT : ∀ v y, T v y = v (D.symm y)) (hc : 0 < c)
    (hm : Measure.map D volume = ENNReal.ofReal c • volume)
    (hl : LocalPart V Ω Δ φ m a K q u L)
    (hr : LocalPart V Γ Δ φ l b K q v M)
    (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ))
    (hj : Set.InjOn (phaseLift φ) (criticalSet Γ φ))
    (ch : Chart Δ φ χ W Q) {p} (hp : p ∈ W) (he : Q p = q)
    {z ξ} (hx : (D z).1 = p.1) (hξ : ξ ∈ directions D p.2) :
    (z,ξ) ∉ wavefrontSet ((c:ℂ) • (L-M).comp T) := by
  subst q
  intro hw
  have eq (L M : Kernel V) : (c:ℂ) • (L-M).comp T =
      (c:ℂ) • L.comp T - (c:ℂ) • M.comp T := by
    ext w
    simp [smul_sub]
  have hw' : (z,ξ) ∈ wavefrontSet ((c:ℂ) • (K-M).comp T - (c:ℂ) • (K-L).comp T) := by
    rw [← eq,sub_sub_sub_cancel_left]
    exact hw
  rw [eq] at hw
  have ex : ∃ s ∈ criticalSet Δ φ, s.1 = D z ∧
      ∀ y, (phaseLift φ s).2 y = inner ℝ (D.symm y) ξ := by
    rcases waveSub _ _ hw with h|h
    · obtain ⟨s,hs,hz,hy,_⟩ := waveLift hT hc hm hl.2.2.1 h
      exact ⟨s,hs,hz,hy⟩
    · obtain ⟨s,hs,hz,hy,_⟩ := waveLift hT hc hm hr.2.2.1 h
      exact ⟨s,hs,hz,hy⟩
  obtain ⟨s,hs,hz,hy⟩ := ex
  have ht := chartFiber hl.2.2.1.2.1 ch hp hx hξ hs hz hy
  exact (waveSub _ _ hw').elim (noResidual hT hc hm hr hj hs hz hy ht)
    (noResidual hT hc hm hl hi hs hz hy ht)

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

def frequency (D : E d ≃L[ℝ] Base i k) (ζ : E i) (η : E k) (r : ℝ) : E d :=
  Adapted.covector d (((innerSL ℝ ζ).comp (ContinuousLinearMap.fst ℝ (E i) (E k)) +
    (r / (2 * π)) • (innerSL ℝ η).comp (ContinuousLinearMap.snd ℝ (E i) (E k))).comp
      D.toContinuousLinearMap)

lemma pairFreq (D : E d ≃L[ℝ] Base i k) (ζ : E i) (η : E k) (r : ℝ) (y : Base i k) :
    inner ℝ (D.symm y) (frequency D ζ η r) =
      inner ℝ y.1 ζ + (r / (2*π)) * inner ℝ y.2 η := by
  rw [frequency,Adapted.covector_pair]
  change inner ℝ ζ (D (D.symm y)).1 + (r / (2*π)) * inner ℝ η (D (D.symm y)).2 = _
  rw [D.apply_symm_apply,real_inner_comm ζ,real_inner_comm η]

lemma freqDirection (D : E d ≃L[ℝ] Base i k) (ζ : E i) {η : E k} (hη : η ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ directions D η, ∃ t : ℝ, 0 < t ∧ frequency D ζ η r = t • v := by
  let ξ := frequency D ζ η r
  have hn : ξ ≠ 0 := by
    intro e
    have h := pairFreq D ζ η r (0,η)
    change ξ = 0 at e
    change inner ℝ (D.symm (0,η)) ξ = _ at h
    rw [e,inner_zero_right] at h
    simp only [inner_zero_left,zero_add] at h
    exact ((mul_pos (show 0 < r / (2*π) by positivity) (real_inner_self_pos.mpr hη)).ne h)
  have hp := norm_pos_iff.mpr hn
  refine ⟨‖ξ‖⁻¹ • ξ,⟨by simp [norm_smul,hp.ne'],‖ξ‖⁻¹ * (r / (2*π)),by positivity,
    fun y => ?_⟩,‖ξ‖,hp,(smul_inv_smul₀ hp.ne' ξ).symm⟩
  rw [real_inner_smul_right,pairFreq]
  simp only [inner_zero_left,zero_add,mul_assoc]

/-- One cutoff in the first base variables works simultaneously for the
whole closed family of frequency directions. -/
theorem baseCut (D : E d ≃L[ℝ] Base i k) (M : DistributionSpace (preOpen V D))
    (χ : TestFunction V ℂ ⊤) {p : Base i k} (hη : p.2 ≠ 0)
    (hw : ∀ z ξ, (D z).1 = p.1 → ξ ∈ directions D p.2 → (z,ξ) ∉ wavefrontSet M) :
    ∃ (f : E i → ℝ) (w : TestFunction (preOpen V D) ℂ ⊤), ContDiff ℝ ∞ f ∧
      HasCompactSupport f ∧ f p.1 = 1 ∧ (∀ z, w z = χ (D z) * ↑(f (D z).1)) ∧
      ∀ n : ℕ, ∃ C : ℝ, ∀ ζ r, 0 < r →
        ‖JointAnalysis.AN11.Expected.localizedFourierValue M w (frequency D ζ p.2 r)‖ ≤ C * ((1 + ‖frequency D ζ p.2 r‖)^n)⁻¹ := by
  let H := D ⁻¹' tsupport χ
  let S := directions D p.2
  have hk : IsCompact H := D.toHomeomorph.isCompact_preimage.mpr χ.hasCompactSupport
  have hu : H ⊆ preOpen V D := Set.preimage_mono χ.tsupport_subset
  have hs : IsCompact S := (isCompact_sphere (0:E d) 1).of_isClosed_subset
    (directionsClosed hη) Set.inter_subset_left
  obtain ⟨A,ha,he⟩ := isClosed_induced_iff.mp (JointAnalysis.AN11.wavefrontSet_isClosed M)
  have eq (z ξ) (hz : z ∈ H) (hξ : ξ ∈ S) : (z,ξ) ∈ A ↔ (z,ξ) ∈ wavefrontSet M := by
    have hn : ξ ≠ 0 := by
      have h := hξ.1
      intro e
      simp [e] at h
    exact Set.ext_iff.mp he ⟨(z,ξ),hu hz,hn⟩
  let B := (fun w => (D w.1).1) '' ((H ×ˢ S) ∩ A)
  have hb : IsCompact B := ((hk.prod hs).inter_right ha).image
    ((D.continuous.comp continuous_fst).fst)
  have hp : p.1 ∈ Bᶜ := by
    rintro ⟨⟨z,ξ⟩,⟨⟨hz,hξ⟩,h⟩,hx⟩
    exact hw z ξ hx hξ ((eq z ξ hz hξ).mp h)
  obtain ⟨f,U,hf,hk',ht,_,_,hp',_,h1⟩ := interiorCutoff hb.isClosed.isOpen_compl hp
  let g := fun x => χ (D x) * (f (D x).1 : ℂ)
  have hg : tsupport g ⊆ H := tsupport_mul_subset_left.trans
    (tsupport_comp_subset_preimage χ D.continuous)
  let w : TestFunction (preOpen V D) ℂ ⊤ :=
    ⟨g,(χ.contDiff.comp D.contDiff).mul
      (Complex.ofRealCLM.contDiff.comp (hf.comp D.contDiff.fst)),
      hk.of_isClosed_subset (isClosed_tsupport g) hg,hg.trans hu⟩
  have hd : Disjoint (tsupport w ×ˢ S) (wavefrontSet M) := by
    apply Set.disjoint_left.mpr
    rintro ⟨z,ξ⟩ ⟨hz,hξ⟩ hw'
    have hsub : tsupport w ⊆ (fun z => (D z).1) ⁻¹' tsupport f :=
      tsupport_mul_subset_right.trans
        ((tsupport_comp_subset (map_zero Complex.ofRealCLM) _).trans
        (tsupport_comp_subset_preimage f D.continuous.fst))
    exact ht (hsub hz) ⟨(z,ξ),⟨⟨hg hz,hξ⟩,(eq z ξ (hg hz) hξ).mpr hw'⟩,rfl⟩
  have decay := JointAnalysis.AN11.wavefrontCutoffDecay M (tsupport w) S
    w.hasCompactSupport w.tsupport_subset (directionsClosed hη)
    Set.inter_subset_left hd w (Set.Subset.refl _)
  refine ⟨f,w,hf,hk',h1 _ hp',fun _ => rfl,fun n => ?_⟩
  obtain ⟨C,hC⟩ := decay n
  exact ⟨C,fun ζ r hr => hC _ (freqDirection D ζ hη hr)⟩

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

open FourierTransform
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

lemma integrateProduct {g F : E i → ℂ} (hg : Continuous g) (hk : HasCompactSupport g)
    (hF : Continuous F) : Integrable (fun x => g x * F x) :=
  (hg.mul hF).integrable_of_hasCompactSupport hk.mul_right

lemma complexTest {η : E k} {F : E i → ℂ} (hf : Transform L χ η F)
    {g : E i → ℂ} (hg : ContDiff ℝ ∞ g) (hk : HasCompactSupport g)
    {w : TestFunction V ℂ ⊤}
    (hw : ∀ y, w y = χ y * Complex.exp (-Complex.I * (inner ℝ y.2 η : ℂ)) * g y.1) :
    L w = ∫ x, g x * F x := by
  let a := Complex.reCLM ∘ g
  let b := Complex.imCLM ∘ g
  have ha : ContDiff ℝ ∞ a := Complex.reCLM.contDiff.comp hg
  have hb : ContDiff ℝ ∞ b := Complex.imCLM.contDiff.comp hg
  have ha' : HasCompactSupport a := hk.comp_left (map_zero Complex.reCLM)
  have hb' : HasCompactSupport b := hk.comp_left (map_zero Complex.imCLM)
  obtain ⟨u,hu,he⟩ := hf.2 a ha ha'
  obtain ⟨v,hv,hd⟩ := hf.2 b hb hb'
  have eq (x) : (a x : ℂ) + ↑(b x) * Complex.I = g x := Complex.re_add_im _
  have ew : w = u + Complex.I • v := by
    apply TestFunction.ext
    intro y
    change w y = u y + Complex.I * v y
    rw [hw,hu,hv,← eq]
    ring
  have hi : Integrable (fun x => a x • F x) :=
    (ha.continuous.smul hf.1).integrable_of_hasCompactSupport ha'.smul_right
  have hj : Integrable (fun x => b x • F x) :=
    (hb.continuous.smul hf.1).integrable_of_hasCompactSupport hb'.smul_right
  rw [ew,map_add,map_smul,he,hd,smul_eq_mul,← integral_const_mul,
    ← integral_add hi (hj.const_mul _)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Complex.real_smul,Complex.real_smul,← eq x]
  ring

open private probe probe_eq from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.C05_02
lemma calcPartial (hT : ∀ v y, T v y = v (D.symm y))
    {f : E i → ℝ} (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    {w : TestFunction (preOpen V D) ℂ ⊤} (hw : ∀ z, w z = χ (D z) * ↑(f (D z).1))
    {r : ℝ} {η : E k} {F G : E i → ℂ}
    (hF : Transform L χ (r • η) F) (hG : Transform M χ (r • η) G)
    (ζ : E i) (c : ℝ) :
    JointAnalysis.AN11.Expected.localizedFourierValue ((c:ℂ) • (L-M).comp T) w
      (frequency D ζ η r) = (c:ℂ) * 𝓕 (fun x => (f x : ℂ) * (F x - G x)) ζ := by
  let R := fun x => Complex.exp ((↑(-2 * π * inner ℝ x ζ) : ℂ) * Complex.I)
  have hR : ContDiff ℝ ∞ R := by
    change ContDiff ℝ ∞ fun x => Complex.exp (Complex.ofRealCLM (-2 * π * inner ℝ x ζ) * Complex.I)
    exact ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (contDiff_id.inner ℝ contDiff_const))).mul contDiff_const).cexp
  let g := fun x => R x * ↑(f x)
  have hg : ContDiff ℝ ∞ g := hR.mul (Complex.ofRealCLM.contDiff.comp hf)
  have hg' : HasCompactSupport g := (hk.comp_left (map_zero Complex.ofRealCLM)).mul_left
  let ξ := frequency D ζ η r
  let v := T (probe w ξ)
  have hv (y) : v y = χ y * Complex.exp (-Complex.I * (inner ℝ y.2 (r • η) : ℂ)) * g y.1 := by
    dsimp only [v,g,R,ξ]
    rw [hT,probe_eq,hw,D.apply_symm_apply,dot,real_inner_smul_right,pairFreq,real_inner_smul_right]
    have eq : -Complex.I * (↑((2 * π) *
        (inner ℝ y.1 ζ + r / (2*π) * inner ℝ y.2 η)) : ℂ) =
        -Complex.I * ↑(r * inner ℝ y.2 η) + ↑(-2 * π * inner ℝ y.1 ζ) * Complex.I := by
      push_cast
      field_simp
      ring
    rw [eq,Complex.exp_add]
    ring
  change (c:ℂ) * (L v - M v) = _
  rw [complexTest hF hg hg' hv,complexTest hG hg hg' hv,
    ← integral_sub (integrateProduct hg.continuous hg' hF.1)
      (integrateProduct hg.continuous hg' hG.1),Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  dsimp only [g,R,smul_eq_mul]
  ring

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

open FourierTransform
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

lemma freqBound (D : E d ≃L[ℝ] Base i k) {η : E k} (hη : η ≠ 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ ζ r, 0 < r →
      1 + ‖ζ‖ ≤ B * (1 + ‖frequency D ζ η r‖) ∧
      r ≤ B * (1 + ‖frequency D ζ η r‖) := by
  let A := ‖D.symm.toContinuousLinearMap‖
  have ha : 0 ≤ A := norm_nonneg _
  have hp := norm_pos_iff.mpr hη
  refine ⟨1 + A + 2*π*A/‖η‖, by positivity, ?_⟩
  intro ζ r hr
  let ξ := frequency D ζ η r
  have h (w : Base i k) : inner ℝ (D.symm w) ξ ≤ A * ‖w‖ * ‖ξ‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      (D.symm.toContinuousLinearMap.le_opNorm w) (norm_nonneg _))
  have hx : ‖ζ‖ ≤ A * ‖ξ‖ := by
    by_cases hz : ζ = 0
    · rw [hz,norm_zero]
      positivity
    have hh := h (ζ,0)
    rw [pairFreq,real_inner_self_eq_norm_sq,inner_zero_left,mul_zero,add_zero,
      Prod.norm_def,max_eq_left (by simp)] at hh
    exact le_of_mul_le_mul_left (by nlinarith only [hh]) (norm_pos_iff.mpr hz)
  have hy : r ≤ 2*π*A/‖η‖ * ‖ξ‖ := by
    have hh := h (0,η)
    rw [pairFreq,inner_zero_left,zero_add,real_inner_self_eq_norm_sq,
      Prod.norm_def,max_eq_right (by simp)] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*π)] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    exact le_of_mul_le_mul_right (by nlinarith only [hh]) hp
  constructor
  · change 1 + ‖ζ‖ ≤ _ * (1 + ‖ξ‖)
    linarith [show 0 ≤ 2*π*A/‖η‖ * (1 + ‖ξ‖) by positivity,norm_nonneg ξ]
  change r ≤ _ * (1 + ‖ξ‖)
  linarith [show 0 ≤ 2*π*A/‖η‖ by positivity,show 0 ≤ A * ‖ξ‖ by positivity,norm_nonneg ξ]

lemma pointBound (n j : ℕ) {B C r x y w : ℝ} (hb : 0 < B) (hc : 0 ≤ C)
    (hr : 0 < r) (hx : 0 < x) (hy : 0 < y)
    (hu : x ≤ B * y) (hv : r ≤ B * y) (hw : w ≤ C * (y^(n+j))⁻¹) :
    w ≤ (C * B^(n+j) / r^n) * (x^j)⁻¹ := by
  apply hw.trans
  rw [← div_eq_mul_inv,← div_eq_mul_inv,div_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [mul_assoc C (B ^ _),← mul_pow]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ hr.le hv n) (pow_le_pow_left₀ hx.le hu j)
    (by positivity) (by positivity)

lemma inversionBound (j : ℕ) (hj : Module.finrank ℝ (E i) < j)
    {f : E i → ℂ} (hf : Continuous f) (hk : HasCompactSupport f) {B : ℝ}
    (hb : ∀ ζ, ‖𝓕 f ζ‖ ≤ B * ((1 + ‖ζ‖)^j)⁻¹) (x : E i) :
    ‖f x‖ ≤ B * ∫ ζ : E i, ((1 + ‖ζ‖)^j)⁻¹ := by
  have hi : Integrable (fun ζ : E i => ((1 + ‖ζ‖)^j)⁻¹) := by
    have h : (Module.finrank ℝ (E i) : ℝ) < (j : ℝ) := by exact_mod_cast hj
    refine (integrable_one_add_norm (E := E i) (μ := volume) h).congr ?_
    filter_upwards with ζ
    rw [Real.rpow_neg (by positivity),Real.rpow_natCast]
  have hf' := hf.integrable_of_hasCompactSupport (μ := volume) hk
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf'
  have hfi := (hi.const_mul B).mono' hc.aestronglyMeasurable (Eventually.of_forall hb)
  rw [← congrFun (hf.fourierInv_fourier_eq hf' hfi) x,Real.fourierInv_eq',← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul B) ?_
  filter_upwards with ζ
  rw [norm_smul,Complex.norm_exp_ofReal_mul_I,one_mul]
  exact hb ζ

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

open FourierTransform
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

/-- Invert in the first base variables using an integrable majorant of
degree strictly below minus their dimension. -/
lemma reducedRapid (hT : ∀ v y, T v y = v (D.symm y)) (hc : 0 < c)
    {p} (hp : p ∈ W) (hw : PhaseCone W)
    (hn : ∀ z ξ, (D z).1 = p.1 → ξ ∈ directions D p.2 →
      (z,ξ) ∉ wavefrontSet ((c:ℂ) • (L-M).comp T))
    {S : Base i k → ℝ} {u v : Base i k → ℂ}
    (hu : Reduced L χ W S u) (hv : Reduced M χ W S v) (n : ℕ) :
    ∃ B : ℝ, ∀ r : ℝ, 0 < r →
      ‖u (dilate p r) - v (dilate p r)‖ ≤ B / r^n := by
  have hη := (hw.2 p hp).1
  obtain ⟨f,w,hf,hk,h1,he,hdec⟩ := baseCut D _ χ hη hn
  obtain ⟨B,hB,hfreq⟩ := freqBound D hη
  let j := Module.finrank ℝ (E i) + 1
  obtain ⟨C,hC⟩ := hdec (n+j)
  let A : ℂ := ↑((2 * π : ℝ) ^ k) * phaseFactor (i+k) k
  have ha : 0 < ‖A‖ := by
    apply norm_pos_iff.mpr
    unfold A phaseFactor
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (by positivity))
  let I := ∫ ζ : E i, ((1 + ‖ζ‖)^j)⁻¹
  refine ⟨((|C| / c * B^(n+j)) * I) / ‖A‖,?_⟩
  intro r hr
  obtain ⟨F,hF,ef⟩ := hu (r • p.2)
  obtain ⟨G,hG,eg⟩ := hv (r • p.2)
  let g := fun x => (f x : ℂ) * (F x - G x)
  have hg : Continuous g := (Complex.ofRealCLM.continuous.comp hf.continuous).mul
    (hF.1.sub hG.1)
  have hg' : HasCompactSupport g := (hk.comp_left (map_zero Complex.ofRealCLM)).mul_right
  have bound (ζ) : ‖𝓕 g ζ‖ ≤ (|C| / c * B^(n+j) / r^n) * ((1 + ‖ζ‖)^j)⁻¹ := by
    obtain ⟨h₁,h₂⟩ := hfreq ζ r hr
    apply pointBound n j hB (by positivity) hr (by positivity) (by positivity) h₁ h₂
    have h := hC ζ r hr
    rw [calcPartial hT hf hk he hF hG,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le] at h
    rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
  have h := inversionBound j (Nat.lt_succ_self _) hg hg' bound p.1
  have hp' : (p.1,r • p.2) ∈ W := (hw.2 _ hp).2 r hr
  change ‖(f p.1 : ℂ) * (F p.1 - G p.1)‖ ≤ _ * I at h
  rw [h1,Complex.ofReal_one,one_mul,ef _ hp',eg _ hp',← mul_sub,norm_mul,
    norm_mul,Complex.norm_exp] at h
  simp only [Complex.mul_re,Complex.I_re,Complex.ofReal_re,Complex.I_im,
    Complex.ofReal_im,zero_mul,mul_zero,sub_zero,Real.exp_zero,mul_one] at h
  rw [div_right_comm,le_div_iff₀ ha,mul_comm,← div_mul_eq_mul_div]
  exact h

lemma scaleRapid {u : ℝ → ℂ} (h : ∀ n : ℕ, ∃ B : ℝ,
    ∀ r : ℝ, 0 < r → ‖u r‖ ≤ B / r^n) (s : ℝ) :
    Tendsto (fun r : ℝ => (r ^ (-s) : ℝ) • u r) atTop (𝓝 0) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (-s)
  obtain ⟨B,hB⟩ := h n
  have ht := (tendsto_rpow_neg_atTop (show 0 < s + (n:ℝ) by linarith)).const_mul B
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (hB r hr) (by positivity : 0 ≤ r ^ (-s))).trans
  rw [neg_add,Real.rpow_add hr,Real.rpow_neg hr.le (n:ℝ),Real.rpow_natCast,div_eq_mul_inv]
  exact le_of_eq (by ring)

lemma sameSection (hT : ∀ v y, T v y = v (D.symm y)) (hc : 0 < c)
    {p} (hp : p ∈ W) (hw : PhaseCone W)
    (hn : ∀ z ξ, (D z).1 = p.1 → ξ ∈ directions D p.2 →
      (z,ξ) ∉ wavefrontSet ((c:ℂ) • (L-M).comp T))
    {S : Base i k → ℝ} {σ τ : Base i k → ℂ}
    (hu : Section L χ W S m σ) (hv : Section M χ W S l τ) :
    (l = m → σ p = τ p) ∧ (l = m - 1 → σ p = 0) := by
  obtain ⟨u,h,hu,eu,eq⟩ := hu
  obtain ⟨v,g,hv,ev,eg⟩ := hv
  have h0 := scaleRapid (u := fun r => u (dilate p r) - v (dilate p r))
    (reducedRapid hT hc hp hw hn hu hv) (phaseOrder (i+k) k m)
  simp only [smul_sub] at h0
  have e := (eu.limit hp).sub h0
  simp only [sub_sub_cancel,sub_zero] at e
  rw [eq hp,eg hp]
  constructor
  · rintro rfl
    exact tendsto_nhds_unique e (ev.limit hp)
  rintro rfl
  rw [show phaseOrder (i+k) k (m-1) = phaseOrder (i+k) k m - 1 by unfold phaseOrder; ring] at ev
  have low := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1)).smul (ev.limit hp)
  rw [zero_smul] at low
  apply tendsto_nhds_unique_of_eventuallyEq e low
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [smul_smul,← Real.rpow_add hr]
  ring_nf

end Detection

namespace Detection
open JointAnalysis.AN11 (wavefrontSet RapidDecayOn localizedFourier)

section
variable {i k N : ℕ} {V : Opens (Base i k)} {Ω : Set (Space i k N)}
  {φ : Space i k N → ℝ} {q : Space i k N}

variable {Γ Δ : Set (Space i k N)} {m l : ℝ} {K L M : Kernel V}
    {a b u v : Space i k N → ℂ}
    {χ : TestFunction V ℂ ⊤} {W : Set (Base i k)} {Q : Base i k → Space i k N}
    {d : ℕ} {D : E d ≃L[ℝ] Base i k}
    {T : TestFunction (preOpen V D) ℂ ⊤ →L[ℂ] TestFunction V ℂ ⊤}
    {c : ℝ}

lemma compareSplit (pr : Expected.principal)
    {a₀ b₀ : Space i k N → ℂ}
    (ta : Leading Ω m a a₀)
    (tb : Leading Γ l b b₀)
    (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ))
    (hj : Set.InjOn (phaseLift φ) (criticalSet Γ φ))
    (hl : LocalPart V Ω Δ φ m a K q u L)
    (hr : LocalPart V Γ Δ φ l b K q v M)
    (ch : Chart Δ φ χ W Q) {p} (hp : p ∈ W) (he : Q p = q) :
    (l = m → a₀ q = b₀ q) ∧ (l = m - 1 → a₀ q = 0) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (Base i k)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E i)).prod (volume : Measure (E k))))
  have dim : Module.finrank ℝ (E (i+k)) = Module.finrank ℝ (Base i k) := by
    rw [Module.finrank_prod]; simp [E]
  obtain ⟨D⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  obtain ⟨T,c,hT,hc,hm⟩ := reindex V D
  obtain ⟨f,hf,ef⟩ := pr hl.2.2.1 χ W Q ch
  obtain ⟨g,hg,eg⟩ := pr hr.2.2.1 χ W Q ch
  have cmp := sameSection hT hc hp ch.1
    (fun _ _ => noWave hT hc hm hl hr hi hj ch hp he) ef eg
  have dim' : Module.finrank ℝ (Base i k) = i + k := by rw [Module.finrank_prod]; simp [E]
  have tf : Leading Δ m u f := by unfold Leading; rw [dim']; exact hf
  have tg : Leading Δ l v g := by unfold Leading; rw [dim']; exact hg
  have hr' := (ch.2.2.1 _ hp).2.2.2.1
  rw [he] at hr'
  have hd : 0 < density φ q := inv_pos.mpr (abs_pos.mpr hr')
  have hu : Function.Injective (Conversion.transition φ q) :=
    fun _ _ h => mul_right_cancel₀ (Complex.exp_ne_zero _)
      (mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hd).ne') h)
  simp only [he,hl.top ta tf,hr.top tb tg] at cmp
  exact ⟨fun e => hu (cmp.1 e),fun e => hu ((cmp.2 e).trans (by simp [Conversion.transition]))⟩

end
section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [FiniteDimensional ℝ Z] [MeasureSpace Z] [BorelSpace Z]
  {N : ℕ} {O : Opens Z} {Γ Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {K : LocalKernel O} {a a₀ : Z × E N → ℂ} {m : ℝ}

variable [Measure.IsAddHaarMeasure (volume : Measure Z)]

theorem isolated (pr : Expected.principal) {l : ℝ} {b b₀ : Z × E N → ℂ}
    (ha : phaseRepresentation O Ω φ m a K) (ta : Leading Ω m a a₀)
    (hb : phaseRepresentation O Γ φ l b K) (tb : Leading Γ l b b₀)
    (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ))
    (hj : Set.InjOn (phaseLift φ) (criticalSet Γ φ))
    {q} (hq : q ∈ criticalSet Ω φ) (hq' : q ∈ Γ) :
    (l = m → a₀ q = b₀ q) ∧ (l = m - 1 → a₀ q = 0) := by
  have h₁ := ha.2.1.1.1
  have h₂ := hb.2.1.1.1
  have hcon : PhaseCone (Ω ∩ Γ) :=
    ⟨h₁.1.inter h₂.1,fun x hx => ⟨(h₁.2 x hx.1).1,fun r hr =>
      ⟨(h₁.2 x hx.1).2 r hr,(h₂.2 x hx.2).2 r hr⟩⟩⟩
  have hφ := phaseRestrict ha.2.1 Set.inter_subset_left hcon
  have hs : Ω ∩ Γ ⊆ (O : Set Z) ×ˢ Set.univ := Set.inter_subset_left.trans ha.1
  obtain ⟨i,k,e,hj'⟩ := Adapted.chooseSplit ha.2.1 hq
  have : Measure.IsAddHaarMeasure (volume : Measure (Base i k)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E i)).prod (volume : Measure (E k))))
  obtain ⟨T,c,hT,hc,hm⟩ := reindex O e
  let w := via e.symm q
  have he : via e w = q := by simp [w,via]
  have hh : w ∈ criticalSet (via e ⁻¹' (Ω ∩ Γ)) (φ ∘ via e) := by
    rw [linearCrit e hs hφ.1,he]
    exact ⟨⟨hq.1,hq'⟩,hq.2⟩
  obtain ⟨Δ,hΔ,hg,hw,χ,W,Q,ch⟩ := Adapted.conicChart (V := preOpen O e)
    (linearPhase e hs hφ) hh hj' (hs hh.1).1
  obtain ⟨η,hp,hQ⟩ := ch.2.2.2 w ⟨hw,hh.2⟩
  obtain ⟨u,L,hl⟩ := localizeAmplitude (changeRep hT hc hm ha) (Γ := Δ)
    (fun _ h => (hΔ h).1) hg hw
  obtain ⟨v,M,hr⟩ := localizeAmplitude (changeRep hT hc hm hb) (Γ := Δ)
    (fun _ h => (hΔ h).2) hg hw
  have ta' : Leading (via e ⁻¹' Ω) m (a ∘ via e) (a₀ ∘ via e) := by
    unfold Leading
    rw [e.toLinearEquiv.finrank_eq]
    exact fun x hx => ta _ hx
  have tb' : Leading (via e ⁻¹' Γ) l (b ∘ via e) (b₀ ∘ via e) := by
    unfold Leading
    rw [e.toLinearEquiv.finrank_eq]
    exact fun x hx => tb _ hx
  have hz := compareSplit pr ta' tb'
    (linearInjective e ha.1 ha.2.1.1 hi) (linearInjective e hb.1 hb.2.1.1 hj) hl hr ch hp hQ
  simpa only [Function.comp_apply,he] using hz
end
end Detection

theorem overlap_conditional
    (reduce : SliceExpected.chartReduction) (smooth : SliceExpected.nearSmooth)
    (stationary : Expected.stationaryContribution) (tail : TailsExpected.tails) :
    Expected.overlap := by
  have pr : Expected.principal := principal_conditional reduce smooth stationary tail
  intro Z _ _ _ _ _ _ N O Ω Γ φ m a b K ha hb A B
  obtain ⟨a₀,ta⟩ := leadingExists ha
  obtain ⟨b₀,tb⟩ := leadingExists hb
  obtain ⟨_,sa,fa⟩ := A.formula pr ha ta
  obtain ⟨_,sb,fb⟩ := B.formula pr hb tb
  refine ⟨sa,sb,?_⟩
  intro σ τ hσ hτ p hp s hs he
  have hu := (Detection.isolated pr ha ta hb tb (A.liftInjective ha.2.1.1)
    (B.liftInjective hb.2.1.1) (A.critical ha.2.1.1 hp)
    (he.symm ▸ (B.critical hb.2.1.1 hs).1)).1 rfl
  rw [fa _ hσ _ hp,fb _ hτ _ hs,hu,he]
  exact (transitions_conditional.1 _ _ (B.frame s hs)).2.1 _

/-! ## Exact order reduction in the input phase -/

namespace Lowering

/-- Hadamard division near a regular zero of G. A right inverse of its
derivative supplies transverse coordinates. Integrating in those coordinates
keeps the remaining coordinates fixed. -/
theorem normalDivision {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] {V : Set X} (ho : IsOpen V)
    {G : X → Y} {a : X → ℂ} (hG : ContDiffOn ℝ ∞ G V)
    (ha : ContDiffOn ℝ ∞ a V) (hz : ∀ z ∈ V, G z = 0 → a z = 0)
    {q} (hq : q ∈ V) (h0 : G q = 0) (hs : Function.Surjective (fderiv ℝ G q)) :
    ∃ L : X → Y →L[ℝ] ℂ, ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ L z ∧ a z = L z (G z) := by
  let D := fderiv ℝ G q
  obtain ⟨B,hB⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  have eb (y) : D (B y) = y := DFunLike.congr_fun hB y
  let P := ContinuousLinearMap.id ℝ X - B.comp D
  let F := fun x => P x + B (G x)
  have hf : ContDiffOn ℝ ∞ F V :=
    P.contDiff.contDiffOn.add (B.contDiff.comp_contDiffOn hG)
  have hfq := hf.contDiffAt (ho.mem_nhds hq)
  have hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap q := by
    have eg : HasFDerivAt G D q :=
      ((hG.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h := P.hasFDerivAt.add (B.hasFDerivAt.comp q eg)
    rwa [show P + B.comp D = (ContinuousLinearEquiv.refl ℝ X).toContinuousLinearMap from
      sub_add_cancel _ _] at h
  let e := hfq.toOpenPartialHomeomorph F hd (by simp)
  have he : q ∈ e.source := hfq.mem_toOpenPartialHomeomorph_source hd _
  have ht : F q ∈ e.target := e.map_source he
  let H := a ∘ e.symm
  have inv : ∀ᶠ x in 𝓝 q, (fderiv ℝ F x).IsInvertible :=
    (hfq.fderiv_right (m := 1) (by simp)).continuousAt.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem
        (show (fderiv ℝ F q).IsInvertible from ⟨_,hd.fderiv.symm⟩))
  have es : Tendsto e.symm (𝓝 (F q)) (𝓝 q) := by
    simpa only [show e.symm (F q) = q from e.left_inv he] using (e.symm.continuousAt ht).tendsto
  have ev : ∀ᶠ x in 𝓝 (F q), ContDiffAt ℝ ∞ H x ∧ (D x = 0 → H x = 0) := by
    filter_upwards [e.open_target.eventually_mem ht,es.eventually (inv.and
      (ho.eventually_mem hq))] with x hx h
    obtain ⟨⟨l,hl⟩,hx'⟩ := h
    have hx'' := hf.contDiffAt (ho.mem_nhds hx')
    have he' : HasFDerivAt F l.toContinuousLinearMap (e.symm x) := by
      rw [hl]
      exact (hx''.differentiableAt (by simp)).hasFDerivAt
    refine ⟨(ha.contDiffAt (ho.mem_nhds hx')).comp x (e.contDiffAt_symm hx he' hx''),?_⟩
    intro hdx
    apply hz _ hx'
    have hh : F (e.symm x) = x := e.right_inv hx
    rw [← hh] at hdx
    simpa [F,P,eb] using hdx
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp ev
  have hP : P q = F q := by simp [F,h0]
  obtain ⟨U,hu,huo,huq⟩ := mem_nhds_iff.mp ((ho.eventually_mem hq).and
    ((e.open_source.eventually_mem he).and
    ((P.continuous.continuousAt.eventually (Metric.isOpen_ball.eventually_mem
      (show P q ∈ Metric.ball (F q) r by rw [hP]; exact Metric.mem_ball_self hr))).and
    (hfq.continuousAt.eventually (Metric.isOpen_ball.eventually_mem (Metric.mem_ball_self hr))))))
  let path := fun z (t : ℝ) => P z + t • B (G z)
  have hp (z) (h : z ∈ U) (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      path z t ∈ Metric.ball (F q) r := by
    obtain ⟨_,_,h₁,h₂⟩ := hu h
    simpa [path,F] using (convex_ball (F q) r).add_smul_sub_mem h₁ h₂ ht
  let J := fun z t => (fderiv ℝ H (path z t)).comp B
  have hj : ∀ z ∈ U, ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry J) (z,t) := by
    intro z hz t ht
    have h : ContDiffAt ℝ ∞ (Function.uncurry path) (z,t) :=
      (P.contDiff.contDiffAt.comp _ contDiffAt_fst).add (contDiffAt_snd.smul
        (B.contDiff.contDiffAt.comp _ ((hG.contDiffAt (ho.mem_nhds (hu hz).1)).comp _ contDiffAt_fst)))
    exact (((hs (hp z hz t ht)).1.fderiv_right (m := ∞) (by simp)).comp (z,t) (f := Function.uncurry path) h).clm_comp
      contDiffAt_const
  refine ⟨fun z => ∫ t in (0:ℝ)..1, J z t,?_⟩
  filter_upwards [huo.eventually_mem huq] with z hz'
  refine ⟨(AN15.segment_smooth huo hj).contDiffAt (huo.mem_nhds hz'),?_⟩
  have hc : ContinuousOn (J z) (Set.uIcc (0:ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    exact AN15.segment_cont hj hz'
  have hd' : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (H ∘ path z) (J z t (G z)) t := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    have h : HasDerivAt (path z) (B (G z)) t := by
      simpa [path] using ((hasDerivAt_id' t).smul_const (B (G z))).const_add (P z)
    exact (((hs (hp _ hz' _ ht)).1.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt t h
  have hz0 : H (P z) = 0 :=
    (hs (hu hz').2.2.1).2 (by simp [P,eb])
  have hz1 : H (F z) = a z := congrArg a (show e.symm (F z) = z from e.left_inv (hu hz').2.1)
  rw [ContinuousLinearMap.intervalIntegral_apply hc.intervalIntegrable,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd'
      (hc.clm_apply continuousOn_const).intervalIntegrable]
  simp only [Function.comp_apply,path,one_smul,zero_smul,add_zero,hz0,sub_zero]
  exact hz1.symm

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}

open private expandVec scaleDiff from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseGeometry
open Adapted (thetaDual)

omit [FiniteDimensional ℝ Z] in
lemma partialScale (hp : IsPhase Ω φ) {q} (hq : q ∈ Ω) {r : ℝ} (hr : 0 < r) (j : Fin N) :
    phasePartial φ j (q.1,r • q.2) = phasePartial φ j q := by
  have h := scaleDiff hp hq hr (0,EuclideanSpace.single j 1)
  change fderiv ℝ φ (q.1,r • q.2) (0,r • EuclideanSpace.single j 1) =
    r * phasePartial φ j q at h
  rw [show ((0:Z),r • (EuclideanSpace.single j 1 : E N)) =
    r • ((0:Z),EuclideanSpace.single j 1) by simp,map_smul,smul_eq_mul] at h
  exact mul_left_cancel₀ hr.ne' h

theorem localDivision (hp : NondegeneratePhase Ω φ)
    (ha : ContDiffOn ℝ ∞ a Ω) (hz : ∀ z ∈ criticalSet Ω φ, a z = 0)
    {q} (hq : q ∈ Ω) :
    ∃ b : Fin N → Z × E N → ℂ, ∀ᶠ z in 𝓝 q, (∀ j, ContDiffAt ℝ ∞ (b j) z) ∧
      a z = ∑ j, (phasePartial φ j z : ℂ) * b j z := by
  classical
  obtain ⟨hg,he,_,hs⟩ := phaseGeometry hp
  by_cases hc : q ∈ criticalSet Ω φ
  · have sur : Function.Surjective (fderiv ℝ (thetaDual φ) q) := by
      intro g
      obtain ⟨x,hx⟩ := (hs q hc).1 g.toLinearMap
      exact ⟨x,ContinuousLinearMap.coe_injective hx⟩
    obtain ⟨L,hL⟩ := normalDivision hp.1.1.1 hg ha (fun z hu h =>
      hz z (he.symm.subset ⟨hu,h⟩)) hq (he.subset hc).2 sur
    let d := fun j : Fin N => (EuclideanSpace.proj j : E N →L[ℝ] ℝ)
    refine ⟨fun j z => L z (d j),?_⟩
    filter_upwards [hL] with z hz
    have hm : thetaDual φ z = ∑ j, phasePartial φ j z • d j := by
      ext t
      have ht := congrArg (thetaDual φ z) (expandVec t)
      rw [map_sum] at ht
      rw [← ht,sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul,smul_apply,smul_eq_mul,smul_eq_mul,mul_comm]
      rfl
    refine ⟨fun j => hz.1.clm_apply contDiffAt_const,?_⟩
    have ee : a z = L z (thetaDual φ z) := hz.2
    rw [ee,hm,map_sum]
    simp only [map_smul,Complex.real_smul]
  have hne : ¬ ∀ j, phasePartial φ j q = 0 := fun h => hc ⟨hq,h⟩
  obtain ⟨j,hj⟩ := not_forall.mp hne
  have hs (z) (hz : z ∈ Ω) : ContDiffAt ℝ ∞ (phasePartial φ j) z :=
    (hg.contDiffAt (hp.1.1.1.mem_nhds hz)).clm_apply contDiffAt_const
  refine ⟨fun l z => if l = j then (phasePartial φ j z)⁻¹ • a z else 0,?_⟩
  filter_upwards [hp.1.1.1.eventually_mem hq,(hs _ hq).continuousAt.eventually
    (eventually_ne_nhds hj)] with z hu hn
  have hn' := Complex.ofReal_ne_zero.mpr hn
  constructor
  · intro l
    by_cases e : l = j
    · simp only [e, ↓reduceIte]
      exact ((hs _ hu).inv hn).smul (ha.contDiffAt (hp.1.1.1.mem_nhds hu))
    simp only [e, ↓reduceIte]
    exact contDiffAt_const
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
  simp [Complex.real_smul,mul_inv_cancel_left₀ hn']

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}

theorem compactDivision (hp : NondegeneratePhase Ω φ)
    (ha : ContDiffOn ℝ ∞ a Ω) (hz : ∀ z ∈ criticalSet Ω φ, a z = 0)
    {K : Set (Z × E N)} (hk : IsCompact K) (hs : K ⊆ Ω) :
    ∃ (L : Set (Z × E N)) (g : Fin N → Z × E N → ℂ), IsCompact L ∧ L ⊆ Ω ∧
      (∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ L) ∧
      ∀ z, (z ∉ K → a z = 0) → a z = ∑ j, (phasePartial φ j z : ℂ) * g j z := by
  classical
  have h (p : K) : ∃ (V : Set (Z × E N)) (b : Fin N → Z × E N → ℂ),
      V ∈ 𝓝 (p : Z × E N) ∧ V ⊆ Ω ∧ ∀ z ∈ V, (∀ j, ContDiffAt ℝ ∞ (b j) z) ∧
        a z = ∑ j, (phasePartial φ j z : ℂ) * b j z := by
    obtain ⟨b,hb⟩ := localDivision hp ha hz (hs p.property)
    obtain ⟨V,hv,ho,hV⟩ := mem_nhds_iff.mp ((hp.1.1.1.eventually_mem (hs p.property)).and hb)
    exact ⟨V,b,ho.mem_nhds hV,fun _ h => (hv h).1,fun _ h => (hv h).2⟩
  choose V b hv hv' hb using h
  obtain ⟨l,p,ρ,hρ,h1⟩ := Reduction.finiteChartPartition hk V hv
  let L := ⋃ i, tsupport (ρ i)
  let g := fun j z => ∑ i, (ρ i z : ℂ) * b (p i) j z
  refine ⟨L,g,isCompact_iUnion (fun i => (hρ i).2.1.isCompact),
    Set.iUnion_subset (fun i => (hρ i).2.2.1.trans (hv' _)),fun j => ⟨?_,?_⟩,?_⟩
  · apply ContDiff.sum
    intro i _
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ tsupport (ρ i)
    · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hρ i).1.contDiffAt).mul
        ((hb _ _ ((hρ i).2.2.1 hz)).1 j)
    apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with y hy
    simp [show ρ i y = 0 from hy]
  · apply closure_minimal _ (isClosed_iUnion_of_finite fun _ => isClosed_tsupport _)
    intro z hz
    by_contra hn
    apply hz
    exact Finset.sum_eq_zero fun i _ => by
      rw [image_eq_zero_of_notMem_tsupport (show z ∉ tsupport (ρ i) from fun h =>
        hn (Set.mem_iUnion.mpr ⟨i,h⟩)),Complex.ofReal_zero,zero_mul]
  intro z hz
  simp only [g,Finset.mul_sum]
  rw [Finset.sum_comm]
  have he (i) : ∑ j, (phasePartial φ j z : ℂ) * (↑(ρ i z) * b (p i) j z) =
      ↑(ρ i z) * a z := by
    by_cases h : z ∈ tsupport (ρ i)
    · rw [(hb _ z ((hρ i).2.2.1 h)).2,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    simp [image_eq_zero_of_notMem_tsupport h]
  simp only [he,← Finset.sum_mul,← Complex.ofReal_sum]
  by_cases h : z ∈ K
  · rw [(h1 z h).self_of_nhds,Complex.ofReal_one,one_mul]
  rw [hz h,mul_zero]

def Homogeneous (O : Opens Z) (μ : ℝ) (a : Z × E N → ℂ) :=
  ContDiffOn ℝ ∞ a ((O : Set Z) ×ˢ {t | t ≠ 0}) ∧
  ∀ x ∈ O, ∀ t : E N, t ≠ 0 → ∀ r : ℝ, 0 < r → a (x,r • t) = (r ^ μ) • a (x,t)

def extend (μ : ℝ) (g : Z × E N → ℂ) (q : Z × E N) : ℂ :=
  (‖q.2‖ ^ μ) • g (unitPoint q)

omit [FiniteDimensional ℝ Z] in
lemma extendHom (O : Opens Z) (μ : ℝ) (hg : ContDiff ℝ ∞ H) :
    Homogeneous O μ (extend μ H) := by
  constructor
  · intro z hz
    have hn := norm_ne_zero_iff.mpr hz.2
    exact (((contDiffAt_snd.norm ℝ hz.2).rpow_const_of_ne (p := μ) hn).smul
      (hg.contDiffAt.comp z (smoothUnit hz.2))).contDiffWithinAt
  intro x hx t ht r hr
  simp only [extend,unitScale hr (x,t),norm_smul,Real.norm_of_nonneg hr.le,
    Real.mul_rpow hr.le (norm_nonneg _),smul_smul]

theorem divideTop (hp : NondegeneratePhase Ω φ) (hu : Ω ⊆ (O : Set Z) ×ˢ Set.univ)
    (ha : Homogeneous O μ a) (hz : ∀ z ∈ criticalSet Ω φ, a z = 0)
    {K : Set (Z × E N)} (hk : IsCompact K) (hs : K ⊆ Ω)
    (hzero : ∀ z : Z × E N, z.1 ∈ O → z.2 ≠ 0 → unitPoint z ∉ K → a z = 0) :
    ∃ (L : Set (Z × E N)) (g : Fin N → Z × E N → ℂ), IsCompact L ∧ L ⊆ Ω ∧
      (∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ L) ∧
      ∀ z : Z × E N, z.1 ∈ O → z.2 ≠ 0 →
        a z = ∑ j, (phasePartial φ j z : ℂ) * extend μ (g j) z := by
  obtain ⟨L,g,hl,hl',hg,he⟩ := compactDivision hp
    (ha.1.mono (fun _ h => ⟨(hu h).1,(hp.1.1.2 _ h).1⟩)) hz hk hs
  refine ⟨L,g,hl,hl',hg,?_⟩
  intro z hu' hn
  have h := norm_pos_iff.mpr hn
  have eg : (unitPoint z).2 ≠ 0 := smul_ne_zero (inv_pos.mpr h).ne' hn
  have e : ((unitPoint z).1,‖z.2‖ • (unitPoint z).2) = z := by
    simp [unitPoint,smul_inv_smul₀ h.ne']
  have eq := ha.2 _ hu' (unitPoint z).2 eg _ h
  change a ((unitPoint z).1,_) = (‖z.2‖ ^ μ) • a (unitPoint z) at eq
  rw [e] at eq
  have eh : unitPoint z ∉ K → a (unitPoint z) = 0 := fun he => hzero _ hu' eg (by
    rwa [show unitPoint (unitPoint z) = unitPoint z from unitScale (inv_pos.mpr h) z])
  rw [eq,he _ eh,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hm : unitPoint z ∈ L
  · have hy := partialScale hp.1 (hl' hm) h j
    rw [e] at hy
    rw [hy,extend,Complex.real_smul,Complex.real_smul,mul_left_comm]
  simp [extend,image_eq_zero_of_notMem_tsupport (fun h => hm ((hg j).2 h))]

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}

open private asPartial partialSmooth weightRatio from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

omit [FiniteDimensional ℝ Z] in
lemma eventualSymbol (hf : ContDiffOn ℝ ∞ a ((O : Set Z) ×ˢ Set.univ))
    (hh : Homogeneous O μ H) {R : ℝ}
    (he : ∀ q : Z × E N, q.1 ∈ O → R < ‖q.2‖ → a q = H q) :
    phaseSymbol O μ a := by
  refine ⟨hf,?_⟩
  intro K hs hk v w
  let l := v.map (fun u => (u,(0:E N))) ++ w.map (fun u => ((0:Z),u))
  let s := μ - (w.length:ℝ)
  let V := (O : Set Z) ×ˢ {t : E N | t ≠ 0}
  have hv : IsOpen V := O.isOpen.prod isOpen_ne
  let U := (O : Set Z) ×ˢ (Set.univ : Set (E N))
  have hu : IsOpen U := O.isOpen.prod isOpen_univ
  let M := Metric.sphere (0:E N) 1
  have hm : IsCompact M := isCompact_sphere _ _
  have hn (t) (ht : t ∈ M) : t ≠ 0 := by rintro rfl; simp [M] at ht
  obtain ⟨B,hB⟩ := (hk.prod hm).exists_bound_of_continuousOn
    ((partialSmooth hv hh.1 l).continuousOn.mono (fun z hz => ⟨hs hz.1,hn _ hz.2⟩))
  obtain ⟨C,hC⟩ := weightRatio (K := {(0:E 0)} ×ˢ M) (isCompact_singleton.prod hm)
    (fun _ h => hn _ h.2) (-s)
  have hr (x : Z × E N) : 0 < rho x.2 := by unfold rho; positivity
  have cr : Continuous (fun x : Z × E N => rho x.2 ^ s) :=
    (show Continuous (fun x : Z × E N => rho x.2) by unfold rho; fun_prop).rpow_const
      (fun x => Or.inl (hr x).ne')
  obtain ⟨A,hA⟩ := (hk.prod (isCompact_closedBall (0:E N) (max 1 R))).exists_bound_of_continuousOn
    (((partialSmooth hu hf l).continuousOn.norm.div cr.continuousOn (fun x _ =>
      (Real.rpow_pos_of_pos (hr x) s).ne')).mono (Set.prod_mono hs (Set.subset_univ _)))
  refine ⟨max (max A 0) (|B| * C),(le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro z hz
  change ‖partials l a z‖ ≤ _ * rho z.2 ^ s
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos (hr z) s)]
  by_cases hb : ‖z.2‖ ≤ max 1 R
  · exact le_max_of_le_left (le_max_of_le_left ((le_abs_self _).trans (hA z
      ⟨hz.1,by simpa [Metric.mem_closedBall] using hb⟩)))
  obtain ⟨ht,hR⟩ := max_lt_iff.mp (not_le.mp hb)
  let t := ‖z.2‖
  have hp : 0 < t := zero_lt_one.trans ht
  let q := unitPoint z
  have hq : q.2 ∈ M := by simp [M,q,unitPoint,norm_smul,show ‖z.2‖ ≠ 0 from hp.ne']
  have hq' : q ∈ V := ⟨hs hz.1,hn _ hq⟩
  let D := (ContinuousLinearMap.fst ℝ Z (E N)).prod (t • ContinuousLinearMap.snd ℝ Z (E N))
  have ed : D q = z :=
    Prod.ext rfl (smul_inv_smul₀ hp.ne' z.2)
  let J := fun y => (t ^ (-μ)) • a (D y)
  have hJ : ContDiffOn ℝ ∞ J V :=
    (hf.comp D.contDiff.contDiffOn fun _ h => ⟨h.1,trivial⟩).const_smul _
  have eq : J =ᶠ[𝓝 q] H := by
    have hqR : R < ‖(D q).2‖ := ed.symm ▸ hR
    filter_upwards [hv.eventually_mem hq',D.continuous.snd.norm.continuousAt.eventually
      (lt_mem_nhds hqR)] with y hy hy'
    unfold J
    rw [he (D y) hy.1 hy']
    change _ • H (y.1,t • y.2) = _
    rw [hh.2 _ hy.1 _ hy.2 _ hp,smul_smul,← Real.rpow_add hp,neg_add_cancel,Real.rpow_zero,one_smul]
  let dirs : List ((Z × E N) × ℕ) := v.map (fun u => ((u,(0:E N)),0)) ++
    w.map (fun u => (((0:Z),u),1))
  have heig : ∀ y ∈ dirs, D y.1 = (t ^ (y.2:ℝ)) • y.1 := by
    simp [dirs,D,Prod.smul_mk]
    rintro x y n (⟨_,rfl,rfl⟩|⟨_,rfl,rfl⟩) <;> simp
  have sc := Reduction.scaleWord hu hf D hp μ dirs heig q ⟨hs hz.1,trivial⟩
  have e₁ : dirs.map Prod.fst = l := by simp [dirs,l,Function.comp_def]
  have e₂ : (dirs.map Prod.snd).sum = w.length := by simp [dirs,Function.comp_def,List.map_const']
  rw [e₁,e₂,← neg_sub,ed] at sc
  have hc : partials l J q = partials l H q := by
    have u := asPartial hv hJ l.get hq'
    have v := asPartial hv hh.1 l.get hq'
    dsimp only at u v
    rw [List.ofFn_get,(eq.iteratedFDeriv ℝ l.length).eq_of_nhds] at u
    rw [List.ofFn_get] at v
    exact u.symm.trans v
  have hx : t ^ (-s) * ‖partials l a z‖ ≤ |B| := by
    rw [← Real.norm_of_nonneg (Real.rpow_nonneg hp.le (-s)),← norm_smul,← sc,hc]
    exact (hB q ⟨hz.1,hq⟩).trans (le_abs_self _)
  have hy : (rho z.2 / t) ^ (-s) ≤ C := by
    have e : (rho (t • q.2) / t) ^ (-s) ≤ C := hC t ht.le (0,q.2) ⟨rfl,hq⟩
    rwa [show t • q.2 = z.2 from smul_inv_smul₀ hp.ne' z.2] at e
  have hh' := mul_le_mul hx hy (Real.rpow_nonneg (div_nonneg (hr z).le hp.le) _) (abs_nonneg B)
  rw [Real.div_rpow (hr z).le hp.le,Real.rpow_neg (hr z).le] at hh'
  apply le_max_of_le_right
  convert hh' using 1
  have hne := (Real.rpow_pos_of_pos hp (-s)).ne'
  field_simp

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}

open private asPartial from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma homogeneousZero (O : Opens Z) (μ : ℝ) :
    Homogeneous O μ (fun _ : Z × E N => (0:ℂ)) :=
  ⟨contDiffOn_const,fun _ _ _ _ _ _ => (smul_zero _).symm⟩

lemma zeroSymbol (O : Opens Z) (μ : ℝ) : phaseSymbol O μ (fun _ : Z × E N => (0:ℂ)) :=
  eventualSymbol contDiffOn_const (homogeneousZero _ _) (R := 0) fun _ _ _ => rfl

lemma sumSymbol (ha : phaseSymbol O μ a) (hb : phaseSymbol O μ b) :
    phaseSymbol O μ (a+b) := by
  have hu := O.isOpen.prod (isOpen_univ (X := E N))
  refine ⟨ha.1.add hb.1,?_⟩
  intro K hs hk v w
  obtain ⟨C,hc,fc⟩ := ha.2 K hs hk v w
  obtain ⟨D,hd,fd⟩ := hb.2 K hs hk v w
  refine ⟨C+D,add_nonneg hc hd,?_⟩
  intro z hz
  let l := v.map (fun x => (x,(0:E N))) ++ w.map (fun t => ((0:Z),t))
  have eq : partials l (a+b) z = partials l a z + partials l b z := by
    have h : z ∈ (O : Set Z) ×ˢ (Set.univ : Set (E N)) := ⟨hs hz.1,trivial⟩
    have p := asPartial hu (show ContDiffOn ℝ ∞ (a+b) _ from ha.1.add hb.1) l.get h
    have u := asPartial hu ha.1 l.get h
    have t := asPartial hu hb.1 l.get h
    dsimp only at p u t
    rw [List.ofFn_get] at p u t
    rw [← p,← u,← t,iteratedFDeriv_add_apply ((ha.1.contDiffAt (hu.mem_nhds h)).of_le
      (by simp)) ((hb.1.contDiffAt (hu.mem_nhds h)).of_le (by simp))]
    rfl
  change ‖partials l (a+b) z‖ ≤ _
  rw [eq,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (fc _ hz) (fd _ hz))

lemma plusSymbol (hf : ContDiffOn ℝ ∞ b ((O : Set Z) ×ˢ Set.univ))
    (ha : phaseSymbol O μ a) (hh : Homogeneous O μ H) {R : ℝ}
    (he : ∀ q : Z × E N, q.1 ∈ O → R < ‖q.2‖ → b q = a q + H q) :
    phaseSymbol O μ b := by
  have h : phaseSymbol O μ (b-a) :=
    eventualSymbol (hf.sub ha.1) hh (R := R) fun q h h' => by
      rw [Pi.sub_apply,he q h h',add_sub_cancel_left]
  simpa using sumSymbol h ha

lemma smoothCut (hc : SymbolCutoff χ) (hh : Homogeneous O μ H) :
    ContDiffOn ℝ ∞ (fun z => χ z.2 * H z) ((O : Set Z) ×ˢ Set.univ) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases ht : z.2 = 0
  · apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
    have hlim : Tendsto Prod.snd (𝓝 z) (𝓝 (0:E N)) := ht ▸ continuousAt_snd
    filter_upwards [hlim.eventually hc.2.1] with y hy
    simp [hy]
  exact (hc.1.contDiffAt.comp z contDiffAt_snd).mul
    (hh.1.contDiffAt ((O.isOpen.prod isOpen_ne).mem_nhds ⟨hz.1,ht⟩))

lemma addExpansion {g : ℕ → Z × E N → ℂ} (hc : SymbolCutoff χ)
    (hg : ∀ j : ℕ, Homogeneous O (μ-j) (g j))
    (hr : ∀ n : ℕ, phaseSymbol O (μ-n) (fun q => a q - ∑ j ∈ Finset.range n, χ q.2 * g j q))
    (hf : ContDiffOn ℝ ∞ b ((O : Set Z) ×ˢ Set.univ))
    (hh : Homogeneous O μ H) {R : ℝ}
    (he : ∀ q : Z × E N, q.1 ∈ O → R < ‖q.2‖ → b q = a q + H q) :
    classicalPhaseAmplitude O μ b := by
  have ha : phaseSymbol O μ a := by simpa using hr 0
  let h := fun j z => g j z + (if j = 0 then H z else 0)
  have h' (j : ℕ) : Homogeneous O (μ-j) (h j) := by
    by_cases hj : j = 0
    · subst j
      have hg₀ : Homogeneous O μ (g 0) := by simpa using hg 0
      simp only [h, ↓reduceIte,Nat.cast_zero,sub_zero]
      exact ⟨hg₀.1.add hh.1,fun x hx t ht r hr => by
        dsimp only
        rw [hg₀.2 _ hx _ ht _ hr,hh.2 _ hx _ ht _ hr,smul_add]⟩
    simpa [h,hj] using hg j
  refine ⟨plusSymbol hf ha hh he,χ,h,hc,h',?_⟩
  intro n hn
  obtain ⟨T,ht⟩ := hc.2.2
  refine plusSymbol (hf.sub (ContDiffOn.sum fun j _ => smoothCut hc (h' j))) (hr n)
    (homogeneousZero _ _) (R := max T R) ?_
  intro q hq hR
  rw [he _ hq (max_lt_iff.mp hR).2,ht _ (max_lt_iff.mp hR).1]
  simp only [h,one_mul,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,hn, ↓reduceIte]
  ring

lemma cutClassical (hc : SymbolCutoff χ) (hh : Homogeneous O μ H) :
    classicalPhaseAmplitude O μ (fun z => χ z.2 * H z) := by
  obtain ⟨R,hR⟩ := hc.2.2
  apply addExpansion (g := fun _ _ => 0) (a := fun _ => 0) hc
    (fun _ => homogeneousZero _ _) _ (smoothCut hc hh) hh (R := R)
  · intro q _ h
    rw [hR _ h,one_mul,zero_add]
  intro n
  simpa using zeroSymbol (N := N) O (μ - n)

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}


def axis (Z : Type) [Zero Z] (j : Fin N) : Z × E N :=
  (0,EuclideanSpace.single j 1)
def frequencyDerivative (j : Fin N) (a : Z × E N → ℂ) (q : Z × E N) : ℂ :=
  fderiv ℝ a q (axis Z j)
def correction (φ : Z × E N → ℝ) (g : Fin N → Z × E N → ℂ) (z : Z × E N) :=
  ∑ j, ((phasePartial φ j z : ℂ) * g j z - Complex.I * frequencyDerivative j (g j) z)
def divergence (g : Fin N → Z × E N → ℂ) (z : Z × E N) :=
  ∑ j, Complex.I * frequencyDerivative j (g j) z

lemma Homogeneous.derivative (ha : Homogeneous O μ a) (j : Fin N) :
    Homogeneous O (μ-1) (frequencyDerivative j a) := by
  let V := (O : Set Z) ×ˢ {t : E N | t ≠ 0}
  have hv : IsOpen V := O.isOpen.prod isOpen_ne
  have hf := ((contDiffOn_infty_iff_fderiv_of_isOpen hv).mp ha.1).2
  refine ⟨hf.clm_apply contDiffOn_const,?_⟩
  intro x hx t ht r hr
  let D := (ContinuousLinearMap.fst ℝ Z (E N)).prod (r • ContinuousLinearMap.snd ℝ Z (E N))
  let z := (x,t)
  have hz : z ∈ V := ⟨hx,ht⟩
  have hd : D z ∈ V := ⟨hx,smul_ne_zero hr.ne' ht⟩
  have e : a ∘ D =ᶠ[𝓝 z] fun p => (r ^ μ) • a p := by
    filter_upwards [hv.eventually_mem hz] with y hy
    exact ha.2 _ hy.1 _ hy.2 r hr
  have eq := e.fderiv_eq (𝕜 := ℝ)
  have h₁ := ((ha.1.contDiffAt (hv.mem_nhds hd)).differentiableAt (by simp)).hasFDerivAt
  have h₂ := ((ha.1.contDiffAt (hv.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  change fderiv ℝ (a ∘ D) z = fderiv ℝ (r ^ μ • a) z at eq
  rw [(h₁.comp z D.hasFDerivAt).fderiv,(h₂.const_smul (r ^ μ)).fderiv] at eq
  have e' := DFunLike.congr_fun eq (axis Z j)
  change fderiv ℝ a (D z) (D (axis Z j)) = (r ^ μ) • fderiv ℝ a z (axis Z j) at e'
  rw [show D (axis Z j) = r • axis Z j from Prod.ext (smul_zero _).symm rfl,map_smul] at e'
  apply (smul_right_injective ℂ hr.ne')
  change r • fderiv ℝ a (D z) (axis Z j) = r • (r ^ (μ-1)) • fderiv ℝ a z (axis Z j)
  rw [e',smul_smul,Real.rpow_sub hr,Real.rpow_one,mul_div_cancel₀ _ hr.ne']

lemma divHom {g : Fin N → Z × E N → ℂ} (hg : ∀ j, Homogeneous O μ (g j)) :
    Homogeneous O (μ-1) (divergence g) := by
  refine ⟨ContDiffOn.sum fun j _ => contDiffOn_const.mul ((hg j).derivative j).1,?_⟩
  intro x hx t ht r hr
  unfold divergence
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [((hg j).derivative j).2 _ hx _ ht _ hr,mul_smul_comm]

lemma cutSupport {L : Set (Z × E N)} (hc : SymbolCutoff χ)
    (hs : tsupport H ⊆ L) {q} (hq : q ∈ tsupport (fun p => χ p.2 * extend μ H p)) :
    q.2 ≠ 0 ∧ unitPoint q ∈ L := by
  have hn : q.2 ≠ 0 := by
    intro eq
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
    have hlim : Tendsto Prod.snd (𝓝 q) (𝓝 (0:E N)) := eq ▸ continuousAt_snd
    filter_upwards [hlim.eventually hc.2.1] with p hp
    simp [hp]
  refine ⟨hn,?_⟩
  by_contra hm
  apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hq
  filter_upwards [(smoothUnit hn).continuousAt.eventually
    (notMem_tsupport_iff_eventuallyEq.mp (fun h => hm (hs h)))] with y hy
  simp [extend,show H (unitPoint y) = 0 from hy]

lemma coneFromUnit (hp : PhaseCone Ω) {z : Z × E N} (hn : z.2 ≠ 0) (hm : unitPoint z ∈ Ω) :
    z ∈ Ω := by
  have h := norm_pos_iff.mpr hn
  simpa [unitPoint,smul_inv_smul₀ h.ne'] using (hp.2 _ hm).2 _ h

lemma correctionSmooth {g : Fin N → Z × E N → ℂ} (hp : IsPhase Ω φ)
    (hg : ∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω) :
    ContDiff ℝ ∞ (correction φ g) := by
  apply ContDiff.sum
  intro j _
  have hd := (contDiff_infty_iff_fderiv.mp (hg j).1).2
  refine ContDiff.sub ?_ (contDiff_const.mul (hd.clm_apply contDiff_const))
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ tsupport (g j)
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (((hp.2.1.contDiffAt (hp.1.1.mem_nhds ((hg j).2 h))).fderiv_right
      (m := ∞) (by simp)).clm_apply (contDiffAt_const (c := axis Z j)))).mul
      (hg j).1.contDiffAt
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with p hp
  simp [show g j p = 0 from hp]

lemma angularCorrection {g : Fin N → Z × E N → ℂ} {L : Set (Z × E N)}
    (ha : angularLocalization Ω a) (hl : IsCompact L) (hs : L ⊆ Ω)
    (hg : ∀ j, ∀ z ∈ tsupport (g j), unitPoint z ∈ L) :
    angularLocalization Ω (a - correction φ g) := by
  classical
  obtain ⟨K,hk,hK,he⟩ := ha
  refine ⟨K ∪ L,hk.union hl,Set.union_subset hK hs,?_⟩
  intro z hz hn
  have h : tsupport (a - correction φ g) ⊆ tsupport a ∪ ⋃ j, tsupport (g j) := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_iUnion_of_finite fun _ =>
      isClosed_tsupport _))
    intro y hy
    by_contra hn
    have h₁ : y ∉ tsupport a := fun h => hn (Or.inl h)
    have h₂ (j) : y ∉ tsupport (g j) := fun h => hn (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩))
    apply hy
    rw [Pi.sub_apply,image_eq_zero_of_notMem_tsupport h₁,correction,
      Finset.sum_eq_zero (fun j _ => by
        rw [image_eq_zero_of_notMem_tsupport (h₂ j),frequencyDerivative,
          fderiv_of_notMem_tsupport ℝ (h₂ j)]
        simp),sub_zero]
  rcases h hz with h|h
  · exact Or.inl (he _ h hn)
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp h
  exact Or.inr (hg j _ hj)

end Lowering

namespace Lowering

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}


omit [FiniteDimensional ℝ Z] in
lemma correctionLarge {g : Fin N → Z × E N → ℂ}
    {h : Fin N → Z × E N → ℂ} (hg : ∀ j z, g j z = χ z.2 * h j z)
    {R : ℝ} (hr : ∀ t, R < ‖t‖ → χ t = 1)
    {z : Z × E N} (hz : R < ‖z.2‖)
    (he : H z = ∑ j, (phasePartial φ j z : ℂ) * h j z) :
    (a - correction φ g) z = (a z - χ z.2 * H z) + divergence h z := by
  have eq (j) : g j =ᶠ[𝓝 z] h j := by
    filter_upwards [continuousAt_snd.norm.eventually (lt_mem_nhds hz)] with x hx
    rw [hg,hr _ hx,one_mul]
  have ed (j) : frequencyDerivative j (g j) z = frequencyDerivative j (h j) z :=
    DFunLike.congr_fun ((eq j).fderiv_eq (𝕜 := ℝ)) _
  simp only [Pi.sub_apply,correction,divergence,hg,hr _ hz,one_mul,he,ed,Finset.sum_sub_distrib]
  ring

/-- Remove the homogeneous top by a sum of phase derivatives. The
divergence correction has exactly the required lower order. -/
theorem decompose (hp : NondegeneratePhase Ω φ) (hu : Ω ⊆ (O : Set Z) ×ˢ Set.univ)
    (ha : classicalPhaseAmplitude O μ a) (hl : angularLocalization Ω a)
    (hz : ∀ z ∈ criticalSet Ω φ, Tendsto (fun r : ℝ =>
      (r ^ (-μ)) • a (z.1,r • z.2)) atTop (𝓝 0)) :
    ∃ g : Fin N → Z × E N → ℂ,
      (∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω ∧ angularLocalization Ω (g j) ∧
        classicalPhaseAmplitude O μ (g j)) ∧
      angularLocalization Ω (a - correction φ g) ∧
      classicalPhaseAmplitude O (μ-1) (a - correction φ g) := by
  obtain ⟨hsm,χ,f,hχ,hf,hrem⟩ := ha
  have top := expansionTop hχ hf hrem
  have htop : Homogeneous O μ (f 0) := by
    have h : Homogeneous O (μ-(0:ℕ)) (f 0) := hf 0
    simpa using h
  have hvan (z) (h : z ∈ criticalSet Ω φ) : f 0 z = 0 :=
    tendsto_nhds_unique (top _ (hu h.1).1 _ (hp.1.1.2 z h.1).1) (hz z h)
  obtain ⟨K,hk,hs,hdir⟩ := hl
  have hout (z : Z × E N) (hx : z.1 ∈ O) (hn : z.2 ≠ 0) (hh : unitPoint z ∉ K) :
      f 0 z = 0 := by
    apply tendsto_nhds_unique_of_eventuallyEq (top z.1 hx _ hn) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have ha : (z.1,r • z.2) ∉ tsupport a := fun h =>
      hh ((unitScale hr z) ▸ (show unitPoint (z.1,r • z.2) ∈ K from
        hdir _ h (smul_ne_zero hr.ne' hn)))
    rw [image_eq_zero_of_notMem_tsupport ha,smul_zero]
  obtain ⟨L,u,hL,hL',hu',he⟩ := divideTop hp hu htop hvan hk hs hout
  let h := fun j => extend μ (u j)
  let g := fun j (z : Z × E N) => χ z.2 * h j z
  have hh (j) : Homogeneous O μ (h j) := extendHom _ _ (hu' j).1
  have hg (j) : ∀ z ∈ tsupport (g j), z.2 ≠ 0 ∧ unitPoint z ∈ L :=
    fun _ hz => cutSupport hχ (hu' j).2 hz
  have hd (j) : ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω := by
    refine ⟨?_,fun _ hz => coneFromUnit hp.1.1 (hg j _ hz).1 (hL' (hg j _ hz).2)⟩
    rw [← contDiffOn_univ]
    exact smoothCut (O := ⊤) hχ (extendHom _ _ (hu' j).1) |>.mono fun _ _ => ⟨trivial,trivial⟩
  have ang : angularLocalization Ω a := ⟨K,hk,hs,hdir⟩
  refine ⟨g, fun j => ⟨(hd j).1,(hd j).2,⟨L,hL,hL',fun _ hz _ => (hg j _ hz).2⟩,
    cutClassical hχ (hh j)⟩,angularCorrection ang hL hL' (fun j _ hz => (hg j _ hz).2),?_⟩
  obtain ⟨R,hR⟩ := hχ.2.2
  refine addExpansion (g := fun j => f (j+1)) (a := fun z => a z - χ z.2 * f 0 z)
    hχ ?_ ?_ (hsm.1.sub (correctionSmooth hp.1 hd).contDiffOn) (divHom hh)
      (R := max R 0) ?_
  · intro j
    rw [show μ - 1 - j = μ - ((j+1:ℕ) : ℝ) by push_cast; ring]
    exact hf _
  · intro n
    have e := hrem (n+1) (by omega)
    rw [show μ - 1 - n = μ - ((n+1:ℕ) : ℝ) by push_cast; ring]
    simp only [Finset.sum_range_succ',← sub_sub,sub_right_comm _ _ (χ _ * f 0 _)] at e
    exact e
  intro z hx hz
  obtain ⟨ht,hn⟩ := max_lt_iff.mp hz
  exact correctionLarge (fun _ _ => rfl) hR ht (he _ hx (norm_pos_iff.mp hn))

end Lowering

namespace Lowering

variable {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {a b : E d × E N → ℂ} {g : Fin N → E d × E N → ℂ}
    {χ : E N → ℂ} {ε μ ν : ℝ}
open private wave weight waveInt compactPiece piece_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def osc (Ω : Set (E d × E N)) (φ : E d × E N → ℝ) (a : E d × E N → ℂ) :
    E d × E N → ℂ := wave Ω φ * a

lemma oscSmooth (hp : IsPhase Ω φ) (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Ω) :
    ContDiff ℝ ∞ (osc Ω φ a) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases h : z ∈ tsupport a
  · have hd := hp.2.1.contDiffAt (hp.1.1.mem_nhds (hs h))
    have hc := ((contDiffAt_const (c := Complex.I)).mul
      (Complex.ofRealCLM.contDiff.contDiffAt.comp _ hd)).cexp.mul (ha.contDiffAt (x := z))
    apply hc.congr_of_eventuallyEq
    filter_upwards [hp.1.1.eventually_mem (hs h)] with y hy
    simp [osc,wave,Set.indicator_of_mem hy]
  apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with y hy
  simp [osc,show a y = 0 from hy]

lemma oscDerivative (hp : IsPhase Ω φ) (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Ω)
    (j : Fin N) (z) :
    frequencyDerivative j (osc Ω φ a) z = Complex.I * wave Ω φ z *
      (↑(phasePartial φ j z) * a z - Complex.I * frequencyDerivative j a z) := by
  by_cases h : z ∈ tsupport a
  · have hd := ((hp.2.1.contDiffAt (hp.1.1.mem_nhds (hs h))).differentiableAt (by simp)).hasFDerivAt
    have hc := (((Complex.ofRealCLM.hasFDerivAt.comp z hd).const_mul Complex.I).cexp).mul
      (ha.differentiable (by simp) z).hasFDerivAt
    have hf : osc Ω φ a =ᶠ[𝓝 z] (fun y => Complex.exp
        (Complex.I * (Complex.ofRealCLM ∘ φ) y)) * a := by
      filter_upwards [hp.1.1.eventually_mem (hs h)] with y hy
      simp [osc,wave,Set.indicator_of_mem hy]
    rw [frequencyDerivative,hf.fderiv_eq,hc.fderiv]
    simp only [add_apply,smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply,Function.comp_apply,frequencyDerivative,axis,phasePartial,wave,
      Set.indicator_of_mem (hs h)]
    linear_combination (Complex.exp (Complex.I * (φ z : ℂ)) *
      fderiv ℝ a z (0,EuclideanSpace.single j 1)) * Complex.I_sq
  have h' : z ∉ tsupport (osc Ω φ a) := fun hz => h (tsupport_mul_subset_right hz)
  rw [frequencyDerivative,frequencyDerivative,fderiv_of_notMem_tsupport ℝ h',
    fderiv_of_notMem_tsupport ℝ h,image_eq_zero_of_notMem_tsupport h]
  simp

def cutD (χ : E N → ℂ) (j : Fin N) (t : E N) :=
  fderiv ℝ χ t (EuclideanSpace.single j 1)

lemma cutD_smooth (hc : FrequencyCutoff χ) (j : Fin N) :
    ContDiff ℝ ∞ (cutD χ j) ∧ HasCompactSupport (cutD χ j) ∧
    FrequencyCutoff (χ + cutD χ j) := by
  have hd : ContDiff ℝ ∞ (cutD χ j) :=
    (contDiff_infty_iff_fderiv.mp hc.1).2.clm_apply contDiff_const
  have h : HasCompactSupport (cutD χ j) := hc.2.1.fderiv_apply ℝ _
  refine ⟨hd,h,hc.1.add hd,hc.2.1.add h,?_⟩
  have he : χ =ᶠ[𝓝 0] fun _ => 1 := hc.2.2
  filter_upwards [he.eventuallyEq_nhds] with t ht
  simp [cutD,ht.eq_of_nhds,ht.fderiv_eq]

def window (v : TestSpace U) (χ : E N → ℂ) (ε : ℝ) (z : E d × E N) :=
  χ (ε • z.2) * v z.1

lemma windowDeriv (v : TestSpace U) (hc : FrequencyCutoff χ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (window v χ ε) ∧ HasCompactSupport (window v χ ε) ∧
    ∀ j z, frequencyDerivative j (window v χ ε) z = ↑ε * window v (cutD χ j) ε z := by
  let F := ε • ContinuousLinearMap.snd ℝ (E d) (E N)
  refine ⟨(hc.1.comp F.contDiff).mul (v.contDiff.of_le (by simp) |>.comp contDiff_fst),?_,?_⟩
  · have hk : HasCompactSupport (fun t => χ (ε • t)) :=
      hc.2.1.comp_homeomorph (Homeomorph.smulOfNeZero ε hε.ne')
    apply HasCompactSupport.of_support_subset_isCompact (v.hasCompactSupport.isCompact.prod hk)
    intro z hz
    exact ⟨subset_tsupport _ (right_ne_zero_of_mul hz),subset_tsupport _ (left_ne_zero_of_mul hz)⟩
  intro j z
  have h₁ := ((hc.1.differentiable (by simp) (F z)).hasFDerivAt.comp z F.hasFDerivAt)
  have h₂ := ((v.contDiff.differentiable (by simp) z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ (E d) (E N)).hasFDerivAt)
  change fderiv ℝ ((χ ∘ F) * (v ∘ Prod.fst)) z (axis _ j) = _
  erw [(h₁.mul h₂).fderiv]
  simp [axis,F,window,cutD,Complex.real_smul]
  ring

end Lowering

namespace Lowering

variable {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {a b : E d × E N → ℂ} {g : Fin N → E d × E N → ℂ}
    {χ : E N → ℂ} {ε μ ν : ℝ}
open private wave weight waveInt compactPiece piece_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

def cut (χ : E N → ℂ) (ε : ℝ) (t : E N) := χ (ε • t)

lemma cutCont (hc : Continuous χ) (ε : ℝ) : Continuous (cut χ ε) :=
  hc.comp (continuous_id.const_smul ε)

lemma cutCompact (hk : HasCompactSupport χ) (hε : 0 < ε) : HasCompactSupport (cut χ ε) :=
  hk.comp_homeomorph (Homeomorph.smulOfNeZero ε hε.ne')

lemma byParts (v : TestSpace U) (hc : FrequencyCutoff χ) (hε : 0 < ε)
    (hp : IsPhase Ω φ) (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ Ω) (j : Fin N) :
    let G := fun z => wave Ω φ z * weight
      (fun y => ↑(phasePartial φ j y) * a y - Complex.I * frequencyDerivative j a y)
      (cut χ ε) v z
    Integrable G ∧ (∫ z, G z) =
      Complex.I * ↑ε * ∫ z, wave Ω φ z * weight a (cut (cutD χ j) ε) v z := by
  intro G
  have : Measure.IsAddHaarMeasure (volume : Measure (E d × E N)) :=
    inferInstanceAs (Measure.IsAddHaarMeasure ((volume : Measure (E d)).prod (volume : Measure (E N))))
  obtain ⟨hf,hk,hd⟩ := windowDeriv v hc hε
  have hg := oscSmooth hp ha hs
  let f := window v χ ε
  let g := osc Ω φ a
  let w := axis (E d) j
  have hi : Integrable (fun z => f z * fderiv ℝ g z w) :=
    (hf.continuous.mul ((hg.continuous_fderiv (by simp)).clm_apply continuous_const)
      ).integrable_of_hasCompactSupport hk.mul_right
  have hi' : Integrable (fun z => fderiv ℝ f z w * g z) :=
    (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hg.continuous
      ).integrable_of_hasCompactSupport (hk.fderiv_apply ℝ w).mul_right
  have hfg : Integrable (fun z => f z * g z) :=
    (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hk.mul_right
  have eq : G = fun z => -Complex.I * (f z * fderiv ℝ g z w) := by
    funext z
    change G z = -Complex.I * (f z * frequencyDerivative j (osc Ω φ a) z)
    rw [oscDerivative hp ha hs]
    simp only [G,f,window,cut,weight]
    rw [show ∀ x y z : ℂ, -Complex.I * (x * (Complex.I * y * z)) = y * (z * x) from
      fun x y z => by linear_combination -(x*y*z) * Complex.I_sq]
    ring
  rw [eq]
  refine ⟨hi.const_mul _,?_⟩
  rw [integral_const_mul,integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi' hi hfg
    (fun _ _ => hf.differentiable (by simp) _) (fun _ _ => hg.differentiable (by simp) _),
    neg_mul_neg,mul_assoc,← integral_const_mul (↑ε : ℂ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  change frequencyDerivative j (window v χ ε) z * osc Ω φ a z = _
  rw [hd]
  simp only [osc,Pi.mul_apply,window,weight,cut]
  ring

theorem pieceCorrection (v : TestSpace U) (hc : FrequencyCutoff χ) (hε : 0 < ε)
    (ha : Shells.data U Ω φ μ a) (hb : Shells.data U Ω φ ν b)
    (hg : ∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω ∧ Shells.data U Ω φ μ (g j))
    (he : b = a - correction φ g) :
    Shells.piece φ b (cut χ ε) 1 v = Shells.piece φ a (cut χ ε) 1 v -
      ∑ j, Complex.I * ↑ε * Shells.piece φ (g j) (cut (cutD χ j) ε) 1 v := by
  have h₁ := cutCont hc.1.continuous ε
  have h₂ := cutCompact hc.2.1 hε
  let F := fun (f : E d × E N → ℂ) z => wave Ω φ z * weight f (cut χ ε) v z
  let G := fun j => F (fun y => ↑(phasePartial φ j y) * g j y -
    Complex.I * frequencyDerivative j (g j) y)
  have hG (j) : Integrable (G j) :=
    (byParts v hc hε ha.2.1.1 (hg j).1 (hg j).2.1 j).1
  have eq : F b = fun z => F a z - ∑ j, G j z := by
    funext z
    simp only [F,G,he,Pi.sub_apply,correction,weight,sub_mul,mul_sub,
      Finset.sum_mul,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [compactPiece hb h₁ h₂ v,compactPiece ha h₁ h₂ v]
  change phaseFactor d N * (∫ z, F b z) = _
  have hFa : Integrable (F a) := waveInt ha h₁ h₂ v
  rw [eq,integral_sub hFa (integrable_finsetSum Finset.univ fun j _ => hG j),
    integral_finsetSum _ (fun j _ => hG j),mul_sub,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨hu,hk,_⟩ := cutD_smooth hc j
  rw [compactPiece (hg j).2.2 (cutCont hu.continuous ε) (cutCompact hk hε) v,
    mul_left_comm (Complex.I * _)]
  exact congrArg (phaseFactor d N * ·) (byParts v hc hε ha.2.1.1 (hg j).1 (hg j).2.1 j).2

end Lowering

namespace Lowering

section
variable {d N : ℕ} {U : Opens (E d)} {Ω : Set (E d × E N)} {φ : E d × E N → ℝ}
    {a b : E d × E N → ℂ} {g : Fin N → E d × E N → ℂ}
    {χ : E N → ℂ} {ε μ ν : ℝ}
open private piece_sub from MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.JointExpansions.AN19.PhaseShells

lemma cutPiece (φ : E d × E N → ℝ) (a : E d × E N → ℂ) (χ : E N → ℂ)
    (ε : ℝ) (v : TestSpace U) :
    Shells.piece φ a (cut χ ε) 1 v =
      ∫ x, phaseCutoffKernel φ a χ ε x * v x := by
  simp only [Shells.piece,phaseCutoffKernel,cut,inv_one,one_smul]

/-- A derivative of the cutoff vanishes near zero. Adding it to the original
cutoff gives another admissible cutoff with the same distributional limit. -/
lemma edgeLimit (v : TestSpace U) (hc : FrequencyCutoff χ)
    (ha : Shells.data U Ω φ μ a) (j : Fin N) :
    Tendsto (fun ε : ℝ => Complex.I * ↑ε * Shells.piece φ a (cut (cutD χ j) ε) 1 v)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨K,hK,_⟩ := Shells.convergence ha
  have hχ := (cutD_smooth hc j).2.2
  have h := (hK _ hχ v).sub (hK _ hc v)
  have h0 := (Complex.continuous_ofReal.continuousWithinAt (x := 0)
    (s := Set.Ioi 0)).tendsto
  have hl := (h0.const_mul Complex.I).mul h
  rw [Complex.ofReal_zero,mul_zero,zero_mul] at hl
  apply hl.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hp : 0 < ε := hε
  have eq : cut (cutD χ j) ε = fun t => cut (χ + cutD χ j) ε t - cut χ ε t := by
    ext t; simp [cut]
  rw [eq,piece_sub ha (cutCont hχ.1.continuous ε) (cutCompact hχ.2.1 hp)
    (cutCont hc.1.continuous ε) (cutCompact hc.2.1 hp),cutPiece,cutPiece]

lemma sameLimit (v : TestSpace U) (hc : FrequencyCutoff χ)
    (ha : Shells.data U Ω φ μ a) (hb : Shells.data U Ω φ ν b)
    (hg : ∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω ∧ Shells.data U Ω φ μ (g j))
    (he : b = a - correction φ g) :
    Tendsto (fun ε : ℝ => Shells.piece φ a (cut χ ε) 1 v -
      Shells.piece φ b (cut χ ε) 1 v) (𝓝[>] 0) (𝓝 0) := by
  have h := tendsto_finsetSum Finset.univ (fun (j : Fin N) _ => edgeLimit v hc (hg j).2.2 j)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [pieceCorrection v hc (show 0 < ε from hε) ha hb hg he,sub_sub_cancel]

end

section
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {N : ℕ} {O : Opens Z} {Ω : Set (Z × E N)} {φ : Z × E N → ℝ}
  {μ : ℝ} {a b H : Z × E N → ℂ} {χ : E N → ℂ}

variable {d : ℕ} {g : Fin N → Z × E N → ℂ}
omit [FiniteDimensional ℝ Z] in
lemma corrVia (e : E d ≃L[ℝ] Z) (hp : IsPhase Ω φ)
    (hg : ∀ j, ContDiff ℝ ∞ (g j) ∧ tsupport (g j) ⊆ Ω) :
    (a - correction φ g) ∘ via e =
      a ∘ via e - correction (φ ∘ via e) (fun j => g j ∘ via e) := by
  funext z
  simp only [Function.comp_apply,Pi.sub_apply,correction]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have he := viaDeriv (N := N) (V := ⊤) e.contDiff.contDiffOn (q := z) trivial
  have hd : frequencyDerivative j (g j ∘ via e) z = frequencyDerivative j (g j) (via e z) := by
    unfold frequencyDerivative
    rw [(((hg j).1.differentiable (by simp) _).hasFDerivAt.comp z he).fderiv]
    simp [axis]
  rw [hd]
  by_cases h : via e z ∈ tsupport (g j)
  · rw [phasePartial_pull (V := ⊤) e.contDiff.contDiffOn hp ⟨trivial,(hg j).2 h⟩]
  rw [image_eq_zero_of_notMem_tsupport h,mul_zero,mul_zero]

variable [MeasureSpace Z] [BorelSpace Z] [Measure.IsAddHaarMeasure (volume : Measure Z)]
    {K : LocalKernel O} {m : ℝ}
/-- Integration by parts preserves the tested limit for every frequency cutoff. -/
theorem lower (ha : phaseRepresentation O Ω φ m a K)
    (hz : ∀ z ∈ criticalSet Ω φ, Tendsto (fun r : ℝ =>
      (r ^ (-phaseOrder (Module.finrank ℝ Z) N m)) • a (z.1,r • z.2)) atTop (𝓝 0)) :
    ∃ b, phaseRepresentation O Ω φ (m-1) b K := by
  obtain ⟨g,hg,hl,hb⟩ := decompose ha.2.1 ha.1 ha.2.2.2.1 ha.2.2.1 hz
  have ord : phaseOrder (Module.finrank ℝ Z) N (m-1) =
      phaseOrder (Module.finrank ℝ Z) N m - 1 := by unfold phaseOrder; ring
  rw [← ord] at hb
  refine ⟨a - correction φ g,ha.1,ha.2.1,hl,hb,?_⟩
  intro χ hχ v
  by_cases hn : N = 0
  · have h : correction φ g = 0 := by
      subst N
      ext z; simp [correction]
    rw [h,sub_zero]
    exact ha.2.2.2.2 χ hχ v
  let d := Module.finrank ℝ Z
  have dim : Module.finrank ℝ (E d) = Module.finrank ℝ Z := by simp [E,d]
  obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq dim
  obtain ⟨c,hc,hm⟩ := volumeScale e
  obtain ⟨T,hT⟩ := linearTests O e
  let w := T v
  have hG (j) : ContDiff ℝ ∞ (g j ∘ via e) ∧ tsupport (g j ∘ via e) ⊆ via e ⁻¹' Ω ∧
      Shells.data (preOpen O e) (via e ⁻¹' Ω) (φ ∘ via e)
        (phaseOrder (Module.finrank ℝ Z) N m) (g j ∘ via e) := by
    have hd : ContDiff ℝ ∞ (via (N := N) e) :=
      (e.contDiff.comp contDiff_fst).prodMk contDiff_snd
    exact ⟨(hg j).1.comp hd,(tsupport_comp_subset_preimage _ hd.continuous).trans
      (Set.preimage_mono (hg j).2.1),euclideanData e hn ha.1 ha.2.1 (hg j).2.2.1 (hg j).2.2.2⟩
  have hu := sameLimit w hχ (euclideanData e hn ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1)
    (euclideanData e hn ha.1 ha.2.1 hl hb) hG
    (corrVia e ha.2.1.1 (fun j => ⟨(hg j).1,(hg j).2.1⟩))
  have eq (f : Z × E N → ℂ) (ε : ℝ) :
      Shells.piece (φ ∘ via e) (f ∘ via e) (cut χ ε) 1 w =
        (↑c : ℂ) * (∫ x, phaseCutoffKernel φ f χ ε x * v x) := by
    have h' : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    have he := h'.integral_map (μ := volume) (fun x => phaseCutoffKernel φ f χ ε x * v x)
    rw [hm,integral_smul_measure,ENNReal.toReal_ofReal hc.le,Complex.real_smul] at he
    rw [he,cutPiece]
    apply integral_congr_ae
    filter_upwards with x
    simp only [phaseCutoffKernel,dim,w,hT,Function.comp_apply,via]
  have h := (ha.2.2.2.2 χ hχ v).sub (hu.const_mul (↑c : ℂ)⁻¹)
  rw [mul_zero,sub_zero] at h
  apply h.congr'
  filter_upwards with ε
  simp only [ite_eq_right hn]
  rw [eq,eq,← mul_sub,inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hc.ne'),
    sub_sub_cancel]

end
end Lowering

theorem kernelOrder_conditional
    (reduce : SliceExpected.chartReduction) (smooth : SliceExpected.nearSmooth)
    (stationary : Expected.stationaryContribution) (tail : TailsExpected.tails) :
    Expected.kernelOrder := by
  have pr : Expected.principal := principal_conditional reduce smooth stationary tail
  intro Z _ _ _ _ _ _ N O Ω φ m a a₀ K ha ht
  let vanishes := ∀ q ∈ criticalSet Ω φ, a₀ q = 0
  let lower := ∃ b, phaseRepresentation O Ω φ (m-1) b K
  have down : vanishes → lower := by
    intro hz
    apply Lowering.lower ha
    intro z h
    rw [← hz z h]
    exact ht z h.1
  have up (hi : Set.InjOn (phaseLift φ) (criticalSet Ω φ)) : lower → vanishes := by
    rintro ⟨b,hb⟩ q hq
    obtain ⟨b₀,tb⟩ := leadingExists hb
    exact (Detection.isolated pr ha ht hb tb hi hi hq hq.1).2 rfl
  refine ⟨down,up,?_,?_⟩
  · intro A σ hs
    obtain ⟨hc,_,hf⟩ := A.formula pr ha ht
    constructor
    · intro hz
      apply down
      intro q hq
      obtain ⟨p,hp,rfl⟩ := hc _ hq
      have h := (hf σ hs p hp).symm.trans (hz p hp)
      rw [Frame.linear] at h
      exact (mul_eq_zero.mp h).resolve_left (A.frame p hp).ne
    intro hl p hp
    rw [hf σ hs p hp,up (A.liftInjective ha.2.1.1) hl _ (A.critical ha.2.1.1 hp),
      Frame.linear,mul_zero]
  intro P hP hc hv q hq
  obtain ⟨Γ,hg,b,L,hl,A⟩ := localizeAt ha hP hc hq
  refine ⟨Γ,hg,b,L,hl,A,Lowering.lower hl.2.2.1 ?_⟩
  intro z hz
  have h := ht z (hl.1 hz.1)
  rw [hv z ⟨hg hz.1,hz.2⟩] at h
  obtain ⟨ρ,_,he,_⟩ := hl.2.2.2.2
  apply squeeze_zero_norm' _ (tendsto_zero_iff_norm_tendsto_zero.mp h)
  filter_upwards with r
  rw [(he _).2,smul_comm,norm_smul,Real.norm_of_nonneg (he _).1.1]
  exact mul_le_of_le_one_left (norm_nonneg _) (he _).1.2

end JointExpansions.AN19.Principal

theorem _root_.«JointExpansions».«AN19».«Principal».«intrinsic» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«intrinsic» :=
  @_root_.«JointExpansions».«AN19».«Principal».«intrinsic_conditional»
theorem _root_.«JointExpansions».«AN19».«Principal».«kernelOrder» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«kernelOrder» :=
  @_root_.«JointExpansions».«AN19».«Principal».«kernelOrder_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«chartReduction») (@_root_.«JointExpansions».«AN19».«Principal».«nearSmooth») (@_root_.«JointExpansions».«AN19».«Principal».«stationaryContribution») (@_root_.«JointExpansions».«AN19».«Principal».«tails»)
theorem _root_.«JointExpansions».«AN19».«Principal».«localPrincipal» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«localPrincipal» :=
  @_root_.«JointExpansions».«AN19».«Principal».«localPrincipal_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«chartReduction») (@_root_.«JointExpansions».«AN19».«Principal».«nearSmooth») (@_root_.«JointExpansions».«AN19».«Principal».«stationaryContribution») (@_root_.«JointExpansions».«AN19».«Principal».«tails»)
theorem _root_.«JointExpansions».«AN19».«Principal».«overlap» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«overlap» :=
  @_root_.«JointExpansions».«AN19».«Principal».«overlap_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«chartReduction») (@_root_.«JointExpansions».«AN19».«Principal».«nearSmooth») (@_root_.«JointExpansions».«AN19».«Principal».«stationaryContribution») (@_root_.«JointExpansions».«AN19».«Principal».«tails»)
theorem _root_.«JointExpansions».«AN19».«Principal».«principal» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«principal» :=
  @_root_.«JointExpansions».«AN19».«Principal».«principal_conditional» (@_root_.«JointExpansions».«AN19».«Principal».«chartReduction») (@_root_.«JointExpansions».«AN19».«Principal».«nearSmooth») (@_root_.«JointExpansions».«AN19».«Principal».«stationaryContribution») (@_root_.«JointExpansions».«AN19».«Principal».«tails»)
theorem _root_.«JointExpansions».«AN19».«Principal».«transitions» : _root_.«JointExpansions».«AN19».«Principal».«Expected».«transitions» :=
  @_root_.«JointExpansions».«AN19».«Principal».«transitions_conditional»
