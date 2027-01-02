import MathGenome.Internal.LinearPDE.P201.Potential.BallGreen
import MathGenome.Internal.LinearPDE.P201.Potential.GreenConstruction
import MathGenome.Internal.LinearPDE.P201.Elliptic.BallSchauderSolvability
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathGenome.Internal.LinearPDE.P201.Potential.WeakHarmonicBoundary
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SubcriticalEmbeddings
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.InteriorLp
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.SmallDirichlet

noncomputable section
open MeasureTheory P201Specs IndexGeometry.GEO12.InteriorLp Filter
open scoped ENNReal
namespace IndexGeometry.GEO12.SmallDirichlet

variable {r m : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {Ω : Domain 4}

instance finiteBall : IsFiniteMeasure μ :=
  ⟨by simp only [μ, domainMeasure, Measure.restrict_apply_univ]
      exact measure_ball_lt_top⟩

theorem low_le_high : low ≤ high := ENNReal.ofReal_le_ofReal (by norm_num)

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/- Lower the exponent on the full weak derivative tuple. Continuity in the sum norm also transports the closure defining zero trace. -/
def lower (hpq : p ≤ q) (u : W ℝ ball m q) : W ℝ ball m p := by
  let h (a) : MemLp (u.val a) p μ := (Lp.memLp _).mono_exponent hpq
  let v : P102.U4.SobolevTuple ℝ ball m p := WithLp.toLp 1 fun a => (h a).toLp _
  have hv (a) : ⇑(v a) =ᵐ[μ] ⇑(u.val a) := (h a).coeFn_toLp
  refine ⟨v, (P102.U4.mem_sobolevSubmodule_iff ball m p v).mpr ?_⟩
  intro a φ
  have hu := (P102.U4.mem_sobolevSubmodule_iff ball m q u.val).mp u.property a φ
  simp only [P102.U4.lpTestPairing_eq_integral] at hu ⊢
  exact (integral_congr_ae ((hv a).mul (EventuallyEq.rfl (f := ⇑φ)))).trans
    (hu.trans (congrArg (fun z => (-1 : ℝ)^a.val.card * z)
      (integral_congr_ae ((hv (P102.U4.zeroSobolevIndex 4 m)).mul
        (EventuallyEq.rfl (f := ⇑(P102.U4.testPartialWord ball (a.val.sort (· ≤ ·)) φ))))).symm))

theorem lower_ae (hpq : p ≤ q) (u : W ℝ ball m q) (a) : ⇑((lower hpq u).val a) =ᵐ[μ] ⇑(u.val a) :=
  ((Lp.memLp (u.val a)).mono_exponent hpq).coeFn_toLp


theorem lower_continuous (hpq : p ≤ q) (hq : q ≠ ∞) : Continuous (lower (m := m) hpq) := by
  let D := μ Set.univ ^ (1 / p.toReal - 1 / q.toReal)
  have hd : D ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) (ne_top_of_le_ne_top hq hpq))
      (ENNReal.toReal_mono hq hpq))) (measure_ne_top _ _)
  apply LipschitzWith.continuous (K := D.toNNReal)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm, dist_eq_norm, P102.U4.sobolev_norm, P102.U4.sobolev_norm,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  change ‖(lower hpq u).val a - (lower hpq v).val a‖ ≤ _ * ‖u.val a - v.val a‖
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae ((Lp.coeFn_sub _ _).trans
    (((lower_ae hpq u a).sub (lower_ae hpq v a)).trans (Lp.coeFn_sub _ _).symm))]
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    (Lp.aestronglyMeasurable (u.val a - v.val a))
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (Lp.memLp (u.val a - v.val a)).ne hd) h
  rw [ENNReal.toReal_mul, mul_comm] at H
  exact H

theorem lower_first (hpq : p ≤ q) (hq : q ≠ ∞) (v : P102.U4.SobolevZero ℝ ball 1 q) :
    lower hpq v.val ∈ P102.U4.sobolevZeroSubmodule ℝ ball 1 p := by
    refine (lower_continuous (m := 1) hpq hq).closure_preimage_subset
      (P102.U4.smoothSobolevSubmodule ℝ ball 1 p : Set _) ?_
    have hmem : v.val ∈ closure ( (P102.U4.smoothSobolevSubmodule ℝ ball 1 q : Set _)) := v.property
    refine closure_mono ?_ hmem
    rintro w ⟨φ,hφ⟩
    refine ⟨φ, ?_⟩
    change P102.U4.testToDomainLp ball q φ = w.val _ at hφ
    apply Lp.ext
    have he : ⇑(P102.U4.testToDomainLp ball p φ) =ᵐ[μ] ⇑φ :=
      MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    have he' : ⇑(P102.U4.testToDomainLp ball q φ) =ᵐ[μ] ⇑φ :=
      MemLp.coeFn_toLp (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    rw [hφ] at he'
    exact he.trans (he'.symm.trans (lower_ae hpq w _).symm)
theorem lower_zero {u : Fields r high} (hu : ZeroTrace u) :
    ZeroTrace (fun k => lower low_le_high (u k)) := by
  intro k
  obtain ⟨v,hv⟩ := hu k
  refine ⟨⟨lower low_le_high v.val,lower_first low_le_high ENNReal.ofReal_ne_top v⟩, Lp.ext ?_⟩
  have e := lower_ae low_le_high v.val (P102.U4.zeroSobolevIndex 4 1)
  change _ =ᵐ[μ] ⇑(P102.U4.sobolevUnderlying v.val) at e
  rw [hv] at e
  exact e.trans (lower_ae low_le_high (u k) d0).symm

theorem compatible_of_inverse {L : System Ω r} {t C : ℝ}
    {A : Forces r low →L[ℝ] Fields r low} {B : Forces r high →L[ℝ] Fields r high}
    (ha : InverseAt L t C A) (hb : InverseAt L t C B) : Compatible A B := by
  intro f g hfg
  have h := (hb.2 g _).mpr rfl
  have he : A f = fun k => lower low_le_high (B g k) := by
    apply (ha.2 f _).mp
    refine ⟨lower_zero h.1, fun k => ?_⟩
    have hall := ae_all_iff.mpr fun l => ae_all_iff.mpr (lower_ae low_le_high (B g l))
    filter_upwards [hall, h.2 k, hfg k] with x hx eq e
    simp only [hx, eq, e]
  rw [he]
  exact fun k => lower_ae low_le_high (B g k) d0

/- An a.e. formula for a single output component, with an operator norm bound. -/
def Row (K : ℝ) (F : Fields r p → X → ℝ) : Prop :=
  ∃ T : Fields r p →L[ℝ] P201Specs.Lp ℝ ball p, ‖T‖ ≤ K ∧
    ∀ u, ⇑(T u) =ᵐ[μ] F u

theorem Row.add {A B : ℝ} {F G : Fields r p → X → ℝ}
    (hf : Row A F) (hg : Row B G) :
    Row (A+B) (fun u x => F u x + G u x) := by
  obtain ⟨T,hT,eT⟩ := hf
  obtain ⟨S,hS,eS⟩ := hg
  exact ⟨T+S, (norm_add_le T S).trans (add_le_add hT hS),
    fun u => (Lp.coeFn_add (T u) (S u)).trans ((eT u).add (eS u))⟩

theorem Row.sum {n : ℕ} {A : ℝ} {F : Fin n → Fields r p → X → ℝ}
    (hf : ∀ i, Row A (F i)) :
    Row (n * A) (fun u x => ∑ i, F i u x) := by
  choose T hT eT using hf
  refine ⟨∑ i, T i, (norm_sum_le Finset.univ T).trans ?_, fun u => ?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => hT i
  rw [sum_apply]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => T i u),
    ae_all_iff.mpr (fun i => eT i u)] with x hx hy
  exact hx.trans (Finset.sum_congr rfl fun i _ => hy i)

theorem rowTerm {A : ℝ} (hA : 0 ≤ A) (g : X → ℝ) (hg : ContinuousOn g ball)
    (hb : ∀ x ∈ ball, ‖g x‖ ≤ A) (k : Fin r) (a : P102.U4.SobolevIndex 4 2) :
    Row A (fun (u : Fields r p) x => g x * (u k).val a x) := by
  have h : MemLp g ∞ μ := MemLp.of_bound
    (hg.aestronglyMeasurable ball.isOpen.measurableSet) A
    ((ae_restrict_mem ball.isOpen.measurableSet).mono hb)
  let D : Fields r p →L[ℝ] P201Specs.Lp ℝ ball p :=
    ((PiLp.proj 1 _ a).comp (P102.U4.sobolevSubmodule ℝ ball 2 p).subtypeL).comp
      (ContinuousLinearMap.proj k)
  let T := (((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ p p) (h.toLp g)).comp D
  have he (u) : ⇑(T u) =ᵐ[μ] fun x => g x * (D u) x :=
    ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := p) (h.toLp g) (D u)).trans
      (h.coeFn_toLp.mul EventuallyEq.rfl)
  refine ⟨T,T.opNorm_le_bound hA (fun u => ?_),he⟩
  have hd : ‖D u‖ ≤ ‖u‖ :=
    (PiLp.norm_apply_le (u k).val a).trans (norm_le_pi_norm u k)
  refine le_trans (b := A * ‖D u‖) (Lp.norm_le_mul_norm_of_ae_le_mul ?_)
    (mul_le_mul_of_nonneg_left hd hA)
  filter_upwards [he u, ae_restrict_mem ball.isOpen.measurableSet] with x hx hxb
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb x hxb) (norm_nonneg _)

def errorTerm (L : System Ω r) (t : ℝ) (k : Fin r) (u : Fields r p) (x : X) :=
  (∑ i, ∑ j, ((if i = j then 1 else 0) - (L.a i j).val (t • x)) *
    (u k).val (d2 i j) x) +
  ∑ l, ((∑ i, (t * (L.b k l i).val (t • x)) * (u l).val (d1 i) x) +
    (t^2 * (L.c k l).val (t • x)) * (u l).val d0 x)

def count (r : ℕ) : ℝ := 16 + r * 5

theorem errorBound {U : Domain 4} (hU : U ≤ Ω) {M ρ t : ℝ} (hM : 0 ≤ M)
    (hρ : Metric.closedBall (0 : X) ρ ⊆ U) (h1 : ρ ≤ 1)
    (ht : 0 < t) (htρ : t ≤ ρ)
    {L : System Ω r} (hN : Normal L) (hb : L.BoundedOn U M) :
    ∃ E : Fields r p →L[ℝ] Forces r p, ‖E‖ ≤ count r * (M * ρ) ∧
      ∀ u k, ⇑(E u k) =ᵐ[μ] errorTerm L t k u := by
  have hx (x : X) (h : x ∈ ball) : t • x ∈ Metric.ball (0 : X) ρ := by
    change dist x 0 < 1 at h
    rw [dist_zero_right] at h
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_of_lt_one_right ht h).trans_le htρ
  have hsub := Metric.ball_subset_closedBall.trans hρ
  have hc (g : SmoothCoefficient ℝ Ω) : ContinuousOn (fun x : X => g.val (t • x)) ball :=
    g.property.continuousOn.comp (by fun_prop) fun x h => hU (hsub (hx x h))
  have hval {g : SmoothCoefficient ℝ Ω} (hg : JetBound U M g)
      (x : X) (h : x ∈ ball) : ‖g.val (t • x)‖ ≤ M := by
    simpa using hg _ (hsub (hx x h)) 0 (by decide)
  have ha := mul_nonneg hM (ht.le.trans htρ)
  have hmul {s : ℝ} (hs : 0 ≤ s) (hsρ : s ≤ ρ)
      {g : SmoothCoefficient ℝ Ω} (hg : JetBound U M g)
      (x : X) (h : x ∈ ball) : ‖s * g.val (t • x)‖ ≤ M * ρ := by
    rw [norm_mul, Real.norm_of_nonneg hs, mul_comm]
    exact mul_le_mul (hval hg x h) hsρ hs hM
  have row (k : Fin r) : Row (count r * (M * ρ)) (errorTerm (p := p) L t k) := by
    have e : count r * (M * ρ) =
        (4 : ℕ) * ((4 : ℕ) * (M * ρ)) + r * ((4 : ℕ) * (M * ρ) + M * ρ) := by
      unfold count; push_cast; ring
    rw [e]
    unfold errorTerm
    apply Row.add
    · apply Row.sum; intro i
      apply Row.sum; intro j
      apply rowTerm ha _ (continuousOn_const.sub (hc _))
      intro x h
      rw [← hN i j, Pi.sub_apply, norm_sub_rev]
      exact JetBound.oscillation (hb.1 i j) hU hM hsub (hx x h)
    · apply Row.sum; intro l
      apply Row.add
      · apply Row.sum; intro i
        exact rowTerm ha _ (continuousOn_const.mul (hc _))
          (hmul ht.le htρ (hb.2.1 k l i)) l (d1 i)
      · exact rowTerm ha _ (continuousOn_const.mul (hc _))
          (hmul (sq_nonneg t) ((show t^2 ≤ t by nlinarith [htρ.trans h1]).trans htρ) (hb.2.2 k l)) l d0
  choose T hT he using row
  have hpos : 0 ≤ count r * (M * ρ) := mul_nonneg (by unfold count; positivity) ha
  refine ⟨ContinuousLinearMap.pi T, ?_, fun u k => he k u⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hpos
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hpos (norm_nonneg u))).mpr
  exact fun k => (T k).le_of_opNorm_le (hT k) u

def Flat (u : Fields r p) (f : Forces r p) : Prop :=
  ZeroTrace u ∧ ∀ k, ∀ᵐ x ∂μ, -(∑ i, (u k).val (d2 i i) x) = f k x

theorem reduceFlat {L : System Ω r} {t : ℝ} {E : Fields r p →L[ℝ] Forces r p}
    (he : ∀ u k, ⇑(E u k) =ᵐ[μ] errorTerm L t k u)
    (f : Forces r p) (u : Fields r p) :
    Solves L t u f ↔ Flat u (f - E u) := by
  apply and_congr_right
  intro _
  apply forall_congr'
  intro k
  apply eventually_congr
  filter_upwards [he u k, Lp.coeFn_sub (f k) (E u k)] with x hx hs
  rw [Pi.sub_apply, hs, Pi.sub_apply, hx, eq_sub_iff_add_eq]
  simp only [errorTerm, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring_nf

theorem invertSmall {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : Y →L[ℝ] Y) (h : ‖T‖ ≤ 1/2) :
    ∃ V : Y →L[ℝ] Y, ‖V‖ ≤ 2 ∧ ∀ y z, V y = z ↔ z + T z = y := by
  have hu : IsUnit (1 + T) := by
    simpa using isUnit_one_sub_of_norm_lt_one (x := -T) (by rw [norm_neg]; linarith)
  obtain ⟨v,hv⟩ := hu
  let V : Y →L[ℝ] Y := ↑v⁻¹
  have hr (y : Y) : V y + T (V y) = y := by
    change ((1 + T) * V) y = y
    rw [← hv, show (v : Y →L[ℝ] Y) * V = 1 from v.val_inv]
    rfl
  refine ⟨V, V.opNorm_le_bound (by norm_num) ?_, ?_⟩
  · intro y
    have e : V y = y - T (V y) := eq_sub_iff_add_eq.mpr (hr y)
    have b := norm_sub_le y (T (V y))
    rw [← e] at b
    linarith [T.le_of_opNorm_le h (V y)]
  · intro y z
    constructor
    · rintro rfl
      exact hr y
    · rintro rfl
      change (V * (1 + T)) z = z
      rw [← hv, show V * (v : Y →L[ℝ] Y) = 1 from v.inv_val]
      rfl

/- Invert I + E S on the forcing space, where S solves the flat problem. -/
theorem perturb {U : Domain 4} (hU : U ≤ Ω) {M ρ t C : ℝ} (hM : 0 ≤ M)
    (hρ : Metric.closedBall (0 : X) ρ ⊆ U) (h1 : ρ ≤ 1)
    (ht : 0 < t) (htρ : t ≤ ρ)
    {L : System Ω r} (hN : Normal L) (hb : L.BoundedOn U M)
    (S : Forces r p →L[ℝ] Fields r p) (hs : ∀ f u, Flat u f ↔ S f = u)
    (hn : ‖S‖ ≤ C) (hsmall : count r * (M * ρ) * C ≤ 1/2) :
    ∃ A : Forces r p →L[ℝ] Fields r p, InverseAt L t (C * 2) A := by
  obtain ⟨E,hE,he⟩ := errorBound (p := p) hU hM hρ h1 ht htρ hN hb
  obtain ⟨V,hV,hi⟩ := invertSmall (E.comp S) ((E.opNorm_comp_le S).trans
    ((mul_le_mul hE hn (norm_nonneg S) ((norm_nonneg E).trans hE)).trans hsmall))
  refine ⟨S.comp V, (S.opNorm_comp_le V).trans
    (mul_le_mul hn hV (norm_nonneg V) ((norm_nonneg S).trans hn)), ?_⟩
  intro f u
  rw [reduceFlat he, hs, ContinuousLinearMap.comp_apply]
  constructor
  · intro e
    have h : V f = f - E u := (hi _ _).mpr (by
      rw [ContinuousLinearMap.comp_apply, e, sub_add_cancel])
    rwa [h]
  · rintro rfl
    have h := (hi f _).mp rfl
    rw [ContinuousLinearMap.comp_apply] at h
    rw [← eq_sub_iff_add_eq.mpr h]

def ScalarFlat (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ S : P201Specs.Lp ℝ ball p →L[ℝ] W ℝ ball 2 p, ∀ f u,
    ((∃ v : P102.U4.SobolevZero ℝ ball 1 p,
      P102.U4.sobolevUnderlying v.val = P102.U4.sobolevUnderlying u) ∧
      ∀ᵐ x ∂μ, -(∑ i, u.val (d2 i i) x) = f x) ↔ S f = u

theorem diagonal (h : ScalarFlat p) :
    ∃ S : Forces r p →L[ℝ] Fields r p, ∀ f u, Flat u f ↔ S f = u := by
  obtain ⟨S,hs⟩ := h
  refine ⟨ContinuousLinearMap.pi (fun k => S.comp (ContinuousLinearMap.proj k)), ?_⟩
  intro f u
  rw [funext_iff]
  change _ ↔ ∀ k, S (f k) = u k
  simp_rw [← hs]
  exact forall_and.symm

theorem smallDirichlet_of_flat (hl : ScalarFlat low) (hh : ScalarFlat high) :
    Specs.IndexGeometry.GEO12.SmallDirichlet.smallDirichlet := by
  intro r
  obtain ⟨A,ha⟩ := diagonal (r := r) hl
  obtain ⟨B,hb⟩ := diagonal (r := r) hh
  let C := ‖A‖ + ‖B‖ + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C * 2, by positivity, ?_⟩
  intro Ω U h0 hU M hM
  obtain ⟨s,hs,hsU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds h0)
  let D := count r * M * C + 1
  have hd : 0 < D := by unfold D count; positivity
  let ρ := min s (min 1 (1/2 / D))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hρ := (Metric.closedBall_subset_closedBall (show ρ ≤ s from min_le_left _ _)).trans hsU
  have h1 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have he : ρ * D ≤ 1/2 := (le_div_iff₀ hd).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hsmall : count r * (M * ρ) * C ≤ 1/2 := by unfold D at he; linarith
  refine ⟨ρ,hr,hρ,?_⟩
  intro L hN hL t ht htρ
  obtain ⟨S,hS⟩ := perturb hU hM hρ h1 ht htρ hN hL A ha
    (show ‖A‖ ≤ C by unfold C; linarith [norm_nonneg B]) hsmall
  obtain ⟨T,hT⟩ := perturb hU hM hρ h1 ht htρ hN hL B hb
    (show ‖B‖ ≤ C by unfold C; linarith [norm_nonneg A]) hsmall
  exact ⟨S,T,hS,hT,compatible_of_inverse hS hT⟩


abbrev Bulk (p : ℝ≥0∞) := P201Specs.Lp ℝ ball p
abbrev Second (p : ℝ≥0∞) [Fact (1 ≤ p)] := W ℝ ball 2 p

def includeIndex (a : P102.U4.SobolevIndex 4 1) : P102.U4.SobolevIndex 4 2 :=
  ⟨a.val, a.property.trans (by decide)⟩

def firstJet (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Second p →L[ℝ] W ℝ ball 1 p where
  toFun u := ⟨WithLp.toLp 1 (fun a => u.val (includeIndex a)), by
    apply (P102.U4.mem_sobolevSubmodule_iff ball 1 p _).mpr
    intro a φ
    exact (P102.U4.mem_sobolevSubmodule_iff ball 2 p _).mp u.property (includeIndex a) φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    apply Continuous.subtype_mk
    exact (PiLp.continuous_toLp 1 (fun _ : P102.U4.SobolevIndex 4 1 => Bulk p)).comp
      (continuous_pi fun a => (PiLp.continuous_apply 1 (fun _ : P102.U4.SobolevIndex 4 2 => Bulk p) (includeIndex a)).comp
        (continuous_subtype_val (p := fun u => u ∈ P102.U4.sobolevSubmodule ℝ ball 2 p)))

abbrev dirichletSpace (p : ℝ≥0∞) [Fact (1 ≤ p)] : Submodule ℝ (Second p) :=
  (P102.U4.sobolevZeroSubmodule ℝ ball 1 p).comap (firstJet p).toLinearMap

theorem dirichlet_iff (u : Second p) : u ∈ dirichletSpace p ↔
    ∃ v : P102.U4.SobolevZero ℝ ball 1 p,
      P102.U4.sobolevUnderlying v.val = P102.U4.sobolevUnderlying u := by
  constructor
  · exact fun h => ⟨⟨firstJet p u,h⟩,rfl⟩
  · rintro ⟨v,h⟩
    have e : v.val = firstJet p u := P102.U4.sobolevUnderlying_injective ball 1 p h
    change firstJet p u ∈ P102.U4.sobolevZeroSubmodule ℝ ball 1 p
    rw [← e]
    exact v.property

instance dirichletComplete : CompleteSpace (dirichletSpace p) := by
  have := P102.U4.sobolev_complete (𝕜 := ℝ) ball 2 p
  have : IsClosed (dirichletSpace p : Set (Second p)) :=
    (P102.U4.smoothSobolevSubmodule ℝ ball 1 p).isClosed_topologicalClosure.preimage
      (firstJet p).continuous
  exact IsClosed.completeSpace_coe

def negLap (p : ℝ≥0∞) [Fact (1 ≤ p)] : Second p →L[ℝ] Bulk p :=
  -(∑ i, (PiLp.proj 1 _ (d2 i i)).comp (P102.U4.sobolevSubmodule ℝ ball 2 p).subtypeL)

theorem negLap_ae (u : Second p) :
    ⇑(negLap p u) =ᵐ[μ] fun x => -(∑ i, u.val (d2 i i) x) := by
  rw [negLap, neg_apply, sum_apply]
  exact (Lp.coeFn_neg _).trans (Lp.coeFn_fun_finsetSum Finset.univ
    (fun i => u.val (d2 i i))).neg

theorem boundedInverse {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (T : Y →L[ℝ] Z) (hk : T.toLinearMap.ker = ⊥) (hr : T.toLinearMap.range = ⊤) :
    ∃ V : Z →L[ℝ] Y, ∀ f u, V f = u ↔ f = T u := by
  let V := ContinuousLinearEquiv.ofBijective T hk hr
  exact ⟨V.symm.toContinuousLinearMap, fun _ _ => V.symm_apply_eq⟩

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 800000 in
/- Apply the bounded inverse theorem with the closed Dirichlet subspace of W²ᵖ as domain. -/
theorem scalarFlat_of_bijective
    (hinj : ∀ u ∈ dirichletSpace p, negLap p u = 0 → u = 0)
    (hsurj : ∀ f : Bulk p, ∃ u ∈ dirichletSpace p, negLap p u = f) : ScalarFlat p := by
  let D := (dirichletSpace p).subtypeL
  let T := (negLap p).comp D
  have hker : T.toLinearMap.ker = ⊥ := by
    apply eq_bot_iff.mpr
    intro u hu
    exact Subtype.ext (hinj u.val u.property hu)
  have hr : T.toLinearMap.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro f
    obtain ⟨u,hu,e⟩ := hsurj f
    exact ⟨⟨u,hu⟩,e⟩
  obtain ⟨V,heq⟩ := @boundedInverse ↥(dirichletSpace p) (Bulk p) _ (Submodule.normedSpace (dirichletSpace p)) dirichletComplete _ _ _ T hker hr
  refine ⟨D.comp V, ?_⟩
  intro f u
  rw [← dirichlet_iff]
  change _ ↔ (V f).val = u
  constructor
  · rintro ⟨hu,he⟩
    have e : V f = ⟨u,hu⟩ := (heq _ _).mpr
      (Lp.ext ((negLap_ae u).trans he)).symm
    exact congrArg Subtype.val e
  · rintro rfl
    refine ⟨(V f).property, (negLap_ae _).symm.trans ?_⟩
    change ⇑(T (V f)) =ᵐ[μ] ⇑f
    rw [← (heq f _).mp rfl]

theorem negLap_distribution (u : Second p) :
    regularDistribution ball (negLap p u) =
      -distributionLaplacian (regularDistribution ball (P102.U4.sobolevUnderlying u)) := by
  have e (i : Fin 4) :
      distributionDerivative {i,i} (regularDistribution ball (P102.U4.sobolevUnderlying u)) =
        regularDistribution ball (u.val (d2 i i)) :=
    P102.U4.sobolev_derivative_distribution ball 2 p u (d2 i i)
  unfold distributionLaplacian
  simp_rw [e]
  ext φ
  rw [P102.U4.regularLp_pairing, negLap, neg_apply, sum_apply, map_neg, map_sum,
    neg_apply, sum_apply]
  exact congrArg Neg.neg (Finset.sum_congr rfl fun i _ =>
    (P102.U4.regularLp_pairing ball p (u.val (d2 i i)) φ).symm)

abbrev ZeroFirst (p : ℝ≥0∞) [Fact (1 ≤ p)] := P102.U4.SobolevZero ℝ ball 1 p
abbrev value (u : ZeroFirst p) := P102.U4.sobolevUnderlying u.val

def Weak (u : ZeroFirst p) (f : Bulk p) : Prop :=
  -distributionLaplacian (regularDistribution ball (value u)) = regularDistribution ball f

def ExtendsPoisson (u : ZeroFirst p) (f : Bulk p) : Prop :=
  ∃ (V : Domain 4) (v g : X → ℝ), P201Specs.Elliptic.LocalW2p.RelativelyCompactIn ball V ∧
    MemLp v p (domainMeasure V) ∧ MemLp g p (domainMeasure V) ∧
    v =ᵐ[μ] ⇑(value u) ∧ g =ᵐ[μ] ⇑f ∧
    -distributionLaplacian (regularDistribution V v) = regularDistribution V g

theorem upgrade {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {u : ZeroFirst (ENNReal.ofReal q)} {f : Bulk (ENNReal.ofReal q)}
    (hw : Weak u f) (he : ExtendsPoisson u f) :
    ∃ w ∈ dirichletSpace (ENNReal.ofReal q), negLap (ENNReal.ofReal q) w = f := by
  obtain ⟨V,v,g,hV,hv,hg,hu,_,eq⟩ := he
  obtain ⟨w,hw'⟩ := P201.Elliptic.LocalW2p.localRegularity 4 (by decide) q hq V v g
    (fun D h => hv.mono_measure (Measure.restrict_mono (Set.Subset.trans
      subset_closure h.2) le_rfl))
    (fun D h => hg.mono_measure (Measure.restrict_mono (Set.Subset.trans
      subset_closure h.2) le_rfl)) eq ball hV
  have e : P102.U4.sobolevUnderlying w = value u := Lp.ext (hw'.1.trans hu)
  refine ⟨w, (dirichlet_iff w).mpr ⟨u,e.symm⟩, ?_⟩
  apply P102.U4.regularLp_injective ball (ENNReal.ofReal q)
  exact (negLap_distribution w).trans (by rw [e]; exact hw)

theorem scalarFlat_of_weak {q : ℝ} (hq : 1 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    (hex : ∀ f : Bulk (ENNReal.ofReal q), ∃ u, Weak u f)
    (huniq : ∀ u : ZeroFirst (ENNReal.ofReal q), Weak u 0 → value u = 0)
    (hext : ∀ (u : ZeroFirst (ENNReal.ofReal q)) f, Weak u f → ExtendsPoisson u f) :
    ScalarFlat (ENNReal.ofReal q) := by
  apply scalarFlat_of_bijective
  · intro w hw h
    obtain ⟨u,hu⟩ := (dirichlet_iff w).mp hw
    have e : Weak u 0 := by
      unfold Weak value
      rw [hu, ← negLap_distribution, h]
    apply P102.U4.sobolevUnderlying_injective ball 2 (ENNReal.ofReal q)
    exact hu.symm.trans (huniq u e)
  · intro f
    obtain ⟨u,hu⟩ := hex f
    exact upgrade hq hu (hext u f hu)

open scoped NNReal Matrix.Norms.Elementwise
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem energyInclusion :
    ∃ J : H10 ℝ ball →L[ℝ] Bulk 4, ∀ u, ⇑(J u) =ᵐ[μ] ⇑(hZeroUnderlying ball u) := by
  have hc := P102.Sobolev.subcritical_zero 4 (by decide) 2 (by norm_num) (by norm_num)
  have he : P102.Sobolev.criticalExponent 4 2 = 4 := by
    apply NNReal.eq
    norm_num [P102.Sobolev.criticalExponent]
  simp only [he, ENNReal.coe_ofNat] at hc
  obtain ⟨_,h⟩ := hc
  obtain ⟨I,_,hi⟩ := (h ball ℝ).2
  let Z : H10 ℝ ball →L[ℝ] ZeroFirst 2 :=
    ⟨P201.Dirichlet.zeroToW ball, Continuous.subtype_mk
      ((hToW ℝ ball 1).continuous.comp continuous_subtype_val) _⟩
  exact ⟨I.comp Z, fun u => hi (Z u)⟩

omit [Fact (1 ≤ p)] in
theorem forcing (hp : low ≤ p) (f : Bulk p) :
    ∃ F : Hminus1 ℝ ball, ∀ u, F u = ∫ x, f x * hZeroUnderlying ball u x ∂μ := by
  have : ENNReal.HolderConjugate low 4 := by
    apply ENNReal.HolderConjugate.of_toReal
    norm_num [low]
    constructor <;> norm_num
  obtain ⟨J,hJ⟩ := energyInclusion
  have hf : MemLp f low μ := (Lp.memLp f).mono_exponent hp
  refine ⟨(((ContinuousLinearMap.mul ℝ ℝ).lpPairing μ low 4) (hf.toLp f)).comp J, ?_⟩
  intro u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  exact integral_congr_ae (hf.coeFn_toLp.mul (hJ u))

theorem energyLap (u : H ℝ ball 1) :
    negativeDivergenceDistribution ball (hGradient u) =
      -distributionLaplacian (regularDistribution ball (hUnderlying ball 1 u)) := by
  unfold negativeDivergenceDistribution distributionLaplacian
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have e : regularDistribution ball (fun x => hGradient u x i) =
      regularDistribution ball (hFirstDerivative u i) := by
    apply (P102.U4.regular_injectivity 4 ℝ ball _ _
      (locallyIntegrableOn_of_locallyIntegrable_restrict
        (((Lp.memLp (hGradient u)).eval_piLp i).locallyIntegrable (by norm_num)))
      (P102.U4.domainLp_locallyIntegrable ball 2 _)).mpr
    exact (P201.Dirichlet.gradient_ae ball u).mono fun x hx => congrArg (fun v : X => v i) hx
  have d : distributionDerivative {i} (regularDistribution ball (hUnderlying ball 1 u)) =
      regularDistribution ball (hFirstDerivative u i) :=
    P201.hilbertDerivativeDistribution ball 1 u ⟨{i}, by simp⟩
  rw [e, ← d]
  change P102.U4.distributionPartial {i} (P102.U4.distributionPartial {i} _) = _
  rw [← P102.U4.derivative_add 4 ℝ ball]
  rfl

/- Use the critical H₀¹ → L⁴ embedding to put the forcing in H⁻¹, solve variationally, and then lower the exponent. -/
theorem weak_exists (hp : low ≤ p) (hp2 : p ≤ 2) (f : Bulk p) :
    ∃ u, Weak u f := by
  obtain ⟨F,hF⟩ := forcing hp f
  obtain ⟨_,_,H⟩ := P201.Dirichlet.homogeneous (by decide : 1 ≤ 4) ball Metric.isBounded_ball
  obtain ⟨u,hu,_⟩ := H (fun _ => 1) (memLp_top_const _) 1 one_pos
    (P201.WeakHarmonicBoundary.identity_elliptic ball) F
  let w := P201.Dirichlet.zeroToW ball u
  let z : ZeroFirst p := ⟨lower hp2 w.val, lower_first hp2 (by norm_num) w⟩
  have e : regularDistribution ball (value z) = regularDistribution ball (hUnderlying ball 1 u.val) :=
    (P102.U4.regular_injectivity 4 ℝ ball _ _
      (P102.U4.domainLp_locallyIntegrable ball p _)
      (P102.U4.domainLp_locallyIntegrable ball 2 _)).mpr
      (lower_ae hp2 w.val (P102.U4.zeroSobolevIndex 4 1))
  refine ⟨z, ?_⟩
  unfold Weak
  rw [e, ← energyLap]
  ext φ
  obtain ⟨v,hv⟩ := P201.InteriorTesting.exists_test_class ball φ
  have hg := P201.InteriorTesting.smooth_gradient_ae ball v.val φ hv
  rw [P201.InteriorTesting.negativeDivergenceDistribution_pairing,
    P102.U4.regularLp_pairing, P102.U4.lpTestPairing_eq_integral]
  refine Eq.trans ?_ ((hu v).trans ((hF v).trans ?_))
  · refine Eq.trans ?_ (P201.WeakHarmonicBoundary.identity_energy ball u.val v.val).symm
    exact integral_congr_ae (hg.mono fun x hx =>
      congrArg (fun y : X => inner ℝ (hGradient u.val x) y) hx.symm)
  · rw [hv]
    exact integral_congr_ae (EventuallyEq.rfl.mul (P102.U4.testToDomainLp_ae ball 2 φ))

open P201.Elliptic.BallSchauderSolvability.KelvinCalculus

/- Kelvin reflection across the sphere handles the entire boundary in one chart. In four dimensions the solution and forcing carry powers 2 and 6, whose sum is the Jacobian exponent 8. -/
namespace Reflection
open Set
open scoped InnerProductSpace

theorem jac {x : X} (hx : x ≠ 0) :
    |(fderiv ℝ unitInversion x).det| = (‖x‖^8)⁻¹ := by
  let K := (ℝ ∙ (x - 0))ᗮ
  have h := EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx
  unfold unitInversion
  rw [h.fderiv]
  change |LinearMap.det ((1 / dist x 0)^2 • K.reflection.toLinearMap)| = _
  rw [LinearMap.det_smul, Submodule.det_reflection, abs_mul, abs_pow (-1 : ℝ), abs_neg,
    abs_one, one_pow, mul_one, dist_zero_right, one_div]
  simp [X, Space, P201.Space, ← pow_mul]

def punctured := {x : X | ‖x‖ < 1 ∧ x ≠ 0}
def exterior := {x : X | 1 < ‖x‖}
def collar := {x : X | 1 / 2 < ‖x‖ ∧ ‖x‖ < 1}

theorem image_punctured : unitInversion '' punctured = exterior := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy0⟩,rfl⟩
    change 1 < ‖unitInversion y‖
    rw [unitInversion_norm]
    exact one_lt_inv₀ (norm_pos_iff.mpr hy0) |>.mpr hy
  · intro h
    change 1 < ‖x‖ at h
    refine ⟨unitInversion x, ⟨?_,?_⟩, unitInversion_involutive _⟩
    · rw [unitInversion_norm]
      exact inv_lt_one_of_one_lt₀ h
    · rw [← norm_pos_iff, unitInversion_norm]
      exact inv_pos.mpr (zero_lt_one.trans h)

theorem inversion_deriv {s : Set X} (x : X) (hx : x ≠ 0) :
    HasFDerivWithinAt unitInversion (fderiv ℝ unitInversion x) s x :=
  ((EuclideanGeometry.hasFDerivAt_inversion (R := 1) hx).differentiableAt.hasFDerivAt).hasFDerivWithinAt

theorem inversion_inj (s : Set X) : InjOn unitInversion s :=
  (show Function.Involutive (unitInversion (n := 4)) from unitInversion_involutive).injective.injOn

theorem invert_integral (g : X → ℝ) :
    (∫ x in exterior, g x) = ∫ x in punctured, (‖x‖^8)⁻¹ * g (unitInversion x) := by
  have hm : MeasurableSet punctured := (measurableSet_lt continuous_norm.measurable
    measurable_const).inter (measurableSet_singleton (0 : X)).compl
  rw [← image_punctured, integral_image_eq_integral_abs_det_fderiv_smul volume hm
    (fun x h => inversion_deriv x h.2) (inversion_inj _) g]
  exact setIntegral_congr_fun hm fun x h => by rw [jac h.2, smul_eq_mul]


def shell := {x : X | 1 < ‖x‖ ∧ ‖x‖ < 2}

theorem image_collar : unitInversion '' collar = shell := by
  ext x
  constructor
  · rintro ⟨y,⟨hy,hy1⟩,rfl⟩
    have h : 0 < ‖y‖ := by linarith
    change 1 < ‖unitInversion y‖ ∧ ‖unitInversion y‖ < 2
    rw [unitInversion_norm, one_lt_inv₀ h, inv_lt_comm₀ h (by norm_num)]
    exact ⟨hy1, by linarith⟩
  · rintro ⟨hx,h2⟩
    have h : 0 < ‖x‖ := by linarith
    refine ⟨unitInversion x, ?_, unitInversion_involutive _⟩
    change 1/2 < ‖unitInversion x‖ ∧ ‖unitInversion x‖ < 1
    rw [unitInversion_norm, lt_inv_comm₀ (by norm_num) h]
    exact ⟨by norm_num; exact h2, inv_lt_one_of_one_lt₀ hx⟩

theorem invert_integrable {g : X → ℝ} (hg : Integrable g μ) :
    IntegrableOn (fun x => g (unitInversion x)) shell := by
  have hm : MeasurableSet collar := by unfold collar; measurability
  have h0 (x : X) (h : x ∈ collar) : x ≠ 0 :=
    norm_pos_iff.mp (lt_trans (by norm_num) h.1)
  rw [← image_collar, integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hm
    (fun x h => inversion_deriv x (h0 x h)) (inversion_inj _)]
  have hsub : collar ⊆ ball := fun x h => by
    change dist x 0 < 1
    rw [dist_zero_right]; exact h.2
  have hgc := hg.mono_measure (Measure.restrict_mono hsub le_rfl)
  have hd : IntegrableOn (fun x : X => (‖x‖^8)⁻¹ * g x) collar := by
    apply hgc.bdd_mul (c := ((1:ℝ)/2 ^ (8:ℕ))⁻¹) (by fun_prop)
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    apply le_of_eq_of_le (by rfl)
    exact inv_anti₀ (by positivity) (by rw [← one_div_pow]; gcongr; exact hx.1.le)
  exact hd.congr (by
    filter_upwards [ae_restrict_mem hm] with x hx
    rw [jac (h0 x hx), unitInversion_involutive, smul_eq_mul])

theorem invert_memLp (ht : p ≠ ∞) {g : X → ℝ} (hg : MemLp g p μ) :
    MemLp (fun x => g (unitInversion x)) p (volume.restrict shell) := by
  have h := invert_integrable (hg.integrable (Fact.out : 1 ≤ p))
  exact (integrable_norm_rpow_iff h.aestronglyMeasurable
    (ne_of_gt (zero_lt_one.trans_le (Fact.out : 1 ≤ p))) ht).mp
      (invert_integrable hg.integrable_norm_rpow')

def outer : Domain 4 := ⟨Metric.ball 0 2, Metric.isOpen_ball⟩

theorem compactIn : P201Specs.Elliptic.LocalW2p.RelativelyCompactIn ball outer := by
  change IsCompact (closure (Metric.ball (0 : X) 1)) ∧
    closure (Metric.ball (0 : X) 1) ⊆ Metric.ball 0 2
  rw [closure_ball _ one_ne_zero]
  exact ⟨isCompact_closedBall _ _, Metric.closedBall_subset_ball (by norm_num)⟩

theorem splitMeasure :
    domainMeasure outer = μ + volume.restrict shell := by
  have hm : MeasurableSet shell := by unfold shell; measurability
  have h : Disjoint (ball : Set X) shell := Set.disjoint_left.mpr fun x hx hy => by
    change dist x 0 < 1 at hx
    rw [dist_zero_right] at hx
    exact hx.not_ge hy.1.le
  rw [show μ = volume.restrict (ball : Set X) from rfl, ← Measure.restrict_union h hm]
  apply Measure.restrict_congr_set
  have ha : ∀ᵐ x : X, x ∉ Metric.sphere (0 : X) 1 := by
    exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using Measure.addHaar_sphere (volume : Measure X) (0 : X) 1)
  filter_upwards [ha] with x hx
  change (dist x 0 < 2) = ((dist x 0 < 1) ∨ (1 < ‖x‖ ∧ ‖x‖ < 2))
  rw [Metric.mem_sphere, dist_zero_right] at hx
  rw [dist_zero_right]
  exact propext (by rcases lt_or_gt_of_ne hx with h|h <;> simp [h,h.not_gt]; linarith)

def odd (m : ℕ) (g : X → ℝ) (x : X) :=
  if ‖x‖ < 1 then g x else -((‖x‖^m)⁻¹ * g (unitInversion x))

theorem odd_inside (m : ℕ) (g : X → ℝ) : odd m g =ᵐ[μ] g := by
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  change dist x 0 < 1 at hx
  rw [dist_zero_right] at hx
  exact ite_eq_left hx

theorem odd_memLp (ht : p ≠ ∞) {g : X → ℝ} (hg : MemLp g p μ) (n : ℕ) :
    MemLp (odd n g) p (domainMeasure outer) := by
  rw [splitMeasure]
  apply (hg.ae_eq (odd_inside n g).symm).add_measure
  have hm : MeasurableSet shell := by unfold shell; measurability
  have hi := invert_memLp ht hg
  have hx := ae_restrict_mem (μ := (volume : Measure X)) hm
  have e : odd n g =ᵐ[volume.restrict shell] fun x => -((‖x‖^n)⁻¹ * g (unitInversion x)) :=
    hx.mono fun x h => ite_eq_right (not_lt.mpr h.1.le)
  apply MemLp.ae_eq e.symm
  apply MemLp.neg (f := fun x => (‖x‖^n)⁻¹ * g (unitInversion x))
  apply hi.mono ((show Measurable (fun x : X => (‖x‖^n)⁻¹) by fun_prop).aestronglyMeasurable.mul
    hi.aestronglyMeasurable)
  filter_upwards [hx] with x h
  rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ h.1.le))

theorem invert_ae {g f : X → ℝ} (he : g =ᵐ[μ] f) :
    (fun x => g (unitInversion x)) =ᵐ[volume.restrict shell] fun x => f (unitInversion x) := by
  let N := {x : X | x ∈ ball ∧ x ≠ 0 ∧ g x ≠ f x}
  have hn : volume N = 0 := by
    have h := ae_iff.mp ((ae_restrict_iff' ball.isOpen.measurableSet).mp he)
    apply measure_mono_null _ h
    exact fun x hx hgf => hx.2.2 (hgf hx.1)
  have hnull := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (show DifferentiableOn ℝ unitInversion N from fun x h =>
      (inversion_deriv x h.2.1).differentiableWithinAt) hn
  apply (ae_restrict_iff' (show MeasurableSet shell by unfold shell; measurability)).mpr
  apply ae_iff.mpr
  apply measure_mono_null _ hnull
  intro x hx
  simp only [mem_ofPred_eq, not_forall] at hx
  obtain ⟨hs,hne⟩ := hx
  obtain ⟨y,hy,rfl⟩ := (show x ∈ unitInversion '' collar by rw [image_collar]; exact hs)
  rw [unitInversion_involutive] at hne
  refine ⟨y,⟨?_,norm_pos_iff.mp (lt_trans (by norm_num) hy.1),hne⟩,rfl⟩
  change dist y 0 < 1
  rw [dist_zero_right]; exact hy.2


theorem odd_boundary {v g : X → ℝ} (hv : ContinuousOn v outer)
    (he : v =ᵐ[domainMeasure outer] odd 2 g) :
    ∀ x ∈ frontier (ball : Set X), v x = 0 := by
  rw [splitMeasure] at he
  have hi : v =ᵐ[μ] g := (he.filter_mono (ae_mono (Measure.le_add_right le_rfl))).trans (odd_inside 2 g)
  have ho : v =ᵐ[volume.restrict shell] odd 2 g := he.filter_mono (ae_mono (Measure.le_add_left le_rfl))
  let S := {x : X | 1 ≤ ‖x‖ ∧ ‖x‖ < 2}
  have hs : shell ⊆ S := fun _ h => ⟨h.1.le,h.2⟩
  have hsub : S ⊆ (outer : Set X) := fun x h => by
    change dist x 0 < 2
    rw [dist_zero_right]; exact h.2
  have h0 (x : X) (h : x ∈ S) : x ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le h.1)
  have hc : ContinuousOn (fun x : X => -((‖x‖^2)⁻¹ * v (unitInversion x))) S := by
    apply ContinuousOn.neg
    apply ContinuousOn.mul
    · exact (continuous_norm.continuousOn.pow 2).inv₀ fun x h =>
        pow_ne_zero _ (norm_ne_zero_iff.mpr (h0 x h))
    apply hv.comp (fun x h => (inversion_deriv x (h0 x h)).continuousWithinAt)
    intro x hx
    change dist (unitInversion x) 0 < 2
    rw [dist_zero_right, unitInversion_norm]
    exact lt_of_le_of_lt (inv_le_one_of_one_le₀ hx.1) (by norm_num)
  have hopen : IsOpen shell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have heq : v =ᵐ[volume.restrict shell] fun x => -((‖x‖^2)⁻¹ * v (unitInversion x)) := by
    filter_upwards [ho, invert_ae hi, ae_restrict_mem hopen.measurableSet] with x hx hy hz
    rw [hx, odd, ite_eq_right hz.1.not_gt, hy]
  have e := Measure.eqOn_open_of_ae_eq heq hopen (hv.mono (hs.trans hsub)) (hc.mono hs)
  have hcl : S ⊆ closure shell := by
    have hshell : shell = (outer : Set X) ∩ (Metric.closedBall (0 : X) 1)ᶜ := by
      ext x
      simp [shell,outer,and_comm]
    rw [hshell]
    apply Set.Subset.trans _ outer.isOpen.inter_closure
    rw [closure_compl, interior_closedBall _ one_ne_zero]
    intro x h
    exact ⟨hsub h, by simpa using h.1⟩
  intro x hx
  change x ∈ frontier (Metric.ball (0 : X) 1) at hx
  rw [frontier_ball _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
  have eq := e.of_subset_closure (hv.mono hsub) hc hs hcl
    (show x ∈ S from ⟨hx.ge, by linarith⟩)
  simp [unitInversion_apply,hx] at eq
  linarith

/- A harmonic odd extension is smooth across the sphere by Weyl’s lemma. Its continuous representative vanishes there by inversion symmetry. -/
theorem odd_unique (ht : p ≠ ∞) (u : ZeroFirst p)
    (he : distributionLaplacian (regularDistribution outer (odd 2 (value u))) = 0) :
    value u = 0 := by
  obtain ⟨v,hv,hh,eq,_⟩ := P201.Weyl.weyl (by decide : 1 ≤ 4) outer _ he
  have hm := odd_memLp ht (Lp.memLp (value u)) 2
  have e := (P102.U4.regular_injectivity 4 ℝ outer _ _
    (hv.continuousOn.locallyIntegrableOn outer.isOpen.measurableSet)
    (locallyIntegrableOn_of_locallyIntegrable_restrict
      (hm.locallyIntegrable (Fact.out : 1 ≤ p)))).mp eq
  have hb := odd_boundary hv.continuousOn e
  have hs : (ball : Set X) ⊆ outer := subset_closure.trans compactIn.2
  have hz : P201Specs.MeanValues.IsHarmonic ball (fun _ => (0 : ℝ)) := by
    refine ⟨contDiffOn_const, fun x _ => ?_⟩
    have hzero (l : List (Fin 4)) : P102.U4.partialWord (fun _ => (0 : ℝ)) l = 0 := by
      induction l with
      | nil => rfl
      | cons i l ih => simp [P102.U4.partialWord, ih]; rfl
    simp [laplacian, multiPartial, P102.U4.multiPartial, hzero]
  have hvz := P201.ContinuousHarmonicLift.uniqueness (by decide : 2 ≤ 4) ball
    Metric.isBounded_ball 0 v (fun _ => (0 : ℝ))
    ⟨⟨hh.1.mono hs, fun x h => hh.2 x (hs h)⟩,hv.continuousOn.mono compactIn.2,
      fun z => hb z z.property⟩ ⟨hz,continuousOn_const,fun _ => rfl⟩
  apply Lp.ext
  have hi : v =ᵐ[μ] ⇑(value u) :=
    (e.filter_mono (ae_mono (Measure.restrict_mono hs le_rfl))).trans (odd_inside 2 _)
  filter_upwards [hi,ae_restrict_mem ball.isOpen.measurableSet,
    Lp.coeFn_zero ℝ p μ] with x hx h h0
  exact hx.symm.trans ((hvz (subset_closure h)).trans h0.symm)

def Reflects (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (u : ZeroFirst p) (f : Bulk p), Weak u f →
    -distributionLaplacian (regularDistribution outer (odd 2 (value u))) =
      regularDistribution outer (odd 6 f)

theorem scalar_of_reflection {a : ℝ} (ha : 1 < a) [Fact (1 ≤ ENNReal.ofReal a)]
    (h1 : low ≤ ENNReal.ofReal a) (h2 : ENNReal.ofReal a ≤ 2)
    (hr : Reflects (ENNReal.ofReal a)) : ScalarFlat (ENNReal.ofReal a) := by
  apply scalarFlat_of_weak ha (weak_exists h1 h2)
  · intro u hu
    apply odd_unique ENNReal.ofReal_ne_top u
    apply neg_eq_zero.mp
    rw [hr u 0 hu]
    have hz : odd 6 (0 : Bulk (ENNReal.ofReal a)) =ᵐ[domainMeasure outer] fun _ => 0 := by
      rw [splitMeasure]
      apply ae_add_measure_iff.mpr
      refine ⟨(odd_inside 6 _).trans (Lp.coeFn_zero _ _ _), ?_⟩
      filter_upwards [invert_ae (Lp.coeFn_zero ℝ (ENNReal.ofReal a) μ),
        ae_restrict_mem (show MeasurableSet shell by unfold shell; measurability)] with x hx hs
      rw [odd,ite_eq_right hs.1.not_gt, hx]; simp
    have hl := (odd_memLp ENNReal.ofReal_ne_top (Lp.memLp (0 : Bulk (ENNReal.ofReal a))) 6)
    ext φ
    rw [P102.U4.regular_pairing 4 ℝ outer _
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hl.locallyIntegrable Fact.out))]
    exact (integral_congr_ae (hz.mul (EventuallyEq.rfl (f := ⇑φ)))).trans (by simp)
  · intro u f hu
    exact ⟨outer, _, _, compactIn, odd_memLp ENNReal.ofReal_ne_top (Lp.memLp (value u)) 2,
      odd_memLp ENNReal.ofReal_ne_top (Lp.memLp f) 6, odd_inside _ _, odd_inside _ _, hr u f hu⟩

theorem main_of_reflection (hl : Reflects low) (hh : Reflects high) :
    Specs.IndexGeometry.GEO12.SmallDirichlet.smallDirichlet := by
  have h : high ≤ 2 := by norm_num [high, ENNReal.ofReal_le_iff_le_toReal]
  exact smallDirichlet_of_flat
    (scalar_of_reflection (a := 4/3) (by norm_num) le_rfl (low_le_high.trans h) hl)
    (scalar_of_reflection (a := 3/2) (by norm_num) low_le_high h hh)


open scoped Topology

def dual (n : ℕ) (φ : Test ℝ outer) (x : X) := (‖x‖^n)⁻¹ * φ (unitInversion x)

theorem dual_smooth (n : ℕ) (hn : n ≠ 0) (φ : Test ℝ outer) :
    ContDiff ℝ (⊤ : ℕ∞) (dual n φ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases h : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : X) (by norm_num : (0:ℝ) < 1/2)] with x hx
    rw [Metric.mem_ball,dist_zero_right] at hx
    by_cases hx0 : x = 0
    · subst x
      simp [dual,hn]
    have hne : unitInversion x ∉ tsupport ⇑φ := by
      intro hm
      have hh := φ.tsupport_subset hm
      change dist (unitInversion x) 0 < 2 at hh
      rw [dist_zero_right, unitInversion_norm, inv_lt_comm₀ (norm_pos_iff.mpr hx0)
        (by norm_num)] at hh
      linarith
    simp [dual, image_eq_zero_of_notMem_tsupport hne]
  have hi : ContDiffAt ℝ (⊤ : ℕ∞) unitInversion x :=
    contDiffAt_const.inversion contDiffAt_const contDiffAt_id h
  exact (((contDiffAt_norm ℝ h).pow n).inv (pow_ne_zero n (norm_ne_zero_iff.mpr h))).mul
    (φ.contDiff.contDiffAt.comp x hi)

theorem mul_integrable {f g : X → ℝ} (hf : Integrable f μ) (hg : Continuous g) :
    Integrable (fun x => f x * g x) μ := by
  obtain ⟨C,hC⟩ := compactIn.1.bddAbove_image hg.norm.continuousOn
  apply hf.mul_bdd (c := C) hg.aestronglyMeasurable
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  exact hC ⟨x, subset_closure hx, rfl⟩

theorem nonzero_ae : ∀ᵐ x : X, x ≠ 0 := ae_iff.mpr (by simp)

theorem aepunctured : punctured =ᵐ[volume] (ball : Set X) := by
  filter_upwards [nonzero_ae] with x hx
  change (‖x‖ < 1 ∧ x ≠ 0) = (dist x 0 < 1)
  simp [hx]

theorem odd_pair (ht : p ≠ ∞) (g : Bulk p) (φ : Test ℝ outer) {m n : ℕ}
    (hn : n ≠ 0) (hmn : n + m = 8) :
    (∫ x, odd m g x * φ x) = ∫ x, g x * (φ x - dual n φ x) ∂μ := by
  have hl := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((odd_memLp ht (Lp.memLp g) m).locallyIntegrable (Fact.out : 1 ≤ p))
  have hI : Integrable (fun x => odd m g x * φ x) volume := by
    simpa only [ContinuousLinearMap.mul_apply',mul_comm] using
      φ.integrable_bilin (ContinuousLinearMap.mul ℝ ℝ) hl
  have hfull : (ball : Set X) ∪ exterior =ᵐ[volume] Set.univ := by
    have hs : ∀ᵐ x : X, x ∉ Metric.sphere (0 : X) 1 :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using
        Measure.addHaar_sphere (volume : Measure X) (0 : X) 1)
    filter_upwards [hs] with x hx
    rw [Metric.mem_sphere,dist_zero_right] at hx
    change (dist x 0 < 1 ∨ 1 < ‖x‖) = True
    rw [dist_zero_right]
    exact eq_true (lt_or_gt_of_ne hx)
  have hd : Disjoint (ball : Set X) exterior := disjoint_left.mpr fun x hx hy => by
    change dist x 0 < 1 at hx
    rw [dist_zero_right] at hx
    exact hx.not_gt hy
  have hext : MeasurableSet exterior := by unfold exterior; measurability
  have hi := (Lp.memLp g).integrable (Fact.out : 1 ≤ p)
  simp_rw [mul_sub]
  rw [integral_sub (mul_integrable hi φ.continuous)
    (mul_integrable hi (dual_smooth n hn φ).continuous), ← setIntegral_univ (μ := volume),
    ← setIntegral_congr_set hfull, setIntegral_union hd hext hI.integrableOn hI.integrableOn,
    invert_integral, sub_eq_add_neg, ← integral_neg]
  congr 1
  · exact integral_congr_ae ((odd_inside m g).mul EventuallyEq.rfl)
  rw [setIntegral_congr_set aepunctured]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet,
    (nonzero_ae).filter_mono (ae_mono Measure.restrict_le_self)] with x hx h0
  change dist x 0 < 1 at hx
  rw [dist_zero_right] at hx
  have h : 1 < ‖unitInversion x‖ := by
    rw [unitInversion_norm]; exact (one_lt_inv₀ (norm_pos_iff.mpr h0)).mpr hx
  rw [odd,ite_eq_right h.not_gt,unitInversion_involutive,unitInversion_norm,inv_pow,
    inv_inv,dual, ← hmn, pow_add]
  have hn0 := norm_ne_zero_iff.mpr h0
  field_simp

/- The test vanishes at the boundary, but its normal derivative is unrestricted. -/
def Green (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∀ (u : ZeroFirst p) (f : Bulk p), Weak u f →
    ∀ ψ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → (∀ x, ‖x‖ = 1 → ψ x = 0) →
    -(∫ x, value u x * laplacian ψ x ∂μ) = ∫ x, f x * ψ x ∂μ

theorem reflects_of_green (ht : p ≠ ∞) (hG : Green p) : Reflects p := by
  intro u f hw
  ext φ
  let ψ := ⇑φ - dual 2 φ
  have hd := dual_smooth 2 (by decide) φ
  have hψ := hG u f hw ψ (φ.contDiff.sub hd) (by
    intro x hx
    simp [ψ,dual,unitInversion_apply,hx])
  have hu := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((odd_memLp ht (Lp.memLp (value u)) 2).locallyIntegrable (Fact.out : 1 ≤ p))
  have hf := locallyIntegrableOn_of_locallyIntegrable_restrict
    ((odd_memLp ht (Lp.memLp f) 6).locallyIntegrable (Fact.out : 1 ≤ p))
  change -(P201.distributionLaplacian (P201.regularDistribution outer (odd 2 (value u))) φ) =
    P201.regularDistribution outer (odd 6 f) φ
  rw [P201.GreenConstruction.regular_laplacian_pairing outer _ hu,
    P201.Weyl.regular_apply outer _ hf, odd_pair ht f φ (n := 2) (by decide) (by decide)]
  let Δφ := P201.BallGreen.testLaplacian φ
  have e : P201.laplacian φ = ⇑Δφ := (funext (P201.BallGreen.testLaplacian_apply φ)).symm
  rw [e, odd_pair ht (value u) Δφ (n := 6) (by decide) (by decide)]
  apply Eq.trans _ hψ
  apply congrArg Neg.neg
  apply integral_congr_ae
  filter_upwards [nonzero_ae.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
  congr 1
  have ha : ContDiffAt ℝ 2 φ x := φ.contDiff.contDiffAt.of_le (by simp)
  have hb : ContDiffAt ℝ 2 (dual 2 φ) x := hd.contDiffAt.of_le (by simp)
  have hk : laplacian (dual 2 φ) x = dual 6 Δφ x := by
    change laplacian (kelvinTransform φ) x = _
    rw [laplacian_kelvinTransform (by decide) hx (φ.contDiff.contDiffAt.of_le (by simp))]
    unfold dual
    rw [← e]
  have hh := P201.MeanValues.laplacian_bridge (⇑φ - dual 2 φ) x (ha.sub hb)
  rw [ha.laplacian_sub hb, ← P201.MeanValues.laplacian_bridge _ _ ha,
    ← P201.MeanValues.laplacian_bridge _ _ hb, hk] at hh
  exact (congrArg (· - dual 6 Δφ x) (congrFun e.symm x)).trans hh.symm

def cutoff (n : ℕ) (x : X) := Real.smoothTransition (n * (1 - ‖x‖^2) - 1)

theorem cutoff_smooth (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (cutoff n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub (ContDiff.norm_sq (𝕜 := ℝ) (f := fun x : X => x) contDiff_id))).sub contDiff_const : ContDiff ℝ (⊤ : ℕ∞)
    (fun x : X => (n : ℝ) * (1 - ‖x‖^2) - 1))

theorem cutoff_support (n : ℕ) : tsupport (cutoff n) ⊆ (ball : Set X) := by
  let s := {x : X | 1 ≤ (n : ℝ) * (1 - ‖x‖^2)}
  have hs : IsClosed s := isClosed_le continuous_const (by fun_prop)
  have hi : Function.support (cutoff n) ⊆ s := by
    intro x hx
    exact le_of_not_gt fun h => hx (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  apply (closure_minimal hi hs).trans
  intro x hx
  change dist x 0 < 1
  rw [dist_zero_right]
  by_contra! h
  have he : (n : ℝ) * (1 - ‖x‖^2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)
  exact (not_le_of_gt zero_lt_one) (le_trans hx he)

def approxTest (ψ : X → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (n : ℕ) : Test ℝ ball :=
  let h : tsupport (cutoff n * ψ) ⊆ (ball : Set X) :=
    (tsupport_mul_subset_left).trans (cutoff_support n)
  ⟨_,(cutoff_smooth n).mul hψ, compactIn.1.of_isClosed_subset (isClosed_tsupport _)
    (h.trans subset_closure),h⟩


def gap (x : X) := 1 - ‖x‖^2

theorem gap_smooth : ContDiff ℝ (⊤ : ℕ∞) gap := contDiff_const.sub (ContDiff.norm_sq (𝕜 := ℝ) (f := fun x : X => x) contDiff_id)

theorem gap_pos (x : X) (hx : x ∈ ball) : 0 < gap x := by
  change dist x 0 < 1 at hx
  rw [dist_zero_right] at hx
  unfold gap
  nlinarith [norm_nonneg x]

theorem cutoff_near {x : X} {n : ℕ} (h : 2 < (n : ℝ) * gap x) :
    cutoff n =ᶠ[𝓝 x] fun _ => 1 := by
  filter_upwards [(isOpen_lt continuous_const (continuous_const.mul
    gap_smooth.continuous)).mem_nhds h] with y hy
  change 2 < (n : ℝ) * gap y at hy
  exact Real.smoothTransition.one_of_one_le (show 1 ≤ (n : ℝ) * gap y - 1 by linarith)

theorem gradBound {ψ : X → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Metric.closedBall (0 : X) 1,
      ‖fderiv ℝ ψ x‖ ≤ C ∧ ‖ψ x‖ ≤ C := by
  let K := Metric.closedBall (0 : X) 1
  obtain ⟨A,hA⟩ := (isCompact_closedBall (0 : X) 1).bddAbove_image
    (hψ.continuous_fderiv (by simp)).norm.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0 : X) 1).bddAbove_image hψ.continuous.norm.continuousOn
  exact ⟨max 0 (max A B), le_max_left _ _,fun x hx =>
    ⟨le_max_of_le_right (le_max_of_le_left (hA ⟨x,hx,rfl⟩)),
      le_max_of_le_right (le_max_of_le_right (hB ⟨x,hx,rfl⟩))⟩⟩

theorem decay {ψ : X → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hz : ∀ x, ‖x‖ = 1 → ψ x = 0) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ x ∈ Metric.closedBall (0 : X) 1, ‖fderiv ℝ ψ x‖ ≤ C ∧ ‖ψ x‖ ≤ C)
    (x : X) (hx : x ∈ ball) : ‖ψ x‖ ≤ C * gap x := by
  have hxc := Metric.ball_subset_closedBall (show x ∈ Metric.ball (0 : X) 1 from hx)
  by_cases h : x = 0
  · simpa [h,gap] using (hb x hxc).2
  let y := ‖x‖⁻¹ • x
  have hn := norm_pos_iff.mpr h
  have hy : ‖y‖ = 1 := by
    rw [show y = _ from rfl, norm_smul, Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hyc : y ∈ Metric.closedBall (0 : X) 1 := by simpa using hy.le
  have he := (convex_closedBall (0 : X) 1).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hψ.differentiable (by simp) z) (fun z hz => (hb z hz).1) hyc hxc
  rw [hz y hy, sub_zero, norm_sub_rev] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ hc
  have heq : y - x = (1 - ‖x‖) • y := by
    rw [sub_smul, one_smul, show ‖x‖ • y = x by
      unfold y; rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]]
  change dist x 0 < 1 at hx
  rw [dist_zero_right] at hx
  rw [heq, norm_smul, hy, Real.norm_of_nonneg (sub_nonneg.mpr hx.le)]
  unfold gap; nlinarith

theorem cutoff_grad :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (n : ℕ) (x : X), x ∈ ball →
      gap x * ‖fderiv ℝ (cutoff n) x‖ ≤ A := by
  obtain ⟨B,hB,hb⟩ := gradBound gap_smooth
  have ht : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).bddAbove_image
    (ht.continuous_fderiv (by simp)).norm.continuousOn
  refine ⟨2 * |K| * B, by positivity, ?_⟩
  intro n x hx
  by_cases h : 2 < (n : ℝ) * gap x
  · rw [(cutoff_near h).fderiv_eq, fderiv_const_apply, norm_zero,mul_zero]
    positivity
  have hg := gap_pos x hx
  let f : X → ℝ := fun y => n * gap y - 1
  have hf : DifferentiableAt ℝ f x :=
    ((gap_smooth.differentiable (by simp) x).const_mul _).sub_const _
  have hi : f x ∈ Icc (-1) 1 := by
    unfold f; constructor <;> nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hk : ‖fderiv ℝ Real.smoothTransition (f x)‖ ≤ |K| :=
    (hK ⟨_,hi,rfl⟩).trans (le_abs_self _)
  change gap x * ‖fderiv ℝ (Real.smoothTransition ∘ f) x‖ ≤ _
  rw [fderiv_comp x (ht.differentiable (by simp) _) hf]
  apply le_trans (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) hg.le)
  have hdx : ‖fderiv ℝ f x‖ ≤ n * B := by
    unfold f
    rw [fderiv_sub_const, fderiv_const_mul (gap_smooth.differentiable (by simp) x), norm_smul,
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb x (Metric.ball_subset_closedBall hx)).1 (by positivity)
  calc
    _ ≤ gap x * (|K| * (n * B)) := by gcongr
    _ = (n * gap x) * |K| * B := by ring
    _ ≤ _ := by gcongr; exact le_of_not_gt h

/- The derivative of the shrinking cutoff can grow like the reciprocal of the distance to the boundary. The vanishing test supplies the compensating factor. -/
theorem approx_bound {ψ : X → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hz : ∀ x, ‖x‖ = 1 → ψ x = 0) :
    ∃ D : ℝ, ∀ (n : ℕ) (x : X), x ∈ ball →
      ‖approxTest ψ hψ n x‖ ≤ D ∧ ‖fderiv ℝ (approxTest ψ hψ n) x‖ ≤ D := by
  obtain ⟨A,hA,ha⟩ := cutoff_grad
  obtain ⟨C,hC,hc⟩ := gradBound hψ
  refine ⟨C + C * A, fun n x hx => ?_⟩
  have h := hc x (Metric.ball_subset_closedBall hx)
  have hb : ‖cutoff n x‖ ≤ 1 := by
    unfold cutoff
    rw [Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  constructor
  · change ‖cutoff n x * ψ x‖ ≤ _
    rw [norm_mul]
    exact ((mul_le_of_le_one_left (norm_nonneg _) hb).trans h.2).trans
      (le_add_of_nonneg_right (by positivity))
  change ‖fderiv ℝ (fun y => cutoff n y * ψ y) x‖ ≤ _
  rw [fderiv_fun_mul ((cutoff_smooth n).differentiable (by simp) x) (hψ.differentiable (by simp) x)]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hb).trans h.1) ?_
  apply (mul_le_mul_of_nonneg_right (decay hψ hz hC hc x hx) (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha n x hx) hC

theorem approx_local {ψ : X → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    {x : X} (hx : x ∈ ball) :
    ∀ᶠ n in atTop, ⇑(approxTest ψ hψ n) =ᶠ[𝓝 x] ψ := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 / gap x))] with n hn
  filter_upwards [cutoff_near ((div_lt_iff₀ (gap_pos x hx)).mp hn)] with y hy
  change cutoff n y * ψ y = ψ y
  rw [hy,one_mul]

theorem tendsto_pair (g : Bulk p) (F : ℕ → X → ℝ) (f : X → ℝ)
    (hc : ∀ n, Continuous (F n)) (D : ℝ) (hb : ∀ n x, x ∈ ball → ‖F n x‖ ≤ D)
    (he : ∀ x ∈ ball, ∀ᶠ n in atTop, F n x = f x) :
    Tendsto (fun n => ∫ x, g x * F n x ∂μ) atTop (𝓝 (∫ x, g x * f x ∂μ)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖g x‖ * D)
  · exact fun n => (Lp.aestronglyMeasurable g).mul (hc n).aestronglyMeasurable
  · exact ((Lp.memLp g).integrable (Fact.out : 1 ≤ p)).norm.mul_const _
  · intro n
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n x hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    exact tendsto_const_nhds.congr' ((he x hx).mono fun n hn => by simp only [hn])


abbrev grad (u : ZeroFirst p) (i : Fin 4) : Bulk p :=
  u.val.val ⟨{i}, by simp⟩

def part (ψ : X → ℝ) (i : Fin 4) (x : X) :=
  fderiv ℝ ψ x (P102.U4.coordinateVector 4 i)

/- The zero extension has no boundary distribution in its first derivatives. Only the first jet is extended by zero. -/
theorem ibp_test (u : ZeroFirst p) (i : Fin 4) (φ : Test ℝ (⊤ : Domain 4)) :
    (∫ x, grad u i x * part φ i x ∂μ) =
      -(∫ x, value u x * part (part φ i) i x ∂μ) := by
  let α : P102.U4.SobolevIndex 4 1 := ⟨{i}, by simp⟩
  let η := P102.U4.testPartialWord ⊤ [i] φ
  have hw := (P102.U4.mem_sobolevSubmodule_iff ⊤ 1 p _).mp
    (P102.U4.sobolevZero_zeroExtension_mem ball 1 p u) α η
  rw [P102.U4.lpTestPairing_eq_integral, P102.U4.lpTestPairing_eq_integral] at hw
  simp only [TopologicalSpace.Opens.coe_top,
    Measure.restrict_univ] at hw
  change (∫ x, P102.U4.lpZeroExtension ball p (grad u i) x * η x) =
    (-1 : ℝ) ^ α.val.card * ∫ x, P102.U4.lpZeroExtension ball p (value u) x *
      P102.U4.testPartialWord ⊤ (α.val.sort (· ≤ ·)) η x at hw
  rw [P102.U4.integral_lpZeroExtension_mul,P102.U4.integral_lpZeroExtension_mul] at hw
  simp only [α,Multiset.card_singleton, pow_one,neg_mul,one_mul,Multiset.sort_singleton,
    P102.U4.testPartialWord_coe,η] at hw
  exact hw

theorem ibp (u : ZeroFirst p) (i : Fin 4) (ψ : X → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    (∫ x, grad u i x * part ψ i x ∂μ) =
      -(∫ x, value u x * part (part ψ i) i x ∂μ) := by
  let χ : ContDiffBump (0 : X) := ⟨1,2,one_pos,by norm_num⟩
  let φ : Test ℝ (⊤ : Domain 4) :=
    ⟨⇑χ * ψ, χ.contDiff.mul hψ, χ.hasCompactSupport.mul_right, Set.subset_univ _⟩
  have he (x : X) (hx : x ∈ ball) : ⇑φ =ᶠ[𝓝 x] ψ := by
    filter_upwards [ball.isOpen.mem_nhds hx] with y hy
    change χ y * ψ y = ψ y
    rw [χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy),one_mul]
  apply Eq.trans _ ((ibp_test u i φ).trans _)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    unfold part
    rw [(he x hx).fderiv_eq]
  · apply congrArg Neg.neg
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    have h : part φ i =ᶠ[𝓝 x] part ψ i :=
      P102.U4.partialWord_eventuallyEq (he x hx) [i]
    exact congrArg (fun z : X →L[ℝ] ℝ => value u x * z (P102.U4.coordinateVector 4 i))
      h.fderiv_eq

def energy (u : ZeroFirst p) (ψ : X → ℝ) :=
  ∑ i, ∫ x, grad u i x * part ψ i x ∂μ

theorem energy_eq (u : ZeroFirst p) (ψ : X → ℝ) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    energy u ψ = -(∫ x, value u x * laplacian ψ x ∂μ) := by
  have hc (i : Fin 4) : Continuous (part (part ψ i) i) := by
    have H := P102.U4.partialWord_contDiffOn (⊤ : Domain 4)
      (N := 2) (hψ.of_le (by simp)).contDiffOn [i,i] 0 (by simp)
    exact continuousOn_univ.mp H.continuousOn
  have hl (x : X) : laplacian ψ x = ∑ i, part (part ψ i) i x := by
    simp [laplacian, multiPartial, P102.U4.multiPartial, Multiset.sort_cons,
      P102.U4.partialWord,part]
    rfl
  unfold energy
  simp_rw [ibp u _ ψ hψ,hl,Finset.mul_sum]
  rw [Finset.sum_neg_distrib, integral_finsetSum _ (fun i _ =>
    mul_integrable ((Lp.memLp (value u)).integrable (Fact.out : 1 ≤ p)) (hc i))]

theorem energy_test (u : ZeroFirst p) (f : Bulk p) (hw : Weak u f) (φ : Test ℝ ball) :
    energy u φ = ∫ x, f x * φ x ∂μ := by
  rw [energy_eq u _ φ.contDiff]
  have e := DFunLike.congr_fun hw φ
  change -(P201.distributionLaplacian (P201.regularDistribution ball (value u)) φ) =
    P201.regularDistribution ball f φ at e
  rw [P201.GreenConstruction.regular_laplacian_pairing ball _
    (P102.U4.domainLp_locallyIntegrable ball p _), P201.Weyl.regular_apply ball _
    (P102.U4.domainLp_locallyIntegrable ball p _)] at e
  have h : P201.laplacian φ = ⇑(P201.BallGreen.testLaplacian φ) :=
    (funext (P201.BallGreen.testLaplacian_apply φ)).symm
  rw [h, ← P102.U4.setIntegral_mul_test ball, ← P102.U4.setIntegral_mul_test ball f, ← h] at e
  exact e

/- Pass to the limit in the energy pairing, which uses only first derivatives of the approximating compact tests. -/
theorem green (p : ℝ≥0∞) [Fact (1 ≤ p)] : Green p := by
  intro u f hw ψ hψ hz
  obtain ⟨D,hD⟩ := approx_bound hψ hz
  let F := approxTest ψ hψ
  have hf : Tendsto (fun n => ∫ x, f x * F n x ∂μ) atTop (𝓝 (∫ x, f x * ψ x ∂μ)) :=
    tendsto_pair f (fun n => ⇑(F n)) ψ (fun n => (F n).continuous) D
      (fun n x hx => (hD n x hx).1)
      (fun x hx => (approx_local hψ hx).mono fun n hn => hn.eq_of_nhds)
  have hgrad : Tendsto (fun n => energy u (F n)) atTop (𝓝 (energy u ψ)) := by
    unfold energy
    apply tendsto_finsetSum
    intro i _
    let v := P102.U4.coordinateVector 4 i
    apply tendsto_pair (grad u i) (fun n => part (F n) i) (part ψ i) _ (D * ‖v‖)
    · intro n x hx
      exact ((fderiv ℝ (F n) x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hD n x hx).2 (norm_nonneg v))
    · intro x hx
      exact (approx_local hψ hx).mono fun n hn =>
        congrArg (fun z : X →L[ℝ] ℝ => z v) hn.fderiv_eq
    · intro n
      exact ((F n).contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [← energy_eq u ψ hψ]
  exact tendsto_nhds_unique (hgrad.congr' (Eventually.of_forall fun n =>
    energy_test u f hw (F n))) hf

end Reflection

theorem smallDirichlet : Specs.IndexGeometry.GEO12.SmallDirichlet.smallDirichlet :=
  Reflection.main_of_reflection
    (Reflection.reflects_of_green ENNReal.ofReal_ne_top (Reflection.green low))
    (Reflection.reflects_of_green ENNReal.ofReal_ne_top (Reflection.green high))


/-- In a fixed smooth chart, the common bounds required by the uniform theorem
are automatic after shrinking the neighbourhood. -/
theorem smoothSystem (L : System Ω r) (h0 : (0 : X) ∈ Ω) (hn : Normal L) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ Metric.closedBall (0 : X) ρ ⊆ Ω ∧
      ∀ t : ℝ, 0 < t → t ≤ ρ → PairAt L t C := by
  obtain ⟨s,hs,hsΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Ω.isOpen.mem_nhds h0)
  let U : Domain 4 := ⟨Metric.ball 0 s, Metric.isOpen_ball⟩
  have hU : U ≤ Ω := Metric.ball_subset_closedBall.trans hsΩ
  let J := (Fin 4 × Fin 4) ⊕ ((Fin r × Fin r × Fin 4) ⊕ (Fin r × Fin r))
  let g : J → SmoothCoefficient ℝ Ω :=
    Sum.elim (fun ij => L.a ij.1 ij.2)
      (Sum.elim (fun kli => L.b kli.1 kli.2.1 kli.2.2) (fun kl => L.c kl.1 kl.2))
  have bound (z : J × Fin 3) : ∃ A : ℝ, ∀ x ∈ Metric.closedBall (0 : X) s,
      ‖iteratedFDeriv ℝ z.2.val (g z.1).val x‖ ≤ A := by
    apply (isCompact_closedBall (0 : X) s).exists_bound_of_continuousOn
    intro x hx
    exact (((g z.1).property.contDiffAt (Ω.isOpen.mem_nhds (hsΩ hx))).continuousAt_iteratedFDeriv
      (by simp)).continuousWithinAt
  choose A hA using bound
  obtain ⟨M,hM⟩ := (Set.finite_range A).bddAbove
  have hB (j : J) : JetBound U (max 0 M) (g j) := by
    intro x hx m hm
    let z : J × Fin 3 := (j,⟨m,by omega⟩)
    exact (hA z x (Metric.ball_subset_closedBall hx)).trans
      ((hM (Set.mem_range_self z)).trans (le_max_right _ _))
  have hb : L.BoundedOn U (max 0 M) :=
    ⟨fun i j => hB (.inl (i,j)),fun k l i => hB (.inr (.inl (k,l,i))),
      fun k l => hB (.inr (.inr (k,l)))⟩
  obtain ⟨C,hC,h⟩ := smallDirichlet r
  obtain ⟨ρ,hρ,hsub,hsol⟩ := h Ω U (Metric.mem_ball_self hs) hU _ (le_max_left 0 M)
  exact ⟨C,ρ,hC,hρ,Set.Subset.trans hsub hU,hsol L hn hb⟩

end IndexGeometry.GEO12.SmallDirichlet
