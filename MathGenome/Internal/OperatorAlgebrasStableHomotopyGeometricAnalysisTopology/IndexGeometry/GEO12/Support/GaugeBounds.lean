import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces
import MathGenome.Internal.LinearPDE.P201.Elliptic.NewtonHessian
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.FourierSobolev.P102.Sobolev.CriticalMorreyEmbeddings
import MathGenome.Internal.FourierSobolev.P102.U4.ChainProduct
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.GaugeBounds
import MathGenome.Internal.FourierSobolev.P102.Sobolev.SubcriticalEmbeddings
import MathGenome.Internal.PC2GeometryTransportA056.A056.Regularity.DiskRellich
import Mathlib.MeasureTheory.Function.Holder

noncomputable section
open MeasureTheory P102.U4 P102.Sobolev
open scoped NNReal ENNReal
open IndexGeometry.GEO12.BoundaryHodge IndexGeometry.GEO12.GaugeBounds
namespace IndexGeometry.GEO12.Support.GaugeBounds
set_option maxHeartbeats 800000
variable {T : Type} [TopologicalSpace T] {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem orderZeroNorm (u : Scalar 0 p) : ‖u‖ = ‖sobolevUnderlying u‖ := by
  change ‖u.val‖ = _
  rw [PiLp.norm_eq_of_L1, Finset.sum_eq_single (zeroSobolevIndex 4 0)]
  · rfl
  · intro i _ hi
    exact False.elim (hi (Subtype.ext (Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero i.property))))
  · simp

theorem inclusion (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (h : 1 ≤ q) (h' : q < 4)
    [Fact (1 ≤ (criticalExponent 4 q : ℝ≥0∞))] :
    HasSobolevInclusion ℝ ball q (criticalExponent 4 q) := by
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨_,H⟩ := subcritical_lipschitz 3 (by decide) (P102.Fractional.geometryCoordinates 3)
    ball disk.isBoundedLipschitzOpen q h (by norm_num; exact h')
  exact (H ℝ).2

theorem mixedTriple (q : ℝ≥0) (hq : 1 ≤ q) (h4 : q < 4) :
    ENNReal.HolderTriple 4 (criticalExponent 4 q) q := by
  have hq0 : q ≠ 0 := (lt_of_lt_of_le zero_lt_one hq).ne'
  have hc : criticalExponent 4 q ≠ 0 := (lt_of_lt_of_le zero_lt_one
    (one_le_criticalExponent hq (by norm_num; exact h4 : q < ((4 : ℕ) : ℝ≥0)))).ne'
  constructor
  apply ENNReal.toReal_eq_toReal_iff' (by simp [hc]) (by simp [hq0]) |>.mp
  have hh : (q : ℝ) < 4 := by exact_mod_cast h4
  rw [ENNReal.toReal_add (by simp) (by simp [hc]), ENNReal.toReal_inv, ENNReal.toReal_inv, ENNReal.toReal_inv]
  have hpos : 0 < (q : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  norm_num [criticalExponent, NNReal.coe_sub h4.le]
  field_simp
  ring

def Mixed (p : ℝ≥0∞) [Fact (1 ≤ p)] : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : Scalar 1 2) (v : Scalar 1 p),
    ∃ f : DomainLp ℝ ball p, (f : X → ℝ) =ᵐ[μ]
      (fun x => sobolevUnderlying u x * sobolevUnderlying v x) ∧
      ‖f‖ ≤ K * ‖u‖ * ‖v‖

theorem mixed (q : ℝ≥0) [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 1 ≤ q) (h4 : q < 4) :
    Mixed q := by
  have : Fact (1 ≤ (criticalExponent 4 q : ℝ≥0∞)) :=
    ⟨by exact_mod_cast one_le_criticalExponent hq (by norm_num; exact h4 : q < ((4 : ℕ) : ℝ≥0))⟩
  have := mixedTriple q hq h4
  have : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
  have htwo : HasSobolevInclusion ℝ ball 2 4 := by
    have he : criticalExponent 4 2 = 4 := by norm_num [criticalExponent]; apply NNReal.eq; norm_num
    have : Fact (1 ≤ (criticalExponent 4 2 : ℝ≥0∞)) := ⟨by rw [he]; norm_num⟩
    simpa [he] using inclusion 2 (by norm_num) (by norm_num)
  obtain ⟨L,_,hL⟩ := htwo
  obtain ⟨R,_,hR⟩ := inclusion q hq h4
  let B := ContinuousLinearMap.mul ℝ ℝ
  refine ⟨‖B‖ * ‖L‖ * ‖R‖, by positivity, fun u v => ⟨B.holder q (L u) (R v), ?_, ?_⟩⟩
  · exact (B.coeFn_holder (r := (q : ℝ≥0∞)) (L u) (R v)).trans ((hL u).mul (hR v))
  · refine (B.norm_holder_apply_apply_le (r := (q : ℝ≥0∞)) (L u) (R v)).trans ?_
    calc
      _ ≤ ‖B‖ * (‖L‖ * ‖u‖) * (‖R‖ * ‖v‖) := by
        gcongr
        · exact L.le_opNorm u
        · exact R.le_opNorm v
      _ = _ := by ring

theorem sumBound {ι : Type} [Fintype ι] (f : ι → X → ℝ) (b : ι → ℝ)
    (h : ∀ i, ∃ u : DomainLp ℝ ball p, (u : X → ℝ) =ᵐ[μ] f i ∧ ‖u‖ ≤ b i) :
    ∃ u : DomainLp ℝ ball p, (u : X → ℝ) =ᵐ[μ] (fun x => ∑ i, f i x) ∧ ‖u‖ ≤ ∑ i, b i := by
  choose u hu hb using h
  refine ⟨∑ i, u i, (Lp.coeFn_fun_finsetSum _ u).trans ?_,
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hb i)⟩
  filter_upwards [ae_all_iff.mpr hu] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem component (a : Potential n p) (l : Fin n) (i : D) : ‖a l i‖ ≤ size a := by
  exact le_trans (Finset.single_le_sum (f := fun j => ‖a l j‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    (Finset.single_le_sum (f := fun k => ∑ j, ‖a k j‖)
      (fun _ _ => by positivity) (Finset.mem_univ l))

def weight (c : Bracket n) (l : Fin n) := ∑ u, ∑ v, ‖c l u v‖

theorem curlEstimate (c : Bracket n) (hm : Mixed p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {m : Metrics T} {t : T} {a : Potential n p} {d : Curl n p}
      {F : Tensor n p}, System m t c a d F → ∀ b : Potential n 2,
      (∀ l i, underlying (b l) i =ᵐ[μ] underlying (a l) i) →
      (∑ l, ∑ i, ∑ j, ‖d l i j‖) ≤ curvatureSize F + K * size b * size a := by
  obtain ⟨K,hK,h⟩ := hm
  refine ⟨(∑ l, ∑ _i : D, ∑ _j : D, weight c l) * K, by unfold weight; positivity, ?_⟩
  intro m t a d F hs b hb
  rw [mul_assoc _ K, mul_assoc]
  unfold curvatureSize
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  let f := fun (u v : Fin n) (x : X) => c l u v * (underlying (a u) i x * underlying (a v) j x)
  let B := K * size b * size a
  have H (u v : Fin n) : ∃ w : DomainLp ℝ ball p,
      (w : X → ℝ) =ᵐ[μ] f u v ∧ ‖w‖ ≤ ‖c l u v‖ * B := by
    obtain ⟨w,hw,hw'⟩ := h (b u i) (a v j)
    refine ⟨c l u v • w, (Lp.coeFn_smul _ _).trans ?_, ?_⟩
    · filter_upwards [hw,hb u i] with x hx he
      exact congrArg (c l u v * ·) (hx.trans (congrArg (· * underlying (a v) j x) he))
    · rw [norm_smul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      refine hw'.trans ?_
      unfold B
      exact mul_le_mul (mul_le_mul_of_nonneg_left (component b u i) hK) (component a v j)
        (norm_nonneg _) (mul_nonneg hK (by unfold size; positivity))
  obtain ⟨w,hw,hw'⟩ := sumBound (p := p) (fun u x => ∑ v, f u v x)
    (fun u => ∑ v, ‖c l u v‖ * B) (fun u => sumBound _ _ (H u))
  have he : sobolevUnderlying (d l i j) = F l i j - w := by
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_sub _ _).symm
    filter_upwards [hw, hs.2 l i j] with x hx hx'
    simp only [Pi.sub_apply, hx, hx', f, add_sub_cancel_right]
  rw [orderZeroNorm, he]
  refine (norm_sub_le _ _).trans (add_le_add le_rfl (hw'.trans ?_))
  simp only [← Finset.sum_mul, weight, B, mul_assoc]
  exact le_rfl

theorem absorb {x y z C K : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hC : 0 < C) (hK : 0 ≤ K)
    (hs : z < 1 / (2 * (C*K+1))) (h : x ≤ C * (y + K*z*x)) :
    x ≤ 2*C*y := by
  have hz' := (lt_div_iff₀ (by positivity : 0 < 2 * (C*K+1))).mp hs
  have he : C*K*z ≤ 1/2 := by linarith
  linarith [mul_le_mul_of_nonneg_right he hx]

theorem singleBound [CompactSpace T] (m : Metrics T) (c : Bracket n)
    (hp : 1 < p) (ht : p < ⊤) (hm : Mixed p) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ η ≤ δ, Bound m c p η C := by
  obtain ⟨C,hC,h⟩ := BoundaryHodge.regularity T m 0 p hp ht
  obtain ⟨K,hK,hk⟩ := curlEstimate (T := T) c hm
  refine ⟨C, 1 / (2 * (C*K+1)), hC, by positivity, ?_⟩
  intro η hη t a d F hs b hb hz
  obtain ⟨u,hu,hu'⟩ := h t n (fun l => underlying (a l)) (fun l => (d l,0)) hs.1
  have he : u = a := by
    funext l i
    exact sobolevUnderlying_injective ball 1 p (congrFun (hu l) i)
  subst u
  simp only [norm_zero, Finset.sum_const_zero, add_zero] at hu'
  apply absorb (by unfold size; positivity) (by unfold size; positivity) hC hK (hz.trans_le hη)
  exact hu'.trans (mul_le_mul_of_nonneg_left (hk hs b hb) hC.le)

theorem estimates : Specs.IndexGeometry.GEO12.GaugeBounds.estimates := by
  intro T _ _ m n c
  have hm : Mixed 2 := by
    have : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩
    simpa using mixed 2 (by norm_num) (by norm_num)
  obtain ⟨C,δ,hC,hδ,h⟩ := singleBound m c (by norm_num) (by norm_num) hm
  refine ⟨C,hC,?_⟩
  intro q _ hq h4
  have h1 : 1 < q := lt_trans (by norm_num) hq
  obtain ⟨C',δ',hC',hδ',h'⟩ := singleBound m c (by exact_mod_cast h1)
    ENNReal.coe_lt_top (mixed q h1.le h4)
  exact ⟨min δ δ',C',lt_min hδ hδ',hC',h _ (min_le_left _ _),h' _ (min_le_right _ _)⟩


/-- Work with fixed representatives as the integrability exponent changes. -/
def Regular (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : X → ℝ) : Prop :=
  ∃ w : Scalar k p, (sobolevUnderlying w : X → ℝ) =ᵐ[μ] f

theorem regularZero {f : X → ℝ} (h : MemLp f p μ) : Regular 0 p f := by
  have hb : InteriorLp.LpBound ball p (lpNorm f p μ) f := ⟨h,le_rfl⟩
  obtain ⟨w,hw,_⟩ := Patches.Flat.toSobolev hb.weakZero
  exact ⟨w,hw⟩

open scoped ContDiff in
def Equations (m : Metrics T) (t : T) (a : D → X → ℝ) (d : D → D → X → ℝ) : Prop :=
  (∀ i j : D, ∀ φ : X → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ (ball : Set X) →
    (∫ x, d i j x * φ x ∂μ) =
      ∫ x, (a i x * partialAt φ j x - a j x * partialAt φ i x) ∂μ) ∧
  ∀ φ : X → ℝ, ContDiff ℝ ∞ φ →
    (∫ x, m.density t x * (∑ i, ∑ j, m.inv t x i j * a j x * partialAt φ i x) ∂μ) = 0

theorem gain [CompactSpace T] {m : Metrics T} {t : T} {k : ℕ}
    {a : D → X → ℝ} {d : D → D → X → ℝ}
    (hp : 1 < p) (ht : p < ⊤) (h : Equations m t a d)
    (ha : ∀ i, MemLp (a i) p μ) (hd : ∀ i j, Regular k p (d i j)) :
    ∀ i, Regular (k+1) p (a i) := by
  choose w hw using hd
  let b : Field p := fun i => (ha i).toLp (a i)
  have hb (i : D) : (b i : X → ℝ) =ᵐ[μ] a i := (ha i).coeFn_toLp
  have H : Absolute m t b (w,(0 : Scalar k p)) := by
    constructor
    · intro i j φ hφ hs
      refine Eq.trans ?_ ((h.1 i j φ hφ hs).trans ?_)
      · exact integral_congr_ae ((hw i j).mul Filter.EventuallyEq.rfl)
      · apply integral_congr_ae
        filter_upwards [hb i,hb j] with x hi hj
        rw [hi,hj]
    · intro φ hφ
      refine Eq.trans ?_ ((h.2 φ hφ).symm.trans ?_)
      · have hz : (sobolevUnderlying (0 : Scalar k p) : X → ℝ) =ᵐ[μ] fun _ => 0 :=
          Lp.coeFn_zero ℝ p μ
        rw [← integral_zero X ℝ (μ := μ)]
        apply integral_congr_ae
        filter_upwards [hz] with x hx
        simp only [hx, mul_zero, zero_mul]
      · apply integral_congr_ae
        filter_upwards [ae_all_iff.mpr hb] with x hx
        simp only [hx]
  obtain ⟨_,_,H'⟩ := BoundaryHodge.regularity T m k p hp ht
  obtain ⟨u,hu,_⟩ := H' t 1 (fun _ => b) (fun _ => (w,0)) (fun _ => H)
  intro i
  refine ⟨u 0 i, ?_⟩
  change (underlying (u 0) i : X → ℝ) =ᵐ[μ] a i
  rw [hu 0]
  exact hb i

theorem doubleIntegrability {q s : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]
    (hq : 1 ≤ q) (h4 : q < 4) (hs : 2*s ≤ criticalExponent 4 q)
    {f : X → ℝ} (hf : Regular 1 q f) : MemLp f (↑(2*s) : ℝ≥0∞) μ := by
  have : Fact (1 ≤ (criticalExponent 4 q : ℝ≥0∞)) :=
    ⟨by exact_mod_cast one_le_criticalExponent hq (by norm_num; exact h4 : q < ((4 : ℕ) : ℝ≥0))⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  obtain ⟨J,_,hJ⟩ := inclusion q hq h4
  obtain ⟨w,hw⟩ := hf
  exact ((Lp.memLp (J w)).ae_eq ((hJ w).trans hw)).mono_exponent (by exact_mod_cast hs)

/-- Below three we can increase by at least the initial gap above two.
From three the next step reaches five, bypassing the critical exponent. -/
theorem iterateExponent (P : ℝ≥0 → Prop) {q : ℝ≥0} (hq : 2 < q) (h4 : q < 4)
    (h : P q) (step : ∀ u s : ℝ≥0, 2 < u → u < 4 → 2 < s →
      2*s ≤ criticalExponent 4 u → P u → P s) : P 5 := by
  have hq' : (2 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / ((q : ℝ) - 2))
  rw [div_lt_iff₀ (by linarith : 0 < (q : ℝ) - 2)] at hN
  have aux (n : ℕ) : ∃ u : ℝ≥0, q ≤ u ∧ u < 4 ∧ P u ∧
      (3 ≤ (u : ℝ) ∨ (q : ℝ) + n * ((q : ℝ) - 2) ≤ u) := by
    induction n with
    | zero => exact ⟨q,le_rfl,h4,h,Or.inr (by simp)⟩
    | succ n ih =>
      obtain ⟨u,hu,hu4,H,hu'⟩ := ih
      by_cases hh : 3 ≤ (u : ℝ)
      · exact ⟨u,hu,hu4,H,Or.inl hh⟩
      have hqu : (q : ℝ) ≤ u := by exact_mod_cast hu
      let s : ℝ≥0 := ⟨u + ((q : ℝ) - 2), by linarith⟩
      have hs : (s : ℝ) = u + ((q : ℝ) - 2) := rfl
      have hqs : q ≤ s := by exact_mod_cast (show (q : ℝ) ≤ s by linarith)
      refine ⟨s,hqs,by exact_mod_cast (show (s : ℝ) < 4 by linarith),
        step u s (hq.trans_le hu) hu4 (hq.trans_le hqs) ?_ H, Or.inr ?_⟩
      · rw [criticalExponent,le_div_iff₀ (tsub_pos_iff_lt.mpr (by norm_num; exact hu4))]
        apply NNReal.coe_le_coe.mp
        norm_num [NNReal.coe_sub hu4.le]
        nlinarith [mul_nonneg (sub_nonneg.mpr hqu) (show 0 ≤ 4 - (u : ℝ) by linarith),
          sq_nonneg ((u : ℝ) - 2)]
      · push_cast
        linarith [hu'.resolve_left hh]
  obtain ⟨u,hu,hu4,H,hu'⟩ := aux N
  have h3 : (3 : ℝ) ≤ u := by rcases hu' with h'|h' <;> linarith
  refine step u 5 (hq.trans_le hu) hu4 (by norm_num) ?_ H
  rw [criticalExponent,le_div_iff₀ (tsub_pos_iff_lt.mpr (by norm_num; exact hu4))]
  apply NNReal.coe_le_coe.mp
  norm_num [NNReal.coe_sub hu4.le]
  linarith

theorem exponentGain [CompactSpace T] {m : Metrics T} {t : T}
    {a : Fin n → D → X → ℝ} {d : Fin n → D → D → X → ℝ}
    (eq : ∀ l, Equations m t (a l) (d l))
    (rhs : ∀ s : ℝ≥0, 2 < s → (∀ l i, MemLp (a l i) (↑(2*s) : ℝ≥0∞) μ) →
      ∀ l i j, MemLp (d l i j) s μ)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (ha : ∀ l i, Regular 1 q (a l i)) :
    ∃ _ : Fact (1 ≤ (5 : ℝ≥0∞)), ∀ l i, Regular 1 5 (a l i) := by
  let P := fun u : ℝ≥0 => ∃ _ : Fact (1 ≤ (u : ℝ≥0∞)), ∀ l i, Regular 1 u (a l i)
  suffices P 5 by simpa [P] using this
  refine iterateExponent P hq h4 ⟨inferInstance,ha⟩ ?_
  intro u s hu hu4 hs hsu H
  obtain ⟨inst,H⟩ := H
  have h1 : 1 < (s : ℝ≥0∞) := by exact_mod_cast (lt_trans (by norm_num : (1 : ℝ≥0) < 2) hs)
  have : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨h1.le⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have he := fun l i => doubleIntegrability (le_trans (by norm_num) hu.le) hu4 hsu (H l i)
  refine ⟨inferInstance,fun l => gain h1 ENNReal.coe_lt_top (eq l) (fun i => ?_)
    (fun i j => regularZero (rhs s hs he l i j))⟩
  exact (he l i).mono_exponent (by exact_mod_cast (show s ≤ 2*s by rw [two_mul]; exact le_self_add))

theorem quadraticGain [CompactSpace T] {m : Metrics T} {t : T}
    {a : Fin n → D → X → ℝ} {d F : Fin n → D → D → X → ℝ} (c : Bracket n)
    (eq : ∀ l, Equations m t (a l) (d l))
    (curv : ∀ l i j, ∀ᵐ x ∂μ, F l i j x = d l i j x +
      ∑ u, ∑ v, c l u v * (a u i x * a v j x))
    (bd : ∀ l i j, MemLp (F l i j) ⊤ μ)
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (ha : ∀ l i, Regular 1 q (a l i)) :
    ∃ _ : Fact (1 ≤ (5 : ℝ≥0∞)), ∀ l i, Regular 1 5 (a l i) := by
  refine exponentGain eq ?_ hq h4 ha
  intro s _ H l i j
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  have : ENNReal.HolderTriple (↑(2*s) : ℝ≥0∞) (↑(2*s) : ℝ≥0∞) s := by
    constructor
    simp only [ENNReal.coe_mul, ENNReal.coe_ofNat,
      ENNReal.mul_inv (by simp : (2 : ℝ≥0∞) ≠ 0 ∨ (s : ℝ≥0∞) ≠ ⊤) (by simp)]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have he : MemLp (fun x => ∑ u, ∑ v, c l u v * (a u i x * a v j x)) s μ :=
    memLp_finsetSum _ fun u _ => memLp_finsetSum _ fun v _ =>
      ((H u i).fun_mul (H v j)).const_mul (c l u v)
  apply (((bd l i j).mono_exponent (le_top : (s : ℝ≥0∞) ≤ ⊤)).sub he).ae_eq
  filter_upwards [curv l i j] with x hx
  simp only [Pi.sub_apply,hx,add_sub_cancel_right]

theorem Regular.morrey {f : X → ℝ} (hf : Regular 1 p f) (hp : 4 < p) (ht : p < ⊤) :
    ∃ g : X → ℝ, f =ᵐ[μ] g ∧ ContinuousOn g (Metric.closedBall 0 1) ∧ MemLp f ⊤ μ := by
  let disk : A056.Disk (3+1) := ⟨by decide, 0, 1, one_pos⟩
  obtain ⟨_,_,H⟩ := IntegerEmbeddings.finite 3 (P102.Fractional.geometryCoordinates 3)
    ball disk.isBoundedLipschitzOpen ℝ p (by norm_num; exact hp) ht.ne
  obtain ⟨w,hw⟩ := hf
  obtain ⟨g,hg,he,⟨A,_,_,_,_,hb,_⟩,_⟩ := H w
  have hfg := hw.symm.trans he
  refine ⟨g,hfg,?_,memLp_top_of_bound ((Lp.aestronglyMeasurable _).congr hw) A ?_⟩
  · rw [← closure_ball (0 : X) (by norm_num : (1 : ℝ) ≠ 0)]
    exact hg
  · filter_upwards [hfg, ae_restrict_mem ball.isOpen.measurableSet] with x hx hx'
    rw [hx]
    exact hb x (subset_closure hx')

variable {k : ℕ} {f g : X → ℝ}

theorem Regular.mem (h : Regular k p f) : MemLp f p μ := by
  obtain ⟨w,hw⟩ := h
  exact (Lp.memLp _).ae_eq hw

theorem Regular.congr (h : Regular k p f) (e : f =ᵐ[μ] g) : Regular k p g := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,hw.trans e⟩

theorem Regular.add (hf : Regular k p f) (hg : Regular k p g) : Regular k p (f + g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u+v,(Lp.coeFn_add _ _).trans (hu.add hv)⟩

theorem Regular.sub (hf : Regular k p f) (hg : Regular k p g) : Regular k p (f - g) := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨v,hv⟩ := hg
  exact ⟨u-v,(Lp.coeFn_sub _ _).trans (hu.sub hv)⟩

theorem Regular.lower {j : ℕ} (hf : Regular k p f) (h : j ≤ k) : Regular j p f := by
  obtain ⟨u,hu⟩ := hf
  have H : sobolevUnderlying u ∈ Set.range (@sobolevUnderlying 4 ℝ _ ball j p _) := by
    rw [sobolev_range]
    intro α hα
    exact ⟨_,sobolev_derivative_distribution ball k p u ⟨α,hα.trans h⟩⟩
  obtain ⟨w,hw⟩ := H
  exact ⟨w,by rw [hw]; exact hu⟩

theorem derivativeRegular (u : Scalar 1 p)
    (h : Regular (k+1) p (sobolevUnderlying u)) (i : D) :
    Regular k p (firstWeakDerivative u i) := by
  obtain ⟨v,hv⟩ := h
  have H : firstWeakDerivative u i ∈ Set.range (@sobolevUnderlying 4 ℝ _ ball k p _) := by
    rw [sobolev_range]
    intro α hα
    have he : sobolevUnderlying v = sobolevUnderlying u := Lp.ext hv
    have hd := sobolev_derivative_distribution ball (k+1) p v
      ⟨α + {i},by simpa using hα⟩
    rw [he, derivative_add] at hd
    change distributionPartial α (distributionPartial (firstSobolevIndex i).val
      (regularDistribution ball (sobolevUnderlying u))) = _ at hd
    rw [sobolev_derivative_distribution] at hd
    exact ⟨_,hd⟩
  obtain ⟨w,hw⟩ := H
  exact ⟨w,by rw [hw]⟩

theorem ofDerivatives (u : Scalar 1 p)
    (h : ∀ i, Regular k p (firstWeakDerivative u i)) :
    Regular (k+1) p (sobolevUnderlying u) := by
  have H : sobolevUnderlying u ∈ Set.range (@sobolevUnderlying 4 ℝ _ ball (k+1) p _) := by
    rw [sobolev_range]
    intro β hβ
    by_cases hz : β = 0
    · subst β
      exact ⟨_,derivative_zero 4 ℝ ball _⟩
    obtain ⟨i,hi⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨α,rfl⟩ := Multiset.exists_cons_of_mem hi
    obtain ⟨v,hv⟩ := h i
    have he : sobolevUnderlying v = sobolevDerivative u (firstSobolevIndex i) := Lp.ext hv
    have hd := sobolev_derivative_distribution ball k p v ⟨α,by simp at hβ; omega⟩
    rw [he, ← sobolev_derivative_distribution] at hd
    rw [show i ::ₘ α = α + {i} by rw [add_comm]; rfl, derivative_add]
    exact ⟨_,hd⟩
  obtain ⟨w,hw⟩ := H
  exact ⟨w,by rw [hw]⟩

theorem Regular.mul (hf : Regular (k+1) p f) (hg : Regular (k+1) p g)
    (hp : 4 < p) (ht : p < ⊤) : Regular (k+1) p (f*g) := by
  induction k generalizing f g with
  | zero =>
    obtain ⟨u,hu⟩ := hf
    obtain ⟨v,hv⟩ := hg
    obtain ⟨_,_,_,bu⟩ := (show Regular 1 p f from ⟨u,hu⟩).morrey hp ht
    obtain ⟨_,_,_,bv⟩ := (show Regular 1 p g from ⟨v,hv⟩).morrey hp ht
    obtain ⟨w,hw,_⟩ := product_rule ℝ ball p u v (bu.ae_eq hu.symm) (bv.ae_eq hv.symm)
    exact ⟨w,hw.trans (hu.mul hv)⟩
  | succ k ih =>
    obtain ⟨u,hu⟩ := hf.lower (show 1 ≤ k+2 by omega)
    obtain ⟨v,hv⟩ := hg.lower (show 1 ≤ k+2 by omega)
    obtain ⟨_,_,_,bu⟩ := (show Regular 1 p f from ⟨u,hu⟩).morrey hp ht
    obtain ⟨_,_,_,bv⟩ := (show Regular 1 p g from ⟨v,hv⟩).morrey hp ht
    obtain ⟨w,hw,hd⟩ := product_rule ℝ ball p u v (bu.ae_eq hu.symm) (bv.ae_eq hv.symm)
    refine (ofDerivatives w ?_).congr (hw.trans (hu.mul hv))
    intro i
    have U := hf.congr hu.symm
    have V := hg.congr hv.symm
    exact ((ih (V.lower (Nat.le_succ _)) (derivativeRegular u U i)).add
      (ih (U.lower (Nat.le_succ _)) (derivativeRegular v V i))).congr (hd i).symm

theorem Regular.scale (hf : Regular k p f) (c : ℝ) : Regular k p (fun x => c*f x) := by
  obtain ⟨u,hu⟩ := hf
  refine ⟨c • u, (Lp.coeFn_smul c (sobolevUnderlying u)).trans ?_⟩
  filter_upwards [hu] with x hx
  exact congrArg (c * ·) hx

theorem regularSum {ι : Type} [Fintype ι] {v : ι → X → ℝ}
    (h : ∀ i, Regular k p (v i)) : Regular k p (fun x => ∑ i, v i x) := by
  choose w hw using h
  refine ⟨∑ i, w i, ?_⟩
  change ((sobolevUnderlyingCLM (𝕜 := ℝ) ball k p (∑ i, w i)) : X → ℝ) =ᵐ[μ] _
  rw [map_sum]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr hw] with x hx
  exact Finset.sum_congr rfl fun i _ => hx i

theorem quadraticStep [CompactSpace T] {m : Metrics T} {t : T}
    {a : Fin n → D → X → ℝ} {d F : Fin n → D → D → X → ℝ} (c : Bracket n)
    (eq : ∀ l, Equations m t (a l) (d l))
    (curv : ∀ l i j, ∀ᵐ x ∂μ, F l i j x = d l i j x +
      ∑ u, ∑ v, c l u v * (a u i x * a v j x))
    (hp : 4 < p) (ht : p < ⊤)
    (hF : ∀ l i j, Regular (k+1) p (F l i j))
    (ha : ∀ l i, Regular (k+1) p (a l i)) :
    ∀ l i, Regular (k+2) p (a l i) := by
  intro l
  refine gain (lt_trans (by norm_num) hp) ht (eq l) (fun i => (ha l i).mem) ?_
  intro i j
  have h : Regular (k+1) p (fun x => ∑ u, ∑ v, c l u v * (a u i x * a v j x)) :=
    regularSum fun u => regularSum fun v => ((ha u i).mul (ha v j) hp ht).scale (c l u v)
  apply ((hF l i j).sub h).congr
  filter_upwards [curv l i j] with x hx
  simp only [Pi.sub_apply,hx,add_sub_cancel_right]

open scoped ContDiff Topology
open Set Filter
open private partial_pairing from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgePatches

theorem localizedContinuous {χ : X → ℝ} (hc : Continuous χ)
    (hs : tsupport χ ⊆ (ball : Set X)) (hf : ContinuousOn f (ball : Set X)) :
    Continuous (χ * f) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ (ball : Set X)
  · exact hc.continuousAt.mul (hf.continuousAt (ball.isOpen.mem_nhds hx))
  apply (continuousAt_const (y := (0 : ℝ))).congr
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp (mt (@hs x) hx)] with y hy
  simp [hy]

theorem localizedDerivative {χ : X → ℝ} {i : D} (hc : ContDiff ℝ ∞ χ)
    (hs : tsupport χ ⊆ (ball : Set X))
    (hf : ContinuousOn f (ball : Set X)) (hg : ContinuousOn g (ball : Set X))
    (h : Patches.Derivative ball p i f g) :
    P201Specs.distributionDerivative {i} (P201Specs.regularDistribution ⊤ (χ*f)) =
      P201Specs.regularDistribution ⊤ (χ*g + partialAt χ i*f) := by
  have hd : Continuous (partialAt χ i) :=
    (hc.continuous_fderiv (by simp)).clm_apply continuous_const
  have hs' : tsupport (partialAt χ i) ⊆ (ball : Set X) :=
    (tsupport_fderiv_apply_subset ℝ _).trans hs
  have H {u : X → ℝ} (hu : Continuous u) (hsu : tsupport u ⊆ (ball : Set X)) :
      MemLp u (2 : ℝ≥0∞) (P201Specs.domainMeasure ⊤) := by
    have hcomp : HasCompactSupport u := (isCompact_closedBall (0 : X) 1).of_isClosed_subset
      (isClosed_tsupport u) (hsu.trans Metric.ball_subset_closedBall)
    exact (hu.memLp_of_hasCompactSupport hcomp).restrict _
  have h1 := H (localizedContinuous hc.continuous hs hf) (tsupport_mul_subset_left.trans hs)
  have h2 := H (localizedContinuous hc.continuous hs hg) (tsupport_mul_subset_left.trans hs)
  have h3 := H (localizedContinuous hd hs' hf) (tsupport_mul_subset_left.trans hs')
  have hr {u : X → ℝ} (hu : tsupport u ⊆ (ball : Set X)) :
      (∫ x, u x ∂P201Specs.domainMeasure ⊤) = ∫ x, u x ∂μ := by
    change (∫ x in (univ : Set X), u x) = ∫ x in (ball : Set X), u x
    rw [setIntegral_univ, setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hu x) hx))]
  ext φ
  refine (partial_pairing h1 φ i).trans (Eq.trans ?_ (regular_pairing 4 ℝ ⊤ _ (locallyIntegrableOn_of_locallyIntegrable_restrict ((h2.add h3).locallyIntegrable (by norm_num))) φ).symm)
  let ψ : TestSpace ℝ ball := ⟨χ * (φ : X → ℝ),hc.mul φ.contDiff,
    φ.hasCompactSupport.mul_left, tsupport_mul_subset_left.trans hs⟩
  have H1 : MemLp (χ*f) 2 μ := by
    change MemLp _ _ (volume.restrict (ball : Set X))
    exact h1.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  have H3 : MemLp (partialAt χ i*f) 2 μ := by
    exact h3.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  have he := h.test ψ
  change (∫ x, g x * Patches.cutTest hc φ x ∂μ) =
    -(∫ x, f x * partialAt (Patches.cutTest hc φ) i x ∂μ) at he
  erw [Patches.cutPair hc φ g false, Patches.cutPartialPair hc φ i (b := false) H1 H3] at he
  erw [hr (show tsupport ((χ*f) * partialAt φ i) ⊆ (ball : Set X) from
    tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hs)),
    hr (show tsupport ((χ*g + partialAt χ i*f) * (φ : X → ℝ)) ⊆ (ball : Set X) from
      tsupport_mul_subset_left.trans ((tsupport_add _ _).trans (union_subset
        (tsupport_mul_subset_left.trans hs) (tsupport_mul_subset_left.trans hs'))))]
  have H2 : MemLp (χ*g) 2 μ := h2.mono_measure (Measure.restrict_mono (subset_univ _) le_rfl)
  simp only [Pi.add_apply,add_mul]
  erw [integral_add (Patches.patchIntegrable (b := false) H2 φ.continuous)
    (Patches.patchIntegrable (b := false) H3 φ.continuous)]
  erw [he]
  rw [neg_add, neg_add_cancel_right]
  rfl

def gradient (v : D → X → ℝ) (x : X) : X →L[ℝ] ℝ :=
  ∑ i, v i x • EuclideanSpace.proj i

theorem classicalInterior {v : D → X → ℝ} (hf : ContinuousOn f (ball : Set X))
    (hv : ∀ i, ContinuousOn (v i) (ball : Set X))
    (h : ∀ i, Patches.Derivative ball p i f (v i))
    (x : X) (hx : x ∈ (ball : Set X)) : HasFDerivAt f (gradient v x) x := by
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ball.isOpen x hx
  let χ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  have hχ : tsupport χ ⊆ (ball : Set X) := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r/2 < r by linarith)).trans hs
  have hd (i : D) : Continuous (partialAt χ i) :=
    ((show ContDiff ℝ ∞ χ from χ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hv' (i : D) := (localizedContinuous χ.continuous hχ (hv i)).add
    (localizedContinuous (hd i) ((tsupport_fderiv_apply_subset ℝ _).trans hχ) hf)
  have H := P201.Elliptic.NewtonHessian.continuous_weak_hasFDerivAt
    (localizedContinuous χ.continuous hχ hf) hv'
    (fun i => localizedDerivative χ.contDiff hχ hf (hv i) (h i)) x
  have hc : (χ : X → ℝ) =ᶠ[𝓝 x] fun _ => 1 :=
    χ.eventuallyEq_one_of_mem_ball (Metric.mem_ball_self χ.rIn_pos)
  have he : (⇑χ*f) =ᶠ[𝓝 x] f := by
    filter_upwards [hc] with y hy
    simp [hy]
  have H' := H.congr_of_eventuallyEq he.symm
  convert H' using 1
  change _ = gradient (fun i => ⇑χ*v i + partialAt χ i*f) x
  simp only [gradient, Pi.add_apply,Pi.mul_apply,partialAt,hc.eq_of_nhds,hc.fderiv_eq,
    fderiv_const_apply,zero_apply,one_mul,zero_mul,add_zero]

abbrev closed := closure (ball : Set X)
theorem closed_eq : closed = Metric.closedBall (0 : X) 1 :=
  closure_ball _ (by norm_num : (1 : ℝ) ≠ 0)

theorem classicalBoundary {v : D → X → ℝ} (hf : ContinuousOn f closed)
    (hv : ∀ i, ContinuousOn (v i) closed)
    (h : ∀ i, Patches.Derivative ball p i f (v i))
    (x : X) (hx : x ∈ closed) : HasFDerivWithinAt f (gradient v x) closed x := by
  have H := classicalInterior (hf.mono (subset_closure (s := (ball : Set X))))
    (fun i => (hv i).mono subset_closure) h
  have hG : ContinuousOn (gradient v) closed :=
    continuousOn_finsetSum _ fun i _ => (hv i).smul continuousOn_const
  apply hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun y hy => (H y hy).differentiableAt.differentiableWithinAt)
    (convex_ball (0 : X) 1) ball.isOpen (fun y hy => (hf y hy).mono subset_closure)
  apply ((hG x hx).mono subset_closure).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (H y hy).fderiv.symm

theorem Regular.classical (hp : 4 < p) (ht : p < ⊤) (hf : ContinuousOn f closed)
    (h : Regular (k+1) p f) : ContDiffOn ℝ k f closed := by
  induction k generalizing f with
  | zero => exact contDiffOn_zero.mpr hf
  | succ k ih =>
    obtain ⟨u,hu⟩ := h.lower (show 1 ≤ k+2 by omega)
    have hd (i : D) := derivativeRegular u (h.congr hu.symm) i
    choose v he hv _ using fun i => ((hd i).lower (show 1 ≤ k+1 by omega)).morrey hp ht
    rw [← closed_eq] at hv
    have H (i : D) : Patches.Derivative ball p i f (v i) := by
      have H1 := h.mem
      have H2 := ((hd i).congr (he i)).mem
      refine ⟨H1,H2,?_⟩
      have reg {a b : X → ℝ} (ha : MemLp a p μ) (hb : MemLp b p μ) (e : a =ᵐ[μ] b) :
          P201Specs.regularDistribution ball a = P201Specs.regularDistribution ball b :=
        (regular_injectivity 4 ℝ ball _ _
          (locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable Fact.out))
          (locallyIntegrableOn_of_locallyIntegrable_restrict (hb.locallyIntegrable Fact.out))).mpr e
      rw [← reg (Lp.memLp _) H1 hu, ← reg (hd i).mem H2 (he i)]
      exact sobolev_derivative_distribution ball 1 p u (firstSobolevIndex i)
    have hU : UniqueDiffOn ℝ closed := by
      rw [closed_eq]
      apply uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
      exact ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩
    rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hU]
    refine ⟨by simp,gradient v,?_,classicalBoundary hf hv H⟩
    exact ContDiffOn.sum fun i _ => (ih (hv i) ((hd i).congr (he i))).smul contDiffOn_const

theorem smoothOfAllOrders (hp : 4 < p) (ht : p < ⊤) (h : ∀ k, Regular (k+1) p f) :
    ∃ g : X → ℝ, f =ᵐ[μ] g ∧ ContDiffOn ℝ ∞ g (Metric.closedBall 0 1) := by
  obtain ⟨g,he,hg,_⟩ := (h 0).morrey hp ht
  rw [← closed_eq] at hg
  rw [← closed_eq]
  exact ⟨g,he,contDiffOn_infty.mpr fun k => Regular.classical hp ht hg ((h k).congr he)⟩
end IndexGeometry.GEO12.Support.GaugeBounds
end
noncomputable section
open MeasureTheory P102.U4 P102.Sobolev Set Filter
open scoped NNReal ENNReal ContDiff Matrix
open IndexGeometry.GEO12.BoundaryHodge IndexGeometry.GEO12.GaugeBounds
namespace IndexGeometry.GEO12.Support.GaugeBounds
set_option maxHeartbeats 800000
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {k : ℕ} {f g : X → ℝ}
local instance : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne

theorem regDeriv (hf : MemLp f p μ) {d : D → X → ℝ}
    (h : ∀ i, Patches.Derivative ball p i f (d i)) (hd : ∀ i, Regular k p (d i)) :
    Regular (k+1) p f := by
  have reg {a : X → ℝ} (ha : MemLp a p μ) :
      regularDistribution ball (ha.toLp a) = regularDistribution ball a :=
    (regular_injectivity 4 ℝ ball _ _ (domainLp_locallyIntegrable ball p _)
      (locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable Fact.out))).mpr ha.coeFn_toLp
  obtain ⟨u,hu,hu'⟩ := firstOrder_graph ball p (hf.toLp f)
    (fun i => (h i).tgt.toLp (d i)) (by intro i; rw [reg,reg]; exact (h i).eq)
  apply (ofDerivatives u (k := k) ?_).congr
  · rw [hu]; exact hf.coeFn_toLp
  · intro i
    rw [hu']
    exact (hd i).congr (h i).tgt.coeFn_toLp.symm

theorem boundedSmooth (hf : ContinuousOn f closed) : MemLp f ⊤ μ := by
  have hc : IsCompact closed := closed_eq.symm ▸ isCompact_closedBall (0 : X) 1
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn hf
  refine memLp_top_of_bound ((hf.mono subset_closure).aestronglyMeasurable
    ball.isOpen.measurableSet) M ?_
  filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
  exact hM _ (subset_closure hx)

theorem smoothRegular (hf : ContDiffOn ℝ ∞ f closed) : Regular k p f := by
  induction k generalizing f with
  | zero => exact regularZero ((boundedSmooth hf.continuousOn).mono_exponent le_top)
  | succ k ih =>
    have hU : UniqueDiffOn ℝ closed := by
      rw [closed_eq]
      apply uniqueDiffOn_convex (convex_closedBall (0 : X) 1)
      exact ⟨0,interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
        (Metric.mem_ball_self one_pos)⟩
    let d := fun i x => fderivWithin ℝ f closed x (coordinateVector 4 i)
    have hd (i : D) : ContDiffOn ℝ ∞ (d i) closed :=
      ((contDiffOn_infty_iff_fderivWithin hU).mp hf).2.clm_apply contDiffOn_const
    have hu : MemLp f p μ := (boundedSmooth hf.continuousOn).mono_exponent le_top
    refine regDeriv hu ?_ (fun i => ih (hd i))
    intro i
    have hv := (boundedSmooth (hd i).continuousOn).mono_exponent (le_top : p ≤ ⊤)
    refine ⟨hu,hv,?_⟩
    have hi : ContDiffOn ℝ 1 f (ball : Set X) := (hf.of_le (by simp)).mono subset_closure
    have he : (fun x => fderiv ℝ f x (coordinateVector 4 i)) =ᵐ[μ] d i := by
      filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
      exact congrArg (fun L : X →L[ℝ] ℝ => L (coordinateVector 4 i))
        (fderivWithin_of_mem_nhds (mem_of_superset (ball.isOpen.mem_nhds hx) subset_closure)).symm
    have loc {u : X → ℝ} (h : MemLp u p μ) :=
      locallyIntegrableOn_of_locallyIntegrable_restrict (h.locallyIntegrable Fact.out)
    refine (acl_converse 4 (by decide) ℝ ball i _ _ (loc hu) (loc (hv.ae_eq he.symm))
      (ACL.representative_of_contDiffOn ball i hi)).trans ?_
    exact (regular_injectivity 4 ℝ ball _ _ (loc (hv.ae_eq he.symm)) (loc hv)).mpr he

def part (b : Bool) : ℂ →L[ℝ] ℝ := if b then Complex.reCLM else Complex.imCLM

theorem partDerivative (b : Bool) (u : Sobolev ℂ ball 1 p) (i : D) :
    Patches.Derivative ball p i (fun x => part b (sobolevUnderlying u x))
      (fun x => part b (firstWeakDerivative u i x)) := by
  let L := part b
  have hf := L.comp_memLp (sobolevUnderlying u)
  have hg := L.comp_memLp (firstWeakDerivative u i)
  refine ⟨hf,hg,acl_converse 4 (by decide) ℝ ball i _ _
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out))
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hg.locallyIntegrable Fact.out)) ?_⟩
  obtain ⟨v,he,hv⟩ := (acl_characterization 4 (by decide) ℂ ball i (sobolevUnderlying u)
    (firstWeakDerivative u i) (domainLp_locallyIntegrable ball p _)
    (domainLp_locallyIntegrable ball p _)).mp (sobolev_derivative_distribution ball 1 p u (firstSobolevIndex i))
  refine ⟨L ∘ v, he.fun_comp L, ?_⟩
  filter_upwards [hv] with z hz
  refine ⟨fun a b hab => L.lipschitzWith.comp_absolutelyContinuousOnInterval (hz.1 a b hab), ?_⟩
  filter_upwards [hz.2] with t ht
  exact L.hasFDerivAt.comp_hasDerivAt t ht

open IndexGeometry.GEO12.Gauge
variable {r : ℕ} {A B : X → Mat r}
def Entries (P : (X → ℝ) → Prop) (A : X → Mat r) :=
  ∀ u v b, P (fun x => part b (A x u v))
abbrev MR (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] := @Entries r (Regular k p)
abbrev ML (p : ℝ≥0∞) := @Entries r (fun f => MemLp f p μ)

theorem entriesMul {P Q : (X → ℝ) → Prop}
    (sum : ∀ f : Fin r → X → ℝ, (∀ i, Q (f i)) → Q (fun x => ∑ i, f i x))
    (add : ∀ f g, Q f → Q g → Q (f+g)) (sub : ∀ f g, Q f → Q g → Q (f-g))
    (mul : ∀ f g, P f → P g → Q (f*g))
    (ha : Entries P A) (hb : Entries P B) : Entries Q (fun x => A x * B x) := by
  intro u v b
  simp only [Matrix.mul_apply,map_sum]
  apply sum
  intro i
  cases b
  · simp only [part,Bool.false_eq_true,ite_false,Complex.imCLM_apply,Complex.mul_im]
    exact add _ _ (mul _ _ (ha u i true) (hb i v false)) (mul _ _ (ha u i false) (hb i v true))
  · simp only [part,ite_true,Complex.reCLM_apply,Complex.mul_re]
    exact sub _ _ (mul _ _ (ha u i true) (hb i v true)) (mul _ _ (ha u i false) (hb i v false))

theorem matMul (hp : 4 < p) (ht : p < ⊤) (h : MR (k+1) p A) (g : MR (k+1) p B) :
    MR (k+1) p (fun x => A x * B x) :=
  entriesMul (fun _ H => regularSum H) (fun _ _ => Regular.add) (fun _ _ => Regular.sub)
    (fun _ _ a b => a.mul b hp ht) h g

theorem lpMul {q s : ℝ≥0∞} [ENNReal.HolderTriple q q s] (h : ML q A) (g : ML q B) :
    ML s (fun x => A x * B x) :=
  entriesMul (fun _ H => memLp_finsetSum _ fun i _ => H i) (fun _ _ => MemLp.add)
    (fun _ _ => MemLp.sub) (fun _ _ a b => a.mul b) h g

theorem matSub (h : MR k p A) (g : MR k p B) : MR k p (fun x => A x - B x) := by
  intro u v b
  simp only [Matrix.sub_apply,map_sub]
  exact (h u v b).sub (g u v b)

omit [Fact (1 ≤ p)] in
theorem lpSub (h : ML p A) (g : ML p B) : ML p (fun x => A x - B x) := by
  intro u v b
  simp only [Matrix.sub_apply,map_sub]
  exact (h u v b).sub (g u v b)

theorem matStar (h : MR k p A) : MR k p (fun x => (A x)ᴴ) := by
  intro u v b
  cases b
  · simpa [part] using (h v u false).scale (-1)
  · simpa [part] using h v u true

omit [Fact (1 ≤ p)] in
theorem lpStar (h : ML p A) : ML p (fun x => (A x)ᴴ) := by
  intro u v b
  cases b
  · simpa [part] using (h v u false).const_mul (-1)
  · simpa [part] using h v u true

variable {T : Type} [TopologicalSpace T] [CompactSpace T] {m : Metrics T} {t : T}

def curlRhs (F : D → D → X → Mat r) (G : X → Mat r) (a : D → X → Mat r)
    (i j : D) (x : X) :=
  (G x)ᴴ * F i j x * G x - (a i x * a j x - a j x * a i x)

def ComplexEq (m : Metrics T) (t : T) (F : D → D → X → Mat r) (G : X → Mat r)
    (a : D → X → Mat r) :=
  ∀ u v b, Equations m t (fun i x => part b (a i x u v))
    (fun i j x => part b (curlRhs F G a i j x u v))

local instance five : Fact (1 ≤ (5 : ℝ≥0∞)) := ⟨by norm_num⟩
variable {F : D → D → X → Mat r} {G : X → Mat r} {a U : D → X → Mat r}

theorem matrixFive (eq : ComplexEq m t F G a) (bg : ML ⊤ G) (bf : ∀ i j, ML ⊤ (F i j))
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (ha : ∀ i, MR 1 q (a i)) : ∀ i, MR 1 5 (a i) := by
  let P := fun u : ℝ≥0 => ∃ _ : Fact (1 ≤ (u : ℝ≥0∞)), ∀ i, MR 1 u (a i)
  suffices P 5 by obtain ⟨_,H⟩ := this; norm_num at H; exact H
  refine iterateExponent P hq h4 ⟨inferInstance,ha⟩ ?_
  intro u s hu hu4 hs hsu H
  obtain ⟨inst,H⟩ := H
  have h1 : 1 < (s : ℝ≥0∞) := by exact_mod_cast (lt_trans (by norm_num : (1 : ℝ≥0) < 2) hs)
  have : Fact (1 ≤ (s : ℝ≥0∞)) := ⟨h1.le⟩
  have he (i : D) : ML (↑(2*s) : ℝ≥0∞) (a i) := fun j l b =>
    doubleIntegrability (le_trans (by norm_num) hu.le) hu4 hsu (H i j l b)
  have : ENNReal.HolderTriple (↑(2*s) : ℝ≥0∞) (↑(2*s) : ℝ≥0∞) s := by
    constructor
    rw [← two_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.mul_inv (by simp) (by simp),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  have hd (i j : D) : ML s (curlRhs F G a i j) := by
    have bd : ML ⊤ (fun x => (G x)ᴴ * F i j x * G x) := lpMul (lpMul (lpStar bg) (bf i j)) bg
    exact lpSub (fun x y b => (bd x y b).mono_exponent le_top)
      (lpSub (lpMul (he i) (he j)) (lpMul (he j) (he i)))
  refine ⟨inferInstance,fun i j l b => gain h1 ENNReal.coe_lt_top (eq j l b) (fun z => ?_)
    (fun z w => regularZero (hd z w j l b)) i⟩
  exact (he z j l b).mono_exponent (by exact_mod_cast (show s ≤ 2*s by rw [two_mul]; exact le_self_add))

def GaugeDerivative (p : ℝ≥0∞) (G : X → Mat r) (a U : D → X → Mat r) :=
  ∀ u v b i, Patches.Derivative ball p i (fun x => part b (G x u v))
    (fun x => part b ((G x * a i x - U i x * G x) u v))

theorem allOrders (eq : ComplexEq m t F G a) (bg : ML ⊤ G)
    (bf : ∀ k i j, MR (k+1) 5 (F i j)) (bu : ∀ k i, MR (k+1) 5 (U i))
    {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q) (h4 : q < 4)
    (ha : ∀ i, MR 1 q (a i)) (dg : GaugeDerivative q G a U) (k : ℕ) :
    MR (k+1) 5 G ∧ ∀ i, MR (k+1) 5 (a i) := by
  have hp : (4 : ℝ≥0∞) < 5 := by norm_num
  have ht : (5 : ℝ≥0∞) < ⊤ := by norm_num
  have h1 : (1 : ℝ≥0∞) < 5 := by norm_num
  have lift (k : ℕ) (h : ∀ i, MR k 5 (fun x => G x * a i x - U i x * G x)) :
      MR (k+1) 5 G := by
    intro u v b
    have hg := (bg u v b).mono_exponent (le_top : (5 : ℝ≥0∞) ≤ ⊤)
    exact regDeriv hg (fun i => ⟨hg,(h i u v b).mem,(dg u v b i).eq⟩) (fun i => h i u v b)
  induction k with
  | zero =>
    have B := matrixFive eq bg (fun i j u v b => by
      obtain ⟨_,_,_,H⟩ := (bf 0 i j u v b).morrey hp ht
      exact H) hq h4 ha
    have L (i : D) : ML 10 (a i) := fun u v b => by
      obtain ⟨_,_,_,H⟩ := (B i u v b).morrey hp ht
      exact H.mono_exponent le_top
    have M (i : D) : ML 10 (U i) := fun u v b => by
      obtain ⟨_,_,_,H⟩ := (bu 0 i u v b).morrey hp ht
      exact H.mono_exponent le_top
    have N : ML 10 G := fun u v b => (bg u v b).mono_exponent le_top
    have : ENNReal.HolderTriple 10 10 5 := by
      constructor
      rw [← two_mul,show (10 : ℝ≥0∞) = 2*5 by norm_num,ENNReal.mul_inv (by simp) (by simp),
        ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    exact ⟨lift 0 (fun i u v b => regularZero (lpSub (lpMul N (L i)) (lpMul (M i) N) u v b)),B⟩
  | succ k ih =>
    obtain ⟨g,h⟩ := ih
    refine ⟨lift _ (fun i => matSub (matMul hp ht g (h i)) (matMul hp ht (bu k i) g)),?_⟩
    have hd (i j : D) : MR (k+1) 5 (curlRhs F G a i j) :=
      matSub (matMul hp ht (matMul hp ht (matStar g) (bf k i j)) g)
        (matSub (matMul hp ht (h i) (h j)) (matMul hp ht (h j) (h i)))
    exact fun i u v b => gain h1 ht (eq u v b) (fun j => (h j u v b).mem)
      (fun j l => hd j l u v b) i

open IndexGeometry.GEO12.GaugeSpaces (Coeff value strength)
variable {c : D → Coeff ball p r 1}
omit [CompactSpace T] in
theorem eqOfStrength (hc : Coulomb m t c)
    (h : ∀ i j, ∀ᵐ x ∂μ, strength c i j x = (G x)ᴴ * F i j x * G x) :
    ComplexEq m t F G (fun i => value (c i)) := by
  intro u v b
  constructor
  · intro i j φ hφ hs
    let ψ : TestSpace ℝ ball := ⟨φ,hφ,(isCompact_closedBall (0 : X) 1).of_isClosed_subset
      (isClosed_tsupport φ) (hs.trans Metric.ball_subset_closedBall), hs⟩
    have hi := partDerivative b (c j u v) i
    have hj := partDerivative b (c i u v) j
    have int {w : X → ℝ} (hw : MemLp w p μ) {z : X → ℝ} (hz : Continuous z) :
        Integrable (fun x => w x * z x) μ :=
      (show MemLp (w*z) p μ from hw.mul (boundedSmooth hz.continuousOn)).integrable Fact.out
    have hφ' (k : D) : Continuous (partialAt ψ k) :=
      (ψ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    have e := integral_sub (int hi.tgt ψ.continuous) (int hj.tgt ψ.continuous)
    rw [hi.test,hj.test] at e
    refine Eq.trans (integral_congr_ae ?_) (e.trans ?_)
    · filter_upwards [h i j] with x hx
      unfold curlRhs
      rw [← hx,strength,add_sub_cancel_right,Matrix.sub_apply,map_sub,sub_mul]
      rfl
    · erw [integral_sub (int hj.src (hφ' j)) (int hi.src (hφ' i))]
      ring
  · intro φ hφ
    let w := fun x => (m.density t x : ℂ) * (∑ i, ∑ j, (m.inv t x i j : ℂ) *
      value (c j) x u v * (partialAt φ i x : ℂ))
    have hd : ContinuousOn (m.density t) closed := by
      rw [closed_eq]
      have H : ContinuousOn (fun x => (m.inv t x).det) (Metric.closedBall 0 1) := by
        simp_rw [Matrix.det_apply']
        exact continuousOn_finsetSum _ fun σ _ => continuousOn_const.mul
          (continuousOn_finsetProd _ fun i _ => (m.smooth t (σ i) i).continuousOn)
      exact H.sqrt.inv₀ fun x hx => (Real.sqrt_pos.mpr (m.positive t x hx).det_pos).ne'
    have hφ' (i : D) : Continuous (partialAt φ i) :=
      (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hi : MemLp w p μ := by
      refine (boundedSmooth hd).ofReal.fun_mul (q := p) (memLp_finsetSum _ fun i _ =>
        memLp_finsetSum _ fun j _ => ?_)
      have hj : ContinuousOn (fun x => m.inv t x i j) closed := by
        rw [closed_eq]; exact (m.smooth t i j).continuousOn
      exact ((boundedSmooth hj).ofReal.fun_mul (r := p) (Lp.memLp (sobolevUnderlying (c j u v)))).fun_mul (q := ⊤)
        (boundedSmooth (hφ' i).continuousOn).ofReal
    have he : (∫ x, part b (w x) ∂μ) = 0 := by
      rw [(part b).integral_comp_comm (hi.integrable Fact.out),show (∫ x, w x ∂μ) = 0 from hc u v φ hφ,map_zero]
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards with x
    have hL (a : ℝ) (z : ℂ) : part b (a*z) = a * part b z := by
      rw [← Complex.real_smul]; exact map_smul _ _ _
    have hR (a : ℝ) (z : ℂ) : part b (z*a) = part b z * a := by rw [mul_comm,hL,mul_comm]
    simp only [w,hL,hR,map_sum]

theorem matrixSmooth {l : ℕ} (w : Coeff ball p r l)
    (h : ∀ k, MR (k+1) 5 (value w)) : SmoothRep w := by
  choose z hz hs using fun u v b => smoothOfAllOrders (by norm_num : (4 : ℝ≥0∞) < 5)
    (by norm_num) (fun k => h k u v b)
  refine ⟨fun x => Matrix.of fun u v => (z u v true x : ℂ) + z u v false x * Complex.I,?_,?_⟩
  · filter_upwards [ae_all_iff.mpr fun u => ae_all_iff.mpr fun v => ae_all_iff.mpr (hz u v)]
      with x hx
    ext u v
    all_goals simp [← hx,part]
  · intro u v
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn (hs u v true)).add
      ((Complex.ofRealCLM.contDiff.comp_contDiffOn (hs u v false)).mul contDiffOn_const)

theorem smoothMatrixRegular {w : Coeff ball p r 1} (hw : SmoothRep w) :
    MR k 5 (value w) := by
  obtain ⟨f,he,hf⟩ := hw
  intro i j b
  have H := (part b).contDiff.comp_contDiffOn (hf i j)
  rw [← closed_eq] at H
  exact (smoothRegular H).congr (he.symm.fun_comp (fun z => part b (z i j)))

theorem smoothPartial {w : Coeff ball p r 1} (hw : SmoothRep w) (i : D) :
    MR k 5 (IndexGeometry.GEO12.GaugeSpaces.partialAt w i) := by
  intro u v b
  have H := partDerivative b (w u v) i
  have h := smoothMatrixRegular (k := k+1) hw u v b
  obtain ⟨z,hz⟩ := h.lower (show 1 ≤ k+1 by omega)
  have hz' := derivativeRegular z (h.congr hz.symm) i
  apply hz'.congr
  have loc {q : ℝ≥0∞} [Fact (1 ≤ q)] {a : X → ℝ} (ha : MemLp a q μ) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable Fact.out)
  apply (regular_injectivity 4 ℝ ball _ _ (loc hz'.mem) (loc H.tgt)).mp
  have e := (regular_injectivity 4 ℝ ball _ _
    (loc (Lp.memLp (sobolevUnderlying z))) (loc H.src)).mpr hz
  exact (sobolev_derivative_distribution ball 1 5 z (firstSobolevIndex i)).symm.trans
    ((congrArg (distributionPartial {i}) e).trans H.eq)

theorem smoothStrength (hw : ∀ i, SmoothRep (c i)) (i j : D) :
    MR (k+1) 5 (strength c i j) := by
  have hp : (4 : ℝ≥0∞) < 5 := by norm_num
  have ht : (5 : ℝ≥0∞) < ⊤ := by norm_num
  have H (i : D) := smoothMatrixRegular (k := k+1) (hw i)
  have h := matSub (smoothPartial (k := k+1) (hw j) i) (smoothPartial (k := k+1) (hw i) j)
  have g := matSub (matMul hp ht (H i) (H j)) (matMul hp ht (H j) (H i))
  intro u v b
  simp only [strength, Matrix.add_apply,map_add]
  exact (h u v b).add (g u v b)

open IndexGeometry.GEO12.GaugeSpaces (jetPart jetSum jetPart_value GaugeMap Acts)
open scoped Matrix.Norms.Operator
open private coeffJet Jet.add Jet.mul Jet.unique frameCurv from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.GaugeSpaces

variable {S : StructureGroup r} {A₀ a₀ : D → Coeff ball p r 1} {g₀ : Coeff ball p r 2}

def piece (w : Coeff ball p r 2) (α : SobolevIndex 4 1) : Coeff ball p r 1 :=
  fun u v => jetPart ball p α (w u v)

theorem pieceZero (w : Coeff ball p r 2) :
    value (piece w (zeroSobolevIndex 4 1)) = value w := by
  funext x
  apply Matrix.ext
  intro u v
  exact congrArg (fun l : DomainLp ℂ ball p => l x) (jetPart_value (zeroSobolevIndex 4 1) (w u v))

theorem pieceFirst (w : Coeff ball p r 2) (i : D) :
    IndexGeometry.GEO12.GaugeSpaces.partialAt (piece w (zeroSobolevIndex 4 1)) i =
      value (piece w (firstIndex i)) := by
  funext x
  apply Matrix.ext
  intro u v
  change sobolevDerivative (w u v) (jetSum (firstIndex i) (zeroSobolevIndex 4 1)) x =
    sobolevUnderlying (jetPart ball p (firstIndex i) (w u v)) x
  rw [jetPart_value]
  simp [jetSum,zeroSobolevIndex]

theorem mixedPartial (w : Coeff ball p r 2) (i j : D) :
    IndexGeometry.GEO12.GaugeSpaces.partialAt (piece w (firstIndex i)) j =
    IndexGeometry.GEO12.GaugeSpaces.partialAt (piece w (firstIndex j)) i := by
  funext x
  apply Matrix.ext
  intro u v
  change sobolevDerivative (w u v) (jetSum (firstIndex j) (firstIndex i)) x =
    sobolevDerivative (w u v) (jetSum (firstIndex i) (firstIndex j)) x
  simp [jetSum,add_comm]

theorem gaugeEq (hg : GaugeMap S g₀) (ha : Acts A₀ g₀ a₀) (i : D) :
    ∀ᵐ x ∂μ, value g₀ x * value (a₀ i) x =
      value (A₀ i) x * value g₀ x + value (piece g₀ (firstIndex i)) x := by
  filter_upwards [hg,ha] with x hx he
  rw [he i,mul_add,← mul_assoc,← mul_assoc,← mul_assoc,(S.unitary _ hx).2,one_mul,one_mul]
  congr 1

theorem covariance (hg : GaugeMap S g₀) (ha : Acts A₀ g₀ a₀) (i j : D) :
    ∀ᵐ x ∂μ, strength a₀ i j x = (value g₀ x)ᴴ * strength A₀ i j x * value g₀ x := by
  have J (l : D) := coeffJet (piece g₀ (zeroSobolevIndex 4 1)) l
  simp only [pieceZero,pieceFirst] at J
  have diff (l k : D) := Jet.unique (Jet.mul (J l) (coeffJet (a₀ k) l))
    (Jet.add (Jet.mul (coeffJet (A₀ k) l) (J l)) (coeffJet (piece g₀ (firstIndex k)) l))
    (gaugeEq hg ha k)
  filter_upwards [hg,gaugeEq hg ha i,gaugeEq hg ha j,diff i j,diff j i] with x hx hi hj he hf
  rw [mixedPartial g₀ i j] at hf
  exact frameCurv (S.unitary _ hx) hi hj he hf

theorem actualDerivative (hg : GaugeMap S g₀) (ha : Acts A₀ g₀ a₀) :
    GaugeDerivative p (value g₀) (fun i => value (a₀ i)) (fun i => value (A₀ i)) := by
  intro u v b i
  let z := piece g₀ (zeroSobolevIndex 4 1)
  have h := partDerivative b (z u v) i
  change Patches.Derivative ball p i (fun x => part b (value z x u v))
    (fun x => part b (IndexGeometry.GEO12.GaugeSpaces.partialAt z i x u v)) at h
  unfold z at h
  rw [pieceZero,pieceFirst] at h
  have he : (fun x => part b (value (piece g₀ (firstIndex i)) x u v)) =ᵐ[μ]
      (fun x => part b ((value g₀ x * value (a₀ i) x - value (A₀ i) x * value g₀ x) u v)) := by
    filter_upwards [gaugeEq hg ha i] with x hx
    rw [hx,add_sub_cancel_left]
  have loc {a : X → ℝ} (ha : MemLp a p μ) :=
    locallyIntegrableOn_of_locallyIntegrable_restrict (ha.locallyIntegrable Fact.out)
  exact ⟨h.src,h.tgt.ae_eq he,h.eq.trans
    ((regular_injectivity 4 ℝ ball _ _ (loc h.tgt) (loc (h.tgt.ae_eq he))).mpr he)⟩

theorem coefficientRegular (w : Coeff ball p r 1) : MR 1 p (value w) := by
  intro u v b
  have h := partDerivative b (w u v)
  exact regDeriv (h 0).src h (fun i => regularZero (h i).tgt)

theorem bootstrap : Specs.IndexGeometry.GEO12.GaugeBounds.bootstrap := by
  intro T _ _ m t q _ hq h4 r S A a g _ hs hg ha hc
  have bg : ML ⊤ (value g) := by
    obtain ⟨e,h⟩ := IndexGeometry.GEO12.GaugeBallGeometry.ballGeometry 0 1 one_pos
    obtain ⟨_,_,he⟩ := IndexGeometry.GEO12.GaugeSpaces.gaugeEmbedding e ball h q hq h4
    intro u v b
    obtain ⟨f,hf,hv,_⟩ := (he (g u v)).2
    exact (boundedSmooth ((part b).continuous.comp_continuousOn hf)).ae_eq (hv.symm.fun_comp (part b))
  have H := allOrders (eqOfStrength hc (covariance hg ha)) bg
    (fun _ => smoothStrength hs) (fun _ i => smoothMatrixRegular (hs i))
    hq h4 (fun i => coefficientRegular (a i)) (actualDerivative hg ha)
  exact ⟨matrixSmooth g (fun k => (H k).1),fun i => matrixSmooth (a i) (fun k => (H k).2 i)⟩

end IndexGeometry.GEO12.Support.GaugeBounds
end

noncomputable section
open MeasureTheory IndexGeometry.GEO12.BoundaryHodge IndexGeometry.GEO12.GaugeBounds
open scoped ENNReal Matrix
namespace IndexGeometry.GEO12.Support.GaugeBounds
variable {T : Type} [TopologicalSpace T] {n r : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Use orthonormal Lie algebra coordinates in the Coulomb gauge. The
right hand side here uses the invariant lengths of the *original*
curvature components, summed over the coordinate pairs. -/
theorem originalCurvatureBound {m : Metrics T} {t : T} {c : Bracket n} {η C : ℝ}
    (hc : 0 < C) (h : Bound m c p η C)
    {a : Potential n p} {d : Curl n p} {F : Tensor n p} (ha : System m t c a d F)
    (b : Potential n 2) (hb : ∀ l i, underlying (b l) i =ᵐ[μ] underlying (a l) i) (hs : size b < η)
    (S : Gauge.StructureGroup r) (g : X → Gauge.Mat r) (H : D → D → X → Gauge.Mat r)
    (R : D → D → P201Specs.Lp ℝ ball p)
    (hg : ∀ᵐ x ∂μ, g x ∈ S.carrier)
    (hH : ∀ i j, ∀ᵐ x ∂μ, H i j x ∈ S.lie)
    (hR : ∀ i j, ∀ᵐ x ∂μ, (R i j x)^2 = S.inner (H i j x) (H i j x))
    (hF : ∀ i j, ∀ᵐ x ∂μ, (∑ l, (F l i j x)^2) =
      S.inner ((g x)ᴴ * H i j x * g x) ((g x)ᴴ * H i j x * g x)) :
    size a ≤ 2 * (C * ((n : ℝ)+1)) * (∑ i, ∑ j, ‖R i j‖) := by
  have he (l : Fin n) (i j : D) : ‖F l i j‖ ≤ ‖R i j‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hg,hH i j,hR i j,hF i j] with x hx hy hz hw
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← sq_le_sq]
    rw [hz,← S.invariant _ hx _ hy _ hy,← hw]
    exact Finset.single_le_sum (f := fun k => (F k i j x)^2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ l)
  have H' : curvatureSize F ≤ ∑ _l : Fin n, ∑ i, ∑ j, ‖R i j‖ :=
    Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he l i j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H'
  refine (h t a d F ha b hb hs).trans ?_
  rw [mul_assoc 2 C, mul_assoc 2, mul_assoc C]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (H'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) hc.le) (by norm_num)

end IndexGeometry.GEO12.Support.GaugeBounds
