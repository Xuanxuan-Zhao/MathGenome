import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceInterval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Normality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C05.Monotone
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Order.Zorn

namespace IndexGeometry.AN10.TraceInterval
open Star.Spec Projections.Spec Filter
open scoped ComplexOrder
universe u
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : StarSubalgebra ℂ (Operator H)}

private lemma proj {p : Operator H} (hp : isProjection H M p) : IsStarProjection p :=
  ⟨hp.2.2, hp.2.1⟩

private lemma below {p q : Operator H} (h : subprojection H M q p) : q ≤ p := by
  apply ((proj h.1).le_iff_mul_eq_right (proj h.2.1)).mpr
  ext x
  change p (q x) = q x
  obtain ⟨y, hy⟩ := h.2.2 (show q x ∈ Set.range (fun z : H => q z) from ⟨x, rfl⟩)
  change p y = q x at hy
  rw [← hy]
  exact DFunLike.congr_fun h.2.1.2.2 y

private lemma asSub {p q : M} (hp : IsStarProjection p.val)
    (hq : IsStarProjection q.val) (h : q ≤ p) : subprojection H M q.val p.val := by
  refine ⟨⟨q.property, hq.isSelfAdjoint, hq.isIdempotentElem⟩,
    ⟨p.property, hp.isSelfAdjoint, hp.isIdempotentElem⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨q.val x, DFunLike.congr_fun ((hq.le_iff_mul_eq_right hp).mp h) x⟩

private lemma halve (hd : ∀ r, ¬ isMinimal H M r) (τ : M →L[ℂ] ℂ)
    (p : M) (hp : IsStarProjection p.val) (hn : p ≠ 0) :
    ∃ q : M, IsStarProjection q.val ∧ q ≠ 0 ∧ q ≤ p ∧ (τ q).re ≤ (τ p).re / 2 := by
  have ex : ∃ r, subprojection H M r p.val ∧ r ≠ 0 ∧ r ≠ p.val := by
    by_contra! h
    exact hd p.val ⟨(asSub hp hp le_rfl).1, fun e => hn (Subtype.ext e),
      fun r hr => or_iff_not_imp_left.mpr (h r hr)⟩
  obtain ⟨r, hr, hnz, hne⟩ := ex
  let q : M := ⟨r, hr.1.1⟩
  have hq : IsStarProjection q.val := proj hr.1
  have hle : q ≤ p := below hr
  by_cases h : (τ q).re ≤ (τ p).re / 2
  · exact ⟨q, hq, fun e => hnz (congrArg Subtype.val e), hle, h⟩
  refine ⟨p - q, (hq.le_iff_sub hp).mp hle,
    fun e => hne (congrArg Subtype.val (sub_eq_zero.mp e).symm),
    show p.val - q.val ≤ p.val from sub_le_self _ hq.nonneg, ?_⟩
  rw [map_sub, Complex.sub_re]
  linarith

private lemma small (hd : ∀ r, ¬ isMinimal H M r) (τ : M →L[ℂ] ℂ)
    (p : M) (hp : IsStarProjection p.val) (hn : p ≠ 0) (ε : ℝ) (he : 0 < ε) :
    ∃ q : M, IsStarProjection q.val ∧ q ≠ 0 ∧ q ≤ p ∧ (τ q).re ≤ ε := by
  have aux (n : ℕ) : ∃ q : M, IsStarProjection q.val ∧ q ≠ 0 ∧ q ≤ p ∧
      (τ q).re ≤ (τ p).re * (1 / 2 : ℝ)^n := by
    induction n with
    | zero => exact ⟨p, hp, hn, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨q,hq,h0,hle,hb⟩ := ih
      obtain ⟨r,hr,hr0,hrq,hbr⟩ := halve hd τ q hq h0
      refine ⟨r,hr,hr0,hrq.trans hle,?_⟩
      rw [pow_succ, ← mul_assoc]
      linarith
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (τ p).re
  rw [mul_zero] at lim
  obtain ⟨n,h⟩ := (lim.eventually (gt_mem_nhds he)).exists
  obtain ⟨q,hq,h0,hle,hb⟩ := aux n
  exact ⟨q,hq,h0,hle,hb.trans (le_of_lt h)⟩

private lemma chainBound (hM : C05.Spec.isVonNeumann H M)
    (τ : M →L[ℂ] ℂ) (hτ : C05.Spec.preservesSuprema.{u,u} τ)
    (p : M) (t : ℝ) (c : Set M)
    (hc : ∀ q ∈ c, IsStarProjection q.val ∧ q ≤ p ∧ (τ q).re ≤ t)
    (hchain : IsChain (· ≤ ·) c) [Nonempty c] :
    ∃ b : M, (IsStarProjection b.val ∧ b ≤ p ∧ (τ b).re ≤ t) ∧ ∀ q ∈ c, q ≤ b := by
  letI : IsDirectedOrder c := hchain.directedOn.isDirectedOrder
  let A : c → Operator H := fun i => i.val.val
  have hA (i : c) : IsStarProjection (A i) := (hc i.val i.property).1
  have pos (i) : 0 ≤ A i := (hA i).nonneg
  have mono : Monotone A := fun _ _ h => h
  have bd (i) : ‖A i‖ ≤ 1 := (hA i).norm_le _
  obtain ⟨L,hL,hpos,lub,lim⟩ := C05.orderLimitsAndSpectralProjections.{u,u}.1 H M hM
    c A (fun i => i.val.property) pos mono ⟨1,bd⟩
  let b : M := ⟨L,hL⟩
  have tr := hτ c (fun i => i.val) pos mono ⟨1,bd⟩ b lub
  refine ⟨b, ⟨⟨?_, (ContinuousLinearMap.nonneg_iff_isPositive.mp hpos).isSelfAdjoint⟩,
    lub.2 ?_, tr.2 ?_⟩, fun q hq => lub.1 ⟨⟨q,hq⟩,rfl⟩⟩
  · have ev : ∀ᶠ i in atTop, ‖A i‖ ≤ 1 := Eventually.of_forall bd
    have hs := ((C05.boundedConvergence H c atTop A L 1 ev).2.2.2 A L 1 ev).1 lim lim
    have eq : (fun i => A i * A i) = A := funext fun i => (hA i).isIdempotentElem.eq
    change Tendsto (fun i => A i * A i) atTop (@nhds _ (C05.Spec.sot H) (L * L)) at hs
    rw [eq] at hs
    unfold C05.Spec.sot at hs lim
    rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds] at hs lim
    change L * L = L
    exact ContinuousLinearMap.ext fun x => tendsto_nhds_unique (hs x) (lim x)
  · rintro _ ⟨i,rfl⟩
    exact (hc i.val i.property).2.1
  · rintro _ ⟨i,rfl⟩
    exact (hc i.val i.property).2.2

theorem traceInterval : Spec.traceInterval.{u} := by
  intro H _ _ _ M hM hd τ hpos hnormal p hp t ht htp
  have hτ := ((C05.normality.{u,u} H M hM τ hpos).2.1.mp hnormal).1
  have pp := proj hp
  let s : Set M := {q | IsStarProjection q.val ∧ q ≤ p ∧ (τ q).re ≤ t}
  have hzero : (0 : M) ∈ s :=
    ⟨IsStarProjection.zero _, pp.nonneg, by simpa using ht⟩
  obtain ⟨q,_,hq⟩ := zorn_le_nonempty₀ s (by
    intro c hc hchain y hy
    letI : Nonempty c := ⟨⟨y,hy⟩⟩
    exact chainBound hM τ hτ p t c (fun _ h => hc h) hchain) 0 hzero
  obtain ⟨pq,hqp,hqt⟩ := hq.1
  refine ⟨q, asSub pp pq hqp, Complex.ext (le_antisymm hqt ?_) ?_⟩
  · change t ≤ (τ q).re
    by_contra! hlt
    have hn : p - q ≠ 0 := by
      intro e
      rw [sub_eq_zero.mp e] at htp
      exact (not_le.mpr hlt) htp
    have pd : IsStarProjection (p.val - q.val) := (pq.le_iff_sub pp).mp hqp
    obtain ⟨r,pr,hr,hrd,hrb⟩ := small hd τ (p-q) pd hn (t-(τ q).re) (sub_pos.mpr hlt)
    have hmul : q.val * r.val = 0 := by
      have e := (pr.le_iff_mul_eq_right pd).mp hrd
      calc
        _ = q.val * ((p.val - q.val) * r.val) := congrArg (q.val * ·) e.symm
        _ = 0 := by rw [← mul_assoc, mul_sub, (pq.le_iff_mul_eq_left pp).mp hqp,
          pq.isIdempotentElem.eq, sub_self, zero_mul]
    have hs : q + r ∈ s := by
      refine ⟨pq.add pr hmul, ?_, ?_⟩
      · change q.val + r.val ≤ p.val
        rw [add_comm]
        exact le_sub_iff_add_le.mp (show r.val ≤ p.val - q.val from hrd)
      · rw [map_add, Complex.add_re]
        linarith
    have hle : q ≤ q + r := show q.val ≤ q.val + r.val from le_add_of_nonneg_right pr.nonneg
    exact hr (add_left_cancel (show q + r = q + 0 by rw [add_zero]; exact le_antisymm (hq.2 hs hle) hle))
  · have e : star q * q = q := by
      apply Subtype.ext
      change star q.val * q.val = q.val
      rw [pq.isSelfAdjoint.star_eq, pq.isIdempotentElem.eq]
    have h := hpos q
    rw [e] at h
    exact (Complex.nonneg_iff.mp h).2.symm

end IndexGeometry.AN10.TraceInterval
