import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.BoundaryHodgePatches
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.BoundaryHodgeFlux
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
noncomputable section
open MeasureTheory Set P201Specs
open scoped ENNReal ContDiff
namespace IndexGeometry.GEO12.BoundaryHodge.Patches
open IndexGeometry.GEO12.BoundaryHodge
variable {k : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

private abbrev K := Metric.closedBall (0 : X) 1

private def radial : C(X, ↥K) where
  toFun x := ⟨(max 1 ‖x‖)⁻¹ • x, by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact le_max_right _ _⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((continuous_const.max continuous_norm).inv₀ (fun _ => by positivity)).smul continuous_id

variable {Z : Type} [TopologicalSpace Z]
private def Pair (F : Z → X → ℝ) : Prop :=
  (∀ z, Integrable (F z) μ) ∧ Continuous (fun z => ∫ x, F z x ∂μ)

private theorem pair_mul {u : Z → P201Specs.Lp ℝ ball p} (hu : Continuous u)
    (w : Z → X → ℝ) (hw : Continuous (fun y : Z × ↥K => w y.1 y.2)) :
    Pair (fun z x => u z x * w z x) := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr Metric.isBounded_ball.measure_lt_top.ne
  let q := ENNReal.conjExponent p
  let : Fact (1 ≤ q) := ⟨ENNReal.HolderConjugate.one_le q p⟩
  let W : C(Z × ↥K, ℝ) := ⟨_, hw⟩
  let T := (BoundedContinuousFunction.toLp (E := ℝ) q μ ℝ).comp
    (BoundedContinuousFunction.compContinuousCLM ℝ ℝ radial)
  let L := ContinuousMap.linearIsometryBoundedOfCompact ↥K ℝ ℝ
  let v := fun z => T (L (W.curry z))
  have hv : Continuous v := T.continuous.comp (L.continuous.comp W.curry.continuous)
  have he (z : Z) : (v z : X → ℝ) =ᵐ[μ] w z := by
    refine (BoundedContinuousFunction.coeFn_toLp q μ ℝ ((L (W.curry z)).compContinuous radial)).trans ?_
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    change w z ((max 1 ‖x‖)⁻¹ • x) = w z x
    change x ∈ Metric.ball (0 : X) 1 at hx
    rw [Metric.mem_ball, dist_zero_right] at hx
    rw [max_eq_left hx.le, inv_one, one_smul]
  constructor
  · exact fun z => (Lp.memLp (u z)).integrable_mul ((Lp.memLp (v z)).ae_eq (he z))
  · let B := ContinuousLinearMap.mul ℝ ℝ
    refine (((B.lpPairing μ p q).continuous.comp hu).clm_apply hv).congr ?_
    intro z
    change B.lpPairing μ p q (u z) (v z) = _
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    exact integral_congr_ae (Filter.EventuallyEq.rfl.mul (he z))

end IndexGeometry.GEO12.BoundaryHodge.Patches

namespace IndexGeometry.GEO12.BoundaryHodge.Patches.Flat
open IndexGeometry.GEO12.InteriorLp IndexGeometry.GEO12.BoundaryHodge
open P201Specs.Elliptic.LocalW2p
variable {V U : Domain 4}

/-- The flat Hodge system in distributional form, with h the negative
divergence. This version also applies on a doubled coordinate patch. -/
def SystemEq (U : Domain 4) (u : D → X → ℝ) (F : D → D → X → ℝ) (h : X → ℝ) : Prop :=
  (∀ i j, regularDistribution U (F i j) =
    diffLinear U {i} (regularDistribution U (u j)) -
    diffLinear U {j} (regularDistribution U (u i))) ∧
  regularDistribution U h = -(∑ j, diffLinear U {j} (regularDistribution U (u j)))

theorem SystemEq.poisson {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
    (hs : SystemEq U u F h) (i : D) :
    minusLap U (regularDistribution U (u i)) =
      diffLinear U {i} (regularDistribution U h) +
      ∑ j, diffLinear U {j} (regularDistribution U (F i j)) := by
  have comm (j : D) (T : Distribution ℝ U) :
      diffLinear U {j} (diffLinear U {i} T) = diffLinear U {i} (diffLinear U {j} T) :=
    (P102.U4.derivative_add 4 ℝ U {j} {i} T).symm.trans
      ((congrArg (fun β => distributionDerivative β T) (add_comm _ _)).trans
        (P102.U4.derivative_add 4 ℝ U {i} {j} T))
  have diag (j : D) (T : Distribution ℝ U) :
      diffLinear U {j} (diffLinear U {j} T) = diffLinear U {j,j} T :=
    (P102.U4.derivative_add 4 ℝ U {j} {j} T).symm
  simp only [hs.2, hs.1, map_neg, map_sum, map_sub, diag, Finset.sum_sub_distrib,
    minusLap, LinearMap.neg_apply, LinearMap.sum_apply]
  simp_rw [comm]
  abel

/-- First-order interior regularity for distributional solutions. No
derivative of the prescribed curl or codifferential is assumed in Lp. -/
theorem interior (p : ℝ) (hp : 1 < p) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set X))) :
    let q := ENNReal.ofReal p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : D → X → ℝ) (F : D → D → X → ℝ) (h : X → ℝ),
      (∀ i, MemLp (u i) q (domainMeasure U)) →
      (∀ i j, MemLp (F i j) q (domainMeasure U)) →
      MemLp h q (domainMeasure U) → SystemEq U u F h →
      ∀ i, WeakBounds V q 1 (C * (lpNorm (u i) q (domainMeasure U) +
        (lpNorm h q (domainMeasure U) + ∑ j, lpNorm (F i j) q (domainMeasure U)))) (u i) := by
  obtain ⟨C,hC,H⟩ := poissonSum (by decide : 1 ≤ 4) p hp hVU hU
  refine ⟨C,hC,?_⟩
  intro u F h hu hF hh hs i
  let α : Option D → MultiIndex 4 := fun j => {j.getD i}
  let f : Option D → X → ℝ := fun j => j.elim h (F i)
  have hf (j : Option D) : MemLp (f j) (ENNReal.ofReal p) (domainMeasure U) := by
    cases j with
    | none => exact hh
    | some j => exact hF i j
  have he : minusLap U (regularDistribution U (u i)) =
      ∑ j, distributionDerivative (α j) (regularDistribution U (f j)) := by
    rw [Fintype.sum_option]
    exact hs.poisson i
  have hw := H _ α f (u i) 1 (by decide) (fun j => by simp [α]) hf (hu i) he
  rw [Fintype.sum_option] at hw
  exact hw


private theorem pairing {f : X → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hf : MemLp f q (domainMeasure U)) (φ : Test ℝ U) :
    regularDistribution U f φ = ∫ x, f x * φ x ∂domainMeasure U :=
  P102.U4.regular_pairing 4 ℝ U f
    (locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out)) φ

private theorem partial_pairing {f : X → ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hf : MemLp f q (domainMeasure U)) (φ : Test ℝ U) (i : D) :
    diffLinear U {i} (regularDistribution U f) φ =
      -(∫ x, f x * partialAt φ i x ∂domainMeasure U) := by
  have h : diffLinear U {i} (regularDistribution U f) φ =
      -regularDistribution U f (P102.U4.testPartialWord U [i] φ) := by
    change distributionDerivative {i} _ _ = _
    simp [distributionDerivative, P102.U4.distributionPartial]
  rw [h, pairing hf, P102.U4.testPartialWord_coe]
  rfl

theorem ofTests {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hu : ∀ i, MemLp (u i) q (domainMeasure U))
    (hF : ∀ i j, MemLp (F i j) q (domainMeasure U)) (hh : MemLp h q (domainMeasure U))
    (curl : ∀ i j (φ : Test ℝ U),
      (∫ x, F i j x * φ x ∂domainMeasure U) =
      (∫ x, u i x * partialAt φ j x ∂domainMeasure U) -
      (∫ x, u j x * partialAt φ i x ∂domainMeasure U))
    (div : ∀ φ : Test ℝ U, (∫ x, h x * φ x ∂domainMeasure U) =
      ∑ i, ∫ x, u i x * partialAt φ i x ∂domainMeasure U) :
    SystemEq U u F h := by
  constructor
  · intro i j
    ext φ
    rw [pairing (hF i j), curl, sub_apply, partial_pairing (hu j),
      partial_pairing (hu i)]
    ring
  · ext φ
    rw [pairing hh, div, neg_apply, sum_apply]
    simp_rw [partial_pairing (hu _), Finset.sum_neg_distrib, neg_neg]

variable {I : Type} [TopologicalSpace I] {g : Metrics I} {t : I}
  {q : ℝ≥0∞} [Fact (1 ≤ q)] {k : ℕ}

theorem ofAbsolute (hg : ∀ x ∈ (ball : Set X), g.inv t x = 1)
    {a : Field q} {f : IndexGeometry.GEO12.BoundaryHodge.Data k q} (ha : Absolute g t a f) :
    SystemEq ball (fun i => a i) (fun i j => P102.U4.sobolevUnderlying (f.1 i j))
      (P102.U4.sobolevUnderlying f.2) := by
  have hi (φ : Test ℝ ball) (i j : D) : Integrable (fun x => a i x * partialAt φ j x) μ := by
    have h : Continuous (partialAt φ j) :=
      (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (pair_mul (continuous_const (y := a i) (X := Unit)) (fun _ => partialAt φ j)
      (h.comp (continuous_subtype_val.comp continuous_snd))).1 ()
  apply ofTests (q := q) (fun i => Lp.memLp (a i)) (fun _ _ => Lp.memLp _) (Lp.memLp _)
  · intro i j φ
    rw [← integral_sub (hi φ i j) (hi φ j i)]
    exact ha.1 i j φ φ.contDiff φ.tsupport_subset
  intro φ
  refine Eq.trans ?_ ((ha.2 φ φ.contDiff).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    simp [Metrics.density, hg x hx]
  · rw [← integral_finsetSum _ (fun i _ => hi φ i i)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ball.isOpen.measurableSet] with x hx
    simp [Metrics.density, hg x hx, Matrix.one_apply, ite_mul]

variable {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}

omit [Fact (1 ≤ q)] in
theorem SystemEq.differentiate (hs : SystemEq U u F h)
    (α : MultiIndex 4) {v : D → X → ℝ} {G : D → D → X → ℝ} {b : X → ℝ}
    (hv : ∀ i, distributionDerivative α (regularDistribution U (u i)) =
      regularDistribution U (v i))
    (hG : ∀ i j, distributionDerivative α (regularDistribution U (F i j)) =
      regularDistribution U (G i j))
    (hb : distributionDerivative α (regularDistribution U h) = regularDistribution U b) :
    SystemEq U v G b := by
  have comm (i : D) (T : Distribution ℝ U) :
      diffLinear U α (diffLinear U {i} T) = diffLinear U {i} (distributionDerivative α T) :=
    (P102.U4.derivative_add 4 ℝ U α {i} T).symm.trans
      ((congrArg (fun β => distributionDerivative β T) (add_comm _ _)).trans
        (P102.U4.derivative_add 4 ℝ U {i} α T))
  constructor
  · intro i j
    have hh := congrArg (diffLinear U α) (hs.1 i j)
    rw [map_sub, comm, comm, hv, hv] at hh
    exact (hG i j).symm.trans hh
  · have hh := congrArg (diffLinear U α) hs.2
    simp only [map_neg, map_sum, comm, hv] at hh
    exact hb.symm.trans hh

private theorem loc {f : X → ℝ} (hf : MemLp f q (domainMeasure U)) :
    LocallyIntegrableOn f U volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict (hf.locallyIntegrable Fact.out)

theorem SystemEq.restrict (hs : SystemEq U u F h) (l : V ≤ U)
    (hu : ∀ i, MemLp (u i) q (domainMeasure U))
    (hF : ∀ i j, MemLp (F i j) q (domainMeasure U)) (hh : MemLp h q (domainMeasure U)) :
    SystemEq V u F h := by
  let R := P102.U4.distributionRestriction (𝕜 := ℝ) l
  have hd (j i : D) : R (diffLinear U {j} (regularDistribution U (u i))) =
      diffLinear V {j} (regularDistribution V (u i)) :=
    (P201.Elliptic.LocalW2p.restrict_derivative l _ _).trans
      (congrArg (distributionDerivative {j}) (P201.Weyl.regular_restriction l _ (loc (hu i))))
  constructor
  · intro i j
    have he := congrArg R (hs.1 i j)
    rw [map_sub, hd, hd] at he
    exact (P201.Weyl.regular_restriction l _ (loc (hF i j))).symm.trans he
  · have he := congrArg R hs.2
    simp only [map_neg, map_sum, hd] at he
    exact (P201.Weyl.regular_restriction l _ (loc hh)).symm.trans he

/-- Gain one order when all components already have k derivatives. -/
theorem gain (p : ℝ) (hp : 1 < p) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set X))) :
    let e := ENNReal.ofReal p
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
      {M : ℝ} {m : ℕ}, SystemEq U u F h → (∀ i, WeakBounds U e m M (u i)) →
      (∀ i j, WeakBounds U e m M (F i j)) → WeakBounds U e m M h →
      ∀ i, WeakBounds V e (m+1) (C*M) (u i) := by
  let e := ENNReal.ofReal p
  let : Fact (1 ≤ e) := ⟨by simpa [e] using ENNReal.ofReal_le_ofReal hp.le⟩
  obtain ⟨A,hA,H⟩ := interior p hp hVU hU
  have l : V ≤ U := fun _ hx => hVU.2 (subset_closure hx)
  refine ⟨max 1 (A*6), le_max_left _ _, ?_⟩
  intro u F h M m hs hu hF hh i
  have hM : 0 ≤ M := lpNorm_nonneg.trans hh.2.1
  have h0 := ((hu i).restrict l).mono
    (le_mul_of_one_le_left hM (le_max_left 1 (A*6)))
  refine ⟨h0.1,h0.2.1,?_⟩
  intro β hβ
  by_cases hz : β = 0
  · exact h0.2.2 β (by simp [hz])
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hz
  obtain ⟨α,rfl⟩ := Multiset.exists_cons_of_mem hj
  have ha : α.card ≤ m := by simp at hβ; omega
  choose v hv hvn hve using fun t => (hu t).2.2 α ha
  choose G hG hGn hGe using fun t s => (hF t s).2.2 α ha
  obtain ⟨b,hb,hbn,hbe⟩ := hh.2.2 α ha
  have hw := H v G b hv hG hb (hs.differentiate α hve hGe hbe) i
  obtain ⟨w,hw',hwn,hwe⟩ := hw.2.2 {j} (by simp)
  refine ⟨w, hw', hwn.trans ?_, ?_⟩
  · have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hGn i j)
    simp [D] at hsum
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right 1 (A*6)) hM)
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hA
    linarith [hvn i]
  · have he := restrictWeakDerivative l (loc (hu i).1) (loc (hv i)) (hve i)
    rw [← he] at hwe
    exact (P102.U4.derivative_add 4 ℝ V {j} α _).trans hwe

/-- All integer orders on nested Euclidean patches, starting with just
an Lp field. The constants are independent of the form and its data. -/
theorem higher (p : ℝ) (hp : 1 < p) (m : ℕ) (hVU : RelativelyCompactIn V U)
    (hU : IsCompact (closure (U : Set X))) :
    let e := ENNReal.ofReal p
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
      {M : ℝ}, SystemEq U u F h → (∀ i, LpBound U e M (u i)) →
      (∀ i j, WeakBounds U e m M (F i j)) → WeakBounds U e m M h →
      ∀ i, WeakBounds V e (m+1) (C*M) (u i) := by
  let e := ENNReal.ofReal p
  let : Fact (1 ≤ e) := ⟨by simpa [e] using ENNReal.ofReal_le_ofReal hp.le⟩
  induction m generalizing V with
  | zero =>
    obtain ⟨C,hC,H⟩ := gain p hp hVU hU
    exact ⟨C,hC,fun hs hu => H hs (fun i => (hu i).weakZero)⟩
  | succ m ih =>
    obtain ⟨W,hWU,hVW⟩ :=
      P102.U4.DifferenceQuotient.exists_relativelyCompact_open hVU.1 hVU.2
    have l : W ≤ U := fun _ hx => hWU.2 (subset_closure hx)
    obtain ⟨A,hA,H⟩ := ih hWU
    obtain ⟨B,hB,J⟩ := gain p hp (show RelativelyCompactIn V W from ⟨hVU.1,hVW⟩) hWU.1
    refine ⟨B*A,one_le_mul_of_one_le_of_one_le hB hA,?_⟩
    intro u F h M hs hu hF hh i
    have down {v : X → ℝ} (hv : WeakBounds U e (m+1) M v) :
        WeakBounds U e m M v :=
      ⟨hv.1,hv.2.1,fun β hβ => hv.2.2 β (by omega)⟩
    have bound := H hs hu (fun i j => down (hF i j)) (down hh)
    have he := hs.restrict l (fun i => (hu i).1) (fun i j => (hF i j).1) hh.1
    have hm := le_mul_of_one_le_left (lpNorm_nonneg.trans hh.2.1) hA
    rw [mul_assoc]
    exact J he bound (fun i j => ((hF i j).restrict l).mono hm)
      ((hh.restrict l).mono hm) i


theorem toSobolev {M : ℝ} {v : X → ℝ} (hv : WeakBounds V q k M v) :
    ∃ w : W ℝ V k q, (P102.U4.sobolevUnderlying w : X → ℝ) =ᵐ[domainMeasure V] v ∧
      ‖w‖ ≤ Fintype.card (P102.U4.SobolevIndex 4 k) * M := by
  have reg (f : X → ℝ) (hf : MemLp f q (domainMeasure V)) :
      regularDistribution V (hf.toLp f) = regularDistribution V f :=
    (P102.U4.regular_injectivity 4 ℝ V _ _
      (loc (Lp.memLp (hf.toLp f))) (loc hf)).mpr hf.coeFn_toLp
  have deriv (α : P102.U4.SobolevIndex 4 k) :
      ∃ d : P201Specs.Lp ℝ V q, ‖d‖ ≤ M ∧
        distributionDerivative α.val (regularDistribution V (hv.1.toLp v)) =
          regularDistribution V d := by
    obtain ⟨f,hf,hb,he⟩ := hv.2.2 α.val α.property
    exact ⟨hf.toLp f, by rw [Lp.norm_toLp, toReal_eLpNorm]; exact hb,
      by rw [reg, reg, he]⟩
  have mem : hv.1.toLp v ∈ Set.range (@P102.U4.sobolevUnderlying 4 ℝ _ V k q _) := by
    rw [P102.U4.sobolev_range]
    intro α hα
    obtain ⟨d,_,hd⟩ := deriv ⟨α,hα⟩
    exact ⟨d,hd⟩
  obtain ⟨w,hw⟩ := mem
  refine ⟨w, by rw [hw]; exact hv.1.coeFn_toLp, ?_⟩
  rw [P102.U4.sobolev_norm V k q]
  calc
    _ ≤ ∑ _ : P102.U4.SobolevIndex 4 k, M := by
      apply Finset.sum_le_sum
      intro α _
      obtain ⟨d,hd,he⟩ := deriv α
      rw [← hw] at he
      rw [← P102.U4.sobolev_derivative_unique V k q w α d he]
      exact hd
    _ = _ := by simp

theorem fromSobolev (w : W ℝ U k q) : WeakBounds U q k ‖w‖ (P102.U4.sobolevUnderlying w) := by
  have bound (α : P102.U4.SobolevIndex 4 k) :
      lpNorm (P102.U4.sobolevDerivative w α) q (domainMeasure U) ≤ ‖w‖ := by
    rw [← toReal_eLpNorm, ← Lp.norm_def, P102.U4.sobolev_norm U k q]
    exact Finset.single_le_sum (fun β _ => norm_nonneg (P102.U4.sobolevDerivative w β))
      (Finset.mem_univ α)
  refine ⟨Lp.memLp _, bound (P102.U4.zeroSobolevIndex 4 k), ?_⟩
  intro β hb
  exact ⟨_,Lp.memLp _,bound ⟨β,hb⟩,P102.U4.sobolev_derivative_distribution U k q w ⟨β,hb⟩⟩

theorem absoluteInterior (hq : 1 < q) (ht : q < ⊤) (k : ℕ)
    (hV : RelativelyCompactIn V ball) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : I}, (∀ x ∈ (ball : Set X), g.inv t x = 1) →
      ∀ (a : Field q) (f : IndexGeometry.GEO12.BoundaryHodge.Data k q), Absolute g t a f →
      ∃ w : D → W ℝ V (k+1) q,
        (∀ i, (P102.U4.sobolevUnderlying (w i) : X → ℝ) =ᵐ[domainMeasure V] (a i : X → ℝ)) ∧
        (∑ i, ‖w i‖) ≤ C * (‖a‖ + ‖f‖) := by
  have hp : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hq
  have H := higher q.toReal hp k hV Metric.isBounded_ball.isCompact_closure
  simp only [ENNReal.ofReal_toReal ht.ne] at H
  obtain ⟨A,hA,H⟩ := H
  let N : ℝ := Fintype.card (P102.U4.SobolevIndex 4 (k+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨4*N*A, by have : 0 ≤ A := zero_le_one.trans hA; positivity, ?_⟩
  intro t hg a f ha
  let M := ‖a‖ + ‖f‖
  have hu (i : D) : LpBound ball q M (a i) := by
    refine ⟨Lp.memLp _,?_⟩
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact (norm_le_pi_norm a i).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hf : ‖f.1‖ ≤ M ∧ ‖f.2‖ ≤ M := by
    have hle : ‖f‖ ≤ M := le_add_of_nonneg_left (norm_nonneg _)
    rwa [Prod.norm_def, max_le_iff] at hle
  have hw := H (ofAbsolute hg ha) hu (fun i j =>
    (fromSobolev (f.1 i j)).mono ((norm_le_pi_norm (f.1 i) j).trans
      ((norm_le_pi_norm f.1 i).trans hf.1))) ((fromSobolev f.2).mono hf.2)
  choose w he hb using fun i => toSobolev (hw i)
  refine ⟨w,he,(Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, D, Fintype.card_fin, nsmul_eq_mul]
  unfold N M
  norm_num
  ring_nf
  exact le_rfl

end IndexGeometry.GEO12.BoundaryHodge.Patches.Flat

namespace IndexGeometry.GEO12.BoundaryHodge.Patches.Reflection
open IndexGeometry.GEO12.InteriorLp IndexGeometry.GEO12.BoundaryHodge
open P201Specs.Elliptic.LocalW2p
open Filter Topology

def upper : Domain 4 := ⟨(ball : Set X) ∩ {x | 0 < x 0},
  ball.isOpen.inter (isOpen_lt continuous_const (by fun_prop))⟩

def sign (i : D) : ℝ := if i = 0 then -1 else 1

@[simp] theorem sign_sq (i : D) : sign i * sign i = 1 := by
  unfold sign
  split <;> norm_num

@[simp] theorem norm_sign (i : D) : ‖sign i‖ = 1 := by
  unfold sign
  split <;> simp

def R : X ≃ₗᵢ[ℝ] X where
  toFun x := WithLp.toLp 2 (fun i => sign i * x i)
  invFun x := WithLp.toLp 2 (fun i => sign i * x i)
  left_inv x := by ext i; simp [← mul_assoc]
  right_inv x := by ext i; simp [← mul_assoc]
  map_add' x y := by ext i; simp [mul_add]
  map_smul' c x := by ext i; simp [mul_left_comm]
  norm_map' x := by
    have h (i : D) : |sign i| = 1 := norm_sign i
    simp [EuclideanSpace.norm_eq, h]

@[simp] theorem R_apply (x : X) (i : D) : R x i = sign i * x i := rfl

@[simp] theorem invol (x : X) : R (R x) = x := R.left_inv x

theorem R_basis (i : D) : R (coordinate 4 i) = sign i • coordinate 4 i := by
  ext j
  by_cases h : j = i
  · subst j; simp
  simp [coordinate, P102.U4.coordinateVector, EuclideanSpace.basisFun_apply, h]

abbrev ν := domainMeasure upper

theorem preserves : MeasurePreserving R μ μ := by
  have h := R.measurePreserving.restrict_preimage ball.isOpen.measurableSet
  have he : R ⁻¹' (ball : Set X) = ball := by
    ext x
    simp [ball, Metric.mem_ball]
  rw [he] at h
  exact h

theorem upper_restrict : μ.restrict (upper : Set X) = ν := by
  unfold μ domainMeasure
  rw [Measure.restrict_restrict upper.isOpen.measurableSet, inter_eq_left.mpr
    (show (upper : Set X) ⊆ ball from fun _ hx => hx.1)]

def zeroUp (f : X → ℝ) := (upper : Set X).indicator f

/-- Even (c = 1) or odd (c = -1) reflection of an Lp class. -/
def extend (c : ℝ) (f : X → ℝ) := zeroUp f + c • (zeroUp f ∘ R)

theorem onUpper (c : ℝ) (f : X → ℝ) : EqOn (extend c f) f (upper : Set X) := by
  intro x hx
  have hn : R x ∉ (upper : Set X) := by
    intro he
    have h : 0 < R x 0 := he.2
    simp [sign] at h
    exact (not_lt.mpr (le_of_lt hx.2)) h
  simp [extend, zeroUp, hx, hn]

variable {q : ℝ≥0∞} [Fact (1 ≤ q)] {M : ℝ} {f : X → ℝ}

omit [Fact (1 ≤ q)] in
theorem memZero (hf : MemLp f q ν) : MemLp (zeroUp f) q μ := by
  apply (memLp_indicator_iff_restrict upper.isOpen.measurableSet.nullMeasurableSet).mpr
  rwa [upper_restrict]

theorem bound (hf : LpBound upper q M f) {c : ℝ} (hc : ‖c‖ = 1) :
    LpBound ball q (2*M) (extend c f) := by
  have hz := memZero hf.1
  have h1 : lpNorm (zeroUp f) q μ ≤ M := by
    rw [← toReal_eLpNorm, zeroUp, eLpNorm_indicator_eq_eLpNorm_restrict
      upper.isOpen.measurableSet.nullMeasurableSet, upper_restrict, toReal_eLpNorm]
    exact hf.2
  have he : lpNorm (zeroUp f ∘ R) q μ = lpNorm (zeroUp f) q μ := by
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_comp_measurePreserving
      hz.aestronglyMeasurable preserves]
  refine ⟨hz.add ((hz.comp_measurePreserving preserves).const_smul c), ?_⟩
  unfold extend
  apply (lpNorm_add_le hz Fact.out).trans
  rw [lpNorm_const_smul, he, coe_nnnorm, hc, one_mul, two_mul]
  exact add_le_add h1 h1

theorem intMul (hf : MemLp f q μ) {φ : X → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => f x * φ x) μ := by
  have h := (pair_mul (continuous_const (y := hf.toLp f) (X := Unit)) (fun _ => φ)
    (hφ.comp (continuous_subtype_val.comp continuous_snd))).1 ()
  exact h.congr (hf.coeFn_toLp.mul EventuallyEq.rfl)

theorem paired (hf : MemLp f q ν) (c : ℝ) {φ : X → ℝ} (hφ : Continuous φ) :
    (∫ x, extend c f x * φ x ∂μ) =
      ∫ x, f x * (φ x + c * φ (R x)) ∂ν := by
  have hz := memZero hf
  let G := fun x => zeroUp f x * (c * φ (R x))
  have hi : Integrable G μ := intMul hz (continuous_const.mul (hφ.comp R.continuous))
  have he : (fun x => extend c f x * φ x) =
      (fun x => zeroUp f x * φ x) + G ∘ R := by
    ext x
    simp [extend, G]
    ring
  rw [he, integral_add' (intMul hz hφ) ((preserves.integrable_comp hi.1).mpr hi),
    show (∫ x, (G ∘ R) x ∂μ) = ∫ x, G x ∂μ from preserves.integral_comp R.toHomeomorph.measurableEmbedding G,
    ← integral_add (intMul hz hφ) hi, ← upper_restrict,
    ← integral_indicator upper.isOpen.measurableSet]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  by_cases hx : x ∈ (upper : Set X) <;> simp [G,zeroUp,hx,mul_add]

def pull (φ : Test ℝ ball) : Test ℝ ball where
  toFun := φ ∘ R
  contDiff' := φ.contDiff.comp R.contDiff
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph R.toHomeomorph
  tsupport_subset' := by
    intro x hx
    have h : R x ∈ (ball : Set X) :=
      φ.tsupport_subset (tsupport_comp_subset_preimage φ R.continuous hx)
    simpa [ball, Metric.mem_ball] using h

def foldTest (φ : Test ℝ ball) (c : ℝ) : Test ℝ ball := φ + c • pull φ

theorem foldPartial (φ : Test ℝ ball) (c : ℝ) (i : D) (x : X) :
    partialAt (foldTest φ c) i x =
    partialAt φ i x + c * sign i * partialAt φ i (R x) := by
  have hd := φ.contDiff.differentiable (by simp)
  have hh := (hd x).hasFDerivAt.add
    (((hd (R x)).hasFDerivAt.comp x R.toContinuousLinearEquiv.hasFDerivAt).const_smul c)
  change fderiv ℝ ((φ : X → ℝ) + c • ((φ : X → ℝ) ∘ R)) x (coordinate 4 i) = _
  rw [hh.fderiv]
  change partialAt φ i x + c * (fderiv ℝ φ (R x) (R (coordinate 4 i))) = _
  rw [R_basis, map_smul, smul_eq_mul, ← mul_assoc]
  rfl

theorem pairedPartial (hf : MemLp f q ν) (c : ℝ) (φ : Test ℝ ball) (i : D) :
    (∫ x, extend (c * sign i) f x * partialAt φ i x ∂μ) =
      ∫ x, f x * partialAt (foldTest φ c) i x ∂ν := by
  have h : Continuous (partialAt φ i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [paired hf _ h]
  simp_rw [foldPartial]

theorem R_fixed {x : X} (hx : x 0 = 0) : R x = x := by
  ext i
  by_cases hi : i = 0
  · simp [hi,hx]
  simp [sign, hi]

theorem odd_zero (φ : Test ℝ ball) {i j : D} (hne : i ≠ j) (hn : i = 0 ∨ j = 0)
    (x : X) (hx : x 0 = 0) : foldTest φ (sign i * sign j) x = 0 := by
  change φ x + sign i * sign j * φ (R x) = 0
  rw [R_fixed hx]
  rcases hn with rfl | rfl
  · simp [sign, Ne.symm hne]
  · simp [sign, hne]

variable {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}

def CurlTest (u : D → X → ℝ) (F : D → D → X → ℝ) (i j : D) (φ : X → ℝ) :=
  (∫ x, F i j x * φ x ∂ν) = (∫ x, u i x * partialAt φ j x ∂ν) -
    (∫ x, u j x * partialAt φ i x ∂ν)

def Normal (u : D → X → ℝ) (h : X → ℝ) :=
  ∀ φ : Test ℝ ball, (∫ x, h x * φ x ∂ν) = ∑ i, ∫ x, u i x * partialAt φ i x ∂ν

def one (u : D → X → ℝ) (i : D) := extend (sign i) (u i)
def two (F : D → D → X → ℝ) (i j : D) := extend (sign i * sign j) (F i j)

theorem reflected (hu : ∀ i, MemLp (u i) q ν)
    (hF : ∀ i j, MemLp (F i j) q ν) (hh : MemLp h q ν)
    (curl : ∀ i j (φ : Test ℝ ball), (i ≠ j → i = 0 ∨ j = 0 → ∀ x : X, x 0 = 0 → φ x = 0) →
      CurlTest u F i j φ)
    (div : Normal u h) : Flat.SystemEq ball (one u) (two F) (extend 1 h) := by
  have mem {g : X → ℝ} (hg : MemLp g q ν) (c : ℝ) : MemLp (extend c g) q μ :=
    (memZero hg).add (((memZero hg).comp_measurePreserving preserves).const_smul c)
  apply Flat.ofTests (q := q) (fun i => mem (hu i) _) (fun i j => mem (hF i j) _) (mem hh 1)
  · intro i j φ
    have he := curl i j (foldTest φ (sign i * sign j)) (fun h₁ h₂ => odd_zero φ h₁ h₂)
    unfold CurlTest at he
    rw [← pairedPartial (hu i), ← pairedPartial (hu j),
      show sign i * sign j * sign j = sign i by rw [mul_assoc, sign_sq, mul_one],
      show sign i * sign j * sign i = sign j by rw [mul_comm (sign i), mul_assoc, sign_sq, mul_one]] at he
    rw [paired (hF i j) _ φ.continuous]
    exact he
  intro φ
  rw [paired hh _ φ.continuous]
  refine (div (foldTest φ 1)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← pairedPartial (hu i), one_mul]

open Real (smoothTransition)

def cut (n : ℕ) (x : X) := smoothTransition (n * x 0 - 1)

theorem cutSmooth (n : ℕ) : ContDiff ℝ ∞ (cut n) := by
  apply Real.smoothTransition.contDiff.comp
  fun_prop

theorem cutSupport (n : ℕ) (φ : Test ℝ ball) :
    tsupport (cut n * (φ : X → ℝ)) ⊆ (upper : Set X) := by
  intro x hx
  refine ⟨φ.tsupport_subset (tsupport_mul_subset_right hx), ?_⟩
  have h : x ∈ {y : X | 1 ≤ (n : ℝ) * y 0} := by
    apply closure_minimal _ (isClosed_le continuous_const (by fun_prop))
      (tsupport_mul_subset_left hx : x ∈ tsupport (cut n))
    intro y hy
    exact le_of_not_gt fun h => hy (Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h.le))
  change 1 ≤ (n : ℝ) * x 0 at h
  exact pos_of_mul_pos_right (zero_lt_one.trans_le h) (Nat.cast_nonneg _)

theorem cutEventually {x : X} (hx : x ∈ (upper : Set X)) :
    ∀ᶠ n : ℕ in atTop, cut n =ᶠ[𝓝 x] fun _ => 1 := by
  have h : 0 < x 0 := hx.2
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2 / x 0))]
    with n hn
  have ht : 1 < (n : ℝ) * x 0 - 1 := by linarith [(div_lt_iff₀ h).mp hn]
  filter_upwards [(isOpen_lt continuous_const
    (show Continuous (fun y : X => (n : ℝ) * y 0 - 1) by fun_prop)).mem_nhds ht] with y hy
  exact Real.smoothTransition.one_of_one_le (le_of_lt hy)

theorem cutPartial (n : ℕ) (i : D) (x : X) :
    partialAt (cut n) i x =
      deriv smoothTransition (n * x 0 - 1) * (n * coordinate 4 i 0) := by
  let L : X →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h := (Real.smoothTransition.contDiff.differentiable (n := 1) (by simp)
    ((n : ℝ) * x 0 - 1)).hasDerivAt.comp_hasFDerivAt x
      ((L.hasFDerivAt.const_smul (n : ℝ)).sub_const 1)
  exact DFunLike.congr_fun h.fderiv (coordinate 4 i)


theorem cutLe (n : ℕ) (x : X) : ‖cut n x‖ ≤ 1 := by
  rw [cut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem linearVanish (φ : Test ℝ ball) (hz : ∀ x : X, x 0 = 0 → φ x = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ (upper : Set X), ‖φ x‖ ≤ L * x 0 := by
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport
    φ.hasCompactSupport φ.contDiff (by simp)
  refine ⟨L,L.coe_nonneg,?_⟩
  intro x hx
  let y := x - x 0 • coordinate 4 0
  have hy : y 0 = 0 := by
    simp [y, coordinate, P102.U4.coordinateVector]
  have h := hL.dist_le_mul x y
  rw [hz y hy, dist_zero_right, dist_eq_norm, show x - y = x 0 • coordinate 4 0 by
    unfold y; abel, norm_smul, Real.norm_of_nonneg (le_of_lt hx.2)] at h
  simpa [coordinate, P102.U4.coordinateVector] using h

theorem transitionBound : ∃ B : ℝ, 0 ≤ B ∧
    ∀ t : ℝ, 0 ≤ t → ‖deriv smoothTransition (t - 1)‖ * t ≤ B := by
  have h : Continuous (fun t : ℝ => ‖deriv smoothTransition (t - 1)‖ * t) :=
    (((Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by simp)).comp
      (continuous_id.sub continuous_const)).norm.mul continuous_id
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 2)).exists_bound_of_continuousOn h.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro t ht
  by_cases h2 : t ≤ 2
  · exact (le_abs_self _).trans ((hB t ⟨ht,h2⟩).trans (le_max_left _ _))
  have he : smoothTransition =ᶠ[𝓝 (t-1)] fun _ => 1 := by
    filter_upwards [lt_mem_nhds (show 1 < t-1 by linarith)] with y hy
    exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
  rw [he.deriv_eq, deriv_const', norm_zero, zero_mul]
  exact le_max_right _ _

theorem cutErrorBound (φ : Test ℝ ball) (i : D)
    (hz : i = 0 → ∀ x : X, x 0 = 0 → φ x = 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ (upper : Set X), ‖φ x * partialAt (cut n) i x‖ ≤ C := by
  by_cases hi : i = 0
  · subst i
    obtain ⟨L,hL,hφ⟩ := linearVanish φ (hz rfl)
    obtain ⟨B,_,hB⟩ := transitionBound
    refine ⟨L*B,?_⟩
    intro n x hx
    rw [cutPartial, show coordinate 4 0 0 = 1 by simp [coordinate,P102.U4.coordinateVector],
      mul_one, norm_mul, norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have hx' : 0 ≤ x 0 := le_of_lt hx.2
    apply (mul_le_mul_of_nonneg_right (hφ x hx) (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (hB (n*x 0) (by positivity)) hL)
    exact le_of_eq (by ring)
  · refine ⟨0,fun n x _ => ?_⟩
    rw [cutPartial, show coordinate 4 i 0 = 0 by
      simp [coordinate,P102.U4.coordinateVector, Ne.symm hi]]
    simp

theorem cutDerivativeBound (φ : Test ℝ ball) (i : D)
    (hz : i = 0 → ∀ x : X, x 0 = 0 → φ x = 0) :
    ∃ C : ℝ, ∀ n : ℕ, ∀ x ∈ (upper : Set X),
      ‖partialAt (cut n * (φ : X → ℝ)) i x‖ ≤ C := by
  obtain ⟨B,hB⟩ := cutErrorBound φ i hz
  have hd : Continuous (partialAt φ i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨A,hA⟩ := (φ.hasCompactSupport.fderiv_apply (𝕜 := ℝ) (coordinate 4 i)).exists_bound_of_continuous hd
  refine ⟨A+B,?_⟩
  intro n x hx
  have he := (((cutSmooth n).differentiable (by simp) x).hasFDerivAt.mul
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  unfold partialAt
  rw [he]
  change ‖cut n x * partialAt φ i x + φ x * partialAt (cut n) i x‖ ≤ _
  apply (norm_add_le _ _).trans
  apply add_le_add _ (hB n x hx)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (cutLe n x)).trans (hA x)

private theorem intUp (hf : MemLp f q ν) : Integrable f ν := by
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr
    (Metric.isBounded_ball.subset (show (upper : Set X) ⊆ Metric.ball (0 : X) 1 from
      fun _ hx => hx.1)).measure_lt_top.ne
  exact hf.integrable Fact.out

theorem converge (hf : MemLp f q ν) {ψ : ℕ → X → ℝ} {ψ₀ : X → ℝ}
    (hs : ∀ n, Continuous (ψ n)) (hb : ∃ C : ℝ, ∀ n, ∀ x ∈ (upper : Set X), ‖ψ n x‖ ≤ C)
    (he : ∀ x ∈ (upper : Set X), ∀ᶠ n in atTop, ψ n x = ψ₀ x) :
    Tendsto (fun n => ∫ x, f x * ψ n x ∂ν) atTop (𝓝 (∫ x, f x * ψ₀ x ∂ν)) := by
  obtain ⟨C,hC⟩ := hb
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ * C)
    (fun n => hf.aestronglyMeasurable.mul (hs n).aestronglyMeasurable)
    ((intUp hf).norm.mul_const C)
  · intro n
    filter_upwards [ae_restrict_mem upper.isOpen.measurableSet] with x hx
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul_of_nonneg_left (hC n x hx) (norm_nonneg _)
  · filter_upwards [ae_restrict_mem upper.isOpen.measurableSet] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he x hx] with n hn
    rw [Pi.mul_apply, hn]

theorem valueLimit (hf : MemLp f q ν) (φ : Test ℝ ball) :
    Tendsto (fun n => ∫ x, f x * (cut n * (φ : X → ℝ)) x ∂ν) atTop
      (𝓝 (∫ x, f x * φ x ∂ν)) := by
  apply converge hf (fun n => (cutSmooth n).continuous.mul φ.continuous)
  · obtain ⟨C,hC⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
    refine ⟨C,fun n x _ => ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (cutLe n x)).trans (hC x)
  intro x hx
  filter_upwards [cutEventually hx] with n hn
  simp [hn.eq_of_nhds]

theorem derivativeLimit (hf : MemLp f q ν) (φ : Test ℝ ball) (i : D)
    (hz : i = 0 → ∀ x : X, x 0 = 0 → φ x = 0) :
    Tendsto (fun n => ∫ x, f x * partialAt (cut n * (φ : X → ℝ)) i x ∂ν) atTop
      (𝓝 (∫ x, f x * partialAt φ i x ∂ν)) := by
  apply converge hf _ (cutDerivativeBound φ i hz)
  · intro x hx
    filter_upwards [cutEventually hx] with n hn
    have he : cut n * (φ : X → ℝ) =ᶠ[𝓝 x] (φ : X → ℝ) := by
      filter_upwards [hn] with y hy
      simp [hy]
    rw [partialAt, he.fderiv_eq]
    rfl
  · intro n
    exact (((cutSmooth n).mul φ.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const

/-- The curl is only prescribed against tests supported in the open
half-ball. A mixed component needs a test vanishing on the flat face. -/
theorem curlUpToFace (hu : ∀ i, MemLp (u i) q ν)
    (hF : ∀ i j, MemLp (F i j) q ν)
    (curl : ∀ i j (φ : Test ℝ upper), CurlTest u F i j φ)
    (i j : D) (φ : Test ℝ ball)
    (hz : i ≠ j → i = 0 ∨ j = 0 → ∀ x : X, x 0 = 0 → φ x = 0) :
    CurlTest u F i j φ := by
  have h (n : ℕ) : CurlTest u F i j (cut n * (φ : X → ℝ)) :=
    curl i j ⟨_, (cutSmooth n).mul φ.contDiff,
      φ.hasCompactSupport.mul_left, cutSupport n φ⟩
  unfold CurlTest at h ⊢
  apply tendsto_nhds_unique (valueLimit (hF i j) φ)
  simp_rw [h]
  by_cases hij : i = j
  · subst j
    simp
  exact (derivativeLimit (hu i) φ j (fun hj => hz hij (.inr hj))).sub
    (derivativeLimit (hu j) φ i (fun hi => hz hij (.inl hi)))

theorem doubleSystem (hu : ∀ i, MemLp (u i) q ν)
    (hF : ∀ i j, MemLp (F i j) q ν) (hh : MemLp h q ν)
    (curl : ∀ i j (φ : Test ℝ upper), CurlTest u F i j φ)
    (div : Normal u h) : Flat.SystemEq ball (one u) (two F) (extend 1 h) :=
  reflected hu hF hh (curlUpToFace hu hF curl) div

/-- Reflection also works when the flux in the codifferential equation
is distinct from the covector whose exterior derivative is given. -/
theorem doubleFlux {b : D → X → ℝ} (hb : ∀ i, MemLp (b i) q ν)
    (hh : MemLp h q ν) (div : Normal b h) :
    regularDistribution ball (extend 1 h) =
      -(∑ i, diffLinear ball {i} (regularDistribution ball (one b i))) := by
  have mem {g : X → ℝ} (hg : MemLp g q ν) (c : ℝ) : MemLp (extend c g) q μ :=
    (memZero hg).add (((memZero hg).comp_measurePreserving preserves).const_smul c)
  ext φ
  rw [Flat.pairing (mem hh 1), paired hh _ φ.continuous, neg_apply, sum_apply,
    ← Finset.sum_neg_distrib]
  refine (div (foldTest φ 1)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← pairedPartial (hb i), one_mul, one, Flat.partial_pairing (mem (hb i) _), neg_neg]

variable {V : Domain 4}

theorem upperReg (hq : 1 < q) (ht : q < ⊤) (hV : RelativelyCompactIn V ball) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
      {A : ℝ}, (∀ i, LpBound upper q A (u i)) →
      (∀ i j, LpBound upper q A (F i j)) → LpBound upper q A h →
      (∀ i j (φ : Test ℝ upper), CurlTest u F i j φ) → Normal u h →
      ∀ i, WeakBounds V q 1 (C*A) (one u i) := by
  have hp : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top ht.ne).mpr hq
  have H := Flat.interior q.toReal hp hV Metric.isBounded_ball.isCompact_closure
  simp only [ENNReal.ofReal_toReal ht.ne] at H
  obtain ⟨B,hB,H⟩ := H
  refine ⟨B*12,by positivity,?_⟩
  intro u F h A hu hF hh curl div i
  have h1 (j : D) : LpBound ball q (2*A) (one u j) := bound (hu j) (norm_sign j)
  have h2 (l j : D) : LpBound ball q (2*A) (two F l j) :=
    bound (hF l j) (by rw [norm_mul, norm_sign, norm_sign, one_mul])
  have h3 := bound hh (norm_one (α := ℝ))
  have he := doubleSystem (fun j => (hu j).1) (fun l j => (hF l j).1) hh.1 curl div
  have hw := H _ _ _ (fun j => (h1 j).1) (fun l j => (h2 l j).1) h3.1 he i
  apply hw.mono
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hB
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun j _ => (h2 i j).2)
  simp [D] at hs
  linarith [(h1 i).2,h3.2]

/-- First-order weak boundary regularity on an open half-ball. V can
intersect the flat face. No trace of the tangential components is required. -/
theorem upperEstimate (hq : 1 < q) (ht : q < ⊤) (hV : RelativelyCompactIn V ball) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : D → X → ℝ} {F : D → D → X → ℝ} {h : X → ℝ}
      {A : ℝ}, (∀ i, LpBound upper q A (u i)) →
      (∀ i j, LpBound upper q A (F i j)) → LpBound upper q A h →
      (∀ i j (φ : Test ℝ upper), CurlTest u F i j φ) → Normal u h →
      ∃ w : D → W ℝ (V ⊓ upper) 1 q,
        (∀ i, (P102.U4.sobolevUnderlying (w i) : X → ℝ) =ᵐ[domainMeasure (V ⊓ upper)] u i) ∧
        (∑ i, ‖w i‖) ≤ C * A := by
  obtain ⟨B,hB,H⟩ := upperReg hq ht hV
  refine ⟨4 * Fintype.card (P102.U4.SobolevIndex 4 1) * B, by positivity, ?_⟩
  intro u F h A hu hF hh curl div
  have hw := H hu hF hh curl div
  choose w he hb using fun i => Flat.toSobolev
    ((hw i).restrict (show V ⊓ upper ≤ V from inf_le_left))
  refine ⟨w,fun i => (he i).trans ?_,(Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => hb i)).trans ?_⟩
  · filter_upwards [ae_restrict_mem (V ⊓ upper).isOpen.measurableSet] with x hx
    exact onUpper _ _ hx.2
  · simp [D, mul_assoc]

/-- A tangential derivative commutes with either parity of extension.
There is no jump term, even when the function itself has no trace. -/
theorem tangential {d : X → ℝ} {i : D} (hi : i ≠ 0)
    (hf : MemLp f q ν) (hd : MemLp d q ν)
    (he : distributionDerivative {i} (regularDistribution upper f) =
      regularDistribution upper d) (c : ℝ) :
    distributionDerivative {i} (regularDistribution ball (extend c f)) =
      regularDistribution ball (extend c d) := by
  have mem {g : X → ℝ} (hg : MemLp g q ν) : MemLp (extend c g) q μ :=
    (memZero hg).add (((memZero hg).comp_measurePreserving preserves).const_smul c)
  have test (φ : Test ℝ upper) :
      (∫ x, d x * φ x ∂ν) = -(∫ x, f x * partialAt φ i x ∂ν) := by
    rw [← Flat.pairing hd, ← he]
    exact Flat.partial_pairing hf φ i
  have test' (φ : Test ℝ ball) :
      (∫ x, d x * φ x ∂ν) = -(∫ x, f x * partialAt φ i x ∂ν) := by
    refine tendsto_nhds_unique (valueLimit hd φ)
      ((derivativeLimit hf φ i (fun h => (hi h).elim)).neg.congr ?_)
    intro n
    exact (test ⟨_, (cutSmooth n).mul φ.contDiff,
      φ.hasCompactSupport.mul_left, cutSupport n φ⟩).symm
  ext φ
  change diffLinear ball {i} (regularDistribution ball (extend c f)) φ = _
  rw [Flat.partial_pairing (mem hf), Flat.pairing (mem hd), paired hd _ φ.continuous]
  have h := test' (foldTest φ c)
  rw [← pairedPartial hf, show sign i = 1 by simp [sign,hi], mul_one] at h
  exact h.symm

variable {k : ℕ} {U : Domain 4}

theorem weakCongr {g : X → ℝ} (hf : WeakBounds U q k M f)
    (he : EqOn g f (U : Set X)) : WeakBounds U q k M g := by
  have ha : g =ᵐ[domainMeasure U] f :=
    (ae_restrict_mem U.isOpen.measurableSet).mono (fun _ hx => he hx)
  have hg := hf.1.ae_eq ha.symm
  have hr := (P102.U4.regular_injectivity 4 ℝ U _ _ (Flat.loc hg) (Flat.loc hf.1)).mpr ha
  refine ⟨hg,?_,?_⟩
  · rw [← toReal_eLpNorm, eLpNorm_congr_ae ha, toReal_eLpNorm]; exact hf.2.1
  · change regularDistribution U g = regularDistribution U f at hr
    rw [hr]
    exact hf.2.2

end IndexGeometry.GEO12.BoundaryHodge.Patches.Reflection

namespace IndexGeometry.GEO12.BoundaryHodge.Patches
open Reflection Flux IndexGeometry.GEO12.InteriorLp
variable {A : Coeff} {k : ℕ} {η L : ℝ} {b : Bool}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : VectorField} {F : Tensor} {h : X → ℝ}

theorem subClosed (b : Bool) : (patch b 1 : Set X) ⊆ closedPatch b := by
  cases b
  · exact Metric.ball_subset_closedBall
  · exact fun x hx => ⟨Metric.ball_subset_closedBall hx.1, (show 0 < x 0 from hx.2).le⟩

theorem patchConvex (b : Bool) : Convex ℝ (closedPatch b) := by
  cases b
  · exact convex_closedBall _ _
  · refine (convex_closedBall (0 : X) 1).inter ?_
    intro x hx y hy a c ha hc _
    change 0 ≤ a * x 0 + c * y 0
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hc hy)

theorem patchUnique (b : Bool) : UniqueDiffOn ℝ (closedPatch b) := by
  apply uniqueDiffOn_convex (patchConvex b)
  apply Set.Nonempty.mono (interior_maximal (subClosed b) (patch b 1).isOpen)
  refine ⟨(1/2 : ℝ) • coordinate 4 0, ?_⟩
  have h : (1/2 : ℝ) • coordinate 4 0 ∈ (ball : Set X) := by
    change _ ∈ Metric.ball (0 : X) 1
    rw [Metric.mem_ball,dist_zero_right,norm_smul]
    norm_num [coordinate, P102.U4.coordinateVector]
  cases b
  · exact h
  · refine ⟨h, ?_⟩
    change 0 < (1/2 : ℝ) * coordinate 4 0 0
    norm_num [coordinate, P102.U4.coordinateVector]

theorem Regular.lip (ha : Regular b k η L A) (i j : D)
    {x y : X} (hx : x ∈ closedPatch b) (hy : y ∈ closedPatch b) :
    ‖A x i j - A y i j‖ ≤ L * dist x y := by
  rw [dist_eq_norm]
  refine (patchConvex b).norm_image_sub_le_of_norm_fderivWithin_le
    ((ha.smooth i j).differentiableOn (by simp)) (fun z hz => ?_) hy hx
  rw [← norm_iteratedFDerivWithin_one _ (patchUnique b z hz)]
  exact ha.jets i j 1 (by omega) z hz

def mirror (A : Coeff) : Coeff := fun x =>
  if 0 ≤ x 0 then A x else Matrix.of fun i j => sign i * sign j * A (R x) i j

theorem reflBall {x : X} (hx : x ∈ (ball : Set X)) : R x ∈ (ball : Set X) := by
  change R x ∈ Metric.ball (0 : X) 1
  change x ∈ Metric.ball (0 : X) 1 at hx
  simpa [Metric.mem_ball] using hx

theorem upperClosed {x : X} (hx : x ∈ (ball : Set X)) (h : 0 ≤ x 0) :
    x ∈ closedPatch true := ⟨Metric.ball_subset_closedBall hx,h⟩

theorem lowerClosed {x : X} (hx : x ∈ (ball : Set X)) (h : x 0 ≤ 0) :
    R x ∈ closedPatch true := upperClosed (reflBall hx) (by simpa [sign])

theorem Regular.below (ha : Regular true k η L A) {x : X} (hx : x ∈ (ball : Set X))
    (hn : x 0 ≤ 0) (i j : D) :
    mirror A x i j = sign i * sign j * A (R x) i j := by
  unfold mirror
  split
  · rename_i h
    have hz := le_antisymm hn h
    rw [R_fixed hz]
    have hm := upperClosed hx h
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · subst j; rw [sign_sq,one_mul]
      rw [ha.face rfl j hj x hm hz,mul_zero]
    by_cases hj : j = 0
    · subst j
      have eq : A x i 0 = A x 0 i := congrArg (fun B : Matrix D D ℝ => B 0 i) (ha.symm x hm)
      rw [eq,ha.face rfl i hi x hm hz,mul_zero]
    simp [sign, hi, hj]
  · rfl

theorem Regular.lowerLip (ha : Regular true k η L A) (i j : D)
    {x y : X} (hx : x ∈ (ball : Set X)) (hy : y ∈ (ball : Set X))
    (hn : x 0 ≤ 0) (hm : y 0 ≤ 0) :
    ‖mirror A x i j - mirror A y i j‖ ≤ L * dist x y := by
  rw [ha.below hx hn, ha.below hy hm, ← mul_sub, norm_mul, norm_mul, norm_sign,
    norm_sign, one_mul, one_mul, ← R.isometry.dist_eq x y]
  exact ha.lip i j (lowerClosed hx hn) (lowerClosed hy hm)

theorem Regular.crossLip (ha : Regular true k η L A) (hl : 0 ≤ L) (i j : D)
    {x y : X} (hx : x ∈ (ball : Set X)) (hy : y ∈ (ball : Set X))
    (hn : x 0 ≤ 0) (hm : 0 ≤ y 0) :
    ‖mirror A x i j - mirror A y i j‖ ≤ 2*L * dist x y := by
  obtain ⟨z,hz,h0⟩ := (convex_segment x y).isPreconnected.intermediate_value₂
    (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
    (f := fun w : X => w 0) (g := fun _ => (0 : ℝ))
    (by fun_prop) continuousOn_const hn hm
  have hb : z ∈ (ball : Set X) := (convex_ball (0 : X) 1).segment_subset hx hy hz
  have h1 : dist z x ≤ dist x y := (convex_closedBall x (dist x y)).segment_subset
    (Metric.mem_closedBall_self dist_nonneg) (Metric.mem_closedBall.mpr (dist_comm y x).le) hz
  have h2 : dist z y ≤ dist x y := (convex_closedBall y (dist x y)).segment_subset
    (Metric.mem_closedBall.mpr le_rfl) (Metric.mem_closedBall_self dist_nonneg) hz
  apply (norm_sub_le_norm_sub_add_norm_sub _ (mirror A z i j) _).trans
  have h3 := ha.lowerLip i j hx hb hn h0.le
  rw [dist_comm x z] at h3
  have h4 : ‖mirror A z i j - mirror A y i j‖ ≤ L * dist z y := by
    simp only [mirror, if_pos h0.ge, if_pos hm]
    exact ha.lip i j (upperClosed hb h0.ge) (upperClosed hy hm)
  exact (add_le_add (h3.trans (mul_le_mul_of_nonneg_left h1 hl))
    (h4.trans (mul_le_mul_of_nonneg_left h2 hl))).trans (le_of_eq (by ring))

theorem Regular.admissible (ha : Regular true k η L A) (hl : 0 ≤ L) :
    Admissible (mirror A) η (2*L) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx
    by_cases h : 0 ≤ x 0
    · simpa [mirror,h] using ha.symm x (upperClosed hx h)
    ext i j
    change mirror A x j i = mirror A x i j
    have h' := le_of_not_ge h
    have e : A (R x) j i = A (R x) i j :=
      congrArg (fun B : Matrix D D ℝ => B i j) (ha.symm _ (lowerClosed hx h'))
    rw [ha.below hx h',ha.below hx h',e,mul_comm (sign j)]
  · intro i j x hx y hy
    have le : L * dist x y ≤ 2*L * dist x y :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    rcases le_total (x 0) 0 with h|h <;> rcases le_total (y 0) 0 with g|g
    · exact (ha.lowerLip i j hx hy h g).trans le
    · exact ha.crossLip hl i j hx hy h g
    · rw [norm_sub_rev, dist_comm]
      exact ha.crossLip hl i j hy hx g h
    · simp only [mirror,if_pos h,if_pos g]
      exact (ha.lip i j (upperClosed hx h) (upperClosed hy g)).trans le
  · intro i j x hx
    rcases le_total 0 (x 0) with h|h
    · simp only [mirror,if_pos h]
      exact ha.close i j x (upperClosed hx h)
    have e : sign i * sign j * (1 : Matrix D D ℝ) i j = (1 : Matrix D D ℝ) i j := by
      by_cases he : i = j
      · subst j; rw [sign_sq,one_mul]
      simp [Matrix.one_apply,he]
    rw [ha.below hx h,← e,← mul_sub,norm_mul,norm_mul,norm_sign,norm_sign,one_mul,one_mul]
    exact ha.close i j _ (lowerClosed hx h)

theorem mirrorFlux (A : Coeff) (u : VectorField) :
    flux (mirror A) (one u) = one (flux A u) := by
  funext i x
  by_cases h : 0 ≤ x 0
  · have hn : R x ∉ (upper : Set X) := by
      intro he
      have : 0 < R x 0 := he.2
      simp [sign] at this
      linarith
    by_cases hx : x ∈ (upper : Set X) <;>
      simp [one,Reflection.extend,zeroUp,hn,hx,flux,mirror,h]
  have hn : x ∉ (upper : Set X) := fun hx => h (le_of_lt hx.2)
  by_cases hx : R x ∈ (upper : Set X)
  · simp only [one,Reflection.extend,zeroUp,Pi.add_apply,Pi.smul_apply,Function.comp_apply,
      indicator_of_notMem hn,indicator_of_mem hx,zero_add,smul_eq_mul,flux,mirror,if_neg h,
      Matrix.of_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    calc
      _ = sign i * (A (R x) i j * u j (R x)) * (sign j * sign j) := by ring
      _ = _ := by rw [sign_sq,mul_one]
  · simp [one,Reflection.extend,zeroUp,hn,hx,flux]

theorem doubleCurl (hu : ∀ i, MemLp (u i) p ν) (hf : ∀ i j, MemLp (F i j) p ν)
    (curl : Curl upper u F) : Curl ball (one u) (two F) := by
  intro i j φ
  have he := curlUpToFace hu hf curl i j (foldTest φ (sign i * sign j))
    (fun h₁ h₂ => odd_zero φ h₁ h₂)
  unfold CurlTest at he
  rw [← pairedPartial (hu i), ← pairedPartial (hu j),
    show sign i * sign j * sign j = sign i by rw [mul_assoc, sign_sq, mul_one],
    show sign i * sign j * sign i = sign j by rw [mul_comm (sign i), mul_assoc, sign_sq, mul_one]] at he
  rw [two,paired (hf i j) _ φ.continuous]
  exact he

theorem doubleDiv (hb : ∀ i, MemLp (flux A u i) p ν) (hh : MemLp h p ν)
    (div : Div upper A u h) : Div ball (mirror A) (one u) (Reflection.extend 1 h) := by
  intro φ
  rw [mirrorFlux,paired hh _ φ.continuous]
  refine (div (foldTest φ 1)).trans ?_
  apply Finset.sum_congr rfl
  intro i _
  rw [← pairedPartial (hb i),one_mul,one]

theorem liftSystem (ha : Regular b k η L A) (he : 0 ≤ η) (hl : 0 ≤ L)
    {M : ℝ} (hu : ∀ i, LpBound (patch b 1) p M (u i))
    (hf : ∀ i j, LpBound (patch b 1) p M (F i j))
    (hh : LpBound (patch b 1) p M h) (curl : Curl (patch b 1) u F)
    (div : Div (patch b 1) A u h) :
    ∃ (B : Coeff) (v : VectorField) (G : Tensor) (g : X → ℝ),
      Admissible B η (2*L) ∧ (∀ i, LpBound ball p (2*M) (v i)) ∧
      (∀ i j, LpBound ball p (2*M) (G i j)) ∧ LpBound ball p (2*M) g ∧
      Curl ball v G ∧ Div ball B v g ∧ ∀ i, EqOn (v i) (u i) (patch b 1 : Set X) := by
  cases b
  · have hm : M ≤ 2*M := by have := lpNorm_nonneg.trans hh.2; linarith
    refine ⟨A,u,F,h,⟨fun x hx => ha.symm x (subClosed false hx),?_,
      fun i j x hx => ha.close i j x (subClosed false hx)⟩,
      fun i => weaken (hu i) hm,fun i j => weaken (hf i j) hm,weaken hh hm,
      curl,div,fun _ _ _ => rfl⟩
    intro i j x hx y hy
    exact (ha.lip i j (subClosed false hx) (subClosed false hy)).trans
      (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
  · have hB := ha.admissible hl
    have hv (i) : LpBound ball p (2*M) (one u i) := bound (hu i) (norm_sign i)
    have hb (i) : MemLp (flux A u i) p ν := by
      have ht := fluxBound hB he (by positivity) hv i
      rw [mirrorFlux] at ht
      have hs : upper ≤ ball := fun _ hx => hx.1
      apply (ht.restrict hs).1.ae_eq
      exact (ae_restrict_mem upper.isOpen.measurableSet).mono
        (fun _ hx => onUpper _ _ hx)
    exact ⟨mirror A,one u,two F,Reflection.extend 1 h,hB,hv,
      fun i j => bound (hf i j) (by rw [norm_mul,norm_sign,norm_sign,one_mul]),bound hh (by simp),
      doubleCurl (fun i => (hu i).1) (fun i j => (hf i j).1) curl,
      doubleDiv hb hh.1 div,fun i => onUpper _ _⟩

def Gain (k : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (η L r C : ℝ) : Prop :=
  ∀ {b : Bool} {A : Coeff} {u : VectorField} {F : Tensor} {h : X → ℝ} {M : ℝ},
  Regular b k η L A → (∀ i, LpBound (patch b 1) p M (u i)) →
  (∀ i j, WeakBounds (patch b 1) p k M (F i j)) → WeakBounds (patch b 1) p k M h →
  Curl (patch b 1) u F → Div (patch b 1) A u h →
  ∀ i, WeakBounds (patch b r) p (k+1) (C*M) (u i)

theorem firstOrder (hp : 1 < p) (ht : p < ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∀ L r : ℝ, 0 ≤ L → 0 < r → r < 1 →
    ∃ C : ℝ, 0 < C ∧ Gain 0 p η L r C := by
  obtain ⟨δ,hd,H⟩ := Flux.interior p hp ht
  refine ⟨δ,hd,?_⟩
  intro L r hl hr hr1
  obtain ⟨C,hC,solve⟩ := H (2*L) r (by positivity) hr hr1
  refine ⟨C*42,by positivity,?_⟩
  intro b A u F h M ha hu hf hh curl div i
  obtain ⟨B,v,G,g,hB,hv,hG,hg,hcurl,hdiv,he⟩ :=
    liftSystem ha hd.le hl hu (fun i j => ⟨(hf i j).1,(hf i j).2.1⟩)
      ⟨hh.1,hh.2.1⟩ curl div
  obtain ⟨w,hw,bound⟩ := solve B v G g hB (fun j => (hv j).1)
    (fun l j => (hG l j).1) hg.1 hcurl hdiv
  have hs : Flux.size p v G g ≤ 42*M := by
    unfold Flux.size
    apply (add_le_add (add_le_add (Finset.sum_le_sum fun j _ => (hv j).2)
      (Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ => (hG l j).2)) hg.2).trans
    simp only [Finset.sum_const,Finset.card_univ,D,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by norm_num; ring)
  have hw' : ‖w i‖ ≤ C*42*M := by
    rw [mul_assoc]
    exact (Finset.single_le_sum (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i)).trans
      (bound.trans (mul_le_mul_of_nonneg_left hs hC.le))
  have sub : patch b r ≤ innerBall r := by
    cases b
    · exact le_rfl
    · exact fun _ hx => hx.1
  have small : patch b r ≤ patch b 1 := by
    cases b
    · exact Metric.ball_subset_ball hr1.le
    · exact fun _ hx => ⟨Metric.ball_subset_ball hr1.le hx.1,hx.2⟩
  have eq : u i =ᵐ[domainMeasure (patch b r)] P102.U4.sobolevUnderlying (w i) := by
    apply Filter.EventuallyEq.trans _ ((hw i).symm.filter_mono
      (ae_mono (Measure.restrict_mono sub le_rfl)))
    exact (ae_restrict_mem (patch b r).isOpen.measurableSet).mono
      (fun _ hx => (he i (small hx)).symm)
  have hW := ((Flat.fromSobolev (w i)).mono hw').restrict sub
  have hm := hW.1.ae_eq eq.symm
  have heq : regularDistribution (patch b r) (u i) =
      regularDistribution (patch b r) (P102.U4.sobolevUnderlying (w i)) :=
    (P102.U4.regular_injectivity 4 ℝ _ _ _ (Flat.loc hm) (Flat.loc hW.1)).mpr eq
  refine ⟨hm,?_,?_⟩
  · rw [← toReal_eLpNorm,eLpNorm_congr_ae eq,toReal_eLpNorm]
    exact hW.2.1
  · rw [heq]
    exact hW.2.2

theorem gainEstimate {r C : ℝ} (H : Gain k p η L r C) (b : Bool) :
    Estimate b k p η L r (4 * Fintype.card (P102.U4.SobolevIndex 4 (k+1)) * C) := by
  intro A u F h ha hu curl div
  let s := ∑ i, lpNorm (u i) p (domainMeasure (patch b 1))
  let t := ∑ i, ∑ j, ‖F i j‖
  let M := s + t + ‖h‖
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => lpNorm_nonneg
  have ht : 0 ≤ t := by unfold t; positivity
  have hv (i : D) : LpBound (patch b 1) p M (u i) := by
    refine ⟨hu i,?_⟩
    have hl : s ≤ M := by unfold M; linarith [norm_nonneg h]
    exact (Finset.single_le_sum (fun _ _ => lpNorm_nonneg) (Finset.mem_univ i)).trans hl
  have hf (i j : D) : ‖F i j‖ ≤ M := by
    have hl : t ≤ M := by unfold M; linarith [norm_nonneg h]
    exact (Finset.single_le_sum (fun l _ => norm_nonneg (F i l)) (Finset.mem_univ j)).trans
      ((Finset.single_le_sum (f := fun a => ∑ l, ‖F a l‖) (fun _ _ => by positivity)
        (Finset.mem_univ i)).trans hl)
  have hh : ‖h‖ ≤ M := le_add_of_nonneg_left (add_nonneg hs ht)
  have hw := H ha hv (fun i j => (Flat.fromSobolev (F i j)).mono (hf i j))
    ((Flat.fromSobolev h).mono hh) curl div
  choose w he hb using fun i => Flat.toSobolev (hw i)
  refine ⟨w,he,(Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb i)).trans ?_⟩
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  change (Fintype.card D : ℝ) * _ ≤ _ * M
  norm_num [D]
  exact le_of_eq (by ring)

theorem localFirstOrder (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (ht : p < ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ, 0 ≤ L →
      ∃ C : ℝ, 0 < C ∧ ∀ half : Bool, Estimate half 0 p η L (1/2) C := by
  obtain ⟨δ,hd,H⟩ := firstOrder hp ht
  refine ⟨δ,hd,?_⟩
  intro L hl
  obtain ⟨C,hC,hg⟩ := H L (1/2) hl (by norm_num) (by norm_num)
  have : Nonempty (P102.U4.SobolevIndex 4 (0+1)) := ⟨P102.U4.zeroSobolevIndex _ _⟩
  refine ⟨_,?_,gainEstimate hg⟩
  positivity

end IndexGeometry.GEO12.BoundaryHodge.Patches

namespace IndexGeometry.GEO12.BoundaryHodge.Patches
open Reflection Filter Topology
open IndexGeometry.GEO12.InteriorLp
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : Bool} {i : D} {U : Domain 4}
  {f d : X → ℝ} {v w : Flux.VectorField}

structure Derivative (U : Domain 4) (p : ℝ≥0∞) (i : D) (f d : X → ℝ) : Prop where
  src : MemLp f p (domainMeasure U)
  tgt : MemLp d p (domainMeasure U)
  eq : distributionDerivative {i} (regularDistribution U f) = regularDistribution U d

theorem Derivative.test (hd : Derivative U p i f d) (φ : Test ℝ U) :
    (∫ x, d x * φ x ∂domainMeasure U) =
      -(∫ x, f x * partialAt φ i x ∂domainMeasure U) := by
  rw [← Flat.pairing hd.tgt, ← hd.eq]
  exact Flat.partial_pairing hd.src φ i

theorem Derivative.faceTest (hd : Derivative (patch b 1) p i f d)
    (hi : i ≠ 0) (φ : Test ℝ ball) :
    (∫ x, d x * φ x ∂domainMeasure (patch b 1)) =
      -(∫ x, f x * partialAt φ i x ∂domainMeasure (patch b 1)) := by
  cases b
  · exact hd.test φ
  · change Derivative upper p i f d at hd
    refine tendsto_nhds_unique (valueLimit hd.tgt φ)
      ((derivativeLimit hd.src φ i (fun h => (hi h).elim)).neg.congr ?_)
    intro n
    exact (hd.test ⟨_, (cutSmooth n).mul φ.contDiff,
      φ.hasCompactSupport.mul_left, cutSupport n φ⟩).symm

def testD (i : D) (φ : Test ℝ U) : Test ℝ U := P102.U4.testPartialWord U [i] φ

theorem testD_eq (i : D) (φ : Test ℝ U) : ⇑(testD i φ) = partialAt φ i := by
  unfold testD
  rw [P102.U4.testPartialWord_coe]
  rfl

theorem testD_swap (i j : D) (φ : Test ℝ U) :
    partialAt (testD i φ) j = partialAt (testD j φ) i := by
  rw [← testD_eq, ← testD_eq i (testD j φ)]
  unfold testD
  rw [← P102.U4.testPartialWord_append, ← P102.U4.testPartialWord_append,
    P102.U4.testPartialWord_perm U (List.perm_append_comm)]

def NormalFlux (b : Bool) (v : Flux.VectorField) (f : X → ℝ) : Prop :=
  ∀ φ : Test ℝ ball, (∫ x, f x * φ x ∂domainMeasure (patch b 1)) =
    ∑ j, ∫ x, v j x * partialAt φ j x ∂domainMeasure (patch b 1)

theorem NormalFlux.tangent (H : NormalFlux b v f) (hi : i ≠ 0)
    (hd : Derivative (patch b 1) p i f d)
    (hw : ∀ j, Derivative (patch b 1) p i (v j) (w j)) :
    NormalFlux b w d := by
  intro φ
  rw [hd.faceTest hi, ← testD_eq, H, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [← testD_eq j φ, (hw j).faceTest hi, testD_swap]

theorem curlDerivative {F G : Flux.Tensor} (H : Flux.Curl U v F)
    (hw : ∀ j, Derivative U p i (v j) (w j))
    (hG : ∀ j l, Derivative U p i (F j l) (G j l)) : Flux.Curl U w G := by
  intro j l φ
  rw [(hG j l).test, ← testD_eq, H, ← testD_eq l φ, ← testD_eq j φ,
    (hw j).test, (hw l).test, testD_swap i l, testD_swap i j]
  ring

theorem firstRep {M : ℝ} {k : ℕ} (hf : WeakBounds U p (k+1) M f) (i : D) :
    ∃ d, Derivative U p i f d ∧ WeakBounds U p k M d := by
  obtain ⟨d,hd,hn,he⟩ := hf.2.2 {i} (by simp)
  refine ⟨d,⟨hf.1,hd,he⟩,hd,hn,?_⟩
  intro α hα
  obtain ⟨g,hg,hgn,heg⟩ := hf.2.2 (α + {i}) (by simpa using hα)
  refine ⟨g,hg,hgn,?_⟩
  rw [← he]
  exact (P102.U4.derivative_add 4 ℝ U α {i} _).symm.trans heg

open P201Specs.Elliptic.LocalW2p
variable {k : ℕ} {M : ℝ}

/-- A controlled Sobolev representative of a distribution. -/
def Rep (U : Domain 4) (p : ℝ≥0∞) (k : ℕ) (M : ℝ) (T : Distribution ℝ U) : Prop :=
  ∃ g, WeakBounds U p k M g ∧ T = regularDistribution U g

variable {S T : Distribution ℝ U}

theorem Rep.sub {N : ℝ} (hs : Rep U p k M S) (ht : Rep U p k N T) :
    Rep U p k (M+N) (S-T) := by
  obtain ⟨s,hs,rfl⟩ := hs
  obtain ⟨t,ht,rfl⟩ := ht
  exact ⟨_,weakBoundsSub hs ht,(Flux.regSub hs.1 ht.1).symm⟩

theorem Rep.sum {ι : Type} [Fintype ι] {R : ι → Distribution ℝ U}
    (h : ∀ a, Rep U p k M (R a)) :
    Rep U p k (Fintype.card ι * M) (∑ a, R a) := by
  choose g hg he using h
  refine ⟨∑ a, g a,?_,?_⟩
  · simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using WeakBounds.sum hg
  · simp_rw [he]
    exact (P201.Heat.regularDistribution_sum _ g (fun a _ => Flat.loc (hg a).1)).symm

theorem Rep.mono {N : ℝ} (h : Rep U p k M T) (hm : M ≤ N) : Rep U p k N T := by
  obtain ⟨f,hf,rfl⟩ := h
  exact ⟨f,hf.mono hm,rfl⟩

def gradD (U : Domain 4) (i : D) (f : X → ℝ) :=
  diffLinear U {i} (regularDistribution U f)

theorem recover (hf : LpBound U p M f)
    (hd : ∀ i : D, Rep U p k M (gradD U i f)) :
    WeakBounds U p (k+1) M f := by
  refine ⟨hf.1,hf.2,?_⟩
  intro β hβ
  by_cases hz : β = 0
  · exact hf.weakZero.2.2 β (by simp [hz])
  obtain ⟨j,hj⟩ := Multiset.exists_mem_of_ne_zero hz
  obtain ⟨α,rfl⟩ := Multiset.exists_cons_of_mem hj
  obtain ⟨g,hg,he⟩ := hd j
  obtain ⟨d,hd,hn,he'⟩ := hg.2.2 α (by simp at hβ; omega)
  refine ⟨d,hd,hn,?_⟩
  change distributionDerivative {j} (regularDistribution U f) = regularDistribution U g at he
  rw [← he] at he'
  rw [show j ::ₘ α = α + {j} by rw [add_comm]; rfl]
  exact (P102.U4.derivative_add 4 ℝ U α {j} _).trans he'

theorem recoverTangential {F : Flux.Tensor} (curl : Flux.Curl U v F)
    (hv : ∀ j, LpBound U p M (v j)) (hF : ∀ j l, WeakBounds U p k M (F j l))
    (ht : ∀ j : D, j ≠ 0 → ∀ l, Rep U p k M (gradD U j (v l)))
    (l : D) (hl : l ≠ 0) : WeakBounds U p (k+1) (M+M) (v l) := by
  have hm : M ≤ M+M := le_add_of_nonneg_right (lpNorm_nonneg.trans (hv l).2)
  apply recover (Flux.weaken (hv l) hm)
  intro j
  by_cases hj : j = 0
  · subst j
    have he : gradD U 0 (v l) = gradD U l (v 0) - regularDistribution U (F l 0) := by
      ext φ
      rw [sub_apply,Flat.pairing (hF l 0).1,curl,gradD,gradD,
        Flat.partial_pairing (hv l).1,Flat.partial_pairing (hv 0).1]
      ring
    rw [he]
    exact (ht l hl 0).sub ⟨_,hF l 0,rfl⟩
  exact (ht j hj l).mono hm

theorem recoverFlux (hv : ∀ j, LpBound U p M (v j)) (hf : WeakBounds U p k M f)
    (div : ∀ φ : Test ℝ U, (∫ x, f x * φ x ∂domainMeasure U) =
      ∑ j, ∫ x, v j x * partialAt φ j x ∂domainMeasure U)
    (ht : ∀ j : D, j ≠ 0 → ∀ l, Rep U p k M (gradD U j (v l))) :
    WeakBounds U p (k+1) (6*M) (v 0) := by
  have hM : 0 ≤ M := lpNorm_nonneg.trans hf.2.1
  have hm : M ≤ 6*M := by linarith
  apply recover (Flux.weaken (hv 0) hm)
  intro j
  by_cases hj : j = 0
  · subst j
    have eq : regularDistribution U f = -(∑ i, gradD U i (v i)) := by
      ext φ
      rw [Flat.pairing hf.1,div,neg_apply,sum_apply]
      simp_rw [gradD,Flat.partial_pairing (hv _).1,Finset.sum_neg_distrib,neg_neg]
    rw [Fin.sum_univ_succ] at eq
    have e : gradD U 0 (v 0) = (regularDistribution U f - regularDistribution U f) -
        regularDistribution U f - ∑ i : Fin 3, gradD U i.succ (v i.succ) := by
      rw [eq]
      abel
    rw [e]
    have H : Rep U p k M (regularDistribution U f) := ⟨_,hf,rfl⟩
    have H0 := H.sub H
    exact (((H0.sub H).sub (Rep.sum (fun i : Fin 3 => ht i.succ (Fin.succ_ne_zero i)
      i.succ)))).mono (by norm_num; linarith)
  exact (ht j hj 0).mono hm

open P102.U4 (coefficientPartial)
variable {a : SmoothCoefficient ℝ U} {L : ℝ}

def Jets (k : ℕ) (L : ℝ) (a : SmoothCoefficient ℝ U) : Prop :=
  ∀ x ∈ (U : Set X), ∀ m : ℕ, m ≤ k → ‖iteratedFDeriv ℝ m a.val x‖ ≤ L

theorem Jets.value (ha : Jets k L a) (x : X) (hx : x ∈ (U : Set X)) : ‖a.val x‖ ≤ L := by
  simpa using ha x hx 0 (Nat.zero_le _)

theorem Jets.lower (ha : Jets (k+1) L a) : Jets k L a :=
  fun x hx m hm => ha x hx m (by omega)

theorem Jets.partial (ha : Jets (k+1) L a) (i : D) : Jets k L (coefficientPartial i a) := by
  intro x hx m hm
  have hf : ContDiffAt ℝ ∞ (fderiv ℝ a.val) x :=
    (a.property.fderiv_of_isOpen U.isOpen (by simp)).contDiffAt (U.isOpen.mem_nhds hx)
  apply (norm_iteratedFDeriv_clm_apply_const (c := coordinate 4 i) hf (by simp : (m : ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))).trans
  rw [norm_iteratedFDeriv_fderiv,show ‖coordinate 4 i‖ = 1 by
    simp [coordinate,P102.U4.coordinateVector],one_mul]
  exact ha x hx _ (by omega)

theorem Regular.entry {A : Flux.Coeff} {η : ℝ} (ha : Regular b k η L A) (i j : D)
    (sub : U ≤ patch b 1) :
    ∃ a : SmoothCoefficient ℝ U, a.val = (fun x => A x i j) ∧ Jets (k+1) L a := by
  have h : (U : Set X) ⊆ closedPatch b := fun _ hx => subClosed b (sub hx)
  refine ⟨⟨_,(ha.smooth i j).mono h⟩,rfl,?_⟩
  intro x hx m hm
  have t := ha.jets i j m hm x (h hx)
  have hd := ((ha.smooth i j).mono h).contDiffAt (U.isOpen.mem_nhds hx)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (patchUnique b) (hd.of_le (by simp)) (h hx)] at t
  exact t

theorem Rep.add (hs : Rep U p k M S) (ht : Rep U p k M T) :
    Rep U p k (2*M) (S+T) := by
  let R : Bool → Distribution ℝ U := fun b => if b then S else T
  have h : ∀ b, Rep U p k M (R b) := by
    intro b
    cases b
    · exact ht
    · exact hs
  simpa [R, Fintype.sum_bool,add_comm] using Rep.sum h

theorem productBounds (hl : 0 ≤ L) (ha : Jets k L a) (hf : WeakBounds U p k M f) :
    WeakBounds U p k (2^k*L*M) (a.val*f) := by
  induction k generalizing a f with
  | zero =>
    have ht := Flux.boundedMul a.property.continuousOn hl ha.value hf.1
    exact (Flux.weaken ht (by simpa using mul_le_mul_of_nonneg_left hf.2.1 hl)).weakZero
  | succ k ih =>
    have hM := lpNorm_nonneg.trans hf.2.1
    have ht := Flux.boundedMul a.property.continuousOn hl ha.value hf.1
    have h1 : L * lpNorm f p (domainMeasure U) ≤ 2^(k+1)*L*M := by
      apply (mul_le_mul_of_nonneg_left hf.2.1 hl).trans
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
    apply recover (Flux.weaken ht h1)
    intro i
    obtain ⟨d,hd,hd'⟩ := firstRep hf i
    have hf' : WeakBounds U p k M f :=
      ⟨hf.1,hf.2.1,fun α hα => hf.2.2 α (by omega)⟩
    have h2 := ih (ha.partial i) hf'
    have h3 := ih ha.lower hd'
    have h4 : Rep U p k (2^k*L*M) (distributionMultiply (coefficientPartial i a)
        (regularDistribution U f)) := ⟨_,h2,(Flux.regProduct _ hf.1).symm⟩
    have h5 : Rep U p k (2^k*L*M) (distributionMultiply a (regularDistribution U d)) :=
      ⟨_,h3,(Flux.regProduct _ hd.tgt).symm⟩
    have he : gradD U i (a.val*f) = distributionMultiply (coefficientPartial i a)
        (regularDistribution U f) + distributionMultiply a (regularDistribution U d) := by
      rw [← hd.eq]
      exact Flux.cutDer a hf.1 i
    rw [he,show (2:ℝ)^(k+1)*L*M = 2*(2^k*L*M) by ring]
    exact h4.add h5


theorem Rep.lower (h : Rep U p (k+1) M T) : Rep U p k M T := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨g,⟨hg.1,hg.2.1,fun α hα => hg.2.2 α (by omega)⟩,rfl⟩

theorem Rep.derivative (h : Rep U p (k+1) M T) (i : D) :
    Rep U p k M (diffLinear U {i} T) := by
  obtain ⟨g,hg,rfl⟩ := h
  obtain ⟨d,hd,hw⟩ := firstRep hg i
  exact ⟨d,hw,hd.eq⟩

theorem Rep.mul (hl : 0 ≤ L) (ha : Jets k L a) (h : Rep U p k M T) :
    Rep U p k (2^k*L*M) (distributionMultiply a T) := by
  obtain ⟨g,hg,rfl⟩ := h
  exact ⟨_, productBounds hl ha hg, (Flux.regProduct a hg.1).symm⟩

theorem Rep.divideZero (ha : ∀ x ∈ (U : Set X), 1/2 ≤ a.val x)
    (h : Rep U p 0 M (distributionMultiply a T)) : Rep U p 0 (2*M) T := by
  have hn (x : X) (hx : x ∈ (U : Set X)) : 0 < a.val x :=
    lt_of_lt_of_le (by norm_num) (ha x hx)
  let b : SmoothCoefficient ℝ U :=
    ⟨fun x => (a.val x)⁻¹,a.property.inv (fun x hx => (hn x hx).ne')⟩
  have hj : Jets 0 2 b := by
    intro x hx m hm
    have : m = 0 := by omega
    subst m
    rw [norm_iteratedFDeriv_zero]
    change ‖(a.val x)⁻¹‖ ≤ 2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hn x hx).le),inv_le_iff_one_le_mul₀ (hn x hx)]
    linarith [ha x hx]
  have eq : distributionMultiply b (distributionMultiply a T) = T := by
    ext φ
    change T (P102.U4.testMultiplier a (P102.U4.testMultiplier b φ)) = T φ
    congr 1
    ext x
    simp only [P102.U4.testMultiplier_apply]
    by_cases hx : x ∈ (U : Set X)
    · change a.val x * ((a.val x)⁻¹ * φ x) = φ x
      rw [← mul_assoc,mul_inv_cancel₀ (hn x hx).ne',one_mul]
    · simp [φ.zero_on_compl hx]
  simpa only [eq,pow_zero,one_mul] using h.mul (by norm_num) hj

def divisionCost (L : ℝ) : ℕ → ℝ
  | 0 => 2
  | k+1 => 2 + divisionCost L k * (1 + 2^k*L*divisionCost L k)

theorem divisionCost_pos (hl : 0 ≤ L) (k : ℕ) : 0 < divisionCost L k := by
  induction k with
  | zero => norm_num [divisionCost]
  | succ k ih => rw [divisionCost]; positivity

theorem Rep.divide (hl : 0 ≤ L) (ha : Jets k L a)
    (hn : ∀ x ∈ (U : Set X), 1/2 ≤ a.val x)
    (h : Rep U p k M (distributionMultiply a T)) :
    Rep U p k (divisionCost L k * M) T := by
  induction k generalizing M T with
  | zero => exact h.divideZero hn
  | succ k ih =>
    have ht := ih ha.lower h.lower
    obtain ⟨g,hg,rfl⟩ := ht
    have hm : 0 ≤ M := by
      obtain ⟨_,hf,_⟩ := h
      exact lpNorm_nonneg.trans hf.2.1
    have hz : Rep U p 0 M (distributionMultiply a (regularDistribution U g)) := by
      obtain ⟨v,hv,he⟩ := h
      exact ⟨v,(show LpBound U p M v from ⟨hv.1,hv.2.1⟩).weakZero,he⟩
    have h0 : lpNorm g p (domainMeasure U) ≤ 2*M := by
      obtain ⟨w,hw,he⟩ := hz.divideZero hn
      have eq := (P102.U4.regular_injectivity 4 ℝ U _ _ (Flat.loc hg.1) (Flat.loc hw.1)).mp he
      rw [← toReal_eLpNorm,eLpNorm_congr_ae eq,toReal_eLpNorm]
      exact hw.2.1
    have hc := divisionCost_pos hl k
    refine ⟨g,recover ⟨hg.1,h0.trans ?_⟩ ?_,rfl⟩
    · rw [divisionCost]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hm
    intro i
    have h1 := h.derivative i
    have h2 : Rep U p k (divisionCost L k * M) (regularDistribution U g) := ⟨g,hg,rfl⟩
    have h3 := h1.sub (h2.mul hl (ha.partial i))
    have eq : diffLinear U {i} (distributionMultiply a (regularDistribution U g)) =
        distributionMultiply (coefficientPartial i a) (regularDistribution U g) +
        distributionMultiply a (gradD U i g) :=
      P102.U4.distributionMultiplier_productRule a _ i
    rw [eq,add_sub_cancel_left] at h3
    apply (ih ha.lower h3).mono
    rw [divisionCost]
    linarith


theorem Rep.toWeak (hf : MemLp f p (domainMeasure U))
    (h : Rep U p k M (regularDistribution U f)) : WeakBounds U p k M f := by
  obtain ⟨g,hg,he⟩ := h
  have eq := (P102.U4.regular_injectivity 4 ℝ U _ _ (Flat.loc hf) (Flat.loc hg.1)).mp he
  refine ⟨hf,?_,?_⟩
  · rw [← toReal_eLpNorm,eLpNorm_congr_ae eq,toReal_eLpNorm]
    exact hg.2.1
  · rw [he]
    exact hg.2.2

variable {A : Flux.Coeff} {η : ℝ}

theorem Regular.fluxEq (ha : Regular b k η L A) (hl : 0 ≤ L) (sub : U ≤ patch b 1)
    (hv : ∀ i, MemLp (v i) p (domainMeasure U)) (i : D) :
    regularDistribution U (Flux.flux A v i) =
      ∑ j, regularDistribution U ((fun x => A x i j) * v j) := by
  rw [show Flux.flux A v i = ∑ j, (fun x => A x i j) * v j by ext x; simp [Flux.flux]]
  apply P201.Heat.regularDistribution_sum
  intro j _
  obtain ⟨a,he,hj⟩ := ha.entry i j sub
  rw [← he]
  exact Flat.loc (Flux.boundedMul a.property.continuousOn hl hj.value (hv j)).1

theorem Regular.positiveEntry (ha : Regular b k η L A) (he : η ≤ 1/2)
    (sub : U ≤ patch b 1) (x : X) (hx : x ∈ (U : Set X)) : 1/2 ≤ A x 0 0 := by
  have h := ha.close 0 0 x (subClosed b (sub hx))
  rw [Matrix.one_apply_eq,Real.norm_eq_abs,abs_le] at h
  linarith

def normalCost (L : ℝ) (k : ℕ) :=
  2 + divisionCost L (k+1) * (6 + 3 * (2^(k+1)*L*2))

/-- Use the tangential derivatives of the field and its flux on the
original side. No regularity across the interface is required here. -/
theorem normalRecovery (ha : Regular b k η L A) (he : η ≤ 1/2) (hl : 0 ≤ L)
    (sub : U ≤ patch b 1) {F : Flux.Tensor}
    (hv : ∀ j, LpBound U p M (v j)) (hw : ∀ j, LpBound U p M (Flux.flux A v j))
    (hF : ∀ j l, WeakBounds U p k M (F j l)) (hf : WeakBounds U p k M f)
    (curl : Flux.Curl U v F)
    (div : ∀ φ : Test ℝ U, (∫ x, f x * φ x ∂domainMeasure U) =
      ∑ j, ∫ x, Flux.flux A v j x * partialAt φ j x ∂domainMeasure U)
    (ht : ∀ j : D, j ≠ 0 → ∀ l, Rep U p k M (gradD U j (v l)))
    (hs : ∀ j : D, j ≠ 0 → ∀ l, Rep U p k M (gradD U j (Flux.flux A v l))) :
    ∀ j, WeakBounds U p (k+1) (normalCost L k * M) (v j) := by
  have hM := lpNorm_nonneg.trans hf.2.1
  have hc := divisionCost_pos hl (k+1)
  have ht' := recoverTangential curl hv hF ht
  intro j
  by_cases hj : j = 0
  · subst j
    have hw' := recoverFlux hw hf div hs
    have hs' : Rep U p (k+1) (6*M) (regularDistribution U (Flux.flux A v 0)) :=
      ⟨_,hw',rfl⟩
    rw [ha.fluxEq hl sub (fun i => (hv i).1),Fin.sum_univ_succ] at hs'
    have hb (i : Fin 3) : Rep U p (k+1) (2^(k+1)*L*(M+M))
        (regularDistribution U ((fun x => A x 0 i.succ) * v i.succ)) := by
      obtain ⟨a,eq,hj⟩ := ha.entry 0 i.succ sub
      rw [← eq]
      exact ⟨_,productBounds hl hj (ht' i.succ (Fin.succ_ne_zero i)),rfl⟩
    have h0 := hs'.sub (Rep.sum hb)
    rw [add_sub_cancel_right] at h0
    obtain ⟨a,eq,hj⟩ := ha.entry 0 0 sub
    have hreg : regularDistribution U (a.val * v 0) = distributionMultiply a (regularDistribution U (v 0)) := Flux.regProduct a (hv 0).1
    rw [← eq,hreg] at h0
    have hn : ∀ x ∈ (U : Set X), 1/2 ≤ a.val x := by
      rw [eq]
      exact ha.positiveEntry he sub
    apply ((h0.divide hl hj hn).toWeak (hv 0).1).mono
    rw [Fintype.card_fin,normalCost]
    push_cast
    linarith
  · apply (ht' j hj).mono
    unfold normalCost
    rw [add_mul,two_mul M]
    exact le_add_of_nonneg_right (by positivity)


theorem weakAdd (hf : WeakBounds U p k M f) (hd : WeakBounds U p k M d) :
    WeakBounds U p k (2*M) (f+d) := by
  let g : Bool → X → ℝ := fun b => if b then f else d
  have h : ∀ b, WeakBounds U p k M (g b) := by
    intro b
    cases b
    · exact hd
    · exact hf
  simpa [g,Fintype.sum_bool,add_comm] using WeakBounds.sum h

theorem patchIntegrable (hf : MemLp f p (domainMeasure (patch b 1)))
    {φ : X → ℝ} (hφ : Continuous φ) :
    Integrable (fun x => f x * φ x) (domainMeasure (patch b 1)) := by
  cases b
  · exact intMul hf hφ
  · change MemLp f p ν at hf
    have ht := (intMul (memZero hf) hφ).restrict (s := (upper : Set X))
    rw [upper_restrict] at ht
    apply ht.congr
    filter_upwards [ae_restrict_mem upper.isOpen.measurableSet] with x hx
    simp [zeroUp,hx]

theorem NormalFlux.removeTangential (H : NormalFlux b w f)
    (hw : ∀ i, MemLp (w i) p (domainMeasure (patch b 1)))
    (hf : WeakBounds (patch b 1) p k M f)
    (h0 : EqOn (v 0) (w 0) (patch b 1 : Set X))
    (hr : ∀ i : Fin 3, WeakBounds (patch b 1) p (k+1) M (v i.succ - w i.succ)) :
    ∃ g, WeakBounds (patch b 1) p k (4*M) g ∧ NormalFlux b v g := by
  choose e he hb using fun i => firstRep (hr i) i.succ
  refine ⟨f - ∑ i, e i, ?_, ?_⟩
  · exact (weakBoundsSub hf (WeakBounds.sum hb)).mono (by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact le_of_eq (by norm_num; ring))
  intro φ
  have hm (i) := patchIntegrable (he i).tgt φ.continuous
  have hc (i : D) : Continuous (partialAt φ i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  have heq (i : Fin 3) :
      (∫ x, e i x * φ x ∂domainMeasure (patch b 1)) =
      -((∫ x, v i.succ x * partialAt φ i.succ x ∂domainMeasure (patch b 1)) -
        (∫ x, w i.succ x * partialAt φ i.succ x ∂domainMeasure (patch b 1))) := by
    have hv : MemLp (v i.succ) p (domainMeasure (patch b 1)) := by
      simpa using (hr i).1.add (hw i.succ)
    rw [(he i).faceTest (Fin.succ_ne_zero _) φ]
    simp only [Pi.sub_apply,sub_mul,integral_sub (patchIntegrable hv (hc i.succ))
      (patchIntegrable (hw i.succ) (hc i.succ))]
  have hz : (∫ x, w 0 x * partialAt φ 0 x ∂domainMeasure (patch b 1)) =
      ∫ x, v 0 x * partialAt φ 0 x ∂domainMeasure (patch b 1) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (patch b 1).isOpen.measurableSet] with x hx
    rw [h0 hx]
  simp only [Pi.sub_apply,Finset.sum_apply,sub_mul,Finset.sum_mul]
  rw [integral_sub (patchIntegrable hf.1 φ.continuous) (integrable_finsetSum _ (fun i _ => hm i)),
    integral_finsetSum _ (fun i _ => hm i),H]
  simp_rw [heq,Finset.sum_neg_distrib,Finset.sum_sub_distrib]
  rw [Fin.sum_univ_succ,hz,Fin.sum_univ_succ (f := fun i : D =>
    ∫ x, v i x * partialAt φ i x ∂domainMeasure (patch b 1))]
  ring

theorem Regular.quotient (ha : Regular b k η L A) (he : η ≤ 1/2) (hl : 0 ≤ L)
    (sub : U ≤ patch b 1) (hf : WeakBounds U p (k+1) M f) :
    ∃ q, WeakBounds U p (k+1) (divisionCost L (k+1)*M) q ∧
      EqOn ((fun x => A x 0 0)*q) f (U : Set X) := by
  obtain ⟨a,eq,hj⟩ := ha.entry 0 0 sub
  have hn : ∀ x ∈ (U : Set X), 1/2 ≤ a.val x := by
    rw [eq]
    exact ha.positiveEntry he sub
  let q := (fun x => (a.val x)⁻¹)*f
  have hp (x : X) (hx : x ∈ (U : Set X)) : 0 < a.val x := (by norm_num : (0:ℝ)<1/2).trans_le (hn x hx)
  have hm : MemLp q p (domainMeasure U) := by
    apply (Flux.boundedMul (a.property.continuousOn.inv₀ fun x hx => (hp x hx).ne')
      (by norm_num : (0:ℝ) ≤ 2) _ hf.1).1
    intro x hx
    change ‖(a.val x)⁻¹‖ ≤ 2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp x hx).le),inv_le_iff_one_le_mul₀ (hp x hx)]
    linarith [hn x hx]
  have hq : EqOn (a.val*q) f (U : Set X) := by
    intro x hx
    change a.val x * ((a.val x)⁻¹ * f x) = f x
    rw [← mul_assoc,mul_inv_cancel₀ (hp x hx).ne',one_mul]
  have ht : Rep U p (k+1) M (distributionMultiply a (regularDistribution U q)) :=
    ⟨a.val*q,weakCongr hf hq,(Flux.regProduct a hm).symm⟩
  exact ⟨q,(ht.divide hl hj hn).toWeak hm,by rw [← eq]; exact hq⟩

theorem curlRep {F : Flux.Tensor} (hv : ∀ i, MemLp (v i) p (domainMeasure U))
    (hf : ∀ i j, MemLp (F i j) p (domainMeasure U)) :
    Flux.Curl U v F ↔ ∀ i j, regularDistribution U (F i j) =
      gradD U i (v j) - gradD U j (v i) := by
  constructor
  · intro h i j
    ext φ
    rw [Flat.pairing (hf i j),h,sub_apply,gradD,gradD,
      Flat.partial_pairing (hv j),Flat.partial_pairing (hv i)]
    ring
  · intro h i j φ
    rw [← Flat.pairing (hf i j),h,sub_apply,gradD,gradD,
      Flat.partial_pairing (hv j),Flat.partial_pairing (hv i)]
    ring

theorem curlSubtract {F : Flux.Tensor} (hv : ∀ i, MemLp (v i) p (domainMeasure U))
    (hf : ∀ i j, WeakBounds U p k M (F i j)) (curl : Flux.Curl U v F)
    (hw : ∀ i, WeakBounds U p (k+1) M (w i)) :
    ∃ G, (∀ i j, WeakBounds U p k (3*M) (G i j)) ∧ Flux.Curl U (v-w) G := by
  have h := (curlRep hv (fun i j => (hf i j).1)).mp curl
  have t (i j : D) : Rep U p k M (gradD U i (w j)) :=
    Rep.derivative (T := regularDistribution U (w j)) ⟨_,hw j,rfl⟩ i
  have z (i j : D) : Rep U p k (3*M) (gradD U i ((v-w) j) - gradD U j ((v-w) i)) := by
    have u : Rep U p k M (regularDistribution U (F i j)) := ⟨_,hf i j,rfl⟩
    have e := u.sub ((t i j).sub (t j i))
    rw [h] at e
    have eq (i j : D) : gradD U i ((v-w) j) = gradD U i (v j) - gradD U i (w j) := by
      simp only [Pi.sub_apply, gradD, Flux.regSub (hv j) (hw j).1,map_sub]
    rw [eq,eq,show gradD U i (v j) - gradD U i (w j) - (gradD U j (v i) - gradD U j (w i)) =
      gradD U i (v j) - gradD U j (v i) - (gradD U i (w j) - gradD U j (w i)) by abel]
    exact e.mono (by linarith)
  choose G hG he using z
  exact ⟨G,hG,(curlRep (fun i => (hv i).sub (hw i).1) (fun i j => (hG i j).1)).mpr
    (fun i j => (he i j).symm)⟩

end IndexGeometry.GEO12.BoundaryHodge.Patches

namespace IndexGeometry.GEO12.BoundaryHodge.Patches
open IndexGeometry.GEO12.InteriorLp
variable {p : ℝ≥0∞} [Fact (1 ≤ p)] {b : Bool} {U : Domain 4}
  {f d : X → ℝ} {v w : Flux.VectorField} {F : Flux.Tensor} {A : Flux.Coeff}
  {k : ℕ} {L M η C r : ℝ}

theorem patchMono (b : Bool) {s : ℝ} (hr : r ≤ s) : patch b r ≤ patch b s := by
  cases b
  · exact Metric.ball_subset_ball hr
  · exact fun _ hx => ⟨Metric.ball_subset_ball hr hx.1,hx.2⟩

theorem weakZero (hm : 0 ≤ M) : WeakBounds U p k M (0 : X → ℝ) := by
  have hz : regularDistribution U (0 : X → ℝ) = 0 := by
    ext φ
    rw [P201.Weyl.regular_apply U (0 : X → ℝ) locallyIntegrableOn_zero]
    simp
  refine ⟨MemLp.zero,by simpa using hm,?_⟩
  intro β _
  refine ⟨0,MemLp.zero,by simpa using hm,?_⟩
  rw [hz]
  exact map_zero (diffLinear U β)

def normalPart (f : X → ℝ) : Flux.VectorField := fun i => if i = 0 then f else 0

theorem normalPart_flux (A : Flux.Coeff) (v : Flux.VectorField) (q : X → ℝ) (i : D) :
    Flux.flux A (v - normalPart q) i = Flux.flux A v i - (fun x => A x i 0) * q := by
  funext x
  simp [Flux.flux, normalPart, mul_sub, Finset.sum_sub_distrib,ite_apply,mul_ite]

def correctionCost (k : ℕ) (L : ℝ) :=
  1 + divisionCost L (k+1) + 2^(k+1)*L*divisionCost L (k+1)

def correctedGainCost (k : ℕ) (L C : ℝ) := (4*C+1)*correctionCost k L

theorem Gain.corrected (H : Gain k p η L r C) (he : η ≤ 1/2) (hl : 0 ≤ L) (hr : r ≤ 1)
    (ha : Regular b k η L A)
    (hv : ∀ i, LpBound (patch b 1) p M (v i))
    (hw : ∀ i, MemLp (w i) p (domainMeasure (patch b 1)))
    (herr : ∀ i, WeakBounds (patch b 1) p (k+1) M (Flux.flux A v i - w i))
    (hf : ∀ i j, WeakBounds (patch b 1) p k M (F i j))
    (hd : WeakBounds (patch b 1) p k M d)
    (curl : Flux.Curl (patch b 1) v F) (div : NormalFlux b w d) :
    ∀ i, WeakBounds (patch b r) p (k+1) (correctedGainCost k L C * M) (v i) := by
  obtain ⟨q,hq,eq⟩ := ha.quotient he hl le_rfl (herr 0)
  have hM := lpNorm_nonneg.trans hd.2.1
  have hc := divisionCost_pos hl (k+1)
  let N := correctionCost k L * M
  have hn : M + divisionCost L (k+1)*M + 2^(k+1)*L*(divisionCost L (k+1)*M) = N := by
    unfold N correctionCost
    ring
  have hl1 : 0 ≤ divisionCost L (k+1)*M := by positivity
  have hl2 : 0 ≤ 2^(k+1)*L*(divisionCost L (k+1)*M) := by positivity
  have hmn : M ≤ N := by linarith
  have hN := hM.trans hmn
  have hq' (i : D) : WeakBounds (patch b 1) p (k+1) N (normalPart q i) := by
    unfold normalPart
    split
    · exact hq.mono (by linarith)
    exact weakZero hN
  have hz : EqOn (Flux.flux A (v-normalPart q) 0) (w 0) (patch b 1 : Set X) := by
    rw [normalPart_flux]
    intro x hx
    rw [Pi.sub_apply,eq hx,Pi.sub_apply,sub_sub_cancel]
  have ht (i : Fin 3) : WeakBounds (patch b 1) p (k+1) N
      (Flux.flux A (v-normalPart q) i.succ - w i.succ) := by
    obtain ⟨a,ea,hj⟩ := ha.entry i.succ 0 (le_refl (patch b 1))
    rw [normalPart_flux,sub_right_comm,← ea]
    exact (weakBoundsSub (herr i.succ) (productBounds hl hj hq)).mono (by linarith)
  obtain ⟨g,hg,hdiv⟩ := div.removeTangential hw (hd.mono hmn) hz ht
  obtain ⟨G,hG,hcurl⟩ := curlSubtract (fun i => (hv i).1) (fun i j => (hf i j).mono hmn)
    curl hq'
  have hu (i) : LpBound (patch b 1) p (4*N) ((v-normalPart q) i) :=
    ⟨(hv i).1.sub (hq' i).1, (lpNorm_sub_le (hv i).1 Fact.out).trans
      ((add_le_add (hv i).2 (hq' i).2.1).trans (by linarith))⟩
  intro i
  have gain := H ha hu (fun i j => (hG i j).mono (by linarith)) hg hcurl hdiv i
  have sum : Rep (patch b r) p (k+1) (C*(4*N)+N)
      (regularDistribution (patch b r) (v i)) := by
    have hq'' := (hq' i).restrict (patchMono b hr)
    have hs := weakBoundsSub gain (weakBoundsSub (weakZero (k := k+1) (U := patch b r)
      (p := p) (M := 0) le_rfl) hq'')
    simp only [Pi.sub_apply,zero_sub,sub_neg_eq_add,sub_add_cancel,zero_add] at hs
    exact ⟨_,hs,rfl⟩
  apply (sum.toWeak ((hv i).restrict (patchMono b hr)).1).mono
  unfold correctedGainCost N
  exact le_of_eq (by ring)


theorem Regular.lower (ha : Regular b (k+1) η L A) : Regular b k η L A :=
  ⟨ha.symm,ha.smooth,fun i j m hm => ha.jets i j m (by omega),ha.close,ha.face⟩

def fluxCost (k : ℕ) (L : ℝ) := 4 * (2^k * L)

theorem Regular.fluxBounds (ha : Regular b k η L A) (hl : 0 ≤ L) (sub : U ≤ patch b 1)
    (hv : ∀ i, WeakBounds U p (k+1) M (v i)) (i : D) :
    WeakBounds U p (k+1) (fluxCost (k+1) L*M) (Flux.flux A v i) := by
  have h (j : D) : WeakBounds U p (k+1) (2^(k+1)*L*M) ((fun x => A x i j)*v j) := by
    obtain ⟨a,eq,hj⟩ := ha.entry i j sub
    rw [← eq]
    exact productBounds hl hj (hv j)
  rw [show Flux.flux A v i = ∑ j, (fun x => A x i j)*v j by ext; simp [Flux.flux]]
  apply (WeakBounds.sum h).mono
  simp only [Finset.sum_const,Finset.card_univ,D,Fintype.card_fin,nsmul_eq_mul]
  unfold fluxCost
  exact le_of_eq (by norm_num; ring)

theorem Regular.fluxMem (ha : Regular b k η L A) (hl : 0 ≤ L) (sub : U ≤ patch b 1)
    (hv : ∀ i, MemLp (v i) p (domainMeasure U)) (i : D) :
    MemLp (Flux.flux A v i) p (domainMeasure U) := by
  rw [show Flux.flux A v i = ∑ j, (fun x => A x i j)*v j by ext; simp [Flux.flux]]
  apply memLp_finsetSum'
  intro j _
  obtain ⟨a,eq,hj⟩ := ha.entry i j sub
  rw [← eq]
  exact (Flux.boundedMul a.property.continuousOn hl hj.value (hv j)).1

theorem Regular.fluxError (ha : Regular b (k+1) η L A) (hl : 0 ≤ L) (sub : U ≤ patch b 1)
    (hv : ∀ i, WeakBounds U p (k+1) M (v i)) {t : D} {u : Flux.VectorField}
    (hu : ∀ i, Derivative U p t (v i) (u i))
    (hw : ∀ i, Derivative U p t (Flux.flux A v i) (w i)) (i : D) :
    WeakBounds U p (k+1) (fluxCost (k+1) L*M) (Flux.flux A u i - w i) := by
  have h (j : D) : Rep U p (k+1) (2^(k+1)*L*M)
      (regularDistribution U ((fun x => A x i j)*u j) -
        gradD U t ((fun x => A x i j)*v j)) := by
    obtain ⟨a,eq,hj⟩ := ha.entry i j sub
    rw [← eq]
    have e1 : regularDistribution U (a.val*u j) = distributionMultiply a (regularDistribution U (u j)) :=
      Flux.regProduct a (hu j).tgt
    have e2 : gradD U t (a.val*v j) = distributionMultiply (P102.U4.coefficientPartial t a)
        (regularDistribution U (v j)) + distributionMultiply a (regularDistribution U (u j)) := by
      rw [← (hu j).eq]
      exact Flux.cutDer a (hv j).1 t
    rw [e1,e2]
    have h1 : Rep U p (k+1) M (regularDistribution U (v j)) := ⟨_,hv j,rfl⟩
    have h0 : Rep U p (k+1) 0 (0 : Distribution ℝ U) := by
      refine ⟨_,weakZero le_rfl,?_⟩
      ext φ
      rw [P201.Weyl.regular_apply U (0 : X → ℝ) locallyIntegrableOn_zero]
      simp
    have h2 := h0.sub (h1.mul hl (hj.partial t))
    rw [zero_add,zero_sub] at h2
    rwa [← sub_sub,sub_right_comm,sub_self,zero_sub]
  have hi := ha.fluxMem hl sub (fun j => (hu j).tgt) i
  apply Rep.toWeak (hi.sub (hw i).tgt)
  rw [Flux.regSub hi (hw i).tgt,ha.fluxEq hl sub (fun j => (hu j).tgt),
    ← (hw i).eq,ha.fluxEq hl sub (fun j => (hv j).1)]
  change Rep _ _ _ _ (_ - diffLinear U {t} _)
  rw [map_sum,← Finset.sum_sub_distrib]
  apply (Rep.sum h).mono
  norm_num [D,fluxCost]
  exact le_of_eq (by ring)


theorem testIntegral {V : Domain 4} (sub : V ≤ U) (φ : Test ℝ V) (f : X → ℝ) :
    (∫ x, f x * φ x ∂domainMeasure V) = ∫ x, f x * φ x ∂domainMeasure U := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  · intro x hx
    rw [φ.zero_on_compl hx,Pi.zero_apply,mul_zero]
  · intro x hx
    rw [φ.zero_on_compl (fun he => hx (sub he)),Pi.zero_apply,mul_zero]

theorem partialIntegral {V : Domain 4} (sub : V ≤ U) (φ : Test ℝ V) (f : X → ℝ) (i : D) :
    (∫ x, f x * partialAt φ i x ∂domainMeasure V) =
      ∫ x, f x * partialAt φ i x ∂domainMeasure U := by
  rw [← testD_eq]
  exact testIntegral sub _ f

theorem curlRestrict {V : Domain 4} (sub : V ≤ U) (h : Flux.Curl U v F) :
    Flux.Curl V v F := by
  intro i j φ
  rw [testIntegral sub,partialIntegral sub,partialIntegral sub]
  exact h i j ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans sub⟩

theorem divRestrict (sub : U ≤ patch b 1) (h : NormalFlux b w f) (φ : Test ℝ U) :
    (∫ x, f x * φ x ∂domainMeasure U) =
      ∑ j, ∫ x, w j x * partialAt φ j x ∂domainMeasure U := by
  have l : patch b 1 ≤ ball := by cases b; exact le_rfl; exact fun _ hx => hx.1
  simp_rw [testIntegral sub φ,partialIntegral sub φ]
  exact h ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans (sub.trans l)⟩

def tangentCost (k : ℕ) (L C : ℝ) :=
  (1 + correctedGainCost k L C) * (1 + fluxCost (k+1) L)^2

theorem correctedGainCost_pos (k : ℕ) (hl : 0 ≤ L) (hc : 0 ≤ C) :
    0 < correctedGainCost k L C := by
  have := divisionCost_pos hl (k+1)
  unfold correctedGainCost correctionCost
  positivity

theorem Gain.tangent (H : Gain k p η L r C) (he : η ≤ 1/2) (hl : 0 ≤ L)
    (hr : r ≤ 1) (hc : 0 ≤ C) (ha : Regular b (k+1) η L A)
    (hv : ∀ i, WeakBounds (patch b 1) p (k+1) M (v i))
    (hf : ∀ i j, WeakBounds (patch b 1) p (k+1) M (F i j))
    (hd : WeakBounds (patch b 1) p (k+1) M d)
    (curl : Flux.Curl (patch b 1) v F) (div : Flux.Div (patch b 1) A v d)
    (t : D) (ht : t ≠ 0) (i : D) :
    Rep (patch b r) p (k+1) (tangentCost k L C * M) (gradD (patch b r) t (v i)) ∧
    Rep (patch b r) p (k+1) (tangentCost k L C * M)
      (gradD (patch b r) t (Flux.flux A v i)) := by
  have sub := patchMono b hr
  have hw := ha.lower.fluxBounds hl le_rfl hv
  choose u hu hub using fun j => firstRep (hv j) t
  choose w hw' hwb using fun j => firstRep (hw j) t
  choose G hg hgb using fun j l => firstRep (hf j l) t
  obtain ⟨g,hg',hgb'⟩ := firstRep hd t
  have err := ha.fluxError hl le_rfl hv hu hw'
  have div' : NormalFlux b (Flux.flux A v) d := div
  let B := fluxCost (k+1) L
  let K := correctedGainCost k L C
  have hb : 0 ≤ B := by unfold B fluxCost; positivity
  have hk : 0 < K := correctedGainCost_pos k hl hc
  have hm := lpNorm_nonneg.trans hd.2.1
  let N := (1+B)*M
  have hmn : M ≤ N := le_mul_of_one_le_left hm (by linarith : 1 ≤ 1+B)
  have hbN : B*M ≤ N := mul_le_mul_of_nonneg_right (by linarith : B ≤ 1+B) hm
  have gain : ∀ j, WeakBounds (patch b r) p (k+1) (K*N) (u j) :=
    H.corrected he hl hr ha.lower (fun j => ⟨(hu j).tgt,(hub j).2.1.trans hmn⟩)
      (fun j => (hw' j).tgt) (fun j => (err j).mono hbN)
      (fun j l => (hgb j l).mono hmn) (hgb'.mono hmn)
      (curlDerivative curl hu hg) (div'.tangent ht hg' hw')
  have h1 := ha.lower.fluxBounds hl sub gain i
  have h2 := (err i).restrict sub
  have h3 := weakBoundsSub h1 h2
  rw [sub_sub_cancel] at h3
  have hn := hm.trans hmn
  have h4 : tangentCost k L C * M = N + B*N + K*N + B*(K*N) := by
    unfold tangentCost N B K
    ring
  rw [h4]
  have hkn : 0 ≤ K*N := by positivity
  have hbn : 0 ≤ B*N := by positivity
  have hbk : 0 ≤ B*(K*N) := by positivity
  refine ⟨⟨_,(gain i).mono (by linarith),?_⟩,⟨_,h3.mono ?_,?_⟩⟩
  · exact restrictWeakDerivative sub (Flat.loc (hu i).src) (Flat.loc (hu i).tgt) (hu i).eq
  · change B*(K*N)+B*M ≤ _
    linarith
  · exact restrictWeakDerivative sub (Flat.loc (hw' i).src) (Flat.loc (hw' i).tgt) (hw' i).eq


def stepCost (k : ℕ) (L C : ℝ) :=
  normalCost L (k+1) * (1 + fluxCost (k+1) L + tangentCost k L C)

theorem Gain.step (H : Gain k p η L r C) (he : η ≤ 1/2) (hl : 0 ≤ L)
    (hr : r ≤ 1) (hc : 0 ≤ C) (ha : Regular b (k+1) η L A)
    (hv : ∀ i, WeakBounds (patch b 1) p (k+1) M (v i))
    (hf : ∀ i j, WeakBounds (patch b 1) p (k+1) M (F i j))
    (hd : WeakBounds (patch b 1) p (k+1) M d)
    (curl : Flux.Curl (patch b 1) v F) (div : Flux.Div (patch b 1) A v d) :
    ∀ i, WeakBounds (patch b r) p (k+2) (stepCost k L C*M) (v i) := by
  have sub := patchMono b hr
  have hw := ha.lower.fluxBounds hl le_rfl hv
  have ht := H.tangent he hl hr hc ha hv hf hd curl div
  have hm := lpNorm_nonneg.trans hd.2.1
  have hb : 0 ≤ fluxCost (k+1) L := by unfold fluxCost; positivity
  have hT : 0 ≤ tangentCost k L C := by
    have := correctedGainCost_pos k hl hc
    unfold tangentCost
    positivity
  let N := (1 + fluxCost (k+1) L + tangentCost k L C)*M
  have hn : M ≤ N := le_mul_of_one_le_left hm (by linarith)
  have hn' : fluxCost (k+1) L*M ≤ N := mul_le_mul_of_nonneg_right (by linarith) hm
  have hn'' : tangentCost k L C*M ≤ N := mul_le_mul_of_nonneg_right (by linarith) hm
  unfold stepCost
  rw [mul_assoc]
  exact normalRecovery ha he hl sub
    (fun j => ⟨((hv j).restrict sub).1,((hv j).restrict sub).2.1.trans hn⟩)
    (fun j => ⟨((hw j).restrict sub).1,((hw j).restrict sub).2.1.trans hn'⟩)
    (fun i j => ((hf i j).restrict sub).mono hn) ((hd.restrict sub).mono hn)
    (curlRestrict sub curl) (divRestrict sub (b := b) div)
    (fun j hj i => (ht j hj i).1.mono hn'') (fun j hj i => (ht j hj i).2.mono hn'')

theorem glueTwo {V W : Domain 4} (cover : (U : Set X) ⊆ (V : Set X) ∪ (W : Set X))
    (hf : MemLp f p (domainMeasure U)) (hv : WeakBounds V p k M f)
    (hw : WeakBounds W p k 0 f) (hn : lpNorm f p (domainMeasure U) ≤ M) :
    WeakBounds U p k M f := by
  refine ⟨hf,hn,?_⟩
  intro α hα
  obtain ⟨g,hg,hgn,hge⟩ := hv.2.2 α hα
  obtain ⟨d,hd,hdn,hde⟩ := hw.2.2 α hα
  let Z : Fin 2 → Domain 4 := ![V,W]
  let G : Fin 2 → X → ℝ := ![g,d]
  have hcov : (U : Set X) ⊆ ⋃ i, (Z i : Set X) := by
    intro x hx
    rcases cover hx with h|h
    · exact mem_iUnion.mpr ⟨0,h⟩
    · exact mem_iUnion.mpr ⟨1,h⟩
  obtain ⟨a,ha,he,hb⟩ := patchDerivative Z hcov f hf
    (by intro i; fin_cases i; exact Flat.loc hv.1; exact Flat.loc hw.1) α G
    (by intro i; fin_cases i; exact hg; exact hd)
    (by intro i; fin_cases i; exact hge; exact hde)
  refine ⟨a,ha,hb.trans ?_,he⟩
  rw [Fin.sum_univ_two]
  exact (add_le_add hgn hdn).trans (add_zero M).le

theorem cutBound {s B : ℝ} {χ : X → ℝ} (hs : s ≤ 1) (hb : 0 ≤ B)
    (hc : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ Metric.ball 0 s)
    (hj : Jets k B (⟨χ,hc.contDiffOn⟩ : SmoothCoefficient ℝ (patch b 1)))
    (hf : MemLp f p (domainMeasure (patch b 1))) (h : WeakBounds (patch b s) p k M f) :
    WeakBounds (patch b 1) p k (2^k*B*M) (χ*f) := by
  let W : Domain 4 := ⟨(tsupport χ)ᶜ,(isClosed_tsupport _).isOpen_compl⟩
  have hw : WeakBounds W p k 0 (χ*f) := by
    apply Reflection.weakCongr (weakZero le_rfl)
    intro x hx
    rw [Pi.mul_apply,image_eq_zero_of_notMem_tsupport hx,zero_mul,Pi.zero_apply]
  have cover : (patch b 1 : Set X) ⊆ (patch b s : Set X) ∪ (W : Set X) := by
    intro x hx
    by_cases ht : x ∈ tsupport χ
    · left
      cases b
      · exact hsupp ht
      · exact ⟨hsupp ht,hx.2⟩
    exact Or.inr ht
  have hm := (Flux.boundedMul (a := χ) hc.continuous.continuousOn hb hj.value hf).1
  have hv := productBounds hb (a := (⟨χ,hc.contDiffOn⟩ : SmoothCoefficient ℝ (patch b s)))
    (fun x hx => hj x (patchMono b hs hx)) h
  apply glueTwo cover hm hv hw
  have eq : (patch b s : Set X).indicator (χ*f) =ᵐ[domainMeasure (patch b 1)] χ*f := by
    filter_upwards [ae_restrict_mem (patch b 1).isOpen.measurableSet] with x hx
    rcases cover hx with h1|h1
    · exact indicator_of_mem h1 _
    by_cases h2 : x ∈ (patch b s : Set X)
    · exact indicator_of_mem h2 _
    rw [indicator_of_notMem h2,Pi.mul_apply,image_eq_zero_of_notMem_tsupport h1,zero_mul]
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae eq,eLpNorm_indicator_eq_eLpNorm_restrict
    (patch b s).isOpen.measurableSet.nullMeasurableSet, toReal_eLpNorm]
  have le : (domainMeasure (patch b 1)).restrict (patch b s : Set X) = domainMeasure (patch b s) := by
    rw [domainMeasure,Measure.restrict_restrict (patch b s).isOpen.measurableSet,
      inter_eq_left.mpr (show (patch b s : Set X) ⊆ patch b 1 from patchMono b hs)]
  rw [le]
  exact hv.2.1


variable {χ : X → ℝ}

def cutTest (hc : ContDiff ℝ ∞ χ) (φ : Test ℝ U) : Test ℝ U :=
  ⟨χ * (φ : X → ℝ),hc.mul φ.contDiff,φ.hasCompactSupport.mul_left,
    tsupport_mul_subset_right.trans φ.tsupport_subset⟩

theorem cutPair (hc : ContDiff ℝ ∞ χ) (φ : Test ℝ U) (f : X → ℝ) (b : Bool) :
    (∫ x, f x * cutTest hc φ x ∂domainMeasure (patch b 1)) =
      ∫ x, (χ*f) x * φ x ∂domainMeasure (patch b 1) := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    change f x * (χ x * φ x) = χ x * f x * φ x
    ring

theorem cutPartialPair (hc : ContDiff ℝ ∞ χ) (φ : Test ℝ U) (i : D)
    (h1 : MemLp (χ*f) p (domainMeasure (patch b 1)))
    (h2 : MemLp (partialAt χ i*f) p (domainMeasure (patch b 1))) :
    (∫ x, f x * partialAt (cutTest hc φ) i x ∂domainMeasure (patch b 1)) =
      (∫ x, (χ*f) x * partialAt φ i x ∂domainMeasure (patch b 1)) +
      ∫ x, (partialAt χ i*f) x * φ x ∂domainMeasure (patch b 1) := by
  have hd : Continuous (partialAt φ i) :=
    (φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const
  rw [← integral_add (patchIntegrable h1 hd) (patchIntegrable h2 φ.continuous)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have eq := (((hc.differentiable (by simp) x).hasFDerivAt).mul
    (φ.contDiff.differentiable (by simp) x).hasFDerivAt).fderiv
  change f x * (fderiv ℝ (χ * (φ : X → ℝ)) x (coordinate 4 i)) = _
  rw [eq]
  change f x * (χ x * partialAt φ i x + φ x * partialAt χ i x) =
    χ x * f x * partialAt φ i x + partialAt χ i x * f x * φ x
  ring

def localizedCurl (χ : X → ℝ) (v : Flux.VectorField) (F : Flux.Tensor) : Flux.Tensor :=
  fun i j => χ*F i j - (partialAt χ j*v i - partialAt χ i*v j)

def localizedDiv (χ : X → ℝ) (w : Flux.VectorField) (f : X → ℝ) :=
  χ*f - ∑ i, partialAt χ i*w i

theorem cutCurl (hc : ContDiff ℝ ∞ χ) (curl : Flux.Curl (patch b 1) v F)
    (hv : ∀ i, MemLp (χ*v i) p (domainMeasure (patch b 1)))
    (hf : ∀ i j, MemLp (χ*F i j) p (domainMeasure (patch b 1)))
    (hg : ∀ i j, MemLp (partialAt χ i*v j) p (domainMeasure (patch b 1))) :
    Flux.Curl (patch b 1) (fun i => χ*v i) (localizedCurl χ v F) := by
  intro i j φ
  have h := curl i j (cutTest hc φ)
  rw [cutPair hc φ,cutPartialPair hc φ j (hv i) (hg j i),
    cutPartialPair hc φ i (hv j) (hg i j)] at h
  simp only [localizedCurl,Pi.sub_apply,sub_mul]
  have h1 := patchIntegrable (hg j i) φ.continuous
  have h2 := patchIntegrable (hg i j) φ.continuous
  rw [integral_sub (patchIntegrable (hf i j) φ.continuous) (show Integrable (fun x => (partialAt χ j*v i) x * φ x - (partialAt χ i*v j) x * φ x) (domainMeasure (patch b 1)) from h1.sub h2),
    integral_sub h1 h2,h]
  ring

theorem cutDiv (hc : ContDiff ℝ ∞ χ) (div : Flux.Div (patch b 1) A v f)
    (hv : ∀ i, MemLp (χ*Flux.flux A v i) p (domainMeasure (patch b 1)))
    (hf : MemLp (χ*f) p (domainMeasure (patch b 1)))
    (hg : ∀ i, MemLp (partialAt χ i*Flux.flux A v i) p (domainMeasure (patch b 1))) :
    Flux.Div (patch b 1) A (fun i => χ*v i) (localizedDiv χ (Flux.flux A v) f) := by
  intro φ
  have h := div (cutTest hc φ)
  rw [cutPair hc φ] at h
  have ht (i : D) := cutPartialPair hc φ i (hv i) (hg i)
  simp_rw [ht,Finset.sum_add_distrib] at h
  have he (i : D) : Flux.flux A (fun j => χ*v j) i = χ*Flux.flux A v i := by
    ext x
    simp only [Flux.flux,Pi.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hi (i : D) := patchIntegrable (hg i) φ.continuous
  simp only [localizedDiv,Pi.sub_apply,Finset.sum_apply,sub_mul,Finset.sum_mul,he]
  rw [integral_sub (patchIntegrable hf φ.continuous) (integrable_finsetSum _ (fun i _ => hi i)),
    integral_finsetSum _ (fun i _ => hi i),h,add_sub_cancel_right]


structure Cutoff (k : ℕ) (r s : ℝ) where
  val : X → ℝ
  smooth : ContDiff ℝ ∞ val
  B : ℝ
  pos : 0 < B
  one : ∀ x ∈ Metric.ball (0 : X) r, val x = 1
  supp : tsupport val ⊆ Metric.ball 0 s
  jet : ∀ b, Jets (k+1) B (⟨val,smooth.contDiffOn⟩ : SmoothCoefficient ℝ (patch b 1))

variable {s : ℝ}

theorem cutoff (k : ℕ) (hr : 0 < r) (hrs : r < s) : Nonempty (Cutoff k r s) := by
  obtain ⟨t,hrt,hts⟩ := exists_between hrs
  let ψ : ContDiffBump (0 : X) := ⟨r,t,hr,hrt⟩
  have bound (m : ℕ) : ∃ C : ℝ, ∀ x ∈ Metric.closedBall (0 : X) 1,
      ‖iteratedFDeriv ℝ m (ψ : X → ℝ) x‖ ≤ C :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      (((show ContDiff ℝ ∞ (ψ : X → ℝ) from ψ.contDiff).continuous_iteratedFDeriv (m := m) (by simp)).continuousOn)
  choose C hC using bound
  let B := ∑ m ∈ Finset.range (k+2), |C m|
  have hb : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨⟨ψ,ψ.contDiff,B+1,by positivity,
    fun x hx => ψ.one_of_mem_closedBall (Metric.ball_subset_closedBall hx),?_,?_⟩⟩
  · rw [ψ.tsupport_eq]
    exact Metric.closedBall_subset_ball hts
  intro b x hx m hm
  have hx' : x ∈ Metric.ball (0 : X) 1 := by cases b; exact hx; exact hx.1
  exact (hC m x (Metric.ball_subset_closedBall hx')).trans ((le_abs_self _).trans
    ((Finset.single_le_sum (f := fun n => |C n|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (show m < k+2 by omega))).trans (le_add_of_nonneg_right zero_le_one)))

theorem Cutoff.products (c : Cutoff k r s) (hs : s ≤ 1)
    (hf : MemLp f p (domainMeasure (patch b 1))) (h : WeakBounds (patch b s) p k M f) :
    WeakBounds (patch b 1) p k (2^k*c.B*M) (c.val*f) ∧
    ∀ i, WeakBounds (patch b 1) p k (2^k*c.B*M) (partialAt c.val i*f) := by
  refine ⟨cutBound hs c.pos.le c.smooth c.supp (c.jet b).lower hf h,?_⟩
  intro i
  have hc : ContDiff ℝ ∞ (partialAt c.val i) :=
    (c.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  exact cutBound hs c.pos.le hc ((tsupport_fderiv_apply_subset ℝ _).trans c.supp)
    ((c.jet b).partial i) hf h

theorem patchInside (b : Bool) (r : ℝ) : (patch b r : Set X) ⊆ Metric.ball 0 r := by
  cases b
  · exact Subset.rfl
  exact fun _ hx => hx.1

theorem Cutoff.remove (c : Cutoff k r s) (h : WeakBounds (patch b r) p (k+1) M (c.val*f)) :
    WeakBounds (patch b r) p (k+1) M f := by
  apply Reflection.weakCongr h
  intro x hx
  rw [Pi.mul_apply,c.one _ (patchInside _ _ hx),one_mul]

theorem stepCost_pos (k : ℕ) (hl : 0 ≤ L) (hc : 0 ≤ C) : 0 < stepCost k L C := by
  have := divisionCost_pos hl (k+1+1)
  have h := correctedGainCost_pos k hl hc
  unfold stepCost normalCost tangentCost fluxCost
  positivity

theorem Gain.localized (H : Gain k p η L r C) (he : η ≤ 1/2) (hl : 0 ≤ L)
    (hr : r ≤ 1) (hc : 0 ≤ C) (ha : Regular b (k+1) η L A)
    (c : Cutoff (k+1) r s) (hs : s ≤ 1)
    (hv : ∀ i, MemLp (v i) p (domainMeasure (patch b 1)))
    (hu : ∀ i, WeakBounds (patch b s) p (k+1) M (v i))
    (hw : ∀ i, WeakBounds (patch b s) p (k+1) M (Flux.flux A v i))
    (hf : ∀ i j, WeakBounds (patch b 1) p (k+1) M (F i j))
    (hd : WeakBounds (patch b 1) p (k+1) M d)
    (curl : Flux.Curl (patch b 1) v F) (div : Flux.Div (patch b 1) A v d) :
    ∀ i, WeakBounds (patch b r) p (k+2) (stepCost k L C*(5*(2^(k+1)*c.B*M))) (v i) := by
  have sub := patchMono b hs
  have u' (i) := c.products hs (hv i) (hu i)
  have w' (i) := c.products hs (ha.fluxMem hl le_rfl hv i) (hw i)
  have F' (i j) := (c.products hs (hf i j).1 ((hf i j).restrict sub)).1
  have d' := (c.products hs hd.1 (hd.restrict sub)).1
  let N := 2^(k+1)*c.B*M
  have hn : 0 ≤ N := lpNorm_nonneg.trans d'.2.1
  have curl' := cutCurl c.smooth curl (fun i => (u' i).1.1)
    (fun i j => (F' i j).1) (fun i j => ((u' j).2 i).1)
  have div' := cutDiv c.smooth div (fun i => (w' i).1.1) d'.1 (fun i => ((w' i).2 i).1)
  have G (i j) : WeakBounds (patch b 1) p (k+1) (5*N) (localizedCurl c.val v F i j) :=
    (weakBoundsSub (F' i j) (weakBoundsSub ((u' i).2 j) ((u' j).2 i))).mono
      (show N+(N+N) ≤ 5*N by linarith)
  have g : WeakBounds (patch b 1) p (k+1) (5*N) (localizedDiv c.val (Flux.flux A v) d) := by
    apply (weakBoundsSub d' (WeakBounds.sum fun i => (w' i).2 i)).mono
    change N + ∑ _ : D, N ≤ 5*N
    simp only [Finset.sum_const,Finset.card_univ,D,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    linarith
  intro i
  exact c.remove (H.step he hl hr hc ha
    (fun j => (u' j).1.mono (show N ≤ 5*N by linarith)) G g curl' div' i)


theorem allOrders (hp : 1 < p) (ht : p < ⊤) :
    ∃ η : ℝ, 0 < η ∧ ∀ (k : ℕ) (L r : ℝ), 0 ≤ L → 0 < r → r < 1 →
      ∃ C : ℝ, 0 < C ∧ Gain k p η L r C := by
  obtain ⟨δ,hδ,H⟩ := firstOrder hp ht
  let ε := min δ (1/2)
  have he : ε ≤ 1/2 := min_le_right _ _
  refine ⟨ε,lt_min hδ (by norm_num),?_⟩
  intro k
  induction k with
  | zero =>
    intro L r hl hr hr1
    obtain ⟨C,hC,hg⟩ := H L r hl hr hr1
    refine ⟨C,hC,?_⟩
    intro b A v F h M ha hv hf hd curl div
    have ha' : Regular b 0 δ L A :=
      ⟨ha.symm,ha.smooth,ha.jets,fun i j x hx =>
        (ha.close i j x hx).trans (min_le_left _ _),ha.face⟩
    exact hg ha' hv hf hd curl div
  | succ k ih =>
    intro L r hl hr hr1
    obtain ⟨s,hrs,hs⟩ := exists_between hr1
    obtain ⟨c⟩ := cutoff (k+1) hr hrs
    obtain ⟨C,hC,gain⟩ := ih L r hl hr hr1
    obtain ⟨B,hB,prev⟩ := ih L s hl (hr.trans hrs) hs
    let R := 1+B+fluxCost (k+1) L*B
    have hfl : 0 ≤ fluxCost (k+1) L := by unfold fluxCost; positivity
    have hflB := mul_nonneg hfl hB.le
    have hR : 0 < R := by unfold R; positivity
    have hstep := stepCost_pos k hl hC.le
    have hcb := c.pos
    refine ⟨stepCost k L C * (5 * (2^(k+1)*c.B*R)),by positivity,?_⟩
    intro b A v F h M ha hv hf hd curl div i
    have down {f : X → ℝ} (h : WeakBounds (patch b 1) p (k+1) M f) :
        WeakBounds (patch b 1) p k M f :=
      ⟨h.1,h.2.1,fun α hα => h.2.2 α (by omega)⟩
    have hu := prev ha.lower hv (fun i j => down (hf i j)) (down hd) curl div
    have hw := ha.lower.fluxBounds hl (patchMono b hs.le) hu
    have hm := lpNorm_nonneg.trans hd.2.1
    have h1 : M ≤ R*M := le_mul_of_one_le_left hm (by unfold R; linarith)
    have h2 : B*M ≤ R*M := mul_le_mul_of_nonneg_right (by unfold R; linarith) hm
    have h3 : fluxCost (k+1) L*(B*M) ≤ R*M := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold R; linarith) hm
    rw [mul_assoc (stepCost k L C),mul_assoc (5:ℝ),mul_assoc _ R M]
    exact gain.localized he hl hr1.le hC.le ha c hs.le (fun j => (hv j).1)
      (fun j => (hu j).mono h2) (fun j => (hw j).mono h3)
      (fun j l => (hf j l).mono h1) (hd.mono h1) curl div i

theorem localEstimate : Specs.IndexGeometry.GEO12.BoundaryHodge.Patches.localEstimate := by
  intro k p inst hp ht
  obtain ⟨δ,hδ,H⟩ := allOrders hp ht
  refine ⟨δ,hδ,?_⟩
  intro L hl
  obtain ⟨C,hC,gain⟩ := H k L (1/2) hl (by norm_num) (by norm_num)
  have : Nonempty (P102.U4.SobolevIndex 4 (k+1)) := ⟨P102.U4.zeroSobolevIndex _ _⟩
  refine ⟨_,?_,gainEstimate gain⟩
  positivity

end IndexGeometry.GEO12.BoundaryHodge.Patches
