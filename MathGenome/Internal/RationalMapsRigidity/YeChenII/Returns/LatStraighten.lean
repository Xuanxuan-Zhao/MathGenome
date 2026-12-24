import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Returns.LatStraighten
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtAverage
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
import MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
import Batteries.Tactic.OpenPrivate
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Filter Set Function
open scoped Topology ContDiff

noncomputable section

namespace YeChenII.LatStraighten

open RtTranslationsSpec
open private translationBasis translationBasis_zero translationBasis_one
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtAverage

/-- Take the representative in the half-open parallelogram with a corner at zero. -/
private def reduceLattice {A B : ℂ} (h : TranslationDirectionsIndependent A B)
    (z : ℂ) : ℂ :=
  Int.fract ((translationBasis h).repr z 0) • A +
    Int.fract ((translationBasis h).repr z 1) • B

private theorem norm_reduceLattice {A B : ℂ} (h : TranslationDirectionsIndependent A B)
    (z : ℂ) : ‖reduceLattice h z‖ ≤ ‖A‖ + ‖B‖ := by
  unfold reduceLattice
  refine norm_add_le _ _ |>.trans (add_le_add ?_ ?_)
  all_goals
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le

private theorem measurable_reduceLattice {A B : ℂ} (h : TranslationDirectionsIndependent A B) :
    Measurable (reduceLattice h) := by
  have hc (i : Fin 2) : Continuous (fun z => (translationBasis h).repr z i) :=
    ((translationBasis h).coord i).continuous_of_finiteDimensional
  exact (measurable_fract.comp (hc 0).measurable |>.smul_const A).add
    (measurable_fract.comp (hc 1).measurable |>.smul_const B)

private theorem reduceLattice_periods {A B : ℂ} (h : TranslationDirectionsIndependent A B)
    (z : ℂ) :
    reduceLattice h (z + A) = reduceLattice h z ∧
      reduceLattice h (z + B) = reduceLattice h z := by
  let b := translationBasis h
  have hA : b 0 = A := translationBasis_zero h
  have hB : b 1 = B := translationBasis_one h
  have hcoords (i : Fin 2) :
      b.repr A i = (if i = 0 then 1 else 0) ∧ b.repr B i = (if i = 1 then 1 else 0) := by
    rw [← hA, ← hB]
    fin_cases i <;> simp [Module.Basis.repr_self]
  have h₀ := hcoords 0
  have h₁ := hcoords 1
  change
    Int.fract (b.repr (z + A) 0) • A + Int.fract (b.repr (z + A) 1) • B =
      Int.fract (b.repr z 0) • A + Int.fract (b.repr z 1) • B ∧
    Int.fract (b.repr (z + B) 0) • A + Int.fract (b.repr (z + B) 1) • B =
      Int.fract (b.repr z 0) • A + Int.fract (b.repr z 1) • B
  simp [h₀.1, h₀.2, h₁.1, h₁.2, Int.fract_add_one]

/-- Integer steps along a segment preserve a locally periodic function
whenever both endpoints of the segment belong to its convex domain. -/
private theorem eq_of_add_nat_smul {E V : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {F : E → V} {v : E}
    (hshift : ∀ x ∈ D, x + v ∈ D → F (x + v) = F x)
    {x : E} (hx : x ∈ D) (n : ℕ) (hn : x + (n : ℝ) • v ∈ D) :
    F (x + (n : ℝ) • v) = F x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : (n : ℝ) / ((n : ℝ) + 1) ∈ Icc 0 1 := by
      constructor
      · positivity
      · apply (div_le_iff₀ (by positivity)).2
        linarith
    have hprev : x + (n : ℝ) • v ∈ D := by
      have hsegment := hD.segment_subset hx hn
      apply hsegment
      rw [segment_eq_image_lineMap]
      refine ⟨_, hs, ?_⟩
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
      rw [smul_smul, Nat.cast_succ, div_mul_cancel₀ _ (by positivity), add_comm]
    have hnext : x + (n : ℝ) • v + v = x + ((n + 1 : ℕ) : ℝ) • v := by
      rw [Nat.cast_succ, add_smul, one_smul, add_assoc]
    rw [← hnext, hshift _ hprev (hnext ▸ hn), ih hprev]

private theorem eq_of_add_int_smul {E V : Type*} [AddCommGroup E] [Module ℝ E]
    {D : Set E} (hD : Convex ℝ D) {F : E → V} {v : E}
    (hshift : ∀ x ∈ D, x + v ∈ D → F (x + v) = F x)
    {x : E} (hx : x ∈ D) (n : ℤ) (hn : x + (n : ℝ) • v ∈ D) :
    F (x + (n : ℝ) • v) = F x := by
  cases n with
  | ofNat n =>
    change x + ((n : ℤ) : ℝ) • v ∈ D at hn
    change F (x + ((n : ℤ) : ℝ) • v) = F x
    simpa only [Int.cast_natCast] using eq_of_add_nat_smul hD hshift hx n
      (by simpa only [Int.cast_natCast] using hn)
  | negSucc n =>
    have he : x + ((Int.negSucc n : ℤ) : ℝ) • v + ((n + 1 : ℕ) : ℝ) • v = x := by
      rw [Int.cast_negSucc, Nat.cast_succ, neg_smul, neg_add_cancel_right]
    have hh := eq_of_add_nat_smul hD hshift hn (n + 1) (he.symm ▸ hx)
    rw [he] at hh
    exact hh.symm

/-- Two straight segments suffice to reach the fundamental parallelogram.
The larger disk contains every integer step on both segments. -/
private theorem periodicExtension_agrees {A B : ℂ} (h : TranslationDirectionsIndependent A B) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (R : ℝ) (β : ℂ → ℂ),
      (∀ z ∈ Metric.ball 0 R, z + A ∈ Metric.ball 0 R → β (z + A) = β z) →
      (∀ z ∈ Metric.ball 0 R, z + B ∈ Metric.ball 0 R → β (z + B) = β z) →
      ∀ z : ℂ, M * ‖z‖ + (‖A‖ + ‖B‖) < R →
        β (reduceLattice h z) = β z := by
  let b := translationBasis h
  let L := (b.coord 1).toContinuousLinearMap
  let M := max 1 (‖L‖ * ‖B‖)
  have hM : 1 ≤ M := le_max_left ..
  refine ⟨M, hM, ?_⟩
  intro R β hA hB z hz
  let x := b.repr z 0
  let y := b.repr z 1
  let w := Int.fract x • A + y • B
  have hrepr : z = x • A + y • B := by
    have hb := b.sum_repr z
    rw [Fin.sum_univ_two] at hb
    simpa [x, y, b, translationBasis_zero, translationBasis_one] using hb.symm
  have hw : w = z + ((-⌊x⌋ : ℤ) : ℝ) • A := by
    rw [hrepr, Int.cast_neg]
    simp only [w, Int.fract, sub_smul, neg_smul]
    abel
  have hred : reduceLattice h z = w + ((-⌊y⌋ : ℤ) : ℝ) • B := by
    change Int.fract x • A + Int.fract y • B = _
    rw [Int.cast_neg]
    simp only [w, Int.fract, sub_smul, neg_smul]
    abel
  have hy : |y| ≤ ‖L‖ * ‖z‖ := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Real.norm_eq_abs, y] using L.le_opNorm z
  have hwbound : ‖w‖ ≤ ‖A‖ + M * ‖z‖ := by
    unfold w
    calc
      _ ≤ ‖Int.fract x • A‖ + ‖y • B‖ := norm_add_le ..
      _ ≤ ‖A‖ + M * ‖z‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (Int.fract_nonneg _)]
        refine add_le_add
          (mul_le_of_le_one_left (norm_nonneg _) (Int.fract_lt_one _).le) ?_
        calc
          _ ≤ (‖L‖ * ‖z‖) * ‖B‖ := mul_le_mul_of_nonneg_right hy (norm_nonneg _)
          _ = (‖L‖ * ‖B‖) * ‖z‖ := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)
  have hzD : z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    have hm := mul_le_mul_of_nonneg_right hM (norm_nonneg z)
    rw [one_mul] at hm
    linarith [norm_nonneg A, norm_nonneg B]
  have hwD : w ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_nonneg B]
  have hredD : reduceLattice h z ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith [norm_reduceLattice h z, mul_nonneg (zero_le_one.trans hM) (norm_nonneg z)]
  have h₁ := eq_of_add_int_smul (convex_ball (0 : ℂ) R) hA hzD (-⌊x⌋) (hw ▸ hwD)
  have h₂ := eq_of_add_int_smul (convex_ball (0 : ℂ) R) hB hwD (-⌊y⌋) (hred ▸ hredD)
  rw [← hw] at h₁
  rw [← hred] at h₂
  exact h₂.trans h₁

open MeasureTheory
open DiskSpec (S sphereFinite finiteChart sphereInfty planeArea sphericalArea sphericalDist)
open CoefficientSpec (SphereCoefficient)
open QcIntegrationSpec (NormalizedBeltramiSolution)
open QcPassSpec (UniformSphereLimit)

private theorem tendstoInMeasure_zero_of_ae_small {β : ℕ → SphereCoefficient univ}
    (hβ : ∀ ε > 0, ∀ᶠ n in atTop, ∀ᵐ x ∂sphericalArea, ‖β n x‖ < ε) :
    TendstoInMeasure sphericalArea (fun n x => β n x) atTop (fun _ => 0) := by
  apply tendstoInMeasure_iff_dist.mpr
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hβ ε hε] with n hn
  symm
  have h : ∀ᵐ x ∂sphericalArea, ¬ ε ≤ dist (β n x) 0 :=
    hn.mono (fun x hx => by simpa [dist_zero_right, not_le] using hx)
  simpa only [not_not] using ae_iff.mp h

/-- The sequential solution theorem also controls maps and inverses along the
filter used for the translation limits. -/
private theorem normalized_solutions_tendto_id {l : Filter ℕ}
    {q : Fin 3 → S} {β : ℕ → SphereCoefficient univ} {H : ℕ → S ≃ₜ S}
    (hk : ∀ n, ∀ᵐ x ∂sphericalArea, ‖β n x‖ ≤ (1 / 2 : ℝ))
    (hH : ∀ n, NormalizedBeltramiSolution q q (β n) (H n))
    (hβ : ∀ ε > 0, ∀ᶠ n in l, ∀ᵐ x ∂sphericalArea, ‖β n x‖ < ε) :
    ∀ ε > 0, ∀ᶠ n in l, ∀ x,
      sphericalDist (H n x) x < ε ∧ sphericalDist ((H n).symm x) x < ε := by
  classical
  intro ε hε
  by_contra hf
  have hfreq := not_eventually.mp hf
  have hw (j : ℕ) : ∃ n,
      (∀ᵐ x ∂sphericalArea, ‖β n x‖ < (1 : ℝ) / ((j : ℝ) + 1)) ∧
      ¬ (∀ x, sphericalDist (H n x) x < ε ∧ sphericalDist ((H n).symm x) x < ε) :=
    ((hβ _ (by positivity)).and_frequently hfreq).exists
  choose σ hσ using hw
  have hsmall : ∀ δ > 0, ∀ᶠ j : ℕ in atTop, ∀ᵐ x ∂sphericalArea, ‖β (σ j) x‖ < δ := by
    intro δ hδ
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [hlim.eventually_lt_const hδ] with j hj
    exact (hσ j).1.mono (fun x hx => hx.trans hj)
  have hm := tendstoInMeasure_zero_of_ae_small hsmall
  have hm' : TendstoInMeasure sphericalArea (fun n x => β (σ n) x) atTop
      (fun x => (0 : SphereCoefficient univ) x) := by
    refine hm.congr (fun _ => Filter.EventuallyEq.rfl) ?_
    have hz := (AEEqFun.coeFn_zero (μ := sphericalArea.restrict univ) (β := ℂ))
    have hle : ae sphericalArea ≤ ae (sphericalArea.restrict univ) := by
      rw [Measure.restrict_univ]
    exact hz.symm.filter_mono hle
  obtain ⟨L, hL, hlim, hlimInv⟩ := YeChenII.normalized_beltrami_continuity
    (1 / 2) q q (fun n => β (σ n)) 0 (fun n => H (σ n))
    (by norm_num) (fun n => hk (σ n)) hm' (fun n => hH (σ n))
  have heq := YeChenII.normalized_zero_beltrami hL
  have heqInv (x : S) : L.symm x = x := by
    have h := congrFun heq (L.symm x)
    simpa only [Homeomorph.apply_symm_apply, id_eq] using h.symm
  obtain ⟨j, hj, hj'⟩ := ((hlim ε hε).and (hlimInv ε hε)).exists
  apply (hσ j).2
  intro x
  simpa only [heq, id_eq, heqInv] using And.intro (hj x) (hj' x)

open private liftedCoefficient liftedCoefficient_ae lifted_coefficient_bound
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Weak
open private sphere_chart_quasiMeasurePreserving from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcPass

private def straighteningTriple : Fin 3 → S :=
  ![sphereFinite 0, sphereFinite 1, sphereInfty]

private theorem straighteningTriple_injective : Injective straighteningTriple := by
  intro i j h
  fin_cases i <;> fin_cases j
  all_goals first
    | rfl
    | exact ((zero_ne_one : (0 : ℂ) ≠ 1) (OnePoint.coe_injective h)).elim
    | exact ((one_ne_zero : (1 : ℂ) ≠ 0) (OnePoint.coe_injective h)).elim
    | exact (OnePoint.coe_ne_infty _ h).elim
    | exact (OnePoint.coe_ne_infty _ h.symm).elim

private theorem lifted_period {b : ℂ → ℂ} (hm : Measurable b) {a : ℂ}
    (hp : ∀ z, b (z + a) = b z) :
    ∀ᵐ z ∂planeArea, liftedCoefficient b hm (sphereFinite (z + a)) =
      liftedCoefficient b hm (sphereFinite z) := by
  have h := (sphere_chart_quasiMeasurePreserving D12Complex.SphereCoordinate.finite).ae
    (liftedCoefficient_ae b hm)
  change ∀ᵐ z ∂planeArea, liftedCoefficient b hm (sphereFinite z) = b z at h
  have hs := (measurePreserving_add_right (volume : Measure ℂ) a).quasiMeasurePreserving.ae h
  filter_upwards [h, hs] with z hz hza
  exact hza.trans ((hp z).trans hz.symm)

private theorem integrate_periodic {l : Filter ℕ} {A B : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (β : ℕ → ℂ → ℂ)
    (hm : ∀ n, Measurable (β n))
    (hk : ∀ n z, ‖β n z‖ ≤ (1 / 2 : ℝ))
    (hsmall : ∀ ε > 0, ∀ᶠ n in l, ∀ z, ‖β n z‖ < ε)
    (hperiod : ∀ n z, β n (z + A) = β n z ∧ β n (z + B) = β n z) :
    ∃ H : ℕ → S ≃ₜ S,
      (∀ n, NormalizedBeltramiSolution straighteningTriple straighteningTriple
        (liftedCoefficient (β n) (hm n)) (H n)) ∧
      (∀ n z,
        finiteChart (H n (sphereFinite (z + A))) =
          finiteChart (H n (sphereFinite z)) + finiteChart (H n (sphereFinite A)) ∧
        finiteChart (H n (sphereFinite (z + B))) =
          finiteChart (H n (sphereFinite z)) + finiteChart (H n (sphereFinite B))) ∧
      ∀ ε > 0, ∀ᶠ n in l, ∀ x,
        sphericalDist (H n x) x < ε ∧ sphericalDist ((H n).symm x) x < ε := by
  classical
  let γ := fun n => liftedCoefficient (β n) (hm n)
  have hb (n : ℕ) : ∀ᵐ x ∂sphericalArea, ‖γ n x‖ ≤ (1 / 2 : ℝ) :=
    lifted_coefficient_bound (hm n) (by norm_num) (hk n)
  have hsol n := (YeChenII.normalized_beltrami (1 / 2) straighteningTriple
    straighteningTriple (γ n) (by norm_num)
    straighteningTriple_injective straighteningTriple_injective (hb n)).exists
  choose H hH using hsol
  refine ⟨H, hH, ?_, normalized_solutions_tendto_id hb hH ?_⟩
  · intro n
    have hfixInf : H n sphereInfty = sphereInfty := (hH n).1.2.2 2
    have hfixZero : H n (sphereFinite 0) = sphereFinite 0 := (hH n).1.2.2 0
    have hget (a : ℂ) (ha : a ≠ 0) (hp : ∀ z, β n (z + a) = β n z) :
        ∀ z, finiteChart (H n (sphereFinite (z + a))) =
          finiteChart (H n (sphereFinite z)) + finiteChart (H n (sphereFinite a)) := by
      obtain ⟨b, _, hf⟩ := YeChenII.beltrami_conjugates_period (k := 1 / 2)
        (by norm_num) (hb n) (hH n) hfixInf ha (lifted_period (hm n) hp)
      have hfc (z : ℂ) : finiteChart (H n (sphereFinite (z + a))) =
          finiteChart (H n (sphereFinite z)) + b := congrArg (⇑finiteChart) (hf z)
      have h0 := hfc 0
      rw [zero_add, hfixZero] at h0
      change finiteChart (H n (sphereFinite a)) = 0 + b at h0
      rw [zero_add] at h0
      intro z
      rw [hfc z, h0]
    exact fun z => ⟨hget A hA (fun w => (hperiod n w).1) z,
      hget B hB (fun w => (hperiod n w).2) z⟩
  · intro ε hε
    filter_upwards [hsmall ε hε] with n hn
    filter_upwards [liftedCoefficient_ae (β n) (hm n)] with x hx
    rw [hx]
    induction x using OnePoint.rec with
    | infty => simpa using hε
    | coe z => exact hn z

open private complexLinearPart complexAntilinearPart realLinear_det realLinear_inverse
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.QcEnergy

private def smoothCoefficient (W : ℂ → ℂ) (z : ℂ) :=
  complexAntilinearPart (fderiv ℝ W z) / complexLinearPart (fderiv ℝ W z)

private theorem measurable_smoothCoefficient (W : ℂ → ℂ) :
    Measurable (smoothCoefficient W) := by
  change Measurable (fun z : ℂ =>
    (((fderiv ℝ W z) 1 + Complex.I * (fderiv ℝ W z) Complex.I) / 2) /
      (((fderiv ℝ W z) 1 - Complex.I * (fderiv ℝ W z) Complex.I) / 2))
  have h₁ := measurable_fderiv_apply_const ℝ W (1 : ℂ)
  have hI := (measurable_const (a := Complex.I)).mul
    (measurable_fderiv_apply_const ℝ W Complex.I)
  exact ((h₁.add hI).div_const 2).div ((h₁.sub hI).div_const 2)

private theorem complexParts_near_id (L : ℂ →L[ℝ] ℂ) (δ : ℝ)
    (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) :
    ‖complexLinearPart L - 1‖ ≤ δ ∧ ‖complexAntilinearPart L‖ ≤ δ := by
  have h₁ : ‖L 1 - 1‖ ≤ δ := by
    simpa using (ContinuousLinearMap.le_opNorm (L - ContinuousLinearMap.id ℝ ℂ) 1).trans
      (by simpa using hL)
  have hI : ‖L Complex.I - Complex.I‖ ≤ δ := by
    simpa using (ContinuousLinearMap.le_opNorm (L - ContinuousLinearMap.id ℝ ℂ) Complex.I).trans
      (by simpa using hL)
  have hmul : ‖Complex.I * (L Complex.I - Complex.I)‖ ≤ δ := by
    simpa [norm_mul] using hI
  have hp : complexLinearPart L - 1 =
      ((L 1 - 1) - Complex.I * (L Complex.I - Complex.I)) / 2 := by
    simp only [complexLinearPart, YeChenII.wirtingerZ, QcSpec.wirtingerZ]
    ring_nf
    simp [pow_two, Complex.I_mul_I]
    ring
  have hm : complexAntilinearPart L =
      ((L 1 - 1) + Complex.I * (L Complex.I - Complex.I)) / 2 := by
    simp only [complexAntilinearPart, YeChenII.wirtingerBar, QcSpec.wirtingerBar]
    ring_nf
    simp [pow_two, Complex.I_mul_I]
    ring
  constructor
  · rw [hp, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [norm_sub_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))]
  · rw [hm, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    linarith [norm_add_le (L 1 - 1) (Complex.I * (L Complex.I - Complex.I))]

/-- The inverse of a smooth map with differential near identity has a
small ratio of its antiholomorphic and holomorphic differentials. -/
private theorem inverse_coefficient_bound {L M : ℂ →L[ℝ] ℂ} {δ : ℝ}
    (hδ : δ < 1 / 2) (hL : ‖L - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ)
    (hML : M.comp L = ContinuousLinearMap.id ℝ ℂ) :
    complexLinearPart M ≠ 0 ∧
      ‖complexAntilinearPart M / complexLinearPart M‖ ≤ δ / (1 - δ) := by
  obtain ⟨hl, ha⟩ := complexParts_near_id L δ hL
  have hδ₀ := (norm_nonneg _).trans hL
  have hlow : 1 - δ ≤ ‖complexLinearPart L‖ := by
    have := norm_sub_norm_le (1 : ℂ) (complexLinearPart L)
    rw [norm_one, norm_sub_rev] at this
    linarith
  have hpos : 0 < L.det := by
    rw [realLinear_det, sq_sub_sq]
    exact mul_pos
      (add_pos_of_pos_of_nonneg (by linarith only [hlow, hδ]) (norm_nonneg _))
      (by linarith)
  have hk : 0 ≤ δ / (1 - δ) := div_nonneg hδ₀ (by linarith)
  have hcoeff : ‖complexAntilinearPart L‖ ≤ (δ / (1 - δ)) * ‖complexLinearPart L‖ := by
    calc
      _ ≤ δ := ha
      _ = (δ / (1 - δ)) * (1 - δ) := (div_mul_cancel₀ _ (by linarith : 1 - δ ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hk
  obtain ⟨hposM, hb⟩ := realLinear_inverse L M hML hpos _ hcoeff
  have hne : complexLinearPart M ≠ 0 := by
    intro h
    rw [realLinear_det, h, norm_zero] at hposM
    nlinarith [sq_nonneg ‖complexAntilinearPart M‖]
  refine ⟨hne, ?_⟩
  rwa [norm_div, div_le_iff₀ (norm_pos_iff.mpr hne)]

private theorem coefficient_eq_of_postcomp {W F : ℂ → ℂ} {z a : ℂ}
    (hW : DifferentiableAt ℝ W z)
    (hWa : DifferentiableAt ℝ W (z + a))
    (hF : DifferentiableAt ℂ F (W z)) (hlinear : complexLinearPart (fderiv ℝ W (z + a)) ≠ 0)
    (he : (fun w => W (w + a)) =ᶠ[𝓝 z] F ∘ W) :
    smoothCoefficient W (z + a) = smoothCoefficient W z := by
  let d := deriv F (W z)
  let L := fderiv ℝ W z
  let M := fderiv ℝ W (z + a)
  have hm : HasFDerivAt (fun w => W (w + a)) M z := by
    have hr := hWa.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).add_const a)
    change HasFDerivAt (W ∘ fun w => w + a) (fderiv ℝ W (z + a)) z
    simpa only [id_eq, ContinuousLinearMap.comp_id] using hr
  have hf : HasFDerivAt (F ∘ W) (((1 : ℂ →L[ℂ] ℂ).smulRight d).restrictScalars ℝ |>.comp L) z :=
    (hF.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp z hW.hasFDerivAt
  have hcomp := (hm.congr_of_eventuallyEq he.symm).unique hf
  have happ (w : ℂ) : M w = d * L w := by
    have h := DFunLike.congr_fun hcomp w
    simpa [mul_comm] using h
  have hp : complexLinearPart M = d * complexLinearPart L := by
    simp only [complexLinearPart, YeChenII.wirtingerZ, QcSpec.wirtingerZ, happ]
    ring
  have hb : complexAntilinearPart M = d * complexAntilinearPart L := by
    simp only [complexAntilinearPart, YeChenII.wirtingerBar, QcSpec.wirtingerBar, happ]
    ring
  have hd : d ≠ 0 := fun h => hlinear (by rw [show fderiv ℝ W (z + a) = M from rfl, hp, h, zero_mul])
  change complexAntilinearPart M / complexLinearPart M =
    complexAntilinearPart L / complexLinearPart L
  rw [hp, hb, mul_div_mul_left _ _ hd]

/-- The coefficient of the inverse has the inherited period wherever the
averaged conjugacy is defined and both ends lie in the comparison domain. -/
private theorem inverse_coefficient_period {U V D : Set ℂ} {Θ W F : ℂ → ℂ} {a : ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hD : IsOpen D)
    (hΘ : ContDiffOn ℝ ∞ Θ U) (hW : ContDiffOn ℝ ∞ W V)
    (hWV : MapsTo W V U) (hWΘ : EqOn (Θ ∘ W) id V) (hΘW : LeftInvOn W Θ U)
    (hDV : D ⊆ V)
    (hF : ∀ q ∈ D, DifferentiableAt ℂ F (W q))
    (hEq : ∀ q ∈ D, F (W q) ∈ U ∧ Θ (F (W q)) = q + a)
    {δ : ℝ} (hδ : δ < 1 / 2)
    (hder : ∀ w ∈ U, ‖fderiv ℝ Θ w - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ) :
    (∀ q ∈ V, complexLinearPart (fderiv ℝ W q) ≠ 0 ∧
      ‖smoothCoefficient W q‖ ≤ δ / (1 - δ)) ∧
    ∀ q ∈ D, q + a ∈ V → smoothCoefficient W (q + a) = smoothCoefficient W q := by
  have hWdiff (q : ℂ) (hq : q ∈ V) : DifferentiableAt ℝ W q :=
    ((hW q hq).contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)
  have hb (q : ℂ) (hq : q ∈ V) :
      complexLinearPart (fderiv ℝ W q) ≠ 0 ∧
        ‖smoothCoefficient W q‖ ≤ δ / (1 - δ) := by
    have hqU := hWV hq
    have hΘdiff := ((hΘ _ hqU).contDiffAt (hU.mem_nhds hqU)).differentiableAt (by simp)
    have he : Θ ∘ W =ᶠ[𝓝 q] id := (show ∀ᶠ w in 𝓝 q, w ∈ V from hV.mem_nhds hq).mono hWΘ
    have hchain := (hΘdiff.hasFDerivAt.comp q (hWdiff _ hq).hasFDerivAt)
    have hcomp := (hchain.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id q)
    have hleft :
        (fderiv ℝ W q).comp (fderiv ℝ Θ (W q)) = ContinuousLinearMap.id ℝ ℂ := by
      let L := fderiv ℝ Θ (W q)
      let M := fderiv ℝ W q
      have hsurj : Surjective L := by
        intro y
        exact ⟨M y, DFunLike.congr_fun hcomp y⟩
      have hinj : Injective L := LinearMap.injective_iff_surjective.mpr hsurj
      ext x : 1
      apply hinj
      exact DFunLike.congr_fun hcomp (L x)
    exact inverse_coefficient_bound hδ (hder _ hqU) hleft
  refine ⟨hb, ?_⟩
  intro q hq hqa
  have he : (fun w => W (w + a)) =ᶠ[𝓝 q] F ∘ W := by
    filter_upwards [hD.mem_nhds hq] with w hw
    obtain ⟨hFW, hΘFW⟩ := hEq w hw
    change W (w + a) = F (W w)
    rw [← hΘFW, hΘW hFW]
  exact coefficient_eq_of_postcomp (hWdiff q (hDV hq)) (hWdiff _ hqa)
    (hF q hq) (hb _ hqa).1 he

open DiskSpec (disk)
open LimitSpec (chartInverse)
open RtAverageSpec
open private returnMap_holomorphic returnMap_semiconj from MathGenome.Internal.RationalMapsRigidity.YeChenII.Returns.RtAverage

private theorem inverse_small_and_local_periods {d : ℕ} {f : RatdefsSpec.Rat d}
    {r Y p u A B} {D : Fin 2 → Set ℂ} {n : ℕ} {R : ℝ} {Θ : ℂ → ℂ} {δ : ℝ}
    (hY : DiskSpec.PlaneSphereUnivalentOn (disk 0 (r n)) (Y n))
    (hR : 4 < R)
    (hδ : δ < 1 / 2)
    (hsmooth : ContDiffOn ℝ ∞ Θ (disk 0 R)) (hinj : InjOn Θ (disk 0 R))
    (hop : IsOpen (Θ '' disk 0 R))
    (hinv : ContDiffOn ℝ ∞ (chartInverse (disk 0 R) Θ) (Θ '' disk 0 R))
    (hcover : disk 0 (R / 2) ⊆ Θ '' disk 0 R)
    (hclose : ∀ z ∈ Metric.closedBall 0 R, ‖Θ z - z‖ < 1)
    (hder : ∀ z ∈ Metric.closedBall 0 R, ‖fderiv ℝ Θ z - ContinuousLinearMap.id ℝ ℂ‖ ≤ δ)
    (hstep : ∀ i : Fin 2, D i ⊆ returnDomain f r Y p u n i)
    (heq : ∀ i : Fin 2, ∀ z ∈ Metric.closedBall 0 (R / 2),
      z ∈ D i ∧ returnMap f r Y p u n i z ∈ disk 0 R ∧
      Θ (returnMap f r Y p u n i z) = Θ z + latticeVector A B (basisStep i)) :
    let W := chartInverse (disk 0 R) Θ
    (∀ q ∈ disk 0 (R / 2), complexLinearPart (fderiv ℝ W q) ≠ 0 ∧
      ‖smoothCoefficient W q‖ ≤ δ / (1 - δ)) ∧
    (∀ q ∈ disk 0 (R / 4), q + A ∈ disk 0 (R / 4) →
      smoothCoefficient W (q + A) = smoothCoefficient W q) ∧
    (∀ q ∈ disk 0 (R / 4), q + B ∈ disk 0 (R / 4) →
      smoothCoefficient W (q + B) = smoothCoefficient W q) := by
  dsimp only
  let U := disk 0 R
  let V := Θ '' U
  let W := chartInverse U Θ
  have hWV : MapsTo W V U := (surjOn_image Θ U).mapsTo_invFunOn
  have hΘW : LeftInvOn W Θ U := hinj.leftInvOn_invFunOn
  have hWΘ : EqOn (Θ ∘ W) id V := (surjOn_image Θ U).rightInvOn_invFunOn
  have hsub : disk 0 (R / 4) ⊆ V := fun q hq => hcover
    (Metric.ball_subset_ball (by linarith : R / 4 ≤ R / 2) hq)
  have hpre (q : ℂ) (hq : q ∈ disk 0 (R / 4)) :
      W q ∈ Metric.closedBall 0 (R / 2) := by
    have hwU := hWV (hsub hq)
    have h := hclose (W q) (Metric.ball_subset_closedBall hwU)
    have hqW : Θ (W q) = q := hWΘ (hsub hq)
    have hnorm : ‖W q - q‖ < 1 := by
      rw [norm_sub_rev]
      rwa [hqW] at h
    rw [Metric.mem_closedBall, dist_zero_right]
    have hq' := Metric.mem_ball.mp hq
    rw [dist_zero_right] at hq'
    have htri := norm_add_le (W q - q) q
    rw [sub_add_cancel] at htri
    linarith
  have haux (i : Fin 2) :=
    inverse_coefficient_period (U := U) (V := V) (D := disk 0 (R / 4))
      (W := W) (F := returnMap f r Y p u n i) (a := latticeVector A B (basisStep i))
      Metric.isOpen_ball hop Metric.isOpen_ball hsmooth hinv hWV hWΘ hΘW hsub
      (fun q hq => (returnMap_holomorphic f r Y p u n i hY).2 _
        (hstep i (heq i _ (hpre q hq)).1))
      (fun q hq => by
        obtain ⟨_, hmem, hval⟩ := heq i (W q) (hpre q hq)
        exact ⟨hmem, hval.trans (congrArg (fun x => x + _) (hWΘ (hsub hq)))⟩)
      hδ (fun z hz => hder z (Metric.ball_subset_closedBall hz))
  have hA : latticeVector A B (basisStep 0) = A := by simp [latticeVector, basisStep]
  have hB : latticeVector A B (basisStep 1) = B := by
    simp [latticeVector, basisStep, show (1 : Fin 2) ≠ 0 by decide]
  refine ⟨fun q hq => (haux 0).1 q (hcover hq), ?_, ?_⟩
  · intro q hq hqa
    simpa only [hA] using (haux 0).2 q hq (hsub (hA.symm ▸ hqa))
  · intro q hq hqb
    simpa only [hB] using (haux 1).2 q hq (hsub (hB.symm ▸ hqb))

/-- Extend a small local coefficient by reducing to the fixed parallelogram.
Clipping gives a common bound also at early indices where the local estimates
have not yet taken effect. -/
private theorem periodize_along_filter {l : Filter ℕ} {A B : ℂ}
    (h : TranslationDirectionsIndependent A B) {R : ℕ → ℝ} {β : ℕ → ℂ → ℂ}
    (hR : Tendsto R l atTop) (hm : ∀ n, Measurable (β n))
    (hsmall : ∀ ε > 0, ∀ᶠ n in l, ∀ z ∈ disk 0 (R n), ‖β n z‖ < ε)
    (hper : ∀ᶠ n in l,
      (∀ z ∈ disk 0 (R n), z + A ∈ disk 0 (R n) → β n (z + A) = β n z) ∧
      (∀ z ∈ disk 0 (R n), z + B ∈ disk 0 (R n) → β n (z + B) = β n z)) :
    ∃ (M : ℝ) (γ : ℕ → ℂ → ℂ),
      1 ≤ M ∧ (∀ n, Measurable (γ n)) ∧ (∀ n z, ‖γ n z‖ ≤ (1 / 2 : ℝ)) ∧
      (∀ n z, γ n (z + A) = γ n z ∧ γ n (z + B) = γ n z) ∧
      (∀ ε > 0, ∀ᶠ n in l, ∀ z, ‖γ n z‖ < ε) ∧
      ∀ᶠ n in l, ∀ z, M * ‖z‖ + (‖A‖ + ‖B‖) < R n → γ n z = β n z := by
  classical
  obtain ⟨M, hM, hagree⟩ := periodicExtension_agrees h
  let g := fun n z => β n (reduceLattice h z)
  let γ := fun n z => if ‖g n z‖ ≤ (1 / 2 : ℝ) then g n z else 0
  have hlarge : ∀ᶠ n in l, ‖A‖ + ‖B‖ < R n := hR.eventually_gt_atTop _
  have hred (n : ℕ) (hn : ‖A‖ + ‖B‖ < R n) (z : ℂ) :
      reduceLattice h z ∈ disk 0 (R n) := by
    change dist (reduceLattice h z) 0 < R n
    rw [dist_zero_right]
    exact (norm_reduceLattice h z).trans_lt hn
  refine ⟨M, γ, hM, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hg : Measurable (g n) := (hm n).comp (measurable_reduceLattice h)
    exact hg.ite (measurableSet_le hg.norm measurable_const) measurable_const
  · intro n z
    by_cases hc : ‖g n z‖ ≤ (1 / 2 : ℝ)
    · dsimp only [γ]
      rw [ite_eq_left hc]
      exact hc
    · dsimp only [γ]
      rw [ite_eq_right hc, norm_zero]
      norm_num
  · intro n z
    have hp := reduceLattice_periods h z
    simp only [γ, g, hp.1, hp.2, and_self]
  · intro ε hε
    filter_upwards [hlarge, hsmall ε hε] with n hn hsn z
    have hb := hsn _ (hred n hn z)
    by_cases hc : ‖g n z‖ ≤ (1 / 2 : ℝ)
    · dsimp only [γ]
      rw [ite_eq_left hc]
      exact hb
    · dsimp only [γ]
      rw [ite_eq_right hc, norm_zero]
      exact hε
  · filter_upwards [hlarge, hsmall (1 / 2) (by norm_num), hper] with n hn hs hp z hz
    have hs' : ‖g n z‖ ≤ (1 / 2 : ℝ) := (hs _ (hred n hn z)).le
    simpa only [γ, ite_eq_left hs', g] using hagree (R n) (β n) hp.1 hp.2 z hz

open D12Complex (SphereCoordinate sphereCoordinate)
open GermSpec (Holomorphic Model chart coordinateMap ComponentwiseNonconstant)
open CoefficientSpec (sphereCoefficientIn planeBeltramiPull planeSphereBeltramiPull)
open QcSpec (SpherePlaneWeakBeltrami PlaneWeakBeltrami sourceCoordinateDomain)
open TransitionSpec (restrictCoefficient)
open private coefficient_in_chart_congr weak_eq_congr_coefficient
  conformal_weak_precomp pull_inverse_coordinate inverse_coordinate_holomorphic
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform
open private smooth_hasW12Derivatives from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Smooth
open private chart_open_preimage chart_inverse_open_preimage holomorphic_id
  coordinate_holomorphic chart_continuous holomorphic_restrict from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem finite_image_description (D : Set ℂ) :
    sphereFinite '' D = (chart (M := .sphere) .finite).source ∩ finiteChart ⁻¹' D := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨OnePoint.coe_ne_infty z, hz⟩
  · intro hx
    exact ⟨finiteChart x, hx.2, finiteChart.left_inv hx.1⟩

private theorem planeWeak_of_smoothCoefficient {D : Set ℂ} {W γ : ℂ → ℂ}
    (hD : IsOpen D) (hW : ContDiffOn ℝ ∞ W D)
    (hden : ∀ z ∈ D, complexLinearPart (fderiv ℝ W z) ≠ 0)
    (hγ : EqOn γ (smoothCoefficient W) D) :
    PlaneWeakBeltrami D γ W := by
  refine ⟨QcSpec.planePartial 1 W, QcSpec.planePartial Complex.I W,
    smooth_hasW12Derivatives hD hW, ?_⟩
  filter_upwards [ae_restrict_mem hD.measurableSet (μ := planeArea)] with z hz
  change complexAntilinearPart (fderiv ℝ W z) =
    γ z * complexLinearPart (fderiv ℝ W z)
  rw [hγ hz]
  exact (div_mul_cancel₀ _ (hden z hz)).symm

private theorem weak_spherePlane_of_smoothCoefficient {D : Set ℂ} {W γ : ℂ → ℂ}
    (hD : IsOpen D) (hW : ContDiffOn ℝ ∞ W D)
    (hden : ∀ z ∈ D, complexLinearPart (fderiv ℝ W z) ≠ 0)
    (hγ : EqOn γ (smoothCoefficient W) D) (hm : Measurable γ) :
    let U := sphereFinite '' D
    ContinuousOn (W ∘ finiteChart) U ∧
    SpherePlaneWeakBeltrami U (restrictCoefficient (liftedCoefficient γ hm) U)
      (W ∘ finiteChart) := by
  let U := sphereFinite '' D
  have hU : IsOpen U := by
    change IsOpen (sphereFinite '' D)
    rw [finite_image_description]
    exact chart_open_preimage (M := .sphere) .finite hD
  have hUD : MapsTo finiteChart U D := by
    rintro _ ⟨z, hz, rfl⟩
    exact hz
  have hUf : U ⊆ (chart (M := .sphere) .finite).source := by
    change sphereFinite '' D ⊆ _
    rw [finite_image_description]
    exact inter_subset_left
  refine ⟨hW.continuousOn.comp (fun x hx => (chart_continuous (M := .sphere) .finite (hUf hx)).continuousWithinAt)
    hUD, hU, ?_⟩
  intro c
  let V := sourceCoordinateDomain U c
  let T := finiteChart ∘ (sphereCoordinate c).symm
  have hV : IsOpen V := chart_inverse_open_preimage (M := .sphere) c hU
  have hmT : MapsTo T V D := fun _ hz => hUD hz.2
  have hnonpole (z : ℂ) (hz : z ∈ V) : (sphereCoordinate c).symm z ≠ sphereInfty :=
    hUf hz.2
  have hiT : InjOn T V := by
    intro z hz w hw he
    apply (sphereCoordinate c).symm.injOn hz.1 hw.1
    apply finiteChart.injOn (hnonpole z hz) (hnonpole w hw)
    exact he
  have htT : Holomorphic (M := .plane) (N := .plane) V T := by
    refine ⟨hV, fun z hz => ?_⟩
    have ht := coordinate_holomorphic (holomorphic_id (M := .sphere)) c .finite
    exact ht.2 z ⟨hz.1, mem_univ _, hnonpole z hz⟩
  have hw := conformal_weak_precomp htT hiT hmT
    (planeWeak_of_smoothCoefficient hD hW hden hγ)
  let γS : S → ℂ := fun x => OnePoint.elim x 0 γ
  have hAe : (⇑(restrictCoefficient (liftedCoefficient γ hm) U) : S → ℂ)
      =ᵐ[sphericalArea.restrict U] γS :=
    (AEEqFun.coeFn_mk _ _).trans
      ((liftedCoefficient_ae γ hm).filter_mono (ae_restrict_le (μ := sphericalArea) (s := U)))
  have hchart := coefficient_in_chart_congr hU hAe c hV (Subset.rfl : V ⊆ V)
  have he : EqOn (planeBeltramiPull T γ) (sphereCoefficientIn c γS) V := by
    intro z hz
    change CoefficientSpec.planeBeltramiPull T γ z = CoefficientSpec.sphereCoefficientIn c γS z
    rw [← pull_inverse_coordinate]
    have hh : sphereFinite (T z) = (sphereCoordinate c).symm z :=
      finiteChart.left_inv (hnonpole z hz)
    unfold CoefficientSpec.planeBeltramiPull CoefficientSpec.planeSphereBeltramiPull
      CoefficientSpec.planeSphereBeltramiFactor
    rw [ite_eq_right (hnonpole z hz)]
    have hzval : γS ((sphereCoordinate c).symm z) = γ (T z) := congrArg γS hh.symm
    rw [hzval]
    simp [T, CoefficientSpec.beltramiPullValue]
  exact weak_eq_congr_coefficient hw
    ((he.eventuallyEq_of_mem (ae_restrict_mem hV.measurableSet)).trans hchart.symm)

private def finiteMap (H : S ≃ₜ S) (z : ℂ) : ℂ :=
  finiteChart (H (sphereFinite z))

private theorem finiteMap_value {H : S ≃ₜ S} (h : H sphereInfty = sphereInfty) (z : ℂ) :
    sphereFinite (finiteMap H z) = H (sphereFinite z) :=
  finiteChart.left_inv (fun he => OnePoint.coe_ne_infty z (H.injective (he.trans h.symm)))

private theorem finiteMap_inverse {H : S ≃ₜ S} (h : H sphereInfty = sphereInfty) :
    LeftInverse (finiteMap H.symm) (finiteMap H) ∧
      RightInverse (finiteMap H.symm) (finiteMap H) := by
  have hs : H.symm sphereInfty = sphereInfty := H.symm_apply_eq.mpr h.symm
  constructor
  · intro z
    change finiteChart (H.symm (sphereFinite (finiteMap H z))) = z
    rw [finiteMap_value h, Homeomorph.symm_apply_apply]
    rfl
  · intro z
    change finiteChart (H (sphereFinite (finiteMap H.symm z))) = z
    rw [finiteMap_value hs, Homeomorph.apply_symm_apply]
    rfl

private theorem finiteMap_tendsto_id {l : Filter ℕ} {H : ℕ → S ≃ₜ S}
    (h : ∀ ε > 0, ∀ᶠ n in l, ∀ z, sphericalDist (H n z) z < ε) :
    ∀ (K : Set ℂ), IsCompact K → ∀ ε > 0,
      ∀ᶠ n in l, ∀ z ∈ K, dist (finiteMap (H n) z) z < ε := by
  intro K hK ε hε
  obtain ⟨m, hTop, hDist, _⟩ := YeChenII.sphericalMetric
  let : MetricSpace S := m
  have hkc : @IsCompact S m.toUniformSpace.toTopologicalSpace (sphereFinite '' K) := by
    rw [hTop]
    exact hK.image D12Complex.continuous_sphereFinite
  have hct (x : S) (hx : x ∈ sphereFinite '' K) :
      @ContinuousAt S ℂ m.toUniformSpace.toTopologicalSpace _ finiteChart x := by
    rw [hTop]
    obtain ⟨z, _, rfl⟩ := hx
    exact chart_continuous (M := .sphere) .finite (OnePoint.coe_ne_infty z)
  have hu := hkc.uniformContinuousAt_of_continuousAt (⇑finiteChart) hct
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδu⟩ := Metric.mem_uniformity_dist.mp hu
  filter_upwards [h δ hδ] with n hn z hz
  have hds : dist (sphereFinite z) (H n (sphereFinite z)) < δ := by
    rw [dist_comm, hDist]
    exact hn _
  rw [dist_comm]
  exact hδu hds (mem_image_of_mem sphereFinite hz)

private theorem conjugate_transition {W γ : ℂ → ℂ} {D : Set ℂ} {H : S ≃ₜ S}
    (hD : IsOpen D) (hW : ContDiffOn ℝ ∞ W D)
    (hden : ∀ z ∈ D, complexLinearPart (fderiv ℝ W z) ≠ 0)
    (hγ : EqOn γ (smoothCoefficient W) D) (hm : Measurable γ)
    (hbound : ∀ z, ‖γ z‖ ≤ (1 / 2 : ℝ))
    (hH : NormalizedBeltramiSolution straighteningTriple straighteningTriple
      (liftedCoefficient γ hm) H) :
    Holomorphic (M := .plane) (N := .plane) ((finiteMap H.symm) ⁻¹' D)
      (W ∘ finiteMap H.symm) := by
  let U := sphereFinite '' D
  obtain ⟨hc, hw⟩ := weak_spherePlane_of_smoothCoefficient hD hW hden hγ hm
  have ht := YeChenII.normalized_beltrami_plane_transition (1 / 2)
    straighteningTriple straighteningTriple (liftedCoefficient γ hm) H
    (by norm_num) (lifted_coefficient_bound hm (by norm_num) hbound)
    hH U (W ∘ finiteChart) hc hw
  have hL := Germs.holomorphic_comp (M := .plane) (N := .sphere) (P := .plane)
    (U := sphereFinite ⁻¹' (H '' U)) (V := H '' U)
    (f := sphereFinite) (g := (W ∘ finiteChart) ∘ H.symm)
  have hu : IsOpen (sphereFinite ⁻¹' (H '' U)) :=
    D12Complex.continuous_sphereFinite.isOpen_preimage _ (H.isOpenMap _ hw.1)
  have hf := (holomorphic_restrict (M := .plane) (N := .sphere)
    (f := sphereFinite) (U := univ)
    (show Holomorphic (M := .plane) (N := .sphere) univ (sphereCoordinate .finite).symm
      from inverse_coordinate_holomorphic .finite) hu (subset_univ _))
  have hh := hL hf ht (fun _ hx => hx)
  have hd : sphereFinite ⁻¹' (H '' U) = (finiteMap H.symm) ⁻¹' D := by
    have hfix : H sphereInfty = sphereInfty := hH.1.2.2 2
    have hs : H.symm sphereInfty = sphereInfty := H.symm_apply_eq.mpr hfix.symm
    ext z
    constructor
    · rintro ⟨x, ⟨w, hw, rfl⟩, he⟩
      change finiteMap H.symm z ∈ D
      have hhz : finiteMap H w = z := congrArg (⇑finiteChart) he
      rw [← hhz, (finiteMap_inverse hfix).1]
      exact hw
    · intro hz
      refine ⟨sphereFinite (finiteMap H.symm z), ⟨_, hz, rfl⟩, ?_⟩
      rw [finiteMap_value hs, Homeomorph.apply_symm_apply]
  rw [← hd]
  exact hh

open CoefficientSpec (CoefficientTendstoLocallyL1)
open LimitSpec (TendstoLocallyUniformlyOn)
open BaseTransportSpec (ModelCoefficientTendstoLocallyL1)
open CoefficientLawsSpec (coefficientPull)
open private pull_aestronglyMeasurable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.BaseTransport
open private nonconstant_plane_source_of_inj from MathGenome.Internal.RationalMapsRigidity.YeChenII.WeakAnalysis.Deform

private theorem locallyL1_congr {l : Filter ℕ} {U : ℕ → Set ℂ}
    {v w : ℕ → ℂ → ℂ} {ν ν₂ : ℂ → ℂ}
    (h : CoefficientTendstoLocallyL1 l U v univ ν)
    (hν : ν =ᵐ[planeArea] ν₂)
    (hv : ∀ K : Set ℂ, IsCompact K → ∀ᶠ n in l, v n =ᵐ[planeArea.restrict K] w n) :
    CoefficientTendstoLocallyL1 l U w univ ν₂ := by
  refine ⟨h.1, fun K hK _ => ?_⟩
  obtain ⟨hνi, hvi, hlim⟩ := h.2 K hK (subset_univ _)
  have hνK := hν.filter_mono (ae_restrict_le (μ := planeArea) (s := K))
  refine ⟨hνi.congr_fun_ae hνK, ?_, hlim.congr' ?_⟩
  · filter_upwards [hvi, hv K hK] with n hni hn
    exact hni.congr_fun_ae hn
  · filter_upwards [hv K hK] with n hn
    apply integral_congr_ae
    filter_upwards [hn, hνK] with x hx hxν
    rw [hx, hxν]

private theorem transport_reparametrization {l : Filter ℕ} [l.NeBot]
    {Y : ℕ → ℂ → S} {C : ℕ → ℂ → ℂ} {r s : ℕ → ℝ}
    {μ : SphereCoefficient univ} {ν : ℂ} {J : ℝ}
    (hJ : 0 ≤ J) (hμ : ∀ᵐ x ∂sphericalArea.restrict univ, ‖μ x‖ ≤ J)
    (hY : ∀ n, DiskSpec.PlaneSphereUnivalentOn (disk 0 (r n)) (Y n))
    (hC : ∀ n, DiskSpec.UnivalentOn (disk 0 (s n)) (C n))
    (hmap : ∀ n, MapsTo (C n) (disk 0 (s n)) (disk 0 (r n)))
    (hClim : TendstoLocallyUniformlyOn l dist (fun n => disk 0 (s n)) C univ id)
    (hlim : CoefficientTendstoLocallyL1 l (fun n => disk 0 (r n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n) μ) univ (fun _ => ν)) :
    CoefficientTendstoLocallyL1 l (fun n => disk 0 (s n))
      (fun n => CoefficientSpec.planeSphereBeltramiPull (Y n ∘ C n) μ) univ (fun _ => ν) := by
  let U := fun n => disk 0 (r n)
  let V := fun n => disk 0 (s n)
  let v := fun n => CoefficientLawsSpec.coefficientPull (M := .plane) (N := .sphere) (Y n) μ
  have hvEq (n : ℕ) : v n = CoefficientSpec.planeSphereBeltramiPull (Y n) μ :=
    YeChenII.coefficientPull_coordinates.2.1 _ _
  have hn (n : ℕ) := nonconstant_plane_source_of_inj (N := .sphere)
    (Germs.holomorphic_iff (M := .plane) (N := .sphere) _ _ |>.mp (hY n).1).1 (hY n).2
  have hv (n : ℕ) : AEStronglyMeasurable ((U n).indicator (v n)) (planeArea.restrict univ) := by
    rw [Measure.restrict_univ]
    apply (aestronglyMeasurable_indicator_iff Metric.isOpen_ball.measurableSet).2
    exact pull_aestronglyMeasurable (M := .plane) (N := .sphere)
      (hY n).1 (Subset.rfl : U n ⊆ U n) μ.measurable
  let vL (n : ℕ) := AEEqFun.mk ((U n).indicator (v n)) (hv n)
  let νL : CoefficientSpec.PlaneCoefficient univ :=
    AEEqFun.mk (fun _ => ν) aestronglyMeasurable_const
  have hvRep (n : ℕ) : (vL n : ℂ → ℂ) =ᵐ[planeArea] (U n).indicator (v n) :=
    (AEEqFun.coeFn_mk _ _).filter_mono (by rw [Measure.restrict_univ])
  have hνRep : (νL : ℂ → ℂ) =ᵐ[planeArea] fun _ => ν :=
    (AEEqFun.coeFn_mk _ _).filter_mono (by rw [Measure.restrict_univ])
  have hvRep' (n : ℕ) : (vL n : ℂ → ℂ) =ᵐ[planeArea.restrict (U n)] v n := by
    filter_upwards [(hvRep n).filter_mono (ae_restrict_le (μ := planeArea) (s := U n)),
      ae_restrict_mem Metric.isOpen_ball.measurableSet (μ := planeArea)] with x hx hxU
    rwa [indicator_of_mem hxU] at hx
  have hbound (n : ℕ) : ∀ᵐ x ∂planeArea.restrict univ, ‖vL n x‖ ≤ J := by
    have h := (YeChenII.coefficientPull_norm (M := .plane) (N := .sphere) (⇑μ : S → ℂ) (hY n).1 (hn n) isOpen_univ
      (mapsTo_univ _ _)).2 J hμ
    have h' := (ae_restrict_iff' Metric.isOpen_ball.measurableSet).1 h
    apply Filter.Eventually.filter_mono (ae_restrict_le (μ := planeArea) (s := univ))
    filter_upwards [hvRep n, h'] with x hx hxJ
    rw [hx]
    by_cases hxU : x ∈ U n
    · rw [indicator_of_mem hxU]
      exact hxJ hxU
    · rwa [indicator_of_notMem hxU, norm_zero]
  have hvLim : CoefficientTendstoLocallyL1 l U v univ (fun _ => ν) := by
    rw [show v = _ from funext hvEq]
    exact hlim
  have hvLim' : CoefficientTendstoLocallyL1 l (fun _ => univ) (fun n => vL n) univ νL := by
    obtain ⟨_, hh⟩ := locallyL1_congr hvLim hνRep.symm (fun K hK => by
      filter_upwards [hvLim.1 K hK (subset_univ _)] with n hn
      exact ((hvRep' n).symm.filter_mono (ae_mono (Measure.restrict_mono hn le_rfl))))
    exact ⟨fun _ _ h => Filter.Eventually.of_forall (fun _ => h), hh⟩
  have hid : ComponentwiseNonconstant (univ : Set ℂ) id :=
    nonconstant_plane_source_of_inj (N := .plane) isOpen_univ Function.injective_id.injOn
  have hHC : CompactConvergenceSpec.HolomorphicConvergence (M := .plane) (N := .plane)
      l V C univ id :=
    ⟨isOpen_univ, Filter.Eventually.of_forall fun n => (hC n).1, hClim⟩
  have ht := YeChenII.baseTransport (M := .plane) (N := .plane) vL νL hHC hid isOpen_univ (mapsTo_univ _ _)
    ⟨J, hJ, Filter.Eventually.of_forall hbound⟩ hvLim'
  have htid : CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) id νL = νL := by
    rw [YeChenII.coefficientPull_coordinates.1]
    funext x
    simp [CoefficientSpec.planeBeltramiPull, CoefficientSpec.beltramiPullValue]
  change CoefficientTendstoLocallyL1 l (fun i => V i ∩ C i ⁻¹' univ)
    (fun i => CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (C i) (vL i)) univ
    (CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) id νL) at ht
  rw [htid] at ht
  have ht' : CoefficientTendstoLocallyL1 l V
      (fun n => CoefficientLawsSpec.coefficientPull (M := .plane) (N := .plane) (C n) (vL n)) univ νL := by
    simpa only [preimage_univ, inter_univ]
      using ht
  refine locallyL1_congr ht' hνRep (fun K hK => ?_)
  filter_upwards [hClim.1 K hK (subset_univ _)] with n hKV
  have hnon := nonconstant_plane_source_of_inj (N := .plane) Metric.isOpen_ball (hC n).2
  have hh := YeChenII.coefficientPull_ae (M := .plane) (N := .plane) (hC n).1 hnon Metric.isOpen_ball (hmap n) (hvRep' n)
  have hcomp := YeChenII.coefficientPull_comp (M := .plane) (N := .plane) (P := .sphere) (⇑μ : S → ℂ) (hC n).1 hnon (hY n).1 (hmap n)
  have he := hh.trans hcomp.symm
  rw [YeChenII.coefficientPull_coordinates.2.1] at he
  exact he.filter_mono (ae_mono (Measure.restrict_mono hKV le_rfl))

open LatStraightenSpec
open RatdefsSpec (ratIterate)

/-- Simultaneously straighten the two independent limiting returns. -/
theorem _root_.YeChenII.latStraighten : latStraighten_type := by
  classical
  intro d l _ hl hd f μ r Y p u A B ν hh hind
  have hY n := (hh.2.1 n).2.1
  have hr n := (hh.2.1 n).1
  have hfield := hh.2.2.2.2.2
  obtain ⟨D, G, hwords⟩ := YeChenII.translationWords hl hh
  obtain ⟨R, _, _, _, _, _, _, Θ, hR, _, _, _, _, _, _, _, hlocal, hclose⟩ :=
    YeChenII.equivariantAverage hl hind hwords
  let U := fun n => disk 0 (R n)
  let W := fun n => chartInverse (U n) (Θ n)
  have hgood := hlocal.mono (fun n h => h.2.2.2)
  have hloc (δ : ℝ) (hδ : 0 < δ) (hδ' : δ < 1 / 2) : ∀ᶠ n in l,
      (∀ q ∈ disk 0 (R n / 2), complexLinearPart (fderiv ℝ (W n) q) ≠ 0 ∧
        ‖smoothCoefficient (W n) q‖ ≤ δ / (1 - δ)) ∧
      (∀ q ∈ disk 0 (R n / 4), q + A ∈ disk 0 (R n / 4) →
        smoothCoefficient (W n) (q + A) = smoothCoefficient (W n) q) ∧
      (∀ q ∈ disk 0 (R n / 4), q + B ∈ disk 0 (R n / 4) →
        smoothCoefficient (W n) (q + B) = smoothCoefficient (W n) q) := by
    filter_upwards [hgood, hR.eventually_gt_atTop 4, hclose 1 (by norm_num),
      hclose δ hδ, hwords.1] with n hg hn hc hc' hw
    exact inverse_small_and_local_periods (hY n) hn hδ' hg.1 hg.2.1 hg.2.2.1
      hg.2.2.2.1 hg.2.2.2.2.1 (fun z hz => (hc z hz).1)
      (fun z hz => (hc' z hz).2.le) (fun i => (hw i).1) hg.2.2.2.2.2
  have hsmall : ∀ ε > 0, ∀ᶠ n in l, ∀ q ∈ disk 0 (R n / 4),
      ‖smoothCoefficient (W n) q‖ < ε := by
    intro ε hε
    let δ := min (1 / 4 : ℝ) (ε / 4)
    have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ' : δ < 1 / 2 := (min_le_left ..).trans_lt (by norm_num)
    have hb : δ / (1 - δ) < ε := by
      rw [div_lt_iff₀ (by linarith)]
      have hq : δ ≤ ε / 4 := min_le_right ..
      have hp := mul_pos hε (show 0 < 1 / 2 - δ by linarith)
      nlinarith
    filter_upwards [hloc δ hδ hδ', hR.eventually_gt_atTop 4] with n hn hRn q hq
    exact (hn.1 q (Metric.ball_subset_ball (by linarith : R n / 4 ≤ R n / 2) hq)).2.trans_lt hb
  have hper := (hloc (1 / 4) (by norm_num) (by norm_num)).mono (fun _ h => h.2)
  have hR4 : Tendsto (fun n => R n / 4) l atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [hR.eventually_ge_atTop (4 * t)] with n hn
    linarith
  obtain ⟨M, γ, hM, hm, hbound, hperiod, hs, hagree⟩ :=
    periodize_along_filter hind hR4 (fun n => measurable_smoothCoefficient (W n)) hsmall hper
  have hA : A ≠ 0 := by simpa only [translationBasis_zero] using (translationBasis hind).ne_zero 0
  have hB : B ≠ 0 := by simpa only [translationBasis_one] using (translationBasis hind).ne_zero 1
  obtain ⟨H, hH, htrans, hHlim⟩ := integrate_periodic hA hB γ hm hbound hs hperiod
  let a := fun n => finiteMap (H n) A
  let b := fun n => finiteMap (H n) B
  let Q := fun n => finiteMap (H n).symm
  let E := fun n => disk 0 ((R n / 4 - (‖A‖ + ‖B‖)) / (M + 1))
  have hlimF := finiteMap_tendsto_id (fun ε hε => (hHlim ε hε).mono
    (fun n h x => (h x).1))
  have hlimQ := finiteMap_tendsto_id (fun ε hε => (hHlim ε hε).mono
    (fun n h x => (h x).2))
  have halim : Tendsto a l (𝓝 A) := Metric.tendsto_nhds.mpr fun ε hε =>
    (hlimF {A} isCompact_singleton ε hε).mono (fun n hn => hn A (by simp))
  have hblim : Tendsto b l (𝓝 B) := Metric.tendsto_nhds.mpr fun ε hε =>
    (hlimF {B} isCompact_singleton ε hε).mono (fun n hn => hn B (by simp))
  have hfix (n : ℕ) : H n sphereInfty = sphereInfty := (hH n).1.2.2 2
  have hQinj (n : ℕ) : Injective (Q n) := (finiteMap_inverse (hfix n)).2.injective
  have hQper (n : ℕ) (z : ℂ) : Q n (z + a n) = Q n z + A ∧ Q n (z + b n) = Q n z + B := by
    obtain ⟨hl', hr'⟩ := finiteMap_inverse (hfix n)
    have ha' := (htrans n (Q n z)).1
    have hb' := (htrans n (Q n z)).2
    change finiteMap (H n) (Q n z + A) = finiteMap (H n) (Q n z) + a n at ha'
    change finiteMap (H n) (Q n z + B) = finiteMap (H n) (Q n z) + b n at hb'
    rw [hr' z] at ha' hb'
    exact ⟨(congrArg (Q n) ha').symm.trans (hl' _),
      (congrArg (Q n) hb').symm.trans (hl' _)⟩
  have hE (n : ℕ) {z : ℂ} (hz : z ∈ E n) :
      M * ‖z‖ + (‖A‖ + ‖B‖) < R n / 4 := by
    change dist z 0 < _ at hz
    rw [dist_zero_right, lt_div_iff₀ (by linarith : 0 < M + 1)] at hz
    nlinarith [norm_nonneg z]
  have hE4 (n : ℕ) : E n ⊆ disk 0 (R n / 4) := by
    intro z hz
    have hz' := hE n hz
    change dist z 0 < _
    rw [dist_zero_right]
    have hp := mul_le_mul_of_nonneg_right hM (norm_nonneg z)
    rw [one_mul] at hp
    linarith [norm_nonneg A, norm_nonneg B]
  have hHC : ∀ᶠ n in l, Holomorphic (M := .plane) (N := .plane)
      ((Q n) ⁻¹' E n) (W n ∘ Q n) := by
    filter_upwards [hagree, hgood, hR.eventually_gt_atTop 4,
      hloc (1 / 4) (by norm_num) (by norm_num)] with n ha hg hn hl'
    have hsub : E n ⊆ disk 0 (R n / 2) := (hE4 n).trans
      (Metric.ball_subset_ball (by linarith))
    exact conjugate_transition Metric.isOpen_ball (hg.2.2.2.1.mono (hsub.trans hg.2.2.2.2.1))
      (fun z hz => (hl'.1 z (hsub hz)).1) (fun _ hz => ha _ (hE n hz)) (hm n) (hbound n) (hH n)
  let P := fun (k n : ℕ) =>
    MapsTo (Q n) (disk 0 ((k : ℝ) + 1)) (E n) ∧
    (∀ z ∈ disk 0 ((k : ℝ) + 1), dist (Q n z) z < 1) ∧
    Metric.closedBall 0 ((k : ℝ) + 3) ⊆ disk 0 (r n)
  obtain ⟨k, hk, hP⟩ := RtAverage.exists_test_depth hl (P := P) (by
    intro j
    filter_upwards [hlimQ (Metric.closedBall 0 ((j : ℝ) + 1)) (isCompact_closedBall ..) 1
      (by norm_num), hR4.eventually_gt_atTop (((j : ℝ) + 2) * (M + 1) + (‖A‖ + ‖B‖)),
      hfield.1 (Metric.closedBall 0 ((j : ℝ) + 3)) (isCompact_closedBall ..) (subset_univ _)]
      with n hq hRlarge hrlarge
    refine ⟨?_, fun z hz => hq z (Metric.ball_subset_closedBall hz), hrlarge⟩
    intro z hz
    have hdist := hq z (Metric.ball_subset_closedBall hz)
    have hzn : ‖z‖ < (j : ℝ) + 1 := by
      change dist z 0 < _ at hz
      simpa only [dist_zero_right] using hz
    have hqz : ‖Q n z‖ < (j : ℝ) + 2 := by
      rw [dist_eq_norm] at hdist
      have htri := norm_add_le (Q n z - z) z
      rw [sub_add_cancel] at htri
      linarith
    change dist (Q n z) 0 < _
    rw [dist_zero_right, lt_div_iff₀ (by linarith : 0 < M + 1)]
    exact (mul_lt_mul_of_pos_right hqz (by linarith)).trans (by linarith))
  let t := fun n => (k n : ℝ) + 1
  let C₀ := fun n => W n ∘ Q n
  have ht : Tendsto t l atTop := by
    apply tendsto_atTop.mpr
    intro x
    obtain ⟨j, hj⟩ := exists_nat_ge x
    filter_upwards [hk.eventually_ge_atTop j] with n hn
    have : (j : ℝ) ≤ (k n : ℝ) := by exact_mod_cast hn
    dsimp [t]
    linarith
  have hWleft (n : ℕ) : MapsTo (W n) (Θ n '' U n) (U n) :=
    (surjOn_image (Θ n) (U n)).mapsTo_invFunOn
  have hWright (n : ℕ) : RightInvOn (W n) (Θ n) (Θ n '' U n) :=
    (surjOn_image (Θ n) (U n)).rightInvOn_invFunOn
  have hWnear : ∀ ε > 0, ∀ᶠ n in l, ∀ x ∈ Θ n '' U n, ‖W n x - x‖ < ε := by
    intro ε hε
    filter_upwards [hclose ε hε] with n hn x hx
    have hp := hn (W n x) (Metric.ball_subset_closedBall (hWleft n hx))
    rw [hWright n hx, norm_sub_rev] at hp
    exact hp.1
  have hinto (n : ℕ) (hR' : 0 < R n) :
      E n ⊆ disk 0 (R n / 2) := (hE4 n).trans (Metric.ball_subset_ball (by linarith))
  have hvalid : ∀ᶠ n in l, DiskSpec.UnivalentOn (disk 0 (t n)) (C₀ n) ∧
      MapsTo (C₀ n) (disk 0 (t n)) (disk 0 (r n)) := by
    filter_upwards [hP, hgood, hHC, hWnear 1 (by norm_num), hR.eventually_gt_atTop 4]
      with n hp hg hc hw hR'
    have hsub : MapsTo (Q n) (disk 0 (t n)) (Θ n '' U n) :=
      fun z hz => hg.2.2.2.2.1 (hinto n (by linarith) (hp.1 hz))
    refine ⟨⟨holomorphic_restrict hc Metric.isOpen_ball hp.1, ?_⟩, ?_⟩
    · intro x hx y hy he
      exact hQinj n ((hWright n (hsub hx)).symm.trans
        ((congrArg (Θ n) he).trans (hWright n (hsub hy))))
    · intro z hz
      apply hp.2.2
      change dist (W n (Q n z)) 0 ≤ _
      rw [dist_zero_right]
      have hz' : ‖z‖ < (k n : ℝ) + 1 := by
        change dist z 0 < (k n : ℝ) + 1 at hz
        simpa only [dist_zero_right] using hz
      have hqz := hp.2.1 z hz
      rw [dist_eq_norm] at hqz
      have ht' := norm_add_le (W n (Q n z) - Q n z) (Q n z - z)
      rw [sub_add_sub_cancel] at ht'
      have hz'' := norm_add_le (W n (Q n z) - z) z
      rw [sub_add_cancel] at hz''
      linarith [hw (Q n z) (hsub hz)]
  let good := fun n => DiskSpec.UnivalentOn (disk 0 (t n)) (C₀ n) ∧
    MapsTo (C₀ n) (disk 0 (t n)) (disk 0 (r n))
  let s := fun n => if good n then t n else min 1 (r n)
  let C := fun n => if good n then C₀ n else id
  have hCgood (n : ℕ) : 0 < s n ∧ DiskSpec.UnivalentOn (disk 0 (s n)) (C n) ∧
      MapsTo (C n) (disk 0 (s n)) (disk 0 (r n)) := by
    by_cases hg : good n
    · simpa only [s, C, ite_eq_left hg] using And.intro (show 0 < t n by dsimp [t]; positivity) hg
    · simp only [s, C, ite_eq_right hg]
      exact ⟨lt_min zero_lt_one (hr n),
        ⟨⟨Metric.isOpen_ball, fun _ _ => differentiableAt_id⟩, Function.injective_id.injOn⟩,
        fun _ hz => Metric.ball_subset_ball (min_le_right ..) hz⟩
  have hcol (K : Set ℂ) (hK : IsCompact K) : ∀ᶠ n in l, K ⊆ disk 0 (s n) := by
    obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hvalid, ht.eventually_gt_atTop T] with n hn hn'
    rw [show s n = t n from ite_eq_left (show good n from hn)]
    exact hT.trans (Metric.closedBall_subset_ball hn')
  have hClim : TendstoLocallyUniformlyOn l dist (fun n => disk 0 (s n)) C univ id := by
    refine ⟨fun K hK _ => hcol K hK, ?_⟩
    intro K hK _ ε hε
    filter_upwards [hP, hvalid, hgood, hR.eventually_gt_atTop 4, hcol K hK,
      hWnear (ε / 2) (by positivity), hlimQ K hK (ε / 2) (by positivity)]
      with n hp hval hg hRn hKsub hw hQ z hz
    have hz' : z ∈ disk 0 (t n) :=
      (show s n = t n from ite_eq_left (show good n from hval)) ▸ hKsub hz
    have hmem := hg.2.2.2.2.1 (hinto n (by linarith) (hp.1 hz'))
    have hd' := hQ z hz
    rw [dist_eq_norm] at hd'
    rw [show C n = C₀ n by exact ite_eq_left hval]
    rw [dist_eq_norm]
    change ‖W n (Q n z) - z‖ < ε
    have hb := norm_add_le (W n (Q n z) - Q n z) (Q n z - z)
    rw [sub_add_sub_cancel] at hb
    linarith [hw _ hmem]
  refine ⟨s, C, a, b, hCgood, hClim, halim, hblim, ?_, ?_⟩
  · intro K hK
    obtain ⟨T, hT⟩ := hK.isBounded.subset_closedBall 0
    filter_upwards [hP, hvalid, hgood, hwords.1, hR.eventually_gt_atTop 4,
      hWnear 1 (by norm_num), ht.eventually_gt_atTop (T + ‖A‖ + ‖B‖ + 2),
      (Metric.tendsto_nhds.mp halim) 1 (by norm_num), (Metric.tendsto_nhds.mp hblim) 1 (by norm_num)]
      with n hp hv hg hstep hRn hw htn ha hb z hz
    have hzN : ‖z‖ ≤ T := by simpa [Metric.mem_closedBall] using hT hz
    have haN : ‖a n‖ < ‖A‖ + 1 := by
      rw [dist_eq_norm] at ha
      have ht' := norm_add_le (a n - A) A
      rw [sub_add_cancel] at ht'
      linarith
    have hbN : ‖b n‖ < ‖B‖ + 1 := by
      rw [dist_eq_norm] at hb
      have ht' := norm_add_le (b n - B) B
      rw [sub_add_cancel] at ht'
      linarith
    have hzD : z ∈ disk 0 (t n) := by
      change dist z 0 < _
      rw [dist_zero_right]
      linarith [norm_nonneg A, norm_nonneg B]
    have hza : z + a n ∈ disk 0 (t n) := by
      change dist (z + a n) 0 < _
      rw [dist_zero_right]
      linarith [norm_add_le z (a n), norm_nonneg B]
    have hzb : z + b n ∈ disk 0 (t n) := by
      change dist (z + b n) 0 < _
      rw [dist_zero_right]
      linarith [norm_add_le z (b n), norm_nonneg A]
    have hqE := hp.1 hzD
    have hqIm : Q n z ∈ Θ n '' U n := hg.2.2.2.2.1 (hinto n (by linarith) hqE)
    have hCball : C₀ n z ∈ Metric.closedBall 0 (R n / 2) := by
      have hqNorm : ‖Q n z‖ < R n / 4 := by
        have hh' : dist (Q n z) 0 < R n / 4 := hE4 n hqE
        simpa only [dist_zero_right] using hh'
      have hn := norm_add_le (W n (Q n z) - Q n z) (Q n z)
      rw [sub_add_cancel] at hn
      change dist (W n (Q n z)) 0 ≤ _
      rw [dist_zero_right]
      linarith [hw _ hqIm]
    have hleft : LeftInvOn (W n) (Θ n) (U n) := hg.2.1.leftInvOn_invFunOn
    have hreturn (i : Fin 2) :
        returnMap f r Y p u n i (C₀ n z) =
          W n (Q n z + latticeVector A B (basisStep i)) := by
      obtain ⟨_, hU, he⟩ := hg.2.2.2.2.2 i _ hCball
      change Θ n (returnMap f r Y p u n i (C₀ n z)) =
        Θ n (W n (Q n z)) + _ at he
      rw [hWright n hqIm] at he
      rw [← he, hleft hU]
    have hsemi (i : Fin 2) :=
      (returnMap_semiconj f r Y p u n i
        ((hstep i).1 (hg.2.2.2.2.2 i _ hCball).1)).2
    have hsemiA := hsemi 0
    have hsemiB := hsemi 1
    rw [hreturn 0, show latticeVector A B (basisStep 0) = A by simp [latticeVector, basisStep],
      ← (hQper n z).1] at hsemiA
    rw [hreturn 1, show latticeVector A B (basisStep 1) = B by
      simp [latticeVector, basisStep, show (1 : Fin 2) ≠ 0 by decide],
      ← (hQper n z).2] at hsemiB
    have hs' : s n = t n := ite_eq_left (show good n from hv)
    have hC' : C n = C₀ n := ite_eq_left (show good n from hv)
    rw [hs', hC']
    refine ⟨hzD, hza, hzb, ?_, ?_⟩
    · have hp' : returnTime p u 0 = p := by simp [returnTime]
      rw [hp'] at hsemiA
      exact hsemiA.symm
    · have hu' : returnTime p u 1 = u := by simp [returnTime]
      rw [hu'] at hsemiB
      exact hsemiB.symm
  · obtain ⟨J, hJ⟩ := hh.1.1.1
    have hJ' : ∀ᵐ x ∂sphericalArea.restrict univ, ‖μ x‖ ≤ max J 0 := by
      exact (hJ.filter_mono (ae_restrict_le (μ := sphericalArea) (s := univ))).mono
        (fun x hx => hx.trans (le_max_left ..))
    exact transport_reparametrization (le_max_right J 0) hJ' hY
      (fun n => (hCgood n).2.1) (fun n => (hCgood n).2.2) hClim hfield

end YeChenII.LatStraighten
