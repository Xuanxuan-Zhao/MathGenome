import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDimension
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Tangent
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FunProp

open Filter Set Polynomial
open D12Complex (SphereCoordinate sphereCoordinate)
open scoped Topology BigOperators

noncomputable section

namespace YeChenII

abbrev pairLine : TangentSpec.pairLine_type := @TangentSpec.pairLine
abbrev pairVelocity : TangentSpec.pairVelocity_type := @TangentSpec.pairVelocity
abbrev chartPairDirection : TangentSpec.chartPairDirection_type := @TangentSpec.chartPairDirection

open TangentSpec (pairAt)
open DiskSpec (S)
open private finiteChart_projective reciprocalChart_projective chartRepresentative
  chartRepresentative_ne_zero chartRepresentative_eq from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
open private projectivePoint_continuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
open private projectivePoint_scale from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ratdefs
open private coeff_dehomogenize natDegree_dehomogenize_le from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous

private def formsAt {d : ℕ} (X Y : ℂ) : HomogeneousPair d →ₗ[ℂ] ℂ × ℂ where
  toFun M := (RatdefsSpec.evalBinaryForm M.1 X Y, RatdefsSpec.evalBinaryForm M.2 X Y)
  map_add' M H := by
    apply Prod.ext <;>
      simp [RatdefsSpec.evalBinaryForm, add_mul, Finset.sum_add_distrib]
  map_smul' a H := by
    apply Prod.ext <;>
      simp [RatdefsSpec.evalBinaryForm, Finset.mul_sum, mul_assoc]

private lemma pairAt_eq_formsAt {d : ℕ} (M : HomogeneousPair d) (p : S) :
    pairAt M p = formsAt (RatdefsSpec.sphereRepresentative p).1
      (RatdefsSpec.sphereRepresentative p).2 M := by
  cases h : RatdefsSpec.sphereRepresentative p
  simp [pairAt, h, formsAt]

private lemma pairAt_ne_zero {d : ℕ} (M : AdmissiblePair d) (p : S) : pairAt M.val p ≠ 0 := by
  rw [pairAt_eq_formsAt]
  let xy := RatdefsSpec.sphereRepresentative p
  have hxy : (xy.1, xy.2) ≠ 0 := by
    cases p using OnePoint.rec
    · change ((1 : ℂ), (0 : ℂ)) ≠ 0
      simp
    · rename_i z
      change (z, (1 : ℂ)) ≠ 0
      simp
  intro h
  rcases M.property xy.1 xy.2 hxy with ha | hb
  · exact ha (congrArg Prod.fst h)
  · exact hb (congrArg Prod.snd h)

private lemma pairLine_zero {d : ℕ} (M : AdmissiblePair d) (H : HomogeneousPair d) :
    pairLine M.val H 0 = RatdefsSpec.evalHomogeneousPair M := by
  funext p
  simp only [pairLine, TangentSpec.pairLine, zero_smul, add_zero]
  cases h : RatdefsSpec.sphereRepresentative p
  simp [pairAt, RatdefsSpec.evalHomogeneousPair, h]

private lemma pairLine_eval {d : ℕ} (M H : HomogeneousPair d) (p : S) (s : ℂ) :
    pairLine M H s p = RatdefsSpec.projectivePoint
      ((pairAt M p).1 + s * (pairAt H p).1) ((pairAt M p).2 + s * (pairAt H p).2) := by
  simp [TangentSpec.pairLine, pairAt_eq_formsAt, map_add, map_smul]

private lemma affine_projective_finite {a b u v s : ℂ} (hb : b + s * v ≠ 0) :
    HasDerivAt (fun t => sphereCoordinate .finite
      (RatdefsSpec.projectivePoint (a + t * u) (b + t * v)))
      ((u * (b + s * v) - (a + s * u) * v) / (b + s * v) ^ 2) s := by
  have hu : HasDerivAt (fun t => a + t * u) u s := by
    simpa using (((hasDerivAt_id s).mul_const u).const_add a)
  have hv : HasDerivAt (fun t => b + t * v) v s := by
    simpa using (((hasDerivAt_id s).mul_const v).const_add b)
  apply (hu.div hv hb).congr_of_eventuallyEq
  filter_upwards [hv.continuousAt.eventually_ne hb] with t ht
  exact (finiteChart_projective (X := a + t * u) ht).2

private lemma affine_projective_reciprocal {a b u v s : ℂ} (ha : a + s * u ≠ 0) :
    HasDerivAt (fun t => sphereCoordinate .reciprocal
      (RatdefsSpec.projectivePoint (a + t * u) (b + t * v)))
      ((v * (a + s * u) - (b + s * v) * u) / (a + s * u) ^ 2) s := by
  have hu : HasDerivAt (fun t => a + t * u) u s := by
    simpa using (((hasDerivAt_id s).mul_const u).const_add a)
  have hv : HasDerivAt (fun t => b + t * v) v s := by
    simpa using (((hasDerivAt_id s).mul_const v).const_add b)
  apply (hv.div hu ha).congr_of_eventuallyEq
  filter_upwards [hu.continuousAt.eventually_ne ha] with t ht
  exact (reciprocalChart_projective (Y := b + t * v) ht).2

private lemma pairLine_holomorphic {d : ℕ} (M H : HomogeneousPair d) (p : S) (s : ℂ)
    (h : pairAt (M + s • H) p ≠ 0) :
    D12Complex.PlaneSphereHolomorphicAt (fun t => pairLine M H t p) s := by
  let g : ℂ → ℂ × ℂ := fun t =>
    ((pairAt M p).1 + t * (pairAt H p).1, (pairAt M p).2 + t * (pairAt H p).2)
  have he : g s = pairAt (M + s • H) p := by
    simp only [g, pairAt_eq_formsAt, map_add, map_smul]
    rfl
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hcont : ContinuousAt (fun t => pairLine M H t p) s := by
    simp only [pairLine_eval]
    exact (projectivePoint_continuousAt (show g s ≠ 0 by rwa [he])).comp hg.continuousAt
  refine ⟨hcont, ?_⟩
  by_cases hb : (g s).2 = 0
  · have ha : (g s).1 ≠ 0 := fun ha => h (he.symm ▸ Prod.ext ha hb)
    let V := {t | (g t).1 ≠ 0}
    refine ⟨.reciprocal, ?_, V, ha, isOpen_ne_fun hg.fst continuous_const, ?_⟩
    · change pairLine M H s p ∈ (sphereCoordinate .reciprocal).source
      rw [pairLine_eval]
      exact (reciprocalChart_projective (Y := (g s).2) ha).1
    · intro t ht
      simp only [pairLine_eval]
      exact (affine_projective_reciprocal ht).differentiableAt
  · let V := {t | (g t).2 ≠ 0}
    refine ⟨.finite, ?_, V, hb, isOpen_ne_fun hg.snd continuous_const, ?_⟩
    · change pairLine M H s p ∈ (sphereCoordinate .finite).source
      rw [pairLine_eval]
      exact (finiteChart_projective (X := (g s).1) hb).1
    · intro t ht
      simp only [pairLine_eval]
      exact (affine_projective_finite ht).differentiableAt

private lemma pairLine_on_representative {d : ℕ} (M H : HomogeneousPair d) (s X Y : ℂ)
    (hxy : (X, Y) ≠ 0) :
    pairLine M H s (RatdefsSpec.projectivePoint X Y) =
      RatdefsSpec.projectivePoint (formsAt X Y (M + s • H)).1 (formsAt X Y (M + s • H)).2 := by
  by_cases hy : Y = 0
  · subst Y
    have hx : X ≠ 0 := fun h => hxy (by simp [h])
    change RatdefsSpec.projectivePoint _ _ = _
    have hp : RatdefsSpec.projectivePoint X 0 = DiskSpec.sphereInfty := ite_eq_left rfl
    rw [hp]
    -- Use homogeneous scaling before evaluating the target projective point.
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm _ 1 0)
      (RatdefsSpec.evalBinaryForm _ 1 0) = _
    symm
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm _ X 0)
      (RatdefsSpec.evalBinaryForm _ X 0) = _
    conv_lhs => rw [show X = X * 1 by simp, show (0 : ℂ) = X * 0 by simp]
    rw [evalBinaryForm_scale, evalBinaryForm_scale, projectivePoint_scale _ _ _ (pow_ne_zero _ hx)]
  · change RatdefsSpec.projectivePoint
      (pairAt (M + s • H) (RatdefsSpec.projectivePoint X Y)).1
      (pairAt (M + s • H) (RatdefsSpec.projectivePoint X Y)).2 = _
    have hp : RatdefsSpec.projectivePoint X Y = DiskSpec.sphereFinite (X / Y) := ite_eq_right hy
    rw [hp]
    change RatdefsSpec.projectivePoint (RatdefsSpec.evalBinaryForm _ (X / Y) 1)
      (RatdefsSpec.evalBinaryForm _ (X / Y) 1) = _
    have hs := projectivePoint_scale (Y ^ d)
      (RatdefsSpec.evalBinaryForm (M + s • H).1 (X / Y) 1)
      (RatdefsSpec.evalBinaryForm (M + s • H).2 (X / Y) 1) (pow_ne_zero _ hy)
    rw [← evalBinaryForm_scale, ← evalBinaryForm_scale, mul_div_cancel₀ _ hy, mul_one] at hs
    exact hs.symm

private lemma projective_finite_ne {a b : ℂ}
    (h : RatdefsSpec.projectivePoint a b ∈ (sphereCoordinate .finite).source) : b ≠ 0 := by
  intro hb
  simp [RatdefsSpec.projectivePoint, hb, sphereCoordinate, D12Complex.finiteChart,
    DiskSpec.sphereInfty] at h

private lemma projective_reciprocal_ne {a b : ℂ} (hn : (a, b) ≠ 0)
    (h : RatdefsSpec.projectivePoint a b ∈ (sphereCoordinate .reciprocal).source) : a ≠ 0 := by
  intro ha
  have hb : b ≠ 0 := fun hb => hn (Prod.ext ha hb)
  simp [RatdefsSpec.projectivePoint, hb, ha, sphereCoordinate, D12Complex.infinityChart,
    DiskSpec.sphereFinite] at h

private lemma pairLine_derivative {d : ℕ} (M : AdmissiblePair d) (H : HomogeneousPair d) :
    ∀ p, ClSectionSpec.familyDerivative (pairLine M.val H) 0 p = pairVelocity M H p := by
  intro p
  have hz := congrFun (pairLine_zero M H) p
  change deriv (fun t => sphereCoordinate (DegreeDefsSpec.degreeCoordinate (pairLine M.val H 0 p))
    (pairLine M.val H t p)) 0 = _
  rw [hz]
  have he : RatdefsSpec.evalHomogeneousPair M p =
      RatdefsSpec.projectivePoint (pairAt M.val p).1 (pairAt M.val p).2 := by
    rw [← hz, pairLine_eval]
    simp
  simp only [pairLine_eval, TangentSpec.pairVelocity]
  by_cases hb : (pairAt M.val p).2 = 0
  · have ha : (pairAt M.val p).1 ≠ 0 := fun ha => pairAt_ne_zero M p (Prod.ext ha hb)
    have hd : DegreeDefsSpec.degreeCoordinate (RatdefsSpec.evalHomogeneousPair M p) = .reciprocal := by
      simp [he, RatdefsSpec.projectivePoint, hb, DegreeDefsSpec.degreeCoordinate]
    rw [hd, ite_eq_left hb]
    simpa using (affine_projective_reciprocal (b := (pairAt M.val p).2)
      (v := (pairAt H p).2) (u := (pairAt H p).1) (s := 0) (by simpa using ha)).deriv
  · have hd : DegreeDefsSpec.degreeCoordinate (RatdefsSpec.evalHomogeneousPair M p) = .finite := by
      simp [he, RatdefsSpec.projectivePoint, hb, DegreeDefsSpec.degreeCoordinate,
        DiskSpec.sphereFinite, DiskSpec.sphereInfty, D12Complex.sphereFinite, D12Complex.sphereInfty]
    rw [hd, ite_eq_right hb]
    simpa using (affine_projective_finite (a := (pairAt M.val p).1)
      (u := (pairAt H p).1) (v := (pairAt H p).2) (s := 0) (by simpa using hb)).deriv

private lemma pairVelocity_in {d : ℕ} (M : AdmissiblePair d) (H : HomogeneousPair d)
    (p : S) (c : SphereCoordinate)
    (hc : RatdefsSpec.evalHomogeneousPair M p ∈ (sphereCoordinate c).source) :
    ClSectionSpec.sectionValueIn (RatdefsSpec.evalHomogeneousPair M) c (pairVelocity M H) p =
      deriv (fun t => sphereCoordinate c (pairLine M.val H t p)) 0 := by
  have hf := pairLine_holomorphic M.val H p 0 (by simpa using pairAt_ne_zero M p)
  have hh := familyDerivative_in (pairLine M.val H) 0 p c hf (by rwa [pairLine_zero])
  change ClSectionSpec.sectionValueIn _ _ _ _ = _ at hh
  unfold ClSectionSpec.sectionValueIn at hh ⊢
  rwa [pairLine_zero, pairLine_derivative] at hh

private lemma formsAt_analytic {d : ℕ} (M : HomogeneousPair d) (c : SphereCoordinate) (z : ℂ) :
    AnalyticAt ℂ (fun w => (formsAt (chartRepresentative c w).1 (chartRepresentative c w).2 M).1) z ∧
    AnalyticAt ℂ (fun w => (formsAt (chartRepresentative c w).1 (chartRepresentative c w).2 M).2) z := by
  have hA (A : BinaryForm d) : AnalyticAt ℂ (fun w =>
      RatdefsSpec.evalBinaryForm A (chartRepresentative c w).1 (chartRepresentative c w).2) z := by
    cases c <;> simp only [chartRepresentative, RatdefsSpec.evalBinaryForm] <;> fun_prop
  exact ⟨hA M.1, hA M.2⟩

private lemma pairVelocity_mem {d : ℕ} (M : AdmissiblePair d) (H : HomogeneousPair d) :
    pairVelocity M H ∈ ClSectionSpec.holomorphicSections (RatdefsSpec.evalHomogeneousPair M) := by
  intro p c k hp hk
  let ev (N : HomogeneousPair d) (z : ℂ) :=
    formsAt (chartRepresentative c z).1 (chartRepresentative c z).2 N
  let z₀ := sphereCoordinate c p
  have hline (z s : ℂ) :
      pairLine M.val H s ((sphereCoordinate c).symm z) =
        RatdefsSpec.projectivePoint ((ev M.val z).1 + s * (ev H z).1)
          ((ev M.val z).2 + s * (ev H z).2) := by
    have hrep : RatdefsSpec.projectivePoint (chartRepresentative c z).1
        (chartRepresentative c z).2 = (sphereCoordinate c).symm z := chartRepresentative_eq c z
    rw [← hrep]
    calc
      _ = RatdefsSpec.projectivePoint (ev (M.val + s • H) z).1 (ev (M.val + s • H) z).2 :=
        pairLine_on_representative M.val H s _ _ (chartRepresentative_ne_zero c z)
      _ = _ := by simp [ev, map_add, map_smul]
  have hbase (z : ℂ) :
      RatdefsSpec.evalHomogeneousPair M ((sphereCoordinate c).symm z) =
        RatdefsSpec.projectivePoint (ev M.val z).1 (ev M.val z).2 := by
    simpa [pairLine_zero] using hline z 0
  have hpoint : (sphereCoordinate c).symm z₀ = p := (sphereCoordinate c).left_inv hp
  have ha := formsAt_analytic M.val c z₀
  have hu := formsAt_analytic H c z₀
  have hvalid : RatdefsSpec.projectivePoint (ev M.val z₀).1 (ev M.val z₀).2 ∈
      (sphereCoordinate k).source := by rwa [← hbase, hpoint]
  cases k
  · have hb := projective_finite_ne hvalid
    refine (((hu.1.mul ha.2).sub (ha.1.mul hu.2)).div (ha.2.pow 2) (pow_ne_zero 2 hb)).congr ?_
    filter_upwards [ha.2.continuousAt.eventually_ne hb] with z hz
    change _ = ClSectionSpec.sectionValueIn (RatdefsSpec.evalHomogeneousPair M) .finite (pairVelocity M H)
      ((sphereCoordinate c).symm z)
    rw [pairVelocity_in M H _ .finite (by rw [hbase]; exact (finiteChart_projective hz).1)]
    simp only [hline]
    symm
    simpa using (affine_projective_finite (s := 0) (a := (ev M.val z).1)
      (u := (ev H z).1) (v := (ev H z).2) (by simpa using hz)).deriv
  · have hn : ((ev M.val z₀).1, (ev M.val z₀).2) ≠ 0 :=
      M.property _ _ (chartRepresentative_ne_zero c z₀) |>.elim
        (fun h e => h (congrArg Prod.fst e)) (fun h e => h (congrArg Prod.snd e))
    have hb := projective_reciprocal_ne hn hvalid
    refine (((hu.2.mul ha.1).sub (ha.2.mul hu.1)).div (ha.1.pow 2) (pow_ne_zero 2 hb)).congr ?_
    filter_upwards [ha.1.continuousAt.eventually_ne hb] with z hz
    change _ = ClSectionSpec.sectionValueIn (RatdefsSpec.evalHomogeneousPair M) .reciprocal (pairVelocity M H)
      ((sphereCoordinate c).symm z)
    rw [pairVelocity_in M H _ .reciprocal (by rw [hbase]; exact (reciprocalChart_projective hz).1)]
    simp only [hline]
    symm
    simpa using (affine_projective_reciprocal (s := 0) (b := (ev M.val z).2)
      (u := (ev H z).1) (v := (ev H z).2) (by simpa using hz)).deriv

theorem pair_velocity_differentiation : TangentSpec.pair_velocity_differentiation_type := by
  intro d M H
  refine ⟨pairVelocity_mem M H,
    fun p => pairLine_holomorphic M.val H p 0 (by simpa using pairAt_ne_zero M p),
    pairLine_derivative M H, fun p => ⟨?_, ?_⟩⟩
  · intro h
    rw [pairVelocity_in M H p .finite (by
      rw [← pairLine_zero M H, pairLine_eval]
      simp only [zero_mul, add_zero]
      exact (finiteChart_projective (X := (pairAt M.val p).1) h).1)]
    simp only [pairLine_eval]
    simpa using (affine_projective_finite (s := 0) (a := (pairAt M.val p).1)
      (u := (pairAt H p).1) (v := (pairAt H p).2) (by simpa using h)).deriv
  · intro h
    rw [pairVelocity_in M H p .reciprocal (by
      rw [← pairLine_zero M H, pairLine_eval]
      simp only [zero_mul, add_zero]
      exact (reciprocalChart_projective (Y := (pairAt M.val p).2) h).1)]
    simp only [pairLine_eval]
    simpa using (affine_projective_reciprocal (s := 0) (b := (pairAt M.val p).2)
      (u := (pairAt H p).1) (v := (pairAt H p).2) (by simpa using h)).deriv

private lemma pairVelocity_cross_zero {d : ℕ} (M : AdmissiblePair d)
    (H : HomogeneousPair d) (h : pairVelocity M H = 0) (p : S) :
    (pairAt H p).1 * (pairAt M.val p).2 = (pairAt M.val p).1 * (pairAt H p).2 := by
  have hz : pairVelocity M H p = 0 := congrFun h p
  by_cases hb : (pairAt M.val p).2 = 0
  · have ha : (pairAt M.val p).1 ≠ 0 := fun ha => pairAt_ne_zero M p (Prod.ext ha hb)
    simp only [TangentSpec.pairVelocity, ite_eq_left hb] at hz
    have he := sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 ha))
    linear_combination -he
  · simp only [TangentSpec.pairVelocity, ite_eq_right hb] at hz
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero 2 hb))

theorem pair_velocity_kernel : TangentSpec.pair_velocity_kernel_type := by
  intro d hd M H
  constructor
  · intro h
    let A := dehomogenize M.val.1
    let B := dehomogenize M.val.2
    let P := dehomogenize H.1
    let Q := dehomogenize H.2
    have hx : P * B = A * Q := by
      apply Polynomial.funext
      intro z
      simp only [eval_mul, P, B, A, Q, eval_dehomogenize]
      exact pairVelocity_cross_zero M H h (DiskSpec.sphereFinite z)
    have ⟨_, hcop, hm⟩ := (admissible_iff_dehomogenize hd M.val).mp M.property
    obtain ⟨u, v, huv⟩ := hcop
    let K := u * P + v * Q
    have hP : P = K * A := by
      calc
        P = (u * A + v * B) * P := by rw [huv, one_mul]
        _ = K * A := by dsimp [K]; linear_combination v * hx
    have hQ : Q = K * B := by
      calc
        Q = (u * A + v * B) * Q := by rw [huv, one_mul]
        _ = K * B := by dsimp [K]; linear_combination -u * hx
    have degreeZero (T R : Polynomial ℂ) (ht : T.natDegree = d)
        (hr : R.natDegree ≤ d) (he : R = K * T) : K.natDegree = 0 := by
      by_cases hk : K = 0
      · simp [hk]
      have hn : T ≠ 0 := by
        intro hn
        simp [hn] at ht
        omega
      rw [he, natDegree_mul hk hn, ht] at hr
      omega
    have hk : K.natDegree = 0 := by
      rcases le_total A.natDegree B.natDegree with hab | hba
      · exact degreeZero B Q ((max_eq_right hab).symm.trans hm) (natDegree_dehomogenize_le _) hQ
      · exact degreeZero A P ((max_eq_left hba).symm.trans hm) (natDegree_dehomogenize_le _) hP
    refine ⟨K.coeff 0, Prod.ext (funext fun j => ?_) (funext fun j => ?_)⟩
    · have hj := congrArg (fun T : Polynomial ℂ => T.coeff j) hP
      rw [eq_C_of_natDegree_eq_zero hk, coeff_C_mul] at hj
      simpa [P, A, coeff_dehomogenize] using hj
    · have hj := congrArg (fun T : Polynomial ℂ => T.coeff j) hQ
      rw [eq_C_of_natDegree_eq_zero hk, coeff_C_mul] at hj
      simpa [Q, B, coeff_dehomogenize] using hj
  · rintro ⟨a, rfl⟩
    funext p
    simp only [TangentSpec.pairVelocity, pairAt_eq_formsAt, map_smul, Prod.smul_fst,
      Prod.smul_snd, smul_eq_mul, Pi.zero_apply]
    split <;> (rw [show _ - _ = (0 : ℂ) by ring, zero_div])

private def pairVelocityLinear {d : ℕ} (M : AdmissiblePair d) :
    HomogeneousPair d →ₗ[ℂ] ClSectionSpec.holomorphicSections (RatdefsSpec.evalHomogeneousPair M) where
  toFun H := ⟨pairVelocity M H, pairVelocity_mem M H⟩
  map_add' H K := by
    apply Subtype.ext
    funext p
    change pairVelocity M (H + K) p = pairVelocity M H p + pairVelocity M K p
    simp only [TangentSpec.pairVelocity, pairAt_eq_formsAt, map_add, Prod.fst_add, Prod.snd_add]
    split <;> rw [← add_div] <;> congr 1 <;> ring
  map_smul' a H := by
    apply Subtype.ext
    funext p
    change pairVelocity M (a • H) p = a * pairVelocity M H p
    simp only [TangentSpec.pairVelocity, pairAt_eq_formsAt, map_smul,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    split <;> rw [← mul_div_assoc] <;> congr 1 <;> ring

private def chartDirectionLinear {d : ℕ} (i : CoefficientIndex d) :
    ParameterSpace (2 * d + 1) →ₗ[ℂ] HomogeneousPair d where
  toFun := chartPairDirection i
  map_add' v w := by
    change (pairCoefficients d).symm (i.insertNth 0 (WithLp.ofLp (v + w))) =
      (pairCoefficients d).symm (i.insertNth 0 (WithLp.ofLp v) + i.insertNth 0 (WithLp.ofLp w))
    congr 1
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp
  map_smul' a v := by
    change (pairCoefficients d).symm (i.insertNth 0 (WithLp.ofLp (a • v))) =
      (pairCoefficients d).symm (a • i.insertNth 0 (WithLp.ofLp v))
    congr 1
    funext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp

private lemma normalized_coefficients_line {d : ℕ} (i : CoefficientIndex d)
    (t v : ParameterSpace (2 * d + 1)) (s : ℂ) :
    (ClParamdefsSpec.pairCoefficients d).symm (ClParamdefsSpec.normalizedCoefficients i (t + s • v)) =
      (ClParamdefsSpec.pairCoefficients d).symm (ClParamdefsSpec.normalizedCoefficients i t) +
        s • chartPairDirection i v := by
  change (pairCoefficients d).symm (i.insertNth 1 (WithLp.ofLp (t + s • v))) =
    (pairCoefficients d).symm (i.insertNth 1 (WithLp.ofLp t) + s • i.insertNth 0 (WithLp.ofLp v))
  congr 1
  funext j
  refine Fin.succAboveCases i ?_ (fun k => ?_) j <;> simp

theorem coefficient_chart_tangents : TangentSpec.coefficient_chart_tangents_type := by
  intro d hd i t
  let M : AdmissiblePair d := ⟨(ClParamdefsSpec.pairCoefficients d).symm
    (ClParamdefsSpec.normalizedCoefficients i t.val), t.property⟩
  let f := ClParamdefsSpec.ratInCoefficientChart (by omega : 1 ≤ d) i t
  let L : ParameterSpace (2 * d + 1) →ₗ[ℂ] ClSectionSpec.holomorphicSections f.val :=
    (pairVelocityLinear M).comp (chartDirectionLinear i)
  have hinj : Function.Injective L := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro v hv
    have hv' : pairVelocity M (chartPairDirection i v) = 0 :=
      congrArg Subtype.val (LinearMap.mem_ker.mp hv)
    obtain ⟨a, ha⟩ := (pair_velocity_kernel (by omega) M _).mp hv'
    have hcoeff' : i.insertNth 0 (WithLp.ofLp v) =
        a • i.insertNth 1 (WithLp.ofLp (t.val : ParameterSpace (2 * d + 1))) := by
      apply (ClParamdefsSpec.pairCoefficients d).symm.injective
      exact ha
    have haz : a = 0 := by
      simpa using (congrFun hcoeff' i).symm
    apply WithLp.ofLp_injective 2
    funext j
    simpa [haz] using congrFun hcoeff' (i.succAbove j)
  have hdim := holomorphic_sections_finrank hd f
  let _ : FiniteDimensional ℂ (ClSectionSpec.holomorphicSections f.val) := hdim.1
  have hdim' : Module.finrank ℂ (ParameterSpace (2 * d + 1)) =
      Module.finrank ℂ (ClSectionSpec.holomorphicSections f.val) :=
    finrank_euclideanSpace_fin.trans hdim.2.1.symm
  let E := L.linearEquivOfInjective hinj hdim'
  refine ⟨E, fun v => rfl, ?_⟩
  intro Y U hU
  let v := E.symm Y
  let b : ℂ → ParameterSpace (2 * d + 1) := fun s => t.val + s • v
  let F := pairLine M.val (chartPairDirection i v)
  have hb0 : b 0 = t.val := by simp [b]
  have hb : Differentiable ℂ b := by dsimp [b]; fun_prop
  have hdom : ClParamdefsSpec.rationalChartDomain i ∈ 𝓝 t.val :=
    (rationalChartDomain_open (by omega : 1 ≤ d) i).mem_nhds t.property
  have hpre : b ⁻¹' (U ∩ ClParamdefsSpec.rationalChartDomain i) ∈ 𝓝 0 :=
    hb.continuous.continuousAt.preimage_mem_nhds (by simpa only [hb0] using inter_mem hU hdom)
  obtain ⟨r, hr, hmap⟩ := Metric.mem_nhds_iff.mp hpre
  have hpair (s : ℂ) :
      (ClParamdefsSpec.pairCoefficients d).symm (ClParamdefsSpec.normalizedCoefficients i (b s)) =
        M.val + s • chartPairDirection i v :=
    normalized_coefficients_line i t.val v s
  refine ⟨r, hr, b, F, fun _ => rfl, hb, hmap, ?_, ?_, pairLine_zero M _, ?_⟩
  · intro s
    refine ⟨(hmap s.property).2, ?_⟩
    change F s.val = RatdefsSpec.evalHomogeneousPair
      ⟨(ClParamdefsSpec.pairCoefficients d).symm
        (ClParamdefsSpec.normalizedCoefficients i (b s.val)), (hmap s.property).2⟩
    funext p
    change RatdefsSpec.projectivePoint (pairAt (M.val + s.val • chartPairDirection i v) p).1
        (pairAt (M.val + s.val • chartPairDirection i v) p).2 =
      RatdefsSpec.projectivePoint
        (pairAt ((ClParamdefsSpec.pairCoefficients d).symm
          (ClParamdefsSpec.normalizedCoefficients i (b s.val))) p).1
        (pairAt ((ClParamdefsSpec.pairCoefficients d).symm
          (ClParamdefsSpec.normalizedCoefficients i (b s.val))) p).2
    rw [hpair]
  · intro s hs p
    have hm : IsAdmissible (M.val + s • chartPairDirection i v) := by
      rw [← hpair]
      exact (hmap hs).2
    exact pairLine_holomorphic _ _ p s (pairAt_ne_zero ⟨_, hm⟩ p)
  · intro p
    rw [pairLine_derivative]
    exact congrArg (fun W : ClSectionSpec.holomorphicSections f.val => W.val p) (E.apply_symm_apply Y)

end YeChenII
