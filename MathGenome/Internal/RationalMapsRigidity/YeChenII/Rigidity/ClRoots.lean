import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClRoots
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDivisor
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRootcover
import MathGenome.ComplexAnalysis.Topics.D12Complex.Ch09
import Mathlib.Analysis.Calculus.Deriv.Inv
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Topology D12Complex Polynomial
open scoped unitInterval

namespace YeChenII

open ClRootsSpec ClRootcoverSpec
open ClParamdefsSpec (ParameterSpace)
open DiskSpec (S)
open RatdefsSpec (BinaryForm)

open private analyticOrder_eval polyAnalytic eval_reflect_dehom rootMultiplicity_reflect_zero from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private coeff_dehomogenize natDegree_dehomogenize_le eval_scale from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Homogeneous
open private homeChart homeChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private normalizedCoefficients_differentiable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective

private def chartPolynomial {m : ℕ} (A : BinaryForm m) : SphereCoordinate → Polynomial ℂ
  | .finite => dehomogenize A
  | .reciprocal => (dehomogenize A).reflect m

private theorem dehom_ne_zero {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0) :
    dehomogenize A ≠ 0 := by
  intro h
  apply hA
  funext j
  rw [← coeff_dehomogenize A j, h, coeff_zero]
  rfl

private theorem chartPolynomial_ne_zero {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0)
    (c : SphereCoordinate) : chartPolynomial A c ≠ 0 := by
  cases c
  · exact dehom_ne_zero hA
  · exact reflect_eq_zero_iff.not.mpr (dehom_ne_zero hA)

private theorem reflect_order {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0)
    {w : ℂ} (hw : w ≠ 0) :
    ((dehomogenize A).reflect m).rootMultiplicity w =
      (dehomogenize A).rootMultiplicity w⁻¹ := by
  let P := dehomogenize A
  have hqi : AnalyticAt ℂ (fun v : ℂ => v⁻¹) w := analyticAt_id.inv hw
  have hdi : deriv (fun v : ℂ => v⁻¹) w ≠ 0 := by simp [deriv_inv, hw]
  have hpow : AnalyticAt ℂ (fun v : ℂ => v ^ m) w := analyticAt_id.pow m
  have hpow0 : analyticOrderAt (fun v : ℂ => v ^ m) w = 0 :=
    hpow.analyticOrderAt_eq_zero.mpr (pow_ne_zero _ hw)
  have f_eq : (fun v => (P.reflect m).eval v) =ᶠ[𝓝 w]
      (fun v => v ^ m * (P.eval ∘ fun u : ℂ => u⁻¹) v) := by
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv
    rw [show (P.reflect m).eval v = RatdefsSpec.evalBinaryForm A 1 v from eval_reflect_dehom A v]
    simpa only [Function.comp_apply, mul_inv_cancel₀ hv, mul_one, eval_dehomogenize, P] using
      eval_scale A v v⁻¹ 1
  have e := analyticOrderAt_congr f_eq
  change _ = analyticOrderAt ((fun v : ℂ => v ^ m) * (P.eval ∘ fun u : ℂ => u⁻¹)) w at e
  rw [analyticOrderAt_mul hpow ((polyAnalytic P _).comp hqi),
    hpow0, zero_add, analyticOrderAt_comp_of_deriv_ne_zero hqi hdi,
    analyticOrder_eval _ (reflect_eq_zero_iff.not.mpr (dehom_ne_zero hA)),
    analyticOrder_eval P (dehom_ne_zero hA)] at e
  exact_mod_cast e

private theorem chartMultiplicity {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0)
    (c : SphereCoordinate) (v : ℂ) :
    binaryRootMultiplicity A ((sphereCoordinate c).symm v) =
      (chartPolynomial A c).rootMultiplicity v := by
  cases c with
  | finite => rfl
  | reciprocal =>
    change binaryRootMultiplicity A (D12Complex.infinityParametrization v) = _
    by_cases hv : v = 0
    · subst v
      simp [D12Complex.infinityParametrization, binaryRootMultiplicity, RamSpec.binaryRootMultiplicity,
        chartPolynomial, D12Complex.sphereInfty, dehomogenize]
    · rw [show D12Complex.infinityParametrization v = D12Complex.sphereFinite v⁻¹ by
            simp [D12Complex.infinityParametrization, hv]]
      exact (reflect_order hA hv).symm

private abbrev familyEquation {n m : ℕ} (F : ParameterSpace n → BinaryForm m)
    (c : SphereCoordinate) (u : ParameterSpace n × ℂ) : ℂ :=
  (chartPolynomial (F u.1) c).eval u.2

private theorem familyEquation_differentiable {n m : ℕ} {F : ParameterSpace n → BinaryForm m}
    (hF : ∀ j, Differentiable ℂ (fun t => F t j)) (c : SphereCoordinate) :
    Differentiable ℂ (familyEquation F c) := by
  cases c
  · change Differentiable ℂ (fun u : ParameterSpace n × ℂ => (dehomogenize (F u.1)).eval u.2)
    simp only [eval_dehomogenize, RatdefsSpec.evalBinaryForm,
      one_pow, mul_one]
    exact Differentiable.fun_sum fun j _ => ((hF j).comp differentiable_fst).mul
      (differentiable_snd.pow _)
  · change Differentiable ℂ (fun u : ParameterSpace n × ℂ => ((dehomogenize (F u.1)).reflect m).eval u.2)
    simp only [eval_reflect_dehom]
    change Differentiable ℂ (fun u : ParameterSpace n × ℂ =>
      RatdefsSpec.evalBinaryForm (F u.1) 1 u.2)
    simp only [RatdefsSpec.evalBinaryForm, one_pow, one_mul]
    exact Differentiable.fun_sum fun j _ => ((hF j).comp differentiable_fst).mul
      (differentiable_snd.pow _)

private theorem chartRoot_iff {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0)
    (c : SphereCoordinate) (v : ℂ) :
    0 < binaryRootMultiplicity A ((sphereCoordinate c).symm v) ↔
      (chartPolynomial A c).eval v = 0 := by
  rw [chartMultiplicity hA, rootMultiplicity_pos (chartPolynomial_ne_zero hA c)]
  rfl

private abbrev rootChart (c : SphereCoordinate) : OpenPartialHomeomorph S ℂ :=
  homeChart (M := .sphere) c

private theorem rootChart_equiv (c : SphereCoordinate) :
    (rootChart c).toPartialEquiv = sphereCoordinate c :=
  homeChart_equiv (M := .sphere) c

private theorem chartTarget (c : SphereCoordinate) : (sphereCoordinate c).target = univ := by
  cases c <;> rfl

private theorem root_finite {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0) :
    {z : S | 0 < binaryRootMultiplicity A z}.Finite := by
  apply Set.Finite.subset (((dehomogenize A).roots.toFinset.finite_toSet.image sphereFinite).union
    (finite_singleton (D12Complex.sphereInfty : S)))
  intro z hz
  induction z using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe v =>
    refine Or.inl ⟨v, ?_, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (dehom_ne_zero hA)]
    exact (chartRoot_iff hA .finite v).mp hz


private theorem root_exists {m : ℕ} (hm : 0 < m) {A : BinaryForm m} (hA : A ≠ 0) :
    ∃ z : S, 0 < binaryRootMultiplicity A z := by
  let P := dehomogenize A
  by_cases hdeg : P.natDegree < m
  · refine ⟨D12Complex.sphereInfty, ?_⟩
    change 0 < (P.reflect m).rootMultiplicity 0
    rw [rootMultiplicity_reflect_zero (dehom_ne_zero hA) (natDegree_dehomogenize_le A)]
    change 0 < m - P.natDegree
    omega
  · have hd : P.degree ≠ 0 := by
      rw [degree_eq_natDegree (dehom_ne_zero hA)]
      exact_mod_cast (show P.natDegree ≠ 0 by omega)
    obtain ⟨v, hv⟩ := IsAlgClosed.exists_root P hd
    exact ⟨D12Complex.sphereFinite v, (chartRoot_iff hA .finite v).mpr hv⟩

private theorem root_incidence_closed {n m : ℕ} {U : Set (ParameterSpace n)}
    {F : ParameterSpace n → BinaryForm m} (hF : ∀ j, Differentiable ℂ (fun t => F t j))
    (hn : ∀ t ∈ U, F t ≠ 0) :
    IsClosed (incidence U (rootRelation (rootWeight F))) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨t, z⟩ hp
  obtain ⟨c, hz⟩ : ∃ c, z ∈ (sphereCoordinate c).source := by
    by_cases h : z = D12Complex.sphereInfty
    · subst z
      exact ⟨.reciprocal, OnePoint.coe_ne_infty 0 |>.symm⟩
    · exact ⟨.finite, h⟩
  have hopen : IsOpen (sphereCoordinate c).source := by
    rw [← rootChart_equiv]; exact (rootChart c).open_source
  have hc : ContinuousAt (sphereCoordinate c) z := by
    rw [← rootChart_equiv]
    have hz' : z ∈ (rootChart c).source := by
      rwa [rootChart_equiv]
    exact ((rootChart c).continuousOn z hz').continuousAt
      ((rootChart c).open_source.mem_nhds hz')
  let q : U × S → ℂ := fun p => familyEquation F c (p.1.val, sphereCoordinate c p.2)
  have hq : ContinuousAt q (t, z) :=
    (familyEquation_differentiable hF c).continuous.continuousAt.comp
      ((continuous_subtype_val.comp continuous_fst).continuousAt.prodMk
        (hc.comp continuous_snd.continuousAt))
  have heq (p : U × S) (h : p.2 ∈ (sphereCoordinate c).source) :
      p ∈ incidence U (rootRelation (rootWeight F)) ↔ q p = 0 := by
    change 0 < binaryRootMultiplicity (F p.1.val) p.2 ↔ _
    conv_lhs => rw [← (sphereCoordinate c).left_inv h]
    exact chartRoot_iff (hn _ p.1.property) c _
  have hnz : q (t, z) ≠ 0 := fun h => hp ((heq _ hz).mpr h)
  filter_upwards [continuous_snd.continuousAt (hopen.mem_nhds hz),
    hq (isOpen_ne.mem_nhds hnz)] with p hsrc hne
  exact fun h => hne ((heq p hsrc).mp h)

private theorem rootCount_eq_sum {m : ℕ} {A : BinaryForm m} (hA : A ≠ 0)
    (c : SphereCoordinate) (a : ℂ) (r : ℝ) (s : Finset ℂ)
    (hs : ∀ w, w ∈ s ↔ w ∈ Metric.ball a r ∧ (chartPolynomial A c).eval w = 0) :
    rootCount (binaryRootMultiplicity A) (chartDisk c a r) =
      ∑ w ∈ s, (chartPolynomial A c).rootMultiplicity w := by
  classical
  let e := (sphereCoordinate c).symm
  have he : InjOn e univ := by
    rw [← chartTarget c]
    exact (sphereCoordinate c).symm.injOn
  unfold rootCount
  rw [finsum_eq_sum_of_support_subset _ (s := s.image e)]
  · rw [Finset.sum_image (fun x _ y _ h => he (mem_univ x) (mem_univ y) h)]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hwD : e w ∈ chartDisk c a r := ⟨w, ((hs w).mp hw).1, rfl⟩
    rw [ite_eq_left hwD]
    exact chartMultiplicity hA c w
  · intro z hz
    have hzD : z ∈ chartDisk c a r := by
      by_contra h
      exact hz (ite_eq_right h)
    obtain ⟨w, hw, rfl⟩ := hzD
    refine Finset.mem_image.mpr ⟨w, (hs w).mpr ⟨hw, ?_⟩, rfl⟩
    apply (chartRoot_iff hA c w).mp
    exact Nat.pos_of_ne_zero (fun hz0 => hz (ite_eq_left (show e w ∈ chartDisk c a r from ⟨w, hw, rfl⟩) |>.trans hz0))

private theorem polynomialHolomorphic (P : Polynomial ℂ) :
    D12Complex.HolomorphicOn univ (fun v => P.eval v) :=
  ⟨isOpen_univ, fun v _ => P.differentiable v⟩

private theorem binaryVariation {n m : ℕ} {U : Set (ParameterSpace n)}
    {F : ParameterSpace n → BinaryForm m} (hF : ∀ j, Differentiable ℂ (fun t => F t j))
    (hn : ∀ t ∈ U, F t ≠ 0) :
    DivisorVariation U (rootWeight F) := by
  refine ⟨fun t => root_finite (hn _ t.property), ?_, ?_⟩
  · intro t₀ c a r hr _ hboundary
    let P : U → Polynomial ℂ := fun t => chartPolynomial (F t.val) c
    have hc : Continuous (fun u : U × ℂ => (P u.1).eval u.2) :=
      (familyEquation_differentiable hF c).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    have hcont : Continuous (fun v => (P t₀).eval v) := (P t₀).continuous
    have hnz (v : ℂ) (hv : v ∈ Metric.sphere a r) : (P t₀).eval v ≠ 0 := by
      intro he
      have hh := (chartRoot_iff (hn _ t₀.property) c v).mpr he
      change 0 < rootWeight F t₀.val ((sphereCoordinate c).symm v) at hh
      rw [hboundary v hv] at hh
      exact (lt_irrefl _ hh)
    have hsmall : ∀ᶠ t in 𝓝 t₀, ∀ v ∈ Metric.sphere a r,
        ‖(P t).eval v - (P t₀).eval v‖ < ‖(P t₀).eval v‖ := by
      apply (isCompact_sphere a r).eventually_forall_of_forall_eventually
      intro v hv
      have h₁ := (hc.sub (hcont.comp continuous_snd)).norm
      have h₂ := (hcont.comp (continuous_snd : Continuous (Prod.snd : U × ℂ → ℂ))).norm
      exact (isOpen_lt h₁ h₂).mem_nhds (by simpa using norm_pos_iff.mpr (hnz v hv))
    filter_upwards [hsmall] with t ht
    refine ⟨fun v hv => by
      apply Nat.eq_zero_of_not_pos
      exact (chartRoot_iff (hn _ t.property) c v).not.mpr ((Rouche.trace_nonzero ht).2 v hv), ?_⟩
    obtain ⟨_, s, u, hs, hu, hsu⟩ :=
      Rouche.circle univ a r (fun v => (P t₀).eval v) (fun v => (P t).eval v)
        hr (polynomialHolomorphic (P t₀)) (polynomialHolomorphic (P t)) (subset_univ _) ht
    rw [show rootCount (rootWeight F t.val) (chartDisk c a r) =
          ∑ v ∈ u, (P t).rootMultiplicity v from rootCount_eq_sum (hn _ t.property) c a r u hu,
        show rootCount (rootWeight F t₀.val) (chartDisk c a r) =
          ∑ v ∈ s, (P t₀).rootMultiplicity v from rootCount_eq_sum (hn _ t₀.property) c a r s hs]
    simpa only [analyticOrderNatAt, analyticOrder_eval _ (chartPolynomial_ne_zero (hn _ t.property) c),
      analyticOrder_eval _ (chartPolynomial_ne_zero (hn _ t₀.property) c), ENat.toNat_natCast, P]
      using hsu.symm
  · intro t₀ O hO hsub
    have hc := root_incidence_closed hF hn
    have hclosed : IsClosed (Prod.fst '' (incidence U (rootRelation (rootWeight F)) ∩ (univ ×ˢ Oᶜ))) :=
      isClosedMap_fst_of_compactSpace _ (hc.inter (isClosed_univ.prod hO.isClosed_compl))
    have hnot : t₀ ∈ (Prod.fst '' (incidence U (rootRelation (rootWeight F)) ∩ (univ ×ˢ Oᶜ)))ᶜ := by
      rintro ⟨⟨t, z⟩, ⟨hz, _, hzO⟩, ht⟩
      change t = t₀ at ht
      subst t
      exact hzO (hsub hz)
    filter_upwards [hclosed.isOpen_compl.mem_nhds hnot] with t ht
    intro z hz
    by_contra h
    exact ht ⟨(t, z), ⟨hz, mem_univ _, h⟩, rfl⟩

private theorem binarySimpleAt {n m : ℕ} {U : Set (ParameterSpace n)}
    {F : ParameterSpace n → BinaryForm m} (hF : ∀ j, Differentiable ℂ (fun t => F t j))
    (hn : ∀ t ∈ U, F t ≠ 0) (hU : IsOpen U)
    (t : U) (z : S) (hs : rootWeight F t.val z = 1) :
    SimpleAt (rootRelation (rootWeight F)) t z := by
  obtain ⟨c, hz⟩ : ∃ c, z ∈ (sphereCoordinate c).source := by
    by_cases h : z = D12Complex.sphereInfty
    · subst z
      exact ⟨.reciprocal, OnePoint.coe_ne_infty 0 |>.symm⟩
    · exact ⟨.finite, h⟩
  let v := sphereCoordinate c z
  have hm : (chartPolynomial (F t.val) c).rootMultiplicity v = 1 := by
    rw [← chartMultiplicity (hn _ t.property), (sphereCoordinate c).left_inv hz]
    exact hs
  refine ⟨c, U, univ, familyEquation F c, hU, isOpen_univ, t.property, Subset.rfl,
    hz, mem_univ _, by rw [chartTarget], (familyEquation_differentiable hF c).differentiableOn,
    ?_, fun b hb w _ => chartRoot_iff (hn b hb) c w⟩
  change deriv (fun x => (chartPolynomial (F t.val) c).eval x) v ≠ 0
  rw [Polynomial.deriv]
  intro hd
  have hp : (chartPolynomial (F t.val) c).IsRoot v :=
    (rootMultiplicity_pos (chartPolynomial_ne_zero (hn _ t.property) c)).mp (by rw [hm]; decide)
  have h := (one_lt_rootMultiplicity_iff_isRoot (chartPolynomial_ne_zero (hn _ t.property) c)).mpr
    ⟨hp, hd⟩
  omega

private theorem binaryContinuation {n m : ℕ} {U : Set (ParameterSpace n)}
    {F : ParameterSpace n → BinaryForm m} (hF : ∀ j, Differentiable ℂ (fun t => F t j))
    (hn : ∀ t ∈ U, F t ≠ 0) (hU : IsOpen U) (hm : 0 < m) :
    DivisorContinuation U (rootWeight F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t z hz
    exact holomorphicLocalRoot (show 0 < rootWeight F t.val z by rw [hz]; decide)
      (binarySimpleAt hF hn hU t z hz)
  · intro V hV hVU hs
    have hn' : ∀ t ∈ V, F t ≠ 0 := fun t ht => hn t (hVU ht)
    have hc := root_incidence_closed hF hn'
    have hf (t : V) := root_finite (hn' t.val t.property)
    have hs' (t : V) (z : S) (hz : rootRelation (rootWeight F) t.val z) :=
      binarySimpleAt hF hn' hV t z (hs t.val t.property z hz)
    obtain ⟨hp, hcov, hfib, hsurj⟩ := finiteRootCovering hc hf hs'
    exact ⟨hp, hcov, hfib, hsurj (fun t => root_exists hm (hn' _ t.property)),
      rootPathContinuation hc hf hs'⟩
  · intro a r hsub
    dsimp only
    intro hs
    have hn' : ∀ t ∈ Metric.ball a r, F t ≠ 0 := fun t ht => hn t (hsub ht)
    exact holomorphicRootLabelsOnBall (root_incidence_closed hF hn')
      (fun t => root_finite (hn' t.val t.property))
      (fun t z hz => binarySimpleAt hF hn' Metric.isOpen_ball t z (hs t.val t.property z hz))

private theorem normalizedPolynomial_differentiable {d : ℕ}
    (i : ClParamdefsSpec.CoefficientIndex d)
    (Q : MvPolynomial (ClParamdefsSpec.CoefficientIndex d) ℂ) :
    Differentiable ℂ (fun t => MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t) Q) := by
  simp only [MvPolynomial.eval_eq]
  apply Differentiable.fun_sum
  intro a _
  apply Differentiable.mul (differentiable_const _)
  classical
  let term j (t : ParameterSpace (2 * d + 1)) :=
    ClParamdefsSpec.normalizedCoefficients i t j ^ a j
  change Differentiable ℂ (fun t => ∏ j ∈ a.support, term j t)
  generalize a.support = T
  induction T using Finset.induction_on with
  | empty =>
    have he : (fun t => ∏ j ∈ (∅ : Finset _), term j t) = fun _ => (1 : ℂ) := by
      funext t
      exact Finset.prod_empty
    rw [he]
    exact differentiable_const _
  | insert j J hj ih =>
    have he : (fun t => ∏ b ∈ insert j J, term b t) =
        term j * (fun t => ∏ b ∈ J, term b t) := funext fun t => Finset.prod_insert hj
    rw [he]
    exact ((normalizedCoefficients_differentiable i j).pow (a j)).mul ih

theorem criticalRootVariation : criticalRootVariation_type := by
  intro d hd i
  let F := fun t => RamSpec.binaryJacobian (normalizedPair i t)
  have hF (j : Fin ((2 * d - 2) + 1)) : Differentiable ℂ (fun t => F t j) := by
    obtain ⟨Q, _, hQ⟩ := criticalDivisor_polynomial hd j
    have e : (fun t => F t j) =
        (fun t => MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t) Q) := by
      funext t
      simpa [normalizedPair, F] using (hQ (normalizedPair i t)).symm
    rw [e]
    exact normalizedPolynomial_differentiable i Q
  have hn (t : ParameterSpace (2 * d + 1)) (ht : t ∈ ClParamdefsSpec.rationalChartDomain i) :
      F t ≠ 0 := binaryJacobian_ne_zero hd ⟨normalizedPair i t, ht⟩
  refine ⟨binaryVariation hF hn, binaryContinuation hF hn (rationalChartDomain_open (by omega) i) (by omega), ?_⟩
  intro t z
  exact binaryJacobian_divisor hd ⟨normalizedPair i t.val, t.property⟩ z

theorem fixedRootVariation : fixedRootVariation_type := by
  intro d k hd hk i
  let F := fun t => ClDivisorSpec.fixedPointForm (ClDivisorSpec.homogeneousIterate (normalizedPair i t) k)
  have hF (j : Fin ((d ^ k + 1) + 1)) : Differentiable ℂ (fun t => F t j) := by
    obtain ⟨Q, _, hQ⟩ := fixedPointDivisor_polynomial (d := d) k j
    have e : (fun t => F t j) =
        (fun t => MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t) Q) := by
      funext t
      simpa [normalizedPair, F] using (hQ (normalizedPair i t)).symm
    rw [e]
    exact normalizedPolynomial_differentiable i Q
  have hm : 2 ≤ d ^ k := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    rw [pow_succ]
    have h := Nat.one_le_pow l d (by omega)
    calc
      2 ≤ d := hd
      _ = 1 * d := (one_mul _).symm
      _ ≤ d ^ l * d := Nat.mul_le_mul_right d h
  have hn (t : ParameterSpace (2 * d + 1)) (ht : t ∈ ClParamdefsSpec.rationalChartDomain i) :
      F t ≠ 0 := by
    obtain ⟨h, _⟩ := homogeneousIterate_represents ⟨normalizedPair i t, ht⟩ k
    exact fixedPointForm_ne_zero hm ⟨ClDivisorSpec.homogeneousIterate (normalizedPair i t) k, h⟩
  refine ⟨binaryVariation hF hn, binaryContinuation hF hn (rationalChartDomain_open (by omega) i) (by omega), ?_⟩
  intro t z
  obtain ⟨h, he⟩ := homogeneousIterate_represents ⟨normalizedPair i t.val, t.property⟩ k
  have H := fixedPointForm_divisor hm ⟨ClDivisorSpec.homogeneousIterate (normalizedPair i t.val) k, h⟩ z
  rw [he] at H
  exact H


private abbrev RootIncidence {X : Type*} (R : X → S → Prop) :=
  {p : X × S | R p.1 p.2}

private abbrev rootProjection {X : Type*} (R : X → S → Prop) :
    RootIncidence R → X := fun p => p.val.1

private theorem coveringInChart {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {e : Y → X} (he : IsOpenEmbedding e) {R : X → S → Prop} {Q : Y → S → Prop}
    (hR : ∀ y z, Q y z ↔ R (e y) z)
    (hcov : IsCoveringMap (rootProjection Q)) (y : Y) :
    IsEvenlyCovered (rootProjection R) (e y)
      ((rootProjection R) ⁻¹' {e y}) := by
  let ψ := he.toIsEmbedding.toHomeomorph
  let W := range e
  let π := rootProjection R
  let P := W.restrictPreimage π
  let φ : RootIncidence Q ≃ₜ π ⁻¹' W :=
    { toFun := fun b => ⟨⟨(e b.val.1, b.val.2), (hR _ _).mp b.property⟩, mem_range_self _⟩
      invFun := fun b => ⟨(ψ.symm ⟨b.val.val.1, b.property⟩, b.val.val.2),
        (hR _ _).mpr (by
          have h := congrArg Subtype.val (ψ.apply_symm_apply ⟨b.val.val.1, b.property⟩)
          change e _ = _ at h
          rw [h]
          exact b.val.property)⟩
      left_inv := fun b => Subtype.ext (Prod.ext (ψ.symm_apply_apply b.val.1) rfl)
      right_inv := fun b => Subtype.ext (Subtype.ext (Prod.ext
        (congrArg Subtype.val (ψ.apply_symm_apply ⟨b.val.val.1, b.property⟩)) rfl))
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hcomp : ψ ∘ rootProjection Q ∘ φ.symm = P := by
    funext b
    exact ψ.apply_symm_apply ⟨b.val.val.1, b.property⟩
  have hcov' : IsCoveringMap P := by
    intro w
    have h := ((hcov (ψ.symm w)).comp_homeomorph φ.symm).homeomorph_comp ψ
    rw [ψ.apply_symm_apply, hcomp] at h
    exact h.to_isEvenlyCovered_preimage
  have hp : Continuous π := continuous_fst.comp continuous_subtype_val
  exact (IsCoveringMapOn.of_isCoveringMap_restrictPreimage W he.isOpen_range
    (he.isOpen_range.preimage hp) hcov') (e y) (mem_range_self y)

private theorem globalCoverOfCharts {X : Type*} [TopologicalSpace X]
    {R : X → S → Prop}
    (hlocal : ∀ x : X, ∃ (Y : Type) (_ : TopologicalSpace Y) (e : Y → X)
      (Q : Y → S → Prop) (y : Y), IsOpenEmbedding e ∧ e y = x ∧
      (∀ b z, Q b z ↔ R (e b) z) ∧ IsCoveringMap (rootProjection Q) ∧
      Function.Surjective (rootProjection Q) ∧ {z | Q y z}.Finite) : GlobalRootCover R := by
  have hcov (x : X) : IsEvenlyCovered (rootProjection R) x ((rootProjection R) ⁻¹' {x}) := by
    obtain ⟨Y, _, e, Q, y, he, rfl, hR, hc, _, _⟩ := hlocal x
    exact coveringInChart he hR hc y
  refine ⟨hcov, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨Y, _, e, Q, y, _, rfl, hR, _, _, hf⟩ := hlocal x
    apply hf.of_injOn (f := fun p : RootIncidence R => p.val.2)
    · intro p hp
      exact (hR _ _).mpr ((show p.val.1 = e y from hp) ▸ p.property)
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext ((show p.val.1 = e y from hp).trans hq.symm) he)
  · intro x
    obtain ⟨Y, _, e, Q, y, _, rfl, hR, _, hsurj, _⟩ := hlocal x
    obtain ⟨⟨⟨b, z⟩, hz⟩, hb⟩ := hsurj y
    change b = y at hb
    subst b
    exact ⟨⟨(e y, z), (hR y z).mp hz⟩, rfl⟩
  · intro γ z₀ hz
    let b : RootIncidence R := ⟨(γ 0, z₀), hz⟩
    let L := IsCoveringMap.liftPath hcov γ b rfl
    have hL (s : I) : (L s).val.1 = γ s :=
      congrFun (IsCoveringMap.liftPath_lifts hcov γ b rfl) s
    refine ⟨⟨fun s => (L s).val.2, by fun_prop⟩, ⟨?_, ?_⟩, ?_⟩
    · exact congrArg (fun p : RootIncidence R => p.val.2)
        (IsCoveringMap.liftPath_zero hcov γ b rfl)
    · intro s
      have h : R (L s).val.1 (L s).val.2 := (L s).property
      rwa [hL s] at h
    · rintro g ⟨hg₀, hg⟩
      let G : C(I, RootIncidence R) := ⟨fun s => ⟨(γ s, g s), hg s⟩, by fun_prop⟩
      have hG : G = L := (IsCoveringMap.eq_liftPath_iff' hcov (γ := γ) (e := b) rfl).mpr
        ⟨rfl, Subtype.ext (Prod.ext rfl hg₀)⟩
      exact ContinuousMap.ext fun s => congrArg (fun H : C(I, RootIncidence R) => (H s).val.2) hG

local instance (d : ℕ) : TopologicalSpace (RatdefsSpec.Rat d) := RatdefsSpec.ratTopology d

private theorem coverInRationalCharts {d : ℕ} (hd : 2 ≤ d) {B : Set (RatdefsSpec.Rat d)}
    {R : RatdefsSpec.Rat d → S → Prop}
    (w : ClParamdefsSpec.CoefficientIndex d → ParameterSpace (2 * d + 1) → S → ℕ)
    (hvariation : ∀ i, DivisorVariation (ClParamdefsSpec.rationalChartDomain i) (w i))
    (hcontinuation : ∀ i, DivisorContinuation (ClParamdefsSpec.rationalChartDomain i) (w i))
    (hroot : ∀ i (t : ClParamdefsSpec.rationalChartDomain i) z,
      0 < w i t.val z ↔ R (ClParamdefsSpec.ratInCoefficientChart (by omega) i t) z)
    (hsimple : ∀ i (t : ClParamdefsSpec.rationalChartDomain i),
      ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ B ↔
      ∀ z, 0 < w i t.val z → w i t.val z = 1)
    (hopen : ∀ i, IsOpen {t : ClParamdefsSpec.rationalChartDomain i |
      ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ B}) :
    GlobalRootCover (X := B) (fun f z => R f.val z) := by
  obtain ⟨hU, hEmb, hcover⟩ := rat_coefficient_charts hd
  apply globalCoverOfCharts
  intro f
  obtain ⟨i, t, ht⟩ := hcover f.val
  let U := ClParamdefsSpec.rationalChartDomain i
  let V := {v : U | ClParamdefsSpec.ratInCoefficientChart (by omega) i v ∈ B}
  let W : Set (ParameterSpace (2 * d + 1)) := Subtype.val '' V
  have hW : IsOpen W := (hU i).isOpenMap_subtype_val _ (hopen i)
  have hWU : W ⊆ U := by rintro _ ⟨u, _, rfl⟩; exact u.property
  let a (v : W) : U := ⟨v.val, hWU v.property⟩
  have ha (v : W) : a v ∈ V := by
    rcases v.property with ⟨u, hu, h⟩
    have heq : u = a v := Subtype.ext h
    rwa [← heq]
  let e (v : W) : B := ⟨ClParamdefsSpec.ratInCoefficientChart (by omega) i (a v), ha v⟩
  have he : IsOpenEmbedding e := by
    have ha' : IsOpenEmbedding a :=
      IsOpenEmbedding.of_comp a (hU i).isOpenEmbedding_subtypeVal hW.isOpenEmbedding_subtypeVal
    have hu : IsOpenEmbedding (Subtype.val ∘ e) := (hEmb i).comp ha'
    refine ⟨IsEmbedding.subtypeVal.of_comp_iff.mp hu.toIsEmbedding, ?_⟩
    have hr : range e = Subtype.val ⁻¹' range (Subtype.val ∘ e) := by
      ext b
      simp [Subtype.ext_iff]
    rw [hr]
    exact hu.isOpen_range.preimage continuous_subtype_val
  have htV : t ∈ V := by
    change ClParamdefsSpec.ratInCoefficientChart _ i t ∈ B
    rw [ht]
    exact f.property
  have htW : t.val ∈ W := ⟨t, htV, rfl⟩
  have ha' (v : W) : ∀ z, 0 < w i v.val z → w i v.val z = 1 := (hsimple i (a v)).mp (ha v)
  have hc := (hcontinuation i).2.1 W hW hWU (fun v hv => ha' ⟨v, hv⟩)
  refine ⟨W, inferInstance, e, fun b z => 0 < w i b.val z, ⟨t.val, htW⟩,
    he, Subtype.ext ht, fun b z => hroot i (a b) z, hc.2.1, hc.2.2.2.1, (hvariation i).1 t⟩


theorem criticalRootCover : criticalRootCover_type := by
  intro d hd
  have hroot (i : ClParamdefsSpec.CoefficientIndex d)
      (t : ClParamdefsSpec.rationalChartDomain i) (z : S) :
      0 < criticalWeight i t.val z ↔ z ∈ DegreeDefsSpec.criticalSet univ
        (ClParamdefsSpec.ratInCoefficientChart (by omega) i t).val := by
    rw [(criticalRootVariation hd i).2.2 t z]
    change 0 < DegreeDefsSpec.localDegree _ _ - 1 ↔ z ∈ univ ∧ 1 < DegreeDefsSpec.localDegree _ _
    simp
  apply coverInRationalCharts (B := simpleCriticalLocus d)
    (R := fun f z => z ∈ DegreeDefsSpec.criticalSet univ f.val) hd criticalWeight (fun i => (criticalRootVariation hd i).1)
    (fun i => (criticalRootVariation hd i).2.1) hroot
  · intro i t
    change (∀ z ∈ DegreeDefsSpec.criticalSet univ _, DegreeDefsSpec.localDegree _ z = 2) ↔ _
    simp_rw [hroot i t, (criticalRootVariation hd i).2.2 t]
    constructor
    · intro h z hz
      rw [h z hz]
    · intro h z hz
      have hdeg := h z hz
      omega
  · intro i
    obtain ⟨Q, _, hQ⟩ := criticalDiscriminant_polynomial hd
    have hcrit (t : ClParamdefsSpec.rationalChartDomain i) :
        ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleCriticalLocus d ↔
        MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q ≠ 0 := by
      have he := hQ (normalizedPair i t.val)
      have qeq : MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q =
          ClDivisorSpec.projectiveDiscriminant (by omega : 2 ≤ 2 * d - 2)
            (RamSpec.binaryJacobian (normalizedPair i t.val)) := by
        simpa [normalizedPair] using he
      rw [qeq]
      exact (criticalDiscriminant_simple hd ⟨normalizedPair i t.val, t.property⟩).symm
    have he : {t : ClParamdefsSpec.rationalChartDomain i |
        ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleCriticalLocus d} =
        {t | MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q ≠ 0} :=
      Set.ext hcrit
    rw [he]
    exact isOpen_ne_fun ((normalizedPolynomial_differentiable i Q).continuous.comp
      continuous_subtype_val) continuous_const

theorem fixedRootCover : fixedRootCover_type := by
  intro d k hd hk
  have hpoint (i : ClParamdefsSpec.CoefficientIndex d)
      (t : ClParamdefsSpec.rationalChartDomain i) (z : S) :=
    (fixedRootVariation hd hk i).2.2 t z
  apply coverInRationalCharts (B := simpleFixedLocus d k)
    (R := fun f z => RatdefsSpec.ratIterate f k z = z) hd (fun i => fixedWeight i k) (fun i => (fixedRootVariation hd hk i).1)
    (fun i => (fixedRootVariation hd hk i).2.1) (fun i t z => (hpoint i t z).1)
  · intro i t
    change (∀ z, RatdefsSpec.ratIterate _ k z = z →
      ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate _ k) z ≠ 1) ↔ _
    constructor
    · intro h z hz
      have hn : ¬ 1 < fixedWeight i k t.val z := fun hmul =>
        let hm := (hpoint i t z).2.mp hmul
        h z hm.1 hm.2
      omega
    · intro h z hz hmul
      have h1 := h z ((hpoint i t z).1.mpr hz)
      have h2 := (hpoint i t z).2.mpr ⟨hz, hmul⟩
      omega
  · intro i
    obtain ⟨Q, _, hQ⟩ := fixedPointDiscriminant_polynomial hd k hk
    have hm : 2 ≤ d ^ k + 1 := by
      have := Nat.one_le_pow k d (by omega)
      omega
    have hfixed (t : ClParamdefsSpec.rationalChartDomain i) :
        ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleFixedLocus d k ↔
        MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q ≠ 0 := by
      have qeq : MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q =
          ClDivisorSpec.projectiveDiscriminant hm
            (ClDivisorSpec.fixedPointForm (ClDivisorSpec.homogeneousIterate (normalizedPair i t.val) k)) := by
        simpa [normalizedPair] using hQ (normalizedPair i t.val)
      rw [qeq]
      refine Iff.trans ?_ (not_congr (fixedPointDiscriminant_multiplier hd hk
        ⟨normalizedPair i t.val, t.property⟩)).symm
      dsimp [simpleFixedLocus]
      push Not
      rfl
    have he : {t : ClParamdefsSpec.rationalChartDomain i |
        ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleFixedLocus d k} =
        {t | MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q ≠ 0} :=
      Set.ext hfixed
    rw [he]
    exact isOpen_ne_fun ((normalizedPolynomial_differentiable i Q).continuous.comp
      continuous_subtype_val) continuous_const

end YeChenII
