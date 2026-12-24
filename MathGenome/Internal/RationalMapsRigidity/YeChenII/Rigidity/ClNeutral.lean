import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClNeutral
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClBall
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRoots
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWeighted
import Mathlib.Dynamics.PeriodicPts.Defs
import Batteries.Tactic.OpenPrivate

noncomputable section

open Set Filter Metric Function D12Complex
open scoped Topology unitInterval

namespace YeChenII
open DiskSpec (S)
open GermSpec
open ClParamdefsSpec (ParameterSpace)

private abbrev sphereDerivativeNorm := derivativeNorm (M := .sphere) (N := .sphere)

open private holomorphic_id density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem iterateHolomorphic {d : ℕ} (f : RatdefsSpec.Rat d) (m : ℕ) :
    Holomorphic (M := .sphere) (N := .sphere) univ (f.val^[m]) := by
  obtain ⟨g, hg⟩ := rat_iterate f m
  change Holomorphic (M := .sphere) (N := .sphere) univ (RatdefsSpec.ratIterate f m)
  rw [← hg]
  exact rat_holomorphic g

private theorem fixedDerivativeNorm {f : S → S} {x : S}
    (hf : Holomorphic (M := .sphere) (N := .sphere) univ f)
    (hx : f x = x) (c : SphereCoordinate) (hc : x ∈ (sphereCoordinate c).source) :
    sphereDerivativeNorm f x = ‖deriv (fun z =>
      sphereCoordinate c (f ((sphereCoordinate c).symm z))) (sphereCoordinate c x)‖ := by
  have hd : f x ∈ (chart (M := .sphere) c).source := hx.symm ▸ hc
  have h := Germs.derivative_norm_in_charts (M := .sphere) (N := .sphere) c c hf (mem_univ x) hc hd
  rw [hx, mul_div_cancel_right₀ _ (density_pos .sphere (chart (M := .sphere) c x)).ne'] at h
  exact h

private theorem multiplierNorm {d m : ℕ} {f : RatdefsSpec.Rat d} {x : S}
    (hx : RatdefsSpec.ratIterate f m x = x) :
    ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f m) x‖ =
      sphereDerivativeNorm (f.val^[m]) x :=
  (fixedDerivativeNorm (iterateHolomorphic f m) hx _ (Germs.chart_valid .sphere x)).symm

private theorem sphereDerivativeNorm_comp {F G : S → S}
    (hF : Holomorphic (M := .sphere) (N := .sphere) univ F)
    (hG : Holomorphic (M := .sphere) (N := .sphere) univ G) (x : S) :
    sphereDerivativeNorm (G ∘ F) x = sphereDerivativeNorm G (F x) * sphereDerivativeNorm F x :=
  Germs.derivative_norm_comp hF hG (mapsTo_univ _ _) (mem_univ x)

private theorem derivativeNormIterateAtFixed {F : S → S}
    (hF : Holomorphic (M := .sphere) (N := .sphere) univ F)
    {x : S} (hx : F x = x) (n : ℕ) :
    sphereDerivativeNorm (F^[n]) x = sphereDerivativeNorm F x ^ n := by
  have hhol (j : ℕ) : Holomorphic (M := .sphere) (N := .sphere) univ (F^[j]) := by
    induction j with
    | zero => exact holomorphic_id
    | succ j ih =>
      rw [iterate_succ]
      exact Germs.holomorphic_comp hF ih (mapsTo_univ _ _)
  induction n with
  | zero =>
    rw [iterate_zero, pow_zero]
    let c := chosenChart .sphere x
    have hc := Germs.chart_valid .sphere x
    rw [fixedDerivativeNorm holomorphic_id rfl c hc]
    have he : (fun z => sphereCoordinate c (id ((sphereCoordinate c).symm z)))
        =ᶠ[𝓝 (sphereCoordinate c x)] id := by
      have ht : (sphereCoordinate c).target = univ := by cases c <;> rfl
      filter_upwards with z
      exact (sphereCoordinate c).right_inv (by simp [ht])
    rw [he.deriv_eq, deriv_id, norm_one]
  | succ n ih =>
    rw [iterate_succ, sphereDerivativeNorm_comp hF (hhol n) x,
      hx, ih, pow_succ]

private theorem exactPeriod_eq_minimalPeriod {d p : ℕ} {f : RatdefsSpec.Rat d} {x : S}
    (hp : DynSpec.HasExactPeriod f x p) : minimalPeriod f.val x = p := by
  have hret : IsPeriodicPt f.val p x := hp.2.1
  apply (hret.minimalPeriod_le hp.1).antisymm
  exact le_of_not_gt (fun hlt =>
    hp.2.2 _ (hret.minimalPeriod_pos hp.1) hlt iterate_minimalPeriod)

private theorem returnNorm_on_orbit {d p i : ℕ} (f : RatdefsSpec.Rat d) {a x : S}
    (hp : 0 < p) (ha : IsPeriodicPt f.val p a) (hi : f.val^[i] a = x) :
    sphereDerivativeNorm (f.val^[p]) x = sphereDerivativeNorm (f.val^[p]) a := by
  let k := i % p
  let l := p - k
  have hkl : k + l = p := Nat.add_sub_of_le (Nat.mod_lt _ hp).le
  have hlk : l + k = p := by omega
  have hkx : f.val^[k] a = x := (ha.iterate_mod_apply i).trans hi
  have hla : f.val^[l] x = a := by
    rw [← hkx, ← iterate_add_apply, hlk]
    exact ha.eq
  conv_lhs => rw [← hkl, iterate_add]
  conv_rhs => rw [← hlk, iterate_add]
  rw [sphereDerivativeNorm_comp (iterateHolomorphic f l) (iterateHolomorphic f k) x, hla,
    sphereDerivativeNorm_comp (iterateHolomorphic f k) (iterateHolomorphic f l) a, hkx, mul_comm]

private theorem attractingReturn_of_mem_cycle {d m : ℕ} {f : RatdefsSpec.Rat d}
    {C : CyclesSpec.Cycle f} (hC : CyclesSpec.IsAttractingCycle C) {x : S}
    (hx : x ∈ C.val) (hm : 1 ≤ m) (hfix : RatdefsSpec.ratIterate f m x = x) :
    ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f m) x‖ < 1 := by
  let a := C.property.choose
  let p := C.property.choose_spec.choose
  have hp := C.property.choose_spec.choose_spec.1
  have hset := C.property.choose_spec.choose_spec.2
  change DynSpec.HasExactPeriod f a p at hp
  change C.val = DynSpec.forwardOrbit f a at hset
  rw [hset] at hx
  obtain ⟨i, hi⟩ := hx
  change f.val^[i] a = x at hi
  have ha : IsPeriodicPt f.val p a := hp.2.1
  have hpx : minimalPeriod f.val x = p := by
    rw [← hi, minimalPeriod_apply_iterate (mk_mem_periodicPts hp.1 ha), exactPeriod_eq_minimalPeriod hp]
  have hmx : IsPeriodicPt f.val m x := hfix
  obtain ⟨j, hj⟩ := hmx.minimalPeriod_dvd
  rw [hpx] at hj
  have hj0 : j ≠ 0 := by intro h; simp [h] at hj; omega
  have hpa : sphereDerivativeNorm (f.val^[p]) a < 1 := by
    rw [← multiplierNorm (f := f) (m := p) ha.eq]
    exact hC
  have hpxfix : f.val^[p] x = x := by
    rw [← hi]
    exact (ha.apply_iterate i).eq
  have hsmall : ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f p) x‖ < 1 := by
    rwa [multiplierNorm (f := f) (m := p) hpxfix, returnNorm_on_orbit f hp.1 ha hi]
  rw [multiplierNorm hfix, hj, iterate_mul, derivativeNormIterateAtFixed
    (iterateHolomorphic f p) hpxfix j, ← multiplierNorm (f := f) (m := p) hpxfix]
  exact pow_lt_one₀ (norm_nonneg _) hsmall hj0

private theorem attractingReturn_marked {d m : ℕ} (B : ClBallSpec.ParameterBall d)
    (t : B.ball) {x : S} (hm : 1 ≤ m) (hx : RatdefsSpec.ratIterate (B.rat t) m x = x)
    (ha : ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (B.rat t) m) x‖ < 1) :
    ∃ j i, B.cyclePoint j i t.val = x := by
  let f := B.rat t
  let p := minimalPeriod f.val x
  have hret : IsPeriodicPt f.val m x := hx
  have hp := hret.minimalPeriod_pos (by omega)
  have hpfix : RatdefsSpec.ratIterate f p x = x := iterate_minimalPeriod
  have hpExact : DynSpec.HasExactPeriod f x p := by
    refine ⟨hp, hpfix, fun n hn hnp h => ?_⟩
    exact (not_le_of_gt hnp) (IsPeriodicPt.minimalPeriod_le hn h)
  let C : CyclesSpec.Cycle f := ⟨DynSpec.forwardOrbit f x, ⟨x, p, hpExact, rfl⟩⟩
  have hC : CyclesSpec.IsAttractingCycle C := by
    let a := C.property.choose
    let q := C.property.choose_spec.choose
    have hq := C.property.choose_spec.choose_spec.1
    have hset := C.property.choose_spec.choose_spec.2
    change DynSpec.HasExactPeriod f a q at hq
    change DynSpec.forwardOrbit f x = DynSpec.forwardOrbit f a at hset
    have hmem : a ∈ DynSpec.forwardOrbit f a := ⟨0, rfl⟩
    rw [← hset] at hmem
    obtain ⟨n, hn⟩ := hmem
    have hqa : IsPeriodicPt f.val q a := hq.2.1
    change f.val^[n] x = a at hn
    have hqp : q = p := by
      rw [← exactPeriod_eq_minimalPeriod hq, ← hn,
        minimalPeriod_apply_iterate (mk_mem_periodicPts (by omega) hret)]
    have hnorm := returnNorm_on_orbit f hp (isPeriodicPt_minimalPeriod f.val x) hn
    obtain ⟨j, hj⟩ := hret.minimalPeriod_dvd
    have hpow : sphereDerivativeNorm (f.val^[p]) x ^ j < 1 := by
      rw [multiplierNorm hx, show m = p * j from hj, iterate_mul,
        derivativeNormIterateAtFixed (iterateHolomorphic f p) hpfix] at ha
      exact ha
    have hsmall : sphereDerivativeNorm (f.val^[p]) x < 1 :=
      lt_of_not_ge (fun he => (not_le_of_gt hpow) (one_le_pow₀ he))
    change ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f q) a‖ < 1
    rwa [multiplierNorm (f := f) (m := q) hqa.eq, hqp, hnorm]
  obtain ⟨j, hj⟩ := B.cycle_exhaustive t C hC
  have hmem : x ∈ (B.cycle t j).val := by rw [hj]; exact ⟨0, rfl⟩
  rw [B.cycle_points t j] at hmem
  obtain ⟨i, hi⟩ := hmem
  exact ⟨j, i, hi⟩


open private iterateRepresentative iterateRepresentative_differentiable
  iterateRepresentative_agrees finiteChart_projective reciprocalChart_projective
  from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClProjective
open private holomorphicCoordinateDerivative from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClWeighted
open private chartTarget rootChart rootChart_equiv from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRoots
open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

private def chartNumerator (c : SphereCoordinate) (p : ℂ × ℂ) : ℂ :=
  match c with | .finite => p.1 | .reciprocal => p.2

private def chartDenominator (c : SphereCoordinate) (p : ℂ × ℂ) : ℂ :=
  match c with | .finite => p.2 | .reciprocal => p.1

private theorem projectiveChartDomain (c : SphereCoordinate) {p : ℂ × ℂ}
    (hp : p ≠ 0) (hc : RatdefsSpec.projectivePoint p.1 p.2 ∈ (sphereCoordinate c).source) :
    chartDenominator c p ≠ 0 := by
  cases c with
  | finite =>
    intro h
    exact hc (show RatdefsSpec.projectivePoint p.1 p.2 = D12Complex.sphereInfty from ite_eq_left h)
  | reciprocal =>
    intro h
    have hp₁ : p.1 = 0 := h
    have hp₂ : p.2 ≠ 0 := fun he => hp (Prod.ext hp₁ he)
    apply hc
    change RatdefsSpec.projectivePoint p.1 p.2 = D12Complex.sphereFinite 0
    simp [RatdefsSpec.projectivePoint, hp₁, hp₂, DiskSpec.sphereFinite]

private theorem projectiveChartQuotient (c : SphereCoordinate) {p : ℂ × ℂ}
    (hp : chartDenominator c p ≠ 0) :
    RatdefsSpec.projectivePoint p.1 p.2 ∈ (sphereCoordinate c).source ∧
      chartNumerator c p / chartDenominator c p =
        sphereCoordinate c (RatdefsSpec.projectivePoint p.1 p.2) := by
  cases c with
  | finite => exact ⟨(finiteChart_projective hp).1, (finiteChart_projective hp).2.symm⟩
  | reciprocal => exact ⟨(reciprocalChart_projective hp).1, (reciprocalChart_projective hp).2.symm⟩

private theorem jointReturnInChart {d : ℕ} (hd : 1 ≤ d)
    (i : ClParamdefsSpec.CoefficientIndex d) (m : ℕ) (c : SphereCoordinate)
    (t : ClParamdefsSpec.rationalChartDomain i) (a : ℂ)
    (ha : RatdefsSpec.ratIterate (ClParamdefsSpec.ratInCoefficientChart hd i t) m
      ((sphereCoordinate c).symm a) ∈ (sphereCoordinate c).source) :
    ∃ (U : Set (ParameterSpace (2 * d + 1))) (V : Set ℂ)
      (G : ParameterSpace (2 * d + 1) → ℂ → ℂ),
      IsOpen U ∧ IsOpen V ∧ t.val ∈ U ∧ a ∈ V ∧
      U ⊆ ClParamdefsSpec.rationalChartDomain i ∧
      DifferentiableOn ℂ (fun u : ParameterSpace (2 * d + 1) × ℂ => G u.1 u.2) (U ×ˢ V) ∧
      ∀ (s : ClParamdefsSpec.rationalChartDomain i), s.val ∈ U → ∀ v ∈ V,
        let y := RatdefsSpec.ratIterate (ClParamdefsSpec.ratInCoefficientChart hd i s) m
          ((sphereCoordinate c).symm v)
        y ∈ (sphereCoordinate c).source ∧ G s.val v = sphereCoordinate c y := by
  let g := iterateRepresentative i c m
  let num := chartNumerator c ∘ g
  let den := chartDenominator c ∘ g
  have hcn : Differentiable ℂ (chartNumerator c) := by
    cases c
    · exact differentiable_fst
    · exact differentiable_snd
  have hcd : Differentiable ℂ (chartDenominator c) := by
    cases c
    · exact differentiable_snd
    · exact differentiable_fst
  have hg := iterateRepresentative_differentiable i c m
  have hn := hcn.comp hg
  have hD := hcd.comp hg
  have hden : den (t.val,a) ≠ 0 := by
    have h := iterateRepresentative_agrees hd i c m t a
    have hh : RatdefsSpec.projectivePoint (g (t.val,a)).1 (g (t.val,a)).2 ∈
        (sphereCoordinate c).source :=
      (congrArg (fun z => z ∈ (sphereCoordinate c).source) h.2).mpr ha
    exact projectiveChartDomain c h.1 hh
  let W := (ClParamdefsSpec.rationalChartDomain i ×ˢ (univ : Set ℂ)) ∩ {u | den u ≠ 0}
  have hW : IsOpen W := ((rationalChartDomain_open hd i).prod isOpen_univ).inter
    (isOpen_ne_fun hD.continuous continuous_const)
  obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp
    (hW.mem_nhds (show (t.val, a) ∈ W from ⟨⟨t.property, trivial⟩, hden⟩))
  rw [← ball_prod_same] at hrW
  have hsub : ball t.val r ⊆ ClParamdefsSpec.rationalChartDomain i := fun s hs =>
    (hrW (a := (s,a)) ⟨hs, mem_ball_self hr⟩).1.1
  have hdiff : DifferentiableOn ℂ (fun u => num u / den u) (ball t.val r ×ˢ ball a r) := by
    intro u hu
    have hdv : den u ≠ 0 := (hrW hu).2
    have hinv := (differentiableAt_inv hdv).comp u hD.differentiableAt
    have hm' : DifferentiableAt ℂ (fun u => num u * (den u)⁻¹) u :=
      hn.differentiableAt.mul hinv
    simp only [div_eq_mul_inv]
    exact hm'.differentiableWithinAt
  let G : ParameterSpace (2 * d + 1) → ℂ → ℂ := fun s v => num (s,v) / den (s,v)
  have hdiff' : DifferentiableOn ℂ (fun u : ParameterSpace (2 * d + 1) × ℂ => G u.1 u.2)
      (ball t.val r ×ˢ ball a r) := hdiff
  refine ⟨ball t.val r, ball a r, G, isOpen_ball,
    isOpen_ball, mem_ball_self hr, mem_ball_self hr, hsub, hdiff', ?_⟩
  intro s hs v hv
  have he := (iterateRepresentative_agrees hd i c m s v).2
  have hh : chartDenominator c (g (s.val, v)) ≠ 0 := (hrW (a := (s.val,v)) ⟨hs, hv⟩).2
  have h := projectiveChartQuotient c hh
  exact ⟨(congrArg (fun z => z ∈ (sphereCoordinate c).source) he).mp h.1,
    h.2.trans (congrArg (sphereCoordinate c) he)⟩

private theorem sliceDifferentiable {n : ℕ} {U : Set (ParameterSpace n)}
    {V : Set ℂ} {G : ParameterSpace n → ℂ → ℂ}
    (hG : DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => G p.1 p.2) (U ×ˢ V))
    {t : ParameterSpace n} (ht : t ∈ U) : DifferentiableOn ℂ (G t) V := by
  have hmap : MapsTo (fun z : ℂ => (t, z)) V (U ×ˢ V) := fun _ hx => ⟨ht, hx⟩
  have hd : DifferentiableOn ℂ (fun z : ℂ => (t, z)) V := by fun_prop
  exact hG.comp hd hmap

private theorem reciprocalSum_eq_sum {G : ℂ → ℂ} {a : ℂ} {r : ℝ}
    (s : Finset ℂ) (hs : ∀ z, z ∈ s ↔ z ∈ ball a r ∧ G z = z) :
    ClWeightedSpec.reciprocalMultiplierSum G a r =
      ∑ z ∈ s, (analyticOrderNatAt (fun w => G w - w) z : ℂ) / deriv G z := by
  classical
  unfold ClWeightedSpec.reciprocalMultiplierSum
  rw [finsum_eq_sum_of_support_subset (s := s)]
  · exact Finset.sum_congr rfl fun z hz => ite_eq_left ((hs z).mp hz)
  · intro z hz
    by_contra h
    exact hz (ite_eq_right (fun h' => h ((hs z).mpr h')))

private theorem finiteOrder_positive {H : ℂ → ℂ} {z : ℂ} {k : ℕ}
    (hh : LocalZeroFactorization.HasFiniteOrder H z k) (hz : H z = 0) : 0 < k := by
  by_contra! hn
  have hk : k = 0 := by omega
  obtain ⟨g, _, hg, he⟩ := hh
  exact hg (by simpa [hk, hz] using (mem_of_mem_nhds he).symm)

/-- Rouché fixes the total multiplicity. The weighted sum attains its maximum
modulus at the central parameter, where all the multiplicity is at one point. -/
private theorem circleLocalNeutral {n : ℕ} {U : Set (ParameterSpace n)}
    {V : Set ℂ} {G : ParameterSpace n → ℂ → ℂ} {t₀ : ParameterSpace n} {a : ℂ} {r : ℝ}
    (hU : IsOpen U) (ht₀ : t₀ ∈ U) (hV : IsOpen V) (hr : 0 < r)
    (hcl : closedBall a r ⊆ V)
    (hG : DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => G p.1 p.2) (U ×ˢ V))
    (hfix : G t₀ a = a)
    (hunique : ∀ z ∈ closedBall a r, G t₀ z = z → z = a)
    (hunit : ‖deriv (G t₀) a‖ = 1)
    (hder : ∀ t ∈ U, ∀ z ∈ closedBall a r, deriv (G t) z ≠ 0)
    (hbound : ∀ t ∈ U, ∀ z ∈ ball a r, G t z = z → 1 ≤ ‖deriv (G t) z‖) :
    ∀ᶠ t in 𝓝 t₀, (∃ z ∈ ball a r, G t z = z) ∧
      ∀ z ∈ ball a r, G t z = z → ‖deriv (G t) z‖ = 1 := by
  classical
  let H : ParameterSpace n → ℂ → ℂ := fun t z => G t z - z
  have hH : DifferentiableOn ℂ (fun p : ParameterSpace n × ℂ => H p.1 p.2) (U ×ˢ V) :=
    hG.sub differentiableOn_snd
  have hsV := sphere_subset_closedBall.trans hcl
  have hboundary₀ (z : ℂ) (hz : z ∈ sphere a r) : H t₀ z ≠ 0 := by
    intro hz'
    have hza := hunique z (sphere_subset_closedBall hz) (sub_eq_zero.mp hz')
    subst z
    have he : (0 : ℝ) = r := by simpa only [mem_sphere, dist_self] using hz
    exact hr.ne' he.symm
  have hstrict : ∀ᶠ t in 𝓝 t₀, ∀ z ∈ sphere a r, ‖H t z - H t₀ z‖ < ‖H t₀ z‖ := by
    apply (isCompact_sphere a r).eventually_forall_of_forall_eventually
    intro z hz
    have hc := hH.continuousOn.continuousAt ((hU.prod hV).mem_nhds
      (show (t₀, z) ∈ U ×ˢ V from ⟨ht₀, hsV hz⟩))
    have hc' : ContinuousAt (fun p : ParameterSpace n × ℂ => H t₀ p.2) (t₀, z) :=
      ContinuousAt.comp (f := Prod.snd) (g := H t₀) (x := (t₀,z))
        ((sliceDifferentiable hH ht₀).continuousOn.continuousAt
          (hV.mem_nhds (hsV hz))) continuousAt_snd
    have hlt : ‖H t₀ z - H t₀ z‖ < ‖H t₀ z‖ := by
      rw [sub_self, norm_zero]
      exact norm_pos_iff.mpr (hboundary₀ z hz)
    exact (hc.sub hc').norm.eventually_lt hc'.norm hlt
  have hboth : ∀ᶠ t in 𝓝 t₀, t ∈ U ∧
      ∀ z ∈ sphere a r, ‖H t z - H t₀ z‖ < ‖H t₀ z‖ :=
    (show ∀ᶠ t in 𝓝 t₀, t ∈ U from hU.mem_nhds ht₀).and hstrict
  obtain ⟨ε, hε, hsmall⟩ := Metric.mem_nhds_iff.mp hboth
  let W := ball t₀ ε
  have hW : IsOpen W := isOpen_ball
  have htW : t₀ ∈ W := mem_ball_self hε
  have hWU : W ⊆ U := fun _ ht => (hsmall ht).1
  have hboundary (t : ParameterSpace n) (ht : t ∈ W) (z : ℂ) (hz : z ∈ sphere a r) :
      G t z ≠ z := by
    intro hh
    have h := (hsmall ht).2 z hz
    have hzero : H t z = 0 := sub_eq_zero.mpr hh
    simp [hzero] at h
  let N := analyticOrderNatAt (H t₀) a
  have hcounts (t : ParameterSpace n) (ht : t ∈ W) :
      ∃ s : Finset ℂ, (∀ z, z ∈ s ↔ z ∈ ball a r ∧ G t z = z) ∧
        (∑ z ∈ s, analyticOrderNatAt (H t) z) = N ∧
        (∀ z ∈ s, 0 < analyticOrderNatAt (H t) z) ∧ 0 < N := by
    obtain ⟨horders, s₀, s, hs₀, hs, hsum⟩ := D12Complex.Rouche.circle V a r (H t₀) (H t)
      hr ⟨hV, fun z hz => (sliceDifferentiable hH ht₀).differentiableAt (hV.mem_nhds hz)⟩
      ⟨hV, fun z hz => (sliceDifferentiable hH (hWU ht)).differentiableAt (hV.mem_nhds hz)⟩
      hcl (hsmall ht).2
    have hsingle : s₀ = {a} := by
      ext z
      rw [hs₀, Finset.mem_singleton]
      exact ⟨fun hz => hunique z (ball_subset_closedBall hz.1) (sub_eq_zero.mp hz.2),
        fun hz => by subst z; exact ⟨mem_ball_self hr, sub_eq_zero.mpr hfix⟩⟩
    rw [hsingle, Finset.sum_singleton] at hsum
    have hs' (z : ℂ) : z ∈ s ↔ z ∈ ball a r ∧ G t z = z := by
      rw [hs z, show H t z = 0 ↔ G t z = z from sub_eq_zero]
    refine ⟨s, hs', hsum.symm, ?_, finiteOrder_positive (horders a (mem_ball_self hr)).1
      (sub_eq_zero.mpr hfix)⟩
    intro z hz
    exact finiteOrder_positive (horders z ((hs z).mp hz).1).2 ((hs z).mp hz).2
  let A := fun t => ClWeightedSpec.reciprocalMultiplierSum (G t) a r
  have hA : DifferentiableOn ℂ A W :=
    weightedFixedPointHolomorphic hr hW hV hcl (hG.mono (prod_mono hWU Subset.rfl))
      (fun t ht => hder t (hWU ht)) hboundary
  have hA₀ : ‖A t₀‖ = N := by
    have hs (z : ℂ) : z ∈ ({a} : Finset ℂ) ↔ z ∈ ball a r ∧ G t₀ z = z := by
      rw [Finset.mem_singleton]
      exact ⟨fun h => by subst z; exact ⟨mem_ball_self hr, hfix⟩,
        fun h => hunique z (ball_subset_closedBall h.1) h.2⟩
    change ‖ClWeightedSpec.reciprocalMultiplierSum (G t₀) a r‖ = _
    rw [reciprocalSum_eq_sum {a} hs, Finset.sum_singleton, norm_div, hunit, div_one]
    simp [N, H]
  have hle (t : ParameterSpace n) (ht : t ∈ W) :
      ‖A t‖ ≤ N := by
    obtain ⟨s, hs, hsum, _, _⟩ := hcounts t ht
    have hterm (z : ℂ) (hz : z ∈ s) :
        ‖(analyticOrderNatAt (H t) z : ℂ) / deriv (G t) z‖ ≤
          (analyticOrderNatAt (H t) z : ℝ) := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_self (Nat.cast_nonneg _) (hbound t (hWU ht) z ((hs z).mp hz).1 ((hs z).mp hz).2)
    change ‖ClWeightedSpec.reciprocalMultiplierSum (G t) a r‖ ≤ _
    rw [reciprocalSum_eq_sum s hs]
    calc
      _ ≤ ∑ z ∈ s, ‖(analyticOrderNatAt (H t) z : ℂ) / deriv (G t) z‖ := norm_sum_le _ _
      _ ≤ ∑ z ∈ s, (analyticOrderNatAt (H t) z : ℝ) := Finset.sum_le_sum hterm
      _ = (N : ℝ) := by exact_mod_cast hsum
  have heq := parameterMaximum hW (convex_ball t₀ ε).isPreconnected htW hA
    (isMaxOn_iff.mpr fun t ht => by simpa only [Function.comp_apply, hA₀] using hle t ht)
  filter_upwards [hW.mem_nhds htW] with t ht
  obtain ⟨s, hs, hsum, hpos, hN⟩ := hcounts t ht
  have hnon : s.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.sum_empty] at hsum
    omega
  refine ⟨⟨hnon.choose, (hs _).mp hnon.choose_spec⟩, ?_⟩
  intro z hz hzf
  have hsZ := (hs z).mpr ⟨hz, hzf⟩
  have hb := hbound t (hWU ht) z hz hzf
  apply hb.antisymm'
  by_contra! hlt
  have hterm (w : ℂ) (hw : w ∈ s) :
      ‖(analyticOrderNatAt (H t) w : ℂ) / deriv (G t) w‖ ≤
        (analyticOrderNatAt (H t) w : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_le_self (Nat.cast_nonneg _) (hbound t (hWU ht) w ((hs w).mp hw).1 ((hs w).mp hw).2)
  have htZ : ‖(analyticOrderNatAt (H t) z : ℂ) / deriv (G t) z‖ <
      (analyticOrderNatAt (H t) z : ℝ) := by
    rw [norm_div, Complex.norm_natCast]
    exact div_lt_self (Nat.cast_pos.mpr (hpos z hsZ)) hlt
  have hlt' : ‖A t‖ < N := by
    change ‖ClWeightedSpec.reciprocalMultiplierSum (G t) a r‖ < _
    rw [reciprocalSum_eq_sum s hs]
    calc
      _ ≤ ∑ w ∈ s, ‖(analyticOrderNatAt (H t) w : ℂ) / deriv (G t) w‖ := norm_sum_le _ _
      _ < ∑ w ∈ s, (analyticOrderNatAt (H t) w : ℝ) :=
        Finset.sum_lt_sum hterm ⟨z, hsZ, htZ⟩
      _ = (N : ℝ) := by exact_mod_cast hsum
  exact hlt'.ne (by rw [heq ht, hA₀])


private theorem derivativeInReturnChart {d m : ℕ} (f : RatdefsSpec.Rat d)
    (c : SphereCoordinate) {V : Set ℂ} (hV : IsOpen V) {v : ℂ} (hv : v ∈ V)
    {G : ℂ → ℂ} (hG : ∀ w ∈ V,
      G w = sphereCoordinate c (RatdefsSpec.ratIterate f m ((sphereCoordinate c).symm w)))
    (hfix : RatdefsSpec.ratIterate f m ((sphereCoordinate c).symm v) =
      (sphereCoordinate c).symm v) :
    ‖deriv G v‖ = ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f m)
      ((sphereCoordinate c).symm v)‖ := by
  have ht (w : ℂ) : w ∈ (sphereCoordinate c).target := by rw [chartTarget]; trivial
  have he : G =ᶠ[𝓝 v] (fun w => sphereCoordinate c
      (RatdefsSpec.ratIterate f m ((sphereCoordinate c).symm w))) :=
    (show ∀ᶠ w in 𝓝 v, w ∈ V from hV.mem_nhds hv).mono (fun w hw => hG w hw)
  rw [he.deriv_eq, multiplierNorm hfix, fixedDerivativeNorm (iterateHolomorphic f m)
    hfix c ((sphereCoordinate c).map_target (ht v)), (sphereCoordinate c).right_inv (ht v)]
  rfl

private theorem continuousCoordinateInverse (c : SphereCoordinate) :
    Continuous ((sphereCoordinate c).symm : ℂ → S) := by
  rw [← rootChart_equiv c]
  apply continuous_iff_continuousAt.mpr
  intro v
  apply (rootChart c).continuousAt_symm
  rw [rootChart_equiv, chartTarget]
  trivial

/-- Isolate the neutral return in a closed chart disk that avoids the
marked attracting cycles. Its nearby cluster is nonempty and neutral. -/
private theorem neutralCluster {d m : ℕ} (B : ClBallSpec.ParameterBall d)
    (t₀ : B.ball) (hm : 1 ≤ m) {x : S}
    (hx : RatdefsSpec.ratIterate (B.rat t₀) m x = x)
    (hn : ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (B.rat t₀) m) x‖ = 1) :
    ∃ (c : SphereCoordinate) (a : ℂ) (r : ℝ)
      (U : Set (ParameterSpace (2 * d + 1))) (hUB : U ⊆ B.ball),
      IsOpen U ∧ t₀.val ∈ U ∧
      ∀ t : U,
        let f := B.rat ⟨t.val, hUB t.property⟩
        (∃ v ∈ ball a r, RatdefsSpec.ratIterate f m ((sphereCoordinate c).symm v) =
          (sphereCoordinate c).symm v) ∧
        ∀ v ∈ ball a r, RatdefsSpec.ratIterate f m ((sphereCoordinate c).symm v) =
          (sphereCoordinate c).symm v →
          ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate f m)
            ((sphereCoordinate c).symm v)‖ = 1 := by
  classical
  let f := B.rat t₀
  let c := chosenChart .sphere x
  let a := sphereCoordinate c x
  let C := sphereCoordinate c
  have hxs : x ∈ C.source := Germs.chart_valid .sphere x
  have htgt (v : ℂ) : v ∈ C.target := by rw [show C.target = univ from chartTarget c]; trivial
  have hxa : C.symm a = x := C.left_inv hxs
  have hd := B.degree_ge_two
  let tχ : ClParamdefsSpec.rationalChartDomain B.chart := ⟨t₀.val, B.ball_subset_chart t₀.property⟩
  have hbase : RatdefsSpec.ratIterate (ClParamdefsSpec.ratInCoefficientChart (by omega) B.chart tχ)
      m (C.symm a) ∈ C.source := by
    rw [hxa]
    exact hx.symm ▸ hxs
  obtain ⟨P, V, G, hP, hV, htP, haV, hPχ, hG, hcoord⟩ :=
    jointReturnInChart (by omega) B.chart m c tχ a hbase
  have hdiff := holomorphicCoordinateDerivative hP hV hG
  have hG₀ : G t₀.val a = a := by
    rw [(hcoord tχ htP a haV).2]
    change C (RatdefsSpec.ratIterate f m (C.symm a)) = a
    rw [hxa, show RatdefsSpec.ratIterate f m x = x from hx]
  have hnorm₀ : ‖deriv (G t₀.val) a‖ = 1 := by
    have hfix : RatdefsSpec.ratIterate f m (C.symm a) = C.symm a := by rwa [hxa]
    rw [derivativeInReturnChart f c hV haV (fun v hv => (hcoord tχ htP v hv).2)
      hfix, hxa]
    exact hn
  have hDnear : ∀ᶠ u : ParameterSpace (2 * d + 1) × ℂ in 𝓝 (t₀.val,a),
      deriv (G u.1) u.2 ≠ 0 := by
    apply (hdiff.continuousOn.continuousAt
      ((hP.prod hV).mem_nhds (show (t₀.val,a) ∈ P ×ˢ V from ⟨htP, haV⟩))).eventually_ne
    exact norm_ne_zero_iff.mp (by rw [hnorm₀]; exact one_ne_zero)
  have hF : {y : S | RatdefsSpec.ratIterate f m y = y}.Finite := by
    let t : ClParamdefsSpec.rationalChartDomain B.chart := tχ
    have h₁ := (fixedRootVariation hd hm B.chart).1.1 t
    apply h₁.subset
    intro y hy
    exact ((fixedRootVariation hd hm B.chart).2.2 t y).1.mpr hy
  let L := ⋃ j : Fin B.cycleCount, Set.range (fun i => B.cyclePoint j i t₀.val)
  have hL : L.Finite := Set.finite_iUnion (fun _ => Set.finite_range _)
  have hxL : x ∉ L := by
    intro hxL
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxL
    have hj' : x ∈ (B.cycle t₀ j).val :=
      (congrArg (fun A : Set S => x ∈ A) (B.cycle_points t₀ j)).mpr hj
    exact (attractingReturn_of_mem_cycle (B.cycle_attracting t₀ j) hj' hm hx).ne hn
  let K := ({y : S | RatdefsSpec.ratIterate f m y = y} \ {x}) ∪ L
  have hK : IsClosed K := ((hF.subset sdiff_subset).union hL).isClosed
  have hxK : x ∈ Kᶜ := by simp [K, hxL]
  have hcontC : Continuous (C.symm : ℂ → S) := continuousCoordinateInverse c
  have hnear : ∀ᶠ v in 𝓝 a, v ∈ V ∧ C.symm v ∈ Kᶜ := by
    have hpre : IsOpen (C.symm ⁻¹' Kᶜ) := hK.isOpen_compl.preimage hcontC
    exact (show ∀ᶠ v in 𝓝 a, v ∈ V from hV.mem_nhds haV).and
      (hpre.mem_nhds (show C.symm a ∈ Kᶜ by rwa [hxa]))
  obtain ⟨δ, hδ, hD⟩ := Metric.mem_nhds_iff.mp hDnear
  obtain ⟨r, hr, hrc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  let R := min r (δ / 2)
  have hR : 0 < R := lt_min hr (by positivity)
  have hRsub : closedBall a R ⊆ closedBall a r := closedBall_subset_closedBall (min_le_left _ _)
  have hRV : closedBall a R ⊆ V := fun _ hv => (hrc (hRsub hv)).1
  have hRδ : closedBall a R ⊆ ball a δ := fun v hv =>
    mem_ball.mpr ((mem_closedBall.mp hv).trans_lt ((min_le_right _ _).trans_lt (by linarith)))
  let D : Set S := C.symm '' closedBall a R
  have hDclosed : IsClosed D := ((isCompact_closedBall a R).image hcontC).isClosed
  have havoid₀ (j : Fin B.cycleCount) (i : Fin (B.period j)) : B.cyclePoint j i t₀.val ∈ Dᶜ := by
    rintro ⟨v, hv, he⟩
    exact (hrc (hRsub hv)).2 (Or.inr (Set.mem_iUnion.mpr ⟨j, i, he.symm⟩))
  have havoid : ∀ᶠ s in 𝓝 t₀.val, ∀ j i, B.cyclePoint j i s ∈ Dᶜ :=
    eventually_all.mpr fun j => eventually_all.mpr fun i =>
      ((parameterSphereContinuousAt (B.cycle_holomorphic j i) t₀.property).eventually
        (hDclosed.isOpen_compl.mem_nhds (havoid₀ j i)))
  have hfilters : ∀ᶠ s in 𝓝 t₀.val, (s ∈ P ∧ s ∈ B.ball ∧ s ∈ ball t₀.val δ) ∧
      ∀ j i, B.cyclePoint j i s ∈ Dᶜ := by
    apply Eventually.and _ havoid
    exact (show ∀ᶠ s in 𝓝 t₀.val, s ∈ P from hP.mem_nhds htP).and
      ((show ∀ᶠ s in 𝓝 t₀.val, s ∈ B.ball from isOpen_ball.mem_nhds t₀.property).and
        (isOpen_ball.mem_nhds (mem_ball_self hδ)))
  obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp hfilters
  let W := ball t₀.val ε
  have hW : IsOpen W := isOpen_ball
  have htW : t₀.val ∈ W := mem_ball_self hε
  have hWP : W ⊆ P := fun _ hs => (hεsub hs).1.1
  have hWB : W ⊆ B.ball := fun _ hs => (hεsub hs).1.2.1
  have heq (s : ParameterSpace (2 * d + 1)) (hs : s ∈ W) (v : ℂ) (hv : v ∈ V) :
      let F := RatdefsSpec.ratIterate (B.rat ⟨s, hWB hs⟩) m
      F (C.symm v) ∈ C.source ∧ G s v = C (F (C.symm v)) :=
    hcoord ⟨s, B.ball_subset_chart (hWB hs)⟩ (hWP hs) v hv
  have hfixiff (s : ParameterSpace (2 * d + 1)) (hs : s ∈ W) (v : ℂ) (hv : v ∈ V) :
      G s v = v ↔ RatdefsSpec.ratIterate (B.rat ⟨s, hWB hs⟩) m (C.symm v) = C.symm v := by
    obtain ⟨hsrc, hh⟩ := heq s hs v hv
    constructor
    · intro h
      rw [hh] at h
      exact (C.left_inv hsrc).symm.trans (congrArg C.symm h)
    · intro h
      rw [hh, h, C.right_inv (htgt v)]
  have huniq (v : ℂ) (hv : v ∈ closedBall a R) (hf : G t₀.val v = v) : v = a := by
    have hfx := (hfixiff t₀.val htW v (hRV hv)).mp hf
    have hh := (hrc (hRsub hv)).2
    have he : C.symm v = x := by
      by_contra! hne
      exact hh (Or.inl ⟨hfx, hne⟩)
    exact (C.right_inv (htgt v)).symm.trans (congrArg C he)
  have hnonzero (s : ParameterSpace (2 * d + 1)) (hs : s ∈ W) (v : ℂ)
      (hv : v ∈ closedBall a R) : deriv (G s) v ≠ 0 := by
    refine hD (a := (s,v)) ?_
    rw [← ball_prod_same]
    exact ⟨(hεsub hs).1.2.2, hRδ hv⟩
  have hnorm (s : ParameterSpace (2 * d + 1)) (hs : s ∈ W) (v : ℂ)
      (hv : v ∈ ball a R) (hf : G s v = v) :
      ‖deriv (G s) v‖ = ‖ClDivisorSpec.fixedPointMultiplier
        (RatdefsSpec.ratIterate (B.rat ⟨s, hWB hs⟩) m) (C.symm v)‖ :=
    derivativeInReturnChart _ c hV (hRV (ball_subset_closedBall hv))
      (fun w hw => (heq s hs w hw).2) ((hfixiff s hs v (hRV (ball_subset_closedBall hv))).mp hf)
  have hnotAttr (s : ParameterSpace (2 * d + 1)) (hs : s ∈ W) (v : ℂ)
      (hv : v ∈ ball a R) (hf : G s v = v) : 1 ≤ ‖deriv (G s) v‖ := by
    by_contra! ha
    rw [hnorm s hs v hv hf] at ha
    obtain ⟨j, i, hi⟩ := attractingReturn_marked B ⟨s, hWB hs⟩ hm
      ((hfixiff s hs v (hRV (ball_subset_closedBall hv))).mp hf) ha
    exact (hεsub hs).2 j i ⟨v, ball_subset_closedBall hv, hi.symm⟩
  have hloc := circleLocalNeutral hW htW hV hR hRV (hG.mono (prod_mono hWP Subset.rfl))
    hG₀ huniq hnorm₀ hnonzero hnotAttr
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp
    ((show ∀ᶠ s in 𝓝 t₀.val, s ∈ W from hW.mem_nhds htW).and hloc)
  refine ⟨c, a, R, ball t₀.val η, fun s hs => hWB (hsub hs).1,
    isOpen_ball, mem_ball_self hη, ?_⟩
  intro t
  obtain ⟨hs, ⟨v, hv, hfix⟩, hall⟩ := hsub t.property
  refine ⟨⟨v, hv, (hfixiff t.val hs v (hRV (ball_subset_closedBall hv))).mp hfix⟩, ?_⟩
  intro w hw hfixW
  have h := (hfixiff t.val hs w (hRV (ball_subset_closedBall hw))).mpr hfixW
  rw [← hnorm t.val hs w hw h]
  exact hall w hw h


attribute [local instance] RatdefsSpec.ratTopology

private abbrev simpleLocus := ClRootsSpec.simpleFixedLocus
private abbrev returnIncidence (d m : ℕ) :=
  {p : simpleLocus d m × S | RatdefsSpec.ratIterate p.1.val m p.2 = p.2}

private def powerMap {d : ℕ} (hd : 2 ≤ d) : RatdefsSpec.Rat d :=
  RatdefsSpec.representedRat (by omega) ⟨ClDivisorSpec.powerMapPair d, powerMapPair_admissible hd⟩

private theorem powerMap_not_neutral {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    {z : S} (hz : RatdefsSpec.ratIterate (powerMap hd) m z = z) :
    ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (powerMap hd) m) z‖ ≠ 1 := by
  classical
  have he := powerMap_iterate_multipliers hd hm (powerMapPair_admissible hd) z hz
  change ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (powerMap hd) m) z =
    (if z = DiskSpec.sphereFinite 0 ∨ z = DiskSpec.sphereInfty then 0 else (d ^ m : ℕ)) at he
  have hd' : 1 < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  rw [he]
  split
  · simp
  · rw [Complex.norm_natCast, Nat.cast_pow]
    exact (one_lt_pow₀ hd' (by omega)).ne'

private theorem simplePowerMap {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    powerMap hd ∈ simpleLocus d m := by
  intro z hz he
  exact powerMap_not_neutral hd hm hz (by rw [he, norm_one])

private theorem simple_discriminant_iff {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (M : RatdefsSpec.AdmissiblePair d) :
    RatdefsSpec.representedRat (by omega : 1 ≤ d) M ∈ simpleLocus d m ↔
      ClDivisorSpec.projectiveDiscriminant (by
        have := Nat.one_le_pow m d (by omega)
        omega : 2 ≤ d ^ m + 1)
        (ClDivisorSpec.fixedPointForm (ClDivisorSpec.homogeneousIterate M.val m)) ≠ 0 := by
  rw [ne_eq, fixedPointDiscriminant_multiplier hd hm M]
  push Not
  rfl

open private normalizedPolynomial_differentiable from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRoots

private theorem simpleFixedChartOpen {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (i : ClParamdefsSpec.CoefficientIndex d) :
    IsOpen {t : ClParamdefsSpec.rationalChartDomain i |
      ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleLocus d m} := by
  obtain ⟨Q, _, hQ⟩ := fixedPointDiscriminant_polynomial hd m hm
  have he : {t : ClParamdefsSpec.rationalChartDomain i |
      ClParamdefsSpec.ratInCoefficientChart (by omega) i t ∈ simpleLocus d m} =
      {t | MvPolynomial.eval (ClParamdefsSpec.normalizedCoefficients i t.val) Q ≠ 0} := by
    ext t
    have h := simple_discriminant_iff hd hm ⟨ClRootsSpec.normalizedPair i t.val, t.property⟩
    rw [← hQ (ClRootsSpec.normalizedPair i t.val)] at h
    simpa only [ClParamdefsSpec.ratInCoefficientChart, ClRootsSpec.normalizedPair, Equiv.apply_symm_apply, mem_ofPred_eq] using h
  rw [he]
  exact isOpen_ne_fun ((normalizedPolynomial_differentiable i Q).continuous.comp
    continuous_subtype_val) continuous_const

private theorem simpleFixedDensePath {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    Dense (simpleLocus d m) ∧ IsPathConnected (simpleLocus d m) := by
  obtain ⟨Q, hQhom, hQ⟩ := fixedPointDiscriminant_polynomial hd m hm
  obtain ⟨e, he⟩ := rat_coefficient_homeomorph hd
  let F : Fin 1 → MvPolynomial (ClParamdefsSpec.CoefficientIndex d) ℂ := fun _ => Q
  let W := ClProjectiveSpec.coefficientComplement F
  let D := (Subtype.val : ClProjectiveSpec.rationalCoefficientLocus d → _) ⁻¹' W
  have hhom : ∀ j, ∃ k, (F j).IsHomogeneous k := fun _ => hQhom
  have hmem (p : ClProjectiveSpec.rationalCoefficientLocus d) : e p ∈ simpleLocus d m ↔ p ∈ D := by
    rw [he p, simple_discriminant_iff hd hm, ← hQ ((ClParamdefsSpec.pairCoefficients d).symm p.val.rep)]
    change _ ↔ IsAdmissible _ ∧ ∀ j, MvPolynomial.eval p.val.rep (F j) ≠ 0
    rw [Equiv.apply_symm_apply]
    exact ⟨fun h => ⟨p.property, fun _ => h⟩, fun h => h.2 0⟩
  have hpower : e.symm (powerMap hd) ∈ D := (hmem _).mp (by
    rw [e.apply_symm_apply]
    exact simplePowerMap hd hm)
  have hWnon : W.Nonempty := ⟨(e.symm (powerMap hd)).val, hpower⟩
  have hD : Dense D := coefficientComplement_dense (by omega) F hhom hWnon
  have hpath : IsPathConnected W := by
    rw [isPathConnected_iff]
    exact ⟨hWnon, fun p hp q hq =>
      (coefficientComplement_by_lines (by omega) F hhom p hp q hq).mono inter_subset_left⟩
  have hpathD : IsPathConnected D := hpath.preimage_coe (fun _ hp => hp.1)
  have hDimage : e '' D = simpleLocus d m := by
    ext f
    exact ⟨fun ⟨p, hp, hf⟩ => hf ▸ (hmem p).mpr hp,
      fun hf => ⟨e.symm f, (hmem _).mp (by rw [e.apply_symm_apply]; exact hf), e.apply_symm_apply f⟩⟩
  rw [← hDimage]
  exact ⟨e.surjective.denseRange.dense_image e.continuous hD, hpathD.image e.continuous⟩


private def incidenceMultiplierNorm {d m : ℕ} (p : returnIncidence d m) : ℝ :=
  ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate p.val.1.val m) p.val.2‖

set_option maxHeartbeats 800000 in
private theorem localMultiplierFamily {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m)
    (p : returnIncidence d m) :
    ∃ (a : ParameterSpace (2 * d + 1)) (r : ℝ)
      (φ : ball a r → returnIncidence d m) (M : ParameterSpace (2 * d + 1) → ℂ),
      0 < r ∧ Continuous φ ∧ IsOpen (range φ) ∧ p ∈ range φ ∧
      DifferentiableOn ℂ M (ball a r) ∧ ∀ t, ‖M t.val‖ = incidenceMultiplierNorm (φ t) := by
  obtain ⟨i, t₀, ht₀⟩ := (rat_coefficient_charts hd).2.2 p.val.1.val
  let X := ClParamdefsSpec.rationalChartDomain i
  let F : X → RatdefsSpec.Rat d := ClParamdefsSpec.ratInCoefficientChart (by omega) i
  have ht₀' : F t₀ = p.val.1.val := ht₀
  have hF := (rat_coefficient_charts hd).2.1 i
  have hroot : RatdefsSpec.ratIterate (F t₀) m p.val.2 = p.val.2 := by rw [ht₀']; exact p.property
  have hadd := (fixedRootVariation hd hm i).2.2 t₀ p.val.2
  have hw : ClRootsSpec.fixedWeight i m t₀.val p.val.2 = 1 := by
    have hpos := hadd.1.mpr hroot
    have hle : ¬ 1 < ClRootsSpec.fixedWeight i m t₀.val p.val.2 := by
      intro h
      have he := (hadd.2.mp h).2
      change ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (F t₀) m) p.val.2 = 1 at he
      rw [ht₀'] at he
      exact p.val.1.property _ p.property he
    omega
  obtain ⟨c, V, W, g, hV, hW, htV, hVX, hsrc, hzW, _, hg₀, hg, hgW, hbranch⟩ :=
    (fixedRootVariation hd hm i).2.1.1 t₀ p.val.2 hw
  let C := sphereCoordinate c
  have hz : (C.symm (C p.val.2)) = p.val.2 := C.left_inv hsrc
  have ha : RatdefsSpec.ratIterate (F t₀) m (C.symm (C p.val.2)) ∈ C.source := by
    rw [hz, hroot]
    exact hsrc
  obtain ⟨P, J, G, hP, hJ, htP, hzJ, hPX, hG, hGcoord⟩ :=
    jointReturnInChart (by omega) i m c t₀ (C p.val.2) ha
  have hgJ : ∀ᶠ s in 𝓝 t₀.val, g s ∈ J :=
    (hg.continuousOn.continuousAt (hV.mem_nhds htV)).eventually
      (hJ.mem_nhds (hg₀.symm ▸ hzJ))
  let A : Set X := {t | F t ∈ simpleLocus d m}
  have hA : IsOpen A := simpleFixedChartOpen hd hm i
  have htA : t₀ ∈ A := by
    change F t₀ ∈ simpleLocus d m
    rw [ht₀']
    exact p.val.1.property
  obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp hA
  have htO : t₀.val ∈ O := show t₀ ∈ Subtype.val ⁻¹' O from hOeq.symm ▸ htA
  have hnear : ∀ᶠ s in 𝓝 t₀.val, (s ∈ V ∧ s ∈ P ∧ s ∈ O) ∧ g s ∈ J :=
    (show ∀ᶠ s in 𝓝 t₀.val, s ∈ V ∧ s ∈ P ∧ s ∈ O from
      (hV.inter (hP.inter hO)).mem_nhds ⟨htV, htP, htO⟩).and hgJ
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hnear
  let T := ball t₀.val r
  have hTV : T ⊆ V := fun _ hs => (hsub hs).1.1
  have hTP : T ⊆ P := fun _ hs => (hsub hs).1.2.1
  have hgTJ : MapsTo g T J := fun _ hs => (hsub hs).2
  let k : T → X := fun t => ⟨t.val, hVX (hTV t.property)⟩
  have hT : IsOpen T := isOpen_ball
  have hk : Topology.IsOpenEmbedding k := by
    apply Topology.IsOpenEmbedding.of_comp k
      ((rationalChartDomain_open (by omega) i).isOpenEmbedding_subtypeVal)
    exact hT.isOpenEmbedding_subtypeVal
  have hFk (t : T) : F (k t) ∈ simpleLocus d m := by
    change k t ∈ A
    rw [← hOeq]
    exact (hsub t.property).1.2.2
  let e : T → simpleLocus d m := fun t => ⟨F (k t), hFk t⟩
  have he₁ : Continuous e := (hF.continuous.comp hk.continuous).subtype_mk hFk
  have he₂ : IsOpen (range e) := by
    have hset : range e = Subtype.val ⁻¹' range (F ∘ k) := by
      ext y
      exact ⟨fun ⟨t, ht⟩ => ⟨t, congrArg Subtype.val ht⟩,
        fun ⟨t, ht⟩ => ⟨t, Subtype.ext ht⟩⟩
    rw [hset]
    exact (hF.comp hk).isOpen_range.preimage continuous_subtype_val
  have hfix (t : T) : RatdefsSpec.ratIterate (e t).val m (C.symm (g t.val)) =
      C.symm (g t.val) := by
    apply ((fixedRootVariation hd hm i).2.2 (k t) _).1.mp
    exact (hbranch t.val (hTV t.property) (g t.val) (hgW (hTV t.property))).mpr rfl
  let φ : T → returnIncidence d m := fun t => ⟨(e t, C.symm (g t.val)), hfix t⟩
  let M : ParameterSpace (2 * d + 1) → ℂ := fun s => deriv (G s) (g s)
  have hφ : Continuous φ := (he₁.prodMk ((continuousCoordinateInverse c).comp
    ((hg.mono hTV).continuousOn.domRestrict))).subtype_mk hfix
  let Y : Set S := C.source ∩ C ⁻¹' W
  have hY : IsOpen Y := by
    change IsOpen ((sphereCoordinate c).source ∩ (sphereCoordinate c) ⁻¹' W)
    rw [← rootChart_equiv c]
    exact (rootChart c).isOpen_inter_preimage hW
  have hYeq : range φ = (fun b : returnIncidence d m => b.val.1) ⁻¹' range e ∩
      (fun b : returnIncidence d m => b.val.2) ⁻¹' Y := by
    ext b
    constructor
    · rintro ⟨t, rfl⟩
      have hw' : g t.val ∈ C.target := by
        change g t.val ∈ (sphereCoordinate c).target
        rw [chartTarget]
        trivial
      refine ⟨mem_range_self _, C.map_target hw', ?_⟩
      change C (C.symm (g t.val)) ∈ W
      rw [C.right_inv hw']
      exact hgW (hTV t.property)
    · rintro ⟨⟨t, ht⟩, hb₁, hb₂⟩
      have hbc : C.symm (C b.val.2) = b.val.2 := C.left_inv hb₁
      have hbfix : RatdefsSpec.ratIterate (F (k t)) m b.val.2 = b.val.2 := by
        have h := congrArg Subtype.val ht
        change F (k t) = b.val.1.val at h
        rw [h]
        exact b.property
      have hrel := ((fixedRootVariation hd hm i).2.2 (k t) b.val.2).1.mpr hbfix
      have hbroot : ClRootsSpec.rootRelation (ClRootsSpec.fixedWeight i m) t.val
          (C.symm (C b.val.2)) := by rw [hbc]; exact hrel
      have hbg := (hbranch t.val (hTV t.property) (C b.val.2) hb₂).mp hbroot
      exact ⟨t, Subtype.ext (Prod.ext ht ((congrArg C.symm hbg).symm.trans hbc))⟩
  have hpφ : p ∈ range φ := by
    refine ⟨⟨t₀.val, mem_ball_self hr⟩, Subtype.ext (Prod.ext (Subtype.ext ht₀') ?_)⟩
    change C.symm (g t₀.val) = p.val.2
    rw [hg₀, hz]
  have hM : DifferentiableOn ℂ M T := by
    have hmap : MapsTo (fun s : ParameterSpace (2 * d + 1) => (s, g s)) T (P ×ˢ J) :=
      fun s hs => ⟨hTP hs, hgTJ hs⟩
    exact (holomorphicCoordinateDerivative hP hJ hG).comp
      (differentiableOn_id.prodMk (hg.mono hTV)) hmap
  refine ⟨t₀.val, r, φ, M, hr, hφ, ?_, hpφ, hM, ?_⟩
  · rw [hYeq]
    exact (he₂.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (hY.preimage (continuous_snd.comp continuous_subtype_val))
  · intro t
    exact derivativeInReturnChart (F (k t)) c hJ (hgTJ t.property)
      (fun v hv => (hGcoord (k t) (hTP t.property) v hv).2) (hfix t)


/-- A locally neutral sheet stays locally neutral at every limit point within
the simple incidence space, by the identity principle in a parameter chart. -/
private theorem persistentNeutralClopen {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    IsClopen (interior {p : returnIncidence d m | incidenceMultiplierNorm p = 1}) := by
  let E := {p : returnIncidence d m | incidenceMultiplierNorm p = 1}
  refine ⟨isClosed_of_closure_subset (fun p hp => ?_), isOpen_interior⟩
  obtain ⟨a, r, φ, M, hr, hφ, hopen, hmem, hM, hnorm⟩ := localMultiplierFamily hd hm p
  obtain ⟨q, ⟨t, ht⟩, hq⟩ := mem_closure_iff.mp hp (range φ) hopen hmem
  have hopen' : IsOpen (φ ⁻¹' interior E) := isOpen_interior.preimage hφ
  have hq' : t ∈ φ ⁻¹' interior E := by rw [mem_preimage, ht]; exact hq
  have hnorm' : ∀ᶠ s in 𝓝 t.val, ‖M s‖ = 1 := by
    obtain ⟨N, hN, hNo⟩ := isOpen_induced_iff.mp hopen'
    have htN' : t.val ∈ N := show t ∈ Subtype.val ⁻¹' N from hNo.symm ▸ hq'
    filter_upwards [hN.mem_nhds htN', isOpen_ball.mem_nhds t.property] with s hs hs'
    have hsub : φ (⟨s, hs'⟩ : ball a r) ∈ interior E := by
      change (⟨s, hs'⟩ : ball a r) ∈ φ ⁻¹' interior E
      rw [← hNo]
      exact hs
    rw [hnorm ⟨s, hs'⟩]
    have he : φ ⟨s, hs'⟩ ∈ E := interior_subset hsub
    exact he
  have hlocal : M =ᶠ[𝓝 t.val] fun _ => M t.val := by
    have he₁ := mem_of_mem_nhds hnorm'
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnorm'
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp
      (show ∀ᶠ s in 𝓝 t.val, s ∈ ball a r from isOpen_ball.mem_nhds t.property)
    let ρ := min δ ε
    have hρ : 0 < ρ := lt_min hδ hε
    have hρδ : ball t.val ρ ⊆ ball t.val δ := ball_subset_ball (min_le_left _ _)
    have hρε : ball t.val ρ ⊆ ball a r :=
      (ball_subset_ball (min_le_right _ _)).trans hεsub
    have heq := parameterMaximum isOpen_ball (convex_ball t.val ρ).isPreconnected
      (mem_ball_self hρ) (hM.mono hρε) (isMaxOn_iff.mpr fun s hs => by
        change ‖M s‖ ≤ ‖M t.val‖
        rw [he₁, show ‖M s‖ = 1 from hsub (hρδ hs)])
    exact (show ∀ᶠ s in 𝓝 t.val, s ∈ ball t.val ρ from
      isOpen_ball.mem_nhds (mem_ball_self hρ)).mono fun _ hs => heq hs
  have heq := parameterIdentity isOpen_ball (convex_ball a r).isPreconnected
    t.property hM (differentiableOn_const (M t.val)) hlocal
  apply interior_maximal _ hopen hmem
  rintro _ ⟨s, rfl⟩
  change incidenceMultiplierNorm (φ s) = 1
  rw [← hnorm s, heq s.property]
  exact (Filter.Eventually.self_of_nhds (p := fun u => ‖M u‖ = 1) hnorm')

private theorem noPersistentNeutral {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    interior {p : returnIncidence d m | incidenceMultiplierNorm p = 1} = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro p hp
  let pPower : simpleLocus d m := ⟨powerMap hd, simplePowerMap hd hm⟩
  have : PathConnectedSpace (simpleLocus d m) :=
    isPathConnected_iff_pathConnectedSpace.mp (simpleFixedDensePath hd hm).2
  obtain ⟨γ⟩ := PathConnectedSpace.joined p.val.1 pPower
  have hγ : RatdefsSpec.ratIterate (γ 0).val m p.val.2 = p.val.2 := by
    rw [γ.source]
    exact p.property
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := (fixedRootCover hd hm).2.2.2 γ.toContinuousMap p.val.2 hγ
  let Λ : I → returnIncidence d m := fun s => ⟨(γ s, g s), hg s⟩
  have hΛ : Continuous Λ := (γ.continuous.prodMk g.continuous).subtype_mk hg
  have h₀ : Λ 0 = p := Subtype.ext (Prod.ext γ.source hg₀)
  have hU := (persistentNeutralClopen hd hm).preimage hΛ
  have hAll := hU.eq_univ ⟨0, show Λ 0 ∈ _ by rw [h₀]; exact hp⟩
  have hmem₁ : Λ 1 ∈ interior {p : returnIncidence d m | incidenceMultiplierNorm p = 1} := by
    change (1 : I) ∈ Λ ⁻¹' interior {p : returnIncidence d m | incidenceMultiplierNorm p = 1}
    rw [hAll]
    trivial
  have h₁mem : Λ 1 ∈ {p : returnIncidence d m | incidenceMultiplierNorm p = 1} :=
    interior_subset hmem₁
  have h₁ : incidenceMultiplierNorm (Λ 1) = 1 := h₁mem
  have hg₁ : RatdefsSpec.ratIterate (powerMap hd) m (g 1) = g 1 := by
    have he := hg 1
    change RatdefsSpec.ratIterate (γ 1).val m (g 1) = g 1 at he
    rw [γ.target] at he
    exact he
  apply powerMap_not_neutral hd hm hg₁
  change ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate (γ 1).val m) (g 1)‖ = 1 at h₁
  rwa [γ.target] at h₁

/-- There are no neutral periodic points over the parameter ball. -/
theorem parameterBall_noNeutral : ClNeutralSpec.parameterBall_noNeutral_type := by
  intro d B t₀ m hm x hx hneutral
  obtain ⟨c, a, r, U, hUB, hU, htU, hcluster⟩ := neutralCluster B t₀ hm hx hneutral
  let F : U → RatdefsSpec.Rat d := fun t => B.rat ⟨t.val, hUB t.property⟩
  have hd := B.degree_ge_two
  let k : U → ClParamdefsSpec.rationalChartDomain B.chart :=
    fun t => ⟨t.val, B.ball_subset_chart (hUB t.property)⟩
  have hk : Topology.IsOpenEmbedding k := by
    apply Topology.IsOpenEmbedding.of_comp k
      ((rationalChartDomain_open (by omega) B.chart).isOpenEmbedding_subtypeVal)
    exact hU.isOpenEmbedding_subtypeVal
  have hF : Topology.IsOpenEmbedding F := ((rat_coefficient_charts hd).2.1 B.chart).comp hk
  obtain ⟨f, ⟨t, ht⟩, hf⟩ := (simpleFixedDensePath hd hm).1.inter_open_nonempty
    (range F) hF.isOpen_range ⟨F ⟨t₀.val, htU⟩, mem_range_self _⟩
  obtain ⟨⟨v, hv, hfix⟩, _⟩ := hcluster t
  let p : returnIncidence d m := ⟨(⟨F t, ht.symm ▸ hf⟩, (sphereCoordinate c).symm v), hfix⟩
  let Y := ClRootsSpec.chartDisk c a r
  have hY : IsOpen Y := by
    change IsOpen ((sphereCoordinate c).symm '' ball a r)
    rw [← rootChart_equiv c]
    apply (rootChart c).symm.isOpen_image_of_subset_source
    · exact isOpen_ball
    · change ball a r ⊆ (rootChart c).toPartialEquiv.target
      rw [rootChart_equiv, chartTarget]
      exact subset_univ _
  let Z := (fun q : returnIncidence d m => q.val.1.val) ⁻¹' range F ∩
    (fun q : returnIncidence d m => q.val.2) ⁻¹' Y
  have hZ : IsOpen Z := (hF.isOpen_range.preimage (by fun_prop)).inter
    (hY.preimage (by fun_prop))
  have hpZ : p ∈ Z := ⟨mem_range_self _, v, hv, rfl⟩
  have hZE : Z ⊆ {q : returnIncidence d m | incidenceMultiplierNorm q = 1} := by
    rintro q ⟨⟨s, hs⟩, w, hw, he⟩
    change F s = q.val.1.val at hs
    change (sphereCoordinate c).symm w = q.val.2 at he
    have hq := q.property
    change RatdefsSpec.ratIterate q.val.1.val m q.val.2 = q.val.2 at hq
    rw [← hs, ← he] at hq
    change ‖ClDivisorSpec.fixedPointMultiplier (RatdefsSpec.ratIterate q.val.1.val m) q.val.2‖ = 1
    rw [← hs, ← he]
    exact (hcluster s).2 w hw hq
  have hpin := interior_maximal hZE hZ hpZ
  rw [noPersistentNeutral hd hm] at hpin
  exact hpin

end YeChenII
