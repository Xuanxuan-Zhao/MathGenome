import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.Quotientdense
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.EnMain
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
import Mathlib.Topology.UniformSpace.HeineCantor

import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.EnMain
noncomputable section

namespace YeChenII

open QuotientdenseSpec
open CyclesSpec (Cycle)
open ClHyperSpec (Hyperbolic)
open DiskSpec (S sphericalDist sphericalDistToSet)
open D12Complex.Mobius
open Function Set Filter
open scoped Topology

open private rat_localDegree_eq_one_of_injective from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Maps
open private holomorphic_id transition_metric density_pos from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs

private theorem conjugates_symm {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients}
    (h : Conjugates M f g) : Conjugates (inverseCoefficients M) g f := by
  obtain ⟨hl, hr⟩ := mobiusMap_inverse M h.1
  refine ⟨regular_inverseCoefficients M h.1, funext fun x => ?_⟩
  have he := congrFun h.2 (mobiusMap (inverseCoefficients M) x)
  simp only [comp_apply, hr x] at he
  simpa only [comp_apply, hl] using (congrArg (mobiusMap (inverseCoefficients M)) he).symm.trans (hl _)

theorem moduliClass_eq_iff_conditional : moduliClass_eq_iff_type := by
  intro d f g
  have hEquiv : Equivalence (@MobiusConjugate d) := by
    constructor
    · intro f
      exact ⟨1, by simp [Regular], by simp [mobiusMap_one]⟩
    · rintro f g ⟨M, hM⟩
      exact ⟨inverseCoefficients M, conjugates_symm hM⟩
    · rintro f g k ⟨M, hM⟩ ⟨N, hN⟩
      refine ⟨N * M, regular_mul N M hN.1 hM.1, ?_⟩
      rw [mobiusMap_mul N M hN.1 hM.1]
      funext x
      have hm := congrFun hM.2 x
      have hn := congrFun hN.2 (mobiusMap M x)
      simpa only [comp_apply] using (congrArg (mobiusMap N) hm).trans hn
  have h := hEquiv.eqvGen_iff (a := f) (b := g)
  exact ⟨fun he => h.mp (Quotient.exact he), fun he => Quotient.sound (h.mpr he)⟩

private theorem mobius_rat {M : Coefficients} (hM : Regular M) :
    ∃ r : Rat 1, r.val = mobiusMap M :=
  (degree_one_iff_mobius _).mpr ⟨M, hM, rfl⟩

private theorem rat_reindex {d e : ℕ} (h : d = e) (r : Rat d) :
    ∃ s : Rat e, s.val = r.val := by
  subst e
  exact ⟨r, rfl⟩

theorem mobius_conjugate_degree_conditional : mobius_conjugate_degree_type := by
  intro d f M hM
  obtain ⟨r, hr⟩ := mobius_rat hM
  obtain ⟨s, hs⟩ := mobius_rat (regular_inverseCoefficients M hM)
  obtain ⟨t, ht⟩ := rat_comp r f
  obtain ⟨u, hu⟩ := rat_comp t s
  have huv : u.val = mobiusMap M ∘ f.val ∘ mobiusMap (inverseCoefficients M) := by
    rw [hu, ht, hr, hs]
    rfl
  obtain ⟨v, hv⟩ := rat_reindex (show 1 * d * 1 = d by simp) u
  refine ⟨⟨v, hv.trans huv⟩, fun {e} g h => rat_degree_unique g v ?_⟩
  funext x
  have he := congrFun h.2 (mobiusMap (inverseCoefficients M) x)
  simpa only [hv, huv, comp_apply,
    (mobiusMap_inverse M hM).2 x] using he.symm

private theorem rat_componentwise_nonconstant {d : ℕ} (f : Rat d) :
    GermSpec.ComponentwiseNonconstant univ f.val := by
  intro x _ h
  apply rat_nonconstant f
  refine ⟨f.val x, funext fun y => h ?_⟩
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
  trivial

private theorem rat_comp_localDegree {d e : ℕ} (f : Rat d) (g : Rat e) (x : S) :
    localDegree (g.val ∘ f.val) x = localDegree f.val x * localDegree g.val (f.val x) :=
  Germs.degree_comp (M := .sphere) (N := .sphere) (P := .sphere)
    (rat_holomorphic f) (rat_holomorphic g) (mapsTo_univ _ _)
    (rat_componentwise_nonconstant f) (rat_componentwise_nonconstant g) (mem_univ x)

theorem mobius_conjugate_localDegree_conditional : mobius_conjugate_localDegree_type := by
  intro d e f g M h x
  obtain ⟨r, hr⟩ := mobius_rat h.1
  have hcomp : r.val ∘ f.val = g.val ∘ r.val := by rw [hr]; exact h.2
  have hreg (y : S) : localDegree r.val y = 1 :=
    rat_localDegree_eq_one_of_injective r ((rat_bijective_iff r).mpr rfl).1 y
  have he := congrArg (fun k => localDegree k x) hcomp
  change localDegree (r.val ∘ f.val) x = localDegree (g.val ∘ r.val) x at he
  rw [rat_comp_localDegree, rat_comp_localDegree, hreg, hreg, mul_one, one_mul, hr] at he
  exact he.symm

private theorem conjugates_iterates {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients}
    (h : Conjugates M f g) (n : ℕ) :
    Semiconj (mobiusMap M) (RatdefsSpec.ratIterate f n) (RatdefsSpec.ratIterate g n) :=
  Semiconj.iterate_right (fun x => congrFun h.2 x) n

private theorem conjugates_exactPeriod {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients}
    (h : Conjugates M f g) {p : ℕ} {x : S} (hp : DynSpec.HasExactPeriod f x p) :
    DynSpec.HasExactPeriod g (mobiusMap M x) p := by
  refine ⟨hp.1, (conjugates_iterates h p x).symm.trans (congrArg _ hp.2.1),
    fun m hm hmp he => hp.2.2 m hm hmp ?_⟩
  exact (mobiusMap_bijective M h.1).1 ((conjugates_iterates h m x).trans he)

private abbrev sphereNorm (f : S → S) (x : S) : ℝ :=
  GermSpec.derivativeNorm (M := .sphere) (N := .sphere) f x

private abbrev SphereHolomorphic (f : S → S) : Prop :=
  GermSpec.Holomorphic (M := .sphere) (N := .sphere) univ f

private theorem sphereNorm_comp {f g : S → S} (hf : SphereHolomorphic f)
    (hg : SphereHolomorphic g) (x : S) :
    sphereNorm (g ∘ f) x = sphereNorm g (f x) * sphereNorm f x :=
  Germs.derivative_norm_comp hf hg (mapsTo_univ _ _) (mem_univ x)

private theorem sphereNorm_fixed {f : S → S} (hf : SphereHolomorphic f) {x : S}
    (hx : f x = x) :
    sphereNorm f x =
      ‖deriv (GermSpec.coordinateMap (M := .sphere) (N := .sphere)
        (GermSpec.chosenChart .sphere x) (GermSpec.chosenChart .sphere x) f)
        (GermSpec.chart (GermSpec.chosenChart .sphere x) x)‖ := by
  let c := GermSpec.chosenChart .sphere x
  have hc := Germs.chart_valid .sphere x
  have he := Germs.derivative_norm_in_charts c c hf (mem_univ x) hc (by rw [hx]; exact hc)
  rw [hx, mul_div_cancel_right₀ _ (density_pos .sphere (GermSpec.chart c x)).ne'] at he
  exact he

private theorem sphereNorm_id (x : S) : sphereNorm id x = 1 := by
  let c := GermSpec.chosenChart .sphere x
  have hc := Germs.chart_valid .sphere x
  have h := transition_metric hc hc
  rw [sphereNorm_fixed holomorphic_id rfl]
  change ‖deriv (GermSpec.coordinateMap c c id) (GermSpec.chart c x)‖ = 1
  exact mul_right_cancel₀ (density_pos .sphere (GermSpec.chart c x)).ne' (h.trans (one_mul _).symm)

private theorem norm_conjugacy {f g : S → S} (hf : SphereHolomorphic f)
    (hg : SphereHolomorphic g) {M : Coefficients} (hM : Regular M)
    (h : mobiusMap M ∘ f = g ∘ mobiusMap M) {x : S} (hx : f x = x) :
    sphereNorm g (mobiusMap M x) = sphereNorm f x := by
  have hm := mobiusMap_biholomorphic M hM
  have hi : mobiusMap (inverseCoefficients M) ∘ mobiusMap M = id :=
    funext hm.2.2.1
  have hnonzero : sphereNorm (mobiusMap M) x ≠ 0 := by
    intro hz
    have hh := sphereNorm_comp hm.1 hm.2.1 x
    rw [hi, sphereNorm_id, hz, mul_zero] at hh
    exact one_ne_zero hh
  have he := congrArg (fun F => sphereNorm F x) h
  change sphereNorm (mobiusMap M ∘ f) x = sphereNorm (g ∘ mobiusMap M) x at he
  rw [sphereNorm_comp hf hm.1, sphereNorm_comp hm.1 hg, hx, mul_comm] at he
  exact (mul_right_cancel₀ hnonzero he).symm

private theorem iterate_holomorphic {d : ℕ} (f : Rat d) (n : ℕ) :
    SphereHolomorphic (RatdefsSpec.ratIterate f n) := by
  obtain ⟨r, hr⟩ := rat_iterate f n
  rw [← hr]
  exact rat_holomorphic r

private theorem period_step {d : ℕ} {f : Rat d} {x : S} {p : ℕ}
    (hp : DynSpec.HasExactPeriod f x (p + 1)) :
    DynSpec.HasExactPeriod f (f.val x) (p + 1) := by
  change 0 < p + 1 ∧ f.val^[p+1] (f.val x) = f.val x ∧
    ∀ m, 0 < m → m < p + 1 → f.val^[m] (f.val x) ≠ f.val x
  have hx : f.val^[p+1] x = x := hp.2.1
  refine ⟨hp.1, ((Commute.iterate_self f.val p.succ) x).trans (congrArg f.val hx), ?_⟩
  intro m hm hmp he
  apply hp.2.2 m hm hmp
  have hx' : f.val^[p] (f.val x) = x := hp.2.1
  change f.val^[m] x = x
  calc
    f.val^[m] x = f.val^[m] (f.val^[p] (f.val x)) := congrArg _ hx'.symm
    _ = f.val^[p] (f.val^[m] (f.val x)) := Commute.iterate_iterate_self f.val m p (f.val x)
    _ = x := (congrArg (f.val^[p]) he).trans hx'

private theorem norm_period_step {d : ℕ} {f : Rat d} {x : S} {p : ℕ}
    (hp : DynSpec.HasExactPeriod f x (p + 1)) :
    sphereNorm (RatdefsSpec.ratIterate f (p + 1)) (f.val x) = sphereNorm (RatdefsSpec.ratIterate f (p + 1)) x := by
  have hx : f.val^[p] (f.val x) = x := hp.2.1
  change sphereNorm (f.val^[p + 1]) (f.val x) = sphereNorm (f.val^[p + 1]) x
  have hiter : SphereHolomorphic (f.val^[p]) := iterate_holomorphic f p
  -- The two first-return derivatives have the same factors in opposite orders.
  conv_lhs => rw [iterate_succ']
  conv_rhs => rw [iterate_succ]
  rw [sphereNorm_comp hiter (rat_holomorphic f),
    sphereNorm_comp (rat_holomorphic f) hiter, hx, mul_comm]

private theorem period_orbit {d : ℕ} {f : Rat d} {x : S} {p : ℕ}
    (hp : DynSpec.HasExactPeriod f x p) (n : ℕ) :
    DynSpec.HasExactPeriod f (RatdefsSpec.ratIterate f n x) p ∧
      sphereNorm (RatdefsSpec.ratIterate f p) (RatdefsSpec.ratIterate f n x) = sphereNorm (RatdefsSpec.ratIterate f p) x := by
  cases p with
  | zero => exact (Nat.lt_irrefl 0 hp.1).elim
  | succ p =>
    induction n with
    | zero => exact ⟨hp, rfl⟩
    | succ n ih =>
      simpa only [RatdefsSpec.ratIterate, iterate_succ_apply'] using
        And.intro (period_step ih.1) ((norm_period_step ih.1).trans ih.2)

private theorem period_unique {d : ℕ} {f : Rat d} {x : S} {p q : ℕ}
    (hp : DynSpec.HasExactPeriod f x p) (hq : DynSpec.HasExactPeriod f x q) : p = q :=
  le_antisymm (le_of_not_gt fun h => hp.2.2 q hq.1 h hq.2.1)
    (le_of_not_gt fun h => hq.2.2 p hp.1 h hp.2.1)

private theorem norm_cycleMultiplier {d : ℕ} {f : Rat d} (C : Cycle f) {x : S} {p : ℕ}
    (hp : DynSpec.HasExactPeriod f x p) (hC : C.val = DynSpec.forwardOrbit f x) :
    ‖CyclesSpec.cycleMultiplier C‖ = sphereNorm (RatdefsSpec.ratIterate f p) x := by
  let a := C.property.choose
  let q := C.property.choose_spec.choose
  have ha : DynSpec.HasExactPeriod f a q := C.property.choose_spec.choose_spec.1
  have hac : a ∈ C.val := by
    rw [C.property.choose_spec.choose_spec.2]
    exact ⟨0, rfl⟩
  rw [hC] at hac
  obtain ⟨n, hn⟩ : ∃ n : ℕ, RatdefsSpec.ratIterate f n x = a := hac
  obtain ⟨hp', hnorm⟩ := period_orbit hp n
  rw [hn] at hp' hnorm
  have he := period_unique ha hp'
  change ‖CyclesSpec.returnMultiplier f a q‖ = _
  rw [he, ← hnorm, sphereNorm_fixed (iterate_holomorphic f p) hp'.2.1]
  rfl

private theorem mobius_continuous {M : Coefficients} (hM : Regular M) :
    Continuous (mobiusMap M) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((Germs.holomorphic_iff (M := .sphere) (N := .sphere) univ _).mp
      (mobiusMap_holomorphic M hM)).2 x (mem_univ x) |>.1

section Chordal

attribute [local instance] RatdefsSpec.chordalMetric

local instance : @CompactSpace S RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace := (Classical.choose_spec D12Complex.Chordal.chordal_metric).2.2.1

private theorem chordal_eq_dist (x y : S) : D12Complex.Chordal.chordal x y = dist x y :=
  ((Classical.choose_spec D12Complex.Chordal.chordal_metric).2.1 x y).symm

/-- The chordal and spherical distances give the same convergence to a nonempty set. -/
private theorem tends_to_cycle_set_iff {u : ℕ → S} {A : Set S} (hA : A.Nonempty) :
    Tendsto (fun n => sphericalDistToSet (u n) A) atTop (𝓝 0) ↔
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ y ∈ A, dist (u n) y < ε := by
  have hnonneg (x y : S) : 0 ≤ sphericalDist x y := by
    change 0 ≤ Real.arcsin (D12Complex.Chordal.chordal x y)
    rw [chordal_eq_dist]
    exact Real.arcsin_nonneg.mpr dist_nonneg
  have hb (x : S) : BddBelow (sphericalDist x '' A) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact hnonneg x y⟩
  have hp (x : S) : 0 ≤ sphericalDistToSet x A :=
    le_csInf (hA.image _) (by rintro _ ⟨y, _, rfl⟩; exact hnonneg x y)
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    have hpos : 0 < Real.arcsin ε := Real.arcsin_pos.mpr hε
    filter_upwards [h (Real.arcsin ε) hpos] with n hn
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hp _)] at hn
    obtain ⟨_, ⟨y, hy, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (hb (u n)) (hA.image _)).mp hn
    refine ⟨y, hy, lt_of_not_ge fun hge => hlt.not_ge ?_⟩
    change Real.arcsin ε ≤ Real.arcsin (D12Complex.Chordal.chordal (u n) y)
    rw [chordal_eq_dist]
    exact Real.arcsin_le_arcsin hge
  · intro h ε hε
    have hc : Tendsto Real.arcsin (𝓝 0) (𝓝 0) := by
      simpa only [Real.arcsin_zero] using Real.continuous_arcsin.tendsto (0 : ℝ)
    obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.mp ((Metric.tendsto_nhds.mp hc) ε hε)
    filter_upwards [h δ hδ] with n hn
    obtain ⟨y, hy, hdist⟩ := hn
    have hval := hsmall (show dist (dist (u n) y) 0 < δ by
      rwa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg])
    rw [Real.dist_0_eq_abs, abs_of_nonneg (hp _)]
    refine (csInf_le (hb (u n)) (mem_image_of_mem _ hy)).trans_lt ?_
    change Real.arcsin (D12Complex.Chordal.chordal (u n) y) < ε
    rw [chordal_eq_dist]
    exact (le_abs_self _).trans_lt (by simpa only [Real.dist_0_eq_abs] using hval)

private theorem tends_to_cycle_set_image {M : Coefficients} (hM : Regular M) {u : ℕ → S}
    {A : Set S} (hA : A.Nonempty)
    (h : Tendsto (fun n => sphericalDistToSet (u n) A) atTop (𝓝 0)) :
    Tendsto (fun n => sphericalDistToSet (mobiusMap M (u n)) (mobiusMap M '' A)) atTop (𝓝 0) := by
  have hc : @Continuous S S RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace
      RatdefsSpec.chordalMetric.toUniformSpace.toTopologicalSpace (mobiusMap M) := by
    rw [(Classical.choose_spec D12Complex.Chordal.chordal_metric).1]
    exact mobius_continuous hM
  rw [tends_to_cycle_set_iff (hA.image _)]
  intro ε hε
  obtain ⟨δ, hδ, hs⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hc) ε hε
  filter_upwards [(tends_to_cycle_set_iff hA).mp h δ hδ] with n hn
  obtain ⟨y, hy, hd⟩ := hn
  exact ⟨mobiusMap M y, mem_image_of_mem _ hy, hs hd⟩

end Chordal

theorem mobius_conjugate_cycle_conditional : mobius_conjugate_cycle_type := by
  intro d e f g M h C
  obtain ⟨a, p, hp, hC⟩ := C.property
  have hperiod := conjugates_exactPeriod h hp
  have horbit : mobiusMap M '' DynSpec.forwardOrbit f a =
      DynSpec.forwardOrbit g (mobiusMap M a) := by
    ext y
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, (conjugates_iterates h n a).symm⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, conjugates_iterates h n a⟩
  let D : Cycle g := ⟨mobiusMap M '' C.val, mobiusMap M a, p, hperiod, by
    change mobiusMap M '' C.val = DynSpec.forwardOrbit g (mobiusMap M a)
    rw [hC, horbit]⟩
  refine ⟨D, rfl, ?_, fun z => ?_⟩
  · have hD : D.val = DynSpec.forwardOrbit g (mobiusMap M a) := by
      change mobiusMap M '' C.val = _
      rw [hC, horbit]
    rw [norm_cycleMultiplier C hp hC, norm_cycleMultiplier D hperiod hD]
    exact norm_conjugacy (iterate_holomorphic f p) (iterate_holomorphic g p) h.1
      (funext (conjugates_iterates h p)) hp.2.1
  · have hne : C.val.Nonempty := ⟨a, by rw [hC]; exact ⟨0, rfl⟩⟩
    have hl (x : S) : mobiusMap (inverseCoefficients M) (mobiusMap M x) = x :=
      (mobiusMap_inverse M h.1).1 x
    have himage : mobiusMap (inverseCoefficients M) '' D.val = C.val := by
      change mobiusMap (inverseCoefficients M) '' (mobiusMap M '' C.val) = C.val
      rw [image_image, show (fun x => mobiusMap (inverseCoefficients M) (mobiusMap M x)) = id
        from funext hl, image_id]
    change Tendsto (fun n => sphericalDistToSet (RatdefsSpec.ratIterate g n (mobiusMap M z)) D.val) atTop (𝓝 0) ↔
      Tendsto (fun n => sphericalDistToSet (RatdefsSpec.ratIterate f n z) C.val) atTop (𝓝 0)
    simp only [← show ∀ n : ℕ, mobiusMap M (RatdefsSpec.ratIterate f n z) = RatdefsSpec.ratIterate g n (mobiusMap M z)
      from fun n => conjugates_iterates h n z]
    constructor
    · intro hz
      have hh := tends_to_cycle_set_image (regular_inverseCoefficients M h.1) (hne.image _) hz
      change Tendsto (fun n => sphericalDistToSet
        (mobiusMap (inverseCoefficients M) (mobiusMap M (RatdefsSpec.ratIterate f n z)))
        (mobiusMap (inverseCoefficients M) '' D.val)) atTop (𝓝 0) at hh
      simpa only [hl, himage] using hh
    · exact tends_to_cycle_set_image h.1 hne

private theorem hyperbolic_of_conjugacy {d e : ℕ} {f : Rat d} {g : Rat e} {M : Coefficients}
    (h : Conjugates M f g) (hf : Hyperbolic f) : Hyperbolic g := by
  intro y hy
  obtain ⟨x, rfl⟩ := (mobiusMap_bijective M h.1).2 y
  have hc := mobius_conjugate_localDegree_conditional h x
  have hx : x ∈ DegreeDefsSpec.criticalSet univ f.val := ⟨mem_univ x, hc ▸ hy.2⟩
  obtain ⟨C, hC, hlim⟩ := hf x hx
  obtain ⟨D, _, hnorm, htends⟩ := mobius_conjugate_cycle_conditional h C
  refine ⟨D, ?_, (htends x).mpr hlim⟩
  change ‖CyclesSpec.cycleMultiplier D‖ < 1
  rw [hnorm]
  exact hC

theorem mobius_conjugate_hyperbolic_conditional : mobius_conjugate_hyperbolic_type := by
  intro d e f g M h
  exact ⟨hyperbolic_of_conjugacy h, hyperbolic_of_conjugacy (conjugates_symm h)⟩

theorem hyperbolic_classes_dense_conditional
    (h : EnMainSpec.hyperbolic_open_and_dense_type) : hyperbolic_classes_dense_type := by
  intro d hd
  exact @Dense.quotient (Rat d) (conjugacySetoid d) (ratTopology d) _ (h d hd).2

end YeChenII

theorem _root_.«YeChenII».«hyperbolic_classes_dense» : _root_.«YeChenII».«QuotientdenseSpec».«hyperbolic_classes_dense_type» :=
  @_root_.«YeChenII».«hyperbolic_classes_dense_conditional» (@_root_.«YeChenII».«hyperbolic_open_and_dense»)
theorem _root_.«YeChenII».«mobius_conjugate_cycle» : _root_.«YeChenII».«QuotientdenseSpec».«mobius_conjugate_cycle_type» :=
  @_root_.«YeChenII».«mobius_conjugate_cycle_conditional»
theorem _root_.«YeChenII».«mobius_conjugate_degree» : _root_.«YeChenII».«QuotientdenseSpec».«mobius_conjugate_degree_type» :=
  @_root_.«YeChenII».«mobius_conjugate_degree_conditional»
theorem _root_.«YeChenII».«mobius_conjugate_hyperbolic» : _root_.«YeChenII».«QuotientdenseSpec».«mobius_conjugate_hyperbolic_type» :=
  @_root_.«YeChenII».«mobius_conjugate_hyperbolic_conditional»
theorem _root_.«YeChenII».«mobius_conjugate_localDegree» : _root_.«YeChenII».«QuotientdenseSpec».«mobius_conjugate_localDegree_type» :=
  @_root_.«YeChenII».«mobius_conjugate_localDegree_conditional»
theorem _root_.«YeChenII».«moduliClass_eq_iff» : _root_.«YeChenII».«QuotientdenseSpec».«moduliClass_eq_iff_type» :=
  @_root_.«YeChenII».«moduliClass_eq_iff_conditional»
