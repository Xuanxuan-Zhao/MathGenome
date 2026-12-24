import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Germs
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.DegreeDefs
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalMappingNormalForm
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch05.LocalHolomorphicInverse
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Topology.Connected.Clopen
import Batteries.Tactic.OpenPrivate

noncomputable section

namespace YeChenII.Germs

open Set Filter
open scoped Topology
open D12Complex GermSpec
open DiskSpec (sphericalDensity)

private def homeChart {M : Model} (c : M.Chart) : OpenPartialHomeomorph M.Point ℂ :=
  match M with
  | .plane => OpenPartialHomeomorph.refl ℂ
  | .sphere =>
    match c with
    | .finite =>
      ⟨⟨D12Complex.finiteChart, continuousOn_finiteCoordinate,
        continuous_sphereFinite.continuousOn⟩, finiteChart_homeomorph.1, finiteChart_homeomorph.2.1⟩
    | .reciprocal =>
      ⟨⟨D12Complex.infinityChart, continuousOn_infinityCoordinate,
        continuous_infinityParametrization.continuousOn⟩,
        infinityChart_homeomorph.1, infinityChart_homeomorph.2.1⟩

private theorem homeChart_equiv {M : Model} (c : M.Chart) :
    (homeChart c).toPartialEquiv = chart c := by
  cases M with
  | plane => rfl
  | sphere => cases c <;> rfl

private theorem chart_open {M : Model} (c : M.Chart) : IsOpen (chart c).source := by
  rw [← homeChart_equiv]
  exact (homeChart c).open_source

private theorem chart_continuous {M : Model} (c : M.Chart) {x : M.Point}
    (hx : x ∈ (chart c).source) : ContinuousAt (chart c) x := by
  rw [← homeChart_equiv] at hx ⊢
  exact (homeChart c).continuousAt hx

private theorem chart_inverse_continuous {M : Model} (c : M.Chart) {z : ℂ}
    (hz : z ∈ (chart c).target) : ContinuousAt (chart c).symm z := by
  rw [← homeChart_equiv] at hz ⊢
  exact (homeChart c).continuousAt_symm hz

private theorem chart_open_preimage {M : Model} (c : M.Chart) {V : Set ℂ}
    (hV : IsOpen V) : IsOpen ((chart c).source ∩ chart c ⁻¹' V) := by
  rw [← homeChart_equiv]
  exact (homeChart c).isOpen_inter_preimage hV

private theorem chart_inverse_open_preimage {M : Model} (c : M.Chart) {W : Set M.Point}
    (hW : IsOpen W) : IsOpen ((chart c).target ∩ (chart c).symm ⁻¹' W) := by
  rw [← homeChart_equiv]
  exact (homeChart c).isOpen_inter_preimage_symm hW

theorem chart_valid : chart_valid_type := by
  intro M x
  cases M with
  | plane => trivial
  | sphere =>
    by_cases hx : x = D12Complex.sphereInfty
    · rw [chosenChart, DegreeDefsSpec.degreeCoordinate, ite_eq_left hx]
      rw [hx]
      exact OnePoint.infty_ne_coe 0
    · rw [chosenChart, DegreeDefsSpec.degreeCoordinate, ite_eq_right hx]
      exact hx

private theorem coordinate_at {M N : Model} {c : M.Chart} {d : N.Chart}
    {f : M.Point → N.Point} {x : M.Point} (hx : x ∈ (chart c).source) :
    coordinateMap c d f (chart c x) = chart d (f x) := by
  simp only [coordinateMap, (chart c).left_inv hx]

private theorem analytic_germ {f : ℂ → ℂ} {z : ℂ} :
    HolomorphicGermAt f z ↔ AnalyticAt ℂ f z :=
  (holomorphicGermAt_iff_eventually f z).trans Complex.analyticAt_iff_eventually_differentiableAt.symm

theorem holomorphic_iff : holomorphic_iff_type := by
  intro M N U f
  cases M <;> cases N
  · change D12Complex.HolomorphicOn U f ↔ _
    refine ⟨fun h => ⟨h.1, fun x hx => ⟨(h.2 x hx).continuousAt, ?_⟩⟩, ?_⟩
    · intro c d hc hd
      exact ⟨U, hx, h⟩
    · rintro ⟨hU, h⟩
      exact ⟨hU, fun x hx => ((h x hx).2 () () trivial trivial).differentiableAt⟩
  · change D12Complex.PlaneSphereHolomorphicOn U f ↔ _
    refine ⟨fun h => ⟨h.1, fun x hx => ⟨(h.2 x hx).1, ?_⟩⟩, ?_⟩
    · intro c d hc hd
      exact ((planeSphereHolomorphicAt_iff_chart f x d hd).mp (h.2 x hx)).2
    · rintro ⟨hU, h⟩
      refine ⟨hU, fun x hx => ?_⟩
      let d := chosenChart .sphere (f x)
      have hd := chart_valid .sphere (f x)
      exact (planeSphereHolomorphicAt_iff_chart f x d hd).mpr
        ⟨(h x hx).1, (h x hx).2 () d trivial hd⟩
  · change D12Complex.SphereHolomorphicOn U (D12Complex.sphereFinite ∘ f) ↔ _
    have hfin (x : DiskSpec.S) : (D12Complex.sphereFinite ∘ f) x ∈
        (sphereCoordinate .finite).source := OnePoint.coe_ne_infty _
    have eqfin (c : SphereCoordinate) :
        (fun z => sphereCoordinate .finite
          ((D12Complex.sphereFinite ∘ f) ((sphereCoordinate c).symm z))) =
          coordinateMap (M := .sphere) (N := .plane) c () f := rfl
    refine ⟨fun h => ⟨h.1, fun x hx => ⟨?_, ?_⟩⟩, ?_⟩
    · have hc := chart_continuous (M := .sphere) .finite (hfin x)
      exact hc.comp (h.2 x hx).1
    · intro c d hc hd
      have hdEq : d = (show Model.plane.Chart from ()) := Subsingleton.elim _ _
      subst d
      simpa only [eqfin c, chart] using
        ((sphereHolomorphicAt_iff_charts _ x c .finite hc (hfin x)).mp (h.2 x hx)).2
    · rintro ⟨hU, h⟩
      refine ⟨hU, fun x hx => ?_⟩
      let c := chosenChart .sphere x
      have hc := chart_valid .sphere x
      apply (sphereHolomorphicAt_iff_charts _ x c .finite hc (hfin x)).mpr
      exact ⟨continuous_sphereFinite.continuousAt.comp (h x hx).1,
        eqfin c ▸ (h x hx).2 c () hc trivial⟩
  · change D12Complex.SphereHolomorphicOn U f ↔ _
    refine ⟨fun h => ⟨h.1, fun x hx => ⟨(h.2 x hx).1, ?_⟩⟩, ?_⟩
    · intro c d hc hd
      exact ((sphereHolomorphicAt_iff_charts f x c d hc hd).mp (h.2 x hx)).2
    · rintro ⟨hU, h⟩
      refine ⟨hU, fun x hx => ?_⟩
      let c := chosenChart .sphere x
      let d := chosenChart .sphere (f x)
      have hc := chart_valid .sphere x
      have hd := chart_valid .sphere (f x)
      exact (sphereHolomorphicAt_iff_charts f x c d hc hd).mpr
        ⟨(h x hx).1, (h x hx).2 c d hc hd⟩

private theorem holomorphic_restrict {M N : Model} {U V : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) (hV : IsOpen V) (hVU : V ⊆ U) :
    Holomorphic V f := by
  rw [holomorphic_iff] at hf ⊢
  exact ⟨hV, fun x hx => hf.2 x (hVU hx)⟩

private theorem eventually_comp_coordinates {M N P : Model} {c : M.Chart}
    {d : N.Chart} {e : P.Chart} {f : M.Point → N.Point} {g : N.Point → P.Point}
    {x : M.Point} (hf : ContinuousAt f x) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source) :
    coordinateMap c e (g ∘ f) =ᶠ[𝓝 (chart c x)] coordinateMap d e g ∘ coordinateMap c d f := by
  have hi := chart_inverse_continuous c ((chart c).map_source hc)
  have hcomp : ContinuousAt (f ∘ (chart c).symm) (chart c x) :=
    hf.comp_of_eq hi ((chart c).left_inv hc)
  have hm : Tendsto (f ∘ (chart c).symm) (𝓝 (chart c x)) (𝓝 (f x)) := by
    simpa only [Function.comp_apply, (chart c).left_inv hc] using hcomp.tendsto
  filter_upwards [hm ((chart_open d).mem_nhds hd)] with z hz
  exact congrArg (fun y => chart e (g y)) ((chart d).left_inv hz).symm

theorem holomorphic_comp : holomorphic_comp_type := by
  intro M N P U V f g hf hg hmap
  rw [holomorphic_iff] at hf hg ⊢
  refine ⟨hf.1, fun x hx => ⟨(hg.2 _ (hmap hx)).1.comp (hf.2 x hx).1, ?_⟩⟩
  intro c e hc he
  let d := chosenChart N (f x)
  have hd := chart_valid N (f x)
  have hfa := (hf.2 x hx).2 c d hc hd
  have hga := (hg.2 _ (hmap hx)).2 d e hd he
  rw [← coordinate_at (d := d) (f := f) hc] at hga
  exact (hga.comp hfa).congr (eventually_comp_coordinates (hf.2 x hx).1 hc hd).symm

theorem holomorphic_const : holomorphic_const_type := by
  intro M N U y hU
  rw [holomorphic_iff]
  exact ⟨hU, fun x hx => ⟨continuousAt_const, fun c d hc hd =>
    analytic_germ.mpr (analyticAt_const (v := chart d y))⟩⟩

theorem bounded_removable : bounded_removable_type :=
  D12Complex.SingularityGrowth.bounded_removable

theorem plane_scalar_bridge : plane_scalar_bridge_type :=
  D12Complex.plane_scalar_sphere_bridge

theorem sphere_scalar_bridge : sphere_scalar_bridge_type :=
  D12Complex.sphere_scalar_sphere_bridge


private theorem coordinate_holomorphic {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hf : Holomorphic U f) (c : M.Chart) (d : N.Chart) :
    D12Complex.HolomorphicOn
      ((chart c).target ∩ (chart c).symm ⁻¹' (U ∩ f ⁻¹' (chart d).source))
      (coordinateMap c d f) := by
  have h := (holomorphic_iff U f).mp hf
  have hOpen : IsOpen (U ∩ f ⁻¹' (chart d).source) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    exact inter_mem (h.1.mem_nhds hx.1)
      ((h.2 x hx.1).1 ((chart_open d).mem_nhds hx.2))
  refine ⟨chart_inverse_open_preimage c hOpen, fun z hz => ?_⟩
  have hg := (h.2 _ hz.2.1).2 c d ((chart c).map_target hz.1) hz.2.2
  rw [(chart c).right_inv hz.1] at hg
  exact hg.differentiableAt

private theorem eq_germ_of_frequent {M N : Model} {U : Set M.Point}
    {f g : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f)
    (hg : Holomorphic U g) (hx : x ∈ U)
    (he : ∃ᶠ y in 𝓝[≠] x, f y = g y) : f =ᶠ[𝓝 x] g := by
  have hfx := ((holomorphic_iff U f).mp hf).2 x hx
  have hgx := ((holomorphic_iff U g).mp hg).2 x hx
  have hval : f x = g x := by
    by_contra hn
    exact he (((hfx.1.ne_iff_eventually_ne hgx.1).mp hn).filter_mono nhdsWithin_le_nhds)
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  have hdg : g x ∈ (chart d).source := hval ▸ hd
  have hfa := analytic_germ.mp (hfx.2 c d hc hd)
  have hga := analytic_germ.mp (hgx.2 c d hc hdg)
  have hfreq : ∃ᶠ z in 𝓝[≠] chart c x, coordinateMap c d f z = coordinateMap c d g z := by
    have hm : Tendsto (chart c) (𝓝[≠] x) (𝓝[≠] chart c x) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (chart_continuous c hc).continuousWithinAt
      · filter_upwards [(show ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source from nhdsWithin_le_nhds ((chart_open c).mem_nhds hc)),
          self_mem_nhdsWithin] with y hy hyne
        exact fun hEq => hyne ((chart c).injOn hy hc hEq)
    refine Filter.Frequently.filter_mono (f := map (chart c) (𝓝[≠] x)) ?_ hm
    rw [frequently_map]
    exact (he.and_eventually
      (show ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source from
        nhdsWithin_le_nhds ((chart_open c).mem_nhds hc))).mono
      fun y hy => (coordinate_at hy.2).trans ((congrArg (chart d) hy.1).trans
        (coordinate_at hy.2).symm)
  have hcoord := (hfa.frequently_eq_iff_eventually_eq hga).mp hfreq
  filter_upwards [(chart_continuous c hc) hcoord, (chart_open c).mem_nhds hc,
    hfx.1 ((chart_open d).mem_nhds hd), hgx.1 ((chart_open d).mem_nhds hdg)] with y hy hcy hfy hgy
  apply (chart d).injOn hfy hgy
  change coordinateMap c d f (chart c y) = coordinateMap c d g (chart c y) at hy
  rwa [coordinate_at hcy, coordinate_at hcy] at hy

private theorem identity_of_germ {M N : Model} {U V : Set M.Point}
    {f g : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f)
    (hg : Holomorphic U g) (hV : IsPreconnected V) (hVU : V ⊆ U) (hx : x ∈ V)
    (he : f =ᶠ[𝓝 x] g) : EqOn f g V := by
  let W := {y ∈ U | f =ᶠ[𝓝 y] g}
  have hWo : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    exact inter_mem (((holomorphic_iff U f).mp hf).1.mem_nhds hy.1)
      (eventually_eventually_nhds.mpr hy.2)
  have hWU : V ⊆ W := by
    apply hV.subset_of_closure_inter_subset hWo ⟨x, hx, hVU hx, he⟩
    intro y hy
    by_cases hyW : y ∈ W
    · exact hyW
    have hd : W \ {y} = W := sdiff_eq_left.mpr (by simpa using hyW)
    have hfreq := mem_closure_ne_iff_frequently_within.mp (hd ▸ hy.1)
    exact ⟨hVU hy.2, eq_germ_of_frequent hf hg (hVU hy.2) (hfreq.mono fun z hz => hz.2.self_of_nhds)⟩
  exact fun y hy => (hWU hy).2.self_of_nhds

theorem identity : identity_type := by
  intro M N U A f g x hf hg hU hAU hx hacc he
  apply identity_of_germ hf hg hU Subset.rfl hx
  exact eq_germ_of_frequent hf hg hx ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun y hy => he hy)

theorem removable : removable_type := by
  intro M N U f x hU hx hf hcont
  rw [holomorphic_iff] at hf ⊢
  refine ⟨hU, fun y hy => ?_⟩
  by_cases hne : y ≠ x
  · exact hf.2 y ⟨hy, hne⟩
  have hyx : y = x := not_ne_iff.mp hne
  subst y
  refine ⟨hcont, fun c d hc hd => analytic_germ.mpr ?_⟩
  have hi := chart_inverse_continuous c ((chart c).map_source hc)
  have hcomp : ContinuousAt (f ∘ (chart c).symm) (chart c x) :=
    hcont.comp_of_eq hi ((chart c).left_inv hc)
  have hm : Tendsto (f ∘ (chart c).symm) (𝓝 (chart c x)) (𝓝 (f x)) := by
    simpa only [Function.comp_apply, (chart c).left_inv hc] using hcomp.tendsto
  have htarget : IsOpen (chart c).target := by
    rw [← homeChart_equiv]
    exact (homeChart c).open_target
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _
    ((chart_continuous d hd).comp_of_eq hcomp (by
      change f ((chart c).symm (chart c x)) = f x
      rw [(chart c).left_inv hc]))
  apply eventually_nhdsWithin_iff.mpr
  filter_upwards [htarget.mem_nhds ((chart c).map_source hc),
    hi (show U ∈ 𝓝 ((chart c).symm (chart c x)) by rw [(chart c).left_inv hc]; exact hU.mem_nhds hx),
    hm ((chart_open d).mem_nhds hd)] with z hz hzu hzd hne
  have hzx : (chart c).symm z ≠ x := by
    intro he
    exact hne (((chart c).right_inv hz).symm.trans (congrArg (chart c) he))
  have hh := (hf.2 _ ⟨hzu, hzx⟩).2 c d ((chart c).map_target hz) hzd
  rw [(chart c).right_inv hz] at hh
  exact hh.differentiableAt


private theorem holomorphic_id {M : Model} : Holomorphic (M := M) (N := M) univ id := by
  rw [holomorphic_iff]
  refine ⟨isOpen_univ, fun x _ => ⟨continuousAt_id, fun c d hc hd => ?_⟩⟩
  cases M with
  | plane => exact analytic_germ.mpr analyticAt_id
  | sphere => exact sphereCoordinate_transition c d x hc hd

private theorem coordinate_degree_comp {M N P : Model} {c : M.Chart}
    {d : N.Chart} {e : P.Chart} {f : M.Point → N.Point} {g : N.Point → P.Point}
    {x : M.Point} (hf : ContinuousAt f x) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source)
    (hfa : HolomorphicGermAt (coordinateMap c d f) (chart c x))
    (hga : HolomorphicGermAt (coordinateMap d e g) (chart d (f x))) :
    DegreeDefsSpec.localDegreeIn (chart c) (chart e) (g ∘ f) x =
      DegreeDefsSpec.localDegreeIn (chart d) (chart e) g (f x) *
      DegreeDefsSpec.localDegreeIn (chart c) (chart d) f x := by
  let F := coordinateMap c d f
  let G := coordinateMap d e g
  have hF : F (chart c x) = chart d (f x) := coordinate_at hc
  have ha : AnalyticAt ℂ (fun z => G z - chart e (g (f x))) (F (chart c x)) := by
    rw [hF]
    exact (analytic_germ.mp hga).sub analyticAt_const
  unfold DegreeDefsSpec.localDegreeIn analyticOrderNatAt
  change (analyticOrderAt (fun z => coordinateMap c e (g ∘ f) z - chart e (g (f x)))
    (chart c x)).toNat = _
  rw [analyticOrderAt_congr ((eventually_comp_coordinates hf hc hd).mono
    (fun z hz => congrArg (fun w => w - chart e (g (f x))) hz))]
  change (analyticOrderAt ((fun z => G z - chart e (g (f x))) ∘ F) (chart c x)).toNat = _
  rw [ha.analyticOrderAt_comp (analytic_germ.mp hfa), hF, ENat.toNat_mul]
  rfl

private theorem coordinate_degree_id {M : Model} {c d : M.Chart} {x : M.Point}
    (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source) :
    DegreeDefsSpec.localDegreeIn (chart c) (chart d) id x = 1 := by
  have hL := ((holomorphic_iff univ (id : M.Point → M.Point)).mp holomorphic_id).2 x trivial
  have h := coordinate_degree_comp (f := id) (g := id) continuousAt_id hc hd
    (hL.2 c d hc hd) (hL.2 d c hd hc)
  have hself : DegreeDefsSpec.localDegreeIn (chart c) (chart c) id x = 1 := by
    unfold DegreeDefsSpec.localDegreeIn analyticOrderNatAt
    have htar : IsOpen (chart c).target := by
      rw [← homeChart_equiv]
      exact (homeChart c).open_target
    rw [analyticOrderAt_congr (g := fun z => (z - chart c x) ^ 1) ?_]
    · simp
    · filter_upwards [htar.mem_nhds ((chart c).map_source hc)] with z hz
      simpa only [pow_one, id_eq] using congrArg (fun w => w - chart c x) ((chart c).right_inv hz)
  change DegreeDefsSpec.localDegreeIn (chart c) (chart c) id x = _ at h
  rw [hself] at h
  exact Nat.eq_one_of_dvd_one ⟨_, h.trans (Nat.mul_comm _ _)⟩

theorem degree_in_charts : degree_in_charts_type := by
  intro M N U f x c d hf hx hc hd
  let c' := chosenChart M x
  let d' := chosenChart N (f x)
  have hc' := chart_valid M x
  have hd' := chart_valid N (f x)
  have h := ((holomorphic_iff U f).mp hf).2 x hx
  have hm := ((holomorphic_iff univ (id : M.Point → M.Point)).mp holomorphic_id).2 x trivial
  have hn := ((holomorphic_iff univ (id : N.Point → N.Point)).mp holomorphic_id).2 (f x) trivial
  have hs := coordinate_degree_comp (f := id) (g := f) continuousAt_id hc hc'
    (hm.2 c c' hc hc') (h.2 c' d hc' hd)
  rw [coordinate_degree_id hc hc', mul_one] at hs
  have ht := coordinate_degree_comp (f := f) (g := id) h.1 hc' hd
    (h.2 c' d hc' hd) (hn.2 d d' hd hd')
  rw [coordinate_degree_id hd hd', one_mul] at ht
  exact hs.trans ht.symm

theorem degree_comp : degree_comp_type := by
  intro M N P U V f g x hf hg hmap _ _ hx
  let c := chosenChart M x
  let d := chosenChart N (f x)
  let e := chosenChart P (g (f x))
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  have he := chart_valid P (g (f x))
  have h := ((holomorphic_iff U f).mp hf).2 x hx
  have k := ((holomorphic_iff V g).mp hg).2 (f x) (hmap hx)
  change DegreeDefsSpec.localDegreeIn (chart c) (chart e) (g ∘ f) x = _
  rw [coordinate_degree_comp h.1 hc hd (h.2 c d hc hd) (k.2 d e hd he)]
  exact Nat.mul_comm _ _


private theorem coordinate_not_constant {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f)
    (hn : ComponentwiseNonconstant U f) (hx : x ∈ U)
    {c : M.Chart} {d : N.Chart} (hc : x ∈ (chart c).source) (hd : f x ∈ (chart d).source) :
    ¬ (∀ᶠ z in 𝓝 (chart c x), coordinateMap c d f z = coordinateMap c d f (chart c x)) := by
  intro h
  have hAt := ((holomorphic_iff U f).mp hf).2 x hx
  have hcst : Holomorphic U (fun _ => f x) :=
    holomorphic_const U (f x) ((holomorphic_iff U f).mp hf).1
  apply hn x hx
  apply identity_of_germ hf hcst isPreconnected_connectedComponentIn
    (connectedComponentIn_subset U x) (mem_connectedComponentIn hx)
  filter_upwards [(chart_continuous c hc) h, (chart_open c).mem_nhds hc,
    hAt.1 ((chart_open d).mem_nhds hd)] with y hy hyc hyd
  apply (chart d).injOn hyd hd
  change coordinateMap c d f (chart c y) = coordinateMap c d f (chart c x) at hy
  rwa [coordinate_at hyc, coordinate_at hc] at hy

private theorem coordinate_order {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} {x : M.Point} (hf : Holomorphic U f)
    (hn : ComponentwiseNonconstant U f) (hx : x ∈ U)
    {c : M.Chart} {d : N.Chart} (hc : x ∈ (chart c).source) (hd : f x ∈ (chart d).source) :
    analyticOrderAt (fun z => coordinateMap c d f z - coordinateMap c d f (chart c x))
      (chart c x) = (degree f x : ℕ∞) ∧ 0 < degree f x := by
  let F := coordinateMap c d f
  let a := chart c x
  have ha := ((holomorphic_iff U f).mp hf).2 x hx
  have hAna : AnalyticAt ℂ (fun z => F z - F a) a :=
    (analytic_germ.mp (ha.2 c d hc hd)).sub analyticAt_const
  have htop : analyticOrderAt (fun z => F z - F a) a ≠ ⊤ := by
    intro ht
    exact coordinate_not_constant hf hn hx hc hd
      ((analyticOrderAt_eq_top.mp ht).mono fun z hz => sub_eq_zero.mp hz)
  have hdeg := degree_in_charts c d hf hx hc hd
  unfold DegreeDefsSpec.localDegreeIn at hdeg
  rw [← coordinate_at (d := d) (f := f) hc] at hdeg
  change analyticOrderNatAt (fun z => F z - F a) a = degree f x at hdeg
  refine ⟨?_, ?_⟩
  · rw [← hdeg]
    exact (ENat.natCast_toNat htop).symm
  · rw [← hdeg, analyticOrderNatAt]
    exact ENat.toNat_pos (hAna.analyticOrderAt_ne_zero.mpr (sub_self _)) htop

theorem power_normal_form : power_normal_form_type := by
  intro M N U f x c d hf hn hx hc hd
  let W := (chart c).target ∩ (chart c).symm ⁻¹' (U ∩ f ⁻¹' (chart d).source)
  have hxW : chart c x ∈ W := by
    refine ⟨(chart c).map_source hc, ?_⟩
    simpa only [mem_preimage, (chart c).left_inv hc] using
      (show x ∈ U ∩ f ⁻¹' (chart d).source from ⟨hx, hd⟩)
  obtain ⟨m, hm, r, hr, V, φ, ψ, ha, hVW, hpair, hcenter, hpow, himg, hcount, hfiber, horder⟩ :=
    LocalMappingNormalForm.local_mapping_normal_form W (coordinateMap c d f) (chart c x)
      (coordinate_holomorphic hf c d) hxW (coordinate_not_constant hf hn hx hc hd)
  have hdegree : m = degree f x :=
    ENat.natCast_inj.mp (horder.symm.trans (coordinate_order hf hn hx hc hd).1)
  subst m
  rw [coordinate_at hc] at hpow himg hcount hfiber
  exact ⟨r, V, φ, ψ, hr, hm, ha, hVW, hpair, hcenter, hpow, himg, hcount, hfiber⟩

theorem derivative_order : derivative_order_type := by
  intro M N U f x c d hf hn hx hc hd
  have ha := analytic_germ.mp (((holomorphic_iff U f).mp hf).2 x hx |>.2 c d hc hd)
  obtain ⟨horder, hpos⟩ := coordinate_order hf hn hx hc hd
  let F := coordinateMap c d f
  let a := chart c x
  have hsub : AnalyticAt ℂ (fun z => F z - F a) a := ha.sub analyticAt_const
  have hord : analyticOrderAt (deriv F) a = ((degree f x - 1 : ℕ) : ℕ∞) := by
    have h' := horder
    have hnat : degree f x = (degree f x - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hcast : (degree f x : ℕ∞) = ((degree f x - 1 : ℕ) : ℕ∞) + 1 := by exact_mod_cast hnat
    rw [hcast] at h' 
    have hz := (analyticOrderAt_deriv_eq_iff hsub (sub_self (F a))).mp h'
    simpa only [deriv_sub_const_fun] using hz
  refine ⟨hord, ?_⟩
  change (x ∈ U ∧ 1 < degree f x) ↔ deriv F a = 0
  rw [and_iff_right hx, ← ha.deriv.analyticOrderAt_ne_zero, hord]
  rw [← ENat.natCast_zero, Ne, ENat.natCast_inj]
  omega


private theorem chart_target_open {M : Model} (c : M.Chart) : IsOpen (chart c).target := by
  rw [← homeChart_equiv]
  exact (homeChart c).open_target

private theorem chart_nhdsNE {M : Model} (c : M.Chart) {x : M.Point}
    (hc : x ∈ (chart c).source) :
    Tendsto (chart c) (𝓝[≠] x) (𝓝[≠] chart c x) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (chart_continuous c hc).continuousWithinAt
  · filter_upwards [
      (show ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source from
        nhdsWithin_le_nhds ((chart_open c).mem_nhds hc)),
      self_mem_nhdsWithin] with y hy hyne
    exact fun he => hyne ((chart c).injOn hy hc he)

local instance (M : Model) : SecondCountableTopology M.Point := by
  cases M with
  | plane => exact inferInstanceAs (SecondCountableTopology ℂ)
  | sphere =>
    let : Countable SphereCoordinate :=
      Function.Injective.countable (f := fun
        | .finite => false
        | .reciprocal => true) (by intro a b h; cases a <;> cases b <;> simp_all)
    let (c : SphereCoordinate) : SecondCountableTopology (homeChart (M := .sphere) c).source :=
      (homeChart (M := .sphere) c).secondCountableTopology_source
    apply TopologicalSpace.secondCountableTopology_of_countable_cover
      (fun (c : SphereCoordinate) => (homeChart (M := .sphere) c).open_source)
    refine eq_univ_of_forall fun x => mem_iUnion.mpr ⟨chosenChart .sphere x, ?_⟩
    rw [homeChart_equiv]
    exact chart_valid .sphere x

theorem open_image : open_image_type := by
  intro M N U W f hf hn hW hWU
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  have hfW := holomorphic_restrict hf hW hWU
  let D := (chart c).target ∩ (chart c).symm ⁻¹' (W ∩ f ⁻¹' (chart d).source)
  have hxa : chart c x ∈ D := by
    exact ⟨(chart c).map_source hc, by
      change (chart c).symm (chart c x) ∈ W ∩ f ⁻¹' (chart d).source
      rw [(chart c).left_inv hc]; exact ⟨hx, hd⟩⟩
  obtain ⟨m, hm, r, hr, A, φ, ψ, ha, hAD, hpair, hcenter, hpow, himage, _⟩ :=
    LocalMappingNormalForm.local_mapping_normal_form D (coordinateMap c d f) (chart c x)
      (coordinate_holomorphic hfW c d) hxa (coordinate_not_constant hf hn (hWU hx) hc hd)
  rw [coordinate_at hc] at himage
  have hneighborhood := (chart_open_preimage d Metric.isOpen_ball).mem_nhds
    (show f x ∈ (chart d).source ∩ chart d ⁻¹' Metric.ball (chart d (f x)) (r ^ m) from
      ⟨hd, Metric.mem_ball_self (pow_pos hr m)⟩)
  apply Filter.mem_of_superset hneighborhood
  intro y hy
  obtain ⟨z, hz, he⟩ := (show chart d y ∈ coordinateMap c d f '' A from himage ▸ hy.2)
  exact ⟨(chart c).symm z, (hAD hz).2.1, (chart d).injOn (hAD hz).2.2 hy.1 he⟩

theorem discrete_fibers : discrete_fibers_type := by
  intro M N U f y hf hn
  have hD : IsDiscrete {x ∈ U | f x = y} := by
    apply isDiscrete_iff_discreteTopology.mpr
    apply discreteTopology_of_noAccPts
    intro x hx hacc
    have hc := holomorphic_const U y ((holomorphic_iff U f).mp hf).1
    apply hn x hx.1
    have he := eq_germ_of_frequent hf hc hx.1
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun z hz => hz.2)
    rw [hx.2]
    exact identity_of_germ hf hc isPreconnected_connectedComponentIn
      (connectedComponentIn_subset U x) (mem_connectedComponentIn hx.1) he
  exact ⟨hD, (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hD⟩

theorem discrete_critical : discrete_critical_type := by
  intro M N U f hf hn
  have hD : IsDiscrete (criticalPoints U f) := by
    apply isDiscrete_iff_discreteTopology.mpr
    apply discreteTopology_of_noAccPts
    intro x hx hacc
    let c := chosenChart M x
    let d := chosenChart N (f x)
    have hc := chart_valid M x
    have hd := chart_valid N (f x)
    have hAt := ((holomorphic_iff U f).mp hf).2 x hx.1
    have ha := (analytic_germ.mp (hAt.2 c d hc hd)).deriv
    have hfreq : ∃ᶠ z in 𝓝[≠] chart c x, deriv (coordinateMap c d f) z = 0 := by
      apply Filter.Frequently.filter_mono (f := map (chart c) (𝓝[≠] x)) _ (chart_nhdsNE c hc)
      rw [frequently_map]
      have hcNear : ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source :=
        nhdsWithin_le_nhds ((chart_open c).mem_nhds hc)
      have hdNear : ∀ᶠ y in 𝓝[≠] x, f y ∈ (chart d).source :=
        nhdsWithin_le_nhds (hAt.1 ((chart_open d).mem_nhds hd))
      exact (((accPt_iff_frequently_nhdsNE.mp hacc).and_eventually hcNear).and_eventually hdNear).mono
        fun y hy => (derivative_order c d hf hn hy.1.1.1 hy.1.2 hy.2).2.mp hy.1.1
    have hz := analyticOrderAt_eq_top.mpr (ha.frequently_zero_iff_eventually_zero.mp hfreq)
    rw [(derivative_order c d hf hn hx.1 hc hd).1] at hz
    exact ENat.natCast_ne_top _ hz
  exact ⟨hD, (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hD⟩


private theorem holomorphic_of_charts {M N : Model} {U : Set M.Point}
    {f : M.Point → N.Point} (hU : IsOpen U)
    (h : ∀ x ∈ U, ContinuousAt f x ∧ ∃ (c : M.Chart) (d : N.Chart),
      x ∈ (chart c).source ∧ f x ∈ (chart d).source ∧
      HolomorphicGermAt (coordinateMap c d f) (chart c x)) : Holomorphic U f := by
  cases M <;> cases N
  · exact ⟨hU, fun x hx => by
      obtain ⟨_, c, d, _, _, H⟩ := h x hx
      exact H.differentiableAt⟩
  · exact ⟨hU, fun x hx => by
      obtain ⟨H, c, d, _, hd, Hf⟩ := h x hx
      exact ⟨H, d, hd, Hf⟩⟩
  · change D12Complex.SphereHolomorphicOn U (D12Complex.sphereFinite ∘ f)
    refine ⟨hU, fun x hx => ?_⟩
    obtain ⟨H, c, d, hc, _, Hf⟩ := h x hx
    exact ⟨continuous_sphereFinite.continuousAt.comp H, c, .finite, hc,
      OnePoint.coe_ne_infty _, Hf⟩
  · exact ⟨hU, h⟩

theorem local_inverse : local_inverse_type := by
  intro M N U f x hf hx hdeg
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  let F := coordinateMap c d f
  let a := chart c x
  have hFa : F a = chart d (f x) := coordinate_at hc
  let D := (chart c).target ∩ (chart c).symm ⁻¹' (U ∩ f ⁻¹' (chart d).source)
  have haD : a ∈ D := by
    refine ⟨(chart c).map_source hc, ?_⟩
    change (chart c).symm (chart c x) ∈ U ∩ f ⁻¹' (chart d).source
    rw [(chart c).left_inv hc]
    exact ⟨hx, hd⟩
  have hD := coordinate_holomorphic hf c d
  have hA := analytic_germ.mp (((holomorphic_iff U f).mp hf).2 x hx |>.2 c d hc hd)
  have horder : analyticOrderAt (fun z => F z - F a) a = 1 := by
    have hnat : analyticOrderNatAt (fun z => F z - F a) a = 1 := by
      change DegreeDefsSpec.localDegreeIn (chart c) (chart d) f x = 1 at hdeg
      rwa [DegreeDefsSpec.localDegreeIn, ← hFa] at hdeg
    have htop : analyticOrderAt (fun z => F z - F a) a ≠ ⊤ := by
      intro ht
      simp [analyticOrderNatAt, ht] at hnat
    simpa only [hnat, Nat.cast_one] using (Nat.cast_analyticOrderNatAt htop).symm
  have hne : deriv F a ≠ 0 := by
    have hsub : AnalyticAt ℂ (fun z => F z - F a) a := hA.sub analyticAt_const
    have ht := (analyticOrderAt_deriv_eq_iff (n := 0) hsub
      (sub_self (F a))).mp (by simpa using horder)
    rw [deriv_sub_const_fun, Nat.cast_zero, hA.deriv.analyticOrderAt_eq_zero] at ht
    exact ht
  obtain ⟨A, B, G, ha, hb, hAD, hpair, _, _⟩ :=
    LocalHolomorphicInverse.local_holomorphic_inverse D F a hD haD hne
  let W := (chart c).source ∩ chart c ⁻¹' A
  let V := (chart d).source ∩ chart d ⁻¹' B
  let g : N.Point → M.Point := fun y => (chart c).symm (G (chart d y))
  have hWU : W ⊆ U := by
    intro z hz
    have h := (hAD hz.2).2.1
    simpa only [mem_preimage, (chart c).left_inv hz.1] using h
  have hWo : IsOpen W := chart_open_preimage c hpair.1.1
  have hVo : IsOpen V := chart_open_preimage d hpair.2.1.1
  have hGmap : MapsTo g V W := by
    intro y hy
    have hGA := hpair.2.2.2.1 hy.2
    have hct := (hAD hGA).1
    exact ⟨(chart c).map_target hct, by
      change chart c ((chart c).symm (G (chart d y))) ∈ A
      rwa [(chart c).right_inv hct]⟩
  have hfxV : f x ∈ V := ⟨hd, show chart d (f x) ∈ B from hFa ▸ hb⟩
  refine ⟨W, V, g, ⟨hc, ha⟩, hfxV, hWU, holomorphic_restrict hf hWo hWU, ?_,
    ?_, hGmap, ?_, ?_⟩
  · apply holomorphic_of_charts hVo
    intro y hy
    have hGA := hpair.2.2.2.1 hy.2
    have hct := (hAD hGA).1
    have hCG : ContinuousAt (G ∘ chart d) y :=
      (hpair.2.1.2 _ hy.2).continuousAt.comp (chart_continuous d hy.1)
    have hcg := (chart_inverse_continuous c hct).comp (f := G ∘ chart d) hCG
    refine ⟨hcg, d, c, hy.1,
      (hGmap hy).1, ?_⟩
    apply (show HolomorphicGermAt G (chart d y) from ⟨B, hy.2, hpair.2.1⟩).congr
    filter_upwards [hpair.2.1.1.mem_nhds hy.2,
      (chart_target_open d).mem_nhds ((chart d).map_source hy.1)] with z hzB hzt
    change G z = chart c ((chart c).symm (G (chart d ((chart d).symm z))))
    rw [(chart d).right_inv hzt, (chart c).right_inv (hAD (hpair.2.2.2.1 hzB)).1]
  · intro z hz
    have h := hAD hz.2
    have hmap := hpair.2.2.1 hz.2
    rw [show F (chart c z) = chart d (f z) from coordinate_at hz.1] at hmap
    exact ⟨by simpa only [mem_preimage, (chart c).left_inv hz.1] using h.2.2, hmap⟩
  · intro z hz
    have he := hpair.2.2.2.2.1 hz.2
    change G (F (chart c z)) = chart c z at he
    rw [show F (chart c z) = chart d (f z) from coordinate_at hz.1] at he
    change (chart c).symm (G (chart d (f z))) = z
    rw [he, (chart c).left_inv hz.1]
  · intro y hy
    have he := hpair.2.2.2.2.2 hy.2
    change chart d (f (g y)) = chart d y at he
    exact (chart d).injOn (hAD (hpair.2.2.2.1 hy.2)).2.2 hy.1 he


private theorem coordinate_deriv_comp {M N P : Model} {c : M.Chart}
    {d : N.Chart} {e : P.Chart} {f : M.Point → N.Point} {g : N.Point → P.Point}
    {x : M.Point} (hf : ContinuousAt f x) (hc : x ∈ (chart c).source)
    (hd : f x ∈ (chart d).source)
    (hf' : HolomorphicGermAt (coordinateMap c d f) (chart c x))
    (hg' : HolomorphicGermAt (coordinateMap d e g) (chart d (f x))) :
    deriv (coordinateMap c e (g ∘ f)) (chart c x) =
      deriv (coordinateMap d e g) (chart d (f x)) * deriv (coordinateMap c d f) (chart c x) := by
  rw [(eventually_comp_coordinates hf hc hd).deriv_eq]
  have ha := coordinate_at (d := d) (f := f) hc
  have hga : DifferentiableAt ℂ (coordinateMap d e g) (coordinateMap c d f (chart c x)) :=
    ha.symm ▸ hg'.differentiableAt
  rw [deriv_comp _ hga hf'.differentiableAt, ha]

private theorem density_pos (M : Model) (z : ℂ) : 0 < density M z := by
  cases M <;> simp only [density, DiskSpec.sphericalDensity] <;> positivity

open private coordinate_nonzero finiteCoordinate_infinityParametrization from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic

private theorem transition_metric {M : Model} {c d : M.Chart} {x : M.Point}
    (hc : x ∈ (chart c).source) (hd : x ∈ (chart d).source) :
    ‖deriv (coordinateMap c d id) (chart c x)‖ * density M (chart d x) =
      density M (chart c x) := by
  have same (c : M.Chart) (hc : x ∈ (chart c).source) :
      deriv (coordinateMap c c id) (chart c x) = 1 := by
    have h : coordinateMap c c id =ᶠ[𝓝 (chart c x)] id := by
      filter_upwards [(chart_target_open c).mem_nhds ((chart c).map_source hc)] with z hz
      exact (chart c).right_inv hz
    rw [h.deriv_eq, deriv_id]
  cases M with
  | plane =>
    have he : c = d := Subsingleton.elim _ _
    subst d
    rw [same c hc, norm_one, one_mul]
  | sphere =>
    have hinv (z : ℂ) (hz : z ≠ 0) :
        ‖deriv (fun w : ℂ => w⁻¹) z‖ * density .sphere z⁻¹ = density .sphere z := by
      simpa only [SphericalDerivative.scalarDensity, div_eq_mul_inv, density,
        DiskSpec.sphericalDensity, deriv_id, norm_one, one_mul, id_eq] using
        SphericalDerivative.scalarDensity_inv (id : ℂ → ℂ) z differentiableAt_id hz
    cases c <;> cases d
    · rw [same .finite hc, norm_one, one_mul]
    · change ‖deriv (fun w : ℂ => w⁻¹) (finiteCoordinate x)‖ *
          density .sphere (infinityCoordinate x) = density .sphere (finiteCoordinate x)
      have hx : infinityCoordinate x = (finiteCoordinate x)⁻¹ := by
        induction x using OnePoint.rec
        · exact False.elim (hc rfl)
        · rfl
      rw [hx]
      exact hinv _ (coordinate_nonzero x hc hd).1
    · change ‖deriv (fun w => finiteCoordinate (infinityParametrization w))
          (infinityCoordinate x)‖ * density .sphere (finiteCoordinate x) =
          density .sphere (infinityCoordinate x)
      have hx : finiteCoordinate x = (infinityCoordinate x)⁻¹ := by
        rw [← finiteCoordinate_infinityParametrization,
          show infinityParametrization (infinityCoordinate x) = x from
            D12Complex.infinityChart.left_inv hc]
      simp_rw [finiteCoordinate_infinityParametrization]
      nth_rw 1 [hx]
      exact hinv _ (coordinate_nonzero x hd hc).2
    · rw [same .reciprocal hc, norm_one, one_mul]

private theorem plane_spherical_chosen (f : ℂ → DiskSpec.S) (x : ℂ) :
    DiskSpec.planeSphericalDeriv f x =
      ‖deriv (fun z => chart (chosenChart .sphere (f x)) (f z)) x‖ *
        sphericalDensity (chart (chosenChart .sphere (f x)) (f x)) := by
  classical
  have hchosen : chosenChart .sphere (f x) =
      (if f x = D12Complex.sphereInfty then SphereCoordinate.reciprocal else SphereCoordinate.finite) := rfl
  rw [hchosen]
  unfold DiskSpec.planeSphericalDeriv SphericalDerivative.sphericalDeriv
  split <;> exact div_eq_mul_inv _ _

private theorem derivative_norm_chosen {M N : Model} (f : M.Point → N.Point) (x : M.Point) :
    derivativeNorm f x = ‖deriv (coordinateMap (chosenChart M x) (chosenChart N (f x)) f)
      (chart (chosenChart M x) x)‖ *
      density N (chart (chosenChart N (f x)) (f x)) / density M (chart (chosenChart M x) x) := by
  cases M <;> cases N
  · change ‖deriv f x‖ = ‖deriv f x‖ * 1 / 1
    simp
  · change DiskSpec.planeSphericalDeriv f x =
      ‖deriv (fun z => chart (chosenChart .sphere (f x)) (f z)) x‖ *
        sphericalDensity (chart (chosenChart .sphere (f x)) (f x)) / 1
    rw [div_one, plane_spherical_chosen]
  · simp only [derivativeNorm, density, mul_one]
  · let c := chosenChart .sphere x
    let d := chosenChart .sphere (f x)
    have hc := chart_valid .sphere x
    have hsrc : DiskSpec.sphereSphericalDeriv f x = DiskSpec.sphereSphericalDerivIn c f x := by
      unfold DiskSpec.sphereSphericalDeriv c chosenChart DegreeDefsSpec.degreeCoordinate
      split <;> rename_i h <;> simp only [h, ite_true, ite_false]
    change DiskSpec.sphereSphericalDeriv f x =
      ‖deriv (coordinateMap c d f) (chart c x)‖ *
        sphericalDensity (chart d (f x)) / sphericalDensity (chart c x)
    rw [hsrc]
    change DiskSpec.planeSphericalDeriv (f ∘ (chart c).symm) (chart c x) / _ = _
    rw [plane_spherical_chosen]
    simp only [Function.comp_apply, (chart c).left_inv hc]
    rfl

theorem derivative_norm_in_charts : derivative_norm_in_charts_type := by
  intro M N U f x c d hf hx hc hd
  let c' := chosenChart M x
  let d' := chosenChart N (f x)
  have hc' := chart_valid M x
  have hd' := chart_valid N (f x)
  have h := ((holomorphic_iff U f).mp hf).2 x hx
  have hm := ((holomorphic_iff univ (id : M.Point → M.Point)).mp holomorphic_id).2 x trivial
  have hn := ((holomorphic_iff univ (id : N.Point → N.Point)).mp holomorphic_id).2 (f x) trivial
  have hs := coordinate_deriv_comp (f := id) (g := f) continuousAt_id hc hc'
    (hm.2 c c' hc hc') (h.2 c' d hc' hd)
  have ht := coordinate_deriv_comp (f := f) (g := id) h.1 hc' hd'
    (h.2 c' d' hc' hd') (hn.2 d' d hd' hd)
  change deriv (coordinateMap c d f) (chart c x) =
    deriv (coordinateMap c' d f) (chart c' x) * deriv (coordinateMap c c' id) (chart c x) at hs
  change deriv (coordinateMap c' d f) (chart c' x) =
    deriv (coordinateMap d' d id) (chart d' (f x)) *
      deriv (coordinateMap c' d' f) (chart c' x) at ht
  have hsc := transition_metric hc hc'
  have htc := transition_metric hd' hd
  change ‖deriv (coordinateMap c c' id) (chart c x)‖ * density M (chart c' x) =
    density M (chart c x) at hsc
  change ‖deriv (coordinateMap d' d id) (chart d' (f x))‖ * density N (chart d (f x)) =
    density N (chart d' (f x)) at htc
  rw [derivative_norm_chosen]
  change ‖deriv (coordinateMap c' d' f) (chart c' x)‖ * density N (chart d' (f x)) /
    density M (chart c' x) = _
  rw [hs, ht, norm_mul, norm_mul, ← hsc, ← htc]
  have hpos := (density_pos M (chart c x)).ne'
  rw [← hsc] at hpos
  have hpos' := (density_pos M (chart c' x)).ne'
  have hne := (mul_ne_zero_iff.mp hpos).1
  field_simp

theorem derivative_norm_comp : derivative_norm_comp_type := by
  intro M N P U V f g x hf hg hmap hx
  let c := chosenChart M x
  let d := chosenChart N (f x)
  let e := chosenChart P (g (f x))
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  have he := chart_valid P (g (f x))
  have h := ((holomorphic_iff U f).mp hf).2 x hx
  have k := ((holomorphic_iff V g).mp hg).2 (f x) (hmap hx)
  rw [derivative_norm_in_charts c e (holomorphic_comp hf hg hmap) hx hc he,
    derivative_norm_in_charts d e hg (hmap hx) hd he,
    derivative_norm_in_charts c d hf hx hc hd,
    coordinate_deriv_comp h.1 hc hd (h.2 c d hc hd) (k.2 d e hd he), norm_mul]
  have hp := (density_pos N (chart d (f x))).ne'
  dsimp only [c, d, e, Function.comp_apply] at hp ⊢
  field_simp


private theorem transition_deriv_ne_zero {X : Type} [TopologicalSpace X]
    {a b : OpenPartialHomeomorph X ℂ} {x : X} (ha : x ∈ a.source) (hb : x ∈ b.source)
    (hAB : HolomorphicGermAt (fun z => b (a.symm z)) (a x))
    (hBA : HolomorphicGermAt (fun z => a (b.symm z)) (b x)) :
    deriv (fun z => b (a.symm z)) (a x) ≠ 0 := by
  let A : ℂ → ℂ := fun z => b (a.symm z)
  let B : ℂ → ℂ := fun z => a (b.symm z)
  have hAx : A (a x) = b x := congrArg b (a.left_inv ha)
  have hBA' : DifferentiableAt ℂ B (A (a x)) := hAx.symm ▸ hBA.differentiableAt
  have heq : B ∘ A =ᶠ[𝓝 (a x)] id := by
    have hcont : Tendsto a.symm (𝓝 (a x)) (𝓝 x) := by
      simpa only [a.left_inv ha] using (a.continuousAt_symm (a.map_source ha)).tendsto
    filter_upwards [a.open_target.mem_nhds (a.map_source ha),
      hcont (b.open_source.mem_nhds hb)] with z hz hzb
    change a (b.symm (b (a.symm z))) = z
    rw [b.left_inv hzb, a.right_inv hz]
  have h := heq.deriv_eq
  rw [deriv_comp _ hBA' hAB.differentiableAt, deriv_id] at h
  intro hzero
  change deriv A (a x) = 0 at hzero
  rw [hzero, mul_zero] at h
  exact zero_ne_one h

theorem conformal_chart_change : conformal_chart_change_type := by
  intro M N U f x e k hf hx he hk
  let c := chosenChart M x
  let d := chosenChart N (f x)
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  obtain ⟨hex, hec, hce⟩ := he
  obtain ⟨hkx, hkd, hdk⟩ := hk
  change x ∈ (chart c).source at hc
  change f x ∈ (chart d).source at hd
  change HolomorphicGermAt (fun z => chart c (e.symm z)) (e x) at hec
  change HolomorphicGermAt (fun z => e ((chart c).symm z)) (chart c x) at hce
  change HolomorphicGermAt (fun z => chart d (k.symm z)) (k (f x)) at hkd
  change HolomorphicGermAt (fun z => k ((chart d).symm z)) (chart d (f x)) at hdk
  let A : ℂ → ℂ := fun z => chart c (e.symm z)
  let F := coordinateMap c d f
  let T : ℂ → ℂ := fun z => k ((chart d).symm z)
  have hA : A (e x) = chart c x := congrArg (chart c) (e.left_inv hex)
  have hF : F (chart c x) = chart d (f x) := coordinate_at hc
  have hT : T (chart d (f x)) = k (f x) := congrArg k ((chart d).left_inv hd)
  have hAt := ((holomorphic_iff U f).mp hf).2 x hx
  have hFG : HolomorphicGermAt F (A (e x)) := hA.symm ▸ hAt.2 c d hc hd
  have hTG : HolomorphicGermAt T ((F ∘ A) (e x)) := by
    change HolomorphicGermAt T (F (A (e x)))
    rw [hA, hF]
    exact hdk
  have heq : T ∘ (F ∘ A) =ᶠ[𝓝 (e x)] (fun z => k (f (e.symm z))) := by
    have hcont : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      simpa only [e.left_inv hex] using (e.continuousAt_symm (e.map_source hex)).tendsto
    filter_upwards [hcont ((chart_open c).mem_nhds hc),
      (hAt.1.tendsto.comp hcont) ((chart_open d).mem_nhds hd)] with z hz hzf
    change k ((chart d).symm (chart d (f ((chart c).symm (chart c (e.symm z)))))) =
      k (f (e.symm z))
    change f (e.symm z) ∈ (chart d).source at hzf
    rw [(chart c).left_inv hz, (chart d).left_inv hzf]
  refine ⟨(hTG.comp (hFG.comp hec)).congr heq, ?_⟩
  have hA' : deriv A (e x) ≠ 0 := by
    have H := transition_deriv_ne_zero (a := e) (b := homeChart c) hex
    unfold A
    rw [← homeChart_equiv c] at hc hec hce ⊢
    exact H hc hec hce
  have hT' : deriv T (chart d (f x)) ≠ 0 := by
    have H := transition_deriv_ne_zero (a := homeChart d) (b := k) (x := f x)
    unfold T
    rw [← homeChart_equiv d] at hd hkd hdk ⊢
    exact H hd hkx hdk hkd
  have hFA : (F ∘ A) (e x) = chart d (f x) := by
    rw [Function.comp_apply, hA, hF]
  have hTcenter : AnalyticAt ℂ (fun z => T z - k (f x)) ((F ∘ A) (e x)) :=
    (analytic_germ.mp hTG).sub analyticAt_const
  have hoT : analyticOrderAt (fun z => T z - k (f x)) ((F ∘ A) (e x)) = 1 := by
    rw [hFA, ← hT]
    exact (analytic_germ.mp hdk).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hT'
  have hoFA := hTcenter.analyticOrderAt_comp (analytic_germ.mp (hFG.comp hec))
  rw [hoT, one_mul] at hoFA
  calc
    DegreeDefsSpec.localDegreeIn e.toPartialEquiv k.toPartialEquiv f x =
        (analyticOrderAt ((fun z => T z - k (f x)) ∘ (F ∘ A)) (e x)).toNat := by
          unfold DegreeDefsSpec.localDegreeIn analyticOrderNatAt
          exact congrArg ENat.toNat
            (analyticOrderAt_congr (heq.symm.mono fun z hz => congrArg (fun w => w - k (f x)) hz))
    _ = (analyticOrderAt (fun z => (F ∘ A) z - (F ∘ A) (e x)) (e x)).toNat :=
      congrArg ENat.toNat hoFA
    _ = degree f x := by
      rw [hFA]
      change (analyticOrderAt ((fun z => F z - chart d (f x)) ∘ A) (e x)).toNat = _
      rw [analyticOrderAt_comp_of_deriv_ne_zero (g := A) (analytic_germ.mp hec) hA', hA]
      rfl

@[simp] theorem plane_degree (f : ℂ → ℂ) (x : ℂ) :
    degree (M := .plane) (N := .plane) f x = YeChenII.planeLocalDegree f x := rfl

@[simp] theorem plane_sphere_degree (f : ℂ → DiskSpec.S) (x : ℂ) :
    degree (M := .plane) (N := .sphere) f x = YeChenII.planeSphereLocalDegree f x := rfl

@[simp] theorem sphere_plane_degree (f : DiskSpec.S → ℂ) (x : DiskSpec.S) :
    degree (M := .sphere) (N := .plane) f x = YeChenII.spherePlaneLocalDegree f x := rfl

@[simp] theorem sphere_degree (f : DiskSpec.S → DiskSpec.S) (x : DiskSpec.S) :
    degree (M := .sphere) (N := .sphere) f x = YeChenII.localDegree f x := rfl


private theorem chordal_in_coordinates (c : Model.sphere.Chart) (z w : ℂ) :
    Chordal.chordal ((chart c).symm z) ((chart c).symm w) =
      ‖z - w‖ / (Chordal.weight z * Chordal.weight w) := by
  cases c
  · exact Chordal.chordal_finite z w
  · change Chordal.chordal (infinityParametrization z) (infinityParametrization w) = _
    rw [← SphericalDerivative.reciprocal_finite, ← SphericalDerivative.reciprocal_finite,
      Chordal.reciprocal_chordal, Chordal.chordal_finite]
    rfl

private theorem coordinate_distance_limit {M : Model} (c : M.Chart) {F : ℂ → ℂ} {a : ℂ}
    (hF : DifferentiableAt ℂ F a) :
    Tendsto (fun z => distance M ((chart c).symm (F z)) ((chart c).symm (F a)) / ‖z - a‖)
      (𝓝[≠] a) (𝓝 (‖deriv F a‖ * density M (F a))) := by
  have hSlope : Tendsto (fun z => ‖F z - F a‖ / ‖z - a‖) (𝓝[≠] a) (𝓝 ‖deriv F a‖) := by
    simpa only [slope_def_module, norm_smul, norm_inv, div_eq_inv_mul] using
      hF.hasDerivAt.tendsto_slope.norm
  cases M with
  | plane =>
    change Tendsto (fun z => dist (F z) (F a) / ‖z - a‖) (𝓝[≠] a) (𝓝 (‖deriv F a‖ * 1))
    simpa only [dist_eq_norm, mul_one] using hSlope
  | sphere =>
    let D : ℂ → ℝ := fun z => Chordal.weight (F z) * Chordal.weight (F a)
    let C : ℂ → ℝ := fun z => ‖F z - F a‖ / D z
    have hDpos (z : ℂ) : 0 < D z := by
      unfold D Chordal.weight
      positivity
    have hD : ContinuousAt D a := by
      have hFc : ContinuousAt F a := hF.continuousAt
      unfold D Chordal.weight
      fun_prop
    have hC : ContinuousAt C a := by
      exact ((hF.continuousAt.sub continuousAt_const).norm).div hD (hDpos a).ne'
    have hCa : C a = 0 := by simp [C]
    have hDval : D a = 1 + ‖F a‖ ^ 2 := by
      unfold D Chordal.weight
      rw [← pow_two, Real.sq_sqrt (by positivity)]
    have hArc : HasDerivAt Real.arcsin 1 0 := by
      simpa using Real.hasDerivAt_arcsin (x := 0) (by norm_num) (by norm_num)
    have hArcLim : Tendsto (fun z => dslope Real.arcsin 0 (C z)) (𝓝[≠] a) (𝓝 1) := by
      have hds := (continuousAt_dslope_same.mpr hArc.differentiableAt).tendsto
      rw [dslope_same, hArc.deriv] at hds
      apply (hds.comp (show Tendsto C (𝓝[≠] a) (𝓝 0) from ?_))
      exact hCa ▸ hC.continuousWithinAt
    have hlim := hArcLim.mul
      (hSlope.div (hD.continuousWithinAt (s := ({a}ᶜ : Set ℂ))) (hDpos a).ne')
    rw [one_mul, hDval, div_eq_mul_inv] at hlim
    change Tendsto (fun z => Real.arcsin
        (Chordal.chordal ((chart c).symm (F z)) ((chart c).symm (F a))) / ‖z - a‖)
      (𝓝[≠] a) (𝓝 (‖deriv F a‖ * (1 + ‖F a‖ ^ 2)⁻¹))
    apply hlim.congr'
    apply Eventually.of_forall
    intro z
    change dslope Real.arcsin 0 (C z) * (‖F z - F a‖ / ‖z - a‖ * (D z)⁻¹) =
      Real.arcsin (Chordal.chordal ((chart c).symm (F z)) ((chart c).symm (F a))) / ‖z - a‖
    rw [chordal_in_coordinates]
    change _ = Real.arcsin (C z) / ‖z - a‖
    have hl := sub_smul_dslope Real.arcsin 0 (C z)
    simp only [sub_zero, Real.arcsin_zero, smul_eq_mul] at hl
    rw [← hl]
    unfold C
    ring

theorem derivative_norm_distance_limit : derivative_norm_distance_limit_type := by
  intro M N U f x hf hx
  let c := chosenChart M x
  let d := chosenChart N (f x)
  let a := chart c x
  let F := coordinateMap c d f
  have hc := chart_valid M x
  have hd := chart_valid N (f x)
  have h := ((holomorphic_iff U f).mp hf).2 x hx
  have hF := (h.2 c d hc hd).differentiableAt
  have hA := coordinate_distance_limit d hF
  have hB := coordinate_distance_limit c (F := id) (a := a) differentiableAt_id
  have hs : Tendsto (chart c).symm (𝓝[≠] a) (𝓝[≠] x) := by
    rw [← (chart c).left_inv hc]
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · exact (chart_inverse_continuous c ((chart c).map_source hc)).continuousWithinAt
    · filter_upwards [
        (show ∀ᶠ z in 𝓝[≠] a, z ∈ (chart c).target from
          nhdsWithin_le_nhds ((chart_target_open c).mem_nhds ((chart c).map_source hc))),
        self_mem_nhdsWithin] with z hz hne
      exact fun he => hne ((chart c).symm.injOn hz ((chart c).map_source hc) he)
  have haF : F a = chart d (f x) := coordinate_at hc
  have hrat := hA.div hB (by simpa only [deriv_id, norm_one, one_mul, id_eq] using
    (density_pos M a).ne')
  rw [derivative_norm_in_charts c d hf hx hc hd]
  have hrat' : Tendsto
      (fun z => distance N (f ((chart c).symm z)) (f x) / distance M ((chart c).symm z) x)
      (𝓝[≠] a) (𝓝 (‖deriv F a‖ * density N (chart d (f x)) / density M a)) := by
    simp only [deriv_id, norm_one, one_mul, id_eq] at hrat
    change Tendsto _ _ (𝓝 (‖deriv F a‖ * density N (F a) / density M a)) at hrat
    rw [haF] at hrat
    apply hrat.congr'
    have hNear : ∀ᶠ z in 𝓝[≠] a, f ((chart c).symm z) ∈ (chart d).source :=
      ((h.1.tendsto.comp (hs.mono_right nhdsWithin_le_nhds)) ((chart_open d).mem_nhds hd))
    filter_upwards [hNear, self_mem_nhdsWithin] with z hz hne
    change (distance N ((chart d).symm (F z)) ((chart d).symm (F a)) / ‖z - a‖) /
      (distance M ((chart c).symm z) ((chart c).symm a) / ‖z - a‖) = _
    rw [show (chart d).symm (F z) = f ((chart c).symm z) from (chart d).left_inv hz,
      haF, (chart d).left_inv hd, (chart c).left_inv hc, div_div_div_cancel_right₀]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)
  have hcomp := hrat'.comp (chart_nhdsNE c hc)
  apply hcomp.congr'
  filter_upwards [
    (show ∀ᶠ y in 𝓝[≠] x, y ∈ (chart c).source from
      nhdsWithin_le_nhds ((chart_open c).mem_nhds hc))] with y hy
  change distance N (f ((chart c).symm (chart c y))) (f x) /
    distance M ((chart c).symm (chart c y)) x = _
  rw [(chart c).left_inv hy]

end YeChenII.Germs
