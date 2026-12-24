import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMotionlift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClDisks
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRootcover
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.Params
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Julia
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
import Mathlib.Topology.Perfect

noncomputable section

open Set Filter Function D12Complex
open scoped Topology BigOperators

namespace YeChenII

open ClMotionliftSpec ClRootcoverSpec
open ClParamdefsSpec (ParameterSpace)
open DiskSpec (S)

local notation "ratIterate" => RatdefsSpec.ratIterate

open private rat_componentwiseNonconstant from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Ram
open private coordinate_exists coordinate_open coordinate_continuousAt coordinate_inverse_continuous from
  MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereHolomorphic
open private parameterSphereContinuousAt parameterSphereChart from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti
open private continuous_isRootLabel from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClRootcover

abbrev basinMotionDomain : basinMotionDomain_type := ClMotionliftSpec.basinMotionDomain

private theorem rat_degree_pos {d : ℕ} (f : Rat d) (x : S) :
    0 < DegreeDefsSpec.localDegree f.val x := by
  obtain ⟨c, hc⟩ := coordinate_exists x
  obtain ⟨e, he⟩ := coordinate_exists (f.val x)
  obtain ⟨_, _, _, _, _, h, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c e
      (rat_holomorphic f) (rat_componentwiseNonconstant f) (mem_univ x) hc he
  change 0 < localDegree f.val x
  simpa only [Germs.sphere_degree] using h

private theorem iterateCritical_iff {d : ℕ} (f : Rat d) (l : ℕ) (x : S) :
    x ∈ DegreeDefsSpec.criticalSet univ (ratIterate f l) ↔
      ∃ j < l, ratIterate f j x ∈ DegreeDefsSpec.criticalSet univ f.val := by
  simp only [DegreeDefsSpec.criticalSet, mem_ofPred_eq, mem_univ, true_and]
  rw [rat_iterate_localDegree f l x, Finset.one_lt_prod_iff_of_one_le]
  · simp only [Finset.mem_range]
  · exact fun j _ => rat_degree_pos f (ratIterate f j x)

private theorem rat_iterate_add_apply {d : ℕ} (f : Rat d) (m n : ℕ) (x : S) :
    ratIterate f (m + n) x = ratIterate f m (ratIterate f n x) :=
  Function.iterate_add_apply f.val m n x

private theorem rat_iterate_succ_apply {d : ℕ} (f : Rat d) (n : ℕ) (x : S) :
    ratIterate f (n + 1) x = f.val (ratIterate f n x) :=
  Function.iterate_succ_apply' f.val n x

private theorem rat_iterate_at_step {d : ℕ} (f : Rat d) (n : ℕ) (x : S) :
    ratIterate f n (f.val x) = ratIterate f (n + 1) x :=
  (Function.iterate_succ_apply f.val n x).symm

theorem iterateCriticalValues : iterateCriticalValues_type := by
  intro d f l
  ext w
  simp only [mem_image, mem_iUnion, mem_Icc]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, hc⟩ := (iterateCritical_iff f l x).mp hx
    exact ⟨l - j, by omega, ratIterate f j x, hc, by
      rw [← rat_iterate_add_apply, Nat.sub_add_cancel hj.le]⟩
  · rintro ⟨j, hj, c, hc, rfl⟩
    obtain ⟨g, hg⟩ := rat_iterate f (l - j)
    obtain ⟨x, hx⟩ := rat_surjective g c
    rw [hg] at hx
    refine ⟨x, (iterateCritical_iff f l x).mpr ⟨l - j, by omega, hx.symm ▸ hc⟩, ?_⟩
    rw [← hx, ← rat_iterate_add_apply, Nat.add_sub_of_le hj.2]

private theorem basinMotionDomain_forward {d : ℕ} (f : Rat d) :
    MapsTo f.val (basinMotionDomain f) (basinMotionDomain f) := by
  intro x hx
  refine ⟨?_, ?_⟩
  · have h := hx.1
    change x ∈ DynSpec.fatouSet f at h
    change x ∈ f.val ⁻¹' DynSpec.fatouSet f
    rwa [fatouSet_preimage f]
  · rintro ⟨c, hc, a, b, hab⟩
    exact hx.2 ⟨c, hc, a, b + 1, (rat_iterate_at_step f b x).symm.trans hab⟩

private theorem basinMotionDomain_dense {d : ℕ} (f : Rat d) (hd : 2 ≤ d)
    (hne : (DynSpec.fatouSet f).Nonempty) : Dense (basinMotionDomain f) := by
  let A : Set S := {x | ∃ c ∈ DegreeDefsSpec.criticalSet univ f.val,
    ∃ a b : ℕ, ratIterate f b x = ratIterate f a c}
  have hA : A.Countable :=
    (critical_grand_orbit_countable f hd).mono (by
      rintro x ⟨c, hc, a, b, hab⟩
      exact ⟨c, hc, b, a, hab⟩)
  let : Countable A := hA.to_subtype
  have hAc : Dense Aᶜ := by
    have hEq : Aᶜ = ⋂ a : A, ({a.val} : Set S)ᶜ := by
      ext x
      simp only [mem_compl_iff, mem_iInter, mem_singleton_iff]
      exact ⟨fun h a eq => h (eq.symm ▸ a.property), fun h hx => h ⟨x, hx⟩ rfl⟩
    rw [hEq]
    exact dense_iInter_of_isOpen (fun _ => isOpen_compl_singleton)
      (fun a => dense_compl_singleton a.val)
  change Dense (DynSpec.fatouSet f ∩ Aᶜ)
  exact (hAc.inter_of_isOpen_right (fatouSet_dense f hd hne) (fatouSet_open f)).mono
    (by rw [inter_comm])

private theorem diskTransport_trajectory {n : ℕ} {U : Set (ParameterSpace n)}
    {T : Set ℂ} {X : Set S} {h : ℂ → S → S}
    (hh : ClDisksSpec.JointDiskHolomorphicOn T X h)
    (hU : IsOpen U) {p : ParameterSpace n → ℂ}
    (hp : DifferentiableOn ℂ p U) (hpT : MapsTo p U T) {x : S} (hx : x ∈ X) :
    ClParamdefsSpec.ParameterSphereHolomorphicOn U (fun t => h (p t) x) := by
  refine ⟨hU, ?_⟩
  intro t ht
  obtain ⟨c, e, V, hxc, hV, hmem, hmap, hd⟩ := hh (p t) (hpT ht) x hx
  let q (s : ParameterSpace n) := (p s, sphereCoordinate c x)
  have hq : DifferentiableOn ℂ q U := hp.prodMk (differentiableOn_const _)
  let W := U ∩ q ⁻¹' V
  have hW : IsOpen W := hq.continuousOn.isOpen_inter_preimage hU hV
  have hWmap : MapsTo q W V := fun _ hs => hs.2
  have hxe := (sphereCoordinate c).left_inv hxc
  refine ⟨e, W, hW, ⟨ht, hmem⟩, inter_subset_left, ?_, ?_⟩
  · intro s hs
    simpa only [q, hxe] using (hmap (q s) (hWmap hs)).2.2.2
  · have hcom := hd.comp (hq.mono inter_subset_left) hWmap
    exact hcom.congr (fun s _ => congrArg (fun y => sphereCoordinate e (h (p s) y)) hxe.symm)

section RationalFamily

variable {d n : ℕ} (hd : 1 ≤ d) (i : ClParamdefsSpec.CoefficientIndex d)
  {U : Set (ParameterSpace n)} {p : ParameterSpace n → ParameterSpace (2 * d + 1)}
  (hpU : MapsTo p U (ClParamdefsSpec.rationalChartDomain i))

private abbrev familyRat (t : U) : Rat d :=
  ClParamdefsSpec.ratInCoefficientChart hd i ⟨p t.val, hpU t.property⟩

private theorem familyIterate_chart (hU : IsOpen U) (hp : DifferentiableOn ℂ p U)
    (l : ℕ) (c : SphereCoordinate) (t : U) (z : ℂ)
    (hz : z ∈ (sphereCoordinate c).target) :
    ∃ (F : ParameterSpace n × ℂ → S) (e : SphereCoordinate)
      (V : Set (ParameterSpace n × ℂ)),
      IsOpen V ∧ (t.val, z) ∈ V ∧
      ∃ hsub : V ⊆ U ×ˢ (sphereCoordinate c).target,
      MapsTo F V (sphereCoordinate e).source ∧
      DifferentiableOn ℂ (sphereCoordinate e ∘ F) V ∧
      ∀ q (hq : q ∈ V), F q = ratIterate (familyRat hd i hpU ⟨q.1, (hsub hq).1⟩) l ((sphereCoordinate c).symm q.2) := by
  obtain ⟨F, hagree, hlocal⟩ := ratIterate_jointHolomorphic hd i l c
  obtain ⟨e, W, hW, hm, _, hmap, hdiff⟩ := hlocal (p t.val, z) ⟨hpU t.property, hz⟩
  let P (q : ParameterSpace n × ℂ) := (p q.1, q.2)
  let A := U ×ˢ (sphereCoordinate c).target
  have hA : IsOpen A := hU.prod (by cases c <;> exact isOpen_univ)
  have hP : DifferentiableOn ℂ P A :=
    (hp.comp differentiable_fst.differentiableOn (fun _ hq => hq.1)).prodMk
      differentiable_snd.differentiableOn
  let V := A ∩ P ⁻¹' W
  refine ⟨F ∘ P, e, V, hP.continuousOn.isOpen_inter_preimage hA hW, ⟨⟨t.property, hz⟩, hm⟩,
    inter_subset_left, fun q hq => hmap hq.2, hdiff.comp (hP.mono inter_subset_left)
      (fun _ hq => hq.2), ?_⟩
  intro q hq
  exact hagree ⟨p q.1, hpU hq.1.1⟩ q.2

private theorem familyIterate_continuous (hU : IsOpen U) (hp : DifferentiableOn ℂ p U)
    (l : ℕ) :
    Continuous (fun q : U × S => ratIterate (familyRat hd i hpU q.1) l q.2) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨c, hc⟩ := coordinate_exists q.2
  obtain ⟨F, e, V, hV, hmem, hsub, hmap, hdif, hF⟩ :=
    familyIterate_chart hd i hpU hU hp l c q.1 (sphereCoordinate c q.2)
      ((sphereCoordinate c).map_source hc)
  let Q (a : U × S) := (a.1.val, sphereCoordinate c a.2)
  have hQ : ContinuousAt Q q := by
    refine (continuous_subtype_val.comp continuous_fst).continuousAt.prodMk ?_
    exact (coordinate_continuousAt c q.2 hc).comp (f := Prod.snd) continuous_snd.continuousAt
  have hchartCont : ContinuousAt (sphereCoordinate e ∘ F) (Q q) :=
    hdif.continuousOn.continuousAt (hV.mem_nhds hmem)
  have hcont : ContinuousAt ((sphereCoordinate e).symm ∘ (sphereCoordinate e ∘ F) ∘ Q) q :=
    (coordinate_inverse_continuous e).continuousAt.comp (hchartCont.comp hQ)
  apply hcont.congr
  filter_upwards [hQ (hV.mem_nhds hmem),
    continuous_snd.continuousAt ((coordinate_open c).mem_nhds hc)] with a ha hca
  change (sphereCoordinate e).symm (sphereCoordinate e (F (Q a))) = _
  rw [(sphereCoordinate e).left_inv (hmap ha), hF _ ha]
  exact congrArg (ratIterate (familyRat hd i hpU a.1) l)
    ((sphereCoordinate c).left_inv hca)

private theorem familyIterate_simple (hU : IsOpen U) (hp : DifferentiableOn ℂ p U)
    {g : ParameterSpace n → S} (hg : ClParamdefsSpec.ParameterSphereHolomorphicOn U g)
    {l : ℕ} {t : U} {y : S}
    (heq : ratIterate (familyRat hd i hpU t) l y = g t.val)
    (hreg : y ∉ DegreeDefsSpec.criticalSet univ (ratIterate (familyRat hd i hpU t) l)) :
    SimpleAt (fun s z => ∃ hs : s ∈ U, ratIterate (familyRat hd i hpU ⟨s, hs⟩) l z = g s) t y := by
  obtain ⟨c, hc⟩ := coordinate_exists y
  let z := sphereCoordinate c y
  obtain ⟨F, e, V, hV, hmem, hsub, hmap, hdif, hF⟩ :=
    familyIterate_chart hd i hpU hU hp l c t z ((sphereCoordinate c).map_source hc)
  have hFt : F (t.val, z) = g t.val := by
    rw [hF _ hmem, (sphereCoordinate c).left_inv hc]
    exact heq
  have he : g t.val ∈ (sphereCoordinate e).source := hFt ▸ hmap hmem
  obtain ⟨A, W, hA, htA, hW, hzW, hAW⟩ :=
    mem_nhds_prod_iff'.mp (hV.mem_nhds hmem)
  have hAU : A ⊆ U := fun a ha => (hsub (hAW (show (a, z) ∈ A ×ˢ W from ⟨ha, hzW⟩))).1
  have hWc : W ⊆ (sphereCoordinate c).target := fun w hw => (hsub (hAW (show (t.val, w) ∈ A ×ˢ W from ⟨htA, hw⟩))).2
  let A' := A ∩ g ⁻¹' (sphereCoordinate e).source
  have hAg : ContinuousOn g A := fun s hs =>
    (parameterSphereContinuousAt hg (hAU hs)).continuousWithinAt
  have hA' : IsOpen A' := hAg.isOpen_inter_preimage hA (coordinate_open e)
  have htA' : t.val ∈ A' := ⟨htA, he⟩
  have hA'W : A' ×ˢ W ⊆ V := fun _ hq => hAW ⟨hq.1.1, hq.2⟩
  let P (q : ParameterSpace n × ℂ) := sphereCoordinate e (F q) - sphereCoordinate e (g q.1)
  have hP : DifferentiableOn ℂ P (A' ×ˢ W) :=
    (hdif.mono hA'W).sub ((parameterSphereChart hg hA' (fun _ hs => hAU hs.1)
      (fun _ hs => hs.2)).comp differentiable_fst.differentiableOn (fun _ hs => hs.1))
  refine ⟨c, A', W, P, hA', hW, htA', fun _ hs => hAU hs.1, hc, hzW, hWc, hP, ?_, ?_⟩
  · obtain ⟨r, hr⟩ := rat_iterate (familyRat hd i hpU t) l
    have hre : r.val y ∈ (sphereCoordinate e).source := by rwa [hr, heq]
    have hderiv := (Germs.derivative_order (M := .sphere) (N := .sphere) c e
      (rat_holomorphic r) (rat_componentwiseNonconstant r) (mem_univ y) hc hre).2
    have hn : deriv (fun w => sphereCoordinate e
        (ratIterate (familyRat hd i hpU t) l ((sphereCoordinate c).symm w))) z ≠ 0 := by
      rw [← hr]
      intro h
      apply hreg
      have hcritical := hderiv.mpr h
      change y ∈ DegreeDefsSpec.criticalSet univ r.val at hcritical
      rwa [hr] at hcritical
    change deriv (fun w => sphereCoordinate e (F (t.val, w)) - sphereCoordinate e (g t.val)) z ≠ 0
    rw [deriv_sub_const]
    convert hn using 1
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hW.mem_nhds hzW] with w hw
    exact congrArg (sphereCoordinate e) (hF _ (hAW ⟨htA, hw⟩))
  · intro s hs w hw
    have hh := hAW (show (s, w) ∈ A ×ˢ W from ⟨hs.1, hw⟩)
    have hmemF := hmap hh
    change (∃ h : s ∈ U, ratIterate (familyRat hd i hpU ⟨s, h⟩) l
      ((sphereCoordinate c).symm w) = g s) ↔
      sphereCoordinate e (F (s, w)) - sphereCoordinate e (g s) = 0
    rw [sub_eq_zero]
    constructor
    · rintro ⟨_, h⟩
      rw [hF _ hh, h]
    · intro h
      exact ⟨(hsub hh).1, (hF _ hh).symm.trans
        ((sphereCoordinate e).injOn hmemF hs.2 h)⟩

end RationalFamily

private theorem rootSections_equal {n : ℕ} {U : Set (ParameterSpace n)}
    [PreconnectedSpace U] {Q : RootRelation n}
    (hc : IsCoveringMap (projection (U := U) Q))
    {g₁ g₂ : U → S} (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    (hr₁ : ∀ t : U, Q t.val (g₁ t)) (hr₂ : ∀ t : U, Q t.val (g₂ t))
    (t : U) (ht : g₁ t = g₂ t) : g₁ = g₂ := by
  let G₁ (s : U) : incidence U Q := ⟨(s, g₁ s), hr₁ s⟩
  let G₂ (s : U) : incidence U Q := ⟨(s, g₂ s), hr₂ s⟩
  have hG₁ : Continuous G₁ := (continuous_id.prodMk hg₁).subtype_mk _
  have hG₂ : Continuous G₂ := (continuous_id.prodMk hg₂).subtype_mk _
  have he := hc.eq_of_comp_eq hG₁ hG₂ rfl t (Subtype.ext (Prod.ext rfl ht))
  exact funext fun s => congrArg (fun G : U → incidence U Q => (G s).val.2) he

set_option maxHeartbeats 400000 in
theorem basinMotionLift : basinMotionLift_type := by
  classical
  intro d B R base D C f X E T e b zero hne hexh
  have hT : IsOpen T := Metric.isOpen_ball
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp Metric.isPreconnected_ball
  let p (t : ParameterSpace 1) := D.parameter (e.symm t)
  have hdisk : MapsTo e.symm T (Metric.ball 0 D.radius) := by
    intro t ht
    rw [Metric.mem_ball, ← e.symm.map_zero, e.symm.dist_map]
    exact ht
  have hp : DifferentiableOn ℂ p T :=
    D.holomorphic.comp e.symm.toContinuousLinearEquiv.differentiable.differentiableOn hdisk
  have hchart : MapsTo p T (ClParamdefsSpec.rationalChartDomain B.chart) :=
    fun t ht => B.ball_subset_chart (C.subset_ball (D.mapsTo (hdisk ht)))
  have hb₀ : b zero = base := by
    apply Subtype.ext
    change D.parameter (e.symm 0) = base.val
    rw [e.symm.map_zero, D.at_zero]
  let F (t : T) : Rat d := C.rat (b t)
  have hF₀ : F zero = f := congrArg C.rat hb₀
  have hd : 1 ≤ d := by have := B.degree_ge_two; omega
  have hF : F = familyRat hd B.chart hchart := rfl
  obtain ⟨h₀, hh₀, hh₀base, hh₀t⟩ := basinDiskConjugacy D
  let H (t : ParameterSpace 1) (x : S) := h₀ (e.symm t) x
  have hH₀ (x : S) (hx : x ∈ X) : H 0 x = x := by
    change h₀ (e.symm 0) x = x
    rw [e.symm.map_zero, hh₀base x hx]
  have hPhase (t : T) := (hh₀t (e.symm t.val) (hdisk t.property)).1
  have hInj (t : T) : InjOn (H t.val) X :=
    (hh₀t (e.symm t.val) (hdisk t.property)).2.1.injOn
  have hConj (t : T) (x : S) (hx : x ∈ X) :
      H t.val (f.val x) = (F t).val (H t.val x) :=
    (hh₀t (e.symm t.val) (hdisk t.property)).2.2.2.2.1 x hx
  have hH (w : S) (hw : w ∈ X) :
      ClParamdefsSpec.ParameterSphereHolomorphicOn T (fun t => H t w) :=
    diskTransport_trajectory hh₀ hT e.symm.toContinuousLinearEquiv.differentiable.differentiableOn
      hdisk hw
  have hcontr (x : E) : ∃ l, ratIterate f l x.val ∈ X := by
    have hx := x.property.1
    rw [hexh] at hx
    exact mem_iUnion.mp hx
  have hlate {x : S} {l m : ℕ} (hl : ratIterate f l x ∈ X) (hm : l ≤ m) :
      ratIterate f m x ∈ X := by
    induction m, hm using Nat.le_induction with
    | base => exact hl
    | succ n _ ih => simpa only [rat_iterate_succ_apply] using BasinCoordinates.mapsTo_trappingSet C base ih
  have hreg (x : E) (l : ℕ) (hx : ratIterate f l x.val ∈ X) (t : T) (y : S)
      (hy : ratIterate (F t) l y = H t.val (ratIterate f l x.val)) :
      y ∉ DegreeDefsSpec.criticalSet univ (ratIterate (F t) l) := by
    intro hc
    have hval : H t.val (ratIterate f l x.val) ∈
        ⋃ j ∈ Icc 1 l, ratIterate (F t) j '' DegreeDefsSpec.criticalSet univ (F t).val := by
      rw [← iterateCriticalValues]
      exact ⟨y, hc, hy⟩
    have hl : 1 ≤ l := by
      obtain ⟨j, hj⟩ := mem_iUnion.mp hval
      obtain ⟨hj, _⟩ := mem_iUnion.mp hj
      exact hj.1.trans hj.2
    have hmatch := (hh₀t (e.symm t.val) (hdisk t.property)).2.2.2.2.2.2 l hl
    have hmem : H t.val (ratIterate f l x.val) ∈
        H t.val '' (X ∩ ⋃ j ∈ Icc 1 l, ratIterate f j '' DegreeDefsSpec.criticalSet univ f.val) := by
      rw [hmatch]
      exact ⟨(hh₀t (e.symm t.val) (hdisk t.property)).2.1.mapsTo hx, hval⟩
    obtain ⟨w, ⟨hwX, hw⟩, hwEq⟩ := hmem
    have hw' := hInj t hwX hx hwEq
    subst w
    obtain ⟨j, hj⟩ := mem_iUnion.mp hw
    obtain ⟨_, c, hc, hcEq⟩ := mem_iUnion.mp hj
    exact x.property.2 ⟨c, hc, j, l, hcEq.symm⟩
  let Q (w : S) (l : ℕ) (t : ParameterSpace 1) (y : S) :=
    ∃ ht : t ∈ T, ratIterate (F ⟨t, ht⟩) l y = H t w
  have hFcont (l : ℕ) : Continuous (fun q : T × S => ratIterate (F q.1) l q.2) := by
    rw [hF]
    exact familyIterate_continuous hd B.chart hchart hT hp l
  have hFmap : Continuous (fun q : T × S => (F q.1).val q.2) := by
    have heq : (fun q : T × S => ratIterate (F q.1) 1 q.2) =
        (fun q : T × S => (F q.1).val q.2) := by
      funext q
      exact congrFun (Function.iterate_one (F q.1).val) q.2
    rw [← heq]
    exact hFcont 1
  have hQdata (x : E) (l : ℕ) (hx : ratIterate f l x.val ∈ X) :
      let w := ratIterate f l x.val
      IsClosed (incidence T (Q w l)) ∧
      (∀ t : T, {y | Q w l t.val y}.Finite) ∧
      (∀ t : T, ∀ y, Q w l t.val y → SimpleAt (Q w l) t y) := by
    let w := ratIterate f l x.val
    have hrel (t : T) (y : S) :
        Q w l t.val y ↔ ratIterate (F t) l y = H t.val w :=
      ⟨fun ⟨_, h⟩ => h, fun h => ⟨t.property, h⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · have hHw : Continuous (fun t : T => H t.val w) := by
        rw [continuous_iff_continuousAt]
        exact fun t => (parameterSphereContinuousAt (hH w hx) t.property).comp
          continuous_subtype_val.continuousAt
      convert isClosed_eq (hFcont l) (hHw.comp continuous_fst) using 1
      exact Set.ext fun q => hrel q.1 q.2
    · intro t
      obtain ⟨g, hg⟩ := rat_iterate (F t) l
      apply (rat_fibers_finite g (H t.val w)).subset
      intro y hy
      exact (congrFun hg y).trans ((hrel _ _).mp hy)
    · intro t y hy
      have heq := (hrel _ _).mp hy
      have hnr := hreg x l hx t y heq
      change SimpleAt (fun s z => ∃ hs : s ∈ T,
        ratIterate (familyRat hd B.chart hchart ⟨s, hs⟩) l z = H s w) t y
      exact familyIterate_simple hd B.chart hchart hT hp (hH w hx) heq hnr
  have hexists (x : E) (l : ℕ) (hx : ratIterate f l x.val ∈ X) :
      ∃ g : T → S, IsRootLabel (Q (ratIterate f l x.val) l) g ∧ g zero = x.val := by
    obtain ⟨hcl, hfin, hs⟩ := hQdata x l hx
    have hstart : Q (ratIterate f l x.val) l zero.val x.val := by
      refine ⟨zero.property, ?_⟩
      exact (congrArg (fun g : Rat d => ratIterate g l x.val) hF₀).trans (hH₀ _ hx).symm
    obtain ⟨g, hg, _⟩ := holomorphicRootLabelsOnBall hcl hfin hs zero
    exact ⟨g ⟨x.val, hstart⟩, (hg.1 ⟨x.val, hstart⟩).1, (hg.1 ⟨x.val, hstart⟩).2⟩
  choose l hl using hcontr
  choose g hg using fun x : E => hexists x (l x) (hl x)
  have gcont (x : E) : Continuous (g x) := continuous_isRootLabel (hg x).1
  let h (t : ParameterSpace 1) (x : E) : S := if ht : t ∈ T then g x ⟨t, ht⟩ else D12Complex.sphereInfty
  have hh (t : T) (x : E) : h t.val x = g x t := dite_eq_left t.property
  have same (x : E) (m : ℕ) (hm : ratIterate f m x.val ∈ X)
      {g₁ g₂ : T → S} (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
      (hr₁ : ∀ t : T, ratIterate (F t) m (g₁ t) = H t.val (ratIterate f m x.val))
      (hr₂ : ∀ t : T, ratIterate (F t) m (g₂ t) = H t.val (ratIterate f m x.val))
      (t : T) (he : g₁ t = g₂ t) : g₁ = g₂ := by
    obtain ⟨hcl, hfin, hs⟩ := hQdata x m hm
    exact rootSections_equal (finiteRootCovering hcl hfin hs).2.1 hc₁ hc₂
      (fun s => ⟨s.property, hr₁ s⟩) (fun s => ⟨s.property, hr₂ s⟩) t he
  have root_later (x : E) {k m : ℕ} (hk : ratIterate f k x.val ∈ X) (hm : k ≤ m)
      {t : T} {y : S} (hy : ratIterate (F t) k y = H t.val (ratIterate f k x.val)) :
      ratIterate (F t) m y = H t.val (ratIterate f m x.val) := by
    induction m, hm using Nat.le_induction with
    | base => exact hy
    | succ j hj ih =>
      rw [rat_iterate_succ_apply, ih, rat_iterate_succ_apply, hConj t _ (hlate hk hj)]
  have gstart (x : E) : g x zero = x.val := (hg x).2
  have groot (x : E) (m : ℕ) (hm : ratIterate f m x.val ∈ X) (t : T) :
      ratIterate (F t) m (g x t) = H t.val (ratIterate f m x.val) := by
    obtain ⟨k, hk, hk₀⟩ := hexists x m hm
    have hgm (s : T) : ratIterate (F s) (l x) (g x s) = H s.val (ratIterate f (l x) x.val) := by
      obtain ⟨_, hroot⟩ := (hg x).1.1 s
      exact hroot
    have hkm (s : T) : ratIterate (F s) m (k s) = H s.val (ratIterate f m x.val) := by
      obtain ⟨_, hroot⟩ := hk.1 s
      exact hroot
    have heq := same x (max (l x) m) (hlate (hl x) (le_max_left _ _)) (gcont x)
      (continuous_isRootLabel hk) (fun s => root_later x (hl x) (le_max_left _ _) (hgm s))
      (fun s => root_later x hm (le_max_right _ _) (hkm s)) zero ((gstart x).trans hk₀.symm)
    rw [heq]
    exact hkm t
  let hf : MapsTo f.val E E := basinMotionDomain_forward f
  refine ⟨basinMotionDomain_dense f B.degree_ge_two hne, hf, h₀, h, hPhase, ?_, ?_, ?_, ?_⟩
  · refine ⟨zero.property, ?_, fun x => (hh zero x).trans (gstart x), fun x => (hg x).1.2⟩
    intro t ht x y he
    let s : T := ⟨t, ht⟩
    have hgs : g x s = g y s := (hh s x).symm.trans (he.trans (hh s y))
    let m := max (l x) (l y)
    have hx := hlate (hl x) (le_max_left (l x) (l y))
    have hy := hlate (hl y) (le_max_right (l x) (l y))
    have hxy := hInj s hx hy ((groot x m hx s).symm.trans
      ((congrArg (ratIterate (F s) m) hgs).trans (groot y m hy s)))
    have hEq := same x m hx (gcont x) (gcont y) (groot x m hx)
      (fun t => (groot y m hy t).trans (congrArg (H t.val) hxy.symm)) s hgs
    exact Subtype.ext ((gstart x).symm.trans ((congrFun hEq zero).trans (gstart y)))
  · intro t x
    let y : E := ⟨f.val x.val, hf x.property⟩
    let k (s : T) := (F s).val (g x s)
    have hk : Continuous k := by
      have hpair : Continuous (fun s : T => (s, g x s)) := continuous_id.prodMk (gcont x)
      change Continuous ((fun q : T × S => (F q.1).val q.2) ∘ (fun s : T => (s, g x s)))
      exact Continuous.comp (f := fun s : T => (s, g x s))
        (g := fun q : T × S => (F q.1).val q.2) hFmap hpair
    have hm : ratIterate f (l x) y.val ∈ X := by
      change ratIterate f (l x) (f.val x.val) ∈ X
      rw [rat_iterate_at_step]
      exact hlate (hl x) (Nat.le_succ _)
    have hkr (s : T) : ratIterate (F s) (l x) (k s) =
        H s.val (ratIterate f (l x) y.val) := by
      change ratIterate (F s) (l x) ((F s).val (g x s)) =
        H s.val (ratIterate f (l x) (f.val x.val))
      rw [rat_iterate_at_step, rat_iterate_at_step]
      exact groot x (l x + 1) (hlate (hl x) (Nat.le_succ _)) s
    have hk₀ : k zero = y.val := by simp only [k, hF₀, gstart, y]
    have heq := same y (l x) hm (gcont y) hk (groot y (l x) hm) hkr zero
      ((gstart y).trans hk₀.symm)
    exact (hh t y).trans ((congrFun heq t).trans (congrArg (F t).val (hh t x).symm))
  · intro t x hx
    exact (hh t x).trans (groot x 0 hx t)
  · intro x m hx
    refine ⟨?_, fun t => (congrArg (ratIterate (F t) m) (hh t x)).trans (groot x m hx t), ?_⟩
    · intro t y hy
      have h := hreg x m hx t y hy
      obtain ⟨r, hr⟩ := rat_iterate (F t) m
      have hpos := rat_degree_pos r y
      rw [hr] at hpos
      change ¬ (y ∈ univ ∧ 1 < DegreeDefsSpec.localDegree (ratIterate (F t) m) y) at h
      simp only [mem_univ, true_and] at h
      change DegreeDefsSpec.localDegree (ratIterate (F t) m) y = 1
      exact Nat.le_antisymm (Nat.le_of_not_gt h) hpos
    · intro k hk₀ hkr t
      have heq := same x m hx k.continuous (gcont x) hkr (groot x m hx) zero
        (hk₀.trans (gstart x).symm)
      exact (congrFun heq t).trans (hh t x).symm

end YeChenII
