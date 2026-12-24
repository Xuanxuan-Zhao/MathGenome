import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClMotionhomeo
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMotionlift
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamClosure
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ParamEarlymotion
import MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Orientation
import Mathlib.Topology.UniformSpace.HeineCantor
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch15.CompatibleExhaustion

noncomputable section

namespace YeChenII

open Set Metric Filter Function
open scoped Topology
open DiskSpec (S)
open RatdefsSpec (Rat ratIterate)
open DegreeDefsSpec (localDegree criticalSet)
open ClParamdefsSpec (ParameterSpace ParameterSphereHolomorphicOn IsHolomorphicMotion)
open ClMotionhomeoSpec

open private rat_continuous rat_openMap from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.JuliaExist
open private holomorphic_restrict chart_open_preimage from MathGenome.Internal.RationalMapsRigidity.YeChenII.Foundations.Germs
open private parameterSphereContinuousAt from MathGenome.Internal.RationalMapsRigidity.YeChenII.Rigidity.ClMulti

/-- Inside any prescribed source neighborhood, a smaller neighborhood counts
the local degree by fibers over nearby distinct target points. -/
private theorem nearby_fiber_card {d : ℕ} (f : Rat d) (x : S) {U : Set S}
    (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V W : Set S, IsOpen V ∧ IsOpen W ∧ x ∈ V ∧ f.val x ∈ W ∧ V ⊆ U ∧
      ∀ y ∈ W, y ≠ f.val x → {z ∈ V | f.val z = y}.ncard = localDegree f.val x := by
  let c := GermSpec.chosenChart .sphere x
  let e := GermSpec.chosenChart .sphere (f.val x)
  let C := GermSpec.chart c
  let E := GermSpec.chart e
  have hc : x ∈ C.source := Germs.chart_valid .sphere x
  have he : f.val x ∈ E.source := Germs.chart_valid .sphere (f.val x)
  have hnon : GermSpec.ComponentwiseNonconstant U f.val := by
    let : LocallyConnectedSpace S := D12Complex.Ch15.sphere_locallyConnected
    intro z hz hconst
    have hopen := rat_openMap f _ (hU.connectedComponentIn (x := z))
    have heq : f.val '' connectedComponentIn U z = {f.val z} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ?_)
      · rintro _ ⟨p, hp, rfl⟩
        exact mem_singleton_iff.mpr (hconst hp)
      · exact ⟨z, mem_connectedComponentIn hz, rfl⟩
    rw [heq] at hopen
    exact not_isOpen_singleton _ hopen
  obtain ⟨r, A, _, _, hr, _, hxA, hA, hpair, _, _, _, hcount, _⟩ :=
    Germs.power_normal_form (M := .sphere) (N := .sphere) c e
      (holomorphic_restrict (rat_holomorphic f) hU (subset_univ U)) hnon hx hc he
  let P := ball (E (f.val x)) (r ^ localDegree f.val x)
  refine ⟨C.source ∩ C ⁻¹' A, E.source ∩ E ⁻¹' P,
    chart_open_preimage c hpair.1.1, chart_open_preimage e isOpen_ball,
    ⟨hc, hxA⟩, ⟨he, mem_ball_self (pow_pos hr _)⟩, ?_, ?_⟩
  · intro z hz
    have hh := (hA hz.2).2
    rw [mem_preimage, C.left_inv hz.1] at hh
    exact hh.1
  · intro y hy hyne
    have hneq : E y ≠ E (f.val x) := fun eq => hyne (E.injOn hy.1 he eq)
    have hbij : BijOn C {z ∈ C.source ∩ C ⁻¹' A | f.val z = y}
        {w ∈ A | GermSpec.coordinateMap c e f.val w = E y} := by
      refine ⟨?_, C.injOn.mono (fun _ hz => hz.1.1), ?_⟩
      · intro z hz
        exact ⟨hz.1.2, by
          change E (f.val (C.symm (C z))) = E y
          rw [C.left_inv hz.1.1, hz.2]⟩
      · intro w hw
        have ht := hA hw.1
        have hw' := C.right_inv ht.1
        refine ⟨C.symm w, ⟨⟨C.map_target ht.1, ?_⟩, E.injOn ht.2.2 hy.1 hw.2⟩, hw'⟩
        change C (C.symm w) ∈ A
        rw [hw']
        exact hw.1
    rw [hbij.ncard_eq]
    simpa only [Germs.sphere_degree] using (hcount (E y) hy.2 hneq).2

/-- The conjugacy sends the smaller local fiber injectively into the larger one. -/
private theorem localDegree_le_of_conjugacy {d k : ℕ} (f : Rat d) (g : Rat k)
    (H : S ≃ₜ S) (h : ∀ z, H (f.val z) = g.val (H z)) (x : S) :
    localDegree f.val x ≤ localDegree g.val (H x) := by
  obtain ⟨V, W, hV, hW, hxV, hxW, _, hg⟩ :=
    nearby_fiber_card g (H x) isOpen_univ (mem_univ _)
  obtain ⟨A, B, _, hB, _, hxB, hAV, hf⟩ :=
    nearby_fiber_card f x (hV.preimage H.continuous) hxV
  have hW' : H (f.val x) ∈ W := (h x).symm ▸ hxW
  have ho := hB.inter (hW.preimage H.continuous)
  have hnear : ∀ᶠ y in 𝓝[≠] (f.val x), y ∈ B ∩ H ⁻¹' W :=
    nhdsWithin_le_nhds (ho.mem_nhds ⟨hxB, hW'⟩)
  obtain ⟨y, hy, hne⟩ := (hnear.and (self_mem_nhdsWithin (s := {f.val x}ᶜ))).exists
  have hyne : y ≠ f.val x := hne
  rw [← hf y hy.1 hyne, ← hg (H y) hy.2 (fun he => hyne (H.injective (he.trans (h x).symm)))]
  refine ncard_le_ncard_of_injOn H (fun z hz => ⟨hAV hz.1, (h z).symm.trans (congrArg H hz.2)⟩)
    H.injective.injOn ((rat_fibers_finite g (H y)).subset fun _ hz => hz.2)

private theorem localDegree_of_conjugacy {d k : ℕ} (f : Rat d) (g : Rat k)
    (H : S ≃ₜ S) (h : ∀ z, H (f.val z) = g.val (H z)) (x : S) :
    localDegree g.val (H x) = localDegree f.val x := by
  refine le_antisymm ?_ (localDegree_le_of_conjugacy f g H h x)
  have hh (z : S) : H.symm (g.val z) = f.val (H.symm z) := by
    apply H.injective
    rw [H.apply_symm_apply, h, H.apply_symm_apply]
  simpa only [H.symm_apply_apply] using localDegree_le_of_conjugacy g f H.symm hh (H x)

private theorem sphereHolomorphic_comp_parameter {m n : ℕ}
    {U : Set (ParameterSpace m)} {V : Set (ParameterSpace n)}
    {p : ParameterSpace m → ParameterSpace n} {h : ParameterSpace n → S}
    (hU : IsOpen U) (hp : DifferentiableOn ℂ p U) (hpV : MapsTo p U V)
    (hh : ParameterSphereHolomorphicOn V h) : ParameterSphereHolomorphicOn U (h ∘ p) := by
  refine ⟨hU, fun t ht => ?_⟩
  obtain ⟨c, W, hW, hw, _, hmap, hdiff⟩ := hh.2 (p t) (hpV ht)
  have hpre := hp.continuousOn.isOpen_inter_preimage hU hW
  exact ⟨c, U ∩ p ⁻¹' W, hpre, ⟨ht, hw⟩, inter_subset_left, fun _ hs => hmap hs.2,
    hdiff.comp (hp.mono inter_subset_left) (fun _ hs => hs.2)⟩

private theorem dense_sphere_three {E : Set S} (hd : Dense E) :
    ∃ a b c : E, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  have hinf : E.Infinite := by
    intro hf
    have he := hd.closure_eq
    rw [hf.isClosed.closure_eq] at he
    exact infinite_univ (he ▸ hf)
  obtain ⟨a, ha, _⟩ := hinf.exists_notMem_finset ∅
  obtain ⟨b, hb, hba⟩ := hinf.exists_notMem_finset {a}
  obtain ⟨c, hc, hcab⟩ := hinf.exists_notMem_finset {a, b}
  refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ?_, ?_, ?_⟩
  · intro h
    exact hba (Finset.mem_singleton.mpr (congrArg Subtype.val h).symm)
  · intro h
    have he : a = c := congrArg Subtype.val h
    exact hcab (he ▸ Finset.mem_insert_self a {b})
  · intro h
    have he : b = c := congrArg Subtype.val h
    exact hcab (he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))

open ClBallSpec (ParameterBall)
open ClRecorddefsSpec (BasinRecords BasinPhase ConstantBasinDataDisk)

private theorem basinMotion_full {d : ℕ} {B : ParameterBall d} {R : BasinRecords B}
    {base : R.toBasinCoordinates.domain} (D : ConstantBasinDataDisk R base) :
    let C := R.toBasinCoordinates
    let f := C.rat base
    let X := C.trappingSet base
    let T := ball (0 : ParameterSpace 1) D.radius
    let e := (OrthonormalBasis.singleton (Fin 1) ℂ).repr
    let b : T → C.domain := fun t =>
      ⟨D.parameter (e.symm t.val), D.mapsTo (by
        rw [mem_ball, ← e.symm.map_zero, e.symm.dist_map]
        exact t.property)⟩
    DynSpec.fatouSet f = ⋃ l : ℕ, ratIterate f l ⁻¹' X →
    ∃ h : ParameterSpace 1 → S → S,
      IsHolomorphicMotion 0 D.radius 0 univ (fun t x => h t x.val) ∧
      Continuous (fun p : T × S => h p.1.val p.2) ∧
      (∀ (t : T) x, h t.val (f.val x) = (C.rat (b t)).val (h t.val x)) ∧
      (∀ (t : T) (j : BasinPhase B) x,
        x ∈ (C.phaseChart j).disk base.val (C.phaseRadius j.1) →
        h t.val x = ((C.phaseChart j).chart.symm
          ((b t).val, ((C.phaseChart j).chart (base.val, x)).2)).2) := by
  intro C f X T e b hexh
  classical
  let E := ClMotionliftSpec.basinMotionDomain f
  let p (t : ParameterSpace 1) := D.parameter (e.symm t)
  have hpzero : p 0 = base.val := by
    dsimp [p]
    rw [e.symm.map_zero, D.at_zero]
  have hdisk : MapsTo e.symm T (ball 0 D.radius) := by
    intro t ht
    rw [mem_ball, ← e.symm.map_zero, e.symm.dist_map]
    exact ht
  have hp : DifferentiableOn ℂ p T :=
    D.holomorphic.comp e.symm.toContinuousLinearEquiv.differentiable.differentiableOn hdisk
  have hXfatou : X ⊆ DynSpec.fatouSet f := by
    intro x hx
    rw [hexh]
    exact mem_iUnion.mpr ⟨0, hx⟩
  by_cases hF : (DynSpec.fatouSet f).Nonempty
  · obtain ⟨hd, hf, h₀, h, hphase, hmot, hconj, hagree, _⟩ := basinMotionLift D hF hexh
    obtain ⟨H, hm, hh, hc, _, _⟩ := holomorphicMotion_closure (dense_sphere_three hd) hmot
    let H' (t : ParameterSpace 1) (x : S) := H t ⟨x, hd x⟩
    have hcont : Continuous (fun q : T × S => H' q.1.val q.2) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.subtype_mk _))
    have hs (t : T) : Continuous (H' t.val) := hcont.comp (continuous_const.prodMk continuous_id)
    refine ⟨H', ⟨hm.1, ?_, ?_, ?_⟩, hcont, ?_, ?_⟩
    · intro t ht x y hxy
      apply Subtype.ext
      have he := hm.2.1 t ht hxy
      exact congrArg (fun z : closure E => z.val) he
    · intro x
      exact hm.2.2.1 ⟨x.val, hd x.val⟩
    · intro x
      exact hm.2.2.2 ⟨x.val, hd x.val⟩
    · intro t
      suffices H' t.val ∘ f.val = (C.rat (b t)).val ∘ H' t.val by
        exact fun x => congrFun this x
      apply Continuous.ext_on hd ((hs t).comp (rat_continuous f))
        ((rat_continuous (C.rat (b t))).comp (hs t))
      intro x hx
      change H' t.val (f.val x) = (C.rat (b t)).val (H' t.val x)
      exact (hh t.val t.property ⟨f.val x, hf hx⟩).trans
        ((hconj t ⟨x, hx⟩).trans (congrArg (C.rat (b t)).val (hh t.val t.property ⟨x, hx⟩)).symm)
    · intro t j
      let L := C.phaseChart j
      let V := L.disk base.val (C.phaseRadius j.1)
      let P (x : S) := (base.val, x)
      let Q (x : S) := ((b t).val, (L.chart (P x)).2)
      let G (x : S) := (L.chart.symm (Q x)).2
      have hV := BasinPhaseChart.isOpen_disk L (C.contains_closedBall base j)
      have hmem (x : S) (hx : x ∈ V) := (BasinPhaseChart.mem_disk_iff L (C.contains_closedBall base j)).mp hx
      have hQ : ContinuousOn Q V :=
        continuousOn_const.prodMk (continuous_snd.continuousOn.comp
          (L.chart.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (fun x hx => (hmem x hx).1)) (mapsTo_univ _ _))
      have hG : ContinuousOn G V :=
        continuous_snd.continuousOn.comp (L.chart.symm.continuousOn.comp hQ
          (fun x hx => C.contains_closedBall (b t) j _ (ball_subset_closedBall (hmem x hx).2)))
          (mapsTo_univ _ _)
      have hEq : EqOn (H' t.val) G (E ∩ V) := by
        intro x hx
        exact (hh t.val t.property ⟨x, hx.1⟩).trans
          ((hagree t ⟨x, hx.1⟩ (mem_iUnion.mpr ⟨j, hx.2⟩)).trans (hphase t j x hx.2))
      apply hEq.of_subset_closure (hs t).continuousOn hG inter_subset_right
      simpa only [inter_comm] using hd.open_subset_closure_inter hV
  · have hfat : DynSpec.fatouSet f = ∅ := not_nonempty_iff_eq_empty.mp hF
    have hJ : DynSpec.juliaSet f = univ := by simp [DynSpec.juliaSet, hfat]
    let bp : T → B.ball := fun t => ⟨(b t).val, C.subset_ball (b t).property⟩
    let b₀ : B.ball := ⟨base.val, C.subset_ball base.property⟩
    obtain ⟨G, hf, hm, hc, hconj⟩ := ((parameterBall_earlyMotion B).2 b₀).1
    let H (t : ParameterSpace 1) (x : S) := G (p t) ⟨x, hJ.symm ▸ mem_univ x⟩
    have hbp : Continuous bp := (hp.continuousOn.domRestrict).subtype_mk _
    refine ⟨H, ⟨mem_ball_self D.radius_pos, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro t ht x y hxy
      apply Subtype.ext
      have he := hm.2.1 (p t) (bp ⟨t, ht⟩).property hxy
      exact congrArg (fun z : DynSpec.juliaSet f => z.val) he
    · intro x
      change G (p 0) _ = _
      rw [hpzero]
      exact hm.2.2.1 _
    · intro x
      exact sphereHolomorphic_comp_parameter isOpen_ball hp
        (fun t ht => (bp ⟨t, ht⟩).property) (hm.2.2.2 ⟨x.val, hJ.symm ▸ mem_univ x.val⟩)
    · exact hc.comp ((hbp.comp continuous_fst).prodMk (continuous_snd.subtype_mk _))
    · intro t x
      exact ((hconj (bp t)).2 ⟨x, hJ.symm ▸ mem_univ x⟩).symm
    · intro t j x hx
      exact (hF ⟨x, hXfatou (mem_iUnion.mpr ⟨j, hx⟩)⟩).elim

private theorem continuous_label_eq {P Y I : Type*} [TopologicalSpace P] [PreconnectedSpace P]
    [TopologicalSpace Y] [T2Space Y] [Finite I] {q : P → Y} {c : I → P → Y}
    (hq : Continuous q) (hc : ∀ i, Continuous (c i))
    (hinj : ∀ t, Injective (fun i => c i t)) (hlab : ∀ t, ∃ j, q t = c j t)
    {t₀ : P} {i : I} (h₀ : q t₀ = c i t₀) (t : P) : q t = c i t := by
  let A : Set P := {s | q s = c i s}
  have hAc : Aᶜ = ⋃ j : {j : I // j ≠ i}, {s | q s = c j.val s} := by
    ext s
    constructor
    · intro hs
      obtain ⟨j, hj⟩ := hlab s
      exact mem_iUnion.mpr ⟨⟨j, fun he => hs (by
        change q s = c i s
        simpa only [he] using hj)⟩, hj⟩
    · intro hs he
      obtain ⟨j, hj⟩ := mem_iUnion.mp hs
      exact j.property (hinj s (hj.symm.trans he))
  have hclosed : IsClosed A := isClosed_eq hq (hc i)
  have hopen : IsOpen A := isClosed_compl_iff.mp (by
    rw [hAc]
    exact isClosed_iUnion_of_finite fun j => isClosed_eq hq (hc j.val))
  have hall := (show IsClopen A from ⟨hclosed, hopen⟩).eq_univ ⟨t₀, h₀⟩
  exact show t ∈ A from hall ▸ mem_univ t

private theorem motion_small_surjective {R : ℝ} {h : ParameterSpace 1 → S → S}
    (hR : 0 < R) (h₀ : ∀ x, h 0 x = x)
    (hc : Continuous (fun p : (ball (0 : ParameterSpace 1) R) × S => h p.1.val p.2)) :
    ∃ r > (0 : ℝ), r ≤ R ∧ ∀ t ∈ ball (0 : ParameterSpace 1) r, Surjective (h t) := by
  let T := ball (0 : ParameterSpace 1) R
  let zero : T := ⟨0, mem_ball_self hR⟩
  let : LocallyCompactSpace T := isOpen_ball.locallyCompactSpace
  obtain ⟨m, ht, hm, _⟩ := sphericalMetric
  let : MetricSpace S := m.replaceTopology ht.symm
  obtain ⟨ε, hε, hsurj⟩ := surjective_of_sphericalDist_lt
  have hunif : TendstoUniformly (fun t : T => h t.val) (h 0) (𝓝 zero) :=
    Continuous.tendstoUniformly (fun t : T => h t.val) hc zero
  have hl := Metric.tendstoUniformly_iff.mp hunif ε hε
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hl
  refine ⟨min R δ, lt_min hR hδ, min_le_left _ _, fun t ht' => ?_⟩
  let s : T := ⟨t, ball_subset_ball (min_le_left _ _) ht'⟩
  have hs : s ∈ ball zero δ := ball_subset_ball (min_le_right _ _) ht'
  refine hsurj (h s.val) (hc.comp (continuous_const.prodMk continuous_id)) fun x => ?_
  specialize hsub hs x
  rw [dist_comm] at hsub
  change @dist S m.toDist (h t x) (h 0 x) < ε at hsub
  simpa only [hm, h₀] using hsub

/-- Extend the basin motion and track the marked critical orbits on one disk. -/
theorem basinMotionHomeomorph : basinMotionHomeomorph_type := by
  intro d B R base D C f X T e b hexh
  classical
  obtain ⟨h, hmot, hc, hconj, hphase⟩ := basinMotion_full D hexh
  have h₀ (x : S) : h 0 x = x := hmot.2.2.1 ⟨x, mem_univ x⟩
  obtain ⟨r, hr, hrD, hsurj⟩ := motion_small_surjective D.radius_pos h₀ hc
  let U := ball (0 : ParameterSpace 1) r
  let inc (t : U) : T := ⟨t.val, ball_subset_ball hrD t.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hcont : Continuous (fun p : U × S => h p.1.val p.2) :=
    hc.comp ((hinc.comp continuous_fst).prodMk continuous_snd)
  have hinj (t : T) : Injective (h t.val) := by
    intro x y hxy
    exact congrArg Subtype.val (hmot.2.1 t.val t.property
      (a₁ := ⟨x, mem_univ x⟩) (a₂ := ⟨y, mem_univ y⟩) hxy)
  have hhomeo (t : U) : ∃ H : S ≃ₜ S, ∀ x, H x = h t.val x := by
    let eqv := Equiv.ofBijective (h t.val) ⟨hinj (inc t), hsurj t.val t.property⟩
    have hs : Continuous (h t.val) := hcont.comp (continuous_const.prodMk continuous_id)
    exact ⟨eqv.toHomeomorphOfContinuousClosed hs hs.isClosedMap, fun _ => rfl⟩
  have hdeg (t : U) (x : S) :
      localDegree (C.rat (b (inc t))).val (h t.val x) = localDegree f.val x := by
    obtain ⟨H, hH⟩ := hhomeo t
    simpa only [hH] using localDegree_of_conjugacy f (C.rat (b (inc t))) H
      (fun x => by simpa only [hH] using hconj (inc t) x) x
  let p (t : ParameterSpace 1) := D.parameter (e.symm t)
  have hdisk : MapsTo e.symm T (ball 0 D.radius) := by
    intro t ht
    rw [mem_ball, ← e.symm.map_zero, e.symm.dist_map]
    exact ht
  have hp : DifferentiableOn ℂ p T :=
    D.holomorphic.comp e.symm.toContinuousLinearEquiv.differentiable.differentiableOn hdisk
  have hlabel (t : U) (i : Fin (2 * d - 2)) :
      h t.val (B.criticalPoint i base.val) = B.criticalPoint i (b (inc t)).val := by
    let u₀ : U := ⟨0, mem_ball_self hr⟩
    let q (s : U) := h s.val (B.criticalPoint i base.val)
    let c (j : Fin (2 * d - 2)) (s : U) := B.criticalPoint j (b (inc s)).val
    let bp (s : U) : B.ball := ⟨(b (inc s)).val, C.subset_ball (b (inc s)).property⟩
    have hbp : Continuous bp := (hp.continuousOn.domRestrict.comp hinc).subtype_mk _
    have hq : Continuous q := hcont.comp (continuous_id.prodMk continuous_const)
    have hcl (j : Fin (2 * d - 2)) : Continuous (c j) :=
      (ContinuousOn.domRestrict (show ContinuousOn (B.criticalPoint j) B.ball from
        fun z hz => (parameterSphereContinuousAt (B.critical_holomorphic j) hz).continuousWithinAt)).comp hbp
    have hcrit (s : U) : q s ∈ criticalSet univ (B.rat (bp s)).val := by
      change q s ∈ criticalSet univ (C.rat (b (inc s))).val
      refine ⟨mem_univ _, ?_⟩
      change 1 < localDegree (C.rat (b (inc s))).val (q s)
      rw [hdeg s, show localDegree f.val (B.criticalPoint i base.val) = 2 from
        B.critical_simple ⟨base.val, C.subset_ball base.property⟩ i]
      decide
    have hbase : q u₀ = c i u₀ := by
      change h 0 (B.criticalPoint i base.val) = B.criticalPoint i (D.parameter (e.symm 0))
      rw [e.symm.map_zero, D.at_zero, h₀]
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_ball
    exact continuous_label_eq hq hcl (fun s => B.critical_injective _ (bp s).property)
      (fun s => by
        have hs : q s ∈ range (fun j => B.criticalPoint j (bp s).val) :=
          (B.critical_exhaustive (bp s)).symm ▸ hcrit s
        obtain ⟨j, hj⟩ := hs
        exact ⟨j, hj.symm⟩) hbase t
  refine ⟨r, hr, hrD, h, ⟨mem_ball_self hr, ?_, fun x => h₀ x.val, ?_⟩, hcont, ?_⟩
  · intro t ht x y hxy
    exact Subtype.ext (hinj (inc ⟨t, ht⟩) hxy)
  · intro x
    refine ⟨isOpen_ball, fun t ht => ?_⟩
    obtain ⟨c, V, hV, htV, _, hmap, hd⟩ := hmot.2.2.2 x |>.2 t (ball_subset_ball hrD ht)
    exact ⟨c, U ∩ V, isOpen_ball.inter hV, ⟨ht, htV⟩, inter_subset_left,
      fun _ hs => hmap hs.2, hd.mono inter_subset_right⟩
  · intro t ht
    let s : U := ⟨t.val, ht⟩
    refine ⟨hhomeo s, hconj t, hphase t, hdeg s, hlabel s, ?_⟩
    intro x i a n hx
    have hs : Semiconj (h t.val) f.val (C.rat (b t)).val := hconj t
    change (C.rat (b t)).val^[n] (h t.val x) =
      (C.rat (b t)).val^[a] (B.criticalPoint i (b t).val)
    rw [← hs.iterate_right n x, ← hlabel s i]
    exact (congrArg (h t.val) hx).trans (hs.iterate_right a _)

end YeChenII
