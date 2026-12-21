import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.CoverLoops
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.CoveringClassification
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.ConnectedCovers
import Mathlib.Topology.LocalAtTarget
import Batteries.Tactic.OpenPrivate

open Function Set P202Specs.Topology
open scoped ContDiff Manifold Topology unitInterval

namespace GeoEleven.D02

open GeoElevenSpecs.D02.ConnectedCovers

section Quotient

variable {C G : Type*} [Group C] [Group G] [TopologicalSpace C] [TopologicalSpace G]
  [IsTopologicalGroup C] (f : C →* G) (hf : BasedUniversalCover f 1 1)
  (Γ : Subgroup C) [Γ.Normal] (hΓ : Γ ≤ f.ker)

include hf in
private theorem quotientBasedCover : BasedCover (QuotientGroup.lift Γ f hΓ) 1 1 := by
  let q := QuotientGroup.lift Γ f hΓ
  let π := QuotientGroup.mk' Γ
  have hπ : IsOpenQuotientMap (π : C → C ⧸ Γ) := QuotientGroup.isOpenQuotientMap_mk
  have hsurj : Surjective q := fun y => by
    obtain ⟨x, hx⟩ := hf.1.2.1 y
    exact ⟨π x, hx⟩
  have hcont : Continuous q := hπ.continuous_comp_iff.mp hf.1.1.continuous
  have hopen : IsOpenMap q := by
    intro U hU
    rw [← hπ.surjective.image_preimage U, image_image]
    exact hf.1.1.isOpenMap _ (hU.preimage hπ.continuous)
  have hdiscf : DiscreteTopology (f.ker : Set C) := (hf.1.1 1).discreteTopology_fiber
  let := hdiscf
  have hπker : IsOpenQuotientMap ((q.ker : Set (C ⧸ Γ)).restrictPreimage (π : C → C ⧸ Γ)) :=
    hπ.restrictPreimage _
  have hd : IsDiscrete (q.ker : Set (C ⧸ Γ)) := by
    rw [SetLike.isDiscrete_iff_discreteTopology, discreteTopology_iff_isOpen_singleton_one]
    let πker : f.ker → q.ker := fun x => ⟨π x, x.property⟩
    have hopenKer : IsOpenMap πker := hπker.isOpenMap
    have hs : IsOpen (πker '' ({1} : Set f.ker)) :=
      hopenKer _ (isOpen_discrete _)
    rw [image_singleton, show πker 1 = 1 from Subtype.ext π.map_one] at hs
    exact hs
  exact ⟨((hopen.isQuotientMap hcont hsurj).isQuotientCoveringMap_of_isDiscrete_ker_monoidHom
    hd).isCoveringMap, hsurj, q.map_one⟩

omit [IsTopologicalGroup C] [Γ.Normal] in
private theorem quotientConnected [ConnectedSpace C] : ConnectedSpace (C ⧸ Γ) :=
  QuotientGroup.mk_surjective.connectedSpace QuotientGroup.continuous_mk

omit [IsTopologicalGroup C] in
private theorem quotientLoopSubgroup
    (endpoint : Pi1 G (1 : G) ≃* f.ker)
    (he : ∀ a : Path (1 : G) 1, (endpoint (loopClass a) : C) =
      hf.1.1.liftPath a 1 (a.source.trans f.map_one.symm) 1)
    (hq : BasedCover (QuotientGroup.lift Γ f hΓ) 1 1) :
    fiberSubgroup ⟨QuotientGroup.lift Γ f hΓ, hq.1.continuous⟩ 1 ⟨1, hq.2.2⟩ =
      (Γ.comap f.ker.subtype).comap endpoint.toMonoidHom := by
  let q := QuotientGroup.lift Γ f hΓ
  let π := QuotientGroup.mk' Γ
  let x : Fiber q 1 := ⟨1, hq.2.2⟩
  have hq' := (basedCover_iff_covering (q : C ⧸ Γ → G) 1 1).mp hq |>.1
  ext g
  obtain ⟨a, rfl⟩ := P202.Topology.loopClass_surjective g
  change _ ↔ (endpoint (loopClass a) : C) ∈ Γ
  rw [← P202.Topology.monodromyStabilizer (C ⧸ Γ) G
    (⟨q, hq.1.continuous⟩ : C(C ⧸ Γ, G)) hq' 1 x, Subtype.ext_iff]
  let L := hf.1.1.liftPath a 1 (a.source.trans f.map_one.symm)
  let M : C(unitInterval, C ⧸ Γ) :=
    ⟨π ∘ L, QuotientGroup.continuous_mk.comp L.continuous⟩
  have hM (t : unitInterval) : q (M t) = a t :=
    congrFun (hf.1.1.liftPath_lifts a 1 (a.source.trans f.map_one.symm)) t
  have hM0 : M 0 = x.val := by
    change π (L 0) = 1
    rw [show L 0 = 1 from hf.1.1.liftPath_zero .., map_one]
  change (fiberAction q 1 x (loopClass a)).val = x.val ↔ _
  rw [P202.Topology.monodromyEndpointFormula (C ⧸ Γ) G q hq' 1 x a M hM hM0]
  change π (L 1) = 1 ↔ _
  rw [he a]
  exact QuotientGroup.eq_one_iff _

end Quotient

theorem quotientCover : quotientCoverType := by
  intro C G _ _ _ _ _ f hf hc Γ hΓ
  let := Γ.normal_of_le_center (hΓ.trans hc)
  let : SimplyConnectedSpace C := hf.2
  obtain ⟨endpoint, -, -, he⟩ := loopEndpointEquivalences f hf.1.1 hc
  let hq := quotientBasedCover f hf Γ hΓ
  exact ⟨hq, quotientConnected Γ, endpoint, he, quotientLoopSubgroup f hf Γ hΓ endpoint he hq⟩

theorem classifyConnectedBasedCover : classifyConnectedBasedCoverType := by
  intro C G D _ _ _ _ _ _ _ _ f hf hc r d hr
  let : SimplyConnectedSpace C := hf.2
  obtain ⟨endpoint, -, -, he⟩ := loopEndpointEquivalences f hf.1.1 hc
  let R : PointedMap D G d (1 : G) := ⟨⟨r, hr.1.continuous⟩, hr.2.2⟩
  let H := R.induced.range
  have hiff (Γ : {Γ : Subgroup C // Γ ≤ f.ker}) :
      (let := Γ.1.normal_of_le_center (Γ.2.trans hc)
       BasedCoverEquiv (QuotientGroup.lift Γ.1 f Γ.2) r 1 d) ↔
        (Γ.1.comap f.ker.subtype).comap endpoint.toMonoidHom = H := by
    let := Γ.1.normal_of_le_center (Γ.2.trans hc)
    let := quotientConnected Γ.1
    let q := QuotientGroup.lift Γ.1 f Γ.2
    let hq := quotientBasedCover f hf Γ.1 Γ.2
    let Q : PointedMap (C ⧸ Γ.1) G 1 (1 : G) := ⟨⟨q, hq.1.continuous⟩, hq.2.2⟩
    have criterion := P202.Topology.CoveringClassification.pointedIsomorphismCriterion
      (C ⧸ Γ.1) D G 1 d 1 Q R ((basedCover_iff_covering _ _ _).mp hq).1
      ((basedCover_iff_covering _ _ _).mp hr).1
    have hgroup : Q.induced.range =
        (Γ.1.comap f.ker.subtype).comap endpoint.toMonoidHom :=
      quotientLoopSubgroup f hf Γ.1 Γ.2 endpoint he hq
    rw [hgroup] at criterion
    exact criterion.symm
  let Γ : {Γ : Subgroup C // Γ ≤ f.ker} :=
    ⟨(H.map endpoint.toMonoidHom).map f.ker.subtype, by
      rintro _ ⟨k, _, rfl⟩
      exact k.property⟩
  have hΓ : (Γ.1.comap f.ker.subtype).comap endpoint.toMonoidHom = H := by
    change (((H.map endpoint.toMonoidHom).map f.ker.subtype).comap f.ker.subtype).comap
      endpoint.toMonoidHom = H
    rw [Subgroup.comap_map_eq_self_of_injective f.ker.subtype_injective,
      Subgroup.comap_map_eq_self_of_injective endpoint.injective]
  refine ⟨Γ, (hiff Γ).mpr hΓ, fun K hK => ?_⟩
  apply Subtype.ext
  have hEq := ((hiff K).mp hK).trans hΓ.symm
  ext x
  by_cases hx : x ∈ f.ker
  · let k : f.ker := ⟨x, hx⟩
    have hm := SetLike.ext_iff.mp hEq (endpoint.symm k)
    change (endpoint (endpoint.symm k) : C) ∈ K.1 ↔
      (endpoint (endpoint.symm k) : C) ∈ Γ.1 at hm
    simpa only [MulEquiv.apply_symm_apply] using hm
  · exact ⟨fun h => (hx (K.2 h)).elim, fun h => (hx (Γ.2 h)).elim⟩

section Smoothness

variable {E F V M N P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]
  [TopologicalSpace P] [ChartedSpace V P]

private theorem smoothCoverLift {g : M → N} {p : N → P}
    (hp : IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ p)
    (hg : Continuous g) (hpg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (p ∘ g)) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ g := by
  intro x
  let h := hp (g x)
  exact (h.contMDiffAt_localInverse.comp x (hpg x)).congr_of_eventuallyEq
    (h.localInverse_eventuallyEq_left.comp_tendsto hg.continuousAt).symm

private theorem smoothCoverDescent {p : M → N} {q : N → P}
    (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p) (hs : Surjective p)
    (hqp : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ (q ∘ p)) :
    ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ q := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  let h := hp x
  have hl := (hqp (h.localInverse (p x))).comp (p x) h.contMDiffAt_localInverse
  exact hl.congr_of_eventuallyEq (h.localInverse_eventuallyEq_right.fun_comp q).symm

end Smoothness

open private localDiffeomorph_of_sections from MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.DiscreteQuotient

theorem smoothQuotientCover : smoothQuotientCoverType := by
  intro E C G _ _ _ _ _ _ _ _ _ _ _ _ _ f hf hc hfLocal Γ hΓ
  let : SimplyConnectedSpace C := hf.2
  let : IsTopologicalGroup C := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let := Γ.normal_of_le_center (hΓ.trans hc)
  let π := QuotientGroup.mk' Γ
  let q := QuotientGroup.lift Γ f hΓ
  have hdisc : IsDiscrete (Γ : Set C) :=
    (isDiscrete_iff_discreteTopology.mpr (hf.1.1 1).discreteTopology_fiber).mono hΓ
  obtain ⟨_, hT, hCount, B, charts, mQ, lQ, hπSmooth, _, hs, hπ, _⟩ :=
    discreteCentralQuotient (E := E) Γ (hΓ.trans hc) hdisc
  let := charts
  let := mQ
  let := lQ
  have hq := quotientBasedCover f hf Γ hΓ
  have hqSmooth : ContMDiff 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ (q : C ⧸ Γ → G) :=
    smoothCoverDescent hπ hs hfLocal.contMDiff
  have hqLocal : IsLocalDiffeomorph 𝓘(ℝ, B) 𝓘(ℝ, E) ∞ (q : C ⧸ Γ → G) := by
    apply localDiffeomorph_of_sections hqSmooth hq.1.isLocalHomeomorph
    intro y
    obtain ⟨x, rfl⟩ := hs y
    let h := hfLocal x
    refine ⟨h.localInverse.source, π ∘ h.localInverse, h.localInverse_open_source,
      h.localInverse_mem_source, hπSmooth.comp_contMDiffOn h.contMDiffOn_localInverse,
      congrArg π (h.localInverse_left_inv h.localInverse_mem_target), ?_⟩
    exact fun z hz => h.localInverse_right_inv hz
  refine ⟨hT, hCount, B, charts, mQ, lQ, hπ, hqLocal, ?_⟩
  intro F D _ _ _ _ r hr H hover
  have hforward : (r ∘ H) = q := funext hover
  have hback : ((q : C ⧸ Γ → G) ∘ H.symm) = r := by
    funext y
    exact (hover (H.symm y)).symm.trans (congrArg r (H.apply_symm_apply y))
  exact ⟨{ toEquiv := H.toEquiv
           contMDiff_toFun := smoothCoverLift hr H.continuous (hforward.symm ▸ hqSmooth)
           contMDiff_invFun := smoothCoverLift hqLocal H.symm.continuous (hback.symm ▸ hr.contMDiff) },
    fun _ => rfl⟩

theorem coverEquivMapMul : coverEquivMapMulType := by
  intro Q D G _ _ _ _ _ _ _ _ _ q r hr H he hover
  have h := hr.eq_of_comp_eq
    (g₁ := fun p : Q × Q => H (p.1 * p.2))
    (g₂ := fun p : Q × Q => H p.1 * H p.2)
    (H.continuous.comp continuous_mul)
    ((H.continuous.comp continuous_fst).mul (H.continuous.comp continuous_snd))
    (funext fun p => by simp only [comp_apply, hover, map_mul])
    (1, 1) (by simp [he])
  exact fun x y => congrFun h (x, y)

set_option linter.overlappingInstances false in
theorem discreteCentralSmoothCover : Specs.GeoEleven.DiscreteQuotient.discreteCentralQuotientType :=
  discreteCentralQuotient

end GeoEleven.D02
