import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ConnectedFibre
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.Principal
import MathGenome.Internal.RiemannianGeometry02.Geo0702.Holonomy.OneSheet
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Topology
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Algebra.Group.Quotient

set_option autoImplicit false

namespace Geo0702.Holonomy

open Set Topology

universe u

variable {M P G : Type u} [TopologicalSpace M] [TopologicalSpace P]
  [TopologicalSpace G] [Group G]

noncomputable section

private def cosetRepresentation [IsTopologicalGroup G] (K : Subgroup G) :
    ContinuousRepresentation G (G ⧸ K) where
  rep := MulAction.toPermHom G (G ⧸ K)
  continuous_apply := continuous_smul

private theorem associatedChart_symm_proj {F : Type u} [TopologicalSpace F]
    (B : PrincipalBundle G M P) (R : ContinuousRepresentation G F)
    (c : PrincipalChart B.proj B.action) (z : c.baseSet × F) :
    associatedProj B R.rep ((associatedChart B R c).symm z).val = z.1.val :=
  Specs.Geo0702.Core.Principal.PrincipalChart.section_proj c z.1

private theorem associatedCovering {F : Type u} [TopologicalSpace F] [DiscreteTopology F]
    (B : PrincipalBundle G M P) (R : ContinuousRepresentation G F) :
    IsCoveringMap (associatedProj B R.rep) := by
  intro x
  obtain ⟨c, _, hx⟩ := B.covers x
  have h : IsEvenlyCovered (associatedProj B R.rep) x F := by
    refine ⟨inferInstance, c.baseSet, hx, c.isOpen_baseSet, ?_, associatedChart B R c, ?_⟩
    · exact c.isOpen_baseSet.preimage
        (Specs.Geo0702.Core.Principal.continuous_associatedProj B R.rep)
    · intro z
      simpa only [Homeomorph.symm_apply_apply] using
        (associatedChart_symm_proj B R c (associatedChart B R c z)).symm
  exact h.to_isEvenlyCovered_preimage

/-- The associated bundle with fibre the cosets of the identity component is the
quotient of the total space by that component. The one-sheet theorem applied to
its projection forces every element of the structure group into the component. -/
theorem connectedFibre : Specs.Geo0702.Holonomy.ConnectedFibre.ConnectedFibreType.{u} := by
  intro M P G _ _ _ _ _ _ n d S L H D
  let : LocallyPathConnectedSpace M :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace S.topologicalManifold
  let : LocallyPathConnectedSpace G :=
    SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace L.topologicalManifold
  let B := D.toPrincipalBundle
  let := B.group_topology
  let K := Subgroup.connectedComponentOfOne G
  let : DiscreteTopology (G ⧸ K) :=
    QuotientGroup.discreteTopology (show IsOpen (connectedComponent (1 : G)) from
      isOpen_connectedComponent)
  let R := cosetRepresentation K
  let e : G ⧸ K := QuotientGroup.mk 1
  let q : P → AssociatedTotal B R.rep := fun p => associatedMk B R.rep p e
  have hact (p : P) (g : G) :
      q (B.action.act p g) = associatedMk B R.rep p (QuotientGroup.mk g) := by
    have hg : R.rep g e = QuotientGroup.mk g := by
      change QuotientGroup.mk (s := K) (g * 1) = QuotientGroup.mk g
      rw [mul_one]
    exact (associatedRelation B R.rep p g e).trans (congrArg (associatedMk B R.rep p) hg)
  have hq : IsQuotientMap q := by
    have cq : Continuous q :=
      continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)
    apply IsQuotientMap.of_comp B.continuous_action cq
    have hm : IsOpenQuotientMap
        (Prod.map (id : P → P) (QuotientGroup.mk (s := K))) :=
      IsOpenQuotientMap.id.prodMap QuotientGroup.isOpenQuotientMap_mk
    have he : q ∘ (fun z : P × G => B.action.act z.1 z.2) =
        Quotient.mk (associatedSetoid B R.rep) ∘
          Prod.map (id : P → P) (QuotientGroup.mk (s := K)) :=
      funext fun z => hact z.1 z.2
    rw [he]
    exact isQuotientMap_quotient_mk'.comp hm.isQuotientMap
  have orbit_eq (p p' : P) :
      q p = q p' ↔ ∃ g ∈ K, p' = B.action.act p g := by
    constructor
    · intro h
      obtain ⟨g, hg, hv⟩ := Quotient.exact h
      have hmk : (QuotientGroup.mk (s := K) 1 : G ⧸ K) = QuotientGroup.mk g⁻¹ := by
        change QuotientGroup.mk (s := K) 1 = QuotientGroup.mk (g⁻¹ * 1) at hv
        simpa only [mul_one] using hv
      have hmem : g⁻¹ ∈ K := by
        simpa only [inv_one, one_mul] using QuotientGroup.eq.mp hmk
      exact ⟨g, (K.inv_mem_iff).mp hmem, hg⟩
    · rintro ⟨g, hg, rfl⟩
      have hmk : (QuotientGroup.mk (s := K) 1 : G ⧸ K) = QuotientGroup.mk g :=
        QuotientGroup.eq.mpr (by simpa only [inv_one, one_mul] using hg)
      rw [hact, ← hmk]
  let : ConnectedSpace (AssociatedTotal B R.rep) := hq.surjective.connectedSpace hq.continuous
  let π := associatedProj B R.rep
  have hπ : Function.Surjective π := by
    intro x
    obtain ⟨c, _, hx⟩ := B.covers x
    exact ⟨((associatedChart B R c).symm (⟨x, hx⟩, e)).val,
      associatedChart_symm_proj B R c (⟨x, hx⟩, e)⟩
  obtain ⟨h, hh, _⟩ := oneSheet π (associatedCovering B R) hπ
  have hinj : Function.Injective π := by
    intro x y hxy
    exact h.injective ((hh x).trans (hxy.trans (hh y).symm))
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  obtain ⟨c, _, hc⟩ := B.covers (B.proj p)
  have hK : connectedComponent (1 : G) = univ := by
    refine eq_univ_of_forall fun g => ?_
    have hsame : q p = q (B.action.act p g) := hinj (B.proj_act p g).symm
    obtain ⟨k, hk, he⟩ := (orbit_eq p (B.action.act p g)).mp hsame
    have hm (a : G) : B.proj (B.action.act p a) ∈ c.baseSet := by
      rwa [B.proj_act]
    have he' := congrArg (fun z => (c.trivialization z).2)
      (Subtype.ext (a1 := ⟨B.action.act p g, hm g⟩)
        (a2 := ⟨B.action.act p k, hm k⟩) he)
    rw [c.equivariant ⟨p, hc⟩ g (hm g), c.equivariant ⟨p, hc⟩ k (hm k)] at he'
    change g ∈ K
    rwa [mul_left_cancel he']
  exact connectedSpace_iff_univ.mpr (hK ▸ isConnected_connectedComponent)

end

end Geo0702.Holonomy
