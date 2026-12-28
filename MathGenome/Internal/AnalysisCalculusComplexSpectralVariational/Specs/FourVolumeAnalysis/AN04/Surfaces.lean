import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch20.MapsMultiplicity
import MathGenome.Internal.ComplexAnalysis.D12Complex.Ch07.SphereTopology
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Topology.CoveringLifting
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

noncomputable section
open D12Complex D12Complex.Surfaces Set Filter TopologicalSpace
open scoped Topology
universe u v w

namespace FourVolumeAnalysis.AN04

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def Biholomorphism (S : RiemannSurface X) (T : RiemannSurface Y) (e : X ≃ Y) : Prop :=
  HolomorphicMap S T e ∧ HolomorphicMap T S e.symm

def HolomorphicCovering (S : RiemannSurface X) (T : RiemannSurface Y) (p : X → Y) : Prop :=
  P202Specs.Topology.Covering p ∧ ∀ x, LocallyBiholomorphicAt S T p x

def UniversalCovering (S : RiemannSurface X) (T : RiemannSurface Y) (p : X → Y) : Prop :=
  HolomorphicCovering S T p ∧ SimplyConnectedSpace X

def PointedUniversalCovering (S : RiemannSurface X) (T : RiemannSurface Y)
    (p : X → Y) (x : X) (y : Y) : Prop :=
  UniversalCovering S T p ∧ p x = y

theorem holomorphic_id (S : RiemannSurface X) : HolomorphicMap S S id := by
  intro x
  obtain ⟨e, he, hx⟩ := S.isAtlas.1 x
  exact ⟨continuousAt_id, e, he, e, he, hx, hx,
    compatibleCharts_germ (compatibleCharts_refl e) hx hx⟩

theorem holomorphic_comp {S : RiemannSurface X} {T : RiemannSurface Y}
    {R : RiemannSurface Z} {f : X → Y} {g : Y → Z}
    (hg : HolomorphicMap T R g) (hf : HolomorphicMap S T f) :
    HolomorphicMap S R (g ∘ f) := by
  intro x
  obtain ⟨cf, e, he, d, hd, hx, hy, h₁⟩ := hf x
  obtain ⟨cg, b, hb, c, hc, hy', hz, h₂⟩ := hg (f x)
  refine ⟨cg.comp cf, e, he, c, hc, hx, hz, ?_⟩
  have h₃ : HolomorphicGermAt (coordinateMap d c g) (coordinateMap e d f (e.val x)) := by
    simp only [coordinateMap, e.val.left_inv hx]
    exact coordinate_germ_change cg (T.isAtlas.2 d hd b hb)
      (compatibleCharts_refl c) hy' hy hz hz h₂
  apply (h₃.comp h₁).congr
  have h : ∀ᶠ z in 𝓝 (e.val x), f (e.val.symm z) ∈ d.val.source :=
    (cf.tendsto.comp (e.val.tendsto_symm hx)) (d.val.open_source.mem_nhds hy)
  filter_upwards [h] with z hz'
  simp only [coordinateMap, Function.comp_apply, d.val.left_inv hz']

/-- Permutation multiplication applies the right factor first. -/
def deckGroup (S : RiemannSurface X) (p : X → Y) : Subgroup (Equiv.Perm X) where
  carrier := {g | Biholomorphism S S g ∧ p ∘ g = p}
  one_mem' := ⟨⟨holomorphic_id S, holomorphic_id S⟩, rfl⟩
  mul_mem' := by
    rintro a b ⟨⟨ha, ha'⟩, ea⟩ ⟨⟨hb, hb'⟩, eb⟩
    refine ⟨⟨holomorphic_comp (g := a) (f := b) ha hb,
      holomorphic_comp (g := b.symm) (f := a.symm) hb' ha'⟩, ?_⟩
    exact funext fun x => (congrFun ea (b x)).trans (congrFun eb x)
  inv_mem' := by
    rintro a ⟨⟨ha, ha'⟩, ea⟩
    refine ⟨⟨ha', ha⟩, funext fun x => ?_⟩
    exact (congrFun ea (a.symm x)).symm.trans (congrArg p (a.apply_symm_apply x))

def planeDomain (Ω : Set ℂ) (h : IsDomain Ω) : RiemannSurface Ω :=
  (plane_domain_surface Ω h).choose

theorem planeDomain_atlas (Ω : Set ℂ) (h : IsDomain Ω) :
    (planeDomain Ω h).atlas = {planeChart Ω h} :=
  (plane_domain_surface Ω h).choose_spec

def plane : RiemannSurface ℂ where
  connected := inferInstance
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := {⟨OpenPartialHomeomorph.refl ℂ, univ_nonempty, isOpen_univ, isPreconnected_univ⟩}
  isAtlas := by
    constructor
    · exact fun x => ⟨_, rfl, mem_univ x⟩
    · intro a ha b hb
      rw [mem_singleton_iff] at ha hb
      rw [ha, hb]
      exact compatibleCharts_refl _

def finite : ComplexChart RiemannSphere :=
  ⟨⟨⟨finiteChart, continuousOn_finiteCoordinate, continuous_sphereFinite.continuousOn⟩,
    finiteChart_homeomorph.1, isOpen_univ⟩, univ_nonempty, isOpen_univ, isPreconnected_univ⟩

def reciprocal : ComplexChart RiemannSphere :=
  ⟨⟨⟨infinityChart, continuousOn_infinityCoordinate, continuous_infinityParametrization.continuousOn⟩,
    infinityChart_homeomorph.1, isOpen_univ⟩, univ_nonempty, isOpen_univ, isPreconnected_univ⟩

theorem sphere_compatible : CompatibleCharts finite reciprocal := by
  change BiholomorphicPair (finiteChart.target ∩ finiteChart.symm ⁻¹' infinityChart.source)
    (infinityChart.target ∩ infinityChart.symm ⁻¹' finiteChart.source)
    (fun z => infinityChart (finiteChart.symm z)) (fun z => finiteChart (infinityChart.symm z))
  rw [sphere_chart_overlap.1, sphere_chart_overlap.2]
  exact sphere_chart_transition_biholomorphic

theorem sphere_cover (x : RiemannSphere) :
    x ∈ finite.val.source ∨ x ∈ reciprocal.val.source := by
  change x ≠ sphereInfty ∨ x ≠ sphereFinite 0
  exact or_iff_not_imp_left.mpr fun h => (not_not.mp h).symm ▸ (OnePoint.coe_ne_infty (0 : ℂ)).symm

def sphere : RiemannSurface RiemannSphere where
  connected := sphere_connected
  hausdorff := sphere_hausdorff
  secondCountable := by
    let e : Bool → ComplexChart RiemannSphere := fun b => if b then finite else reciprocal
    let : ∀ b, SecondCountableTopology (e b).val.source :=
      fun b => (e b).val.secondCountableTopology_source
    apply secondCountableTopology_of_countable_cover (fun b => (e b).val.open_source)
    exact eq_univ_of_forall fun x => (sphere_cover x).elim
      (fun h => mem_iUnion.mpr ⟨true, h⟩) (fun h => mem_iUnion.mpr ⟨false, h⟩)
  atlas := {finite, reciprocal}
  isAtlas := by
    constructor
    · exact fun x => (sphere_cover x).elim (fun h => ⟨finite, by simp, h⟩)
        (fun h => ⟨reciprocal, by simp, h⟩)
    · simp only [mem_insert_iff, mem_singleton_iff]
      rintro a (rfl | rfl) b (rfl | rfl)
      · exact compatibleCharts_refl _
      · exact sphere_compatible
      · exact compatibleCharts_symm sphere_compatible
      · exact compatibleCharts_refl _

end FourVolumeAnalysis.AN04

namespace Specs.FourVolumeAnalysis.AN04

def RiemannSurface_type := (X : Type u) → [TopologicalSpace X] → Type u
def RiemannSurface_value : RiemannSurface_type := @_root_.D12Complex.Surfaces.RiemannSurface

def HolomorphicMap_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → [TopologicalSpace Y] → RiemannSurface X → RiemannSurface Y → (X → Y) → Prop
def HolomorphicMap_value : HolomorphicMap_type := @_root_.D12Complex.Surfaces.HolomorphicMap

def ScalarHolomorphic_type := {X : Type u} → [TopologicalSpace X] → RiemannSurface X → (X → ℂ) → Prop
def ScalarHolomorphic_value : ScalarHolomorphic_type := @_root_.D12Complex.Surfaces.ScalarHolomorphic

def ScalarMeromorphic_type := {X : Type u} → [TopologicalSpace X] → RiemannSurface X → (X → RiemannSphere) → Prop
def ScalarMeromorphic_value : ScalarMeromorphic_type := @_root_.D12Complex.Surfaces.ScalarMeromorphic

def Biholomorphism_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → [TopologicalSpace Y] → RiemannSurface X → RiemannSurface Y → (X ≃ Y) → Prop
def Biholomorphism_value : Biholomorphism_type := @_root_.FourVolumeAnalysis.AN04.Biholomorphism

def HolomorphicCovering_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → [TopologicalSpace Y] → RiemannSurface X → RiemannSurface Y → (X → Y) → Prop
def HolomorphicCovering_value : HolomorphicCovering_type := @_root_.FourVolumeAnalysis.AN04.HolomorphicCovering

def UniversalCovering_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → [TopologicalSpace Y] → RiemannSurface X → RiemannSurface Y → (X → Y) → Prop
def UniversalCovering_value : UniversalCovering_type := @_root_.FourVolumeAnalysis.AN04.UniversalCovering

def PointedUniversalCovering_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → [TopologicalSpace Y] → RiemannSurface X → RiemannSurface Y → (X → Y) → X → Y → Prop
def PointedUniversalCovering_value : PointedUniversalCovering_type := @_root_.FourVolumeAnalysis.AN04.PointedUniversalCovering

def deckGroup_type := {X : Type u} → {Y : Type v} → [TopologicalSpace X] → RiemannSurface X → (X → Y) → Subgroup (Equiv.Perm X)
def deckGroup_value : deckGroup_type := @_root_.FourVolumeAnalysis.AN04.deckGroup

def planeChart_type := (Ω : Set ℂ) → IsDomain Ω → ComplexChart Ω
def planeChart_value : planeChart_type := @_root_.D12Complex.Surfaces.planeChart

def planeDomain_type := (Ω : Set ℂ) → IsDomain Ω → RiemannSurface Ω
def planeDomain_value : planeDomain_type := @_root_.FourVolumeAnalysis.AN04.planeDomain

def plane_type := RiemannSurface ℂ
def plane_value : plane_type := @_root_.FourVolumeAnalysis.AN04.plane

def finite_type := ComplexChart RiemannSphere
def finite_value : finite_type := @_root_.FourVolumeAnalysis.AN04.finite

def reciprocal_type := ComplexChart RiemannSphere
def reciprocal_value : reciprocal_type := @_root_.FourVolumeAnalysis.AN04.reciprocal

def sphere_type := RiemannSurface RiemannSphere
def sphere_value : sphere_type := @_root_.FourVolumeAnalysis.AN04.sphere

end Specs.FourVolumeAnalysis.AN04
