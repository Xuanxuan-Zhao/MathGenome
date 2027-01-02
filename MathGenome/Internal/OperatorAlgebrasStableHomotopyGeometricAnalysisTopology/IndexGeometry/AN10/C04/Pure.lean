import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C04.Pure
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.PositiveDefinite
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C03.Pure
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.AN10.C04.Pure
open MeasureTheory Haar.Spec GroupCstar Filter
open scoped InnerProductSpace Topology
open private laws from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.GroupCstar
open private formula from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.C04.PositiveDefinite
open private orbitInt from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.IntegrateUnitary
universe u v w
local instance {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
variable {G : Type u} [TopologicalSpace G] [Group G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] (μ : Measure G) (hμ : LeftHaar μ)
    {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : Representation G H)

/- Each orbit point is a limit of integrals on the very same vector. -/
include hμ in
private lemma orbit_mem (x : H) (S : Set H) (hs : IsClosed S)
    (hi : ∀ f : ScalarLp μ 1, (∫ t, f t • U.val t x ∂μ) ∈ S) (t : G) :
    U.val t x ∈ S := by
  obtain ⟨m,j,⟨L⟩⟩ := laws hμ
  obtain ⟨R,hr,_,ht,_,_,_,lim,_⟩ := IntegrateUnitary.integrate μ hμ L.i L.c L.a m j
    L.hd L.rep L.cv L.ad L.mi L.ji U.val U.property
  obtain ⟨w,hw⟩ := Translations.cutoffs μ hμ
  letI : (atTop : Filter (OrderDual {V : Set G // V ∈ 𝓝 (1 : G)})).NeBot := by
    refine atTop_neBot_iff.mpr ⟨⟨OrderDual.toDual ⟨Set.univ, univ_mem⟩⟩, ⟨?_⟩⟩
    intro V W
    exact ⟨OrderDual.toDual ⟨_, inter_mem (OrderDual.ofDual V).property
      (OrderDual.ofDual W).property⟩, Set.inter_subset_left, Set.inter_subset_right⟩
  apply hs.mem_of_tendsto (((U.val t).continuous.tendsto x).comp (lim w hw x))
  filter_upwards with V
  change U.val t (R (L.i (w V)) x) ∈ S
  rw [ht, (hr _ x).2]
  exact hi _

theorem invariant : Spec.invariant.{u,w} := by
  intro G _ _ _ _ _ μ hμ H _ _ _ U M hM
  constructor
  · intro h f x hx
    letI : CompleteSpace M := hM.completeSpace_coe
    apply Submodule.starProjection_eq_self_iff.mp
    rw [← M.starProjection.integral_comp_comm (orbitInt μ hμ U.val U.property f x)]
    apply integral_congr_ae
    filter_upwards with t
    exact Submodule.starProjection_eq_self_iff.mpr (M.smul_mem _ (h t x hx))
  · intro h t x hx
    exact orbit_mem μ hμ U x M hM (fun f => h f x hx) t

set_option maxHeartbeats 600000 in
theorem criterion : Spec.criterion.{u,v,w} := by
  intro G _ _ _ _ _ μ hμ m j L B _ i hn b _ _ ω hω hf H _ _ _ U ξ hc hb
  obtain ⟨e,he⟩ := (GroupCstar.universal μ hμ (H := H)).2 m j L B i hn
  let π := (e U).val
  let P : B →L[ℂ] (H →L[ℂ] H) :=
    LinearMap.mkContinuous (⟨⟨π, map_add π⟩, fun r a => map_smul π r a⟩ : B →ₗ[ℂ] (H →L[ℂ] H))
      1 (fun a => by rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le π a)
  let A (x : H) := (ContinuousLinearMap.apply ℂ H x).comp P
  have eval (f : ScalarLp μ 1) (x : H) :
      π (i.emb f) x = ∫ t, f t • U.val t x ∂μ := he U f x
  have cyc : Star.Spec.Cyclic B H π ξ := by
    let K := (A ξ).toLinearMap.range
    have sub : Submodule.span ℂ (Set.range fun t => U.val t ξ) ≤ K.topologicalClosure := by
      apply Submodule.span_le.mpr
      rintro _ ⟨t,rfl⟩
      apply orbit_mem μ hμ U ξ _ K.isClosed_topologicalClosure _ t
      intro f
      rw [← eval]
      exact K.le_topologicalClosure ⟨i.emb f,rfl⟩
    intro y
    exact closure_minimal (show (_ : Set H) ⊆ (K.topologicalClosure : Set H) from sub)
      K.isClosed_topologicalClosure (hc y)
  have vec : ∀ a, ω a = ⟪ξ, π a ξ⟫_ℂ := by
    apply congrFun (i.dense.equalizer ω.continuous
      ((innerSL ℂ ξ).continuous.comp (A ξ).continuous) ?_)
    funext f
    change ω (i.emb f) = ⟪ξ, π (i.emb f) ξ⟫_ℂ
    rw [hf, formula μ hμ U ξ f _ (he U f)]
    simp only [hb]
  rw [C03.Pure.criterion B H π ξ ω hω cyc vec]
  have equiv (M : Submodule ℂ H) (hM : IsClosed (M : Set H)) :
      (∀ t x, x ∈ M → U.val t x ∈ M) ↔ ∀ a x, x ∈ M → π a x ∈ M := by
    rw [invariant μ hμ U M hM]
    constructor
    · intro h a x hx
      exact closure_minimal (s := Set.range i.emb) (t := (A x) ⁻¹' (M : Set H))
        (by
          rintro _ ⟨f,rfl⟩
          change π (i.emb f) x ∈ M
          rw [eval]
          exact h f x hx) (hM.preimage (A x).continuous) (i.dense a)
    · intro h f x hx
      rw [← eval]
      exact h _ x hx
  exact ⟨fun h M hM hU => h M hM ((equiv M hM).mp hU),
    fun h M hM hπ => h M hM ((equiv M hM).mpr hπ)⟩

end IndexGeometry.AN10.C04.Pure
