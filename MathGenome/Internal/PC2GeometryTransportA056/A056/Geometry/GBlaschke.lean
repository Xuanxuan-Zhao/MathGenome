import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GBlaschke
import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology

open TopologicalSpace
universe u
namespace A056.Geometry

variable {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Each convex combination maps the square of a convex set back into it.
This inclusion is a closed condition, expressed as equality after union. -/
private theorem closed_convex_compacts :
    IsClosed {K : NonemptyCompacts V | Convex ℝ (K : Set V)} := by
  let f (a b : ℝ) (p : V × V) := a • p.1 + b • p.2
  have hf (a b : ℝ) : Continuous (f a b) := by unfold f; fun_prop
  let F (a b : ℝ) (K : NonemptyCompacts V) :=
    NonemptyCompacts.map (f a b) (hf a b) (K ×ˢ K)
  have hF (a b : ℝ) : Continuous (F a b) :=
    (hf a b).nonemptyCompacts_map.comp
      (NonemptyCompacts.continuous_prod.comp (continuous_id.prodMk continuous_id))
  have he : {K : NonemptyCompacts V | Convex ℝ (K : Set V)} =
      {K | ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 → F a b K ⊔ K = K} := by
    ext K
    simp only [Set.mem_ofPred_eq, sup_eq_right]
    constructor
    · intro h a b ha hb hab
      change f a b '' ((K : Set V) ×ˢ (K : Set V)) ⊆ (K : Set V)
      rintro _ ⟨⟨x,y⟩, ⟨hx,hy⟩, rfl⟩
      exact h hx hy ha hb hab
    · intro h x hx y hy a b ha hb hab
      have hs : f a b '' ((K : Set V) ×ˢ (K : Set V)) ⊆ (K : Set V) :=
        h a b ha hb hab
      exact hs ⟨(x,y), ⟨hx,hy⟩, rfl⟩
  rw [he]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq ((hF a b).sup continuous_id) continuous_id

/-- Blaschke selection, including dimension zero since the hyperspace
argument requires no unit direction. -/
theorem isCompact_bodies_closedBall [FiniteDimensional ℝ V] (c : V) (r : ℝ) :
    IsCompact {K : ConvexBody V | (K : Set V) ⊆ Metric.closedBall c r} := by
  let i : ConvexBody V → NonemptyCompacts V := fun K =>
    ⟨⟨K, K.isCompact⟩, K.nonempty⟩
  have hi : Isometry i := Isometry.of_dist_eq fun _ _ => rfl
  rw [hi.isEmbedding.isCompact_iff]
  have he : i '' {K : ConvexBody V | (K : Set V) ⊆ Metric.closedBall c r} =
      {K : NonemptyCompacts V | (K : Set V) ⊆ Metric.closedBall c r} ∩
      {K | Convex ℝ (K : Set V)} := by
    ext K
    constructor
    · rintro ⟨L,hL,rfl⟩
      exact ⟨hL,L.convex⟩
    · rintro ⟨hK,hc⟩
      exact ⟨⟨K,hc,K.isCompact,K.nonempty⟩,hK,rfl⟩
  rw [he]
  exact (NonemptyCompacts.isCompact_subsets_of_isCompact
    (isCompact_closedBall c r)).inter_right closed_convex_compacts

end A056.Geometry
