import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.Cellular

noncomputable section
namespace JointTopology.Cellular
universe u v
abbrev proj : CellularSpec.proj_type.{u} := @CellularSpec.proj_value.{u}
abbrev deck : CellularSpec.deck_type.{u} := @CellularSpec.deck_value.{u}
abbrev stage : CellularSpec.stage_type.{u} := @CellularSpec.stage_value.{u}
abbrev layer : CellularSpec.layer_type.{u} := @CellularSpec.layer_value.{u}
abbrev Chain : CellularSpec.Chain_type.{u} := @CellularSpec.Chain_value.{u}
abbrev boundary : CellularSpec.boundary_type.{u} := @CellularSpec.boundary_value.{u}
abbrev translate : CellularSpec.translate_type.{u} := @CellularSpec.translate_value.{u}
abbrev Fiber : CellularSpec.Fiber_type.{u,v} := @CellularSpec.Fiber_value.{u,v}
abbrev action : CellularSpec.action_type.{u,v} := @CellularSpec.action_value.{u,v}
abbrev Cochain : CellularSpec.Cochain_type.{u,v} := @CellularSpec.Cochain_value.{u,v}
abbrev coboundary : CellularSpec.coboundary_type.{u,v} := @CellularSpec.coboundary_value.{u,v}
abbrev cochains : CellularSpec.cochains_type.{u,v} := @CellularSpec.cochains_value.{u,v}
abbrev restrict : CellularSpec.restrict_type.{u,v} := @CellularSpec.restrict_value.{u,v}
abbrev LiftChoice : CellularSpec.LiftChoice_type.{u} := @CellularSpec.LiftChoice_value.{u}
abbrev evaluate : CellularSpec.evaluate_type.{u,v} := @CellularSpec.evaluate_value.{u,v}

open CategoryTheory P202.Cellular
set_option backward.isDefEq.respectTransparency false

/-- Restriction is a cochain map, including restriction from X to any subcomplex. -/
theorem restrict_coboundary {X E : Type u} [TopologicalSpace X] [CWStructure X]
    [TopologicalSpace E] [CWStructure E] {b : X} (D : CellularSpec.Lifted b E)
    (A : Subcomplex X) {B C : Set X} (L : LocalSystems.integral.{v,u} X)
    (h : B ⊆ C) (n : ℕ) (f : Cochain D A C L n) :
    restrict D A L h (n+1) (coboundary D A C L n f) =
      coboundary D A B L n (restrict D A L h n f) := by
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have eq : CellularSpec.inclusion D A h (n+1) ≫ boundary D A C n =
      boundary D A B n ≫ CellularSpec.inclusion D A h n :=
    CellularSpec.push_boundary D A h (ContinuousMap.id E) (fun _ => rfl) n
  exact congrArg (fun k : Chain D A B (n+1) ⟶ Chain D A C n => f.val (k x)) eq

end JointTopology.Cellular
