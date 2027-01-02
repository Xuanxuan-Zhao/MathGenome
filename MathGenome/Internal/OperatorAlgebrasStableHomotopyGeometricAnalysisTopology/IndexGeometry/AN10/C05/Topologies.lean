import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.C05.Topologies
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.AN10.Support.Star

noncomputable section
namespace IndexGeometry.AN10.C05
open IndexGeometry.AN10.Star
open scoped InnerProductSpace
universe u v

abbrev Vectors := Spec.Vectors.{u}
abbrev diagonal : Spec.diagonalType.{u} := Spec.diagonal
abbrev wot : Spec.topologyType.{u} := Spec.wot
abbrev sot : Spec.topologyType.{u} := Spec.sot
abbrev strongStar : Spec.topologyType.{u} := Spec.strongStar
abbrev ultraweak : Spec.topologyType.{u} := Spec.ultraweak
abbrev ultrastrong : Spec.topologyType.{u} := Spec.ultrastrong
abbrev ultrastrongStar : Spec.topologyType.{u} := Spec.ultrastrongStar
abbrev isVonNeumann : Spec.vonNeumannType.{u} := Spec.isVonNeumann
abbrev isNormal : Spec.normalType.{u,v} := Spec.isNormal
abbrev isNormalFunctional : Spec.functionalType.{u} := Spec.isNormalFunctional

variable (H : Type u) [NormedAddCommGroup H]

private theorem mem_two (x : ℕ → H) :
    Memℓp x 2 ↔ Summable (fun j => ‖x j‖ ^ 2) := by
  simpa using (memℓp_gen_iff (f := x) (p := 2) (by norm_num))

theorem summable_pair_iff (x y : ℕ → H) :
    Summable (fun j => ‖x j‖ ^ 2 + ‖y j‖ ^ 2) ↔ Memℓp x 2 ∧ Memℓp y 2 := by
  rw [mem_two, mem_two]
  constructor
  · intro h
    exact ⟨.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => le_add_of_nonneg_right
      (sq_nonneg _)) h, .of_nonneg_of_le (fun _ => sq_nonneg _)
        (fun _ => le_add_of_nonneg_left (sq_nonneg _)) h⟩
  · exact fun ⟨hx, hy⟩ => hx.add hy

variable [InnerProductSpace ℂ H] [CompleteSpace H]

theorem wot_eq_weak : wot H = ExpandedFA.OperatorTopology.weakTopology ℂ H H :=
  (ExpandedFA.OperatorTopology.hilbert_weak_eq_coefficients ℂ H H).symm

theorem sot_eq_strong : sot H = ExpandedFA.OperatorTopology.strongTopology ℂ H H := rfl

theorem summable_norm_coefficient (T : Operator H) (x y : Vectors H) :
    Summable (fun j => ‖⟪y j, T (x j)⟫_ℂ‖) :=
  (lp.summable_inner (𝕜 := ℂ) y (diagonal H T x)).norm

theorem diagonal_norm (T : Operator H) (x : Vectors H) :
    Summable (fun j => ‖T (x j)‖ ^ 2) ∧
    ‖diagonal H T x‖ = Real.sqrt (∑' j, ‖T (x j)‖ ^ 2) := by
  refine ⟨(mem_two H _).mp (lp.memℓp (diagonal H T x)), ?_⟩
  rw [Real.sqrt_eq_rpow]
  simpa using! lp.norm_eq_tsum_rpow (p := 2) (by norm_num) (diagonal H T x)

end IndexGeometry.AN10.C05
