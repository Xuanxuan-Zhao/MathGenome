import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.AN10.Support.TraceData
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

noncomputable section
namespace IndexGeometry.AN10.DiscreteTrace.Spec
open scoped InnerProductSpace Classical
universe u

abbrev H (G : Type u) := lp (fun _ : G => ℂ) 2
abbrev B (G : Type u) := H G →L[ℂ] H G

def shift {G : Type u} (e : Equiv.Perm G) : B G :=
  LinearIsometry.toContinuousLinearMap ({
    toFun := fun f => ⟨fun x => f (e x), memℓp_gen (e.summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mp (lp.memℓp f)))⟩
    map_add' := by intros; rfl
    map_smul' := by intros; rfl
    norm_map' := by
      intro f
      have h : 0 < (2 : ENNReal).toReal := by norm_num
      rw [lp.norm_eq_tsum_rpow h, lp.norm_eq_tsum_rpow h f,
        ← e.tsum_eq (fun x => ‖f x‖ ^ (2 : ENNReal).toReal)]
      rfl
  } : H G →ₗᵢ[ℂ] H G)

variable (G : Type u) [Group G]

def left (s : G) : B G := shift (Equiv.mulLeft s⁻¹)
def delta (s : G) : H G := lp.single 2 s (1 : ℂ)

def algebraType := ∀ (K : Type u) [Group K], StarSubalgebra ℂ (B K)

def algebra : StarSubalgebra ℂ (B G) :=
  StarSubalgebra.centralizer ℂ (Set.centralizer (Set.range (left G)))

instance closed : IsClosed (algebra G : Set (B G)) := by
  unfold algebra
  exact Set.isClosed_centralizer _

def conclusion : Prop :=
  (algebra G : Set (B G)) = Set.centralizer (Set.centralizer (Set.range (left G))) ∧
  C05.Spec.isVonNeumann (H G) (algebra G) ∧
  (∀ T : algebra G, T.val (delta G 1) = 0 → T = 0) ∧
  ∃ τ : algebra G →L[ℂ] ℂ,
    (∀ T : algebra G, τ T = ⟪delta G 1, T.val (delta G 1)⟫_ℂ) ∧
    C05.Spec.isNormalFunctional (H G) (algebra G) τ.toLinearMap ∧
    C03.States.Spec.IsFaithful (algebra G) τ ∧
    TraceData.Spec.IsTracialState (algebra G) τ

def discreteTrace : Prop := ∀ (K : Type u) [Group K], conclusion K

end IndexGeometry.AN10.DiscreteTrace.Spec
