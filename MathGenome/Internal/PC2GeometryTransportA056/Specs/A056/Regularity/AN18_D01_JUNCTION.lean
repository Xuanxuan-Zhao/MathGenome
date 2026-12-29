import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.AN18_D01_VARIFOLD
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.OrientedSuperposition

noncomputable section
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology InnerProductSpace
namespace A056.Junction

variable {N m : ℕ}

def half (P : G N m) (u : E N) : Set (E N) :=
  {x | ∃ y ∈ planeSubspace P, ∃ t : ℝ, 0 ≤ t ∧ x = y + t • u}

def balancedStatement : Prop :=
  ∀ {N k : ℕ}, k + 1 ≤ N → ∀ (P : G N k) (u : Fin 3 → E N),
    (∀ i, ‖u i‖ = 1) → (∀ i, u i ∈ (planeSubspace P)ᗮ) →
    Module.finrank ℝ (Submodule.span ℝ (range u)) = 2 →
    (∑ i, u i) = 0 →
    ∃ (S : Fin 3 → G N (k+1)) (W : Fin 3 → Varifold (univ : Set (E N)) (k+1))
      (V : Varifold (univ : Set (E N)) (k+1)),
      (∀ i, planeSubspace (S i) = planeSubspace P ⊔ ℝ ∙ u i ∧
        (W i).Represents (half P (u i)) (fun _ => 1) (fun _ => S i)) ∧
      V.val = ∑ i, (W i).val ∧ V.Stationary ∧ V.IsIntegral ∧
      ∀ x ∈ planeSubspace P, V.HasTheta x (3 / 2)

def sheet (P : G N m) (a : E N) (ξ : ExteriorVector N (m : ℤ)) :
    Current (⊤ : Opens (E N)) (m : ℤ) :=
  orientedCurrent ⊤ m {x | x - a ∈ planeSubspace P} (fun _ => 1) (fun _ => ξ)

def currentsStatement : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m ≤ N → ∀ (P : G N m) (e : E N),
    ‖e‖ = 1 → e ∈ (planeSubspace P)ᗮ →
    ∀ ξ : ExteriorVector N (m : ℤ), OrientsPlane (m := (m : ℤ)) ξ P →
      currentWeaklyConverges (𝓝[>] (0 : ℝ))
        (fun t => sheet P (t • e) ξ - sheet P (-(t • e)) ξ) 0

def pair (P : G N m) (e : E N) (t : ℝ) :=
  unitPlaneVarifold univ (t • e) P + unitPlaneVarifold univ (-(t • e)) P

def sheetsStatement : Prop :=
  ∀ {N m : ℕ}, 1 ≤ m → m ≤ N → ∀ (P : G N m) (e : E N),
    ‖e‖ = 1 → e ∈ (planeSubspace P)ᗮ →
    ∃ V : ℝ → Varifold (univ : Set (E N)) m,
      (∀ t, (V t).val = pair P e t) ∧
      (V 0).val = 2 • unitPlaneVarifold univ 0 P ∧
      Varifold.WeaklyConverges (𝓝[>] (0 : ℝ)) V (V 0)

end A056.Junction
