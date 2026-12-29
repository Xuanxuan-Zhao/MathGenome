import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.SemiData
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order

/-! AN-19 D02, phase-space localization. Only covariables are compactified. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
namespace JointExpansions.AN19

abbrev FiberDirection : ℕ → Type :=
  fun d => {θ : E d // ‖θ‖ = 1}

/-- A separate type so the topology below replaces the disjoint union topology. -/
def CompactFiber : ℕ → Type :=
  fun d => Sum (E d) (FiberDirection d)

def finiteFiber : {d : ℕ} → E d → CompactFiber d :=
  fun ξ => Sum.inl ξ

def infiniteFiber : {d : ℕ} → FiberDirection d → CompactFiber d :=
  fun θ => Sum.inr θ

/-- Used only off the finite origin. The image there is [0,∞) × S^(d-1). -/
def radialCoords : {d : ℕ} → CompactFiber d → ℝ × E d :=
  fun {d} q => Sum.elim (fun ξ : E d => (‖ξ‖⁻¹, ‖ξ‖⁻¹ • ξ))
    (fun θ : FiberDirection d => (0, θ.val)) q

/-- The finite chart and the inverse-radius chart generate the open sets.
The second chart takes its open sets from the ambient Euclidean space. -/
instance compactFiberTopology : (d : ℕ) → TopologicalSpace (CompactFiber d) :=
  fun d => TopologicalSpace.generateFrom {s |
    (∃ U : Set (E d), IsOpen U ∧ s = finiteFiber '' U) ∨
    (∃ U : Set (ℝ × E d), IsOpen U ∧
      s = {q | q ≠ finiteFiber 0 ∧ radialCoords q ∈ U})}

abbrev CompactPhase : ℕ → Type :=
  fun d => E d × CompactFiber d

def finiteSymbol : {d : ℕ} → (CompactPhase d → ℂ) → Phase d → ℂ :=
  fun b z => b (z.1, finiteFiber z.2)

/-- Smoothness in the finite chart and local smooth extension in (x, r, θ)
at every boundary point, including agreement with the given boundary values. -/
def IsRadiallySmooth : {d : ℕ} → (CompactPhase d → ℂ) → Prop :=
  fun {d} b => ContDiff ℝ ∞ (finiteSymbol b) ∧
    ∀ (x : E d) (θ : FiberDirection d),
      ∃ (U : Set (E d × ℝ × E d)) (F : E d × ℝ × E d → ℂ),
        IsOpen U ∧ (x, 0, θ.val) ∈ U ∧ ContDiffOn ℝ ∞ F U ∧
        ∀ (y : E d) (q : CompactFiber d), q ≠ finiteFiber 0 →
          (y, radialCoords q) ∈ U → b (y, q) = F (y, radialCoords q)

def IsSemiTest : {d : ℕ} → (CompactPhase d → ℂ) → Prop :=
  fun {d} b => IsRadiallySmooth b ∧
    ∃ K : Set (E d), IsCompact K ∧ ∀ x ∉ K, ∀ q, b (x, q) = 0

/-- Approach zero through the allowed positive semiclassical parameters. -/
def semiZero : Filter SemiParam :=
  Filter.comap (fun h : SemiParam => h.val) (𝓝[>] (0 : ℝ))

def HasPolynomialL2Growth : {d : ℕ} → (SemiParam → Lp ℂ 2 (euclideanVolume d)) → Prop :=
  fun u => ∃ M : ℝ, Asymptotics.IsBigO semiZero u (fun h : SemiParam => h.val ^ (-M))

/-- Works in particular for L² and for operators equipped with the operator norm. -/
def IsSemiNegligible : {V : Type} → [Norm V] → (SemiParam → V) → Prop :=
  fun u => ∀ K : ℝ, 0 ≤ K →
    Asymptotics.IsBigO semiZero u (fun h : SemiParam => h.val ^ K)

def Expected.FiberDirectionType := ℕ → Type

def Expected.CompactFiberType := ℕ → Type

def Expected.finiteFiberType := {d : ℕ} → E d → CompactFiber d

def Expected.infiniteFiberType := {d : ℕ} → FiberDirection d → CompactFiber d

def Expected.radialCoordsType := {d : ℕ} → CompactFiber d → ℝ × E d

def Expected.compactFiberTopologyType := (d : ℕ) → TopologicalSpace (CompactFiber d)

def Expected.CompactPhaseType := ℕ → Type

def Expected.finiteSymbolType := {d : ℕ} → (CompactPhase d → ℂ) → Phase d → ℂ

def Expected.IsRadiallySmoothType := {d : ℕ} → (CompactPhase d → ℂ) → Prop

def Expected.IsSemiTestType := {d : ℕ} → (CompactPhase d → ℂ) → Prop

def Expected.semiZeroType := Filter SemiParam

def Expected.HasPolynomialL2GrowthType := {d : ℕ} → (SemiParam → Lp ℂ 2 (euclideanVolume d)) → Prop

def Expected.IsSemiNegligibleType := {V : Type} → [Norm V] → (SemiParam → V) → Prop

end JointExpansions.AN19
