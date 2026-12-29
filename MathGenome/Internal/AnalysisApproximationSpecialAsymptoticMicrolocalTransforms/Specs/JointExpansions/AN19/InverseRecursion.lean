import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.ConicData
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.C02_02
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.MatrixEstimates

noncomputable section
open Filter Topology
namespace JointExpansions.AN19.InverseRecursion
open Bookkeeping CompactComposition
variable {n q : ℕ}

/-- A compact patch of the cosphere, possibly the entire sphere over a compact base. -/
def Patch (U : Set (E n)) (m : ℝ) (a : Mat n q q) (S : Set (E n × E n)) : Prop :=
  IsOpen U ∧ EntrywiseSym (IsSymbol U m) a ∧ IsCompact S ∧
  (∀ z ∈ S, ‖z.2‖ = 1) ∧ ∃ G, OpenCone U G ∧ S ⊆ G ∧
    ∃ c R : ℝ, 0 < c ∧ 0 < R ∧ ∀ z ∈ G, R ≤ ‖z.2‖ →
      LeastSingularValueGe (a z) (c * rho z.2 ^ m)

def productSum (a b : Mat n q q) (N : ℕ) : Mat n q q :=
  fun z i j => ∑ k, expansion (fun w => a w i k) (fun w => b w k j) N z

/-- The error agrees locally with an order -N symbol along all sufficiently
large rays. Germ equality includes all derivatives, even on patch boundaries. -/
def ProductEstimate (U : Set (E n)) (S : Set (E n × E n)) (a b : Mat n q q) : Prop :=
  ∀ N : ℕ, 1 ≤ N → ∃ e : Mat n q q, EntrywiseSym (IsSymbol U (-(N : ℝ))) e ∧
    ∃ R : ℝ, ∀ z ∈ S, ∀ t : ℝ, R < t →
      (productSum a b N - 1) =ᶠ[𝓝 (z.1,t • z.2)] e

def Principal (U : Set (E n)) (m : ℝ) (a p : Mat n q q) : Prop :=
  ∀ i j, PrincipalHomogeneous U m (fun z => a z i j) (fun z => p z i j)

def InverseSymbol (U : Set (E n)) (m : ℝ) (S : Set (E n × E n))
    (a b : Mat n q q) : Prop :=
  EntrywiseSym (IsSymbol U (-m)) b ∧
  ∀ p, Principal U m a p → ∃ d, Principal U (-m) b d ∧
    ∀ z ∈ S, ∀ t : ℝ, 0 < t →
      d (z.1,t • z.2) * p (z.1,t • z.2) = 1 ∧
      p (z.1,t • z.2) * d (z.1,t • z.2) = 1

def Expected.inverses : Prop :=
  ∀ {n q : ℕ} {U : Set (E n)} {m : ℝ} {a : Mat n q q} {S},
    Patch U m a S →
    ∃ b c, InverseSymbol U m S a b ∧ InverseSymbol U m S a c ∧
      ProductEstimate U S b a ∧ ProductEstimate U S a c

end JointExpansions.AN19.InverseRecursion
