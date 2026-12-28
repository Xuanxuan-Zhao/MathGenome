import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Surgery.C8_1

namespace JointTopology.Whitney.PlaneContracts
open Filter Topology Module
local notation "E" n:max => EuclideanSpace ℝ (Fin n)

def compactProjectionsType : Prop :=
  ∀ n d : ℕ, IsCompact {T : E n →L[ℝ] E n | ∃ P : Plane n,
    finrank ℝ P = d ∧ T = P.starProjection}

def memOfLimitType : Prop :=
  ∀ {n : ℕ} {P : ℕ → Plane n} {Q : Plane n}, PlaneLimit P Q →
    ∀ {v : ℕ → E n} {x : E n}, Tendsto v atTop (𝓝 x) →
    (∀ᶠ i in atTop, v i ∈ P i) → x ∈ Q

def projectLimitType : Prop :=
  ∀ {n : ℕ} {P : ℕ → Plane n} {Q : Plane n}, PlaneLimit P Q →
    ∀ {x : E n}, x ∈ Q → Tendsto (fun i => (P i).starProjection x) atTop (𝓝 x)

def mapLimitType : Prop :=
  ∀ {n : ℕ} {P : ℕ → Plane n} {Q : Plane n}, PlaneLimit P Q →
    ∀ {A : ℕ → E n →L[ℝ] E n} {B : E n →L[ℝ] E n},
    Tendsto A atTop (𝓝 B) → Function.Bijective B →
    PlaneLimit (fun i => (P i).map (A i).toLinearMap) (Q.map B.toLinearMap)

def projectedIndependentType : Prop :=
  ∀ {n : ℕ} {P : ℕ → Plane n} {Q : Plane n}, PlaneLimit P Q →
    ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {A : ℕ → E n →L[ℝ] F} {B : E n →L[ℝ] F},
    Tendsto A atTop (𝓝 B) → ∀ {k : ℕ} (v : Fin k → E n), (∀ j, v j ∈ Q) →
    LinearIndependent ℝ (fun j => B (v j)) →
    ∀ᶠ i in atTop, LinearIndependent ℝ (fun j => A i ((P i).starProjection (v j)))

end JointTopology.Whitney.PlaneContracts
