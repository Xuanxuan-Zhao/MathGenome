import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Regularity.MassRatioData

noncomputable section
open MeasureTheory Filter
open scoped Topology CompactlySupported

namespace A056
namespace Varifold
variable {N m : ℕ} {U : Set (E N)}

/-- Extend the Jacobian-weighted pushforward by zero to the full bundle. -/
def ambientRescale (V : Varifold U m) (a : E N) (r : ℝ) (hr : 0 < r) :
    Measure (GrassmannBundle (Set.univ : Set (E N)) m) :=
  (V.rescale a r hr).map (fun z => (⟨z.1.val, Set.mem_univ _⟩, z.2))

/-- The factors 1/r range over all positive dilations. -/
def IsCone (C : Varifold (Set.univ : Set (E N)) m) : Prop :=
  ∀ (r : ℝ) (hr : 0 < r), C.ambientRescale 0 r hr = C.val

/-- Weak convergence on expanding domains, with eventual containment of each test. -/
def RescalesTo (V : Varifold U m) (a : E N) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (C : Varifold (Set.univ : Set (E N)) m) : Prop :=
  (∀ f : C_c(GrassmannBundle (Set.univ : Set (E N)) m, ℝ),
    ∀ᶠ i in atTop, tsupport f ⊆ {z | z.1.val ∈ η a (r i) '' U}) ∧
  VaguelyConverges atTop (fun i => V.ambientRescale a (r i) (hr i)) C.val

def IsTangentVarifold (V : Varifold U m) (a : E N)
    (C : Varifold (Set.univ : Set (E N)) m) : Prop :=
  a ∈ U ∧ ∃ (r : ℕ → ℝ) (hr : ∀ i, 0 < r i),
    Tendsto r atTop (𝓝 0) ∧ V.RescalesTo a r hr C

def IsTangentCone (V : Varifold U m) (a : E N)
    (C : Varifold (Set.univ : Set (E N)) m) : Prop :=
  V.IsTangentVarifold a C ∧ C.IsCone

def spine (C : Varifold (Set.univ : Set (E N)) m) : Set (E N) :=
  {y | C.densityExists 0 ∧ C.densityExists y ∧ C.theta y = C.theta 0}

def stratum (V : Varifold U m) (k : ℕ) : Set (E N) :=
  {a | a ∈ Subtype.val '' V.M ∧
    ∀ C, V.IsTangentCone a C → Module.finrank ℝ (Submodule.span ℝ C.spine) ≤ k}

end Varifold

namespace TangentConeDataSpec
def ambientRescaleType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ∀ r : ℝ, 0 < r → Measure (GrassmannBundle (Set.univ : Set (E N)) m)
def ambientRescaleValue : ambientRescaleType := @Varifold.ambientRescale

def IsConeType := ∀ {N m : ℕ}, Varifold (Set.univ : Set (E N)) m → Prop
def IsConeValue : IsConeType := @Varifold.IsCone

def RescalesToType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → ∀ r : ℕ → ℝ, (∀ i, 0 < r i) → Varifold (Set.univ : Set (E N)) m → Prop
def RescalesToValue : RescalesToType := @Varifold.RescalesTo

def IsTangentVarifoldType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → Varifold (Set.univ : Set (E N)) m → Prop
def IsTangentVarifoldValue : IsTangentVarifoldType := @Varifold.IsTangentVarifold

def IsTangentConeType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → E N → Varifold (Set.univ : Set (E N)) m → Prop
def IsTangentConeValue : IsTangentConeType := @Varifold.IsTangentCone

def spineType := ∀ {N m : ℕ}, Varifold (Set.univ : Set (E N)) m → Set (E N)
def spineValue : spineType := @Varifold.spine

def stratumType := ∀ {N m : ℕ} {U : Set (E N)}, Varifold U m → ℕ → Set (E N)
def stratumValue : stratumType := @Varifold.stratum

end TangentConeDataSpec
end A056
