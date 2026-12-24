import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Disk
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Limitdefs

namespace YeChenII.NormalSpec

open DiskSpec Filter

universe u

def NormalOn_type :=
  ∀ {X : Type u} [TopologicalSpace X], Set X → Set (X → S) → Prop

/-- Sequential normality on an open set, with (d_\#) convergence on every
compact subset. This applies to both plane and sphere sources. Continuity of
the limit is required on the open set, and the constant infinity map is an
allowed limit. Total representatives are used for the maps on the open set. -/
def NormalOn : NormalOn_type.{u} :=
  fun {X} _ U family =>
    IsOpen U ∧
      ∀ f : ℕ → X → S, (∀ n, f n ∈ family) →
        ∃ (subseq : ℕ → ℕ) (g : X → S),
          StrictMono subseq ∧ ContinuousOn g U ∧
            LimitSpec.TendstoLocallyUniformlyOn atTop sphericalDist
              (fun _ => U) (f ∘ subseq) U g

/-- Restriction of the same representatives to a smaller open set preserves
normality. -/
def normalOn_mono_type : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] {U V : Set X} {family : Set (X → S)},
    NormalOn U family → IsOpen V → V ⊆ U → NormalOn V family

end YeChenII.NormalSpec
