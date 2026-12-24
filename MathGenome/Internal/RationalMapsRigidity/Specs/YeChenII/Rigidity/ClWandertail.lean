import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.FatouComponents
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift

open Set Filter Function

namespace YeChenII.ClWandertailSpec

open DiskSpec (S sphericalDiam)
open DynSpec (fatouSet fatouComponent)
open GermSpec (Holomorphic criticalPoints)
open RatdefsSpec (Rat ratIterate)

noncomputable def orbitComponent {d : ℕ} (f : Rat d) (x : S) (n : ℕ) : Set S :=
  fatouComponent f (ratIterate f n x)

def wandering_diameter_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {x : S}, x ∈ fatouSet f →
    Pairwise (Disjoint on orbitComponent f x) →
    ∀ (m : ℕ) (E : Set S), IsCompact E → IsConnected E → E ⊆ orbitComponent f x m →
      Tendsto (fun n => sphericalDiam (ratIterate f n '' E)) atTop (nhds 0)

def wandering_tail_type : Prop :=
  ∀ {d : ℕ} (f : Rat d), 2 ≤ d → ∀ {x : S}, x ∈ fatouSet f →
    Pairwise (Disjoint on orbitComponent f x) →
    ∃ N : ℕ, ∀ n ≥ N,
      let U := orbitComponent f x n
      let V := orbitComponent f x (n + 1)
      Disjoint U (criticalPoints (M := .sphere) (N := .sphere) univ f.val) ∧
      LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere) U V f.val ∧
      (∀ y ∈ V, {z ∈ U | f.val z = y}.Finite) ∧
      IsSimplyConnected U ∧
      ∃ g : S → S,
        Holomorphic (M := .sphere) (N := .sphere) V g ∧
        MapsTo f.val U V ∧ MapsTo g V U ∧ LeftInvOn g f.val U ∧ RightInvOn g f.val V

end YeChenII.ClWandertailSpec
