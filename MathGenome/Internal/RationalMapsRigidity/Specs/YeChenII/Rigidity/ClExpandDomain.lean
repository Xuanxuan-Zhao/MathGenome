import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Rigidity.ClHyper
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Dyn
import MathGenome.Internal.RationalMapsRigidity.Specs.YeChenII.Foundations.Lift

namespace YeChenII.ClExpandDomainSpec

open Set
open DiskSpec (S sphereInfty)
open RatdefsSpec (Rat)
open DynSpec (fatouSet juliaSet)
open DegreeDefsSpec (criticalSet)
open ClHyperSpec (Hyperbolic)
open D12Complex.Mobius (Coefficients Regular mobiusMap)

/-- A forward trapping open set in the Fatou locus contains all critical values.
The full inverse image of its closed-complement domain is compactly contained
in that domain and covers it holomorphically without branching. The Möbius
coordinate has its pole inside the trapping set. -/
def hyperbolic_expansion_domain_type : Prop :=
  ∀ {d : ℕ} (_hd : 2 ≤ d) (f : Rat d), Hyperbolic f →
    ∃ (W : Set S) (M : Coefficients),
      IsOpen W ∧ Regular M ∧ sphereInfty ∈ mobiusMap M '' W ∧
      f.val '' criticalSet univ f.val ⊆ W ∧ closure W ⊆ fatouSet f ∧
      MapsTo f.val (closure W) W ∧
      let V := (closure W)ᶜ
      let V' := f.val ⁻¹' V
      IsOpen V ∧ IsOpen V' ∧ juliaSet f ⊆ V' ∧
      IsCompact (closure V') ∧ closure V' ⊆ V ∧
      LiftSpec.HolomorphicCover (E := .sphere) (B := .sphere) V' V f.val

end YeChenII.ClExpandDomainSpec
