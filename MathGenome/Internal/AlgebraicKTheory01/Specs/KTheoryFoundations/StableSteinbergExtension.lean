import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.StableSteinbergPresentation
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.PerfectGroupUniversalCentralExtension

namespace KTheoryFoundations.Specs.SteinbergExtension

open ALG02GroupTheory.Extensions
open ALG02GroupTheory.IntegralBar (homology homologyMap)
open ElementaryGroups (Elementary)
open SteinbergPresentation (Steinberg K₂ toElementary elementaryMap k₂Map)
open PerfectGroupUniversalCentralExtension.Spec (commutingBarClass)

universe u t

/-- The extension whose inclusion is the actual kernel and whose projection is
the map from the stable presentation to the elementary group. -/
noncomputable abbrev extension (R : Type u) [Ring R] :
    GroupExtension (K₂ R) (Steinberg R) (Elementary R) :=
  StableSteinberg.steinbergExtension R

/-- The stable Steinberg extension is initial among central extensions over the same base. -/
def Universal : Prop :=
  ∀ (R : Type u) [Ring R], IsUniversalCentralExtension.{u, u, u, t} (extension R)

/-- The kernel comparison with integral second homology, with the commuting bar class
of SB01 and the maps on the Steinberg kernel and elementary group from B12.Def. -/
def KernelIdentification : Prop :=
  ∃ e : ∀ (R : Type u) [Ring R], K₂ R ≃* Multiplicative (homology (Elementary R) 2),
    (∀ (R : Type u) [Ring R] {g h : Elementary R} (c : g * h = h * g)
      (a b : Steinberg R) (_ : toElementary a = g) (_ : toElementary b = h),
      ((e R).symm (Multiplicative.ofAdd (commutingBarClass c)) : Steinberg R) =
        a * b * a⁻¹ * b⁻¹) ∧
    (∀ {R S : Type u} [Ring R] [Ring S] (f : R →+* S) (x : K₂ R),
      e S (k₂Map f x) =
        Multiplicative.ofAdd (homologyMap (elementaryMap f) 2 (e R x).toAdd))

end KTheoryFoundations.Specs.SteinbergExtension
