import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN19.AnalyticData
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Filter Topology TopologicalSpace FourVolumes.AN05
universe u
namespace JointExpansions.AN19.GermSpec

def chartGerms : Prop :=
  ∀ {X : TopCat.{u}} {A : ComplexAtlas X} (O : HolomorphicRingSheaf A)
    {n : ℕ} (e : AnalyticSpec.coordinateChart A n) (x : X), x ∈ e.val.source →
    IsNoetherianRing (AnalyticSpec.holomorphicGerms O x) ∧
    IsLocalRing (AnalyticSpec.holomorphicGerms O x) ∧
    ∃ E : AnalyticSpec.holomorphicGerms O x ≃+* Rn n,
      ∀ (U : Opens X) (hx : x ∈ U) (s : Scalars O.ring U) (g : Cn n → ℂ),
      (∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, O.eval U s ⟨y,hy⟩ = g (e.val y)) →
      (E (TopCat.Presheaf.germ O.ring.obj U x hx s)).val =
        (fun z => g (z + e.val x) : Germ (𝓝 (0 : Cn n)) ℂ)

def localGerms : Prop := ∀ n : ℕ, IsNoetherianRing (Rn n) ∧ IsLocalRing (Rn n)

def fiberVar (n : ℕ) {m : ℕ} (j : Fin m) : Rn (n+m) := coordinateGerm (Fin.natAdd n j)

def fiberIdeal (n m : ℕ) : Ideal (Rn (n+m)) := Ideal.span (Set.range (@fiberVar n m))

def below (m N : ℕ) : Finset (MultiIndex m) :=
  (Fintype.piFinset (fun _ : Fin m => Finset.range N)).filter (fun β => ∑ j, β j < N)

/-- Center the base coordinates at the chart point. The last m coordinates
are unchanged. The joint series specifies every Taylor coefficient uniquely. -/
def fiberTaylor : Prop :=
  ∀ n m : ℕ, ∃ L : Rn n →+* Rn (n+m),
    (∀ (a : Rn n) (f : Cn n → ℂ), (f : Germ (𝓝 (0 : Cn n)) ℂ) = a.val →
      (L a).val = (fun z : Cn (n+m) => f (fun i => z (i.castAdd m)) :
        Germ (𝓝 (0 : Cn (n+m))) ℂ)) ∧
    ∀ u : Rn (n+m), ∃ c : MultiIndex m → Rn n,
      (∀ α β, GermSeries.coeff n (c β) α = GermSeries.coeff (n+m) u (Fin.append α β)) ∧
      ∀ N : ℕ, u - (∑ β ∈ below m N, L (c β) * ∏ j, fiberVar n j ^ β j) ∈
        fiberIdeal n m ^ N

end JointExpansions.AN19.GermSpec
