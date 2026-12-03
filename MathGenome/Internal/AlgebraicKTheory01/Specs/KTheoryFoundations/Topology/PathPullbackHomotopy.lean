import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.PathPullback
import Mathlib.Topology.Homotopy.Contractible

open scoped Topology unitInterval

universe u

namespace KTheoryFoundations.Specs

open TopologyModelSpec (BasedMap IsWeakEquivalence piSuccMap)

/-- Exactness in positive degrees for a based weak model of the path
pullback over a contractible space. -/
def PathPullbackHomotopyExact : Prop :=
  ∀ {P X T Y : TopCat.{u}} {p : P} {x : X} {t : T} {y : Y} [ContractibleSpace T]
    (a : BasedMap p x) (f : BasedMap x y) (g : BasedMap t y),
    let Q := PathPullbackSpec.subspace (TopCat.ofHom f.map) (TopCat.ofHom g.map)
    let q₀ : Q := ⟨(x, t, ContinuousMap.const I y), f.point.symm, g.point.symm⟩
    let proj : C(Q, X) := ⟨fun q => q.val.1, continuous_fst.comp continuous_subtype_val⟩
    ∀ (c : BasedMap p q₀), IsWeakEquivalence c.map → proj.comp c.map = a.map →
      ∀ n : ℕ, (piSuccMap n a).range = (piSuccMap n f).ker ∧
        (Function.Injective (piSuccMap n a) → Function.Surjective (piSuccMap (n + 1) f))

end KTheoryFoundations.Specs
