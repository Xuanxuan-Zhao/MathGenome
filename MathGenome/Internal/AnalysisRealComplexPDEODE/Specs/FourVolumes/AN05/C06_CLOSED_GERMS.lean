import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Germs

open Filter Topology
namespace FourVolumes.AN05.Expected

/-- The stalk of the subsheaf may be any submodule of the free stalk. -/
def closedGerms : Prop :=
  ∀ {n r : ℕ} {ι : Type} {p : Filter ι} [p.NeBot] {U : Set (Cn n)} {x : Cn n}
    (M : Submodule (germRing x) (Fin r → germRing x))
    (F : ι → Fin r → Cn n → ℂ) (f : Fin r → Cn n → ℂ),
    IsOpen U → x ∈ U → (∀ i j, HolomorphicOn (F i j) U) →
    (∀ i, ∃ u ∈ M, ∀ j, (F i j : Germ (𝓝 x) ℂ) = (u j).val) →
    (∀ j, TendstoUniformlyOn (fun i => F i j) (f j) p U) →
    (∀ j, HolomorphicOn (f j) U) ∧
      ∃ u ∈ M, ∀ j, (f j : Germ (𝓝 x) ℂ) = (u j).val

end FourVolumes.AN05.Expected
