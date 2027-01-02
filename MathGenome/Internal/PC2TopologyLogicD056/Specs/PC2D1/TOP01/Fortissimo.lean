import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.TOP01.Families
import MathGenome.Internal.PointSetTopology.D10Topology.Ch18.Fortissimo

open Set D10Topology.Ch18
open scoped Topology
universe u
namespace PC2D1.TOP01.Expected

def isolatedType : Prop := ∀ (D : Type u),
  letI := Fortissimo.topology D
  ∀ d : D, IsOpen ({some d} : Set (Option D))

def nhds_noneType : Prop := ∀ (D : Type u),
  letI := Fortissimo.topology D
  ∀ U : Set (Option D), U ∈ 𝓝 (none : Option D) ↔
    ∃ A : Set D, A.Countable ∧ insert none (some '' Aᶜ) ⊆ U

def hausdorffType : Prop := ∀ (D : Type u), @T2Space (Option D) (Fortissimo.topology D)

def compact_finiteType : Prop := ∀ (D : Type u),
  letI := Fortissimo.topology D
  ∀ K : Set (Option D), IsCompact K → K.Finite

def closed_on_compactsType : Prop := ∀ (D : Type u),
  letI := Fortissimo.topology D
  ∀ K : Set (Option D), IsCompact K →
    IsClosed ((Subtype.val : K → Option D) ⁻¹' range some)

def omitted_limitType : Prop := ∀ (D : Type u) [Uncountable D],
  letI := Fortissimo.topology D
  (none : Option D) ∈ closure (range some) \ range some

def not_kSpaceType : Prop := ∀ (D : Type u) [Uncountable D],
  letI := Fortissimo.topology D
  ¬ IsKSpace (Option D)

end PC2D1.TOP01.Expected
