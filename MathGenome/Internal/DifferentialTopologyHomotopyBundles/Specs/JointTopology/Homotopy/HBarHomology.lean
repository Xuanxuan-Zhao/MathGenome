import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HRealize
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HBar
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Common.CellChains
import Mathlib.LinearAlgebra.Finsupp.LSum

noncomputable section
open CategoryTheory P202.Cellular P202Specs.CellularChains
open scoped Simplicial
namespace JointTopology.Homotopy.Bar.Normalized
universe u v w t

variable (G : Type u) [Group G] (R : Type v) [CommRing R]
  (M : Type w) [AddCommGroup M] [Module R M]

abbrev C (n : ℕ) := (orbits G).nonDegenerate n →₀ M
open Classical in
def atom {n : ℕ} (x : (orbits G) _⦋n⦌) : M →ₗ[R] C G M n :=
  if h : x ∈ (orbits G).nonDegenerate n then Finsupp.lsingle ⟨x,h⟩ else 0

def faces (n : ℕ) (x : (orbits G) _⦋n+1⦌) : M →ₗ[R] C G M n :=
  ∑ i : Fin (n+2), (-1 : ℤ)^i.val • atom G R M ((orbits G).δ i x)

def d (n : ℕ) : C G M (n+1) →ₗ[R] C G M n :=
  Finsupp.lsum R fun x => faces G R M n x.val

def aug : C G M 0 →ₗ[R] M := Finsupp.lsum R fun _ => LinearMap.id

def q {n : ℕ} (x : Fin (n+1) → G) : (orbits G) _⦋n⦌ :=
  Quotient.mk (orbit G _) x

def push {H : Type u} [Group H] (f : G →* H) (n : ℕ) : C G M n →ₗ[R] C H M n :=
  Finsupp.lsum R fun x => atom H R M (Quotient.lift
    (fun y : Fin (n+1) → G => q H (f ∘ y)) (by
      rintro a b ⟨g,h⟩
      exact Quotient.sound ⟨f g, fun i => (map_mul f (a i) g).symm.trans (congrArg f (h i))⟩)
    x.val)

def Cycle (n : ℕ) (x : C G M n) : Prop :=
  match n, x with
  | 0, _ => True
  | n+1, y => d G R M n y = 0

def cellularSpec : Prop :=
  ∀ (G : Type u) [Group G] (R : Type v) [CommRing R]
    (M : Type w) [AddCommGroup M] [Module R M],
    ∃ W : CWStructure (BG G),
      letI := W
      ∃ (e : ∀ n, Disk n ≃ₜ StandardSimplex n)
        (idx : ∀ n, Cell (BG G) n ≃ (orbits G).nonDegenerate n)
        (b : ∀ n, chainGroup (BG G) R M n ≃ₗ[R] C G M n),
        (∀ n c t, characteristic (BG G) n c t =
          Realization.chart (orbits G) n (idx n c).val (e n t)) ∧
        (∀ n, ∃ g : M ≃ₗ[R] P202Specs.RelativeSingularChains.relativeHomology R M
          (referenceDiskPair.{u} n) (n : ℤ), ∀ c m,
          b n (P202Specs.CellularDegrees.cellClass (BG G) R M n c (g m)) =
            Finsupp.single (idx n c) m) ∧
        (∀ n x, b n (differential (BG G) R M n x) = d G R M n (b (n+1) x)) ∧
        ∀ n x m, d G R M n (atom G R M x m) = faces G R M n x m

/-- Cycle representatives descend, and a bounding relation between representatives
from two stages already holds at a common later stage. -/
def filteredSpec : Prop :=
  ∀ (G : Type u) [Group G] (R : Type v) [CommRing R]
    (M : Type w) [AddCommGroup M] [Module R M]
    (I : Type t) [Nonempty I] (L : I → Subgroup G) (_ : Directed (· ≤ ·) L)
    (_ : ∀ g, ∃ i, g ∈ L i) (n : ℕ),
    (∀ i x, d G R M n (push (L i) R M (L i).subtype (n+1) x) =
      push (L i) R M (L i).subtype n (d (L i) R M n x)) ∧
    (∀ x, ∃ i y, push (L i) R M (L i).subtype n y = x ∧
      (Cycle G R M n x → Cycle (L i) R M n y)) ∧
    ∀ i j (x : C (L i) M n) (y : C (L j) M n) z,
      push (L i) R M (L i).subtype n x - push (L j) R M (L j).subtype n y =
        d G R M n z →
      ∃ (k : I) (hi : L i ≤ L k) (hj : L j ≤ L k) (a : C (L k) M (n+1)),
        push (L i) R M (Subgroup.inclusion hi) n x -
        push (L j) R M (Subgroup.inclusion hj) n y = d (L k) R M n a

def contractionSpec : Prop :=
  ∀ (G : Type u) [Group G] [Fintype G] (R : Type v) [CommRing R]
    (M : Type w) [AddCommGroup M] [Module R M] (h : IsUnit (Fintype.card G : R)),
    ∃ (s : ∀ n, C G M n →ₗ[R] C G M (n+1)) (a : M →ₗ[R] C G M 0),
      (∀ n (x : Fin (n+1) → G) m, s n (atom G R M (q G x) m) =
        (↑(h.unit⁻¹) : R) • ∑ g : G, atom G R M (q G (Fin.cons g x)) m) ∧
      (∀ m, a m = atom G R M (q G (fun _ : Fin 1 => 1)) m) ∧
      (∀ m, aug G R M (a m) = m) ∧
      (∀ x, d G R M 0 (s 0 x) + a (aug G R M x) = x) ∧
      ∀ n x, d G R M (n+1) (s (n+1) x) + s n (d G R M n x) = x

end JointTopology.Homotopy.Bar.Normalized
