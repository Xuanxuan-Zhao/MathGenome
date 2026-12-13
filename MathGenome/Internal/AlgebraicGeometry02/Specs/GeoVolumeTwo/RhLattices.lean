import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.RhData

noncomputable section
namespace GeoVolumeTwo.RH
open Filter

/-- Cauchy representatives in the completed generic fibre. Full lattices
form the neighbourhood basis of zero. -/
def AdicCauchy (C : GenericConnection) (e : EndPoint) (u : ℕ → C.V) : Prop :=
  ∀ L, Lattice C (localDVR e) L → ∃ v : C.V, ∀ᶠ n in atTop, u n - v ∈ L

/-- Cauchy representatives in the completed local ring. -/
def IntegralCauchy (e : EndPoint) (a : ℕ → K) : Prop :=
  (∀ n, a n ∈ localDVR e) ∧ ∀ r ∈ localDVR e, r ≠ 0 →
    ∃ b : K, ∀ᶠ n in atTop, ∃ c ∈ localDVR e, a n - b = r * c

/-- A bounded open completed module in Cauchy representatives.
The lower bound and subtraction ensure saturation under null sequences.
Euler acts term by term. -/
def FormalLogLattice (C : GenericConnection) (e : EndPoint)
    (F : Set (ℕ → C.V)) : Prop :=
  (∀ u ∈ F, AdicCauchy C e u) ∧
  (∃ L, Lattice C (localDVR e) L ∧ ∀ u, AdicCauchy C e u →
    (∀ᶠ n in atTop, u n ∈ L) → u ∈ F) ∧
  (∃ L, Lattice C (localDVR e) L ∧ ∀ u ∈ F, ∀ᶠ n in atTop, u n ∈ L) ∧
  (∀ u ∈ F, ∀ v ∈ F, (fun n => u n - v n) ∈ F) ∧
  (∀ a, IntegralCauchy e a → ∀ u ∈ F, (fun n => a n • u n) ∈ F) ∧
  ∀ u ∈ F, (fun n => localEuler C e (u n)) ∈ F

def regularAtRing (a : ℂ) : Set K :=
  {f | ∃ p q : Polynomial ℂ, q.eval a ≠ 0 ∧
    f = Polynomial.aeval Z p / Polynomial.aeval Z q}

end GeoVolumeTwo.RH

namespace Specs.GeoVolumeTwo.RhLattices
open _root_.GeoVolumeTwo.RH Filter

def completion : Prop :=
  ∀ (C : GenericConnection) (e : EndPoint),
    (∃ L, LogLattice C e L) ↔ ∃ F, FormalLogLattice C e F

def approximation : Prop :=
  ∀ (C : GenericConnection) (e : EndPoint) (F : Set (ℕ → C.V)),
    FormalLogLattice C e F → ∃ L, LogLattice C e L ∧
      ∀ u, AdicCauchy C e u → (u ∈ F ↔ ∀ᶠ n in atTop, u n ∈ L)

def extension : Prop :=
  ∀ (A B D : GenericConnection) (i : A.V →ₗ[K] B.V) (p : B.V →ₗ[K] D.V),
    Function.Injective i → Function.Surjective p → LinearMap.range i = LinearMap.ker p →
    (∀ v, B.nabla (i v) = i (A.nabla v)) →
    (∀ v, D.nabla (p v) = p (B.nabla v)) →
    ∀ e, (∃ L, LogLattice B e L) ↔
      (∃ L, LogLattice A e L) ∧ (∃ L, LogLattice D e L)

def shrinking : Prop :=
  ∀ (T : TorusConnection) (a : ℂ), a ≠ 0 →
    ∃ L, Lattice T.toGenericConnection (regularAtRing a) L ∧ T.sections ⊆ L ∧
      ∀ v ∈ L, (Z - algebraMap ℂ K a) • T.nabla v ∈ L
end Specs.GeoVolumeTwo.RhLattices
