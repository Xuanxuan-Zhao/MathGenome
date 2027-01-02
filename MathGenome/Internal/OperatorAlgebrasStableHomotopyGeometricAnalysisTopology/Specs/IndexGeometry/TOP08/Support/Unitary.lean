import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.Quadratic
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.Logic.Equiv.Fin.Basic
noncomputable section
namespace IndexGeometry.TOP08.Unitary
open Quadratic KTheoryFoundations
open scoped Matrix
universe u
variable {G : Type u} [Group G] {k n : ℕ}

private def torsionMul (G : Type u) [Group G] (m : ℕ) :
    FiniteGL (Lambda G) m →* WhiteheadGroup G :=
  (WhiteheadGroup.mk G).comp (KOne.of.comp (StableGL.ofFinite m))

def finiteSU (G : Type u) [Group G] (k n : ℕ) :
    Subgroup (FiniteGL (Lambda G) (n+n)) where
  carrier := {A | SimpleIsometry (hyperbolic G k n) (hyperbolic G k n) A}
  one_mem' := by
    refine ⟨?_, by simp, by simp⟩
    exact map_one (torsionMul G (n+n))
  mul_mem' := by
    rintro A B ⟨ha, pa, qa⟩ ⟨hb, pb, qb⟩
    refine ⟨?_, fun x y => ?_, fun x => ?_⟩
    · let t := torsionMul G (n+n)
      change t A = 1 at ha
      change t B = 1 at hb
      change t (A * B) = 1
      rw [map_mul, ha, hb, one_mul]
    · simp only [Units.val_mul, ← Matrix.mulVec_mulVec, pa, pb]
    · simp only [Units.val_mul, ← Matrix.mulVec_mulVec, qa, qb]
  inv_mem' := by
    rintro A ⟨ha, pa, qa⟩
    refine ⟨?_, fun x y => ?_, fun x => ?_⟩
    · let t := torsionMul G (n+n)
      change t A = 1 at ha
      change t A⁻¹ = 1
      rw [map_inv, ha, inv_one]
    · simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using
        (pa ((A⁻¹).val *ᵥ x) ((A⁻¹).val *ᵥ y)).symm
    · simpa only [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec] using
        (qa ((A⁻¹).val *ᵥ x)).symm

/-- Change from two contiguous blocks to consecutive planes before
using the ordinary identity-block direct limit. -/
def planeOrder (n : ℕ) : Fin (n+n) ≃ Fin (n+n) :=
  let e := (Equiv.prodUnique (Fin n) (Fin 1)).symm
  finSumFinEquiv.symm.trans <| (Equiv.sumCongr e e).trans <|
    (Equiv.prodSumDistrib _ _ _).symm.trans <|
    (Equiv.prodCongr (Equiv.refl _) finSumFinEquiv).trans <|
    finProdFinEquiv.trans (finCongr (Nat.mul_two n))

def stabilize : finiteSU G k n →* StableGL (Lambda G) :=
  (StableGL.ofFinite (n+n)).comp <|
    (Units.map (Matrix.reindexRingEquiv (Lambda G) (planeOrder n)).toMonoidHom).comp
      (finiteSU G k n).subtype

/-- The subgroup generated inside stable GL by the finite stages. -/
def SU (G : Type u) [Group G] (k : ℕ) : Subgroup (StableGL (Lambda G)) :=
  Subgroup.closure {x | ∃ n, ∃ A : finiteSU G k n, stabilize A = x}

def toSU : finiteSU G k n →* SU G k :=
  stabilize.codRestrict _ fun A => Subgroup.subset_closure ⟨n, A, rfl⟩

def formation (A : finiteSU G k n) :
    (Fin n → Columns G (n+n)) × (Fin n → Columns G (n+n)) :=
  (meridian G n, fun i => A.val.val *ᵥ meridian G n i)

def simpleStabilizer (A : finiteSU G k n) : Prop :=
  SameLagrangianBasis (formation A).1 (formation A).2

def interchange (G : Type u) [Group G] (k : ℕ) :
    Matrix (Fin 2) (Fin 2) (Lambda G) := !![0, 1; epsilon G k, 0]

def RU (G : Type u) [Group G] (k : ℕ) : Subgroup (SU G k) :=
  Subgroup.closure ({x | ∃ n, ∃ A : finiteSU G k n, simpleStabilizer A ∧ toSU A = x} ∪
    {x | ∃ A : finiteSU G k 1, A.val.val = interchange G k ∧ toSU A = x})

namespace Expected
abbrev finiteSUType := ∀ (G : Type u) [Group G], ℕ → ∀ n : ℕ,
  Subgroup (FiniteGL (Lambda G) (n+n))
abbrev planeOrderType := ∀ n : ℕ, Fin (n+n) ≃ Fin (n+n)
abbrev stabilizeType := ∀ {G : Type u} [Group G] {k n : ℕ},
  finiteSU G k n →* StableGL (Lambda G)
abbrev SUType := ∀ (G : Type u) [Group G], ℕ → Subgroup (StableGL (Lambda G))
abbrev toSUType := ∀ {G : Type u} [Group G] {k n : ℕ}, finiteSU G k n →* SU G k
abbrev formationType := ∀ {G : Type u} [Group G] {k n : ℕ}, finiteSU G k n →
  (Fin n → Columns G (n+n)) × (Fin n → Columns G (n+n))
abbrev simpleStabilizerType := ∀ {G : Type u} [Group G] {k n : ℕ}, finiteSU G k n → Prop
abbrev interchangeType := ∀ (G : Type u) [Group G], ℕ → Matrix (Fin 2) (Fin 2) (Lambda G)
abbrev RUType := ∀ (G : Type u) [Group G], ∀ k : ℕ, Subgroup (SU G k)
end Expected
end IndexGeometry.TOP08.Unitary
