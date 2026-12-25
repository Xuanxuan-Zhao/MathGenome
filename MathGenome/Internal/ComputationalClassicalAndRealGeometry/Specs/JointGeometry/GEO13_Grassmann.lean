import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_UniversalBundle
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.CWComplex.Classical.Basic

open Set Matrix Topology
open scoped Matrix.Norms.Elementwise ContDiff

namespace JointGeometry.Grassmann

open UniversalBundle

noncomputable section

/-- Change the ambient labelling from one coordinate splitting to another. -/
def changeCoordinates {α β : Type} (e : α ≃ β)
    (T : Matrix α α ℝ) : Matrix β β ℝ :=
  T.submatrix e.symm e.symm

/-- The second base chart is defined where its coordinate block is invertible. -/
def chartOverlap {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [DecidableEq ι]
    [DecidableEq ι'] (e : (ι ⊕ κ) ≃ (ι' ⊕ κ')) : Set (Matrix κ ι ℝ) :=
  {T | (changeCoordinates e (graphProjector T)).toBlocks₁₁.det ≠ 0}

/-- The new fiber coordinate is the restriction of the same vector to the new pivot axes. -/
def bundleTransition {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι']
    [DecidableEq ι] [DecidableEq ι'] (e : (ι ⊕ κ) ≃ (ι' ⊕ κ'))
    (p : Matrix κ ι ℝ × (ι → ℝ)) : Matrix κ' ι' ℝ × (ι' → ℝ) :=
  (graphCoordinate (changeCoordinates e (graphProjector p.1)),
    (graphFrame p.1 *ᵥ p.2) ∘ e.symm ∘ Sum.inl)

/-- The coordinate flag is indexed by the number of ambient axes included. -/
def coordinateFlag (N k : ℕ) : Submodule ℝ (Fin N → ℝ) where
  carrier := {v | ∀ j : Fin N, k ≤ j.val → v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb j hj
    simp [ha j hj, hb j hj]
  smul_mem' := by
    intro c a ha j hj
    simp [ha j hj]

abbrev Pivots (n N : ℕ) := Fin n ↪o Fin N

def cellDimension {n N : ℕ} (a : Pivots n N) : ℕ :=
  ∑ i : Fin n, ((a i).val - i.val)

/-- Schubert stratum defined by the intersection dimensions with the standard flag. -/
def schubertCell {n N : ℕ} (a : Pivots n N) : Set (Grassmannian n N) :=
  {P | ∀ k : ℕ, Module.finrank ℝ (plane P ⊓ coordinateFlag N k : Submodule ℝ _) =
    ((Finset.univ : Finset (Fin n)).filter fun i => (a i).val < k).card}

/-- The Thom open cell over a Schubert cell consists of the interior disk fibers. -/
def thomCell {n N : ℕ} (a : Pivots n N) : Set (FiniteThom n (Fin N)) :=
  diskClass onSphere '' {p : Disk n (Fin N) |
    p.val.val.1 ∈ schubertCell a ∧ squaredLength p.val.val.2 < 1}

end
end JointGeometry.Grassmann

namespace Specs.JointGeometry.GEO13_Grassmann

open _root_.JointGeometry.UniversalBundle _root_.JointGeometry.Grassmann
open Topology.CWComplex

/-- A coordinate chart is available at every point and each chart domain is open. -/
def chartCoverType : Prop :=
  (∀ n N (P : Grassmannian n N), ∃ (κ : Type) (_ : Fintype κ)
    (e : Fin N ≃ Fin n ⊕ κ), (changeCoordinates e P.val).toBlocks₁₁.det ≠ 0) ∧
  (∀ n N (κ : Type) [Fintype κ] (e : Fin N ≃ Fin n ⊕ κ),
    IsOpen {P : Grassmannian n N | (changeCoordinates e P.val).toBlocks₁₁.det ≠ 0})

def smoothGraphProjectorType : Prop :=
  ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι],
    ContDiff ℝ ∞ (graphProjector : Matrix κ ι ℝ → _)

def smoothBundleTransitionType : Prop :=
  ∀ (ι κ ι' κ' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] (e : (ι ⊕ κ) ≃ (ι' ⊕ κ')),
    IsOpen (chartOverlap e) ∧
    ContDiffOn ℝ ∞ (bundleTransition e) (chartOverlap e ×ˢ univ)

/-- In the reindexed trivializations, the transition preserves the represented vector. -/
def bundleTransitionCoordinatesType : Prop :=
  ∀ (ι κ ι' κ' : Type) [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq ι'] (e : (ι ⊕ κ) ≃ (ι' ⊕ κ')),
    Fintype.card ι = Fintype.card ι' →
    ∀ T ∈ chartOverlap e, ∀ x : ι → ℝ,
      let p := bundleTransition e (T, x)
      graphProjector p.1 = changeCoordinates e (graphProjector T) ∧
      graphFrame p.1 *ᵥ p.2 = (graphFrame T *ᵥ x) ∘ e.symm

/-- The cells in both CW structures have the prescribed labels and dimensions.
The coordinate inclusions carry each cell onto the cell with the same pivots. -/
def compatibleSchubertThomCWType : Prop :=
  ∃ (G : ∀ n N, CWComplex (univ : Set (Grassmannian n N)))
    (T : ∀ n N, RelCWComplex (univ : Set (FiniteThom n (Fin N))) {basepoint onSphere}),
    (∀ n N d, ∃ e : @CWComplex.cell _ _ _ (G n N) d ≃
        {a : Pivots n N // cellDimension a = d},
      ∀ j, @RelCWComplex.openCell _ _ _ _ (@CWComplex.instRelCWComplex _ _ _ (G n N)) d j =
        schubertCell (e j).val) ∧
    (∀ n N d, ∃ e : @RelCWComplex.cell _ _ _ _ (T n N) d ≃
        {a : Pivots n N // cellDimension a + n = d},
      ∀ j, @RelCWComplex.openCell _ _ _ _ (T n N) d j = thomCell (e j).val) ∧
    ∀ n N (a : Pivots n N),
      let a' : Pivots n (N + 1) :=
        a.trans (Fin.castLEOrderEmb (Nat.le_succ N))
      coordinateInclusion n N '' schubertCell a = schubertCell a' ∧
      includeThom n N '' thomCell a = thomCell a'

/-- Applies in particular to spheres and to their cylinders, with the same
factorization for the entire map on a cylinder. -/
def finiteStageBOType : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] (f : C(X, BO n)),
    ∃ (N : ℕ) (g : C(X, Grassmannian n N)), ∀ x, ofStage (coordinateInclusion n) N (g x) = f x

def finiteStageThomType : Prop :=
  ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] (f : C(X, UniversalThom n)),
    ∃ (N : ℕ) (g : C(X, FiniteThom n (Fin N))), ∀ x, finiteToUniversalThom n N (g x) = f x

end Specs.JointGeometry.GEO13_Grassmann
