import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Grassmann
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import Mathlib.Topology.UnitInterval

noncomputable section

open Matrix CategoryTheory
open scoped unitInterval Topology
open JointGeometry.UniversalBundle JointGeometry.Spectra.Specs

namespace JointGeometry.MO.Specs

/-- The universal rank-`n` Thom space with its collapsed sphere as basepoint. -/
def thomStage (n : ℕ) : BasedSpace.{0} := based (UniversalThom n) (basepoint _)

/-- The compact finite Thom stage with the same basepoint convention. -/
def finiteThomStage (n N : ℕ) : BasedSpace.{0} :=
  based (FiniteThom n (Fin N)) (basepoint onSphere)

/-- The class of an ordered pair in the smash of the finite Thom stages. -/
def finiteSmashMk {n m N M : ℕ} (p : FiniteThom n (Fin N)) (q : FiniteThom m (Fin M)) :
    smash (finiteThomStage n N) (finiteThomStage m M) :=
  Quot.mk _ (p, q)

/-- Affine identification of the suspension interval with the disk of a trivial line. -/
def lineParameter (t : I) : LineDisk :=
  ⟨2 * (t : ℝ) - 1, by
    have h₀ := t.property.1
    have h₁ := t.property.2
    have h : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) h 2⟩

/-- The stage object and the structure maps of the sequential Thom spectrum. -/
def StructureMaps := ∀ n, BasedMap (suspension (thomStage n)) (thomStage (n + 1))

def thomSpectrum (maps : StructureMaps) : Spectrum.{0} := ⟨thomStage, maps⟩

/-- The structure map is the suspension identification followed by adjoining a
fixed normal line. The equality specifies it on the whole final topology. -/
def UsesLineStabilization (maps : StructureMaps) : Prop :=
  ∀ n N (t : I) (p : Disk n (Fin N)),
    maps n (suspMk _ t (finiteToUniversalThom n N (diskClass onSphere p))) =
      finiteToUniversalThom (n + 1) (1 + N)
        (stabilizeThom n N (diskClass _ (lineParameter t, p)))

/-- The Thom subspace over the planes obtained by adjoining the fixed line. -/
def stabilizedPlanesThom (n N : ℕ) : Set (FiniteThom (n + 1) (Fin (1 + N))) :=
  {basepoint _} ∪ diskClass onSphere '' {p | p.val.val.1 ∈ Set.range (stabilize n N)}

/-- Reorder the coordinates and relabel the rank in a Thom disk. -/
def orderedDisk {r s : ℕ} {ι : Type} [Fintype ι] {N : ℕ}
    (h : r = s) (e : ι ≃ Fin N) (p : Disk r ι) : Disk s (Fin N) :=
  ⟨changeTotalRank h (reindexDisk e p).val, (reindexDisk e p).property⟩

/-- The ordinary finite block sum followed by the standard coordinate ordering. -/
def productDisk {n m N M : ℕ} (p : Disk n (Fin N)) (q : Disk m (Fin M)) :
    Disk (n + m) (Fin (N + M)) :=
  orderedDisk rfl finSumFinEquiv (blockDisk p q)

/-- Homotopy in one finite enlargement, stationary on the collapsed faces.
The endpoint equations compare the finite representatives in the universal Thom stage. -/
def FiniteThomHomotopy {D : Type} [TopologicalSpace D] (faces : D → Prop)
    {s L R : ℕ} (f : D → Disk s (Fin L)) (g : D → Disk s (Fin R)) : Prop :=
  ∃ (K : ℕ) (H : C(I × BasedCollapse faces, FiniteThom s (Fin K))),
    (∀ t, H (t, basepoint faces) = basepoint onSphere) ∧
    (∀ x, finiteToUniversalThom s K (H (0, diskClass faces x)) =
      finiteToUniversalThom s L (diskClass onSphere (f x))) ∧
    ∀ x, finiteToUniversalThom s K (H (1, diskClass faces x)) =
      finiteToUniversalThom s R (diskClass onSphere (g x))

/-- Finite linear isometric embeddings in matrix coordinates. -/
abbrev IsometricEmbedding (L K : ℕ) :=
  {A : Matrix (Fin K) (Fin L) ℝ // Aᵀ * A = 1}

/-- Contract a family of placements of a finite-dimensional summand by moving it
to a disjoint coordinate summand. The family version provides compatibility
with restrictions to parameter faces. -/
def EmbeddingCoherence : Prop :=
  ∀ (X : Type) [TopologicalSpace X] (L K : ℕ)
    (A : C(X, IsometricEmbedding L K)),
    ∃ H : C(I × X, IsometricEmbedding L (K + L)),
      (∀ x i j, (H (0, x)).val (Fin.castAdd L i) j = (A x).val i j) ∧
      (∀ x i j, (H (0, x)).val (Fin.natAdd K i) j = 0) ∧
      (∀ x i j, (H (1, x)).val (Fin.castAdd L i) j = 0) ∧
      ∀ x i j, (H (1, x)).val (Fin.natAdd K i) j =
        (1 : Matrix (Fin L) (Fin L) ℝ) i j

namespace Expected

def sequentialThomSpectrum : Prop :=
  ∃ maps : StructureMaps, UsesLineStabilization maps ∧ convenientStages (thomSpectrum maps)

/-- Reduced suspension in interval coordinates agrees with the product-disk
quotient for a trivial real line. -/
def finiteSuspensionModel : Prop :=
  ∀ n N, ∃ e : suspension (finiteThomStage n N) ≃ₜ ThomSuspension n N,
    e (suspension (finiteThomStage n N)).point = basepoint _ ∧
    ∀ (t : I) (p : Disk n (Fin N)),
      e (suspMk (finiteThomStage n N) t (diskClass onSphere p)) =
        diskClass _ (lineParameter t, p)

def suspensionIdentification : Prop :=
  ∀ n N, ∃ e : ThomSuspension n N ≃ₜ stabilizedPlanesThom n N,
    ∀ x, (e x).val = stabilizeThom n N x

/-- The product-disk quotient is the smash of the two Thom stages with
the ordered pair of disk classes as its geometric representative. -/
def finiteProductSmash : Prop :=
  ∀ n m N M, ∃ e : ThomProduct n m (Fin N) (Fin M) ≃ₜ
      smash (finiteThomStage n N) (finiteThomStage m M),
    e (basepoint _) = (smash (finiteThomStage n N) (finiteThomStage m M)).point ∧
    ∀ p q, e (diskClass _ (p, q)) =
      finiteSmashMk (diskClass onSphere p) (diskClass onSphere q)

def continuousBlockProduct : Prop :=
  ∀ n m N M, Continuous (@blockThom n m (Fin N) (Fin M) _ _)

def blockAmbientCompatibility : Prop :=
  ∀ n m N M,
    let D := Disk n (Fin N) × Disk m (Fin M)
    let faces : D → Prop := fun p => onSphere p.1 ∨ onSphere p.2
    FiniteThomHomotopy faces
      (fun p => productDisk p.1 p.2)
      (fun p => productDisk (includeDisk n N p.1) p.2) ∧
    FiniteThomHomotopy faces
      (fun p => productDisk p.1 p.2)
      (fun p => productDisk p.1 (includeDisk m M p.2))

def blockSuspensionCompatibility : Prop :=
  ∀ n m N M,
    let D := LineDisk × Disk n (Fin N) × Disk m (Fin M)
    let faces : D → Prop := fun p =>
      p.1.val ^ 2 = 1 ∨ onSphere p.2.1 ∨ onSphere p.2.2
    FiniteThomHomotopy faces
      (fun p => stabilizeDisk (n + m) (N + M) p.1 (productDisk p.2.1 p.2.2))
      (fun p => orderedDisk (by omega) (Equiv.refl _)
        (productDisk (stabilizeDisk n N p.1 p.2.1) p.2.2)) ∧
    FiniteThomHomotopy faces
      (fun p => stabilizeDisk (n + m) (N + M) p.1 (productDisk p.2.1 p.2.2))
      (fun p => orderedDisk (by omega) (Equiv.refl _)
        (productDisk p.2.1 (stabilizeDisk m M p.1 p.2.2)))

def blockAssociativity : Prop :=
  ∀ n m k N M K,
    let D := Disk n (Fin N) × Disk m (Fin M) × Disk k (Fin K)
    let faces : D → Prop := fun p => onSphere p.1 ∨ onSphere p.2.1 ∨ onSphere p.2.2
    FiniteThomHomotopy faces
      (fun p => productDisk (productDisk p.1 p.2.1) p.2.2)
      (fun p => orderedDisk (Nat.add_assoc n m k).symm (Equiv.refl _)
        (productDisk p.1 (productDisk p.2.1 p.2.2)))

/-- The nonbasepoint of the rank-zero Thom space is a two-sided unit. -/
def blockUnit : Prop :=
  ∀ n N (p : Disk n (Fin N)),
    let e : Disk 0 (Fin 0) :=
      ⟨zeroVector (zeroPlane (Fin 0)), by simp [squaredLength]⟩
    orderedDisk (Nat.zero_add n) (finCongr (Nat.zero_add N)) (productDisk e p) = p ∧
    orderedDisk (Nat.add_zero n) (finCongr (Nat.add_zero N)) (productDisk p e) = p

/-- The shifted Schubert filtration implies vanishing below the rank,
including based path connectedness when the rank is positive. -/
def stageConnectivity : Prop :=
  ∀ n N d, d < n → Subsingleton (π_ d (FiniteThom n (Fin N)) (basepoint onSphere))

def connective : Prop :=
  (∀ n d, d < n → Subsingleton (π_ d (thomStage n) (thomStage n).point)) ∧
  ∀ maps : StructureMaps, UsesLineStabilization maps →
    ∀ j : ℤ, j < 0 → Subsingleton (stablePi (thomSpectrum maps) j)

end Expected
end JointGeometry.MO.Specs
