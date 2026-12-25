import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_VariableBlocks
import Mathlib.RingTheory.Spectrum.Prime.Topology

namespace JointGeometry.Specs.ProjectedClosure

open VariableBlocks

universe u

def affineZariskiTopologyType :=
  ∀ (K : Type u) [Field K] (m : ℕ), TopologicalSpace (Fin m → K)

/-- The topology on affine points induced from the prime spectrum
via the vanishing ideals of single points. -/
noncomputable def affineZariskiTopologyValue : affineZariskiTopologyType :=
  fun K _ m =>
    TopologicalSpace.induced (MvPolynomial.pointToPoint (k := K) (K := K) (σ := Fin m))
      inferInstance

def closureEqZeroLocusVanishingIdealType : Prop :=
  ∀ {K : Type u} [Field K] {m : ℕ} (S : Set (Fin m → K)),
    @closure _ (affineZariskiTopologyValue K m) S =
      zeroLocusValue K (MvPolynomial.vanishingIdeal K S)

def vanishingIdealProjectionEqContractionRadicalType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {m r : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + r)) K)),
    MvPolynomial.vanishingIdeal K (projectValue (m := m) (r := r) '' zeroLocusValue K I) =
      contractionValue (m := m) (r := r) I.radical

def vanishingIdealProjectionEqRadicalContractionType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {m r : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + r)) K)),
    MvPolynomial.vanishingIdeal K (projectValue (m := m) (r := r) '' zeroLocusValue K I) =
      (contractionValue (m := m) (r := r) I).radical

def closureProjectionEqZeroLocusContractionType : Prop :=
  ∀ {K : Type u} [Field K] [IsAlgClosed K] {m r : ℕ}
    (I : Ideal (MvPolynomial (Fin (m + r)) K)),
    @closure _ (affineZariskiTopologyValue K m)
      (projectValue (m := m) (r := r) '' zeroLocusValue K I) =
      zeroLocusValue K (contractionValue (m := m) (r := r) I)

end JointGeometry.Specs.ProjectedClosure
