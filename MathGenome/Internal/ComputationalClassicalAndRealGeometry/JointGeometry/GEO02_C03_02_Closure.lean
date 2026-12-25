import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BlockBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_02_Closure

namespace JointGeometry.ProjectedClosure

open VariableBlocks

universe u

noncomputable def affineZariskiTopology : Specs.ProjectedClosure.affineZariskiTopologyType :=
  Specs.ProjectedClosure.affineZariskiTopologyValue

variable {K : Type u} [Field K]

section

variable {m : ℕ}

private theorem preimageZeroLocus (J : Ideal (MvPolynomial (Fin m) K)) :
    MvPolynomial.pointToPoint (k := K) ⁻¹' PrimeSpectrum.zeroLocus (J : Set _) =
      zeroLocus K J := by
  ext x
  rw [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus]
  exact forall₂_congr fun p _ => MvPolynomial.mem_vanishingIdeal_singleton_iff x p

theorem closureEqZeroLocusVanishingIdeal (S : Set (Fin m → K)) :
    @closure _ (affineZariskiTopology K m) S =
      zeroLocus K (MvPolynomial.vanishingIdeal K S) := by
  calc
    _ = MvPolynomial.pointToPoint (k := K) ⁻¹'
        closure (MvPolynomial.pointToPoint (k := K) '' S) := by
          ext x
          exact closure_induced
    _ = _ := by
      rw [← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
        MvPolynomial.vanishingIdeal_pointToPoint, preimageZeroLocus]

end

variable [IsAlgClosed K] {m r : ℕ}

theorem vanishingIdealProjectionEqContractionRadical
    (I : Ideal (MvPolynomial (Fin (m + r)) K)) :
    MvPolynomial.vanishingIdeal K (project (m := m) (r := r) '' zeroLocus K I) =
      contraction (m := m) (r := r) I.radical := by
  have hNull : MvPolynomial.vanishingIdeal K (zeroLocus K I) = I.radical :=
    MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I
  rw [← hNull]
  ext p
  change (∀ y ∈ project (m := m) (r := r) '' zeroLocus K I, MvPolynomial.aeval y p = 0) ↔
    ∀ x ∈ zeroLocus K I, MvPolynomial.aeval x (inclusion K m r p) = 0
  simp only [aevalInclusion, Set.forall_mem_image]

theorem vanishingIdealProjectionEqRadicalContraction
    (I : Ideal (MvPolynomial (Fin (m + r)) K)) :
    MvPolynomial.vanishingIdeal K (project (m := m) (r := r) '' zeroLocus K I) =
      (contraction (m := m) (r := r) I).radical := by
  rw [vanishingIdealProjectionEqContractionRadical]
  exact Ideal.comap_radical (inclusion K m r).toRingHom I

theorem closureProjectionEqZeroLocusContraction
    (I : Ideal (MvPolynomial (Fin (m + r)) K)) :
    @closure _ (affineZariskiTopology K m) (project (m := m) (r := r) '' zeroLocus K I) =
      zeroLocus K (contraction (m := m) (r := r) I) := by
  rw [closureEqZeroLocusVanishingIdeal, vanishingIdealProjectionEqRadicalContraction]
  let J := contraction (m := m) (r := r) I
  exact Set.Subset.antisymm (MvPolynomial.zeroLocus_anti_mono Ideal.le_radical)
    ((MvPolynomial.zeroLocus_vanishingIdeal_le (MvPolynomial.zeroLocus K J)).trans
      (MvPolynomial.zeroLocus_anti_mono
        (MvPolynomial.radical_le_vanishingIdeal_zeroLocus J)))

end JointGeometry.ProjectedClosure
