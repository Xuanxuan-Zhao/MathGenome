import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C06_06
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.D05.M05.Adjugate.RankMinors
import MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialRootProjection

open private sylvester_rank_add_gcd_degree rootSet_ncard_add_gcd_degree from
  MathGenome.Internal.RepresentationTheoryDeepening.RepTheorySurvey.Geometric.RealPolynomialRootProjection

namespace JointGeometry.GEO02_C06_06

open Polynomial
open scoped Polynomial
open Specs.JointGeometry.GEO02_C06_06 (sylvesterMatrix)

private theorem sylvesterMatrix_rank_eq_finrank_range
    (F : ℝ[X]) (d : ℕ) (hF : F.natDegree ≤ d) :
    (sylvesterMatrix F d).rank =
      Module.finrank ℝ (Specs.JointGeometry.GEO02_C06_06.sylvesterMap F d hF).range := by
  unfold sylvesterMatrix Specs.JointGeometry.GEO02_C06_06.sylvesterMap
  rw [Matrix.rank_eq_finrank_range_toLin _
    (degreeLT.basis ℝ _)
    (((degreeLT.basis ℝ _).prod (degreeLT.basis ℝ _)).reindex finSumFinEquiv),
    ← Polynomial.toMatrix_sylvesterMap' F.derivative F
      ((natDegree_derivative_le F).trans (Nat.sub_le_sub_right hF 1)) hF,
    Matrix.toLin_toMatrix]

private theorem rank_eq_of_minor_vanishing {K L : Type*} [Field K] [Field L] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin n) L)
    (h : ∀ (k : ℕ) (r c : Fin k ↪ Fin n),
      (A.submatrix r c).det = 0 ↔ (B.submatrix r c).det = 0) :
    A.rank = B.rank := by
  have hA := D05.M05.Adjugate.RankMinors.rank_isGreatest_minor_sizes A
  have hB := D05.M05.Adjugate.RankMinors.rank_isGreatest_minor_sizes B
  refine le_antisymm (hB.2 ?_) (hA.2 ?_)
  · obtain ⟨r, c, hdet⟩ := hA.1
    rw [D05.M05.DetDefinition.matrix_det_bridge] at hdet
    refine ⟨r, c, ?_⟩
    rw [D05.M05.DetDefinition.matrix_det_bridge]
    exact fun hz => hdet ((h _ r c).mpr hz)
  · obtain ⟨r, c, hdet⟩ := hB.1
    rw [D05.M05.DetDefinition.matrix_det_bridge] at hdet
    refine ⟨r, c, ?_⟩
    rw [D05.M05.DetDefinition.matrix_det_bridge]
    exact fun hz => hdet ((h _ r c).mp hz)

private theorem rank_mapMatrix {K L : Type*} [Field K] [Field L] {n : ℕ}
    (φ : K →+* L) (A : Matrix (Fin n) (Fin n) K) :
    (φ.mapMatrix A).rank = A.rank := by
  symm
  apply rank_eq_of_minor_vanishing
  intro k r c
  change (A.submatrix r c).det = 0 ↔ (φ.mapMatrix (A.submatrix r c)).det = 0
  rw [← RingHom.map_det, map_eq_zero_iff φ φ.injective]

theorem rootCount_eq_sylvesterRank :
    Specs.JointGeometry.GEO02_C06_06.rootCount_eq_sylvesterRank := by
  classical
  intro F d hd hF
  rw [← sylvesterMatrix_rank_eq_finrank_range]
  let φ := algebraMap ℝ ℂ
  let p := F.map φ
  have hp : p.natDegree = d :=
    (natDegree_map_eq_of_injective φ.injective _).trans hF
  have hpd : p.derivative.natDegree = d - 1 := by
    rw [natDegree_derivative, hp]
  have hp_pos : p.natDegree ≠ 0 := by omega
  have hp_nonzero : p ≠ 0 := fun hz => hp_pos (by simp [hz])
  have hder_nonzero : p.derivative ≠ 0 := derivative_ne_zero.mpr hp_pos
  have hrank := sylvester_rank_add_gcd_degree p p.derivative hp_nonzero hder_nonzero
  have hsize := congrArg₂ (fun m n => (p.sylvester p.derivative m n).rank) hp hpd
  rw [hsize, hp, hpd] at hrank
  have hreal : (p.sylvester p.derivative d (d - 1)).rank = (sylvesterMatrix F d).rank := by
    rw [sylvester_comm, Matrix.rank_reindex]
    have hmatrix : p.derivative.sylvester p (d - 1) d = φ.mapMatrix (sylvesterMatrix F d) := by
      unfold sylvesterMatrix
      rw [← sylvester_map_map, derivative_map]
    rw [hmatrix, rank_mapMatrix]
  rw [hreal] at hrank
  have hroots := rootSet_ncard_add_gcd_degree p hp_pos
  rw [hp] at hroots
  have hrootSet : p.rootSet ℂ = F.rootSet ℂ := Polynomial.rootSet_map ℂ ℂ F
  rw [hrootSet] at hroots
  have hgcd := natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_right p p.derivative) hder_nonzero
  rw [hpd] at hgcd
  omega

theorem rootCount_constant_of_minorSigns :
    Specs.JointGeometry.GEO02_C06_06.rootCount_constant_of_minorSigns := by
  intro ι C F d hd hdegree hsign x hx y hy
  have hrank : (sylvesterMatrix (F x) d).rank = (sylvesterMatrix (F y) d).rank := by
    apply rank_eq_of_minor_vanishing
    intro k r c
    exact sign_eq_zero_iff.symm.trans
      ((congrArg (· = 0) (hsign k r c hx hy)).to_iff.trans sign_eq_zero_iff)
  rw [rootCount_eq_sylvesterRank (F x) d hd (hdegree x hx),
    rootCount_eq_sylvesterRank (F y) d hd (hdegree y hy),
    ← sylvesterMatrix_rank_eq_finrank_range, ← sylvesterMatrix_rank_eq_finrank_range, hrank]

end JointGeometry.GEO02_C06_06
