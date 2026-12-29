import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.GermAlgebra
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.C02_RESULTANT
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Filter Topology Polynomial AdjoinRoot
namespace FourVolumes.AN05

variable {R S : Type} [CommRing R] [CommRing S] {P : R[X]}

private lemma adjSolution {A : Type} [CommRing A] [Algebra R A]
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R A) (x : A) :
    ∃ y, x * y = algebraMap R A (Algebra.leftMulMatrix b x).det := by
  let M := Algebra.leftMulMatrix b x
  refine ⟨Matrix.toLin b b M.adjugate 1, ?_⟩
  have H := congrArg (fun N => Matrix.toLin b b N (1 : A)) (Matrix.mul_adjugate M)
  rw [Matrix.toLin_mul_apply b b b, map_smul, Matrix.toLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, Algebra.smul_def, mul_one] at H
  unfold M at H
  rw [Algebra.leftMulMatrix_apply, Matrix.toLin_toMatrix] at H
  exact H

theorem mulDetBezout (h : P.Monic) (Q : R[X]) :
    ∃ B T : R[X], C (mulDet h Q) = B * P + T * Q := by
  obtain ⟨y,hy⟩ := adjSolution (powerBasis' h).basis (mk P Q)
  obtain ⟨T,rfl⟩ := mk_surjective y
  have e : mk P (C (mulDet h Q)) = mk P (T * Q) := by
    rw [map_mul, mul_comm, hy]
    rfl
  obtain ⟨B,hB⟩ := mk_eq_mk.mp e
  exact ⟨B,T,by rw [mul_comm B, ← hB, sub_add_cancel]⟩

theorem mulDetEmpty (h : P.Monic) (Q : R[X]) (e : P.natDegree = 0) :
    mulDet h Q = 1 := by
  let : IsEmpty (Fin (powerBasis' h).dim) := show IsEmpty (Fin P.natDegree) from ⟨fun i => by have := i.isLt; omega⟩
  exact Matrix.det_isEmpty

private lemma entry (h : P.Monic) (Q : R[X]) (i j : Fin P.natDegree) :
    Algebra.leftMulMatrix (powerBasis' h).basis (mk P Q) i j =
      ((Q * X ^ j.val) %ₘ P).coeff i.val := by
  erw [Algebra.leftMulMatrix_eq_repr_mul, (powerBasis' h).basis_eq_pow]
  change (powerBasisAux' h).repr (mk P Q * root P ^ j.val) i = _
  rw [← mk_X, ← map_pow, ← map_mul, powerBasisAux'_repr_apply_to_fun, modByMonicHom_mk]

theorem map_mulDet (f : R →+* S) [Nontrivial S] (h : P.Monic) (Q : R[X]) :
    f (mulDet h Q) = mulDet (h.map f) (Q.map f) := by
  unfold mulDet
  erw [RingHom.map_det, ← Matrix.det_submatrix_equiv_self (finCongr (h.natDegree_map f).symm)
    (Algebra.leftMulMatrix (powerBasis' (h.map f)).basis _)]
  congr 1
  ext i j
  erw [Matrix.submatrix_apply, RingHom.mapMatrix_apply, Matrix.map_apply, entry, entry,
    ← coeff_map, map_modByMonic f h, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rfl


private lemma detUnit (h : P.Monic) {Q : R[X]} (hc : IsCoprime P Q) :
    IsUnit (mulDet h Q) := by
  obtain ⟨B,T,e⟩ := hc
  refine isUnit_iff_dvd_one.mpr ⟨mulDet h T, Eq.symm ?_⟩
  unfold mulDet
  rw [← Matrix.det_mul, ← map_mul, ← map_mul, mul_comm Q, show mk P (T * Q) = 1 by
    have a := congrArg (mk P) e
    simpa only [map_add, map_mul, mk_self, mul_zero, zero_add, map_one] using a]
  simp

private lemma complexRoots {p : ℂ[X]} (h : p.Monic) (q : ℂ[X]) :
    mulDet h q = 0 ↔ ∃ w, p.IsRoot w ∧ q.IsRoot w := by
  classical
  constructor
  · intro e
    have hn : ¬IsCoprime p q := fun hc => (detUnit h hc).ne_zero e
    rw [← EuclideanDomain.gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero] at hn
    obtain ⟨w,hw⟩ := IsAlgClosed.exists_root _ hn
    refine ⟨w, ?_, ?_⟩
    · exact (dvd_iff_isRoot.mpr hw |>.trans (EuclideanDomain.gcd_dvd_left p q)) |> dvd_iff_isRoot.mp
    · exact (dvd_iff_isRoot.mpr hw |>.trans (EuclideanDomain.gcd_dvd_right p q)) |> dvd_iff_isRoot.mp
  · rintro ⟨w,hp,hq⟩
    obtain ⟨B,T,e⟩ := mulDetBezout h q
    simpa [IsRoot.def.mp hp, IsRoot.def.mp hq] using congrArg (eval w) e

variable {n : ℕ}

theorem mulDetReps : Expected.mulDetReps := by
  intro n P h Q
  let f : (Cn n → ℂ) →+* Germ (𝓝 (0 : Cn n)) ℂ := Germ.coeRingHom _
  have hf : Function.Surjective f := fun u => Germ.inductionOn u (fun g => ⟨g,rfl⟩)
  let g := (germRing (0 : Cn n)).subtype
  obtain ⟨p,hp,_,hm⟩ := lifts_and_natDegree_eq_and_monic
    (mem_lifts_of_surjective hf (P.map g)) (h.map g)
  obtain ⟨q,hq⟩ := (lifts_iff_set_range _).mp (mem_lifts_of_surjective hf (Q.map g))
  exact ⟨p,q,hp,hm,hq⟩

private lemma detCongr {P' Q Q' : R[X]} (h : P.Monic) (h' : P'.Monic)
    (e : P = P') (d : Q = Q') : mulDet h Q = mulDet h' Q' := by
  subst P' Q'
  rfl

theorem mulDetRoots : Expected.mulDetRoots := by
  intro n P h Q p q hp hm hq D hd
  have e : (D : Germ (𝓝 (0 : Cn n)) ℂ) =
      Germ.coeRingHom (𝓝 (0 : Cn n)) (mulDet hm q) := by
    rw [hd]
    change (germRing 0).subtype (mulDet h Q) = _
    rw [map_mulDet, map_mulDet]
    exact detCongr _ _ hp.symm hq.symm
  filter_upwards [Germ.coe_eq.mp e] with z hz
  change D z = Pi.evalRingHom (fun _ : Cn n => ℂ) z (mulDet hm q) at hz
  rw [hz, map_mulDet, complexRoots]
  rfl

theorem mulDetMultiple : Expected.mulDetMultiple := by
  intro n P h p hp hm D hd
  have hq : PolynomialRep P.derivative p.derivative := by
    unfold PolynomialRep
    rw [← derivative_map, ← derivative_map, show p.map _ = P.map _ from hp]
  filter_upwards [mulDetRoots h P.derivative hp hm hq D hd] with z hz
  rw [hz]
  unfold fiberPoly
  simp_rw [one_lt_rootMultiplicity_iff_isRoot (hm.map (Pi.evalRingHom _ z)).ne_zero,
    derivative_map]

theorem clusterBezout : Expected.clusterBezout := by
  intro n P Q h hc
  have hu : IsUnit (mulDet h Q) := by
    rw [germUnit, map_mulDet]
    exact (detUnit _ hc).ne_zero
  obtain ⟨B,T,e⟩ := mulDetBezout h Q
  obtain ⟨u,hu⟩ := hu.exists_left_inv
  refine ⟨C u * B, C u * T, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, ← e, ← map_mul, hu, map_one]

end FourVolumes.AN05
