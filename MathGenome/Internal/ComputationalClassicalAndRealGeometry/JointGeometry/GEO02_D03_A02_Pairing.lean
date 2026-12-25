import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_D03_A02_Pairing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Parameters
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_D03_A02_Socle
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.RingTheory.Ideal.Quotient.PowTransition

open MvPolynomial
open scoped BigOperators Matrix

namespace JointGeometry.GEO02_D03_A02_Pairing

noncomputable section

universe u
variable {K : Type u} [Field K]

private abbrev Binary (K : Type u) [Field K] := MvPolynomial (Fin 2) K

-- A nonzero constant term forces each nonzero permutation product to have degree zero.
private theorem pairingDet_isUnit {r : ℕ} (M : Matrix (Fin r) (Fin r) (Binary K))
    (a : Fin r → ℕ) (s : ℕ)
    (hM : ∀ i j k, (M i j).coeff k ≠ 0 → k.degree + s = a i + a j)
    (hdet : constantCoeff M.det ≠ 0) : IsUnit M.det := by
  classical
  have hsum (π : Equiv.Perm (Fin r)) :
      ∑ i, (a (π i) + a i) = 2 * ∑ i, a i := by
    rw [Finset.sum_add_distrib, Equiv.sum_comp π a, two_mul]
  have hw : ∃ π : Equiv.Perm (Fin r), ∀ i, constantCoeff (M (π i) i) ≠ 0 := by
    by_contra! hz
    apply hdet
    rw [Matrix.det_apply', map_sum]
    apply Finset.sum_eq_zero
    intro π _
    obtain ⟨i, hi⟩ := hz π
    rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
  obtain ⟨π, hπ⟩ := hw
  have htotal : ∑ _i : Fin r, s = 2 * ∑ i, a i := by
    rw [← hsum π]
    exact Finset.sum_congr rfl fun i _ => by
      simpa [constantCoeff_eq] using hM (π i) i 0 (hπ i)
  have hprod (π : Equiv.Perm (Fin r)) :
      (∏ i, M (π i) i).IsHomogeneous 0 := by
    by_cases hz : ∃ i, M (π i) i = 0
    · obtain ⟨i, hi⟩ := hz
      rw [Finset.prod_eq_zero (f := fun i => M (π i) i) (Finset.mem_univ i) hi]
      exact isHomogeneous_zero _ _ _
    have hb (i : Fin r) : s ≤ a (π i) + a i := by
      obtain ⟨m, hm⟩ := exists_coeff_ne_zero (fun h => hz ⟨i, h⟩)
      have := hM (π i) i m hm
      omega
    let t (i : Fin r) := a (π i) + a i - s
    have ht (i : Fin r) : t i + s = a (π i) + a i := Nat.sub_add_cancel (hb i)
    have hzero : ∑ i, t i = 0 := by
      have he : (∑ i, t i) + (∑ _i : Fin r, s) = 2 * ∑ i, a i := by
        rw [← Finset.sum_add_distrib, ← hsum π]
        exact Finset.sum_congr rfl fun i _ => ht i
      omega
    rw [← hzero]
    apply IsHomogeneous.prod
    intro i _ m hm
    rw [show (1 : Fin 2 → ℕ) = (fun _ => 1) from rfl, ← Finsupp.degree_eq_weight_one]
    exact Nat.add_right_cancel ((hM (π i) i m hm).trans (ht i).symm)
  have hh : M.det.IsHomogeneous 0 := by
    rw [Matrix.det_apply']
    apply IsHomogeneous.sum
    intro π _
    have hε : (↑(Equiv.Perm.sign π) : Binary K).IsHomogeneous 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h
      · simpa [h] using (isHomogeneous_C (σ := Fin 2) (1 : K))
      · simpa [h] using (isHomogeneous_C (σ := Fin 2) (-1 : K))
    simpa using hε.mul (hprod π)
  have he : M.det = C (constantCoeff M.det) := by
    ext m
    by_cases hm : m = 0
    · subst m
      simp [constantCoeff_eq]
    · have hmd : m.degree ≠ 0 := by
        exact fun h => hm ((Finsupp.degree_eq_zero_iff m).mp h)
      rw [hh.coeff_eq_zero hmd, coeff_C, ite_eq_right (Ne.symm hm)]
  rw [he]
  exact (isUnit_iff_ne_zero.mpr hdet).map C

attribute [local instance] MvPolynomial.gradedAlgebra

-- Project a polynomial expression onto the degree of the element it represents in the quotient.
private theorem homogeneous_coordinates {m r : ℕ}
    {I : Ideal (MvPolynomial (Fin m) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin m) K))
    (w : Fin 2 → MvPolynomial (Fin m) K) (hw : ∀ i, (w i).IsHomogeneous 1)
    (a : Fin r → ℕ) (p : Fin r → MvPolynomial (Fin m) K)
    (hp : ∀ i, (p i).IsHomogeneous (a i)) :
    let q := Ideal.Quotient.mk I
    let param : Binary K →ₐ[K] MvPolynomial (Fin m) K ⧸ I :=
      aeval (fun i => q (w i))
    letI : Algebra (Binary K) (MvPolynomial (Fin m) K ⧸ I) := param.toRingHom.toAlgebra
    ∀ (b : Module.Basis (Fin r) (Binary K) (MvPolynomial (Fin m) K ⧸ I)),
      (∀ i, q (p i) = b i) →
      ∀ (f : MvPolynomial (Fin m) K) (j : ℕ), f.IsHomogeneous j →
        ∀ i k, (b.repr (q f) i).coeff k ≠ 0 → k.degree + a i = j := by
  classical
  intro q param b hb f j hf
  let : Algebra (Binary K) (MvPolynomial (Fin m) K ⧸ I) := param.toRingHom.toAlgebra
  let c (i : Fin r) := b.repr (q f) i
  let lift (i : Fin r) (v : Binary K) := aeval w v * p i
  have hlift (i : Fin r) (v : Binary K) :
      q (lift i v) = v • b i := by
    rw [Algebra.smul_def, ← hb i]
    change q (aeval w v * p i) = aeval (fun i => q (w i)) v * q (p i)
    rw [map_mul]
    congr 1
    exact DFunLike.congr_fun
      (show (Ideal.Quotient.mkₐ K I).comp (aeval w) = aeval (fun i => q (w i)) by
        ext i
        simp [q]) v
  have hliftH (i : Fin r) (v : Binary K) (k : ℕ) (hv : v.IsHomogeneous k) :
      (lift i v).IsHomogeneous (k + a i) := by
    have h : (aeval w v).IsHomogeneous k := by simpa using hv.aeval w hw
    exact h.mul (hp i)
  let c' (i : Fin r) := if a i ≤ j then homogeneousComponent (j - a i) (c i) else 0
  have hc' (i : Fin r) :
      homogeneousComponent j (lift i (c i)) = lift i (c' i) := by
    have hlinear : ∀ (v v' : Binary K), lift i (v + v') = lift i v + lift i v' :=
      fun v v' => by simp [lift, add_mul]
    have hz : lift i 0 = 0 := by simp [lift]
    have hsum (t : Finset ℕ) :
        lift i (∑ k ∈ t, homogeneousComponent k (c i)) =
          ∑ k ∈ t, lift i (homogeneousComponent k (c i)) := by
      induction t using Finset.induction_on with
      | empty => simp [hz]
      | insert k t hk ih => simp [Finset.sum_insert hk, hlinear, ih]
    rw [← sum_homogeneousComponent (φ := c i), hsum, map_sum]
    simp only [homogeneousComponent_of_mem
      (hliftH i _ _ (homogeneousComponent_isHomogeneous _ _))]
    by_cases h : a i ≤ j
    · simp only [c', ite_eq_left h]
      have he (k : ℕ) : j = k + a i ↔ k = j - a i := by omega
      simp only [he, Finset.sum_ite_eq', Finset.mem_range]
      split_ifs with hh
      · rfl
      · rw [homogeneousComponent_eq_zero _ _ (by omega : (c i).totalDegree < j - a i), hz]
    · rw [show c' i = 0 from ite_eq_right h, hz]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right (by omega)
  have he : q (∑ i, lift i (c i)) = q f := by
    simp only [map_sum, hlift, c, b.sum_repr]
  have hmem : (∑ i, lift i (c i)) - f ∈ I :=
    Ideal.Quotient.eq.mp he
  have hm := homogeneousComponent_mem_of_mem hI hmem j
  rw [map_sub, map_sum, homogeneousComponent_eq_self hf] at hm
  simp only [hc'] at hm
  have hq : q (∑ i, lift i (c' i)) = q f := Ideal.Quotient.eq.mpr hm
  simp only [map_sum, hlift] at hq
  have hcoeff (i : Fin r) : c' i = c i := by
    have H : (∑ l, Finsupp.single l (c' l)) i = b.repr (q f) i := by
      simpa only [map_sum, map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one]
        using congrArg (fun x => b.repr x i) hq
    simpa [Finsupp.finsetSum_apply, Finsupp.single_apply, c] using H
  intro i k hk
  change (c i).coeff k ≠ 0 at hk
  rw [← hcoeff i] at hk
  by_cases h : a i ≤ j
  · simp only [c', ite_eq_left h, coeff_homogeneousComponent] at hk
    by_contra hn
    have hh : k.degree ≠ j - a i := by omega
    exact hk (ite_eq_right hh)
  · simp [c', h] at hk

/-- The pairing on the complete intersection, with the shift supplied by the
degree of the functional on the Artinian reduction. -/
theorem perfectMultiplicationPairing :
    JointGeometry.Specs.GEO02_D03_A02_Pairing.perfectMultiplicationPairingType.{u} := by
  classical
  intro K _ _ n d hn hd S R g hlen hg hreg line hsurj hline hker
  obtain ⟨w, hw, hcoords, hreg', hdim, r, b, hb⟩ :=
    GEO02_D03_A02_Parameters.linearParameters K n d hn hd g hlen hg hreg
      line hsurj hline hker
  refine ⟨w, hw, hcoords, hreg', hdim, r, b, hb, ?_⟩
  let I : Ideal S := Ideal.ofList g
  let T := S ⧸ I
  let q := Ideal.Quotient.mk I
  let param : R →ₐ[K] T := aeval (fun i => q (w i))
  let : Algebra R T := param.toRingHom.toAlgebra
  let forms : List S := g ++ [w 0, w 1]
  let J : Ideal S := Ideal.ofList forms
  let A := S ⧸ J
  have hIJ : I ≤ J := by simp [I, J, forms]
  let red : T →ₐ[K] A := Ideal.Quotient.factorₐ K hIJ
  have hred : Function.Surjective red := Ideal.Quotient.factor_surjective hIJ
  have hwr (i : Fin 2) : red (q (w i)) = 0 := by
    change Ideal.Quotient.mk J (w i) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Ideal.subset_span (by fin_cases i <;> simp [forms])
  have hR (p : R) : red (param p) = algebraMap K A (constantCoeff p) := by
    apply DFunLike.congr_fun (f := red.toRingHom.comp param.toRingHom)
      (g := (algebraMap K A).comp constantCoeff) ?_ p
    apply MvPolynomial.ringHom_ext
    · intro c
      change red (param (C c)) = algebraMap K A (constantCoeff (C c))
      rw [show param (C c) = algebraMap K T c from aeval_C _ _,
        AlgHom.commutes, constantCoeff_C]
    · intro i
      change red (param (X i)) = algebraMap K A (constantCoeff (X i))
      rw [show param (X i) = q (w i) from aeval_X _ _, hwr, constantCoeff_X, map_zero]
  have hsR (p : R) (x : T) : red (p • x) = constantCoeff p • red x := by
    rw [Algebra.smul_def p x, Algebra.smul_def (constantCoeff p) (red x), map_mul]
    exact congrArg (· * red x) (hR p)
  -- Reduction kills precisely the vectors whose coordinates have zero constant term.
  have hcR (i : Fin r) (x : T) (hx : red x = 0) : constantCoeff (b.repr x i) = 0 := by
    have hkernel : RingHom.ker red.toRingHom = Ideal.span ({q (w 0), q (w 1)} : Set T) := by
      change RingHom.ker (Ideal.Quotient.factor hIJ) = _
      rw [Ideal.Quotient.factor_ker]
      change (Ideal.ofList (g ++ [w 0, w 1])).map q = _
      rw [Ideal.ofList_append, Ideal.map_sup, show (Ideal.ofList g).map q = ⊥ from
        Ideal.map_quotient_self I, bot_sup_eq]
      simp only [Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, Ideal.map_sup,
        Ideal.map_span, Set.image_singleton, Ideal.span_insert]
      rfl
    have hx' : x ∈ RingHom.ker red.toRingHom := hx
    rw [hkernel] at hx'
    obtain ⟨y, z, hyz⟩ := Ideal.mem_span_pair.mp hx'
    have hwX (i : Fin 2) : q (w i) = param (X i) := (aeval_X (fun z => q (w z)) i).symm
    rw [hwX, hwX] at hyz
    have he : (X 0 : R) • y + (X 1 : R) • z = x := by
      change param (X 0) * y + param (X 1) * z = x
      simpa only [mul_comm y, mul_comm z] using hyz
    rw [← he, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.smul_apply, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
      constantCoeff_X, constantCoeff_X, zero_mul, zero_mul, add_zero]
  have hsum (x : T) : (∑ i, constantCoeff (b.repr x i) • red (b i)) = red x := by
    calc
      _ = red (∑ i, b.repr x i • b i) := by simp only [map_sum, hsR]
      _ = _ := congrArg red (b.sum_repr x)
  have hind {v : Fin r → K} (hv : (∑ i, v i • red (b i)) = 0) : v = 0 := by
    let x : T := ∑ i, (C (v i) : R) • b i
    have hx : red x = 0 := by simpa [x, map_sum, hsR] using hv
    funext i
    have H := hcR i x hx
    change constantCoeff (b.coord i x) = 0 at H
    simpa [x, map_sum, Module.Basis.coord_apply, b.repr_self, Finsupp.single_apply,
      smul_eq_mul, mul_ite] using H
  let : Ring.KrullDimLE 0 A := (Ring.krullDimLE_iff (n := 0)).mpr hdim.le
  let : IsArtinianRing A :=
    (Module.finite_iff_isArtinianRing K A).mp
      ((Module.finite_iff_krullDimLE_zero K A).mpr inferInstance)
  have hpos : ∀ f ∈ forms, ∃ j : ℕ, 0 < j ∧ f.IsHomogeneous j := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact ⟨d, by omega, hg _ h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact ⟨1, by decide, hw 0⟩
      · exact ⟨1, by decide, hw 1⟩
  obtain ⟨_, s, phi, hphi, hdetect⟩ :=
    GEO02_D03_A02_Socle.artinianCompleteIntersectionSocle K (Fin (n + 1)) forms hpos hreg'
  let ell : T →ₗ[R] R := b.constr R (fun i => C (phi (red (b i))))
  have hell (i : Fin r) : ell (b i) = C (phi (red (b i))) := b.constr_basis R _ i
  have hellsum (x : T) : ell x = ∑ i, b.repr x i * C (phi (red (b i))) := by
    calc
      ell x = ell (∑ i, b.repr x i • b i) := congrArg ell (b.sum_repr x).symm
      _ = _ := by simp only [map_sum, map_smul, hell, smul_eq_mul]
  have hspecialize (x : T) : constantCoeff (ell x) = phi (red x) := by
    rw [hellsum, map_sum, ← hsum x, map_sum]
    simp [map_mul, map_smul, smul_eq_mul]
  choose a p hp hb' using hb
  have hI : I.IsHomogeneous (homogeneousSubmodule (Fin (n + 1)) K) := by
    apply Ideal.homogeneous_span
    exact fun f hf => ⟨d, hg f hf⟩
  have hellzero (i : Fin r) (hi : a i ≠ s) : phi (red (b i)) = 0 := by
    rw [← hb' i]
    change phi (Ideal.Quotient.mk (Ideal.ofList forms) (p i)) = 0
    rw [← hphi (p i), homogeneousComponent_of_mem (hp i),
      ite_eq_right (Ne.symm hi), map_zero, map_zero]
  have hdegree (f : S) (j : ℕ) (hf : f.IsHomogeneous j) (k : Fin 2 →₀ ℕ)
      (hk : (ell (q f)).coeff k ≠ 0) : k.degree + s = j := by
    rw [hellsum, coeff_sum] at hk
    obtain ⟨i, _, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin r)),
        (b.repr (q f) i * C (phi (red (b i)))).coeff k ≠ 0 := by
      by_contra! hh
      exact hk (Finset.sum_eq_zero hh)
    have his : a i = s := by
      by_contra hn
      exact hi (by simp [hellzero i hn])
    have hcoeff : (b.repr (q f) i).coeff k ≠ 0 := by
      intro h
      rw [mul_comm, ← smul_eq_C_mul, coeff_smul, h, smul_zero] at hi
      exact hi rfl
    rw [← his]
    exact homogeneous_coordinates hI w hw a p hp b hb' f j hf i k hcoeff
  let B : T →ₗ[R] Module.Dual R T := (LinearMap.mul R T).compr₂ ell
  let M := LinearMap.toMatrix b b.dualBasis B
  have hM (i j : Fin r) : M i j = ell (b j * b i) := by
    simp only [M, LinearMap.toMatrix_apply, Module.Basis.dualBasis_repr, B,
      LinearMap.compr₂_apply]
    rfl
  -- The socle functional detects the principal ideal of any nonzero kernel vector.
  have hdet' : ((constantCoeff (σ := Fin 2) (R := K)).mapMatrix M).det ≠ 0 := by
    apply Matrix.separatingRight_iff_det_ne_zero.mp
    rw [Matrix.separatingRight_iff_forall_mulVec_eq_zero]
    intro v hv
    let z : A := ∑ i, v i • red (b i)
    have hphiB (i : Fin r) : phi (z * red (b i)) = 0 := by
      have h := congrFun hv i
      change (∑ j, constantCoeff (M i j) * v j) = 0 at h
      rw [show z = ∑ j, v j • red (b j) from rfl, Finset.sum_mul, map_sum]
      simp only [smul_mul_assoc, map_smul, smul_eq_mul]
      simpa only [hM, hspecialize, map_mul, mul_comm (v _)] using h
    have hz : z = 0 := by
      by_contra hz
      have hn : Ideal.span ({z} : Set A) ≠ ⊥ :=
        fun h => hz (by simpa [h] using (Ideal.subset_span (Set.mem_singleton z) :
          z ∈ Ideal.span ({z} : Set A)))
      obtain ⟨y, hy, hpy⟩ := hdetect _ hn
      obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.mp hy
      obtain ⟨x, rfl⟩ := hred x
      apply hpy
      rw [mul_comm, ← hsum x, Finset.mul_sum, map_sum]
      simp [mul_smul_comm, hphiB]
    exact hind hz
  have hdet : constantCoeff M.det ≠ 0 := by
    rwa [RingHom.map_det]
  have hunit : IsUnit M.det :=
    pairingDet_isUnit M a s (fun i j k hk => by
      rw [hM, ← hb' j, ← hb' i, ← map_mul] at hk
      simpa [add_comm] using hdegree (p j * p i) (a j + a i) ((hp j).mul (hp i)) k hk)
      hdet
  let F : T →ₗ[R] T := b.toDualEquiv.symm.toLinearMap.comp B
  have hMF : LinearMap.toMatrix b b F = M := by
    apply Matrix.ext
    intro i j
    simp only [M, LinearMap.toMatrix_apply, F, LinearMap.comp_apply, LinearEquiv.coe_coe]
    rfl
  let P := (M.toLinearEquiv b hunit).trans b.toDualEquiv
  refine ⟨s, ell, P, ?_, hdegree⟩
  intro x y
  have hFx : Matrix.toLin b b M x = F x := by rw [← hMF, Matrix.toLin_toMatrix]
  change b.toDualEquiv (Matrix.toLin b b M x) y = _
  rw [hFx]
  change b.toDualEquiv (b.toDualEquiv.symm (B x)) y = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

end

end JointGeometry.GEO02_D03_A02_Pairing
