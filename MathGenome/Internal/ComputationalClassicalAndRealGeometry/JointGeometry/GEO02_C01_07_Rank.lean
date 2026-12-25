import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_SubresultantDefs
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C01_07_Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

namespace JointGeometry.Subresultant

open Polynomial Matrix
open scoped Classical

private theorem natDegree_lt_of_mem_degreeLT {K : Type*} [Field K]
    {k : ℕ} (hk : 0 < k) (a : degreeLT K k) : a.val.natDegree < k := by
  by_cases ha : a.val = 0
  · simpa only [ha, natDegree_zero] using hk
  · exact (natDegree_lt_iff_degree_lt ha).2 (mem_degreeLT.1 a.property)

private theorem truncatedCombination_injective_at_gcd_degree
    {K : Type*} [Field K] (f g : K[X]) (hg : g ≠ 0)
    {m n d : ℕ} (hfdeg : f.natDegree = m) (hgdeg : g.natDegree = n)
    (hm : n ≤ m) (hd : d < n)
    (hgcd : (EuclideanDomain.gcd f g).natDegree = d) :
    Function.Injective (truncatedCombination f g hm hd) := by
  let _ : GCDMonoid K[X] := EuclideanDomain.gcdMonoid _
  let h := GCDMonoid.gcd f g
  let p := f / h
  let q := g / h
  have hdeg : h.natDegree = d := hgcd
  have hh : h ≠ 0 := gcd_ne_zero_of_right hg
  have hf' : h * p = f := EuclideanDomain.mul_div_cancel' hh (gcd_dvd_left f g)
  have hg' : h * q = g := EuclideanDomain.mul_div_cancel' hh (gcd_dvd_right f g)
  have hq : q ≠ 0 := right_div_gcd_ne_zero hg
  have hqdeg : q.natDegree = n - d := by
    have heq := congrArg natDegree hg'
    rw [natDegree_mul hh hq, hdeg, hgdeg] at heq
    omega
  have hcop : IsCoprime p q := isCoprime_div_gcd_div_gcd hg
  apply (injective_iff_map_eq_zero (truncatedCombination f g hm hd)).2
  intro ab hzero
  let a := ab.1.val
  let b := ab.2.val
  have ha : a.natDegree < n - d := natDegree_lt_of_mem_degreeLT (by omega) ab.1
  have hb : b.natDegree < m - d := natDegree_lt_of_mem_degreeLT (by omega) ab.2
  let s := a * f + b * g
  have hsdeg : s.natDegree < columnCount m n d := by
    have haf : (a * f).natDegree ≤ a.natDegree + m := by
      simpa only [hfdeg] using (natDegree_mul_le (p := a) (q := f))
    have hbg : (b * g).natDegree ≤ b.natDegree + n := by
      simpa only [hgdeg] using (natDegree_mul_le (p := b) (q := g))
    change (a * f + b * g).natDegree < _
    refine (natDegree_add_le _ _).trans_lt (max_lt_iff.mpr ⟨?_, ?_⟩) <;>
      dsimp [SubresultantSpec.columnCount] <;> omega
  have hfactor : s = h * (a * p + b * q) := by
    change a * f + b * g = _
    rw [← hf', ← hg']
    ring
  have hs : s = 0 := by
    by_contra hs
    have hlow : d ≤ s.natDegree :=
      hdeg ▸ natDegree_le_of_dvd ⟨_, hfactor⟩ hs
    let c : Fin (rowCount m n d) :=
      ⟨columnCount m n d - 1 - s.natDegree, by
        dsimp [SubresultantSpec.columnCount, SubresultantSpec.rowCount] at *
        omega⟩
    have hc : columnCount m n d - 1 - c.val = s.natDegree := by
      dsimp [c]
      omega
    have hz := congrFun hzero c
    rw [truncatedCombination_apply, hc] at hz
    exact (leadingCoeff_ne_zero.mpr hs) hz
  have hrel : a * p + b * q = 0 := by
    have hprod : h * (a * p + b * q) = 0 := hfactor.symm.trans hs
    exact (mul_eq_zero.mp hprod).resolve_left hh
  have hqa : q ∣ a := hcop.symm.dvd_of_dvd_mul_right (by
    rw [eq_neg_of_add_eq_zero_left hrel]
    exact dvd_neg.mpr (dvd_mul_left q b))
  have ha0 : a = 0 := by
    by_contra ha0
    have hle := natDegree_le_of_dvd hqa ha0
    omega
  have hb0 : b = 0 := by
    rw [ha0, zero_mul, zero_add] at hrel
    exact (mul_eq_zero.mp hrel).resolve_right hq
  exact Prod.ext (Subtype.ext ha0) (Subtype.ext hb0)

private theorem minorMatrix_map {R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (f g : R[X]) {m n d : ℕ}
    (hm : n ≤ m) (hd : d < n) (i : Fin (d + 1)) :
    (minorMatrix f g hm hd i).map φ = minorMatrix (f.map φ) (g.map φ) hm hd i := by
  ext r c
  induction r using Fin.addCases <;>
    simp [SubresultantSpec.minorMatrix, SubresultantSpec.coefficientMatrix,
      SubresultantSpec.rowPolynomial, ← coeff_map, Polynomial.map_mul, Polynomial.map_pow]

/-- The principal subresultant coefficient at the degree of the monic gcd is
nonzero whenever that degree is below the degree of the second polynomial. -/
theorem minorDet_gcdDegree_ne_zero
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (f g : R[X]) (_hf : f ≠ 0) (hg : g ≠ 0)
    (hm : g.natDegree ≤ f.natDegree) {d : ℕ}
    (hgcd : (normalize (EuclideanDomain.gcd (f.map (algebraMap R K))
      (g.map (algebraMap R K)))).natDegree = d) (hd : d < g.natDegree) :
    minorDet f g hm hd (Fin.last d) ≠ 0 := by
  let φ := algebraMap R K
  let F := f.map φ
  let G := g.map φ
  have hφ : Function.Injective φ := IsFractionRing.injective R K
  have hF : F.natDegree = f.natDegree := natDegree_map_eq_of_injective hφ f
  have hG : G.natDegree = g.natDegree := natDegree_map_eq_of_injective hφ g
  have hG0 : G ≠ 0 := by
    intro h
    apply hg
    exact (Polynomial.map_injective φ hφ) (h.trans (Polynomial.map_zero φ).symm)
  have hdeg : (EuclideanDomain.gcd F G).natDegree = d := by
    simpa only [natDegree_normalize] using hgcd
  have hinj := truncatedCombination_injective_at_gcd_degree F G hG0 hF hG hm hd hdeg
  intro hz
  have hzK : minorDet F G hm hd (Fin.last d) = 0 := by
    change (minorMatrix F G hm hd (Fin.last d)).det = 0
    rw [← minorMatrix_map φ f g]
    change (φ.mapMatrix (minorMatrix f g hm hd (Fin.last d))).det = 0
    rw [← φ.map_det]
    exact (congrArg φ hz).trans (map_zero φ)
  let b₁ := degreeLT.basisProd K (g.natDegree - d) (f.natDegree - d)
  let b₂ := Pi.basisFun K (Fin (rowCount f.natDegree g.natDegree d))
  let T := truncatedCombination F G hm hd
  have hdet : (T.toMatrix b₁ b₂).det = 0 := by
    change ((truncatedCombination F G hm hd).toMatrix _ _).det = 0
    rw [toMatrix_truncatedCombination, det_transpose]
    exact hzK
  obtain ⟨v, hv, hTv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x := b₁.equivFun.symm v
  have hx : b₁.equivFun x = v := b₁.equivFun.apply_symm_apply v
  have hTx := T.toMatrix_mulVec_repr b₁ b₂ x
  change _ *ᵥ b₁.equivFun x = b₂.equivFun (T x) at hTx
  rw [hx, hTv] at hTx
  have hker : T x = 0 := b₂.equivFun.injective (by simpa using hTx.symm)
  have hx0 : x = 0 := hinj (hker.trans T.map_zero.symm)
  exact hv (by simpa [hx0] using hx.symm)

end JointGeometry.Subresultant
