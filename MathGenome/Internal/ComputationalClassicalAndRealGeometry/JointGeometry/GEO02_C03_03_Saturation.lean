import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BlockBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_03_Saturation
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

namespace JointGeometry.Saturation

open VariableBlocks

/-- Extend the ideal and impose the relation that the new variable inverts `t`. -/
noncomputable def adjoinInverseIdeal : Specs.Saturation.adjoinInverseIdealType :=
  Specs.Saturation.adjoinInverseIdealValue

/-- A retained polynomial belongs to the contraction exactly when a power of `t`
takes it into the original ideal. -/
theorem memContractionIff {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (t a : MvPolynomial (Fin n) K) :
    a ∈ contraction (adjoinInverseIdeal I t) ↔ ∃ e : ℕ, t ^ e * a ∈ I := by
  let P := MvPolynomial (Fin n) K
  let Q := MvPolynomial (Fin (n + 1)) K
  let ι : P →+* Q := (inclusion K n 1).toRingHom
  let u : Q := MvPolynomial.X (Fin.last n)
  let J : Ideal Q := adjoinInverseIdeal I t
  have hJ : J = Ideal.map ι I ⊔ Ideal.span {u * ι t - 1} := rfl
  change ι a ∈ J ↔ _
  constructor
  · intro ha
    -- Reduce coefficients modulo I, then impose the inverse relation over P/I.
    let q : P →+* P ⧸ I := Ideal.Quotient.mk I
    let g : Polynomial (P ⧸ I) := Polynomial.C (q t) * Polynomial.X - 1
    let F : Q →+* AdjoinRoot g :=
      (AdjoinRoot.mk g).comp ((Polynomial.mapRingHom q).comp
        (lastVariable K n).toRingEquiv.toRingHom)
    have hF (b : P) : F (ι b) = algebraMap (P ⧸ I) (AdjoinRoot g) (q b) := by
      change AdjoinRoot.mk g (Polynomial.map q (lastVariable K n (inclusion K n 1 b))) = _
      rw [lastVariableInclusion, Polynomial.map_C, AdjoinRoot.algebraMap_eq]
      rfl
    have hrelation : F (u * ι t - 1) = 0 := by
      change AdjoinRoot.mk g (Polynomial.map q
        (lastVariable K n (u * inclusion K n 1 t - 1))) = 0
      rw [map_sub, map_mul, map_one, show lastVariable K n u = Polynomial.X from
        lastVariable_X_last K n, lastVariableInclusion]
      rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_one,
        Polynomial.map_X, Polynomial.map_C, mul_comm (Polynomial.X : Polynomial (P ⧸ I))
          (Polynomial.C (q t))]
      exact AdjoinRoot.mk_self (f := g)
    have hker : J ≤ RingHom.ker F := by
      rw [hJ]
      refine sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.span_le.mpr ?_)
      · intro b hb
        change F (ι b) = 0
        rw [hF, show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
      · intro b hb
        obtain rfl := Set.mem_singleton_iff.mp hb
        exact hrelation
    have hz : algebraMap (P ⧸ I) (AdjoinRoot g) (q a) = 0 :=
      (hF a).symm.trans (hker ha)
    let : IsLocalization.Away (q t) (AdjoinRoot g) := IsLocalization.adjoin_inv (q t)
    obtain ⟨⟨_, ⟨e, he⟩⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (q t)) (AdjoinRoot g) (q a)).mp hz
    refine ⟨e, Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
    simpa only [← he, map_mul, map_pow] using hm
  · rintro ⟨e, he⟩
    -- In the quotient by J the image of u cancels the power of t.
    let q : Q →+* Q ⧸ J := Ideal.Quotient.mk J
    have hu : q u * q (ι t) = 1 := by
      have hz : q (u * ι t - 1) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        rw [hJ]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _))
      simpa only [map_sub, map_mul, map_one, sub_eq_zero] using hz
    have hz : q (ι t) ^ e * q (ι a) = 0 := by
      have hb : ι (t ^ e * a) ∈ J := by
        rw [hJ]
        exact Ideal.mem_sup_left (Ideal.mem_map_of_mem ι he)
      have hzero : q (ι (t ^ e * a)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
      simpa only [map_mul, map_pow] using hzero
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    calc
      q (ι a) = (q u * q (ι t)) ^ e * q (ι a) := by rw [hu, one_pow, one_mul]
      _ = q u ^ e * (q (ι t) ^ e * q (ι a)) := by rw [mul_pow, mul_assoc]
      _ = 0 := by rw [hz, mul_zero]

/-- Radical membership is equivalent to the extended ideal containing `1`. -/
theorem memRadicalIff {K : Type*} [Field K] {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) K)) (h : MvPolynomial (Fin n) K) :
    h ∈ I.radical ↔ 1 ∈ adjoinInverseIdeal I h := by
  have H := (memContractionIff I h 1).symm
  change (∃ e : ℕ, h ^ e * 1 ∈ I) ↔
    inclusion K n 1 1 ∈ adjoinInverseIdeal I h at H
  simpa only [mul_one, map_one, Ideal.mem_radical_iff] using H

end JointGeometry.Saturation
