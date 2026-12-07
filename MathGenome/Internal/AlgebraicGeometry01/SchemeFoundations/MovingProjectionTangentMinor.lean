import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.MovingProjectionTangentMinor
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Localization.Algebra
import Mathlib.Tactic.Ring

namespace SchemeFoundations.MovingProjectionTangentMinor

universe u v

open IsLocalRing

attribute [local instance] RingHom.ker_isPrime

noncomputable section

private def rowValuePolynomial {k : Type u} [Field k] {n q : ℕ} (v : Fin q → k)
    (r : Fin (n + 1)) : MvPolynomial (Fin (n + 1) × Fin q) k :=
  ∑ l, MvPolynomial.C (v l) * MvPolynomial.X (r, l)

private theorem eval_rowValuePolynomial {k : Type u} [Field k] {n q : ℕ} (v : Fin q → k)
    (M : Fin (n + 1) → Fin q → k) (r : Fin (n + 1)) :
    MvPolynomial.eval (fun ab => M ab.1 ab.2) (rowValuePolynomial v r) = ∑ l, M r l * v l := by
  simp [rowValuePolynomial, mul_comm]

/-- Choose a nonvanishing homogeneous denominator and a basis of the
cotangent space from the numerators of the projected coordinate deviations. -/
theorem exists_tangent_minor_polynomial {k : Type u} {W : Type v} [Field k] [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {n q : ℕ} (hW : Module.finrank k W = n)
    (j : Fin q) (v : Fin q → k) (dv : Fin q → W)
    (hv : v j = 1) (hdv : dv j = 0)
    (hspan : Submodule.span k (Set.range dv) = ⊤) :
    ∃ p : MvPolynomial (Fin (n + 1) × Fin q) k, p ≠ 0 ∧
      ∀ M : Fin (n + 1) → Fin q → k, MvPolynomial.eval (fun ab => M ab.1 ab.2) p ≠ 0 →
        let r (i : Fin (n + 1)) := ∑ l, M i l * v l
        let s (i : Fin (n + 1)) := ∑ l, M i l • dv l
        r 0 ≠ 0 ∧ Submodule.span k (Set.range fun i : Fin n =>
          r 0 • s i.succ - r i.succ • s 0) = ⊤ := by
  classical
  let b : Module.Basis (Fin n) k W := (Module.finBasis k W).reindex (finCongr hW)
  let dp (i : Fin (n + 1)) (r : Fin n) : MvPolynomial (Fin (n + 1) × Fin q) k :=
    ∑ l, MvPolynomial.C (b.repr (dv l) r) * MvPolynomial.X (i, l)
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin (n + 1) × Fin q) k) :=
    Matrix.of fun i r => rowValuePolynomial v 0 * dp i.succ r - rowValuePolynomial v i.succ * dp 0 r
  let p := rowValuePolynomial v 0 * A.det
  have hformula (M : Fin (n + 1) → Fin q → k) :
      let r (i : Fin (n + 1)) := ∑ l, M i l * v l
      let s (i : Fin (n + 1)) := ∑ l, M i l • dv l
      MvPolynomial.eval (fun ab => M ab.1 ab.2) p =
        r 0 * (Matrix.of fun i l => b.repr (r 0 • s i.succ - r i.succ • s 0) l).det := by
    dsimp only
    rw [show p = rowValuePolynomial v 0 * A.det from rfl, map_mul, eval_rowValuePolynomial, RingHom.map_det]
    congr 2
    ext i l
    simp [A, dp, eval_rowValuePolynomial, mul_comm]
  have hex : ∀ i : Fin n, ∃ co : Fin q → k, (∑ j, co j • dv j) = b i := by
    have hr : LinearMap.range (Fintype.linearCombination k dv) = ⊤ := by
      rw [Fintype.range_linearCombination, hspan]
    exact fun i => LinearMap.range_eq_top.mp hr (b i)
  choose co hco using hex
  -- The distinguished coordinate gives denominator 1 and zero deviation.
  have hp : p ≠ 0 := by
    let M : Fin (n + 1) → Fin q → k := Fin.cases (fun l => if l = j then 1 else 0) co
    have hr : (∑ l : Fin q, M 0 l * v l) = 1 := by simp [M, hv]
    have hs : (∑ l : Fin q, M 0 l • dv l) = 0 := by simp [M, hdv]
    have hsi (i : Fin n) : (∑ l : Fin q, M i.succ l • dv l) = b i := hco i
    have hA : (Matrix.of fun (i r : Fin n) => b.repr (b i) r) = 1 := by
      ext i r
      simp [Matrix.one_apply, Finsupp.single_apply]
    have he := hformula M
    dsimp only at he
    simp only [hr, hsi, hs, one_smul, smul_zero, sub_zero, hA, Matrix.det_one, mul_one] at he
    exact fun hz => one_ne_zero (he.symm.trans ((congrArg (MvPolynomial.eval _) hz).trans (map_zero _)))
  refine ⟨p, hp, fun M hM => ?_⟩
  dsimp only
  rw [hformula, mul_ne_zero_iff] at hM
  refine ⟨hM.1, ?_⟩
  have hli := Matrix.linearIndependent_rows_of_det_ne_zero hM.2
  let w : Fin n → W := fun i =>
    (∑ l : Fin q, M 0 l * v l) • (∑ l : Fin q, M i.succ l • dv l) -
      (∑ l : Fin q, M i.succ l * v l) • (∑ l : Fin q, M 0 l • dv l)
  have hlw : LinearIndependent k w := by
    apply (b.equivFun.toLinearMap.linearIndependent_iff b.equivFun.ker).mp
    exact hli
  exact hlw.span_eq_top_of_card_eq_finrank' (by simpa using hW.symm)

/-- At an affine rational point, the coordinate deviations generate the
point ideal whenever the coordinates generate the algebra. -/
theorem ker_eq_span_coordinate_deviations {k : Type u} {R : Type v} [Field k] [CommRing R]
    [Algebra k R] {q : ℕ} (v : Fin q → R) (hv : Algebra.adjoin k (Set.range v) = ⊤)
    (f : R →ₐ[k] k) :
    RingHom.ker f.toRingHom = Ideal.span (Set.range fun j => v j - algebraMap k R (f (v j))) := by
  let I := Ideal.span (Set.range fun j => v j - algebraMap k R (f (v j)))
  have hf (b : R) : b - algebraMap k R (f b) ∈ I := by
    have hb : b ∈ Algebra.adjoin k (Set.range v) := by rw [hv]; exact Algebra.mem_top
    induction hb using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Ideal.subset_span ⟨j, rfl⟩
    | algebraMap c =>
      rw [f.commutes]
      change algebraMap k R c - algebraMap k R c ∈ I
      simpa only [sub_self] using I.zero_mem
    | add x y hx hy h₁ h₂ =>
      rw [map_add, map_add]
      convert I.add_mem h₁ h₂ using 1; ring
    | mul x y hx hy h₁ h₂ =>
      rw [map_mul, map_mul]
      convert I.add_mem (I.mul_mem_left y h₁)
        (I.mul_mem_left (algebraMap k R (f x)) h₂) using 1; ring
  apply le_antisymm
  · intro b hb
    change f b = 0 at hb
    have hh := hf b
    rw [hb, map_zero, sub_zero] at hh
    exact hh
  · apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    change f (v j - algebraMap k R (f (v j))) = 0
    rw [map_sub, f.commutes]
    simp


private theorem cotangent_finrank_over_base {k : Type u} {R : Type v} [Field k] [CommRing R]
    [IsRegularLocalRing R] [Algebra k R] (n : ℕ) (hd : ringKrullDim R = (n : WithBot ℕ∞))
    (h : Function.Bijective (algebraMap k (ResidueField R))) :
    Module.finrank k (CotangentSpace R) = n := by
  have : IsScalarTower k (ResidueField R) (CotangentSpace R) :=
    IsScalarTower.to₁₃₄ k R (ResidueField R) (CotangentSpace R)
  have : Module.Finite k (ResidueField R) := Module.Finite.of_surjective (Algebra.linearMap _ _) h.2
  rw [← Module.finrank_mul_finrank k (ResidueField R), Module.finrank_of_bijective_algebraMap h, one_mul]
  have hm := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  rw [hd, IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace] at hm
  exact_mod_cast hm

private theorem cotangent_generators_over_base {k : Type u} {R : Type v} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    (h : Function.Surjective (algebraMap k (ResidueField R))) {q : ℕ}
    (v : Fin q → maximalIdeal R) :
    Submodule.span k (Set.range fun l => (maximalIdeal R).toCotangent (v l)) = ⊤ ↔
      Submodule.span R (Set.range v) = ⊤ := by
  have : IsScalarTower k (ResidueField R) (CotangentSpace R) :=
    IsScalarTower.to₁₃₄ k R (ResidueField R) (CotangentSpace R)
  rw [← Submodule.restrictScalars_span k (ResidueField R) h, Submodule.restrictScalars_eq_top_iff,
    Set.range_comp', CotangentSpace.span_image_eq_top_iff]

private theorem span_maximalIdeal_of_cotangent {k : Type u} {R : Type v} [Field k] [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] [Algebra k R]
    (h : Function.Surjective (algebraMap k (ResidueField R))) {q : ℕ}
    (v : Fin q → maximalIdeal R)
    (hs : Submodule.span k (Set.range fun l => (maximalIdeal R).toCotangent (v l)) = ⊤) :
    Ideal.span (Set.range fun l => (v l : R)) = maximalIdeal R := by
  have hsp := (cotangent_generators_over_base h v).mp hs
  have hu := congrArg (Submodule.map (maximalIdeal R).subtype) hsp
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp'] at hu
  exact hu

/-- The ground field maps bijectively to the residue field at a rational point. -/
theorem bijective_algebraMap_residueField_of_evaluation {k : Type u} {B : Type v}
    [Field k] [CommRing B] [Algebra k B] (f : B →ₐ[k] k) :
    Function.Bijective (algebraMap k (RingHom.ker f.toRingHom).ResidueField) := by
  let Q := RingHom.ker f.toRingHom
  have : Q.IsMaximal := RingHom.ker_isMaximal_of_surjective f.toRingHom
    (fun c => ⟨algebraMap k B c, by simp⟩)
  refine ⟨(algebraMap k Q.ResidueField).injective, ?_⟩
  intro x
  obtain ⟨b, rfl⟩ := Q.algebraMap_residueField_surjective x
  use f b
  rw [IsScalarTower.algebraMap_apply k B, ← sub_eq_zero, ← map_sub,
    Ideal.algebraMap_residueField_eq_zero]
  change f (algebraMap k B (f b) - b) = 0
  rw [map_sub, f.commutes]
  simp

/-- Away from the zero set of one nonzero matrix polynomial, the projected
coordinate numerators generate the maximal ideal at the rational sample. -/
theorem exists_tangent_avoidance_polynomial {k : Type u} {B : Type v}
    [Field k] [CommRing B] [Algebra k B] (f : B →ₐ[k] k) {n q : ℕ}
    (a : Fin q → B) (ha : Algebra.adjoin k (Set.range a) = ⊤) (j : Fin q) (hj : a j = 1)
    [IsRegularLocalRing (Localization.AtPrime (RingHom.ker f.toRingHom))]
    (hd : ringKrullDim (Localization.AtPrime (RingHom.ker f.toRingHom)) = (n : WithBot ℕ∞)) :
    let R := Localization.AtPrime (RingHom.ker f.toRingHom)
    ∃ p : MvPolynomial (Fin (n + 1) × Fin q) k, p ≠ 0 ∧
      ∀ M : Fin (n + 1) → Fin q → k, MvPolynomial.eval (fun ij => M ij.1 ij.2) p ≠ 0 →
        let G (r : Fin (n + 1)) := ∑ l, M r l • a l
        let value (r : Fin (n + 1)) := f (G r)
        value 0 ≠ 0 ∧
          Ideal.span (Set.range fun r : Fin n => algebraMap B R
            (algebraMap k B (value 0) * G r.succ - algebraMap k B (value r.succ) * G 0)) =
            maximalIdeal R := by
  classical
  let Q := RingHom.ker f.toRingHom
  let R := Localization.AtPrime Q
  have : IsRegularLocalRing R := inferInstanceAs
    (IsRegularLocalRing (Localization.AtPrime (RingHom.ker f.toRingHom)))
  have hres : Function.Bijective (algebraMap k (ResidueField R)) :=
    bijective_algebraMap_residueField_of_evaluation f
  have : IsScalarTower k (ResidueField R) (CotangentSpace R) :=
    IsScalarTower.to₁₃₄ k R (ResidueField R) (CotangentSpace R)
  have : FiniteDimensional k (ResidueField R) :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hres.2
  have : FiniteDimensional k (CotangentSpace R) :=
    FiniteDimensional.trans k (ResidueField R) (CotangentSpace R)
  -- Localize the generators of the evaluation kernel before taking cotangent classes.
  let deviation (l : Fin q) := a l - algebraMap k B (f (a l))
  have hker : Q = Ideal.span (Set.range deviation) :=
    ker_eq_span_coordinate_deviations a ha f
  have hmax : Q.map (algebraMap B R) = maximalIdeal R :=
    Localization.AtPrime.map_eq_maximalIdeal
  let d (l : Fin q) : maximalIdeal R :=
    ⟨algebraMap B R (deviation l), hmax ▸
      Ideal.mem_map_of_mem (algebraMap B R) (hker.symm ▸ Ideal.subset_span ⟨l, rfl⟩)⟩
  have hspan : Submodule.span R (Set.range d) = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp']
    change Ideal.span (Set.range ((algebraMap B R) ∘ deviation)) = maximalIdeal R
    rw [Set.range_comp, ← Ideal.map_span, ← hker, hmax]
  let cotangent := ((maximalIdeal R).toCotangent).restrictScalars k
  have hdj : d j = 0 := by
    apply Subtype.ext
    change algebraMap B R (deviation j) = 0
    simp [deviation, hj]
  have hcotj : (cotangent ∘ d) j = 0 := by
    change cotangent (d j) = 0
    rw [hdj, map_zero]
  obtain ⟨p, hp, hminor⟩ := exists_tangent_minor_polynomial
    (cotangent_finrank_over_base n hd hres) j (f ∘ a) (cotangent ∘ d)
    (by simp [hj]) hcotj
    ((cotangent_generators_over_base hres.2 d).mpr hspan)
  refine ⟨p, hp, fun M hM => ?_⟩
  let G (i : Fin (n + 1)) := ∑ l, M i l • a l
  let value (i : Fin (n + 1)) := f (G i)
  have hvalue (i : Fin (n + 1)) : (∑ l, M i l * (f ∘ a) l) = value i := by
    simp [value, G, Algebra.smul_def]
  let D (i : Fin (n + 1)) := ∑ l, M i l • d l
  let w (r : Fin n) := value 0 • D r.succ - value r.succ • D 0
  have hcot (i : Fin (n + 1)) : (∑ l, M i l • (cotangent ∘ d) l) = cotangent (D i) := by
    simp [D]
  have hM' := hminor M hM
  dsimp only at hM'
  simp only [hvalue, hcot, ← map_smul, ← map_sub] at hM'
  refine ⟨hM'.1, ?_⟩
  -- Lift cotangent spanning to maximal-ideal generation by Nakayama.
  have hw : Ideal.span (Set.range fun r : Fin n => (w r : R)) = maximalIdeal R :=
    span_maximalIdeal_of_cotangent hres.2 w hM'.2
  let loc := IsScalarTower.toAlgHom k B R
  let incl := (maximalIdeal R).subtype.restrictScalars k
  have hD (i : Fin (n + 1)) : incl (D i) = loc (G i - algebraMap k B (value i)) := by
    simp only [D, map_sum, map_smul]
    change (∑ l, M i l • loc (deviation l)) = _
    simp only [← map_smul, ← map_sum]
    congr 1
    simp only [deviation, G, value, Algebra.smul_def, mul_sub, Finset.sum_sub_distrib,
      map_sum, map_mul, f.commutes, Algebra.algebraMap_self_apply]
  have hnum (r : Fin n) : (w r : R) =
      algebraMap B R
        (algebraMap k B (value 0) * G r.succ - algebraMap k B (value r.succ) * G 0) := by
    change incl (w r) = loc _
    simp only [w, map_sub, map_smul, hD, Algebra.smul_def, map_mul, AlgHom.commutes]
    ring
  simpa only [hnum] using hw

end

end SchemeFoundations.MovingProjectionTangentMinor
