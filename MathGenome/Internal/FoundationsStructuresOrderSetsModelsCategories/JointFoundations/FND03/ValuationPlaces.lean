import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuationPlaces
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.AlgebraicValues
import Mathlib.FieldTheory.Minpoly.IsConjRoot
import Mathlib.RingTheory.Ideal.GoingUp

namespace JointFoundations.FND03.Valued
open Polynomial
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K} {B : ValuationSubring L}

theorem integral_iff_conjugates (h : IsValuedEmbedding A B (algebraMap K L)) (x : L) :
    x ∈ integralClosure A L ↔ ∀ σ : L ≃ₐ[K] L, σ x ∈ B := by
  constructor
  · intro hx σ
    obtain ⟨q, hm, he⟩ := IsIntegral.map σ (show IsIntegral A x from hx)
    apply monic_root_mem B (q.map (integralMap h)) _ (hm.map _)
    rw [eval₂_map]
    exact he
  intro hx
  have hi := Algebra.IsIntegral.isIntegral (R := K) x
  have hl : (minpoly K x).map (algebraMap K L) ∈ lifts B.subtype := by
    apply (Normal.splits (inferInstance : Normal K L) x).mem_lift_of_roots_mem_range
      ((minpoly.monic hi).map _)
    intro a ha
    obtain ⟨σ, rfl⟩ := (isConjRoot_iff_mem_minpoly_aroots hi).mpr
      (show a ∈ (minpoly K x).aroots L from ha) |>.exists_algEquiv
    exact ⟨⟨_, hx σ.symm⟩, σ.symm_apply_apply a⟩
  have hk : minpoly K x ∈ lifts A.subtype := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨a, ha⟩ := (lifts_iff_coeff_lifts _).mp hl i
    rw [coeff_map] at ha
    exact ⟨⟨_, (h.mem_iff _).mpr (ha ▸ a.property : algebraMap K L _ ∈ B)⟩, rfl⟩
  obtain ⟨q, hq, _, hm⟩ := lifts_and_degree_eq_and_monic hk (minpoly.monic hi)
  refine ⟨q, hm, ?_⟩
  change q.eval₂ ((algebraMap K L).comp A.subtype) x = 0
  rw [← eval₂_map, hq, ← aeval_def, minpoly.aeval]

omit [FiniteDimensional K L] in
private theorem small_factor (h : IsValuedEmbedding A B (algebraMap K L)) (z : L) :
    ∃ q : A[X], q.Monic ∧ (B.valuation z = 1 →
      B.valuation (aeval z q) < 1) := by
  by_cases hz : B.valuation z = 1
  · let a : B := ⟨z, (B.valuation_le_one_iff _).mp hz.le⟩
    let := (residueMap h).toAlgebra
    let := residue_algebraic h
    let b := IsLocalRing.residue B a
    let p := minpoly (Residue A) b
    have hl : p ∈ lifts (IsLocalRing.residue A) :=
      (lifts_iff_coeff_lifts p).mpr fun _ => IsLocalRing.residue_surjective _
    obtain ⟨q, hq, _, hm⟩ := lifts_and_degree_eq_and_monic hl
      (minpoly.monic (Algebra.IsIntegral.isIntegral (R := Residue A) b))
    refine ⟨q, hm, fun _ => ?_⟩
    let t := q.eval₂ (integralMap h) a
    have ht : (t : L) = aeval z q := by
      change B.subtype _ = _
      rw [hom_eval₂]
      rfl
    rw [← ht, ← B.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff]
    have comm : (residueMap h).comp (IsLocalRing.residue A) =
        (IsLocalRing.residue B).comp (integralMap h) :=
      RingHom.ext fun c => IsLocalRing.ResidueField.map_residue (integralMap h) c
    dsimp only [t]
    rw [hom_eval₂, ← comm, ← eval₂_map, hq]
    exact minpoly.aeval (Residue A) b
  exact ⟨1, monic_one, fun e => (hz e).elim⟩

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem eval_mem (h : IsValuedEmbedding A B (algebraMap K L))
    (q : A[X]) {z : L} (hz : z ∈ B) : aeval z q ∈ B := by
  let t := q.eval₂ (integralMap h) (⟨z,hz⟩ : B)
  have ht : (t : L) = aeval z q := by
    change B.subtype (q.eval₂ _ _) = _
    rw [hom_eval₂]
    rfl
  exact ht ▸ t.property

omit [FiniteDimensional K L] [IsGalois K L] in
private theorem large_eval (h : IsValuedEmbedding A B (algebraMap K L))
    {q : A[X]} (hm : q.Monic) {z : L} (hz : z ∉ B) :
    1 ≤ B.valuation (aeval z q) := by
  by_contra! hs
  let a : B := ⟨_, (B.valuation_le_one_iff _).mp hs.le⟩
  let r := q.map (integralMap h)
  have hr : r.Monic := hm.map _
  have he : r.eval₂ B.subtype z = aeval z q := by
    unfold r
    rw [eval₂_map]
    rfl
  by_cases hd : r.degree ≤ 0
  · rw [← he, hr.degree_le_zero_iff_eq_one.mp hd, eval₂_one, map_one] at hs
    exact lt_irrefl _ hs
  apply hz
  apply monic_root_mem B (r - C a) z (hr.sub_of_left (degree_C_le.trans_lt (lt_of_not_ge hd)))
  rw [eval₂_sub, eval₂_C, he]
  exact sub_self _

private theorem denominator (h : IsValuedEmbedding A B (algebraMap K L))
    (x : L) (hx : x ∈ B) :
    ∃ y : L, y ∈ integralClosure A L ∧ B.valuation y = 1 ∧ x*y ∈ integralClosure A L := by
  classical
  choose q hm hs using fun σ : L ≃ₐ[K] L => small_factor h (σ x)
  let Q := ∏ σ, q σ
  have hQ : Q.Monic := monic_prod_of_monic _ _ fun i _ => hm i
  let P := fun z : L => 1 + z * aeval z Q
  have unit : ∀ σ : L ≃ₐ[K] L, σ x ∈ B → B.valuation (P (σ x)) = 1 := by
    intro σ hz
    apply B.valuation.map_one_add_of_lt
    rw [map_mul]
    rcases ((B.valuation_le_one_iff _).mpr hz).lt_or_eq with hl|he
    · exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
        ((B.valuation_le_one_iff _).mpr (eval_mem h Q hz))) hl
    rw [he, one_mul]
    obtain ⟨r, hr⟩ := Finset.dvd_prod_of_mem q (Finset.mem_univ σ)
    change Q = q σ * r at hr
    rw [hr, map_mul, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le
      ((B.valuation_le_one_iff _).mpr (eval_mem h r hz))) (hs σ he)
  have bound (σ : L ≃ₐ[K] L) :
      1 ≤ B.valuation (P (σ x)) ∧ B.valuation (σ x) ≤ B.valuation (P (σ x)) := by
    by_cases hz : σ x ∈ B
    · rw [unit σ hz]
      exact ⟨le_rfl, (B.valuation_le_one_iff _).mpr hz⟩
    have hl : 1 < B.valuation (σ x) := lt_of_not_ge (mt (B.valuation_le_one_iff _).mp hz)
    have he : B.valuation (σ x) ≤ B.valuation (σ x * aeval (σ x) Q) := by
      rw [map_mul]
      exact le_mul_of_one_le_right zero_le (large_eval h hQ hz)
    have ht := hl.trans_le he
    unfold P
    rw [B.valuation.map_add_eq_of_lt_right (by rw [map_one]; exact ht)]
    exact ⟨ht.le, he⟩
  have equiv (σ : L ≃ₐ[K] L) : σ (P x) = P (σ x) := by
    unfold P
    rw [map_add, map_one, map_mul]
    exact congrArg (fun t => 1 + σ x * t) (aeval_algHom_apply (σ.restrictScalars A) x Q).symm
  refine ⟨(P x)⁻¹, (integral_iff_conjugates h _).mpr ?_, ?_,
    (integral_iff_conjugates h _).mpr ?_⟩
  · intro σ
    rw [← B.valuation_le_one_iff, map_inv₀, equiv, map_inv₀]
    exact inv_le_one_of_one_le₀ (bound σ).1
  · have hu : B.valuation (P x) = 1 := unit (AlgEquiv.refl : L ≃ₐ[K] L) hx
    rw [map_inv₀, hu, inv_one]
  · intro σ
    rw [← B.valuation_le_one_iff, map_mul, map_inv₀, equiv, map_mul, map_inv₀,
      ← div_eq_mul_inv]
    exact (div_le_one₀ (zero_lt_one.trans_le (bound σ).1)).mpr (bound σ).2

theorem place_localization (h : IsValuedEmbedding A B (algebraMap K L)) :
    ∃ p : Ideal (integralClosure A L), p.IsMaximal ∧
      (∀ a : integralClosure A L, a ∈ p ↔ B.valuation (a : L) < 1) ∧
      ∀ x : L, x ∈ B ↔ ∃ y : integralClosure A L, y ∉ p ∧ x * (y : L) ∈ integralClosure A L := by
  have incl : ∀ x : L, x ∈ integralClosure A L → x ∈ B :=
    fun x hx => (integral_iff_conjugates h x).mp hx (AlgEquiv.refl : L ≃ₐ[K] L)
  let f : integralClosure A L →+* B :=
    (integralClosure A L).val.toRingHom.codRestrict B (fun a => incl _ a.property)
  let p := Ideal.comap f (maximalIdeal B)
  have hp (a : integralClosure A L) : a ∈ p ↔ B.valuation (a : L) < 1 :=
    B.valuation_lt_one_iff (f a)
  refine ⟨p, ?_, hp, fun x => ⟨?_, ?_⟩⟩
  · have he : p.under A = maximalIdeal A := by
      change Ideal.comap (algebraMap A (integralClosure A L)) (Ideal.comap f _) = _
      rw [Ideal.comap_comap]
      exact IsLocalRing.maximalIdeal_comap (integralMap h)
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := A)
    rw [he]
    infer_instance
  · intro hx
    obtain ⟨y, hy, hv, hxy⟩ := denominator h x hx
    exact ⟨⟨y,hy⟩, fun e => (hp _ |>.mp e).ne hv, hxy⟩
  · rintro ⟨y, hy, hxy⟩
    have hv := le_of_not_gt (mt (hp y).mpr hy)
    have hl := (B.valuation_le_one_iff _).mpr (incl _ hxy)
    rw [map_mul] at hl
    exact (B.valuation_le_one_iff _).mp ((le_mul_of_one_le_right zero_le hv).trans hl)

end JointFoundations.FND03.Valued
