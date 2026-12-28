import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ValuationOrbit
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ValuationPlaces
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

namespace JointFoundations.FND03.Valued
universe u v

theorem separate_maximal {R : Type u} [CommRing R] {ι : Type v} [Finite ι]
    (p : Ideal R) (q : ι → Ideal R) (hp : p.IsMaximal)
    (hq : ∀ i, (q i).IsMaximal) (hne : ∀ i, p ≠ q i) :
    ∃ b : R, b ∈ p ∧ ∀ i, 1 - b ∈ q i := by
  classical
  let := Fintype.ofFinite ι
  have aux (i : ι) : ∃ a : R, a ∈ q i ∧ 1 - a ∈ p := by
    have h : (1 : R) ∈ p ⊔ q i := by rw [hp.coprime_of_ne (hq i) (hne i)]; trivial
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp h
    exact ⟨y, hy, by rwa [← he, add_sub_cancel_right]⟩
  choose a ha hb using aux
  refine ⟨1 - ∏ i, a i, ?_, fun i => ?_⟩
  · apply (Ideal.Quotient.eq_zero_iff_mem).mp
    rw [map_sub, map_one, map_prod, sub_eq_zero]
    exact (Finset.prod_eq_one fun i _ => by
      have h := (Ideal.Quotient.eq_zero_iff_mem (I := p)).mpr (hb i)
      rw [map_sub, map_one, sub_eq_zero] at h
      exact h.symm).symm
  · rw [sub_sub_cancel, ← Finset.mul_prod_erase _ a (Finset.mem_univ i)]
    exact (q i).mul_mem_right _ (ha i)

private theorem lt_one_transfer {K L : Type*} [Field K] [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f) (x : K) :
    A.valuation x < 1 ↔ B.valuation (f x) < 1 := by
  simp only [← not_le]
  exact not_congr (by simpa only [Divides, map_one] using h x 1)

theorem finite_galois_conjugacy {K : Type u} [Field K] {L : Type v} [Field L]
    [Algebra K L] [FiniteDimensional K L] [IsGalois K L] {A : ValuationSubring K}
    {B D : ValuationSubring L} (hB : IsValuedEmbedding A B (algebraMap K L))
    (hD : IsValuedEmbedding A D (algebraMap K L)) :
    ∃ σ : L ≃ₐ[K] L, IsValuedEmbedding B D σ.toRingEquiv.toRingHom := by
  classical
  let E := fun σ : L ≃ₐ[K] L => D.comap σ.toRingEquiv.toRingHom
  have hE (σ : L ≃ₐ[K] L) : IsValuedEmbedding A (E σ) (algebraMap K L) := by
    apply extends_iff_comap.mpr
    apply SetLike.ext
    intro x
    change σ (algebraMap K L x) ∈ D ↔ x ∈ A
    rw [σ.commutes, hD.mem_iff]
  obtain ⟨p, hp, pm, pl⟩ := place_localization hB
  choose q hq qm ql using fun σ => place_localization (hE σ)
  by_cases he : ∃ σ, p = q σ
  · obtain ⟨σ, hσ⟩ := he
    refine ⟨σ, extends_iff_comap.mpr ?_⟩
    apply SetLike.ext
    intro x
    change x ∈ E σ ↔ x ∈ B
    rw [ql σ, pl, hσ]
  push Not at he
  obtain ⟨b, hb, hbq⟩ := separate_maximal p q hp hq he
  -- The identity factor has value below one and all other factors are integral.
  have small : B.valuation (algebraMap K L (Algebra.norm K (b : L))) < 1 := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (AlgEquiv.refl : L ≃ₐ[K] L))]
    apply lt_of_le_of_lt _ ((pm b).mp hb)
    apply mul_le_of_le_one_right zero_le
    apply Finset.prod_le_one₀ (fun _ _ => zero_le)
    exact fun σ _ => (B.valuation_le_one_iff _).mpr
      ((integral_iff_conjugates hB _).mp b.property σ)
  -- At D every conjugate is a unit by separation.
  have unitNorm : D.valuation (algebraMap K L (Algebra.norm K (b : L))) = 1 := by
    rw [Algebra.norm_eq_prod_automorphisms, map_prod]
    apply Finset.prod_eq_one
    intro σ _
    refine le_antisymm ((D.valuation_le_one_iff _).mpr
      ((integral_iff_conjugates hD _).mp b.property σ)) (le_of_not_gt ?_)
    intro hs
    have hv : IsValuedEmbedding (E σ) D σ.toRingEquiv.toRingHom :=
      extends_iff_comap.mpr rfl
    have hm := (qm σ b).mpr ((lt_one_transfer hv _).mpr hs)
    apply ((q σ).ne_top_iff_one.mp (hq σ).ne_top)
    simpa using (q σ).add_mem (hbq σ) hm
  exact False.elim (((lt_one_transfer hD _).mp ((lt_one_transfer hB _).mpr small)).ne unitNorm)

end JointFoundations.FND03.Valued
