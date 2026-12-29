import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.DivisionModuloIdeal
import MathGenome.Internal.AnalysisRealComplexPDEODE.FourVolumes.AN05.C02_DIVISION
import Mathlib.Algebra.Polynomial.Div

open Polynomial
namespace FourVolumes.AN05
namespace Division

/-- Once evaluation is onto modulo K, arbitrary additional polynomial relations
can be imposed on either side. -/
private lemma pullback_sup {A B : Type*} [CommRing A] [CommRing B]
    (e : A →+* B) (K : Ideal B) (I : Ideal A)
    (hs : Function.Surjective ((Ideal.Quotient.mk K).comp e)) :
    (K ⊔ I.map e).comap e = K.comap e ⊔ I := by
  have h := Ideal.comap_map_of_surjective _ hs I
  rw [← Ideal.map_map, ← Ideal.comap_comap, Ideal.comap_map_of_surjective _
    Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
    ← RingHom.ker_eq_comap_bot, ← RingHom.comap_ker, Ideal.mk_ker,
    sup_comm _ K, sup_comm I] at h
  exact h

variable {n m : ℕ} {P : Polynomial (Rn n)}

private lemma onto (hm : 1 ≤ m) (hp : Distinguished P m)
    (K : Ideal (Rn (n+1))) (hK : evalLast n P ∈ K) :
    Function.Surjective ((Ideal.Quotient.mk K).comp (evalLast n)) := by
  intro y
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨⟨q,r⟩,⟨_,eq⟩,_⟩ := weierstrassDivision P g hm hp
  refine ⟨r, ?_⟩
  rw [RingHom.comp_apply, eq, map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr hK,
    zero_mul, zero_add]

private lemma pullback_principal (hm : 1 ≤ m) (hp : Distinguished P m) :
    (Ideal.span {evalLast n P}).comap (evalLast n) = Ideal.span {P} := by
  ext p
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  refine ⟨?_, fun h => map_dvd (evalLast n) h⟩
  rintro ⟨g,hg⟩
  have hd : (p %ₘ P).degree < (m : WithBot ℕ) := by
    simpa only [degree_eq_natDegree hp.1.ne_zero, hp.2.1] using degree_modByMonic_lt p hp.1
  have he : evalLast n p = evalLast n P * evalLast n (p /ₘ P) + evalLast n (p %ₘ P) := by
    rw [← map_mul, ← map_add, add_comm _ (p %ₘ P), modByMonic_add_div]
  have hu := (weierstrassDivision P (evalLast n p) hm hp).unique
    (y₁ := (evalLast n (p /ₘ P), p %ₘ P)) (y₂ := (g,0))
    ⟨hd,he⟩ ⟨by simp, by simpa using hg⟩
  have hz : p %ₘ P = 0 := congrArg Prod.snd hu
  exact ⟨p /ₘ P, by simpa only [hz, zero_add] using (modByMonic_add_div p P).symm⟩

end Division

theorem divisionModuloIdeal : Expected.divisionModuloIdeal := by
  intro n m P J hm hp K f
  have h : evalLast n P ∈ Ideal.span {evalLast n P} := Ideal.subset_span (Set.mem_singleton _)
  refine ⟨Division.onto hm hp K ((show Ideal.span {evalLast n P} ≤ K from le_sup_left) h), ?_⟩
  have hc : (evalLast n).comp C = adjoinLast n := by
    apply RingHom.ext
    intro a
    change evalLast n (C a) = adjoinLast n a
    exact eval₂_C _ _
  unfold f K
  rw [← RingHom.comap_ker, Ideal.mk_ker, ← hc, ← Ideal.map_map,
    Division.pullback_sup _ _ _ (Division.onto hm hp _ h),
    Division.pullback_principal hm hp]

end FourVolumes.AN05
