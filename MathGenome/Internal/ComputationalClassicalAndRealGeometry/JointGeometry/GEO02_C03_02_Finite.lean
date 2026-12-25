import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO02_BlockBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO02_C03_02_Finite
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Finiteness.Basic

namespace JointGeometry.ProjectedFinite

open Specs.ProjectedFinite

noncomputable section

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] {n : ℕ}
local notation "Retained" => MvPolynomial (Fin n) K
local notation "Ambient" => MvPolynomial (Fin (n + 1)) K

@[simp] theorem quotientInclusion_baseClass (I : Ideal Ambient) (c : Retained) :
    quotientInclusion I (baseClass I c) = Ideal.Quotient.mk I (VariableBlocks.inclusion K n 1 c) :=
  rfl

theorem localizedInclusion_algebraMap (I : Ideal Ambient) (c : Retained) (x : Base I) :
    localizedInclusion I c (algebraMap (Base I) (LocalBase I c) x) =
      algebraMap (Joint I) (LocalJoint I c) (quotientInclusion I x) := by
  rw [localizedInclusion, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]

theorem quotientInclusion_injective (I : Ideal Ambient) : Function.Injective (quotientInclusion I) := by
  refine (injective_iff_map_eq_zero (quotientInclusion I)).2 ?_
  intro x hx
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := Specs.VariableBlocks.contractionValue I) x
  rw [← hg] at hx ⊢
  change Ideal.Quotient.mk I (VariableBlocks.inclusion K n 1 g) = 0 at hx
  rw [Ideal.Quotient.eq_zero_iff_mem] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem localizedInclusionInjective : localizedInclusionInjectiveType := by
  intro K _ n I c
  change Function.Injective (Localization.awayMap (quotientInclusion I)
    (baseClass I c))
  apply Localization.awayMap_injective_iff.mpr
  intro x hx
  have he : x = 0 := quotientInclusion_injective I (hx.trans (map_zero _).symm)
  exact ⟨0, by simp [he]⟩

/-- The coefficient map from the retained polynomial ring to its localized quotient. -/
private def coefficientMap (I : Ideal Ambient) (c : Retained) : Retained →+* LocalBase I c :=
  (algebraMap (Base I) (LocalBase I c)).comp (Ideal.Quotient.mk (Specs.VariableBlocks.contractionValue I))

local instance localizedAlgebra (I : Ideal Ambient) (c : Retained) :
    Algebra (LocalBase I c) (LocalJoint I c) :=
  (localizedInclusion I c).toAlgebra

private theorem aeval_lastVariable_map (I : Ideal Ambient) (c : Retained) (g : Ambient) :
    aeval (R := LocalBase I c) (localizedVariable I c)
        ((VariableBlocks.lastVariable K n g).map (coefficientMap I c)) =
      algebraMap (Joint I) (LocalJoint I c) (Ideal.Quotient.mk I g) := by
  let e := VariableBlocks.lastVariable K n
  let q := (algebraMap (Joint I) (LocalJoint I c)).comp (Ideal.Quotient.mk I)
  have h : (aeval (R := LocalBase I c) (localizedVariable I c)).toRingHom.comp
      (mapRingHom (coefficientMap I c)) = q.comp e.symm.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      have ha : e.symm (C a) = VariableBlocks.inclusion K n 1 a :=
        e.symm_apply_eq.mpr (VariableBlocks.lastVariableInclusion a).symm
      simp only [RingHom.comp_apply, coe_mapRingHom, map_C, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_C]
      change localizedInclusion I c (coefficientMap I c a) = q (e.symm (C a))
      rw [ha, coefficientMap, RingHom.comp_apply, localizedInclusion_algebraMap]
      rfl
    · have hx : e.symm X = MvPolynomial.X (Fin.last n) :=
        e.symm_apply_eq.mpr (VariableBlocks.lastVariable_X_last K n).symm
      simp only [RingHom.comp_apply, coe_mapRingHom, map_X, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom, aeval_X]
      change localizedVariable I c = q (e.symm X)
      rw [hx]
      rfl
  have he := RingHom.congr_fun h (e g)
  change aeval (R := LocalBase I c) (localizedVariable I c)
    ((e g).map (coefficientMap I c)) = q (e.symm (e g)) at he
  rwa [e.symm_apply_apply] at he

private theorem aeval_localizedVariable_surjective (I : Ideal Ambient) (c : Retained) :
    Function.Surjective (aeval (R := LocalBase I c) (localizedVariable I c)) := by
  intro b
  obtain ⟨⟨x, s⟩, hbs⟩ :=
    IsLocalization.mk'_surjective (Submonoid.powers (quotientInclusion I (baseClass I c))) b
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := I) x
  rw [← hbs, ← hg]
  obtain ⟨k, hk⟩ := s.property
  let t : Submonoid.powers (baseClass I c) := ⟨baseClass I c ^ k, ⟨k, rfl⟩⟩
  have hts : quotientInclusion I (t : Base I) = (s : Joint I) := by
    simpa [t] using hk
  refine ⟨(VariableBlocks.lastVariable K n g).map (coefficientMap I c) *
      C (IsLocalization.mk' (LocalBase I c) 1 t), ?_⟩
  rw [map_mul, aeval_lastVariable_map, aeval_C]
  apply IsLocalization.eq_mk'_iff_mul_eq.mpr
  change (_ * localizedInclusion I c (IsLocalization.mk' (LocalBase I c) 1 t)) * _ = _
  rw [localizedInclusion, Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk',
    map_one, mul_assoc]
  have he : (⟨quotientInclusion I (t : Base I),
      by simpa only [hts] using s.property⟩ :
      Submonoid.powers (quotientInclusion I (baseClass I c))) = s :=
    Subtype.ext hts
  rw [he, IsLocalization.mk'_spec, map_one, mul_one]

theorem scaledRelation : scaledRelationType := by
  intro K _ n I f hf _
  let p := VariableBlocks.lastVariable K n f
  let c := leadingCoefficient f
  let := (localizedInclusion I c).toAlgebra
  let q := Specs.ProjectedFinite.scaledRelation I f
  change q.Monic ∧ (Nontrivial (LocalBase I c) → q.natDegree = p.natDegree) ∧
    aeval (R := LocalBase I c) (localizedVariable I c) q = 0
  have hq : q = C (IsLocalization.Away.invSelf (S := LocalBase I c) (baseClass I c)) *
      p.map (coefficientMap I c) := rfl
  have hle : q.natDegree ≤ p.natDegree := by
    rw [hq]
    exact (natDegree_C_mul_le _ _).trans natDegree_map_le
  have hcoeff : q.coeff p.natDegree = 1 := by
    rw [hq, coeff_C_mul, coeff_map, coeff_natDegree, mul_comm]
    exact IsLocalization.Away.mul_invSelf (S := LocalBase I c) (baseClass I c)
  refine ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle hcoeff, ?_, ?_⟩
  · intro hn
    exact natDegree_eq_of_le_of_coeff_ne_zero hle (hcoeff ▸ one_ne_zero)
  · rw [hq, map_mul, show p = VariableBlocks.lastVariable K n f from rfl,
      aeval_lastVariable_map, Ideal.Quotient.eq_zero_iff_mem.mpr hf, map_zero, mul_zero]

theorem powersSpan : powersSpanType := by
  intro K _ n I f hf hd
  let c := leadingCoefficient f
  let d := (VariableBlocks.lastVariable K n f).natDegree
  let z := localizedVariable I c
  let A := LocalBase I c
  let B := LocalJoint I c
  let := (localizedInclusion I c).toAlgebra
  let q := Specs.ProjectedFinite.scaledRelation I f
  change Submodule.span A (Set.range fun k : Fin d => z ^ (k : ℕ)) = ⊤
  obtain ⟨hm, hdeg, hz⟩ := scaledRelation I f hf hd
  rcases subsingleton_or_nontrivial A with hA | hA
  · have hsurj := aeval_localizedVariable_surjective I c
    have : Subsingleton B := hsurj.subsingleton
    exact Subsingleton.elim _ _
  rw [eq_top_iff]
  intro b _
  obtain ⟨p, hp⟩ := aeval_localizedVariable_surjective I c b
  rw [← hp]
  have hr : (p %ₘ q).natDegree < d := by
    have hqd : q.natDegree = d := hdeg hA
    have hq1 : q ≠ 1 := by
      intro he
      rw [he, natDegree_one] at hqd
      exact (Nat.ne_of_gt hd) hqd.symm
    exact (natDegree_modByMonic_lt p hm hq1).trans_le hqd.le
  rw [← aeval_modByMonic_eq_self_of_root (p := p) hz, aeval_eq_sum_range' hr]
  apply Submodule.sum_mem
  intro k hk
  apply Submodule.smul_mem
  exact Submodule.subset_span ⟨⟨k, Finset.mem_range.mp hk⟩, rfl⟩

theorem localizedInclusionFinite : localizedInclusionFiniteType := by
  intro K _ n I f hf hd
  let := (localizedInclusion I (leadingCoefficient f)).toAlgebra
  refine Module.Finite.of_fg_top ?_
  rw [← powersSpan I f hf hd]
  exact Submodule.fg_span (Set.finite_range _)

end

end JointGeometry.ProjectedFinite
