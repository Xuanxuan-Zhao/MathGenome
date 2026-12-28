import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.HenselUnique
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Prolong
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace JointFoundations.FND03.Valued
open Polynomial
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L] {A : ValuationSubring K}

theorem simple_lift_unique (p : A[X]) {x y : A}
    (hx : p.eval x = 0) (hy : p.eval y = 0)
    (he : IsLocalRing.residue A x = IsLocalRing.residue A y)
    (hd : (derivative (p.map (IsLocalRing.residue A))).eval (IsLocalRing.residue A x) ≠ 0) :
    x = y := by
  apply IsLocalRing.eq_of_eval_eq_zero_of_not_isUnit_sub hx hy
  · rw [← mem_nonunits_iff, ← IsLocalRing.mem_maximalIdeal,
      ← IsLocalRing.residue_eq_zero_iff, map_sub, he, sub_self]
  rw [derivative_map, eval_map, eval₂_at_apply] at hd
  exact IsUnit.of_map (IsLocalRing.residue A) _ (isUnit_iff_ne_zero.mpr hd)


local notation "ρ" => IsLocalRing.residue

private theorem lift_split (p : A[X]) (hs : (p.map A.subtype).Splits)
    (hn : p.map (ρ A) ≠ 0) (a : Residue A) (ha : (p.map (ρ A)).eval a = 0) :
    ∃ x : A, ρ A x = a ∧ p.eval x = 0 := by
  have hp : p ≠ 0 := fun e => hn (by rw [e, Polynomial.map_zero])
  have hd : p.natDegree ≠ 0 := by
    intro e
    rw [eq_C_of_natDegree_eq_zero e, map_C, eval_C] at ha
    exact hn (by rw [eq_C_of_natDegree_eq_zero e, map_C, ha, map_zero])
  obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (by
    rw [degree_map_eq_of_injective A.subtype_injective, degree_eq_natDegree hp]
    exact_mod_cast hd)
  have fac : ∃ f : A[X], f.natDegree = 1 ∧ f ∣ p ∧
      ((f.map (ρ A)).eval a = 0 → ∃ y : A, ρ A y = a ∧ p.eval y = 0) := by
    by_cases h : x ∈ A
    · let y : A := ⟨x,h⟩
      have hy : p.eval y = 0 := by
        apply A.subtype_injective
        rw [map_zero, ← eval₂_at_apply, ← eval_map]
        exact hx
      refine ⟨X - C y, natDegree_X_sub_C _, dvd_iff_isRoot.mpr hy, fun e => ⟨y, ?_, hy⟩⟩
      symm; simpa [sub_eq_zero] using e
    let y : A := ⟨x⁻¹, (A.mem_or_inv_mem x).resolve_left h⟩
    have hx0 : x ≠ 0 := fun e => h (e.symm ▸ A.zero_mem)
    have hy : y ≠ 0 := fun e => inv_ne_zero hx0 (congrArg A.subtype e)
    have hz : ρ A y = 0 := by
      rw [IsLocalRing.residue_eq_zero_iff, A.valuation_lt_one_iff]
      change A.valuation x⁻¹ < 1
      rw [map_inv₀, inv_lt_one₀ (A.valuation.pos_iff.mpr hx0)]
      exact lt_of_not_ge (mt (A.valuation_le_one_iff x).mp h)
    refine ⟨C y * X - C 1, by rw [natDegree_sub_C, natDegree_C_mul hy, natDegree_X], ?_, ?_⟩
    · have prim : (C y * X - C 1).IsPrimitive := by
        apply isPrimitive_iff_isUnit_of_C_dvd.mpr
        intro r hr
        have hh := (C_dvd_iff_dvd_coeff _ _).mp hr 0
        simpa [isUnit_iff_dvd_one] using hh
      apply prim.dvd_of_fraction_map_dvd_fraction_map (K := K)
      change Polynomial.map A.subtype _ ∣ p.map A.subtype
      rw [Polynomial.map_sub, Polynomial.map_mul, map_C, map_X, map_C, map_one,
        show A.subtype y = x⁻¹ from rfl, ← inv_mul_cancel₀ hx0, map_mul, ← mul_sub]
      have d := mul_dvd_mul (isUnit_iff_dvd_one.mp ((isUnit_iff_ne_zero.mpr (inv_ne_zero hx0)).map C)) (dvd_iff_isRoot.mpr (show (p.map A.subtype).IsRoot x from hx))
      rwa [one_mul] at d
    · simp [hz]
  obtain ⟨f,hf,⟨q,hq⟩,hl⟩ := fac
  have hq0 : q ≠ 0 := fun e => hp (by rw [hq,e,mul_zero])
  have hf0 : f ≠ 0 := fun e => hp (by rw [hq,e,zero_mul])
  have lt : q.natDegree < p.natDegree := by rw [hq,natDegree_mul hf0 hq0,hf]; omega
  rw [hq, Polynomial.map_mul, eval_mul] at ha
  rcases mul_eq_zero.mp ha with h | h
  · exact hl h
  have sq := hs.of_dvd ((Polynomial.map_ne_zero_iff A.subtype_injective).mpr hp)
    (Polynomial.map_dvd A.subtype (show q ∣ p by rw [hq]; exact dvd_mul_left _ _))
  obtain ⟨y,hy,he⟩ := lift_split q sq (fun e => hn (by rw [hq, Polynomial.map_mul,e,mul_zero])) a h
  exact ⟨y,hy,by rw [hq,eval_mul,he,mul_zero]⟩
termination_by p.natDegree


variable [Algebra K L] {B D : ValuationSubring L}

private theorem eval_res (h : IsValuedEmbedding A B (algebraMap K L))
    (p : A[X]) (a : Residue A) :
    (p.map (integralMap h) |>.map (ρ B)).eval (residueMap h a) =
      residueMap h ((p.map (ρ A)).eval a) := by
  have comm : (residueMap h).comp (ρ A) = (ρ B).comp (integralMap h) :=
    RingHom.ext fun c => IsLocalRing.ResidueField.map_residue (integralMap h) c
  rw [map_map, ← comm, ← map_map, eval_map, eval₂_at_apply]

private theorem eval_field (h : IsValuedEmbedding A B (algebraMap K L))
    (p : A[X]) (x : B) :
    B.subtype ((p.map (integralMap h)).eval x) = aeval (x : L) (p.map A.subtype) := by
  rw [← eval₂_at_apply, eval₂_map, aeval_def, eval₂_map]
  rfl

private theorem descend [IsAlgClosure K L] (x : L) (p : K[X])
    (he : aeval x p = 0) (hd : aeval x (derivative p) ≠ 0)
    (hf : ∀ σ : L ≃ₐ[K] L, σ x = x) : x ∈ Set.range (algebraMap K L) := by
  have hs : IsSeparable K x := by
    apply (separable_iff_derivative_ne_zero
      (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K) x))).mpr
    obtain ⟨q,rfl⟩ := minpoly.dvd K x he
    intro e
    apply hd
    simp [derivative_mul,e,minpoly.aeval]
  let S := separableClosure K L
  let y : S := ⟨x,mem_separableClosure_iff.mpr hs⟩
  have hy : y ∈ Set.range (algebraMap K S) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed y).mpr
    intro σ
    apply (algebraMap S L).injective
    rw [← AlgEquiv.liftNormal_commutes]
    exact hf _
  obtain ⟨z,hz⟩ := hy
  exact ⟨z,congrArg (algebraMap S L) hz⟩


private theorem twist (h : IsValuedEmbedding A B (algebraMap K L)) (σ : L ≃ₐ[K] L) :
    IsValuedEmbedding A (B.comap σ.toRingEquiv.toRingHom) (algebraMap K L) := by
  apply extends_iff_comap.mpr
  apply SetLike.ext
  intro x
  change σ (algebraMap K L x) ∈ B ↔ x ∈ A
  rw [σ.commutes,h.mem_iff]

private theorem of_unique [IsAlgClosure K L] (h : IsValuedEmbedding A B (algebraMap K L))
    (hu : ∀ D : ValuationSubring L, IsValuedEmbedding A D (algebraMap K L) → D = B) :
    Henselian A := by
  intro p a ha hd
  have : IsAlgClosed L := IsAlgClosure.isAlgClosed (R := K)
  let q := p.map (integralMap h)
  have hd' : (derivative (q.map (ρ B))).eval (residueMap h a) ≠ 0 := by
    rw [derivative_map] at hd
    unfold q
    rw [derivative_map, derivative_map, eval_res]
    exact (map_ne_zero_iff _ (residueMap h).injective).mpr hd
  obtain ⟨x,hx,he⟩ := lift_split q (IsAlgClosed.splits _)
    (fun e => hd' (by rw [e, map_zero, eval_zero])) (residueMap h a)
    ((eval_res h p a).trans (by rw [ha,map_zero]))
  have he' : aeval (x : L) (p.map A.subtype) = 0 := by
    rw [← eval_field h, show (p.map (integralMap h)).eval x = 0 from he,map_zero]
  have dx : (derivative (q.map (ρ B))).eval (ρ B x) ≠ 0 := hx.symm ▸ hd'
  have dx' : aeval (x : L) (derivative (p.map A.subtype)) ≠ 0 := by
    rw [derivative_map, ← eval_field h]
    rw [derivative_map, eval_map, eval₂_at_apply] at dx
    intro e
    apply dx
    have e' := B.subtype_injective (e.trans (map_zero _).symm)
    unfold q
    rw [derivative_map,e',map_zero]
  have fix (σ : L ≃ₐ[K] L) : σ x = x := by
    have hs : IsValuedEmbedding B B σ.toRingEquiv.toRingHom :=
      extends_iff_comap.mpr (hu _ (twist h σ))
    let y := integralMap hs x
    have ey : q.eval y = 0 := by
      apply B.subtype_injective
      unfold q
      rw [eval_field h,map_zero]
      change aeval (σ (x : L)) _ = 0
      rw [aeval_algHom_apply, he',map_zero]
    have ry : ρ B x = ρ B y := by
      obtain ⟨c,hc⟩ := IsLocalRing.residue_surjective a
      have hc' : integralMap hs (integralMap h c) = integralMap h c :=
        Subtype.ext (σ.commutes (c : K))
      have ec : ρ B x = ρ B (integralMap h c) :=
        hx.trans ((congrArg (residueMap h) hc.symm).trans
          (IsLocalRing.ResidueField.map_residue (integralMap h) c))
      have e := congrArg (residueMap hs) ec
      change IsLocalRing.ResidueField.map (integralMap hs) _ =
        IsLocalRing.ResidueField.map (integralMap hs) _ at e
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue,hc'] at e
      exact ec.trans e.symm
    exact congrArg B.subtype (simple_lift_unique q he ey ry dx).symm
  obtain ⟨z,hz⟩ := descend _ _ he' dx' fix
  let c : A := ⟨z,(h.mem_iff z).mpr (hz.symm ▸ x.property)⟩
  have ec : integralMap h c = x := Subtype.ext hz
  have inj : Function.Injective (integralMap h) := fun _ _ e => Subtype.ext ((algebraMap K L).injective (congrArg B.subtype e))
  refine ⟨c, (residueMap h).injective ?_, inj ?_⟩
  · exact (IsLocalRing.ResidueField.map_residue (integralMap h) c).trans
      ((congrArg (ρ B) ec).trans hx)
  · rw [map_zero, ← eval₂_at_apply, ← eval_map, ec]
    exact he


section Finite
variable [FiniteDimensional K L] [IsGalois K L]

omit [FiniteDimensional K L] in
private theorem fixed_small (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian A)
    (z : L) (hi : IsIntegral A z) (hz : B.valuation z < 1)
    (hu : ∀ σ : L ≃ₐ[K] L, B.valuation (σ z) < 1 → σ z = z) :
    ∀ σ : L ≃ₐ[K] L, σ z = z := by
  let x : B := ⟨z,(B.valuation_le_one_iff _).mp hz.le⟩
  have hx : ρ B x = 0 := (IsLocalRing.residue_eq_zero_iff _).mpr
    ((B.valuation_lt_one_iff _).mpr hz)
  let p := minpoly A z
  let q := p.map (integralMap h)
  have hp : p.map A.subtype = minpoly K z :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' K hi).symm
  have he : q.eval x = 0 := by
    apply B.subtype_injective
    unfold q
    rw [eval_field h,hp,map_zero]
    exact minpoly.aeval K z
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr (show q.IsRoot x from he)
  have hm : q.Monic := (minpoly.monic hi).map _
  have hv : (r.map (ρ B)).eval 0 ≠ 0 := by
    intro e
    have ms : q.map B.subtype = (minpoly K z).map (algebraMap K L) := by
      rw [← hp,map_map]
      rw [map_map]
      rfl
    have hs : (q.map B.subtype).Splits := ms.symm ▸ Normal.splits (inferInstance : Normal K L) z
    have sr := hs.of_dvd (hm.map _).ne_zero
      (Polynomial.map_dvd B.subtype (show r ∣ q by rw [hr]; exact dvd_mul_left _ _))
    have nr : r.map (ρ B) ≠ 0 := fun er => (hm.map (ρ B)).ne_zero
      (by rw [hr,Polynomial.map_mul,er,mul_zero])
    obtain ⟨y,hy,ey⟩ := lift_split r sr nr 0 e
    have ey' : (y : L) ∈ (minpoly K z).aroots L := by
      rw [aroots_def, ← ms, mem_roots (hm.map _).ne_zero, IsRoot.def]
      change (q.map B.subtype).eval (B.subtype y) = 0
      rw [eval_map, eval₂_at_apply, hr,eval_mul,ey,mul_zero,map_zero]
    obtain ⟨σ,hσ⟩ := ((isConjRoot_iff_mem_minpoly_aroots
      (Algebra.IsIntegral.isIntegral (R := K) z)).mpr ey').exists_algEquiv
    have es : σ.symm z = (y : L) := by rw [← hσ,σ.symm_apply_apply]
    have ex : y = x := Subtype.ext (es.symm.trans (hu σ.symm (by
      rw [es, ← B.valuation_lt_one_iff, ← IsLocalRing.residue_eq_zero_iff,hy])))
    subst y
    have nd := (Algebra.IsSeparable.isSeparable K z).aeval_derivative_ne_zero (minpoly.aeval K z)
    apply nd
    rw [← hp, derivative_map, ← eval_field h (derivative p) x]
    rw [← derivative_map, show p.map (integralMap h) = q from rfl, hr]
    simp [derivative_mul,ey]
  have root : (p.map (ρ A)).eval 0 = 0 := by
    apply (residueMap h).injective
    rw [← eval_res, map_zero, show p.map (integralMap h) = q from rfl]
    nth_rw 1 [← hx]
    rw [eval_map,eval₂_at_apply,he,map_zero]
  have der : (derivative (p.map (ρ A))).eval 0 ≠ 0 := by
    rw [derivative_map]
    intro e
    have de := eval_res h (derivative p) 0
    rw [e,map_zero,← derivative_map,← derivative_map,
      show p.map (integralMap h) = q from rfl, hr] at de
    simp [derivative_mul,hx] at de hv
    exact de hv
  obtain ⟨c,_,hc⟩ := hh p 0 root der
  have ec : minpoly K z = X - C (c : K) := by
    rw [← minpoly.eq_X_sub_C K (c : K)]
    apply minpoly.eq_of_irreducible_of_monic (minpoly.irreducible
      (Algebra.IsIntegral.isIntegral (R := K) z)) _ (minpoly.monic
      (Algebra.IsIntegral.isIntegral (R := K) z))
    rw [← hp, aeval_def, ← eval_map]
    change (p.map A.subtype |>.map (algebraMap K K)).eval (algebraMap K K (A.subtype c)) = 0
    rw [eval_map,eval₂_at_apply,eval_map,eval₂_at_apply,hc,map_zero,map_zero]
  have ez := minpoly.aeval K z
  rw [ec,map_sub,aeval_X,aeval_C,sub_eq_zero] at ez
  intro σ
  rw [ez,σ.commutes]


private theorem finite_invariant (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (τ : L ≃ₐ[K] L) : ∀ x, τ x ∈ B ↔ x ∈ B := by
  classical
  let P (σ : L ≃ₐ[K] L) := ∀ x, σ x ∈ B ↔ x ∈ B
  let T := Finset.univ.filter P
  have mem (σ) : σ ∈ T ↔ P σ := by simp [T]
  have comp (σ δ : L ≃ₐ[K] L) (hs : P σ) (hd : P δ) : P (σ * δ) :=
    fun x => (hs (δ x)).trans (hd x)
  have inv (σ : L ≃ₐ[K] L) (hs : P σ) : P σ⁻¹ := by
    intro x
    simpa using (hs (σ.symm x)).symm
  obtain ⟨p,hp,pm,pl⟩ := place_localization h
  choose q hq qm ql using fun σ : {σ : L ≃ₐ[K] L // ¬ P σ} =>
    place_localization (twist h σ.val)
  have ne (σ) : p ≠ q σ := by
    intro e
    apply σ.property
    intro x
    exact ((ql σ x).trans (by rw [← e, ← pl]))
  obtain ⟨b,hb,hq'⟩ := separate_maximal p q hp hq ne
  have bound (σ : L ≃ₐ[K] L) : B.valuation (σ b) ≤ 1 :=
    (B.valuation_le_one_iff _).mpr ((integral_iff_conjugates h _).mp b.property σ)
  have unit (σ : L ≃ₐ[K] L) (hs : ¬ P σ) : B.valuation (σ b) = 1 := by
    refine le_antisymm (bound _) (le_of_not_gt ?_)
    intro e
    let i : {σ : L ≃ₐ[K] L // ¬ P σ} := ⟨σ,hs⟩
    have hv : IsValuedEmbedding (B.comap σ.toRingEquiv.toRingHom) B
        σ.toRingEquiv.toRingHom := extends_iff_comap.mpr rfl
    have em : b ∈ q i := by
      apply (qm i b).mpr
      apply lt_of_not_ge
      intro en
      have d : Divides (B.comap σ.toRingEquiv.toRingHom) (b : L) 1 := by
        rw [Divides,map_one]
        exact en
      have d' := (hv _ _).mp d
      exact e.not_ge (by simpa [Divides] using d')
    apply (q i).ne_top_iff_one.mp (hq i).ne_top
    simpa using (q i).add_mem (hq' i) em
  let z : L := ∏ σ ∈ T, σ b
  have zi : IsIntegral A z := by
    apply (integral_iff_conjugates h _).mpr
    intro σ
    unfold z
    rw [map_prod]
    exact B.prod_mem fun δ _ => (B.valuation_le_one_iff _).mp (bound (σ * δ))
  have small : B.valuation z < 1 := by
    have one : (1 : L ≃ₐ[K] L) ∈ T := (mem _).mpr fun _ => Iff.rfl
    unfold z
    rw [map_prod, ← Finset.mul_prod_erase _ _ one]
    apply lt_of_le_of_lt _ ((pm b).mp hb)
    exact mul_le_of_le_one_right zero_le (Finset.prod_le_one₀
      (fun _ _ => zero_le) (fun σ _ => bound σ))
  have big (σ : L ≃ₐ[K] L) (hs : ¬ P σ) : B.valuation (σ z) = 1 := by
    unfold z
    rw [map_prod,map_prod]
    apply Finset.prod_eq_one
    intro δ hd
    apply unit (σ * δ)
    intro e
    exact hs (by simpa using comp _ _ e (inv δ ((mem δ).mp hd)))
  have fix := fixed_small h hh z zi small (by
    intro σ es
    have hs : P σ := by_contradiction fun hn => es.ne (big σ hn)
    unfold z
    rw [map_prod]
    apply Finset.prod_bij (fun δ _ => σ * δ)
    · exact fun δ hd => (mem _).mpr (comp _ _ hs ((mem _).mp hd))
    · exact fun _ _ _ _ e => mul_left_cancel e
    · exact fun δ hd => ⟨σ⁻¹ * δ,(mem _).mpr (comp _ _ (inv _ hs) ((mem _).mp hd)),
        mul_inv_cancel_left _ _⟩
    · exact fun _ _ => rfl)
  by_contra hn
  exact small.ne ((congrArg B.valuation (fix τ)).symm.trans (big τ hn))

end Finite

open private restrict_extension mem_power_iff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

private theorem unique_galois [IsGalois K L] (hh : Henselian A)
    (h : IsValuedEmbedding A B (algebraMap K L))
    (d : IsValuedEmbedding A D (algebraMap K L)) : B = D := by
  apply SetLike.ext
  intro x
  let M := FiniteGaloisIntermediateField.adjoin K ({x} : Set L)
  let y : M := ⟨x,FiniteGaloisIntermediateField.subset_adjoin K {x} (Set.mem_singleton x)⟩
  have hb := restrict_extension h M.toIntermediateField
  have hd := restrict_extension d M.toIntermediateField
  obtain ⟨σ,hσ⟩ := finite_galois_conjugacy hb hd
  exact (hσ.mem_iff y).trans (finite_invariant hd hh σ y)

private theorem unique_closure [IsAlgClosure K L] (hh : Henselian A)
    (h : IsValuedEmbedding A B (algebraMap K L))
    (d : IsValuedEmbedding A D (algebraMap K L)) : B = D := by
  let S := separableClosure K L
  have he := unique_galois hh (restrict_extension h S) (restrict_extension d S)
  apply SetLike.ext
  intro x
  let q := ringExpChar S
  have hq : 0 < q := by
    obtain (hp | hp) := expChar_is_prime_or_one S q
    · exact hp.pos
    · simp [hp]
  obtain ⟨n,y,hy⟩ := IsPurelyInseparable.pow_mem S q x
  have hn := (pow_pos hq n).ne'
  rw [← mem_power_iff B _ hn, ← mem_power_iff D _ hn, ← hy]
  exact SetLike.ext_iff.mp he y

theorem henselian_iff_unique [IsAlgClosure K L] (A : ValuationSubring K) :
    Henselian A ↔ ∃! B : ValuationSubring L, IsValuedEmbedding A B (algebraMap K L) := by
  constructor
  · intro hh
    obtain ⟨B,h⟩ := exists_extension A (algebraMap K L)
    exact ⟨B,h,fun _ d => unique_closure hh d h⟩
  · rintro ⟨B,h,hu⟩
    exact of_unique h hu

theorem henselian_algebraic [Algebra.IsAlgebraic K L]
    {A : ValuationSubring K} {B : ValuationSubring L} (hh : Henselian A)
    (h : IsValuedEmbedding A B (algebraMap K L)) : Henselian B := by
  let M := AlgebraicClosure L
  have : IsAlgClosure K M := ⟨inferInstance, Algebra.IsAlgebraic.trans K L M⟩
  obtain ⟨C,hc⟩ := exists_extension B (algebraMap L M)
  apply of_unique hc
  intro D hd
  exact unique_closure (K := K) (L := M) hh (embedding_comp h hd) (embedding_comp h hc)

theorem conjugate_values [IsAlgClosure K L] {E : Type w} [Field E] [Algebra K E]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (hh : Henselian A) (h : IsValuedEmbedding A B (algebraMap K L))
    (f g : E →ₐ[K] L) (x : E) : value B (f x) = value B (g x) := by
  have hc : IsConjRoot K (f x) (g x) :=
    (minpoly.algHom_eq f f.injective x).trans (minpoly.algHom_eq g g.injective x).symm
  obtain ⟨σ,hσ⟩ := hc.exists_algEquiv
  have hs : IsValuedEmbedding B B σ.toRingEquiv.toRingHom :=
    extends_iff_comap.mpr (unique_closure hh (twist h σ) h)
  let F : Gamma B →+ Gamma B :=
    ⟨⟨valueMap hs, (side_embeddings hs).2.2.1⟩, (side_embeddings hs).2.2.2.2.1⟩
  have fix (a : Gamma A) : F (valueMap h a) = valueMap h a := by
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    change valueMap hs _ = _
    rw [valueMap_finiteValue, valueMap_finiteValue]
    exact congrArg (finiteValue B) (Units.ext (σ.commutes (u : K)))
  have idF : valueMap hs = id := by
    funext t
    obtain ⟨n,hn,a,ha⟩ := value_torsion h t
    change F t = t
    apply (nsmul_right_inj hn.ne').mp
    rw [← map_nsmul,ha,fix]
  rw [← hσ]
  have e := (side_embeddings hs).2.2.2.2.2.2.1 (g x)
  rw [idF,WithTop.map_id] at e
  exact e.symm

end JointFoundations.FND03.Valued

