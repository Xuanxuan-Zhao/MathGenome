import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Inertia
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
import Mathlib.Data.Nat.Factors

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
open private unique_galois twist from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
open private reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
universe u v
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
local notation "ρ" => IsLocalRing.residue
set_option maxHeartbeats 800000
set_option linter.style.haveILetI false
namespace Ramification
section
variable [FiniteDimensional K L] [IsGalois K L]
  (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian A)
include h hh

omit [FiniteDimensional K L] in
theorem preserves (σ : L ≃ₐ[K] L) : IsValuedEmbedding B B σ.toRingEquiv.toRingHom :=
  extends_iff_comap.mpr (unique_galois hh (twist h σ) h)

omit [FiniteDimensional K L] in
theorem invariant (σ : L ≃ₐ[K] L) (x : L) : value B (σ x) = value B x := by
  let s := preserves h hh σ
  have e := (side_embeddings s).2.2.2.2.2.2.1 x
  have idv : valueMap s = id := by
    funext t
    obtain ⟨n,hn,a,ha⟩ := value_torsion h t
    change valueHom s t = t
    apply (nsmul_right_inj hn.ne').mp
    rw [← map_nsmul,ha]
    obtain ⟨u,rfl⟩ := finiteValue_surjective A a
    change valueMap s _ = _
    rw [valueMap_finiteValue, valueMap_finiteValue]
    exact congrArg (finiteValue B) (Units.ext (σ.commutes (u : K)))
  rw [idv,WithTop.map_id] at e
  exact e.symm

theorem fixesResidue (I : IntermediateField K L)
    (j : IsValuedEmbedding (B.comap I.val.toRingHom) B I.val.toRingHom)
    (hr : letI := (residueMap h).toAlgebra
          Set.range (residueMap j) = (↑(separableClosure (Residue A) (Residue B)) : Set (Residue B)))
    (σ : L ≃ₐ[K] L) (hs : σ ∈ I.fixingSubgroup) (a : L) :
    residue B (σ a) = residue B a := by
  letI := (residueMap h).toAlgebra
  haveI : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
  let S := separableClosure (Residue A) (Residue B)
  let s := preserves h hh σ
  let f : Residue B →ₐ[S] Residue B := {
    toRingHom := residueMap s
    commutes' := by
      intro z
      have hz : z.val ∈ Set.range (residueMap j) := by rw [hr]; exact z.property
      obtain ⟨y,hy⟩ := hz
      obtain ⟨b,rfl⟩ := residue_surj _ y
      change residueMap s z.val = z.val
      rw [← hy, residueMap_residue, residueMap_residue]
      exact congrArg (residue B) ((I.mem_fixingSubgroup_iff σ).mp hs b.val b.property) }
  rw [← show residueMap s (residue B a) = residue B (σ a) from residueMap_residue s a]
  exact DFunLike.congr_fun (Subsingleton.elim f (AlgHom.id S (Residue B))) (residue B a)

omit [FiniteDimensional K L] in
theorem fixesLift (x : B) (p : A[X]) (hx : (p.map (integralMap h)).eval x = 0)
    (hd : (derivative ((p.map (integralMap h)).map (ρ B))).eval (ρ B x) ≠ 0)
    (σ : L ≃ₐ[K] L) (hs : ∀ a, residue B (σ a) = residue B a) :
    σ ∈ (K⟮(x : L)⟯).fixingSubgroup := by
  let s := preserves h hh σ
  have he : (integralMap s).comp (integralMap h) = integralMap h :=
    RingHom.ext fun a => Subtype.ext (σ.commutes (a : K))
  have hy := congrArg (integralMap s) hx
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map, he, map_zero] at hy
  have hr : ρ B x = ρ B (integralMap s x) := by
    rw [← residue_integral, ← residue_integral]
    exact (hs x).symm
  have e : σ (x : L) = (x : L) :=
    congrArg Subtype.val (simple_lift_unique _ hx hy hr hd).symm
  rw [IntermediateField.mem_fixingSubgroup_iff]
  apply (forall_mem_adjoin_smul_eq_self_iff K (S := {(x : L)}) σ).mpr
  intro a ha
  obtain rfl := Set.mem_singleton_iff.mp ha
  exact e
end

variable (I : IntermediateField K L)
  (j : IsValuedEmbedding (B.comap I.val.toRingHom) B I.val.toRingHom)
  (hv : ∀ (σ : L ≃ₐ[K] L) (a : L), value B (σ a) = value B a)
  (hi : ∀ σ : L ≃ₐ[K] L, σ ∈ I.fixingSubgroup ↔ ∀ a : L, residue B (σ a) = residue B a)

def coset : Lˣ →* Multiplicative (Gamma B ⧸ (valueHom j).range) :=
  MonoidHom.mk' (fun a => Multiplicative.ofAdd ((QuotientAddGroup.mk' (valueHom j).range) (finiteValue B a)))
    (by intro a b; rw [finiteValue_mul,map_add]; rfl)

theorem onto : Function.Surjective (coset I j) := by
  intro z
  obtain ⟨g,hg⟩ := QuotientAddGroup.mk'_surjective (valueHom j).range z.toAdd
  obtain ⟨a,rfl⟩ := finiteValue_surjective B g
  exact ⟨a,congrArg Multiplicative.ofAdd hg⟩

include hv in
theorem ratioVal (σ : L ≃ₐ[K] L) (a : Lˣ) :
    value B (σ (a : L) / (a : L)) = 0 := by
  rw [value_div, hv, value_unit, sub_eq_add_neg, ← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

theorem rmul {x y : L} (hx : value B x = 0) (hy : value B y = 0) :
    residue B (x*y) = residue B x * residue B y :=
  (residue_arithmetic B).2.2 ⟨x,(mem_iff_value_nonneg B _).mpr hx.ge⟩
    ⟨y,(mem_iff_value_nonneg B _).mpr hy.ge⟩ |>.2.1

def ratio (σ : L ≃ₐ[K] L) (hv : ∀ (σ : L ≃ₐ[K] L) (a : L), value B (σ a) = value B a) :
    Lˣ →* (Residue B)ˣ :=
  MonoidHom.mk' (fun a => Units.mk0 (residue B (σ (a : L) / (a : L)))
    ((residue_ne_zero_iff B _).mpr (ratioVal hv σ a))) (by
      intro a b
      apply Units.ext
      simp only [Units.val_mk0,Units.val_mul,map_mul,mul_div_mul_comm]
      exact rmul (ratioVal hv σ a) (ratioVal hv σ b))

include hv hi in
theorem unitRatio (σ : I.fixingSubgroup) (u : Bˣ) :
    residue B (σ.val (u : L) / (u : L)) = 1 := by
  have hu : value B (u : L) = 0 := (isUnit_iff_value_zero B u).mp u.isUnit
  have hn : (u : L) ≠ 0 := fun e => u.ne_zero (Subtype.ext e)
  have he := rmul (ratioVal hv σ.val (Units.mk0 _ hn)) hu
  change residue B (σ.val (u : L) / (u : L) * (u : L)) = _ at he
  rw [div_mul_cancel₀ _ hn, (hi σ.val).mp σ.property] at he
  exact mul_right_cancel₀ ((residue_ne_zero_iff B _).mpr hu) (he.symm.trans (one_mul _).symm)

include hv hi in
theorem descends (σ : I.fixingSubgroup) : (coset I j).ker ≤ (ratio σ.val hv).ker := by
  intro a ha
  have h0 : (↑(finiteValue B a) : Gamma B ⧸ (valueHom j).range) = 0 :=
    congrArg Multiplicative.toAdd (MonoidHom.mem_ker.mp ha)
  obtain ⟨g,hg⟩ := (QuotientAddGroup.eq_zero_iff _).mp h0
  obtain ⟨b,rfl⟩ := finiteValue_surjective _ g
  change valueMap j _ = _ at hg
  rw [valueMap_finiteValue] at hg
  obtain ⟨u,hu⟩ := (finiteValue_eq_iff B _ _).mp hg.symm
  have hb : (b.val : L) ≠ 0 := fun e => b.ne_zero (Subtype.ext e)
  change (u : L) = (a : L) / (b.val : L) at hu
  have e := (I.mem_fixingSubgroup_iff σ.val).mp σ.property b.val b.val.property
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change residue B (σ.val (a : L) / (a : L)) = 1
  have t := unitRatio I hv hi σ u
  rw [hu,map_div₀,e,div_div_div_cancel_right₀ hb] at t
  exact t

include hv hi in
theorem characters :
    ∃ χ : I.fixingSubgroup →* (Multiplicative (Gamma B ⧸ (valueHom j).range) →* (Residue B)ˣ),
      ∀ σ (a : Lˣ), (χ σ (coset I j a) : Residue B) = residue B (σ.val (a : L) / (a : L)) := by
  obtain ⟨r,hr⟩ := (onto I j).hasRightInverse
  let F := fun σ : I.fixingSubgroup =>
    (coset I j).liftOfRightInverseAux r hr (ratio σ.val hv) (descends I j hv hi σ)
  have e (σ) (a : Lˣ) : (F σ (coset I j a) : Residue B) = residue B (σ.val (a : L) / (a : L)) :=
    congrArg Units.val (MonoidHom.liftOfRightInverseAux_comp_apply _ _ hr _ _ a)
  refine ⟨MonoidHom.mk' F ?_,e⟩
  intro σ τ
  apply MonoidHom.ext
  intro z
  apply Units.ext
  obtain ⟨a,rfl⟩ := onto I j z
  rw [MonoidHom.mul_apply,Units.val_mul,e,e,e]
  change residue B (σ.val (τ.val (a : L)) / (a : L)) = _
  rw [mul_comm, ← (hi σ.val).mp σ.property (τ.val (a : L) / (a : L)),
    ← rmul ((hv _ _).trans (ratioVal hv τ.val a)) (ratioVal hv σ.val a),
    map_div₀, div_mul_div_cancel₀ ((_root_.map_ne_zero σ.val).mpr a.ne_zero)]

include hv in
theorem closer (σ : L ≃ₐ[K] L) (a : Lˣ) :
    residue B (σ (a : L) / (a : L)) = 1 ↔ value B a < value B (σ (a : L) - a) := by
  let b : B := ⟨σ (a : L) / (a : L), (mem_iff_value_nonneg B _).mpr (ratioVal hv σ a).ge⟩
  have e := residue_eq_iff B b 1
  change residue B (σ (a : L) / (a : L)) = residue B 1 ↔
    0 < value B (σ (a : L) / (a : L) - 1) at e
  rw [(residue_arithmetic B).2.1] at e
  have ha : value B a ≠ ⊤ := mt (value_eq_top_iff B _).mp a.ne_zero
  rw [e, ← WithTop.add_lt_add_iff_right ha, zero_add, ← value_mul, sub_mul,
    div_mul_cancel₀ _ a.ne_zero, one_mul]

include hv hi in
theorem kernel (χ : I.fixingSubgroup →* (Multiplicative (Gamma B ⧸ (valueHom j).range) →* (Residue B)ˣ))
    (e : ∀ σ (a : Lˣ), (χ σ (coset I j a) : Residue B) = residue B (σ.val (a : L) / (a : L)))
    (σ : L ≃ₐ[K] L) :
    σ ∈ χ.ker.map I.fixingSubgroup.subtype ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a) := by
  constructor
  · rintro ⟨τ,hτ,rfl⟩ a ha
    apply (closer hv τ.val (Units.mk0 a ha)).mp
    rw [← e,MonoidHom.mem_ker.mp hτ]
    rfl
  intro hσ
  have hs : σ ∈ I.fixingSubgroup := by
    apply (hi σ).mpr
    intro a
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : a ∈ B
    · have h' := (mem_iff_value_nonneg B a).mp hb
      exact (residue_eq_iff B ⟨σ a,(mem_iff_value_nonneg B _).mpr (by rw [hv]; exact h')⟩
        ⟨a,hb⟩).mpr (lt_of_le_of_lt h' (hσ a ha))
    · rw [residue_nonintegral B a hb,residue_nonintegral B (σ a)]
      rwa [mem_iff_value_nonneg,hv,← mem_iff_value_nonneg]
  refine ⟨⟨σ,hs⟩,MonoidHom.mem_ker.mpr ?_,rfl⟩
  apply MonoidHom.ext
  intro z
  obtain ⟨a,rfl⟩ := onto I j z
  apply Units.ext
  rw [e]
  exact (closer hv σ a).mpr (hσ a a.ne_zero)

variable (P : Subgroup (L ≃ₐ[K] L))
  (hp : ∀ σ : L ≃ₐ[K] L, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a))
include hv hp in
theorem normal : P.Normal := by
  constructor
  intro σ hs τ
  apply (hp _).mpr
  intro a ha
  have e := (hp σ).mp hs (τ.symm a) ((_root_.map_ne_zero τ.symm).mpr ha)
  rw [← hv τ (σ _ - _), map_sub, τ.apply_symm_apply, hv τ.symm] at e
  exact e

/- The sum of the conjugates of a difference telescopes. After normalization
by the difference, every term has residue one. -/
include hv hp in
theorem sum_conjugates (σ : P) (hne : σ ≠ 1) (n : ℕ) (hn : σ ^ n = 1) :
    (n : Residue B) = 0 := by
  let τ := σ.val
  have hm : ∃ b : L, τ b ≠ b := by
    by_contra! h
    exact hne (Subtype.ext (AlgEquiv.ext h))
  obtain ⟨b,hb⟩ := hm
  let a := Units.mk0 (τ b - b) (sub_ne_zero.mpr hb)
  let y (i : ℕ) : B := ⟨(τ ^ i) (a : L) / (a : L),
    (mem_iff_value_nonneg B _).mpr (ratioVal hv _ a).ge⟩
  have hy (i) : ρ B (y i) = 1 := by
    rw [← residue_integral]
    exact (closer hv (τ ^ i) a).mpr ((hp _).mp (P.pow_mem σ.property i) a a.ne_zero)
  have hsum : ∑ i ∈ Finset.range n, y i = 0 := by
    apply B.subtype_injective
    rw [map_sum,map_zero]
    change ∑ i ∈ Finset.range n, (τ ^ i) (τ b - b) / (a : L) = 0
    have ht : τ ^ n = 1 := congrArg Subtype.val hn
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    simp_rw [map_sub, ← AlgEquiv.mul_apply, ← pow_succ]
    rw [Finset.sum_range_sub (fun i => (τ ^ i) b),ht,pow_zero,sub_self,zero_mul]
  simpa [map_sum,hy] using congrArg (ρ B) hsum

include hv hp in
theorem prime_zero [FiniteDimensional K L] (h : IsValuedEmbedding A B (algebraMap K L))
    {q : ℕ} (hq : Nat.Prime q) (hd : q ∣ Nat.card P) : (q : Residue A) = 0 := by
  obtain ⟨σ,hσ⟩ := exists_prime_orderOf_dvd_card' q (hp := ⟨hq⟩) hd
  have hn : σ ≠ 1 := fun e => hq.ne_one (hσ.symm.trans (by rw [e,orderOf_one]))
  apply (residueMap h).injective
  rw [map_natCast,map_zero]
  exact sum_conjugates hv P hp σ hn q (hσ ▸ pow_orderOf_eq_one σ)

end Ramification
open Ramification

theorem inertia : Laws.inertia.{u,v} := by
  intro K _ L _ _ _ _ A B h
  letI := (residueMap h).toAlgebra
  intro hh
  haveI : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
  let S := separableClosure (Residue A) (Residue B)
  obtain ⟨z,hz⟩ := Field.exists_primitive_element (Residue A) S
  have hs : IsSeparable (Residue A) (S.val z) := mem_separableClosure_iff.mp z.property
  obtain ⟨p,hm,he,x,hx,hr,hu⟩ := lift_minimal_residue h (S.val z) (henselian_algebraic hh h) hs
  have hg : (Residue A)⟮ρ B x⟯ = S := by
    rw [hx, ← Set.image_singleton, ← adjoin_map, hz]
    ext a
    change (∃ b : S, b ∈ (⊤ : IntermediateField (Residue A) S) ∧ b.val = a) ↔ a ∈ S
    exact ⟨fun ⟨b,_,e⟩ => e ▸ b.property,fun ha => ⟨⟨a,ha⟩,trivial,rfl⟩⟩
  have hd : (derivative ((p.map (integralMap h)).map (ρ B))).eval (ρ B x) ≠ 0 := by
    rw [reduction, he, derivative_map, eval_map, hx]
    exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _)
  let I := K⟮(x : L)⟯
  have hu' := hu
  obtain ⟨_,_,_,_,_,j,hj⟩ := hu'
  rw [hg] at hj
  have hi : ∀ σ : L ≃ₐ[K] L, σ ∈ I.fixingSubgroup ↔ ∀ a : L, residue B (σ a) = residue B a :=
    fun σ => ⟨fixesResidue h hh I j hj σ,fixesLift h hh x p hr hd σ⟩
  have hv := invariant h hh
  obtain ⟨χ,e⟩ := characters I j hv hi
  let P := χ.ker.map I.fixingSubgroup.subtype
  have hp := kernel I j hv hi χ e
  refine ⟨x, hu, hg,j,hj,hi,χ,e,
    Ramification.normal hv P hp,hp,?_,?_⟩
  · intro r hprime hc
    refine IsPGroup.of_card (n := (Nat.card P).primeFactorsList.length) ?_
    apply Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne'
    intro q hq hq'
    exact ((Nat.prime_dvd_prime_iff_eq hprime hq).mp
      ((CharP.cast_eq_zero_iff (Residue A) r q).mp (prime_zero hv P hp h hq hq'))).symm
  · intro hc
    apply Subgroup.card_eq_one.mp
    by_contra hn
    obtain ⟨q,hq,hq'⟩ := Nat.exists_prime_and_dvd hn
    exact hq.ne_zero (Nat.cast_eq_zero.mp (prime_zero hv P hp h hq hq'))

end JointFoundations.FND03.Valued
