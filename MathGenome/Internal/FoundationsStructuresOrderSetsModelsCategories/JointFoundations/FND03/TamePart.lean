import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Inertia
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Radicals
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.TamePart
import Mathlib.Data.Nat.Factorization.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField Ramification
open private cast_nonzero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Radicals
open private reduction from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.LiftResidue
universe u v w z
local notation "ρ" => IsLocalRing.residue
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false

private theorem split_card (n : ℕ) (hn : n ≠ 0) {R : Type*} [Field R]
    {p : ℕ} (hp : ExpChar R p) : ∃ k m : ℕ, m.Coprime p ∧ n = p ^ k * m := by
  cases hp with
  | zero => exact ⟨0,n,Nat.coprime_one_right _,by simp⟩
  | @prime q hq _ =>
    obtain ⟨k,m,hm,e⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn _ hq.ne_one
    exact ⟨k,m,(hq.coprime_iff_not_dvd.mpr hm).symm,e⟩

/- Restriction to the image of a sufficiently high Frobenius power is injective
   on characters. Distinct restrictions are linearly independent. -/
theorem character_bound : Laws.character_bound.{u,v} := by
  intro G _ _ R _
  let p := ringExpChar R
  haveI : ExpChar R p := ringExpChar.expChar R
  obtain ⟨k,m,hm,e⟩ := split_card (Nat.card G) Nat.card_pos.ne' (ringExpChar.expChar R)
  let S := (powMonoidHom (p ^ k) : G →* G).range
  let f (χ : G →* Rˣ) := (Units.coeHom R).comp (χ.comp S.subtype)
  have hf : Function.Injective f := by
    intro χ ψ he
    ext g
    apply iterateFrobenius_inj R p k
    have h : (χ (g ^ p ^ k) : R) = (ψ (g ^ p ^ k) : R) :=
      DFunLike.congr_fun he (⟨_,g,rfl⟩ : S)
    rw [map_pow,map_pow] at h
    exact h
  haveI := Fintype.ofFinite S
  have li := (linearIndependent_monoidHom S R).comp f hf
  haveI := li.finite
  refine ⟨inferInstance, ?_⟩
  letI := Fintype.ofFinite (G →* Rˣ)
  have hs (x : S) : (orderOf x.val).Coprime p := by
    obtain ⟨g,hg⟩ := x.property
    apply hm.of_dvd_left
    apply orderOf_dvd_of_pow_eq_one
    rw [← hg, powMonoidHom_apply, ← pow_mul, ← e]
    exact pow_card_eq_one'
  calc
    _ ≤ Nat.card S := by simpa [Nat.card_eq_fintype_card] using li.fintype_card_le_finrank
    _ ≤ _ := Nat.card_le_card_of_injective (fun x : S => ⟨x.val,hs x⟩)
      (by rintro ⟨a,ha⟩ ⟨b,hb⟩ he; cases he; rfl)

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}

private theorem correct_unit (hh : Henselian B) (u : Bˣ) (c : B) (d n : ℕ)
    (hc : (n : Residue B) ≠ 0)
    (he : ρ B c = ρ B (u : B) ^ d) :
    ∃ y : Bˣ, (u : L) ^ d = (c : L) * (y : L) ^ n := by
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr u.isUnit
  obtain ⟨y,hy,hr⟩ := hh (C c * X ^ n - C ((u : B) ^ d)) 1
    (by simp [he]) (by simp [derivative_X_pow,he,hu,hc])
  have hunit : IsUnit y := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (by simp [hy])
  refine ⟨hunit.unit, ?_⟩
  simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X,sub_eq_zero] at hr
  simpa using congrArg B.subtype hr.symm

private theorem fixed_radical (hv : ∀ (σ : L ≃ₐ[K] L) (a : L), value B (σ a) = value B a)
    (I : IntermediateField K L) (P : Subgroup (L ≃ₐ[K] L)) (hi : I ≤ fixedField P)
    (hp : ∀ σ, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a))
    (r : Lˣ) (n : ℕ) (hc : (n : Residue B) ≠ 0)
    (hr : (r : L) ^ n ∈ I) : (r : L) ∈ fixedField P := by
  intro σ
  let t := σ.val
  let y : B := ⟨t (r : L) / (r : L),(mem_iff_value_nonneg B _).mpr (ratioVal hv t r).ge⟩
  have hy : ρ B y = 1 := by
    rw [← residue_integral]
    exact (closer hv t r).mpr ((hp _).mp σ.property _ r.ne_zero)
  have he : y ^ n = 1 := by
    apply B.subtype_injective
    rw [map_pow,map_one]
    change (t (r : L) / (r : L)) ^ n = 1
    rw [div_pow, ← map_pow, show t ((r : L)^n) = _ from hi hr σ,div_self (pow_ne_zero _ r.ne_zero)]
  have hu : y = 1 := simple_lift_unique (X ^ n - C 1) (by simp [he]) (by simp)
    (by simp [hy]) (by simp [derivative_X_pow,hy,hc])
  exact (div_eq_one_iff_eq r.ne_zero).mp (congrArg B.subtype hu)

/- Correct the unit after passing to a residue power in the separable part.
   A final exponent inverts this power on the cyclic value subgroup. -/
private theorem representatives [FiniteDimensional K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian B)
    (I : IntermediateField K L)
    (j : IsValuedEmbedding (B.comap I.val.toRingHom) B I.val.toRingHom)
    (hr : letI := (residueMap h).toAlgebra
          Set.range (residueMap j) = (↑(separableClosure (Residue A) (Residue B)) : Set (Residue B)))
    (g : Multiplicative (Gamma B ⧸ (valueHom j).range))
    (hn : 0 < orderOf g) (hc : (orderOf g).Coprime (ringExpChar (Residue A))) :
    ∃ r : Lˣ, coset I j r = g ∧ (r : L) ^ orderOf g ∈ I := by
  letI := (residueMap h).toAlgebra
  haveI : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
  let S := separableClosure (Residue A) (Residue B)
  let p := ringExpChar (Residue A)
  haveI : ExpChar (Residue A) p := ringExpChar.expChar _
  haveI : ExpChar (Residue B) p := expChar_of_injective_ringHom (residueMap h).injective p
  let n := orderOf g
  obtain ⟨a,ha⟩ := onto I j g
  have h0 : (↑(finiteValue B (a^n)) : Gamma B ⧸ (valueHom j).range) = 0 :=
    congrArg Multiplicative.toAdd (show coset I j (a^n) = 1 by rw [map_pow,ha]; exact pow_orderOf_eq_one _)
  obtain ⟨t,ht⟩ := (QuotientAddGroup.eq_zero_iff _).mp h0
  obtain ⟨b,rfl⟩ := finiteValue_surjective _ t
  change valueMap j _ = _ at ht
  rw [valueMap_finiteValue] at ht
  obtain ⟨u,hu⟩ := (finiteValue_eq_iff B _ _).mp ht.symm
  have hu' : (u : L) = (a : L)^n / (b : L) := hu
  obtain ⟨k,s,hs⟩ := IsPurelyInseparable.pow_mem S p (ρ B (u : B))
  let d := p ^ k
  have hm : ρ B (u : B) ^ d ∈ Set.range (residueMap j) := by
    rw [hr]
    exact hs ▸ s.property
  obtain ⟨c,hc'⟩ := hm
  obtain ⟨v,rfl⟩ := IsLocalRing.residue_surjective c
  have he : ρ B (integralMap j v) = ρ B (u : B) ^ d := by
    rw [← residue_integral] at hc' ⊢
    exact (residueMap_residue j v).symm.trans hc'
  obtain ⟨y,hy⟩ := correct_unit hh u (integralMap j v) d n (cast_nonzero _ inferInstance hn hc) he
  let z := Units.map B.subtype.toMonoidHom y
  have hz : coset I j z = 1 := by
    have hz' : finiteValue B z = 0 := by
      apply WithTop.coe_eq_coe.mp
      rw [← value_unit,WithTop.coe_zero]
      exact (isUnit_iff_value_zero B y).mp y.isUnit
    change Multiplicative.ofAdd ((QuotientAddGroup.mk' _ ) (finiteValue B z)) = 1
    rw [hz',map_zero]
    rfl
  obtain ⟨m,hm⟩ := exists_pow_eq_self_of_coprime (hc.symm.pow_left k)
  refine ⟨(a ^ d / z) ^ m,by rw [map_pow,_root_.map_div,map_pow,ha,hz,div_one]; exact hm,?_⟩
  have hb : (b : L) ≠ 0 := fun e => b.ne_zero (Subtype.ext e)
  have hy' : (y : L) ≠ 0 := z.ne_zero
  rw [Units.val_pow_eq_pow_val,Units.val_div_eq_div_val]
  change (((a : L)^d / (y : L)) ^ m) ^ n ∈ I
  rw [← pow_mul,mul_comm,pow_mul]
  refine pow_mem ?_ _
  rw [div_pow, ← pow_mul,mul_comm,pow_mul]
  rw [hu',div_pow] at hy
  rw [div_eq_iff (pow_ne_zero _ hb)] at hy
  rw [hy,mul_right_comm,mul_div_cancel_right₀ _ (pow_ne_zero _ hy')]
  exact I.mul_mem v.val.property (pow_mem b.val.property _)

private theorem lower [FiniteDimensional K L] (I M : IntermediateField K L)
    (hi : I ≤ M)
    (j : IsValuedEmbedding (B.comap I.val.toRingHom) B I.val.toRingHom)
    {H : Type*} [Finite H] (r : H → Lˣ) (hr : ∀ g, (r g : L) ∈ M)
    (hin : Function.Injective (fun g => coset I j (r g))) :
    Nat.card H ≤ Module.finrank I (extendScalars hi) := by
  have hx : Function.Injective (fun a => (↑(finiteValue B (r a)) : Gamma B ⧸ (valueHom j).range)) :=
    fun _ _ e => hin (congrArg Multiplicative.ofAdd e)
  have li := product_linearIndependent j r (fun _ : Unit => (1 : B)) hx (by
    letI := (residueMap j).toAlgebra
    apply linearIndependent_unique_iff.mpr
    simp)
  have li' : LinearIndependent I (fun g => (r g : L)) := by
    simpa [Function.comp_def] using li.comp (fun g => (g,())) (fun _ _ e => congrArg Prod.fst e)
  let F := extendScalars hi
  have li'' : LinearIndependent I (fun g => (⟨r g, hr g⟩ : F)) :=
    LinearIndependent.of_comp F.val.toLinearMap li'
  letI := Fintype.ofFinite H
  rw [Nat.card_eq_fintype_card]
  exact li''.fintype_card_le_finrank

private theorem index_degree [FiniteDimensional K L] [IsGalois K L]
    (I : IntermediateField K L) {G : Type*} [Group G] (χ : I.fixingSubgroup →* G)
    (hi : I ≤ fixedField (χ.ker.map I.fixingSubgroup.subtype)) :
    Module.finrank I (extendScalars hi) = Nat.card χ.range := by
  let P := χ.ker.map I.fixingSubgroup.subtype
  have e : Module.finrank I L = Nat.card I.fixingSubgroup := by
    exact (IsGalois.card_fixingSubgroup_eq_finrank I).symm
  have ep : Module.finrank (extendScalars hi) L = Nat.card χ.ker :=
    (finrank_fixedField_eq_card P).trans (Subgroup.card_map_of_injective I.fixingSubgroup.subtype_injective)
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := χ.ker))
  rw [← ep, Module.finrank_mul_finrank,ep,e,← Subgroup.index_ker,Subgroup.index_mul_card]

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

private theorem radical_step (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (r : Lˣ) (n : ℕ) (hn : 0 < n)
    (hc : n.Coprime (ringExpChar (Residue A))) (hr : (r : L)^n ∈ Set.range (algebraMap K L)) :
    FiniteDimensional K K⟮(r : L)⟯ ∧ DegreeEquality (restrict_extension h K⟮(r : L)⟯) := by
  obtain ⟨a,ha⟩ := hr
  let M := K⟮(r : L)⟯
  let y : M := AdjoinSimple.gen K (r : L)
  have hy : y ≠ 0 := fun e => r.ne_zero (congrArg M.val e)
  have ht : K⟮y⟯ = ⊤ := by
    apply IntermediateField.map_injective M.val
    rw [adjoin_map, Set.image_singleton]
    ext b
    change b ∈ M ↔ ∃ z : M, z ∈ (⊤ : IntermediateField K M) ∧ z.val = b
    exact ⟨fun hb => ⟨⟨b,hb⟩,trivial,rfl⟩,fun ⟨z,_,e⟩ => e ▸ z.property⟩
  have he : y^n = algebraMap K M a := by
    apply M.val.injective
    rw [map_pow]
    exact ha.symm
  have e := radical_defectless (restrict_extension h M) (Units.mk0 y hy) n a hh hn hc he ht
  exact ⟨e.1,e.2.1⟩

private theorem degree_trans {M : Type*} [Field M] [Algebra K M] [Algebra M L]
    [IsScalarTower K M L] {D : ValuationSubring M}
    (h : IsValuedEmbedding A D (algebraMap K M))
    (j : IsValuedEmbedding D B (algebraMap M L))
    (i : IsValuedEmbedding A B (algebraMap K L))
    [FiniteDimensional K M] [FiniteDimensional M L]
    (e : DegreeEquality h) (f : DegreeEquality j) : DegreeEquality i := by
  obtain ⟨r,s,-⟩ := tower_degrees h j i inferInstance inferInstance
  unfold DegreeEquality at *
  rw [← Module.finrank_mul_finrank K M L,r,s,e,f,mul_mul_mul_comm]

private theorem degree_one (h : IsValuedEmbedding A B (algebraMap K L))
    [FiniteDimensional K L] (he : Module.finrank K L = 1) : DegreeEquality h := by
  obtain ⟨fi,fr,le⟩ := fundamental_inequality h inferInstance
  letI := (residueMap h).toAlgebra
  haveI : FiniteDimensional (Residue A) (Residue B) := fr
  have re : 0 < ramificationIndex h := Nat.card_pos (α := Gamma B ⧸ (valueHom h).range)
  have rf : 0 < residueDegree h := Module.finrank_pos
  exact le_antisymm (he ▸ Nat.mul_pos re rf) le

/- Build a finite tower containing the prescribed generators. A redundant
   generator simply contributes an extension of degree one. -/
private theorem generated_degree (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (x : B) (hx : UnramifiedGenerator h x)
    {H : Type*} [Finite H] (r : H → Lˣ) (n : H → ℕ)
    (hn : ∀ g, 0 < n g) (hc : ∀ g, (n g).Coprime (ringExpChar (Residue A)))
    (hr : ∀ g, (r g : L) ^ n g ∈ K⟮(x : L)⟯)
    (gen : ∀ F : IntermediateField K L, (x : L) ∈ F → (∀ g, (r g : L) ∈ F) → F = ⊤) :
    FiniteDimensional K L ∧ DegreeEquality h := by
  classical
  letI := Fintype.ofFinite H
  have aux (s : Finset H) : ∃ F : IntermediateField K L,
      (x : L) ∈ F ∧ (∀ g ∈ s, (r g : L) ∈ F) ∧ FiniteDimensional K F ∧
      DegreeEquality (restrict_extension h F) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨fin,_,i,e,f,_⟩ := hx
      refine ⟨_,mem_adjoin_simple_self K _,by simp,fin,?_⟩
      change DegreeEquality i
      unfold DegreeEquality
      rw [e,f,one_mul]
    | @insert g s _ ih =>
      obtain ⟨F,hxF,hF,fin,eq⟩ := ih
      let D := B.comap F.val.toRingHom
      have i := restrict_extension h F
      have j : IsValuedEmbedding D B (algebraMap F L) := extends_iff_comap.mpr rfl
      have hc' : (n g).Coprime (ringExpChar (Residue D)) := by
        letI := ringExpChar.expChar (Residue A)
        letI : ExpChar (Residue D) (ringExpChar (Residue A)) := expChar_of_injective_ringHom (residueMap i).injective (ringExpChar (Residue A))
        rw [ringExpChar.eq (Residue D) (ringExpChar (Residue A))]
        exact hc g
      have hr' : (r g : L) ^ n g ∈ F := adjoin_simple_le_iff.mpr hxF (hr g)
      obtain ⟨fin',eq'⟩ := radical_step j (henselian_algebraic hh i) (r g) _ (hn g) hc'
        ⟨⟨_,hr'⟩,rfl⟩
      let M := F⟮(r g : L)⟯
      let N := M.restrictScalars K
      have sub : F ≤ N := fun a ha => M.algebraMap_mem (⟨a,ha⟩ : F)
      letI : Algebra F N := (inclusion sub).toAlgebra
      letI : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : FiniteDimensional F N := fin'
      refine ⟨N,sub hxF,?_,Module.Finite.trans (R := K) (A := F) (M := N),?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl|ha
        · exact mem_adjoin_simple_self F _
        · exact sub (hF a ha)
      · have j' : IsValuedEmbedding D (B.comap N.val.toRingHom) (algebraMap F N) := restrict_extension j M
        exact degree_trans (K := K) (L := N) (M := F) i j' (restrict_extension h N) eq eq'
  obtain ⟨F,xF,rF,fin,eq⟩ := aux Finset.univ
  have ht := gen F xF (fun g => rF g (Finset.mem_univ _))
  subst F
  haveI : FiniteDimensional K L := Module.Finite.equiv (IntermediateField.topEquiv
    (F := K) (E := L)).toLinearEquiv
  let T : IntermediateField K L := ⊤
  have j : IsValuedEmbedding (B.comap T.val.toRingHom) B (algebraMap T L) :=
    extends_iff_comap.mpr rfl
  exact ⟨inferInstance, degree_trans _ j h eq (degree_one j IntermediateField.finrank_top)⟩

private def SimpleAt (q : B[X]) (x : B) : Prop :=
  q.eval x = 0 ∧ (derivative (q.map (ρ B))).eval (ρ B x) ≠ 0

omit [Algebra K L] in
private theorem simple_map {f : K →+* L} (h : IsValuedEmbedding A B f) (p : A[X]) (x : A) :
    SimpleAt (p.map (integralMap h)) (integralMap h x) ↔ SimpleAt p x := by
  have hin : Function.Injective (integralMap h) :=
    fun _ _ e => Subtype.ext (f.injective (congrArg B.subtype e))
  have e : ρ B (integralMap h x) = residueMap h (ρ A x) :=
    (IsLocalRing.ResidueField.map_residue (integralMap h) x).symm
  have em : (p.map (integralMap h)).map (ρ B) = (p.map (ρ A)).map (residueMap h) := by
    rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (fun f : A →+* Residue B => p.map f)
      (RingHom.ext fun c => (IsLocalRing.ResidueField.map_residue (integralMap h) c).symm)
  unfold SimpleAt
  rw [eval_map_apply, map_eq_zero_iff _ hin, em, derivative_map, e, eval_map_apply,
    map_ne_zero_iff _ (residueMap h).injective]

private theorem defect_one (h : IsValuedEmbedding A B (algebraMap K L))
    [FiniteDimensional K L] (he : DegreeEquality h) : defect h = 1 := by
  unfold defect
  unfold DegreeEquality at he
  rw [← Nat.cast_mul, ← he,div_self]
  exact_mod_cast (Module.finrank_pos (R := K) (M := L)).ne'


private theorem stable [FiniteDimensional K L] (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (p : A[X]) (hp : p.Monic) (x : B)
    (hx : SimpleAt (p.map (integralMap h)) x)
    {H : Type*} [Finite H] (r : H → Lˣ) (n : H → ℕ)
    (hn : ∀ g, 0 < n g) (hc : ∀ g, (n g).Coprime (ringExpChar (Residue A)))
    (hr : ∀ g, (r g : L) ^ n g ∈ K⟮(x : L)⟯)
    (gen : ∀ F : IntermediateField K L, (x : L) ∈ F → (∀ g, (r g : L) ∈ F) → F = ⊤) :
    DegreeEquality h ∧ Laws.StableDegree.{u,v,w,z} h := by
  have eq := (generated_degree h hh x
    (simple_lift_base_change h x p hh hp hx.1 hx.2).1 r n hn hc hr gen).2
  refine ⟨eq,?_⟩
  intro E _ _ W _ _ _ _ _ _ V U a b c hv ht
  let y := integralMap c x
  have ec : (integralMap c).comp (integralMap h) = (integralMap b).comp (integralMap a) := by
    ext t
    exact (IsScalarTower.algebraMap_apply K L W t.val).symm.trans
      (IsScalarTower.algebraMap_apply K E W t.val)
  have hy := (simple_map c _ x).mpr hx
  rw [Polynomial.map_map,ec,← Polynomial.map_map] at hy
  have hu := (simple_lift_base_change b y _ hv (hp.map _) hy.1 hy.2).1
  let f := IsScalarTower.toAlgHom K L W
  let s := fun g => Units.map (algebraMap L W).toMonoidHom (r g)
  have hs (g) : (s g : W)^n g ∈ E⟮(y : W)⟯ := by
    have le : K⟮(x : L)⟯ ≤ IntermediateField.comap f (E⟮(y : W)⟯.restrictScalars K) :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self E (y : W))
    change f (r g : L) ^ n g ∈ _
    rw [← map_pow]
    exact le (hr g)
  have hc' (g) : (n g).Coprime (ringExpChar (Residue V)) := by
    letI := ringExpChar.expChar (Residue A)
    letI := expChar_of_injective_ringHom (residueMap a).injective (ringExpChar (Residue A))
    rw [ringExpChar.eq (Residue V) (ringExpChar (Residue A))]
    exact hc g
  obtain ⟨fin,eq'⟩ := generated_degree b hv y hu s n hn hc' hs (by
    intro F hyF hsF
    have e := gen (IntermediateField.comap f (F.restrictScalars K)) hyF hsF
    apply top_unique
    rw [← ht]
    apply adjoin_le_iff.mpr
    rintro _ ⟨t,rfl⟩
    exact show t ∈ IntermediateField.comap f (F.restrictScalars K) by rw [e]; trivial)
  refine ⟨fin,eq',?_⟩
  intro fe
  haveI : FiniteDimensional K W := Module.Finite.trans E W
  haveI : FiniteDimensional L W := Module.Finite.of_restrictScalars_finite K L W
  have l : IsValuedEmbedding A U (algebraMap K W) := by
    rw [IsScalarTower.algebraMap_eq K E W]
    exact embedding_comp a b
  have e := (tower_degrees h c l inferInstance inferInstance).2.2.symm.trans
    (tower_degrees a b l fe fin).2.2
  rw [defect_one h eq,defect_one b eq',one_mul,mul_one] at e
  exact ⟨inferInstance,e⟩

private theorem stable_subfield [FiniteDimensional K L]
    (h : IsValuedEmbedding A B (algebraMap K L))
    (hh : Henselian A) (p : A[X]) (hp : p.Monic) (x : B)
    (hx : SimpleAt (p.map (integralMap h)) x)
    {H : Type*} [Finite H] (r : H → Lˣ) (n : H → ℕ)
    (hn : ∀ g, 0 < n g) (hc : ∀ g, (n g).Coprime (ringExpChar (Residue A)))
    (hr : ∀ g, (r g : L) ^ n g ∈ K⟮(x : L)⟯)
    (T : IntermediateField K L)
    (ht : T = K⟮(x : L)⟯ ⊔ IntermediateField.adjoin K (Set.range (fun g => (r g : L)))) :
    DegreeEquality (restrict_extension h T) ∧ Laws.StableDegree.{u,v,w,z} (restrict_extension h T) := by
  have leI : K⟮(x : L)⟯ ≤ T := by rw [ht]; exact le_sup_left
  have hxt : (x : L) ∈ T := leI (mem_adjoin_simple_self K _)
  have hrt (g) : (r g : L) ∈ T := by
    have leR : IntermediateField.adjoin K (Set.range (fun g => (r g : L))) ≤ T := by rw [ht]; exact le_sup_right
    exact adjoin_le_iff.mp leR ⟨g,rfl⟩
  let D := B.comap (algebraMap T L)
  let y : D := ⟨⟨x,hxt⟩,x.property⟩
  let s (g) : Tˣ := Units.mk0 (⟨r g,hrt g⟩ : T) (fun e => (r g).ne_zero (congrArg T.val e))
  have j : IsValuedEmbedding D B (algebraMap T L) := extends_iff_comap.mpr rfl
  have sy : SimpleAt (p.map (integralMap (restrict_extension h T))) y := by
    apply (simple_map j _ _).mp
    rw [Polynomial.map_map]
    exact hx
  refine stable (restrict_extension h T) hh p hp y sy s n hn hc ?_ ?_
  · intro g
    have hm : T.val ((s g : T)^n g) ∈ (K⟮(y : T)⟯).map T.val := by
      rw [map_pow,adjoin_map,Set.image_singleton]
      exact hr g
    obtain ⟨a,ha,e⟩ := hm
    exact T.val.injective e ▸ ha
  · intro F hy hs
    have le : T ≤ F.map T.val := by
      conv_lhs => rw [ht]
      refine sup_le (adjoin_simple_le_iff.mpr ⟨y,hy,rfl⟩) (adjoin_le_iff.mpr ?_)
      rintro _ ⟨g,rfl⟩
      exact ⟨s g,hs g,rfl⟩
    apply top_unique
    intro a _
    obtain ⟨b,hb,e⟩ := le a.property
    exact (show b = a from Subtype.ext e) ▸ hb

private theorem tame_kernel [FiniteDimensional K L] [IsGalois K L]
    (h : IsValuedEmbedding A B (algebraMap K L)) (hh : Henselian A)
    (x : B) (hu : UnramifiedGenerator h x)
    (hg : letI := (residueMap h).toAlgebra
          (Residue A)⟮ρ B x⟯ = separableClosure (Residue A) (Residue B))
    (P : Subgroup (L ≃ₐ[K] L)) (hi : K⟮(x : L)⟯ ≤ fixedField P)
    (hp : ∀ σ, σ ∈ P ↔ ∀ a : L, a ≠ 0 → value B a < value B (σ a - a))
    (ht : FiniteTameConditions h) : P = ⊥ := by
  letI := (residueMap h).toAlgebra
  haveI : FiniteDimensional (Residue A) (Residue B) := (fundamental_inequality h inferInstance).2.1
  let I := K⟮(x : L)⟯
  have e : Module.finrank K I = residueDegree h := by
    have hs := hg.trans ((separableClosure.eq_top_iff _ _).mpr ht.2.1)
    have he := adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Residue A) (ρ B x))
    rw [hs,IntermediateField.finrank_top'] at he
    exact hu.2.1.trans he.symm
  have d : Module.finrank I L = ramificationIndex h := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := I))
    rw [Module.finrank_mul_finrank,e,mul_comm]
    exact ht.2.2
  have dv := Subgroup.card_dvd_of_le ((IntermediateField.le_iff_le P I).mp hi)
  rw [IsGalois.card_fixingSubgroup_eq_finrank,d] at dv
  apply Subgroup.card_eq_one.mp
  by_contra ne
  obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd ne
  exact cast_nonzero _ (ringExpChar.expChar (Residue A)) hq.pos (ht.1.of_dvd_left (hqd.trans dv))
    (prime_zero (invariant h hh) P hp h hq hqd)

theorem tame_part : Laws.tame_part.{u,v,w,z} := by
  intro K _ L _ _ _ _ A B h
  letI := (residueMap h).toAlgebra
  intro hh
  have hb := henselian_algebraic hh h
  -- Choose a polynomial lift of the primitive residue supplied by inertia.
  obtain ⟨y,_,hy,_⟩ := inertia h hh
  have hs : IsSeparable (Residue A) (ρ B y) := by
    apply mem_separableClosure_iff.mp
    rw [← hy]
    exact mem_adjoin_simple_self _ _
  obtain ⟨p,hm,he,x,hx,hr,hu⟩ := lift_minimal_residue h (ρ B y) hb hs
  have hg : (Residue A)⟮ρ B x⟯ = separableClosure (Residue A) (Residue B) := by
    rw [hx,hy]
  have hd : (derivative ((p.map (integralMap h)).map (ρ B))).eval (ρ B x) ≠ 0 := by
    rw [reduction, he, derivative_map, eval_map, hx]
    exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _)
  let I := K⟮(x : L)⟯
  obtain ⟨j,hj⟩ := hu.2.2.choose_spec.2.2
  rw [hg] at hj
  have hi : ∀ σ : L ≃ₐ[K] L, σ ∈ I.fixingSubgroup ↔ ∀ a : L, residue B (σ a) = residue B a :=
    fun σ => ⟨fixesResidue h hh I j hj σ,fixesLift h hh x p hr hd σ⟩
  have hv := invariant h hh
  obtain ⟨χ,e⟩ := characters I j hv hi
  let P := χ.ker.map I.fixingSubgroup.subtype
  let T := fixedField P
  have hp := kernel I j hv hi χ e
  have sub : I ≤ T := by
    apply (IntermediateField.le_iff_le P I).mpr
    rintro _ ⟨σ,_,rfl⟩
    exact σ.property
  refine ⟨x,hu,hg,j,P,hp,tame_kernel h hh x hu hg P sub hp,sub,?_⟩
  let G := Multiplicative (Gamma B ⧸ (valueHom j).range)
  let H := {g : G // (orderOf g).Coprime (ringExpChar (Residue A))}
  haveI : (valueHom j).range.FiniteIndex := (fundamental_inequality j inferInstance).1
  haveI : Finite G := inferInstanceAs (Finite (Gamma B ⧸ (valueHom j).range))
  letI := ringExpChar.expChar (Residue A)
  letI := expChar_of_injective_ringHom (residueMap h).injective (ringExpChar (Residue A))
  obtain ⟨fin,bound⟩ := character_bound G (Residue B)
  rw [ringExpChar.eq (Residue B) (ringExpChar (Residue A))] at bound
  have up : Module.finrank I (extendScalars sub) ≤ Nat.card H := by
    rw [index_degree I χ sub]
    exact (Nat.card_le_card_of_injective χ.range.subtype χ.range.subtype_injective).trans bound
  have hn (g : H) : 0 < orderOf g.val := orderOf_pos _
  choose r cr rr using fun g : H => representatives h hb I j hj g.val (hn g) g.property
  have inj : Function.Injective (fun g => coset I j (r g)) := by
    intro a b hab
    exact Subtype.ext ((cr a).symm.trans (hab.trans (cr b)))
  have rt (g : H) : (r g : L) ∈ T :=
    fixed_radical hv I P sub hp (r g) _ (cast_nonzero _ inferInstance (hn g) g.property) (rr g)
  have deg := le_antisymm up (lower I T sub j r rt inj)
  let M := I ⊔ IntermediateField.adjoin K (Set.range (fun g => (r g : L)))
  have im : I ≤ M := le_sup_left
  have mt : M ≤ T := sup_le sub (adjoin_le_iff.mpr (by rintro _ ⟨g,rfl⟩; exact rt g))
  have rm (g : H) : (r g : L) ∈ M := by
    have le : IntermediateField.adjoin K (Set.range (fun g => (r g : L))) ≤ M := le_sup_right
    exact adjoin_le_iff.mp le ⟨g,rfl⟩
  have eq : extendScalars im = extendScalars sub :=
    eq_of_le_of_finrank_le (show extendScalars im ≤ extendScalars sub from mt)
      (up.trans (lower I M im j r rm inj))
  have tm : T = M := congrArg (IntermediateField.restrictScalars K) eq.symm
  refine ⟨deg,r,fun g => ⟨cr g,rr g⟩,tm,restrict_extension h T,?_⟩
  exact stable_subfield h hh p hm x ⟨hr,hd⟩ r (fun g => orderOf g.val) hn
    (fun g => g.property) rr T tm

end JointFoundations.FND03.Valued
