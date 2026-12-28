import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeSides
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeDisjoint
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
open private residue_tower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeDisjoint
open private integral_root from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect
universe u v
variable {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
  {A : ValuationSubring E} {V : ValuationSubring M}

private theorem radical_degree {p : ℕ} (hp : p.Prime) {a : E}
    (hn : ∀ x : E, x ^ p ≠ a) {b : M} (hb : b ^ p = algebraMap E M a) :
    Module.finrank E E⟮b⟯ = p := by
  have hm := monic_X_pow_sub_C a hp.ne_zero
  have he : aeval b (X ^ p - C a) = 0 := by simp [hb]
  rw [adjoin.finrank (show IsIntegral E b from ⟨_, hm, he⟩),
    ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime hp hn) he hm,
    natDegree_X_pow_sub_C]

private theorem relative_test (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [hp : Fact p.Prime] [CharP (Residue V) p] (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V))
    (a : E) (test : ∀ (B : Type v) [Field B] [Algebra E B] [FiniteDimensional E B]
      (W : ValuationSubring B) (k : IsValuedEmbedding A W (algebraMap E B)),
      Module.finrank E B = p → ∀ b : B, b ^ p = algebraMap E B a →
      letI := (residueMap k).toAlgebra
      IsPurelyInseparable (Residue A) (Residue W)) : ∃ x : E, x ^ p = a := by
  by_contra! hn
  have hm : ∀ x : M, x ^ p ≠ algebraMap E M a := by
    intro x hx
    obtain ⟨y,rfl⟩ := hc x (IsAlgebraic.of_pow hp.out.pos (hx.symm ▸ isAlgebraic_algebraMap a))
    exact hn y ((algebraMap E M).injective (by rw [map_pow,hx]))
  let f := X ^ p - C (algebraMap E M a)
  let : Fact (Irreducible f) := ⟨X_pow_sub_C_irreducible_of_prime hp.out hm⟩
  let L := AdjoinRoot f
  let b : L := AdjoinRoot.root f
  have hb : b ^ p = algebraMap E L a := by
    have he : aeval b (X ^ p - C (algebraMap E M a)) = 0 :=
      (AdjoinRoot.aeval_eq f).trans AdjoinRoot.mk_self
    simpa only [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero,IsScalarTower.algebraMap_apply E M L] using he
  let B := E⟮b⟯
  have : FiniteDimensional E B := adjoin.finiteDimensional
    (IsAlgebraic.of_pow hp.out.pos (hb.symm ▸ isAlgebraic_algebraMap a)).isIntegral
  have hd : Module.finrank E B = p := radical_degree hp.out hn hb
  have hg : adjoin M (Set.range (algebraMap B L)) = ⊤ := by
    have h : Algebra.adjoin M ({b} : Set L) ≤
        (adjoin M (Set.range (algebraMap B L))).toSubalgebra := by
      apply Algebra.adjoin_le
      rintro _ (rfl : _ = b)
      exact subset_adjoin M _ ⟨⟨b,mem_adjoin_simple_self E b⟩,rfl⟩
    rw [show Algebra.adjoin M ({b} : Set L) = ⊤ from AdjoinRoot.adjoinRoot_eq_top] at h
    exact top_unique fun x _ => h (show x ∈ (⊤ : Subalgebra M L) from trivial)
  have := (relative_perfect_henselian i ht hc).1
  obtain ⟨hfin,he,_⟩ := relative_compositum hc hg
  obtain ⟨U,l⟩ := exists_extension V (algebraMap M L)
  let W := U.comap (algebraMap B L)
  have j : IsValuedEmbedding W U (algebraMap B L) := extends_iff_comap.mpr rfl
  have t : IsValuedEmbedding A U (algebraMap E L) := embedding_comp i l
  have k : IsValuedEmbedding A W (algebraMap E B) := by
    apply extends_iff_comap.mpr
    unfold W
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq E B L]
    exact extends_iff_comap.mp t
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  let := (residueMap k).toAlgebra
  let := (residueMap t).toAlgebra
  let := (residueMap l).toAlgebra
  have : IsScalarTower (Residue A) (Residue V) (Residue U) :=
    IsScalarTower.of_algebraMap_eq' (residue_tower i l t)
  have : IsScalarTower (Residue A) (Residue W) (Residue U) :=
    IsScalarTower.of_algebraMap_eq' (residue_tower k j t)
  have := (relative_compositum_residue i k l j ht hc hg ha).2
  have := test B W k hd ⟨b,mem_adjoin_simple_self E b⟩ (Subtype.ext hb)
  have := IsPurelyInseparable.trans (Residue A) (Residue W) (Residue U)
  have := IsPurelyInseparable.tower_top (Residue A) (Residue V) (Residue U)
  have ht' := (ht.2 L U l inferInstance).2.2.1 hfin
  have : Algebra.IsSeparable (Residue V) (Residue U) := ht'.2.1
  have hf : residueDegree l = 1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
    (IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _)
  have d := ht'.2.2
  unfold DegreeEquality at d
  rw [he,hd,hf,mul_one] at d
  have h := ht'.1
  rw [← d,ringExpChar.eq (Residue V) p] at h
  exact hp.out.ne_one ((Nat.coprime_self p).mp h)

private theorem pure_one (h : Module.finrank E M = 1) : IsPurelyInseparable E M := by
  apply isPurelyInseparable_iff.mpr
  intro x
  obtain ⟨y,rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp h).2 x
  exact ⟨isIntegral_algebraMap,fun _ => ⟨y,rfl⟩⟩

private theorem pure_radical [FiniteDimensional E M] (p : ℕ) [hp : Fact p.Prime] [CharP E p]
    (hd : Module.finrank E M ≤ p) {a : E} (hn : ∀ x : E, x ^ p ≠ a)
    {b : M} (hb : b ^ p = algebraMap E M a) : IsPurelyInseparable E M := by
  have h := radical_degree hp.out hn hb
  have : IsPurelyInseparable E E⟮b⟯ :=
    (isPurelyInseparable_adjoin_simple_iff_pow_mem E M p).mpr
      ⟨1, by rw [pow_one]; exact ⟨a,hb.symm⟩⟩
  have : IsPurelyInseparable E⟮b⟯ M := by
    apply pure_one
    apply le_antisymm _ Module.finrank_pos
    apply Nat.le_of_mul_le_mul_left _ hp.out.pos
    rw [mul_one, ← h, Module.finrank_mul_finrank]
    exact hd.trans h.ge
  exact IsPurelyInseparable.trans E E⟮b⟯ M

private theorem residue_roots (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [hp : Fact p.Prime] [CharP (Residue V) p] (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V)) :
    ∀ x : Residue A, ∃ y : Residue A, y ^ p = x := by
  have : CharP (Residue A) p := (residueMap i).charP (residueMap i).injective p
  intro x
  obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective x
  by_contra! hn
  have hr : ∃ b : E, b ^ p = (a : E) := by
    apply relative_test i p ht hc ha
    intro B _ _ _ W k hd b hb
    let := (residueMap k).toAlgebra
    obtain ⟨hi,hf,hle⟩ := fundamental_inequality k inferInstance
    have hm : b ∈ W := by
      apply monic_root_mem W (X ^ p - C (integralMap k a)) b (monic_X_pow_sub_C _ hp.out.ne_zero)
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
      exact hb
    let y : W := ⟨b,hm⟩
    have hy : y ^ p = integralMap k a := Subtype.ext hb
    have he : IsLocalRing.residue W y ^ p = residueMap k (IsLocalRing.residue A a) := by
      rw [← map_pow,hy]
      exact (IsLocalRing.ResidueField.map_residue (integralMap k) a).symm
    apply pure_radical p _ hn he
    exact (Nat.le_mul_of_pos_left (residueDegree k) (Nat.pos_of_ne_zero hi.index_ne_zero)).trans
      (hle.trans hd.le)
  obtain ⟨b,hb⟩ := hr
  obtain ⟨y,hy⟩ := integral_root (A := A) (B := A) (K := E) (L := E)
    (embedding_id A) hp.out a b hb
  exact hn (IsLocalRing.residue A y) (by rw [← map_pow,hy]; rfl)

private theorem value_roots (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [hp : Fact p.Prime] [CharP (Residue V) p] (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V)) :
    ∀ g : Gamma A, ∃ a : Gamma A, p • a = g := by
  intro g
  obtain ⟨a,rfl⟩ := finiteValue_surjective A g
  by_contra! hn
  have hr : ∃ b : E, b ^ p = (a : E) := by
    apply relative_test i p ht hc ha
    intro B _ _ _ W k hd b hb
    let := (residueMap k).toAlgebra
    obtain ⟨hi,hf,hle⟩ := fundamental_inequality k inferInstance
    have h0 : b ≠ 0 := by
      intro e
      exact ((_root_.map_ne_zero (algebraMap E B)).mpr a.ne_zero) (by rw [← hb,e,zero_pow hp.out.ne_zero])
    let d := finiteValue W (Units.mk0 b h0)
    have he : p • d = valueHom k (finiteValue A a) := by
      change p • finiteValue W _ = valueMap k _
      rw [← finiteValue_pow,valueMap_finiteValue]
      exact congrArg (finiteValue W) (Units.ext hb)
    let q : Gamma W ⧸ (valueHom k).range := d
    have hq : addOrderOf q ∣ p := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero]
      unfold q
      rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff]
      exact ⟨_,he.symm⟩
    rcases hp.out.eq_one_or_self_of_dvd _ hq with h|h
    · have hz : q = 0 := by simpa [h] using addOrderOf_nsmul_eq_zero q
      obtain ⟨c,hc'⟩ := (QuotientAddGroup.eq_zero_iff d).mp hz
      apply False.elim
      apply hn c
      apply (show Function.Injective (valueHom k) from (side_embeddings k).1)
      rw [map_nsmul,hc',he]
    · have hle' : p ≤ ramificationIndex k :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hi.index_ne_zero) (h ▸ addOrderOf_dvd_natCard q)
      apply pure_one
      apply le_antisymm _ Module.finrank_pos
      apply Nat.le_of_mul_le_mul_left _ hp.out.pos
      rw [mul_one]
      exact (Nat.mul_le_mul_right (residueDegree k) hle').trans (hle.trans hd.le)
  obtain ⟨b,hb⟩ := hr
  have h0 : b ≠ 0 := fun e => a.ne_zero (hb.symm.trans (by rw [e,zero_pow hp.out.ne_zero]))
  exact hn (finiteValue A (Units.mk0 b h0)) (by
    rw [← finiteValue_pow]; exact congrArg (finiteValue A) (Units.ext hb))

private theorem unit_adjust (i : IsValuedEmbedding A V (algebraMap E M))
    (hh : Henselian V) (hs : Function.Surjective (residueMap i))
    (n : ℕ) (hn : (n : Residue V) ≠ 0) (u : Vˣ) :
    ∃ z : V, IsUnit z ∧ ∃ y : A, (u : V) * z ^ n = integralMap i y := by
  obtain ⟨c,hc⟩ := hs (IsLocalRing.residue V u)
  obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective c
  have hy : IsLocalRing.residue V (integralMap i y) = IsLocalRing.residue V u :=
    (IsLocalRing.ResidueField.map_residue (integralMap i) y).symm.trans hc
  have hu := (IsLocalRing.residue_ne_zero_iff_isUnit (u : V)).mpr u.isUnit
  obtain ⟨z,hz,he⟩ := hh (C (u : V) * X ^ n - C (integralMap i y)) 1
    (by simp [hy]) (by simp [derivative_mul,derivative_X_pow,hn,hu])
  exact ⟨z,(IsLocalRing.residue_ne_zero_iff_isUnit z).mp (by rw [hz]; exact one_ne_zero),
    y, by simpa [sub_eq_zero] using he⟩

private theorem prime_to_char (i : IsValuedEmbedding A V (algebraMap E M))
    (hh : Henselian V) (hs : Function.Surjective (residueMap i))
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (n : ℕ) (hn : 0 < n) (hchar : (n : Residue V) ≠ 0)
    (g : Gamma V) (hg : n • g ∈ (valueHom i).range) : g ∈ (valueHom i).range := by
  obtain ⟨d,hd⟩ := hg
  obtain ⟨x,rfl⟩ := finiteValue_surjective V g
  obtain ⟨a,rfl⟩ := finiteValue_surjective A d
  change valueMap i _ = _ at hd
  rw [valueMap_finiteValue,← finiteValue_pow] at hd
  obtain ⟨u,hu⟩ := (finiteValue_eq_iff V _ _).mp hd.symm
  change (u : M) = (x : M) ^ n / algebraMap E M a at hu
  obtain ⟨z,hz,y,he⟩ := unit_adjust i hh hs n hchar u
  have h0 : algebraMap E M a ≠ 0 := (_root_.map_ne_zero _).mpr a.ne_zero
  have he' : (u : M) * (z : M) ^ n = algebraMap E M y := congrArg V.subtype he
  have hx : ((x : M) * z) ^ n = algebraMap E M ((a : E) * y) := by
    rw [mul_pow,map_mul,← he',hu,← mul_assoc,mul_div_cancel₀ _ h0]
  obtain ⟨b,hb⟩ := hc _ (IsAlgebraic.of_pow hn (hx.symm ▸ isAlgebraic_algebraMap _))
  have hz0 : (z : M) ≠ 0 := (_root_.map_ne_zero_iff V.subtype V.subtype_injective).mpr hz.ne_zero
  have hb0 : b ≠ 0 := by
    intro e
    exact mul_ne_zero x.ne_zero hz0 (hb.symm.trans (by rw [e,map_zero]))
  refine ⟨finiteValue A (Units.mk0 b hb0),?_⟩
  change valueMap i _ = _
  rw [valueMap_finiteValue,finiteValue_eq_iff]
  refine ⟨hz.unit,?_⟩
  change (z : M) = algebraMap E M b / (x : M)
  rw [hb,mul_comm,mul_div_cancel_right₀ _ x.ne_zero]

theorem relative_sides (i : IsValuedEmbedding A V (algebraMap E M))
    (p : ℕ) [hp : Fact p.Prime] [CharP (Residue V) p] (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) :
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    PerfectField (Residue A) ∧ Function.Surjective (residueMap i) ∧
    (∀ g : Gamma A, ∃ a : Gamma A, p • a = g) ∧
    ∀ q : Gamma V ⧸ (valueHom i).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0 := by
  let := (residueMap i).toAlgebra
  intro ha
  have : CharP (Residue A) p := (residueMap i).charP (residueMap i).injective p
  let := PerfectRing.ofSurjective (Residue A) p (residue_roots i p ht hc ha)
  have hperf := PerfectRing.toPerfectField (Residue A) p
  have := relative_residue i ht.1 hc ha
  have hs : Function.Surjective (residueMap i) :=
    IsPurelyInseparable.surjective_algebraMap_of_isSeparable (Residue A) (Residue V)
  have hv := value_roots i p ht hc ha
  refine ⟨hperf,hs,hv,?_⟩
  intro q n
  induction n using Nat.recOnMul generalizing q with
  | zero => simp
  | one => simp
  | mul a b ia ib =>
    intro hn he
    rw [mul_smul] at he
    exact ib q (Nat.pos_of_mul_pos_left hn) (ia _ (Nat.pos_of_mul_pos_right hn) he)
  | prime r hr =>
    intro _ he
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [← QuotientAddGroup.mk_nsmul,QuotientAddGroup.eq_zero_iff] at he
    rw [QuotientAddGroup.eq_zero_iff]
    by_cases h : p ∣ r
    · obtain rfl := (hr.eq_one_or_self_of_dvd _ h).resolve_left hp.out.ne_one
      obtain ⟨d,hd⟩ := he
      obtain ⟨a,rfl⟩ := hv d
      rw [map_nsmul] at hd
      exact ⟨a,le_antisymm ((nsmul_le_nsmul_iff_right hr.ne_zero).mp hd.le)
        ((nsmul_le_nsmul_iff_right hr.ne_zero).mp hd.ge)⟩
    · exact prime_to_char i ht.1 hs hc r hr.pos
        (mt (CharP.cast_eq_zero_iff (Residue V) p r).mp h) g he

end JointFoundations.FND03.Valued
