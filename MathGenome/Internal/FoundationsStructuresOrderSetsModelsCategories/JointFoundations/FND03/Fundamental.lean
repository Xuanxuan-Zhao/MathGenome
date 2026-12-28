import Mathlib.Algebra.CharP.Algebra
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Tame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Fundamental
import Mathlib.LinearAlgebra.Dimension.Free

namespace JointFoundations.FND03.Valued
universe u v w i j

theorem tower_degrees : Laws.tower_degrees.{u,v,w} := by
  intro K _ L _ M _ _ _ _ _ A B C h k l _ _
  have sc : valueMap l = valueMap k ∘ valueMap h ∧
      residueMap l = (residueMap k).comp (residueMap h) := by
    generalize he : algebraMap K M = f at l ⊢
    rw [IsScalarTower.algebraMap_eq K L M] at he
    subst f
    exact side_comp h k l
  have e : ramificationIndex l = ramificationIndex h * ramificationIndex k := by
    have er : (valueHom l).range = (valueHom h).range.map (valueHom k) := by
      ext z
      change (∃ x, valueMap l x = z) ↔ ∃ y, (∃ x, valueMap h x = y) ∧ valueMap k y = z
      rw [sc.1]
      exact ⟨fun ⟨x,hx⟩ => ⟨_,⟨x,rfl⟩,hx⟩, fun ⟨_,⟨x,rfl⟩,hx⟩ => ⟨x,hx⟩⟩
    unfold ramificationIndex
    rw [er, AddSubgroup.index_map_of_injective _ (f := valueHom k) (side_embeddings k).1]
  have d : residueDegree l = residueDegree h * residueDegree k := by
    let _ := (residueMap h).toAlgebra
    let _ := (residueMap k).toAlgebra
    let _ := (residueMap l).toAlgebra
    let _ : IsScalarTower (Residue A) (Residue B) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' sc.2
    exact (Module.finrank_mul_finrank (Residue A) (Residue B) (Residue C)).symm
  refine ⟨e,d,?_⟩
  unfold defect
  rw [e,d, ← Module.finrank_mul_finrank K L M, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_mul, div_mul_div_comm, mul_mul_mul_comm (ramificationIndex h : ℚ)]

theorem defectless_finite : Laws.defectless_finite.{u} := by
  intro K L _ _ _ A B h hfin _ hd M _ _ C k hk
  let _ := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
  let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
  let l : IsValuedEmbedding A C (algebraMap K M) := embedding_comp h k
  have H := hd M C l (Module.Finite.trans L M)
  obtain ⟨e,f,_⟩ := tower_degrees h k l hfin hk
  unfold DegreeEquality at H ⊢
  rw [← Module.finrank_mul_finrank K L M, e, f, mul_mul_mul_comm (ramificationIndex h),
    ← show Module.finrank K L = _ from hd L B h hfin] at H
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos) H

section
variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring L}
  (h : IsValuedEmbedding A B (algebraMap K L))
  {I : Type i} {J : Type j}

include h in
private theorem row_value [Fintype J] (y : J → B)
    (hy : letI := (residueMap h).toAlgebra
          LinearIndependent (Residue A) (fun b => IsLocalRing.residue B (y b)))
    (c : J → K) (m : J) (hm : ∀ j, Divides A (c m) (c j)) :
    value B (∑ j, algebraMap K L (c j) * (y j : L)) = value B (algebraMap K L (c m)) := by
  classical
  by_cases hc : c m = 0
  · have hz : ∀ j, c j = 0 := fun j => (zero_divides_iff A _).mp (hc ▸ hm j)
    simp [hz]
  let d : J → A := fun j => ⟨c j / c m, (divides_iff_div_mem (A := A) hc).mp (hm j)⟩
  let z : B := ∑ j, integralMap h (d j) * y j
  have hu : IsUnit z := by
    let _ := (residueMap h).toAlgebra
    apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
    intro he
    simp only [z, map_sum, map_mul] at he
    have hh := Fintype.linearIndependent_iff.mp hy (fun j => IsLocalRing.residue A (d j))
    have hd : d m = 1 := Subtype.ext (div_self hc)
    have hn := hh (by
      simp only [Algebra.smul_def]
      exact he) m
    simp [hd] at hn
  have eq : (∑ j, algebraMap K L (c j) * (y j : L)) = algebraMap K L (c m) * (z : L) := by
    change _ = _ * B.subtype (∑ j, integralMap h (d j) * y j)
    rw [map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul]
    change _ = _ * (algebraMap K L (c j / c m) * _)
    rw [← mul_assoc, ← map_mul, mul_div_cancel₀ _ hc]
    rfl
  rw [eq,value_mul,(isUnit_iff_value_zero B z).mp hu,add_zero]

private theorem strict_sum (B : ValuationSubring L) (z : I → L)
    (a : WithTop (Gamma B)) (ha : a < ⊤) (s : Finset I)
    (hs : ∀ i ∈ s, a < value B (z i)) : a < value B (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ha
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact lt_of_lt_of_le (lt_min (hs i (by simp)) (ih (fun j hj => hs j (by simp [hj]))))
      (value_add_ge B _ _)
end

theorem product_values : Laws.product_values.{u,v,i,j} := by
  classical
  intro K _ L _ _ A B h I J _ _ x y hx hy c
  rcases isEmpty_or_nonempty (I × J) with he|⟨a,b⟩
  · exact Or.inr he
  left
  let t (i : I) (j : J) := algebraMap K L (c i j) * ((x i : L) * (y j : L))
  let z (i : I) := ∑ j, t i j
  have hunit (j : J) : value B (y j) = 0 := by
    let _ := (residueMap h).toAlgebra
    exact (isUnit_iff_value_zero B _).mp
      ((IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hy.ne_zero j))
  have ht (i : I) (j : J) :
      value B (t i j) = value B (algebraMap K L (c i j)) + value B (x i) := by
    simp only [t,value_mul,hunit,add_zero]
  have hm (i : I) : ∃ m, ∀ j, Divides A (c i m) (c i j) := by
    obtain ⟨m,_,hm⟩ := Finset.exists_min_image Finset.univ (fun j => value A (c i j))
      ⟨b,Finset.mem_univ _⟩
    exact ⟨m,fun j => (divides_iff_value_le A _ _).mpr (hm j (Finset.mem_univ _))⟩
  choose m hm using hm
  have hz (i : I) : value B (z i) =
      value B (algebraMap K L (c i (m i))) + value B (x i) := by
    have eq : z i = (∑ j, algebraMap K L (c i j) * (y j : L)) * (x i : L) := by
      simp only [z,t,Finset.sum_mul,mul_assoc,mul_comm (x i : L)]
    rw [eq,value_mul,row_value h y hy (c i) (m i) (hm i)]
  obtain ⟨r,_,hr⟩ := Finset.exists_min_image Finset.univ (fun i => value B (z i))
    ⟨a,Finset.mem_univ _⟩
  have low (i : I) := hr i (Finset.mem_univ _)
  have cos (i : I) (hi : value B (z i) ≠ ⊤) :
      ∃ g : Gamma B, value B (z i) = ↑g ∧ QuotientAddGroup.mk' (valueHom h).range g =
        ↑(finiteValue B (x i)) := by
    rw [hz,value_unit] at hi ⊢
    have hn : c i (m i) ≠ 0 := by intro e; simp [e] at hi
    let u := Units.mk0 _ hn
    change ∃ g, value B ↑(Units.map (algebraMap K L).toMonoidHom u) + _ = _ ∧ _
    rw [value_unit, ← valueMap_finiteValue h, ← WithTop.coe_add]
    refine ⟨_,rfl,?_⟩
    rw [map_add, show QuotientAddGroup.mk' (valueHom h).range (valueMap h (finiteValue A u)) = 0
      from (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩,zero_add]
    rfl
  have total : value B (∑ i, z i) = value B (z r) := by
    by_cases hn : value B (z r) = ⊤
    · have he (i : I) : z i = 0 := (value_eq_top_iff B _).mp
        (top_unique (hn ▸ low i))
      simp [he]
    have hs := strict_sum B z _ (lt_top_iff_ne_top.mpr hn) (Finset.univ.erase r) (by
      intro i hi
      refine lt_of_le_of_ne (low i) ?_
      intro eq
      obtain ⟨g,hg,hq⟩ := cos r hn
      obtain ⟨d,hd,hp⟩ := cos i (eq ▸ hn)
      have gd := WithTop.coe_eq_coe.mp (hg.symm.trans (eq.trans hd))
      subst d
      exact (Finset.mem_erase.mp hi).1 (hx (hp.symm.trans hq)))
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r), value_add_eq_min B _ _ hs.ne',
      min_eq_right hs.le]
  change IsLeast (Set.range (fun p : I × J => value B (t p.1 p.2))) (value B (∑ i, z i))
  rw [total]
  refine ⟨⟨(r,m r), (ht r _).trans (hz r).symm⟩,?_⟩
  rintro _ ⟨⟨i,j⟩,rfl⟩
  apply (low i).trans
  change _ ≤ value B (t i j)
  rw [hz,ht]
  exact add_le_add_left ((divides_iff_value_le B _ _).mp ((h _ _).mp (hm i j))) _

theorem product_linearIndependent {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L))
    {I : Type i} {J : Type j} (x : I → Lˣ) (y : J → B)
    (hx : Function.Injective (fun a => (↑(finiteValue B (x a)) : Gamma B ⧸ (valueHom h).range)))
    (hy : letI := (residueMap h).toAlgebra
          LinearIndependent (Residue A) (fun b => IsLocalRing.residue B (y b))) :
    LinearIndependent K (fun p : I × J => (x p.1 : L) * (y p.2 : L)) := by
  classical
  let _ := (residueMap h).toAlgebra
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let U := s.image Prod.fst
  let V := s.image Prod.snd
  let f : s → U × V := fun p =>
    (⟨p.val.1,Finset.mem_image_of_mem _ p.property⟩,⟨p.val.2,Finset.mem_image_of_mem _ p.property⟩)
  have hf : Function.Injective f := by
    intro a b e
    exact Subtype.ext (Prod.ext (congrArg (fun q : U × V => q.1.val) e)
      (congrArg (fun q : U × V => q.2.val) e))
  suffices H : LinearIndependent K (fun p : U × V => (x p.1 : L) * (y p.2 : L)) from H.comp f hf
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  rw [Fintype.sum_prod_type] at hc
  simp only [Algebra.smul_def] at hc
  have hv := product_values h (fun a : U => x a) (fun b : V => y b)
    (hx.comp Subtype.val_injective) (hy.comp _ Subtype.val_injective) (fun a b => c (a,b))
  rcases hv with hv|he
  · have le := hv.2 (Set.mem_range_self p)
    rw [hc,value_zero,top_le_iff,value_eq_top_iff] at le
    have ny : (y p.2 : L) ≠ 0 := by
      have hh := (IsLocalRing.residue_ne_zero_iff_isUnit _).mp (hy.ne_zero p.2.val)
      exact (hh.map B.subtype).ne_zero
    exact (map_eq_zero_iff (algebraMap K L) (algebraMap K L).injective).mp
      ((mul_eq_zero.mp le).resolve_right (mul_ne_zero (x p.1).ne_zero ny))
  · exact (he.false p).elim

theorem fundamental_inequality : Laws.fundamental_inequality.{u,v} := by
  classical
  intro K _ L _ _ A B h hfin
  let _ := (residueMap h).toAlgebra
  let Q := Gamma B ⧸ (valueHom h).range
  let J := Module.Free.ChooseBasisIndex (Residue A) (Residue B)
  let b : Module.Basis J (Residue A) (Residue B) := Module.Free.chooseBasis _ _
  have hs : Function.Surjective (fun x : Lˣ => (↑(finiteValue B x) : Q)) :=
    (QuotientAddGroup.mk'_surjective _).comp (finiteValue_surjective B)
  choose x hx using hs
  choose y hy using (fun j : J => IsLocalRing.residue_surjective (b j))
  have li := product_linearIndependent h x y (by
    intro a b e
    exact (hx a).symm.trans (e.trans (hx b))) (by
      change LinearIndependent (Residue A) (fun j => IsLocalRing.residue B (y j))
      simp_rw [hy]
      exact b.linearIndependent)
  let _ : Finite (Q × J) := li.finite
  obtain ⟨j⟩ := b.index_nonempty
  let _ : Finite Q := Finite.of_injective (fun q : Q => (q,j)) (by intro a b e; exact congrArg Prod.fst e)
  let _ : Finite J := Finite.of_injective (fun j : J => ((0 : Q),j)) (by intro a b e; exact congrArg Prod.snd e)
  let _ := Fintype.ofFinite Q
  let _ := Fintype.ofFinite J
  refine ⟨AddSubgroup.finiteIndex_of_finite_quotient,Module.Finite.of_basis b,?_⟩
  change Nat.card Q * Module.finrank (Residue A) (Residue B) ≤ _
  rw [Nat.card_eq_fintype_card,Module.finrank_eq_card_basis b,← Fintype.card_prod]
  exact li.fintype_card_le_finrank


theorem tame_finite_of_henselian {K L : Type u} [Field K] [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) (hf : FiniteDimensional K L)
    (ht : Tame A) (hb : Henselian B) : Tame B := by
  have hd := defectless_finite h hf ht.1 (JointFoundations.FND03.tame_defectless ht)
  have step (M : Type u) [Field M] [Algebra L M] (C : ValuationSubring M)
      (k : IsValuedEmbedding B C (algebraMap L M)) (hk : FiniteDimensional L M) :
      FiniteTameConditions k := by
    let _ := ((algebraMap L M).comp (algebraMap K L)).toAlgebra
    let _ : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' rfl
    let l : IsValuedEmbedding A C (algebraMap K M) := embedding_comp h k
    let _ : FiniteDimensional K M := Module.Finite.trans L M
    have hl := (ht.2 M C l (by infer_instance)).2.2.1 (by infer_instance)
    refine ⟨?_,?_,hd M C k hk⟩
    · let _ := ringExpChar.expChar (Residue A)
      let _ := expChar_of_injective_ringHom (residueMap h).injective (ringExpChar (Residue A))
      rw [ringExpChar.eq (Residue B) (ringExpChar (Residue A))]
      exact Nat.Coprime.of_dvd_left (by rw [(tower_degrees h k l hf hk).1]; exact dvd_mul_left _ _) hl.1
    · let _ := (residueMap h).toAlgebra
      let _ := (residueMap k).toAlgebra
      let _ := (residueMap l).toAlgebra
      let _ : IsScalarTower (Residue A) (Residue B) (Residue C) :=
        IsScalarTower.of_algebraMap_eq' (side_comp h k l).2
      let _ : Algebra.IsSeparable (Residue A) (Residue C) := hl.2.1
      exact Algebra.isSeparable_tower_top_of_isSeparable (Residue A) (Residue B) (Residue C)
  refine ⟨hb,?_⟩
  intro M _ _ C k ha
  refine ⟨hb,ha,step M C k,?_⟩
  intro E _ he
  have hi : IsValuedEmbedding B (C.comap E.val.toRingHom) (algebraMap L E) := by
    apply extends_iff_comap.mpr
    rw [ValuationSubring.comap_comap]
    exact extends_iff_comap.mp k
  exact ⟨hi,step E _ hi he⟩

theorem tame_finite : Laws.tame_finite.{u} := by
  intro K L _ _ _ A B h hf ht
  exact tame_finite_of_henselian h hf ht (henselian_algebraic ht.1 h)

end JointFoundations.FND03.Valued
