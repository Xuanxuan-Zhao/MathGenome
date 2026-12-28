import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.PseudoLimits
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Values
import Mathlib.Order.Cofinal
import Mathlib.SetTheory.Cardinal.Basic

noncomputable section
namespace JointFoundations.FND03.Valued
open Polynomial Filter IntermediateField
universe u v w
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}

theorem pseudo_separation :
  ∀ {L : Type v} [Field L] {B : ValuationSubring L}
    {I : Type w} [LinearOrder I] [NoMaxOrder I]
    {c : I → L} {γ : I → WithTop (Gamma B)}, PseudoConvergent B c γ →
    ∀ z : L, ¬ PseudoLimit B c γ z →
      ∃ δ, ∀ᶠ j in atTop, value B (z - c j) = δ ∧ δ < γ j := by
  intro L _ B I _ _ c γ hc z hn
  obtain ⟨i, hi⟩ := not_forall.mp hn
  refine ⟨min (value B (z - c i)) (γ i), ?_⟩
  filter_upwards [eventually_gt_atTop i] with j hj
  refine ⟨?_, lt_of_le_of_lt (min_le_right _ _) (hc.1 hj)⟩
  rw [show z - c j = z - c i - (c j - c i) by abel,
    value_sub_eq_min B _ _ (by rw [hc.2 i j hj]; exact hi), hc.2 i j hj]

open LinearOrderedAddCommGroupWithTop

theorem immediate_improve (h : IsValuedEmbedding A B f) (hi : Immediate h)
    (x : L) (hx : x ≠ 0) : ∃ a : K, value B x < value B (x - f a) := by
  obtain ⟨g,hg⟩ := hi.1 (finiteValue B (Units.mk0 x hx))
  obtain ⟨t,rfl⟩ := finiteValue_surjective A g
  rw [valueMap_finiteValue] at hg
  have ht : value B (f t) = value B x := by
    exact ((value_unit B (Units.map f.toMonoidHom t)).trans
        ((congrArg WithTop.some hg).trans (value_unit B (Units.mk0 x hx)).symm))
  have hnt : f t ≠ 0 := (map_ne_zero_iff f f.injective).mpr t.ne_zero
  have hv : value B (x / f t) = 0 := by
    rw [value_div, ht, sub_self_eq_zero_of_ne_top (mt (value_eq_top_iff B x).mp hx)]
  obtain ⟨r,hr⟩ := hi.2 (residue B (x / f t))
  obtain ⟨a,ha⟩ := IsLocalRing.residue_surjective r
  rw [← ha, ← residue_integral, residueMap_residue] at hr
  have hp : 0 < value B (x / f t - f a) :=
    (residue_eq_iff B ⟨_,(mem_iff_value_nonneg B _).mpr hv.ge⟩
      ⟨_,(h.mem_iff _).mp a.property⟩).mp hr.symm
  refine ⟨(a : K) * t, ?_⟩
  rw [map_mul, show x - f a * f t = (x / f t - f a) * f t by
    rw [sub_mul, div_mul_cancel₀ _ hnt], value_mul, ht]
  simpa using (add_lt_add_iff_left_of_ne_top (mt (value_eq_top_iff B x).mp hx)).mpr hp

theorem cofinal_family {D : Type v} [LinearOrder D] (p : K → D)
    (hp : ∀ a, ∃ b, p a < p b) :
    ∃ (I : Type v) (_ : LinearOrder I), Nonempty I ∧ WellFoundedLT I ∧ NoMaxOrder I ∧
      ∃ c : I → K, StrictMono (p ∘ c) ∧ ∀ a, ∃ i, p a < p (c i) := by
  let R := Set.range p
  let S : Set R := {a | ∀ b, WellOrderingRel b a → b < a}
  have hs : IsCofinal S := isCofinal_setOfPred_imp_lt WellOrderingRel
  have hc : ∀ i : S, ∃ a, p a = i.val.val := fun i => i.val.property
  choose c hc using hc
  have mono : StrictMono (p ∘ c) := by
    intro i j ij
    simp only [Function.comp_apply, hc]
    exact ij
  have co : ∀ a, ∃ i, p a < p (c i) := by
    intro a
    obtain ⟨b,hb⟩ := hp a
    obtain ⟨i,hi,hle⟩ := hs ⟨p b,b,rfl⟩
    exact ⟨⟨i,hi⟩, by rw [hc]; exact hb.trans_le hle⟩
  refine ⟨S, inferInstance, ⟨(co 0).choose⟩, ?_, ⟨?_⟩, c, mono, co⟩
  · apply (InvImage.wf (fun i : S => i.val) (IsWellOrder.wf (r := WellOrderingRel))).mono
    intro i j ij
    apply (trichotomous_of WellOrderingRel i.val j.val).resolve_right
    rintro (e|e)
    · exact ij.ne (Subtype.ext e)
    · exact (i.property _ e).asymm ij
  · intro i
    obtain ⟨j,hj⟩ := co (c i)
    exact ⟨j,mono.lt_iff_lt.mp hj⟩

theorem immediate_approx :
  ∀ {K : Type u} [Field K] {L : Type v} [Field L]
    {A : ValuationSubring K} {B : ValuationSubring L} {f : K →+* L}
    (h : IsValuedEmbedding A B f), Immediate h → ∀ x : L, x ∉ Set.range f →
    (∀ a : K, ∃ b : K, value B (x - f a) < value B (x - f b)) ∧
    ∃ (I : Type v) (_ : LinearOrder I), Nonempty I ∧ WellFoundedLT I ∧ NoMaxOrder I ∧
      ∃ c : I → K, Function.Injective c ∧
        PseudoConvergent B (f ∘ c) (fun i => value B (x - f (c i))) ∧
        ∀ a : K, ∃ i, value B (x - f a) < value B (x - f (c i)) := by
  intro K _ L _ A B f h hi x hx
  have hp : ∀ a : K, ∃ b : K, value B (x - f a) < value B (x - f b) := by
    intro a
    obtain ⟨d,hd⟩ := immediate_improve h hi (x - f a)
      (sub_ne_zero.mpr fun e => hx ⟨a,e.symm⟩)
    exact ⟨a+d, by rw [map_add, ← sub_sub]; exact hd⟩
  obtain ⟨I,o,ne,wf,nm,c,mono,co⟩ := cofinal_family (fun a => value B (x - f a)) hp
  refine ⟨hp,I,o,ne,wf,nm,c,fun _ _ e => mono.injective (congrArg (fun a => value B (x - f a)) e),
    ⟨mono,?_⟩,co⟩
  intro i j ij
  have he : value B (x - f (c i)) < value B (x - f (c j)) := mono ij
  simp only [Function.comp_apply]
  rw [show f (c j) - f (c i) = (x - f (c i)) - (x - f (c j)) by abel,
    value_sub_eq_min B _ _ he.ne, min_eq_left he.le]

private theorem ratio_unit {r : L} (hr : 0 < value B (r - 1)) : value B r = 0 := by
  have hh := value_add_eq_min B (r - 1) 1 (by rw [value_one]; exact hr.ne')
  rwa [sub_add_cancel, value_one, min_eq_right hr.le] at hh

private theorem ratio_mul {x y a b : L}
    (hx : 0 < value B (x / a - 1)) (hy : 0 < value B (y / b - 1)) :
    0 < value B (x * y / (a * b) - 1) := by
  rw [mul_div_mul_comm, show x / a * (y / b) - 1 =
    (x / a - 1) * (y / b) + (y / b - 1) by ring]
  apply lt_of_lt_of_le _ (value_add_ge B _ _)
  rw [value_mul, ratio_unit hy, add_zero]
  exact lt_min hx hy

private theorem prod_approx {I : Type w} [LinearOrder I] [NoMaxOrder I]
    {c : I → L} {γ : I → WithTop (Gamma B)} {z : L}
    (hc : PseudoConvergent B c γ) (hz : PseudoLimit B c γ z)
    (s : Multiset L) (hs : ∀ a ∈ s, ¬ PseudoLimit B c γ a) :
    ∀ᶠ i in atTop, (s.map (c i - ·)).prod ≠ 0 ∧
      0 < value B ((s.map (z - ·)).prod / (s.map (c i - ·)).prod - 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    obtain ⟨δ,hd⟩ := pseudo_separation hc a (hs a (by simp))
    filter_upwards [hd, ih (fun b hb => hs b (by simp [hb]))] with i hi h
    have lt : value B (c i - a) < value B (z - c i) := by
      rw [← neg_sub, value_neg, hi.1, hz i]
      exact hi.2
    have hn := mt (value_eq_top_iff B _).mpr lt.ne_top
    simp only [Multiset.map_cons, Multiset.prod_cons]
    refine ⟨mul_ne_zero hn h.1, ratio_mul ?_ h.2⟩
    rw [div_sub_one hn, show z - a - (c i - a) = z - c i by abel,
      value_div, LinearOrderedAddCommGroupWithTop.sub_pos]
    exact Or.inl lt

theorem immediate_of_ratio (h : IsValuedEmbedding A B f)
    (hp : ∀ x : L, x ≠ 0 → ∃ a : K, a ≠ 0 ∧ 0 < value B (x / f a - 1)) :
    Immediate h := by
  have he : ∀ (x : L) (a : K), a ≠ 0 → 0 < value B (x / f a - 1) →
      value B (f a) = value B x := by
    intro x a ha hh
    have hn := (map_ne_zero_iff f f.injective).mpr ha
    calc
      _ = value B (x / f a * f a) := by rw [value_mul, ratio_unit hh, zero_add]
      _ = _ := by rw [div_mul_cancel₀ _ hn]
  constructor
  · intro g
    obtain ⟨x,rfl⟩ := finiteValue_surjective B g
    obtain ⟨a,ha,hh⟩ := hp x x.ne_zero
    refine ⟨finiteValue A (Units.mk0 a ha), ?_⟩
    rw [valueMap_finiteValue, ← WithTop.coe_eq_coe, ← value_unit, ← value_unit]
    exact he x a ha hh
  · intro r
    by_cases hr : r = 0
    · exact ⟨0,by simp [hr]⟩
    obtain ⟨x,rfl⟩ := residue_surj B r
    have hv := (residue_ne_zero_iff B x).mp hr
    have hn : x ≠ 0 := by rintro rfl; simp at hv
    obtain ⟨a,ha,hh⟩ := hp x hn
    have hfa := (he x a ha hh).trans hv
    rw [div_sub_one ((map_ne_zero_iff f f.injective).mpr ha), value_div, hfa, sub_zero] at hh
    refine ⟨residue A a, ?_⟩
    rw [residueMap_residue]
    exact ((residue_eq_iff B ⟨x,(mem_iff_value_nonneg B _).mpr hv.ge⟩
      ⟨f a,(mem_iff_value_nonneg B _).mpr hfa.ge⟩).mpr hh).symm

theorem polynomial_approx [Algebra K L] [IsAlgClosed L]
    {I : Type w} [LinearOrder I] [NoMaxOrder I] {c : I → K}
    {γ : I → WithTop (Gamma B)} {z : L}
    (hc : PseudoConvergent B (algebraMap K L ∘ c) γ)
    (hz : PseudoLimit B (algebraMap K L ∘ c) γ z)
    (hm : ∀ y, IsAlgebraic K y → PseudoLimit B (algebraMap K L ∘ c) γ y →
        (minpoly K z).natDegree ≤ (minpoly K y).natDegree)
    (g : K[X]) (hg : g ≠ 0) (hd : g.natDegree < (minpoly K z).natDegree) :
    ∀ᶠ i in atTop, g.eval (c i) ≠ 0 ∧
      0 < value B (aeval z g / algebraMap K L (g.eval (c i)) - 1) := by
  let p := g.map (algebraMap K L)
  have hp : p ≠ 0 := by simp [p,hg]
  have hs : ∀ a ∈ p.roots, ¬ PseudoLimit B (algebraMap K L ∘ c) γ a := by
    intro a ha ha'
    have he : aeval a g = 0 := by
      rw [← eval_map_algebraMap]
      exact (mem_roots hp).mp ha
    exact hd.not_ge ((hm a ⟨g,hg,he⟩ ha').trans (natDegree_le_of_dvd (minpoly.dvd K a he) hg))
  filter_upwards [prod_approx hc hz p.roots hs] with i hi
  have hn := leadingCoeff_ne_zero.mpr hp
  have hev : algebraMap K L (g.eval (c i)) = p.eval (algebraMap K L (c i)) := by
    rw [← aeval_algebraMap_apply_eq_algebraMap_eval, ← eval_map_algebraMap]
  rw [hev, ← eval_map_algebraMap, (IsAlgClosed.splits p).eval_eq_prod_roots,
    (IsAlgClosed.splits p).eval_eq_prod_roots]
  constructor
  · intro h
    apply mul_ne_zero hn hi.1
    rw [← (IsAlgClosed.splits p).eval_eq_prod_roots, Function.comp_apply, ← hev, h, map_zero]
  · rw [mul_div_mul_left _ _ hn]
    exact hi.2

theorem algebraic_pseudo_limit :
  ∀ {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] [IsAlgClosed L]
    {A : ValuationSubring K} {B : ValuationSubring L},
    IsValuedEmbedding A B (algebraMap K L) →
    ∀ {I : Type w} [LinearOrder I] [Nonempty I] [NoMaxOrder I]
    (c : I → K) (γ : I → WithTop (Gamma B)),
    PseudoConvergent B (algebraMap K L ∘ c) γ →
    (∀ a : K, ¬ PseudoLimit B (algebraMap K L ∘ c) γ (algebraMap K L a)) →
    (∃ z, IsAlgebraic K z ∧ PseudoLimit B (algebraMap K L ∘ c) γ z) →
    ∃ z, IsAlgebraic K z ∧ PseudoLimit B (algebraMap K L ∘ c) γ z ∧
      (∀ y, IsAlgebraic K y → PseudoLimit B (algebraMap K L ∘ c) γ y →
        (minpoly K z).natDegree ≤ (minpoly K y).natDegree) ∧
      (∀ g : K[X], g ≠ 0 → g.natDegree < (minpoly K z).natDegree →
        ∀ᶠ i in atTop, g.eval (c i) ≠ 0 ∧
          0 < value B (aeval z g / algebraMap K L (g.eval (c i)) - 1)) ∧
      K⟮z⟯ ≠ ⊥ ∧ Algebra.IsAlgebraic K K⟮z⟯ ∧
      ∃ h : IsValuedEmbedding A (B.comap K⟮z⟯.val.toRingHom) (algebraMap K K⟮z⟯), Immediate h := by
  classical
  intro K _ L _ _ _ A B h I _ _ _ c γ hc hn hex
  let P : ℕ → Prop := fun n => ∃ z : L, IsAlgebraic K z ∧
    PseudoLimit B (algebraMap K L ∘ c) γ z ∧ (minpoly K z).natDegree = n
  have ex : ∃ n, P n := by
    obtain ⟨z,ha,hz⟩ := hex
    exact ⟨_,z,ha,hz,rfl⟩
  obtain ⟨z,ha,hz,hd⟩ := Nat.find_spec ex
  have hm : ∀ y, IsAlgebraic K y → PseudoLimit B (algebraMap K L ∘ c) γ y →
      (minpoly K z).natDegree ≤ (minpoly K y).natDegree := by
    intro y hy hy'
    rw [hd]
    exact Nat.find_min' ex ⟨y,hy,hy',rfl⟩
  have hp := polynomial_approx hc hz hm
  refine ⟨z,ha,hz,hm,hp,?_,?_,?_⟩
  · intro e
    have hz' := mem_adjoin_simple_self K z
    rw [e, IntermediateField.mem_bot] at hz'
    obtain ⟨a,he⟩ := hz'
    exact hn a (he.symm ▸ hz)
  · let := (IntermediateField.adjoin.powerBasis ha.isIntegral).finite
    exact Algebra.IsAlgebraic.of_finite _ _
  · let E := K⟮z⟯
    let D := B.comap E.val.toRingHom
    have hD : IsValuedEmbedding A D (algebraMap K E) := by
      apply extends_iff_comap.mpr
      rw [show D = B.comap E.val.toRingHom from rfl, ValuationSubring.comap_comap]
      exact extends_iff_comap.mp h
    have hB : IsValuedEmbedding D B E.val.toRingHom := extends_iff_comap.mpr rfl
    refine ⟨hD, immediate_of_ratio hD ?_⟩
    intro x hx
    let pb := IntermediateField.adjoin.powerBasis ha.isIntegral
    obtain ⟨g,hg,hxg⟩ := pb.exists_eq_aeval x
    have hg0 : g ≠ 0 := fun e => hx (by rw [hxg,e,map_zero])
    obtain ⟨i,hi,hi'⟩ := (hp g hg0 hg).exists
    refine ⟨g.eval (c i),hi,?_⟩
    have he : E.val x = aeval z g := by
      rw [hxg, ← aeval_algHom_apply]
      rfl
    rw [← value_one D, ← not_le, ← divides_iff_value_le, hB, map_one,
      divides_iff_value_le, value_one, not_le, map_sub, map_one, map_div₀]
    change 0 < value B (E.val x / algebraMap K L (g.eval (c i)) - 1)
    rwa [he]
end JointFoundations.FND03.Valued
