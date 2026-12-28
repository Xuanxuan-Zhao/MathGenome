import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeDisjoint
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Polynomial.IsIntegral

namespace JointFoundations.FND03.Valued
open Polynomial IntermediateField
open private eval_res eval_field from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
open private perfect_of_roots from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect
universe u v w z
variable {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
  {A : ValuationSubring E} {V : ValuationSubring M}

private theorem descend_root (i : IsValuedEmbedding A V (algebraMap E M))
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (p : A[X]) (hp : p ≠ 0) (x : V) (hx : (p.map (integralMap i)).eval x = 0) :
    ∃ y : A, integralMap i y = x := by
  have ha : IsAlgebraic E (x : M) := by
    refine ⟨p.map A.subtype, (fun h => hp (Polynomial.map_injective _ A.subtype_injective (h.trans (Polynomial.map_zero _).symm))), ?_⟩
    rw [← eval_field i, hx, map_zero]
  obtain ⟨y,hy⟩ := hc x ha
  exact ⟨⟨y, (i.mem_iff y).mpr (hy.symm ▸ x.property)⟩, Subtype.ext hy⟩

theorem relative_perfect_henselian (i : IsValuedEmbedding A V (algebraMap E M))
    (ht : Tame V) (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) :
    PerfectField E ∧ Henselian A := by
  constructor
  · have := tame_perfect ht
    apply perfect_of_roots
    intro p hp hchar a
    have := charP_of_injective_ringHom (algebraMap E M).injective p
    obtain ⟨x,hx⟩ := surjective_frobenius M p (algebraMap E M a)
    change x ^ p = algebraMap E M a at hx
    obtain ⟨y,rfl⟩ := hc x (IsAlgebraic.of_pow hp.out.pos (hx.symm ▸ isAlgebraic_algebraMap a))
    exact ⟨y,(algebraMap E M).injective (by rw [map_pow,hx])⟩
  · intro p a ha hd
    have hp : p ≠ 0 := by rintro rfl; simp at hd
    obtain ⟨x,hx,he⟩ := ht.1 (p.map (integralMap i)) (residueMap i a)
      (by rw [eval_res,ha,map_zero]) (by
        rw [derivative_map] at hd
        rw [derivative_map, derivative_map, eval_res]
        exact (_root_.map_ne_zero_iff _ (residueMap i).injective).mpr hd)
    obtain ⟨y,rfl⟩ := descend_root i hc p hp x he
    refine ⟨y,(residueMap i).injective ?_, ?_⟩
    · exact (IsLocalRing.ResidueField.map_residue (integralMap i) y).trans hx
    · have inj : Function.Injective (integralMap i) :=
        fun b c e => Subtype.ext ((algebraMap E M).injective (congrArg V.subtype e))
      apply inj
      rw [map_zero, ← eval₂_at_apply, ← eval_map]
      exact he

theorem relative_residue (i : IsValuedEmbedding A V (algebraMap E M))
    (hh : Henselian V) (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M)) :
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    IsPurelyInseparable (Residue A) (Residue V) := by
  let := (residueMap i).toAlgebra
  intro ha
  apply isPurelyInseparable_iff.mpr
  intro a
  have hi := Algebra.IsIntegral.isIntegral (R := Residue A) a
  refine ⟨hi, fun hs => ?_⟩
  obtain ⟨p,hp⟩ := Polynomial.map_surjective (IsLocalRing.residue A)
    IsLocalRing.residue_surjective (minpoly (Residue A) a)
  have h0 : p ≠ 0 := by
    intro e
    exact minpoly.ne_zero hi (by rw [← hp,e,Polynomial.map_zero])
  have eq : (p.map (integralMap i)).map (IsLocalRing.residue V) =
      (minpoly (Residue A) a).map (algebraMap (Residue A) (Residue V)) := by
    rw [← hp,Polynomial.map_map,Polynomial.map_map]
    exact congrArg (fun f => p.map f) (RingHom.ext fun c =>
      (IsLocalRing.ResidueField.map_residue (integralMap i) c).symm)
  obtain ⟨x,hx,he⟩ := hh (p.map (integralMap i)) a
    (by rw [eq,eval_map]; exact minpoly.aeval _ _)
    (by
      rw [eq,derivative_map,eval_map]
      exact Polynomial.Separable.aeval_derivative_ne_zero hs (minpoly.aeval _ _))
  obtain ⟨y,rfl⟩ := descend_root i hc p h0 x he
  exact ⟨IsLocalRing.residue A y, (IsLocalRing.ResidueField.map_residue (integralMap i) y).trans hx⟩

variable {B : Type w} [Field B] [Algebra E B] [FiniteDimensional E B]
    {L : Type z} [Field L] [Algebra E L] [Algebra M L] [Algebra B L]
    [IsScalarTower E M L] [IsScalarTower E B L]

private theorem relative_degree [PerfectField E]
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hg : adjoin M (Set.range (algebraMap B L)) = ⊤) :
    Module.finrank M L = Module.finrank E B := by
  obtain ⟨b,hb⟩ := Field.exists_primitive_element E B
  let f := IsScalarTower.toAlgHom E B L
  have hgen : M⟮f b⟯ = ⊤ := by
    apply top_unique
    rw [← hg,adjoin_le_iff]
    rintro _ ⟨c,rfl⟩
    have h : E⟮b⟯ ≤ (M⟮f b⟯.restrictScalars E).comap f :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self M (f b))
    exact h (show c ∈ E⟮b⟯ by rw [hb]; trivial)
  have hi : IsIntegral E b := .of_finite E b
  have hj : IsIntegral E (f b) := hi.map f
  have he : (minpoly E (f b)).map (algebraMap E M) = minpoly M (f b) := by
    apply minpoly.map_algebraMap hj
    rw [lifts_iff_coeff_lifts]
    intro n
    exact hc _ (isIntegral_coeff_of_dvd _ _ (minpoly.monic hj)
      (minpoly.monic hj.tower_top) (minpoly.dvd_map_of_isScalarTower E M (f b)) n).isAlgebraic
  have d := adjoin.finrank (show IsIntegral M (f b) from hj.tower_top)
  rw [hgen,finrank_top',← he,natDegree_map,minpoly.algHom_eq f f.injective,
    ← adjoin.finrank hi,hb,finrank_top'] at d
  exact d


theorem relative_compositum [PerfectField E]
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hg : adjoin M (Set.range (algebraMap B L)) = ⊤) :
    FiniteDimensional M L ∧ Module.finrank M L = Module.finrank E B ∧
    ∀ x : L, IsAlgebraic B x → x ∈ Set.range (algebraMap B L) := by
  have d := relative_degree hc hg
  have pos : 0 < Module.finrank E B := Module.finrank_pos
  refine ⟨?_, d, ?_⟩
  · by_contra h
    exact pos.ne' (d.symm.trans (Module.finrank_of_infinite_dimensional h))
  intro x hx
  have : FiniteDimensional B B⟮x⟯ := adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional E B⟮x⟯ := Module.Finite.trans B _
  have hg' : adjoin M (Set.range (algebraMap B⟮x⟯ L)) = ⊤ := by
    apply top_unique
    rw [← hg]
    apply adjoin.mono
    rintro _ ⟨b,rfl⟩
    exact ⟨algebraMap B B⟮x⟯ b,rfl⟩
  have : IsScalarTower E B⟮x⟯ L := IsScalarTower.of_algebraMap_eq fun e => by
    rw [IsScalarTower.algebraMap_apply E B B⟮x⟯, IsScalarTower.algebraMap_apply E B L]
    rfl
  have d' := relative_degree hc hg'
  have h1 : Module.finrank B B⟮x⟯ = 1 := by
    apply Nat.eq_of_mul_eq_mul_left pos
    rw [Module.finrank_mul_finrank, mul_one, ← d', d]
  apply mem_bot.mp
  rw [← finrank_eq_one_iff.mp h1]
  exact mem_adjoin_simple_self B x

private theorem residue_tower {K : Type w} [Field K] [Algebra M K] [Algebra E K]
    [IsScalarTower E M K] {W : ValuationSubring K}
    (i : IsValuedEmbedding A V (algebraMap E M))
    (j : IsValuedEmbedding V W (algebraMap M K))
    (l : IsValuedEmbedding A W (algebraMap E K)) :
    residueMap l = (residueMap j).comp (residueMap i) := by
  generalize he : algebraMap E K = f at l ⊢
  rw [IsScalarTower.algebraMap_eq E M K] at he
  subst f
  exact (side_comp i j l).2

theorem relative_compositum_residue {A : ValuationSubring E} {V : ValuationSubring M}
    {W : ValuationSubring B} {U : ValuationSubring L}
    (i : IsValuedEmbedding A V (algebraMap E M))
    (k : IsValuedEmbedding A W (algebraMap E B))
    (l : IsValuedEmbedding V U (algebraMap M L))
    (j : IsValuedEmbedding W U (algebraMap B L)) (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hg : adjoin M (Set.range (algebraMap B L)) = ⊤) :
    letI := (residueMap i).toAlgebra
    letI := (residueMap j).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue V) →
    Algebra.IsAlgebraic (Residue W) (Residue U) ∧
    IsPurelyInseparable (Residue W) (Residue U) := by
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  intro ha
  have := (relative_perfect_henselian i ht hc).1
  obtain ⟨hfin,_,hclosed⟩ := relative_compositum hc hg
  have t : IsValuedEmbedding A U (algebraMap E L) := by
    rw [IsScalarTower.algebraMap_eq E M L]
    exact embedding_comp i l
  let := (residueMap t).toAlgebra
  let := (residueMap k).toAlgebra
  let := (residueMap l).toAlgebra
  have : IsScalarTower (Residue A) (Residue V) (Residue U) :=
    IsScalarTower.of_algebraMap_eq' (residue_tower i l t)
  have : IsScalarTower (Residue A) (Residue W) (Residue U) :=
    IsScalarTower.of_algebraMap_eq' (residue_tower k j t)
  have : Algebra.IsAlgebraic (Residue V) (Residue U) := residue_algebraic l
  have : Algebra.IsAlgebraic (Residue A) (Residue U) :=
    Algebra.IsAlgebraic.trans _ (Residue V) _
  have halg : Algebra.IsAlgebraic (Residue W) (Residue U) :=
    Algebra.IsAlgebraic.tower_top (K := Residue A) _
  exact ⟨halg, relative_residue j (henselian_algebraic ht.1 l) hclosed halg⟩

end JointFoundations.FND03.Valued
