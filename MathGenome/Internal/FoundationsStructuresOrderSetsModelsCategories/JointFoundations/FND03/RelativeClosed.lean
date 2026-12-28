import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.RelativeClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeSides
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
import Mathlib.FieldTheory.Normal.Closure

namespace JointFoundations.FND03.Valued
open IntermediateField Ramification
open private unique_galois from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.HenselUnique
open private residue_tower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeDisjoint
open private degree_trans degree_one from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePart
universe u v
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false

variable {E : Type u} [Field E] {M : Type v} [Field M] [Algebra E M]
  {A : ValuationSubring E} {V : ValuationSubring M}
  {N : Type u} [Field N] [Algebra E N] [FiniteDimensional E N]
  {W : ValuationSubring N}

private theorem compare_degree [PerfectField E] [PerfectField (Residue A)]
    (i : IsValuedEmbedding A V (algebraMap E M))
    (k : IsValuedEmbedding A W (algebraMap E N))
    (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hs : Function.Surjective (residueMap i))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V))
    {L : Type v} [Field L] [Algebra E L] [Algebra M L] [Algebra N L]
    [IsScalarTower E M L] [IsScalarTower E N L]
    (hg : adjoin M (Set.range (algebraMap N L)) = ⊤)
    {U : ValuationSubring L} (l : IsValuedEmbedding V U (algebraMap M L))
    (j : IsValuedEmbedding W U (algebraMap N L)) :
    ∃ e : ℕ, e.Coprime (ringExpChar (Residue A)) ∧
      Module.finrank E N = residueDegree k * e := by
  obtain ⟨hf,he,-⟩ := relative_compositum hc hg
  have t : IsValuedEmbedding A U (algebraMap E L) := by
    rw [IsScalarTower.algebraMap_eq E M L]
    exact embedding_comp i l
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
  have : FiniteDimensional (Residue A) (Residue W) := (fundamental_inequality k inferInstance).2.1
  have : FiniteDimensional (Residue V) (Residue U) := (fundamental_inequality l hf).2.1
  have := Algebra.IsAlgebraic.trans (Residue A) (Residue V) (Residue U)
  have := Algebra.isSeparable_tower_top_of_isSeparable (Residue A) (Residue W) (Residue U)
  have dj : Module.finrank (Residue W) (Residue U) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      (IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _)
  have di : Module.finrank (Residue A) (Residue V) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(residueMap i).injective, hs⟩
  have df : residueDegree k = residueDegree l := by
    have eq := (Module.finrank_mul_finrank (Residue A) (Residue W) (Residue U)).trans
      (Module.finrank_mul_finrank (Residue A) (Residue V) (Residue U)).symm
    rw [dj,di,mul_one,one_mul] at eq
    exact eq
  have hl := (ht.2 L U l inferInstance).2.2.1 hf
  refine ⟨ramificationIndex l,?_,?_⟩
  · let := ringExpChar.expChar (Residue A)
    let := expChar_of_injective_ringHom (residueMap i).injective (ringExpChar (Residue A))
    rw [← ringExpChar.eq (Residue V) (ringExpChar (Residue A))]
    exact hl.1
  · rw [df,mul_comm,← he]
    exact hl.2.2

private theorem galois_degree [PerfectField E] [PerfectField (Residue A)] [IsGalois E N]
    (i : IsValuedEmbedding A V (algebraMap E M))
    (k : IsValuedEmbedding A W (algebraMap E N))
    (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hs : Function.Surjective (residueMap i))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V)) :
    ∃ e : ℕ, e.Coprime (ringExpChar (Residue A)) ∧
      Module.finrank E N = residueDegree k * e := by
  let C := AlgebraicClosure M
  let f : N →ₐ[E] C := IsAlgClosed.lift
  let L := adjoin M (Set.range f)
  let g : N →ₐ[E] L := f.codRestrict (L.restrictScalars E).toSubalgebra fun x =>
    subset_adjoin M _ ⟨x,rfl⟩
  letI := g.toRingHom.toAlgebra
  have : IsScalarTower E N L := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  have hg : adjoin M (Set.range (algebraMap N L)) = ⊤ := by
    let D := adjoin M (Set.range (algebraMap N L))
    have le : L ≤ D.map L.val := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨x,rfl⟩
      exact ⟨g x,subset_adjoin M _ ⟨x,rfl⟩,rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,e⟩ := le x.property
    exact (show y = x from Subtype.ext e) ▸ hy
  obtain ⟨U,l⟩ := exists_extension V (algebraMap M L)
  have t : IsValuedEmbedding A U (algebraMap E L) := embedding_comp i l
  have d : IsValuedEmbedding A (U.comap (algebraMap N L)) (algebraMap E N) := by
    apply extends_iff_comap.mpr
    rw [ValuationSubring.comap_comap, ← IsScalarTower.algebraMap_eq E N L]
    exact extends_iff_comap.mp t
  have j : IsValuedEmbedding W U (algebraMap N L) :=
    extends_iff_comap.mpr (unique_galois (relative_perfect_henselian i ht hc).2 d k)
  exact compare_degree i k ht hc hs ha hg l j

open private cast_nonzero from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Radicals

private theorem normal_tame [PerfectField (Residue A)] [IsGalois E N]
    (k : IsValuedEmbedding A W (algebraMap E N)) (hh : Henselian A)
    (e : ℕ) (he : e.Coprime (ringExpChar (Residue A)))
    (hd : Module.finrank E N = residueDegree k * e) : FiniteTameConditions k := by
  letI := (residueMap k).toAlgebra
  have : FiniteDimensional (Residue A) (Residue W) := (fundamental_inequality k inferInstance).2.1
  have sep : Algebra.IsSeparable (Residue A) (Residue W) := inferInstance
  obtain ⟨x,hu,hg,j,P,hp,_,hi,_,r,_,_,b,hb,_⟩ := tame_part.{u,u,u,u} k hh
  let I := E⟮(x : N)⟯
  have di : Module.finrank E I = residueDegree k := by
    have hs := hg.trans ((separableClosure.eq_top_iff _ _).mpr sep)
    have hf := adjoin.finrank (Algebra.IsIntegral.isIntegral (R := Residue A) (IsLocalRing.residue W x))
    rw [hs,IntermediateField.finrank_top'] at hf
    exact hu.2.1.trans hf.symm
  have dn : Module.finrank I N = e := by
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := E) (M := I))
    rw [Module.finrank_mul_finrank,di,hd]
  have dv := Subgroup.card_dvd_of_le ((IntermediateField.le_iff_le P I).mp hi)
  rw [IsGalois.card_fixingSubgroup_eq_finrank,dn] at dv
  have trivialP : P = ⊥ := by
    apply Subgroup.card_eq_one.mp
    by_contra ne
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd ne
    exact cast_nonzero _ (ringExpChar.expChar (Residue A)) hq.pos (he.of_dvd_left (hqd.trans dv))
      (prime_zero (invariant k hh) P hp k hq hqd)
  have d : Module.finrank (fixedField P) N = 1 := by
    rw [trivialP,fixedField_bot]
    apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := E) (M := (⊤ : IntermediateField E N)))
    rw [Module.finrank_mul_finrank,finrank_top',mul_one]
  have c : IsValuedEmbedding (W.comap (fixedField P).val.toRingHom) W
      (algebraMap (fixedField P) N) := extends_iff_comap.mpr rfl
  have eq : DegreeEquality k := degree_trans b c k hb (degree_one c d)
  have er : ramificationIndex k = e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < residueDegree k from Module.finrank_pos)
    rw [mul_comm,← hd]
    exact Eq.symm eq
  exact ⟨er.symm ▸ he,sep,eq⟩

private theorem tame_below [PerfectField (Residue A)]
    (k : IsValuedEmbedding A W (algebraMap E N))
    {L : Type u} [Field L] [Algebra E L] [Algebra N L] [IsScalarTower E N L]
    [FiniteDimensional N L] {U : ValuationSubring L}
    (j : IsValuedEmbedding W U (algebraMap N L))
    (t : IsValuedEmbedding A U (algebraMap E L))
    (ht : FiniteTameConditions t) : FiniteTameConditions k := by
  obtain ⟨de,df,-⟩ := tower_degrees k j t inferInstance inferInstance
  obtain ⟨_,hf,le⟩ := fundamental_inequality k inferInstance
  letI := (residueMap k).toAlgebra
  have : FiniteDimensional (Residue A) (Residue W) := hf
  refine ⟨ht.1.of_dvd_left (by rw [de]; exact dvd_mul_right _ _),inferInstance,?_⟩
  have eq := ht.2.2
  unfold DegreeEquality at eq ⊢
  rw [← Module.finrank_mul_finrank E N L,de,df,mul_mul_mul_comm (ramificationIndex k)] at eq
  apply le_antisymm _ le
  apply le_of_mul_le_mul_right _ (Module.finrank_pos (R := N) (M := L))
  rw [eq]
  exact Nat.mul_le_mul_left _ (fundamental_inequality j inferInstance).2.2

private theorem finite_descent [PerfectField E] [PerfectField (Residue A)]
    (i : IsValuedEmbedding A V (algebraMap E M))
    (ht : Tame V)
    (hc : ∀ x : M, IsAlgebraic E x → x ∈ Set.range (algebraMap E M))
    (hs : Function.Surjective (residueMap i))
    (ha : letI := (residueMap i).toAlgebra
          Algebra.IsAlgebraic (Residue A) (Residue V))
    (k : IsValuedEmbedding A W (algebraMap E N)) : FiniteTameConditions k := by
  let C := AlgebraicClosure N
  have : IsAlgClosure E C := ⟨inferInstance, Algebra.IsAlgebraic.trans E N C⟩
  let L := normalClosure E N C
  have : IsGalois E L := IsGalois.mk
  have : FiniteDimensional N L := Module.Finite.of_restrictScalars_finite E N L
  obtain ⟨U,j⟩ := exists_extension W (algebraMap N L)
  have t : IsValuedEmbedding A U (algebraMap E L) := by
    rw [IsScalarTower.algebraMap_eq E N L]
    exact embedding_comp k j
  obtain ⟨e,he,hd⟩ := galois_degree i t ht hc hs ha
  exact tame_below k j t (normal_tame t (relative_perfect_henselian i ht hc).2 e he hd)

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy

theorem relative_closed : Laws.relative_closed.{u,v} := by
  intro E _ M _ _ A V i p _ _ ht hc
  letI := (residueMap i).toAlgebra
  intro ha
  obtain ⟨perf,hh⟩ := relative_perfect_henselian i ht hc
  obtain ⟨pr,hs,_,tf⟩ := relative_sides i p ht hc ha
  refine ⟨⟨hh,?_⟩,hs,tf,?_⟩
  · intro F _ _ B k alg
    refine ⟨hh,alg,fun _ => finite_descent i ht hc hs ha k,?_⟩
    intro D _ _
    exact ⟨restrict_extension k D,finite_descent i ht hc hs ha (restrict_extension k D)⟩
  · intro tors
    refine ⟨?_,hs⟩
    intro g
    obtain ⟨n,hn,en⟩ := tors g
    exact (QuotientAddGroup.eq_zero_iff g).mp (tf _ n hn en)

end JointFoundations.FND03.Valued
