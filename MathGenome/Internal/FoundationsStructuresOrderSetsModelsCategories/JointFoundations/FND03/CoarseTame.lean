import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.CoarseTame
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Composition
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect

noncomputable section
namespace JointFoundations.FND03.Valued
open Module
universe u
variable {K L M : Type u} [Field K] [Field L] [Field M]
variable {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}

private theorem tameOfFinite (hh : Henselian A)
    (step : ∀ (F : Type u) [Field F] [Algebra K F] (B : ValuationSubring F)
      (h : IsValuedEmbedding A B (algebraMap K F)), FiniteDimensional K F →
        FiniteTameConditions h) : Tame A := by
  refine ⟨hh,?_⟩
  intro F _ _ B h ha
  refine ⟨hh,ha,step F B h,?_⟩
  intro E _ hf
  have i : IsValuedEmbedding A (B.comap E.val.toRingHom) (algebraMap K E) := by
    apply extends_iff_comap.mpr
    rw [ValuationSubring.comap_comap]
    exact extends_iff_comap.mp h
  exact ⟨i,step E _ i hf⟩

private theorem sepOfPerfect [Algebra K L] [FiniteDimensional K L]
    {B : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap K L))
    [PerfectField (Residue A)] :
    let := (residueMap h).toAlgebra
    Algebra.IsSeparable (Residue A) (Residue B) := by
  let := (residueMap h).toAlgebra
  have : FiniteDimensional (Residue A) (Residue B) :=
    (fundamental_inequality h inferInstance).2.1
  infer_instance

private theorem lowerStep [Algebra K L] [Algebra L M] [Algebra K M]
    [IsScalarTower K L M] [FiniteDimensional K L] [FiniteDimensional L M]
    [PerfectField (Residue A)] {B : ValuationSubring L} {C : ValuationSubring M}
    (h : IsValuedEmbedding A B (algebraMap K L))
    (k : IsValuedEmbedding B C (algebraMap L M))
    (l : IsValuedEmbedding A C (algebraMap K M))
    (ht : FiniteTameConditions l) : FiniteTameConditions h := by
  obtain ⟨e,f,_⟩ := tower_degrees h k l inferInstance inferInstance
  refine ⟨Nat.Coprime.of_dvd_left (by rw [e]; exact dvd_mul_right _ _) ht.1,
    sepOfPerfect h,le_antisymm ?_ (fundamental_inequality h inferInstance).2.2⟩
  apply le_of_mul_le_mul_right _ (Module.finrank_pos (R := L) (M := M))
  have eq := ht.2.2
  unfold DegreeEquality at eq
  rw [finrank_mul_finrank,eq,e,f,mul_mul_mul_comm]
  exact Nat.mul_le_mul_left _ (fundamental_inequality k inferInstance).2.2

private theorem charDown (U : ValuationSubring K) :
    ringExpChar K ∣ ringExpChar (Residue U) := by
  obtain ⟨p,hp⟩ := ExpChar.exists K
  rw [ringExpChar.eq K p]
  cases hp with
  | zero => exact one_dvd _
  | prime hp =>
    have : CharP U p := U.subtype.charP U.subtype_injective p
    have := CharP.of_ringHom_of_ne_zero (IsLocalRing.residue U) p hp.ne_zero
    let : Fact p.Prime := ⟨hp⟩
    rw [ringExpChar.eq (Residue U) p]



private theorem stagesOfTame [Algebra K L] [FiniteDimensional K L]
    (c : Composite A W U) (ht : Tame A) (s : Stages W U (algebraMap K L)) :
    let := (residueMap s.first).toAlgebra
    (Nat.Coprime (ramificationIndex s.first) (ringExpChar (Residue W)) ∧
      DegreeEquality s.first) ∧ FiniteTameConditions s.second := by
  obtain ⟨B,h,d⟩ := ((prolongations (L := L) c).2.1 s).exists
  let := (residueMap s.first).toAlgebra
  obtain ⟨_,hf,hw⟩ := fundamental_inequality s.first inferInstance
  have hu := (fundamental_inequality s.second hf).2.2
  obtain ⟨hc,_,he⟩ := (ht.2 L B h inferInstance).2.2.1 inferInstance
  unfold DegreeEquality at he
  rw [compositionIndex h s c d,compositionResidueDegree h s c d,mul_assoc] at he
  have ew : DegreeEquality s.first := le_antisymm
    (he.le.trans (Nat.mul_le_mul_left _ hu)) hw
  have pos : 0 < ramificationIndex s.first := by
    have hp : 0 < finrank K L := finrank_pos
    rw [he] at hp
    exact Nat.pos_of_mul_pos_right hp
  have eu : DegreeEquality s.second := Nat.eq_of_mul_eq_mul_left pos
    ((show finrank K L = _ from ew).symm.trans he)
  obtain ⟨e,_⟩ := c.residueEquiv
  have : PerfectField (Residue A) := tame_residue_perfect ht
  have : PerfectField (Residue U) := PerfectField.of_ringEquiv e
  let := ringExpChar.expChar (Residue A)
  let := expChar_of_injective_ringHom (f := e.toRingHom) e.injective (ringExpChar (Residue A))
  have eq := ringExpChar.eq (Residue U) (ringExpChar (Residue A))
  rw [compositionIndex h s c d,← eq] at hc
  exact ⟨⟨Nat.Coprime.of_dvd_right (charDown U) (Nat.Coprime.of_dvd_left
    (dvd_mul_right _ _) hc),ew⟩,Nat.Coprime.of_dvd_left (dvd_mul_left _ _) hc,
    sepOfPerfect s.second,eu⟩

private theorem factorBasis {N : Type u} [Field N] [Algebra K L] [Algebra K M]
    [Algebra K N] [FiniteDimensional K L] (f : L →ₐ[K] N) (g : M →ₐ[K] N)
    (h : ∀ i, f (finBasis K L i) ∈ g.range) : Nonempty (L →ₐ[K] M) := by
  have le : (⊤ : Submodule K L) ≤ g.range.toSubmodule.comap f.toLinearMap := by
    rw [← (finBasis K L).span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  exact ⟨(AlgEquiv.ofInjective g g.injective).symm.toAlgHom.comp
    (f.codRestrict g.range (fun x => le (Submodule.mem_top)))⟩

private theorem finiteResidueLift (W : ValuationSubring K) (F : Type u) [Field F]
    [Algebra (Residue W) F] [FiniteDimensional (Residue W) F] :
    ∃ (E : IntermediateField K (AlgebraicClosure K)) (_ : FiniteDimensional K E)
      (S : ValuationSubring E) (a : IsValuedEmbedding W S (algebraMap K E)),
      let := (residueMap a).toAlgebra
      Nonempty (F →ₐ[Residue W] Residue S) := by
  classical
  obtain ⟨T,t⟩ := exists_extension W (algebraMap K (AlgebraicClosure K))
  let := (residueMap t).toAlgebra
  have := residue_isAlgClosed T
  let f : F →ₐ[Residue W] Residue T := IsAlgClosed.lift
  choose x hx using fun i => IsLocalRing.residue_surjective (R := T)
    (f (finBasis (Residue W) F i))
  let y := fun i => (x i : AlgebraicClosure K)
  let E := IntermediateField.adjoin K (Set.range y)
  let := (Set.finite_range y).to_subtype
  have hf : FiniteDimensional K E :=
    IntermediateField.finiteDimensional_adjoin (fun z _ => Algebra.IsIntegral.isIntegral z)
  let S := T.comap E.val.toRingHom
  have b : IsValuedEmbedding S T E.val.toRingHom := extends_iff_comap.mpr rfl
  have a : IsValuedEmbedding W S (algebraMap K E) := by
    apply extends_iff_comap.mpr
    unfold S
    rw [ValuationSubring.comap_comap]
    exact extends_iff_comap.mp t
  refine ⟨E,hf,S,a,?_⟩
  let := (residueMap a).toAlgebra
  have eq := (side_comp a b t).2
  let g : Residue S →ₐ[Residue W] Residue T :=
    ⟨residueMap b,fun z => DFunLike.congr_fun eq.symm z⟩
  apply factorBasis f g
  intro i
  let z : E := ⟨y i,IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  refine ⟨residue S z,?_⟩
  change residueMap b (residue S z) = _
  rw [residueMap_residue]
  exact (residue_integral T (x i)).trans (hx i)

theorem tame_composite : Laws.tame_composite.{u} := by
  intro K _ A W U c ht
  obtain ⟨hw,hu⟩ := (henselian_composite c).mp ht.1
  have tu : Tame U := by
    apply tameOfFinite hu
    intro F _ _ V h hf
    obtain ⟨E,hE,S,a,⟨f⟩⟩ := finiteResidueLift W F
    let := (residueMap a).toAlgebra
    let := f.toRingHom.toAlgebra
    let : IsScalarTower (Residue W) F (Residue S) :=
      IsScalarTower.of_algebraMap_eq (fun z => (f.commutes z).symm)
    obtain ⟨Z,k⟩ := exists_extension V f.toRingHom
    have l : IsValuedEmbedding U Z (residueMap a) := by
      intro x y
      refine (h x y).trans ?_
      have d := k (algebraMap (Residue W) F x) (algebraMap (Residue W) F y)
      change Divides V _ _ ↔ Divides Z (f (algebraMap (Residue W) F x)) (f (algebraMap (Residue W) F y)) at d
      rw [f.commutes,f.commutes] at d
      exact d
    have : FiniteDimensional (Residue W) (Residue S) :=
      (fundamental_inequality a hE).2.1
    have : FiniteDimensional F (Residue S) :=
      Module.Finite.of_restrictScalars_finite (Residue W) F (Residue S)
    obtain ⟨e,_⟩ := c.residueEquiv
    have : PerfectField (Residue A) := tame_residue_perfect ht
    have : PerfectField (Residue U) := PerfectField.of_ringEquiv e
    exact lowerStep h k l (stagesOfTame c ht ⟨S,a,Z,l⟩).2
  refine ⟨tameOfFinite hw ?_,tu⟩
  intro L _ _ S a hf
  obtain ⟨V,b⟩ := exists_extension U (residueMap a)
  obtain ⟨hc,he⟩ := (stagesOfTame c ht ⟨S,a,V,b⟩).1
  have : PerfectField (Residue W) := tame_perfect tu
  exact ⟨hc,sepOfPerfect a,he⟩

end JointFoundations.FND03.Valued
