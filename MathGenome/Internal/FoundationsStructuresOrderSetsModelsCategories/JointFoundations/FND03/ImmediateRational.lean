import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateRational
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField ValuedSyntax
open private near_iff near_flip near_map near_val near_res from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ApproxEmbed
open private transport_lt transport_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
universe u v w k t s i
variable {K : Type u} [Field K] {L : Type v} [Field L]
  {A : ValuationSubring K} {B : ValuationSubring L}

private theorem degree_one {F : Type u} [Field F] [Algebra K F]
    {C : ValuationSubring F} (hd : Defectless A)
    (h : IsValuedEmbedding A C (algebraMap K F)) (hi : Immediate h)
    [FiniteDimensional K F] : Module.finrank K F = 1 := by
  have he : ramificationIndex h = 1 :=
    AddSubgroup.index_eq_one.mpr (AddMonoidHom.range_eq_top.mpr hi.1)
  have hf : residueDegree h = 1 := by
    let := (residueMap h).toAlgebra
    exact Module.finrank_of_bijective_algebraMap (R := Residue A) (S := Residue C)
      ⟨(residueMap h).injective, hi.2⟩
  rw [show Module.finrank K F = _ from hd F C h inferInstance, he, hf, one_mul]

private theorem shrink_degree [Algebra K L] [FiniteDimensional K L]
    (hd : Defectless A) (h : IsValuedEmbedding A B (algebraMap K L)) (hi : Immediate h)
    (F : Type u) [Field F] (e : F ≃+* L) : Module.finrank K L = 1 := by
  let b := e.symm.toRingHom.comp (algebraMap K L)
  let := b.toAlgebra
  have eb (a : K) : e (algebraMap K F a) = algebraMap K L a := e.apply_symm_apply _
  let d : F ≃ₐ[K] L := { e with commutes' := eb }
  have : FiniteDimensional K F := d.symm.toLinearEquiv.finiteDimensional
  let C := B.comap e.toRingHom
  have j : IsValuedEmbedding C B e.toRingHom := extends_iff_comap.mpr rfl
  have hb : IsValuedEmbedding A C (algebraMap K F) := by
    intro x y
    rw [j]
    change _ ↔ Divides B (e (algebraMap K F x)) (e (algebraMap K F y))
    rw [eb, eb]
    exact h x y
  rw [← d.toLinearEquiv.finrank_eq]
  apply degree_one hd hb
  apply immediate_of_ratio hb
  intro x hx
  have hn : e x ≠ 0 := (map_ne_zero e).mpr hx
  obtain ⟨a,ha⟩ := immediate_improve h hi (e x) hn
  have hp : 0 < value B (algebraMap K L a / e x - 1) := by
    rw [near_iff hn, ← neg_sub, value_neg]
    exact ha
  refine ⟨a, ?_, (near_map j _ _).mpr ?_⟩
  · rintro rfl
    simp at ha
  · change 0 < value B (e x / e (algebraMap K F a) - 1)
    rw [eb]
    exact near_flip hn hp

theorem noAlgebraicPseudoLimit : Laws.noAlgebraicPseudoLimit.{u,v,i} := by
  intro K _ L _ _ _ A B hd h I _ _ _ c γ hc he a ha hp
  obtain ⟨z,hz,_,_,_,hne,_,j,hj⟩ :=
    algebraic_pseudo_limit h c γ hc he ⟨a,ha,hp⟩
  have := IntermediateField.adjoin.finiteDimensional hz.isIntegral
  let emb : K⟮z⟯ →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have : Small.{u} K⟮z⟯ := small_of_injective emb.injective
  exact hne (IntermediateField.finrank_eq_one_iff.mp
    (shrink_degree hd j hj (Shrink.{u} K⟮z⟯) (equivShrink K⟮z⟯).symm.ringEquiv))

private theorem common_sides [Algebra K L] {M : Type w} [Field M] [Algebra K M]
    {D : ValuationSubring M} (h : IsValuedEmbedding A B (algebraMap K L)) (hi : Immediate h)
    (f : L →ₐ[K] M) (hf : IsValuedEmbedding B D f.toRingHom) (z : L) :
    ∃ a : K,
      value B z = value B (algebraMap K L a) ∧ value D (f z) = value D (algebraMap K M a) ∧
      residue B z = residue B (algebraMap K L a) ∧ residue D (f z) = residue D (algebraMap K M a) := by
  by_cases hz : z = 0
  · exact ⟨0, by simp [hz]⟩
  obtain ⟨a,ha⟩ := immediate_improve h hi z hz
  have hp : 0 < value B (algebraMap K L a / z - 1) := by
    rw [near_iff hz, ← neg_sub, value_neg]
    exact ha
  have hq : 0 < value D (algebraMap K M a / f z - 1) := by
    rw [← f.commutes]
    exact (near_map hf _ _).mp hp
  have hn := (map_ne_zero f).mpr hz
  exact ⟨a,(near_val hz hp).symm,(near_val hn hq).symm,
    (near_res hz hp).symm,(near_res hn hq).symm⟩

theorem immediateRational : Laws.immediateRational.{u,v,w,k,t,s} := by
  intro K _ L _ _ A B h ht hi x hx hgen
  let P := AlgebraicClosure L
  let j := IsScalarTower.toAlgHom K L P
  obtain ⟨C,hj⟩ := exists_extension B j.toRingHom
  have hj' : IsValuedEmbedding B C j.toRingHom := hj
  have hC : IsValuedEmbedding A C (algebraMap K P) := by
    intro a b
    rw [h,hj']
    change Divides C (j _) (j _) ↔ _
    rw [j.commutes,j.commutes]
  obtain ⟨I,lo,ne,_,nm,c,_,hc,cof⟩ := (immediate_approx h hi x hx).2
  let γ := fun i => value C (j x - algebraMap K P (c i))
  have e (a b : K) : value C (j x - algebraMap K P a) < value C (j x - algebraMap K P b) ↔
      value B (x - algebraMap K L a) < value B (x - algebraMap K L b) := by
    rw [← j.commutes, ← j.commutes b, ← map_sub, ← map_sub]
    exact transport_lt hj' _ _
  have pc : PseudoConvergent C (algebraMap K P ∘ c) γ := by
    refine ⟨fun i l hil => (e _ _).mpr (hc.1 hil), ?_⟩
    intro i l hil
    simp only [Function.comp_apply,γ,← j.commutes,← map_sub]
    apply (transport_eq hj' _ _).mpr
    rw [map_sub]
    exact hc.2 i l hil
  have noneK (a : K) : ¬ PseudoLimit C (algebraMap K P ∘ c) γ (algebraMap K P a) := by
    intro ha
    obtain ⟨i,hi'⟩ := cof a
    have lt := (e _ _).mpr hi'
    have eq := value_sub_eq_min C (j x - algebraMap K P (c i)) (j x - algebraMap K P a) lt.ne'
    rw [sub_sub_sub_cancel_left, min_eq_right lt.le] at eq
    exact lt.ne (eq.symm.trans (ha i))
  have noneP := noAlgebraicPseudoLimit (tame_defectless ht) hC c γ pc noneK
  have lim : PseudoLimit C (algebraMap K P ∘ c) γ (j x) := fun _ => rfl
  refine ⟨fun ha => noneP _ (ha.algHom j) lim, ?_⟩
  intro M _ _ D hD κ hk
  let := divStructure D
  intro hs
  obtain ⟨_,y,_,_,f,_,hf,_⟩ :=
    approxEmbed.{u,v,w,v,k,v} hC hD c γ (j x) pc lim noneP hk hs
  let E := K⟮j x⟯
  have mem (z : L) : j z ∈ E := by
    unfold E
    rw [← Set.image_singleton, ← IntermediateField.adjoin_map, hgen]
    exact ⟨z, trivial, rfl⟩
  let d : L →ₐ[K] E := j.codRestrict E.toSubalgebra mem
  let g := f.comp d
  have hg : IsValuedEmbedding B D g.toRingHom := by
    have hv : IsValuedEmbedding (C.comap E.val.toRingHom) C E.val.toRingHom :=
      extends_iff_comap.mpr rfl
    exact fun a b => (hj' a b).trans ((hv (d a) (d b)).symm.trans (hf _ _))
  refine ⟨g,hg,common_sides h hi g hg,?_⟩
  intro hh H _ _ V hhV
  exact IsHenselization.extend_unique hhV hh hg
end JointFoundations.FND03.Valued
