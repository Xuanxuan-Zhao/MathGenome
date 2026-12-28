import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateAS
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateKummer
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SeparatingBasis
import Mathlib.FieldTheory.PrimitiveElement

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField RankOne Module ASReduction
open private wildKernel cyclicChain immediateComposite from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private immSub from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
set_option maxHeartbeats 1200000
universe u
namespace ClosedCase
variable {K F L : Type u} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L]
  {A : ValuationSubring K} {B : ValuationSubring F} {V : ValuationSubring L}
open private IK.constant_of_alg from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateKummer

variable [IsAlgClosed K]

omit [Algebra K L] [IsScalarTower K F L] in
/-- Divisibility and algebraic closedness pass through the two surjective side maps. -/
lemma all_immediate [Algebra.IsAlgebraic F L]
    {h : IsValuedEmbedding A B (algebraMap K F)} (hi : Immediate h)
    (j : IsValuedEmbedding B V (algebraMap F L)) : Immediate j := by
  constructor
  · intro g
    obtain ⟨n,hn,a,ha⟩ := value_torsion j g
    obtain ⟨b,rfl⟩ := hi.1 a
    obtain ⟨c,hc⟩ := value_divisible A b n hn
    refine ⟨valueHom h c,(nsmul_right_inj hn.ne').mp ?_⟩
    change n • valueHom j (valueHom h c) = _
    rw [← map_nsmul,← map_nsmul,hc,ha]
    rfl
  · have := residue_isAlgClosed A
    have := IsAlgClosed.of_ringEquiv (Residue A) (Residue B)
      (RingEquiv.ofBijective (residueMap h) ⟨(residueMap h).injective, hi.2⟩)
    let := (residueMap j).toAlgebra
    have := residue_algebraic j
    exact fun x => IK.constant_of_alg (Algebra.IsAlgebraic.isAlgebraic (R := Residue B) x)

omit [Algebra K L] [IsScalarTower K F L] [IsAlgClosed K] [Algebra K F] in
/-- Immediate approximation puts every automorphism in the ramification kernel. -/
lemma pgroup [FiniteDimensional F L] [IsGalois F L]
    (j : IsValuedEmbedding B V (algebraMap F L)) (hh : Henselian B)
    (hi : Immediate j) (p : ℕ) (hp : p.Prime) (hc : CharP (Residue B) p) :
    IsPGroup p (L ≃ₐ[F] L) := by
  obtain ⟨P,he,pg,_⟩ := wildKernel j hh
  have ht : P = ⊤ := by
    apply top_unique
    intro σ _
    apply (he σ).mpr
    intro a ha
    obtain ⟨b,hb⟩ := immediate_improve j hi a ha
    have hσ := Ramification.invariant j hh σ (a - algebraMap F L b)
    rw [map_sub,σ.commutes] at hσ
    have t := value_add_ge V (σ a - algebraMap F L b) (-(a - algebraMap F L b))
    rw [value_neg] at t
    simpa [sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using (lt_min (hb.trans_eq hσ.symm) hb).trans_le t
  have hg := pg p hp hc
  rw [ht] at hg
  exact hg.of_equiv Subgroup.topEquiv

lemma step {h : IsValuedEmbedding A B (algebraMap K F)}
    (hi : Immediate h) (hr : IsRankOne (Gamma A)) (p : ℕ) [hp : Fact p.Prime]
    [hc : CharP (Residue A) p] (j : IsValuedEmbedding B V (algebraMap F L))
    (x : F) (hx : Transcendental K x) (hh : GeneratedHensel B K x)
    [FiniteDimensional F L] [IsGalois F L] [IsCyclic Gal(L/F)] (hd : finrank F L = p) :
    ∃ z : L, Transcendental K z ∧ GeneratedHensel V K z := by
  obtain ⟨q,hq⟩ := CharP.exists K
  by_cases z : q = 0
  · subst q
    have := CharP.charP_to_charZero K
    exact immediateKummer h j hr p hp.out x hx (immSub hi _) hh hd
  have ca : CharP A q := by
    constructor
    intro n
    rw [← CharP.cast_eq_zero_iff K q n, ← A.subtype_injective.eq_iff (a := (n : A))]
    simp
  have ep := CharP.eq (Residue A) (CharP.of_ringHom_of_ne_zero (IsLocalRing.residue A) q z) hc
  subst q
  obtain ⟨w,hw⟩ := immediateAS p hr x hx (immSub hi _) hh j hd
  refine ⟨w,fun ew => hx ?_,hw⟩
  have := isAlgebraic_adjoin_simple ew.isIntegral
  have := hw.1
  have := Algebra.IsAlgebraic.trans K K⟮w⟯ L
  have := Algebra.IsAlgebraic.of_injective (IsScalarTower.toAlgHom K F L)
    (IsScalarTower.toAlgHom K F L).injective
  exact Algebra.IsAlgebraic.isAlgebraic _

omit [Algebra F L] [IsScalarTower K F L] in
lemma transfer (e : F →ₐ[K] L) (he : Function.Surjective e)
    (j : IsValuedEmbedding B V e.toRingHom) (hv : Henselian V)
    (x : F) (hx : Transcendental K x) (hh : GeneratedHensel B K x) :
    ∃ z : L, Transcendental K z ∧ GeneratedHensel V K z := by
  let := e.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq fun a => (e.commutes a).symm
  refine ⟨e x,fun h => hx ?_,IK.generated_of_minimal hv _ ?_⟩
  · obtain ⟨c,hc⟩ := IK.constant_of_alg h
    rw [← e.commutes] at hc
    rw [← e.injective hc]
    exact isAlgebraic_algebraMap c
  intro M hm hmem y
  obtain ⟨b,rfl⟩ := he y
  exact contain_hensel hh j hv M hm hmem b

/-- Induct inside the normal closure, keeping a generator in each intermediate field. -/
lemma chain [FiniteDimensional F L] [IsGalois F L]
    {h : IsValuedEmbedding A B (algebraMap K F)} (hi : Immediate h)
    (hr : IsRankOne (Gamma A)) (p : ℕ) [hp : Fact p.Prime] [CharP (Residue A) p]
    (j : IsValuedEmbedding B V (algebraMap F L))
    (x : F) (hx : Transcendental K x) (hh : GeneratedHensel B K x)
    (M : IntermediateField F L) :
    ∃ z : M, Transcendental K z ∧ GeneratedHensel (V.comap M.val.toRingHom) K z := by
  have pg := pgroup j hh.2.2.1 (all_immediate hi j) p hp.out
    (charP_of_injective_ringHom (residueMap h).injective p)
  have c := cyclicChain pg M
  induction c with
  | refl =>
    let U : IntermediateField F L := ⊥
    have b := restrict_extension j U
    exact transfer (IsScalarTower.toAlgHom K F U) (botEquiv F L).symm.surjective
      b (henselian_algebraic hh.2.2.1 b) x hx hh
  | @tail G D _ s ih =>
    obtain ⟨z,hz,gen⟩ := ih
    obtain ⟨le,hd,hg,hc⟩ := s
    let := (inclusion le).toAlgebra
    have : IsScalarTower K G D := IsScalarTower.of_algebraMap_eq fun _ => rfl
    have : FiniteDimensional G D := FiniteDimensional.of_finrank_pos (hd.symm ▸ hp.out.pos)
    have b := restrict_extension j G
    have a : IsValuedEmbedding A (V.comap G.val.toRingHom) (algebraMap K G) := by
      rw [IsScalarTower.algebraMap_eq K F G]
      exact embedding_comp h b
    have ia : Immediate a := by
      revert a
      rw [IsScalarTower.algebraMap_eq K F G]
      intro a
      exact immediateComposite h b hi (all_immediate hi b)
    have k : IsValuedEmbedding (V.comap G.val.toRingHom) (V.comap D.val.toRingHom)
        (algebraMap G D) := extends_iff_comap.mpr rfl
    exact step ia hr p k z hz gen hd

lemma finite_extension [FiniteDimensional F L] [Algebra.IsSeparable F L]
    {h : IsValuedEmbedding A B (algebraMap K F)} (hi : Immediate h)
    (hr : IsRankOne (Gamma A)) (p : ℕ) [Fact p.Prime] [CharP (Residue A) p]
    (j : IsValuedEmbedding B V (algebraMap F L))
    (x : F) (hx : Transcendental K x) (hh : GeneratedHensel B K x) :
    ∃ z : L, Transcendental K z ∧ GeneratedHensel V K z := by
  let Ω := AlgebraicClosure L
  let N := normalClosure F L Ω
  have : Algebra.IsAlgebraic F Ω := Algebra.IsAlgebraic.trans F L Ω
  have : Normal F Ω := inferInstance
  obtain ⟨W,k⟩ := exists_extension V (algebraMap L N)
  have b : IsValuedEmbedding B W (algebraMap F N) := by
    rw [IsScalarTower.algebraMap_eq F L N]
    exact embedding_comp j k
  let := ((algebraMap F N).comp (algebraMap K F)).toAlgebra
  have : IsScalarTower K F N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let f := IsScalarTower.toAlgHom F L N
  let M := f.fieldRange
  obtain ⟨z,hz,gen⟩ := chain hi hr p b x hx hh M
  let e := f.equivFieldRange.symm
  have ve : IsValuedEmbedding (W.comap M.val.toRingHom) V e.toAlgHom.toRingHom := by
    intro a c
    rw [k]
    have ea : algebraMap L N (e a) = a := congrArg Subtype.val (f.equivFieldRange.apply_symm_apply a)
    have ec : algebraMap L N (e c) = c := congrArg Subtype.val (f.equivFieldRange.apply_symm_apply c)
    change _ ↔ Divides W (algebraMap L N (e a)) (algebraMap L N (e c))
    rw [ea,ec]
    exact (show IsValuedEmbedding (W.comap M.val.toRingHom) W (algebraMap M N) from
      extends_iff_comap.mpr rfl) a c
  exact transfer (e.toAlgHom.restrictScalars K) e.surjective ve
    (henselian_algebraic hh.2.2.1 j) z hz gen

section
variable {E H M : Type u} [Field E] [Field H] [Field M] [Algebra H M]
  {D : ValuationSubring H} {W : ValuationSubring M}

lemma minimal [Algebra F M] (hh : IsHenselization.{u,u,u} D W)
    (N : IntermediateField F M) (hn : Henselian (W.comap (algebraMap N M)))
    (sub : ∀ a : H, algebraMap H M a ∈ N) : ∀ y : M, y ∈ N := by
  let f := (algebraMap H M).codRestrict N sub
  have j : IsValuedEmbedding (W.comap (algebraMap N M)) W (algebraMap N M) :=
    extends_iff_comap.mpr rfl
  have hf : IsValuedEmbedding D (W.comap (algebraMap N M)) f :=
    fun a b => (hh.2.1 a b).trans (j (f a) (f b)).symm
  obtain ⟨g,⟨hg,eg⟩,_⟩ := hh.extend_unique hn hf
  have eq : (algebraMap N M).comp g = RingHom.id M := by
    apply (hh.extend_unique hh.2.2.1 hh.2.1).unique
    · exact ⟨embedding_comp hg j,by rw [RingHom.comp_assoc,eg]; rfl⟩
    · exact ⟨fun _ _ => Iff.rfl,rfl⟩
  intro y
  change RingHom.id M y ∈ N
  rw [← eq]
  exact (g y).property

/-- Adjoining a primitive element of H/E to the Henselian field F already gives M. -/
lemma compositum [Algebra E H] [Algebra E F] [Algebra E M] [Algebra F M]
    [IsScalarTower E H M] [IsScalarTower E F M]
    [FiniteDimensional E H] [Algebra.IsSeparable E H]
    (hh : IsHenselization.{u,u,u} D W)
    (hb : Henselian B) (j : IsValuedEmbedding B W (algebraMap F M)) :
    FiniteDimensional F M ∧ Algebra.IsSeparable F M := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element E H
  let f := IsScalarTower.toAlgHom E H M
  let N := F⟮f a⟯
  have hs : IsSeparable F (f a) :=
    ((Algebra.IsSeparable.isSeparable E a).map f f.injective).tower_top F
  have hn : FiniteDimensional F N := adjoin.finiteDimensional hs.isIntegral
  have sn : Algebra.IsSeparable F N := (isSeparable_adjoin_simple_iff_isSeparable F M).mpr hs
  have eq : N = ⊤ := by
    apply top_unique
    have sub : E⟮a⟯ ≤ (N.restrictScalars E).comap f :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self F (f a))
    rw [ha] at sub
    exact fun y _ => minimal hh N (henselian_algebraic hb (restrict_extension j N))
      (fun b => sub (mem_top : b ∈ (⊤ : IntermediateField E H))) y
  let e := (IntermediateField.equivOfEq eq).trans IntermediateField.topEquiv
  exact ⟨e.toLinearEquiv.finiteDimensional,AlgEquiv.Algebra.isSeparable e⟩

lemma separating [Algebra K H] (fg : (⊤ : IntermediateField K H).FG)
    (tr : Algebra.trdeg K H = 1) :
    ∃ x : H, Transcendental K x ∧ FiniteDimensional K⟮x⟯ H ∧ Algebra.IsSeparable K⟮x⟯ H := by
  have := fg_top_iff.mp fg
  obtain ⟨s,hs,hf,hsep⟩ := separatingBasis K H
  have card : s.card = 1 := by
    simpa using congrArg Cardinal.toNat (hs.cardinalMk_eq_trdeg.trans tr)
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp card
  refine ⟨x,hs.1.transcendental ⟨x,by simp⟩,?_⟩
  rw [Finset.coe_singleton] at hf hsep
  exact ⟨hf,hsep⟩

lemma rational [Algebra K E] [Algebra E F] [IsScalarTower K E F]
    {C : ValuationSubring E} (hh : IsHenselization.{u,u,u} C B)
    (a : E) (ha : Transcendental K a) (ht : K⟮a⟯ = ⊤) :
    ∃ x : F, Transcendental K x ∧ GeneratedHensel B K x := by
  let f := IsScalarTower.toAlgHom K E F
  refine ⟨f a,fun h => ha ?_,IK.generated_of_minimal hh.2.2.1 _ ?_⟩
  · obtain ⟨c,hc⟩ := IK.constant_of_alg h
    rw [← f.commutes] at hc
    rw [← f.injective hc]
    exact isAlgebraic_algebraMap c
  intro N hn hx
  have sub : K⟮a⟯ ≤ N.comap f := adjoin_simple_le_iff.mpr hx
  rw [ht] at sub
  exact minimal hh N hn (fun b => sub (mem_top : b ∈ (⊤ : IntermediateField K E)))

lemma solve [Algebra K E] [Algebra E H] [Algebra K H] [IsScalarTower K E H]
    [Algebra K M] [IsScalarTower K H M] [FiniteDimensional E H] [Algebra.IsSeparable E H]
    {C : ValuationSubring E} {h : IsValuedEmbedding A C (algebraMap K E)}
    (hi : Immediate h) (hr : IsRankOne (Gamma A)) (p : ℕ) [Fact p.Prime]
    [CharP (Residue A) p] (j : IsValuedEmbedding C D (algebraMap E H))
    (hh : IsHenselization.{u,u,u} D W)
    (a : E) (ha : Transcendental K a) (ht : K⟮a⟯ = ⊤) :
    ∃ z : M, Transcendental K z ∧ GeneratedHensel W K z := by
  let Ω := AlgebraicClosure E
  obtain ⟨U,hu⟩ := exists_extension C (algebraMap E Ω)
  obtain ⟨R,⟨_,rh⟩,⟨b,ib⟩,_⟩ := henselization_exists.{u,u,u} hu
  let V := U.comap R.val.toRingHom
  let := ((algebraMap E R).comp (algebraMap K E)).toAlgebra
  have : IsScalarTower K E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨x,hx,gen⟩ := rational rh a ha ht
  obtain ⟨g,⟨hg,eg⟩,_⟩ := rh.extend_unique hh.2.2.1 (embedding_comp j hh.2.1)
  let := ((algebraMap H M).comp (algebraMap E H)).toAlgebra
  have : IsScalarTower E H M := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let := g.toAlgebra
  have : IsScalarTower E R M := IsScalarTower.of_algebraMap_eq fun c =>
    (DFunLike.congr_fun eg c).symm
  have : IsScalarTower K R M := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply K H M,IsScalarTower.algebraMap_apply K E H,
      IsScalarTower.algebraMap_apply K E R]
    exact (DFunLike.congr_fun eg (algebraMap K E c)).symm
  obtain ⟨fd,sep⟩ := compositum (E := E) (F := R) hh rh.2.2.1 hg
  have i : IsValuedEmbedding A V (algebraMap K R) := embedding_comp h b
  have ii : Immediate i := immediateComposite h b hi ib
  exact finite_extension ii hr p hg x hx gen

end
end ClosedCase

theorem immediateClosed : Laws.immediateClosed.{u} := by
  intro K H M _ _ _ _ _ _ _ _ A B V h hr p hp hc hi fg tr hh
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx,fd,sep⟩ := ClosedCase.separating fg tr
  let E := K⟮x⟯
  let a : E := ⟨x,mem_adjoin_simple_self K x⟩
  have ha : Transcendental K a := fun e => hx (e.algHom E.val)
  have ht : K⟮a⟯ = ⊤ := by
    apply lift_injective
    rw [lift_adjoin_simple,lift_top]
  obtain ⟨b,ib⟩ := immSub hi E
  have j : IsValuedEmbedding (B.comap E.val.toRingHom) B (algebraMap E H) :=
    extends_iff_comap.mpr rfl
  exact ClosedCase.solve ib hr p j hh a ha ht

end JointFoundations.FND03.Valued
