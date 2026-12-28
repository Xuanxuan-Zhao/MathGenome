import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ImmediateGenerator
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankDrop
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ClosedDegree

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteRankImmediate
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField RankOne
open private hensModel sidesTower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
universe u
set_option maxHeartbeats 1000000
set_option linter.style.haveILetI false
namespace ArbitraryRank
variable {K H M : Type u} [Field K] [Field H] [Field M]
  [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
  {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}

/-- Henselian intermediate fields containing the new coordinate contain the descended
field, hence also its compositum with the original constants. -/
lemma ascend (h : IsValuedEmbedding A B (algebraMap K H)) (ht : Tame A)
    (td : Algebra.trdeg K H = 1) (hh : IsHenselization.{u,u,u} B V)
    (k : Subfield K) (E : IntermediateField k H)
    (gen : adjoin K (E : Set H) = ⊤)
    {L : Type u} [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
    {W : ValuationSubring L} (he : IsHenselization.{u,u,u} (B.comap (algebraMap E H)) W)
    (x : L) (gx : GeneratedHensel W k x) :
    ∃ y : M, Transcendental K y ∧ GeneratedHensel V K y := by
  have i := embedding_comp (Descent.incl B E) hh.2.1
  obtain ⟨f,⟨hf,ef⟩,_⟩ := he.extend_unique hh.2.2.1 i
  letI := f.toAlgebra
  have full (N : IntermediateField K M) (hn : Henselian (V.comap (algebraMap N M)))
      (hx : f x ∈ N) : ∀ y : M, y ∈ N := by
    have sub : ∀ z : L, f z ∈ N := by
      have le : (↥k)⟮x⟯ ≤ (N.restrictScalars k).comap
          (show L →ₐ[k] M from ⟨f, by
            intro c
            rw [IsScalarTower.algebraMap_apply k E L]
            exact (DFunLike.congr_fun ef (algebraMap k E c)).trans
              (IsScalarTower.algebraMap_apply K H M (c : K)).symm⟩) :=
        adjoin_simple_le_iff.mpr hx
      intro b
      obtain ⟨c,hc⟩ := Descent.contain gx hf hh.2.2.1 (Descent.incl V N) hn
        (fun z => ⟨⟨_,le z.property⟩,rfl⟩) b
      exact (show (c : M) = f b from hc) ▸ c.property
    apply ClosedCase.minimal hh N hn
    apply Descent.full (E : Set H) (P := N.toSubfield.comap (algebraMap H M)) gen
    · intro a
      change algebraMap H M (algebraMap K H a) ∈ N
      rw [← IsScalarTower.algebraMap_apply K H M]
      exact N.algebraMap_mem a
    · intro a ha
      let z : E := ⟨a,ha⟩
      have e : f (algebraMap E L z) = algebraMap H M a := DFunLike.congr_fun ef z
      change algebraMap H M a ∈ N
      exact e ▸ sub (algebraMap E L z)
  refine ⟨f x,?_,IK.generated_of_minimal hh.2.2.1 _ full⟩
  intro alg
  let N := algebraicClosure K M
  have j : IsValuedEmbedding A V (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K H M]
    exact embedding_comp h hh.2.1
  have all := full N (henselian_algebraic ht.1 (restrict_extension j N))
    (mem_algebraicClosure_iff.mpr alg)
  have : Algebra.IsAlgebraic K M := ⟨fun y => mem_algebraicClosure_iff.mp (all y)⟩
  have := hh.1
  have eq := trdeg_add_eq K H (A := M)
  rw [td,trdeg_eq_zero (R := H),trdeg_eq_zero,add_zero] at eq
  exact one_ne_zero eq

/-- Lift a residue transcendence basis. The Gauss formula leaves the value group unchanged. -/
lemma residueExpansion (D : ValuationSubring K)
    (i : IsValuedEmbedding D B (algebraMap K H)) :
    ∃ E : IntermediateField K H, valuationRank (B.comap (algebraMap E H)) ≤ valuationRank D ∧
      letI := (residueMap (Descent.incl B E)).toAlgebra
      Algebra.IsAlgebraic (Residue (B.comap (algebraMap E H))) (Residue B) := by
  letI := (residueMap i).toAlgebra
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis (Residue D) (Residue B)
  choose y hy using fun a : s => residue_surj B a.val
  let x : Empty → Hˣ := Empty.elim
  have ind : Gauss.Independent i x y := by
    refine ⟨linearIndependent_empty_type,?_⟩
    rw [show residue B ∘ y = Subtype.val from funext hy]
    exact hs.1
  let E := adjoin K (Set.range (Gauss.family x y))
  let U := B.comap (algebraMap E H)
  have j := Descent.incl B E
  have a := restrict_extension i E
  refine ⟨E,?_,?_⟩
  · have sur : Function.Surjective (valueHom a) := by
      intro g
      obtain ⟨z,rfl⟩ := finiteValue_surjective U g
      have m := ((Gauss.sides i x y ind).1 _).mp
        ⟨Units.map (algebraMap E H).toMonoidHom z,z.val.property,(valueMap_finiteValue j z).symm⟩
      rw [Set.range_eq_empty,AddSubgroup.closure_empty,sup_bot_eq] at m
      obtain ⟨c,hc⟩ := m
      exact ⟨c,(side_embeddings j).1 ((congrFun (sidesTower a j i).1 c).symm.trans hc)⟩
    have rr : rationalRank a ≤ (↑(0 : ℕ) : Cardinal) := by
      haveI : Subsingleton (Gamma U ⧸ (valueHom a).range) := by
        apply (subsingleton_iff_forall_eq 0).mpr
        intro g
        obtain ⟨b,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom a).range g
        exact (QuotientAddGroup.eq_zero_iff _).mpr (sur b)
      rw [Nat.cast_zero]
      exact (rank_zero_iff.mpr inferInstance).le
    simpa using rankBound a 0 rr
  · letI := (residueMap j).toAlgebra
    letI := (residueMap a).toAlgebra
    haveI : IsScalarTower (Residue D) (Residue U) (Residue B) :=
      IsScalarTower.of_algebraMap_eq' (sidesTower a j i).2
    let R := adjoin (Residue D) (Set.range (fun t : s => t.val))
    have le : R ≤ (IsScalarTower.toAlgHom (Residue D) (Residue U) (Residue B)).fieldRange := by
      apply adjoin_le_iff.mpr
      rintro _ ⟨t,rfl⟩
      let z : E := ⟨y t,subset_adjoin K _ (Set.mem_range_self (Sum.inr t))⟩
      exact ⟨residue U z,(residueMap_residue j z).trans (hy t)⟩
    haveI : Algebra.IsAlgebraic R (Residue B) := hs.isAlgebraic_field
    let f := IsScalarTower.toAlgHom (Residue D) (Residue U) (Residue B)
    let g := f.equivFieldRange.symm.toAlgHom.comp (inclusion le)
    letI := g.toRingHom.toAlgebra
    haveI : IsScalarTower R (Residue U) (Residue B) := by
      apply IsScalarTower.of_algebraMap_eq
      intro z
      exact (congrArg Subtype.val (f.equivFieldRange.apply_symm_apply (inclusion le z))).symm
    exact Algebra.IsAlgebraic.tower_top (K := R) (Residue U)

lemma constants (ht : Tame A) (p : ℕ) [Fact p.Prime] [CharP (Residue A) p] (s : Finset K) :
    ∃ k : Subfield K, (↑s : Set K) ⊆ k ∧ valuationRank (A.comap k.subtype) < ⊤ ∧
      ∃ i : IsValuedEmbedding (A.comap k.subtype) A (algebraMap k K),
        Tame (A.comap k.subtype) ∧ Function.Surjective (residueMap i) ∧
        ∀ q : Gamma A ⧸ (valueHom i).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0 := by
  let P : Subfield K := ⊥
  let D := A.comap P.subtype
  let F := adjoin P (s : Set K)
  have r : valuationRank D ≤ 1 := by
    apply ClosedDegree.primeRank
    intro x
    have m : x.val ∈ Subfield.closure (∅ : Set K) :=
      (show P ≤ Subfield.closure (∅ : Set K) from bot_le) x.property
    obtain ⟨y,hy,z,hz,e⟩ := Subfield.mem_closure_iff.mp m
    rw [Subring.closure_empty,Subring.mem_bot] at hy hz
    obtain ⟨a,rfl⟩ := hy
    obtain ⟨b,rfl⟩ := hz
    exact ⟨a,b,Subtype.ext (by simpa using e)⟩
  haveI : Algebra.EssFiniteType P F :=
    essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite s.finite_toSet)
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 P F)
  have j := restrict_extension (show IsValuedEmbedding D A (algebraMap P K) from
    extends_iff_comap.mpr rfl) F
  have bound := rankBound j n (le_trans le_self_add ((Gauss.inequality j).trans hn.le))
  obtain ⟨E,re,alg⟩ := residueExpansion _ (Descent.incl A F)
  let k := algebraicClosure E K
  have i := Descent.incl A k
  have a := restrict_extension (Descent.incl A E) k
  letI := (residueMap (Descent.incl A E)).toAlgebra
  letI := (residueMap i).toAlgebra
  letI := (residueMap a).toAlgebra
  haveI : IsScalarTower (Residue (A.comap (algebraMap E K))) (Residue (A.comap (algebraMap k K))) (Residue A) := IsScalarTower.of_algebraMap_eq' (sidesTower a i (Descent.incl A E)).2
  have hc (x : K) (hx : IsAlgebraic k x) : x ∈ Set.range (algebraMap k K) := by
    have m := mem_algebraicClosure_iff.mpr hx
    rw [algebraicClosure.algebraicClosure_eq_bot] at m
    exact mem_bot.mp m
  obtain ⟨t,su,tf,_⟩ := relative_closed i p ht hc (Algebra.IsAlgebraic.tower_top (K :=
    Residue (A.comap (algebraMap E K))) _)
  refine ⟨k.toSubfield,fun x hx => k.algebraMap_mem
    ⟨x,E.algebraMap_mem ⟨x,subset_adjoin P _ hx⟩⟩,?_,i,t,su,tf⟩
  exact lt_of_le_of_lt ((algebraicRank a).le.trans
    (re.trans (bound.trans (add_le_add_left r _)))) (by simp)

lemma parameter {t : H} (ht : Transcendental K t) :
    Algebra.trdeg K K⟮t⟯ = 1 := by
  let z : K⟮t⟯ := ⟨t,mem_adjoin_simple_self K t⟩
  haveI : Algebra.IsAlgebraic (Algebra.adjoin K ({z} : Set K⟮t⟯)) K⟮t⟯ := by
    constructor
    intro x
    apply IntermediateField.isAlgebraic_adjoin_iff.mp
    rw [show K⟮z⟯ = ⊤ from ClosedDegree.genSelf t]
    exact Algebra.IsAlgebraic.isAlgebraic _
  apply le_antisymm
  · simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({z} : Set K⟮t⟯)
  apply Cardinal.one_le_iff_ne_zero.mpr
  intro e
  haveI := trdeg_eq_zero_iff.mp e
  exact ht ((Algebra.IsIntegral.isIntegral (R := K) z).map K⟮t⟯.val).isAlgebraic

open Polynomial in
omit [Algebra K H] in
lemma supports {F : Type u} [Field F] [Algebra K F] [Algebra F H]
    [Algebra.IsAlgebraic F H] {z : F} (hz : K⟮z⟯ = ⊤) (S : Finset H) :
    ∃ s : Finset K, ∀ k : Subfield K, (↑s : Set K) ⊆ k →
      ∀ x ∈ S, IsAlgebraic (↥k)⟮z⟯ x := by
  classical
  choose c hc using ClosedDegree.support hz
  let d (x : H) := (minpoly F x).support.biUnion fun n => c ((minpoly F x).coeff n)
  refine ⟨S.biUnion d,?_⟩
  intro k sub x hx
  let R := (↥k)⟮z⟯
  have l : minpoly F x ∈ lifts (algebraMap R F) := by
    refine (lifts_iff_coeff_lifts _).mpr fun n => ?_
    by_cases hn : (minpoly F x).coeff n = 0
    · exact ⟨0,by rw [map_zero,hn]⟩
    exact ⟨⟨_,hc _ k (fun y hy => sub (Finset.mem_biUnion.mpr
      ⟨x,hx,Finset.mem_biUnion.mpr ⟨n,mem_support_iff.mpr hn,hy⟩⟩))⟩,rfl⟩
  obtain ⟨q,hq⟩ := (mem_lifts _).mp l
  refine ⟨q,?_,?_⟩
  · intro e
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := F) x)
      (by rw [← hq,e,Polynomial.map_zero])
  · rw [← aeval_map_algebraMap F,hq,minpoly.aeval]

lemma descend (fg : (⊤ : IntermediateField K H).FG) (td : Algebra.trdeg K H = 1) :
    ∃ s : Finset K, ∀ k : Subfield K, (↑s : Set K) ⊆ k →
      ∃ E : IntermediateField k H, (⊤ : IntermediateField k E).FG ∧
        Algebra.trdeg k E = 1 ∧ adjoin K (E : Set H) = ⊤ := by
  haveI := trdeg_ne_zero_iff.mp (td.trans_ne one_ne_zero)
  obtain ⟨t,ht⟩ := Algebra.Transcendental.transcendental (R := K) (A := H)
  let F := K⟮t⟯
  haveI : Algebra.IsAlgebraic F H := by
    apply trdeg_eq_zero_iff.mp
    by_contra ne
    have bad := (add_le_add (parameter ht).ge
      (Cardinal.one_le_iff_ne_zero.mpr ne)).trans_eq ((trdeg_add_eq K F).trans td)
    norm_num at bad
  let z : F := ⟨t,mem_adjoin_simple_self K t⟩
  obtain ⟨S,hS⟩ := fg
  obtain ⟨s,hs⟩ := supports (H := H) (K := K) (F := F) (z := z) (ClosedDegree.genSelf t) S
  refine ⟨s,?_⟩
  intro k h
  let R := (↥k)⟮z⟯
  let E := adjoin R (S : Set H)
  haveI : IsScalarTower k F H := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k R H := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.IsAlgebraic R E := isAlgebraic_adjoin (fun x hx => (hs k h x hx).isIntegral)
  haveI : Algebra.EssFiniteType R E := essFiniteType_iff.mpr (fg_adjoin_of_finite S.finite_toSet)
  haveI : Algebra.EssFiniteType k R := essFiniteType_iff.mpr
    (fg_adjoin_of_finite (Set.finite_singleton z))
  have hz : Transcendental k z := by
    intro alg
    exact ht (((alg.tower_top K).isIntegral).map F.val).isAlgebraic
  refine ⟨E.restrictScalars k,fg_top_iff.mpr (Algebra.EssFiniteType.comp (↥k) R E),?_,?_⟩
  · change Algebra.trdeg k E = 1
    haveI : FaithfulSMul R E := (faithfulSMul_iff_algebraMap_injective R E).mpr (algebraMap R E).injective
    exact (trdeg_add_eq (↥k) R (A := E)).symm.trans (by rw [trdeg_eq_zero (R := R) (A := E),add_zero]; exact parameter hz)
  · exact eq_top_iff.mpr (hS ▸ adjoin.mono _ _ _ (fun x hx => subset_adjoin R _ hx))

open private moveHenselization hensImmediate from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

lemma maximalOfDefectless (df : Defectless A) : AlgebraicallyMaximal A := by
  intro F _ _ W i alg im x
  let E := K⟮x⟯
  have j := restrict_extension i E
  obtain ⟨a,b⟩ := CoordinateMaximal.sides j (CoordinateMaximal.subImmediate i im E)
  have d := df E _ j (adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x))
  unfold DegreeEquality at d
  rw [a,b,one_mul] at d
  have bot : E = ⊥ := IntermediateField.finrank_eq_one_iff.mp d
  exact mem_bot.mp (bot ▸ (show x ∈ E from mem_adjoin_simple_self K x) :
    x ∈ (⊥ : IntermediateField K F))

lemma absorb (h : IsValuedEmbedding A B (algebraMap K H))
    (im : Immediate h) [Algebra.IsAlgebraic K H] (hh : IsHenselization.{u,u,u} B V)
    (df : ∀ {L : Type u} [Field L] [Algebra K L] {W : ValuationSubring L},
      IsHenselization.{u,u,u} A W → AlgebraicallyMaximal W) :
    IsHenselization.{u,u,u} A V := by
  have i : IsValuedEmbedding A V (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K H M]
    exact embedding_comp h hh.2.1
  obtain ⟨L,_,_,W,hl,_⟩ := hensModel A
  obtain ⟨f,⟨hf,ef⟩,_⟩ := hl.extend_unique hh.2.2.1 i
  letI := f.toAlgebra
  haveI : IsScalarTower K L M := IsScalarTower.of_algebraMap_eq' ef.symm
  haveI := hh.1
  haveI : Algebra.IsAlgebraic K M := Algebra.IsAlgebraic.trans K H M
  haveI : Algebra.IsAlgebraic L M := Algebra.IsAlgebraic.tower_top (K := K) L
  have im' : Immediate i := by
    unfold Immediate
    rw [(sidesTower h hh.2.1 i).1,(sidesTower h hh.2.1 i).2]
    exact ⟨(hensImmediate hh).1.comp im.1,(hensImmediate hh).2.comp im.2⟩
  have ij : Immediate hf := by
    unfold Immediate at im'
    rw [(sidesTower hl.2.1 hf i).1,(sidesTower hl.2.1 hf i).2] at im'
    exact ⟨Function.Surjective.of_comp im'.1,Function.Surjective.of_comp im'.2⟩
  have sur := df hl M V hf inferInstance ij
  exact moveHenselization hl (RingHom.id K) f (fun z => ⟨z,rfl⟩) sur (embedding_id A) hf
    (fun z => DFunLike.congr_fun ef z)

/-- A nontrivial torsion-free quotient has rational rank one. The finite generation
part of equality in the transcendence inequality makes it cyclic. -/
lemma coordinate (h : IsValuedEmbedding A B (algebraMap K H))
    (fg : ValuedFunctionField h) (td : Algebra.trdeg K H = 1)
    (sr : Function.Surjective (residueMap h))
    (tf : ∀ q : Gamma B ⧸ (valueHom h).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0)
    (ns : ¬ Function.Surjective (valueMap h)) :
    ∃ t : H, ValueTranscendental h t ∧ Immediate (Descent.incl B K⟮t⟯) ∧
      Algebra.IsAlgebraic K⟮t⟯ H := by
  let D := (valueHom h).range
  let Q := Gamma B ⧸ D
  haveI : Module.IsTorsionFree ℤ Q := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro n q e
    refine or_iff_not_imp_left.mpr fun hn => tf q n.natAbs (Int.natAbs_pos.mpr hn) ?_
    rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
    rcases abs_choice n with a|a
    · rwa [a]
    · rw [a,neg_smul,e,neg_zero]
  have pos : 0 < rationalRank h := by
    apply rank_pos_iff_exists_ne_zero.mpr
    by_contra! bad
    apply ns
    intro g
    let m := TensorProduct.mk ℤ ℚ (Gamma B ⧸ D) 1
    have ez : m (QuotientAddGroup.mk' D g) = 0 := bad _
    obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) m).mp ez
    exact (QuotientAddGroup.eq_zero_iff (N := D) g).mp
      ((smul_eq_zero.mp (show n.val • QuotientAddGroup.mk' D g = 0 from hn)).resolve_left
        (nonZeroDivisors.ne_zero n.property))
  letI := (residueMap h).toAlgebra
  have lo : 1 ≤ rationalRank h := Cardinal.one_le_iff_pos.mpr pos
  have nd : NoTranscendenceDefect h :=
    (td.le.trans (lo.trans le_self_add)).antisymm (Gauss.inequality h)
  haveI : Module.Finite ℤ Q := Module.Finite.iff_addGroup_fg.mpr (finiteSides h fg nd).1
  have eq : rationalRank h = Module.rank ℤ Q := by
    change Module.rank ℚ (TensorProduct ℤ ℚ Q) = _
    simp
  have rank : Module.rank ℤ Q = 1 := eq.symm.trans
    (le_antisymm (le_self_add.trans ((Gauss.inequality h).trans td.le)) lo)
  obtain ⟨q,hq,gen⟩ := rank_eq_one_iff.mp rank
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D q
  obtain ⟨t,rfl⟩ := finiteValue_surjective B g
  let E := K⟮(t : H)⟯
  have j := Descent.incl B E
  have a := restrict_extension h E
  have inc (c : Gamma A) : valueHom h c ∈ (valueHom j).range :=
    ⟨_,(congrFun (sidesTower a j h).1 c).symm⟩
  have tm : finiteValue B t ∈ (valueHom j).range := by
    let z : E := ⟨t,mem_adjoin_simple_self K _⟩
    have zn : z ≠ 0 := fun e => t.ne_zero (congrArg Subtype.val e)
    exact ⟨_,(valueMap_finiteValue j (Units.mk0 z zn)).trans
      (congrArg (finiteValue B) (Units.ext rfl))⟩
  have im : Immediate j := by
    constructor
    · intro b
      obtain ⟨n,e⟩ := gen (QuotientAddGroup.mk' D b)
      have m : b - n • finiteValue B t ∈ D := by
        apply (QuotientAddGroup.eq_zero_iff _).mp
        change QuotientAddGroup.mk' D (_ - _) = 0
        rw [map_sub,map_zsmul,e,sub_self]
      obtain ⟨c,hc⟩ := m
      exact (show b ∈ (valueHom j).range from
        (sub_add_cancel b (n • finiteValue B t)) ▸
          (valueHom j).range.add_mem (hc ▸ inc c) ((valueHom j).range.zsmul_mem tm n))
    · rw [(sidesTower a j h).2] at sr
      exact Function.Surjective.of_comp sr
  refine ⟨t,⟨t.ne_zero,?_⟩,im,trdeg_eq_zero_iff.mp ?_⟩
  · intro n hn m
    apply hq
    apply tf _ n hn
    rw [← map_nsmul]
    rw [show Units.mk0 (t : H) t.ne_zero = t from Units.ext rfl] at m
    exact (QuotientAddGroup.eq_zero_iff _).mpr m
  have nz : Algebra.trdeg K E ≠ 0 := by
    intro z
    haveI := trdeg_eq_zero_iff.mp z
    obtain ⟨b,hb⟩ := tm
    obtain ⟨n,hn,c,hc⟩ := value_torsion a b
    apply hq
    apply tf _ n hn
    rw [← map_nsmul]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    refine ⟨c,?_⟩
    rw [← hb,← map_nsmul,hc]
    exact congrFun (sidesTower a j h).1 c
  by_contra ne
  have bad := (add_le_add (Cardinal.one_le_iff_ne_zero.mpr nz)
    (Cardinal.one_le_iff_ne_zero.mpr ne)).trans_eq ((trdeg_add_eq K E).trans td)
  norm_num at bad

lemma descendSides (h : IsValuedEmbedding A B (algebraMap K H)) (hi : Immediate h)
    (k : Subfield K) (E : IntermediateField k H)
    (i : IsValuedEmbedding (A.comap k.subtype) A (algebraMap k K))
    (sr : Function.Surjective (residueMap i))
    (tf : ∀ q : Gamma A ⧸ (valueHom i).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0)
    (a : IsValuedEmbedding (A.comap k.subtype) (B.comap (algebraMap E H)) (algebraMap k E)) :
    Function.Surjective (residueMap a) ∧
      ∀ q : Gamma (B.comap (algebraMap E H)) ⧸ (valueHom a).range,
        ∀ n : ℕ, 0 < n → n • q = 0 → q = 0 := by
  have j := Descent.incl B E
  have e : IsValuedEmbedding (A.comap k.subtype) B (algebraMap k H) := embedding_comp i h
  obtain ⟨v,r⟩ := sidesTower a j e
  rw [(sidesTower i h e).1] at v
  rw [(sidesTower i h e).2] at r
  constructor
  · intro x
    obtain ⟨y,hy⟩ := (hi.2.comp sr) (residueMap j x)
    exact ⟨y,(residueMap j).injective ((DFunLike.congr_fun r y).symm.trans hy)⟩
  intro q n hn eq
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom a).range q
  rw [← map_nsmul] at eq
  obtain ⟨c,hc⟩ := (QuotientAddGroup.eq_zero_iff _).mp eq
  obtain ⟨b,hb⟩ := hi.1 (valueMap j g)
  have m : n • b ∈ (valueHom i).range := by
    refine ⟨c,(side_embeddings h).1 ?_⟩
    change valueHom h (valueHom i c) = valueHom h _
    rw [map_nsmul,show valueHom h b = valueHom j g from hb,← map_nsmul,← hc]
    exact congrFun v c
  have z := tf (QuotientAddGroup.mk' (valueHom i).range b) n hn (by
    rw [← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).mpr m)
  obtain ⟨d,hd⟩ := (QuotientAddGroup.eq_zero_iff _).mp z
  exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨d,(side_embeddings j).1
    ((congrFun v d).symm.trans ((congrArg (valueHom h) hd).trans hb))⟩

open Module Descent
open private transUp from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private transport_lt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate

section ConstantExtension
variable {C N : Type u} [Field C] [Field N]
  [Algebra K C] [Algebra H N] [Algebra C N] [Algebra K N]
  [IsScalarTower K H N] [IsScalarTower K C N]
  {D : ValuationSubring C} {W : ValuationSubring N}

def SaturatedValues (h : IsValuedEmbedding A B (algebraMap K H)) : Prop :=
  ∀ g : Gamma B, ∀ n : ℕ, 0 < n → n • g ∈ (valueHom h).range → g ∈ (valueHom h).range

/-- Finite constant extensions retain their full degree on the two sides. -/
lemma lower [FiniteDimensional K C] [FiniteDimensional H N]
    (h : IsValuedEmbedding A B (algebraMap K H))
    (sr : Function.Surjective (residueMap h)) (sat : SaturatedValues h)
    (ht : Tame A) (j : IsValuedEmbedding B W (algebraMap H N))
    (l : IsValuedEmbedding D W (algebraMap C N)) :
    finrank K C ≤ ramificationIndex j * residueDegree j := by
  have t : IsValuedEmbedding A W (algebraMap K N) := by
    rw [IsScalarTower.algebraMap_eq K H N]
    exact embedding_comp h j
  have a : IsValuedEmbedding A D (algebraMap K C) := by
    intro x y
    rw [l,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact t x y
  have er := ClosedDegree.indexMono a j (valueHom h) (valueHom l) (side_embeddings l).1
    (fun x => (congrFun (sidesTower a l t).1 x).symm.trans (congrFun (sidesTower h j t).1 x)) sat
  letI := (residueMap h).toAlgebra
  letI := (residueMap a).toAlgebra
  letI := (residueMap j).toAlgebra
  letI := (residueMap l).toAlgebra
  letI := (residueMap t).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue W) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower h j t).2
  haveI : IsScalarTower (Residue A) (Residue D) (Residue W) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower a l t).2
  have one : finrank (Residue A) (Residue B) = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨(residueMap h).injective,sr⟩
  haveI : FiniteDimensional (Residue A) (Residue B) := Module.finite_of_finrank_pos (by rw [one]; exact Nat.one_pos)
  haveI : FiniteDimensional (Residue B) (Residue W) := (fundamental_inequality j inferInstance).2.1
  haveI := Module.Finite.trans (Residue B) (Residue W) (R := Residue A)
  have le := LinearMap.finrank_le_finrank_of_injective
    (f := (IsScalarTower.toAlgHom (Residue A) (Residue D) (Residue W)).toLinearMap) (residueMap l).injective
  rw [← finrank_mul_finrank (Residue A) (Residue B) (Residue W),one,one_mul] at le
  exact (show finrank K C = _ from tame_defectless ht C D a inferInstance).le.trans
    (Nat.mul_le_mul er le)

lemma compareSquare {U T : Type u} [Field U] [Field T] [Algebra H U] [Algebra U T]
    [Algebra M T] [Algebra H T] [IsScalarTower H M T] [IsScalarTower H U T]
    [FiniteDimensional H M] [FiniteDimensional M T] [FiniteDimensional H U]
    {Y : ValuationSubring U} {Z : ValuationSubring T}
    (i : IsValuedEmbedding B V (algebraMap H M)) (im : Immediate i)
    (a : IsValuedEmbedding B Y (algebraMap H U))
    (b : IsValuedEmbedding V Z (algebraMap M T))
    (c : IsValuedEmbedding Y Z (algebraMap U T))
    (le : finrank M T ≤ ramificationIndex a * residueDegree a) : Immediate c := by
  have d : IsValuedEmbedding B Z (algebraMap H T) := by
    rw [IsScalarTower.algebraMap_eq H M T]
    exact embedding_comp i b
  haveI : FiniteDimensional H T := Module.Finite.trans M T
  haveI : FiniteDimensional U T := Module.Finite.right H U T
  obtain ⟨ei,fi⟩ := CoordinateMaximal.sides i im
  obtain ⟨e,f,_⟩ := tower_degrees i b d inferInstance inferInstance
  obtain ⟨e',f',_⟩ := tower_degrees a c d inferInstance inferInstance
  rw [ei,one_mul] at e
  rw [fi,one_mul] at f
  have bound := (fundamental_inequality b inferInstance).2.2.trans le
  rw [← e,← f,e',f',mul_mul_mul_comm] at bound
  haveI := (fundamental_inequality a inferInstance).1
  haveI : (valueHom c).range.FiniteIndex := (fundamental_inequality c inferInstance).1
  have pa : 0 < ramificationIndex a := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  have pc : 0 < ramificationIndex c := Nat.pos_of_ne_zero AddSubgroup.index_ne_zero_of_finite
  letI := (residueMap a).toAlgebra
  letI := (residueMap c).toAlgebra
  haveI : FiniteDimensional (Residue B) (Residue Y) := (fundamental_inequality a inferInstance).2.1
  haveI : FiniteDimensional (Residue Y) (Residue Z) := (fundamental_inequality c inferInstance).2.1
  have qa : 0 < residueDegree a := finrank_pos
  have qc : 0 < residueDegree c := finrank_pos
  have l : ramificationIndex c * residueDegree c ≤ 1 :=
    Nat.le_of_mul_le_mul_left (by rw [mul_one]; exact bound) (Nat.mul_pos pa qa)
  have ec := le_antisymm ((Nat.le_mul_of_pos_right _ qc).trans l) pc
  have fc := le_antisymm ((Nat.le_mul_of_pos_left _ pc).trans l) qc
  exact ⟨AddMonoidHom.range_eq_top.mp (AddSubgroup.index_eq_one.mp ec),
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp fc).2⟩

lemma noSub [FiniteDimensional H M] [FiniteDimensional H N]
    (i : IsValuedEmbedding B V (algebraMap H M)) (im : Immediate i)
    (j : IsValuedEmbedding B W (algebraMap H N))
    (f : M →ₐ[H] N) (hf : IsValuedEmbedding V W f.toRingHom)
    (le : finrank H N ≤ ramificationIndex j * residueDegree j) :
    Function.Surjective (algebraMap H M) := by
  letI := f.toAlgebra
  haveI : IsScalarTower H M N := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  haveI : FiniteDimensional M N := Module.Finite.right H M N
  obtain ⟨e,g,_⟩ := tower_degrees i hf j inferInstance inferInstance
  obtain ⟨ei,fi⟩ := CoordinateMaximal.sides i im
  rw [e,g,ei,fi,one_mul,one_mul,← finrank_mul_finrank H M N] at le
  apply (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp _).2
  apply le_antisymm _ finrank_pos
  apply Nat.le_of_mul_le_mul_right _ (finrank_pos (R := M) (M := N))
  rw [one_mul]
  exact le.trans (fundamental_inequality hf inferInstance).2.2

variable [Algebra M N] [IsScalarTower H M N] [IsScalarTower K M N]
  [FiniteDimensional H M]

omit [IsScalarTower K H M] in
/- Compare the composita of H and its finite immediate extension M with J.
The lower degree bound over H and upper bound over M force the extension
between composita to be immediate. If M already lies in the smaller compositum,
the same bounds force M = H. -/
lemma finiteStage (h : IsValuedEmbedding A B (algebraMap K H))
    (sr : Function.Surjective (residueMap h)) (sat : SaturatedValues h)
    (ht : Tame A) (i : IsValuedEmbedding B V (algebraMap H M)) (im : Immediate i)
    (j : IsValuedEmbedding V W (algebraMap M N))
    (J : FiniteGaloisIntermediateField K C) :
    let U := stageField H J N
    let T := stageField M J N
    (∀ x : N, x ∈ T → x ≠ 0 → ∃ y ∈ U, value W x < value W (x-y)) ∧
    ((∀ b : M, algebraMap M N b ∈ U) → Function.Surjective (algebraMap H M)) := by
  intro U T
  haveI := tame_perfect ht
  have k : IsValuedEmbedding B W (algebraMap H N) := by
    rw [IsScalarTower.algebraMap_eq H M N]
    exact embedding_comp i j
  letI := (stageMap H J N).toAlgebra
  letI := (stageMap M J N).toAlgebra
  haveI := stageTower (M := H) (N := N) J
  haveI := stageTower (M := M) (N := N) J
  obtain ⟨uf,ub⟩ := Descent.bound (K := K)
    (adjoinRange (M := H) (constMap J N) (fun _ => rfl))
  obtain ⟨tf,tb⟩ := Descent.bound (K := K)
    (adjoinRange (M := M) (constMap J N) (fun _ => rfl))
  have a := restrict_extension k U
  have b := restrict_extension j T
  have low := lower h sr sat ht a (stageVal (M := H) W J)
  constructor
  · have le : U ≤ T.restrictScalars H :=
      adjoin_le_iff.mpr (subset_adjoin M _)
    let f : U →ₐ[H] T := inclusion le
    letI := f.toAlgebra
    haveI : IsScalarTower H U T := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
    have c : IsValuedEmbedding (W.comap (algebraMap U N)) (W.comap (algebraMap T N))
        (algebraMap U T) := extends_iff_comap.mpr rfl
    have ci := compareSquare i im a b c (tb.trans low)
    intro x hx ne
    obtain ⟨z,hz⟩ := immediate_improve c ci (⟨x,hx⟩ : T) (fun e => ne (congrArg T.val e))
    have l := (transport_lt (incl W T) _ _).mpr hz
    rw [map_sub] at l
    exact ⟨z,z.property,l⟩
  · intro sub
    let f : M →ₐ[H] U := ⟨(algebraMap M N).codRestrict U sub,fun x => Subtype.ext (IsScalarTower.algebraMap_apply H M N x).symm⟩
    have hf : IsValuedEmbedding V (W.comap (algebraMap U N)) f.toRingHom := by
      intro x y
      rw [incl W U]
      exact j x y
    exact noSub i im a f hf (ub.trans low)

lemma closedConstants [IsAlgClosed C] [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic H N]
    (h : IsValuedEmbedding A B (algebraMap K H))
    (j : IsValuedEmbedding B W (algebraMap H N))
    (k : IsValuedEmbedding D W (algebraMap C N))
    (gen : adjoin H (Set.range (algebraMap C N)) = ⊤)
    (t : H) (vt : ValueTranscendental h t) (gt : GeneratedHensel B K t) :
    Defectless W := by
  let y := algebraMap H N t
  have v : IsValuedEmbedding A W (algebraMap K N) := by
    rw [IsScalarTower.algebraMap_eq K H N]
    exact embedding_comp h j
  have d : IsValuedEmbedding A D (algebraMap K C) := by
    intro x z
    rw [k,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact v x z
  obtain ⟨ne,avoid⟩ := transUp h j v vt
  have vy : ValueTranscendental k y := by
    refine ⟨ne,?_⟩
    rintro n hn ⟨g,hg⟩
    obtain ⟨m,hm,c,hc⟩ := value_torsion d g
    apply avoid (m*n) (Nat.mul_pos hm hn)
    refine ⟨c,?_⟩
    change valueMap v c = _
    rw [(sidesTower d k v).1,Function.comp_apply,← hc,mul_smul]
    exact (map_nsmul (valueHom k) m g).trans (congrArg (m • ·) hg)
  have hw := henselian_algebraic gt.2.2.1 j
  have gy : GeneratedHensel W C y := by
    apply IK.generated_of_minimal hw
    intro P hp yp
    let f := IsScalarTower.toAlgHom K H N
    have le : K⟮t⟯ ≤ (P.restrictScalars K).comap f := adjoin_simple_le_iff.mpr yp
    have sub := contain gt j hw (incl W P) hp (fun z => ⟨⟨_,le z.property⟩,rfl⟩)
    apply full _ (P := P.toSubfield) gen
    · intro x
      obtain ⟨a,ha⟩ := sub x
      rw [← ha]
      exact a.property
    · rintro _ ⟨b,rfl⟩
      exact P.algebraMap_mem b
  have a := restrict_extension k C⟮y⟯
  let z : C⟮y⟯ := ⟨y,mem_adjoin_simple_self C y⟩
  have vz : ValueTranscendental a z := by
    obtain ⟨nz,avoid'⟩ := vy
    have zn : z ≠ 0 := fun e => nz (congrArg Subtype.val e)
    refine ⟨zn,?_⟩
    rintro n hn ⟨g,hg⟩
    apply avoid' n hn
    have l := incl W C⟮y⟯
    refine ⟨g,(congrFun (sidesTower a l k).1 g).trans ?_⟩
    change valueHom l (valueHom a g) = _
    rw [hg,map_nsmul,show valueHom l _ = _ from valueMap_finiteValue l (Units.mk0 z zn)]
    rfl
  exact closedDegree a z (ClosedDegree.genSelf y) (.inl vz) gy

omit [IsScalarTower K H M] in
lemma unionStage [IsAlgClosed C] [IsGalois K C] [Algebra.IsAlgebraic K C]
    [Algebra.IsAlgebraic M N]
    (h : IsValuedEmbedding A B (algebraMap K H))
    (sr : Function.Surjective (residueMap h)) (sat : SaturatedValues h)
    (ht : Tame A) (i : IsValuedEmbedding B V (algebraMap H M)) (im : Immediate i)
    (j : IsValuedEmbedding V W (algebraMap M N))
    (gen : adjoin M (Set.range (algebraMap C N)) = ⊤)
    (t : H) (vt : ValueTranscendental h t) (gt : GeneratedHensel B K t)
    (x : M) (hx : H⟮x⟯ = ⊤) : Function.Surjective (algebraMap H M) := by
  haveI : Algebra.IsAlgebraic H N := Algebra.IsAlgebraic.trans H M N
  have l : IsValuedEmbedding B W (algebraMap H N) := by
    rw [IsScalarTower.algebraMap_eq H M N]
    exact embedding_comp i j
  let P := adjoin H (Set.range (algebraMap C N))
  let Z := W.comap (algebraMap P N)
  let g := (algebraMap C N).codRestrict P (fun c => subset_adjoin H _ (Set.mem_range_self c))
  letI := g.toAlgebra
  haveI : IsScalarTower K C P := by
    apply IsScalarTower.of_algebraMap_eq (R := K) (S := C) (A := P)
    intro a
    exact Subtype.ext (IsScalarTower.algebraMap_apply K C N a)
  have k : IsValuedEmbedding (W.comap (algebraMap C N)) Z (algebraMap C P) :=
    extends_iff_comap.mpr rfl
  have df := closedConstants h (restrict_extension l P) k
    (adjoinRange (M := H) (algebraMap C N) (fun _ => rfl)) t vt gt
  have fs := finiteStage h sr sat ht i im j (C := C)
  have imm : Immediate (incl W P) := by
    apply ofImprove
    intro z nz
    obtain ⟨J,hz⟩ := inFinite K gen z
    obtain ⟨y,hy,e⟩ := (fs J).1 z hz nz
    have le : stageField H J N ≤ P := adjoin_le_iff.mpr (by
      rintro _ ⟨a,rfl⟩
      exact subset_adjoin H _ (Set.mem_range_self (a : C)))
    exact ⟨⟨y,le hy⟩,e⟩
  haveI : Algebra.IsAlgebraic P N := Algebra.IsAlgebraic.tower_top (K := H) P
  have sur := maximalOfDefectless df N W (incl W P) inferInstance imm
  have top : P = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨a,rfl⟩ := sur z
    exact a.property
  obtain ⟨J,hx'⟩ := inFinite K (C := C) (M := H) top (algebraMap M N x)
  apply (fs J).2
  let f := IsScalarTower.toAlgHom H M N
  have le : H⟮x⟯ ≤ (stageField H J N).comap f := adjoin_simple_le_iff.mpr hx'
  rw [hx] at le
  exact fun b => le (mem_top : b ∈ (⊤ : IntermediateField H M))

end ConstantExtension

/-- Test one algebraic element at a time. Adjoining all algebraic constants
gives a rational henselization over an algebraically closed field, so closedDegree
excludes a proper immediate extension there. Descend at a finite Galois stage. -/
lemma rationalMaximal (h : IsValuedEmbedding A B (algebraMap K H))
    (sr : Function.Surjective (residueMap h)) (sat : SaturatedValues h)
    (ht : Tame A) (t : H) (vt : ValueTranscendental h t) (gt : GeneratedHensel B K t) :
    AlgebraicallyMaximal B := by
  intro X _ _ Y i alg im x
  let M := H⟮x⟯
  let V := Y.comap (algebraMap M X)
  haveI : FiniteDimensional H M := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have a := restrict_extension i M
  have ia := CoordinateMaximal.subImmediate i im M
  letI := ((algebraMap H M).comp (algebraMap K H)).toAlgebra
  haveI : IsScalarTower K H M := IsScalarTower.of_algebraMap_eq' (R := K) (S := H) (A := M) rfl
  have b : IsValuedEmbedding A V (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K H M]
    exact embedding_comp h a
  let C := AlgebraicClosure K
  haveI := tame_perfect ht
  obtain ⟨N,_,_,_,_,_,_,_,D,W,_,j,_,gen⟩ := composite (C := C) b
  letI := ((algebraMap M N).comp (algebraMap H M)).toAlgebra
  haveI : IsScalarTower H M N := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower K H N := IsScalarTower.of_algebraMap_eq fun z => by
    rw [IsScalarTower.algebraMap_apply K M N,IsScalarTower.algebraMap_apply K H M]; rfl
  let z : M := ⟨x,mem_adjoin_simple_self H x⟩
  obtain ⟨c,hc⟩ := unionStage h sr sat ht a ia j gen t vt gt z (ClosedDegree.genSelf x) z
  exact ⟨c,congrArg Subtype.val hc⟩

omit [Algebra K M] [IsScalarTower K H M] in
lemma rationalHensel (h : IsValuedEmbedding A B (algebraMap K H))
    (ht : Tame A) (sr : Function.Surjective (residueMap h)) (sat : SaturatedValues h)
    (t : H) (vt : ValueTranscendental h t) (gen : K⟮t⟯ = ⊤)
    (hh : IsHenselization.{u,u,u} B V) : AlgebraicallyMaximal V := by
  letI := ((algebraMap H M).comp (algebraMap K H)).toAlgebra
  haveI : IsScalarTower K H M := IsScalarTower.of_algebraMap_eq' rfl
  have i : IsValuedEmbedding A V (algebraMap K M) := embedding_comp h hh.2.1
  have im := hensImmediate hh
  have sat' : SaturatedValues i := by
    intro g n hn m
    obtain ⟨b,rfl⟩ := im.1 g
    obtain ⟨c,hc⟩ := m
    have e : n • b ∈ (valueHom h).range := by
      refine ⟨c,(side_embeddings hh.2.1).1 ?_⟩
      change valueHom hh.2.1 (valueHom h c) = valueHom hh.2.1 _
      rw [map_nsmul]
      exact (congrFun (sidesTower h hh.2.1 i).1 c).symm.trans hc
    obtain ⟨d,hd⟩ := sat b n hn e
    exact ⟨d,(congrFun (sidesTower h hh.2.1 i).1 d).trans (congrArg (valueHom hh.2.1) hd)⟩
  have r : Function.Surjective (residueMap i) := by
    rw [(sidesTower h hh.2.1 i).2]
    exact im.2.comp sr
  apply rationalMaximal i r sat' ht _ (transUp h hh.2.1 i vt)
  apply IK.generated_of_minimal hh.2.2.1
  intro P hp mem
  have le : K⟮t⟯ ≤ P.comap (IsScalarTower.toAlgHom K H M) := adjoin_simple_le_iff.mpr mem
  rw [gen] at le
  exact ClosedCase.minimal hh P hp (fun z => le (mem_top : z ∈ (⊤ : IntermediateField K H)))

lemma finiteBase (fr : Laws.finiteRankImmediate.{u})
    (h : IsValuedEmbedding A B (algebraMap K H)) (ht : Tame A)
    (rk : valuationRank A < ⊤) (p : ℕ) (hp : p.Prime) (cp : CharP (Residue A) p)
    (fg : ValuedFunctionField h) (td : Algebra.trdeg K H = 1)
    (sr : Function.Surjective (residueMap h))
    (tf : ∀ q : Gamma B ⧸ (valueHom h).range, ∀ n : ℕ, 0 < n → n • q = 0 → q = 0)
    (hh : IsHenselization.{u,u,u} B V) : ∃ y : M, GeneratedHensel V K y := by
  by_cases s : Function.Surjective (valueMap h)
  · obtain ⟨y,_,gy⟩ := fr h ht rk p hp cp ⟨s,sr⟩ fg td hh
    exact ⟨y,gy⟩
  obtain ⟨t,vt,im,alg⟩ := coordinate h fg td sr tf s
  let E := K⟮t⟯
  have a := restrict_extension h E
  have j := Descent.incl B E
  have r : Function.Surjective (residueMap a) := by
    intro x
    obtain ⟨b,hb⟩ := sr (residueMap j x)
    exact ⟨b,(residueMap j).injective
      ((DFunLike.congr_fun (sidesTower a j h).2 b).symm.trans hb)⟩
  have sat : SaturatedValues a := by
    rintro g n hn ⟨c,hc⟩
    have m : n • valueHom j g ∈ (valueHom h).range := by
      refine ⟨c,?_⟩
      rw [← map_nsmul,← hc]
      exact congrFun (sidesTower a j h).1 c
    have e := tf (QuotientAddGroup.mk' (valueHom h).range (valueHom j g)) n hn (by
      rw [← map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr m)
    obtain ⟨d,hd⟩ := (QuotientAddGroup.eq_zero_iff _).mp e
    exact ⟨d,(side_embeddings j).1 ((congrFun (sidesTower a j h).1 d).symm.trans hd)⟩
  let z : E := ⟨t,mem_adjoin_simple_self K t⟩
  have vz : ValueTranscendental a z := by
    obtain ⟨nz,avoid⟩ := vt
    have zn : z ≠ 0 := fun e => nz (congrArg Subtype.val e)
    refine ⟨zn,?_⟩
    rintro n hn ⟨g,hg⟩
    apply avoid n hn
    refine ⟨g,(congrFun (sidesTower a j h).1 g).trans ?_⟩
    change valueHom j (valueHom a g) = _
    rw [hg,map_nsmul,show valueHom j _ = _ from valueMap_finiteValue j (Units.mk0 z zn)]
    rfl
  have he : IsHenselization.{u,u,u} (B.comap (algebraMap E H)) V :=
    absorb j im hh (fun hl => rationalHensel a ht r sat z vz (ClosedDegree.genSelf t) hl)
  refine ⟨algebraMap H M t,IK.generated_of_minimal hh.2.2.1 _ ?_⟩
  intro N hn hx
  have le : E ≤ N.comap (IsScalarTower.toAlgHom K H M) := adjoin_simple_le_iff.mpr hx
  exact ClosedCase.minimal he N hn (fun z => le z.property)


end ArbitraryRank
open ArbitraryRank in
theorem immediateGenerator_conditional (fr : Laws.finiteRankImmediate.{u}) :
    Laws.immediateGenerator.{u} := by
  intro K H M _ _ _ _ _ _ _ A B V h ht p hp cp hi fg td hh
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨s,hs⟩ := descend fg td
  obtain ⟨k,sub,rk,i,tk,sr,tf⟩ := constants ht p s
  obtain ⟨E,fe,te,gen⟩ := hs k sub
  have a := restrict_extension (show IsValuedEmbedding (A.comap k.subtype) B
    (algebraMap k H) from embedding_comp i h) E
  obtain ⟨r,f⟩ := descendSides h hi k E i sr tf a
  obtain ⟨L,_,_,W,he,_⟩ := hensModel (B.comap (algebraMap E H))
  letI := ((algebraMap E L).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E L := IsScalarTower.of_algebraMap_eq' rfl
  obtain ⟨x,gx⟩ := finiteBase fr a tk rk p hp
    ((residueMap i).charP (residueMap i).injective p) fe te r f he
  exact ascend h ht td hh k E gen he x gx

end JointFoundations.FND03.Valued

universe v8_closure_0ab94b14d039dd52_u0
theorem _root_.«JointFoundations».«FND03».«Valued».«immediateGenerator» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«immediateGenerator».{v8_closure_0ab94b14d039dd52_u0} :=
  @_root_.«JointFoundations».«FND03».«Valued».«immediateGenerator_conditional».{v8_closure_0ab94b14d039dd52_u0} (@_root_.«JointFoundations».«FND03».«Valued».«finiteRankImmediate».{v8_closure_0ab94b14d039dd52_u0})
