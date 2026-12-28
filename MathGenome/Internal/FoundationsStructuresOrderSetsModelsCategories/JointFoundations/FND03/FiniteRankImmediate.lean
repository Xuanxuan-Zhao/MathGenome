import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteRankImmediate
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.DegreeEquality
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RankDrop
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CompositeHensel
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.StageDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DegreeEquality
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField CompositeHensel RankOne
open private moveHenselization sidesTower from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
open private hens_props from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.SumFormula
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private coarseLift refineLift resLift from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening
open private finite_generator sep_transfer from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.StageDescent
universe u
set_option maxHeartbeats 1400000
set_option linter.style.haveILetI false
namespace FiniteRank
variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  {A W : ValuationSubring K} {B T : ValuationSubring L}
  {U : ValuationSubring (Residue W)} {V : ValuationSubring (Residue T)}

lemma inside (i : IsValuedEmbedding A B (algebraMap K L)) (hb : Henselian B) :
    ∃ G : IntermediateField K L, IsHenselization.{u,u,u} A (resV B G) := by
  obtain ⟨C,hc⟩ := exists_extension A (algebraMap K (AlgebraicClosure K))
  obtain ⟨H,⟨_,hh⟩,_⟩ := henselization_exists.{u,u,u} hc
  obtain ⟨j,⟨hj,ej⟩,_⟩ := hh.extend_unique hb i
  let f : H →ₐ[K] L := ⟨j,DFunLike.congr_fun ej⟩
  let e := f.equivFieldRange
  refine ⟨f.fieldRange,moveHenselization hh (RingHom.id K) e.toRingEquiv.toRingHom
    Function.surjective_id e.surjective (fun _ _ => Iff.rfl) ?_ (fun a => e.commutes a)⟩
  exact fun x y => (hj x y).trans ((inc B f.fieldRange) (e x) (e y)).symm

lemma coarse (c : Composite A W U) (h : IsValuedEmbedding A B (algebraMap K L)) :
    ∃ s : Stages W U (algebraMap K L), Composite B s.coarse s.induced := by
  obtain ⟨T,l,a⟩ := coarseLift c h
  obtain ⟨V,d⟩ := (induce B T l).exists
  exact ⟨⟨T,a,V,(refineLift c d a).mp h⟩,d⟩

lemma hensBelow (c : Composite A W U) (d : Composite B T V)
    (h : IsValuedEmbedding A B (algebraMap K L)) (i : IsValuedEmbedding W T (algebraMap K L))
    (hu : Henselian U) (hi : Immediate i) (ht : Henselian T) : Henselian B :=
  (henselian_composite d).mpr ⟨ht,(transport ((refineLift c d i).mp h) hi.2).mp hu⟩

/-- Any separable intermediate residue field which is Henselian for the
induced valuation already exhausts the residue of the henselization. -/
lemma exhaust (hh : IsHenselization.{u,u,u} A B) (d : Composite B T V)
    (i : IsValuedEmbedding W T (algebraMap K L)) :
    letI := (residueMap i).toAlgebra
    ∀ R : IntermediateField (Residue W) (Residue T), Algebra.IsSeparable (Residue W) R →
    Henselian (resV V R) → Function.Surjective (algebraMap R (Residue T)) := by
  let := (residueMap i).toAlgebra
  intro R sep hr
  have := hh.1
  have := residue_algebraic i
  have ht := ((henselian_composite d).mp hh.2.2.1).1
  obtain ⟨G,hg⟩ := inside i ht
  have surj := (hens_props hg).1.2
  let := (residueMap (restrict_extension i G)).toAlgebra
  let := (residueMap (inc T G)).toAlgebra
  let : IsScalarTower (Residue W) (Residue (resV T G)) (Residue T) :=
    IsScalarTower.of_algebraMap_eq fun a => (res_comp i G a).symm
  have hs (a : R) : IsSeparable (Residue (resV T G)) a.val := by
    apply IsSeparable.tower_top (F := Residue W)
    change IsSeparable (Residue W) (R.val a)
    unfold IsSeparable
    rw [minpoly.algHom_eq R.val R.val.injective]
    exact Algebra.IsSeparable.isSeparable _ _
  choose x hx using fun a : R => liftStage G ht a.val (hs a)
  let D (a : R) := G⟮(x a : L)⟯
  have alg : Algebra.IsAlgebraic G L := Algebra.IsAlgebraic.tower_top (K := K) G
  have hens (P : IntermediateField G L) : Henselian (resV T (P.restrictScalars K)) :=
    henselian_algebraic (L := P) hg.2.2.1 (restrict_extension (inc T G) P)
  have img (a : R) : residue T '' (D a : Set L) = ((Residue W)⟮a.val⟯ : Set (Residue T)) :=
    (hx a).2.2.trans (same_simple (K := Residue W) (E := Residue (resV T G)) surj a.val)
  have mono (a b : R) (le : a.val ∈ (Residue W)⟮b.val⟯) : D a ≤ D b := by
    apply adjoin_simple_le_iff.mpr
    apply (hx a).2.1 _ (fun y hy => (D b).algebraMap_mem (⟨y,hy⟩ : G)) (hens (D b))
    rw [← image_eq,coe_restrictScalars,img]
    exact le
  have dir : Directed (· ≤ ·) D := by
    intro a b
    obtain ⟨c,ac,bc⟩ := CompositeHensel.pair R a b
    exact ⟨c,mono a c ac,mono b c bc⟩
  let N := (iSup D).restrictScalars K
  have eq : resField i N = R := by
    apply SetLike.coe_injective
    change Set.range (residueMap (inc T N)) = _
    rw [← image_eq]
    change residue T '' (↑(iSup D) : Set L) = _
    rw [coe_iSup_of_directed dir,Set.image_iUnion]
    ext a
    simp only [Set.mem_iUnion,img,SetLike.mem_coe]
    constructor
    · rintro ⟨b,hb⟩
      exact (show (Residue W)⟮b.val⟯ ≤ R from adjoin_simple_le_iff.mpr b.property) hb
    · exact fun ha => ⟨⟨a,ha⟩,mem_adjoin_simple_self _ _⟩
  have hn := (henselian_composite (restrictComp d N)).mpr
    ⟨hens (iSup D),(hens_res i N V).mpr (eq.symm ▸ hr)⟩
  have all := ClosedCase.minimal hh N hn N.algebraMap_mem
  intro a
  suffices a ∈ R from ⟨⟨a,this⟩,rfl⟩
  rw [← eq]
  change a ∈ Set.range (residueMap (inc T N))
  rw [← image_eq]
  obtain ⟨y,_,rfl⟩ := resLift T a
  exact ⟨y,all y,rfl⟩

lemma residueHens (hh : IsHenselization.{u,u,u} A B) (d : Composite B T V)
    (i : IsValuedEmbedding W T (algebraMap K L))
    (b : IsValuedEmbedding U V (residueMap i))
    {S : ValuationSubring (Residue W)} {D : ValuationSubring (Residue S)}
    (e : Composite U S D) (hd : Henselian D) :
    letI := (residueMap i).toAlgebra
    ∃ s : Stages S D (residueMap i), Composite V s.coarse s.induced ∧
      IsHenselization.{u,u,u} S s.coarse := by
  let := (residueMap i).toAlgebra
  obtain ⟨s,g⟩ := coarse (L := Residue T) e b
  have hv := ((henselian_composite d).mp hh.2.2.1).2
  obtain ⟨R,hr⟩ := inside (L := Residue T) s.first ((henselian_composite g).mp hv).1
  obtain ⟨im,sep⟩ := hens_props hr
  have hR := hensBelow e (restrictComp g R) (restrict_extension b R)
    (restrict_extension s.first R) hd im hr.2.2.1
  have sur := exhaust hh d i R sep hR
  exact ⟨s,g,moveHenselization hr (RingHom.id _) (algebraMap R (Residue T))
    Function.surjective_id sur (fun _ _ => Iff.rfl) (inc _ _) (fun _ => rfl)⟩

open Polynomial
/-- A finite subextension has a simple residue generator. Its simple
root must lie in any Henselian subfield with the full residue field. -/
lemma unramified [Algebra.IsAlgebraic K L]
    (i : IsValuedEmbedding A B (algebraMap K L)) (ha : Henselian A) (hd : Defectless A)
    (vs : Function.Surjective (valueMap i))
    (rs : letI := (residueMap i).toAlgebra
          Algebra.IsSeparable (Residue A) (Residue B))
    (N : IntermediateField K L) (hn : Henselian (resV B N))
    (sur : Function.Surjective (residueMap (inc B N))) : ∀ y : L, y ∈ N := by
  let := (residueMap i).toAlgebra
  intro y
  let P := K⟮y⟯
  have : FiniteDimensional K P := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral y)
  have s := restrict_extension i P
  have t := inc B P
  have v : Function.Surjective (valueMap s) := by
    intro a
    obtain ⟨b,hb⟩ := vs (valueMap t a)
    exact ⟨b,(side_embeddings t).1 ((congrFun (side_comp s t i).1 b).symm.trans hb)⟩
  let := (residueMap s).toAlgebra
  have r : Algebra.IsSeparable (Residue A) (Residue (resV B P)) :=
    ⟨fun a => (sep_transfer s t i a).mp (rs.isSeparable' _)⟩
  obtain ⟨p,x,gen,hx,dx⟩ := finite_generator s (henselian_algebraic ha s)
    (hd P _ s inferInstance) v r
  have mem : (x.val : L) ∈ N := by
    let j := restrict_extension i N
    let q := p.map (integralMap j)
    have eq : q.map (integralMap (inc B N)) = (p.map (integralMap s)).map (integralMap t) := by
      unfold q
      rw [Polynomial.map_map,Polynomial.map_map]
      rfl
    apply lift_mem N N le_rfl hn (integralMap t x) (sur _) q
    · rw [eq,eval_map,eval₂_at_apply,hx,map_zero]
    · rw [eq,derivative_map,eval_map,eval₂_at_apply,derivative_map,eval_map,eval₂_at_apply]
      rw [derivative_map,eval_map,eval₂_at_apply] at dx
      exact (_root_.map_ne_zero (residueMap t)).mpr dx
  have le : K⟮(x : P)⟯ ≤ N.comap P.val := adjoin_simple_le_iff.mpr mem
  rw [gen] at le
  exact le (show AdjoinSimple.gen K y ∈ (⊤ : IntermediateField K P) from trivial)

lemma resMem (i : IsValuedEmbedding W T (algebraMap K L)) (N : IntermediateField K L)
    {x : L} (hx : x ∈ N) :
    letI := (residueMap i).toAlgebra
    residue T x ∈ resField i N := by
  let := (residueMap i).toAlgebra
  change residue T x ∈ Set.range (residueMap (inc T N))
  rw [← image_eq]
  exact ⟨_,hx,rfl⟩

lemma defectlessBase (deg : Laws.degreeEquality.{u,u})
    (i : IsValuedEmbedding W T (algebraMap K L)) (tw : Tame W)
    (tr : Algebra.trdeg K L = 1) (x : L)
    (tx : letI := (residueMap i).toAlgebra
          Transcendental (Residue W) (residue T x)) :
    Transcendental K x ∧ Algebra.IsAlgebraic K⟮x⟯ L ∧
    ∀ G : IntermediateField K⟮x⟯ L, IsHenselization.{u,u,u} (resV T K⟮x⟯) (resV T G) →
      Defectless (resV T G) := by
  let := (residueMap i).toAlgebra
  let F := K⟮x⟯
  have j := restrict_extension i F
  let := (residueMap j).toAlgebra
  have ne : Algebra.trdeg (Residue W) (Residue (resV T F)) ≠ 0 := by
    intro z
    have := trdeg_eq_zero_iff.mp z
    let f : Residue (resV T F) →ₐ[Residue W] Residue T :=
      { residueMap (inc T F) with commutes' := res_comp i F }
    obtain ⟨a,ha⟩ := resMem i F (mem_adjoin_simple_self K x)
    apply tx
    change f a = residue T x at ha
    rw [← ha]
    exact ((Algebra.IsIntegral.isIntegral (R := Residue W) a).map f).isAlgebraic
  have e := (trdeg_add_eq K F).trans tr
  have bd : Algebra.trdeg K F ≤ 1 := le_self_add.trans_eq e
  have ineq := Gauss.inequality j
  have eq := (Drop.small (ineq.trans bd) ne).1
  have tf := le_antisymm bd (eq.ge.trans ineq)
  refine ⟨?_,trdeg_eq_zero_iff.mp ?_,?_⟩
  · intro hx
    have : FiniteDimensional K F := adjoin.finiteDimensional hx.isIntegral
    exact zero_ne_one (trdeg_eq_zero.symm.trans tf)
  · by_contra nz
    rw [tf] at e
    have bad := (add_le_add le_rfl (Cardinal.one_le_iff_ne_zero.mpr nz)).trans_eq e
    norm_num at bad
  · intro G hg
    have dw : Defectless W := by
      intro E _ _ C a fin
      exact ((tw.2 E C a inferInstance).2.2.1 fin).2.2
    exact deg j tw.1 dw (fg_top K K⟮x⟯) (tf.trans eq.symm) hg

lemma sepAbove {R S M : Type u} [Field R] [Field S] [Field M]
    [Algebra R M] [Algebra S M] (P : IntermediateField R M)
    (le : (P : Set M) ⊆ Set.range (algebraMap S M))
    (sep : Algebra.IsSeparable P M) : Algebra.IsSeparable S M := by
  let f := (algebraMap S M).codRestrict (algebraMap S M).fieldRange (fun a => ⟨a,rfl⟩)
  have sur : Function.Surjective f := by
    rintro ⟨_,a,rfl⟩
    exact ⟨a,rfl⟩
  let e := RingEquiv.ofBijective f ⟨f.injective,sur⟩
  let j := (algebraMap P M).codRestrict (algebraMap S M).fieldRange (fun a => le a.property)
  let := (e.symm.toRingHom.comp j).toAlgebra
  have : IsScalarTower P S M :=
    IsScalarTower.of_algebraMap_eq fun a => congrArg Subtype.val (e.apply_symm_apply (j a)).symm
  exact Algebra.isSeparable_tower_top_of_isSeparable P S M

lemma liftGenerator (deg : Laws.degreeEquality.{u,u})
    (i : IsValuedEmbedding W T (algebraMap K L)) (tw : Tame W)
    (tr : Algebra.trdeg K L = 1) (hb : Henselian B) (d : Composite B T V)
    (vs : Function.Surjective (valueMap i))
    {J : ValuationSubring (Residue T)} {D : ValuationSubring (Residue J)}
    (g : Composite V J D) :
    letI := (residueMap i).toAlgebra
    ∀ a : Residue T, Transcendental (Residue W) a → GeneratedHensel J (Residue W) a →
    ∃ x : L, Transcendental K x ∧ GeneratedHensel B K x := by
  let := (residueMap i).toAlgebra
  intro a ta gen
  obtain ⟨x,_,rfl⟩ := resLift T a
  obtain ⟨tx,alg,defl⟩ := defectlessBase deg i tw tr x ta
  have ht := ((henselian_composite d).mp hb).1
  let F := K⟮x⟯
  obtain ⟨G,hg⟩ := inside (inc T F) ht
  let P := G.restrictScalars K
  have pg : F ≤ P := fun y hy => G.algebraMap_mem (⟨y,hy⟩ : F)
  have sep := (hens_props gen).2
  let := (residueMap (inc T G)).toAlgebra
  have r : Algebra.IsSeparable (Residue (resV T G)) (Residue T) := by
    apply sepAbove (Residue W)⟮residue T x⟯ _ sep
    exact show (Residue W)⟮residue T x⟯ ≤ resField i P from
      adjoin_simple_le_iff.mpr (resMem i P (pg (mem_adjoin_simple_self K x)))
  refine ⟨x,tx,IK.generated_of_minimal hb x ?_⟩
  intro N hn xn
  obtain ⟨tn,vn⟩ := (henselian_composite (restrictComp d N)).mp hn
  have vR := (hens_res i N V).mp vn
  have jR := ((henselian_composite (restrictComp g (resField i N))).mp vR).1
  have full : Function.Surjective (residueMap (inc T N)) :=
    ClosedCase.minimal gen (resField i N) jR
      (fun y => (show (Residue W)⟮residue T x⟯ ≤ resField i N from
        adjoin_simple_le_iff.mpr (resMem i N xn)) y.property)
  have fn : F ≤ N := adjoin_simple_le_iff.mpr xn
  have gn : G ≤ IntermediateField.extendScalars fn := henselization_le ht hg tn
  have vg : Function.Surjective (valueMap (inc T G)) := by
    intro y
    obtain ⟨z,rfl⟩ := vs y
    exact ⟨_,(congrFun (side_comp (restrict_extension i P) (inc T P) i).1 z).symm⟩
  have : Algebra.IsAlgebraic G L := Algebra.IsAlgebraic.tower_top (K := F) G
  exact unramified (inc T G) hg.2.2.1 (defl G hg) vg r
    (IntermediateField.extendScalars gn) tn full

end FiniteRank
open FiniteRank

theorem finiteRankImmediate_conditional (deg : Laws.degreeEquality.{u,u}) :
    Laws.finiteRankImmediate.{u} := by
  intro K H M _ _ _ _ _ _ _ A B Z h ht hr p hp hc hi fg tr hh
  obtain ⟨W,U,w,c,d,vw,tu,S,D,s,e,g,_,_,_,im,_,_,gen⟩ :=
    rankDrop h ht hr p hp hc hi fg tr
  let := (residueMap w.first).toAlgebra
  obtain ⟨t,dt⟩ := coarse d hh.2.1
  let := (residueMap t.first).toAlgebra
  have hd := (transport s.second im.2).mp ((henselian_composite e).mp tu.1).2
  obtain ⟨j,dj,hj⟩ := residueHens hh dt t.first t.second g hd
  have k : IsValuedEmbedding W t.coarse (algebraMap K M) := by
    rw [IsScalarTower.algebraMap_eq K H M]
    exact embedding_comp w.first t.first
  let := (residueMap k).toAlgebra
  obtain ⟨vk,rk⟩ := sidesTower w.first t.first k
  have : IsScalarTower (Residue W) (Residue w.coarse) (Residue t.coarse) :=
    IsScalarTower.of_algebraMap_eq' rk
  obtain ⟨a,ta,ga⟩ := gen hj
  have vs : Function.Surjective (valueMap k) := by
    rw [vk]
    exact (Drop.splitImmediate hh.2.1 (hens_props hh).1 d dt t.first t.second).1.comp vw
  have := hh.1
  have tm : Algebra.trdeg K M = 1 := by
    rw [← trdeg_add_eq K H,trdeg_eq_zero (R := H),add_zero,tr]
  exact liftGenerator deg k (tame_composite c ht).1 tm hh.2.2.1 dt vs dj a ta ga

end JointFoundations.FND03.Valued

universe v8_closure_4ef61c5fe807a014_u0
theorem _root_.«JointFoundations».«FND03».«Valued».«finiteRankImmediate» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«finiteRankImmediate».{v8_closure_4ef61c5fe807a014_u0} :=
  @_root_.«JointFoundations».«FND03».«Valued».«finiteRankImmediate_conditional».{v8_closure_4ef61c5fe807a014_u0} (@_root_.«JointFoundations».«FND03».«Valued».«degreeEquality».{v8_closure_4ef61c5fe807a014_u0, v8_closure_4ef61c5fe807a014_u0})
