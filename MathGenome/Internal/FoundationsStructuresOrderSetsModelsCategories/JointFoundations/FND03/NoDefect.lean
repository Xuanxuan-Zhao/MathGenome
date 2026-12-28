import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.RingTheory.Localization.BaseChange
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.NoDefect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Gauss
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening
import Batteries.Tactic.OpenPrivate
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

noncomputable section
namespace JointFoundations.FND03.Valued
open Gauss IntermediateField
universe u v w
private lemma fgQuot {G : Type*} [AddCommGroup G] (D H : AddSubgroup G)
    [H.FiniteIndex] (S : Set G) (fin : S.Finite) (le : H ≤ D ⊔ AddSubgroup.closure S) :
    AddGroup.FG (G ⧸ D) := by
  let q := QuotientAddGroup.mk' D
  choose r hr using QuotientAddGroup.mk'_surjective H
  let T := q '' (Set.range r ∪ S)
  refine AddGroup.fg_iff.mpr ⟨T,eq_top_iff.mpr ?_, ((Set.finite_range r).union fin).image q⟩
  intro a _
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D a
  let z := QuotientAddGroup.mk' H g
  have hz : g - r z ∈ H := by simpa [sub_eq_add_neg,add_comm] using QuotientAddGroup.eq.mp (hr z)
  obtain ⟨d,hd,s,hs,e⟩ := AddSubgroup.mem_sup.mp (le hz)
  have eq : q d = 0 := (QuotientAddGroup.eq_zero_iff (N := D) d).mpr hd
  change q g ∈ _
  rw [← sub_add_cancel g (r z), ← e, map_add, map_add, eq, zero_add]
  refine AddSubgroup.add_mem _ ?_ (AddSubgroup.subset_closure ⟨_,Or.inl (Set.mem_range_self z),rfl⟩)
  exact (show AddSubgroup.closure S ≤ (AddSubgroup.closure T).comap q from
    (AddSubgroup.closure_le _).mpr fun x hx => AddSubgroup.subset_closure ⟨x,Or.inr hx,rfl⟩) hs

private lemma fgField {R S T : Type*} [Field R] [Field S] [Field T]
    [Algebra R T] [Algebra S T] [FiniteDimensional S T]
    (X : Set T) (fin : X.Finite) (le : ∀ a : S, algebraMap S T a ∈ adjoin R X) :
    (⊤ : IntermediateField R T).FG := by
  obtain ⟨Y,hY,e⟩ := fg_def.mp (fg_top S T)
  refine fg_def.mpr ⟨X ∪ Y,fin.union hY,eq_top_iff.mpr ?_⟩
  let D := adjoin R (X ∪ Y)
  let E : IntermediateField S T := { D.toSubfield with
    algebraMap_mem' := fun a => adjoin.mono R X _ Set.subset_union_left (le a) }
  have h : adjoin S Y ≤ E := adjoin_le_iff.mpr fun y hy =>
    subset_adjoin R _ (Or.inr hy)
  rw [e] at h
  exact fun x _ => h (mem_top)

private lemma liftedSides {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A : ValuationSubring K} {B : ValuationSubring L}
    (h : IsValuedEmbedding A B (algebraMap K L)) [Algebra.EssFiniteType K L]
    {I J : Type v} (x : I → Lˣ) (y : J → L) (H : Independent h x y)
    (card : Algebra.trdeg K L ≤ Cardinal.mk (I ⊕ J)) :
    AddGroup.FG (Gamma B ⧸ (valueHom h).range) ∧
    (let := (residueMap h).toAlgebra
     (⊤ : IntermediateField (Residue A) (Residue B)).FG) := by
  have ai := (formula h x y H).1
  have tb := ai.isTranscendenceBasis_of_trdeg_le (trdeg_lt_aleph0 K L) card
  have : Finite (I ⊕ J) := finite_of_isTranscendenceBasis tb
  have : Finite I := Finite.of_injective (Sum.inl : I → I ⊕ J) Sum.inl_injective
  have : Finite J := Finite.of_injective (Sum.inr : J → I ⊕ J) Sum.inr_injective
  let E := adjoin K (Set.range (family x y))
  let C := B.comap E.val.toRingHom
  have i : IsValuedEmbedding C B (algebraMap E L) := incl B E
  have : Algebra.EssFiniteType E L := Algebra.EssFiniteType.of_comp K E L
  have : Algebra.IsAlgebraic E L := tb.isAlgebraic_field
  obtain ⟨hi,hr,_⟩ := fundamental_inequality i Algebra.finite_of_essFiniteType_of_isAlgebraic
  let := (residueMap h).toAlgebra
  obtain ⟨v,r⟩ := sides h x y H
  constructor
  · apply fgQuot _ (valueHom i).range _ (Set.finite_range (finiteValue B ∘ x))
    rintro _ ⟨g,rfl⟩
    obtain ⟨z,rfl⟩ := finiteValue_surjective C g
    exact (v _).mp ⟨Units.map (algebraMap E L).toMonoidHom z, z.val.property,
      (valueMap_finiteValue i z).symm⟩
  · let := (residueMap i).toAlgebra
    have : FiniteDimensional (Residue C) (Residue B) := hr
    apply fgField (S := Residue C) _ (Set.finite_range (residue B ∘ y))
    intro a
    obtain ⟨z,rfl⟩ := residue_surj C a
    change residueMap i (residue C z) ∈ (adjoin _ _ : IntermediateField _ _)
    rw [residueMap_residue]
    exact (show residue B z ∈ (adjoin (Residue A) (Set.range (residue B ∘ y)) : Set _) by
      rw [← r]; exact ⟨z,z.property,rfl⟩)

theorem finiteSides : Laws.finiteSides.{u,v} := by
  intro K _ L _ _ A B h fg eq
  have := fg_top_iff.mp fg
  let := (residueMap h).toAlgebra
  let f := rationalize h ∘ finiteValue B
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    let Q := Gamma B ⧸ (valueHom h).range
    rw [← Submodule.baseChange_top (R := ℤ) (M := Q) ℚ, Submodule.baseChange_eq_span]
    apply Submodule.span_mono
    rintro _ ⟨q,_,rfl⟩
    obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom h).range q
    obtain ⟨x,rfl⟩ := finiteValue_surjective B g
    exact ⟨x,rfl⟩
  let b := Module.Basis.ofSpan sp
  choose x hx using fun i => Module.Basis.ofSpan_subset sp (Set.mem_range_self i)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis (Residue A) (Residue B)
  choose y hy using fun j : s => residue_surj B j.val
  apply liftedSides h x y
  · constructor
    · change LinearIndependent ℚ (f ∘ x)
      rw [show f ∘ x = ⇑b from funext hx]
      exact b.linearIndependent
    · rw [show residue B ∘ y = Subtype.val from funext hy]
      exact hs.1
  · have br := b.mk_eq_rank
    rw [Cardinal.lift_id, Cardinal.lift_id] at br
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, hs.cardinalMk_eq_trdeg, br]
    exact le_of_eq eq

open Cardinal

private abbrev rr (G : Type*) [AddCommGroup G] :=
  Module.rank ℚ (TensorProduct ℤ ℚ G)

/-- Right exactness suffices since we only need an upper bound on the middle rank. -/
private lemma rrExact {G : Type v} {H J : Type w} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup J] (i : G →+ H) (p : H →+ J) (ep : Function.Exact i p)
    (sur : Function.Surjective p) :
    lift.{v} (rr H) ≤ lift.{w} (rr G) + lift.{v} (rr J) := by
  let f := i.toIntLinearMap.baseChange ℚ
  let g := p.toIntLinearMap.baseChange ℚ
  have ex : Function.Exact f g :=
    lTensor_exact (f := i.toIntLinearMap) (g := p.toIntLinearMap) ℚ ep sur
  have gs : Function.Surjective g := LinearMap.baseChange_surjective ℚ sur
  unfold rr
  rw [← g.rank_range_add_rank_ker, rank_range_of_surjective g gs, ex.linearMap_ker_eq,
    lift_add, add_comm]
  exact add_le_add_left (lift_rank_range_le f) _

private lemma rrFactors {G : Type v} {H J : Type w} [AddCommGroup G] [AddCommGroup H]
    [AddCommGroup J] (i : G →+ H) (p : H →+ J)
    (D : AddSubgroup G) (E : AddSubgroup H) (F : AddSubgroup J)
    (sur : Function.Surjective p) (im : E.map p ≤ F) (pre : D ≤ E.comap i)
    (zero : ∀ g, p (i g) ∈ F) (ker : ∀ x, p x ∈ F → ∃ g, i g - x ∈ E) :
    lift.{v} (rr (H ⧸ E)) ≤ lift.{w} (rr (G ⧸ D)) + lift.{v} (rr (J ⧸ F)) := by
  let a := QuotientAddGroup.map D E i pre
  let b := QuotientAddGroup.map E F p (AddSubgroup.map_le_iff_le_comap.mp im)
  apply rrExact a b
  · intro y
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective E y
    change (↑(p x) : J ⧸ F) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · intro hx
      obtain ⟨g,hg⟩ := ker x hx
      exact ⟨QuotientAddGroup.mk' D g, QuotientAddGroup.eq_iff_sub_mem.mpr hg⟩
    · rintro ⟨z,hz⟩
      obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective D z
      have t : i g - x ∈ E := QuotientAddGroup.eq_iff_sub_mem.mp hz
      have e := im (show p (i g - x) ∈ E.map p from ⟨_,t,rfl⟩)
      rw [map_sub] at e
      simpa using F.sub_mem (zero g) e
  · intro z
    obtain ⟨t,rfl⟩ := QuotientAddGroup.mk'_surjective F z
    obtain ⟨x,rfl⟩ := sur t
    exact ⟨QuotientAddGroup.mk' E x,rfl⟩

private lemma squeezeCard {a b c d : Cardinal} (ab : a ≤ b) (cd : c ≤ d)
    (e : b + d ≤ a + c) (fin : b + d < ℵ₀) : b = a ∧ d = c := by
  obtain ⟨hb,hd⟩ := add_lt_aleph0_iff.mp fin
  exact ⟨le_antisymm ((add_le_add_iff_of_lt_aleph0 hd).mp
    (e.trans (by gcongr))) ab, le_antisymm ((add_le_add_iff_of_lt_aleph0 hb).mp
      (by rw [add_comm d,add_comm c]; exact e.trans (by gcongr))) cd⟩

theorem towerEquality : Laws.towerEquality.{u,v,w} := by
  intro K _ L _ M _ _ _ _ _ A B C h k l fg eq
  have sc : valueMap l = valueMap k ∘ valueMap h ∧
      residueMap l = (residueMap k).comp (residueMap h) := by
    clear fg eq
    generalize he : algebraMap K M = f at l ⊢
    rw [IsScalarTower.algebraMap_eq K L M] at he
    subst f
    exact side_comp h k l
  have e (x : Gamma A) : valueHom l x = valueHom k (valueHom h x) := congrFun sc.1 x
  have vr : lift.{v} (rationalRank l) ≤ lift.{w} (rationalRank h) + lift.{v} (rationalRank k) := by
    apply rrFactors (valueHom k) (AddMonoidHom.id _) _ _ _ Function.surjective_id
    · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
      exact ⟨_,(e x).symm⟩
    · rintro _ ⟨x,rfl⟩
      exact ⟨_,e x⟩
    · exact fun g => ⟨g,rfl⟩
    · rintro x ⟨g,hg⟩
      change valueHom k g = x at hg
      exact ⟨g,by rw [hg,sub_self]; exact AddSubgroup.zero_mem _⟩
  let := (residueMap h).toAlgebra
  let := (residueMap k).toAlgebra
  let := (residueMap l).toAlgebra
  have : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' sc.2
  have := fg_top_iff.mp fg
  have a := lift_le.{w}.mpr (inequality h)
  have b := lift_le.{v}.mpr (inequality k)
  have t := lift_trdeg_add_eq K L M
  have ans := squeezeCard a b (by
    rw [t,show Algebra.trdeg K M = _ from (show Algebra.trdeg K M =
      rationalRank l + Algebra.trdeg (Residue A) (Residue C) from eq),
      lift_add,lift_add,lift_add,add_add_add_comm (lift (rationalRank h)),
      lift_trdeg_add_eq]
    exact add_le_add_left vr _) (t.trans_lt (lift_lt_aleph0.mpr (trdeg_lt_aleph0 K M)))
  exact ⟨lift_injective ans.1,lift_injective ans.2⟩

open private resLift liftUnit square from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Coarsening

private lemma residueComposite {K : Type*} [Field K] {A W : ValuationSubring K}
    {U : ValuationSubring (Residue W)} (c : Composite A W U) :
    ∃ e : Residue A →+* Residue U, Function.Surjective e ∧
      ∀ x : A, e (IsLocalRing.residue A x) = residue U (residue W x) := by
  let t : A →+* W := A.toSubring.inclusion c.le
  let f : A →+* U := ((IsLocalRing.residue W).comp t).codRestrict U (by
    intro x
    change IsLocalRing.residue W (t x) ∈ U
    rw [← residue_integral]
    exact ((c x).mp x.property).2)
  have fe (x : A) : (f x : Residue W) = residue W x := (residue_integral W (t x)).symm
  have fs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,e⟩ := resLift W y
    let z : A := ⟨x,(c x).mpr ⟨hx,e.symm ▸ y.property⟩⟩
    exact ⟨z,Subtype.ext ((fe z).trans e)⟩
  have := IsLocalHom.of_surjective f fs
  refine ⟨IsLocalRing.ResidueField.map f,?_,fun x => ?_⟩
  · intro y
    obtain ⟨z,rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨x,rfl⟩ := fs z
    exact ⟨_,IsLocalRing.ResidueField.map_residue f x⟩
  · rw [IsLocalRing.ResidueField.map_residue,← residue_integral,fe]

private lemma trdegSquare {R S : Type u} {T V : Type v} [Field R] [Field S] [Field T] [Field V]
    [Algebra R T] [Algebra S V] (f : R →+* S) (g : T →+* V)
    (fs : Function.Surjective f) (gs : Function.Surjective g)
    (comm : ∀ x, g (algebraMap R T x) = algebraMap S V (f x)) :
    Algebra.trdeg R T = Algebra.trdeg S V := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp (algebraMap R T)).toAlgebra
  have : IsScalarTower R T V := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R S V := IsScalarTower.of_algebraMap_eq comm
  have : Module.Finite R S := Module.Finite.of_surjective (Algebra.linearMap R S) fs
  have : Module.Finite T V := Module.Finite.of_surjective (Algebra.linearMap T V) gs
  have e := (lift_trdeg_add_eq R T V)
  have d := lift_trdeg_add_eq R S V
  rw [trdeg_eq_zero (R := T),lift_zero,add_zero,lift_id,lift_id] at e
  rw [trdeg_eq_zero (R := R) (A := S),lift_zero,zero_add] at d
  exact e.trans (lift_injective d.symm)

private lemma stageRanks {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L]
    {A W : ValuationSubring K} {U : ValuationSubring (Residue W)}
    {B : ValuationSubring L} (h : IsValuedEmbedding A B (algebraMap K L))
    (s : Stages W U (algebraMap K L))
    (c : Composite A W U) (d : Composite B s.coarse s.induced) :
    letI := (residueMap s.first).toAlgebra
    rationalRank h ≤ rationalRank s.second + rationalRank s.first := by
  let := (residueMap s.first).toAlgebra
  obtain ⟨p,i,ps,_,_,_,_,pe,ie⟩ := compositionValues c
  obtain ⟨q,j,qs,_,_,jk,_,qe,je⟩ := compositionValues d
  have sq := square h s.first pe qe
  have comm (g : Gamma U) : j (valueHom s.second g) = valueHom h (i g) := by
    obtain ⟨y,rfl⟩ := finiteValue_surjective U g
    obtain ⟨x,a⟩ := liftUnit W y
    change j (valueMap s.second _) = valueMap h _
    rw [valueMap_finiteValue,ie x y a,valueMap_finiteValue]
    apply je
    exact (residueMap_residue s.first x).symm.trans (congrArg (residueMap s.first) a)
  apply lift_le.{v}.mp
  rw [lift_add]
  apply rrFactors j q _ _ _ qs
  · rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨_,(sq a).symm⟩
  · rintro _ ⟨a,rfl⟩
    exact ⟨_,(comm a).symm⟩
  · intro g
    have t : j g ∈ q.ker := jk ▸ (show j g ∈ j.range from ⟨g,rfl⟩)
    rw [AddMonoidHom.mem_ker.mp t]
    exact AddSubgroup.zero_mem _
  · rintro x ⟨a,ha⟩
    obtain ⟨b,rfl⟩ := ps a
    have t : x - valueHom h b ∈ j.range := by
      rw [jk,AddMonoidHom.mem_ker,map_sub,sq,ha,sub_self]
    obtain ⟨g,hg⟩ := t
    exact ⟨g,-b,by rw [hg,map_neg,sub_right_comm,sub_self,zero_sub]⟩

theorem stagesEquality : Laws.stagesEquality.{u,v} := by
  intro K _ L _ _ A W U B h s c d fg eq
  let := (residueMap h).toAlgebra
  let := (residueMap s.first).toAlgebra
  let := (residueMap s.second).toAlgebra
  obtain ⟨f,fs,fe⟩ := residueComposite c
  obtain ⟨g,gs,ge⟩ := residueComposite d
  have r : Algebra.trdeg (Residue A) (Residue B) =
      Algebra.trdeg (Residue U) (Residue s.induced) := by
    apply trdegSquare f g fs gs
    intro x
    obtain ⟨a,rfl⟩ := IsLocalRing.residue_surjective x
    change g (IsLocalRing.ResidueField.map (integralMap h) _) = residueMap s.second _
    rw [IsLocalRing.ResidueField.map_residue,ge,fe,residueMap_residue,residueMap_residue]
    rfl
  have a := inequality s.first
  have b := inequality (K := Residue W) (L := Residue s.coarse) s.second
  have t : Algebra.trdeg K L ≤ rationalRank s.first +
      (rationalRank s.second + Algebra.trdeg (Residue U) (Residue s.induced)) := by
    change Algebra.trdeg K L = rationalRank h + Algebra.trdeg (Residue A) (Residue B) at eq
    rw [eq,r,← add_assoc,add_comm (rationalRank s.first)]
    exact add_le_add_left (stageRanks h s c d) _
  have e := le_antisymm (a.trans t) (add_le_add_right b (rationalRank s.first))
  have := fg_top_iff.mp fg
  have fin := lt_of_le_of_lt (le_self_add.trans a) (trdeg_lt_aleph0 K L)
  exact ⟨le_antisymm (t.trans e.ge) a,(finiteSides s.first fg (le_antisymm (t.trans e.ge) a)).2,
    (Cardinal.add_right_inj_of_lt_aleph0 fin).mp (by rw [add_comm,add_comm _ (rationalRank s.first)]; exact e)⟩

section Chains
variable {G H : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]

private lemma satNat (D : AddSubgroup H) (co : Set.OrdConnected (D : Set H))
    (x : H) (n : ℕ) (pos : 0 < n) (hx : n • x ∈ D) : x ∈ D := by
  obtain _|n := n
  · cases pos
  rw [succ_nsmul] at hx
  rcases le_total 0 x with h|h
  · exact co.out D.zero_mem hx ⟨h,le_add_of_nonneg_left (nsmul_nonneg h _)⟩
  · exact co.out hx D.zero_mem ⟨add_le_of_nonpos_left (nsmul_nonpos h _),h⟩

private lemma satInt (D : AddSubgroup H) (co : Set.OrdConnected (D : Set H))
    (x : H) (n : ℤ) (ne : n ≠ 0) (hx : n • x ∈ D) : x ∈ D := by
  rcases n with n|n
  · exact satNat D co x n (Nat.pos_of_ne_zero (fun h => ne (by rw [h]; rfl))) (by simpa using hx)
  · exact satNat D co x (n+1) (by omega) (by simpa [negSucc_zsmul] using D.neg_mem hx)

private abbrev linPart (f : G →+ H) (D : AddSubgroup H) :=
  Submodule.span ℚ ((fun x : H => TensorProduct.tmul ℤ (1 : ℚ)
    (QuotientAddGroup.mk' f.range x)) '' (D : Set H))

omit [LinearOrder G] [IsOrderedAddMonoid G] in
private lemma stepSpan (f : G →+ H) {D E : AddSubgroup H} (lt : D < E)
    (co : Set.OrdConnected (D : Set H)) (eq : D.comap f = E.comap f) :
    linPart f D < linPart f E := by
  refine lt_of_le_not_ge (Submodule.span_mono (Set.image_mono lt.le)) ?_
  intro rev
  apply lt.not_ge
  intro x hx
  let P := D ⊔ f.range
  let q := QuotientAddGroup.map f.range P (AddMonoidHom.id H) (show f.range ≤ P from le_sup_right)
  let t := q.toIntLinearMap.baseChange ℚ
  have ker : linPart f D ≤ LinearMap.ker t := by
    apply Submodule.span_le.mpr
    rintro _ ⟨z,hz,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.baseChange_tmul]
    change TensorProduct.tmul ℤ (1 : ℚ) (↑z : H ⧸ P) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).mpr (show z ∈ P from (show D ≤ P from le_sup_left) hz),
      TensorProduct.tmul_zero]
  have e := LinearMap.mem_ker.mp (ker (rev (Submodule.subset_span (Set.mem_image_of_mem _ hx))))
  rw [LinearMap.baseChange_tmul] at e
  let m := TensorProduct.mk ℤ ℚ (H ⧸ P) 1
  have ez : m (QuotientAddGroup.mk' P x) = 0 := e
  obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) m).mp ez
  change n.val • QuotientAddGroup.mk' P x = 0 at hn
  rw [← map_zsmul] at hn
  have mem : n.val • x ∈ P := (QuotientAddGroup.eq_zero_iff _).mp hn
  obtain ⟨d,hd,_,⟨a,rfl⟩,he⟩ := AddSubgroup.mem_sup.mp mem
  have ha : a ∈ E.comap f := by
    change f a ∈ E
    rw [eq_sub_iff_add_eq' |>.mpr he]
    exact E.sub_mem (E.zsmul_mem hx _) (lt.le hd)
  rw [← eq] at ha
  exact satInt D co x n.val (nonZeroDivisors.ne_zero n.property) (he ▸ D.add_mem hd ha)

/-- Compress repeated base intersections, charging each deletion to dimension growth. -/
private lemma countChain {X : Type*} [PartialOrder X] (P : X → Prop)
    (n : ℕ) (c : Fin (n+1) → X) (d : Fin (n+1) → ℕ)
    (hc : Monotone c) (hd : Monotone d) (hp : ∀ i, P (c i))
    (step : ∀ i j, i < j → c i = c j → d i < d j) :
    ∃ k : ℕ, n ≤ k + d (Fin.last n) ∧
      ∃ b : Fin (k+1) → X, StrictMono b ∧ (∀ i, P (b i)) ∧ b (Fin.last k) = c (Fin.last n) := by
  induction n with
  | zero => exact ⟨0,Nat.zero_le _,c,fun i j h => by omega,hp,rfl⟩
  | succ n ih =>
    obtain ⟨k,hk,b,hb,pb,endb⟩ := ih (fun i => c i.castSucc) (fun i => d i.castSucc)
      (fun _ _ h => hc (Fin.castSucc_le_castSucc_iff.mpr h))
      (fun _ _ h => hd (Fin.castSucc_le_castSucc_iff.mpr h)) (fun i => hp _)
      (fun _ _ h => step _ _ (Fin.castSucc_lt_castSucc_iff.mpr h))
    have l := Fin.castSucc_lt_last (Fin.last n)
    rcases (hc l.le).eq_or_lt with e|e
    · have t := step _ _ l e
      exact ⟨k,by omega,b,hb,pb,endb.trans e⟩
    · have t := hd l.le
      let a := c (Fin.last (n+1))
      let r : Fin (k+2) → X := Fin.snoc b a
      refine ⟨k+1,by omega,r,Fin.strictMono_iff_lt_succ.mpr ?_,?_,Fin.snoc_last _ _⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa only [r,Fin.snoc_castSucc,Fin.succ_last,Fin.snoc_last,endb] using
            (show b (Fin.last k) < a from endb.trans_lt e)
        | cast i =>
          simp only [r,← Fin.castSucc_succ,Fin.snoc_castSucc]
          exact hb Fin.castSucc_lt_succ
      · intro i
        induction i using Fin.lastCases with
        | last => rw [show r _ = a from Fin.snoc_last _ _]; exact hp _
        | cast i => rw [show r _ = b i from Fin.snoc_castSucc _ _ _]; exact pb _
end Chains

theorem rankBound : Laws.rankBound.{u,v} := by
  intro K _ L _ _ A B h n hn
  let f := valueHom h
  have fm : Monotone f := fun x y => ((side_embeddings h).2.2.2.2.2.1 x y).mpr
  let V := TensorProduct ℤ ℚ (Gamma B ⧸ f.range)
  have small : Module.rank ℚ V < ℵ₀ := hn.trans_lt natCast_lt_aleph0
  have : Finite (Module.Basis.ofVectorSpaceIndex ℚ V) :=
    (Module.Basis.finite_ofVectorSpaceIndex_of_rank_lt_aleph0 small).to_subtype
  have : Module.Finite ℚ V := Module.Finite.of_basis (Module.Basis.ofVectorSpace ℚ V)
  have dim : Module.finrank ℚ V ≤ n := by
    apply Nat.cast_le (α := Cardinal.{v}) |>.mp
    rw [Module.finrank_eq_rank]
    exact hn
  refine iSup_le fun m => iSup_le fun ⟨c,hc,co⟩ => ?_
  let P := fun D : AddSubgroup (Gamma A) => Set.OrdConnected (D : Set (Gamma A))
  let b := fun i => (c i).comap f
  let d := fun i => Module.finrank ℚ (linPart f (c i))
  have mono : Monotone b := fun _ _ l _ hx => hc.monotone l hx
  have md : Monotone d := fun _ _ l =>
    Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (hc.monotone l)))
  have pb (i) : P (b i) := by
    constructor
    intro x hx y hy z hz
    exact (co i).out (show f x ∈ c i from hx) (show f y ∈ c i from hy)
      ⟨fm hz.1,fm hz.2⟩
  obtain ⟨k,hk,r,hr,pr,_⟩ := countChain P m b d mono md pb (fun i j l eq =>
    Submodule.finrank_lt_finrank_of_lt (stepSpan f (hc l) (co i) eq))
  have kl : (k : ℕ∞) ≤ valuationRank A :=
    le_iSup_of_le k (le_iSup_of_le ⟨r,hr,pr⟩ le_rfl)
  have dl : d (Fin.last m) ≤ n := (Submodule.finrank_le _).trans dim
  have l : m ≤ k + n := by omega
  exact (Nat.cast_le.mpr l).trans (by rw [Nat.cast_add]; gcongr)

section Hull
variable {G H : Type*} [AddCommGroup G] 
    [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]

private def bounds (f : G →+ H) (D : AddSubgroup G) : AddSubgroup H where
  carrier := {x | ∃ a ∈ D, ∃ b ∈ D, f a ≤ x ∧ x ≤ f b}
  zero_mem' := ⟨0,D.zero_mem,0,D.zero_mem,(map_zero f).le,(map_zero f).ge⟩
  add_mem' := by
    rintro x y ⟨a,ha,b,hb,l,u⟩ ⟨c,hc,d,hd,r,v⟩
    exact ⟨a+c,D.add_mem ha hc,b+d,D.add_mem hb hd,by rw [map_add]; exact add_le_add l r,
      by rw [map_add]; exact add_le_add u v⟩
  neg_mem' := by
    rintro x ⟨a,ha,b,hb,l,u⟩
    exact ⟨-b,D.neg_mem hb,-a,D.neg_mem ha,by rw [map_neg]; exact neg_le_neg u,
      by rw [map_neg]; exact neg_le_neg l⟩

private lemma boundsConvex (f : G →+ H) (D : AddSubgroup G) :
    Set.OrdConnected (bounds f D : Set H) := by
  constructor
  rintro x ⟨a,ha,_,_,l,_⟩ y ⟨_,_,b,hb,_,u⟩ z hz
  exact ⟨a,ha,b,hb,l.trans hz.1,hz.2.trans u⟩

private lemma boundsStrict [LinearOrder G] (f : G →+ H) (fm : ∀ x y, f x ≤ f y ↔ x ≤ y)
    {D E : AddSubgroup G} (l : D < E) (co : Set.OrdConnected (D : Set G)) :
    bounds f D < bounds f E := by
  refine lt_of_le_not_ge ?_ ?_
  · rintro x ⟨a,ha,b,hb,r,s⟩
    exact ⟨a,l.le ha,b,l.le hb,r,s⟩
  · intro h
    apply l.not_ge
    intro x hx
    obtain ⟨a,ha,b,hb,r,s⟩ := h (show f x ∈ bounds f E from ⟨x,hx,x,hx,le_rfl,le_rfl⟩)
    exact co.out ha hb ⟨(fm _ _).mp r,(fm _ _).mp s⟩
end Hull

theorem algebraicRank : Laws.algebraicRank.{u,v} := by
  intro K _ L _ _ _ A B h
  apply le_antisymm
  · have r : rationalRank h ≤ (↑(0 : ℕ) : Cardinal) := by
      rw [Nat.cast_zero,← trdeg_eq_zero (R := K) (A := L)]
      exact le_self_add.trans (inequality h)
    simpa using rankBound h 0 r
  · refine iSup_le fun n => iSup_le fun ⟨c,hc,co⟩ => ?_
    have t : StrictMono (fun i => bounds (valueHom h) (c i)) := fun i j l =>
      boundsStrict _ (side_embeddings h).2.2.2.2.2.1 (hc l) (co i)
    exact le_iSup_of_le n (le_iSup_of_le ⟨_,t,fun i => boundsConvex _ _⟩ le_rfl)

end JointFoundations.FND03.Valued
