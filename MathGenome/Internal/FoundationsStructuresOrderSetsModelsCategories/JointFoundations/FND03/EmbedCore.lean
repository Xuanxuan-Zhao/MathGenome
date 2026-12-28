import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.EmbedCore
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.RelativeClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.DiagramEmbedding
import Mathlib.FieldTheory.AlgebraicClosure

import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.EmbedFinite
noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Gauss Cardinal Sorted
universe u v w t
set_option maxHeartbeats 1000000

variable {K : Type u} [Field K] {D : Type v} [Field D] {L : Type w} [Field L]
  [Algebra K D] [Algebra K L]
  {A : ValuationSubring K} {B : ValuationSubring D} {C : ValuationSubring L}
  (i : IsValuedEmbedding A B (algebraMap K D))

private lemma restrictBase (F : IntermediateField K D)
    (h : IsValuedEmbedding A B (algebraMap K D)) :
    IsValuedEmbedding A (B.comap F.val.toRingHom) (algebraMap K F) :=
  fun a b => (h a b).trans ((incl B F) (algebraMap K F a) (algebraMap K F b)).symm

-- Work in E for saturation, but generate each finite test field inside D.
private lemma glue (E : IntermediateField K D)
    (κ : Cardinal.{t}) (hk : ℵ₀ ≤ κ) (hd : HasCardinalLT D κ)
    (sat : Saturated (ValuedSyntax.threeSorted C) κ)
    (g : D → WithTop (Gamma C)) (r : D → Residue C)
    (localEmb : ∀ F : IntermediateField K D, F ≤ E → F.FG →
      ∃ f : F →ₐ[K] L, IsValuedEmbedding (B.comap F.val.toRingHom) C f.toRingHom ∧
        (∀ z : F, value C (f z) = g z.val) ∧ (∀ z : F, residue C (f z) = r z.val)) :
    ∃ f : E →ₐ[K] L, IsValuedEmbedding (B.comap E.val.toRingHom) C f.toRingHom ∧
      (∀ z : E, value C (f z) = g z.val) ∧ (∀ z : E, residue C (f z) = r z.val) := by
  let a := algebraMap K E
  let S := a.fieldRange
  let e := (algebraMap K L).comp a.rangeRestrictFieldEquiv.symm.toRingHom
  have small : HasCardinalLT E κ := hd.of_injective E.val E.val.injective
  have aux := diagramEmbedding (B.comap E.val.toRingHom) C κ hk small sat S e
    (g ∘ E.val) (r ∘ E.val)
  suffices h : ∃ f : E →+* L, IsValuedEmbedding (B.comap E.val.toRingHom) C f ∧
      (∀ b : S, f b = e b) ∧ ∀ z : E, value C (f z) = g z.val ∧ residue C (f z) = r z.val by
    obtain ⟨f,hf,he,hs⟩ := h
    have comm (b : K) : f (algebraMap K E b) = algebraMap K L b := by
      exact (he (a.rangeRestrictFieldEquiv b)).trans
        (congrArg (algebraMap K L) (a.rangeRestrictFieldEquiv.symm_apply_apply b))
    exact ⟨{ f with commutes' := comm },hf,fun z => (hs z).1,fun z => (hs z).2⟩
  apply aux
  intro t U
  let F := adjoin K (E.val '' (t : Set E))
  obtain ⟨f,hf,vg,vr⟩ := localEmb F
    (adjoin_le_iff.mpr (by rintro _ ⟨z,_,rfl⟩; exact z.property))
    (fg_adjoin_of_finite (t.finite_toSet.image _))
  have sub : U ≤ F.toSubfield.comap E.val.toRingHom := by
    apply Subfield.closure_le.mpr
    rintro z (⟨b,rfl⟩|hz)
    · exact F.algebraMap_mem b
    · exact subset_adjoin K _ ⟨z,hz,rfl⟩
  let j : U →+* F := (E.val.toRingHom.comp U.subtype).codRestrict F (fun z => sub z.property)
  refine ⟨f.toRingHom.comp j,?_,?_,fun z => ⟨vg (j z),vr (j z)⟩⟩
  · intro z b hz
    have eq : j z = algebraMap K F (a.rangeRestrictFieldEquiv.symm b) := by
      apply Subtype.ext
      exact congrArg E.val (hz.trans (a.rangeRestrictFieldEquiv_apply_symm_apply b).symm)
    exact (congrArg f eq).trans (f.commutes _)
  · intro x y
    exact ((incl B E) x y).trans (((incl B F) (j x) (j y)).symm.trans (hf _ _))

-- Transport a polynomial relation through a common overfield.
private lemma algFromCoeffs {R S : Type*} [Field R] [Field S] [Algebra R D] [Algebra S D]
    {z : D} (p : Polynomial R) (hp : p ≠ 0) (he : Polynomial.aeval z p = 0)
    (sub : ∀ n, n ∈ p.support → algebraMap R D (p.coeff n) ∈ Set.range (algebraMap S D)) :
    IsAlgebraic S z := by
  have hl : p.map (algebraMap R D) ∈ Polynomial.lifts (algebraMap S D) := by
    apply (Polynomial.lifts_iff_coeff_lifts _).mpr
    intro n
    rw [Polynomial.coeff_map]
    by_cases hn : n ∈ p.support
    · exact sub n hn
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]
      exact ⟨0,map_zero _⟩
  obtain ⟨q,hq⟩ := (Polynomial.mem_lifts _).mp hl
  refine ⟨q,?_,?_⟩
  · intro h
    rw [h,Polynomial.map_zero] at hq
    exact hp (Polynomial.map_injective _ (algebraMap R D).injective
      (hq.symm.trans (Polynomial.map_zero _).symm))
  · rw [← Polynomial.aeval_map_algebraMap D z q,hq,Polynomial.aeval_map_algebraMap,he]

private lemma viaRange {R S : Type*} [Field R] [Field S] [Algebra R D] [Algebra S D]
    (h : ∀ a : R, algebraMap R D a ∈ Set.range (algebraMap S D))
    {z : D} (hz : IsAlgebraic R z) : IsAlgebraic S z := by
  obtain ⟨p,hp,he⟩ := hz
  exact algFromCoeffs p hp he fun n _ => h _

private lemma finiteSupport {T : Set D} {z : D} (h : IsAlgebraic (adjoin K T) z) :
    ∃ U : Finset D, ↑U ⊆ T ∧ IsAlgebraic (adjoin K (U : Set D)) z := by
  classical
  obtain ⟨p,hp,he⟩ := h
  choose s hs hm using fun n => exists_finset_of_mem_adjoin (p.coeff n).property
  refine ⟨p.support.biUnion s,?_,algFromCoeffs p hp he ?_⟩
  · intro a ha
    obtain ⟨n,_,hn⟩ := Finset.mem_biUnion.mp ha
    exact hs n hn
  · intro n hn
    exact ⟨⟨_,adjoin.mono K _ _ (fun a ha => Finset.mem_biUnion.mpr ⟨n,hn,ha⟩) (hm n)⟩,rfl⟩

private lemma algMono {R S : IntermediateField K D} (h : R ≤ S) {z : D}
    (hz : IsAlgebraic R z) : IsAlgebraic S z :=
  viaRange (fun a : R => ⟨inclusion h a,rfl⟩) hz

-- The lifts bound trdeg from above and the two side ranks from below.
private lemma stageEquality {I J : Type v} (x : I → Dˣ) (y : J → D)
    (H : Independent i x y) (M : IntermediateField K D)
    (sub : adjoin K (Set.range (family x y)) ≤ M)
    (alg : ∀ z : M, IsAlgebraic (adjoin K (Set.range (family x y))) (z : D)) :
    NoTranscendenceDefect (restrictBase M i) := by
  let V := B.comap M.val.toRingHom
  let j := restrictBase M i
  let k := incl B M
  have sc := side_comp j k i
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  have upper : Algebra.trdeg K M ≤ #(I ⊕ J) := by
    let z : I ⊕ J → M := fun a => ⟨family x y a,sub (subset_adjoin K _ (Set.mem_range_self a))⟩
    let R := adjoin K (Set.range z)
    let : Algebra R D := (M.val.comp R.val).toRingHom.toAlgebra
    have tower : IsScalarTower R M D := IsScalarTower.of_algebraMap_eq' rfl
    have h : Algebra.IsAlgebraic R M := by
      constructor
      intro a
      refine (@isAlgebraic_algebraMap_iff R M D _ _ _ _ _ _ tower a (algebraMap M D).injective).mp ?_
      apply viaRange _ (alg a)
      have le : adjoin K (Set.range (family x y)) ≤ R.map M.val := by
        apply adjoin_le_iff.mpr
        rintro _ ⟨b,rfl⟩
        exact ⟨z b,subset_adjoin K _ (Set.mem_range_self b),rfl⟩
      intro b
      obtain ⟨c,hc,e⟩ := le b.property
      exact ⟨⟨c,hc⟩,e⟩
    have := (isAlgebraic_adjoin_iff_top (F := K) (s := Set.range z) (S := M)).mp h
    exact (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range z)).trans mk_range_le
  have valbound : #I ≤ rationalRank j := by
    let x' : I → Mˣ := fun a => Units.mk0
      (⟨x a,sub (subset_adjoin K _ (Set.mem_range_self (Sum.inl a)))⟩ : M)
      (fun e => (x a).ne_zero (congrArg M.val e))
    have le : (valueHom j).range ≤ (valueHom i).range.comap (valueHom k) := by
      rintro _ ⟨a,rfl⟩
      exact ⟨a,congrFun sc.1 a⟩
    let q := QuotientAddGroup.map _ _ (valueHom k) le
    suffices li : LinearIndependent ℚ (fun a => rationalize j (finiteValue V (x' a))) from
      li.cardinal_le_rank
    apply LinearIndependent.of_comp (q.toIntLinearMap.baseChange ℚ)
    convert H.1 using 1
    funext a
    simp only [Function.comp_apply,rationalize,LinearMap.baseChange_tmul]
    have e : valueHom k (finiteValue V (x' a)) = finiteValue B (x a) := by
      change valueMap k _ = _
      rw [valueMap_finiteValue]
      exact congrArg (finiteValue B) (Units.ext rfl)
    change TensorProduct.tmul ℤ (1 : ℚ) (q (QuotientAddGroup.mk (finiteValue V (x' a)))) = _
    rw [show q _ = _ from QuotientAddGroup.map_mk _ _ _ le (finiteValue V (x' a)),e]
  have resbound : #J ≤ Algebra.trdeg (Residue A) (Residue V) := by
    let y' : J → M := fun a => ⟨y a,sub (subset_adjoin K _ (Set.mem_range_self (Sum.inr a)))⟩
    let f : Residue V →ₐ[Residue A] Residue B :=
      { residueMap k with commutes' := fun a => DFunLike.congr_fun sc.2.symm a }
    suffices ai : AlgebraicIndependent (Residue A) (residue V ∘ y') from ai.cardinalMk_le_trdeg
    apply AlgebraicIndependent.of_comp f
    rw [show f ∘ (residue V ∘ y') = residue B ∘ y from funext fun a => residueMap_residue k (y' a)]
    exact H.2
  rw [mk_sum,lift_id,lift_id] at upper
  exact le_antisymm (upper.trans (add_le_add valbound resbound)) (inequality j)

-- Enlarge F by finite supports of its generators and descend equality through the tower.
private lemma finiteEquality {I J : Type v} (x : I → Dˣ) (y : J → D)
    (H : Independent i x y) (F : IntermediateField K D) (fg : F.FG)
    (alg : ∀ z : D, z ∈ F → IsAlgebraic (adjoin K (Set.range (family x y))) z) :
    NoTranscendenceDefect (restrictBase F i) := by
  classical
  obtain ⟨s,hs⟩ := fg
  choose U hU ha using fun z : s => finiteSupport (alg z (hs ▸ subset_adjoin K _ z.property))
  let T := ⋃ z : s, (U z : Set D)
  have fin : T.Finite := Set.finite_iUnion fun z => (U z).finite_toSet
  have inj := (formula i x y H).1.injective
  let P := (fun a => (x a : D)) ⁻¹' T
  let Q := y ⁻¹' T
  have hp : P.Finite := fin.preimage (show Function.Injective (fun a => (x a : D)) from
    inj.comp Sum.inl_injective).injOn
  have hq : Q.Finite := fin.preimage (show Function.Injective y from inj.comp Sum.inr_injective).injOn
  let xp : P → Dˣ := fun a => x a
  let yq : Q → D := fun a => y a
  let W := Set.range (family xp yq)
  have tw : T ⊆ W := by
    intro a ha
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp ha
    obtain ⟨b,rfl⟩ := hU z hz
    cases b with
    | inl b => exact ⟨Sum.inl ⟨b,ha⟩,rfl⟩
    | inr b => exact ⟨Sum.inr ⟨b,ha⟩,rfl⟩
  let N := adjoin K W
  let M := F ⊔ N
  have fm : F ≤ M := le_sup_left
  have mf : M.FG := by
    let := hp.fintype
    let := hq.fintype
    exact fg_sup ⟨s,hs⟩ (fg_adjoin_of_finite (Set.finite_range _))
  have ma : M ≤ (algebraicClosure N D).restrictScalars K := by
    apply sup_le
    · rw [← hs]
      apply adjoin_le_iff.mpr
      intro a h
      exact mem_algebraicClosure_iff.mpr (algMono (adjoin.mono K _ _
        ((Set.subset_iUnion (fun z : s => (U z : Set D)) ⟨a,h⟩).trans tw)) (ha ⟨a,h⟩))
    · intro a h
      exact (algebraicClosure N D).algebraMap_mem (⟨a,h⟩ : N)
  let := (residueMap i).toAlgebra
  have H' : Independent i xp yq :=
    ⟨H.1.comp (fun a : P => a.val) Subtype.val_injective,
     H.2.comp (fun a : Q => a.val) Subtype.val_injective⟩
  have eq := stageEquality i xp yq H' M le_sup_right
    (fun z => mem_algebraicClosure_iff.mp (ma z.property))
  let := (inclusion fm).toRingHom.toAlgebra
  have : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq' rfl
  have j : IsValuedEmbedding (B.comap F.val.toRingHom) (B.comap M.val.toRingHom)
      (algebraMap F M) := fun a b => ((incl B F) a b).trans
    ((incl B M) (algebraMap F M a) (algebraMap F M b)).symm
  exact (towerEquality (restrictBase F i) j (restrictBase M i)
    (fg_top_iff.mpr (essFiniteType_iff.mpr mf)) eq).1

-- Rationalization kills the remaining quotient because all basis values occur in E.
private lemma quotientTorsion {I : Type v} (x : I → Dˣ)
    (span : Submodule.span ℚ (Set.range (fun a => rationalize i (finiteValue B (x a)))) = ⊤)
    (E : IntermediateField K D) (hx : ∀ a, (x a : D) ∈ E) :
    ∀ q : Gamma B ⧸ (valueHom (incl B E)).range, ∃ n : ℕ, 0 < n ∧ n • q = 0 := by
  let P := (valueHom (incl B E)).range
  have le : (valueHom i).range ≤ P.comap (AddMonoidHom.id _) := by
    rintro _ ⟨a,rfl⟩
    exact ⟨_,(congrFun (side_comp (restrictBase E i) (incl B E) i).1 a).symm⟩
  let f := QuotientAddGroup.map _ P (AddMonoidHom.id _) le
  let t := f.toIntLinearMap.baseChange ℚ
  have ker : ⊤ ≤ LinearMap.ker t := by
    rw [← span]
    apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    let z := Units.mk0 (⟨x a,hx a⟩ : E) (fun e => (x a).ne_zero (congrArg E.val e))
    have mem : finiteValue B (x a) ∈ P := by
      refine ⟨finiteValue (B.comap E.val.toRingHom) z,?_⟩
      change valueMap (incl B E) _ = _
      rw [valueMap_finiteValue]
      exact congrArg (finiteValue B) (Units.ext rfl)
    apply LinearMap.mem_ker.mpr
    unfold rationalize t
    rw [LinearMap.baseChange_tmul]
    change TensorProduct.tmul ℤ (1 : ℚ) (↑(finiteValue B (x a)) : Gamma B ⧸ P) = 0
    rw [(QuotientAddGroup.eq_zero_iff _).mpr mem,TensorProduct.tmul_zero]
  intro q
  obtain ⟨g,rfl⟩ := QuotientAddGroup.mk'_surjective P q
  have e := LinearMap.mem_ker.mp (ker (show 
    rationalize i g ∈ (⊤ : Submodule ℚ _) by trivial))
  unfold rationalize t at e
  rw [LinearMap.baseChange_tmul] at e
  let m := TensorProduct.mk ℤ ℚ (Gamma B ⧸ P) 1
  have ez : m (QuotientAddGroup.mk' P g) = 0 := e
  obtain ⟨n,hn⟩ := (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) m).mp ez
  exact ⟨_,Int.natAbs_pos.mpr (nonZeroDivisors.ne_zero n.property),
    natAbs_nsmul_eq_zero.mpr (show n.val • QuotientAddGroup.mk' P g = 0 from hn)⟩

private lemma chooseLifts :
    ∃ (I J : Type v) (x : I → Dˣ) (y : J → D), Independent i x y ∧
      Submodule.span ℚ (Set.range (fun a => rationalize i (finiteValue B (x a)))) = ⊤ ∧
      (let := (residueMap i).toAlgebra
       IsTranscendenceBasis (Residue A) (residue B ∘ y)) := by
  let := (residueMap i).toAlgebra
  let G := Gamma B ⧸ (valueHom i).range
  let f : Dˣ → TensorProduct ℤ ℚ G := fun z => rationalize i (finiteValue B z)
  have h : ⊤ ≤ Submodule.span ℚ (Set.range f) := by
    rw [← Submodule.baseChange_top (R := ℤ) (M := G) ℚ,Submodule.baseChange_eq_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨g,_,rfl⟩
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective (valueHom i).range g
    obtain ⟨z,rfl⟩ := finiteValue_surjective B a
    exact ⟨z,rfl⟩
  let b := Module.Basis.ofSpan h
  choose x hx using fun a => Module.Basis.ofSpan_subset h (Set.mem_range_self a)
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis (Residue A) (Residue B)
  choose y hy using fun a : s => residue_surj B a.val
  have tb : IsTranscendenceBasis (Residue A) (residue B ∘ y) :=
    (show residue B ∘ y = Subtype.val from funext hy).symm ▸ hs
  have eq : (fun a => rationalize i (finiteValue B (x a))) = ⇑b := funext hx
  exact ⟨_,_,x,y,⟨eq.symm ▸ b.linearIndependent,tb.1⟩,by rw [eq,b.span_eq],tb⟩

theorem embedCore_conditional (finite : Laws.embedFinite.{u,v,w}) :
    Laws.embedCore.{u,v,w,t} := by
  intro K _ D _ L _ _ _ A B C i k p _ _ hens df perf tame hc tf κ hk hd sat σ τ sm sv sr
  obtain ⟨I,J,x,y,H,span,tb⟩ := chooseLifts i
  let R := adjoin K (Set.range (family x y))
  let E := (algebraicClosure R D).restrictScalars K
  have sub : R ≤ E := fun a h => (algebraicClosure R D).algebraMap_mem (⟨a,h⟩ : R)
  have mem (z : D) : z ∈ E ↔ IsAlgebraic R z := mem_algebraicClosure_iff
  have closed (z : D) (hz : IsAlgebraic E z) : z ∈ Set.range (algebraMap E D) := by
    have h : IsAlgebraic (algebraicClosure R D) z := hz
    exact ⟨⟨z,(mem z).mpr (h.restrictScalars R)⟩,rfl⟩
  let j : IsValuedEmbedding (B.comap E.val.toRingHom) B (algebraMap E D) := incl B E
  let := (residueMap i).toAlgebra
  let := (residueMap j).toAlgebra
  have ra : Algebra.IsAlgebraic (Residue (B.comap E.val.toRingHom)) (Residue B) := by
    constructor
    intro z
    apply viaRange _ (tb.isAlgebraic_field.isAlgebraic z)
    intro a
    have ha := a.property
    change a.val ∈ (adjoin (Residue A) (Set.range (residue B ∘ y)) : Set (Residue B)) at ha
    rw [← (sides i x y H).2] at ha
    obtain ⟨b,hb,e⟩ := ha
    exact ⟨residue (B.comap E.val.toRingHom) ⟨b,sub hb⟩,
      (residueMap_residue j _).trans e⟩
  obtain ⟨ht,_,_,imm⟩ := relative_closed j p tame closed ra
  have im := imm (quotientTorsion i x span E fun a =>
    sub (subset_adjoin K _ (Set.mem_range_self (Sum.inl a))))
  have nd (F : IntermediateField K D) (le : F ≤ E) (fg : F.FG) :
      NoTranscendenceDefect (restrictBase F i) :=
    finiteEquality i x y H F fg fun z hz => (mem z).mp (le hz)
  refine ⟨E,⟨I,J,x,y,H,span,tb,mem⟩,ht,⟨j,im⟩,?_,?_⟩
  · intro F le _ fg
    exact nd F le (essFiniteType_iff.mp (fg_top_iff.mp fg))
  · apply glue E κ hk hd sat (fun z => WithTop.map σ (value B z)) (fun z => τ (residue B z))
    intro F le fg
    exact finite i k hens df perf hc tf σ τ sm sv sr F (restrictBase F i)
      (fg_top_iff.mpr (essFiniteType_iff.mpr fg)) (nd F le fg)

end JointFoundations.FND03.Valued

universe v8_closure_98a5527a46930f43_u0 v8_closure_98a5527a46930f43_u1 v8_closure_98a5527a46930f43_u2 v8_closure_98a5527a46930f43_u3
theorem _root_.«JointFoundations».«FND03».«Valued».«embedCore» : _root_.«JointFoundations».«FND03».«Valued».«Laws».«embedCore».{v8_closure_98a5527a46930f43_u0, v8_closure_98a5527a46930f43_u1, v8_closure_98a5527a46930f43_u2, v8_closure_98a5527a46930f43_u3} :=
  @_root_.«JointFoundations».«FND03».«Valued».«embedCore_conditional».{v8_closure_98a5527a46930f43_u0, v8_closure_98a5527a46930f43_u1, v8_closure_98a5527a46930f43_u2, v8_closure_98a5527a46930f43_u3} (@_root_.«JointFoundations».«FND03».«Valued».«embedFinite».{v8_closure_98a5527a46930f43_u0, v8_closure_98a5527a46930f43_u1, v8_closure_98a5527a46930f43_u2})
