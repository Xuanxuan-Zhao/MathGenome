import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.ClosedDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteRankDegree
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ConstantDisjoint
import Mathlib.FieldTheory.FinTrdeg
import Mathlib.FieldTheory.AlgebraicClosure
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField Module
open private middle from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteRankDegree
open private satInt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.NoDefect
open private sidesTower moveHenselization pullEmbedding transUp valueRep hensImmediate rrPos saturated rationalize_ne
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.CoordinateChange
universe u v
set_option maxHeartbeats 1200000
set_option linter.style.haveILetI false
namespace ClosedDegree

lemma primeRank {P : Type*} [Field P] (V : ValuationSubring P)
    (rat : ∀ x : P, ∃ m n : ℤ, (m : P) / n = x) : valuationRank V ≤ 1 := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists (Residue V)
  let g : Gamma V := if h : (p : P) = 0 then 0 else finiteValue V (Units.mk0 _ h)
  have nat (n : ℕ) (hn : (n : P) ≠ 0) : ∃ z : ℤ, value V n = ↑(z • g) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases e : (n : Residue V) = 0
      · obtain ⟨m,rfl⟩ := (CharP.cast_eq_zero_iff (Residue V) p n).mp e
        rw [Nat.cast_mul] at hn ⊢
        obtain ⟨a,b⟩ := mul_ne_zero_iff.mp hn
        have pr := (CharP.char_is_prime_or_zero (Residue V) p).resolve_right
          (fun h => a (by rw [h,Nat.cast_zero]))
        obtain ⟨z,hz⟩ := ih m (lt_mul_of_one_lt_left
          (Nat.pos_of_ne_zero fun h => b (by rw [h,Nat.cast_zero])) pr.one_lt) b
        refine ⟨1+z,?_⟩
        rw [value_mul,hz,add_smul,one_smul,WithTop.coe_add]
        exact congrArg (· + (↑(z • g) : WithTop (Gamma V))) (by simp [value,a,g])
      · refine ⟨0,?_⟩
        rw [zero_smul,WithTop.coe_zero,← residue_ne_zero_iff]
        have eq : residue V n = IsLocalRing.residue V (n : V) := by
          unfold residue; rw [dite_eq_left (natCast_mem V n)]; congr 1
        rwa [eq,map_natCast]
  have int (n : ℤ) (hn : (n : P) ≠ 0) : ∃ z : ℤ, value V n = ↑(z • g) := by
    cases n with
    | ofNat n => simpa using nat n (by simpa using hn)
    | negSucc n =>
      rw [Int.cast_negSucc,value_neg]
      exact nat _ (by rw [Int.cast_negSucc,neg_ne_zero] at hn; exact hn)
  have gen (x : Gamma V) : ∃ z : ℤ, x = z • g := by
    obtain ⟨u,rfl⟩ := finiteValue_surjective V x
    obtain ⟨m,n,h⟩ := rat u
    have hn : (m : P) / n ≠ 0 := h.symm ▸ u.ne_zero
    obtain ⟨z,hz⟩ := int m (fun e => hn (by rw [e,zero_div]))
    obtain ⟨w,hw⟩ := int n (fun e => hn (by rw [e,div_zero]))
    refine ⟨z-w,WithTop.coe_eq_coe.mp ?_⟩
    rw [← value_unit,← h,value_div,hz,hw,sub_smul,sub_eq_add_neg,sub_eq_add_neg,
      WithTop.coe_add,WithTop.LinearOrderedAddCommGroup.coe_neg]
  by_contra! bad
  obtain ⟨D,lo,hi,co⟩ := middle bad
  obtain ⟨x,hx,ne⟩ := IsConcreteLE.exists_of_lt lo
  obtain ⟨z,rfl⟩ := gen x
  have hg := satInt D co g z (fun e => ne (by simp [e])) hx
  apply hi.not_ge
  intro y _
  obtain ⟨w,rfl⟩ := gen y
  exact D.zsmul_mem hg w

variable {K : Type u} [Field K] {F H L : Type v} [Field F] [Field H] [Field L]
  {A : ValuationSubring K} {B : ValuationSubring F} {C : ValuationSubring H}
  {D : ValuationSubring L}

lemma smallConstants [IsAlgClosed K] (A : ValuationSubring K) (s : Finset K) :
    ∃ k : Subfield K, IsAlgClosed k ∧ (↑s : Set K) ⊆ k ∧
      valuationRank (A.comap k.subtype) < ⊤ := by
  let P : Subfield K := ⊥
  let E := adjoin P (s : Set K)
  let V := A.comap P.subtype
  have r : valuationRank V ≤ 1 := by
    apply primeRank
    intro x
    have h : x.val ∈ Subfield.closure (∅ : Set K) := (show P ≤ Subfield.closure (∅ : Set K) from bot_le) x.property
    obtain ⟨y,hy,z,hz,e⟩ := Subfield.mem_closure_iff.mp h
    rw [Subring.closure_empty,Subring.mem_bot] at hy hz
    obtain ⟨m,rfl⟩ := hy
    obtain ⟨n,rfl⟩ := hz
    exact ⟨m,n,Subtype.ext (by simpa using e)⟩
  let W := A.comap (algebraMap E K)
  have i : IsValuedEmbedding V W (algebraMap P E) := extends_iff_comap.mpr (by unfold W; rw [ValuationSubring.comap_comap]; rfl)
  haveI : Algebra.EssFiniteType P E := essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite s.finite_toSet)
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 P E)
  have b := rankBound i n (le_trans le_self_add ((Gauss.inequality i).trans hn.le))
  let k := algebraicClosure E K
  let U := A.comap (algebraMap k K)
  have j : IsValuedEmbedding W U (algebraMap E k) := extends_iff_comap.mpr (by unfold U; rw [ValuationSubring.comap_comap]; rfl)
  refine ⟨k.toSubfield,show IsAlgClosed k from IsAlgClosure.isAlgClosed E,?_,?_⟩
  · exact fun x hx => k.algebraMap_mem ⟨x,subset_adjoin P _ hx⟩
  · change valuationRank U < ⊤
    rw [algebraicRank j]
    exact lt_of_le_of_lt (b.trans (add_le_add_left r _)) (by simp)

section Descent
variable [Algebra K F] {t : F}

lemma support (gen : K⟮t⟯ = ⊤) (x : F) :
    ∃ s : Finset K, ∀ k : Subfield K, (↑s : Set K) ⊆ k → x ∈ (↥k)⟮t⟯ := by
  classical
  have hx : x ∈ K⟮t⟯ := gen.symm ▸ mem_top
  induction hx using adjoin_induction with
  | mem y hy =>
    obtain rfl : y = t := hy
    exact ⟨∅,fun k _ => mem_adjoin_simple_self _ _⟩
  | algebraMap y =>
    exact ⟨{y},fun k h => IntermediateField.algebraMap_mem (↥k)⟮t⟯ ⟨y,h (by simp)⟩⟩
  | inv _ _ a =>
    obtain ⟨s,h⟩ := a
    exact ⟨s,fun k e => inv_mem (h k e)⟩
  | add _ _ _ _ a b =>
    obtain ⟨s,h⟩ := a
    obtain ⟨r,l⟩ := b
    exact ⟨s ∪ r,fun k e => add_mem (h k (Set.Subset.trans (by simp) e))
      (l k (Set.Subset.trans (by simp) e))⟩
  | mul _ _ _ _ a b =>
    obtain ⟨s,h⟩ := a
    obtain ⟨r,l⟩ := b
    exact ⟨s ∪ r,fun k e => mul_mem (h k (Set.Subset.trans (by simp) e))
      (l k (Set.Subset.trans (by simp) e))⟩

open Polynomial in
lemma descend [Algebra F L] [Algebra.IsAlgebraic F L] [IsAlgClosed K]
    (A : ValuationSubring K) (gen : K⟮t⟯ = ⊤) (S : Finset L) :
    ∃ k : Subfield K, IsAlgClosed k ∧ valuationRank (A.comap k.subtype) < ⊤ ∧
      ∀ x ∈ S, IsAlgebraic (↥k)⟮t⟯ x := by
  classical
  choose s hs using support gen
  let c (x : L) := (minpoly F x).support.biUnion fun n => s ((minpoly F x).coeff n)
  obtain ⟨k,hk,h,r⟩ := smallConstants A (S.biUnion c)
  refine ⟨k,hk,r,?_⟩
  intro x hx
  let E := (↥k)⟮t⟯
  have lift : minpoly F x ∈ lifts (algebraMap E F) := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro n
    by_cases hn : (minpoly F x).coeff n = 0
    · exact ⟨0,by rw [map_zero,hn]⟩
    refine ⟨⟨_,hs _ k ?_⟩,rfl⟩
    intro y hy
    exact h (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
      ⟨n,mem_support_iff.mpr hn,hy⟩⟩)
  obtain ⟨q,hq⟩ := (mem_lifts _).mp lift
  refine ⟨q,fun e => minpoly.ne_zero ((Algebra.IsAlgebraic.isAlgebraic (R := F) x).isIntegral) ?_,?_⟩
  · rw [← hq,e,Polynomial.map_zero]
  · rw [← aeval_map_algebraMap F,hq,minpoly.aeval]
end Descent

lemma oneDegree [Algebra K F] [IsAlgClosed K] (i : IsValuedEmbedding A B (algebraMap K F))
    {t : F} (gen : K⟮t⟯ = ⊤) (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    ValuedFunctionField i ∧ Algebra.trdeg K F = 1 ∧ NoTranscendenceDefect i := by
  classical
  letI := (residueMap i).toAlgebra
  have tr : Algebra.trdeg K F ≤ 1 := by
    haveI : Algebra.IsAlgebraic (Algebra.adjoin K ({t} : Set F)) F := by
      constructor
      intro x
      apply IntermediateField.isAlgebraic_adjoin_iff.mp
      rw [gen]
      exact Algebra.IsAlgebraic.isAlgebraic _
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk K ({t} : Set F)
  have lo : 1 ≤ rationalRank i + Algebra.trdeg (Residue A) (Residue B) := by
    apply Cardinal.one_le_iff_pos.mpr
    rcases ht with ⟨_,h⟩|h
    · have ne := h 1 Nat.one_pos
      rw [one_smul] at ne
      exact lt_of_lt_of_le (rrPos i ne) le_self_add
    · have pos : 0 < Algebra.trdeg (Residue A) (Residue B) := by
        refine pos_of_ne_zero fun e => h.2 ?_
        exact (trdeg_eq_zero_iff.mp e).isAlgebraic _
      exact lt_of_lt_of_le pos le_add_self
  exact ⟨⟨{t},by simpa using gen⟩,tr.antisymm (lo.trans (Gauss.inequality i)),
    (tr.trans lo).antisymm (Gauss.inequality i)⟩

lemma indexMono {E M : Type v} [Field E] [Field M] [Algebra E M] [Algebra H L]
    [FiniteDimensional E M] [FiniteDimensional H L]
    {U : ValuationSubring E} {V : ValuationSubring M}
    (a : IsValuedEmbedding U V (algebraMap E M))
    (b : IsValuedEmbedding C D (algebraMap H L))
    (f : Gamma U →+ Gamma C) (g : Gamma V →+ Gamma D) (ig : Function.Injective g)
    (comm : ∀ x, g (valueHom a x) = valueHom b (f x))
    (sat : ∀ y n, 0 < (n : ℕ) → n • y ∈ f.range → y ∈ f.range) :
    ramificationIndex a ≤ ramificationIndex b := by
  haveI := (fundamental_inequality b inferInstance).1
  have sub : (valueHom a).range ≤ (valueHom b).range.comap g := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,(comm x).symm⟩
  apply Nat.card_le_card_of_injective (QuotientAddGroup.map _ _ g sub)
  intro x y
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      intro eq
      change (↑(g x) : Gamma D ⧸ (valueHom b).range) = ↑(g y) at eq
      rw [QuotientAddGroup.eq,← map_neg,← map_add] at eq
      obtain ⟨z,hz⟩ := eq
      obtain ⟨n,hn,u,hu⟩ := value_torsion a (-x+y)
      obtain ⟨w,hw⟩ := sat z n hn ⟨u,(side_embeddings b).1 (by
        change valueHom b (f u) = valueHom b _
        rw [← comm,map_nsmul,hz,← map_nsmul,hu]; rfl)⟩
      exact QuotientAddGroup.eq.mpr ⟨w,ig (by rw [comm,hw,hz])⟩

lemma disjointDegree (k K E H M L : Type*) [Field k] [Field K] [Field E] [Field H]
    [Field M] [Field L] [IsAlgClosed k] [Algebra k K] [Algebra k E] [Algebra k H]
    [Algebra K H] [Algebra E H] [IsScalarTower k K H] [IsScalarTower k E H]
    [Algebra E M] [FiniteDimensional E M] [Algebra H L] [FiniteDimensional H L]
    [Algebra E L] [IsScalarTower E H L] (f : M →ₐ[E] L) (t : E)
    (ht : k⟮t⟯ = ⊤) (hl : K⟮algebraMap E H t⟯ = ⊤)
    (tr : Transcendental K (algebraMap E H t)) : finrank E M ≤ finrank H L := by
  let g := IsScalarTower.toAlgHom E H L
  have ld := constantDisjoint k K E H M t ht hl tr L f g
  have d : f.fieldRange.LinearDisjoint H := linearDisjoint_iff'.mp ld
  let b := (Module.finBasis E M).map (AlgEquiv.ofInjectiveField f).toLinearEquiv
  simpa using (d.linearIndependent_left b.linearIndependent).fintype_card_le_finrank

section Facts
variable [Algebra K F] (i : IsValuedEmbedding A B (algebraMap K F))

structure Facts (i : IsValuedEmbedding A B (algebraMap K F)) (t : F) : Prop where
  td : Algebra.trdeg K F = 1
  hens : IsHenselization.{v,v,v} (B.comap (algebraMap K⟮t⟯ F)) B

lemma facts [IsAlgClosed K] [Algebra F H] [Algebra K H] [IsScalarTower K F H]
    (j : IsValuedEmbedding A C (algebraMap K H))
    {t : F} (gen : K⟮t⟯ = ⊤) (td : Algebra.trdeg K F = 1)
    (h : IsHenselization.{v,v,v} B C) : Facts j (algebraMap F H t) := by
  have := h.1
  constructor
  · rw [← trdeg_add_eq K F, trdeg_eq_zero (R := F), add_zero,td]
  let f := IsScalarTower.toAlgHom K F H
  let E := K⟮f t⟯
  have eq : (⊤ : IntermediateField K F).map f = E := by
    rw [← gen,adjoin_map,Set.image_singleton]
  let a := (algebraMap F H).codRestrict E (fun x => eq ▸
    (show f x ∈ (⊤ : IntermediateField K F).map f from ⟨x,mem_top,rfl⟩))
  have sa : Function.Surjective a := by
    intro y
    obtain ⟨x,_,ex⟩ := show (y : H) ∈ (⊤ : IntermediateField K F).map f from eq.symm ▸ y.property
    exact ⟨x,Subtype.ext ex⟩
  have ha := pullEmbedding h.2.1 (Gauss.incl C E) a (fun _ => rfl)
  exact moveHenselization h a (RingHom.id H) sa (fun z => ⟨z,rfl⟩) ha (embedding_id _) (fun _ => rfl)

lemma exclusive [IsAlgClosed K] {t : F} (h : Facts i t) :
    letI := (residueMap i).toAlgebra
    0 < rationalRank i → 0 < Algebra.trdeg (Residue A) (Residue B) → False := by
  letI := (residueMap i).toAlgebra
  intro a b
  have bad := (add_le_add le_rfl (Cardinal.one_le_iff_pos.mpr b)).trans
    ((Gauss.inequality i).trans h.td.le)
  have z := (Cardinal.add_le_add_iff_of_lt_aleph0 Cardinal.one_lt_aleph0).mp
    (show rationalRank i + 1 ≤ 0 + 1 by rwa [zero_add])
  exact a.not_ge z

lemma resClosed [IsAlgClosed K] {t : F} (h : Facts i t) (ht : ValueTranscendental i t) :
    letI := (residueMap i).toAlgebra
    Algebra.IsAlgebraic (Residue A) (Residue B) := by
  letI := (residueMap i).toAlgebra
  haveI := residue_isAlgClosed A
  obtain ⟨_,q⟩ := ht
  have tn := q 1 Nat.one_pos
  rw [one_smul] at tn
  exact trdeg_eq_zero_iff.mp (show Algebra.trdeg (Residue A) (Residue B) = 0 from
    le_antisymm (le_of_not_gt (exclusive i h (rrPos i tn))) zero_le)

lemma valSurj [IsAlgClosed K] {t : F} (h : Facts i t) (ht : ResidueTranscendental i t) :
    Function.Surjective (valueHom i) := by
  letI := (residueMap i).toAlgebra
  intro g
  by_contra e
  exact exclusive i h (rrPos i (g := g) e) (pos_of_ne_zero fun z =>
    ht.2 ((trdeg_eq_zero_iff.mp z).isAlgebraic _))

lemma resGen {t : F} (h : Facts i t) (ht : ResidueTranscendental i t) :
    letI := (residueMap i).toAlgebra
    (Residue A)⟮residue B t⟯ = ⊤ := by
  letI := (residueMap i).toAlgebra
  apply top_unique
  intro x _
  change x ∈ ((Residue A)⟮residue B t⟯ : Set (Residue B))
  rw [← RankOneDegree.rationalResidue i ht]
  obtain ⟨y,rfl⟩ := (hensImmediate h.hens).2 x
  obtain ⟨z,rfl⟩ := residue_surj _ y
  exact ⟨z,z.property,(residueMap_residue h.hens.2.1 z).symm⟩

end Facts

section Square
variable {k : Type u} [Field k] [IsAlgClosed k] [IsAlgClosed K]
  [Algebra k K] [Algebra k F] [Algebra K H] [Algebra F H] [Algebra k H]
  [IsScalarTower k K H] [IsScalarTower k F H] {U : ValuationSubring k}
  (r : IsValuedEmbedding U A (algebraMap k K))
  (i : IsValuedEmbedding U B (algebraMap k F))
  (j : IsValuedEmbedding A C (algebraMap K H))
  (l : IsValuedEmbedding B C (algebraMap F H))
  (w : IsValuedEmbedding U C (algebraMap k H))
include r j w in
omit [IsAlgClosed k] [IsAlgClosed K] in
lemma constantSides :
    valueMap w = valueMap j ∘ valueMap r ∧
    residueMap w = (residueMap j).comp (residueMap r) := by
  generalize he : algebraMap k H = f at w ⊢
  rw [IsScalarTower.algebraMap_eq k K H] at he
  subst f
  exact side_comp r j w


include r i j l w in
lemma saturatedSquare {s : F} (small : Facts i s) (big : Facts j (algebraMap F H s))
    (ht : ValueTranscendental i s ∧ ValueTranscendental j (algebraMap F H s) ∨
      ResidueTranscendental i s ∧ ResidueTranscendental j (algebraMap F H s))
    (y : Gamma C) (n : ℕ) (hn : 0 < n) (hy : n • y ∈ (valueHom l).range) :
    y ∈ (valueHom l).range := by
  have com (a : Gamma U) : valueHom l (valueHom i a) = valueHom j (valueHom r a) :=
    (congrFun (sidesTower i l w).1 a).symm.trans (congrFun (constantSides r j w).1 a)
  obtain ⟨x,hx⟩ := hy
  rcases ht with ⟨⟨hs,vt⟩,⟨hs',vt'⟩⟩|⟨rt,_⟩
  · have tn := vt 1 Nat.one_pos
    rw [one_smul] at tn
    ·
      have tn' := vt' 1 Nat.one_pos
      rw [one_smul] at tn'
      let z := finiteValue B (Units.mk0 s hs)
      let Z := finiteValue C (Units.mk0 _ hs')
      have ez : valueHom l z = Z := (valueMap_finiteValue l _).trans (congrArg _ (Units.ext rfl))
      obtain ⟨a,m,eq⟩ := valueRep j tn' big.hens y
      obtain ⟨b,d,e⟩ := valueRep i tn small.hens (x - n • (m • z))
      have key : valueHom j (valueHom r b) + d • Z = n • valueHom j a := by
        rw [← com,← ez,← map_zsmul,← map_add,← e,map_sub,hx,map_nsmul,map_zsmul,ez,eq,
          nsmul_add,add_sub_cancel_right]
      have dz : d = 0 := by
        by_contra ne
        have mem : d • Z ∈ (valueHom j).range := by
          rw [← add_sub_cancel_left (valueHom j (valueHom r b)) (d • Z),key]
          exact (valueHom j).range.sub_mem ((valueHom j).range.nsmul_mem ⟨a,rfl⟩ _) ⟨_,rfl⟩
        apply vt' d.natAbs (Int.natAbs_pos.mpr ne)
        change d.natAbs • Z ∈ _
        rw [← Nat.cast_smul_eq_nsmul ℤ,Int.natCast_natAbs]
        rcases abs_choice d with h|h
        · rwa [h]
        · rw [h,neg_smul]; exact (valueHom j).range.neg_mem mem
      obtain ⟨b',hb⟩ := value_divisible U b n hn
      rw [dz,zero_smul,add_zero,← hb,map_nsmul,map_nsmul] at key
      exact ⟨valueHom i b' + m • z,by rw [map_add,com,map_zsmul,ez,
        nsmul_right_injective hn.ne' key,← eq]⟩
  · obtain ⟨a,rfl⟩ := valSurj i small rt x
    obtain ⟨b,rfl⟩ := value_divisible U a n hn
    rw [map_nsmul,map_nsmul] at hx
    exact ⟨_,nsmul_right_injective hn.ne' hx⟩

include r i j l w in
lemma compare {s : F} (small : Facts i s) (big : Facts j (algebraMap F H s))
    (ht : ValueTranscendental i s ∧ ValueTranscendental j (algebraMap F H s) ∨
      ResidueTranscendental i s ∧ ResidueTranscendental j (algebraMap F H s))
    [Algebra H L] [Algebra F L] [IsScalarTower F H L] [FiniteDimensional H L]
    (b : IsValuedEmbedding C D (algebraMap H L)) (M : IntermediateField F L)
    [FiniteDimensional F M] (deg : finrank H L ≤ finrank F M) (df : Defectless B) :
    DegreeEquality b := by
  let V := D.comap (algebraMap M L)
  have m := Gauss.incl D M
  have d : IsValuedEmbedding B D (algebraMap F L) := by
    rw [IsScalarTower.algebraMap_eq F H L]
    exact embedding_comp l b
  have a : IsValuedEmbedding B V (algebraMap F M) := pullEmbedding d m _ (fun _ => rfl)
  have comm := sidesTower a m d
  have comm' := sidesTower l b d
  have e := indexMono a b (valueHom l) (valueHom m) (side_embeddings m).1
    (fun x => (congrFun comm.1 x).symm.trans (congrFun comm'.1 x))
    (saturatedSquare r i j l w small big ht)
  refine le_antisymm (deg.trans ((df M V a inferInstance).le.trans (Nat.mul_le_mul e ?_)))
    (fundamental_inequality b inferInstance).2.2
  letI := (residueMap a).toAlgebra
  letI := (residueMap b).toAlgebra
  haveI : FiniteDimensional (Residue B) (Residue V) := (fundamental_inequality a inferInstance).2.1
  haveI : FiniteDimensional (Residue C) (Residue D) := (fundamental_inequality b inferInstance).2.1
  letI := (residueMap i).toAlgebra
  haveI := residue_isAlgClosed U
  rcases ht with ⟨v,_⟩|⟨t,u⟩
  · haveI : Algebra.IsAlgebraic (Residue U) (Residue B) := resClosed i small v
    letI := ((residueMap a).comp (residueMap i)).toAlgebra
    haveI : IsScalarTower (Residue U) (Residue B) (Residue V) := IsScalarTower.of_algebraMap_eq' rfl
    haveI := Algebra.IsAlgebraic.trans (Residue U) (Residue B) (Residue V)
    have sur : Function.Surjective (algebraMap (Residue B) (Residue V)) :=
      fun x => by
        obtain ⟨y,hy⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral
          (k := Residue U) (K := Residue V)).2 x
        exact ⟨residueMap i y,hy⟩
    exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr
      ⟨(residueMap a).injective,sur⟩).le.trans finrank_pos
  · letI := (residueMap j).toAlgebra
    letI := (residueMap l).toAlgebra
    letI := (residueMap r).toAlgebra
    letI := (residueMap w).toAlgebra
    letI := (residueMap d).toAlgebra
    haveI : IsScalarTower (Residue U) (Residue A) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' (constantSides r j w).2
    haveI : IsScalarTower (Residue U) (Residue B) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' (sidesTower i l w).2
    haveI : IsScalarTower (Residue B) (Residue C) (Residue D) :=
      IsScalarTower.of_algebraMap_eq' comm'.2
    let f : Residue V →ₐ[Residue B] Residue D :=
      ⟨residueMap m,fun x => (DFunLike.congr_fun comm.2 x).symm⟩
    apply disjointDegree (Residue U) (Residue A) (Residue B) (Residue C) (Residue V)
      (Residue D) f (residue B s) (resGen i small t)
    · rw [show algebraMap (Residue B) (Residue C) _ = _ from residueMap_residue l s]
      exact resGen j big u
    · rw [show algebraMap (Residue B) (Residue C) _ = _ from residueMap_residue l s]
      exact u.2
end Square

lemma shrink {k : Type u} [Field k] [Algebra k K] [Algebra k F] [Algebra K H]
    [Algebra F H] [Algebra k H] [IsScalarTower k K H] [IsScalarTower k F H]
    {U : ValuationSubring k} (r : IsValuedEmbedding U A (algebraMap k K))
    (i : IsValuedEmbedding U B (algebraMap k F))
    (j : IsValuedEmbedding A C (algebraMap K H))
    (l : IsValuedEmbedding B C (algebraMap F H))
    (w : IsValuedEmbedding U C (algebraMap k H)) {s : F}
    (ht : ValueTranscendental j (algebraMap F H s) ∨
      ResidueTranscendental j (algebraMap F H s)) :
    ValueTranscendental i s ∧ ValueTranscendental j (algebraMap F H s) ∨
      ResidueTranscendental i s ∧ ResidueTranscendental j (algebraMap F H s) := by
  obtain ⟨v,d⟩ := RankOneDegree.parameterDown l i w (s := s)
  rcases ht with h|h
  · refine .inl ⟨v ?_,h⟩
    obtain ⟨ne,t⟩ := h
    refine ⟨ne,?_⟩
    rintro n hn ⟨a,ha⟩
    exact t n hn ⟨_,(congrFun (constantSides r j w).1 a).symm.trans ha⟩
  · letI := (residueMap r).toAlgebra
    letI := (residueMap j).toAlgebra
    letI := (residueMap w).toAlgebra
    haveI : IsScalarTower (Residue U) (Residue A) (Residue C) :=
      IsScalarTower.of_algebraMap_eq' (constantSides r j w).2
    exact .inr ⟨d ⟨h.1,h.2.restrictScalars (algebraMap (Residue U) (Residue A)).injective⟩,h⟩

lemma genSelf [Algebra K F] (t : F) :
    K⟮(⟨t,mem_adjoin_simple_self K t⟩ : K⟮t⟯)⟯ = ⊤ := by
  apply IntermediateField.map_injective K⟮t⟯.val
  rw [adjoin_map,Set.image_singleton]
  change K⟮t⟯ = _
  ext x
  exact ⟨fun hx => ⟨⟨x,hx⟩,mem_top,rfl⟩,fun ⟨y,_,e⟩ => e ▸ y.property⟩

lemma descendDegree [Algebra F H] [Algebra F L] [Algebra H L] [IsScalarTower F H L]
    [FiniteDimensional H L] (b : Basis (Fin (finrank H L)) H L)
    (alg : ∀ x ∈ Set.range b, IsAlgebraic F x) :
    ∃ M : IntermediateField F L, FiniteDimensional F M ∧ finrank H L ≤ finrank F M := by
  let M := adjoin F (Set.range b)
  haveI : FiniteDimensional F M := finiteDimensional_adjoin fun x hx => (alg x hx).isIntegral
  refine ⟨M,inferInstance,?_⟩
  let y : Fin (finrank H L) → M := fun i => ⟨b i,subset_adjoin F _ (Set.mem_range_self i)⟩
  have ind : LinearIndependent F y :=
    LinearIndependent.of_comp M.val.toLinearMap (b.linearIndependent.restrict_scalars' F)
  simpa using ind.fintype_card_le_finrank

lemma liftCoord [Algebra K F] [Algebra F H] [Algebra K H] [IsScalarTower K F H]
    (i : IsValuedEmbedding A B (algebraMap K F))
    (a : IsValuedEmbedding B C (algebraMap F H))
    (j : IsValuedEmbedding A C (algebraMap K H))
    {t : F} (ht : ValueTranscendental i t ∨ ResidueTranscendental i t) :
    ValueTranscendental j (algebraMap F H t) ∨ ResidueTranscendental j (algebraMap F H t) := by
  rcases ht with h|h
  · exact .inl (transUp i a j h)
  letI := (residueMap i).toAlgebra
  letI := (residueMap a).toAlgebra
  letI := (residueMap j).toAlgebra
  haveI : IsScalarTower (Residue A) (Residue B) (Residue C) :=
    IsScalarTower.of_algebraMap_eq' (sidesTower i a j).2
  let f := IsScalarTower.toAlgHom (Residue A) (Residue B) (Residue C)
  right
  have tr : Transcendental (Residue A) (residue C (algebraMap F H t)) := by
    rw [← residueMap_residue a]
    exact fun e => h.2 ((isAlgebraic_algHom_iff f f.injective).mp e)
  exact ⟨(residue_ne_zero_iff _ _).mp tr.ne_zero,tr⟩

/-- Work inside the large henselian field. The small henselization is chosen there
so that the two residue extensions map to the very same field. -/
lemma stage {k : Type u} [Field k] [IsAlgClosed k] [IsAlgClosed K]
    [Algebra k K] [Algebra k F] [Algebra K H] [Algebra F H] [Algebra k H]
    [IsScalarTower k K H] [IsScalarTower k F H] {U : ValuationSubring k}
    (r : IsValuedEmbedding U A (algebraMap k K))
    (j : IsValuedEmbedding A C (algebraMap K H))
    (w : IsValuedEmbedding U C (algebraMap k H))
    (rank : valuationRank U < ⊤) (hc : Henselian C)
    (s : F) (gen : k⟮s⟯ = ⊤) (big : Facts j (algebraMap F H s))
    (ht : ValueTranscendental j (algebraMap F H s) ∨
      ResidueTranscendental j (algebraMap F H s))
    [Algebra H L] [Algebra F L] [IsScalarTower F H L] [FiniteDimensional H L]
    (b : IsValuedEmbedding C D (algebraMap H L))
    (basis : Basis (Fin (finrank H L)) H L)
    (alg : ∀ x ∈ Set.range basis, IsAlgebraic F x) : DegreeEquality b := by
  let V := C.comap (algebraMap F H)
  have v : IsValuedEmbedding V C (algebraMap F H) := extends_iff_comap.mpr rfl
  have a : IsValuedEmbedding U V (algebraMap k F) := by
    intro x y
    rw [v,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply]
    exact w x y
  have hs := (shrink r a j v w ht).imp And.left And.left
  obtain ⟨fg,td,nd⟩ := oneDegree a gen hs
  obtain ⟨G,hg⟩ := RankOneDegree.hensInside (E := F) hc
  have df := finiteRankDegree a rank fg td nd hg
  letI := ((algebraMap F G).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F G := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k G H :=
    IsScalarTower.of_algebraMap_eq (fun x => IsScalarTower.algebraMap_apply k F H x)
  let W := C.comap (algebraMap G H)
  have i : IsValuedEmbedding U W (algebraMap k G) := embedding_comp a hg.2.1
  have l : IsValuedEmbedding W C (algebraMap G H) := Gauss.incl C G
  have small := facts i gen td hg
  haveI : IsScalarTower G H L := IsScalarTower.of_algebraMap_eq' (R := G) (S := H) (A := L) rfl
  haveI : IsScalarTower F G L :=
    IsScalarTower.of_algebraMap_eq (R := F) (S := G) (A := L) (fun x => IsScalarTower.algebraMap_apply F H L x)
  obtain ⟨M,fin,deg⟩ := descendDegree (F := G) basis (fun x hx => (alg x hx).tower_top G)
  exact compare r i j l w small big
    (shrink r i j l w (s := algebraMap F G s) ht) b M deg df

end ClosedDegree
open ClosedDegree

theorem closedDegree : Laws.closedDegree.{u,v} := by
  classical
  intro K _ _ F H _ _ _ _ A B C i t gen ht h L _ _ D b fin
  letI := ((algebraMap F H).comp (algebraMap K F)).toAlgebra
  haveI : IsScalarTower K F H := IsScalarTower.of_algebraMap_eq' rfl
  have j : IsValuedEmbedding A C (algebraMap K H) := embedding_comp i h.2.1
  have big := facts j gen (oneDegree i gen ht).2.1 h
  have up := liftCoord i h.2.1 j ht
  letI := ((algebraMap H L).comp (algebraMap F H)).toAlgebra
  haveI : IsScalarTower F H L := IsScalarTower.of_algebraMap_eq' rfl
  haveI := h.1
  haveI := Algebra.IsAlgebraic.trans F H L
  let basis := Module.finBasis H L
  obtain ⟨k,hk,rank,alg⟩ := descend A gen (Finset.univ.image basis)
  let E := (↥k)⟮t⟯
  let s : E := ⟨t,mem_adjoin_simple_self k t⟩
  let U := A.comap k.subtype
  have r : IsValuedEmbedding U A (algebraMap k K) := extends_iff_comap.mpr rfl
  have w : IsValuedEmbedding U C (algebraMap k H) := embedding_comp r j
  haveI : IsScalarTower k E H := IsScalarTower.of_algebraMap_eq' (R := k) (S := E) (A := H) rfl
  haveI : IsScalarTower E H L := IsScalarTower.of_algebraMap_eq' (R := E) (S := H) (A := L) rfl
  apply stage r j w rank h.2.2.1 s (genSelf t) big up b basis
  rintro _ ⟨x,rfl⟩
  exact alg _ (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩)

end JointFoundations.FND03.Valued
