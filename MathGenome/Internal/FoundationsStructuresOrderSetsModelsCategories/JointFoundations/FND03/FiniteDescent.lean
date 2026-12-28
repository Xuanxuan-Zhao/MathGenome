import Mathlib.FieldTheory.Galois.GaloisClosure
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.FiniteDescent
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.ImmediateClosed
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.TamePerfect

noncomputable section
namespace JointFoundations.FND03.Valued
open IntermediateField RankOne Module Topology
open private dense_hensel immSub val_lt from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Slope
open private transport_lt transport_eq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.MaximalImmediate
open private immediateComposite from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower
universe u
set_option maxHeartbeats 1200000
open MonoidWithZeroHom
open private eq_of_better from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Taylor
namespace Descent
variable {K H M : Type u} [Field K] [Field H] [Field M]
    [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}

/- Density passes from H to its rank-one henselization by two successive approximations. -/
lemma denseBase (hr : IsRankOne (Gamma B)) (hh : IsHenselization.{u,u,u} B V)
    (hc : ∀ b : H, ¬ OutsideCompletion B K b) (x t : M) (ht : t ≠ 0) :
    ∃ a : K, value V t < value V (x - algebraMap K M a) := by
  obtain ⟨b,hb⟩ := dense_hensel hr hh x t ht
  obtain ⟨s,hs⟩ := dense_hensel hr hh t t ht
  have e := eq_of_better hs
  have sn : s ≠ 0 := by
    intro es
    rw [es,map_zero,sub_zero] at hs
    exact hs.false
  have hn := hc b
  unfold OutsideCompletion at hn
  push Not at hn
  obtain ⟨a,ha⟩ := hn s sn
  have h' := (transport_lt hh.2.1 _ _).mpr ha
  rw [map_sub,e,← IsScalarTower.algebraMap_apply] at h'
  refine ⟨a,?_⟩
  rw [← sub_add_sub_cancel x (algebraMap H M b) (algebraMap K M a)]
  exact (lt_min hb h').trans_le (value_add_ge V _ _)

lemma denseRange (V : ValuationSubring M) (N : IntermediateField K M)
    (hd : ∀ x t : M, t ≠ 0 → ∃ a : K, value V t < value V (x - algebraMap K M a)) :
    letI : _root_.Valued M V.ValueGroup := Valued.mk' V.valuation
    DenseRange (algebraMap N M) := by
  let : _root_.Valued M V.ValueGroup := Valued.mk' V.valuation
  intro x
  apply mem_closure_iff_nhds.mpr
  intro s hs
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hs
  obtain ⟨t,ht⟩ := ValueGroup₀.restrict₀_surjective V.valuation.toMonoidWithZeroHom γ.val
  change V.valuation.restrict t = γ.val at ht
  have hn : t ≠ 0 := by
    intro e
    rw [e,map_zero] at ht
    exact γ.ne_zero ht.symm
  obtain ⟨a,ha⟩ := hd x t hn
  refine ⟨algebraMap K M a,hγ ?_,⟨algebraMap K N a,rfl⟩⟩
  change V.valuation.restrict (algebraMap K M a - x) < γ.val
  rw [← ht,V.valuation.restrict_lt_iff,← neg_sub,Valuation.map_neg]
  exact val_lt.mp ha

lemma contains (V : ValuationSubring M) (N : IntermediateField K M)
    (hd : ∀ x t : M, t ≠ 0 → ∃ a : K, value V t < value V (x - algebraMap K M a))
    (hn : Henselian (V.comap (algebraMap N M))) (t : H) (ht : algebraMap H M t ∈ N)
    (sep : Algebra.IsSeparable K⟮t⟯ H) (b : H) : algebraMap H M b ∈ N := by
  let : _root_.Valued M V.ValueGroup := Valued.mk' V.valuation
  have j : IsValuedEmbedding (V.comap (algebraMap N M)) V (algebraMap N M) :=
    extends_iff_comap.mpr rfl
  have j' : IsValuedEmbedding (V.comap (algebraMap N M))
      V.valuation.valuationSubring (algebraMap N M) := by
    rw [ValuationSubring.valuationSubring_valuation]
    exact j
  let f := IsScalarTower.toAlgHom K H M
  have sub : K⟮t⟯ ≤ N.comap f := adjoin_simple_le_iff.mpr ht
  let g : K⟮t⟯ →+* N := (f.toRingHom.comp K⟮t⟯.val.toRingHom).codRestrict N
    (fun a => sub a.property)
  let := g.toAlgebra
  have : IsScalarTower K⟮t⟯ N M := IsScalarTower.of_algebraMap_eq (R := K⟮t⟯) (S := N) (A := M) fun _ => rfl
  let e := IsScalarTower.toAlgHom K⟮t⟯ H M
  have hs : IsSeparable N (algebraMap H M b) :=
    ((Algebra.IsSeparable.isSeparable K⟮t⟯ b).map e e.injective).tower_top N
  obtain ⟨a,ha⟩ := RankOne.separable_mem_range _ hn j' (denseRange V N hd) _ hs
  rw [← ha]
  exact a.property
end Descent

theorem completionGenerator : Laws.completionGenerator.{u} := by
  intro K H M _ _ _ _ _ _ _ A B V h ht hr hi fg tr hh hc
  have := tame_perfect ht
  have := fg_top_iff.mp (show (⊤ : IntermediateField K H).FG from fg)
  obtain ⟨s,hs,fd,sep⟩ := separatingBasis K H
  have card : s.card = 1 := by simpa using congrArg Cardinal.toNat (hs.cardinalMk_eq_trdeg.trans tr)
  obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp card
  rw [Finset.coe_singleton] at fd sep
  have ts : Transcendental K t := hs.1.transcendental ⟨t,by simp⟩
  refine ⟨t,ts,fd,sep,IK.generated_of_minimal hh.2.2.1 _ ?_⟩
  intro N hn hm
  exact ClosedCase.minimal hh N hn
    (Descent.contains V N (Descent.denseBase (immediate_rank h hi hr) hh hc) hn t hm sep)

namespace Descent
open private strict_sum from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Fundamental
variable {K M L N : Type u} [Field K] [Field M] [Field L] [Field N]
  [Algebra K M] [Algebra K L] [Algebra M N] [Algebra L N] [Algebra K N]
  [IsScalarTower K M N] [IsScalarTower K L N]
  {A : ValuationSubring K} {V : ValuationSubring M} {D : ValuationSubring L}
  {W : ValuationSubring N}

/- Defectlessness makes the independent products of value and residue representatives a full basis. -/
lemma basis [FiniteDimensional K L] (h : IsValuedEmbedding A D (algebraMap K L))
    (ht : Tame A) :
    ∃ (I : Type u) (_ : Fintype I) (e : I → L), Fintype.card I = finrank K L ∧
      (∀ i, e i ≠ 0) ∧ ∀ (c : I → K) (i : I),
        value D (∑ j, algebraMap K L (c j) * e j) ≤ value D (algebraMap K L (c i) * e i) := by
  classical
  obtain ⟨fi,fd,_⟩ := fundamental_inequality h inferInstance
  let := (residueMap h).toAlgebra
  let Q := Gamma D ⧸ (valueHom h).range
  let J := Module.Free.ChooseBasisIndex (Residue A) (Residue D)
  let b : Module.Basis J (Residue A) (Residue D) := Module.Free.chooseBasis _ _
  let : Finite Q := inferInstanceAs (Finite (Gamma D ⧸ (valueHom h).range))
  let := Fintype.ofFinite Q
  let := Fintype.ofFinite J
  have hs : Function.Surjective (fun x : Lˣ => (↑(finiteValue D x) : Q)) :=
    (QuotientAddGroup.mk'_surjective _).comp (finiteValue_surjective D)
  choose x hx using hs
  choose y hy using (fun j : J => IsLocalRing.residue_surjective (b j))
  have ix : Function.Injective (fun a => (↑(finiteValue D (x a)) : Q)) := by
    intro a b e
    exact (hx a).symm.trans (e.trans (hx b))
  have iy : LinearIndependent (Residue A) (fun j => IsLocalRing.residue D (y j)) := by
    simp_rw [hy]
    exact b.linearIndependent
  refine ⟨Q × J, inferInstance, fun p => (x p.1 : L) * (y p.2 : L), ?_,
    (product_linearIndependent h x y ix iy).ne_zero, ?_⟩
  · have ed : DegreeEquality h := ((ht.2 L D h inferInstance).2.2.1 inferInstance).2.2
    change finrank K L = Nat.card Q * finrank (Residue A) (Residue D) at ed
    rw [ed,Nat.card_eq_fintype_card,Module.finrank_eq_card_basis b,Fintype.card_prod]
  · intro c i
    rw [Fintype.sum_prod_type]
    rcases product_values h x y ix iy (fun a b => c (a,b)) with hv|he
    · exact hv.2 (Set.mem_range_self i)
    · exact (he.false i).elim

lemma bound [FiniteDimensional K L] [PerfectField K]
    (gen : IntermediateField.adjoin M (Set.range (algebraMap L N)) = ⊤) :
    FiniteDimensional M N ∧ finrank M N ≤ finrank K L := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element K L
  let f := IsScalarTower.toAlgHom K L N
  have hi := (Algebra.IsIntegral.isIntegral (R := K) a).map f
  have top : M⟮f a⟯ = ⊤ := by
    have sub : K⟮a⟯ ≤ (M⟮f a⟯.restrictScalars K).comap f :=
      adjoin_simple_le_iff.mpr (mem_adjoin_simple_self M (f a))
    rw [ha] at sub
    apply top_unique
    rw [← gen,adjoin_le_iff]
    rintro _ ⟨x,rfl⟩
    exact sub (mem_top : x ∈ (⊤ : IntermediateField K L))
  have := adjoin.finiteDimensional (hi.tower_top (A := M))
  refine ⟨((IntermediateField.equivOfEq top).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional,?_⟩
  rw [← IntermediateField.finrank_top',← top,adjoin.finrank hi.tower_top,
    ← IntermediateField.finrank_top' (F := K) (E := L),← ha,
    adjoin.finrank (Algebra.IsIntegral.isIntegral a),← minpoly.algHom_eq f f.injective]
  simpa using Polynomial.natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower K M (f a))
    (Polynomial.map_ne_zero (minpoly.ne_zero hi))

open LinearOrderedAddCommGroupWithTop
variable {I : Type u} [Fintype I]

/- Approximate every nonzero coefficient by a base coefficient of the same value.
The sum of the errors has strictly higher value than the resulting sum over L. -/
lemma improve {h : IsValuedEmbedding A V (algebraMap K M)} (hi : Immediate h)
    (j : IsValuedEmbedding V W (algebraMap M N))
    (k : IsValuedEmbedding D W (algebraMap L N))
    (e : I → L) (en : ∀ i, e i ≠ 0)
    (ev : ∀ (c : I → K) (i : I),
      value D (∑ r, algebraMap K L (c r) * e r) ≤ value D (algebraMap K L (c i) * e i))
    (c : I → M) (cn : ∃ i, c i ≠ 0) :
    let z := ∑ i, algebraMap M N (c i) * algebraMap L N (e i)
    (∃ a : L, value W z < value W (z - algebraMap L N a)) ∧
    ∀ i, value W z ≤ value W (algebraMap M N (c i) * algebraMap L N (e i)) := by
  classical
  intro z
  have approx (i : I) : ∃ a : K, (c i = 0 → a = 0) ∧
      (c i ≠ 0 → value V (c i) < value V (c i - algebraMap K M a)) := by
    by_cases hc : c i = 0
    · exact ⟨0,fun _ => rfl,fun e => (e hc).elim⟩
    obtain ⟨a,ha⟩ := immediate_improve h hi _ hc
    exact ⟨a,fun he => (hc he).elim,fun _ => ha⟩
  choose a ha using approx
  let y := ∑ i, algebraMap K L (a i) * e i
  let w := algebraMap L N y
  let v := fun i => algebraMap M N (c i) * algebraMap L N (e i)
  let u := fun i => algebraMap M N (algebraMap K M (a i)) * algebraMap L N (e i)
  have hu (i : I) : value W w ≤ value W (u i) := by
    have he := (show value W w ≤ value W (algebraMap L N (algebraMap K L (a i) * e i)) from
      by rw [← not_lt,transport_lt k,not_lt]; exact ev a i)
    simpa only [u,map_mul,← IsScalarTower.algebraMap_apply] using he
  have near (i : I) (hc : c i ≠ 0) : value W (v i) < value W (v i - u i) := by
    unfold v u
    rw [← sub_mul,← map_sub,value_mul,value_mul,
      add_lt_add_iff_left_of_ne_top (mt (value_eq_top_iff W _).mp
        ((map_ne_zero_iff _ (algebraMap L N).injective).mpr (en i))),transport_lt j]
    exact (ha i).2 hc
  have hv (i : I) : value W w ≤ value W (v i) := by
    by_cases hc : c i = 0
    · simp [v,hc]
    exact (hu i).trans_eq (eq_of_better (near i hc))
  have fw : value W w < ⊤ := by
    obtain ⟨i,hi⟩ := cn
    exact (hv i).trans_lt ((near i hi).trans_le le_top)
  have better : value W w < value W (w-z) := by
    rw [← neg_sub,value_neg]
    have ew : w = ∑ i, u i := by
      simp only [w,y,u,map_sum,map_mul,← IsScalarTower.algebraMap_apply]
    rw [show z - w = z - ∑ i, u i by rw [ew],show z = ∑ i, v i from rfl,← Finset.sum_sub_distrib]
    refine strict_sum W (fun i => v i - u i) _ fw Finset.univ ?_
    intro i _
    by_cases hc : c i = 0
    · simpa [u,v,hc,(ha i).1 hc] using fw
    exact (hv i).trans_lt (near i hc)
  have eq := eq_of_better better
  refine ⟨⟨y,?_⟩,fun i => eq.trans_le (hv i)⟩
  rw [eq,← neg_sub,value_neg]
  exact better

lemma expand {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (e : I → E) (li : LinearIndependent F e) (card : Fintype.card I = finrank F E)
    (x : E) : ∃ c : I → F, ∑ i, algebraMap F E (c i) * e i = x := by
  let b := basisOfLinearIndependentOfCardEqFinrank' e li card
  refine ⟨fun i => b.repr x i,?_⟩
  simpa only [Algebra.smul_def,b,coe_basisOfLinearIndependentOfCardEqFinrank'] using b.sum_repr x

omit [Algebra L N] in
lemma ofImprove {f : L →+* N} (k : IsValuedEmbedding D W f)
    (hp : ∀ x : N, x ≠ 0 → ∃ a : L, value W x < value W (x - f a)) : Immediate k := by
  apply immediate_of_ratio k
  intro x hx
  obtain ⟨a,ha⟩ := hp x hx
  have hn : f a ≠ 0 := by
    intro e
    rw [e,sub_zero] at ha
    exact ha.false
  refine ⟨a,fun e => hn (by rw [e,map_zero]),?_⟩
  rw [div_sub_one hn,value_div,eq_of_better ha,LinearOrderedAddCommGroupWithTop.sub_pos]
  exact Or.inl ha
end Descent

open Descent LinearOrderedAddCommGroupWithTop

/- Immediate base change preserves the degree of a finite tame extension.
For the distance bound we multiply by a fixed basis vector before extracting its coefficient. -/
theorem finiteConstants : Laws.finiteConstants.{u} := by
  classical
  intro K M L N _ _ _ _ _ _ _ _ _ _ _ A V D W h j k ht hi fd gen
  have := tame_perfect ht
  have d : IsValuedEmbedding A D (algebraMap K L) := by
    intro a b
    rw [k,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K M N,IsScalarTower.algebraMap_apply K M N,← j,← h]
  obtain ⟨I,fi,e,card,en,ev⟩ := Descent.basis d ht
  obtain ⟨fn,le⟩ := bound (K := K) gen
  let v := fun i => algebraMap L N (e i)
  have li : LinearIndependent M v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra cn
    obtain ⟨a,ha⟩ := (improve hi j k e en ev c ⟨i,cn⟩).1
    simp only [Algebra.smul_def,v] at hc
    rw [hc,value_zero] at ha
    exact (not_top_lt ha)
  have deg := le.antisymm (card ▸ li.fintype_card_le_finrank : finrank K L ≤ finrank M N)
  refine ⟨fn,deg,ofImprove k ?_,?_⟩
  · intro x hx
    obtain ⟨c,rfl⟩ := expand v li (card.trans deg.symm) x
    apply (improve hi j k e en ev c ?_).1
    by_contra! hc
    simp [hc] at hx
  · rintro b ⟨t,tn,hb⟩
    refine ⟨algebraMap M N t,by simp [tn],?_⟩
    intro a
    have el : LinearIndependent K e := by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      simp only [Algebra.smul_def] at hc
      have hv := ev c i
      rw [hc,value_zero,top_le_iff,value_eq_top_iff] at hv
      exact (map_eq_zero_iff _ (algebraMap K L).injective).mp
        ((mul_eq_zero.mp hv).resolve_right (en i))
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (card.symm ▸ (finrank_pos : 0 < finrank K L) : 0 < Fintype.card I)
    obtain ⟨c,hc⟩ := expand e el card (a * e i)
    let m := fun r => (if i = r then b else 0) - algebraMap K M (c r)
    have hmi : m i ≠ 0 := by
      simp only [m,ite_true]
      intro he
      have hh := hb (c i)
      rw [he,value_zero,top_le_iff,value_eq_top_iff] at hh
      exact tn hh
    have hv := (improve hi j k e en ev m ⟨i,hmi⟩).2 i
    have eq : (∑ r, algebraMap M N (m r) * v r) =
        (algebraMap M N b - algebraMap L N a) * v i := by
      simp only [m,v,map_sub,sub_mul,Finset.sum_sub_distrib,apply_ite (algebraMap M N),map_zero,ite_mul,
        zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
      have he := congrArg (algebraMap L N) hc
      simp only [map_sum,map_mul,← IsScalarTower.algebraMap_apply] at he ⊢
      rw [he]
    change value W (∑ r, algebraMap M N (m r) * v r) ≤ value W (algebraMap M N (m i) * v i) at hv
    rw [eq,value_mul,value_mul,add_le_add_iff_left_of_ne_top
      (mt (value_eq_top_iff W _).mp (by simp [v,en]))] at hv
    apply hv.trans
    rw [← not_lt,transport_lt j,not_lt]
    simpa [m] using hb (c i)

namespace Descent
open private closed_of_hens hens_of_closed union_closed root_range from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Henselization
open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
open private immediateFactors from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.WildTower

variable {K H M C N : Type u} [Field K] [Field H] [Field M] [Field C] [Field N]
  {A : ValuationSubring K} {B : ValuationSubring H} {V : ValuationSubring M}
  {D : ValuationSubring C} {W : ValuationSubring N}

lemma rankAlg [Algebra K C] [Algebra.IsAlgebraic K C]
    (h : IsValuedEmbedding A D (algebraMap K C)) (hr : IsRankOne (Gamma A)) :
    IsRankOne (Gamma D) := by
  have := hr.1
  refine ⟨(side_embeddings h).1.nontrivial,?_⟩
  intro G hc hn
  have ord := (side_embeddings h).2.2.2.2.2.1
  let P := G.comap (valueHom h)
  have pc : Set.OrdConnected (P : Set (Gamma A)) := by
    constructor
    intro a ha b hb t ht
    exact hc.out (x := valueMap h a) (y := valueMap h b) ha hb
      ⟨(ord a t).mpr ht.1,(ord t b).mpr ht.2⟩
  have pn : P ≠ ⊥ := by
    intro e
    apply hn
    apply eq_bot_iff.mpr
    intro g hg
    obtain ⟨n,hn,a,ha⟩ := value_torsion h g
    have am : a ∈ P := show valueMap h a ∈ G from ha ▸ G.nsmul_mem hg n
    rw [e,AddSubgroup.mem_bot] at am
    rw [am,(side_embeddings h).2.2.1] at ha
    rw [AddSubgroup.mem_bot]
    exact (nsmul_right_inj hn.ne').mp (by simpa using ha)
  apply top_unique
  intro g _
  obtain ⟨n,hn,a,ha⟩ := value_torsion h g
  have am : a ∈ P := by rw [hr.2 P pc pn]; trivial
  have gn : n • g ∈ G := ha.symm ▸ (show valueMap h a ∈ G from am)
  rcases le_total 0 g with h0|h0
  · exact hc.out G.zero_mem gn ⟨h0,by simpa using nsmul_le_nsmul_left h0 hn⟩
  · have he := nsmul_le_nsmul_left (neg_nonneg.mpr h0) hn
    have neg : -g ∈ G := hc.out G.zero_mem (show n • -g ∈ G from by
      rw [← neg_one_zsmul g,smul_comm,neg_one_zsmul]; exact G.neg_mem gn)
      ⟨neg_nonneg.mpr h0,by simpa only [one_nsmul] using he⟩
    simpa using G.neg_mem neg

lemma incl (W : ValuationSubring N) [Algebra K N] (P : IntermediateField K N) :
    IsValuedEmbedding (W.comap (algebraMap P N)) W (algebraMap P N) :=
  extends_iff_comap.mpr rfl

/- A Henselian subfield containing the image of H contains the image of its henselization,
by uniqueness of the valued map into the common Henselian overfield. -/
lemma contain [Algebra H M] [Algebra M N] (hh : IsHenselization.{u,u,u} B V)
    (j : IsValuedEmbedding V W (algebraMap M N)) (hw : Henselian W)
    {f : C →+* N} (k : IsValuedEmbedding D W f) (hd : Henselian D)
    (sub : ∀ y : H, algebraMap M N (algebraMap H M y) ∈ Set.range f) :
    ∀ y : M, algebraMap M N y ∈ Set.range f := by
  let g := f.rangeRestrictFieldEquiv.symm.toRingHom.comp
    (((algebraMap M N).comp (algebraMap H M)).codRestrict f.fieldRange sub)
  have eg : f.comp g = (algebraMap M N).comp (algebraMap H M) := by
    ext x
    exact f.rangeRestrictFieldEquiv_apply_symm_apply _
  have hg : IsValuedEmbedding B D g := by
    intro x y
    rw [k,← RingHom.comp_apply,← RingHom.comp_apply,eg]
    exact embedding_comp hh.2.1 j x y
  obtain ⟨r,⟨hr,er⟩,_⟩ := hh.extend_unique hd hg
  have e : f.comp r = algebraMap M N := by
    apply (hh.extend_unique hw (embedding_comp hh.2.1 j)).unique
    · exact ⟨embedding_comp hr k,by rw [RingHom.comp_assoc,er,eg]⟩
    · exact ⟨j,rfl⟩
  exact fun y => ⟨r y,DFunLike.congr_fun e y⟩


lemma full [Algebra M N] (S : Set N) {P : Subfield N}
    (gen : IntermediateField.adjoin M S = ⊤)
    (hm : ∀ a, algebraMap M N a ∈ P) (hs : S ⊆ P) : ∀ y : N, y ∈ P := by
  have le := adjoin_le_subfield M S (K := P) (Set.range_subset_iff.mpr hm) hs
  rw [gen] at le
  exact fun _ => le (mem_top : _ ∈ (⊤ : IntermediateField M N))

lemma adjoinRange [Algebra M N] (f : C →+* N)
    [Algebra C (IntermediateField.adjoin M (Set.range f))]
    (eq : ∀ a, ((algebraMap C (IntermediateField.adjoin M (Set.range f)) a) : N) = f a) :
    IntermediateField.adjoin M
      (Set.range (algebraMap C (IntermediateField.adjoin M (Set.range f)))) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin,lift_top]
  congr 1
  ext x
  constructor
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    exact ⟨a,(eq a).symm⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,eq a⟩

lemma trBase [Algebra K H] [Algebra H N] [Algebra K N] [IsScalarTower K H N]
    [Algebra K C] [Algebra C N] [IsScalarTower K C N]
    [Algebra.IsAlgebraic K C] [Algebra.IsAlgebraic H N]
    (tr : Algebra.trdeg K H = 1) : Algebra.trdeg C N = 1 := by
  have eq := (trdeg_add_eq K C (A := N)).trans (trdeg_add_eq K H).symm
  rwa [trdeg_eq_zero,zero_add,tr,trdeg_eq_zero (R := H),add_zero] at eq

lemma closedGenerator [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    [Algebra M N] [Algebra K N] [IsScalarTower K M N] [Algebra.IsAlgebraic M N]
    [Algebra K C] [Algebra C N] [IsScalarTower K C N] [Algebra.IsAlgebraic K C]
    [IsAlgClosed C] (h : IsValuedEmbedding A D (algebraMap K C))
    (j : IsValuedEmbedding V W (algebraMap M N))
    (k : IsValuedEmbedding D W (algebraMap C N)) (hi : Immediate k)
    (hr : IsRankOne (Gamma A)) (p : ℕ) (hp : p.Prime) [CharP (Residue A) p]
    (fg : (⊤ : IntermediateField K H).FG) (tr : Algebra.trdeg K H = 1)
    (hh : IsHenselization.{u,u,u} B V)
    (gen : IntermediateField.adjoin M (Set.range (algebraMap C N)) = ⊤) :
    ∃ x : N, Transcendental C x ∧ GeneratedHensel W C x := by
  let := ((algebraMap M N).comp (algebraMap H M)).toAlgebra
  have : IsScalarTower H M N := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K H N := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply K M N,IsScalarTower.algebraMap_apply K H M]; rfl
  have := hh.1
  have := Algebra.IsAlgebraic.trans H M N
  let f := IsScalarTower.toAlgHom K H N
  obtain ⟨s,fs,es⟩ := fg_def.mp fg
  let E := IntermediateField.adjoin C (f '' s)
  have sub (y : H) : f y ∈ E := by
    have le : IntermediateField.adjoin K s ≤ (E.restrictScalars K).comap f :=
      adjoin_le_iff.mpr fun a ha => subset_adjoin C _ (Set.mem_image_of_mem f ha)
    rw [es] at le
    exact le mem_top
  have ef : (⊤ : IntermediateField C E).FG := by
    let t : Set E := E.val ⁻¹' (f '' s)
    have et : IntermediateField.adjoin C t = ⊤ := by
      apply lift_injective
      rw [lift_adjoin,lift_top]
      have eq : (Subtype.val : E → N) '' t = f '' s := by
        ext a
        exact ⟨by rintro ⟨b,hb,rfl⟩; exact hb,fun ha => ⟨⟨a,subset_adjoin C _ ha⟩,ha,rfl⟩⟩
      rw [eq]
    exact fg_def.mpr ⟨t,(fs.image f).preimage E.val.injective.injOn,et⟩
  have hw := henselian_algebraic hh.2.2.1 j
  have he : IsHenselization.{u,u,u} (W.comap (algebraMap E N)) W := by
    apply ASReduction.minimal_hensel hw
    intro P hn
    have sm := contain hh j hw (incl W P) hn
      (fun a => ⟨algebraMap E P ⟨f a,sub a⟩,rfl⟩)
    exact top_unique fun x _ => full _ gen (P := P.toSubfield)
      (fun a => by obtain ⟨y,hy⟩ := sm a; rw [← hy]; exact y.property)
      (by rintro _ ⟨c,rfl⟩; exact P.algebraMap_mem (algebraMap C E c)) x
  obtain ⟨b,ib⟩ := immSub hi E
  have := he.1
  have et := trBase (C := C) (N := N) tr
  rw [← trdeg_add_eq C E,trdeg_eq_zero (R := E),add_zero] at et
  exact immediateClosed b (rankAlg h hr) p hp
    (CharP.of_ringHom_of_ne_zero (residueMap h) p hp.ne_zero) ib ef et he

section Constants
variable [Algebra K C] [Algebra C N] [Algebra K N] [IsScalarTower K C N]
  [IsGalois K C]

abbrev constMap (L : FiniteGaloisIntermediateField K C) (N : Type u) [Field N]
    [Algebra C N] : L →+* N :=
  (algebraMap C N).comp L.toIntermediateField.val.toRingHom

omit [Algebra K N] [IsScalarTower K C N] [IsGalois K C] in
lemma constMono {L J : FiniteGaloisIntermediateField K C} (le : L ≤ J) :
    Set.range (constMap L N) ⊆ Set.range (constMap J N) := by
  rintro _ ⟨a,rfl⟩
  exact ⟨⟨a.val,(show L.toIntermediateField ≤ J.toIntermediateField from le) a.property⟩,rfl⟩

lemma constMem (K : Type u) [Field K] [Algebra K C] [IsGalois K C] (a : C) :
    ∃ L : FiniteGaloisIntermediateField K C, algebraMap C N a ∈ Set.range (constMap L N) :=
  ⟨FiniteGaloisIntermediateField.adjoin K {a},
    ⟨a,FiniteGaloisIntermediateField.subset_adjoin K {a} (Set.mem_singleton a)⟩,rfl⟩

variable [Algebra M N]
lemma inFinite (K : Type u) [Field K] [Algebra K C] [IsGalois K C]
    (gen : IntermediateField.adjoin M (Set.range (algebraMap C N)) = ⊤) (x : N) :
    ∃ L : FiniteGaloisIntermediateField K C, x ∈ IntermediateField.adjoin M (Set.range (constMap L N)) := by
  let F := fun L : FiniteGaloisIntermediateField K C =>
    IntermediateField.adjoin M (Set.range (constMap L N))
  have dm : Monotone F := fun _ _ h => adjoin_le_iff.mpr ((constMono h).trans (subset_adjoin M _))
  have : Nonempty (FiniteGaloisIntermediateField K C) :=
    ⟨FiniteGaloisIntermediateField.adjoin K {(0:C)}⟩
  have le : IntermediateField.adjoin M (Set.range (algebraMap C N)) ≤ iSup F := by
    apply adjoin_le_iff.mpr
    rintro _ ⟨a,rfl⟩
    obtain ⟨L,hL⟩ := constMem (N := N) K a
    exact (le_iSup F L) (subset_adjoin M _ hL)
  rw [gen] at le
  have hx : x ∈ (↑(iSup F) : Set N) := le mem_top
  rw [coe_iSup_of_directed dm.directed_le,Set.mem_iUnion] at hx
  exact hx

/- The least intermediate field containing the finite constants and x and closed under
simple root lifting in the ambient field. -/
def hull (W : ValuationSubring N) (x : N) (L : FiniteGaloisIntermediateField K C) :
    IntermediateField K N :=
  sInf {P | x ∈ P ∧ Set.range (constMap L N) ⊆ P ∧ simpleRootsOver W P ⊆ P}

omit [IsScalarTower K C N] [IsGalois K C] in
lemma hullMono (W : ValuationSubring N) (x : N) :
    Monotone (hull (K := K) (C := C) W x) := by
  intro L J le
  apply sInf_le_sInf
  exact fun _ h => ⟨h.1,(constMono le).trans h.2.1,h.2.2⟩

omit [IsScalarTower K C N] [IsGalois K C] in
lemma hullClosed (W : ValuationSubring N) (x : N) (L : FiniteGaloisIntermediateField K C) :
    simpleRootsOver W (hull W x L) ⊆ hull W x L := by
  rintro _ ⟨p,c,b,hp,hc,rfl,hb⟩
  exact mem_sInf.mpr fun P h => h.2.2 ⟨p,c,b,fun i => mem_sInf.mp (hp i) P h,
    mem_sInf.mp hc P h,rfl,hb⟩

/- Simple root lifting is preserved by directed unions. Thus every finite subset of
the generated henselization already belongs to a single finite Galois stage. -/
lemma descendSet (K : Type u) [Field K] [Algebra K C] [Algebra K N]
    [IsScalarTower K C N] [IsGalois K C] {x : N} (hx : GeneratedHensel W C x)
    {s : Set N} (hs : s.Finite) :
    ∃ L : FiniteGaloisIntermediateField K C, s ⊆ hull W x L := by
  classical
  let F := hull (K := K) (C := C) W x
  have : Nonempty (FiniteGaloisIntermediateField K C) :=
    ⟨FiniteGaloisIntermediateField.adjoin K {(0:C)}⟩
  have hd : Directed (· ≤ ·) F := (hullMono W x).directed_le
  have hu := hens_of_closed hx.2.2.1 (union_closed (B := W) hd
    (fun i _ hz => le_iSup F i (hullClosed W x i hz)))
  have hC : Set.range (algebraMap C N) ⊆ (iSup F : IntermediateField K N) := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨L,hL⟩ := constMem (N := N) K a
    exact le_iSup F L (mem_sInf.mpr fun P h => h.2.1 hL)
  have hX : x ∈ iSup F := le_iSup F (Classical.arbitrary _)
    (mem_sInf.mpr fun P h => h.1)
  have sub := adjoin_le_subfield C {x} (K := (iSup F).toSubfield) hC
    (Set.singleton_subset_iff.mpr hX)
  have all := ClosedCase.minimal hx (iSup F) hu (fun a => sub a.property)
  have pick (y : s) : ∃ i, y.val ∈ F i := by
    have hy : y.val ∈ (↑(iSup F) : Set N) := all _
    rwa [coe_iSup_of_directed hd,Set.mem_iUnion] at hy
  choose g hg using pick
  have := hs.to_subtype
  obtain ⟨i,hi⟩ := hd.finite_le g
  exact ⟨i,fun y hy => hi ⟨y,hy⟩ (hg ⟨y,hy⟩)⟩
end Constants

open Polynomial
/- Polynomial density and continuity force a generator to lie outside the completion
whenever some element of the generated field does. -/
lemma outside [Algebra C N] {k : IsValuedEmbedding D W (algebraMap C N)}
    (hi : Immediate k) (hr : IsRankOne (Gamma D)) {x y : N}
    (hx : GeneratedHensel W C x) (hy : OutsideCompletion W C y) :
    OutsideCompletion W C x := by
  let v : _root_.Valued N W.ValueGroup := Valued.mk' W.valuation
  obtain ⟨s,hs,hb⟩ := hy
  obtain ⟨p,hp⟩ := polynomial_density k hi hr x hx y s hs
  have near : ∀ᶠ a in 𝓝 (aeval x p), value W s < value W (y-a) := by
    apply Valued.mem_nhds.mpr
    refine ⟨Units.mk0 (v.v.restrict s) (by simp [hs]),fun a ha => ?_⟩
    have lt : value W s < value W (aeval x p - a) := by
      rw [← neg_sub a,value_neg,val_lt]
      exact v.v.restrict_lt_iff.mp ha
    change value W s < value W (y-a)
    rw [← sub_add_sub_cancel y (aeval x p) a]
    exact (lt_min hp lt).trans_le (value_add_ge W _ _)
  have ct : Continuous (fun b : N => aeval b p) := by
    simp only [← eval_map_algebraMap]
    exact Polynomial.continuous _
  obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp ((ct.tendsto x).eventually near)
  obtain ⟨t,ht⟩ := ValueGroup₀.restrict₀_surjective (v.v : N →*₀ W.ValueGroup) γ.val
  change v.v.restrict t = γ.val at ht
  refine ⟨t,fun e => γ.ne_zero (by rw [← ht,e,map_zero]),fun a => le_of_not_gt ?_⟩
  intro ha
  rw [← neg_sub (algebraMap C N a),value_neg,val_lt] at ha
  have l : v.v.restrict (algebraMap C N a - x) < γ.val := by
    rw [← ht,v.v.restrict_lt_iff]
    exact ha
  have h' : value W s < value W (y - aeval (algebraMap C N a) p) := hγ l
  rw [aeval_algebraMap_apply_eq_algebraMap_eval] at h'
  exact h'.not_ge (hb _)

lemma immH [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    {h : IsValuedEmbedding A B (algebraMap K H)} (hi : Immediate h)
    (hr : IsRankOne (Gamma A)) (hh : IsHenselization.{u,u,u} B V) :
    ∃ i : IsValuedEmbedding A V (algebraMap K M), Immediate i := by
  rw [IsScalarTower.algebraMap_eq K H M]
  exact ⟨_,immediateComposite h hh.2.1 hi (ofImprove hh.2.1
    (fun x hx => dense_hensel (immediate_rank h hi hr) hh x x hx))⟩

section Union
variable [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]
  [Algebra K C] [Algebra C N] [IsScalarTower K C N]

abbrev stageField (M : Type u) [Field M] (L : FiniteGaloisIntermediateField K C)
    (N' : Type u) [Field N'] [Algebra M N'] [Algebra C N'] :=
  IntermediateField.adjoin M (Set.range (constMap L N'))

def stageMap (M : Type u) [Field M] (L : FiniteGaloisIntermediateField K C)
    (N' : Type u) [Field N'] [Algebra M N'] [Algebra C N'] : L →+* stageField M L N' :=
  (constMap L N').codRestrict _ fun a => subset_adjoin M _ (Set.mem_range_self a)

lemma stageTower (L : FiniteGaloisIntermediateField K C) :
    letI := (stageMap M L N).toAlgebra
    IsScalarTower K L (stageField M L N) := by
  let := (stageMap M L N).toAlgebra
  apply IsScalarTower.of_algebraMap_eq (R := K) (S := L) (A := stageField M L N)
  intro a
  apply Subtype.ext
  change algebraMap K N a = algebraMap C N (algebraMap K C a)
  rw [← IsScalarTower.algebraMap_apply]

omit [Algebra K M] [Algebra K N] [IsScalarTower K M N] [IsScalarTower K C N] in
lemma stageVal (W : ValuationSubring N) (L : FiniteGaloisIntermediateField K C) :
    letI := (stageMap M L N).toAlgebra
    IsValuedEmbedding (W.comap (constMap L N))
      (W.comap (algebraMap (stageField M L N) N)) (algebraMap L (stageField M L N)) := by
  let := (stageMap M L N).toAlgebra
  have i : IsValuedEmbedding (W.comap (constMap L N)) W (constMap L N) :=
    extends_iff_comap.mpr rfl
  intro x y
  exact (i x y).trans ((incl W (stageField M L N)) (stageMap M L N x) (stageMap M L N y)).symm

/- Each element is in a finite compositum, where the finite constants theorem
supplies a strictly better approximation. -/
lemma immUnion [IsGalois K C] {h : IsValuedEmbedding A V (algebraMap K M)}
    (ht : Tame A) (hi : Immediate h) (j : IsValuedEmbedding V W (algebraMap M N))
    (k : IsValuedEmbedding D W (algebraMap C N))
    (gen : IntermediateField.adjoin M (Set.range (algebraMap C N)) = ⊤) : Immediate k := by
  apply ofImprove k
  intro x hx
  obtain ⟨L,hl⟩ := inFinite K gen x
  let T := stageField M L N
  let := (stageMap M L N).toAlgebra
  have := stageTower (M := M) (N := N) L
  have lt := stageVal (M := M) W L
  have gt := adjoinRange (M := M) (constMap L N) (fun _ => rfl)
  have im := (finiteConstants h (restrict_extension j T) lt ht hi inferInstance gt).2.2.1
  obtain ⟨a,ha⟩ := immediate_improve lt im (⟨x,hl⟩ : T) (fun e => hx (congrArg T.val e))
  have he := (transport_lt (incl W T) _ _).mpr ha
  rw [map_sub] at he
  exact ⟨a.val,he⟩
end Union

section Finish
variable [Algebra K M] [Algebra M N] [Algebra K N] [IsScalarTower K M N]
  [Algebra K C] [Algebra C N] [IsScalarTower K C N]
  [Algebra K H] [Algebra H M] [IsScalarTower K H M]

lemma selectStage [IsGalois K C] (fg : (⊤ : IntermediateField K H).FG)
    (gen : IntermediateField.adjoin M (Set.range (algebraMap C N)) = ⊤)
    {x : N} (hx : GeneratedHensel W C x) :
    ∃ L : FiniteGaloisIntermediateField K C, x ∈ stageField M L N ∧
      ∀ a : H, algebraMap M N (algebraMap H M a) ∈ hull W x L := by
  obtain ⟨s,fs,es⟩ := fg_def.mp fg
  let f := (IsScalarTower.toAlgHom K M N).comp (IsScalarTower.toAlgHom K H M)
  obtain ⟨J,hJ⟩ := descendSet K hx (fs.image f)
  obtain ⟨I,hI⟩ := inFinite K gen x
  refine ⟨I ⊔ J,?_,?_⟩
  · have le : stageField M I N ≤ stageField M (I ⊔ J) N :=
      adjoin_le_iff.mpr ((constMono (show I ≤ I ⊔ J from le_sup_left)).trans (subset_adjoin M _))
    exact le hI
  · have sub : IntermediateField.adjoin K s ≤ (hull W x J).comap f :=
      adjoin_le_iff.mpr fun _ ha => hJ (Set.mem_image_of_mem f ha)
    rw [es] at sub
    exact fun a => hullMono W x (show J ≤ I ⊔ J from le_sup_right)
      (sub (mem_top : a ∈ (⊤ : IntermediateField K H)))

omit [Algebra K H] [IsScalarTower K H M] in
/- Test minimality against a Henselian intermediate field containing x. Its image
contains the hull and hence H, so it contains M and the entire compositum. -/
lemma generateStage (hh : IsHenselization.{u,u,u} B V)
    (j : IsValuedEmbedding V W (algebraMap M N)) (hw : Henselian W)
    (L : FiniteGaloisIntermediateField K C) (x : stageField M L N)
    (sub : ∀ a : H, algebraMap M N (algebraMap H M a) ∈ hull W x.val L)
    (ht : Henselian (W.comap (algebraMap (stageField M L N) N))) :
    letI := (stageMap M L N).toAlgebra
    GeneratedHensel (W.comap (algebraMap (stageField M L N) N)) L x := by
  let T := stageField M L N
  let := (stageMap M L N).toAlgebra
  have := stageTower (M := M) (N := N) L
  apply IK.generated_of_minimal ht
  intro P hp hxp
  let r := (algebraMap T N).comp (algebraMap P T)
  have hr := embedding_comp (incl (W.comap (algebraMap T N)) P) (incl W T)
  have lsub (a : L) : constMap L N a ∈ Set.range r :=
    ⟨algebraMap L P a,rfl⟩
  let Q : IntermediateField K N := r.fieldRange.toIntermediateField fun a => by
    rw [IsScalarTower.algebraMap_apply K C N]
    exact lsub (algebraMap K L a)
  have hq : hull W x.val L ≤ Q := by
    apply sInf_le
    refine ⟨⟨⟨x,hxp⟩,rfl⟩,Set.range_subset_iff.mpr lsub,?_⟩
    rintro _ ⟨p,c,b,hp',hc,rfl,hb⟩
    exact root_range hr hp hb hp' hc
  have sm := contain hh j hw hr hp (fun a => hq (sub a))
  have gt := adjoinRange (M := M) (constMap L N) (fun _ => rfl)
  apply full _ gt (P := P.toSubfield)
  · intro a
    obtain ⟨b,hb⟩ := sm a
    have e : b.val = algebraMap M T a := Subtype.ext hb
    exact e ▸ b.property
  · rintro _ ⟨a,rfl⟩
    exact P.algebraMap_mem a

omit [Algebra K M] [Algebra K N] [IsScalarTower K M N] [IsScalarTower K C N] in
lemma transStage (L : FiniteGaloisIntermediateField K C) (x : stageField M L N)
    (hx : Transcendental C x.val) :
    letI := (stageMap M L N).toAlgebra
    Transcendental L x := by
  let := (stageMap M L N).toAlgebra
  have : IsScalarTower L (stageField M L N) N :=
    IsScalarTower.of_algebraMap_eq (R := L) (S := stageField M L N) (A := N) fun _ => rfl
  intro ha
  exact hx ((ha.algHom (IsScalarTower.toAlgHom L (stageField M L N) N)).tower_top C)

end Finish

lemma composite [Algebra K M] [Algebra K C] [Algebra.IsAlgebraic K C]
    (h : IsValuedEmbedding A V (algebraMap K M)) :
    ∃ (N : Type u) (_ : Field N) (_ : Algebra M N) (_ : Algebra C N) (_ : Algebra K N)
      (_ : IsScalarTower K M N) (_ : IsScalarTower K C N) (_ : Algebra.IsAlgebraic M N)
      (D : ValuationSubring C) (W : ValuationSubring N),
      IsValuedEmbedding A D (algebraMap K C) ∧ IsValuedEmbedding V W (algebraMap M N) ∧
      IsValuedEmbedding D W (algebraMap C N) ∧
      IntermediateField.adjoin M (Set.range (algebraMap C N)) = ⊤ := by
  let Ω := AlgebraicClosure M
  let f : C →ₐ[K] Ω := IsAlgClosed.lift
  let T := IntermediateField.adjoin M (Set.range f.toRingHom)
  let g := f.toRingHom.codRestrict T fun a => subset_adjoin M _ (Set.mem_range_self a)
  let := g.toAlgebra
  have : IsScalarTower K C T := by
    apply IsScalarTower.of_algebraMap_eq (R := K) (S := C) (A := T)
    intro x
    exact Subtype.ext (f.commutes x).symm
  obtain ⟨W,j⟩ := exists_extension V (algebraMap M T)
  let D := W.comap (algebraMap C T)
  have k : IsValuedEmbedding D W (algebraMap C T) := extends_iff_comap.mpr rfl
  refine ⟨T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,D,W,?_,j,k,adjoinRange (M := M) f.toRingHom (fun _ => rfl)⟩
  intro x y
  rw [k,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
    IsScalarTower.algebraMap_apply K M T,IsScalarTower.algebraMap_apply K M T]
  exact embedding_comp h j x y

lemma outMap [Algebra K H] [Algebra H M] [Algebra K M] [IsScalarTower K H M]
    (j : IsValuedEmbedding B V (algebraMap H M)) {b : H} (hb : OutsideCompletion B K b) :
    OutsideCompletion V K (algebraMap H M b) := by
  obtain ⟨t,ht,hb⟩ := hb
  refine ⟨algebraMap H M t,by simp [ht],fun c => ?_⟩
  rw [IsScalarTower.algebraMap_apply K H M,← map_sub,← not_lt,transport_lt j,not_lt]
  exact hb c

end Descent

open private restrict_extension from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Conjugacy
theorem finiteDescent : Laws.finiteDescent.{u} := by
  intro K H M _ _ _ _ _ _ _ A B V h ht hr p hp hc hi fg tr hh hb
  obtain ⟨b,hb⟩ := hb
  have := tame_perfect ht
  let C := AlgebraicClosure K
  have : IsGalois K C := IsGalois.mk
  obtain ⟨i,ii⟩ := immH hi hr hh
  obtain ⟨N,_,_,_,_,_,_,_,D,W,d,j,k,gen⟩ := composite (C := C) i
  have im := immUnion ht ii j k gen
  obtain ⟨x,xt,hx⟩ := closedGenerator d j k im hr p hp fg tr hh gen
  obtain ⟨L,hl,sub⟩ := selectStage fg gen hx
  let T := stageField M L N
  let := (stageMap M L N).toAlgebra
  have := stageTower (M := M) (N := N) L
  let U := W.comap (algebraMap T N)
  let E := W.comap (constMap L N)
  have jt : IsValuedEmbedding V U (algebraMap M T) := restrict_extension j T
  have kt : IsValuedEmbedding E U (algebraMap L T) := stageVal W L
  have gt := adjoinRange (M := M) (constMap L N) (fun _ => rfl)
  obtain ⟨fd,deg,it,out⟩ := finiteConstants i jt kt ht ii inferInstance gt
  have el : IsValuedEmbedding A E (algebraMap K L) := by
    intro a c
    rw [kt,← IsScalarTower.algebraMap_apply,← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K M T,IsScalarTower.algebraMap_apply K M T]
    exact embedding_comp i jt a c
  let z : T := ⟨x,hl⟩
  have hz : GeneratedHensel U L z :=
    generateStage hh j (henselian_algebraic hh.2.2.1 j) L z sub (henselian_algebraic hh.2.2.1 jt)
  have ho := out _ (outMap hh.2.1 hb)
  exact ⟨L,T,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,E,U,jt,kt,inferInstance,inferInstance,
    tame_finite el inferInstance ht,gt,fd,deg,it,z,transStage L z xt,
    outside it (rankAlg el hr) hz ho,hz⟩

end JointFoundations.FND03.Valued
