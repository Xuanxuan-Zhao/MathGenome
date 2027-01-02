import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandSphereIsotopy
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandEndpointModel
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandMeridians
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandPinch
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandPathChange
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result2_4
import Mathlib.Geometry.Manifold.PartitionOfUnity
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BandArcs
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.SAbsorbLowerStrip
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.BandRounding

noncomputable section
namespace IndexGeometry.TOP08.BandRounding
open Geometry Surgery Set JointTopology.HandleData BandRoundingSpec BandSpec
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {M : Space} {q r : ℕ}

private theorem compactDisk (k : ℕ) : CompactSpace (D k) := by
  apply isCompact_iff_compactSpace.mp
  simpa only [Metric.closedBall,dist_zero_right] using! isCompact_closedBall (0 : V (k+1)) 1

namespace Assembly
open Filter
open scoped Manifold ContDiff

/-- Gluing depends only on equality over open pieces of the sphere. This
also checks full rank at the normal disk boundary. -/
def paste (f : Foot q r → M) (inj : Function.Injective f)
    (localData : ∀ x : S q, ∃ A : Datum M q r,
      ∀ᶠ y in 𝓝 x, ∀ v, f (y,v) = A.a (y,v)) : Datum M q r := by
  have eq (z : S q × V (r+1)) : ∃ A : Datum M q r,
      Surgery.extend (M := M) f =ᶠ[𝓝[cut q r] z] Surgery.extend (M := M) A.a := by
    obtain ⟨A,h⟩ := localData z.1
    refine ⟨A, Eventually.filter_mono nhdsWithin_le_nhds ?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually h] with w hw
    exact hw _
  let : CompactSpace (D r) := compactDisk r
  let x : S q := Classical.choice ( (NormedSpace.sphere_nonempty (x := (0 : V (q+1))) (r := 1)).mpr zero_le_one).coe_sort
  exact {
    a := f
    dim := (localData x).choose.dim
    inside := by
      rintro _ ⟨z,rfl⟩
      obtain ⟨A,h⟩ := localData z.1
      exact A.inside ⟨z,(h.self_of_nhds z.2).symm⟩
    embedding := by
      refine (Continuous.isClosedEmbedding (continuous_iff_continuousAt.mpr ?_) inj).isEmbedding
      intro z
      obtain ⟨A,h⟩ := localData z.1
      apply A.embedding.continuous.continuousAt.congr
      filter_upwards [continuous_fst.continuousAt.eventually h] with w hw
      exact (hw w.2).symm
    smooth := by
      intro z hz
      obtain ⟨A,h⟩ := eq z
      exact (A.smooth z hz).congr_of_eventuallyEq_of_mem h hz
    rank := by
      intro z hz
      obtain ⟨A,h⟩ := eq z
      unfold differential
      rw [h.mfderivWithin_eq_of_mem hz]
      exact (tangentSpaceCast M.model _ _).bijective.comp (A.rank z hz) }


variable {J I : Type} [Finite I] {A : J → Datum M q r}
    {j : I → J} {U : I → Set (S q)} {K : Set M}

/-- Data on individual slides. Images of the changed patches must miss
one another. Agreement outside each patch is on the full disk fibers. -/
structure Changes (A : J → Datum M q r) (j : I → J) (U : I → Set (S q)) (K : Set M) where
  B : I → Datum M q r
  old : Pairwise fun a b => Disjoint (range (A a).a) (range (A b).a)
  sep : ∀ k l, k ≠ l → j k = j l → Disjoint (closure (U k)) (closure (U l))
  off : ∀ k (z : Foot q r), z.1 ∉ U k → (B k).a z = (A (j k)).a z
  other : ∀ k a, j k ≠ a → Disjoint (range (B k).a) (range (A a).a)
  moved : Pairwise fun k l =>
    Disjoint ((B k).a '' {z | z.1 ∈ U k}) ((B l).a '' {z | z.1 ∈ U l})
  clear : ∀ a, Disjoint (range (A a).a) K
  clearB : ∀ k, Disjoint (range (B k).a) K

namespace Changes
variable (C : Changes A j U K) (s : Set I)

open scoped Classical in
def map (a : J) (z : Foot q r) : M :=
  if h : ∃ k ∈ s, j k = a ∧ z.1 ∈ U k then (C.B h.choose).a z else (A a).a z

omit [Finite I] in
lemma onPatch {a : J} {k : I} (hk : k ∈ s) (e : j k = a)
    (z : Foot q r) (hz : z.1 ∈ U k) : C.map s a z = (C.B k).a z := by
  unfold map
  split
  next h =>
    have he : h.choose = k := by
      by_contra hn
      exact Set.disjoint_left.mp (C.sep _ _ hn (h.choose_spec.2.1.trans e.symm))
        (subset_closure h.choose_spec.2.2) (subset_closure hz)
    rw [he]
  next h => exact (h ⟨k,hk,e,hz⟩).elim

omit [Finite I] in
lemma offPatch {a : J} (z : Foot q r) (h : ∀ k ∈ s, j k = a → z.1 ∉ U k) :
    C.map s a z = (A a).a z := by
  unfold map
  split
  next hh => exact (h _ hh.choose_spec.1 hh.choose_spec.2.1 hh.choose_spec.2.2).elim
  next => rfl

lemma localMap (a : J) (x : S q) : ∃ D : Datum M q r,
    ∀ᶠ y in 𝓝 x, ∀ v, C.map s a (y,v) = D.a (y,v) := by
  have near : ∀ᶠ y in 𝓝 x, ∀ k, y ∈ U k → x ∈ closure (U k) := by
    apply eventually_all.mpr
    intro k
    by_cases h : x ∈ closure (U k)
    · exact Eventually.of_forall fun _ _ => h
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with y hy
    exact fun e => (hy (subset_closure e)).elim
  by_cases h : ∃ k ∈ s, j k = a ∧ x ∈ closure (U k)
  · obtain ⟨k,hk,rfl,hx⟩ := h
    refine ⟨C.B k,?_⟩
    filter_upwards [near] with y hy
    intro v
    by_cases e : y ∈ U k
    · exact C.onPatch s hk rfl _ e
    rw [C.off k _ e]
    apply C.offPatch
    intro l _ hl hyl
    have hn : l ≠ k := by rintro rfl; exact e hyl
    exact Set.disjoint_left.mp (C.sep l k hn hl) (hy l hyl) hx
  refine ⟨A a,?_⟩
  filter_upwards [near] with y hy
  exact fun v => C.offPatch s _ fun k hk e he => h ⟨k,hk,e,hy k he⟩

omit [Finite I] in
lemma casesMap (a : J) (z : Foot q r) :
    C.map s a z = (A a).a z ∨
      ∃ k ∈ s, j k = a ∧ z.1 ∈ U k ∧ C.map s a z = (C.B k).a z := by
  unfold map
  split
  next h => exact .inr ⟨_,h.choose_spec.1,h.choose_spec.2.1,h.choose_spec.2.2,rfl⟩
  next => exact .inl rfl

omit [Finite I] in
lemma unique {a b : J} {z w : Foot q r} (e : C.map s a z = C.map s b w) :
    a = b ∧ z = w := by
  rcases C.casesMap s a z with h|⟨k,ks,rfl,hk,h⟩ <;>
    rcases C.casesMap s b w with g|⟨l,ls,rfl,hl,g⟩ <;> rw [h,g] at e
  · by_cases hab : a = b
    · subst b; exact ⟨rfl,(A a).embedding.injective e⟩
    exact (Set.disjoint_left.mp (C.old hab) ⟨z,e⟩ ⟨w,rfl⟩).elim
  · by_cases ha : j l = a
    · subst a
      refine ⟨rfl,(C.B l).embedding.injective ?_⟩
      by_cases hz : z.1 ∈ U l
      · exact (C.onPatch s ls rfl z hz).symm.trans (h.trans e)
      exact (C.off l z hz).trans e
    exact (Set.disjoint_left.mp (C.other l a ha) ⟨w,e.symm⟩ ⟨z,rfl⟩).elim
  · by_cases hb : j k = b
    · subst b
      refine ⟨rfl,(C.B k).embedding.injective ?_⟩
      by_cases hw : w.1 ∈ U k
      · exact e.trans (g.symm.trans (C.onPatch s ks rfl w hw))
      exact e.trans (C.off k w hw).symm
    exact (Set.disjoint_left.mp (C.other k b hb) ⟨z,e⟩ ⟨w,rfl⟩).elim
  · by_cases he : k = l
    · subst l; exact ⟨rfl,(C.B k).embedding.injective e⟩
    exact (Set.disjoint_left.mp (C.moved he) ⟨z,hk,e⟩ ⟨w,hl,rfl⟩).elim

def partialSum (a : J) : Datum M q r :=
  paste (C.map s a) (fun _ _ h => (C.unique s h).2) (C.localMap s a)

lemma disjoint : Pairwise fun a b =>
    Disjoint (range (C.partialSum s a).a) (range (C.partialSum s b).a) := by
  intro a b ne
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ ⟨w,h⟩
  exact ne (C.unique s h.symm).1

lemma avoids (a : J) : Disjoint (range (C.partialSum s a).a) K := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨z,rfl⟩ h
  rcases C.casesMap s a z with e|⟨k,_,_,_,e⟩
  · exact Set.disjoint_left.mp (C.clear a) ⟨z,e.symm⟩ h
  · exact Set.disjoint_left.mp (C.clearB k) ⟨z,e.symm⟩ h

private lemma dataEq {D E : Datum M q r} (h : ∀ z, D.a z = E.a z) : D = E := by
  cases D; cases E
  simp only at h
  cases funext h
  rfl

lemma empty : C.partialSum ∅ = A := by
  funext a
  exact dataEq fun z => C.offPatch ∅ z (by simp)

lemma singleton (k : I) : C.partialSum {k} (j k) = C.B k := by
  apply dataEq
  intro z
  by_cases h : z.1 ∈ U k
  · exact C.onPatch _ (mem_singleton k) rfl z h
  rw [C.off k z h]
  exact C.offPatch _ z (by simpa using h)

lemma unchanged (a : J) (x : S q) (h : ∀ k, j k = a → x ∉ closure (U k)) :
    core (C.partialSum s a) x = core (A a) x :=
  C.offPatch s _ fun k _ e hx => h k e (subset_closure hx)

lemma stable {k : I} {a : J} (z : Foot q r) (h : j k ≠ a ∨ z.1 ∉ U k) :
    (C.partialSum (insert k s) a).a z = (C.partialSum s a).a z := by
  by_cases e : ∃ l ∈ s, j l = a ∧ z.1 ∈ U l
  · obtain ⟨l,ls,la,lz⟩ := e
    exact (C.onPatch _ (mem_insert_of_mem k ls) la z lz).trans
      (C.onPatch s ls la z lz).symm
  have old : ∀ l ∈ s, j l = a → z.1 ∉ U l := fun l hl h₁ h₂ => e ⟨l,hl,h₁,h₂⟩
  refine Eq.trans (C.offPatch _ z ?_) (C.offPatch s z old).symm
  rintro l (rfl|hl) ha hz
  · exact h.elim (· ha) (· hz)
  · exact old l hl ha hz

lemma otherFixed (k : I) (a : J) (h : a ≠ j k) :
    C.partialSum (insert k s) a = C.partialSum s a :=
  dataEq fun z => C.stable s z (.inl h.symm)

end Changes
end Assembly

namespace Corridor
open BandArcSpec
open scoped Function

variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  (H : BandArcSpec.System c T A F i j x y γ)

def foot (k : Fin n) : Set M := range fun v : D r => (A (j k)).a (H.u k,v)

def cap (k : Fin n) : Set M :=
  annulus (H.L (.inl (i k))) (H.z k) (H.d k).val

def carrier (k : Fin n) : Set M := foot H k ∪ range (H.arc k) ∪ cap H k

lemma compact (k : Fin n) : IsCompact (carrier H k) := by
  let := compactDisk r
  exact ((isCompact_range ((A (j k)).embedding.continuous.comp
    (continuous_const.prodMk continuous_id))).union (isCompact_range (H.arc k).continuous)).union
    (BandArcs.compactAnnulus _ _ _ ⟨(H.small k).1.le,(H.small k).2.le⟩)

lemma sameRegion {a b : I ⊕ J ⊕ K} {p : M} (ha : p ∈ (H.L a).region)
    (hb : p ∈ (H.L b).region) : a = b := by
  by_contra h
  exact Set.disjoint_left.mp (H.separated h) (subset_closure ha) (subset_closure hb)

lemma capRegion {k : Fin n} {p : M} (hp : p ∈ cap H k) :
    p ∈ (H.L (.inl (i k))).region := by
  obtain ⟨v,s,hs,rfl⟩ := hp
  exact BandArcs.inRegion _ v (H.z k) s.val ⟨hs.1,hs.2.trans (H.small k).2.le⟩

lemma footRegion {k : Fin n} {p : M} (hp : p ∈ foot H k) :
    p ∈ (H.L (.inr (.inl (j k)))).region := by
  obtain ⟨v,rfl⟩ := hp
  exact (H.L _).inside ⟨(H.u k,v),rfl⟩

lemma footCap (k l : Fin n) : Disjoint (foot H k) (cap H l) := by
  apply Set.disjoint_left.mpr
  intro p hp h
  cases sameRegion H (footRegion H hp) (capRegion H h)

lemma footDisjoint : Pairwise (Disjoint on foot H) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have e := Sum.inl.inj (Sum.inr.inj (sameRegion H (footRegion H hp) (footRegion H hq)))
  obtain ⟨v,rfl⟩ := hp
  obtain ⟨w,hw⟩ := hq
  dsimp at hw
  rw [e] at hw
  have eq := congrArg Prod.fst ((A (j l)).embedding.injective hw)
  apply Set.disjoint_left.mp (H.disjoint h) (subset_closure (H.patches k).2.1)
  change H.u l = H.u k at eq
  rw [← eq]
  exact subset_closure (H.patches l).2.1

lemma capDisjoint : Pairwise (Disjoint on cap H) := by
  intro k l h
  apply Set.disjoint_left.mpr
  intro p hp hq
  have e := Sum.inl.inj (sameRegion H (capRegion H hp) (capRegion H hq))
  obtain ⟨v,s,hs,rfl⟩ := hp
  obtain ⟨w,t,ht,eq⟩ := hq
  have aux (a b : I) (ha : a = b) (s : Ioo (-(H.L (.inl a)).germ.width)
      (H.L (.inl a)).germ.width) (t : Ioo (-(H.L (.inl b)).germ.width)
      (H.L (.inl b)).germ.width)
      (he : slice (H.L (.inl a)) (H.z k) s v = slice (H.L (.inl b)) (H.z l) t w) :
      H.z k = H.z l := by
    subst b
    exact congrArg (fun z => z.1.2) ((H.L (.inl a)).germ.patch.1.injective he)
  exact h (H.distinct (aux _ _ e s t eq))

lemma arcFoot {k l : Fin n} (h : k ≠ l) : Disjoint (range (H.arc k)) (foot H l) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ hp
  by_cases ht : t = 0
  · subst t
    rw [Path.source] at hp
    exact Set.disjoint_left.mp (footDisjoint H h) ⟨_,rfl⟩ hp
  obtain ⟨v,hv⟩ := hp
  exact H.clear k t ht (.inr (.inl (j l))) ⟨(H.u l,v),hv⟩

lemma arcCap {k l : Fin n} (h : k ≠ l) : Disjoint (range (H.arc k)) (cap H l) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ hp
  exact h (H.caps k t l hp).1

lemma separated : Pairwise (Disjoint on carrier H) := by
  intro k l h
  have d : Disjoint (range (H.arc k)) (range (H.arc l)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨s,rfl⟩ ⟨t,ht⟩
    exact h (congrArg Sigma.fst (H.joint (a₁ := ⟨k,s⟩) (a₂ := ⟨l,t⟩) ht.symm))
  change Disjoint (_ ∪ _ ∪ _) (_ ∪ _ ∪ _)
  simp only [Set.disjoint_union_left, Set.disjoint_union_right]
  exact ⟨⟨⟨⟨footDisjoint H h,arcFoot H h⟩,(footCap H l k).symm⟩,
    ⟨⟨(arcFoot H h.symm).symm,d⟩,(arcCap H h.symm).symm⟩⟩,
    ⟨⟨footCap H k l,arcCap H h⟩,capDisjoint H h⟩⟩

def allowed (k : Fin n) (a : I ⊕ J ⊕ K) (z : Foot q r) : Prop :=
  a = .inl (i k) ∨ a = .inr (.inl (j k)) ∧ z.1 ∈ H.U k

lemma footContact {k : Fin n} {a : I ⊕ J ⊕ K} {z : Foot q r}
    (h : (Sum.elim T (Sum.elim A F) a).a z ∈ foot H k) : allowed H k a z := by
  have e := sameRegion H ((H.L a).inside (mem_range_self _)) (footRegion H h)
  subst a
  obtain ⟨v,hv⟩ := h
  have eq : (H.u k,v) = z := (A (j k)).embedding.injective hv
  subst z
  exact .inr ⟨rfl,(H.patches k).2.1⟩

lemma contact {k : Fin n} {a : I ⊕ J ⊕ K} {z : Foot q r}
    (h : (Sum.elim T (Sum.elim A F) a).a z ∈ carrier H k) : allowed H k a z := by
  rcases h with (h|⟨t,ht⟩)|h
  · exact footContact H h
  · by_cases e : t = 0
    · subst t
      rw [Path.source] at ht
      exact footContact H ⟨_,ht⟩
    exact (H.clear k t e a ⟨z,ht.symm⟩).elim
  exact .inl (sameRegion H ((H.L a).inside (mem_range_self _)) (capRegion H h))

variable [Finite I] [Finite J] [Finite K]

/-- An open neighborhood can protect the entire unchanged part of the source
and every unrelated footprint, simultaneously for all corridors. -/
theorem neighborhoods [CompactSpace M] :
    ∃ W : Fin n → Set M, Pairwise (Disjoint on fun k => closure (W k)) ∧
      ∀ k, IsOpen (W k) ∧ carrier H k ⊆ W k ∧
        ∀ a z, (Sum.elim T (Sum.elim A F) a).a z ∈ closure (W k) → allowed H k a z := by
  let := compactDisk r
  let D := Sum.elim T (Sum.elim A F)
  let bad (k : Fin n) := ⋃ a, (D a).a '' {z | ¬ allowed H k a z}
  have closed (k) : IsClosed (bad k) := by
    apply isClosed_iUnion_of_finite
    intro a
    have op : IsOpen {z | allowed H k a z} := by
      apply isOpen_iff_mem_nhds.mpr
      intro z hz
      rcases hz with e|⟨e,h⟩
      · exact Filter.Eventually.of_forall fun _ => Or.inl e
      filter_upwards [continuous_fst.continuousAt.eventually ((H.patches k).1.mem_nhds h)]
        with w hw
      exact Or.inr ⟨e,hw⟩
    exact (op.isClosed_compl.isCompact.image (D a).embedding.continuous).isClosed
  obtain ⟨O,ho,hd⟩ := BandArcs.neighborhoods _ (compact H) (separated H)
  have sub (k) : carrier H k ⊆ O k ∩ (bad k)ᶜ := by
    intro p hp
    refine ⟨(ho k).2 hp,?_⟩
    intro h
    obtain ⟨a,z,hz,rfl⟩ := mem_iUnion.mp h
    exact hz (contact H hp)
  choose W hw inc small using fun k => (compact H k).exists_isOpen_closure_subset
    (((ho k).1.inter (closed k).isOpen_compl).mem_nhdsSet.mpr (sub k))
  refine ⟨W,fun k l h => (hd h).mono (fun _ e => subset_closure (small k e).1)
    (fun _ e => subset_closure (small l e).1),fun k => ⟨hw k,inc k,?_⟩⟩
  intro a z hz
  by_contra h
  exact (small k hz).2 (mem_iUnion.mpr ⟨a,z,h,rfl⟩)

structure Zones where
  W : Fin n → Set M
  op : ∀ k, IsOpen (W k)
  covers : ∀ k, carrier H k ⊆ W k
  sep : Pairwise (Disjoint on fun k => closure (W k))
  protects : ∀ k a z, (Sum.elim T (Sum.elim A F) a).a z ∈ closure (W k) → allowed H k a z
  U : Fin n → Set (S q)
  patches : ∀ k, IsOpen (U k) ∧ H.u k ∈ U k ∧ U k ⊆ H.U k
  fibers : ∀ k (z : Foot q r), z.1 ∈ U k → (A (j k)).a z ∈ W k

theorem zones [CompactSpace M] : Nonempty (Zones H) := by
  obtain ⟨W,sep,h⟩ := neighborhoods H
  let := compactDisk r
  have shrink (k : Fin n) : ∃ U : Set (S q), (IsOpen U ∧ H.u k ∈ U ∧ U ⊆ H.U k) ∧
      ∀ z : Foot q r, z.1 ∈ U → (A (j k)).a z ∈ W k := by
    have sub : {H.u k} ×ˢ (univ : Set (D r)) ⊆ (A (j k)).a ⁻¹' W k := by
      rintro ⟨u,v⟩ ⟨hu,_⟩
      change u = H.u k at hu
      subst u
      exact (h k).2.1 (.inl (.inl ⟨v,rfl⟩))
    obtain ⟨U,V,ou,_,hu,hv,hs⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
      ((h k).1.preimage (A (j k)).embedding.continuous) sub
    exact ⟨U ∩ H.U k,⟨ou.inter (H.patches k).1,⟨hu rfl,(H.patches k).2.1⟩,inter_subset_right⟩,
      fun z hz => hs ⟨hz.1,hv (mem_univ _)⟩⟩
  choose U hu hf using shrink
  exact ⟨⟨W,fun k => (h k).1,fun k => (h k).2.1,sep,fun k => (h k).2.2,U,hu,hf⟩⟩

def protectedSet (T : I → Datum M q r) (F : K → Datum M q r) : Set M :=
  (⋃ a,range (T a).a) ∪ ⋃ a,range (F a).a

variable {H} (Z : Zones H)
include Z

omit [Finite I] [Finite J] [Finite K] in
lemma patchSeparation : Pairwise (Disjoint on fun k => closure (Z.U k)) :=
  fun k l h => (H.disjoint h).mono (closure_mono (Z.patches k).2.2)
    (closure_mono (Z.patches l).2.2)

omit [Finite I] [Finite J] [Finite K] in
lemma base (k : Fin n) : x (j k) ∉ closure (Z.U k) :=
  fun h => (H.patches k).2.2 (closure_mono (Z.patches k).2.2 h)

omit [Finite I] [Finite J] [Finite K] in
include H in
omit Z in
lemma oldSeparate {a : J} {b : I ⊕ J ⊕ K} (h : (.inr (.inl a) : I ⊕ J ⊕ K) ≠ b) :
    Disjoint (range (A a).a) (range (Sum.elim T (Sum.elim A F) b).a) :=
  (H.separated h).mono (fun _ ha => subset_closure ((H.L (.inr (.inl a))).inside ha))
    (fun _ hb => subset_closure ((H.L b).inside hb))

def changes (B : Fin n → Datum M q r)
    (off : ∀ k (z : Foot q r), z.1 ∉ Z.U k → (B k).a z = (A (j k)).a z)
    (inside : ∀ k (z : Foot q r), z.1 ∈ Z.U k → (B k).a z ∈ Z.W k)
    (away : ∀ k, Disjoint (range (B k).a) (range (T (i k)).a)) :
    Assembly.Changes A j Z.U (protectedSet T F) := by
  have clear (a : J) : Disjoint (range (A a).a) (protectedSet T F) := by
    apply Set.disjoint_left.mpr
    intro p hp hp'
    rcases hp' with h|h
    · obtain ⟨b,hb⟩ := mem_iUnion.mp h
      exact Set.disjoint_left.mp (oldSeparate (H := H) (a := a) (b := .inl b) (by simp)) hp hb
    obtain ⟨b,hb⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (oldSeparate (H := H) (a := a) (b := .inr (.inr b)) (by simp)) hp hb
  refine ⟨B,fun a b h => oldSeparate (H := H) (a := a) (b := .inr (.inl b)) (by simp [h]),
    fun _ _ h _ => patchSeparation Z h,off,?_,?_,clear,?_⟩
  · intro k a ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ ⟨w,hw⟩
    by_cases e : z.1 ∈ Z.U k
    · have h := Z.protects k (.inr (.inl a)) w (subset_closure (hw.symm ▸ inside k z e))
      simp [allowed,Ne.symm ne] at h
    rw [off k z e] at hw
    exact Set.disjoint_left.mp
      (oldSeparate (H := H) (a := j k) (b := .inr (.inl a)) (by simp [ne])) ⟨z,rfl⟩ ⟨w,hw⟩
  · intro k l ne
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
    exact Set.disjoint_left.mp (Z.sep ne) (subset_closure (inside k z hz))
      (subset_closure (he ▸ inside l w hw))
  · intro k
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,rfl⟩ hp
    by_cases e : z.1 ∈ Z.U k
    · rcases hp with h|h
      · obtain ⟨a,w,hw⟩ := mem_iUnion.mp h
        have ha := Z.protects k (.inl a) w (subset_closure (hw.symm ▸ inside k z e))
        simp [allowed] at ha
        subst a
        exact Set.disjoint_left.mp (away k) ⟨z,rfl⟩ ⟨w,hw⟩
      obtain ⟨a,w,hw⟩ := mem_iUnion.mp h
      have ha := Z.protects k (.inr (.inr a)) w (subset_closure (hw.symm ▸ inside k z e))
      simp [allowed] at ha
    exact Set.disjoint_left.mp (clear (j k)) ⟨z,(off k z e).symm⟩ hp

end Corridor

namespace Seam
open LevelCharts Filter SmoothManifolds.ModelData BandArcSpec
open JointTopology.Surgery.TraceCharts (Good)
open JointTopology.Surgery.TraceCharts.Prepared
variable {T : Datum M q r} (L : BandArcSpec.Collar T) (G : Germs T)
  {d : ℕ} {s : Set (Euclidean d)} {x : s}

def widenL (z : Band q r L.depth) : Band q r L.germ.width :=
  (z.1,⟨z.2.val,(neg_lt_neg L.small).trans z.2.property.1,z.2.property.2.trans L.small⟩)

def inward (z : Band q r L.depth) (h : z.2.val ≤ 0) : D q :=
  ⟨(1+z.2.val) • z.1.1.val,by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [z.2.property.1,L.small,L.germ.small.2]),
      mem_sphere_zero_iff_norm.mp z.1.1.property,mul_one]
    linarith⟩

def join (z : Band q r L.depth) : Outgoing T :=
  if h : 0 < z.2.val then
    keep T ⟨L.germ.radial (widenL L z), fun ⟨w,_,e⟩ =>
      (L.strip z.1 (widenL L z).2 h z.2.property.2.le).2 ⟨w,e⟩⟩
  else insertFace T (inward L z (le_of_not_gt h),z.1.2)

lemma negative (G : Germs T) (z : Band q r G.width) (h : z.2.val ≤ 0) :
    G.radial z ∈ range T.a := by
  have le : ‖(1+z.2.val) • z.1.2.val‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [z.2.property.1,G.small.2]),
      mem_sphere_zero_iff_norm.mp z.1.2.property,mul_one]
    linarith
  exact ⟨(z.1.1,⟨_,le⟩),(G.agrees z _ rfl).symm⟩

lemma common (z : Band q r L.depth) (h : z.2.val ≤ 0) (hw : -G.width < z.2.val) :
    G.radial (z.1,⟨z.2.val,hw,h.trans_lt G.small.1⟩) = L.germ.radial (widenL L z) := by
  have le : ‖(1+z.2.val) • z.1.2.val‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith [hw,G.small.2]),
      mem_sphere_zero_iff_norm.mp z.1.2.property,mul_one]
    linarith
  exact (G.agrees _ ⟨_,le⟩ rfl).trans (L.germ.agrees (widenL L z) ⟨_,le⟩ rfl).symm

lemma relation (z : Band q r L.depth) (w : Band q r G.width)
    (hw : -G.width < z.2.val) (e : G.radial w = L.germ.radial (widenL L z)) :
    corner T G w.1 (bend w.2.val) (outgoingMap T (join L z)) := by
  unfold join
  split
  next h =>
    have pos : 0 < w.2.val := by
      by_contra! hh
      exact (L.strip z.1 (widenL L z).2 h z.2.property.2.le).2 (e ▸ negative G w hh)
    exact .inl ⟨w.2,1,(max_eq_left pos.le).symm,by simp [bend,min_eq_right pos.le],
      congrArg (fun p => cylinder T (p,1)) e.symm⟩
  next h =>
    have le := le_of_not_gt h
    have ew := G.patch.1.injective (e.trans (common L G z le hw).symm)
    subst w
    exact .inr ⟨(inward L z le,edge z.1.2), by simp [inward,bend,min_eq_left le],
      by simp [edge,bend,max_eq_right le],rfl⟩

/-- A plot written in the selected collar also has smooth signed coordinates
in the collar chosen by an arbitrary presentation. -/
lemma transfer (f : s → Band q r L.depth) (hx : (f x).2.val = 0)
    (h : Good x (coords ∘ f)) :
    ∃ g : s → Band q r G.width, (g x).2.val = 0 ∧ Good x (coords ∘ g) ∧
      ∀ᶠ y in 𝓝 x, corner T G (g y).1 (bend (g y).2.val)
        (outgoingMap T (join L (f y))) := by
  classical
  let a := L.germ.radial ∘ widenL L ∘ f
  have ha : charts M.presentation s a x := (L.germ.patch.2 _ d s (widenL L ∘ f) x rfl).mp h
  have hw : -G.width < (f x).2.val := by rw [hx]; exact neg_lt_zero.mpr G.small.1
  have e := common L G (f x) hx.le hw
  let : Nonempty (Band q r G.width) := ⟨((f x).1,⟨_,hw,hx.le.trans_lt G.small.1⟩)⟩
  let g := Function.invFun G.radial ∘ a
  have he : G.radial ∘ g =ᶠ[𝓝 x] a := by
    filter_upwards [ha.1.eventually (G.patch.1.isOpen_range.eventually_mem
      (show a x ∈ range G.radial from ⟨_,e⟩))] with y hy
    exact Function.invFun_eq hy
  have eg := G.patch.1.injective (he.eq_of_nhds.trans e.symm)
  refine ⟨g, (congrArg (fun z => z.2.val) eg).trans hx,?_,?_⟩
  · exact (G.patch.2 _ d s g x rfl).mpr (CollarTransfer.chart_congr ha he.symm)
  have hc : ContinuousAt f x := band_cont h
  filter_upwards [he,(continuous_subtype_val.continuousAt.comp hc.snd).eventually
    (lt_mem_nhds hw)] with y hy hwy
  exact relation L G (f y) (g y) hwy hy

theorem plot (closed : ClosedSpace M) (f : s → Band q r L.depth) (h : Good x (coords ∘ f)) :
    outgoingPlots T G s (join L ∘ f) x := by
  have hc : ContinuousAt f x := band_cont h
  have ht : ContinuousAt (fun y => (f y).2.val) x :=
    continuous_subtype_val.continuousAt.comp hc.snd
  rcases lt_trichotomy (f x).2.val 0 with hx|hx|hx
  · let b := fun y => (leftDisk (f y),edge (f y).1.2)
    have ev : ∀ᶠ y in 𝓝 x, (f y).2.val < 0 := ht.eventually (gt_mem_nhds hx)
    have val (y) (hy : (f y).2.val < 0) :
        (leftDisk (f y)).val = scaled (f y) ∧ ‖(leftDisk (f y)).val‖ < 1 := by
      have hn : ‖scaled (f y)‖ < 1 := by
        rw [scaled,norm_smul,Real.norm_eq_abs,abs_of_pos
          (by linarith [(f y).2.property.1,L.small,L.germ.small.2]),
          mem_sphere_zero_iff_norm.mp (f y).1.1.property,mul_one]
        linarith
      simp only [leftDisk,dite_eq_left hn.le,hn,and_self]
    refine .inr (.inl ⟨b,(val x hx).2,?_,?_⟩)
    · have hv : Good x (fun y => scaled (f y)) :=
        germMap h (fun p => (1+p.2.2) • p.1) (by fun_prop)
      have hd : Good x (fun y => (leftDisk (f y)).val) :=
        germChange (ev.mono fun y hy => (val y hy).1.symm) hv
      exact germPair hd (germFst (germSnd h))
    filter_upwards [ev] with y hy
    change outgoingMap T (join L (f y)) = block T (b y)
    rw [join,dite_eq_right (not_lt.mpr hy.le)]
    exact congrArg (fun d => block T (d,edge (f y).1.2))
      (Subtype.ext (val y hy).1.symm)
  · obtain ⟨g,h0,hg,he⟩ := transfer L G f hx h
    let v := fun y => (g y).2.val
    let θ := fun y => if 0 ≤ v y then (0:ℝ) else Real.pi
    have polar (y) : ray |v y| (θ y) = (v y,0) ∧ ray |v y| (3/2*θ y) = bend (v y) ∧
        θ y ∈ Icc 0 Real.pi := by
      by_cases a : 0 ≤ v y
      · simp [θ,a,ray,bend,Real.pi_pos.le]
      · have b := le_of_not_ge a
        rw [show θ y = Real.pi from ite_eq_right a,ray_end]
        simp [ray,bend,max_eq_right b,min_eq_left b,abs_of_nonpos b,Real.pi_pos.le]
    have hv : Good x v := germSnd (germSnd hg)
    refine .inr (.inr (.inr (.inl ⟨Prod.fst ∘ g,fun y => |v y|,θ,
      germPair (germFst hg) (germFst (germSnd hg)),abs_eq_zero.mpr h0,?_,?_⟩)))
    · exact germChange (Eventually.of_forall fun y => (polar y).1.symm)
        (germMap hv (fun a => (a,(0:ℝ))) (by fun_prop))
    filter_upwards [he] with y hy
    refine ⟨⟨abs_nonneg _,abs_lt.mpr (g y).2.property⟩,(polar y).2.2,?_⟩
    rw [(polar y).2.1]
    exact hy
  · let a := L.germ.radial ∘ widenL L ∘ f
    have ha : charts M.presentation s a x := (L.germ.patch.2 _ d s (widenL L ∘ f) x rfl).mp h
    refine .inl ⟨fun y => (a y,1),fun _ =>
      (L.strip (f x).1 (widenL L (f x)).2 hx (f x).2.property.2.le).2,
      fun hb => False.elim ?_,⟨ha,?_⟩,?_⟩
    · rw [closed.2] at hb; exact hb
    · exact ⟨univ,isOpen_univ,mem_univ _,fun _ => (1:ℝ),contDiffOn_const,
        EventuallyEq.rfl⟩
    filter_upwards [ht.eventually (lt_mem_nhds hx)] with y hy
    change outgoingMap T (join L (f y)) = cylinder T (a y,1)
    rw [join,dite_eq_left hy]
    rfl


abbrev BallAt := {v : V (q+1) // ‖v‖ < 1 + L.depth}
abbrev Domain := BallAt L × S r

def outer (p : Domain L) : Prop := 1 - L.depth < ‖p.1.val‖

def polar (p : Domain L) (h : outer L p) : Band q r L.depth := by
  have hp : 0 < ‖p.1.val‖ := by unfold outer at h; linarith [L.small,L.germ.small.2]
  exact ((⟨‖p.1.val‖⁻¹ • p.1.val,mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne'])⟩,p.2),
    ⟨‖p.1.val‖-1,by unfold outer at h; constructor <;> linarith [p.1.property]⟩)

lemma recover (p : Domain L) (h : outer L p) : scaled (polar L p h) = p.1.val := by
  have hp : 0 < ‖p.1.val‖ := by unfold outer at h; linarith [L.small,L.germ.small.2]
  simp only [scaled,polar,show 1+(‖p.1.val‖-1) = ‖p.1.val‖ by ring,smul_inv_smul₀ hp.ne']

open scoped Classical in
def cap (p : Domain L) : Outgoing T :=
  if h : outer L p then join L (polar L p h)
  else insertFace T (⟨p.1.val,by unfold outer at h; linarith [L.pos]⟩,p.2)

lemma inner_eq (p : Domain L) (h : ‖p.1.val‖ ≤ 1) :
    cap L p = insertFace T (⟨p.1.val,h⟩,p.2) := by
  unfold cap
  split
  next ho =>
    have hn : ¬ 0 < (polar L p ho).2.val := by change ¬ 0 < ‖p.1.val‖-1; linarith
    rw [join,dite_eq_right hn]
    exact congrArg (fun v => insertFace T (v,p.2)) (Subtype.ext (recover L p ho))
  next => rfl

lemma outer_eq (p : Domain L) (h : 1 < ‖p.1.val‖) :
    ∃ z : Band q r L.depth, scaled z = p.1.val ∧ z.1.2 = p.2 ∧ 0 < z.2.val ∧
      outgoingMap T (cap L p) = cylinder T (L.germ.radial (widenL L z),1) := by
  have ho : outer L p := by unfold outer; linarith [L.pos]
  have hp : 0 < (polar L p ho).2.val := sub_pos.mpr h
  refine ⟨_,recover L p ho,rfl,hp,?_⟩
  rw [cap,dite_eq_left ho,join,dite_eq_left hp]
  rfl

lemma cross {p b : Domain L} (hp : 1 < ‖p.1.val‖) (hb : ‖b.1.val‖ ≤ 1) :
    cap L p ≠ cap L b := by
  obtain ⟨z,_,_,hz,ez⟩ := outer_eq L p hp
  rw [inner_eq L b hb]
  intro e
  have meet := (IndexGeometry.TOP08.Rounding.leg_intersection T _
    (⟨b.1.val,hb⟩,edge b.2)).mp (ez.symm.trans (congrArg (outgoingMap T) e))
  obtain ⟨w,hw,_⟩ := meet
  exact (L.strip z.1 (widenL L z).2 hz z.2.property.2.le).2 ⟨w,congrArg Prod.fst hw.symm⟩

theorem cap_injective : Function.Injective (cap L) := by
  intro p b e
  rcases le_or_gt ‖p.1.val‖ 1 with hp|hp <;> rcases le_or_gt ‖b.1.val‖ 1 with hb|hb
  · rw [inner_eq L p hp,inner_eq L b hb] at e
    have he := (IndexGeometry.TOP08.Rounding.trace_legs T).2.injective
      (show block T (⟨p.1.val,hp⟩,edge p.2) = block T (⟨b.1.val,hb⟩,edge b.2)
        from congrArg (outgoingMap T) e)
    exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.val) he))
      (Subtype.ext (congrArg (fun z => z.2.val) he))
  · exact (cross L hb hp e.symm).elim
  · exact (cross L hp hb e).elim
  obtain ⟨z,hz,ez,_,az⟩ := outer_eq L p hp
  obtain ⟨w,hw,ew,_,aw⟩ := outer_eq L b hb
  have eq := L.germ.patch.1.injective (congrArg Prod.fst
    ((IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
      (az.symm.trans ((congrArg (outgoingMap T) e).trans aw))))
  have eq' : z = w := Prod.ext (congrArg (@Prod.fst (RingFace q r) (Ioo (-L.germ.width) L.germ.width)) eq)
    (Subtype.ext (congrArg (fun a => a.2.val) eq))
  subst w
  exact Prod.ext (Subtype.ext (hz.symm.trans hw)) (ez.symm.trans ew)

/-- Smoothness includes the center, the whole free face and the signed seam,
in the actual charts of every rounded level. -/
theorem cap_plot (closed : ClosedSpace M) (P : Presentation T G) (f : s → Domain L)
    (h : Good x (fun y => ((f y).1.val,(f y).2.val))) :
    charts P.N.presentation s (P.level ∘ cap L ∘ f) x := by
  classical
  apply (P.levelAtlas _ d s (cap L ∘ f) x rfl).mp
  have hc := (germContinuous (germFst h)).norm
  by_cases hx : ‖(f x).1.val‖ < 1
  · let b (y : s) : D q := if e : ‖(f y).1.val‖ < 1 then ⟨(f y).1.val,e.le⟩ else center q
    have ev : ∀ᶠ y in 𝓝 x, ‖(f y).1.val‖ < 1 := hc.eventually (gt_mem_nhds hx)
    refine .inr (.inl ⟨fun y => (b y,edge (f y).2),?_,?_,?_⟩)
    · simpa only [b,dite_eq_left hx] using hx
    · apply germChange (f := fun y => ((f y).1.val,(f y).2.val)) _ h
      filter_upwards [ev] with y hy
      simp [b,hy,edge]
    filter_upwards [ev] with y hy
    change outgoingMap T (cap L (f y)) = block T (b y,edge (f y).2)
    rw [inner_eq L _ hy.le, show b y = ⟨_,hy.le⟩ from dite_eq_left hy]
    rfl
  have ho : outer L (f x) := by unfold outer; linarith [L.pos]
  have ev : ∀ᶠ y in 𝓝 x, outer L (f y) := hc.eventually (lt_mem_nhds ho)
  let g (y : s) := if e : outer L (f y) then polar L (f y) e else polar L (f x) ho
  have hv : Good x (scaled ∘ g) := by
    apply germChange _ (germFst h)
    filter_upwards [ev] with y hy
    simp only [Function.comp_apply,g,dite_eq_left hy,recover]
  let u := fun y => (⟨(g y).1.1.val,mem_sphere_zero_iff_norm.mp (g y).1.1.property⟩ :
    Sphere (q+1))
  have pos (y) : 0 < 1 + (g y).2.val := by
    linarith [(g y).2.property.1,L.small,L.germ.small.2]
  obtain ⟨hu,hr⟩ := (germPolar u _ pos).mp hv
  have ht : Good x (fun y => (g y).2.val) := by
    simpa using germMap hr (fun t => t-1) (by fun_prop)
  have hz : Good x (fun y => (g y).1.2.val) := by
    apply germChange _ (germSnd h)
    filter_upwards [ev] with y hy
    simp [g,hy,polar]
  apply LevelCharts.move _ (plot L G closed g (germPair hu (germPair hz ht)))
  filter_upwards [ev] with y hy
  simp [g,hy,cap]

lemma shell (p : Domain L) (h : 1 ≤ ‖p.1.val‖) :
    ∃ w : exterior T, w.val = L.germ.radial
        (widenL L (polar L p (show outer L p by unfold outer; linarith [L.pos]))) ∧
      cap L p = keep T w := by
  have ho : outer L p := by unfold outer; linarith [L.pos]
  rcases h.eq_or_lt with e|e
  · let z := polar L p ho
    have eq : z.2.val = 0 := sub_eq_zero.mpr e.symm
    refine ⟨lip T z.1,(L.germ.agrees (widenL L z) (edge z.1.2) ?_).symm,?_⟩
    · change z.1.2.val = (1+z.2.val) • z.1.2.val
      simp [eq]
    rw [inner_eq L p e.ge]
    have he : (⟨p.1.val,e.ge⟩ : D q) = edge z.1.1 := by
      apply Subtype.ext
      change p.1.val = z.1.1.val
      have he' : scaled z = p.1.val := recover L p ho
      simpa [scaled,eq] using he'.symm
    rw [he]
    exact (Quot.sound ⟨z.1,rfl,rfl⟩).symm
  · have hp : 0 < (polar L p ho).2.val := sub_pos.mpr e
    rw [cap,dite_eq_left ho,join,dite_eq_left hp]
    exact ⟨_,rfl,rfl⟩

theorem cap_continuous : Continuous (cap L) := by
  classical
  let X := {p : Domain L | ‖p.1.val‖ ≤ 1}
  let Y := {p : Domain L | 1 ≤ ‖p.1.val‖}
  have left : ContinuousOn (cap L) X := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hf : Continuous (insertFace T) := continuous_quot_mk.comp continuous_inr
    let b : X → D q × S r := fun p => (⟨p.val.1.val,p.property⟩,p.val.2)
    exact (hf.comp (show Continuous b by unfold b; fun_prop)).congr
      fun p => (inner_eq L p.val p.property).symm
  have right : ContinuousOn (cap L) Y := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hy (p : Y) : 1 ≤ ‖p.val.1.val‖ := p.property
    have ho (p : Y) : outer L p.val := by unfold outer; linarith [L.pos,hy p]
    let g := fun p : Y => widenL L (polar L p.val (ho p))
    have hg : Continuous g := by
      have hn (p : Y) : ‖p.val.1.val‖ ≠ 0 := by linarith [hy p]
      have cv : Continuous (fun p : Y => p.val.1.val) := continuous_subtype_val.fst.subtype_val
      exact (((cv.norm.inv₀ hn).smul cv).subtype_mk _ |>.prodMk continuous_subtype_val.snd).prodMk
        ((cv.norm.sub continuous_const).subtype_mk _)
    choose w hw he using fun p : Y => shell L p.val (hy p)
    have hc : Continuous w := continuous_induced_rng.mpr
      ((L.germ.patch.1.continuous.comp hg).congr fun p => (hw p).symm)
    have hk : Continuous (keep T) := continuous_quot_mk.comp continuous_inl
    exact (hk.comp hc).congr (fun p => (he p).symm)
  have total : X ∪ Y = univ := Set.eq_univ_of_forall fun p => le_total ‖p.1.val‖ 1
  rw [← continuousOn_univ,← total]
  exact left.union_of_isClosed right (isClosed_le continuous_fst.subtype_val.norm continuous_const)
    (isClosed_le continuous_const continuous_fst.subtype_val.norm)

variable {L}
def scale (L : BandArcSpec.Collar T) {a : ℝ} (ha : a ∈ Ioo 0 L.depth) (z : S r)
    (v : D q) : Domain L :=
  (⟨(1+a) • v.val,by
    rw [norm_smul,Real.norm_of_nonneg (by linarith [ha.1] : 0 ≤ 1+a)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [ha.1]) v.property)
      (by linarith [ha.2])⟩,z)

theorem disk (closed : ClosedSpace M) (P : Presentation T G)
    {a : ℝ} (ha : a ∈ Ioo 0 L.depth) (z : S r) :
    let b := P.level ∘ cap L ∘ scale L ha z
    Topology.IsEmbedding b ∧
      (∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → D q) (x : s),
        Good x (fun y => (f y).val) → charts P.N.presentation s (b ∘ f) x) ∧
      (∀ v : S q, ∃ w : exterior T, w.val = BandArcs.point L v z a ⟨ha.1.le,ha.2.le⟩ ∧
        b (edge v) = P.level (keep T w)) ∧
      ∀ (v : D q) (w : exterior T), b v = P.level (keep T w) →
        w.val ∈ annulus L z a := by
  intro b
  have hp : 0 < 1+a := by linarith [ha.1]
  have norm (v : D q) : ‖(scale L ha z v).1.val‖ = (1+a)*‖v.val‖ :=
    (norm_smul _ _).trans (by rw [Real.norm_of_nonneg hp.le])
  refine ⟨?_,?_,?_,?_⟩
  · let := compactDisk q
    apply Continuous.isClosedEmbedding _ _ |>.isEmbedding
    · exact P.level.continuous.comp ((cap_continuous L).comp (by unfold scale; fun_prop))
    · intro u v e
      exact Subtype.ext (smul_right_injective _ hp.ne' (congrArg (fun p => p.1.val)
        (cap_injective L (P.level.injective e))))
  · intro d s f x h
    exact cap_plot L G closed P (scale L ha z ∘ f)
      (germMap h (fun v => ((1+a) • v,z.val)) (by fun_prop))
  · intro v
    have hn : ‖(scale L ha z (edge v)).1.val‖ = 1+a := by
      rw [norm,show ‖(edge v).val‖ = 1 from mem_sphere_zero_iff_norm.mp v.property,mul_one]
    obtain ⟨w,hw,he⟩ := shell L (scale L ha z (edge v)) (by linarith [ha.1])
    refine ⟨w,hw.trans ?_,congrArg P.level he⟩
    apply congrArg L.germ.radial
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (Subtype.ext ?_)
    · change ‖(scale L ha z (edge v)).1.val‖⁻¹ • ((1+a) • v.val) = v.val
      rw [hn,inv_smul_smul₀ hp.ne']
    · change ‖(scale L ha z (edge v)).1.val‖-1 = a
      rw [hn]; ring
  intro v w e
  have he : cap L (scale L ha z v) = keep T w := P.level.injective e
  let p := scale L ha z v
  rcases le_or_gt ‖p.1.val‖ 1 with h|h
  · rw [inner_eq L p h] at he
    obtain ⟨u,hu,eu⟩ := (IndexGeometry.TOP08.Rounding.leg_intersection T (w.val,1)
      (⟨p.1.val,h⟩,edge z)).mp (congrArg (outgoingMap T) he.symm)
    refine ⟨u.1,BandArcs.coord L 0 ⟨le_rfl,L.pos.le⟩,⟨le_rfl,ha.1.le⟩,?_⟩
    have ez : u.2 = edge z := (congrArg Prod.snd eu).symm
    exact (congrArg Prod.fst hu).trans ((congrArg (fun v => T.a (u.1,v)) ez).trans
      (BandArcs.zeroPoint L _ _ _).symm)
  obtain ⟨u,hu,uz,hs,eq⟩ := outer_eq L p h
  rw [show cap L p = keep T w from he] at eq
  have ew := congrArg Prod.fst ((IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
    (show cylinder T (w.val,1) = _ from eq))
  have hn := congrArg Norm.norm hu
  have pos : 0 < 1 + u.2.val := by linarith
  rw [scaled,norm_smul,Real.norm_of_nonneg pos.le,mem_sphere_zero_iff_norm.mp u.1.1.property,
    mul_one,norm] at hn
  have le := mul_le_of_le_one_right hp.le v.property
  refine ⟨u.1.1,(widenL L u).2,⟨hs.le,?_⟩,?_⟩
  · change u.2.val ≤ a; linarith
  · change u.1.2 = z at uz
    rw [← uz]
    exact ew

end Seam

namespace Assembly
variable {n : ℕ} {I J K : Type} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {j : Fin n → J} {U : Fin n → Set (S q)}
  (C : Changes A j U (Corridor.protectedSet T F))

theorem family
    (sep : let D := Sum.elim T (Sum.elim A F)
           Pairwise fun a b => Disjoint (range (D a).a) (range (D b).a))
    (s : Set (Fin n)) :
    let D := Sum.elim T (Sum.elim (C.partialSum s) F)
    Pairwise fun a b => Disjoint (range (D a).a) (range (D b).a) := by
  have atT (a : J) (b : I) :
      Disjoint (range (C.partialSum s a).a) (range (T b).a) :=
    (C.avoids s a).mono_right fun _ h => Or.inl (mem_iUnion.mpr ⟨b,h⟩)
  have atF (a : J) (b : K) :
      Disjoint (range (C.partialSum s a).a) (range (F b).a) :=
    (C.avoids s a).mono_right fun _ h => Or.inr (mem_iUnion.mpr ⟨b,h⟩)
  intro D a b h
  rcases a with a|a|a <;> rcases b with b|b|b
  · exact sep (i := .inl a) (j := .inl b) h
  · exact (atT b a).symm
  · exact sep (i := .inl a) (j := .inr (.inr b)) h
  · exact atT a b
  · exact C.disjoint s (fun e => h (by rw [e]))
  · exact atF a b
  · exact sep (i := .inr (.inr a)) (j := .inl b) h
  · exact (atF b a).symm
  · exact sep (i := .inr (.inr a)) (j := .inr (.inr b)) h

theorem before (s : Set (Fin n)) (k : Fin n) (hk : k ∉ s) (z : Foot q r)
    (hz : z.1 ∈ closure (U k)) :
    (C.partialSum s (j k)).a z = (A (j k)).a z := by
  apply C.offPatch
  intro l hl e h
  have ne : l ≠ k := fun h => hk (h ▸ hl)
  exact Set.disjoint_left.mp (C.sep l k ne e) (subset_closure h) hz

theorem afterInsert (s : Set (Fin n)) (k : Fin n) (hk : k ∉ s) (z : Foot q r)
    (hz : z.1 ∈ closure (U k)) :
    (C.partialSum (insert k s) (j k)).a z = (C.B k).a z := by
  by_cases h : z.1 ∈ U k
  · exact C.onPatch _ (mem_insert k s) rfl z h
  exact (C.stable s z (.inr h)).trans ((before C s k hk z hz).trans (C.off k z h).symm)

end Assembly

namespace Corridor
variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} (Z : Zones H)
  (C : Assembly.Changes A j Z.U (protectedSet T F))
  (inside : ∀ k (z : Foot q r), z.1 ∈ Z.U k → (C.B k).a z ∈ Z.W k)

include inside in
lemma fixed (s : Set (Fin n)) (k : Fin n) :
    Disjoint (closure (Z.W k))
      ((⋃ a, range (F a).a) ∪ (⋃ a ≠ i k, range (T a).a) ∪
        (⋃ a ≠ j k, range (C.partialSum s a).a)) := by
  apply Set.disjoint_left.mpr
  intro p hp hf
  rcases hf with (hf|ht)|hb
  · obtain ⟨a,z,rfl⟩ := mem_iUnion.mp hf
    have h := Z.protects k (.inr (.inr a)) z hp
    simp [allowed] at h
  · obtain ⟨a,h⟩ := mem_iUnion.mp ht
    obtain ⟨ne,z,rfl⟩ := mem_iUnion.mp h
    have h := Z.protects k (.inl a) z hp
    simp [allowed,ne] at h
  obtain ⟨a,h⟩ := mem_iUnion.mp hb
  obtain ⟨ne,z,rfl⟩ := mem_iUnion.mp h
  change C.map s a z ∈ closure (Z.W k) at hp
  rcases C.casesMap s a z with e|⟨l,_,e,hz,he⟩
  · rw [e] at hp
    have h := Z.protects k (.inr (.inl a)) z hp
    simp [allowed,ne] at h
  rw [he] at hp
  exact Set.disjoint_left.mp (Z.sep (show k ≠ l by rintro rfl; exact ne e.symm))
    hp (subset_closure (inside l z hz))

include inside in
lemma sourceContact (s : Set (Fin n)) (k : Fin n) (z : Foot q r)
    (h : (C.partialSum s (j k)).a z ∈ closure (Z.W k)) : z.1 ∈ H.U k := by
  change C.map s (j k) z ∈ closure (Z.W k) at h
  rcases C.casesMap s (j k) z with e|⟨l,_,_,hz,he⟩
  · rw [e] at h
    have g := Z.protects k (.inr (.inl (j k))) z h
    simpa [allowed] using g
  by_cases eq : k = l
  · subst l; exact (Z.patches k).2.2 hz
  rw [he] at h
  exact (Set.disjoint_left.mp (Z.sep eq) h (subset_closure (inside l z hz))).elim

end Corridor

namespace Seam
open LevelCharts Filter SmoothManifolds.ModelData BandArcSpec Topology
open JointTopology.Surgery.TraceCharts (Good)
open JointTopology.Surgery.TraceCharts.Prepared
variable {T : Datum M q r} (L : BandArcSpec.Collar T) (G : Germs T)
  {d : ℕ} {s : Set (Euclidean d)} {x : s}

lemma atTop {b : Outgoing T} {p : M × unitInterval}
    (e : outgoingMap T b = cylinder T p) :
    p.2 = 1 ∧ p.1 ∈ exterior T ∧ ∃ a : exterior T, a.val = p.1 ∧ b = keep T a := by
  induction b using Quot.inductionOn with
  | h b =>
    rcases b with a|⟨v,w⟩
    · have he := (IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
        (show cylinder T (a.val,1) = cylinder T p from e)
      subst p
      exact ⟨rfl,a.property,a,rfl,rfl⟩
    obtain ⟨z,hz,hv⟩ := (IndexGeometry.TOP08.Rounding.leg_intersection T p (v,edge w)).mp e.symm
    subst p
    have ew : z.2 = edge w := (congrArg Prod.snd hv).symm
    have eq : (lip T (z.1,w)).val = T.a z := congrArg T.a (Prod.ext rfl ew.symm)
    refine ⟨rfl,eq ▸ (lip T (z.1,w)).property,lip T (z.1,w),eq,?_⟩
    apply (IndexGeometry.TOP08.Rounding.outgoing_closed T).injective
    exact e.trans (congrArg (fun t => cylinder T (t,1)) eq.symm)

lemma atFace {b : Outgoing T} {p : D q × D r}
    (e : outgoingMap T b = block T p) :
    ∃ z : S r, p.2 = edge z ∧ b = insertFace T (p.1,z) := by
  induction b using Quot.inductionOn with
  | h b =>
    rcases b with a|⟨v,w⟩
    · obtain ⟨z,hz,hp⟩ := (IndexGeometry.TOP08.Rounding.leg_intersection T (a.val,1) p).mp e
      subst p
      have hn : ‖z.2.val‖ = 1 := by
        apply le_antisymm z.2.property
        exact le_of_not_gt fun h => a.property ⟨z,h,congrArg Prod.fst hz.symm⟩
      let w : S r := ⟨z.2.val,mem_sphere_zero_iff_norm.mpr hn⟩
      exact ⟨w,rfl,IndexGeometry.TOP08.Rounding.cross T a (edge z.1,w) e⟩
    have he := (IndexGeometry.TOP08.Rounding.trace_legs T).2.injective
      (show block T (v,edge w) = block T p from e)
    subst p
    exact ⟨w,rfl,rfl⟩

lemma sign_of_exterior (w : Band q r G.width) (h : G.radial w ∈ exterior T) : 0 ≤ w.2.val := by
  by_contra! e
  have hn : ‖(1+w.2.val) • w.1.2.val‖ < 1 := by
    rw [IndexGeometry.TOP08.Rounding.scaled_norm _ (by linarith [G.small.2,w.2.property.1])]
    linarith
  exact h ⟨(w.1.1,⟨_,hn.le⟩),hn,(G.agrees w _ rfl).symm⟩

/-- Only the forward implication is needed for arbitrary germs, whose full
positive radial patch need not be disjoint from the attaching footprint. -/
lemma upperGraph (z : RingFace q r) (u : Plane)
    (hu : IndexGeometry.TOP08.Rounding.box G u) (b : Outgoing T)
    (hc : corner T G z u (outgoingMap T b)) : u.1-u.2 = |u.1+u.2| := by
  rcases hc with ⟨v,t,hv,ht,he⟩|⟨p,hx,hy,he⟩
  · obtain ⟨ht',h,_⟩ := atTop (p := (G.radial (z,v),t)) he
    have hp : 0 ≤ v.val := sign_of_exterior G (z,v) h
    have et : t.val = 1 := congrArg Subtype.val ht'
    have hz : u.2 = 0 := by linarith
    rw [hz,sub_zero,add_zero,← hv,abs_of_nonneg hp]
  obtain ⟨w,hw,_⟩ := atFace he
  have hn : ‖p.2.val‖ = 1 := by rw [hw]; exact mem_sphere_zero_iff_norm.mp w.property
  have hm := p.1.property
  rw [hy, IndexGeometry.TOP08.Rounding.scaled_norm _ (by linarith [G.small.2,hu.1.1])] at hn
  rw [hx, IndexGeometry.TOP08.Rounding.scaled_norm _ (by linarith [G.small.2,hu.2.1])] at hm
  rw [abs_of_nonpos (by linarith)]
  linarith

lemma readSign {b : s → Outgoing T}
    (h : sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner T G)
      s (outgoingMap T ∘ b) x) :
    ∃ g : s → Band q r G.width, (g x).2.val = 0 ∧ Good x (coords ∘ g) ∧
      ∀ᶠ y in 𝓝 x, corner T G (g y).1 (bend (g y).2.val) (outgoingMap T (b y)) := by
  obtain ⟨z,a,t,hz,ha,hp,he⟩ := h
  let v := fun y => (ray (a y) (t y)).1
  have hv : Good x v := germFst (f := fun y => ray (a y) (t y)) hp
  have h0 : v x = 0 := by simp [v,ray,ha]
  have hx : v x ∈ Ioo (-G.width) G.width := by simp [h0,G.small.1]
  let w := fun y => if h : v y ∈ Ioo (-G.width) G.width then
    (⟨v y,h⟩ : Ioo (-G.width) G.width) else ⟨v x,hx⟩
  have ew : ∀ᶠ y in 𝓝 x, (w y).val = v y := by
    filter_upwards [(germContinuous hv).eventually (isOpen_Ioo.eventually_mem hx)] with y hy
    simp only [w,dite_eq_left hy]
  have hpair : Good x (fun y => ((z y).1.val,(z y).2.val)) := hz
  refine ⟨fun y => (z y,w y),ew.self_of_nhds.trans h0,
    germPair (germFst hpair) (germPair (germSnd hpair) (germChange (EventuallyEq.symm ew) hv)),?_⟩
  filter_upwards [ew,he] with y hy h
  have bd (c : ℝ) (hc : |c| ≤ 1) : a y * c ∈ Ioo (-G.width) G.width := by
    apply abs_lt.mp
    rw [abs_mul,abs_of_nonneg h.1.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right h.1.1 hc) h.1.2
  have hg := upperGraph G (z y) (ray (a y) (3/2*t y))
    ⟨bd _ (Real.abs_cos_le_one _),bd _ (Real.abs_sin_le_one _)⟩ (b y) h.2.2
  change corner T G (z y) (bend (w y).val) _
  rw [hy,show bend (v y) = _ from signed_ray h.1.1 h.2.1 hg]
  exact h.2.2

def radialBand := L.germ.radial ∘ widenL L

lemma radial_open : IsOpenEmbedding (radialBand L) := by
  apply L.germ.patch.1.comp
  have hw : IsOpenEmbedding (fun t : Ioo (-L.depth) L.depth =>
      (⟨t.val,(neg_lt_neg L.small).trans t.property.1,t.property.2.trans L.small⟩ :
        Ioo (-L.germ.width) L.germ.width)) := by
    apply IsOpenEmbedding.of_comp _ (isOpen_Ioo (a := -L.germ.width)
      (b := L.germ.width)).isOpenEmbedding_subtypeVal
    exact (isOpen_Ioo (a := -L.depth) (b := L.depth)).isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.id.prodMap hw

lemma scale_norm (z : Band q r L.depth) : ‖scaled z‖ = 1 + z.2.val :=
  IndexGeometry.TOP08.Rounding.scaled_norm _ (by linarith [L.small,L.germ.small.2,z.2.property.1])

def pack (z : Band q r L.depth) : Domain L :=
  (⟨scaled z,by rw [scale_norm L]; exact add_lt_add_right z.2.property.2 _⟩,z.1.2)

lemma pack_continuous : Continuous (pack L) := by
  unfold pack scaled
  fun_prop

lemma cap_pack (z : Band q r L.depth) : cap L (pack L z) = join L z := by
  have ho : outer L (pack L z) := by
    change 1 - L.depth < ‖scaled z‖
    rw [scale_norm L]; linarith [z.2.property.1]
  have eq : polar L (pack L z) ho = z := by
    have hp : 0 < 1 + z.2.val := by linarith [L.small,L.germ.small.2,z.2.property.1]
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (Subtype.ext ?_)
    · change ‖scaled z‖⁻¹ • scaled z = z.1.1.val
      rw [scale_norm L,scaled,inv_smul_smul₀ hp.ne']
    change ‖scaled z‖ - 1 = z.2.val
    rw [scale_norm L]; ring
  rw [cap,dite_eq_left ho,eq]

lemma cap_old (z : Band q r L.depth) (w : exterior T) (e : radialBand L z = w.val) :
    cap L (pack L z) = keep T w := by
  have hn := sign_of_exterior L.germ (widenL L z) (show radialBand L z ∈ exterior T from
    e.symm ▸ w.property)
  change 0 ≤ z.2.val at hn
  rw [cap_pack,join]
  split
  next => exact congrArg (keep T) (Subtype.ext e)
  next h =>
    have hz := hn.antisymm (le_of_not_gt h)
    have hw : w = lip T z.1 := by
      apply Subtype.ext
      exact e.symm.trans (L.germ.agrees (widenL L z) (edge z.1.2) (by
        change z.1.2.val = (1+z.2.val) • z.1.2.val
        simp [← hz]))
    have hd : inward L z (le_of_not_gt h) = edge z.1.1 := by
      apply Subtype.ext
      simp [inward,edge,← hz]
    rw [hw,hd]
    exact (Quot.sound ⟨z.1,rfl,rfl⟩).symm

lemma old_coordinates {p : Domain L} {w : exterior T} (e : cap L p = keep T w) :
    ∃ z, pack L z = p ∧ radialBand L z = w.val := by
  have hn : 1 ≤ ‖p.1.val‖ := by
    by_contra! h
    rw [inner_eq L p h.le] at e
    obtain ⟨u,_,hu⟩ := (IndexGeometry.TOP08.Rounding.leg_intersection T (w.val,1)
      (⟨p.1.val,h.le⟩,edge p.2)).mp (congrArg (outgoingMap T) e.symm)
    have eq : p.1.val = u.1.val := congrArg (fun z => z.1.val) hu
    exact (mem_sphere_zero_iff_norm.mp u.1.property).not_lt (eq ▸ h)
  obtain ⟨a,ha,he⟩ := shell L p hn
  have ew := (IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
    (show cylinder T (a.val,1) = cylinder T (w.val,1) from congrArg (outgoingMap T) (he.symm.trans e))
  have ho : outer L p := by unfold outer; linarith [L.pos]
  exact ⟨polar L p ho,Prod.ext (Subtype.ext (recover L p ho)) rfl,ha.symm.trans
    (congrArg Prod.fst ew)⟩

def fromFace (v : D q × S r) : Domain L :=
  (⟨v.1.val,by linarith [v.1.property,L.pos]⟩,v.2)

theorem cap_open : IsOpenEmbedding (cap L) := by
  have op : IsOpenMap (cap L) := by
    intro U hU
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    rw [isOpen_sum_iff]
    change IsOpen (keep T ⁻¹' (cap L '' U)) ∧ IsOpen (insertFace T ⁻¹' (cap L '' U))
    constructor
    · have eq : keep T ⁻¹' (cap L '' U) =
          Subtype.val ⁻¹' (radialBand L '' (pack L ⁻¹' U)) := by
        ext w
        constructor
        · rintro ⟨p,hp,e⟩
          obtain ⟨z,rfl,hz⟩ := old_coordinates L e
          exact ⟨z,hp,hz⟩
        rintro ⟨z,hz,e⟩
        exact ⟨_,hz,cap_old L z w e⟩
      rw [eq]
      exact ((radial_open L).isOpenMap _ (hU.preimage (pack_continuous L))).preimage
        continuous_subtype_val
    have eq : insertFace T ⁻¹' (cap L '' U) = fromFace L ⁻¹' U := by
      ext v
      have he : cap L (fromFace L v) = insertFace T v := inner_eq L (fromFace L v) v.1.property
      change insertFace T v ∈ cap L '' U ↔ fromFace L v ∈ U
      rw [← he]
      exact ⟨fun ⟨p,hp,e⟩ => (cap_injective L e) ▸ hp,fun h => ⟨_,h,rfl⟩⟩
    rw [eq]
    exact hU.preimage (by unfold fromFace; fun_prop)
  exact IsOpenEmbedding.of_continuous_injective_isOpenMap (cap_continuous L)
    (cap_injective L) op

lemma readRadial {a : s → M} (h : charts M.presentation s a x)
    (hx : a x ∈ range (radialBand L)) :
    ∃ f : s → Band q r L.depth, Good x (coords ∘ f) ∧ radialBand L ∘ f =ᶠ[𝓝 x] a := by
  classical
  let : Nonempty (Band q r L.depth) := ⟨hx.choose⟩
  let f := Function.invFun (radialBand L) ∘ a
  have eq : radialBand L ∘ f =ᶠ[𝓝 x] a := by
    filter_upwards [h.1.eventually ((radial_open L).isOpen_range.eventually_mem hx)] with y hy
    exact Function.invFun_eq hy
  exact ⟨f,(L.germ.patch.2 _ d s (widenL L ∘ f) x rfl).mpr
    (CollarTransfer.chart_congr h eq.symm),eq⟩

def values (p : Domain L) := (p.1.val,p.2.val)

lemma packGood {g : s → Band q r L.depth} {f : s → Domain L}
    (h : Good x (coords ∘ g)) (e : pack L ∘ g =ᶠ[𝓝 x] f) :
    Good x (values L ∘ f) :=
  germChange (e.fun_comp (values L)) (germMap h
    (fun v => ((1+v.2.2) • v.1,v.2.1)) (by fun_prop))

lemma sector_inverse {f : s → Domain L}
    (h : sector (ambient (fun z => (z.1.val,z.2.val))) (3/2) G.width (corner T G)
      s (outgoingMap T ∘ cap L ∘ f) x) : Good x (values L ∘ f) := by
  obtain ⟨g,hg,hs,he⟩ := readSign G h
  let a := G.radial ∘ g
  have ha : charts M.presentation s a x := (G.patch.2 _ d s g x rfl).mp hs
  let p : Band q r L.depth := ((g x).1,⟨0,neg_lt_zero.mpr L.pos,L.pos⟩)
  have hp : -G.width < p.2.val := neg_lt_zero.mpr G.small.1
  have ep : radialBand L p = a x := by
    have e := (common L G p le_rfl hp).symm
    exact e.trans (congrArg G.radial (Prod.ext rfl (Subtype.ext hg.symm)))
  obtain ⟨w,hw,ew⟩ := readRadial L ha ⟨p,ep⟩
  have eq := (radial_open L).injective (ew.eq_of_nhds.trans ep.symm)
  have lim : ContinuousAt (fun y => (w y).2.val) x :=
    continuous_subtype_val.continuousAt.comp (band_cont hw).snd
  have ht : -G.width < (w x).2.val := by rw [show w x = p from eq]; exact hp
  apply packGood L hw
  filter_upwards [lim.eventually (lt_mem_nhds ht),he,ew] with y hy h₁ h₂
  apply cap_injective L
  rw [Function.comp_apply,cap_pack]
  apply (IndexGeometry.TOP08.Rounding.outgoing_closed T).injective
  exact IndexGeometry.TOP08.Rounding.corner_unique G (relation L G _ _ hy h₂.symm) h₁

theorem cap_inverse (closed : ClosedSpace M) {f : s → Domain L}
    (h : outgoingPlots T G s (cap L ∘ f) x) : Good x (values L ∘ f) := by
  rcases h with ⟨g,_,_,hg,eg⟩|⟨g,_,hg,eg⟩|⟨g,u,hg,_,_,he⟩|h|⟨_,g,_⟩
  · obtain ⟨w,hw,ew⟩ := (atTop (b := cap L (f x)) (p := g x) eg.eq_of_nhds).2.2
    obtain ⟨z,_,hz⟩ := old_coordinates L ew
    obtain ⟨k,hk,ek⟩ := readRadial L hg.1 ⟨z,hz.trans hw⟩
    apply packGood L hk
    filter_upwards [ek,eg] with y hy he
    obtain ⟨a,ha,ea⟩ := (atTop (b := cap L (f y)) (p := g y) he).2.2
    exact cap_injective L ((cap_old L (k y) a (hy.trans ha.symm)).trans ea.symm)
  · apply germChange (f := fun y => ((g y).1.val,(g y).2.val)) _ hg
    filter_upwards [eg] with y he
    obtain ⟨z,hz,ez⟩ := atFace (b := cap L (f y)) (p := g y) he
    have ey : f y = fromFace L ((g y).1,z) :=
      cap_injective L (ez.trans (inner_eq L (fromFace L ((g y).1,z)) (g y).1.property).symm)
    change ((g y).1.val,(g y).2.val) = values L (f y)
    rw [ey,hz]
    rfl
  · rcases he.self_of_nhds with ⟨v,_,e⟩|⟨b,_,e⟩
    · exact ((atTop (b := cap L (f x)) (p := (T.a (g x),v)) e).2.1 ⟨g x,hg,rfl⟩).elim
    obtain ⟨z,hz,_⟩ := atFace (b := cap L (f x)) (p := (b,(g x).2)) e
    change (g x).2 = edge z at hz
    rw [hz] at hg
    exact ((mem_sphere_zero_iff_norm.mp z.property).not_lt hg).elim
  · exact sector_inverse L G h
  · have hb : G.side.incl (g x) ∈ M.model.boundary M := G.full ▸ mem_range_self _
    rw [closed.2] at hb
    exact hb.elim

theorem cap_chart (closed : ClosedSpace M) (P : Presentation T G) :
    openProduct (ambient (values L)) (charts P.N.presentation) (P.level ∘ cap L) :=
  ⟨P.level.isOpenEmbedding.comp (cap_open L), fun _ _ _ f x _ =>
    ⟨cap_plot L G closed P f, fun h => cap_inverse L G closed
      ((P.levelAtlas _ _ _ (cap L ∘ f) x rfl).mpr h)⟩⟩

end Seam

namespace Exterior
open Topology Filter SmoothManifolds.ModelData
open scoped Manifold ContDiff
variable {N : Space} {X : Type} [TopologicalSpace X]

lemma regular_transition {a : X → M} {b : X → N} (ha : IsOpenEmbedding a)
    (smooth : ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → X) (x : s),
      charts M.presentation s (a ∘ f) x → charts N.presentation s (b ∘ f) x)
    (u : M → N) (e : ∀ z, u (a z) = b z) :
    ContMDiffOn M.model N.model ∞ u (range a) := by
  classical
  rintro _ ⟨z,rfl⟩
  apply ContMDiffAt.contMDiffWithinAt
  apply IndexGeometry.TOP08.Rounding.smooth_of_testing
  intro d s f x hx h
  let : Nonempty X := ⟨z⟩
  let g := Function.invFun a ∘ f
  have he : a ∘ g =ᶠ[𝓝 x] f := by
    filter_upwards [h.1.eventually (ha.isOpen_range.eventually_mem
      (show f x ∈ range a from ⟨z,hx.symm⟩))] with y hy
    exact Function.invFun_eq hy
  apply CollarTransfer.chart_congr (smooth s g x (CollarTransfer.chart_congr h he.symm))
  filter_upwards [he] with y hy
  exact (e (g y)).symm.trans (congrArg u hy)

theorem transition [Nonempty X] {a : X → M} {b : X → N}
    (ha : IsOpenEmbedding a) (hb : IsOpenEmbedding b)
    (smooth : ∀ {d : ℕ} (s : Set (Euclidean d)) (f : s → X) (x : s),
      charts M.presentation s (a ∘ f) x ↔ charts N.presentation s (b ∘ f) x) :
    ∃ e : PartialDiffeomorph M.model N.model M N ∞,
      e.source = range a ∧ e.target = range b ∧ ∀ z, e (a z) = b z := by
  let u := b ∘ Function.invFun a
  let v := a ∘ Function.invFun b
  have hu (z) : u (a z) = b z := congrArg b (Function.leftInverse_invFun ha.injective z)
  have hv (z) : v (b z) = a z := congrArg a (Function.leftInverse_invFun hb.injective z)
  let e : PartialDiffeomorph M.model N.model M N ∞ := {
    toFun := u
    invFun := v
    source := range a
    target := range b
    map_source' := by rintro _ ⟨z,rfl⟩; exact ⟨z,(hu z).symm⟩
    map_target' := by rintro _ ⟨z,rfl⟩; exact ⟨z,(hv z).symm⟩
    left_inv' := by rintro _ ⟨z,rfl⟩; rw [hu,hv]
    right_inv' := by rintro _ ⟨z,rfl⟩; rw [hv,hu]
    open_source := ha.isOpen_range
    open_target := hb.isOpen_range
    contMDiffOn_toFun := regular_transition ha (fun s f x => (smooth s f x).mp) u hu
    contMDiffOn_invFun := regular_transition hb (fun s f x => (smooth s f x).mpr) v hv }
  exact ⟨e,rfl,rfl,hu⟩

variable {T : Datum M q r} {G : Germs T} (P : Presentation T G)

lemma old_open (T : Datum M q r) : IsOpenEmbedding (LevelCharts.old T) := by
  have op : IsOpenMap (LevelCharts.old T) := by
    intro U hU
    apply isQuotientMap_quot_mk.isCoinducing.isOpen_preimage.mp
    rw [isOpen_sum_iff]
    change IsOpen (keep T ⁻¹' (LevelCharts.old T '' U)) ∧
      IsOpen (insertFace T ⁻¹' (LevelCharts.old T '' U))
    have eq : keep T ⁻¹' (LevelCharts.old T '' U) = Subtype.val ⁻¹' (Subtype.val '' U) := by
      ext w
      constructor
      · rintro ⟨p,hp,e⟩
        have he := (IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
          (show cylinder T (p.val,1) = cylinder T (w.val,1) from congrArg (outgoingMap T) e)
        exact ⟨p,hp,congrArg Prod.fst he⟩
      rintro ⟨p,hp,e⟩
      exact ⟨p,hp,congrArg (keep T) (Subtype.ext e)⟩
    have no : insertFace T ⁻¹' (LevelCharts.old T '' U) = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro z ⟨p,_,e⟩
      obtain ⟨w,hw,_⟩ := (IndexGeometry.TOP08.Rounding.leg_intersection T (p.val,1)
        (z.1,edge z.2)).mp (congrArg (outgoingMap T) e)
      exact p.property ⟨w,congrArg Prod.fst hw.symm⟩
    rw [eq,no]
    let := compactDisk r
    have ho := (isCompact_range T.embedding.continuous).isClosed.isOpen_compl
    exact ⟨(ho.isOpenEmbedding_subtypeVal.isOpenMap U hU).preimage continuous_subtype_val,
      isOpen_empty⟩
  apply IsOpenEmbedding.of_continuous_injective_isOpenMap _ _ op
  · exact (show Continuous (keep T) from continuous_quot_mk.comp continuous_inl).comp
      (continuous_subtype_val.subtype_mk _)
  intro p w e
  have he := (IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
    (show cylinder T (p.val,1) = cylinder T (w.val,1) from congrArg (outgoingMap T) e)
  exact Subtype.ext (congrArg Prod.fst he)

theorem old_diffeo [Nonempty ↥(range T.a)ᶜ] :
    ∃ e : PartialDiffeomorph M.model P.N.model M P.N ∞,
      e.source = (range T.a)ᶜ ∧ e.target = range (P.level ∘ LevelCharts.old T) ∧
      ∀ z : ↥(range T.a)ᶜ, e z.val = P.level (LevelCharts.old T z) := by
  let := compactDisk r
  have ho := (isCompact_range T.embedding.continuous).isClosed.isOpen_compl
  have ht {d : ℕ} (s : Set (Euclidean d)) (f : s → ↥(range T.a)ᶜ) (x : s) :
      charts M.presentation s (Subtype.val ∘ f) x ↔
        charts P.N.presentation s ((P.level ∘ LevelCharts.old T) ∘ f) x :=
    (CollarTransfer.topSlice G (IndexGeometry.TOP08.Rounding.trace_legs T).1
      (by intro n u y k; exact IndexGeometry.TOP08.Rounding.cylinder_cases G)
      s (Subtype.val ∘ f) x (f x).property).trans
      (P.levelAtlas _ d s (LevelCharts.old T ∘ f) x rfl)
  obtain ⟨e,he,htar,eq⟩ := transition ho.isOpenEmbedding_subtypeVal
    (P.level.isOpenEmbedding.comp (old_open T)) ht
  exact ⟨e,he.trans Subtype.range_val,htar,eq⟩

variable {p t : ℕ}

/-- Push a whole footprint through a diffeomorphism of open patches. -/
def push (e : PartialDiffeomorph M.model N.model M N ∞) (dim : N.dim = M.dim)
    (A : Datum M p t) (h : range A.a ⊆ e.source) : Datum N p t := by
  let := compactDisk t
  have he (z : S p × V (t+1)) :
      IsLocalDiffeomorphAt M.model N.model ∞ e (Surgery.extend (M := M) A.a z) :=
    ⟨e,h (mem_range_self _),Set.eqOn_refl _ _⟩
  refine {
    dim := dim.trans A.dim
    a := e ∘ A.a
    inside := ?_
    embedding := ?_
    smooth := ?_
    rank := ?_ }
  · rintro _ ⟨z,rfl⟩
    exact ((show IsLocalDiffeomorphAt M.model N.model ∞ e (A.a z) from ⟨e,h (mem_range_self z),Set.eqOn_refl _ _⟩).isInteriorPoint_iff
      (by simp)).mp (A.inside (mem_range_self _))
  · have hc : Continuous (e ∘ A.a) :=
      e.contMDiffOn.continuousOn.comp_continuous A.embedding.continuous (fun z =>
        h (mem_range_self z))
    exact (hc.isClosedEmbedding (fun z w eq => A.embedding.injective
      (e.injOn (h (mem_range_self z)) (h (mem_range_self w)) eq))).isEmbedding
  · intro z hz
    exact (he z).contMDiffAt.comp_contMDiffWithinAt z (A.smooth z hz)
  intro z hz
  change Function.Bijective (mfderivWithin (model p t) N.model
    (e ∘ Surgery.extend (M := M) A.a) (cut p t) z)
  rw [mfderiv_comp_mfderivWithin _ ((he z).mdifferentiableAt (by simp))
    ((A.smooth z hz).mdifferentiableWithinAt (by simp))
    (IndexGeometry.TOP08.Rounding.cut_unique p t z hz)]
  exact ((he z).mfderivToContinuousLinearEquiv (by simp)).bijective.comp (A.rank z hz)

/-- Both endpoints of Across use this same identification on the common exterior. -/
def Represents (A : Datum M p t) (B : Datum P.N p t) :=
  ∀ z, ∃ w : exterior T, w.val = A.a z ∧ B.a z = P.level (keep T w)

theorem represent (A : Datum M p t) (h : Disjoint (range A.a) (range T.a)) :
    ∃ B : Datum P.N p t, Represents P A B := by
  have safe : range A.a ⊆ (range T.a)ᶜ :=
    fun _ hx => Set.disjoint_left.mp h hx
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (p+1))) (r := 1)).mpr zero_le_one
  let : Nonempty ↥(range T.a)ᶜ := ⟨⟨_,safe (mem_range_self (⟨v,hv⟩,center t))⟩⟩
  obtain ⟨e,he,_,eq⟩ := old_diffeo P
  refine ⟨push e P.levelDim A (by rwa [he]),fun z => ?_⟩
  let w : ↥(range T.a)ᶜ := ⟨A.a z,safe (mem_range_self z)⟩
  exact ⟨⟨w.val,by rintro ⟨u,_,eu⟩; exact w.property ⟨u,eu⟩⟩,rfl,eq w⟩

theorem same {A B : Datum M p t} {A' B' : Datum P.N p t}
    (ha : Represents P A A') (hb : Represents P B B') (z w : Foot p t) :
    A'.a z = B'.a w ↔ A.a z = B.a w := by
  obtain ⟨v,hv,ev⟩ := ha z
  obtain ⟨u,hu,eu⟩ := hb w
  rw [ev,eu,P.level.injective.eq_iff,← hv,← hu]
  constructor
  · intro he
    exact congrArg Prod.fst ((IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
      (show cylinder T (v.val,1) = cylinder T (u.val,1) from congrArg (outgoingMap T) he))
  exact fun he => congrArg (keep T) (Subtype.ext he)

end Exterior

namespace Tracks
open Filter Topology JointTopology SmoothManifolds.ModelData
open scoped ContDiff
variable {A B C R : Datum M q r}
  {H : unitInterval × Foot q r → M}
  {L : SmoothManifolds.SmoothManifold (q+(r+1)) .halfSpace (Foot q r)}

lemma stationary {a : Foot q r → M} (ha : IsSmoothEmbedding L M.presentation a) :
    IsSmoothPathFamily L M.presentation (fun y => a y.2) := by
  refine ⟨(continuous_iff_continuousAt.mpr fun z => (ha.1 z).1).comp continuous_snd,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨U,ho,hu,g,hg,he⟩ := (ha.1 z.2).2 c hc d hd hx hy
  refine ⟨Prod.snd ⁻¹' U,ho.preimage continuous_snd,hu,g ∘ Prod.snd,
    hg.comp contDiffOn_snd (fun _ h => h),?_⟩
  exact continuous_snd.continuousAt.eventually he

lemma local_family
    (loc : ∀ z : unitInterval × Foot q r, ∃ F, IsSmoothPathFamily L M.presentation F ∧
      F =ᶠ[𝓝 z] H) : IsSmoothPathFamily L M.presentation H := by
  constructor
  · apply continuous_iff_continuousAt.mpr
    intro z
    obtain ⟨F,h,e⟩ := loc z
    exact h.1.continuousAt.congr e
  intro z c hc d hd hx hy
  obtain ⟨F,h,e⟩ := loc z
  obtain ⟨U,ho,hu,g,hg,he⟩ := h.2 z c hc d hd hx (e.eq_of_nhds.symm ▸ hy)
  exact ⟨U,ho,hu,g,hg,he.trans (e.fun_comp fun w => (d w).val)⟩

lemma local_embedding {a : Foot q r → M} (ha : Continuous a) (inj : Function.Injective a)
    (loc : ∀ z, ∃ b : Foot q r → M, IsSmoothEmbedding L M.presentation b ∧
      b =ᶠ[𝓝 z] a) : IsSmoothEmbedding L M.presentation a := by
  let := compactDisk r
  let X : Body (q+(r+1)) := ⟨Foot q r,.halfSpace,L⟩
  let Y := IndexGeometry.TOP08.Rounding.asBody M
  apply JointTopology.Decomposition.plotEmbedding (X := X) (Y := Y)
    (u := a) (ha.isClosedEmbedding inj).isEmbedding
  intro z d s f x hx
  obtain ⟨b,hb,e⟩ := loc z
  have h := (JointTopology.Surgery.Strip.embeddingPlots
    (A := X) (B := Y) (i := b) hb).2 z d s f x hx
  have eq (hf : ContinuousAt f x) : b ∘ f =ᶠ[𝓝 x] a ∘ f := by
    subst z
    exact hf.eventually e
  constructor
  · intro hf
    exact CollarTransfer.chart_congr (N := M) (h.mp hf) (eq hf.1)
  intro hf
  have ct : ContinuousAt f x :=
    (ha.isClosedEmbedding inj).isEmbedding.isInducing.continuousAt_iff.mpr hf.1
  exact h.mpr (CollarTransfer.chart_congr hf (eq ct).symm)

/-- Paste a moving footprint with a stationary one. Equality on a neighborhood
of the rim is used uniformly in time, including at the full normal disk boundary. -/
theorem paste (h : Framed.Track A B H) (U : Set (S q))
    (fixed : ∀ t (z : Foot q r), z.1 ∉ U → H (t,z) = A.a z)
    (near : ∀ z : Foot q r, z.1 ∈ closure U → C.a =ᶠ[𝓝 z] A.a)
    (after : ∀ z : Foot q r, z.1 ∈ U → R.a z = B.a z)
    (off : ∀ z : Foot q r, z.1 ∉ U → R.a z = C.a z)
    (avoid : ∀ t (z w : Foot q r), z.1 ∈ U → w.1 ∉ U → H (t,z) ≠ C.a w) :
    ∃ D : unitInterval × Foot q r → M, Framed.Track C R D ∧
      (∀ t (z : Foot q r), z.1 ∈ U → D (t,z) = H (t,z)) ∧
      (∀ t (z : Foot q r), z.1 ∉ U → D (t,z) = C.a z) := by
  classical
  obtain ⟨h₀,h₁,hi,L,hl,hs,he⟩ := h
  let D := fun z : unitInterval × Foot q r => if z.2.1 ∈ U then H z else C.a z.2
  let S₀ := fun z : unitInterval × Foot q r => C.a z.2
  have hc : IsSmoothEmbedding L M.presentation C.a :=
    JointTopology.Decomposition.plotEmbedding
      (X := (⟨Foot q r,.halfSpace,L⟩ : Body (q+(r+1))))
      (Y := IndexGeometry.TOP08.Rounding.asBody M) (u := C.a) C.embedding
      (fun z d s f x e => (hl z d s f x e).symm.trans
        (IndexGeometry.TOP08.Rounding.attaching_plots C z d s f x e))
  have loc (z : Foot q r) :
      ∃ F, IsEmbeddingIsotopy L M.presentation F ∧ ∀ᶠ w in 𝓝 z, ∀ t, F (t,w) = D (t,w) := by
    by_cases hz : z.1 ∈ closure U
    · refine ⟨H,⟨hs,he⟩,?_⟩
      filter_upwards [near z hz] with w hw
      intro t
      by_cases hw' : w.1 ∈ U
      · exact (ite_eq_left hw').symm
      exact (fixed t w hw').trans (hw.symm.trans (ite_eq_right hw').symm)
    refine ⟨S₀,⟨stationary hc,fun _ => hc⟩,?_⟩
    filter_upwards [continuous_fst.continuousAt.eventually
      (isClosed_closure.isOpen_compl.eventually_mem hz)] with w hw
    exact fun _ => (ite_eq_right (show w.1 ∉ U from fun a => hw (subset_closure a))).symm
  have smooth : IsSmoothPathFamily L M.presentation D := by
    apply local_family
    intro z
    obtain ⟨F,hF,hz⟩ := loc z.2
    refine ⟨F,hF.1,?_⟩
    filter_upwards [continuous_snd.continuousAt.eventually hz] with w hw
    exact hw w.1
  refine ⟨D,⟨?_,?_,?_,L,hl,smooth,?_⟩,fun _ _ hz => ite_eq_left hz,fun _ _ hz => ite_eq_right hz⟩
  · intro z
    by_cases hz : z.1 ∈ U
    · exact (ite_eq_left hz).trans ((h₀ z).trans (near z (subset_closure hz)).eq_of_nhds.symm)
    exact ite_eq_right hz
  · intro z
    by_cases hz : z.1 ∈ U
    · exact (ite_eq_left hz).trans ((h₁ z).trans (after z hz).symm)
    exact (ite_eq_right hz).trans (off z hz).symm
  · rintro _ ⟨z,rfl⟩
    unfold D
    split
    · exact hi (mem_range_self _)
    exact C.inside (mem_range_self _)
  intro t
  apply local_embedding (smooth.1.comp (continuous_const.prodMk continuous_id))
  · intro z w eq
    change D (t,z) = D (t,w) at eq
    unfold D at eq
    split at eq <;> split at eq
    · exact (he t).2.1 eq
    · exact (avoid t z w (by assumption) (by assumption) eq).elim
    · exact (avoid t w z (by assumption) (by assumption) eq.symm).elim
    exact C.embedding.injective eq
  intro z
  obtain ⟨F,hF,hz⟩ := loc z
  exact ⟨_,hF.2 t,hz.mono fun _ hw => hw t⟩

end Tracks

namespace Corridor
open Filter Exterior

/-- The moving fibers are confined to their own corridor on the old side.
There is no restriction here on their use of the inserted free face. -/
def LocalSweep (A B T : Datum M q r) (W : Set M) (U : Set (S q)) : Prop :=
  ∀ (G : Germs T) (P : Presentation T G),
    ∃ (A' B' : Datum P.N q r) (L : unitInterval × Foot q r → P.N),
      Represents P A A' ∧ Represents P B B' ∧ Framed.Track A' B' L ∧
      (∀ t (z : Foot q r), z.1 ∉ U → L (t,z) = A'.a z) ∧
      ∀ t (z : Foot q r), z.1 ∈ U → ∀ w : exterior T, L (t,z) = P.level (keep T w) →
        w.val ∈ W

lemma keep_inj (T : Datum M q r) : Function.Injective (keep T) := by
  intro a b h
  exact Subtype.ext (congrArg Prod.fst
    ((IndexGeometry.TOP08.Rounding.trace_legs T).1.injective
      (show cylinder T (a.val,1) = cylinder T (b.val,1) from congrArg (outgoingMap T) h)))

variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} (Z : Zones H)
  (C : Assembly.Changes A j Z.U (protectedSet T F))
  (inside : ∀ k (z : Foot q r), z.1 ∈ Z.U k → (C.B k).a z ∈ Z.W k)

lemma before_near (s : Set (Fin n)) (k : Fin n) (hk : k ∉ s) (z : Foot q r)
    (hz : z.1 ∈ closure (Z.U k)) :
    (C.partialSum s (j k)).a =ᶠ[𝓝 z] (A (j k)).a := by
  have ev : ∀ᶠ w in 𝓝 z, ∀ l ∈ s, w.1 ∉ Z.U l := by
    apply eventually_all.mpr
    intro l
    by_cases hl : l ∈ s
    · have hn : z.1 ∉ closure (Z.U l) := fun h =>
        Set.disjoint_left.mp (patchSeparation Z (show k ≠ l by rintro rfl; contradiction)) hz h
      filter_upwards [continuous_fst.continuousAt.eventually
        (isClosed_closure.isOpen_compl.eventually_mem hn)] with w hw
      exact fun _ he => hw (subset_closure he)
    exact Eventually.of_forall fun _ h => (hl h).elim
  filter_upwards [ev] with w hw
  exact C.offPatch s w fun l hl _ => hw l hl

lemma avoidsT (s : Set (Fin n)) (a : J) (b : I) :
    Disjoint (range (C.partialSum s a).a) (range (T b).a) :=
  (C.avoids s a).mono_right fun _ h => Or.inl (mem_iUnion.mpr ⟨b,h⟩)

lemma avoidsFixed (s : Set (Fin n)) (k : Fin n) :
    Disjoint (range (C.partialSum s (j k)).a)
      ((⋃ a, range (F a).a) ∪ (⋃ a ≠ i k, range (T a).a) ∪
        (⋃ a ≠ j k, range (C.partialSum s a).a)) := by
  apply Set.disjoint_left.mpr
  intro p hp h
  rcases h with (h|h)|h
  · exact Set.disjoint_left.mp (C.avoids s _) hp (.inr h)
  · obtain ⟨a,h⟩ := mem_iUnion.mp h
    obtain ⟨_,ha⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (avoidsT Z C s _ a) hp ha
  obtain ⟨a,h⟩ := mem_iUnion.mp h
  obtain ⟨ne,ha⟩ := mem_iUnion.mp h
  exact Set.disjoint_left.mp (C.disjoint s ne.symm) hp ha

include inside in
theorem across (s : Set (Fin n)) (k : Fin n) (hk : k ∉ s)
    (sweep : LocalSweep (A (j k)) (C.B k) (T (i k)) (Z.W k) (Z.U k)) :
    Across (C.partialSum s (j k)) (C.partialSum (insert k s) (j k)) (T (i k))
      ((⋃ a, range (F a).a) ∪ (⋃ a ≠ i k, range (T a).a) ∪
        (⋃ a ≠ j k, range (C.partialSum s a).a)) (Z.U k) := by
  intro G P
  obtain ⟨A',B',L,ha,hb,track,hfix,locality⟩ := sweep G P
  obtain ⟨C',hc⟩ := represent P _ (avoidsT Z C s (j k) (i k))
  obtain ⟨R',hr⟩ := represent P _ (avoidsT Z C (insert k s) (j k) (i k))
  have near (z : Foot q r) (hz : z.1 ∈ closure (Z.U k)) : C'.a =ᶠ[𝓝 z] A'.a := by
    filter_upwards [before_near Z C s k hk z hz] with w hw
    exact (same P hc ha w w).mpr hw
  have after (z : Foot q r) (hz : z.1 ∈ Z.U k) : R'.a z = B'.a z :=
    (same P hr hb z z).mpr (Assembly.afterInsert C s k hk z (subset_closure hz))
  have off (z : Foot q r) (hz : z.1 ∉ Z.U k) : R'.a z = C'.a z :=
    (same P hr hc z z).mpr (C.stable s z (.inr hz))
  have avoid (t : unitInterval) (z w : Foot q r) (hz : z.1 ∈ Z.U k) (hw : w.1 ∉ Z.U k)
      (e : L (t,z) = C'.a w) : False := by
    rcases C.casesMap s (j k) w with old|⟨l,hl,_,hw',moved⟩
    · have eq : C'.a w = A'.a w := (same P hc ha w w).mpr old
      have zeq : z = w := (track.2.2.2.choose_spec.2.2 t).2.1
        (e.trans (eq.trans (hfix t w hw).symm))
      exact hw (zeq ▸ hz)
    obtain ⟨u,hu,eu⟩ := hc w
    have mem := locality t z hz u (e.trans eu)
    have eq : u.val = (C.B l).a w := hu.trans moved
    rw [eq] at mem
    exact Set.disjoint_left.mp (Z.sep (show k ≠ l by rintro rfl; contradiction))
      (subset_closure mem) (subset_closure (inside l w hw'))
  obtain ⟨D,hd,onU,offU⟩ := Tracks.paste track (Z.U k) hfix near after off avoid
  refine ⟨C',R',D,hc,hr,hd,offU,?_⟩
  rintro w hw ⟨⟨t,z⟩,he⟩
  by_cases hz : z.1 ∈ Z.U k
  · exact Set.disjoint_left.mp (fixed Z C inside s k)
      (subset_closure (locality t z hz w ((onU t z hz).symm.trans he))) hw
  obtain ⟨u,hu,eu⟩ := hc z
  have eq : u = w := keep_inj _ (P.level.injective
    (eu.symm.trans ((offU t z hz).symm.trans he)))
  subst u
  exact Set.disjoint_left.mp (avoidsFixed Z C s k) ⟨z,hu.symm⟩ hw

end Corridor

namespace Levels
open Filter Topology SmoothManifolds.ModelData Seam BandArcSpec
open scoped Manifold ContDiff

variable {T : Datum M q r} {G J : Germs T} (P : Presentation T G) (Q : Presentation T J)
  {d : ℕ} {s : Set (Euclidean d)} {x : s}

lemma vertex_in_cap (L : BandArcSpec.Collar T) {b : Outgoing T} {z : RingFace q r}
    (h : corner T G z (0,0) (outgoingMap T b)) : b ∈ range (cap L) := by
  refine ⟨fromFace L (edge z.1,z.2),?_⟩
  rw [inner_eq L (fromFace L (edge z.1,z.2)) (edge z.1).property]
  apply (IndexGeometry.TOP08.Rounding.outgoing_closed T).injective
  refine IndexGeometry.TOP08.Rounding.corner_unique G ?_ h
  exact .inr ⟨(edge z.1,edge z.2),by simp [edge],by simp [edge],rfl⟩

theorem change (closed : ClosedSpace M) (L : BandArcSpec.Collar T)
    {f : s → Outgoing T} (h : charts P.N.presentation s (P.level ∘ f) x) :
    charts Q.N.presentation s (Q.level ∘ f) x := by
  classical
  have hc : ContinuousAt f x := P.level.isInducing.continuousAt_iff.mpr h.1
  have hf := (P.levelAtlas _ d s f x rfl).mpr h
  apply (Q.levelAtlas _ d s f x rfl).mp
  rcases hf with h|h|h|⟨z,a,t,hz,ha,ht,he⟩|⟨_,z,_⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · have hx : f x ∈ range (cap L) := by
      have hv := he.self_of_nhds.2.2
      rw [ha,show ray 0 (3/2*t x) = (0,0) by simp [ray]] at hv
      exact vertex_in_cap L hv
    let : Nonempty (Domain L) := ⟨hx.choose⟩
    let g := Function.invFun (cap L) ∘ f
    have eg : cap L ∘ g =ᶠ[𝓝 x] f := by
      filter_upwards [hc.eventually ((cap_open L).isOpen_range.eventually_mem hx)] with y hy
      exact Function.invFun_eq hy
    have hp := (P.levelAtlas _ d s f x rfl).mpr h
    have hg := cap_inverse L G closed (LevelCharts.move eg.symm hp)
    exact LevelCharts.move eg ((Q.levelAtlas _ d s _ x rfl).mpr (cap_plot L J closed Q g hg))
  have hb : G.side.incl (z x) ∈ M.model.boundary M := G.full ▸ mem_range_self _
  rw [closed.2] at hb
  exact hb.elim

def swap : P.N ≃ₜ Q.N := P.level.symm.trans Q.level

lemma swap_level (w : Outgoing T) : swap P Q (P.level w) = Q.level w :=
  congrArg Q.level (P.level.symm_apply_apply w)

lemma swap_plot (closed : ClosedSpace M) (L : BandArcSpec.Collar T)
    {f : s → P.N} (hf : charts P.N.presentation s f x) :
    charts Q.N.presentation s (swap P Q ∘ f) x := by
  apply change P Q closed L (f := P.level.symm ∘ f)
  rwa [show P.level ∘ P.level.symm ∘ f = f from
    funext fun _ => P.level.apply_symm_apply _]

lemma swap_smooth (closed : ClosedSpace M) (L : BandArcSpec.Collar T) :
    ContMDiff P.N.model Q.N.model ∞ (swap P Q) := by
  intro y
  apply IndexGeometry.TOP08.Rounding.smooth_of_testing
  intro d s f x _ hf
  exact swap_plot P Q closed L hf

def diffeo (closed : ClosedSpace M) (L : BandArcSpec.Collar T) : Geometry.Diffeo P.N Q.N where
  toEquiv := (swap P Q).toEquiv
  contMDiff_toFun := swap_smooth P Q closed L
  contMDiff_invFun := swap_smooth Q P closed L

lemma exists_closed (closed : ClosedSpace M) (T : Datum M q r) :
    ∃ (G : Germs T) (P : Presentation T G), ClosedSpace P.N := by
  obtain ⟨G,P,⟨E⟩⟩ := (IndexGeometry.TOP08.Rounding.realization T).1
  refine ⟨G,P,(E.compact closed.1).1,?_⟩
  rw [← E.full]
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨z,rfl⟩
  have hb : G.side.incl z ∈ M.model.boundary M := G.full ▸ mem_range_self _
  rw [closed.2] at hb
  exact hb.elim


open JointTopology Exterior

lemma post_family {N : Space} {m : ℕ} {Z : Type} [TopologicalSpace Z]
    {S : SmoothManifolds.SmoothManifold m .halfSpace Z} {F : unitInterval × Z → M}
    (h : IsSmoothPathFamily S M.presentation F) {u : M → N}
    (hu : ContMDiff M.model N.model ∞ u) : IsSmoothPathFamily S N.presentation (u ∘ F) := by
  have su := (GEO12.Support.AtlasComparison.maps M N u).mp hu
  refine ⟨hu.continuous.comp h.1,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨b,hb,hz⟩ := M.presentation.smoothStructure.property.1.1 (F z)
  obtain ⟨U,ho,ha,g,hg,eg⟩ := h.2 z c hc b hb hx hz
  obtain ⟨V,hv,hi,v,hf,ef⟩ := (su _).2 b hb d hd hz hy
  refine ⟨U ∩ g ⁻¹' V,hg.continuousOn.isOpen_inter_preimage ho hv,
    ⟨ha,?_⟩,v ∘ g,hf.comp (hg.mono inter_subset_left) (fun _ a => a.2),?_⟩
  · rw [mem_preimage,eg.eq_of_nhds]; exact hi
  filter_upwards [eg,h.1.continuousAt.eventually ef] with y ey he
  exact (congrArg v ey).trans he

variable (closed : ClosedSpace M) (L : BandArcSpec.Collar T)

def carry (A : Datum P.N q r) : Datum Q.N q r :=
  push (diffeo P Q closed L).toPartialDiffeomorph
    (Q.levelDim.trans P.levelDim.symm) A (subset_univ _)

lemma carry_rep {A : Datum M q r} {A' : Datum P.N q r} (h : Represents P A A') :
    Represents Q A (carry P Q closed L A') := by
  intro z
  obtain ⟨w,hw,e⟩ := h z
  refine ⟨w,hw,?_⟩
  change swap P Q (A'.a z) = _
  rw [e,swap_level]

lemma carry_track {A B : Datum P.N q r} {H : unitInterval × Foot q r → P.N}
    (h : Framed.Track A B H) :
    Framed.Track (carry P Q closed L A) (carry P Q closed L B) (swap P Q ∘ H) := by
  obtain ⟨h₀,h₁,hi,S,hs,hf,he⟩ := h
  refine ⟨fun z => congrArg (swap P Q) (h₀ z),fun z => congrArg (swap P Q) (h₁ z),?_,
    S,hs,post_family hf (swap_smooth P Q closed L),?_⟩
  · rintro _ ⟨p,rfl⟩
    exact (((diffeo P Q closed L).isLocalDiffeomorph (H p)).isInteriorPoint_iff
      (by simp)).mp (hi (mem_range_self p))
  intro t
  let X : Body (q+(r+1)) := ⟨Foot q r,.halfSpace,S⟩
  let Y := IndexGeometry.TOP08.Rounding.asBody P.N
  have emb := JointTopology.Surgery.Strip.embeddingPlots
    (A := X) (B := Y) (i := fun z => H (t,z)) (he t)
  apply JointTopology.Decomposition.plotEmbedding
    (X := X) (Y := IndexGeometry.TOP08.Rounding.asBody Q.N)
    (u := fun z => swap P Q (H (t,z))) ((swap P Q).isEmbedding.comp emb.1)
  intro z d s f x e
  apply (emb.2 z d s f x e).trans
  constructor
  · exact fun h => swap_plot P Q closed L h
  intro h'
  have h'' := swap_plot Q P closed L (f := fun y => swap P Q (H (t,f y))) h'
  apply CollarTransfer.chart_congr (N := P.N) h''
  exact Eventually.of_forall fun y => (swap P Q).symm_apply_apply (H (t,f y))

include closed L in
theorem localSweep_of_one {A B : Datum M q r} {W : Set M} {U : Set (S q)}
    {A' B' : Datum P.N q r} {H : unitInterval × Foot q r → P.N}
    (ha : Represents P A A') (hb : Represents P B B') (h : Framed.Track A' B' H)
    (fixed : ∀ t (z : Foot q r), z.1 ∉ U → H (t,z) = A'.a z)
    (loc : ∀ t (z : Foot q r), z.1 ∈ U → ∀ w : exterior T, H (t,z) = P.level (keep T w) →
      w.val ∈ W) : Corridor.LocalSweep A B T W U := by
  intro J Q
  refine ⟨_,_,_,carry_rep P Q closed L ha,carry_rep P Q closed L hb,
    carry_track P Q closed L h,fun t z hz => congrArg (swap P Q) (fixed t z hz),?_⟩
  intro t z hz w e
  exact loc t z hz w ((swap P Q).injective (e.trans (swap_level P Q _).symm))

end Levels
namespace Levels
open Exterior Filter
open scoped Manifold ContDiff
variable {T : Datum M q r} {G : Germs T} (P : Presentation T G)

/-- Restrict a full disk family in the new level back to the open part of
the old level. In particular the restriction is full rank at the rim. -/
lemma descend (B' : Datum P.N q r)
    (old : range B'.a ⊆ range (P.level ∘ LevelCharts.old T)) :
    ∃ B : Datum M q r, Disjoint (range B.a) (range T.a) ∧ Represents P B B' := by
  obtain ⟨v,hv⟩ := (NormedSpace.sphere_nonempty (x := (0 : V (q+1))) (r := 1)).mpr zero_le_one
  obtain ⟨w,_⟩ := old (mem_range_self (⟨v,hv⟩,center r))
  let : Nonempty ↥(range T.a)ᶜ := ⟨w⟩
  obtain ⟨e,hs,ht,he⟩ := old_diffeo P
  have h : range B'.a ⊆ e.target := ht.symm ▸ old
  let B := push e.symm P.levelDim.symm B' h
  have eq (z : Foot q r) : ∃ u : ↥(range T.a)ᶜ, B.a z = u.val ∧
      B'.a z = P.level (LevelCharts.old T u) := by
    obtain ⟨u,hu⟩ := old (mem_range_self z)
    have e₁ := (he u).trans hu
    have e₂ : u.val ∈ e.source := by rw [hs]; exact u.property
    exact ⟨u,(congrArg e.symm e₁.symm).trans (e.left_inv e₂),hu.symm⟩
  refine ⟨B,Set.disjoint_left.mpr ?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    obtain ⟨u,hu,_⟩ := eq z
    rw [hu]
    exact u.property
  intro z
  obtain ⟨u,hu,eu⟩ := eq z
  exact ⟨⟨u.val,by rintro ⟨v,_,ev⟩; exact u.property ⟨v,ev⟩⟩,hu.symm,eu⟩

/-- All the geometric data required by the assembly from one sweep. -/
theorem replacement (closed : ClosedSpace M) (L : BandArcSpec.Collar T)
    {A : Datum M q r} {A' B' : Datum P.N q r} {U : Set (S q)} {W : Set M}
    {H : unitInterval × Foot q r → P.N}
    (ha : Represents P A A') (h : Framed.Track A' B' H)
    (old : range B'.a ⊆ range (P.level ∘ LevelCharts.old T))
    (fixed : ∀ t (z : Foot q r), z.1 ∉ U → H (t,z) = A'.a z)
    (loc : ∀ t (z : Foot q r), z.1 ∈ U → ∀ w : exterior T, H (t,z) = P.level (keep T w) →
      w.val ∈ W) :
    ∃ B : Datum M q r, Represents P B B' ∧
      (∀ z : Foot q r, z.1 ∉ U → B.a z = A.a z) ∧
      (∀ z : Foot q r, z.1 ∈ U → B.a z ∈ W) ∧
      Disjoint (range B.a) (range T.a) ∧ Corridor.LocalSweep A B T W U := by
  obtain ⟨B,away,hb⟩ := descend P B' old
  refine ⟨B,hb,?_,?_,away,localSweep_of_one P closed L ha hb h fixed loc⟩
  · exact fun z hz => (same P hb ha z z).mp ((h.2.1 z).symm.trans (fixed 1 z hz))
  intro z hz
  obtain ⟨w,hw,ew⟩ := hb z
  rw [← hw]
  exact loc 1 z hz w ((h.2.1 z).trans ew)

end Levels

namespace Thinning
open Framed Filter JointTopology
open IndexGeometry.TOP08.Rounding
open scoped Manifold ContDiff

/-- Positive smooth fractions of the old fiber radii. -/
structure Fraction (q : ℕ) where
  a : S q → ℝ
  smooth : ContMDiff 𝓘(ℝ,V q) 𝓘(ℝ,ℝ) ∞ a
  bounds : ∀ x, a x ∈ Ioc 0 1

namespace Fraction
variable (b : Fraction q)

def rate (t : ℝ) (x : S q) := (1-t) + t * b.a x

lemma range_rate (t : unitInterval) (x : S q) : b.rate t.val x ∈ Ioc 0 1 := by
  unfold rate
  constructor
  · by_cases h : t.val = 0
    · simp [h]
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2)
      (mul_pos (lt_of_le_of_ne t.property.1 (Ne.symm h)) (b.bounds x).1)
  · linarith [mul_le_of_le_one_right t.property.1 (b.bounds x).2]

lemma smooth_rate (t : ℝ) : ContMDiff 𝓘(ℝ,V q) 𝓘(ℝ,ℝ) ∞ (b.rate t) :=
  contMDiff_const.add (contMDiff_const.mul b.smooth)

def move (z : ℝ × baseDisk q r) : baseDisk q r :=
  (z.2.1,b.rate z.1 z.2.1 • z.2.2)

lemma smooth_move : ContMDiff (FootAtlas.jointModel q r) (model q r) ∞ (b.move (r := r)) := by
  have h : ContMDiff (FootAtlas.jointModel q r) 𝓘(ℝ,ℝ) ∞
      (fun z : ℝ × baseDisk q r => b.rate z.1 z.2.1) :=
    (contMDiff_const.sub contMDiff_fst).add
      (contMDiff_fst.mul (b.smooth.comp contMDiff_snd.fst))
  exact contMDiff_snd.fst.prodMk (h.smul contMDiff_snd.snd)

def change (r : ℕ) (t : unitInterval) :
    Diffeomorph (model q r) (model q r) (baseDisk q r) (baseDisk q r) ∞ where
  toFun z := b.move (t.val,z)
  invFun z := (z.1,(b.rate t.val z.1)⁻¹ • z.2)
  left_inv z := Prod.ext rfl (inv_smul_smul₀ (b.range_rate t z.1).1.ne' _)
  right_inv z := Prod.ext rfl (smul_inv_smul₀ (b.range_rate t z.1).1.ne' _)
  contMDiff_toFun := b.smooth_move.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := contMDiff_fst.prodMk (((b.smooth_rate t.val).inv₀
    (fun x => (b.range_rate t x).1.ne')).comp contMDiff_fst |>.smul contMDiff_snd)

lemma bound (t : unitInterval) (z : baseDisk q r) (h : z ∈ cut q r) :
    b.move (t.val,z) ∈ cut q r := by
  change ‖b.rate t.val z.1 • z.2‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg (b.range_rate t z.1).1.le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (b.range_rate t z.1).2).trans h

def shrink (t : unitInterval) (z : Foot q r) : Foot q r :=
  (z.1,⟨b.rate t.val z.1 • z.2.val,b.bound t (incDisk z) z.2.property⟩)

lemma shrink_continuous (t : unitInterval) : Continuous (b.shrink (r := r) t) :=
  continuous_fst.prodMk ((((b.smooth_rate t.val).continuous.comp continuous_fst).smul
    continuous_snd.subtype_val).subtype_mk _)

lemma shrink_inj (t : unitInterval) : Function.Injective (b.shrink (r := r) t) := by
  intro z w h
  have eq := (b.change r t).injective (a₁ := incDisk z) (a₂ := incDisk w)
    (congrArg incDisk h)
  have h₁ := congrArg Prod.fst eq
  have h₂ := congrArg Prod.snd eq
  exact Prod.ext h₁ (Subtype.ext h₂)

lemma stationary (t : unitInterval) (z : Foot q r) (h : b.a z.1 = 1) :
    b.shrink t z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [shrink,rate,h]

lemma zero (z : Foot q r) : b.shrink 0 z = z := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [shrink,rate]

lemma center_fixed (t : unitInterval) (x : S q) :
    b.shrink t (x,center r) = (x,center r) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [shrink,Surgery.center]

def thin (A : Datum M q r) (t : unitInterval) : Datum M q r := by
  let := compactDisk r
  let e := b.change r t
  have m : MapsTo e (cut q r) (cut q r) := fun _ hz => b.bound t _ hz
  have eq : EqOn (Surgery.extend (M := M) (A.a ∘ b.shrink t)) (attachment A ∘ e)
      (cut q r) := by
    intro z hz
    rw [Function.comp_apply,attachment_val A _ (m hz)]
    change A.a (b.shrink t (z.1, if h : ‖z.2‖ ≤ 1 then ⟨z.2,h⟩ else center r)) = _
    rw [dite_eq_left (show ‖z.2‖ ≤ 1 from hz)]
    rfl
  refine {
    dim := A.dim
    a := A.a ∘ b.shrink t
    inside := (range_comp_subset_range _ _).trans A.inside
    embedding := A.embedding.comp
      ((b.shrink_continuous t).isClosedEmbedding (b.shrink_inj t)).isEmbedding
    smooth := (A.smooth.comp e.contMDiff.contMDiffOn m).congr eq
    rank := ?_ }
  intro z hz
  have hu := cut_unique q r z hz
  have hs := (e.contMDiff z).mdifferentiableAt (by simp)
  unfold differential
  rw [mfderivWithin_congr_of_mem eq hz,mfderivWithin_comp z
    ((A.smooth _ (m hz)).mdifferentiableWithinAt (by simp)) hs.mdifferentiableWithinAt m hu,
    mfderivWithin_eq_mfderiv hu hs]
  exact (tangentSpaceCast M.model _ _).bijective.comp
    ((A.rank _ (m hz)).comp (e.mfderivToContinuousLinearEquiv (by simp) z).bijective)

theorem track (A : Datum M q r) :
    Framed.Track A (b.thin A 1) (fun z => A.a (b.shrink z.1 z.2)) := by
  obtain ⟨L,hl⟩ := FootAtlas.exists_atlas q r
  refine ⟨fun z => congrArg A.a (b.zero z),fun _ => rfl,?_,L,hl,?_,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact A.inside (mem_range_self _)
  · obtain ⟨u,eq,sm⟩ := smooth_extension A
    have reg : FootAtlas.Regular M (u ∘ b.move) := by
      intro z
      have mem : b.move (FootAtlas.param z) ∈ cut q r :=
        b.bound z.1 (incDisk z.2) z.2.2.property
      filter_upwards [(b.smooth_move (r := r)).continuous.continuousAt.eventually (sm _ mem)] with w hw
      exact hw.comp w (b.smooth_move w)
    have he : (u ∘ b.move) ∘ FootAtlas.param = fun z : unitInterval × Foot q r =>
        A.a (b.shrink z.1 z.2) := by
      funext z
      have mem : b.move (FootAtlas.param z) ∈ cut q r :=
        b.bound z.1 (incDisk z.2) z.2.2.property
      exact (eq mem).trans (attachment_val A _ mem)
    rw [← he]
    exact FootAtlas.joint hl reg
  intro t
  let B := b.thin A t
  exact JointTopology.Decomposition.plotEmbedding
    (X := (⟨Foot q r,.halfSpace,L⟩ : Body (q+(r+1)))) (Y := asBody M)
    (u := B.a) B.embedding (fun z d s g x e =>
      (hl z d s g x e).symm.trans (attaching_plots B z d s g x e))

end Fraction
end Thinning

namespace Thinning
open Framed Filter JointTopology
open scoped Manifold ContDiff

/-- If the new core and all fixed fibers land in an open set, a smooth
fiberwise contraction relative to the fixed fibers suffices. -/
theorem fit {U : Set (S q)} (ho : IsOpen U) {O : Set (Foot q r)} (op : IsOpen O)
    (hc : ∀ x, (x,Surgery.center r) ∈ O)
    (hu : ∀ z : Foot q r, z.1 ∉ U → z ∈ O) :
    ∃ b : Fraction q, (∀ x ∉ U, b.a x = 1) ∧ ∀ z : Foot q r, b.shrink 1 z ∈ O := by
  let := compactDisk r
  have sub : univ ×ˢ ({Surgery.center r} : Set (D r)) ⊆ O := by
    rintro ⟨x,y⟩ ⟨_,hy⟩
    change y = _ at hy
    subst y
    exact hc x
  obtain ⟨P,Q,_,oq,hp,hq,hs⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton op sub
  obtain ⟨ε,he,ball⟩ := Metric.isOpen_iff.mp oq _ (hq rfl)
  let δ := min (ε / 2) (1 / 2)
  have hd : 0 < δ := lt_min (by positivity) (by norm_num)
  have hl : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  let K := Prod.fst '' Oᶜ
  have ck : IsClosed K := (op.isClosed_compl.isCompact.image continuous_fst).isClosed
  have dis : Disjoint K Uᶜ := by
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hn
    exact hz (hu z hn)
  let : Fact (Module.finrank ℝ (V (q+1)) = q+1) := ⟨by simp [V]⟩
  obtain ⟨f,hf,hb,hk,hu'⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed
    𝓘(ℝ,V q) (n := ⊤) ck ho.isClosed_compl dis
  let b : Fraction q := {
    a := fun x => δ + (1-δ) * f x
    smooth := contMDiff_const.add (contMDiff_const.mul hf)
    bounds := by
      intro x
      have h := hb (mem_range_self x)
      exact ⟨add_pos_of_pos_of_nonneg hd (mul_nonneg (sub_nonneg.mpr hl) h.1),
        by linarith [mul_le_of_le_one_right (sub_nonneg.mpr hl) h.2]⟩ }
  refine ⟨b,fun x hx => ?_,fun z => ?_⟩
  · simp [b,(hu' x).mp hx]
  by_cases h : z.1 ∈ K
  · refine hs ⟨hp (mem_univ _),ball ?_⟩
    change dist ((b.shrink 1 z).2.val) (0 : V (r+1)) < ε
    rw [dist_zero_right]
    have eq : b.rate 1 z.1 = δ := by simp [Fraction.rate,b,(hk _).mp h]
    change ‖b.rate 1 z.1 • z.2.val‖ < ε
    rw [eq,norm_smul,Real.norm_of_nonneg hd.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hd.le z.2.property)
      ((min_le_left _ _).trans_lt (by linarith))
  by_contra hn
  exact h ⟨_,hn,rfl⟩

variable {Φ : unitInterval × M → M}

lemma action_family {m : ℕ} {Z : Type} [TopologicalSpace Z]
    {S : SmoothManifolds.SmoothManifold m .halfSpace Z} {F : unitInterval × Z → M}
    (h : IsSmoothPathFamily S M.presentation F)
    (i : IsAmbientIsotopy M.presentation Φ) :
    IsSmoothPathFamily S M.presentation (fun z => Φ (z.1,F z)) := by
  have cont := continuous_fst.prodMk h.1
  refine ⟨i.1.1.comp cont,?_⟩
  intro z c hc d hd hx hy
  obtain ⟨b,hb,hz⟩ := M.presentation.smoothStructure.property.1.1 (F z)
  obtain ⟨U,ho,ha,g,hg,eg⟩ := h.2 z c hc b hb hx hz
  obtain ⟨V,hv,hi,v,hf,ef⟩ := i.1.2 (z.1,F z) b hb d hd hz hy
  have reg := contDiffOn_fst (𝕜 := ℝ) (s := U) (n := (⊤ : ℕ∞)) |>.prodMk hg
  refine ⟨U ∩ (fun p => (p.1,g p)) ⁻¹' V,reg.continuousOn.isOpen_inter_preimage ho hv,
    ⟨ha,?_⟩,v ∘ (fun p => (p.1,g p)),hf.comp (reg.mono inter_subset_left) (fun _ a => a.2),?_⟩
  · simp only [mem_preimage,eg.eq_of_nhds]
    exact hi
  filter_upwards [eg,cont.continuousAt.eventually ef] with y ey he
  exact (congrArg (fun a => v (y.1.val,a)) ey).trans he

def slice (i : IsAmbientIsotopy M.presentation Φ) (t : unitInterval) :
    Geometry.Diffeo M M where
  toEquiv := ⟨fun x => Φ (t,x),(i.2.1 t).2.choose,(i.2.1 t).2.choose_spec.2.1,
    (i.2.1 t).2.choose_spec.2.2⟩
  contMDiff_toFun := (GEO12.Support.AtlasComparison.maps M M _).mpr (i.2.1 t).1
  contMDiff_invFun := (GEO12.Support.AtlasComparison.maps M M _).mpr (i.2.1 t).2.choose_spec.1

open IndexGeometry.TOP08.Rounding

theorem act (i : IsAmbientIsotopy M.presentation Φ) (A : Datum M q r) (b : Fraction q) :
    ∃ B : Datum M q r, Framed.Track A B
      (fun z => Φ (z.1,A.a (b.shrink z.1 z.2))) := by
  let B := fun t => Exterior.push (slice i t).toPartialDiffeomorph rfl
    (b.thin A t) (subset_univ _)
  obtain ⟨_,_,_,L,hl,hf,_⟩ := b.track A
  refine ⟨B 1,fun z => ?_,fun _ => rfl,?_,L,hl,action_family hf i,?_⟩
  · exact (i.2.2 _).trans (congrArg A.a (b.zero z))
  · rintro _ ⟨z,rfl⟩
    exact (B z.1).inside (mem_range_self z.2)
  intro t
  exact JointTopology.Decomposition.plotEmbedding
    (X := (⟨Foot q r,.halfSpace,L⟩ : Body (q+(r+1)))) (Y := asBody M)
    (u := (B t).a) (B t).embedding (fun z d s g x e =>
      (hl z d s g x e).symm.trans (attaching_plots (B t) z d s g x e))


open Exterior
variable {T : Datum M q r} {G : Germs T} (P : Presentation T G)

/-- The only endpoint condition on an ambient motion concerns the core.
The disk framing is recovered by thinning before applying the motion. -/
theorem frame (closed : ClosedSpace M) (L : BandArcSpec.Collar T)
    {A : Datum M q r} {A' : Datum P.N q r} {U : Set (S q)} {W : Set M}
    (ha : Represents P A A') (safe : Disjoint (range A.a) (range T.a))
    (ho : IsOpen U) (localA : ∀ z : Foot q r, z.1 ∈ U → A.a z ∈ W)
    {Ψ : unitInterval × P.N → P.N} (iso : IsAmbientIsotopy P.N.presentation Ψ)
    (fixed : ∀ t (z : Foot q r), z.1 ∉ U → Ψ (t,A'.a z) = A'.a z)
    (away : ∀ t (w : exterior T), w.val ∉ W →
      Ψ (t,P.level (keep T w)) = P.level (keep T w))
    (endcore : ∀ x, Ψ (1,core A' x) ∈ range (P.level ∘ LevelCharts.old T)) :
    ∃ B : Datum M q r, (∀ x, ∃ w : exterior T, w.val = core B x ∧
        Ψ (1,core A' x) = P.level (keep T w)) ∧
      (∀ z : Foot q r, z.1 ∉ U → B.a z = A.a z) ∧
      (∀ z : Foot q r, z.1 ∈ U → B.a z ∈ W) ∧
      Disjoint (range B.a) (range T.a) ∧ Corridor.LocalSweep A B T W U := by
  let O := range (P.level ∘ LevelCharts.old T)
  have op : IsOpen O := (P.level.isOpenEmbedding.comp (old_open T)).isOpen_range
  have hu : ∀ z : Foot q r, z.1 ∉ U → Ψ (1,A'.a z) ∈ O := by
    intro z hz
    rw [fixed 1 z hz]
    obtain ⟨w,hw,ew⟩ := ha z
    have hn : w.val ∉ range T.a := by
      rw [hw]
      exact Set.disjoint_left.mp safe (mem_range_self z)
    exact ⟨⟨w.val,hn⟩,ew.symm⟩
  obtain ⟨b,hb,fit'⟩ := fit ho (op.preimage ((slice iso 1).continuous.comp
    A'.embedding.continuous)) endcore hu
  obtain ⟨B',ht⟩ := act iso A' b
  have old : range B'.a ⊆ O := by
    rintro _ ⟨z,rfl⟩
    rw [← ht.2.1 z]
    exact fit' z
  have fix : ∀ t (z : Foot q r), z.1 ∉ U → Ψ (t,A'.a (b.shrink t z)) = A'.a z := by
    intro t z hz
    rw [b.stationary t z (hb _ hz),fixed t z hz]
  have loc : ∀ t (z : Foot q r), z.1 ∈ U → ∀ w : exterior T,
      Ψ (t,A'.a (b.shrink t z)) = P.level (keep T w) → w.val ∈ W := by
    intro t z hz w he
    by_contra hn
    have eq := (slice iso t).injective (a₁ := A'.a (b.shrink t z))
      (a₂ := P.level (keep T w)) (he.trans (away t w hn).symm)
    obtain ⟨v,hv,ev⟩ := ha (b.shrink t z)
    have vw := Corridor.keep_inj T (P.level.injective (ev.symm.trans eq))
    subst w
    exact hn (hv.symm ▸ localA (b.shrink t z) hz)
  obtain ⟨B,rep,rest⟩ := Levels.replacement P closed L ha ht old fix loc
  refine ⟨B,fun x => ?_,rest⟩
  obtain ⟨w,hw,ew⟩ := rep (x,Surgery.center r)
  refine ⟨w,hw,?_⟩
  have he : Ψ (1,A'.a (b.shrink 1 (x,Surgery.center r))) = _ :=
    (ht.2.1 (x,Surgery.center r)).trans ew
  rw [b.center_fixed] at he
  exact he

end Thinning

namespace Relative
open JointTopology SmoothManifolds TangentBundleData EvolutionData Set Filter Topology
open JointTopology.Differential
open private velocity from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Isotopy
open private Field graphPoint Regular Matches Good CanExtend localWeight patchExtends from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_10
open private changeFamily changeEmbedding flowPath from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_11
open private Reg realize from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTimeFlow

variable {m n : ℕ} {a b : ModelKind} {X N : Type} [TopologicalSpace X] [TopologicalSpace N]
  {S : Manifold m a X} {T : Manifold n b N} {H : unitInterval × X → N} [CompactSpace X]
  {W : Set N} {C : Set X}

private theorem cutoff (h : IsEmbeddingIsotopy S T H) (K : FiberCoordinates T)
    (op : IsOpen W) (hc : IsCompact C) (inside : ∀ t x, x ∈ C → H (t,x) ∈ W)
    (rest : ∀ t x, x ∉ C → H (t,x) = H (0,x)) :
    ∃ Y, Good K W Y ∧ ∀ z, Matches K H Y z := by
  obtain ⟨Y,hy,matchY⟩ := velocity h K
  have compact := (isCompact_univ.prod hc).image
    (show Continuous (graphPoint H) from
      (continuous_subtype_val.comp continuous_fst).prodMk h.1.1)
  have ext : CanExtend K H W (graphPoint H '' (univ ×ˢ C)) := by
    apply compact.induction_on (p := CanExtend K H W)
    · exact fun Z hz => ⟨Z,hz,fun _ e => e.resolve_right (notMem_empty _)⟩
    · intro A B sub e Z hz
      obtain ⟨F,hf,eq⟩ := e Z hz
      exact ⟨F,hf,fun z u => eq z (u.imp_right (@sub _))⟩
    · intro A B l r Z hz
      obtain ⟨F,hf,eq⟩ := l Z hz
      obtain ⟨G,hg,eg⟩ := r F hf
      exact ⟨G,hg,fun z u => eg z ((or_assoc.mpr u).imp_left (eq z))⟩
    · rintro _ ⟨z,hz,rfl⟩
      obtain ⟨f,hf,cf,sf,one⟩ := localWeight T (graphPoint H z)
        ((op.preimage continuous_snd).mem_nhds (inside z.1 z.2 hz.2))
      exact ⟨_,nhdsWithin_le_nhds one,patchExtends K H W Y f hf cf sf (fun p _ => hy.1 p)
        (fun w _ => matchY w)⟩
  have zero : Good K W (fun _ => 0) := by
    refine ⟨?_,by simp,by simp⟩
    intro p d hd hp
    exact ⟨fun _ => 0,Eventually.of_forall fun _ => contDiffAt_const,
      Eventually.of_forall fun _ _ => map_zero _⟩
  obtain ⟨Z,hz,matchZ⟩ := ext _ zero
  refine ⟨Z,hz,fun z => matchZ z ?_⟩
  by_cases e : z.2 ∈ C
  · exact .inr ⟨z,⟨mem_univ _,e⟩,rfl⟩
  left
  intro d hd hd'
  rw [map_zero]
  simp only [rest _ z.2 e]
  exact hasDerivWithinAt_const _ _ _


/-- An extension fixing the complement of a neighborhood of just the
moving part of the embedded manifold. -/
theorem extend [CompactSpace N] (bd : IsBoundaryless T) (h : IsEmbeddingIsotopy S T H)
    (op : IsOpen W) (hc : IsCompact C) (inside : ∀ t x, x ∈ C → H (t,x) ∈ W)
    (rest : ∀ t x, x ∉ C → H (t,x) = H (0,x)) :
    ∃ Φ, IsAmbientIsotopy T Φ ∧ (∀ t x, Φ (t,H (0,x)) = H (t,x)) ∧
      ∀ t y, y ∉ W → Φ (t,y) = y := by
  obtain ⟨E,toE,fromE⟩ := exists_boundaryless_euclidean_smoothManifold T bd
  have emb : IsEmbeddingIsotopy S E H :=
    ⟨changeFamily (manifoldContDiff_id ⊤ _ S.smoothStructure.property.1) toE h.1,
      fun t => changeEmbedding toE fromE (h.2 t)⟩
  obtain ⟨B⟩ := TangentBundle.exists_bundle E
  obtain ⟨Y,good,matchY⟩ := cutoff emb B.fiberCoordinates op hc inside rest
  have reg : Reg B Y := by
    intro p d hd hp
    obtain ⟨f,hf,ef⟩ := good.1 p d hd hp
    obtain ⟨U,sub,ho,hu⟩ := mem_nhds_iff.mp hf
    refine ⟨U,ho,hu,f,fun x hx => ?_,ef.mono fun _ e hq => (e hq).symm⟩
    exact (show ContDiffAt ℝ (⊤ : ℕ∞) f x from sub hx).contDiffWithinAt
  obtain ⟨V,eq⟩ := realize reg
  obtain ⟨F,mx,_,_,sm,restart,_⟩ := Evolution.evolution_exists E B univ isOpen_univ
    ordConnected_univ univ isOpen_univ (fun _ _ => mem_univ _) V
  let p := fun (s : unitInterval) (y : N) =>
    (⟨(s.val,y),mem_univ _⟩ : (univ : Set (ℝ × N)))
  let u := fun (s t : unitInterval) y => F.curve (p s y) t.val
  have span (s t : unitInterval) (y : N) : t.val ∈ (F.interval (p s y)).carrier :=
    (TimeFlow.support isOpen_univ V F mx (p s y) _ ordConnected_Icc s.property).2
      isCompact_Icc univ isCompact_univ (subset_univ _)
      (fun _ _ y hy => (hy (mem_univ y)).elim) t.property
  have inverse (s t : unitInterval) : Function.LeftInverse (u t s) (u s t) := by
    intro y
    obtain ⟨_,_,_,e⟩ := restart (p s y) t.val (span s t y)
    exact (e s.val (mx (p s y)).1).trans (mx (p s y)).2.1
  have forward : IsSmoothPathFamily T T (fun z => u 0 z.1 z.2) := by
    apply changeFamily toE fromE
    simpa [evolution,p,u] using flowPath E F (fun _ => 0) id contDiff_const contDiff_id
      (fun t y => sm _ ⟨mem_univ _,span 0 t y⟩)
  have backward : IsSmoothPathFamily T T (fun z => u z.1 0 z.2) := by
    apply changeFamily toE fromE
    simpa [evolution,p,u] using flowPath E F id (fun _ => 0) contDiff_id contDiff_const
      (fun t y => sm _ ⟨mem_univ _,span t 0 y⟩)
  refine ⟨_,⟨forward,fun t => ⟨(DCoordinates.time.2 T T _ forward).1 t,u t 0,
    (DCoordinates.time.2 T T _ backward).1 t,inverse 0 t,inverse t 0⟩,
    fun y => (mx (p 0 y)).2.1⟩,?_,?_⟩
  · intro t x
    let g := fun v : ℝ => H (projIcc 0 1 zero_le_one v,x)
    have atTime (s : unitInterval) : g s.val = H (s,x) := by
      simp [g,projIcc_of_mem zero_le_one s.property]
    have sol : TimeFlow.Solves V (Icc 0 1) g := by
      refine ⟨(h.1.1.comp (continuous_projIcc.prodMk continuous_const)).continuousOn,?_⟩
      intro v hv
      refine ⟨mem_univ _,?_⟩
      intro d hd
      rw [eq]
      change ∀ hy : g v ∈ d.source, HasDerivWithinAt (fun w => (d (g w)).val)
        (B.fiberCoordinates.equiv d hd (g v) hy (Y (v,g v))) (Icc 0 1) v
      rw [show g v = H (⟨v,hv⟩,x) from atTime ⟨v,hv⟩]
      exact matchY (⟨v,hv⟩,x) d hd
    exact ((TimeFlow.restriction isOpen_univ V F mx (p 0 (H (0,x))) _
      ordConnected_Icc (0 : unitInterval).property g sol (atTime 0)).2 t.property).trans (atTime t)
  intro t y hy
  apply ((TimeFlow.support isOpen_univ V F mx (p 0 y) _ ordConnected_Icc
    (0 : unitInterval).property).1 ?_).2 t.val t.property
  intro v _
  refine ⟨mem_univ _,?_⟩
  rw [eq]
  by_contra hn
  exact hy (good.2.2 (subset_closure (show (v,y) ∈ {w | Y w ≠ 0} from hn)))

end Relative

namespace Thinning
open JointTopology Exterior
variable {T : Datum M q r} {G : Germs T} (P : Presentation T G)

/-- Relative core sweep criterion in one closed rounded presentation. -/
theorem of_core (closed : ClosedSpace M) (cn : ClosedSpace P.N) (L : BandArcSpec.Collar T)
    {A : Datum M q r} {A' : Datum P.N q r} {U : Set (S q)} {W : Set M}
    (ha : Represents P A A') (safe : Disjoint (range A.a) (range T.a))
    (ho : IsOpen U) (hw : IsOpen W) (localA : ∀ z : Foot q r, z.1 ∈ U → A.a z ∈ W)
    {H : unitInterval × S q → P.N} {C : Set (S q)} (hc : IsCompact C)
    {a : SmoothManifolds.ModelKind} {m : ℕ} {S₀ : SmoothManifolds.SmoothManifold m a (S q)}
    (emb : IsEmbeddingIsotopy S₀ P.N.presentation H) (start : ∀ x, H (0,x) = core A' x)
    (rest : ∀ t x, x ∉ C → H (t,x) = H (0,x))
    (miss : ∀ t x, x ∈ C → ∀ z : Foot q r, H (t,x) = A'.a z → z.1 ∈ U)
    (loc : ∀ t x, x ∈ C → ∀ w : exterior T, H (t,x) = P.level (keep T w) → w.val ∈ W)
    (finish : ∀ x, H (1,x) ∈ range (P.level ∘ LevelCharts.old T)) :
    ∃ B : Datum M q r, (∀ x, ∃ w : exterior T, w.val = core B x ∧
        H (1,x) = P.level (keep T w)) ∧
      (∀ z : Foot q r, z.1 ∉ U → B.a z = A.a z) ∧
      (∀ z : Foot q r, z.1 ∈ U → B.a z ∈ W) ∧
      Disjoint (range B.a) (range T.a) ∧ Corridor.LocalSweep A B T W U := by
  let := closed.1
  let := cn.1
  let := compactDisk r
  let : CompactSpace (exterior T) := isCompact_iff_compactSpace.mp
    (IndexGeometry.TOP08.Rounding.exterior_closed T).isCompact
  let V := (A'.a '' {z | z.1 ∉ U} ∪ (P.level ∘ keep T) '' {w | w.val ∉ W})ᶜ
  have bd : IsBoundaryless P.N.presentation := (Atlas.boundary P.N).symm.trans cn.2
  have op : IsOpen V := by
    have cont : Continuous (keep T) := continuous_quot_mk.comp continuous_inl
    exact (((ho.isClosed_compl.preimage continuous_fst).isCompact.image
      A'.embedding.continuous).isClosed.union ((hw.isClosed_compl.preimage
        continuous_subtype_val).isCompact.image (P.level.continuous.comp cont)).isClosed).isOpen_compl
  have sub : ∀ t x, x ∈ C → H (t,x) ∈ V := by
    rintro t x hx (⟨z,hz,e⟩|⟨w,hw',e⟩)
    · exact hz (miss t x hx z e.symm)
    exact hw' (loc t x hx w e.symm)
  obtain ⟨Ψ,iso,tr,fix⟩ := Relative.extend bd emb op hc sub rest
  have eq (x) : Ψ (1,core A' x) = H (1,x) := by rw [← start,tr]
  obtain ⟨B,coreB,other⟩ := frame P closed L ha safe ho localA iso
    (fun t z hz => fix t _ (fun h => h (.inl ⟨z,hz,rfl⟩)))
    (fun t w hw' => fix t _ (fun h => h (.inr ⟨w,hw',rfl⟩)))
    (fun x => (eq x).symm ▸ finish x)
  exact ⟨B,fun x => by rw [← eq]; exact coreB x,other⟩

end Thinning

namespace Sweep
open Filter
open scoped ContDiff InnerProductSpace

/-- Squared slope cutoffs and stereographic scale for a unit cap. -/
structure Profile where
  a : ℝ
  b : ℝ
  c : ℝ
  scale : 0 < c
  small : 2*c + c^2 < a
  gap : a < b

namespace Profile
variable (P : Profile)

lemma positive : 0 < P.a := by linarith [P.scale,P.small,sq_nonneg P.c]

def weight (t s : ℝ) := t * Real.smoothTransition ((P.b-s)/(P.b-P.a))
def drop (t s : ℝ) := P.weight t s * (2*P.c^2) / (s+P.c^2)
def factor (t s : ℝ) := 1-P.weight t s + P.weight t s * (2*P.c) / (s+P.c^2)

lemma denom {s : ℝ} (hs : 0 ≤ s) : 0 < s+P.c^2 :=
  add_pos_of_nonneg_of_pos hs (pow_pos P.scale _)

lemma weight_bounds (t : unitInterval) (s : ℝ) : P.weight t s ∈ Icc 0 1 :=
  ⟨mul_nonneg t.property.1 (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_right t.property.1 (Real.smoothTransition.le_one _)).trans t.property.2⟩

lemma weight_lo (t : ℝ) {s : ℝ} (hs : s ≤ P.a) : P.weight t s = t := by
  unfold weight
  rw [Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.mpr P.gap)).mpr
    (sub_le_sub_left hs P.b)),mul_one]

lemma weight_hi (t : ℝ) {s : ℝ} (hs : P.b ≤ s) : P.weight t s = 0 := by
  unfold weight
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr hs) (sub_nonneg.mpr P.gap.le)),mul_zero]

lemma decreases (t : unitInterval) : Antitone (P.weight t) := by
  intro s u h
  exact mul_le_mul_of_nonneg_left (Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_left h P.b) (sub_nonneg.mpr P.gap.le))) t.property.1

lemma factor_pos (t : unitInterval) {s : ℝ} (hs : 0 ≤ s) : 0 < P.factor t s := by
  unfold factor
  rcases (P.weight_bounds t s).1.eq_or_lt with e|e
  · simp [← e]
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr (P.weight_bounds t s).2)
    (div_pos (mul_pos e (mul_pos (by norm_num) P.scale)) (P.denom hs))

lemma strict (t : unitInterval) {s u : ℝ} (hs : 0 ≤ s) (h : s < u)
    (hw : P.weight t s ≠ 0) : P.drop t u < P.drop t s := by
  have hp := lt_of_le_of_ne (P.weight_bounds t s).1 (Ne.symm hw)
  unfold drop
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (P.decreases t h.le) (by positivity : 0 ≤ 2*P.c^2))
    (P.denom (hs.trans h.le)).le)
  exact div_lt_div_of_pos_left (mul_pos hp (mul_pos (by norm_num) (pow_pos P.scale _)))
    (P.denom hs) (by linarith)

lemma smooth_weight : ContDiff ℝ ∞ (fun p : ℝ × ℝ => P.weight p.1 p.2) :=
  contDiff_fst.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

lemma smooth_drop {t s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P.drop p.1 p.2) (t,s) :=
  (P.smooth_weight.contDiffAt.mul contDiffAt_const).div
    (contDiffAt_snd.add contDiffAt_const) (P.denom hs).ne'

lemma smooth_factor {t s : ℝ} (hs : 0 ≤ s) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => P.factor p.1 p.2) (t,s) :=
  (contDiffAt_const.sub P.smooth_weight.contDiffAt).add
    ((P.smooth_weight.contDiffAt.mul contDiffAt_const).div
      (contDiffAt_snd.add contDiffAt_const) (P.denom hs).ne')

lemma weight_deriv (t s : ℝ) : HasDerivAt (P.weight t) (deriv (P.weight t) s) s :=
  ((P.smooth_weight.comp (contDiff_const (c := t) |>.prodMk contDiff_id)).differentiable
    (by simp) s).hasDerivAt

lemma drop_deriv (t : unitInterval) {s : ℝ} (hs : 0 ≤ s) (hw : P.weight t s ≠ 0) :
    deriv (P.drop t) s < 0 := by
  have h := ((P.weight_deriv t s).mul_const (2*P.c^2)).div
    ((hasDerivAt_id' s).add_const (P.c^2)) (P.denom hs).ne'
  rw [show deriv (P.drop t) s = _ from h.deriv]
  have hp := lt_of_le_of_ne (P.weight_bounds t s).1 (Ne.symm hw)
  have hn : deriv (P.weight t) s ≤ 0 := (P.decreases t).deriv_nonpos
  apply div_neg_of_neg_of_pos _ (pow_pos (P.denom hs) _)
  apply sub_neg.mpr
  apply lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn
    (by positivity : 0 ≤ 2*P.c^2)) (P.denom hs).le)
  have := P.scale
  positivity

def lateral (t s : ℝ) := P.factor t s ^ 2 * s

lemma lateral_deriv (t : unitInterval) {s : ℝ} (hs : 0 ≤ s) (hw : P.weight t s = 0) :
    HasDerivAt (P.lateral t) 1 s := by
  have hmin : IsLocalMin (P.weight t) s :=
    Eventually.of_forall fun u => hw.symm ▸ (P.weight_bounds t u).1
  have h := P.weight_deriv t s
  rw [hmin.deriv_eq_zero] at h
  have g := ((hasDerivAt_const s (1 : ℝ)).sub h).add
    ((h.mul_const (2*P.c)).div ((hasDerivAt_id' s).add_const (P.c^2)) (P.denom hs).ne')
  convert (g.pow 2).mul (hasDerivAt_id' s) using 1
  · rfl
  simp [hw]

lemma inverse_scalar {f : ℝ → ℝ} {s : ℝ} (hf : ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ f y)
    (hd : deriv f s ≠ 0) :
    ∃ g : ℝ → ℝ, (∀ᶠ y in 𝓝 (f s), ContDiffAt ℝ ∞ g y) ∧ ∀ᶠ u in 𝓝 s, g (f u) = u := by
  have h := hf.self_of_nhds
  have df := (h.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv hd
  let e := h.toOpenPartialHomeomorph f df (by simp)
  have he : s ∈ e.source := h.mem_toOpenPartialHomeomorph_source df (by simp)
  have de : ContinuousAt (deriv f) s :=
    (h.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have hy : f s ∈ e.target := e.map_source he
  have eq : e.symm (f s) = s := e.left_inv he
  have ct : Tendsto e.symm (𝓝 (f s)) (𝓝 s) := by
    have ht := (e.symm.continuousAt hy).tendsto
    rwa [eq] at ht
  refine ⟨e.symm,?_,(e.open_source.eventually_mem he).mono (fun _ u => e.left_inv u)⟩
  filter_upwards [ct.eventually hf,ct.eventually (de.eventually (eventually_ne_nhds hd)),
    e.open_target.eventually_mem hy] with y h₁ h₂ h₃
  exact e.contDiffAt_symm h₃ ((h₁.differentiableAt (by simp)).hasDerivAt.hasFDerivAt_equiv h₂) h₁

lemma near_factor (t : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ (P.factor t) y := by
  have h : ContDiff ℝ ∞ (P.weight t) :=
    P.smooth_weight.comp (contDiff_const.prodMk contDiff_id)
  filter_upwards [(continuousAt_id.add continuousAt_const).eventually
    (lt_mem_nhds (P.denom hs))] with y hy
  exact (contDiffAt_const.sub h.contDiffAt).add
    ((h.contDiffAt.mul contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      (ne_of_gt hy))

def data (t s : ℝ) := (P.drop t s, P.lateral t s)

lemma recover (t : unitInterval) {s : ℝ} (hs : 0 ≤ s) :
    ∃ g : ℝ × ℝ → ℝ, (∀ᶠ y in 𝓝 (P.data t s), ContDiffAt ℝ ∞ g y) ∧
      ∀ᶠ u in 𝓝 s, g (P.data t u) = u := by
  by_cases hw : P.weight t s = 0
  · have hl : ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ (P.lateral t) y :=
      (P.near_factor t hs).mono fun _ hf => (hf.pow 2).mul contDiffAt_id
    obtain ⟨g,hg,eg⟩ := inverse_scalar hl (by rw [(P.lateral_deriv t hs hw).deriv]; norm_num)
    refine ⟨g ∘ Prod.snd,?_,eg⟩
    exact ((continuous_snd.tendsto (P.data t s)).eventually hg).mono
      (fun y h => h.comp y contDiffAt_snd)
  have hd : ∀ᶠ y in 𝓝 s, ContDiffAt ℝ ∞ (P.drop t) y := by
    have h : ContDiff ℝ ∞ (P.weight t) :=
      P.smooth_weight.comp (contDiff_const.prodMk contDiff_id)
    filter_upwards [(continuousAt_id.add continuousAt_const).eventually
      (lt_mem_nhds (P.denom hs))] with y hy
    exact (h.contDiffAt.mul contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
      (ne_of_gt hy)
  obtain ⟨g,hg,eg⟩ := inverse_scalar hd (P.drop_deriv t hs hw).ne
  refine ⟨g ∘ Prod.fst,?_,eg⟩
  exact ((continuous_fst.tendsto (P.data t s)).eventually hg).mono
    (fun y h => h.comp y contDiffAt_fst)

lemma data_inj (t : unitInterval) : InjOn (P.data t) (Ici 0) := by
  have sep (s u : ℝ) (hs : 0 ≤ s) (lt : s < u) : P.data t s ≠ P.data t u := by
    intro h
    by_cases hw : P.weight t s = 0
    · have hw' : P.weight t u = 0 :=
        le_antisymm ((P.decreases t lt.le).trans hw.le) (P.weight_bounds t u).1
      exact lt.ne (by simpa [data,lateral,factor,hw,hw'] using congrArg Prod.snd h)
    exact (P.strict t hs lt hw).ne (congrArg Prod.fst h.symm)
  intro s hs u hu h
  exact le_antisymm (le_of_not_gt fun l => sep u s hu l h.symm)
    (le_of_not_gt fun l => sep s u hs l h)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def sweep (v : E) (t : ℝ) (x : E) :=
  (1-P.drop t (‖x‖^2)) • v + P.factor t (‖x‖^2) • x

lemma smooth (v : E) : ContDiff ℝ ∞ (fun p : ℝ × E => P.sweep v p.1 p.2) := by
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have g : ContDiffAt ℝ ∞ (fun y : ℝ × E => (y.1,‖y.2‖^2)) p :=
    contDiffAt_fst.prodMk (contDiffAt_snd.norm_sq (𝕜 := ℝ))
  exact ((contDiffAt_const.sub ((P.smooth_drop (sq_nonneg _)).comp p g)).smul
    contDiffAt_const).add (((P.smooth_factor (sq_nonneg _)).comp p g).smul contDiffAt_snd)

def side (v y : E) := y - ⟪v,y⟫_ℝ • v
def measure (v y : E) := (1-⟪v,y⟫_ℝ, ‖side v y‖^2)

lemma axial {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : ℝ) :
    ⟪v,P.sweep v t x⟫_ℝ = 1-P.drop t (‖x‖^2) := by
  simp [sweep,inner_add_right,real_inner_smul_right,hx,hv]

lemma radial {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : ℝ) :
    side v (P.sweep v t x) = P.factor t (‖x‖^2) • x := by
  rw [side,P.axial hv hx]
  exact add_sub_cancel_left _ _

lemma read {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : ℝ) :
    measure v (P.sweep v t x) = P.data t (‖x‖^2) := by
  rw [measure,P.axial hv hx,P.radial hv hx,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    sub_sub_cancel]
  rfl

lemma inj {v : E} (hv : ‖v‖ = 1) (t : unitInterval) :
    InjOn (P.sweep v t) {x | ⟪v,x⟫_ℝ = 0} := by
  intro x hx y hy e
  have h := congrArg (measure v) e
  rw [P.read hv hx,P.read hv hy] at h
  have eq := P.data_inj t (sq_nonneg ‖x‖) (sq_nonneg ‖y‖) h
  have f := congrArg (side v) e
  rw [P.radial hv hx,P.radial hv hy,eq] at f
  exact smul_right_injective _ (P.factor_pos t (sq_nonneg _)).ne' f

lemma smooth_side (v : E) : ContDiff ℝ ∞ (side v) :=
  contDiff_id.sub ((contDiff_const.inner ℝ contDiff_id).smul contDiff_const)

lemma smooth_measure (v : E) : ContDiff ℝ ∞ (measure v) :=
  (contDiff_const.sub (contDiff_const.inner ℝ contDiff_id)).prodMk
    ((smooth_side v).norm_sq (𝕜 := ℝ))

lemma inverse {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : unitInterval) :
    ∃ F : E → E, (∀ᶠ p in 𝓝 (P.sweep v t x), ContDiffAt ℝ ∞ F p) ∧
      ∀ᶠ y in 𝓝 x, ⟪v,y⟫_ℝ = 0 → F (P.sweep v t y) = y := by
  obtain ⟨g,sg,eg⟩ := P.recover t (sq_nonneg ‖x‖)
  let f := g ∘ measure v
  have sf : ∀ᶠ p in 𝓝 (P.sweep v t x), ContDiffAt ℝ ∞ f p := by
    rw [← P.read hv hx] at sg
    exact (((smooth_measure v).continuous.tendsto _).eventually sg).mono
      fun y h => h.comp y (smooth_measure v).contDiffAt
  have ef : f (P.sweep v t x) = ‖x‖^2 := by
    unfold f
    rw [Function.comp_apply,P.read hv hx]
    exact eg.self_of_nhds
  refine ⟨fun z => (P.factor t (f z))⁻¹ • side v z,?_,?_⟩
  · have pos : 0 ≤ f (P.sweep v t x) := ef.symm ▸ sq_nonneg _
    have reg := P.near_factor t pos
    have ct := sf.self_of_nhds.continuousAt
    have np := reg.self_of_nhds.continuousAt.eventually
      (eventually_ne_nhds (P.factor_pos t pos).ne')
    filter_upwards [ct.eventually reg,ct.eventually np,sf] with y h hn hy
    exact ((h.comp y hy).inv hn).smul (smooth_side v).contDiffAt
  filter_upwards [(show Continuous (fun y : E => ‖y‖^2) by fun_prop).continuousAt.eventually eg]
    with y hy h
  unfold f
  rw [Function.comp_apply,P.read hv h,hy,P.radial hv h,inv_smul_smul₀
    (P.factor_pos t (sq_nonneg ‖y‖)).ne']

def round (v x : E) :=
  (1 - 2*P.c^2/(‖x‖^2+P.c^2)) • v + (2*P.c/(‖x‖^2+P.c^2)) • x

lemma unit {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) :
    ‖P.round v x‖ = 1 := by
  have e : ‖P.round v x‖^2 = 1 := by
    rw [round,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hx,
      norm_smul,norm_smul,hv,mul_one,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs]
    have h := P.denom (sq_nonneg ‖x‖)
    field_simp
    ring
  nlinarith [norm_nonneg (P.round v x)]

lemma affine (v x : E) (t : ℝ) :
    P.sweep v t x = (1-P.weight t (‖x‖^2)) • (v+x) +
      P.weight t (‖x‖^2) • P.round v x := by
  unfold sweep drop factor round
  module

lemma start (v x : E) : P.sweep v 0 x = v+x := by
  simp [P.affine,weight]

lemma outside (v x : E) (t : ℝ) (hx : P.b ≤ ‖x‖^2) : P.sweep v t x = v+x := by
  simp [P.affine,P.weight_hi t hx]

lemma end_inner (v x : E) (hx : ‖x‖^2 ≤ P.a) : P.sweep v 1 x = P.round v x := by
  simp [P.affine,P.weight_lo 1 hx]

lemma flat_norm {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) :
    ‖v+x‖^2 = 1+‖x‖^2 := by simp [norm_add_sq_real,hv,hx]

lemma bound {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : unitInterval) :
    ‖P.sweep v t x‖ ≤ ‖v+x‖ := by
  rw [P.affine]
  have hw := P.weight_bounds t (‖x‖^2)
  have h : 1 ≤ ‖v+x‖ := by nlinarith [flat_norm hv hx,norm_nonneg (v+x),sq_nonneg ‖x‖]
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hw.1,
    Real.norm_of_nonneg (sub_nonneg.mpr hw.2),P.unit hv hx]
  nlinarith [mul_le_mul_of_nonneg_left h hw.1]

lemma lower {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) (t : ℝ) :
    1-P.drop t (‖x‖^2) ≤ ‖P.sweep v t x‖ := by
  have h := real_inner_le_norm v (P.sweep v t x)
  rwa [hv,one_mul,P.axial hv hx] at h

lemma drop_le (t : unitInterval) {s : ℝ} (hs : P.a ≤ s) :
    P.drop t s ≤ 2*P.c^2 / P.a := by
  exact div_le_div₀ (by positivity) (mul_le_of_le_one_left (by positivity) (P.weight_bounds t s).2)
    P.positive (hs.trans (le_add_of_nonneg_right (sq_nonneg _)))

lemma finish_bound {v x : E} (hv : ‖v‖ = 1) (hx : ⟪v,x⟫_ℝ = 0) :
    1-2*P.c^2/P.a ≤ ‖P.sweep v 1 x‖ := by
  rcases le_total (‖x‖^2) P.a with h|h
  · rw [P.end_inner v x h,P.unit hv hx]
    exact sub_le_self _ (div_nonneg (by positivity) P.positive.le)
  exact (sub_le_sub_left (P.drop_le 1 h) 1).trans (P.lower hv hx 1)


lemma pole_lt {v y : E} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (ne : y ≠ v) :
    ⟪v,y⟫_ℝ < 1 := by
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ne))
  have e := norm_sub_sq_real v y
  rw [hv,hy] at e
  nlinarith

def slope (v y : E) := (1-⟪v,y⟫_ℝ)⁻¹ • side v y

lemma slope_perp {v : E} (hv : ‖v‖ = 1) (y : E) :
    ⟪v,slope v y⟫_ℝ = 0 := by
  simp [slope,side,real_inner_smul_right,inner_sub_right,hv]

lemma round_inverse {v y : E} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (ne : y ≠ v) :
    P.round v (P.c • slope v y) = y := by
  have hp := sub_pos.mpr (pole_lt hv hy ne)
  have hc := P.scale
  have hside : ‖side v y‖^2 = 1-⟪v,y⟫_ℝ^2 := by
    rw [side,norm_sub_sq_real,real_inner_smul_right,real_inner_comm y v,norm_smul,
      hv,hy,mul_one,Real.norm_eq_abs,sq_abs]
    ring
  have hd : ‖P.c • slope v y‖^2 + P.c^2 = 2*P.c^2/(1-⟪v,y⟫_ℝ) := by
    rw [slope,norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,
      sq_abs,sq_abs,hside]
    field_simp
    ring
  rw [round,hd,show 1-2*P.c^2/(2*P.c^2/(1-⟪v,y⟫_ℝ)) = ⟪v,y⟫_ℝ by field_simp; ring,
    slope,smul_smul,smul_smul,show 2*P.c/(2*P.c^2/(1-⟪v,y⟫_ℝ)) *
      P.c*(1-⟪v,y⟫_ℝ)⁻¹ = 1 by field_simp,one_smul,side]
  abel

lemma covers {v y : E} (hv : ‖v‖ = 1) (hy : ‖y‖ = 1) (ne : y ≠ v)
    (small : ‖P.c • slope v y‖^2 < P.a) :
    ∀ᶠ z in 𝓝 y, ‖z‖ = 1 → ∃ x : E, ⟪v,x⟫_ℝ = 0 ∧ ‖x‖^2 < P.a ∧ P.sweep v 1 x = z := by
  have cont : ContinuousAt (slope v) y :=
    ((continuousAt_const.sub (continuousAt_const.inner continuousAt_id)).inv₀
      (sub_pos.mpr (pole_lt hv hy ne)).ne').smul (smooth_side v).continuous.continuousAt
  have co : ContinuousAt (fun z => ‖P.c • slope v z‖^2) y :=
    (continuousAt_const.smul cont).norm.pow 2
  filter_upwards [co.eventually (gt_mem_nhds small),eventually_ne_nhds ne] with z hz he h
  exact ⟨_,show
    ⟪v,P.c • slope v z⟫_ℝ = 0 by rw [real_inner_smul_right,slope_perp hv,mul_zero],hz,(P.end_inner _ _ (le_of_lt hz)).trans
      (P.round_inverse hv h he)⟩

lemma choose {a b d : ℝ} (ha : 0 < a) (hab : a < b) (hd : 0 < d) (w : E) :
    ∃ P : Profile, P.a = a ∧ P.b = b ∧ ‖P.c • w‖^2 < P.a ∧
      1 < (1+d)*(1-2*P.c^2/P.a) := by
  have h : ∀ᶠ c : ℝ in 𝓝 0, 2*c+c^2 < a ∧ ‖c • w‖^2 < a ∧
      1 < (1+d)*(1-2*c^2/a) := by
    have f : Continuous (fun c : ℝ => 2*c+c^2) := by fun_prop
    have g : Continuous (fun c : ℝ => ‖c • w‖^2) := by fun_prop
    have k : Continuous (fun c : ℝ => (1+d)*(1-2*c^2/a)) := by fun_prop
    exact (f.continuousAt.eventually (gt_mem_nhds (by simp [ha]))).and
      ((g.continuousAt.eventually (gt_mem_nhds (by simp [ha]))).and
       (k.continuousAt.eventually (lt_mem_nhds (by simp [hd]))))
  obtain ⟨c,⟨hs,hx,hf⟩,hc⟩ := (h.filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ∀ᶠ c : ℝ in 𝓝[>] 0, 0 < c)).exists
  exact ⟨⟨a,b,c,hc,hs,hab⟩,rfl,rfl,hx,hf⟩

end Profile
end Sweep

namespace Sweep
open Filter Topology Seam SmoothManifolds.ModelData
open JointTopology.Surgery.TraceCharts (Good)
open JointTopology.Surgery.TraceCharts.Prepared
open scoped ContDiff InnerProductSpace

lemma substitution {k : ℕ} {s : Set (Euclidean k)} {x : s} {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : s → E} (h : Good x f) {g : E → F} (hg : ∀ᶠ y in 𝓝 (f x), ContDiffAt ℝ ∞ g y) :
    Good x (g ∘ f) := by
  obtain ⟨U,op,hx,b,hb,eb⟩ := h
  obtain ⟨V,sub,ov,hv⟩ := mem_nhds_iff.mp hg
  have sm : ContDiffOn ℝ ∞ g V := fun y hy =>
    (show ContDiffAt ℝ ∞ g y from sub hy).contDiffWithinAt
  refine ⟨U ∩ b ⁻¹' V,hb.continuousOn.isOpen_inter_preimage op ov,⟨hx,?_⟩,
    g ∘ b,sm.comp (hb.mono inter_subset_left) (fun _ e => e.2),
    eb.mono fun _ e => congrArg g e⟩
  rw [mem_preimage,show b x.val = f x from eb.eq_of_nhds]
  exact hv

/-- Radius B is a squared slope. The annulus between b and B is
unchanged, allowing the graph to continue smoothly into the tube. -/
structure Window (v y : S q) (d η : ℝ) extends Profile where
  B : ℝ
  height : d < η
  rim : b < B
  parallel : ‖c • Profile.slope v.val y.val‖^2 < a
  endBound : 1 < (1+d)*(1-2*c^2/a)
  flatBound : (1+d)^2 * (1+B) < (1+η)^2

variable {v y : S q} {d η : ℝ}

lemma window (v y : S q) (hd : 0 < d) (he : d < η) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W : Window v y d η, W.B < δ := by
  have h : (1+d)^2 * (1+(0:ℝ)) < (1+η)^2 := by nlinarith
  have e : ∀ᶠ B : ℝ in 𝓝[>] 0, (1+d)^2 * (1+B) < (1+η)^2 :=
    (show Continuous (fun B : ℝ => (1+d)^2 * (1+B)) by fun_prop).continuousAt
      |>.continuousWithinAt |>.eventually (gt_mem_nhds h)
  obtain ⟨B,hB,hp,lt⟩ := (e.and (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨P,ha,hb,hs,hf⟩ := Profile.choose (by linarith : 0 < B/4)
    (by linarith : B/4 < B/2) hd (Profile.slope v.val y.val)
  exact ⟨⟨P,B,he,by simpa [hb] using (show B/2 < B by linarith),hs,hf,hB⟩,lt⟩

namespace Window
variable (W : Window v y d η)

def patch : Set (V (q+1)) := {p | ⟪v.val,p⟫_ℝ = 0 ∧ ‖p‖^2 ≤ W.B}

lemma compact : IsCompact W.patch := by
  have hc : IsClosed W.patch :=
    (isClosed_eq (by fun_prop : Continuous (fun x => ⟪v.val,x⟫_ℝ)) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous (fun x : V (q+1) => ‖x‖^2)) continuous_const)
  apply (isCompact_closedBall (0 : V (q+1)) (W.B + 1)).of_isClosed_subset hc
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  nlinarith [hx.2,sq_nonneg (‖x‖-1)]

variable {T : Datum M q r} {G : Germs T} (L : BandArcSpec.Collar T)
    (hd : 0 < d) (z : S r)

include hd in
lemma radius (t : unitInterval) (p : W.patch) :
    ‖(1+d) • W.sweep v.val t p.val‖ < 1+η := by
  have hv := mem_sphere_zero_iff_norm.mp v.property
  have ha : 1+d > 0 := by linarith
  rw [norm_smul,Real.norm_of_nonneg ha.le]
  have h := mul_le_mul_of_nonneg_left (W.bound hv p.property.1 t) ha.le
  apply h.trans_lt
  have hsq : ((1+d)*‖v.val+p.val‖)^2 < (1+η)^2 := by
    rw [mul_pow,Profile.flat_norm hv p.property.1]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right p.property.2 1) (sq_nonneg _)).trans_lt
      W.flatBound
  nlinarith [W.height]

def position (hd : 0 < d) (he : η < L.depth) (t : unitInterval) (p : W.patch) : Domain L :=
  (⟨(1+d) • W.sweep v.val t p.val,(W.radius hd t p).trans (add_lt_add_right he 1)⟩,z)

variable (P : Presentation T G)

def motion (hd : 0 < d) (he : η < L.depth) (t : unitInterval) : W.patch → P.N :=
  P.level ∘ cap L ∘ W.position L z hd he t

lemma embedding (hd : 0 < d) (he : η < L.depth) (t : unitInterval) :
    IsEmbedding (W.motion L z P hd he t) := by
  let : CompactSpace W.patch := isCompact_iff_compactSpace.mp W.compact
  have h : Continuous (W.position L z hd he t) :=
    ((continuous_const (y := 1+d)).smul ((W.smooth v.val).continuous.comp
      ((continuous_const (y := t.val)).prodMk continuous_subtype_val))).subtype_mk _ |>.prodMk (continuous_const (y := z))
  apply (P.level.continuous.comp ((cap_continuous L).comp h)).isClosedEmbedding _ |>.isEmbedding
  intro p u e
  have eq := cap_injective L (P.level.injective e)
  exact Subtype.ext (W.inj (mem_sphere_zero_iff_norm.mp v.property) t p.property.1 u.property.1
    (smul_right_injective (V (q+1)) (by linarith : (1+d) ≠ 0)
      (congrArg (fun w => w.1.val) eq)))

variable {k : ℕ} {s : Set (Euclidean k)} {x : s}

lemma forward (closed : ClosedSpace M) (hd : 0 < d) (he : η < L.depth)
    (t : s → unitInterval) (p : s → W.patch)
    (h : Good x (fun a => ((t a).val,(p a).val))) :
    charts P.N.presentation s (fun a => W.motion L z P hd he (t a) (p a)) x := by
  apply cap_plot L G closed P (fun a => W.position L z hd he (t a) (p a))
  exact germMap h (fun u => ((1+d) • W.sweep v.val u.1 u.2,z.val))
    (((contDiff_const (c := 1+d)).smul (W.smooth v.val)).prodMk (contDiff_const (c := z.val)))

lemma backward (closed : ClosedSpace M) (hd : 0 < d) (he : η < L.depth)
    (t : unitInterval) (p : s → W.patch)
    (h : charts P.N.presentation s (W.motion L z P hd he t ∘ p) x) :
    Good x (fun a => (p a).val) := by
  have hp : ContinuousAt p x := (W.embedding L z P hd he t).isInducing.continuousAt_iff.mpr h.1
  have hq := (Seam.cap_chart L G closed P).2 _ k s (W.position L z hd he t ∘ p) x rfl |>.mpr h
  have hf : Good x (fun a => W.sweep v.val t (p a).val) := by
    have hg : Good x (fun a => ((1+d) • W.sweep v.val t (p a).val,z.val)) := hq
    have hi := germMap (germFst hg) (fun a => (1+d)⁻¹ • a) (by fun_prop)
    simpa only [inv_smul_smul₀ (by linarith : (1+d) ≠ 0)] using hi
  obtain ⟨F,hF,eF⟩ := W.inverse (mem_sphere_zero_iff_norm.mp v.property) (p x).property.1 t
  apply germChange _ (substitution hf hF)
  filter_upwards [(continuous_subtype_val.continuousAt.comp hp).eventually eF] with a ha
  exact ha (p a).property.1

lemma finish (hd : 0 < d) (he : η < L.depth) (p : W.patch) :
    W.motion L z P hd he 1 p ∈ range (P.level ∘ LevelCharts.old T) := by
  let u := W.position L z hd he 1 p
  have gt : 1 < ‖u.1.val‖ := by
    change 1 < ‖(1+d) • W.sweep v.val 1 p.val‖
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+d)]
    exact W.endBound.trans_le (mul_le_mul_of_nonneg_left
      (W.finish_bound (mem_sphere_zero_iff_norm.mp v.property) p.property.1) (by linarith))
  have ho : outer L u := by unfold outer; linarith [L.pos]
  let b := polar L u ho
  have hb : 0 < b.2.val := sub_pos.mpr gt
  obtain ⟨w,hw,eq⟩ := shell L u gt.le
  have hn : w.val ∉ range T.a := by
    rw [hw]
    exact (L.strip _ _ hb b.2.property.2.le).2
  exact ⟨⟨w.val,hn⟩,congrArg P.level eq.symm⟩

lemma contacts (hd : 0 < d) (he : η < L.depth) (t : unitInterval) (p : W.patch)
    (w : exterior T) (e : W.motion L z P hd he t p = P.level (keep T w)) :
    w.val ∈ BandArcSpec.annulus L z η := by
  let u := W.position L z hd he t p
  have eq : cap L u = keep T w := P.level.injective e
  obtain ⟨b,hb,hv⟩ := old_coordinates L eq
  have h0 : 0 ≤ b.2.val := sign_of_exterior L.germ (widenL L b)
    (show radialBand L b ∈ exterior T from hv.symm ▸ w.property)
  have h1 : b.2.val ≤ η := by
    have hn : ‖u.1.val‖ < 1+η := W.radius hd t p
    rw [← hb] at hn
    change ‖(1+b.2.val) • b.1.1.val‖ < _ at hn
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+b.2.val),
      mem_sphere_zero_iff_norm.mp b.1.1.property,mul_one] at hn
    linarith
  have hz : b.1.2 = z := congrArg Prod.snd hb
  exact ⟨b.1.1,(widenL L b).2,⟨h0,h1⟩,by rw [← hz]; exact hv.symm⟩

lemma collar (hd : 0 < d) (he : η < L.depth) (t : unitInterval) (p : W.patch)
    (hp : W.b ≤ ‖p.val‖^2) : W.motion L z P hd he t p = W.motion L z P hd he 0 p := by
  apply congrArg P.level
  apply congrArg (cap L)
  refine Prod.ext (Subtype.ext ?_) rfl
  change (1+d) • W.sweep v.val t p.val = (1+d) • W.sweep v.val 0 p.val
  rw [W.outside _ _ _ hp,W.start]

lemma parallel_patch (hd : 0 < d) (he : η < L.depth) (ne : y ≠ v)
    (D : Ioo (-L.germ.width) L.germ.width) (hD : D.val = d) :
    ∃ O : Set (S q), IsOpen O ∧ y ∈ O ∧ ∀ u ∈ O, ∃ (p : W.patch) (w : exterior T),
      ‖p.val‖^2 < W.a ∧ w.val = L.germ.radial ((u,z),D) ∧
      W.motion L z P hd he 1 p = P.level (keep T w) := by
  have hg := W.covers (mem_sphere_zero_iff_norm.mp v.property)
    (mem_sphere_zero_iff_norm.mp y.property) (mt Subtype.ext ne) W.parallel
  obtain ⟨O,sub,op,hy⟩ := mem_nhds_iff.mp
    ((continuous_subtype_val.tendsto y).eventually hg)
  refine ⟨O,op,hy,fun u hu => ?_⟩
  obtain ⟨a,ha,ha',ea⟩ := (show ‖u.val‖ = 1 → ∃ p, ⟪v.val,p⟫_ℝ = 0 ∧
    ‖p‖^2 < W.a ∧ W.sweep v.val 1 p = u.val from sub hu)
    (mem_sphere_zero_iff_norm.mp u.property)
  let p : W.patch := ⟨a,ha,(ha'.trans (W.gap.trans W.rim)).le⟩
  let r := W.position L z hd he 1 p
  have er : r.1.val = (1+d) • u.val := congrArg (fun b => (1+d) • b) ea
  have hr : ‖r.1.val‖ = 1+d := by
    rw [er,norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+d),
      mem_sphere_zero_iff_norm.mp u.property,mul_one]
  obtain ⟨w,hw,ew⟩ := shell L r (by linarith)
  refine ⟨p,w,ha',hw.trans ?_,congrArg P.level ew⟩
  apply congrArg L.germ.radial
  refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) (Subtype.ext ?_)
  · change ‖r.1.val‖⁻¹ • r.1.val = _
    rw [hr,er,inv_smul_smul₀ (by linarith : 1+d ≠ 0)]
  change ‖r.1.val‖-1 = D.val
  linarith

end Window

/-- Any open corridor around the compact target annulus contains
a slightly longer annulus at the same angle. -/
lemma enlarge {T : Datum M q r} (L : BandArcSpec.Collar T) (z : S r)
    {O : Set M} (op : IsOpen O) (hd : d ∈ Ioo 0 L.depth)
    (h : BandArcSpec.annulus L z d ⊆ O) :
    ∃ η ∈ Ioo d L.depth, BandArcSpec.annulus L z η ⊆ O := by
  let D := BandArcs.coord L d ⟨hd.1.le,hd.2.le⟩
  let f := fun p : S q × Ioo (-L.germ.width) L.germ.width => L.germ.radial ((p.1,z),p.2)
  have cf : Continuous f :=
    L.germ.patch.1.continuous.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)
  have sub : univ ×ˢ ({D} : Set (Ioo (-L.germ.width) L.germ.width)) ⊆ f ⁻¹' O := by
    rintro ⟨u,b⟩ ⟨_,hb⟩
    change b = D at hb
    subst b
    exact h ⟨u,D,⟨hd.1.le,le_rfl⟩,rfl⟩
  obtain ⟨U,V,_,ov,u,v,inside⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
    (op.preimage cf) sub
  obtain ⟨ε,he,sb⟩ := Metric.isOpen_iff.mp ov D (v rfl)
  obtain ⟨η,h1,h2⟩ := exists_between (lt_min hd.2 (lt_add_of_pos_right d he))
  refine ⟨η,⟨h1,(lt_min_iff.mp h2).1⟩,?_⟩
  rintro _ ⟨x,b,hb,rfl⟩
  rcases le_or_gt b.val d with hl|hl
  · exact h ⟨x,b,⟨hb.1,hl⟩,rfl⟩
  apply inside (a := (x,b))
  refine ⟨u (mem_univ _),sb ?_⟩
  change dist b.val d < ε
  rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hl)]
  linarith [(lt_min_iff.mp h2).2,hb.2]

end Sweep

namespace Sweep
open BandArcSpec BandTubeSpec Set Filter Seam
open scoped InnerProductSpace

variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

def stub : Set (Coord q r) :=
  Icc 0 (1-D.δ/2) ×ˢ Metric.closedBall 0 (D.δ/2) ×ˢ Metric.closedBall 0 (D.δ/2)

lemma stub_sub : stub D ⊆ box q r D.δ := by
  intro p hp
  have h := D.small.1
  refine ⟨⟨by linarith [hp.1.1],by linarith [hp.1.2]⟩,
    Metric.closedBall_subset_ball (by linarith) hp.2.1,
    Metric.closedBall_subset_ball (by linarith) hp.2.2⟩

def safe : Set M :=
  Z.W k ∩ (H.L (.inl (i k))).region ∩ (D.tube k '' stub D)ᶜ

lemma room :
    ∃ η ∈ Ioo (H.d k).val (H.L (.inl (i k))).depth,
      annulus (H.L (.inl (i k))) (H.z k) η ⊆ safe D Z k := by
  have hs : IsCompact (stub D) := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have cl := (hs.image_of_continuousOn ((D.smooth k).continuousOn.mono (stub_sub D))).isClosed
  apply enlarge _ _ (((Z.op k).inter (H.L _).op).inter cl.isOpen_compl) (H.small k)
  intro p hp
  refine ⟨⟨Z.covers k (.inr hp),Corridor.capRegion H hp⟩,?_⟩
  rintro ⟨u,hu,rfl⟩
  have h := ((D.clear k u (stub_sub D hu)).2 k hp).2.1
  linarith [hu.1.2,D.small.1]

/-- The initial disk has axial height 1+d. Its radial size, expressed
in the time coordinate of the tube, determines where the graph stops. -/
def stop (p : V (q+1)) : ℝ :=
  1 - ((1+(H.d k).val)*(‖(H.v k).val+p‖-1))/(D.ends k).b

lemma stop_zero : stop D k 0 = 1 := by
  simp [stop,mem_sphere_zero_iff_norm.mp (H.v k).property]

lemma stop_le {p : V (q+1)} (hp : ⟪(H.v k).val,p⟫_ℝ = 0) : stop D k p ≤ 1 := by
  have h : 1 ≤ ‖(H.v k).val+p‖ := by
    nlinarith [Profile.flat_norm (mem_sphere_zero_iff_norm.mp (H.v k).property) hp,
      sq_nonneg ‖p‖,norm_nonneg ((H.v k).val+p)]
  exact sub_le_self _ (div_nonneg (mul_nonneg (by linarith [(H.small k).1])
    (sub_nonneg.mpr h)) (D.ends k).bpos.le)

lemma stop_eq (p : V (q+1)) :
    1 + ((H.d k).val + (D.ends k).b*(1-stop D k p)) =
      (1+(H.d k).val)*‖(H.v k).val+p‖ := by
  rw [stop,sub_sub_cancel,mul_div_cancel₀ _ (D.ends k).bpos.ne']
  ring

lemma end_angle : (D.ends k).dst.e 0 = H.z k := (D.ends k).dst.base

end Sweep

namespace Edges
open BandPinchSpec MeridianSpec Filter
open scoped InnerProductSpace
section Local
variable {C B T : Datum M q r} {u v X Y : S q} {R : BandPinch.Orth q}
    {L : Path (core C u) (core T v)} {h : ℝ}

/-- A core homotopy supported in the model disk. -/
structure Reduction (C B T : Datum M q r) (u v : S q) (R : BandPinch.Orth q)
    (L : Path (core C u) (core T v)) (h : ℝ) where
  wind : C(unitInterval × S q,M)
  model : Model C T u v R L h ⟨fun x => wind (1,x),
    wind.continuous.comp (continuous_const.prodMk continuous_id)⟩
  start : ∀ x, wind (0,x) = core B x
  fixed : ∀ t x, x ∉ N u h → wind (t,x) = core C x

lemma pole (u : S q) (hh : 0 < h) : u ∈ N u h :=
  ⟨0,by simp,by simp; linarith,by simp [ξ,BandPinch.fixedNorm]⟩

lemma outer_mem (hh : 0 < h) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0)
    (hx : X.val = ξ u (((‖p‖-2*h)/h) • p)) (ht : ‖p‖ ∈ Icc (2*h) (3*h)) :
    X ∈ N u h := by
  refine ⟨_,by rw [real_inner_smul_right,hp,mul_zero],?_,hx⟩
  have h0 := div_nonneg (sub_nonneg.mpr ht.1) hh.le
  rw [norm_smul,Real.norm_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hh).mpr (by linarith [ht.2]))).trans ht.2

/-- Reuse the model on an edge whose changed patch has not yet been touched. -/
def Reduction.transfer (D : Reduction C B T u v R L h) (hh : 0 < h)
    {U : Set (S q)} (op : IsOpen U) (sub : N u h ⊆ U)
    {C' B' : Datum M q r} (hc : EqOn (core C') (core C) (closure U))
    (hb : EqOn (core B') (core B) (closure U))
    (off : EqOn (core B') (core C') Uᶜ) (e : core C' u = core C u) :
    Reduction C' B' T u v R (L.cast e rfl) h := by
  classical
  let g := fun z : unitInterval × S q => if z.2 ∈ U then D.wind z else core C' z.2
  have cg : Continuous g := by
    apply Continuous.if _ D.wind.continuous ((BandPinch.coreEmb C').continuous.comp continuous_snd)
    intro z hz
    have hz' : z.2 ∈ closure U :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage continuous_snd) hz.1
    have hz'' : z.2 ∉ U := by
      intro h'
      exact hz.2 (mem_interior_iff_mem_nhds.mpr ((op.preimage continuous_snd).mem_nhds h'))
    exact (D.fixed _ _ (fun h => hz'' (sub h))).trans (hc hz').symm
  have ext (t) (x) (hx : x ∉ N u h) : g (t,x) = core C' x := by
    by_cases hu : x ∈ U
    · exact (ite_eq_left hu).trans ((D.fixed t x hx).trans (hc (subset_closure hu)).symm)
    exact ite_eq_right hu
  refine ⟨⟨g,cg⟩,⟨ext 1,?_,?_,?_⟩,?_,ext⟩
  · intro x p hp ex ht
    obtain ⟨y,ey,eq⟩ := D.model.outer x p hp ex ht
    have hy := sub (outer_mem hh hp ey ht)
    have hx := sub (show x ∈ N u h from ⟨p,hp,ht.2,ex⟩)
    exact ⟨y,ey,(ite_eq_left hx).trans (eq.trans (hc (subset_closure hy)).symm)⟩
  · intro x p hp ex ht
    obtain ⟨t,et,eq⟩ := D.model.neck x p hp ex ht
    have hx := sub (show x ∈ N u h from ⟨p,hp,by linarith [ht.2],ex⟩)
    exact ⟨t,et,(ite_eq_left hx).trans eq⟩
  · intro x p hp ex ht
    obtain ⟨y,ey,eq⟩ := D.model.innerDisk x p hp ex ht
    have hx := sub (show x ∈ N u h from ⟨p,hp,by linarith,ex⟩)
    exact ⟨y,ey,(ite_eq_left hx).trans eq⟩
  intro x
  by_cases hx : x ∈ U
  · exact (ite_eq_left hx).trans ((D.start x).trans (hb (subset_closure hx)).symm)
  exact (ite_eq_right hx).trans (off hx).symm

lemma cast_adjust {P : Set (Datum M q r)} {a b a' b' : M} {p d : Path a b}
    (ha : a' = a) (hb : b' = b) (e : Adjust P a b p d) :
    Adjust P a' b' (p.cast ha hb) (d.cast ha hb) := by
  subst a'; subst b'; exact e

lemma Reduction.paths (D : Reduction C B T u v R L h) (hh : 0 < h)
    {P : Set (Datum M q r)} (incl : T ∈ P)
    {X Z : S q} (δ : Path X Z) (hx : X ∉ N u h) (hz : Z ∉ N u h)
    {a b : M} (xa : a = core C X) (zb : b = core C Z)
    (xa' : a = core B X) (zb' : b = core B Z) :
    Adjust P a b ((along C δ).cast xa zb) ((along B δ).cast xa' zb') :=
  cast_adjust xa zb (BandPathChange.result P C B T incl u v R L h hh _ D.model D.wind
    D.start (fun _ => rfl) D.fixed X Z δ hx hz (xa'.symm.trans xa) (zb'.symm.trans zb)).1

open BandMeridians BandArcs

lemma square (A : BandArcSpec.Collar T) (z : S r) (d : High A) (β : Path v Y)
    (w : Path (tip A Y z d) (core T Y)) (hw : (stem A Y z d).Homotopic w.symm) :
    let ct := tipCont A continuous_id (continuous_const (y := z)) (continuous_const (y := d))
    ((β.map ct).trans w).Homotopic ((stem A v z d).symm.trans (along T β)) := by
  intro ct
  let g : C(S q,M) := ⟨core T,(BandPinch.coreEmb T).continuous⟩
  let f : C(S q,M) := ⟨fun u => tip A u z d,ct⟩
  let F : g.Homotopy f :=
    ⟨⟨fun p => stem A p.2 z d p.1,(stemCont A continuous_id
      (continuous_const (y := z)) (continuous_const (y := d))).comp continuous_swap⟩,
      fun x => (stem A x z d).source,fun x => (stem A x z d).target⟩
  have hr := hw.symm₂.symm
  rw [Path.symm_symm] at hr
  exact ((Path.Homotopic.refl _).hcomp hr).trans
    (Path.Homotopic.map_trans_evalAt F.symm β)

lemma regroup {a b c d e f : M} (l : Path a b) (p : Path b c) (r : Path c d)
    (s : Path d e) (w : Path e f) :
    ((l.trans ((p.trans r).trans s)).trans w).Homotopic
      (((l.trans p).trans r).trans (s.trans w)) := by
  exact (((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (.refl _)).trans
    ((Path.Homotopic.trans_assoc _ _ _).trans
      ((Path.Homotopic.trans_assoc _ _ _).symm.hcomp (.refl _))))

end Local
open BandMeridians BandArcs
variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

def height (H : BandArcSpec.System c T A F i j x y γ) (k : Fin n) :
    High (H.L (.inl (i k))) := ⟨(H.d k).val,(H.small k).1,(H.small k).2.le⟩

def wire (H : BandArcSpec.System c T A F i j x y γ) (k : Fin n) :
    Path (core (A (j k)) (H.u k)) (core (T (i k)) (H.v k)) :=
  ((BandArcs.radius (A (j k)) (H.u k) (H.w k)).trans (H.arc k)).trans
    (stem (H.L (.inl (i k))) (H.v k) (H.z k) (height H k)).symm

lemma marked (e : Marked H D k) :
    ∃ (α : Path (x (j k)) (H.u k)) (β : Path (H.v k) (y (i k))),
      Source α ∧ Target (D.ends k).change (tangent (x (j k)) (H.u k)) β ∧
      (((along (A (j k)) α).trans (wire H k)).trans
        (along (T (i k)) β)).Homotopic (γ k) := by
  obtain ⟨_,_,_,α,β,p,w,ha,hb,hp,hw,eq⟩ := e
  have ep : p = BandArcs.radius (A (j k)) (H.u k) (H.w k) := by
    ext t
    exact hp t
  subst p
  have ret := returnPath (H.L (.inl (i k))) (y (i k)) (H.z k) (height H k) w hw
  have move := square (H.L (.inl (i k))) (H.z k) (height H k) β w ret
  refine ⟨α,β,ha,hb,?_⟩
  unfold wire
  exact (regroup _ _ _ _ _).trans (((Path.Homotopic.refl _).hcomp move.symm).trans eq)

/-- Geometric information required for just one replacement. -/
structure Single (B : Datum M q r) where
  h : ℝ
  pos : 0 < h
  small : N (H.u k) h ⊆ Z.U k
  old : ∀ z : Foot q r, z.1 ∉ Z.U k → B.a z = (A (j k)).a z
  near : ∀ z : Foot q r, z.1 ∈ Z.U k → B.a z ∈ Z.W k
  avoid : Disjoint (range B.a) (range (T (i k)).a)
  across : Corridor.LocalSweep (A (j k)) B (T (i k)) (Z.W k) (Z.U k)
  red : Reduction (A (j k)) B (T (i k)) (H.u k) (H.v k) (D.ends k).change (wire H k) h
  hit : core B (H.u k) = BandArcSpec.slice (H.L (.inl (i k))) (H.z k) (H.d k) (y (i k))
  patch : ∃ W : Set (S q), IsOpen W ∧ y (i k) ∈ W ∧
    BandArcSpec.slice (H.L (.inl (i k))) (H.z k) (H.d k) '' W ⊆ core B '' Z.U k
  center : ∀ t, (∃ a : Ioo (-(H.L (.inl (i k))).germ.width) (H.L (.inl (i k))).germ.width,
      a.val ∈ Icc 0 (H.d k).val ∧ red.wind (t,H.u k) =
        (H.L (.inl (i k))).germ.radial ((y (i k),H.z k),a)) ∨
      ∃ a : Surgery.D r, red.wind (t,H.u k) = (T (i k)).a (y (i k),a)

lemma route {B : Datum M q r} (b : Single D Z k B) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (e : Marked H D k) : Route (A (j k)) B (T (i k)) (x (j k)) (y (i k)) (γ k) (Z.U k) := by
  obtain ⟨α,β,ha,hb,hm⟩ := marked D k e
  have hx : x (j k) ∉ N (H.u k) b.h :=
    fun h => Corridor.base Z k (subset_closure (b.small h))
  exact (BandPinch.result hq hr (A (j k)) B (T (i k)) (x (j k)) (y (i k))
    (H.u k) (H.v k) (D.ends k).change (ε k) e.2.1 e.1 e.2.2.1 (D.ends k).sign
    α β ha hb (wire H k) b.h b.pos _ b.red.model b.red.wind b.red.start (fun _ => rfl)
    (b.old (_,Surgery.center r) (fun h => Corridor.base Z k (subset_closure h)))
    (fun t => b.red.fixed t _ hx) (γ k)).2 hm (Z.U k) (Z.patches k).2.1
      (H.L (.inl (i k))).germ (H.z k) (H.d k) (H.small k).1 b.hit b.patch b.center

variable (C : Assembly.Changes A j Z.U (Corridor.protectedSet T F))
    (b : ∀ k, Single D Z k (C.B k))

lemma start (s : Set (Fin n)) (a : J) :
    core (C.partialSum s a) (x a) = core (A a) (x a) :=
  C.unchanged s a (x a) (by intro l e; rw [← e]; exact Corridor.base Z l)

lemma atPole (s : Set (Fin n)) (hk : k ∉ s) :
    core (C.partialSum s (j k)) (H.u k) = core (A (j k)) (H.u k) :=
  Assembly.before C s k hk (H.u k,Surgery.center r) (subset_closure (Z.patches k).2.1)

def reduction (s : Set (Fin n)) (hk : k ∉ s) :
    Reduction (C.partialSum s (j k)) (C.partialSum (insert k s) (j k))
      (T (i k)) (H.u k) (H.v k) (D.ends k).change
      ((wire H k).cast (atPole Z k C s hk) rfl) (b k).h :=
  (b k).red.transfer (b k).pos (Z.patches k).1 (b k).small
    (fun u hu => Assembly.before C s k hk (u,Surgery.center r) hu)
    (fun u hu => Assembly.afterInsert C s k hk (u,Surgery.center r) hu)
    (fun u hu => C.stable s (u,Surgery.center r) (.inr hu)) _

def path (s : Set (Fin n)) (hk : k ∉ s) (α : Path (x (j k)) (H.u k)) :=
  (along (C.partialSum s (j k)) α).cast (start Z C s (j k)).symm (atPole Z k C s hk).symm

include b in
lemma step (s : Set (Fin n)) (l : Fin n) (hl : l ∉ s) (hk : k ∉ insert l s)
    (α : Path (x (j k)) (H.u k)) {P : Set (Datum M q r)} (incl : T (i l) ∈ P) :
    Adjust P _ _ (path Z k C s (fun h => hk (.inr h)) α)
      (path Z k C (insert l s) hk α) := by
  by_cases e : j k = j l
  · have hne : k ≠ l := fun a => hk (.inl a)
    have h (a : J) (ha : a = j l) (δ : Path (x a) (H.u k))
        {p q' : M} (hp : p = core (C.partialSum s a) (x a))
        (hq : q' = core (C.partialSum s a) (H.u k))
        (hp' : p = core (C.partialSum (insert l s) a) (x a))
        (hq' : q' = core (C.partialSum (insert l s) a) (H.u k)) :
        Adjust P p q' ((along (C.partialSum s a) δ).cast hp hq)
          ((along (C.partialSum (insert l s) a) δ).cast hp' hq') := by
      subst a
      apply (reduction D Z l C b s hl).paths (b l).pos incl δ _ _ hp hq hp' hq'
      · exact fun hx => Corridor.base Z l (subset_closure ((b l).small hx))
      exact fun hz => Set.disjoint_left.mp (Corridor.patchSeparation Z hne)
        (subset_closure (Z.patches k).2.1) (subset_closure ((b l).small hz))
    exact h _ e α _ _ _ _
  have eq : path Z k C (insert l s) hk α = path Z k C s (fun h => hk (.inr h)) α := by
    ext t
    exact C.stable s (α t,Surgery.center r) (.inl (Ne.symm e))
  rw [eq]
  exact .start

include b in
lemma adjustments (s : Set (Fin n)) (hk : k ∉ s) (α : Path (x (j k)) (H.u k)) :
    Adjust ((fun l => T (i l)) '' s) _ _ (along (A (j k)) α) (path Z k C s hk α) := by
  let P := (fun l => T (i l)) '' s
  have aux (t : Set (Fin n)) (ht : t ⊆ s) :
      Adjust P _ _ (along (A (j k)) α) (path Z k C t (fun h => hk (ht h)) α) := by
    induction t, Set.toFinite t using Set.Finite.induction_on with
    | empty =>
      have eq : path Z k C ∅ (by simp) α = along (A (j k)) α := by
        ext u
        exact C.offPatch ∅ (α u,Surgery.center r) (by simp)
      rw [eq]
      exact .start
    | @insert l t hl _ ih =>
      exact BandPathChange.transitive (ih (subset_insert _ _ |>.trans ht))
        (step D Z k C b t l hl (fun h => hk (ht h)) α ⟨l,ht (mem_insert _ _),rfl⟩)
  exact aux s Subset.rfl

include b in
lemma comparison (hq : 1 ≤ q) (hr : 1 ≤ r) (e : Marked H D k)
    (s : Set (Fin n)) (hk : k ∉ s) :
    Comparison ((fun l => T (i l)) '' s)
      (C.partialSum s (j k)) (C.partialSum (insert k s) (j k)) (T (i k))
      (x (j k)) (y (i k)) ((γ k).cast (start Z C s (j k)) rfl) (ε k) := by
  obtain ⟨α,β,ha,hb,hm⟩ := marked D k e
  let E := reduction D Z k C b s hk
  have hx : x (j k) ∉ N (H.u k) (b k).h :=
    fun h => Corridor.base Z k (subset_closure ((b k).small h))
  apply (BandPinch.result hq hr _ _ _ (x (j k)) (y (i k)) (H.u k) (H.v k)
    (D.ends k).change (ε k) e.2.1 e.1 e.2.2.1 (D.ends k).sign α β ha hb _
    (b k).h (b k).pos _ E.model E.wind E.start (fun _ => rfl)
    ((E.start _).symm.trans (E.fixed 0 _ hx)) (fun t => E.fixed t _ hx) _).1
  have adj := BandPathChange.suffix
    (BandPathChange.suffix (adjustments D Z k C b s hk α) (wire H k)) (along (T (i k)) β)
  exact cast_adjust (start Z C s (j k)) rfl
    (BandPathChange.transitive (Adjust.deform .start hm.symm) adj)

def Realization : Prop :=
  ∀ {M : Space} {q r : ℕ}, ClosedSpace M → 1 ≤ q → 1 ≤ r →
  ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] {n : ℕ}
    {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
    {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
    {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
    {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
    (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n), Marked H D k →
    ∃ B, Nonempty (Single D Z k B)

theorem assemble (single : Realization) : BandRoundingSpec.result := by
  intro M q r cl ori dim hq hr I J K _ _ _ T A F family sep n i j x y γ ε c H₀ D₀
  let := cl.1
  obtain ⟨H,D,e⟩ := BandMeridians.result cl ori dim hq hr T A F sep n i j x y γ ε c H₀ D₀
  obtain ⟨Z⟩ := Corridor.zones H
  choose B hB using fun k => single cl hq hr D Z k (e k)
  let a := fun k => Classical.choice (hB k)
  let C := Corridor.changes Z B (fun k => (a k).old) (fun k => (a k).near) (fun k => (a k).avoid)
  have b : ∀ k, Single D Z k (C.B k) := a
  refine ⟨C.partialSum,Z.U,C.empty,fun k => ⟨(Z.patches k).1,Corridor.base Z k⟩,
    fun k l h _ => Corridor.patchSeparation Z h,Assembly.family C sep,start Z C,?_⟩
  intro s k hk
  refine ⟨C.otherFixed s k,fun z hz => C.stable s z (.inr hz),?_,
    Corridor.across Z C (fun l => (b l).near) s k hk (b k).across,
    start Z C s (j k),comparison D Z k C b hq hr (e k) s hk⟩
  rintro rfl
  rw [insert_empty_eq,C.singleton]
  exact route D Z k (b k) hq hr (e k)

end Edges

namespace Sweep
open BandPinchSpec Filter NormedSpace
open scoped InnerProductSpace ContDiff

def project (u : S q) (x : V (q+1)) := (⟪u.val,x⟫_ℝ)⁻¹ • x - u.val

lemma project_perp (u x : S q) (hx : 0 < ⟪u.val,x.val⟫_ℝ) :
    ⟪u.val,project u x.val⟫_ℝ = 0 := by
  rw [project,inner_sub_right,real_inner_smul_right,BandPinch.self,inv_mul_cancel₀ hx.ne',
    sub_self]

lemma restore (u x : S q) (hx : 0 < ⟪u.val,x.val⟫_ℝ) :
    x.val = ξ u (project u x.val) := by
  rw [ξ,project,add_sub_cancel,normalize_smul_of_pos (inv_pos.mpr hx),BandPinch.fixedNorm]

lemma proj_center (u : S q) : project u u.val = 0 := by simp [project]

lemma read_slope {u x : S q} {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) (he : x.val = ξ u p) :
    0 < ⟪u.val,x.val⟫_ℝ ∧ project u x.val = p := by
  have hn := norm_normalize_eq_one_iff.mp (show ‖normalize (u.val+p)‖ = 1 from
    by change ‖ξ u p‖ = 1; rw [← he,BandPinch.unitNorm])
  have e : ⟪u.val,x.val⟫_ℝ = ‖u.val+p‖⁻¹ := by
    rw [he,ξ,NormedSpace.normalize,real_inner_smul_right,inner_add_right,BandPinch.self,hp]; ring
  rw [project,e,he,ξ,NormedSpace.normalize,inv_inv,smul_inv_smul₀ (norm_ne_zero_iff.mpr hn)]
  exact ⟨inv_pos.mpr (norm_pos_iff.mpr hn),add_sub_cancel_left _ _⟩

lemma proj_regular (u : S q) {x : V (q+1)} (hx : 0 < ⟪u.val,x⟫_ℝ) :
    ∀ᶠ v in 𝓝 x, ContDiffAt ℝ ∞ (project u) v := by
  have h : ContDiff ℝ ∞ (fun a => ⟪u.val,a⟫_ℝ) := contDiff_const.inner ℝ contDiff_id
  filter_upwards [h.continuous.continuousAt.eventually (lt_mem_nhds hx)] with v hv
  exact ((h.contDiffAt.inv (ne_of_gt hv)).smul contDiffAt_id).sub contDiffAt_const

lemma norm_ne (u : S q) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) :
    u.val + p ≠ 0 := by
  intro e
  have h := congrArg (fun x => ⟪u.val,x⟫_ℝ) e
  simp [inner_add_right,hp] at h

lemma slope_regular (u : S q) {p : V (q+1)} (hp : ⟪u.val,p⟫_ℝ = 0) :
    ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (ξ u) z := by
  have h : ContDiff ℝ ∞ (fun z => u.val + z) := contDiff_const.add contDiff_id
  filter_upwards [h.continuous.continuousAt.eventually_ne (norm_ne u hp)] with z hz
  exact ((h.contDiffAt.norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul h.contDiffAt

lemma shrink_N (u : S q) {P : S q → Prop} (hp : ∀ᶠ x in 𝓝 u, P x) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ N u h, P x := by
  let f := fun z : V (q+1) => if hz : u.val + z ≠ 0 then
    (⟨ξ u z,mem_sphere_zero_iff_norm.mpr (norm_normalize hz)⟩ : S q) else u
  have cf : ContinuousAt f 0 := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (slope_regular u (p := 0) (by simp)).self_of_nhds.continuousAt.congr
    filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
      (norm_ne u (p := 0) (by simp))] with z hz
    change u.val + z ≠ 0 at hz
    simp only [f,dite_eq_left hz,Function.comp_apply]
  have e : f 0 = u := by
    simp [f,ξ,BandPinch.fixedNorm,ne_zero_of_mem_unit_sphere u]
  have ev := cf.eventually (show ∀ᶠ x in 𝓝 (f 0), P x by rwa [e])
  obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp ev
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ/3 by positivity)] with h hh
  rintro x ⟨p,hp,hb,he⟩
  have hpx : f p = x := by
    unfold f
    rw [dite_eq_left (norm_ne u hp)]
    exact Subtype.ext he.symm
  rw [← hpx]
  apply sub
  rw [Metric.mem_ball,dist_zero_right]
  linarith [hh.2]

end Sweep

namespace Sweep
open BandTubeSpec BandArcSpec Filter NormedSpace
open SmoothManifolds.ModelData
open scoped InnerProductSpace Manifold ContDiff

variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

lemma chart_plots {l : ℕ} {s : Set (Euclidean l)} {o : s} {g : s → Coord q r}
    (hc : ContinuousAt g o) (hg : g o ∈ box q r D.δ) :
    Atlas.Plot g o ↔ charts M.presentation s (D.tube k ∘ g) o := by
  have op : IsOpen (box q r D.δ) :=
    isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  have reg : BandTubes.Regular M (D.tube k) (g o) :=
    ⟨(op.eventually_mem hg).mono fun _ h =>
      (D.smooth k).contMDiffAt (op.mem_nhds h),D.rank _ _ hg⟩
  obtain ⟨hs,hr⟩ := BandTubes.chartRank reg
  constructor
  · intro h
    apply Atlas.chartPlot ((reg.1.self_of_nhds.continuousAt).comp hc)
    exact Rounding.plot_comp_near h hs EventuallyEq.rfl
  intro h
  obtain ⟨v,sm,inv,_⟩ := Rounding.inverse_euclidean hs hr.bijective
  exact Rounding.plot_comp_near (Atlas.plotChart (M := M) h) sm (hc.eventually inv)

lemma disk_coord {l : ℕ} {s : Set (Euclidean l)} {o : s} {g : s → S q}
    {u : S q} (E : DiskChart q u) (hg : g o ∈ E.e.target)
    (hc : ContinuousAt g o) :
    Atlas.Plot (fun a => (g a).val) o ↔ Atlas.Plot (E.e.symm ∘ g) o := by
  constructor
  · intro h
    let a : V (q+1) → Rounding.ambientSpace q 0 := fun v => (v,0)
    let f := Rounding.normalizeFirst (q := 0) u ∘ a
    have eq (w : S q) : (f w.val).1 = w :=
      congrArg Prod.fst (Rounding.normalize_inc u (w,(0 : V 1)))
    have reg (z) (hz : z ≠ (0 : V (q+1))) :
        ContMDiffAt 𝓘(ℝ,V (q+1)) (Surgery.model q 0) ∞ f z :=
      (Rounding.smooth_normalize u (w := a z) hz).comp _
        ((contDiff_id.prodMk contDiff_const).contMDiff _)
    have ne := ne_zero_of_mem_unit_sphere (g o)
    have ev : ∀ᶠ z in 𝓝 (g o).val, (f z).1 ∈ E.e.target :=
      (reg _ ne).fst.continuousAt.eventually
        (E.e.open_target.eventually_mem (by change (f (g o).val).1 ∈ E.e.target; rw [eq]; exact hg))
    apply Rounding.plot_comp_near h (H := fun z => E.e.symm (f z).1)
    · filter_upwards [ev,eventually_ne_nhds ne] with z hz hn
      exact ((E.inverse.contMDiffAt (E.e.open_target.mem_nhds hz)).comp
        (f := fun y => (f y).1) z (reg z hn).fst).contDiffAt
    exact Eventually.of_forall fun z => congrArg E.e.symm (eq _)
  intro h
  apply Rounding.plot_comp_near h (H := fun p => (E.e p).val)
  · exact (E.e.open_source.eventually_mem (E.e.map_target hg)).mono fun _ hv =>
      BandTubes.diskSmooth E hv
  filter_upwards [hc.eventually (E.e.open_target.eventually_mem hg)] with a ha
  exact congrArg Subtype.val (E.e.right_inv ha)

end Sweep

namespace Sweep
open BandTubeSpec BandArcSpec Filter NormedSpace
open SmoothManifolds.ModelData
open scoped InnerProductSpace Manifold ContDiff
variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

def slot (a : S q) := (D.ends k).left.e.symm a

def offset (a : S q) := (D.ends k).change (project (H.u k) a.val)

def point (a : S q) (t : ℝ) : Coord q r := (t,slot D k a,0)

def bottom := -1/(D.ends k).a

lemma bottom_mul : (D.ends k).a * bottom D k = -1 :=
  mul_div_cancel₀ _ (D.ends k).apos.ne'

lemma bottom_neg : bottom D k < 0 :=
  div_neg_of_neg_of_pos (by norm_num) (D.ends k).apos

structure Start (a : S q) : Prop where
  north : 0 < ⟪(H.u k).val,a.val⟫_ℝ
  patch : a ∈ Z.U k
  domain : a ∈ (D.ends k).left.e.target
  small : ‖slot D k a‖ < D.δ/2
  room : 1-D.δ/2 < stop D k (offset D k a)
  near : ∀ t ∈ Icc (0:ℝ) 1, D.tube k (point D k a t) ∈ Z.W k

lemma slot_base : slot D k (H.u k) = 0 := by
  unfold slot
  exact ((congrArg _ (D.ends k).left.base).symm.trans
    ((D.ends k).left.e.left_inv (D.ends k).left.zero))

lemma starts : ∀ᶠ a in 𝓝 (H.u k), Start D Z k a := by
  let E := (D.ends k).left
  have u : H.u k ∈ E.e.target := by simpa only [E.base] using E.e.map_source E.zero
  have ct : ContinuousAt (slot D k) (H.u k) := E.e.symm.continuousAt u
  have hc : ContinuousAt (fun a => stop D k (offset D k a)) (H.u k) := by
    have cs : Continuous (stop D k) := by unfold stop; fun_prop
    exact cs.continuousAt.comp ((D.ends k).change.continuous.continuousAt.comp
      ((proj_regular _ (by rw [BandPinch.self]; norm_num)).self_of_nhds.continuousAt.comp
        continuous_subtype_val.continuousAt))
  have ev : ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ z ∈ box q r δ, D.tube k z ∈ Z.W k := by
    apply BandTubes.smallBox
    intro t
    have hm : BandTubes.line q r t ∈ box q r D.δ :=
      ⟨⟨by change _ < t.val; linarith [D.small.1,t.property.1],by change t.val < _; linarith [D.small.1,t.property.2]⟩,
        Metric.mem_ball_self D.small.1,Metric.mem_ball_self D.small.1⟩
    exact ((D.smooth k).continuousOn.continuousAt
      ((isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)).mem_nhds hm)).eventually
      ((Z.op k).eventually_mem (by rw [BandTubes.line,D.axis]; exact Z.covers k (.inl (.inr (mem_range_self t)))))
  obtain ⟨δ,hδ,hs⟩ := (ev.and self_mem_nhdsWithin).exists
  have hg : 1-D.δ/2 < stop D k (offset D k (H.u k)) := by
    rw [offset,proj_center,map_zero,stop_zero]; linarith [D.small.1]
  have hn : Continuous (fun a : S q => ⟪(H.u k).val,a.val⟫_ℝ) := by fun_prop
  have hp : ‖slot D k (H.u k)‖ < min (D.δ/2) δ := by
    rw [slot_base,norm_zero]; exact lt_min (half_pos D.small.1) hs
  filter_upwards [ct.norm.eventually (gt_mem_nhds hp),hc.eventually (lt_mem_nhds hg),
    (Z.patches k).1.eventually_mem (Z.patches k).2.1,E.e.open_target.eventually_mem u,
    hn.continuousAt.eventually (lt_mem_nhds (show 0 < ⟪(H.u k).val,(H.u k).val⟫_ℝ by
      rw [BandPinch.self]; norm_num))] with a ha hb hu he hne
  obtain ⟨h1,h2⟩ := lt_min_iff.mp ha
  refine ⟨hne,hu,he,h1,hb,fun t ht => hδ _ ?_⟩
  change 0 < δ at hs
  exact ⟨⟨by change _ < t; linarith [ht.1],by change t < _; linarith [ht.2]⟩,
    (by simpa only [Metric.mem_ball,dist_zero_right] using! h2),Metric.mem_ball_self hs⟩

variable {D Z k} {a b : S q} {t w : ℝ}

lemma Start.box (ha : Start D Z k a) (ht : t ∈ Ioo (-D.δ) (1+D.δ)) :
    point D k a t ∈ BandTubeSpec.box q r D.δ :=
  ⟨ht,(by simpa only [Metric.mem_ball,dist_zero_right] using! (ha.small.trans (half_lt_self D.small.1))),
    Metric.mem_ball_self D.small.1⟩

lemma Start.read (ha : Start D Z k a) : (D.ends k).left.e (slot D k a) = a :=
  (D.ends k).left.e.right_inv ha.domain

lemma Start.atRight (ha : Start D Z k a) :
    ((D.ends k).right.e (slot D k a)).val = (D.ends k).change a.val := by
  have eq := ((D.matching k).1 (slot D k a)
    ((by simpa only [Metric.mem_ball,dist_zero_right] using! (ha.small.trans (half_lt_self D.small.1))))).2.2.2.2
  rwa [ha.read] at eq

lemma move_axis (D : BandTubeSpec.System H ε) (k : Fin n) :
    (D.ends k).change (H.u k).val = (H.v k).val := by
  have eq := ((D.matching k).1 0 (Metric.mem_ball_self D.small.1)).2.2.2.2
  rw [(D.ends k).right.base,(D.ends k).left.base] at eq
  exact eq.symm

lemma Start.perp (ha : Start D Z k a) :
    ⟪(H.v k).val,offset D k a⟫_ℝ = 0 := by
  rw [offset,← move_axis D k,(D.ends k).change.inner_map_map]
  exact project_perp _ _ ha.north

lemma Start.restore (ha : Start D Z k a) :
    (D.ends k).change a.val = BandPinchSpec.ξ (H.v k) (offset D k a) := by
  conv_lhs => rw [Sweep.restore _ _ ha.north]
  rw [BandPinchSpec.ξ,BandPinchSpec.ξ,NormedSpace.normalize,NormedSpace.normalize,map_smul,map_add,move_axis,
    offset,← move_axis D k,← map_add,(D.ends k).change.norm_map]

lemma Start.top (ha : Start D Z k a) :
    stop D k (offset D k a) ∈ Icc 0 1 :=
  ⟨by linarith [ha.room,D.small.2],stop_le D k ha.perp⟩

def rayDisk (D : BandTubeSpec.System H ε) (k : Fin n) (t : ℝ)
    (ht : t ∈ Icc (bottom D k) 0) : Surgery.D r :=
  ⟨(1+(D.ends k).a*t) • (H.w k).val,by
    have hn := mul_le_mul_of_nonneg_left ht.1 (D.ends k).apos.le
    rw [bottom_mul] at hn
    rw [norm_smul,Real.norm_of_nonneg (by linarith : 0 ≤ 1+(D.ends k).a*t),
      BandPinch.unitNorm,mul_one]
    linarith [mul_nonpos_of_nonneg_of_nonpos (D.ends k).apos.le ht.2]⟩

def bridge (D : BandTubeSpec.System H ε) (k : Fin n) (a : S q) (t : ℝ) : M :=
  if ht : t ∈ Icc (bottom D k) 0 then (A (j k)).a (a,rayDisk D k t ht)
  else D.tube k (point D k a t)

lemma initial (D : BandTubeSpec.System H ε) (k : Fin n) (a : S q) :
    bridge D k a (bottom D k) = core (A (j k)) a := by
  unfold bridge
  rw [dite_eq_left (show bottom D k ∈ Icc (bottom D k) 0 from ⟨le_rfl,(bottom_neg D k).le⟩)]
  apply congrArg (fun y => (A (j k)).a (a,y))
  exact Subtype.ext (by simp [rayDisk,bottom_mul,Surgery.center])

lemma Start.tube (ha : Start D Z k a) (ht : t ∈ Ioo (-D.δ) (1+D.δ)) :
    bridge D k a t = D.tube k (point D k a t) := by
  unfold bridge
  split
  next hs =>
    obtain ⟨s,es,h⟩ := ((D.matching k).2.2 _ (ha.box ht)).1
      (hs.2.trans_lt D.small.1)
    change D.tube k (point D k a t) = BandArcSpec.slice _
      ((D.ends k).src.e 0) s ((D.ends k).left.e (slot D k a)) at h
    rw [ha.read,(D.ends k).src.base] at h
    rw [h]
    symm
    exact (H.L _).germ.agrees _ _ (by change _ = (1+s.val) • _; rw [es]; rfl)
  rfl

end Sweep

namespace Sweep
open BandTubeSpec BandArcSpec Filter NormedSpace
open SmoothManifolds.ModelData
open scoped InnerProductSpace Manifold ContDiff
variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

/-- The admissible part of the graph. Outside the starting neighborhood
it stays in the zero section. -/
structure Valid (a : S q) (t : ℝ) : Prop where
  low : bottom D k ≤ t
  high : t ≤ 1
  active : t ≠ bottom D k → Start D Z k a

variable {D Z k} {a b : S q} {t w : ℝ}

lemma Valid.tube_case (h : Valid D Z k a t) (ht : 0 ≤ t) :
    Start D Z k a ∧ t ∈ Ioo (-D.δ) (1+D.δ) :=
  ⟨h.active (ne_of_gt ((bottom_neg D k).trans_le ht)),
    by linarith [D.small.1],by linarith [D.small.1,h.high]⟩

lemma Valid.old (h : Valid D Z k a t) : bridge D k a t ∉ range (T (i k)).a := by
  rcases le_total t 0 with ht|ht
  · rw [bridge,dite_eq_left (show t ∈ Icc (bottom D k) 0 from ⟨h.low,ht⟩)]
    exact Set.disjoint_left.mp
      (Corridor.oldSeparate (H := H) (a := j k) (b := .inl (i k)) (by simp))
      (mem_range_self _)
  obtain ⟨ha,hb⟩ := h.tube_case ht
  rw [ha.tube hb]
  intro e
  have ne := ((D.clear k _ (ha.box hb)).1 (.inl (i k)) e).1
  contradiction

lemma Valid.inside (h : Valid D Z k a t) (ha : a ∈ Z.U k) :
    bridge D k a t ∈ Z.W k := by
  rcases le_total t 0 with ht|ht
  · rw [bridge,dite_eq_left (show t ∈ Icc (bottom D k) 0 from ⟨h.low,ht⟩)]
    exact Z.fibers k (a,_) ha
  obtain ⟨hu,hb⟩ := h.tube_case ht
  rw [hu.tube hb]
  exact hu.near t ⟨ht,h.high⟩

lemma Valid.contact (h : Valid D Z k a t) {p : Foot q r}
    (e : bridge D k a t = (A (j k)).a p) : a = p.1 := by
  rcases le_or_gt t 0 with ht|ht
  · rw [bridge,dite_eq_left (show t ∈ Icc (bottom D k) 0 from ⟨h.low,ht⟩)] at e
    exact congrArg Prod.fst ((A (j k)).embedding.injective e)
  obtain ⟨ha,hb⟩ := h.tube_case ht.le
  rw [ha.tube hb] at e
  exact (ht.not_ge (((D.clear k _ (ha.box hb)).1 (.inr (.inl (j k))) ⟨p,e.symm⟩).2)).elim

lemma Valid.unique (h : Valid D Z k a t) (h' : Valid D Z k b w)
    (e : bridge D k a t = bridge D k b w) : a = b := by
  rcases le_total w 0 with hw|hw
  · conv_rhs at e => unfold bridge
    rw [dite_eq_left (show w ∈ Icc (bottom D k) 0 from ⟨h'.low,hw⟩)] at e
    exact h.contact e
  rcases le_total t 0 with ht|ht
  · rw [bridge,dite_eq_left (show t ∈ Icc (bottom D k) 0 from ⟨h.low,ht⟩)] at e
    exact (h'.contact e.symm).symm
  obtain ⟨ha,hb⟩ := h.tube_case ht
  obtain ⟨hc,hd⟩ := h'.tube_case hw
  rw [ha.tube hb,hc.tube hd] at e
  exact ha.read.symm.trans ((congrArg (fun z => (D.ends k).left.e z.2.1)
    (D.inj k (ha.box hb) (hc.box hd) e)).trans hc.read)

variable {X : Type} [TopologicalSpace X] {o : X} {g : X → S q} {f : X → ℝ}

lemma tube_near (h : ∀ᶠ x in 𝓝 o, Valid D Z k (g x) (f x)) (hf : ContinuousAt f o)
    (ht : 0 ≤ f o) :
    (fun x => bridge D k (g x) (f x)) =ᶠ[𝓝 o]
      fun x => D.tube k (point D k (g x) (f x)) := by
  have e := (h.self_of_nhds.tube_case ht).2
  filter_upwards [h,hf.eventually (isOpen_Ioo.eventually_mem e),
    hf.eventually_ne ((bottom_neg D k).trans_le ht).ne'] with x hv he hn
  exact (hv.active hn).tube he

def rod (D : BandTubeSpec.System H ε) (k : Fin n) (a : S q) (t : ℝ) : Foot q r :=
  (a,BandArcs.diskPoint (H.w k) (projIcc 0 1 zero_le_one (1+(D.ends k).a*t)))

lemma rod_near (h : ∀ᶠ x in 𝓝 o, Valid D Z k (g x) (f x)) (hf : ContinuousAt f o)
    (ht : f o < 0) :
    ∀ᶠ x in 𝓝 o, bridge D k (g x) (f x) = (A (j k)).a (rod D k (g x) (f x)) ∧
      (rod D k (g x) (f x)).2.val = (1+(D.ends k).a*f x) • (H.w k).val := by
  filter_upwards [h,hf.eventually (gt_mem_nhds ht)] with x hv he
  have hs : 1+(D.ends k).a*f x ∈ Icc (0:ℝ) 1 := by
    have hy := mul_le_mul_of_nonneg_left hv.low (D.ends k).apos.le
    rw [bottom_mul] at hy
    exact ⟨by linarith,by linarith [mul_nonpos_of_nonneg_of_nonpos (D.ends k).apos.le he.le]⟩
  have eq : (rod D k (g x) (f x)).2.val = (1+(D.ends k).a*f x) • (H.w k).val := by
    simp [rod,BandArcs.diskPoint,projIcc_of_mem zero_le_one hs]
  refine ⟨?_,eq⟩
  rw [bridge,dite_eq_left (show f x ∈ Icc (bottom D k) 0 from ⟨hv.low,he.le⟩)]
  exact congrArg (A (j k)).a (Prod.ext rfl (Subtype.ext eq.symm))

lemma bridge_cont (h : ∀ᶠ x in 𝓝 o, Valid D Z k (g x) (f x)) (hf : ContinuousAt f o)
    (hg : ContinuousAt g o) : ContinuousAt (fun x => bridge D k (g x) (f x)) o := by
  rcases lt_or_ge (f o) 0 with ht|ht
  · have c : Continuous (fun t : S q × ℝ => (rod D k t.1 t.2 : Foot q r)) := by
      unfold rod BandArcs.diskPoint
      fun_prop
    exact ((A (j k)).embedding.continuous.continuousAt.comp
      (c.continuousAt.comp (f := fun x => (g x,f x)) (hg.prodMk_nhds hf))).congr
        ((rod_near h hf ht).mono fun _ e => e.1.symm)
  obtain ⟨ha,he⟩ := h.self_of_nhds.tube_case ht
  have hs : ContinuousAt (slot D k ∘ g) o :=
    ((D.ends k).left.e.symm.continuousAt ha.domain).comp hg
  have op : IsOpen (box q r D.δ) :=
    isOpen_Ioo.prod (Metric.isOpen_ball.prod Metric.isOpen_ball)
  exact (((D.smooth k).continuousOn.continuousAt (op.mem_nhds (ha.box he))).comp (f := fun x => point D k (g x) (f x))
    (hf.prodMk_nhds (hs.prodMk_nhds continuousAt_const))).congr (tube_near h hf ht).symm

open JointTopology.Surgery.TraceCharts.Prepared
open JointTopology.Surgery.TraceCharts (Good)

lemma bridge_plots {l : ℕ} {s : Set (Euclidean l)} {o : s} {g : s → S q} {f : s → ℝ}
    (h : ∀ᶠ x in 𝓝 o, Valid D Z k (g x) (f x)) (ct : ContinuousAt f o)
    (reg : Atlas.Plot (fun a => (g a).val) o → Atlas.Plot f o)
    (hg : ContinuousAt g o) :
    Atlas.Plot (fun a => (g a).val) o ↔
      charts M.presentation s (fun a => bridge D k (g a) (f a)) o := by
  rcases lt_or_ge (f o) 0 with ht|ht
  · have near := rod_near h ct ht
    let b := fun a => rod D k (g a) (f a)
    have eq : (fun a => bridge D k (g a) (f a)) =ᶠ[𝓝 o] (A (j k)).a ∘ b :=
      near.mono fun _ e => e.1
    have att := Rounding.attaching_plots (A (j k)) _ l s b o rfl
    constructor
    · intro hx
      have hf := reg hx
      apply CollarTransfer.chart_congr (att.mp _) eq.symm
      have hy : Good o (fun a => (b a).2.val) := by
        apply germChange _ (germMap (f := f) hf (fun z => (1+(D.ends k).a*z) • (H.w k).val)
          (by fun_prop))
        exact near.mono fun _ e => e.2.symm
      exact germPair (f := fun a => (g a).val) hx hy
    intro h'
    have hb : Good o (fun a => ((b a).1.val,(b a).2.val)) :=
      att.mpr (CollarTransfer.chart_congr h' eq)
    exact germFst hb
  obtain ⟨ha,he⟩ := h.self_of_nhds.tube_case ht
  have hs : ContinuousAt (slot D k ∘ g) o :=
    ((D.ends k).left.e.symm.continuousAt ha.domain).comp hg
  let w := fun x => point D k (g x) (f x)
  have hc : ContinuousAt w o := ct.prodMk_nhds (hs.prodMk_nhds continuousAt_const)
  have eq := tube_near h ct ht
  have plots := chart_plots D k hc (ha.box he)
  rw [disk_coord (D.ends k).left ha.domain hg]
  constructor
  · intro hu
    have hf := reg ((disk_coord (D.ends k).left ha.domain hg).mpr hu)
    apply CollarTransfer.chart_congr (plots.mp _) eq.symm
    exact germPair (f := f) hf (germPair (f := slot D k ∘ g) hu
      (germMap (f := f) hf (fun _ => (0 : V r)) contDiff_const))
  intro h'
  have hw : Good o w := plots.mpr (CollarTransfer.chart_congr h' eq)
  exact germFst (germSnd hw)

variable {G : Germs (T (i k))} (P : Presentation (T (i k)) G)

def lifted (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)
    {G : Germs (T (i k))} (P : Presentation (T (i k)) G)
    {a : S q} {t : ℝ} (h : Valid D Z k a t) : P.N :=
  P.level (LevelCharts.old (T (i k)) ⟨bridge D k a t,h.old⟩)

lemma lift_plots {l : ℕ} {s : Set (Euclidean l)} {o : s} {g : s → S q} {f : s → ℝ}
    (h : ∀ x, Valid D Z k (g x) (f x)) (ct : ContinuousAt f o)
    (reg : Atlas.Plot (fun a => (g a).val) o → Atlas.Plot f o)
    (hg : ContinuousAt g o) :
    Atlas.Plot (fun a => (g a).val) o ↔
      charts P.N.presentation s (fun a => lifted D Z k P (h a)) o := by
  apply (bridge_plots (Eventually.of_forall h) ct reg hg).trans
  let p := fun a => bridge D k (g a) (f a)
  let b := fun a => LevelCharts.old (T (i k)) ⟨p a,(h a).old⟩
  exact (CollarTransfer.topSlice G (IndexGeometry.TOP08.Rounding.trace_legs _).1
    (by intro n u y g'; exact IndexGeometry.TOP08.Rounding.cylinder_cases G)
    s p o (h o).old).trans (P.levelAtlas _ l s b o rfl)

lemma lift_cont (h : ∀ x, Valid D Z k (g x) (f x)) (hf : ContinuousAt f o)
    (hg : ContinuousAt g o) : ContinuousAt (fun x => lifted D Z k P (h x)) o :=
  (P.level.continuous.comp (Exterior.old_open (T (i k))).continuous).continuousAt.comp
    (f := fun x => (⟨_,(h x).old⟩ : ↥(range (T (i k)).a)ᶜ))
    (Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (bridge_cont (Eventually.of_forall h) hf hg))

lemma lift_rep (h : Valid D Z k a t) :
    ∃ w : exterior (T (i k)), w.val = bridge D k a t ∧
      lifted D Z k P h = P.level (keep (T (i k)) w) :=
  ⟨⟨_,by rintro ⟨u,_,e⟩; exact h.old ⟨u,e⟩⟩,rfl,rfl⟩

lemma lift_contact (h : Valid D Z k a t) {w : exterior (T (i k))}
    (e : lifted D Z k P h = P.level (keep (T (i k)) w)) : bridge D k a t = w.val := by
  obtain ⟨u,hu,eu⟩ := lift_rep P h
  rw [← hu,Corridor.keep_inj _ (P.level.injective (eu.symm.trans e))]

lemma lift_unique (h : Valid D Z k a t) (h' : Valid D Z k b w)
    (e : lifted D Z k P h = lifted D Z k P h') : a = b := by
  obtain ⟨u,hu,eu⟩ := lift_rep P h'
  exact h.unique h' ((lift_contact P h (e.trans eu)).trans hu)

lemma lift_initial {A' : Datum P.N q r} (ha : Exterior.Represents P (A (j k)) A')
    (h : Valid D Z k a (bottom D k)) :
    lifted D Z k P h = core A' a := by
  obtain ⟨w,hw,ew⟩ := ha (a,Surgery.center r)
  obtain ⟨u,hu,eu⟩ := lift_rep P h
  have e : u = w := Subtype.ext (hu.trans ((initial D k a).trans hw.symm))
  exact eu.trans ((congrArg (P.level ∘ keep _) e).trans ew.symm)

end Sweep

namespace Sweep
open BandTubeSpec BandArcSpec Filter NormedSpace
open SmoothManifolds.ModelData
open scoped InnerProductSpace Manifold ContDiff
variable {n : ℕ} {I J K : Type}
  {c : BandArcSpec.Interval} {T : I → Datum M q r} {A : J → Datum M q r}
  {F : K → Datum M q r} {i : Fin n → I} {j : Fin n → J} {x : J → S q} {y : I → S q}
  {γ : ∀ k, Path (core (A (j k)) (x (j k))) (core (T (i k)) (y (i k)))}
  {H : BandArcSpec.System c T A F i j x y γ} {ε : Fin n → ℤˣ}
  (D : BandTubeSpec.System H ε) (Z : Corridor.Zones H) (k : Fin n)

/-- Choose concentric neighborhoods. The closed slope disk of radius 3h
supports the topological homotopy. The graph stops moving at radius 2h,
and is flat on the disk of radius h. -/
structure Plan where
  h : ℝ
  pos : 0 < h
  start : ∀ a ∈ BandPinchSpec.N (H.u k) h, Start D Z k a
  η : ℝ
  small : η < (H.L (.inl (i k))).depth
  clear : annulus (H.L (.inl (i k))) (H.z k) η ⊆ safe D Z k
  W : Window (H.v k) (y (i k)) (H.d k).val η
  size : W.B < h^2

lemma plan : Nonempty (Plan D Z k) := by
  obtain ⟨h,hs,hp⟩ := ((shrink_N (H.u k) (starts D Z k)).and self_mem_nhdsWithin).exists
  change 0 < h at hp
  obtain ⟨η,he,clear⟩ := room D Z k
  obtain ⟨W,hw⟩ := window (H.v k) (y (i k)) (H.small k).1 he.1 (sq_pos_of_pos hp)
  exact ⟨⟨h,hp,hs,η,he.2,clear,W,hw⟩⟩

namespace Plan
variable {D Z k} (B : Plan D Z k)

def zone := BandPinchSpec.N (H.u k) B.h

lemma sub : B.zone ⊆ Z.U k := fun a ha => (B.start a ha).patch

lemma center : H.u k ∈ B.zone := Edges.pole _ B.pos

lemma compact : IsCompact B.zone := by
  let u := H.u k
  let V₀ := {p : V (q+1) | ⟪u.val,p⟫_ℝ = 0 ∧ ‖p‖ ≤ 3*B.h}
  have cv : IsCompact V₀ := by
    have cl : IsClosed V₀ :=
      (isClosed_eq (by fun_prop : Continuous (fun p => ⟪u.val,p⟫_ℝ)) continuous_const).inter
        (isClosed_le continuous_norm continuous_const)
    exact (isCompact_closedBall (0 : V (q+1)) (3*B.h)).of_isClosed_subset cl
      (fun p hp => by rw [Metric.mem_closedBall,dist_zero_right]; exact hp.2)
  have cont : ContinuousOn (BandPinchSpec.ξ u) V₀ :=
    fun _ hp => (slope_regular u hp.1).self_of_nhds.continuousAt.continuousWithinAt
  apply Topology.IsInducing.subtypeVal.isCompact_iff.mpr
  have eq : Subtype.val '' B.zone = BandPinchSpec.ξ u '' V₀ := by
    ext w
    constructor
    · rintro ⟨a,⟨p,hp,hb,he⟩,rfl⟩
      exact ⟨p,⟨hp,hb⟩,he.symm⟩
    rintro ⟨p,⟨hp,hb⟩,rfl⟩
    exact ⟨⟨_,mem_sphere_zero_iff_norm.mpr (norm_normalize (norm_ne u hp))⟩,
      ⟨p,hp,hb,rfl⟩,rfl⟩
  rw [eq]
  exact cv.image_of_continuousOn cont

def weight (p : V (q+1)) : ℝ :=
  Real.smoothTransition ((4*B.h^2-‖p‖^2)/(3*B.h^2))

lemma low {p : V (q+1)} (hp : ‖p‖^2 ≤ B.h^2) : B.weight p = 1 := by
  apply Real.smoothTransition.one_of_one_le
  exact (one_le_div (mul_pos (by norm_num) (sq_pos_of_pos B.pos))).mpr (by linarith)

lemma high {p : V (q+1)} (hp : 2*B.h ≤ ‖p‖) : B.weight p = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [B.pos]) (by positivity)

def advance (p : V (q+1)) :=
  bottom D k + B.weight p * (stop D k p - bottom D k)

def endTime (a : S q) :=
  if 0 < ⟪(H.u k).val,a.val⟫_ℝ then B.advance (offset D k a) else bottom D k

def time (t : ℝ) (a : S q) :=
  bottom D k + t * (B.endTime a - bottom D k)

lemma endZone {a : S q} (ha : a ∉ B.zone) : B.endTime a = bottom D k := by
  unfold endTime
  split
  next hn =>
    have hb : 2*B.h ≤ ‖offset D k a‖ := by
      rw [offset,(D.ends k).change.norm_map]
      by_contra! h
      exact ha ⟨_,project_perp _ _ hn,by linarith [B.pos],restore _ _ hn⟩
    rw [advance,B.high hb,zero_mul,add_zero]
  rfl

lemma stationary (t : ℝ) {a : S q} (ha : a ∉ B.zone) : B.time t a = bottom D k := by
  simp [time,B.endZone ha]

lemma stop_bounds {a : S q} (ha : Start D Z k a) :
    B.endTime a ∈ Icc (bottom D k) (stop D k (offset D k a)) := by
  rw [endTime,ite_eq_left ha.north,advance]
  have ht := (bottom_neg D k).le.trans ha.top.1
  have hw : B.weight (offset D k a) ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
  exact ⟨le_add_of_nonneg_right (mul_nonneg hw.1 (sub_nonneg.mpr ht)),
    by linarith [mul_le_of_le_one_left (sub_nonneg.mpr ht) hw.2]⟩

lemma valid (t : unitInterval) (a : S q) : Valid D Z k a (B.time t a) := by
  by_cases hz : a ∈ B.zone
  · have ha := B.start a hz
    obtain ⟨h1,h2⟩ := B.stop_bounds ha
    refine ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 (sub_nonneg.mpr h1)),?_,fun _ => ha⟩
    unfold time
    linarith [ha.top.2,mul_le_of_le_one_left (sub_nonneg.mpr h1) t.property.2]
  rw [B.stationary t hz]
  exact ⟨le_rfl,(bottom_neg D k).le.trans zero_le_one,fun hn => (hn rfl).elim⟩

lemma final (a : S q) : B.time 1 a = B.endTime a := by unfold time; ring

lemma time_zero (a : S q) : B.time 0 a = bottom D k := by simp [time]

lemma north_reg {a : S q} (ha : 0 < ⟪(H.u k).val,a.val⟫_ℝ) :
    ∀ᶠ p in 𝓝 (offset D k a), ContDiffAt ℝ ∞ B.advance p := by
  have hn : ⟪(H.v k).val,offset D k a⟫_ℝ = 0 := by
    rw [offset,← move_axis D k,(D.ends k).change.inner_map_map]
    exact project_perp _ _ ha
  have sw : ContDiff ℝ ∞ B.weight :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub
      (contDiff_id.norm_sq (𝕜 := ℝ))).div_const _)
  filter_upwards [(continuous_const.add continuous_id).continuousAt.eventually_ne
    (norm_ne _ hn)] with p hp
  have h : ContDiffAt ℝ ∞ (stop D k) p :=
    contDiffAt_const.sub ((contDiffAt_const.mul
      (((contDiffAt_const.add contDiffAt_id).norm ℝ hp).sub contDiffAt_const)).div_const _)
  exact contDiffAt_const.add (sw.contDiffAt.mul (h.sub contDiffAt_const))

lemma offset_reg {a : S q} (ha : 0 < ⟪(H.u k).val,a.val⟫_ℝ) :
    ∀ᶠ p in 𝓝 a.val, ContDiffAt ℝ ∞ ((D.ends k).change ∘ project (H.u k)) p :=
  (proj_regular _ ha).mono fun p hp => (D.ends k).change.contDiff.contDiffAt.comp p hp

lemma offset_cont {a : S q} (ha : 0 < ⟪(H.u k).val,a.val⟫_ℝ) :
    ContinuousAt (offset D k) a :=
  (offset_reg (D := D) ha).self_of_nhds.continuousAt.comp continuous_subtype_val.continuousAt

lemma end_near {a : S q} (ha : a ∈ B.zone) :
    B.endTime =ᶠ[𝓝 a] B.advance ∘ offset D k := by
  have ct : Continuous (fun x : S q => ⟪(H.u k).val,x.val⟫_ℝ) := by fun_prop
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds (B.start a ha).north)] with x hx
  exact ite_eq_left hx

lemma end_cont : Continuous B.endTime := by
  apply continuous_iff_continuousAt.mpr
  intro a
  by_cases ha : a ∈ B.zone
  · have h := (B.start a ha).north
    exact ((B.north_reg h).self_of_nhds.continuousAt.comp (f := offset D k)
      (offset_cont h)).congr (B.end_near ha).symm
  apply (continuousAt_const (y := bottom D k)).congr
  filter_upwards [B.compact.isClosed.isOpen_compl.eventually_mem ha] with x hx
  exact (B.endZone hx).symm

lemma time_cont : Continuous (fun z : ℝ × S q => B.time z.1 z.2) :=
  continuous_const.add (continuous_fst.mul ((B.end_cont.comp continuous_snd).sub continuous_const))

variable {l : ℕ} {s : Set (Euclidean l)} {o : s} {g : s → S q} {f : s → unitInterval}

lemma time_plot (hg : Atlas.Plot (fun x => (g x).val) o)
    (hf : Atlas.Plot (fun x => (f x).val) o) :
    Atlas.Plot (fun x => B.time (f x) (g x)) o := by
  have hc : ContinuousAt g o := Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hg.cont
  have he : Atlas.Plot (B.endTime ∘ g) o := by
    by_cases h : g o ∈ B.zone
    · have hn := (B.start _ h).north
      have hm : Atlas.Plot (offset D k ∘ g) o :=
        Rounding.plot_comp_near hg (offset_reg (D := D) hn) EventuallyEq.rfl
      apply Rounding.plot_comp_near hm (B.north_reg hn)
      exact ((B.end_near h).symm.comp_tendsto hc)
    apply Rounding.plot_comp_near hg (H := fun _ => bottom D k)
      (Eventually.of_forall fun _ => contDiffAt_const)
    filter_upwards [hc.eventually (B.compact.isClosed.isOpen_compl.eventually_mem h)] with a ha
    exact (B.endZone ha).symm
  exact (hf.pair he).comp isOpen_univ (mem_univ _) (H := fun z => bottom D k +
    z.1 * (z.2-bottom D k)) (by fun_prop) EventuallyEq.rfl

variable {G : Germs (T (i k))} (P : Presentation (T (i k)) G)

def graph (z : unitInterval × S q) : P.N :=
  lifted D Z k P (B.valid z.1 z.2)

lemma graph_cont : Continuous (B.graph P) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  exact lift_cont P (fun w : unitInterval × S q => B.valid w.1 w.2)
    (B.time_cont.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).continuousAt
    continuous_snd.continuousAt

lemma graph_plots (hg : ContinuousAt g o) (hf : Atlas.Plot (fun x => (f x).val) o) :
    Atlas.Plot (fun x => (g x).val) o ↔
      charts P.N.presentation s (fun x => B.graph P (f x,g x)) o :=
  lift_plots P (fun x => B.valid (f x) (g x))
    (B.time_cont.continuousAt.comp (f := fun x => ((f x).val,g x)) (hf.cont.prodMk_nhds hg))
    (fun h => B.time_plot h hf) hg

def inner := {a | a ∈ B.zone ∧ ‖offset D k a‖^2 ≤ B.W.B}

lemma inner_sub {a : S q} (hn : 0 < ⟪(H.u k).val,a.val⟫_ℝ)
    (hs : ‖offset D k a‖^2 ≤ B.W.B) : a ∈ B.inner := by
  refine ⟨⟨_,project_perp _ _ hn,?_,restore _ _ hn⟩,hs⟩
  rw [offset,(D.ends k).change.norm_map] at hs
  nlinarith [B.pos,B.size]

lemma inner_mem {a : S q} (ha : a ∈ B.inner) (hs : ‖offset D k a‖^2 < B.W.B) :
    B.inner ∈ 𝓝 a := by
  have hn := (B.start _ ha.1).north
  have ct : Continuous (fun x : S q => ⟪(H.u k).val,x.val⟫_ℝ) := by fun_prop
  filter_upwards [ct.continuousAt.eventually (lt_mem_nhds hn),
    ((offset_cont (D := D) hn).norm.pow 2).eventually (gt_mem_nhds hs)] with x hx hb
  exact B.inner_sub hx (le_of_lt hb)

lemma outer_mem {a : S q} (ha : a ∉ B.inner) : ∀ᶠ b in 𝓝 a, b ∉ B.inner := by
  by_cases hz : a ∈ B.zone
  · have hn := (B.start _ hz).north
    have h : B.W.B < ‖offset D k a‖^2 := lt_of_not_ge (fun e => ha ⟨hz,e⟩)
    filter_upwards [((offset_cont (D := D) hn).norm.pow 2).eventually (lt_mem_nhds h)] with b hb
    exact fun he => (not_le_of_gt hb) he.2
  filter_upwards [B.compact.isClosed.isOpen_compl.eventually_mem hz] with b hb
  exact fun he => hb he.1

def input {a : S q} (ha : a ∈ B.inner) : B.W.patch :=
  ⟨offset D k a,(B.start a ha.1).perp,ha.2⟩

lemma range_input (p : B.W.patch) :
    ∃ (a : S q) (ha : a ∈ B.inner), B.input ha = p := by
  let u := H.u k
  let R := (D.ends k).change
  have hp : ⟪u.val,R.symm p.val⟫_ℝ = 0 := by
    rw [← R.inner_map_map,R.apply_symm_apply,show R u.val = _ from move_axis D k]
    exact p.property.1
  let a : S q := ⟨_,mem_sphere_zero_iff_norm.mpr (norm_normalize (norm_ne u hp))⟩
  obtain ⟨hn,he⟩ := read_slope (x := a) hp rfl
  have eq : offset D k a = p.val := (congrArg R he).trans (R.apply_symm_apply _)
  exact ⟨a,B.inner_sub hn (by rw [eq]; exact p.property.2),Subtype.ext eq⟩

lemma flat {a : S q} (ha : a ∈ B.inner) :
    B.time 1 a = stop D k (offset D k a) := by
  rw [B.final,endTime,ite_eq_left (B.start a ha.1).north,advance,
    B.low (ha.2.trans B.size.le)]
  ring

abbrev capDisk (t : unitInterval) (p : B.W.patch) :=
  B.W.position (H.L (.inl (i k))) (H.z k) (H.small k).1 B.small t p

abbrev disk (t : unitInterval) :=
  B.W.motion (H.L (.inl (i k))) (H.z k) P (H.small k).1 B.small t

lemma last_tube {a : S q} {t : ℝ} (ha : Start D Z k a)
    (ht : 1-D.δ/2 < t) (ht' : t ≤ 1) :
    Radial (H.L (.inl (i k))) ((D.ends k).right.e (slot D k a)) (H.z k)
      ((H.d k).val + (D.ends k).b*(1-t)) (bridge D k a t) := by
  have he : t ∈ Ioo (-D.δ) (1+D.δ) := by constructor <;> linarith [D.small.1]
  rw [ha.tube he,← (D.ends k).dst.base]
  exact ((D.matching k).2.2 _ (ha.box he)).2
    (by change 1-D.δ < t; linarith [D.small.1])

lemma meet {a : S q} (ha : a ∈ B.inner) :
    B.graph P (1,a) = B.disk P 0 (B.input ha) := by
  have h := B.start a ha.1
  have ts := B.flat ha
  have ht : 1-D.δ/2 < B.time 1 a := ts.symm ▸ h.room
  obtain ⟨s,hs,rad⟩ := last_tube h ht (B.valid 1 a).high
  have hsize : 1+s.val = (1+(H.d k).val)*‖(H.v k).val+offset D k a‖ := by
    rw [hs,ts,stop_eq]
  let p := B.capDisk 0 (B.input ha)
  have hv : p.1.val = (1+(H.d k).val) • ((H.v k).val+offset D k a) :=
    congrArg (fun x => (1+(H.d k).val) • x) (B.W.start _ _)
  have hn : ‖p.1.val‖ = 1+s.val := by
    rw [hv,norm_smul,Real.norm_of_nonneg (by linarith [(H.small k).1] : 0 ≤ 1+(H.d k).val),
      hsize]
  have pos : 0 < s.val := by
    rw [hs]
    exact add_pos_of_pos_of_nonneg (H.small k).1
      (mul_nonneg (D.ends k).bpos.le (sub_nonneg.mpr (B.valid 1 a).high))
  let L := H.L (.inl (i k))
  let v := (D.ends k).right.e (slot D k a)
  let z : RingFace q r × Ioo (-L.depth) L.depth :=
    ((v,H.z k),⟨s.val,by
      have lt : ‖p.1.val‖ < 1+L.depth := p.1.property
      constructor <;> linarith [L.pos]⟩)
  have ep : Seam.pack L z = p := by
    refine Prod.ext (Subtype.ext ?_) rfl
    change (1+s.val) • ((D.ends k).right.e (slot D k a)).val = _
    rw [h.atRight,h.restore,hv,hsize,BandPinchSpec.ξ,NormedSpace.normalize,mul_smul,
      smul_inv_smul₀ (norm_ne_zero_iff.mpr (norm_ne _ h.perp))]
  obtain ⟨w,hw,ew⟩ := lift_rep P (B.valid 1 a)
  have er : Seam.radialBand L z = w.val := rad.symm.trans hw.symm
  refine ew.trans (congrArg P.level ?_)
  exact (Seam.cap_old L z w er).symm.trans (congrArg (Seam.cap L) ep)

lemma apart (t : unitInterval) (p : B.W.patch) {a : S q} (ha : a ∉ B.inner) :
    B.disk P t p ≠ B.graph P (1,a) := by
  intro e
  let b := B.time 1 a
  let L := H.L (.inl (i k))
  have valid : Valid D Z k a b := B.valid 1 a
  obtain ⟨w,hw,ew⟩ := lift_rep P valid
  have eq : B.disk P t p = P.level (keep (T (i k)) w) := e.trans ew
  have safe := B.clear (B.W.contacts L (H.z k) P (H.small k).1 B.small t p w eq)
  rw [hw] at safe
  have ht : 0 < b := by
    by_contra! hn
    obtain ⟨⟨_,reg⟩,_⟩ := safe
    have hr : bridge D k a b ∈ (H.L (.inr (.inl (j k)))).region := by
      apply (H.L _).inside
      rw [bridge,dite_eq_left (show b ∈ Icc (bottom D k) 0 from ⟨valid.low,hn⟩)]
      exact mem_range_self _
    have impossible := Corridor.sameRegion H reg hr
    contradiction
  obtain ⟨start,side⟩ := valid.tube_case ht.le
  have endpt : 1-D.δ/2 < b := by
    by_contra! h
    apply safe.2
    refine ⟨point D k a b,⟨⟨ht.le,h⟩,?_,Metric.mem_closedBall_self (by linarith [D.small.1])⟩,
      (start.tube side).symm⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact start.small.le
  obtain ⟨s,hs,rad⟩ := last_tube start endpt valid.high
  have ge : (1+(H.d k).val)*‖(H.v k).val+offset D k a‖ ≤ 1+s.val := by
    have le : b ≤ stop D k (offset D k a) := (B.final a).le.trans (B.stop_bounds start).2
    rw [← stop_eq,hs]
    exact add_le_add_right (add_le_add_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left le _) (D.ends k).bpos.le) _) _
  obtain ⟨z,hz,hval⟩ := Seam.old_coordinates L
    (show Seam.cap L (B.capDisk t p) = keep (T (i k)) w from P.level.injective eq)
  have he : z.2.val = s.val := congrArg (fun z => z.2.val)
    (L.germ.patch.1.injective (hval.trans (hw.trans rad)))
  have hsize : ‖(1+(H.d k).val) • B.W.sweep (H.v k).val t p.val‖ = 1+s.val := by
    change ‖(B.capDisk t p).1.val‖ = _
    rw [← hz,← he]
    exact Seam.scale_norm L z
  have hp : 0 < 1+(H.d k).val := by linarith [(H.small k).1]
  rw [norm_smul,Real.norm_of_nonneg hp.le] at hsize
  have hv := BandPinch.unitNorm (H.v k)
  have hh := (le_of_mul_le_mul_left (ge.trans hsize.ge) hp).trans
    (B.W.bound hv p.property.1 t)
  have hu := pow_le_pow_left₀ (norm_nonneg _) hh 2
  rw [Profile.flat_norm hv start.perp,Profile.flat_norm hv p.property.1] at hu
  exact ha (B.inner_sub start.north ((le_of_add_le_add_left hu).trans p.property.2))

open scoped Classical in
def sweep (z : unitInterval × S q) : P.N :=
  if h : z.2 ∈ B.inner then B.disk P z.1 (B.input h) else B.graph P (1,z.2)

lemma inner_eq (t : unitInterval) {a : S q} (ha : a ∈ B.inner) :
    B.sweep P (t,a) = B.disk P t (B.input ha) := dite_eq_left ha

lemma outer_eq (t : unitInterval) {a : S q} (ha : a ∉ B.inner) :
    B.sweep P (t,a) = B.graph P (1,a) := dite_eq_right ha

lemma zero (a : S q) : B.sweep P (0,a) = B.graph P (1,a) := by
  by_cases ha : a ∈ B.inner
  · exact (B.inner_eq P _ ha).trans (B.meet P ha).symm
  exact B.outer_eq P _ ha

lemma sweep_inj (t : unitInterval) : Function.Injective (fun x => B.sweep P (t,x)) := by
  intro a b e
  change B.sweep P (t,a) = B.sweep P (t,b) at e
  have h0 : Function.Injective (fun x => B.graph P (1,x)) :=
    fun a b he => lift_unique P (B.valid 1 a) (B.valid 1 b) he
  by_cases ha : a ∈ B.inner
  · rw [B.inner_eq P t ha] at e
    by_cases hb : b ∈ B.inner
    · rw [B.inner_eq P t hb] at e
      have eq := (B.W.embedding _ (H.z k) P (H.small k).1 B.small t).injective e
      exact h0 ((B.meet P ha).trans ((congrArg (B.disk P 0) eq).trans (B.meet P hb).symm))
    exact (B.apart P t _ hb (e.trans (B.outer_eq P t hb))).elim
  rw [B.outer_eq P t ha] at e
  by_cases hb : b ∈ B.inner
  · exact (B.apart P t _ ha ((B.inner_eq P t hb).symm.trans e.symm)).elim
  exact h0 (e.trans (B.outer_eq P t hb))

lemma branches (a : S q) :
    (∀ᶠ b in 𝓝 a, ∀ t, B.sweep P (t,b) = B.graph P (1,b)) ∨ B.inner ∈ 𝓝 a := by
  by_cases ha : a ∈ B.inner
  · rcases lt_or_ge (‖offset D k a‖^2) B.W.B with h|h
    · exact .inr (B.inner_mem ha h)
    have ct := offset_cont (D := D) (B.start a ha.1).north
    left
    filter_upwards [(ct.norm.pow 2).eventually (lt_mem_nhds (B.W.rim.trans_le h))]
      with b hb t
    by_cases hi : b ∈ B.inner
    · rw [B.inner_eq P t hi,B.meet P hi]
      exact B.W.collar _ _ P (H.small k).1 B.small _ _ (le_of_lt hb)
    exact B.outer_eq P _ hi
  exact .inl ((B.outer_mem ha).mono fun _ hb t => B.outer_eq P t hb)

lemma select : ∃ p : S q → B.W.patch, ∀ a (ha : a ∈ B.inner), p a = B.input ha := by
  classical
  have h : H.u k ∈ B.inner := by
    refine ⟨B.center,?_⟩
    rw [offset,proj_center,map_zero,norm_zero,zero_pow (by decide)]
    exact (B.W.positive.trans (B.W.gap.trans B.W.rim)).le
  exact ⟨fun a => if ha : a ∈ B.inner then B.input ha else B.input h,
    fun _ ha => dite_eq_left ha⟩

lemma sweep_cont : Continuous (B.sweep P) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,a⟩
  rcases B.branches P a with h|h
  · apply (B.graph_cont P |>.comp
      (continuous_const (y := (1 : unitInterval)) |>.prodMk continuous_snd)).continuousAt.congr
    filter_upwards [continuous_snd.continuousAt.eventually h] with z hz
    exact (hz z.1).symm
  obtain ⟨p,hp⟩ := B.select
  have ct : ContinuousAt p a := by
    apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
    apply (offset_cont (D := D) (B.start a (show a ∈ B.inner from mem_of_mem_nhds h).1).north).congr
    filter_upwards [h] with b hb
    exact congrArg Subtype.val (hp b hb).symm
  have co : Continuous (fun z : unitInterval × B.W.patch => B.disk P z.1 z.2) := by
    apply P.level.continuous.comp
    apply (Seam.cap_continuous _).comp
    have cs := (B.W.smooth (H.v k).val).continuous.comp
      (show Continuous (fun u : unitInterval × B.W.patch => (u.1.val,u.2.val)) by fun_prop)
    exact (((continuous_const (y := 1+(H.d k).val)).smul cs).subtype_mk _).prodMk
      (continuous_const (y := H.z k))
  apply (co.continuousAt.comp (f := fun z : unitInterval × S q => (z.1,p z.2))
    (continuousAt_fst.prodMk_nhds (ct.comp continuousAt_snd))).congr
  filter_upwards [continuousAt_snd.eventually h] with z hz
  exact (congrArg (B.disk P z.1) (hp z.2 hz)).trans (B.inner_eq P z.1 hz).symm


private lemma const_time {l : ℕ} {s : Set (Euclidean l)} (o : s) (t : unitInterval) :
    Atlas.Plot (fun _ : s => t.val) o :=
  ⟨univ,isOpen_univ,trivial,fun _ => t.val,contDiff_const.contDiffOn,EventuallyEq.rfl⟩

lemma graph_stage : BandSphereIsotopySpec.Stage (B.graph P) := by
  refine ⟨B.graph_cont P,fun t a b e => lift_unique P (B.valid t a) (B.valid t b) e,?_⟩
  intro l s o g hg
  exact ⟨fun f hf => (B.graph_plots P (f := f) hg hf).mp,
    fun t => (B.graph_plots P (f := fun _ => t) hg (const_time o t)).mpr⟩

/-- Smooth plots on the moving disk are read in the rotated slope
coordinates. The inverse uses the *original* hemisphere chart. -/
lemma sweep_stage (cl : ClosedSpace M) : BandSphereIsotopySpec.Stage (B.sweep P) := by
  refine ⟨B.sweep_cont P,B.sweep_inj P,?_⟩
  intro l s o g hg
  rcases B.branches P (g o) with h|h
  · have e (f : s → unitInterval) : (fun x => B.sweep P (f x,g x)) =ᶠ[𝓝 o]
        fun x => B.graph P (1,g x) :=
      (hg.eventually h).mono fun x hx => hx (f x)
    have eq := B.graph_plots P (f := fun _ => 1) hg (const_time o 1)
    exact ⟨fun f _ h' => CollarTransfer.chart_congr (eq.mp h') (e f).symm,
      fun t h' => eq.mpr (CollarTransfer.chart_congr h' (e fun _ => t))⟩
  obtain ⟨p,hp⟩ := B.select
  have ev : ∀ᶠ x in 𝓝 o, g x ∈ B.inner := hg.eventually h
  have hn := (B.start (g o) ev.self_of_nhds.1).north
  have ep : (fun x => (p (g x)).val) =ᶠ[𝓝 o] offset D k ∘ g :=
    ev.mono fun x hx => congrArg Subtype.val (hp _ hx)
  have e (f : s → unitInterval) : (fun x => B.sweep P (f x,g x)) =ᶠ[𝓝 o]
      fun x => B.disk P (f x) (p (g x)) := by
    filter_upwards [ev] with x hx
    rw [hp _ hx,B.inner_eq P _ hx]
  constructor
  · intro f hf h'
    have ps : Atlas.Plot (fun x => (p (g x)).val) o :=
      Rounding.plot_comp_near (g := fun x => (g x).val) h' (offset_reg (D := D) hn) ep.symm
    apply CollarTransfer.chart_congr (N := P.N) _ (e f).symm
    exact B.W.forward _ (H.z k) P cl (H.small k).1 B.small f (p ∘ g)
      (Atlas.Plot.pair (g := fun x => (f x).val) hf ps)
  intro t ht
  have ps : Atlas.Plot (fun x => (p (g x)).val) o :=
    B.W.backward _ (H.z k) P cl (H.small k).1 B.small t (p ∘ g)
      (CollarTransfer.chart_congr ht (e fun _ => t))
  have pp : Atlas.Plot (fun x => project (H.u k) (g x).val) o := by
    apply ps.comp isOpen_univ (mem_univ _) (H := (D.ends k).change.symm)
      (D.ends k).change.symm.contDiff.contDiffOn
    filter_upwards [ep] with x hx
    rw [Function.comp_apply,hx,Function.comp_apply,offset,LinearIsometryEquiv.symm_apply_apply]
  apply Rounding.plot_comp_near pp (slope_regular _ (project_perp _ _ hn))
  filter_upwards [ev] with x hx
  exact (restore _ _ (B.start _ hx.1).north).symm


lemma graph_at_base {A' : Datum P.N q r} (ha : Exterior.Represents P (A (j k)) A')
    (t : unitInterval) (a : S q) (h : B.time t a = bottom D k) :
    B.graph P (t,a) = core A' a := by
  have base {w : ℝ} (e : w = bottom D k) (hv : Valid D Z k a w) :
      lifted D Z k P hv = core A' a := by
    subst w
    exact lift_initial P ha hv
  exact base h (B.valid t a)

/-- Old points encountered by the moving part are either on the graph
over the same input or in the isolated annulus at the target. -/
lemma contact {a : S q} {w : exterior (T (i k))} (ha : a ∈ B.zone)
    (h : (∃ t, P.level (keep (T (i k)) w) = B.graph P (t,a)) ∨
      (∃ t, P.level (keep (T (i k)) w) = B.sweep P (t,a))) :
    w.val ∈ Z.W k ∧ ∀ z : Foot q r, w.val = (A (j k)).a z → z.1 ∈ Z.U k := by
  have graph (t : unitInterval) (e : P.level (keep (T (i k)) w) = B.graph P (t,a)) :
      w.val ∈ Z.W k ∧ ∀ z : Foot q r, w.val = (A (j k)).a z → z.1 ∈ Z.U k := by
    have hv := B.valid t a
    rw [← lift_contact P hv e.symm]
    exact ⟨hv.inside (B.sub ha),fun z hz => (hv.contact hz) ▸ B.sub ha⟩
  rcases h with ⟨t,ht⟩|⟨t,ht⟩
  · exact graph t ht
  by_cases hi : a ∈ B.inner
  · have hb := B.clear (B.W.contacts _ (H.z k) P (H.small k).1 B.small t (B.input hi) w
      (ht.trans (B.inner_eq P _ hi)).symm)
    refine ⟨hb.1.1,?_⟩
    intro z hz
    have hc : w.val ∈ (H.L (.inr (.inl (j k)))).region :=
      (H.L _).inside ⟨z,hz.symm⟩
    have hne := Corridor.sameRegion H hb.1.2 hc
    contradiction
  exact graph 1 (ht.trans (B.outer_eq P _ hi))

lemma finish (a : S q) :
    B.sweep P (1,a) ∈ range (P.level ∘ LevelCharts.old (T (i k))) := by
  by_cases ha : a ∈ B.inner
  · rw [B.inner_eq P _ ha]
    exact B.W.finish _ (H.z k) P (H.small k).1 B.small _
  rw [B.outer_eq P _ ha]
  exact ⟨⟨_,(B.valid 1 a).old⟩,rfl⟩

def Endpoint (R : Datum M q r) : Prop :=
  ∀ a, ∃ w : exterior (T (i k)), w.val = core R a ∧
    B.sweep P (1,a) = P.level (keep (T (i k)) w)

/-- Carry the whole normal disk through the two stages of the isotopy
and shrink fibers locally so the last framing lies in the common exterior. -/
theorem framed (cl : ClosedSpace M) (cn : ClosedSpace P.N) (hq : 1 ≤ q) :
    ∃ R : Datum M q r, B.Endpoint P R ∧
      (∀ z : Foot q r, z.1 ∉ Z.U k → R.a z = (A (j k)).a z) ∧
      (∀ z : Foot q r, z.1 ∈ Z.U k → R.a z ∈ Z.W k) ∧
      Disjoint (range R.a) (range (T (i k)).a) ∧
      Corridor.LocalSweep (A (j k)) R (T (i k)) (Z.W k) (Z.U k) := by
  have sep : Disjoint (range (A (j k)).a) (range (T (i k)).a) :=
    Corridor.oldSeparate (H := H) (a := j k) (b := .inl (i k)) (by simp)
  obtain ⟨A',ha⟩ := Exterior.represent P _ sep
  obtain ⟨b,S₀,U,iso,first,last,visit⟩ := BandSphereIsotopy.result hq (B.graph P)
    (B.sweep P) (B.graph_stage P) (B.sweep_stage P cl) (fun a => (B.zero P a).symm)
  have start (a : S q) : U (0,a) = core A' a :=
    (first a).trans (B.graph_at_base P ha _ _ (B.time_zero a))
  have rest (t : unitInterval) (a : S q) (hz : a ∉ B.zone) : U (t,a) = U (0,a) := by
    rw [start]
    rcases visit t a with ⟨s,hs⟩|⟨s,hs⟩
    · exact hs.trans (B.graph_at_base P ha _ _ (B.stationary _ hz))
    rw [hs,B.outer_eq P _ (show a ∉ B.inner from fun h => hz h.1)]
    exact B.graph_at_base P ha _ _ (B.stationary _ hz)
  have loc (t : unitInterval) (a : S q) (hz : a ∈ B.zone) (w : exterior (T (i k)))
      (e : U (t,a) = P.level (keep (T (i k)) w)) :=
    B.contact P (w := w) hz (by rw [← e]; exact visit t a)
  have miss (t : unitInterval) (a : S q) (hz : a ∈ B.zone) (z : Foot q r)
      (e : U (t,a) = A'.a z) : z.1 ∈ Z.U k := by
    obtain ⟨w,hw,ew⟩ := ha z
    exact (loc t a hz w (e.trans ew)).2 z hw
  obtain ⟨R,rep,other⟩ := Thinning.of_core P cl cn (H.L (.inl (i k))) ha sep
    (Z.patches k).1 (Z.op k) (Z.fibers k) B.compact iso start rest miss
    (fun t a hz w e => (loc t a hz w e).1) (fun a => by rw [last]; exact B.finish P a)
  exact ⟨R,fun a => by rw [← last]; exact rep a,other⟩

variable {R : Datum M q r}

lemma patch (rep : B.Endpoint P R) :
    ∃ O : Set (S q), IsOpen O ∧ y (i k) ∈ O ∧
      slice (H.L (.inl (i k))) (H.z k) (H.d k) '' O ⊆ core R '' Z.U k := by
  obtain ⟨O,op,hy,h⟩ := B.W.parallel_patch _ (H.z k) P (H.small k).1 B.small
    (H.away k).symm (H.d k) rfl
  refine ⟨O,op,hy,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨p,w,_,hw,ew⟩ := h v hv
  obtain ⟨a,ha,ea⟩ := B.range_input p
  obtain ⟨w',hw',ew'⟩ := rep a
  rw [B.inner_eq P 1 ha,ea] at ew'
  have eq : w' = w := Corridor.keep_inj _ (P.level.injective (ew'.symm.trans ew))
  exact ⟨a,B.sub ha.1,hw'.symm.trans ((congrArg Subtype.val eq).trans hw)⟩


/-- Extend the corridor across the whole source radius. On its central
line the reparametrization is exactly the concatenation used by wire. -/
lemma axis (t : unitInterval) :
    bridge D k (H.u k) (if t.val ≤ 1/2 then bottom D k * (1-2*t.val) else 2*t.val-1) =
      ((BandArcs.radius (A (j k)) (H.u k) (H.w k)).trans (H.arc k)) t := by
  rw [Path.trans_apply]
  by_cases ht : t.val ≤ 1/2
  · rw [ite_eq_left ht,dite_eq_left ht]
    have hb : bottom D k * (1-2*t.val) ∈ Icc (bottom D k) 0 :=
      ⟨by nlinarith [bottom_neg D k,t.property.1],
        mul_nonpos_of_nonpos_of_nonneg (bottom_neg D k).le (by linarith)⟩
    rw [bridge,dite_eq_left hb]
    apply congrArg (fun y => (A (j k)).a (H.u k,y))
    apply Subtype.ext
    change (1+(D.ends k).a*(bottom D k*(1-2*t.val))) • (H.w k).val = (2*t.val) • _
    rw [← mul_assoc,bottom_mul]
    ring_nf
  have hn : 2*t.val-1 ∉ Icc (bottom D k) 0 := fun h => by linarith [h.2]
  rw [ite_eq_right ht,dite_eq_right ht,bridge,dite_eq_right hn,point,slot_base]
  exact D.axis k ⟨2*t.val-1,by constructor <;> linarith [t.property.2]⟩

lemma cylinder :
    ContinuousOn (fun z : S q × ℝ => bridge D k z.1 z.2) (B.zone ×ˢ Icc (bottom D k) 1) := by
  rw [continuousOn_iff_continuous_domRestrict,continuous_iff_continuousAt]
  let X := B.zone ×ˢ Icc (bottom D k) 1
  intro z
  have h (p : X) : Valid D Z k p.val.1 p.val.2 :=
    ⟨p.property.2.1,p.property.2.2,fun _ => B.start _ p.property.1⟩
  exact bridge_cont (g := fun p : X => p.val.1) (f := fun p : X => p.val.2)
    (Eventually.of_forall h) continuous_subtype_val.snd.continuousAt
      continuous_subtype_val.fst.continuousAt

def profile (p : V (q+1)) := B.W.sweep (H.v k).val 1 ((D.ends k).change p)

lemma profile_cont : Continuous B.profile :=
  (B.W.smooth (H.v k).val).continuous.comp
    (continuous_const.prodMk (D.ends k).change.continuous)

lemma profile_zero : B.profile 0 = -(H.v k).val := by
  rw [profile,map_zero,B.W.end_inner _ _ (by simpa using B.W.positive.le)]
  have hp := B.W.scale
  have e : 1-2*B.W.c^2/((0:ℝ)^2+B.W.c^2) = -1 := by
    rw [zero_pow (by decide),zero_add,mul_div_cancel_right₀ _ (pow_ne_zero 2 hp.ne')]
    norm_num
  rw [Profile.round,norm_zero,e,smul_zero,add_zero,neg_one_smul]

lemma profile_pos {p : V (q+1)} (hp : ⟪(H.u k).val,p⟫_ℝ = 0) (hn : p ≠ 0) :
    0 < ⟪(D.ends k).change p,B.profile p⟫_ℝ := by
  have h : ⟪(D.ends k).change p,(H.v k).val⟫_ℝ = 0 := by
    rw [real_inner_comm,← move_axis D k,(D.ends k).change.inner_map_map,hp]
  rw [profile,Profile.sweep,inner_add_right,real_inner_smul_right,h,mul_zero,zero_add,
    real_inner_smul_right,real_inner_self_eq_norm_sq,(D.ends k).change.norm_map]
  exact mul_pos (B.W.factor_pos 1 (sq_nonneg _)) (sq_pos_of_pos (norm_pos_iff.mpr hn))

lemma profile_flat {p : V (q+1)} (hp : B.W.B ≤ ‖p‖^2) :
    B.profile p = (H.v k).val + (D.ends k).change p :=
  B.W.outside _ _ _ (by rw [(D.ends k).change.norm_map]; exact B.W.rim.le.trans hp)

lemma endpoint_graph (rep : B.Endpoint P R) {a : S q} (ha : a ∉ B.inner) :
    core R a = bridge D k a (B.endTime a) := by
  obtain ⟨w,hw,e⟩ := rep a
  rw [B.outer_eq P _ ha] at e
  have h := lift_contact P (B.valid 1 a) e
  change bridge D k a (B.time 1 a) = w.val at h
  rw [B.final] at h
  exact hw.symm.trans h.symm

lemma endpoint_old (rep : B.Endpoint P R) (a : S q) (ha : a ∉ B.zone) :
    core R a = core (A (j k)) a := by
  rw [B.endpoint_graph P rep (show a ∉ B.inner from fun h => ha h.1),B.endZone ha,initial]


/-- On the central disk the polar direction and the signed seam
coordinate can both be read from the old representative of the last slice. -/
lemma endpoint_disk (rep : B.Endpoint P R) {a : S q} (ha : a ∈ B.inner)
    {p : V (q+1)} (ep : offset D k a = (D.ends k).change p) :
    ∃ w : S q, w.val = normalize (B.profile p) ∧
      Radial (H.L (.inl (i k))) w (H.z k) ((1+(H.d k).val)*‖B.profile p‖-1) (core R a) := by
  let L := H.L (.inl (i k))
  obtain ⟨u,hu,eu⟩ := rep a
  rw [B.inner_eq P 1 ha] at eu
  obtain ⟨z,hz,ez⟩ := Seam.old_coordinates L
    (show Seam.cap L (B.capDisk 1 (B.input ha)) = keep (T (i k)) u from P.level.injective eu)
  have hv : (1+z.2.val) • z.1.1.val = (1+(H.d k).val) • B.profile p := by
    change (Seam.pack L z).1.val = _
    rw [hz]
    change (1+(H.d k).val) • B.W.sweep (H.v k).val 1 (offset D k a) = _
    rw [ep,profile]
  have hd : 0 < 1+(H.d k).val := by linarith [(H.small k).1]
  have hs : 0 < 1+z.2.val := by linarith [z.2.property.1,L.small,L.germ.small.2]
  have hdir := congrArg NormedSpace.normalize hv
  rw [normalize_smul_of_pos hs,BandPinch.fixedNorm,normalize_smul_of_pos hd] at hdir
  have hn := congrArg norm hv
  rw [norm_smul,Real.norm_of_nonneg hs.le,BandPinch.unitNorm,mul_one,
    norm_smul,Real.norm_of_nonneg hd.le] at hn
  have he : z.1.2 = H.z k := congrArg Prod.snd hz
  refine ⟨z.1.1,hdir,(Seam.widenL L z).2,?_,?_⟩
  · change z.2.val = _
    linarith
  rw [← he]
  exact hu.symm.trans ez.symm


/-- Identify the endpoint in all three radial ranges. The innermost
range extends past the moving disk into a flat collar of the tube. -/
lemma rings (rep : B.Endpoint P R) (a : S q) (p : V (q+1))
    (hp : ⟪(H.u k).val,p⟫_ℝ = 0) (he : a.val = BandPinchSpec.ξ (H.u k) p) :
    (‖p‖ ∈ Icc (2*B.h) (3*B.h) → core R a = core (A (j k)) a) ∧
    (‖p‖ ∈ Icc B.h (2*B.h) → core R a = bridge D k a (B.endTime a)) ∧
    (‖p‖ = 2*B.h → B.endTime a = bottom D k) ∧
    (‖p‖ = B.h → 1-D.δ/2 < B.endTime a ∧
      B.profile p = (H.v k).val + (D.ends k).change p ∧
      (1+(H.d k).val)*‖B.profile p‖-1 = (H.d k).val + (D.ends k).b*(1-B.endTime a)) ∧
    (‖p‖ ≤ B.h → (p ≠ 0 → 0 < ⟪(D.ends k).change p,B.profile p⟫_ℝ) ∧
      ∃ w : S q, w.val = normalize (B.profile p) ∧
        Radial (H.L (.inl (i k))) w (H.z k) ((1+(H.d k).val)*‖B.profile p‖-1) (core R a)) := by
  obtain ⟨hn,hs⟩ := read_slope hp he
  have ep : offset D k a = (D.ends k).change p := congrArg (D.ends k).change hs
  have en : ‖offset D k a‖ = ‖p‖ := by rw [ep,(D.ends k).change.norm_map]
  have out (hb : B.h ≤ ‖p‖) : a ∉ B.inner := by
    intro hi
    have h := hi.2
    rw [en] at h
    exact (h.trans_lt B.size).not_ge (pow_le_pow_left₀ B.pos.le hb 2)
  have high (hb : 2*B.h ≤ ‖p‖) : B.endTime a = bottom D k := by
    rw [endTime,ite_eq_left hn,advance,B.high (hb.trans en.ge),zero_mul,add_zero]
  have flat (hb : ‖p‖ ≤ B.h) (ht : B.W.B ≤ ‖p‖^2) :
      1-D.δ/2 < B.endTime a ∧ B.profile p = (H.v k).val + (D.ends k).change p ∧
        (1+(H.d k).val)*‖B.profile p‖-1 = (H.d k).val + (D.ends k).b*(1-B.endTime a) := by
    have ha := B.start a ⟨p,hp,by linarith [B.pos],he⟩
    have hw := B.low (p := offset D k a) (by rw [en]; exact pow_le_pow_left₀ (norm_nonneg _) hb 2)
    have et : B.endTime a = stop D k (offset D k a) := by
      rw [endTime,ite_eq_left hn,advance,hw]
      ring
    rw [et]
    refine ⟨ha.room,B.profile_flat ht,?_⟩
    rw [B.profile_flat ht,← ep,← stop_eq]
    ring
  refine ⟨?_,fun h => B.endpoint_graph P rep (out h.1),fun h => high h.ge,
    fun h => flat h.le (by rw [h]; exact B.size.le),?_⟩
  · intro h
    rw [B.endpoint_graph P rep (out (by linarith [h.1,B.pos])),high h.1,initial]
  intro hb
  refine ⟨B.profile_pos hp,?_⟩
  by_cases hi : a ∈ B.inner
  · exact B.endpoint_disk P rep hi ep
  have hz : a ∈ B.zone := ⟨p,hp,by linarith [B.pos],he⟩
  have ht : B.W.B ≤ ‖p‖^2 := by
    rw [← en]
    exact le_of_not_ge (fun h => hi ⟨hz,h⟩)
  obtain ⟨endpt,ef,er⟩ := flat hb ht
  have ha := B.start a hz
  refine ⟨(D.ends k).right.e (slot D k a),?_,?_⟩
  · rw [ha.atRight,ha.restore,ep,ef]
    rfl
  rw [B.endpoint_graph P rep hi,er]
  exact last_tube ha endpt ((B.stop_bounds ha).2.trans ha.top.2)

open BandMeridians

include B in
/-- The stopping graph and the round cap give the signed model for the
same parametrized core as the one produced by the framed isotopy. -/
theorem single (cl : ClosedSpace M) (cn : ClosedSpace P.N) (hq : 1 ≤ q)
    (mark : MeridianSpec.Marked H D k) : ∃ R, Nonempty (Edges.Single D Z k R) := by
  obtain ⟨R,rep,old,near,avoid,across⟩ := B.framed P cl cn hq
  let L := H.L (.inl (i k))
  let Q : ∀ v, Path (core (T (i k)) v) (slice L (H.z k) (H.d k) v) :=
    fun v => stem L v (H.z k) (Edges.height H k)
  have cq : Continuous (fun z : S q × unitInterval => Q z.1 z.2) :=
    stemCont L (u := id) (z := fun _ => H.z k) (d := fun _ => Edges.height H k)
      continuous_id continuous_const continuous_const
  have hy : (y (i k)).val = -(H.v k).val := by rw [mark.1,neg_neg]
  have ht : 1-D.δ/2 ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [D.small.1,D.small.2]
  have base (a : S q) (ha : a ∈ B.zone) :
      bridge D k a (bottom D k) = core (A (j k)) a ∧ B.endTime a ∈ Icc (bottom D k) 1 := by
    have h := B.start a ha
    exact ⟨initial D k a,(B.stop_bounds h).1,(B.stop_bounds h).2.trans h.top.2⟩
  have tip (a : S q) (ha : a ∈ B.zone) (t : ℝ) (ht : t ∈ Ioc (1-D.δ/2) 1) :
      ∃ w : S q, w.val = (D.ends k).change a.val ∧
        Radial L w (H.z k) ((H.d k).val+(D.ends k).b*(1-t)) (bridge D k a t) :=
    ⟨_,(B.start a ha).atRight,last_tube (B.start a ha) ht.1 ht.2⟩
  obtain ⟨hit,f,J',model,h₀,h₁,off,pole⟩ :=
    BandEndpointModel.result (A (j k)) R (T (i k)) (H.u k) (H.v k) (y (i k))
      (D.ends k).change B.h B.pos mark.2.2.1 hy L (H.z k) (H.d k) (H.small k).1
      ((BandArcs.radius (A (j k)) (H.u k) (H.w k)).trans (H.arc k)) Q cq
      (bottom D k) (1-D.δ/2) (D.ends k).b (bottom_neg D k) ht (D.ends k).bpos
      (fun z => bridge D k z.1 z.2) B.endTime B.profile B.cylinder B.end_cont
      B.profile_cont base (axis (D := D) (k := k)) tip (B.profile_zero.trans hy.symm)
      (B.endpoint_old P rep) (B.rings P rep)
  have ef : (⟨fun a => J' (1,a),J'.continuous.comp (continuous_const.prodMk continuous_id)⟩ :
      C(S q,M)) = f := ContinuousMap.ext h₁
  let red : Edges.Reduction (A (j k)) R (T (i k)) (H.u k) (H.v k) (D.ends k).change
      (Edges.wire H k) B.h := ⟨J',by rw [ef]; exact model,h₀,off⟩
  refine ⟨R,⟨⟨B.h,B.pos,B.sub,old,near,avoid,across,red,hit,B.patch P rep,?_⟩⟩⟩
  intro t
  obtain ⟨s,hs⟩ := pole t
  have hw : red.wind (t,H.u k) =
      BandArcs.inward L (y (i k)) (H.z k) (dep L (Edges.height H k)) (unitInterval.symm s) := by
    change J' (t,H.u k) = (Q (y (i k))).symm (unitInterval.symm s)
    rw [Path.symm_apply,Function.comp_apply,unitInterval.symm_symm]
    exact hs
  rcases BandArcs.inwardSpec L (y (i k)) (H.z k) (dep L (Edges.height H k)) (unitInterval.symm s)
    with ⟨d,hd,z,hz,e⟩|⟨b,w,_,e⟩
  · exact Or.inl ⟨z,by rw [hz]; exact hd,hw.trans e⟩
  exact Or.inr ⟨w,hw.trans e⟩

end Plan
end Sweep

/-- Simultaneous signed band changes, with a relative framed isotopy
in every rounded presentation and a based pinch comparison on each edge. -/
theorem result : BandRoundingSpec.result := by
  apply Edges.assemble
  intro M q r cl hq _ I J K _ _ _ n c T A F i j x y γ H ε D Z k mark
  obtain ⟨B⟩ := Sweep.plan D Z k
  obtain ⟨G,P,cn⟩ := Levels.exists_closed cl (T (i k))
  exact B.single P cl cn hq mark

end IndexGeometry.TOP08.BandRounding
