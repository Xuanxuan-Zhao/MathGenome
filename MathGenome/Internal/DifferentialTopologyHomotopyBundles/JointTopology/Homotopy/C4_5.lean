import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.C4_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HSerreCo
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFiberSystem

noncomputable section
open CategoryTheory P202.Cellular JointTopology.HPages JointTopology.Compare
universe u v
namespace JointTopology.Homotopy.C4_5
open HCG HReplacements.Spec HFiberWeak.Spec HFiberSystem.Spec HSerreCo
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Algebra
variable (A : FilteredChain.{u})

/-- If the differential already lies in the target filtration step, vanishing
of the intervening first-page groups lets us push the cochain down to that
step by subtracting a boundary. The primitive stays in the starting step. -/
lemma reduceFiltration (p t n : ℤ) (ht : t ≤ p)
    (hv : ∀ k, t < k → k ≤ p → Subsingleton (A.E 1 k n))
    (x : A.C n) (hx : x ∈ A.F p n) (hd : A.d n (n-1) rfl x ∈ A.F t (n-1)) :
    ∃ y, y ∈ A.F p (n+1) ∧ x - A.d (n+1) n (by omega) y ∈ A.F t n := by
  by_cases ht' : t = p
  · subst p
    exact ⟨0, AddSubgroup.zero_mem _, by simpa using hx⟩
  let z : A.Z 1 p n := ⟨x,hx,A.mono (show t ≤ p-1 by omega) _ hd⟩
  have := hv p (by omega) le_rfl
  have hz : x ∈ A.denom 1 p n :=
    (QuotientAddGroup.eq_zero_iff z).mp (show (QuotientAddGroup.mk z : A.E 1 p n) = 0 from Subsingleton.elim _ _)
  obtain ⟨a,ha,_,⟨b,hb,rfl⟩,e⟩ := AddSubgroup.mem_sup.mp hz
  subst x
  rw [map_add,A.dd,add_zero] at hd
  obtain ⟨y,hfy,hy⟩ := reduceFiltration (p-1) t n (by omega)
    (fun k l h => hv k l (by omega)) a ha.1 hd
  refine ⟨b+y,(A.F p _).add_mem ?_ (A.mono (by omega) _ hfy),by rwa [map_add,← sub_sub,add_sub_cancel_right]⟩
  have H := hb.1
  rw [show p+1-1 = p by omega] at H
  exact H
termination_by (p-t).toNat
decreasing_by omega

/-- A cycle represents both a total class and a second-page class. -/
def Link (p n : ℤ) (x : A.homology n) (y : A.E 2 p n) :=
  ∃ z : A.cycles n, ∃ w : A.Z 2 p n, x = QuotientAddGroup.mk z ∧
    y = QuotientAddGroup.mk w ∧ w.val = z.val

lemma linkSub {p n : ℤ} {x x' : A.homology n} {y y' : A.E 2 p n}
    (h : Link A p n x y) (h' : Link A p n x' y') :
    Link A p n (x-x') (y-y') := by
  obtain ⟨z,w,rfl,rfl,e⟩ := h
  obtain ⟨a,b,rfl,rfl,f⟩ := h'
  exact ⟨z-a,w-b,rfl,rfl,congrArg₂ (· - ·) e f⟩

lemma cycleLower (p n : ℤ) (hv : ∀ k, k < p → Subsingleton (A.E 1 k n))
    (x : A.C n) (hx : x ∈ A.F (p-1) n) (hd : A.d n (n-1) rfl x = 0) :
    ∃ b, A.d (n+1) n (by omega) b = x ∧ b ∈ A.F (p-1) (n+1) := by
  let t := min A.lo p - 1
  obtain ⟨b,hf,hb⟩ := reduceFiltration A (p-1) t n (by unfold t; omega)
    (fun k _ h => hv k (by omega)) x hx (by rw [hd]; exact AddSubgroup.zero_mem _)
  rw [A.below t (by unfold t; omega), AddSubgroup.mem_bot,sub_eq_zero] at hb
  exact ⟨b,hb.symm,hf⟩

/-- Below the diagonal no nonzero total class can disappear in this relation. -/
lemma linkLeft {p n : ℤ} (hv : ∀ k, k < p → Subsingleton (A.E 1 k n))
    {x x' : A.homology n} {y : A.E 2 p n}
    (h : Link A p n x y) (h' : Link A p n x' y) : x = x' := by
  obtain ⟨z,w,e,f,g⟩ := linkSub A h h'
  rw [sub_self] at f
  have hw : w.val ∈ A.denom 2 p n := (QuotientAddGroup.eq_zero_iff w).mp f.symm
  rw [g] at hw
  obtain ⟨a,ha,_,⟨b,_,rfl⟩,d⟩ := AddSubgroup.mem_sup.mp hw
  have hd : A.d n (n-1) rfl z.val = 0 := z.property
  rw [← d,map_add,A.dd,add_zero] at hd
  obtain ⟨c,hc,_⟩ := cycleLower A p n hv a ha.1 hd
  apply sub_eq_zero.mp
  rw [e]
  exact (QuotientAddGroup.eq_zero_iff z).mpr
    ⟨c+b,by change A.d (n+1) n _ (c+b) = z.val; rw [map_add,hc,d]⟩

lemma dmem (p i j k : ℤ) (hj : j = i-1) (hk : k = i-1) (x : A.C i)
    (h : A.d i j hj x ∈ A.F p j) : A.d i k hk x ∈ A.F p k := by
  subst j k; exact h

/-- To compare two cohomologous cycles, first push their primitive down to
filtration p+1. Its differential then belongs to the page-two denominator. -/
lemma linkRight {p n : ℤ} (hv : ∀ k, p+1 < k → Subsingleton (A.E 1 k (n+1)))
    {x : A.homology n} {y y' : A.E 2 p n}
    (h : Link A p n x y) (h' : Link A p n x y') : y = y' := by
  obtain ⟨z,w,e,f,g⟩ := linkSub A h h'
  rw [sub_self] at e
  obtain ⟨b,hb⟩ := (QuotientAddGroup.eq_zero_iff z).mp e.symm
  change A.d (n+1) n _ b = z.val at hb
  have hz : A.d (n+1) n (by omega) b ∈ A.F p n := by rw [hb,← g]; exact w.property.1
  have aux (m : ℤ) (hm : m = n+1) (u : A.C m) (hu : A.d m n (by omega) u ∈ A.F p n) :
      A.d m n (by omega) u ∈ A.denom 2 p n := by
    subst m
    obtain ⟨v,_,hv'⟩ := reduceFiltration A (max A.hi (p+1)) (p+1) (n+1) (by omega)
      (fun k h _ => hv k h) u (by rw [A.above _ (by omega)]; trivial)
      (A.mono (show p ≤ p+1 by omega) _ (dmem A _ _ _ _ _ _ _ hu))
    apply AddSubgroup.mem_sup_right
    refine ⟨u - A.d _ _ (by omega) v, ⟨?_,?_⟩,by rw [map_sub,A.dd,sub_zero]⟩
    · rw [show p+2-1 = p+1 by omega]; exact hv'
    · change A.d _ _ _ _ ∈ A.F _ _
      simp only [map_sub,A.dd,sub_zero]
      rw [show p+2-1-(2-1) = p by omega]
      exact dmem A _ _ _ _ _ _ _ hu
  apply sub_eq_zero.mp
  rw [f]
  apply (QuotientAddGroup.eq_zero_iff w).mpr
  change w.val ∈ A.denom 2 p n
  rw [g,← hb]
  exact aux _ rfl b hz

lemma linkExists (p n : ℤ) (hv : ∀ k, p < k → Subsingleton (A.E 1 k n))
    (x : A.homology n) : ∃ y, Link A p n x y := by
  obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
  have hz : A.d n (n-1) rfl z.val = 0 := z.property
  obtain ⟨b,_,hb⟩ := reduceFiltration A (max A.hi p) p n (by omega)
    (fun k h _ => hv k h) z.val (by rw [A.above _ (by omega)]; trivial)
    (by rw [hz]; exact AddSubgroup.zero_mem _)
  let u := z.val - A.d (n+1) n (by omega) b
  have hu : A.d n (n-1) rfl u = 0 := by unfold u; rw [map_sub,A.dd,hz,sub_zero]
  let w : A.Z 2 p n := ⟨u,hb,by change A.d n (n-1) rfl u ∈ A.F _ _; rw [hu]; exact AddSubgroup.zero_mem _⟩
  refine ⟨_,⟨u,hu⟩,w,?_,rfl,rfl⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  exact ⟨b,by change A.d _ _ _ b = z.val - u; simp [u]⟩

/-- The differential of a second-page representative starts in step p−2.
Kill it there, so the correction leaves the second-page class unchanged. -/
lemma linkOnto (p n : ℤ) (hv : ∀ k, k < p-1 → Subsingleton (A.E 1 k (n-1)))
    (y : A.E 2 p n) : ∃ x, Link A p n x y := by
  obtain ⟨w,rfl⟩ := QuotientAddGroup.mk_surjective y
  have aux (m : ℤ) (hm : m = n-1) (u : A.C m)
      (hu : u ∈ A.F (p-2) m) (hd : A.d m (m-1) rfl u = 0) :
      ∃ b, A.d n m hm b = u ∧ b ∈ A.F (p-1) n := by
    rw [← hm] at hv
    have en : n = m+1 := by omega
    clear w
    subst n
    obtain ⟨b,hb,hf⟩ := cycleLower A (p-1) m hv u
      (by rw [show p-1-1 = p-2 by omega]; exact hu) hd
    exact ⟨b,hb,A.mono (by omega) _ hf⟩
  obtain ⟨b,hb,hf⟩ := aux _ rfl (A.d n (n-1) rfl w.val) w.property.2 (A.dd _ _ _ _ _ _)
  let u := w.val - b
  have hu : A.d n (n-1) rfl u = 0 := by unfold u; rw [map_sub,hb,sub_self]
  let z : A.Z 2 p n := ⟨u,(A.F p n).sub_mem w.property.1 (A.mono (by omega) _ hf),
    by change A.d n (n-1) rfl u ∈ A.F _ _; rw [hu]; exact AddSubgroup.zero_mem _⟩
  refine ⟨_,⟨u,hu⟩,z,rfl,?_,rfl⟩
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  change w.val - u ∈ A.denom 2 p n
  rw [show w.val - u = b by simp [u]]
  apply AddSubgroup.mem_sup_left
  refine ⟨hf,?_⟩
  change A.d n (n-1) rfl b ∈ A.F _ _
  rw [hb,show p-1-(2-1) = p-2 by omega]
  exact w.property.2

/-- The two edge comparisons only need vanishing in three adjacent degrees. -/
lemma collapse (p n : ℤ)
    (hv : ∀ k i, (i = n ∧ k ≠ p) ∨ (i = n+1 ∧ p+1 < k) ∨ (i = n-1 ∧ k < p-1) →
      Subsingleton (A.E 1 k i)) :
    ∃ e : A.homology n ≃+ A.E 2 p n, ∀ x, Link A p n x (e x) := by
  choose f hf using linkExists A p n (fun k h => hv k n (.inl ⟨rfl,by omega⟩))
  have left := @linkLeft A p n (fun k h => hv k n (.inl ⟨rfl,by omega⟩))
  have right := @linkRight A p n (fun k h => hv k _ (.inr (.inl ⟨rfl,h⟩)))
  have sub (x y) : f (x-y) = f x - f y := right (hf _) (linkSub A (hf x) (hf y))
  have zero : f 0 = 0 := by simpa using sub 0 0
  let g : A.homology n →+ A.E 2 p n :=
    ⟨⟨f,zero⟩,fun x y => sub_eq_iff_eq_add.mp (by rw [← sub,add_sub_cancel_right])⟩
  have bij : Function.Bijective g := by
    constructor
    · intro x y e
      change f x = f y at e
      exact left (hf x) (e.symm ▸ hf y : Link A p n y (f x))
    · intro y
      obtain ⟨x,h⟩ := linkOnto A p n (fun k l => hv k _ (.inr (.inr ⟨rfl,l⟩))) y
      exact ⟨x,right (hf x) h⟩
  exact ⟨AddEquiv.ofBijective g bij,hf⟩
end Algebra

open Topology Set
abbrev Pt := PUnit.{u+1}

@[instance_reducible] def ptCells : CellStructure Pt.{u} where
  Cell n := ULift.{u} (PLift (n = 0))
  characteristic _ _ := .const _ PUnit.unit

section
local instance : CellStructure Pt.{u} := ptCells
lemma ptMem (x : Pt.{u}) : x ∈ openCell Pt 0 ⟨⟨rfl⟩⟩ :=
  ⟨⟨0,by simp⟩,Subsingleton.elim _ _⟩

lemma ptFull : skeletonLT Pt.{u} 1 = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨_,ptMem x⟩⟩⟩

@[instance_reducible] def ptCW : CWStructure Pt.{u} where
  toCellStructure := ptCells
  hausdorff := inferInstance
  interior_embedding := by
    rintro n ⟨⟨rfl⟩⟩
    exact IsEmbedding.of_subsingleton _
  disjoint_interiors := by
    rintro ⟨_,⟨⟨rfl⟩⟩⟩ _ ⟨_,⟨⟨rfl⟩⟩⟩ _ h
    exact (h rfl).elim
  cover := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨_,ptMem x⟩⟩
  boundary_lands := by
    rintro n ⟨⟨rfl⟩⟩ x _
    have h := x.property
    rw [Metric.mem_sphere,Subsingleton.elim x.val 0,dist_self] at h
    exact (zero_ne_one h).elim
  closure_finite := by
    intro n c
    exact ⟨{⟨0,⟨⟨rfl⟩⟩⟩},fun x _ => mem_iUnion.mpr ⟨⟨0,⟨⟨rfl⟩⟩⟩,
      mem_iUnion.mpr ⟨Finset.mem_singleton_self _,ptMem x⟩⟩⟩
  weak_topology := by
    intro A
    constructor
    · exact fun h n c => h.preimage (characteristic Pt n c).continuous
    · exact fun _ => isClosed_discrete _
  attachment_quotient := by
    intro n
    refine isQuotientMap_iff_isClosed.mpr ⟨?_,?_⟩
    · intro y
      cases n with
      | zero => exact ⟨.inr ⟨⟨⟨rfl⟩⟩,⟨0,by simp⟩⟩,Subsingleton.elim _ _⟩
      | succ n =>
        have h : PUnit.unit ∈ skeletonLT Pt.{u} (n+1) :=
          mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by omega,mem_iUnion.mpr ⟨_,ptMem _⟩⟩⟩
        exact ⟨.inl ⟨_,h⟩,Subsingleton.elim _ _⟩
    · intro s
      exact ⟨fun h => h.preimage (continuous_of_const fun _ _ => Subsingleton.elim _ _), fun _ => isClosed_discrete _⟩
end

variable {M : Type v} [AddCommGroup M] {a : pairsType.{0,max u v,u}}
    {X Y : BaseMap.{u}} {S : Sequence X M a} {T : Sequence Y M a}

lemma pulls_iff {U V : TopCat.{u}} (f : U ⟶ V) (i : ℤ) (x : Coh M V i) (y : Coh M U i) :
    Pulls f i x y ↔ y = onCoh M f i x := by
  constructor
  · rintro ⟨z,w,rfl,rfl,e⟩
    exact congrArg (QuotientAddGroup.mk' (coboundaries M U i))
      (show w = onCycles M f i z from Subtype.ext e)
  · rintro rfl
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk_surjective x
    exact ⟨z,onCycles M f i z,rfl,rfl,rfl⟩

lemma links_iff (h : Abuts S) (p i : ℤ) (x : Coh M X.E i) (y : (complex S.h).E 2 p i) :
    Links S p i x y ↔ Link (complex S.h) p i (totalIso M X i x) y := by
  have hs : S.src = sourceMap X := TopCat.ext h.2.1
  unfold Links
  simp only [pulls_iff,hs]
  constructor
  · rintro ⟨z,w,e,g,f⟩
    exact ⟨z,w,e.symm,f,g⟩
  · rintro ⟨z,w,e,f,g⟩
    exact ⟨z,w,e.symm,g,f⟩

lemma linkMap {s : Second a S.h S.act} {t : Second a T.h T.act} {m : Pages S T}
    {f : Square X Y} (nat : Natural S T f s t m)
    {p i : ℤ} {x : Coh M Y.E i} {y : (complex T.h).E 2 p i}
    (l : Links T p i x y) :
    Links S p i (onCoh M (TopCat.ofHom f.e) i x) (m 2 p i y) := by
  obtain ⟨g,⟨G,hG,hg⟩,hm,_⟩ := nat
  obtain ⟨z,w,e,d,rfl⟩ := l
  rw [pulls_iff] at e
  refine ⟨onCycles M G i z,g.onZ 2 p i w,?_,?_,hm _ _ _ _⟩
  · rw [pulls_iff]
    change onCoh M G i (QuotientAddGroup.mk z) = _
    rw [e,onCoh_comp,onCoh_comp,show G ≫ T.src = S.src ≫ TopCat.ofHom f.e from TopCat.ext hG]
  · change g.f i w.val = pull M G i z.val
    rw [hg,d]; rfl

lemma collapsedEdge (h : Abuts S) (p n : ℤ)
    (hv : ∀ k i, (i = n ∧ k ≠ p) ∨ (i = n+1 ∧ p+1 < k) ∨ (i = n-1 ∧ k < p-1) →
      Subsingleton ((complex S.h).E 1 k i)) :
    ∃ e : Coh M X.E n ≃+ (complex S.h).E 2 p n, ∀ x, Links S p n x (e x) := by
  obtain ⟨e,he⟩ := collapse (complex S.h) p n hv
  exact ⟨(totalIso M X n).trans e, fun x => (links_iff h p n _ _).mpr (he _)⟩

def overPoint (X : BaseMap.{u}) (b : X.B) : BaseMap.{u} where
  E := TopCat.of (Fiber X.s b)
  B := TopCat.of Pt
  cw := ptCW
  s := .const _ PUnit.unit
  serre := by
    intro n h f _
    exact ⟨⟨fun x => f (forgetK x).1, f.continuous.comp
      (continuous_fst.comp HReplacements.continuous_forgetK)⟩,fun _ => rfl,fun _ _ => Subsingleton.elim _ _⟩
  dim := 0
  full := ptFull

def inclusion (X : BaseMap.{u}) (b : X.B) : Square (overPoint X b) X where
  e := ⟨fun x => (forgetK x).val, continuous_subtype_val.comp HReplacements.continuous_forgetK⟩
  b := .const _ b
  comm x := (forgetK x).property

section Ordinary
open P202Specs.SingularChains P202Specs.CohomologyPairs P202.SingularDegreeZero
open Opposite HomologicalComplex CategoryTheory.Limits
variable (M : Type v) [AddCommGroup M] {U V : TopCat.{u}}

abbrev dual (U : TopCat.{u}) :=
  (dualComplexFunctor ℤ M (.down ℕ)).obj (op (P202Specs.SingularChains.complex ℤ ℤ U))

/-- Every zero cocycle evaluates equally on zero chains of equal augmentation
in a path-connected space, by the cokernel description of path components. -/
lemma degreeZeroMaps [PathConnectedSpace V] (f g : U ⟶ V) :
    (D M 0).map f.op = (D M 0).map g.op := by
  let F := (chainFunctor ℤ ℤ).op ⋙ dualComplexFunctor ℤ M (.down ℕ)
  change homologyMap (F.map f.op) 0 = homologyMap (F.map g.op) 0
  rw [← cancel_epi ((F.obj (op V)).homologyπ 0),homologyπ_naturality,homologyπ_naturality]
  suffices e : cyclesMap (F.map f.op) 0 = cyclesMap (F.map g.op) 0 by rw [e]
  rw [← cancel_mono ((F.obj (op U)).iCycles 0),cyclesMap_i,cyclesMap_i]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  let l : Chains ℤ V 0 →ₗ[ℤ] M := (dual M V).iCycles 0 z
  apply LinearMap.ext
  intro x
  change l ((chainMap ℤ ℤ f).f 0 x) = l ((chainMap ℤ ℤ g).f 0 x)
  rw [← sub_eq_zero,← map_sub]
  let w := (chainMap ℤ ℤ f).f 0 x - (chainMap ℤ ℤ g).f 0 x
  have ha : augmentation ℤ ℤ V w = 0 := by
    unfold w
    rw [map_sub,← ModuleCat.comp_apply,← ModuleCat.comp_apply,
      augmentation_naturality,augmentation_naturality,sub_self]
  rw [← componentProjection_sum,ModuleCat.comp_apply] at ha
  have hc : componentProjection ℤ ℤ V w = 0 := by
    apply Finsupp.ext
    intro i
    rw [← sumCoefficients_eq_eval ℤ ℤ _ _ i]
    exact congrArg ULift.down ha
  let L := ShortComplex.mk _ _ (boundary_componentProjection ℤ ℤ V)
  obtain ⟨b,hb⟩ := L.moduleCat_exact_iff.mp
    (L.exact_of_g_is_cokernel (componentProjectionIsCokernel ℤ ℤ V)) w hc
  change l w = 0
  rw [← hb]
  have he := CategoryTheory.congr_fun ((dual M V).iCycles_d 0 1) z
  exact congrArg (fun k : Chains ℤ V 1 →ₗ[ℤ] M => k b) he

lemma degreeZeroIso [PathConnectedSpace U] [PathConnectedSpace V] (f : U ⟶ V) :
    IsIso ((D M 0).map f.op) := by
  let g : V ⟶ U := TopCat.ofHom (.const _ (Classical.arbitrary U))
  refine ⟨(D M 0).map g.op,?_,?_⟩
  · rw [← Functor.map_comp]
    exact (degreeZeroMaps M (g ≫ f) (𝟙 V)).trans ((D M 0).map_id _)
  · rw [← Functor.map_comp]
    exact (degreeZeroMaps M (f ≫ g) (𝟙 U)).trans ((D M 0).map_id _)

/-- On a point every face is the same. In even positive chain degrees the
alternating sum is therefore an isomorphism. -/
lemma pointBoundary [Subsingleton U] (n : ℕ) (h : ¬Even (n+2)) :
    IsIso ((P202Specs.SingularChains.complex ℤ ℤ U).d (n+1) n) := by
  have (j : ℕ) : Subsingleton (Simplex U j) := (simplexEquiv U j).injective.subsingleton
  have e : Function.Bijective (@face U n 0) := by
    refine ⟨fun _ _ _ => Subsingleton.elim _ _,fun x => ?_⟩
    exact ⟨(simplexEquiv U (n+1)).symm (.const _ (Top03Specs.LocalSingular.vertex x 0)), Subsingleton.elim _ _⟩
  let i := Finsupp.mapDomain.linearEquiv ℤ ℤ (Equiv.ofBijective _ e)
  have eq : boundary ℤ ℤ U n = i.toLinearMap := by
    apply Finsupp.lhom_ext
    intro s m
    refine (P202.SingularChains.boundary_single ℤ ℤ U n s m).trans ?_
    simp only [show ∀ j, face j s = face 0 s from fun _ => Subsingleton.elim _ _,
      ← Finset.sum_smul,Fin.sum_neg_one_pow,ite_eq_right h,one_smul]
    exact (Finsupp.mapDomain_single (f := ⇑(Equiv.ofBijective _ e))).symm
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (show Function.Bijective (boundary ℤ ℤ U n) by rw [eq]; exact i.bijective)

lemma pointPositive [Subsingleton U] (n : ℕ) :
    IsZero ((D M (n+1)).obj (op U)) := by
  let L : CochainComplex (ModuleCat.{max u v} ℤ) ℕ := dual M U
  change IsZero (L.homology (n+1))
  rw [← exactAt_iff_isZero_homology,exactAt_iff' L n (n+1) (n+2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro x hx
  by_cases h : Even (n+2)
  · have := pointBoundary (U := U) (n+1) (by simpa [Nat.even_add_one] using h)
    have : IsIso (L.d (n+1) (n+2)) :=
      ((dualFunctor ℤ M).mapIso (asIso
        ((P202Specs.SingularChains.complex ℤ ℤ U).d (n+2) (n+1))).op).isIso_hom
    have e := (ConcreteCategory.isIso_iff_bijective (L.d (n+1) (n+2))).mp inferInstance
    exact ⟨0,(map_zero _).trans (e.1 (hx.trans (map_zero _).symm)).symm⟩
  · have := pointBoundary (U := U) n h
    have : IsIso (L.d n (n+1)) :=
      ((dualFunctor ℤ M).mapIso (asIso
        ((P202Specs.SingularChains.complex ℤ ℤ U).d (n+1) n)).op).isIso_hom
    exact ((ConcreteCategory.isIso_iff_bijective (L.d n (n+1))).mp inferInstance).2 x
end Ordinary

/-- Inverse transport appends a path without changing the source coordinate. -/
lemma fixedEdge (S : Sequence X M a) : Fixed S := by
  intro b
  obtain ⟨j,hj,hiso⟩ := HFiberSystem.comparison.{u,v} X.s X.serre b
  let i : TopCat.of (hofib X.s b) ⟶ X.E := TopCat.ofHom
    ⟨fun x => pathSource X.s (forgetK x).val,
      (sourceMap X).hom.continuous.comp (continuous_subtype_val.comp HReplacements.continuous_forgetK)⟩
  refine ⟨i,j,hj,fun _ => rfl,?_,fun q => ⟨(hiso M q).2,?_⟩⟩
  · intro y
    exact congrArg (pathSource X.s) (hj y)
  · intro x
    refine ⟨onCoh M i _ x,(pulls_iff _ _ _ _).mpr rfl,?_⟩
    intro g
    rw [pulls_iff,onCoh_comp]
    have eq : TopCat.ofHom (S.U g.symm) ≫ i = i := by
      apply TopCat.ext
      intro y
      have hmove := congrArg i (S.correct g.symm y)
      exact hmove
    rw [eq]

/-- Pull back along the actual fiber inclusion over a point. The comparison
works at any base point, including each vertex of the chosen CW structure. -/
lemma columnEdge (S : ∀ X : BaseMap.{u}, Sequence X M a)
    (e : ∀ X, Second a (S X).h (S X).act)
    (t : ∀ {X Y}, Square X Y → Pages (S X) (S Y))
    (h : ∀ X, Abuts (S X))
    (nat : ∀ {X Y} (f : Square X Y), Natural (S X) (S Y) f (e X) (e Y) (t f))
    (X : BaseMap.{u}) : Column S t X := by
  intro _ b
  let Y := overPoint X b
  let f := inclusion X b
  refine ⟨Y,f,Iso.refl _,rfl,⟨PUnit.unit⟩,inferInstanceAs (Subsingleton Pt.{u}),
    fun _ => rfl,fun _ => rfl,?_⟩
  intro q
  obtain ⟨u,hu⟩ := collapsedEdge (h Y) 0 (-q) (by
    intro k i hk
    apply FilteredChain.page_outside
    change k < -(0 : ℤ) ∨ 0 < k
    omega)
  refine ⟨u,hu,?_⟩
  intro x
  obtain ⟨z,hz⟩ := linkExists (complex (S X).h) 0 (-q)
    (fun k l => FilteredChain.page_outside _ _ _ _ (.inr l)) (totalIso M X (-q) x)
  have l := (links_iff (h X) _ _ _ _).mpr hz
  refine ⟨z,l,?_⟩
  rw [pulls_iff,AddEquiv.symm_apply_eq]
  exact linkRight (complex (S Y).h)
    (fun k hk => FilteredChain.page_outside _ _ _ _ (.inr (show 0 < k by omega)))
    ((links_iff (h Y) _ _ _ _).mp (linkMap (nat f) l))
    ((links_iff (h Y) _ _ _ _).mp (hu _))

section BottomRow
open JointTopology.LocalHomology JointTopology.LocalSystems
open P202Specs.RelativeSingularChains (Pair)
open Top03Specs.LocalSingular (vertex)
open HomologicalComplex Opposite

lemma contraIso {P : Pair.{u}} {L K : integral.{max u v,u} P.space}
    (r : pairsType.{0,max u v,u}) (β : pullback (𝟙 P.space) K ⟶ L)
    (hb : ∀ x : P.space, IsIso (β.app ⟨x⟩)) :
    IsIso (contra r (𝟙 P) (L := L) (K := K) β) := by
  let F := contra r (𝟙 P) (L := L) (K := K) β
  have : ∀ n, IsIso (F.f n) := by
    intro n
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    have e (s : P202Specs.SingularChains.Simplex P.space n) :
        Function.Bijective (β.app ⟨vertex s 0⟩) :=
      (ConcreteCategory.isIso_iff_bijective _).mp (hb _)
    constructor
    · intro x y eq
      apply Subtype.ext
      funext s
      apply (e s).1
      exact congrArg (fun z : RelativeCochain P L n => z.val s) eq
    · intro y
      let z : RelativeCochain P L n := y
      choose x hx using fun s => (e s).2 (z.val s)
      refine ⟨⟨x,?_⟩,?_⟩
      · intro s hs
        exact (e s).1 ((hx s).trans ((z.property s hs).trans (map_zero _).symm))
      · exact Subtype.ext (funext hx)
  exact HomologicalComplex.Hom.isIso_of_components F

/-- Use the natural constant-path square to compute degree zero on the strict
fibers, so connectivity is needed only on these fibers. -/
lemma strictIso (X : BaseMap.{u}) (b : X.B)
    (hc : PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b))
    (F : C(hofib X.s b,hofib (identityBase X).s b))
    (hF : ∀ y, F y = HFiberSystem.Spec.image X.s (identityBase X).s X.s (.id _) (fun _ => rfl) y) :
    IsIso ((D M 0).map (TopCat.ofHom F).op) := by
  let Y := identityBase X
  have : Subsingleton (HFiberWeak.Spec.Fiber Y.s b) :=
    ⟨fun x y => forgetK.injective (Subtype.ext
      ((show (forgetK x).val = b from (forgetK x).property).trans
        (show (forgetK y).val = b from (forgetK y).property).symm))⟩
  have : Nonempty (HFiberWeak.Spec.Fiber Y.s b) := ⟨forgetK.symm ⟨b,rfl⟩⟩
  have : PathConnectedSpace (HFiberWeak.Spec.Fiber Y.s b) := by infer_instance
  obtain ⟨j,hj,ej⟩ := HFiberSystem.comparison.{u,v} X.s X.serre b
  obtain ⟨k,hk,ek⟩ := HFiberSystem.comparison.{u,v} Y.s Y.serre b
  obtain ⟨R,G,hR,_,hcomp,_⟩ := HFiberSystem.natural.{u,v} X.s Y.s X.s (.id _) (fun _ => rfl)
  let g : C(HFiberWeak.Spec.Fiber X.s b,HFiberWeak.Spec.Fiber Y.s b) := G b
  have eq : TopCat.ofHom j ≫ TopCat.ofHom F = TopCat.ofHom g ≫ TopCat.ofHom k := by
    rw [show F = R b from ContinuousMap.ext fun y => (hF y).trans (hR b y).symm]
    exact congrArg TopCat.ofHom (hcomp b j k hj hk)
  have := (ej M 0).2
  have := (ek M 0).2
  have := degreeZeroIso M (TopCat.ofHom g)
  have e := congrArg (fun f => (D M 0).map (Quiver.Hom.op f)) eq
  simp only [op_comp,Functor.map_comp] at e
  have : IsIso ((D M 0).map (TopCat.ofHom F).op ≫ (D M 0).map (TopCat.ofHom j).op) :=
    by rw [e]; infer_instance
  exact IsIso.of_isIso_comp_right _ ((D M 0).map (TopCat.ofHom j).op)

lemma bottomBijective {T : Sequence (identityBase X) M a}
    {s : Second a S.h S.act} {t : Second a T.h T.act} {m : Pages S T}
    (nat : Natural S T (projection X) s t m)
    (hc : ∀ b, PathConnectedSpace (HFiberWeak.Spec.Fiber X.s b)) (p : ℕ) :
    Function.Bijective (m 2 (-p) (-p)) := by
  obtain ⟨_,_,_,hn⟩ := nat
  obtain ⟨β,hβ,e⟩ := hn 0
  let L := localSystem (X := X) (S.act 0)
  let K := localSystem (X := identityBase X) (T.act 0)
  let F := contra a (baseArrow (projection X)) (L := L) (K := K) β
  have hiso : IsIso F := by
    apply contraIso (P := basePair X) (L := L) (K := K) a β
    intro b
    obtain ⟨R,hR,eR⟩ := hβ b
    rw [eR]
    exact strictIso X b (hc b) R hR
  have bij := (ConcreteCategory.isIso_iff_bijective (homologyMap F p)).mp
    (show IsIso (homologyMap F p) from
      ((homologyFunctor _ _ p).mapIso (asIso F)).isIso_hom)
  suffices H : Function.Bijective (m 2 (-p) (-(p+(0 : ℕ) : ℤ))) by rwa [show -(p+(0 : ℕ) : ℤ) = -(p : ℤ) by omega] at H
  constructor
  · intro x y eq
    apply (t p 0).injective
    apply bij.1
    exact (e p x).symm.trans ((congrArg (s p 0) eq).trans (e p y))
  · intro y
    obtain ⟨x,hx⟩ := bij.2 (s p 0 y)
    obtain ⟨z,rfl⟩ := (t p 0).surjective x
    exact ⟨z,(s p 0).injective ((e p z).trans hx)⟩

lemma identityFiber (X : BaseMap.{u}) (b : X.B) (n : ℕ) :
    Subsingleton ((D M (n+1)).obj (op (TopCat.of (hofib (identityBase X).s b)))) := by
  let Y := identityBase X
  have : Subsingleton (HFiberWeak.Spec.Fiber Y.s b) :=
    ⟨fun x y => forgetK.injective (Subtype.ext
      ((show (forgetK x).val = b from (forgetK x).property).trans
        (show (forgetK y).val = b from (forgetK y).property).symm))⟩
  obtain ⟨j,_,ej⟩ := HFiberSystem.comparison.{u,v} Y.s Y.serre b
  have hz := pointPositive M (U := TopCat.of (HFiberWeak.Spec.Fiber Y.s b)) n
  have := (ej M (n+1)).2
  have hz' := (asIso ((D M (n+1)).map (TopCat.ofHom j).op)).isZero_iff.mpr hz
  exact ModuleCat.isZero_iff_subsingleton.mp hz'

lemma belowDiagonal (S : Sequence X M a) (k i : ℤ) (h : k < i) :
    Subsingleton ((complex S.h).E 1 k i) := by
  have e := first_quadrant M X S.h 1 (-k) (-i) le_rfl (by omega)
  rwa [neg_neg,neg_neg] at e

/-- The cell coordinates are a product, including for an infinite skeleton. -/
lemma identityAbove {X : BaseMap.{u}} (T : Sequence (identityBase X) M a)
    (p n : ℕ) : Subsingleton ((complex T.h).E 1 (-p) (-(p+((n+1 : ℕ) : ℤ)))) := by
  choose η hη using HLayer.generators
  obtain ⟨L,_,hq⟩ := signed_rows T η hη
  obtain ⟨e,_,_,hd,_⟩ := hq (n+1 : ℕ)
  obtain ⟨u,_⟩ := value_equiv (S := T) (q := n+1) _ e (hd p)
  rw [index_eq p (n+1)]
  constructor
  intro x y
  apply u.injective
  exact funext fun c => (identityFiber (M := M) X
    (P202.Cellular.characteristic (identityBase X).B p c (HLayer.origin p)) n).elim _ _

lemma identityOff {X : BaseMap.{u}} (T : Sequence (identityBase X) M a)
    (k i : ℤ) (h : k ≠ i) : Subsingleton ((complex T.h).E 1 k i) := by
  by_cases hp : 0 < k
  · exact FilteredChain.page_outside _ _ _ _ (.inr hp)
  rcases lt_or_gt_of_ne h with l|l
  · exact belowDiagonal T k i l
  · have H := identityAbove T (-k).toNat (k-i-1).toNat
    rw [show -(((-k).toNat : ℤ)+(((k-i-1).toNat+1 : ℕ) : ℤ)) = i by omega,
      show -((-k).toNat : ℤ) = k by omega] at H
    exact H

lemma bottomEdge {T : Sequence (identityBase X) M a}
    {s : Second a S.h S.act} {t : Second a T.h T.act} {m : Pages S T}
    (h : Abuts S) (k : Abuts T) (nat : Natural S T (projection X) s t m) :
    Bottom S T m := by
  intro hc p
  obtain ⟨e,he⟩ := collapsedEdge k (-p) (-p) (fun l i H => identityOff T l i (by omega))
  refine ⟨e,he,bottomBijective nat hc p,?_⟩
  intro x y
  have l := linkMap nat (he x)
  rw [pulls_iff]
  constructor
  · intro hy
    apply (totalIso M X (-p)).injective
    exact linkLeft (complex S.h) (fun j hj => belowDiagonal S j _ hj)
      ((links_iff h _ _ _ _).mp hy) ((links_iff h _ _ _ _).mp l)
  · rintro rfl
    exact l
end BottomRow

/-- TOP04-4.5, including the two edges for the same functorial sequence. -/
theorem serreCohomologyEdges : result.{u,v} := by
  obtain ⟨laws,r,H⟩ := HSerreCo.serreCohomology.{u,v}
  refine ⟨laws,r,?_⟩
  intro M inst
  obtain ⟨S,e,t,h,nat,idt,comp⟩ := H M
  exact ⟨S,e,@t,h,@nat,idt,@comp,fun X => bottomEdge (h X) (h _) (nat (projection X)),
    columnEdge S e (@t) h (@nat), fun X => fixedEdge (S X)⟩

end JointTopology.Homotopy.C4_5
