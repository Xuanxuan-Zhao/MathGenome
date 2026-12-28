import Mathlib.Algebra.Colimit.Module
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HFilteredNatural
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Homotopy.HInfiniteSerre
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.C4_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreLayer
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreGeneralMap
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreBottom
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Homotopy.HInfiniteSerreColumn
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.AttachedCellPresentations

/-!
# Homological Serre sequences over arbitrary CW bases

We compare finite restrictions using the common choices of the finite theorem.
The colimit of the pages is constructed separately from the colimit of the total
homology groups. In total degree n the first quadrant gives a common stable page
n+2 for every restriction. This lets us identify the graded pieces of the union
filtration there. The maps of arbitrary squares are then obtained from cellular
squares by passage to the mapping-path replacement.
-/

noncomputable section
open CategoryTheory HomologicalComplex
universe u v w
namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem approximation {X Y : Fibration.{u}} (g : Square X Y) : Approximation g := by
  obtain ⟨⟨c, ⟨J⟩⟩, h⟩ := HFilteredNatural.filtered X.s Y.s g.e g.b g.w
  obtain ⟨_, G, _, hc, _, hm, he⟩ := h c J
  exact ⟨c, J, G, hc, hm, fun x y => (he x y).2⟩

theorem replacement {X Y : Fibration.{u}} (g : Square X Y) : Replacement g :=
  HLayerMap.induced X.s Y.s g.e g.b g.w

variable {A B : Pages.{w}}

/-- At page n+2 the outgoing differential leaves the quadrant, and an
incoming differential must have source in degree n+1 and column at least n+2. -/
theorem Pages.stable (A : Pages.{w}) : Stable A := by
  intro r p n hn hr
  have h : 2 ≤ r := by omega
  constructor
  · ext x
    by_cases hp : n < p
    · let := A.quadrant r p n h (.inr hp)
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · let := A.quadrant r (p-r) (n-1) h (.inl (by omega))
      exact Subsingleton.elim _ _
  refine ⟨?_, A.onto r p n h⟩
  suffices aux : ∀ s m, m = n+1 → Function.Injective (A.next r (s-r) (m-1)) by
    have a := aux (p+r) (n+1) rfl
    rw [add_sub_cancel_right, add_sub_cancel_right] at a
    exact a
  intro s m hm
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨y,hy⟩ := (A.exact r s m h x.val).mp ⟨x,rfl,hx⟩
  apply Subtype.ext
  by_cases hs : m < s
  · let := A.quadrant r s m h (.inr hs)
    rw [Subsingleton.elim y 0, map_zero] at hy
    exact hy.symm
  · let := A.quadrant r (s-r) (m-1) h (.inl (by omega))
    exact Subsingleton.elim _ _

/-- Lift through each successive quotient, correcting the difference in
the preceding subgroup. The induction stops at the total degree. -/
theorem compareFiltration {T V : ℤ → ModuleCat.{w} ℤ}
    (a : Abutment A T) (b : Abutment B V) (n : ℤ) (hn : 0 ≤ n)
    (e : T n →+ V n) (f : PageMap A B)
    (he : ∀ p x, x ∈ a.F p n → e x ∈ b.F p n)
    (hc : ∀ p (x : a.F p n) (y : b.F p n), y.val = e x.val →
      f.f (n+2) p n (a.gr p n x) = b.gr p n y)
    (hf : ∀ p, Function.Bijective (f.f (n+2) p n)) : Function.Bijective e := by
  let P (p : ℤ) := (∀ x ∈ a.F p n, e x = 0 → x = 0) ∧
    (∀ y ∈ b.F p n, ∃ x ∈ a.F p n, e x = y)
  have base : P (-1) := by
    unfold P
    simp [a.below _ _ (by decide : (-1 : ℤ) < 0), b.below _ _ (by decide : (-1 : ℤ) < 0)]
  have step (p : ℤ) (ih : P (p-1)) : P p := by
    constructor
    · intro x hx h
      apply ih.1 x _ h
      apply (a.ker p n hn ⟨x,hx⟩).mp
      apply (hf p).1
      rw [hc p _ 0 h.symm, map_zero, map_zero]
    · intro y hy
      obtain ⟨z,hz⟩ := (hf p).2 (b.gr p n ⟨y,hy⟩)
      obtain ⟨x,rfl⟩ := a.onto p n hn z
      let t : b.F p n := ⟨e x.val, he p _ x.property⟩
      have ht : y - e x.val ∈ b.F (p-1) n := by
        apply (b.ker p n hn (⟨y,hy⟩ - t)).mp
        rw [map_sub, ← hc p x t rfl, hz, sub_self]
      obtain ⟨w,hw,hw'⟩ := ih.2 _ ht
      exact ⟨w + x.val, (a.F p n).add_mem (a.mono _ _ _ (by omega : p-1 ≤ p) hw)
        x.property, by rw [map_add,hw',sub_add_cancel]⟩
  have aux (k : ℕ) : P k := by
    induction k with
    | zero => apply step; simpa using base
    | succ k ih => apply step; simpa using ih
  have h : P n := by simpa only [Int.toNat_of_nonneg hn] using aux n.toNat
  exact ⟨(injective_iff_map_eq_zero _).2 (fun x => h.1 x (by rw [a.full n n hn le_rfl]; trivial)),
    fun y => (h.2 y (by rw [b.full n n hn le_rfl]; trivial)).imp fun _ hx => hx.2⟩

theorem comparison {M : Type v} [AddCommGroup M] {X Y : Fibration.{u}}
    {r : HSerreH.Rules.{u,v}} (S : Sequence M X r) (U : Sequence M Y r)
    (g : Square X Y) (f : PageMap S.pages U.pages) (h : Natural S U g f) :
    Comparison S U g f := by
  intro h₂ n
  exact compareFiltration S.abut U.abut n (by omega) _ f
    (fun p => h.1 p n) (fun p => h.2.1 p n (by omega))
    (fun p => General.bijectiveLater f h₂ _ (by omega) p n)

theorem Steps.unique {r p n : ℤ} {x : A.E r p n} {y z : A.E (r+1) p n}
    (a : Steps A r p n x y) (b : Steps A r p n x z) : y = z := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact congrArg _ (Subtype.ext (hu.trans hv.symm))

theorem Pages.liftStep (A : Pages.{w}) {r p n : ℤ} (hr : 2 ≤ r)
    (y : A.E (r+1) p n) : ∃ x, Steps A r p n x y := by
  obtain ⟨z,rfl⟩ := A.onto r p n hr y
  exact ⟨_,z,rfl,rfl⟩

def PageMap.comp {A B C : Pages.{u}} (f : PageMap A B) (k : PageMap B C) : PageMap A C where
  f r p n := (k.f r p n).comp (f.f r p n)
  comm r p n h x := (congrArg (k.f r (p-r) (n-1)) (f.comm r p n h x)).trans (k.comm r p n h _)
  step r p n h _ _ e := k.step r p n h _ _ (f.step r p n h _ _ e)

def PageMap.identity (P : Pages.{w}) : PageMap P P where
  f _ _ _ := AddMonoidHom.id _
  comm _ _ _ _ _ := rfl
  step _ _ _ _ _ _ a := a

/-- The maps at a fixed bidegree on every subsequent page are determined
by the map at that bidegree on page two. -/
theorem PageMap.eq_of_second (f g : PageMap A B) (p n : ℤ)
    (h : ∀ x, f.f 2 p n x = g.f 2 p n x) (r : ℤ) (hr : 2 ≤ r) :
    ∀ x, f.f r p n x = g.f r p n x := by
  suffices aux : ∀ k : ℕ, ∀ x, f.f (2+k) p n x = g.f (2+k) p n x by
    have a := aux (r-2).toNat
    rw [show 2 + ((r-2).toNat : ℤ) = r by omega] at a
    exact a
  intro k
  induction k with
  | zero => rw [Nat.cast_zero,add_zero]; exact h
  | succ k ih =>
    rw [Nat.cast_succ,← add_assoc]
    intro y
    have hk : (2 : ℤ) ≤ 2+k := by omega
    obtain ⟨x,hx⟩ := A.liftStep hk y
    have hy := f.step _ _ _ hk _ _ hx
    rw [ih] at hy
    exact hy.unique (g.step _ _ _ hk _ _ hx)

section
variable {D : ℕ → Pages.{w}} {L : Pages.{w}}
    (t : ∀ i j : ℕ, i ≤ j → PageMap (D i) (D j)) (a : ∀ i, PageMap (D i) L)

def PageColimit (r : ℤ) : Prop :=
  ∀ p n, Colimit (fun i => (D i).E r p n)
    (fun i j h => (t i j h).f r p n) (fun i => (a i).f r p n)

/-- A cycle lifts after advancing until its differential vanishes.
A class that dies lifts to a boundary after advancing twice. -/
theorem colimitStep (r : ℤ) (hr : 2 ≤ r) (h : PageColimit t a r) :
    PageColimit t a (r+1) := by
  intro p n
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i y
    obtain ⟨x,hx⟩ := (D i).liftStep hr y
    have hz := (t i i le_rfl).step r p n hr x y hx
    rw [(h p n).1 i x] at hz
    exact hz.unique hx
  · intro i j k u v y
    obtain ⟨x,hx⟩ := (D i).liftStep hr y
    have hz := (t j k v).step r p n hr _ _ ((t i j u).step r p n hr x y hx)
    rw [(h p n).2.1 i j k u v x] at hz
    exact hz.unique ((t i k _).step r p n hr x y hx)
  · intro i j u y
    obtain ⟨x,hx⟩ := (D i).liftStep hr y
    have hz := (a j).step r p n hr _ _ ((t i j u).step r p n hr x y hx)
    rw [(h p n).2.2.1 i j u x] at hz
    exact hz.unique ((a i).step r p n hr x y hx)
  · intro y
    obtain ⟨z,rfl⟩ := L.onto r p n hr y
    obtain ⟨i,x,hx⟩ := (h p n).2.2.2.1 z.val
    have hd : (a i).f r (p-r) (n-1) ((D i).d r p n x) = 0 := by
      rw [(a i).comm _ _ _ hr, hx]
      exact z.property
    obtain ⟨j,u,hu⟩ := (h _ _).2.2.2.2 i _ hd
    rw [(t i j u).comm _ _ _ hr] at hu
    let w : ((D j).d r p n).ker := ⟨_,hu⟩
    have hs := (a j).step r p n hr w.val _ ⟨w,rfl,rfl⟩
    have he : (a j).f r p n w.val = z.val := ((h p n).2.2.1 i j u x).trans hx
    rw [he] at hs
    exact ⟨j,_,hs.unique ⟨z,rfl,rfl⟩⟩
  · suffices aux : ∀ s m i x, (a i).f (r+1) (s-r) (m-1) x = 0 →
        ∃ j u, (t i j u).f (r+1) (s-r) (m-1) x = 0 by
      have key := aux (p+r) (n+1)
      rw [add_sub_cancel_right,add_sub_cancel_right] at key
      exact key
    intro s m i x hx
    obtain ⟨z,hz⟩ := (D i).liftStep hr x
    have hs := (a i).step r _ _ hr z x hz
    rw [hx] at hs
    obtain ⟨y,hy⟩ := (L.exact r s m hr _).mp hs
    obtain ⟨j,b,rfl⟩ := (h s m).2.2.2.1 y
    let k := max i j
    have u : i ≤ k := le_max_left _ _
    have v : j ≤ k := le_max_right _ _
    let c := (t j k v).f r s m b
    let e := (t i k u).f r (s-r) (m-1) z
    have he : (a k).f r (s-r) (m-1) ((D k).d r s m c - e) = 0 := by
      dsimp [c,e]
      rw [map_sub,(a k).comm _ _ _ hr,(h s m).2.2.1 j k v b,
        (h (s-r) (m-1)).2.2.1 i k u z,hy,sub_self]
    obtain ⟨l,w,hw⟩ := (h _ _).2.2.2.2 k _ he
    unfold e at hw
    rw [map_sub,(t k l w).comm _ _ _ hr,(h (s-r) (m-1)).2.1 i k l u w z,
      sub_eq_zero] at hw
    exact ⟨l,u.trans w, ((t i l (u.trans w)).step r _ _ hr z x hz).unique
      (((D l).exact r s m hr _).mpr ⟨_,hw⟩)⟩

theorem colimitLater (h : PageColimit t a 2) (r : ℤ) (hr : 2 ≤ r) : PageColimit t a r := by
  have aux (k : ℕ) : PageColimit t a (2+k) := by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact colimitStep t a _ (by omega) ih
  rw [show r = 2 + ((r-2).toNat : ℤ) by omega]
  exact aux _
end
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular
export LayerComparison (restrict)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable (X : Fibration.{u})

/-! ## Restriction to finite-dimensional skeleta and total homology -/

def stageInclusion (i : ℕ) : Square (restrict X i) X where
  e := ⟨Subtype.val,continuous_subtype_val⟩
  b := ⟨Subtype.val,continuous_subtype_val⟩
  w _ := rfl

def stageLink (i j : ℕ) (h : i ≤ j) : Square (restrict X i) (restrict X j) where
  e := ⟨fun x => ⟨x.val,P202.Topology.skeletonLT_mono (Nat.succ_le_succ h) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  b := ⟨fun x => ⟨x.val,P202.Topology.skeletonLT_mono (Nat.succ_le_succ h) x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  w _ := rfl

def tower : Tower X where
  stage := restrict X
  inc := stageInclusion X
  embB _ := Topology.IsEmbedding.subtypeVal
  embE _ := Topology.IsEmbedding.subtypeVal
  base _ := Subtype.range_val
  space _ := Subtype.range_val
  cells i p := by
    refine (P202.Topology.skeletal_skeletonLT (X := X.B) (i+1) p).trans ?_
    ext x
    change x.val ∈ skeletonLT X.B (min p (i+1)) ↔ x.val ∈ skeletonLT X.B p
    rcases le_total p (i+1) with h|h
    · rw [min_eq_left h]
    · rw [min_eq_right h]
      exact iff_of_true x.property (P202.Topology.skeletonLT_mono h x.property)
  link := stageLink X
  compB _ _ _ _ := rfl
  compE _ _ _ _ := rfl

def finiteStage (i : ℕ) : HSerreH.Base.{u} where
  E := (restrict X i).E
  B := (restrict X i).B
  s := (restrict X i).s
  serre := (restrict X i).serre
  dim := i
  full := by
    refine ((tower X).cells i (i+1)).trans ?_
    exact Set.eq_univ_of_forall fun x => x.property

theorem compactStage (K : Set X.B) (h : IsCompact K) :
    ∃ i : ℕ, K ⊆ skeletonLT X.B (i+1) := by
  obtain ⟨L,hL,hK⟩ := P202.Topology.compactContainedInFiniteSubcomplex K h
  unfold Subcomplex.IsFinite at hL
  obtain ⟨i,hi⟩ := (hL.image Sigma.fst).bddAbove
  refine ⟨i,hK.trans ?_⟩
  intro x hx
  obtain ⟨n,c,hc⟩ := by simpa only [Subcomplex.carrier,Set.mem_iUnion] using hx
  have hn : n ≤ i := hi ⟨⟨n,c.val⟩,c.property,rfl⟩
  simp only [skeletonLT,Set.mem_iUnion]
  exact ⟨n,Nat.lt_succ_of_le hn,c.val,hc⟩

open P202Specs.SingularChains CategoryTheory HomologicalComplex
open scoped Simplicial
variable (M : Type v) [AddCommGroup M]

abbrev inclusion (i : ℕ) : (restrict X i).E ⟶ X.E := TopCat.ofHom (stageInclusion X i).e

theorem liftChain (n : ℕ) (x : Chains M X.E n) :
    ∃ i y, (chainMap ℤ M (inclusion X i)).f n y = x := by
  classical
  let b (s : Simplex X.E n) := X.s.comp (simplexEquiv X.E n s)
  have hc : IsCompact (⋃ s ∈ x.support, Set.range (b s)) :=
    x.support.finite_toSet.isCompact_biUnion (fun s _ => isCompact_range (b s).continuous)
  obtain ⟨i,hi⟩ := compactStage X _ hc
  have hm (s : Simplex X.E n) (hs : s ∈ x.support) (z) :
      simplexEquiv X.E n s z ∈ X.s ⁻¹' skeletonLT X.B (i+1) :=
    hi (Set.mem_iUnion₂.mpr ⟨s,hs,z,rfl⟩)
  let l (s : Simplex X.E n) (hs : s ∈ x.support) :=
    (simplexEquiv (restrict X i).E n).symm
      ⟨fun z => ⟨_,hm s hs z⟩,(simplexEquiv X.E n s).continuous.subtype_mk _⟩
  let f := (TopCat.toSSet.map (inclusion X i)).app (Opposite.op ⦋n⦌)
  have he (s) (hs : s ∈ x.support) : f (l s hs) = s := by
    apply (simplexEquiv X.E n).injective
    ext z
    change (simplexEquiv (restrict X i).E n (l s hs) z).val = _
    simp [l]
  refine ⟨i, ∑ s ∈ x.support.attach, Finsupp.single (l s.val s.property) (x s.val), ?_⟩
  change Finsupp.lmapDomain M ℤ f _ = x
  rw [map_sum]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,he]
  rw [Finset.sum_attach x.support (fun s => Finsupp.single s (x s))]
  exact Finsupp.sum_single x

open HSerreH

abbrev inclC (i : ℕ) := (K M).map (inclusion X i)

theorem chainUnion (n : ℤ) :
    (∀ i, Function.Injective ((inclC X M i).f n)) ∧
    ∀ y, ∃ i x, (inclC X M i).f n x = y := by
  by_cases hn : n < 0
  · have h (Y : TopCat.{u}) : Subsingleton (((K M).obj Y).X n) :=
      ModuleCat.subsingleton_of_isZero ((complex ℤ M Y).isZero_extend_X (degreeEmbedding 0)
        n (by intro i; change (0 : ℤ) + i ≠ n; omega))
    exact ⟨fun i _ _ _ => (h (restrict X i).E).elim _ _,
      fun _ => ⟨0,0,(h X.E).elim _ _⟩⟩
  obtain ⟨k,rfl⟩ : ∃ k : ℕ, n = (k : ℤ) := ⟨n.toNat,by omega⟩
  let e (Y : TopCat.{u}) := (ordinaryNonnegativeIso ℤ M Y k).toLinearEquiv
  have he (i) (x) : e X.E ((inclC X M i).f k x) =
      (chainMap ℤ M (inclusion X i)).f k (e (restrict X i).E x) := by
    have H := extendMap_f (chainMap ℤ M (inclusion X i)) (degreeEmbedding 0)
      (i := k) (i' := (k : ℤ)) (by change (0 : ℤ) + k = k; omega)
    change (inclC X M i).f k = (ordinaryNonnegativeIso ℤ M (restrict X i).E k).hom ≫
      (chainMap ℤ M (inclusion X i)).f k ≫ (ordinaryNonnegativeIso ℤ M X.E k).inv at H
    rw [H]
    exact (e X.E).apply_symm_apply _
  constructor
  · intro i x y h
    have hi : Function.Injective ((TopCat.toSSet.map (inclusion X i)).app (Opposite.op ⦋k⦌)) := by
      intro a b hab
      apply (simplexEquiv _ k).injective
      ext z
      apply Subtype.ext
      exact congrArg (fun s => simplexEquiv X.E k s z) hab
    apply (e (restrict X i).E).injective
    apply Finsupp.mapDomain_injective hi
    exact (he i x).symm.trans ((congrArg (e X.E) h).trans (he i y))
  · intro y
    obtain ⟨i,x,hx⟩ := liftChain X M k (e X.E y)
    refine ⟨i,(e (restrict X i).E).symm x,(e X.E).injective ?_⟩
    rw [he,LinearEquiv.apply_symm_apply,hx]

section
variable {ι : Type} {c : ComplexShape ι} {D : ℕ → HomologicalComplex (ModuleCat.{w} ℤ) c} {L : HomologicalComplex (ModuleCat.{w} ℤ) c}
  (t : ∀ i j : ℕ, i ≤ j → (D i ⟶ D j)) (a : ∀ i, D i ⟶ L)

/-- For an increasing sequence of subcomplexes covering each chain group,
cycles lift by injectivity in the next degree. A bounding chain and its
boundary can be compared in a common stage. -/
theorem homologyUnion
    (comp : ∀ i j h, t i j h ≫ a j = a i)
    (union : ∀ n, (∀ i, Function.Injective ((a i).f n)) ∧ ∀ y, ∃ i x, (a i).f n x = y)
    (n : ι) :
    Colimit (fun i => (D i).homology n)
      (fun i j h => (homologyMap (t i j h) n).hom.toAddMonoidHom)
      (fun i => (homologyMap (a i) n).hom.toAddMonoidHom) := by
  have mono (i) : Mono (a i) := by
    have hm : ∀ m, Mono ((a i).f m) := fun m => (ModuleCat.mono_iff_injective _).mpr ((union m).1 i)
    exact mono_of_mono_f (a i) hm
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x
    change homologyMap (t i i le_rfl) n x = x
    rw [show t i i le_rfl = 𝟙 _ by rw [← cancel_mono (a i),comp,Category.id_comp],
      homologyMap_id]
    rfl
  · intro i j k h l x
    change homologyMap (t j k l) n (homologyMap (t i j h) n x) = homologyMap (t i k (h.trans l)) n x
    rw [← ModuleCat.comp_apply, ← homologyMap_comp,
      show t i j h ≫ t j k l = t i k (h.trans l) by
        rw [← cancel_mono (a k),Category.assoc,comp,comp,comp]]
  · intro i j h x
    change homologyMap (a j) n (homologyMap (t i j h) n x) = homologyMap (a i) n x
    rw [← ModuleCat.comp_apply, ← homologyMap_comp,comp]
  · intro y
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ n)).mp inferInstance y
    obtain ⟨i,x,hx⟩ := (union n).2 (L.iCycles n z)
    let C := ShortComplex.mk ((D i).iCycles n) ((D i).d n (c.next n)) ((D i).iCycles_d _ _)
    have hex : C.Exact := C.exact_of_f_is_kernel ((D i).cyclesIsKernel n (c.next n) rfl)
    have hdx : (D i).d n (c.next n) x = 0 := by
      apply (union (c.next n)).1 i
      rw [map_zero, ← ModuleCat.comp_apply, ← (a i).comm, ModuleCat.comp_apply, hx,
        ← ModuleCat.comp_apply,L.iCycles_d]
      rfl
    obtain ⟨u,hu⟩ := C.moduleCat_exact_iff.mp hex x hdx
    change (D i).iCycles n u = x at hu
    refine ⟨i,(D i).homologyπ n u,?_⟩
    change homologyMap (a i) n _ = _
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply]
    apply congrArg (L.homologyπ n)
    apply (ModuleCat.mono_iff_injective (L.iCycles n)).mp inferInstance
    rw [← ModuleCat.comp_apply, cyclesMap_i,ModuleCat.comp_apply,hu,hx]
  · intro i x hx
    obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((D i).homologyπ n)).mp inferInstance x
    change homologyMap (a i) n ((D i).homologyπ n z) = 0 at hx
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply] at hx
    let C := ShortComplex.mk (L.toCycles (c.prev n) n) (L.homologyπ n) (L.toCycles_comp_homologyπ _ _)
    have hex : C.Exact := C.exact_of_g_is_cokernel (L.homologyIsCokernel (c.prev n) n rfl)
    obtain ⟨b,hb⟩ := C.moduleCat_exact_iff.mp hex _ hx
    change L.toCycles (c.prev n) n b = cyclesMap (a i) n z at hb
    obtain ⟨j,w,rfl⟩ := (union (c.prev n)).2 b
    let k := max i j
    have u : i ≤ k := le_max_left _ _
    have v : j ≤ k := le_max_right _ _
    have eq : cyclesMap (t i k u) n z =
        (D k).toCycles (c.prev n) n ((t j k v).f (c.prev n) w) := by
      apply (ModuleCat.mono_iff_injective ((D k).iCycles n)).mp inferInstance
      apply (union n).1 k
      have H := congrArg (L.iCycles n) hb
      rw [← ModuleCat.comp_apply, toCycles_i, ← ModuleCat.comp_apply (cyclesMap _ _),
        cyclesMap_i,ModuleCat.comp_apply] at H
      rw [← ModuleCat.comp_apply (cyclesMap (t i k u) n), cyclesMap_i, ModuleCat.comp_apply,
        ← ModuleCat.comp_apply, ← comp_f,comp, ← ModuleCat.comp_apply ((D k).toCycles _ _),
        toCycles_i, ← ModuleCat.comp_apply ((D k).d _ _), ← (a k).comm,ModuleCat.comp_apply,
        ← ModuleCat.comp_apply ((t j k v).f (c.prev n)), ← comp_f,comp]
      exact H.symm
    refine ⟨k,u,?_⟩
    change homologyMap (t i k u) n ((D i).homologyπ n z) = 0
    rw [← ModuleCat.comp_apply,homologyπ_naturality,ModuleCat.comp_apply,eq,
      ← ModuleCat.comp_apply ((D k).toCycles _ _), toCycles_comp_homologyπ]
    rfl
end

theorem totalColimit (n : ℤ) :
    Colimit (fun i => total M (restrict X i) n)
      (fun i j h => push M _ _ (stageLink X i j h) n)
      (fun i => push M _ _ (stageInclusion X i) n) := by
  apply homologyUnion (D := fun i => (K M).obj (restrict X i).E)
    (fun i j h => (K M).map (TopCat.ofHom (stageLink X i j h).e)) (inclC X M)
    _ (chainUnion X M)
  intro i j h
  unfold inclC
  rw [← Functor.map_comp]
  rfl
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open JointTopology.HPages

/-! ## Passing from bounded filtered complexes to pages with cycle maps -/

namespace FinitePages
variable (C : FilteredChain.{w}) (step : FilteredChain.pageStep.{w})
abbrev out (r p n : ℤ) := C.differential r p n (p-r) (n-1) rfl rfl

def proj (r p n : ℤ) : (out C r p n).ker →+ C.E (r+1) p n :=
  if h : 1 ≤ r then
    (step C r p n h).choose.symm.toAddMonoidHom.comp (QuotientAddGroup.mk' _)
  else 0

theorem proj_apply (r p n : ℤ) (h : 1 ≤ r) (x : (out C r p n).ker) :
    (step C r p n h).choose (proj C step r p n x) = QuotientAddGroup.mk x := by
  unfold proj
  rw [dite_eq_left h]
  exact AddEquiv.apply_symm_apply _ _

theorem proj_surjective (r p n : ℤ) (h : 2 ≤ r) :
    Function.Surjective (proj C step r p n) := by
  intro y
  have hr : 1 ≤ r := by omega
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective ((step C r p n hr).choose y)
  exact ⟨x,(step C r p n hr).choose.injective ((proj_apply C step _ _ _ hr x).trans hx)⟩

theorem proj_exact (laws : FilteredChain.differentialLaws.{w}) (r s m : ℤ) (h : 2 ≤ r)
    (p n : ℤ) (hs : s = p+r) (hm : m = n+1) (x : C.E r p n) :
    (∃ z : (out C r p n).ker, z.val = x ∧ proj C step r p n z = 0) ↔
    ∃ y, C.differential r s m p n (by omega) (by omega) y = x := by
  subst s m
  have hr : 1 ≤ r := by omega
  have aux (z : (out C r p n).ker) : proj C step r p n z = 0 ↔
      ∃ y, C.differential r (p+r) (n+1) p n (by omega) (by omega) y = z.val := by
    rw [← (step C r p n hr).choose.injective.eq_iff,proj_apply,map_zero]
    exact QuotientAddGroup.eq_zero_iff _
  constructor
  · rintro ⟨z,rfl,hz⟩
    exact (aux z).mp hz
  · rintro ⟨y,rfl⟩
    exact ⟨⟨_,(laws C r (p+r) (n+1) p n (by omega) (by omega)).2 y⟩,rfl,
      (aux _).mpr ⟨y,rfl⟩⟩

def pages (laws : FilteredChain.differentialLaws.{w})
    (quad : ∀ r p n, 1 ≤ r → p < 0 ∨ n < p → Subsingleton (C.E r p n)) :
    Pages.{w} where
  E r p n := ModuleCat.of ℤ (C.E r p n)
  d := out C
  next := proj C step
  onto := proj_surjective C step
  exact r s m h := proj_exact C step laws r s m h (s-r) (m-1) (by omega) (by omega)
  quadrant r p n h := quad r p n (by omega)

theorem rep (r p n : ℤ) (hr : 2 ≤ r) (x : C.Z (r+1) p n) :
    ∃ z : (out C r p n).ker, z.val = QuotientAddGroup.mk (C.forgetStep r p n x) ∧
      proj C step r p n z = QuotientAddGroup.mk x := by
  have h : 1 ≤ r := by omega
  obtain ⟨z,hz,he⟩ := (step C r p n h).choose_spec x
  exact ⟨z,hz,(step C r p n h).choose.injective ((proj_apply C step _ _ _ h z).trans he)⟩

variable (D : FilteredChain.{w}) (laws : FilteredChain.differentialLaws.{w})
  (g : C.FilteredMap D) (f : ∀ r p n, C.E r p n →+ D.E r p n)
  (hf : ∀ r p n (x : C.Z r p n), f r p n (QuotientAddGroup.mk x) =
    QuotientAddGroup.mk (g.onZ r p n x))
  (hd : ∀ r p n s m hs hm y, f r s m (C.differential r p n s m hs hm y) =
    D.differential r p n s m hs hm (f r p n y))

include hf hd laws in
theorem map_step (r p n : ℤ) (hr : 2 ≤ r) (z : (out C r p n).ker) :
    ∃ w : (out D r p n).ker, w.val = f r p n z.val ∧
      proj D step r p n w = f (r+1) p n (proj C step r p n z) := by
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (proj C step r p n z)
  obtain ⟨u,hu,hu'⟩ := rep C step r p n hr x
  obtain ⟨v,hv,hv'⟩ := rep D step r p n hr (g.onZ _ _ _ x)
  obtain ⟨b,hb⟩ := (proj_exact C step laws r (p+r) (n+1) hr p n rfl rfl
    (z.val-u.val)).mp ⟨z-u,rfl,by rw [map_sub,hu',hx,sub_self]⟩
  obtain ⟨w,hw,hw'⟩ := (proj_exact D step laws r (p+r) (n+1) hr p n rfl rfl
    (f r p n (z.val-u.val))).mpr ⟨f r _ _ b, by rw [← hd,hb]⟩
  refine ⟨w+v,?_,?_⟩
  · change w.val + v.val = _
    rw [hw,map_sub,hu,hf,hv]
    exact sub_add_cancel _ _
  · rw [map_add,hw',zero_add,hv',← hx,hf]

def pageMap (qc : ∀ r p n, 1 ≤ r → p < 0 ∨ n < p → Subsingleton (C.E r p n))
    (qd : ∀ r p n, 1 ≤ r → p < 0 ∨ n < p → Subsingleton (D.E r p n))
    (a : ∀ r p n (x : C.Z r p n), f r p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (g.onZ r p n x))
    (b : ∀ r p n s m hs hm y, f r s m (C.differential r p n s m hs hm y) =
      D.differential r p n s m hs hm (f r p n y)) :
    PageMap (pages C step laws qc) (pages D step laws qd) where
  f := f
  comm r p n _ := b r p n _ _ rfl rfl
  step := by
    rintro r p n hr _ _ ⟨z,rfl,rfl⟩
    exact map_step C step D laws g f a b r p n hr z

end FinitePages

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Once the coherent page-two cocone and the identification of the induced
filtration are constructed, all the colimit assertions follow. -/
theorem exhaustionOfSecond {M : Type v} [AddCommGroup M] {r : Rules.{u,v}}
    (D : ∀ X : Fibration.{u}, Sequence M X r)
    (f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages)
    (X : Fibration.{u})
    (second : PageColimit (L := (D X).pages) (D := fun i => (D (restrict X i)).pages)
      (fun i j h => f (stageLink X i j h)) (fun i => f (stageInclusion X i)) 2)
    (stage : ∀ (p : ℕ) n, (D X).abut.F p n = (push M _ _ (stageInclusion X p) n).range)
    (fil : ∀ p n y, y ∈ (D X).abut.F p n ↔
      ∃ i x, x ∈ (D (restrict X i)).abut.F p n ∧ push M _ _ (stageInclusion X i) n x = y) :
    Exhaustion D f X :=
  ⟨tower X, fun _ => replacement _, fun _ _ _ => replacement _, totalColimit X M,
    fun a p n h => colimitLater _ _ second a h p n, stage, fil⟩

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-! ## Colimits of pages and filtered abutments -/

namespace Colimit
variable {D : ℕ → Type w} [∀ i, AddCommGroup (D i)] {L V : Type w}
  [AddCommGroup L] [AddCommGroup V]
  {t : ∀ i j : ℕ, i ≤ j → D i →+ D j} {a : ∀ i, D i →+ L}
  (c : Colimit D t a)

include c in
theorem same {i j} {x : D i} {y : D j} (h : a i x = a j y) :
    ∃ k u v, t i k u x = t j k v y := by
  let k := max i j
  have u : i ≤ k := le_max_left _ _
  have v : j ≤ k := le_max_right _ _
  have hz : a k (t i k u x - t j k v y) = 0 := by
    rw [map_sub,c.2.2.1,c.2.2.1,h,sub_self]
  obtain ⟨l,w,hw⟩ := c.2.2.2.2 k _ hz
  rw [map_sub,c.2.1,c.2.1,sub_eq_zero] at hw
  exact ⟨l,_,_,hw⟩

include c in
theorem descend (b : ∀ i, D i →+ V) (hb : ∀ i j h x, b j (t i j h x) = b i x) :
    ∃ f : L →+ V, ∀ i x, f (a i x) = b i x := by
  choose idx rep hr using c.2.2.2.1
  let F (x : L) := b (idx x) (rep x)
  have he (i) (x : D i) : F (a i x) = b i x := by
    obtain ⟨k,u,v,h⟩ := c.same (i := idx (a i x)) (j := i) (hr (a i x))
    exact (hb _ k u _).symm.trans ((congrArg (b k) h).trans (hb _ k v _))
  refine ⟨⟨⟨F,?_⟩,?_⟩,he⟩
  · exact (congrArg F (map_zero (a 0)).symm).trans ((he 0 0).trans (map_zero _))
  · intro x y
    change F (x+y) = F x + F y
    obtain ⟨i,x,rfl⟩ := c.2.2.2.1 x
    obtain ⟨j,y,rfl⟩ := c.2.2.2.1 y
    rw [← c.2.2.1 i (max i j) (le_max_left _ _) x,
        ← c.2.2.1 j (max i j) (le_max_right _ _) y,← map_add,he,he,he,map_add]

include c in
theorem ext {f g : L →+ V} (h : ∀ i x, f (a i x) = g (a i x)) : f = g := by
  ext x
  obtain ⟨i,y,rfl⟩ := c.2.2.2.1 x
  exact h i y

include c in
theorem equiv {b : ∀ i, D i →+ V} (d : Colimit D t b) :
    ∃ e : L ≃+ V, ∀ i x, e (a i x) = b i x := by
  obtain ⟨f,hf⟩ := c.descend b d.2.2.1
  refine ⟨AddEquiv.ofBijective f ⟨?_,?_⟩,hf⟩
  · apply (injective_iff_map_eq_zero f).2
    intro x hx
    obtain ⟨i,y,rfl⟩ := c.2.2.2.1 x
    rw [hf] at hx
    obtain ⟨j,u,hu⟩ := d.2.2.2.2 i y hx
    rw [← c.2.2.1 i j u,hu,map_zero]
  · intro x
    obtain ⟨i,y,rfl⟩ := d.2.2.2.1 x
    exact ⟨_,hf i y⟩

/- A compatible family of subgroups with union equal to the target subgroup. -/
include c in
theorem subgroups (S : ∀ i, AddSubgroup (D i)) (U : AddSubgroup L)
    (ht : ∀ i j h x, x ∈ S i → t i j h x ∈ S j)
    (ha : ∀ i x, x ∈ S i → a i x ∈ U)
    (hu : ∀ y ∈ U, ∃ i x, x ∈ S i ∧ a i x = y) :
    Colimit (fun i => S i)
      (fun i j h => ((t i j h).comp (S i).subtype).codRestrict (S j)
        (fun x => ht i j h _ x.property))
      (fun i => ((a i).comp (S i).subtype).codRestrict U (fun x => ha i _ x.property)) := by
  refine ⟨fun i x => Subtype.ext (c.1 i x.val),
    fun i j k h l x => Subtype.ext (c.2.1 i j k h l x.val),
    fun i j h x => Subtype.ext (c.2.2.1 i j h x.val),?_,?_⟩
  · intro y
    obtain ⟨i,x,hx,he⟩ := hu y.val y.property
    exact ⟨i,⟨x,hx⟩,Subtype.ext he⟩
  · intro i x hx
    obtain ⟨j,h,he⟩ := c.2.2.2.2 i x.val (congrArg Subtype.val hx)
    exact ⟨j,h,Subtype.ext he⟩

end Colimit

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Coherence on page two propagates across all the cycle quotients. -/
structure PageTower where
  D : ℕ → Pages.{w}
  t : ∀ i j : ℕ, i ≤ j → PageMap (D i) (D j)
  unit : ∀ i p n x, (t i i le_rfl).f 2 p n x = x
  comp : ∀ i j k u v p n x,
    (t j k v).f 2 p n ((t i j u).f 2 p n x) = (t i k (u.trans v)).f 2 p n x

namespace PageTower
variable (B : PageTower.{w})

abbrev atIndex (r p n : ℤ) (i : ℕ) := (B.D i).E r p n
abbrev link (r p n : ℤ) (i j : ℕ) (u : i ≤ j) := (B.t i j u).f r p n

theorem coherent (r p n : ℤ) (h : 2 ≤ r) :
    DirectedSystem (fun i => ↥(B.atIndex r p n i)) (fun i j u => B.link r p n i j u) :=
  ⟨fun {i} => PageMap.eq_of_second (B.t i i le_rfl) (PageMap.identity (B.D i))
      p n (B.unit i p n) r h,
    fun {k j i} u v => PageMap.eq_of_second ((B.t i j u).comp (B.t j k v))
      (B.t i k (u.trans v)) p n (B.comp i j k u v p n) r h⟩

open AddCommGroup

def E (r p n : ℤ) : ModuleCat.{w} ℤ :=
  ModuleCat.of ℤ (AddCommGroup.DirectLimit (fun i => ↥(B.atIndex r p n i)) (B.link r p n))

def inc (r p n : ℤ) (i : ℕ) : B.atIndex r p n i →+ B.E r p n :=
  AddCommGroup.DirectLimit.of _ (B.link r p n) i

theorem colim (r p n : ℤ) (hr : 2 ≤ r) :
    Colimit (fun i => B.atIndex r p n i) (B.link r p n) (B.inc r p n) := by
  have H := B.coherent r p n hr
  refine ⟨fun _ x => H.map_self x,fun _ _ _ u v x => H.map_map u v x,
    fun _ _ u x => AddCommGroup.DirectLimit.of_f (f := B.link r p n) u x,?_,?_⟩
  · intro y
    exact AddCommGroup.DirectLimit.induction_on (G := fun i => ↥(B.atIndex r p n i))
      (f := B.link r p n) (C := fun z => ∃ i x, B.inc r p n i x = z)
      y fun i x => ⟨i,x,rfl⟩
  · exact AddCommGroup.DirectLimit.of.zero_exact (f := B.link r p n)

theorem differential (r p n : ℤ) (hr : 2 ≤ r) :
    ∃ d : B.E r p n →+ B.E r (p-r) (n-1),
    ∀ i x, d (B.inc r p n i x) = B.inc r (p-r) (n-1) i ((B.D i).d r p n x) := by
  apply (B.colim r p n hr).descend (fun i =>
    (B.inc r (p-r) (n-1) i).comp ((B.D i).d r p n))
  intro i j u x
  simp only [AddMonoidHom.comp_apply, link]
  rw [← (B.t i j u).comm r p n hr]
  exact (B.colim r _ _ hr).2.2.1 i j u _

def d (r p n : ℤ) : B.E r p n →+ B.E r (p-r) (n-1) :=
  if hr : 2 ≤ r then (B.differential r p n hr).choose else 0

theorem d_inc (r p n : ℤ) (hr : 2 ≤ r) (i) (x) :
    B.d r p n (B.inc r p n i x) = B.inc r (p-r) (n-1) i ((B.D i).d r p n x) := by
  unfold d
  rw [dite_eq_left hr]
  exact (B.differential r p n hr).choose_spec i x

theorem inc_cycle (r p n : ℤ) (hr : 2 ≤ r) (i) (x) (hx : x ∈ ((B.D i).d r p n).ker) :
    B.inc r p n i x ∈ (B.d r p n).ker := by
  rw [AddMonoidHom.mem_ker,B.d_inc _ _ _ hr, AddMonoidHom.mem_ker.mp hx,map_zero]

theorem lift_cycle (r p n : ℤ) (hr : 2 ≤ r) (y) (hy : y ∈ (B.d r p n).ker) :
    ∃ i x, x ∈ ((B.D i).d r p n).ker ∧ B.inc r p n i x = y := by
  obtain ⟨i,x,rfl⟩ := (B.colim r p n hr).2.2.2.1 y
  rw [AddMonoidHom.mem_ker,B.d_inc _ _ _ hr] at hy
  obtain ⟨j,u,h⟩ := (B.colim r _ _ hr).2.2.2.2 i _ hy
  exact ⟨j,B.link r p n i j u x, ((B.t i j u).comm _ _ _ hr x).symm.trans h,
    (B.colim r p n hr).2.2.1 i j u x⟩

theorem link_cycle (r p n : ℤ) (hr : 2 ≤ r) (i j u x)
    (hx : x ∈ ((B.D i).d r p n).ker) :
    B.link r p n i j u x ∈ ((B.D j).d r p n).ker := by
  rw [AddMonoidHom.mem_ker,link, ← (B.t i j u).comm r p n hr,AddMonoidHom.mem_ker.mp hx,map_zero]

theorem advance (r p n : ℤ) (hr : 2 ≤ r) :
    ∃ f : (B.d r p n).ker →+ B.E (r+1) p n,
    ∀ i (x : ((B.D i).d r p n).ker),
      f ⟨B.inc r p n i x.val,B.inc_cycle _ _ _ hr i _ x.property⟩ =
        B.inc (r+1) p n i ((B.D i).next r p n x) := by
  have c := (B.colim r p n hr).subgroups _ _ (B.link_cycle r p n hr)
    (B.inc_cycle r p n hr) (B.lift_cycle r p n hr)
  apply c.descend (fun i => (B.inc (r+1) p n i).comp ((B.D i).next r p n))
  intro i j u x
  obtain ⟨z,hz,he⟩ := (B.t i j u).step r p n hr _ _ ⟨x,rfl,rfl⟩
  change B.inc (r+1) p n j ((B.D j).next r p n _) = B.inc (r+1) p n i ((B.D i).next r p n x)
  rw [← (B.colim (r+1) p n (by omega)).2.2.1 i j u ((B.D i).next r p n x)]
  exact congrArg (B.inc (r+1) p n j) ((congrArg ((B.D j).next r p n) (Subtype.ext hz.symm)).trans he)

end PageTower

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace PageTower
variable (B : PageTower.{w})

def next (r p n : ℤ) : (B.d r p n).ker →+ B.E (r+1) p n :=
  if hr : 2 ≤ r then (B.advance r p n hr).choose else 0

def cycle (r p n : ℤ) (hr : 2 ≤ r) (i) (x : ((B.D i).d r p n).ker) :
    (B.d r p n).ker := ⟨B.inc r p n i x.val, B.inc_cycle _ _ _ hr i _ x.property⟩

theorem next_cycle (r p n : ℤ) (hr : 2 ≤ r) (i) (x : ((B.D i).d r p n).ker) :
    B.next r p n (B.cycle r p n hr i x) = B.inc (r+1) p n i ((B.D i).next r p n x) := by
  unfold next
  rw [dite_eq_left hr]
  exact (B.advance r p n hr).choose_spec i x

theorem onto (r p n : ℤ) (hr : 2 ≤ r) : Function.Surjective (B.next r p n) := by
  intro y
  obtain ⟨i,x,rfl⟩ := (B.colim (r+1) p n (by omega)).2.2.2.1 y
  obtain ⟨z,rfl⟩ := (B.D i).onto r p n hr x
  exact ⟨_,B.next_cycle _ _ _ hr i z⟩

theorem exactness (r s m : ℤ) (hr : 2 ≤ r) (x : B.E r (s-r) (m-1)) :
    (∃ z : (B.d r (s-r) (m-1)).ker, z.val = x ∧ B.next r (s-r) (m-1) z = 0) ↔
    ∃ y, B.d r s m y = x := by
  constructor
  · rintro ⟨z,rfl,hz⟩
    obtain ⟨i,y,hy,he⟩ := B.lift_cycle _ _ _ hr z.val z.property
    let a : ((B.D i).d r (s-r) (m-1)).ker := ⟨y,hy⟩
    have hza : B.cycle _ _ _ hr i a = z := Subtype.ext he
    rw [← hza,B.next_cycle] at hz
    obtain ⟨j,u,h⟩ := (B.colim (r+1) _ _ (by omega)).2.2.2.2 i _ hz
    have hs := (B.t i j u).step r (s-r) (m-1) hr _ _ ⟨a,rfl,rfl⟩
    unfold link at h
    rw [h] at hs
    obtain ⟨b,hb⟩ := ((B.D j).exact r s m hr _).mp hs
    refine ⟨B.inc r s m j b,?_⟩
    rw [B.d_inc _ _ _ hr,hb]
    exact ((B.colim _ _ _ hr).2.2.1 i j u a.val).trans he
  · rintro ⟨y,rfl⟩
    obtain ⟨i,b,rfl⟩ := (B.colim r s m hr).2.2.2.1 y
    obtain ⟨z,hz,hz'⟩ := ((B.D i).exact r s m hr _).mpr ⟨b,rfl⟩
    exact ⟨B.cycle _ _ _ hr i z, (congrArg (B.inc _ _ _ i) hz).trans
      (B.d_inc r s m hr i b).symm, by rw [B.next_cycle,hz',map_zero]⟩

def limit : Pages.{w} where
  E := B.E
  d := B.d
  next := B.next
  onto := B.onto
  exact := B.exactness
  quadrant := by
    intro r p n hr bad
    have hz (x : B.E r p n) : x = 0 := by
      obtain ⟨i,y,rfl⟩ := (B.colim r p n hr).2.2.2.1 x
      exact (congrArg (B.inc r p n i) (((B.D i).quadrant r p n hr bad).elim y 0)).trans
        (map_zero _)
    exact ⟨fun x y => (hz x).trans (hz y).symm⟩

def inclusion (i : ℕ) : PageMap (B.D i) B.limit where
  f r p n := B.inc r p n i
  comm r p n hr x := (B.d_inc r p n hr i x).symm
  step := by
    rintro r p n hr _ _ ⟨z,rfl,rfl⟩
    exact ⟨B.cycle _ _ _ hr i z,rfl,B.next_cycle _ _ _ hr i z⟩

theorem limit_colimit (r : ℤ) (hr : 2 ≤ r) : PageColimit B.t B.inclusion r :=
  fun p n => B.colim r p n hr

/- Compatibility on the second page suffices to induce a morphism from the limit. -/
variable {B} {V : Pages.{w}} (f : ∀ i, PageMap (B.D i) V)
def Compatible : Prop :=
  ∀ i j u p n x, (f j).f 2 p n (B.link 2 p n i j u x) = (f i).f 2 p n x

theorem compatible_all (h : Compatible (B := B) f) (r p n : ℤ) (hr : 2 ≤ r) :
    ∀ i j u x, (f j).f r p n (B.link r p n i j u x) = (f i).f r p n x :=
  fun i j u => PageMap.eq_of_second ((B.t i j u).comp (f j)) (f i)
    p n (h i j u p n) r hr

variable (h : Compatible (B := B) f)
include h in
theorem descHom (r p n : ℤ) (hr : 2 ≤ r) :
    ∃ g : B.E r p n →+ V.E r p n, ∀ i x, g (B.inc r p n i x) = (f i).f r p n x :=
  (B.colim r p n hr).descend _ (compatible_all f h r p n hr)

def descF (r p n : ℤ) : B.E r p n →+ V.E r p n :=
  if hr : 2 ≤ r then (descHom f h r p n hr).choose else 0

theorem descF_inc (r p n : ℤ) (hr : 2 ≤ r) (i x) :
    descF f h r p n (B.inc r p n i x) = (f i).f r p n x := by
  unfold descF
  rw [dite_eq_left hr]
  exact (descHom f h _ _ _ hr).choose_spec i x

def desc : PageMap B.limit V where
  f := descF f h
  comm := by
    intro r p n hr x
    obtain ⟨i,y,rfl⟩ := (B.colim r p n hr).2.2.2.1 x
    change descF f h _ _ _ (B.d r p n _) = V.d r p n (descF f h r p n (B.inc r p n i y))
    rw [B.d_inc _ _ _ hr,descF_inc _ _ _ _ _ hr,descF_inc _ _ _ _ _ hr]
    exact (f i).comm r p n hr y
  step := by
    rintro r p n hr _ _ ⟨z,rfl,rfl⟩
    obtain ⟨i,x,hx,he⟩ := B.lift_cycle _ _ _ hr z.val z.property
    let a : ((B.D i).d r p n).ker := ⟨x,hx⟩
    change Steps V r p n (descF f h r p n z.val) (descF f h _ _ _ (B.next r p n z))
    have hza : B.cycle _ _ _ hr i a = z := Subtype.ext he
    rw [← hza,B.next_cycle,descF_inc _ _ _ _ _ (by omega)]
    exact (by
      change Steps V r p n (descF f h r p n (B.inc r p n i x)) _
      rw [descF_inc _ _ _ _ _ hr]
      exact (f i).step r p n hr _ _ ⟨a,rfl,rfl⟩)
end PageTower

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

structure FilteredSquare {A B : Pages.{w}} {T V : ℤ → ModuleCat.{w} ℤ}
    (a : Abutment A T) (b : Abutment B V) (f : PageMap A B)
    (e : ∀ n, T n →+ V n) : Prop where
  preserves : ∀ p n x, x ∈ a.F p n → e n x ∈ b.F p n
  graded : ∀ p n, 0 ≤ n → ∀ (x : a.F p n) (y : b.F p n), y.val = e n x.val →
    f.f (n+2) p n (a.gr p n x) = b.gr p n y

structure AbutmentTower (B : PageTower.{w}) (V : ℤ → ModuleCat.{w} ℤ) where
  T : ℕ → ℤ → ModuleCat.{w} ℤ
  a : ∀ i, Abutment (B.D i) (T i)
  link : ∀ i j : ℕ, i ≤ j → ∀ n, T i n →+ T j n
  inc : ∀ i n, T i n →+ V n
  colim : ∀ n, Colimit (fun i => T i n) (fun i j u => link i j u n) (fun i => inc i n)
  square : ∀ i j u, FilteredSquare (a i) (a j) (B.t i j u) (link i j u)

namespace AbutmentTower
variable {B : PageTower.{w}} {V : ℤ → ModuleCat.{w} ℤ} (A : AbutmentTower B V)

def F (p n : ℤ) : AddSubgroup (V n) where
  carrier := {y | ∃ i x, x ∈ (A.a i).F p n ∧ A.inc i n x = y}
  zero_mem' := ⟨0,0,AddSubgroup.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨i,x,hx,rfl⟩ ⟨j,y,hy,rfl⟩
    let k := max i j
    have u : i ≤ k := le_max_left _ _
    have v : j ≤ k := le_max_right _ _
    refine ⟨k,_,AddSubgroup.add_mem _ ((A.square i k u).preserves p n x hx)
      ((A.square j k v).preserves p n y hy),?_⟩
    rw [map_add,(A.colim n).2.2.1,(A.colim n).2.2.1]
  neg_mem' := by
    rintro _ ⟨i,x,hx,rfl⟩
    exact ⟨i,-x,AddSubgroup.neg_mem _ hx,map_neg _ _⟩

theorem mono (p q n : ℤ) (h : p ≤ q) : A.F p n ≤ A.F q n := by
  rintro _ ⟨i,x,hx,rfl⟩
  exact ⟨i,x,(A.a i).mono p q n h hx,rfl⟩

theorem below (p n : ℤ) (hp : p < 0) : A.F p n = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨i,x,hx,rfl⟩
  rw [(A.a i).below p n hp, AddSubgroup.mem_bot] at hx
  rw [hx,map_zero]
  exact AddSubgroup.zero_mem _

theorem full (p n : ℤ) (hn : 0 ≤ n) (hp : n ≤ p) : A.F p n = ⊤ := by
  apply eq_top_iff.mpr
  intro y _
  obtain ⟨i,x,rfl⟩ := (A.colim n).2.2.2.1 y
  exact ⟨i,x,by rw [(A.a i).full p n hn hp]; trivial,rfl⟩

def onF (p n : ℤ) (i) : (A.a i).F p n →+ A.F p n :=
  ((A.inc i n).comp ((A.a i).F p n).subtype).codRestrict (A.F p n)
    (fun x => ⟨i,x.val,x.property,rfl⟩)

theorem gradedMap (p n : ℤ) (hn : 0 ≤ n) :
    ∃ g : A.F p n →+ B.E (n+2) p n, ∀ i x,
    g (A.onF p n i x) = B.inc (n+2) p n i ((A.a i).gr p n x) := by
  have H := (A.colim n).subgroups (fun i => (A.a i).F p n) (A.F p n)
    (fun i j u => (A.square i j u).preserves p n)
    (fun i x hx => ⟨i,x,hx,rfl⟩) (fun _ h => h)
  apply H.descend (fun i => (B.inc (n+2) p n i).comp ((A.a i).gr p n))
  intro i j u x
  simp only [AddMonoidHom.comp_apply]
  rw [← (A.square i j u).graded p n hn x _ rfl]
  exact (B.colim _ _ _ (by omega)).2.2.1 i j u _

def gr (p n : ℤ) : A.F p n →+ B.E (n+2) p n :=
  if hn : 0 ≤ n then (A.gradedMap p n hn).choose else 0

theorem gr_onF (p n : ℤ) (hn : 0 ≤ n) (i x) :
    A.gr p n (A.onF p n i x) = B.inc (n+2) p n i ((A.a i).gr p n x) := by
  unfold gr
  rw [dite_eq_left hn]
  exact (A.gradedMap p n hn).choose_spec i x

theorem onto (p n : ℤ) (hn : 0 ≤ n) : Function.Surjective (A.gr p n) := by
  intro y
  obtain ⟨i,x,rfl⟩ := (B.colim (n+2) p n (by omega)).2.2.2.1 y
  obtain ⟨w,rfl⟩ := (A.a i).onto p n hn x
  exact ⟨_,A.gr_onF _ _ hn i w⟩

theorem ker (p n : ℤ) (hn : 0 ≤ n) (x : A.F p n) :
    A.gr p n x = 0 ↔ x.val ∈ A.F (p-1) n := by
  constructor
  · intro hx
    obtain ⟨i,y,hy,he⟩ := x.property
    let z : (A.a i).F p n := ⟨y,hy⟩
    have he' : A.onF p n i z = x := Subtype.ext he
    rw [← he',A.gr_onF _ _ hn] at hx
    obtain ⟨j,u,hj⟩ := (B.colim (n+2) p n (by omega)).2.2.2.2 i _ hx
    let b : (A.a j).F p n := ⟨_,(A.square i j u).preserves p n _ hy⟩
    have hb := (A.a j).ker p n hn b
    refine ⟨j,b.val,hb.mp ?_,((A.colim n).2.2.1 i j u y).trans he⟩
    exact ((A.square i j u).graded p n hn z b rfl).symm.trans hj
  · rintro ⟨i,y,hy,he⟩
    let z : (A.a i).F p n := ⟨y,(A.a i).mono _ _ n (by omega : p-1 ≤ p) hy⟩
    have he' : A.onF p n i z = x := Subtype.ext he
    rw [← he',A.gr_onF _ _ hn, ((A.a i).ker p n hn z).mpr hy,map_zero]

def limit : Abutment B.limit V where
  F := A.F
  mono := A.mono
  below := A.below
  full := A.full
  gr := A.gr
  onto := A.onto
  ker := A.ker

theorem inc_square (i) : FilteredSquare (A.a i) A.limit (B.inclusion i) (A.inc i) where
  preserves _ _ x hx := ⟨i,x,hx,rfl⟩
  graded p n hn x y he := by
    have h : y = A.onF p n i x := Subtype.ext he
    subst y
    exact (A.gr_onF p n hn i x).symm

theorem desc_square {C : Pages.{w}} {U : ℤ → ModuleCat.{w} ℤ}
    (b : Abutment C U) (f : ∀ i, PageMap (B.D i) C) (h : PageTower.Compatible (B := B) f)
    (e : ∀ n, V n →+ U n)
    (hs : ∀ i, FilteredSquare (A.a i) b (f i) (fun n => (e n).comp (A.inc i n))) :
    FilteredSquare A.limit b (PageTower.desc f h) e where
  preserves := by
    rintro p n _ ⟨i,x,hx,rfl⟩
    exact (hs i).preserves p n x hx
  graded := by
    intro p n hn x y hy
    obtain ⟨i,z,hz,he⟩ := x.property
    let w : (A.a i).F p n := ⟨z,hz⟩
    have he' : A.onF p n i w = x := Subtype.ext he
    change PageTower.descF f h (n+2) p n (A.gr p n x) = _
    rw [← he',A.gr_onF _ _ hn,PageTower.descF_inc _ _ _ _ _ (by omega)]
    exact (hs i).graded p n hn w y (hy.trans (congrArg (e n) he.symm))

end AbutmentTower

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open JointTopology.HPages

/-! ## Transport of the finite graded identifications to the common stable page -/

theorem Pages.stableStep (P : Pages.{w}) (r p n : ℤ) (hn : 0 ≤ n) (hr : n+2 ≤ r) :
    ∃ e : P.E r p n ≃+ P.E (r+1) p n, ∀ x y, Steps P r p n x y → e x = y := by
  obtain ⟨hd,hf⟩ := P.stable r p n hn hr
  let e := AddEquiv.ofBijective (P.d r p n).ker.subtype
    ⟨Subtype.val_injective,fun x => ⟨⟨x,by rw [AddMonoidHom.mem_ker,hd]; rfl⟩,rfl⟩⟩
  refine ⟨e.symm.trans (AddEquiv.ofBijective _ hf),?_⟩
  rintro _ _ ⟨z,rfl,rfl⟩
  exact congrArg (P.next r p n) (e.symm_apply_apply z)

namespace FinitePages
variable (C : FilteredChain.{w}) (b : FilteredChain.boundedFiltrations.{w})
  (q : ∀ r p n, 1 ≤ r → p < 0 ∨ n < p → Subsingleton (C.E r p n))

abbrev model := pages C b.2.2.2.1 b.1 q

def cycleZ (r p n : ℤ) (z : C.cycles n) (hz : z.val ∈ C.F p n) : C.Z r p n :=
  ⟨z.val,hz,by
    change C.d n (n-1) rfl z.val ∈ C.F (p-r) (n-1)
    rw [AddMonoidHom.mem_ker.mp z.property]
    exact AddSubgroup.zero_mem _⟩

def ReadsGrade (r p n : ℤ) (e : C.E r p n ≃+ C.graded p n) : Prop :=
  ∀ (z : C.cycles n) (hz : z.val ∈ C.F p n) (y : C.imageFiltration p n),
    y.val = QuotientAddGroup.mk z →
    e (QuotientAddGroup.mk (cycleZ C r p n z hz)) = QuotientAddGroup.mk y

include b q in
theorem gradeExists (r p n : ℤ) (hn : 0 ≤ n) (hr : n+2 ≤ r) :
    ∃ e : C.E r p n ≃+ C.graded p n, ReadsGrade C r p n e := by
  suffices aux : ∀ k : ℕ, ∀ s : ℤ, n+2 ≤ s → C.hi-C.lo+1 < s+k →
      ∃ e : C.E s p n ≃+ C.graded p n, ReadsGrade C s p n e from
    aux (C.hi-C.lo+2-r).toNat r hr (by omega)
  intro k
  induction k with
  | zero =>
    intro s hs h
    obtain ⟨e,he⟩ := b.2.2.2.2.1 C s p n (by omega) (by omega)
    exact ⟨e,fun z hz y hy => he _ z y rfl hy⟩
  | succ k ih =>
    intro s hs h
    obtain ⟨e,he⟩ := ih (s+1) (by omega) (by omega)
    obtain ⟨f,hf⟩ := (model C b q).stableStep s p n hn hs
    refine ⟨f.trans e,?_⟩
    intro z hz y hy
    exact (congrArg e (hf _ (QuotientAddGroup.mk (cycleZ C (s+1) p n z hz))
      (rep C b.2.2.2.1 s p n (by omega) (cycleZ C (s+1) p n z hz)))).trans (he z hz y hy)

variable {T : ℤ → ModuleCat.{w} ℤ} (a : ∀ n, C.homology n ≃+ T n)

def stage (p n : ℤ) : AddSubgroup (T n) :=
  (C.imageFiltration p n).comap (a n).symm.toAddMonoidHom

def back (p n : ℤ) : stage C a p n →+ C.imageFiltration p n :=
  ((a n).symm.toAddMonoidHom.comp (stage C a p n).subtype).codRestrict _
    (fun x => x.property)

theorem stage_mono (p l n : ℤ) (h : p ≤ l) : stage C a p n ≤ stage C a l n := by
  rintro y ⟨z,hz,he⟩
  exact ⟨z,C.mono h n hz,he⟩

theorem stage_below (hlo : C.lo = 0) (p n : ℤ) (hp : p < 0) : stage C a p n = ⊥ := by
  apply eq_bot_iff.mpr
  rintro y ⟨z,hz,he⟩
  change z.val ∈ C.F p n at hz
  rw [C.below _ (by omega),AddSubgroup.mem_bot] at hz
  apply AddSubgroup.mem_bot.mpr
  apply (a n).symm.injective
  change QuotientAddGroup.mk' _ z = (a n).symm y at he
  rw [← he,show z = 0 from Subtype.ext hz,map_zero,map_zero]

def read (p n : ℤ) : stage C a p n →+ C.E (n+2) p n :=
  if h : 0 ≤ n then
    (gradeExists C b q (n+2) p n h le_rfl).choose.symm.toAddMonoidHom.comp
      ((QuotientAddGroup.mk' _).comp (back C a p n))
  else 0

theorem read_rep (p n : ℤ) (hn : 0 ≤ n) (x : stage C a p n)
    (z : C.cycles n) (hz : z.val ∈ C.F p n) (he : (a n).symm x.val = QuotientAddGroup.mk z) :
    read C b q a p n x = QuotientAddGroup.mk (cycleZ C (n+2) p n z hz) := by
  unfold read
  rw [dite_eq_left hn]
  exact (gradeExists C b q (n+2) p n hn le_rfl).choose.symm_apply_eq.mpr
    ((gradeExists C b q (n+2) p n hn le_rfl).choose_spec z hz (back C a p n x) he).symm

theorem read_onto (p n : ℤ) (hn : 0 ≤ n) : Function.Surjective (read C b q a p n) := by
  intro y
  let e := (gradeExists C b q (n+2) p n hn le_rfl).choose
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk_surjective (e y)
  have h : (a n) x.val ∈ stage C a p n := by
    change (a n).symm ((a n) x.val) ∈ C.imageFiltration p n
    rw [AddEquiv.symm_apply_apply]
    exact x.property
  let u : stage C a p n := ⟨_,h⟩
  have hu : back C a p n u = x := Subtype.ext ((a n).symm_apply_apply x.val)
  refine ⟨u,?_⟩
  unfold read
  rw [dite_eq_left hn]
  change e.symm (QuotientAddGroup.mk (back C a p n u)) = y
  rw [hu,hx,AddEquiv.symm_apply_apply]

theorem read_ker (p n : ℤ) (hn : 0 ≤ n) (x : stage C a p n) :
    read C b q a p n x = 0 ↔ x.val ∈ stage C a (p-1) n := by
  unfold read
  rw [dite_eq_left hn]
  let e := (gradeExists C b q (n+2) p n hn le_rfl).choose
  change e.symm (QuotientAddGroup.mk (back C a p n x)) = 0 ↔ _
  rw [map_eq_zero_iff _ e.symm.injective]
  exact QuotientAddGroup.eq_zero_iff _

include b q in
theorem stage_full (p n : ℤ) (hn : 0 ≤ n) (hp : n ≤ p) : stage C a p n = ⊤ := by
  suffices aux : ∀ k : ℕ, ∀ s, n ≤ s → C.hi ≤ s+k → stage C a s n = ⊤ from
    aux (C.hi-p).toNat p hp (by omega)
  intro k
  induction k with
  | zero =>
    intro s hs h
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨z,hz⟩ := QuotientAddGroup.mk_surjective ((a n).symm x)
    exact ⟨z,by change z.val ∈ C.F s n; rw [C.above _ (by omega)]; trivial,hz⟩
  | succ k ih =>
    intro s hs h
    apply eq_top_iff.mpr
    intro x _
    have hx : x ∈ stage C a (s+1) n := by rw [ih (s+1) (by omega) (by omega)]; trivial
    have H := (read_ker C b q a _ _ hn ⟨x,hx⟩).mp
      ((q _ _ _ (by omega) (.inr (by omega))).elim _ _)
    rw [add_sub_cancel_right] at H
    exact H

def abutment (hlo : C.lo = 0) : Abutment (model C b q) T where
  F := stage C a
  mono := stage_mono C a
  below := stage_below C a hlo
  full := stage_full C b q a
  gr := read C b q a
  onto := read_onto C b q a
  ker := read_ker C b q a

variable {U : ℤ → ModuleCat.{w} ℤ} (D : FilteredChain.{w})
  (q' : ∀ r p n, 1 ≤ r → p < 0 ∨ n < p → Subsingleton (D.E r p n))
  (a' : ∀ n, D.homology n ≃+ U n)

theorem square (hl : C.lo = 0) (hl' : D.lo = 0)
    (g : C.FilteredMap D) (f : PageMap (model C b q) (model D b q'))
    (e : ∀ n, T n →+ U n)
    (hf : ∀ r p n (x : C.Z r p n), f.f r p n (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (g.onZ r p n x))
    (ha : ∀ n (z : C.cycles n), ∃ y : D.cycles n, y.val = g.f n z.val ∧
      a' n (QuotientAddGroup.mk y) = e n (a n (QuotientAddGroup.mk z))) :
    FilteredSquare (abutment C b q a hl) (abutment D b q' a' hl') f e := by
  have H (p n) (x : stage C a p n) :
      ∃ (z : C.cycles n) (y : D.cycles n), z.val ∈ C.F p n ∧ y.val = g.f n z.val ∧
      (a n).symm x.val = QuotientAddGroup.mk z ∧
      (a' n).symm (e n x.val) = QuotientAddGroup.mk y := by
    obtain ⟨z,hz,he⟩ := x.property
    obtain ⟨y,hy,hy'⟩ := ha n z
    change QuotientAddGroup.mk z = (a n).symm x.val at he
    refine ⟨z,y,hz,hy,he.symm,?_⟩
    rw [he,AddEquiv.apply_symm_apply] at hy'
    exact (a' n).symm_apply_eq.mpr hy'.symm
  constructor
  · intro p n x hx
    obtain ⟨z,y,hz,hy,_,he⟩ := H p n ⟨x,hx⟩
    exact ⟨y,show y.val ∈ D.F p n by rw [hy]; exact g.filtered p n hz, he.symm⟩
  · intro p n hn x y h
    obtain ⟨z,w,hz,hw,hx,hy⟩ := H p n x
    have hw' : w.val ∈ D.F p n := by rw [hw]; exact g.filtered p n hz
    have he : g.onZ (n+2) p n (cycleZ C (n+2) p n z hz) = cycleZ D (n+2) p n w hw' :=
      Subtype.ext hw.symm
    exact (congrArg (f.f _ _ _) (read_rep C b q a p n hn x z hz hx)).trans
      ((hf _ _ _ _).trans ((congrArg QuotientAddGroup.mk he).trans
        (read_rep D b q' a' p n hn y w hw' ((congrArg (a' n).symm h).trans hy)).symm))

end FinitePages

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open CategoryTheory HomologicalComplex
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
/-! ## Homology with the local systems of fiber homology -/

namespace LocalUnion
open JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open P202Specs.SingularChains (Simplex simplexEquiv)
open Top03Specs.LocalSingular (postcompose vertex initial)
open P202Specs.RelativeSingularChains (Pair)
open scoped Simplicial DirectSum Classical

variable {R : Type} [CommRing R] {X Y : TopCat.{u}} {L : System.{0,w} R X} {K : System.{0,w} R Y}
  (f : X ⟶ Y) (a : L ⟶ pullback f K) (n : ℕ)

theorem onGen (s : Simplex X n) (x : Fiber L s) :
    LocalSystems.push f a n (generator L s x) =
      generator K (postcompose f s) (a.app ⟨vertex s 0⟩ x) :=
  DirectSum.toModule_lof ..

theorem pushInj (hf : Function.Injective f)
    (ha : ∀ x, Function.Injective (a.app x)) :
    Function.Injective (LocalSystems.push f a n) := by
  have hi : Function.Injective (fun s : Simplex X n => postcompose f s) := by
    intro s t h
    apply (simplexEquiv X n).injective
    ext z
    exact hf (congrArg (fun x => simplexEquiv Y n x z) h)
  have H (s : Simplex X n) (x : Chain L n) :
      DirectSum.component R _ (fun t : Simplex Y n => ↥(Fiber K t)) (postcompose f s)
        (LocalSystems.push f a n x) =
      a.app ⟨vertex s 0⟩ (DirectSum.component R _ (fun t : Simplex X n => ↥(Fiber L t)) s x) := by
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero,map_zero,map_zero,map_zero]
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | of t b =>
      change DirectSum.component R _ (fun t : Simplex Y n => ↥(Fiber K t)) (postcompose f s) (LocalSystems.push f a n (generator L t b)) = a.app ⟨vertex s 0⟩ (DirectSum.component R _ (fun t : Simplex X n => ↥(Fiber L t)) s (generator L t b))
      rw [onGen,generator,generator,DirectSum.component.of,DirectSum.component.of]
      by_cases h : t = s
      · subst t
        simp
      · have h' : postcompose f t ≠ postcompose f s := fun e => h (hi e)
        rw [dite_eq_right h,dite_eq_right h',map_zero]
  intro x y h
  apply DFinsupp.ext
  intro s
  apply ha ⟨vertex s 0⟩
  exact (H s x).symm.trans ((congrArg _ h).trans (H s y))

theorem emptySupport (P : Pair.{u}) (h : P.subspace = ∅) (V : System.{0,w} R P.space) :
    supported P V n = ⊥ := by
  apply eq_bot_iff.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨s,hs,_⟩
  have he := hs (initial _)
  rw [h] at he
  exact he.elim

theorem relativeInj {P Q : Pair.{u}} (h : Q.subspace = ∅)
    {V : System.{0,w} R P.space} {W : System.{0,w} R Q.space}
    (g : P ⟶ Q) (η : V ⟶ pullback g.map W)
    (hg : Function.Injective g.map) (ha : ∀ x, Function.Injective (η.app x)) :
    Function.Injective (relativePush g η n) := by
  apply (injective_iff_map_eq_zero _).2
  intro x hx
  obtain ⟨z,rfl⟩ := (supported P V n).mkQ_surjective x
  change (supported Q W n).mkQ (LocalSystems.push g.map η n z) = 0 at hx
  have hz := (Submodule.Quotient.mk_eq_zero _).mp hx
  rw [emptySupport n Q h W,Submodule.mem_bot] at hz
  rw [(injective_iff_map_eq_zero _).mp (pushInj _ _ n hg ha) z hz,map_zero]

variable {Q : Pair.{u}} {W : System.{0,w} R Q.space}
  {P : ℕ → Pair.{u}} {V : ∀ i, System.{0,w} R (P i).space}
  (g : ∀ i, P i ⟶ Q) (η : ∀ i, V i ⟶ pullback (g i).map W)

theorem jointSurj
    (cover : ∀ s : Simplex Q.space n, ∃ (i : ℕ) (t : Simplex (P i).space n),
      postcompose (g i).map t = s)
    (surj : ∀ i x, Function.Surjective ((η i).app x))
    (mono : ∀ i j : ℕ, i ≤ j → ∀ x, ∃ y,
      relativePush (g j) (η j) n y = relativePush (g i) (η i) n x)
    (y : RelativeChain Q W n) : ∃ i x, relativePush (g i) (η i) n x = y := by
  obtain ⟨c,rfl⟩ := (supported Q W n).mkQ_surjective y
  induction c using DirectSum.induction_on with
  | zero => exact ⟨0,0,by rw [map_zero,map_zero]⟩
  | add x y hx hy =>
    obtain ⟨i,x',hx'⟩ := hx
    obtain ⟨j,y',hy'⟩ := hy
    obtain ⟨a,ha⟩ := mono i (max i j) (le_max_left _ _) x'
    obtain ⟨b,hb⟩ := mono j (max i j) (le_max_right _ _) y'
    exact ⟨max i j,a+b,by rw [map_add,ha,hb,hx',hy',map_add]⟩
  | of s x =>
    obtain ⟨i,t,rfl⟩ := cover s
    obtain ⟨b,rfl⟩ := surj i ⟨vertex t 0⟩ x
    exact ⟨i,(supported (P i) (V i) n).mkQ (generator (V i) t b),
      congrArg (supported Q W n).mkQ (onGen _ (η i) n t b)⟩

theorem homology {Q : Pair.{u}} {W : System.{0,w} ℤ Q.space}
    {P : ℕ → Pair.{u}} {V : ∀ i, System.{0,w} ℤ (P i).space}
    (r : pairsType.{0,w,u}) (g : ∀ i, P i ⟶ Q) (η : ∀ i, V i ⟶ pullback (g i).map W)
    (t : ∀ i j : ℕ, i ≤ j → (chains r (P i) (V i) ⟶ chains r (P j) (V j)))
    (comp : ∀ i j h, t i j h ≫ cov r (g j) (η j) = cov r (g i) (η i))
    (empty : Q.subspace = ∅) (inj : ∀ i, Function.Injective (g i).map)
    (iso : ∀ i x, Function.Bijective ((η i).app x))
    (cover : ∀ n (s : Simplex Q.space n), ∃ (i : ℕ) (t : Simplex (P i).space n),
      postcompose (g i).map t = s) (n : ℕ) :
    Colimit (fun i => (chains r (P i) (V i)).homology n)
      (fun i j h => (homologyMap (t i j h) n).hom.toAddMonoidHom)
      (fun i => (homologyMap (cov r (g i) (η i)) n).hom.toAddMonoidHom) := by
  apply homologyUnion t (fun i => cov r (g i) (η i)) comp
  intro k
  refine ⟨fun i => relativeInj k empty (g i) (η i) (inj i) (fun x => (iso i x).1),?_⟩
  apply jointSurj k g η (cover k) (fun i x => (iso i x).2)
  intro i j h x
  refine ⟨(t i j h).f k x,?_⟩
  change (cov r (g j) (η j)).f k ((t i j h).f k x) = (cov r (g i) (η i)).f k x
  rw [← ModuleCat.comp_apply, ← comp_f,comp]

end LocalUnion

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HSerreH HFiberSystem.Spec HReplacements.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

structure Coeff (M : Type v) [AddCommGroup M] (X : Fibration.{u}) where
  T : Moves X.s
  correct : Correct X.s T
  act : ∀ q, HA X.s T M q

namespace Coeff
variable {M : Type v} [AddCommGroup M] {X Y Z : Fibration.{u}}

def standard (M : Type v) [AddCommGroup M] (X : Fibration.{u}) : Coeff M X :=
  let h := HFiberSystem.systems.{u,v} X.s
  ⟨h.choose,h.choose_spec.1,fun q => (h.choose_spec.2 M q).1.1⟩

def pathMap (g : Square X Y) (x : X.B) : C(hofib X.s x,hofib Y.s (g.b x)) :=
  (HFiberSystem.natural.{u,0} X.s Y.s g.e g.b g.w).choose x

theorem pathMap_apply (g : Square X Y) (x : X.B) (y : hofib X.s x) :
    pathMap g x y = image X.s Y.s g.e g.b g.w y :=
  (HFiberSystem.natural.{u,0} X.s Y.s g.e g.b g.w).choose_spec.choose_spec.1 x y

variable (A : Coeff M X) (B : Coeff M Y) (C : Coeff M Z) (q : ℕ)
abbrev sys := system (A.act q)

def transform (g : Square X Y) : A.sys q ⟶ pullback (TopCat.ofHom g.b) (B.sys q) where
  app x := (H M q).map (TopCat.ofHom (pathMap g x.as))
  naturality := by
    rintro x y ⟨p⟩
    obtain ⟨F,_,hF,_,_,ht⟩ := HFiberSystem.natural.{u,v} X.s Y.s g.e g.b g.w
    have he : F = pathMap g := funext fun x => ContinuousMap.ext fun z =>
      (hF x z).trans (pathMap_apply g x z).symm
    subst F
    exact (ht A.T B.T A.correct B.correct M q p).1

variable (r : Rules.{u,v})
abbrev complex := chains r (emptyPair X.B) (A.sys q)
def onChains (g : Square X Y) : A.complex q r ⟶ B.complex q r :=
  cov r (baseMap (B := X.B) (Y := Y.B) g.b) (transform A B q g)

theorem comp (g : Square X Y) (k : Square Y Z) (l : Square X Z)
    (he : ∀ x, k.e (g.e x) = l.e x) (hb : ∀ x, k.b (g.b x) = l.b x) :
    A.onChains B q r g ≫ B.onChains C q r k = A.onChains C q r l := by
  obtain ⟨e,b,w⟩ := l
  have he' : k.e.comp g.e = e := ContinuousMap.ext he
  have hb' : k.b.comp g.b = b := ContinuousMap.ext hb
  subst e b
  let f := baseMap (B := X.B) (Y := Y.B) g.b
  let d := baseMap (B := Y.B) (Y := Z.B) k.b
  have h : A.transform B q g ≫ Functor.whiskerLeft (FundamentalGroupoid.map f.map.hom)
      (B.transform C q k) ≫ (compIso f.map d.map (C.sys q)).hom =
      A.transform C q ⟨k.e.comp g.e,k.b.comp g.b,w⟩ := by
    apply NatTrans.ext
    funext x
    change (H M q).map (TopCat.ofHom (pathMap g x.as)) ≫
      (H M q).map (TopCat.ofHom (pathMap k (g.b x.as))) ≫ 𝟙 _ =
      (H M q).map (TopCat.ofHom (pathMap (X := X) (Y := Z) ⟨_,_,w⟩ x.as))
    rw [Category.comp_id, ← Functor.map_comp]
    apply congrArg (H M q).map
    apply TopCat.ext
    intro y
    change pathMap k _ (pathMap g _ y) = pathMap (X := X) (Y := Z) ⟨k.e.comp g.e,k.b.comp g.b,w⟩ x.as y
    rw [pathMap_apply,pathMap_apply,pathMap_apply]
    rfl
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have H := (((r (R := ℤ) (emptyPair X.B) (A.sys q) n).2 (Q := emptyPair Y.B) (B := B.sys q) f).1 (A.transform B q g)).2 (D := emptyPair Z.B) (E := C.sys q) d (B.transform C q k) x
  rw [h] at H
  exact H

end Coeff
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HSerreH HFiberSystem.Spec HReplacements.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

namespace Coeff
variable (X : Fibration.{u}) (i : ℕ) (x : (restrict X i).B)

/-- The actual fibers agree by forgetting the skeletal membership proof.
Compare both with their homotopy fibers via the constant paths. -/
theorem stalkIso (M : Type v) [AddCommGroup M] (q : ℕ) :
    IsIso ((H M q).map (TopCat.ofHom (pathMap (stageInclusion X i) x))) := by
  refine LayerComparison.stalkMapIso M q (stageInclusion X i) x ?_ _
    (pathMap_apply (stageInclusion X i) x)
  intro G hG
  have he : G = LayerComparison.forgetFiber X i x :=
    ContinuousMap.ext fun z => HCG.forgetK.injective (Subtype.ext (hG z))
  rw [he]
  infer_instance

end Coeff

namespace Coeff
open P202Specs.SingularChains (Simplex simplexEquiv)
open Top03Specs.LocalSingular (postcompose)
variable (X : Fibration.{u})

theorem cover (n : ℕ) (s : Simplex X.B n) :
    ∃ (i : ℕ) (t : Simplex (restrict X i).B n),
      postcompose (TopCat.ofHom (stageInclusion X i).b) t = s := by
  obtain ⟨i,hi⟩ := compactStage X _ (isCompact_range (simplexEquiv X.B n s).continuous)
  let t := (simplexEquiv (restrict X i).B n).symm
    ⟨fun z => ⟨simplexEquiv X.B n s z,hi ⟨z,rfl⟩⟩,
      (simplexEquiv X.B n s).continuous.subtype_mk _⟩
  refine ⟨i,t,(simplexEquiv X.B n).injective ?_⟩
  ext z
  change (simplexEquiv (restrict X i).B n t z).val = _
  simp [t]

variable {X} {M : Type v} [AddCommGroup M] (A : Coeff M X)
    (D : ∀ i, Coeff M (restrict X i)) (r : Rules.{u,v}) (q : ℕ)

abbrev row (p : ℕ) := (A.complex q r).homology p
abbrev map {Y : Fibration.{u}} (B : Coeff M Y) (g : Square X Y) (p : ℕ) :=
  (homologyMap (A.onChains B q r g) p).hom.toAddMonoidHom

theorem union (p : ℕ) :
    Colimit (fun i => (D i).row r q p)
      (fun i j u => (D i).map r q (D j) (stageLink X i j u) p)
      (fun i => (D i).map r q A (stageInclusion X i) p) := by
  apply LocalUnion.homology (P := fun i => emptyPair (restrict X i).B)
    (Q := emptyPair X.B) (V := fun i => (D i).sys q) (W := A.sys q) r
    (fun i => baseMap (B := (restrict X i).B) (Y := X.B) (stageInclusion X i).b)
    (fun i => (D i).transform A q (stageInclusion X i))
    (fun i j u => (D i).onChains (D j) q r (stageLink X i j u)) _ rfl
    (fun i => (tower X).embB i |>.injective) _ (cover X)
  · exact fun i j u => comp (D i) (D j) A q r _ _ _ (fun _ => rfl) (fun _ => rfl)
  · intro i x
    exact (ConcreteCategory.isIso_iff_bijective _).mp (stalkIso X i x.as M q)

end Coeff
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HSerreH HFiberSystem.Spec HReplacements.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-! ## Finite input and simultaneous choices of maps -/

def underlying (X : Base.{u}) : Fibration.{u} where
  E := X.E
  B := X.B
  s := X.s
  serre := X.serre

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y : Fibration.{u}}
  (S : Sequence M X r) (U : Sequence M Y r)

def Sequence.coeff : Coeff M X := ⟨S.T,S.correct,S.act⟩

theorem natural_iff (g : Square X Y) (f : PageMap S.pages U.pages) :
    Natural S U g f ↔
    FilteredSquare S.abut U.abut f (push M X Y g) ∧
    ∀ p q : ℕ, ∀ x, U.second p q (f.f 2 p ((p : ℤ)+q) x) =
      S.coeff.map r q U.coeff g p (S.second p q x) := by
  constructor
  · rintro ⟨hp,hg,h⟩
    refine ⟨⟨hp,hg⟩,?_⟩
    intro p q x
    obtain ⟨F,a,hF,ha,he⟩ := h q
    have eq : a = S.coeff.transform U.coeff q g := by
      apply NatTrans.ext
      funext b
      obtain ⟨b⟩ := b
      have e : F b = Coeff.pathMap g b := ContinuousMap.ext fun y =>
        (hF b y).trans (Coeff.pathMap_apply g b y).symm
      rw [ha,e]
      rfl
    subst a
    exact he p x
  · rintro ⟨h,he⟩
    exact ⟨h.preserves,h.graded,fun q => ⟨Coeff.pathMap g,S.coeff.transform U.coeff q g,
      Coeff.pathMap_apply g,fun _ => rfl,fun p => he p q⟩⟩

/-- The filtration here is still the one by images from the finite
mapping-path layers, before comparison with actual restrictions. -/
def FiniteFiltration (X : Base.{u}) (V : Sequence M (underlying X) r) : Prop :=
  ∃ short : space X ⟶ X.E, (∀ x, short x = pathSource X.s x) ∧
    ∀ (p : ℕ) (n : ℤ) y, y ∈ V.abut.F p n ↔
      ∃ z, homologyMap ((K M).map (inc X p ≫ short)) n z = y

theorem finiteSequences (serre : C4_4.result.{u,v}) :
    ∃ r : Rules.{u,v}, ∀ (M : Type v) [AddCommGroup M],
    ∃ D : ∀ X : Base.{u}, Sequence M (underlying X) r,
      (∀ X, FiniteFiltration X (D X)) ∧
      ∀ (X Y : Base.{u}) (g : Square (underlying X) (underlying Y)),
        ∃ f, Natural (D X) (D Y) g f := by
  obtain ⟨hb,r,H⟩ := serre
  refine ⟨r,?_⟩
  intro M _
  obtain ⟨h,a,T,act,j,valid,nat⟩ := H M
  let D (X : Base.{u}) : Sequence M (underlying X) r :=
    ⟨T X,(valid X).2.1,act X,
      FinitePages.model (HSerreH.sequence M X (h X)) hb (valid X).1.2,
      FinitePages.abutment (T := total M (underlying X))
        (HSerreH.sequence M X (h X)) hb (valid X).1.2 (a X) rfl,j X⟩
  refine ⟨D,?_,?_⟩
  · intro X
    obtain ⟨short,hs,_,hp⟩ := (valid X).1.1
    exact ⟨short,hs,hp⟩
  intro X Y g
  obtain ⟨_,G,f,_,hf,hd,ha,hs⟩ := nat X Y g.e g.b g.w
  let F := FinitePages.pageMap _ hb.2.2.2.1 _ hb.1 G f
    (valid X).1.2 (valid Y).1.2 hf hd
  have H := FinitePages.square (T := total M (underlying X)) (U := total M (underlying Y))
    (HSerreH.sequence M X (h X)) hb (valid X).1.2 (a X)
    (HSerreH.sequence M Y (h Y)) (valid Y).1.2 (a Y) rfl rfl G F
    (push M (underlying X) (underlying Y) g) hf ha
  exact ⟨F,H.preserves,H.graded,hs⟩
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem Colimit.reindex {D G : ℕ → Type w} [∀ i, AddCommGroup (D i)]
    [∀ i, AddCommGroup (G i)] {L : Type w} [AddCommGroup L]
    {t : ∀ i j : ℕ, i ≤ j → D i →+ D j} {a : ∀ i, D i →+ L}
    (c : Colimit D t a) (e : ∀ i, G i ≃+ D i) (u : ∀ i j : ℕ, i ≤ j → G i →+ G j)
    (h : ∀ i j l x, e j (u i j l x) = t i j l (e i x)) :
    Colimit G u (fun i => (a i).comp (e i).toAddMonoidHom) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i x
    apply (e i).injective
    rw [h,c.1]
  · intro i j k l m x
    apply (e k).injective
    rw [h,h,h,c.2.1]
  · intro i j l x
    change a j (e j (u i j l x)) = a i (e i x)
    rw [h,c.2.2.1]
  · intro y
    obtain ⟨i,x,rfl⟩ := c.2.2.2.1 y
    exact ⟨i,(e i).symm x,congrArg (a i) ((e i).apply_symm_apply x)⟩
  · intro i x hx
    obtain ⟨j,l,hl⟩ := c.2.2.2.2 i (e i x) hx
    exact ⟨j,l,(e j).injective (by rw [h,hl,map_zero])⟩

theorem second_ext {A B : Pages.{w}} (f g : ∀ p n, A.E 2 p n →+ B.E 2 p n)
    (h : ∀ p q : ℕ, ∀ x, f p ((p : ℤ)+q) x = g p ((p : ℤ)+q) x) :
    ∀ p n x, f p n x = g p n x := by
  intro p n
  by_cases bad : p < 0 ∨ n < p
  · exact fun _ => (B.quadrant 2 p n le_rfl bad).elim _ _
  · have a := h p.toNat (n-p).toNat
    rw [show (p.toNat : ℤ) = p by omega,show p + ((n-p).toNat : ℤ) = n by omega] at a
    exact a
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HSerreH HFiberSystem.Spec HReplacements.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y Z : Fibration.{u}}

def Square.comp (g : Square X Y) (h : Square Y Z) : Square X Z :=
  ⟨h.e.comp g.e,h.b.comp g.b,fun x => (h.w _).trans (congrArg h.b (g.w x))⟩

theorem push_comp (M : Type v) [AddCommGroup M] (g : Square X Y) (k : Square Y Z)
    (n : ℤ) (x : total M X n) :
    push M X Z (g.comp k) n x = push M Y Z k n (push M X Y g n x) := by
  change homologyMap ((K M).map (TopCat.ofHom g.e ≫ TopCat.ofHom k.e)) n x =
    homologyMap ((K M).map (TopCat.ofHom k.e)) n (homologyMap ((K M).map (TopCat.ofHom g.e)) n x)
  rw [Functor.map_comp, homologyMap_comp,ModuleCat.comp_apply]

theorem Coeff.map_comp (A : Coeff M X) (B : Coeff M Y) (C : Coeff M Z)
    (r : Rules.{u,v}) (q : ℕ) (g : Square X Y) (k : Square Y Z) (p : ℕ)
    (x : A.row r q p) :
    A.map r q C (g.comp k) p x = B.map r q C k p (A.map r q B g p x) := by
  change homologyMap (A.onChains C q r (g.comp k)) p x =
    homologyMap (B.onChains C q r k) p (homologyMap (A.onChains B q r g) p x)
  rw [← ModuleCat.comp_apply,← homologyMap_comp,
    Coeff.comp A B C q r g k (g.comp k) (fun _ => rfl) (fun _ => rfl)]

variable {A : Sequence M X r} {B : Sequence M Y r} {C : Sequence M Z r}

theorem Natural.comp {g : Square X Y} {k : Square Y Z}
    {f : PageMap A.pages B.pages} {l : PageMap B.pages C.pages}
    (h : Natural A B g f) (j : Natural B C k l) :
    Natural A C (g.comp k) (f.comp l) := by
  obtain ⟨ha,hb⟩ := (natural_iff _ _ _ _).mp h
  obtain ⟨hc,hd⟩ := (natural_iff _ _ _ _).mp j
  apply (natural_iff _ _ _ _).mpr
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro p n x hx
    rw [push_comp]
    exact hc.preserves p n _ (ha.preserves p n x hx)
  · intro p n hn x y hy
    let z : B.abut.F p n := ⟨_,ha.preserves p n x.val x.property⟩
    exact (congrArg (l.f _ _ _) (ha.graded p n hn x z rfl)).trans
      (hc.graded p n hn z y (hy.trans (push_comp M g k n x.val)))
  · intro p q x
    exact (hd p q _).trans ((congrArg (B.coeff.map r q C.coeff k p) (hb p q x)).trans
      (Coeff.map_comp _ _ _ _ _ g k _ _).symm)

theorem Natural.unique₂ {g : Square X Y} {f l : PageMap A.pages B.pages}
    (h : Natural A B g f) (j : Natural A B g l) (p n : ℤ) (x) :
    f.f 2 p n x = l.f 2 p n x := by
  apply second_ext (A := A.pages) (B := B.pages) (f.f 2) (l.f 2) _ p n x
  intro i q y
  exact (B.second i q).injective ((((natural_iff _ _ _ _).mp h).2 i q y).trans
    (((natural_iff _ _ _ _).mp j).2 i q y).symm)
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH HFiberSystem.Spec JointTopology.Compare
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y Z : Fibration.{u}}

def Square.identity (X : Fibration.{u}) : Square X X :=
  ⟨ContinuousMap.id _,ContinuousMap.id _,fun _ => rfl⟩

theorem Coeff.onChains_identity (A : Coeff M X) (q : ℕ) (r : Rules.{u,v}) :
    A.onChains A q r (Square.identity X) = 𝟙 (A.complex q r) := by
  have e : A.transform A q (Square.identity X) = (unitIso (A.sys q)).hom := by
    apply NatTrans.ext
    funext x
    have h : TopCat.ofHom (pathMap (Square.identity X) x.as) =
        𝟙 (TopCat.of (HReplacements.Spec.hofib X.s x.as)) := by
      apply TopCat.ext
      intro z
      exact pathMap_apply (Square.identity X) x.as z
    change (H M q).map (TopCat.ofHom (pathMap (Square.identity X) x.as)) = 𝟙 _
    rw [h,CategoryTheory.Functor.map_id]
  unfold onChains
  rw [e]
  exact General.covUnit r (Q := emptyPair X.B) (A.sys q)

variable {S : Sequence M X r} {U : Sequence M Y r} {V : Sequence M Z r}

/-- Functoriality from page two is independent of the cellular approximations
and of every choice of comparison maps. -/
theorem Natural.unique {g : Square X Y} {f k : PageMap S.pages U.pages}
    (h : Natural S U g f) (j : Natural S U g k)
    (a p n : ℤ) (ha : 2 ≤ a) : ∀ x, f.f a p n x = k.f a p n x :=
  PageMap.eq_of_second f k p n (h.unique₂ j p n) a ha

theorem Natural.identity {f : PageMap S.pages S.pages}
    (h : Natural S S (Square.identity X) f) (a p n : ℤ) (ha : 2 ≤ a) :
    ∀ x, f.f a p n x = x := by
  refine PageMap.eq_of_second f (PageMap.identity S.pages) p n ?_ a ha
  refine second_ext (A := S.pages) (B := S.pages) (f.f 2) (fun _ _ => AddMonoidHom.id _)
    ?_ p n
  intro i q x
  apply (S.second i q).injective
  refine (((natural_iff _ _ _ _).mp h).2 i q x).trans ?_
  change homologyMap (S.coeff.onChains S.coeff q r (Square.identity X)) i
    (S.second i q x) = S.second i q x
  rw [Coeff.onChains_identity,homologyMap_id]
  rfl

theorem Natural.composition {g : Square X Y} {k : Square Y Z}
    {f : PageMap S.pages U.pages} {l : PageMap U.pages V.pages}
    {m : PageMap S.pages V.pages}
    (h : Natural S U g f) (j : Natural U V k l) (t : Natural S V (g.comp k) m)
    (a p n : ℤ) (ha : 2 ≤ a) : ∀ x, l.f a p n (f.f a p n x) = m.f a p n x :=
  (h.comp j).unique t a p n ha

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open P202.Cellular JointTopology.LocalSystems JointTopology.LocalHomology JointTopology.Compare
open HSerreH HFiberSystem.Spec HReplacements.Spec HFilteredNatural
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-! ## Construction of the sequence and descent of cellular maps -/

structure SkeletalSystem (M : Type v) [AddCommGroup M] (r : Rules.{u,v}) (X : Fibration.{u}) where
  D : ∀ i, Sequence M (restrict X i) r
  t : ∀ i j : ℕ, i ≤ j → PageMap (D i).pages (D j).pages
  natural : ∀ i j u, Natural (D i) (D j) (stageLink X i j u) (t i j u)

namespace SkeletalSystem
variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X : Fibration.{u}}
    (S : SkeletalSystem M r X)

def send (p q i : ℕ) : (S.D i).pages.E 2 p ((p : ℤ)+q) →+
    (Coeff.standard M X).row r q p :=
  ((S.D i).coeff.map r q (Coeff.standard M X) (stageInclusion X i) p).comp
    ((S.D i).second p q).toAddMonoidHom

theorem secondColimit (p q : ℕ) :
    Colimit (fun i => (S.D i).pages.E 2 p ((p : ℤ)+q))
      (fun i j u => (S.t i j u).f 2 p ((p : ℤ)+q)) (S.send p q) :=
  (Coeff.union (Coeff.standard M X) (fun i => (S.D i).coeff) r q p).reindex
    (fun i => (S.D i).second p q) _ (fun i j u =>
      ((natural_iff _ _ _ _).mp (S.natural i j u)).2 p q)

def diagram : PageTower.{max u v} where
  D i := (S.D i).pages
  t := S.t
  unit i := second_ext (A := (S.D i).pages) (B := (S.D i).pages)
    ((S.t i i le_rfl).f 2) (fun _ _ => AddMonoidHom.id _)
    (fun p q => (S.secondColimit p q).1 i)
  comp i j k u v := second_ext (A := (S.D i).pages) (B := (S.D k).pages)
    (fun p n => ((S.t j k v).f 2 p n).comp ((S.t i j u).f 2 p n))
    ((S.t i k (u.trans v)).f 2) (fun p q => (S.secondColimit p q).2.1 i j k u v)

def filtration : AbutmentTower S.diagram (total M X) where
  T i := total M (restrict X i)
  a i := (S.D i).abut
  link i j h := push M (restrict X i) (restrict X j) (stageLink X i j h)
  inc i := push M (restrict X i) X (stageInclusion X i)
  colim := totalColimit X M
  square i j h := ((natural_iff (S.D i) (S.D j) (stageLink X i j h) (S.t i j h)).mp (S.natural i j h)).1

theorem identification (p q : ℕ) :
    ∃ e : S.diagram.limit.E 2 p ((p : ℤ)+q) ≃+ (Coeff.standard M X).row r q p,
      ∀ i x, e ((S.diagram.inclusion i).f 2 p ((p : ℤ)+q) x) = S.send p q i x :=
  (S.diagram.colim 2 p ((p : ℤ)+q) le_rfl).equiv (S.secondColimit p q)

def sequence : Sequence M X r where
  T := (Coeff.standard M X).T
  correct := (Coeff.standard M X).correct
  act := (Coeff.standard M X).act
  pages := S.diagram.limit
  abut := S.filtration.limit
  second p q := (S.identification p q).choose

theorem inc_natural (i : ℕ) :
    Natural (S.D i) S.sequence (stageInclusion X i) (S.diagram.inclusion i) :=
  (natural_iff _ _ _ _).mpr
    ⟨S.filtration.inc_square i,fun p q => (S.identification p q).choose_spec i⟩

theorem filtration_iff (p n : ℤ) (y : total M X n) :
    y ∈ S.sequence.abut.F p n ↔
    ∃ i x, x ∈ (S.D i).abut.F p n ∧ push M _ _ (stageInclusion X i) n x = y := Iff.rfl

end SkeletalSystem

theorem skeletalSystems (serre : C4_4.result.{u,v}) :
    ∃ r : Rules.{u,v}, ∀ (M : Type v) [AddCommGroup M],
    ∃ S : ∀ X : Fibration.{u}, SkeletalSystem M r X,
      (∀ X i, FiniteFiltration (finiteStage X i) ((S X).D i)) ∧
      ∀ X Y i j (g : Square (restrict X i) (restrict Y j)),
        ∃ f, Natural ((S X).D i) ((S Y).D j) g f := by
  obtain ⟨r,h⟩ := finiteSequences serre
  refine ⟨r,?_⟩
  intro M _
  obtain ⟨D,hD,hN⟩ := h M
  let S (X : Fibration.{u}) : SkeletalSystem M r X :=
    { D := fun i => D (finiteStage X i)
      t := fun i j u => (hN (finiteStage X i) (finiteStage X j) (stageLink X i j u)).choose
      natural := fun i j u => (hN (finiteStage X i) (finiteStage X j) (stageLink X i j u)).choose_spec }
  exact ⟨S,fun X i => hD (finiteStage X i),
    fun X Y i j g => hN (finiteStage X i) (finiteStage Y j) g⟩
end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH P202.Cellular
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y Z : Fibration.{u}}

/-- Equality of the underlying squares can be checked before applying
homology or choosing the induced maps on the pages. -/
theorem Square.ext {g k : Square X Y}
    (he : ∀ x, g.e x = k.e x) (hb : ∀ x, g.b x = k.b x) : g = k := by
  obtain ⟨e,b,w⟩ := g
  obtain ⟨e',b',w'⟩ := k
  have he' : e = e' := ContinuousMap.ext he
  have hb' : b = b' := ContinuousMap.ext hb
  subst e' b'
  rfl

theorem Natural.comp_eq {A : Sequence M X r} {B : Sequence M Y r} {C : Sequence M Z r}
    {g : Square X Y} {k : Square Y Z} {l : Square X Z}
    {a : PageMap A.pages B.pages} {b : PageMap B.pages C.pages}
    (h : Natural A B g a) (j : Natural B C k b) (e : g.comp k = l) :
    Natural A C l (a.comp b) := by
  subst l
  exact h.comp j

theorem Natural.filtered_comp {A : Sequence M X r} {C : Sequence M Z r}
    (g : Square X Y) (k : Square Y Z) {a : PageMap A.pages C.pages}
    (h : Natural A C (g.comp k) a) :
    FilteredSquare A.abut C.abut a (fun n => (push M Y Z k n).comp (push M X Y g n)) := by
  have he : (fun n => (push M Y Z k n).comp (push M X Y g n)) =
      push M X Z (g.comp k) := by
    funext n
    exact AddMonoidHom.ext fun x => (push_comp M g k n x).symm
  rw [he]
  exact ((natural_iff A C (g.comp k) a).mp h).1

theorem link_comp (g : Square X Y) (i j : ℕ) (u : i ≤ j) :
    (stageLink X i j u).comp ((stageInclusion X j).comp g) =
      (stageInclusion X i).comp g :=
  Square.ext (fun _ => rfl) (fun _ => rfl)

namespace SkeletalSystem
variable (S : SkeletalSystem M r X) (U : Sequence M Y r) (g : Square X Y)
    (f : ∀ i, PageMap (S.D i).pages U.pages)
    (hf : ∀ i, Natural (S.D i) U ((stageInclusion X i).comp g) (f i))

include hf in
/-- The intrinsic description of the second page forces compatibility,
even when the finite-stage squares were chosen independently. -/
theorem compatible : PageTower.Compatible (B := S.diagram) (V := U.pages) f := by
  intro i j u p n x
  have h := Natural.comp_eq (S.natural i j u) (hf j) (link_comp g i j u)
  exact Natural.unique₂ h (hf i) p n x

include hf in
theorem induce : ∃ l, Natural S.sequence U g l := by
  have h := S.compatible U g f hf
  let l := PageTower.desc (B := S.diagram) (V := U.pages) f h
  refine ⟨l,(natural_iff S.sequence U g l).mpr ⟨?_,?_⟩⟩
  · exact S.filtration.desc_square U.abut f h (push M X Y g)
      (fun i => Natural.filtered_comp (stageInclusion X i) g (hf i))
  · intro p q x
    obtain ⟨i,z,hz⟩ := (S.diagram.limit_colimit 2 le_rfl p ((p : ℤ)+q)).2.2.2.1 x
    subst x
    have hl : l.f 2 p ((p : ℤ)+q) ((S.diagram.inclusion i).f 2 p ((p : ℤ)+q) z) =
        (f i).f 2 p ((p : ℤ)+q) z :=
      PageTower.descF_inc (B := S.diagram) f h 2 p ((p : ℤ)+q) le_rfl i z
    have h1 := ((natural_iff _ _ _ _).mp (hf i)).2 p q z
    have h2 := ((natural_iff _ _ _ _).mp (S.inc_natural i)).2 p q z
    exact (congrArg (U.second p q) hl).trans (h1.trans
      ((Coeff.map_comp (S.D i).coeff S.sequence.coeff U.coeff r q (stageInclusion X i)
        g p ((S.D i).second p q z)).trans
        (congrArg (S.sequence.coeff.map r q U.coeff g p) h2.symm)))

end SkeletalSystem

def PreservesSkeleta (g : Square X Y) : Prop :=
  ∀ i : ℕ, Set.MapsTo g.b (skeletonLT X.B (i+1)) (skeletonLT Y.B (i+1))

def onStage (g : Square X Y) (hg : PreservesSkeleta g) (i : ℕ) :
    Square (restrict X i) (restrict Y i) where
  b := ⟨fun x => ⟨g.b x.val,hg i x.property⟩,
    (g.b.continuous.comp continuous_subtype_val).subtype_mk _⟩
  e := ⟨fun x => ⟨g.e x.val,show Y.s (g.e x.val) ∈ skeletonLT Y.B (i+1) by
    rw [g.w]; exact hg i x.property⟩,
    (g.e.continuous.comp continuous_subtype_val).subtype_mk _⟩
  w x := Subtype.ext (g.w x.val)

theorem onStage_comp (g : Square X Y) (hg : PreservesSkeleta g) (i : ℕ) :
    (onStage g hg i).comp (stageInclusion Y i) = (stageInclusion X i).comp g :=
  Square.ext (fun _ => rfl) (fun _ => rfl)

theorem cellularMap (S : ∀ X : Fibration.{u}, SkeletalSystem M r X)
    (h : ∀ X Y i j (g : Square (restrict X i) (restrict Y j)),
        ∃ f, Natural ((S X).D i) ((S Y).D j) g f)
    (g : Square X Y) (hg : PreservesSkeleta g) :
    ∃ f, Natural (S X).sequence (S Y).sequence g f := by
  choose f hf using fun i => h X Y i i (onStage g hg i)
  exact (S X).induce (S Y).sequence g
    (fun i => (f i).comp ((S Y).diagram.inclusion i))
    (fun i => Natural.comp_eq (hf i) ((S Y).inc_natural i) (onStage_comp g hg i))

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH P202.Cellular HReplacements.Spec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}} {X Y : Fibration.{u}}

/-- A description on total homology using the actual restrictions of s. -/
def SkeletalImages (A : Sequence M X r) : Prop :=
  ∀ (p : ℕ) (n : ℤ), A.abut.F p n = (push M (restrict X p) X (stageInclusion X p) n).range

def CellularComparison (D : ∀ X : Fibration.{u}, Sequence M X r) : Prop :=
  ∀ X Y (g : Square X Y), PreservesSkeleta g →
    ∃ f, Natural (D X) (D Y) g f ∧ Comparison (D X) (D Y) g f

/-- An exhaustion can present the restrictions by any embedded copies.
Their images in homology agree with the images from the literal subspaces. -/
theorem Exhaustion.images {D : ∀ X : Fibration.{u}, Sequence M X r}
    {f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages}
    (e : Exhaustion D f X) : SkeletalImages (D X) := by
  obtain ⟨t,_,_,_,_,ht,_⟩ := e
  intro p n
  let i : (t.stage p).E ≅ (restrict X p).E :=
    TopCat.isoOfHomeo ((t.embE p).toHomeomorph.trans (Homeomorph.setCongr (t.space p)))
  have eq : i.hom ≫ inclusion X p = TopCat.ofHom (t.inc p).e :=
    TopCat.ext fun _ => rfl
  exact (ht p n).trans (LayerComparison.rangeComp M i.hom (inclusion X p)
    (TopCat.ofHom (t.inc p).e) eq n
    ((ModuleCat.epi_iff_surjective (homologyMap ((K M).map i.hom) n)).mp inferInstance))

/-- Recover the description by the image of the shortened ambient layer,
as in the finite-dimensional theorem. -/
theorem Exhaustion.pathFiltration {D : ∀ X : Fibration.{u}, Sequence M X r}
    {f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages}
    (e : Exhaustion D f X) (cell : CellularComparison D) (p : ℕ) :
    ∃ j : (HLayer.layer X.s p).space ⟶ X.E, (∀ z, j z = pathSource X.s z.val) ∧
      ∀ n, (D X).abut.F p n = (homologyMap ((K M).map j) n).hom.toAddMonoidHom.range := by
  let j : (HLayer.layer X.s p).space ⟶ X.E := TopCat.ofHom
    ⟨fun z => pathSource X.s z.val, (HReplacements.continuous_pathSource X.s).comp
      continuous_subtype_val⟩
  exact ⟨j,fun _ => rfl,fun n => (e.images p n).trans
    (layerImage M r D (fun {A B} => cell A B) X p n j (fun _ => rfl))⟩

/-- Compare the two images using the constant-path square over the skeleton.
Paths in the ambient replacement need not remain in that skeleton. -/
theorem FiniteFiltration.skeletal {B : Base.{u}} {A : Sequence M (underlying B) r}
    (h : FiniteFiltration B A) (D : ∀ X : Fibration.{u}, Sequence M X r)
    (cell : CellularComparison D) : SkeletalImages A := by
  obtain ⟨short,hs,hf⟩ := h
  intro p n
  have eq := layerImage M r D (fun {X Y} => cell X Y) (underlying B) p n
    (inc B p ≫ short) (fun z => hs z.val)
  exact Eq.trans (show A.abut.F p n =
    (homologyMap ((K M).map (inc B p ≫ short)) n).hom.toAddMonoidHom.range from
      AddSubgroup.ext fun y => hf p n y) eq.symm

theorem stage_cellular (X : Fibration.{u}) (i : ℕ) :
    PreservesSkeleta (stageInclusion X i) := by
  intro k x hx
  have he : skeletonLT (restrict X i).B (k+1) =
      (stageInclusion X i).b ⁻¹' skeletonLT X.B (k+1) := (tower X).cells i (k+1)
  rw [he] at hx
  exact hx

/-- The image filtration is preserved by any square respecting skeleta. -/
theorem image_map (g : Square X Y) (h : PreservesSkeleta g) (p : ℕ) (n : ℤ)
    (x : total M X n) (hx : x ∈ (push M (restrict X p) X (stageInclusion X p) n).range) :
    push M X Y g n x ∈ (push M (restrict Y p) Y (stageInclusion Y p) n).range := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨push M (restrict X p) (restrict Y p) (onStage g h p) n z,?_⟩
  rw [← push_comp, ← push_comp, onStage_comp]

/-- If the p-skeleton already fills the base, the inclusion of the
corresponding restriction has a section on spaces and on homology. -/
theorem image_full (M : Type v) [AddCommGroup M] (X : Fibration.{u}) (p : ℕ)
    (h : skeletonLT X.B (p+1) = Set.univ) (n : ℤ) :
    (push M (restrict X p) X (stageInclusion X p) n).range = ⊤ := by
  let j : X.E ⟶ (restrict X p).E := TopCat.ofHom
    ⟨fun x => ⟨x,show X.s x ∈ skeletonLT X.B (p+1) by rw [h]; trivial⟩,
      continuous_id.subtype_mk _⟩
  have e : j ≫ inclusion X p = 𝟙 X.E := TopCat.ext fun _ => rfl
  apply eq_top_iff.mpr
  intro x _
  refine ⟨homologyMap ((K M).map j) n x,?_⟩
  change homologyMap ((K M).map (inclusion X p)) n (homologyMap ((K M).map j) n x) = x
  rw [← ModuleCat.comp_apply, ← homologyMap_comp, ← CategoryTheory.Functor.map_comp,
    e, (K M).map_id, homologyMap_id]
  rfl

/-- This argument works both for the finite input sequences and for the
sequences assigned by the colimit construction to the same restrictions. -/
theorem image_union (A : ∀ i, Sequence M (restrict X i) r)
    (h : ∀ i, SkeletalImages (A i)) (p : ℕ) (n : ℤ) (y : total M X n) :
    y ∈ (push M (restrict X p) X (stageInclusion X p) n).range ↔
    ∃ i x, x ∈ (A i).abut.F p n ∧ push M (restrict X i) X (stageInclusion X i) n x = y := by
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨p,x,?_,rfl⟩
    rw [h p p n,image_full M (restrict X p) p (finiteStage X p).full n]
    trivial
  · rintro ⟨i,x,hx,rfl⟩
    rw [h i p n] at hx
    exact image_map (stageInclusion X i) (stage_cellular X i) p n x hx

theorem SkeletalSystem.images (S : SkeletalSystem M r X)
    (h : ∀ i, SkeletalImages (S.D i)) : SkeletalImages S.sequence := by
  intro p n
  exact AddSubgroup.ext fun y =>
    (S.filtration_iff p n y).trans (image_union (X := X) S.D h p n y).symm

theorem filtration_union (D : ∀ X : Fibration.{u}, Sequence M X r)
    (h : ∀ X, SkeletalImages (D X)) (X : Fibration.{u}) (p n : ℤ) (y : total M X n) :
    y ∈ (D X).abut.F p n ↔
    ∃ i x, x ∈ (D (restrict X i)).abut.F p n ∧
      push M (restrict X i) X (stageInclusion X i) n x = y := by
  by_cases hp : p < 0
  · rw [(D X).abut.below p n hp, AddSubgroup.mem_bot]
    constructor
    · rintro rfl
      exact ⟨0,0,AddSubgroup.zero_mem _,map_zero _⟩
    · rintro ⟨i,x,hx,rfl⟩
      rw [(D (restrict X i)).abut.below p n hp,AddSubgroup.mem_bot] at hx
      rw [hx,map_zero]
  obtain ⟨k,rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hp)
  rw [h X k n]
  exact image_union (X := X) (fun i => D (restrict X i)) (fun i => h (restrict X i)) k n y

end JointTopology.Homotopy.HInfiniteSerre

namespace JointTopology.Homotopy.HInfiniteSerre
open HSerreH
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {M : Type v} [AddCommGroup M] {r : Rules.{u,v}}
variable (D : ∀ X : Fibration.{u}, Sequence M X r)
  (f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages)
  (h : ∀ {X Y} (g : Square X Y), Natural (D X) (D Y) g (f g))

include h in
/-- For the sequences assigned to the restrictions by the final construction,
the canonical comparison on local coefficients again exhibits page two as a
colimit. This needs no equality of the choices in the two constructions. -/
theorem universalSecond (X : Fibration.{u}) :
    PageColimit (D := fun i => (D (restrict X i)).pages) (L := (D X).pages)
      (fun i j u => f (stageLink X i j u)) (fun i => f (stageInclusion X i)) 2 := by
  intro p n
  by_cases bad : p < 0 ∨ n < p
  · have hz (Y : Fibration.{u}) := (D Y).pages.quadrant 2 p n le_rfl bad
    exact ⟨fun i _ => (hz _).elim _ _,fun _ _ _ _ _ _ => (hz _).elim _ _,
      fun _ _ _ _ => (hz X).elim _ _, fun _ => ⟨0,0,(hz X).elim _ _⟩,
      fun i _ _ => ⟨i,le_rfl,(hz _).elim _ _⟩⟩
  suffices aux : ∀ p q : ℕ,
      Colimit (fun i => (D (restrict X i)).pages.E 2 p ((p : ℤ)+q))
        (fun i j u => (f (stageLink X i j u)).f 2 p ((p : ℤ)+q))
        (fun i => (f (stageInclusion X i)).f 2 p ((p : ℤ)+q)) by
    have a := aux p.toNat (n-p).toNat
    rw [show (p.toNat : ℤ) = p by omega,show p + ((n-p).toNat : ℤ) = n by omega] at a
    exact a
  intro p q
  have c := (Coeff.union (D X).coeff (fun i => (D (restrict X i)).coeff) r q p).reindex
    (fun i => (D (restrict X i)).second p q)
    (fun i j u => (f (stageLink X i j u)).f 2 p ((p : ℤ)+q))
    (fun i j u => ((natural_iff _ _ _ _).mp (h (stageLink X i j u))).2 p q)
  have he (i x) := ((natural_iff _ _ _ _).mp (h (stageInclusion X i))).2 p q x
  refine ⟨c.1,c.2.1,?_,?_,?_⟩
  · intro i j u x
    apply ((D X).second p q).injective
    rw [he,he]
    exact c.2.2.1 i j u x
  · intro y
    obtain ⟨i,x,hx⟩ := c.2.2.2.1 ((D X).second p q y)
    exact ⟨i,x,((D X).second p q).injective ((he i x).trans hx)⟩
  · intro i x hx
    exact c.2.2.2.2 i x ((he i x).symm.trans ((congrArg ((D X).second p q) hx).trans (map_zero _)))

include h in
theorem exhaustion (images : ∀ X, SkeletalImages (D X)) (X : Fibration.{u}) :
    Exhaustion D f X :=
  exhaustionOfSecond D f X (universalSecond D f h X) (images X) (filtration_union D images X)

theorem allMaps (cell : CellularComparison D) (images : ∀ X, SkeletalImages (D X))
    {X Y : Fibration.{u}} (g : Square X Y) :
    ∃ l, Natural (D X) (D Y) g l :=
  generalMap M r D cell (fun Z => (D Z).pages.stable) images X Y g (approximation g)

/-- The connectivity hypothesis is used for the two edge identifications.
The sequence, its convergence and its comparison maps are unconditional. -/
theorem edges (maps : ∀ {X Y} (g : Square X Y), ∃ l, Natural (D X) (D Y) g l)
    (X : Fibration.{u}) : Edges (D X) := by
  intro hc n
  have st : ∀ Z, Stable (D Z).pages := fun Z => (D Z).pages.stable
  exact ⟨bottomEdge M r D maps st X hc n, column M r D maps st X hc n⟩

theorem assembleSequence (cell : CellularComparison D) (images : ∀ X, SkeletalImages (D X)) :
    ∃ f : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages,
      (∀ X, Stable (D X).pages ∧ Edges (D X) ∧ Exhaustion D f X) ∧
      ∀ {X Y} (g : Square X Y), Approximation g ∧ Natural (D X) (D Y) g (f g) ∧
        Comparison (D X) (D Y) g (f g) := by
  have maps : ∀ {X Y} (g : Square X Y), ∃ l, Natural (D X) (D Y) g l :=
    fun g => allMaps D cell images g
  let k : ∀ {X Y}, Square X Y → PageMap (D X).pages (D Y).pages :=
    fun g => (maps g).choose
  have hk : ∀ {X Y} (g : Square X Y), Natural (D X) (D Y) g (k g) :=
    fun g => (maps g).choose_spec
  refine ⟨k,fun X => ⟨(D X).pages.stable, edges D maps X, exhaustion D k hk images X⟩,?_⟩
  intro X Y g
  exact ⟨approximation g,hk g,comparison (D X) (D Y) g (k g) (hk g)⟩

/-- The finite-dimensional theorem supplies the compatible systems of
finite restrictions. Cellular descent suffices for the layer comparison,
which in turn identifies the filtration before general naturality is used. -/
theorem infiniteSerre : result.{u,v} := by
  obtain ⟨r,H⟩ := skeletalSystems C4_4.serreHomology.{u,v}
  refine ⟨r,?_⟩
  intro M _
  obtain ⟨S,hS,hN⟩ := H M
  let A (X : Fibration.{u}) : Sequence M X r := (S X).sequence
  have cell : CellularComparison A := by
    intro X Y g hg
    obtain ⟨l,hl⟩ := cellularMap S hN g hg
    exact ⟨l,hl,comparison (A X) (A Y) g l hl⟩
  have images (X : Fibration.{u}) : SkeletalImages (A X) :=
    (S X).images (fun i => (hS X i).skeletal A cell)
  exact ⟨A,assembleSequence A cell images⟩

end JointTopology.Homotopy.HInfiniteSerre
