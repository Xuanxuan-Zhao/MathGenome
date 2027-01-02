import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.BeltCancellation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.Covering
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.LayerRemoval
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestSphere
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.HandleHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerLiftedRows
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerPosition
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerFramedBands
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerPair
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.LayerTransport

noncomputable section
namespace IndexGeometry.TOP08.LayerRemoval
open JointTopology SideMorse TestSphere Set
open JointTopology.Surgery.SDeckAction.Spec P202Specs.RelativeSingularChains
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
section Algebra
open JointTopology.OneLayer JointTopology.DiskSpec CategoryTheory HandleHomology JointTopology.LayerData JointTopology.Incidence
open JointTopology.DiskCopies JointTopology.Surgery.SDeckHomology.Spec
open P202Specs.RelativeFundamentalClass.Triple P202Specs.ChainLES
open P202Specs.RelativeFundamentalClass.CollarLocalization

theorem boundaryOnto : boundaryType := by
  intro B E _ _ _ _ _ P p hp q hq low van
  obtain ⟨_,e,comp,computation⟩ := handleHomology P hp
  refine ⟨e,computation,?_⟩
  cases q with
  | zero => omega
  | succ k =>
    have empty := low k (by omega)
    obtain ⟨K,hK⟩ := P.strip k
    have eq : (⋃ i, range (P.block k i)) = ∅ := by
      rw [iUnion_eq_empty]
      exact fun i => False.elim (by have := i.isLt; omega)
    rw [eq,union_empty] at hK
    have iso := retractIso p hp (Subset.refl (P.F k)) (P.mono (Nat.le_succ k)) hK k
    let a := (asIso (pushH k (inc p (P.F k) (P.mono (Nat.le_succ k))))).toLinearEquiv
    let D := liftedPair p (P.F k) (P.F k)
    have hz : pushH k (𝟙 D) = 0 := by
      apply P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
      intro x
      exact x.property
    unfold pushH at hz
    rw [(relativeHomologyFunctor ℤ ℤ (k : ℤ)).map_id] at hz
    have z (x : H D k) : x = 0 := congrArg (fun f : H D k ⟶ H D k => f x) hz
    obtain ⟨_,_,f,_,ker,_⟩ := comp (k+1)
    intro x
    have hx : x ∈ cycles P p e (k+1) := by
      change boundary P p e k x = 0
      exact a.symm.injective ((z _).trans (z _).symm)
    exact (ker ⟨x,hx⟩).mp (van.elim _ _)
end Algebra

variable {d q r : ℕ} {R : Region.{0} d} {J : Height R} {xs : List SideMorse.Group}

lemma lowest (ord : Ordered J xs) (low : BelowFree xs q) (pos : 0 < count xs q)
    (dim : q+(r+2) = d+1) :
    ∃ W : Window J q (r+1), 0 < W.n ∧ ∀ i,
      count xs i = count W.tail i + (if i = q then W.n else 0) +
        (if i = q+1 then W.m else 0) := by
  obtain ⟨pr,s⟩ := ord
  rcases pr with run|⟨rfl,_⟩
  · cases xs with
    | nil => simp at pos
    | cons x ys =>
      obtain ⟨k,n⟩ := x
      obtain ⟨b,g,L,T⟩ := runsHead run
      have lt : ∀ x ∈ ys, k < x.1 := (List.pairwise_cons.mp s).1
      have pn := Batching.count L
      have h : k = q := by
        rcases lt_trichotomy k q with h|h|h
        · have e := low k h
          simp at e
          omega
        · exact h
        · simp [h.ne,count_vanish q (fun x hx => h.trans (lt x hx))] at pos
      subst k
      obtain ⟨W,wn,_,_,e⟩ := readWindow L T s dim
      refine ⟨W,wn.symm ▸ pn,fun i => ?_⟩
      rcases e with rfl|⟨hm,rfl⟩
      · simp [wn,add_comm,add_left_comm]
      simp [wn,hm,add_comm]
  simp at pos

theorem Positioned.refl (W : Window J q r) : Positioned W W := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Isotopy.stationary J W.b,Equiv.refl _,?_⟩
  intro f p
  exact ⟨⟨_,((layerMarkings W.high).1 _ f.property).2.1 (mem_range_self p)⟩,rfl,rfl⟩

def CanTest (R : Region.{0} d) (q : ℕ) :=
  ∀ {J : Height R} {r : ℕ} (W : Window J q (r+1)),
    ∀ F ∈ W.faces, ∃ K : Height R, ∃ U : Window K q (r+1),
      Prepared W U ∧ Nonempty (Test U F)

theorem step (hd : 6 ≤ d+1) (hq : 1 ≤ q) (bound : q ≤ d+1-4)
    (test : CanTest R q) (ord : Ordered J xs) (low : BelowFree xs q)
    (pos : 0 < count xs q) :
    ∃ K : Height R, ∃ ys, Ordered K ys ∧ BelowFree ys q ∧
      count ys q + 1 = count xs q ∧
      ∀ i, q < i → count ys i = count xs i + if i = q+2 then 1 else 0 := by
  let r := d+1-q-2
  obtain ⟨W,p,c⟩ := lowest ord low pos (r := r) (by dsimp [r]; omega)
  let v : HandleData.Sphere (r+2) := ⟨EuclideanSpace.single 0 (1 : ℝ),by simp⟩
  obtain ⟨fin,card⟩ := freeCount W.low (v,Crossing.disk 0)
  obtain ⟨F,hF⟩ := Set.ncard_pos fin |>.mp (card.symm ▸ p)
  obtain ⟨M,U,thin,⟨T⟩⟩ := test W F hF
  obtain ⟨_,_,K,ys,h,e⟩ := removal T hd hq bound
  obtain ⟨V,⟨_,_,nv,mv,tv,_⟩,_,_,n,m,t,_⟩ := thin
  simp only [n,m,t,nv,mv,tv] at e
  refine ⟨K,ys,h,?_,?_,?_⟩
  · intro i hi
    have z := low i hi
    rw [c] at z
    rw [e]
    simp [hi.ne,show i ≠ q+1 by omega,show i ≠ q+2 by omega] at z ⊢
    exact z
  · rw [e,c]
    simp
    omega
  intro i hi
  rw [e,c]
  simp [hi.ne']

theorem exhaust {J : Height R} {xs : List SideMorse.Group} (hd : 6 ≤ d+1) (hq : 1 ≤ q) (bound : q ≤ d+1-4)
    (test : CanTest R q) (ord : Ordered J xs) (low : BelowFree xs q) :
    ∃ K : Height R, ∃ ys, Ordered K ys ∧ BelowFree ys (q+1) ∧
      ∀ i, q < i → count ys i = count xs i + (if i = q+2 then count xs q else 0) := by
  by_cases pos : 0 < count xs q
  · obtain ⟨K,ys,h,l,e,c⟩ := step hd hq bound test ord low pos
    obtain ⟨M,zs,o,b,g⟩ := exhaust hd hq bound test h l
    refine ⟨M,zs,o,b,fun i hi => ?_⟩
    rw [g i hi,c i hi]
    split <;> omega
  have z : count xs q = 0 := by omega
  refine ⟨J,xs,ord,?_,by simp [z]⟩
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|rfl
  · exact low i a
  exact z
termination_by count xs q
decreasing_by omega

theorem removeWith (high : higherType) : localType := by
  intro d q R J xs hd hq bound conn iso van ord low
  apply exhaust hd hq bound _ ord low
  intro M r W
  rcases eq_or_lt_of_le hq with h|h
  · subst q
    intro F hF
    obtain ⟨K,U,thin,test⟩ := longitude W hd conn iso F hF
    exact ⟨K,U,⟨W,Positioned.refl W,thin⟩,test⟩
  exact high W hd h bound conn iso (van h)

theorem reduceWith (rem : localType) : reduceType := by
  intro d q R J xs hd bound conn iso van ord
  induction q with
  | zero =>
    obtain ⟨K,ys,h,z,_,g⟩ := (TestSphere.zero hd conn ord).2
    refine ⟨K,ys,h,?_,fun i hi => g i (by omega)⟩
    intro i hi
    obtain rfl : i = 0 := by omega
    exact z
  | succ q ih =>
    obtain ⟨K,ys,h,b,c⟩ := ih (by omega) (fun _ => iso (by omega))
      (fun h {_} _ _ p hp i hi => van (by omega) p hp i (by omega))
    obtain ⟨M,zs,o,l,e⟩ := rem hd (by omega) bound conn (iso (by omega)) van h b
    refine ⟨M,zs,o,l,fun i hi => ?_⟩
    rw [e i (by omega),c i (by omega),ite_eq_right (by omega),add_zero]

theorem incoming (h : EquivalentEnd R) : IncomingIso R := by
  obtain ⟨e,he⟩ := h
  refine ⟨e.toFun,funext he,fun x => ?_⟩
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  have b := F.fullyFaithfulFunctor.map_bijective (X := FundamentalGroupoid.mk x)
    (Y := FundamentalGroupoid.mk x)
  constructor
  · intro a c eq
    exact congrArg FundamentalGroup.fromArrow (b.1 (congrArg FundamentalGroup.toArrow eq))
  intro y
  obtain ⟨z,hz⟩ := b.2 y.asHom
  exact ⟨.of z,congrArg FundamentalGroup.fromArrow hz⟩

theorem connected {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : ContinuousMap.HomotopyEquiv X Y) [ConnectedSpace X] : ConnectedSpace Y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  refine connectedSpace_iff_connectedComponent.mpr ⟨e x,eq_univ_of_forall fun y => ?_⟩
  have m : e (e.invFun y) ∈ connectedComponent (e x) :=
    e.toFun.continuous.mapsTo_connectedComponent x (by simp)
  rw [connectedComponent_eq m]
  exact pathComponent_subset_component _ ⟨e.right_inv.some.evalAt y⟩

section
open CategoryTheory HomologicalComplex P202Specs.SingularChains
lemma relativeZero (P : Pair.{0}) (e : ContinuousMap.HomotopyEquiv P.sub P.space)
    (he : ∀ x, e x = x.val) (n : ℤ) : Subsingleton (relativeHomology ℤ ℤ P n) := by
  have eq : P.inclusion = TopCat.ofHom e.toFun := by
    apply ConcreteCategory.hom_ext
    exact fun x => (he x).symm
  let K := ordinaryFunctor ℤ ℤ
  have h := HomologicalComplex.shortExact_of_degreewise_shortExact
    (sequence K P) (P202.RelativeSingularChains.sequence_shortExact K P)
  have qi : QuasiIso (sequence K P).f := by
    change QuasiIso (K.map P.inclusion)
    rw [eq,quasiIso_iff]
    intro j
    rw [quasiIsoAt_iff_isIso_homologyMap]
    exact (P202.PrismHomotopy.homologyIso ℤ ℤ (TopCat.ofHom e.toFun)
      (TopCat.ofHom e.invFun) e.left_inv.some e.right_inv.some j).1
  exact ModuleCat.isZero_iff_subsingleton.mp ((h.acyclic_X₃ qi n).isZero_homology)

open Topology CoveringSpec P202.Topology P202Specs.Topology JointTopology.Homotopy
theorem vanishes (h : EquivalentEnd R) (q : ℕ) : Vanishes R q := by
  obtain ⟨e,he⟩ := h
  intro E _ _ p hp i _
  have emb : IsEmbedding e.toFun := by
    let a : Set.Ico (0:ℝ) R.left.width := ⟨0,le_rfl,R.left.pos⟩
    have eq : ⇑e.toFun = R.left.j ∘ (fun x => (x,a)) :=
      funext fun x => (he x).trans (R.left.base x).symm
    rw [eq]
    exact R.left.product.1.toIsEmbedding.comp
      (IsEmbedding.of_comp (by fun_prop) continuous_fst IsEmbedding.id)
  let P := liftedPair p univ (range R.lo)
  have mem (x : P.sub) : ∃ y, e y = p x.val.val := by
    obtain ⟨y,hy⟩ := (show p x.val.val ∈ range R.lo from x.property)
    exact ⟨y,(he y).trans hy⟩
  choose a ha using mem
  have cp : Continuous p := (covering_to_library hp.1).continuous
  have ca : Continuous a := emb.continuous_iff.mpr (by
    rw [show e.toFun ∘ a = fun x => p x.val.val from funext ha]
    exact cp.comp (continuous_subtype_val.comp continuous_subtype_val))
  let D : P.sub ≃ₜ Pull e.toFun p := {
    toFun x := ⟨(a x,x.val.val),ha x⟩
    invFun z := ⟨⟨z.val.2,mem_univ _⟩,z.val.1,(he z.val.1).symm.trans z.property⟩
    left_inv x := rfl
    right_inv z := Subtype.ext (Prod.ext (emb.injective ((ha _).trans z.property.symm)) rfl)
    continuous_toFun := (ca.prodMk (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun := ((continuous_snd.comp continuous_subtype_val).subtype_mk _).subtype_mk _ }
  let U : E ≃ₜ P.space := {
    toFun x := ⟨x,mem_univ _⟩
    invFun y := y.val
    left_inv _ := rfl
    right_inv _ := rfl
    continuous_toFun := continuous_id.subtype_mk _
    continuous_invFun := continuous_subtype_val }
  obtain ⟨f,hf⟩ := Covering.pullEquivalence e hp.1
  exact relativeZero P ((D.toHomotopyEquiv.trans f).trans U.toHomotopyEquiv)
    (fun x => Subtype.ext (hf (D x))) i
end

lemma positive (pres : Presents J xs) (x : SideMorse.Group) (hx : x ∈ xs) :
    0 < count xs x.1 := by
  rcases pres with h|⟨rfl,_⟩
  · have p := (h.bounds x hx).2
    clear h
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      rw [count_cons]
      rcases List.mem_cons.mp hx with rfl|m
      · simp
        omega
      exact Nat.add_pos_right _ (ih m)
  simp at hx

lemma turnTwice (R : Region.{0} d) : R.reverse.reverse = R := by
  cases R
  simp [Region.reverse]

theorem twoWith (red : reduceType) : twoType := by
  intro d R hd conn left right
  have cw : ConnectedSpace R.W.X := connected left.choose
  have : ConnectedSpace R.reverse.W.X := cw
  have cb : ConnectedSpace R.B.X := connected right.choose.symm
  obtain ⟨J,xs,h⟩ := SideMorse.ordered R
  obtain ⟨K,ys,o,b,_⟩ := red (q := 1) hd (by omega) ⟨cw,conn⟩
    (fun _ => incoming left) (fun a => by omega) h
  have rev := o.1.reverseOrdered o.2
  obtain ⟨M,zs,ord,low,same⟩ := red (R := R.reverse) (q := d+1-4) hd le_rfl ⟨cw,cb⟩
    (fun _ => incoming right) (fun _ => vanishes right _) rev
  have upper (z) (hz : z ∈ zs) : z.1 ≤ d+1-2 := by
    by_contra! high
    have p := positive ord.1 z hz
    rw [same z.1 (by omega)] at p
    have small : ∀ x ∈ ys.reverse.map (dual d), x.1 < z.1 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      have py := positive o.1 y (List.mem_reverse.mp hy)
      have l : 2 ≤ y.1 := by
        by_contra! a
        rw [b y.1 a] at py
        omega
      change d+1-y.1 < z.1
      omega
    generalize ys.reverse.map (dual d) = us at small p
    suffices count us z.1 = 0 by omega
    clear p
    induction us with
    | nil => rfl
    | cons x u ih =>
      rw [count_cons,ite_eq_right (small x (by simp)).ne',
        ih (fun a ha => small a (by simp [ha])),zero_add]
  have result : ∃ J : Height R.reverse.reverse, ∃ xs, Ordered J xs ∧
      ∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3 := by
    refine ⟨_,_,ord.1.reverseOrdered ord.2,?_⟩
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    have mem := List.mem_reverse.mp hz
    have hi := upper z mem
    have lo : d+1-4 < z.1 := by
      by_contra! a
      have p := positive ord.1 z mem
      rw [low _ (by omega)] at p
      omega
    simp only [dual]
    omega
  rw [turnTwice] at result
  exact result

theorem removeOne (hd : 6 ≤ d+1) (conn : ConnectedEnds R) (iso : IncomingIso R)
    (ord : Ordered J xs) (low : BelowFree xs 1) :
    ∃ K : Height R, ∃ ys, Ordered K ys ∧ BelowFree ys 2 ∧
      ∀ i, 1 < i → count ys i = count xs i + (if i = 3 then count xs 1 else 0) :=
  exhaust hd le_rfl (by omega) (fun W F hF => by
    obtain ⟨K,U,thin,test⟩ := longitude W hd conn iso F hF
    exact ⟨K,U,⟨W,Positioned.refl W,thin⟩,test⟩) ord low

open JointTopology.HandleData JointTopology.MorseData Topology
open TestSphere.Upper in
theorem middleInjection (W : Window J q (r+1)) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (x : level J.h W.b) : Function.Injective (FundamentalGroup.map (inclMap _) x) := by
  have h : Push J W.b W.c := by
    rcases layerBatch W.high with ⟨_,e,_⟩|b
    · rw [e]
      exact Push.refl _ _
    exact batchPush b (by omega)
  have later := laterPush W.later (fun i hi => by have := W.large i hi; omega)
  exact inject (replaceOfPush (h.trans later) (reversePush W.low (by omega))) x

/-- A parametrized core bounds in W even if the marked foot was
transported through earlier pieces of its batch. -/
theorem footNull {j n : ℕ} {a b : ℝ} {g A B} (L : Layer J q j a b n g A B)
    (F : Sheet R q j) (hF : F ∈ A) :
    ∃ x : R.W.X, ContinuousMap.Homotopic
      (⟨axis F,axisContinuous ((layerMarkings L).1 F hF)⟩ : C(Sphere q,R.W.X))
      (ContinuousMap.const _ x) := by
  obtain ⟨K,t,P,_,eq,_⟩ := exposeFoot L F hF
  let u (p : unitInterval × Sphere q) : QuadraticData.block q j P.size :=
    ⟨((1-p.1.val) • p.2.val,0),by
      simp only [QuadraticData.block,mem_ofPred_eq,QuadraticData.f,QuadraticData.r,
        mem_Icc,norm_zero,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr p.1.property.2),
        p.2.property]
      constructor
      · constructor <;> nlinarith [p.1.property.1,p.1.property.2]
      nlinarith [P.pos]⟩
  let z : QuadraticData.block q j P.size :=
    ⟨0, by simp [QuadraticData.block,QuadraticData.f,QuadraticData.r,P.pos.le]⟩
  refine ⟨P.inner z,⟨⟨⟨P.inner ∘ u,P.emb.continuous.comp (by unfold u HandleData.V; fun_prop)⟩,?_,?_⟩⟩⟩
  · intro s
    obtain ⟨v,hv,e⟩ := P.low (s,Crossing.disk 0)
    change P.inner (u (0,s)) = F (s,Crossing.disk 0)
    rw [← eq,← e]
    apply congrArg P.inner
    apply Subtype.ext
    simp [u,hv,QuadraticData.bottom,Crossing.disk]
  intro s
  change P.inner (u (1,s)) = P.inner z
  exact congrArg P.inner (Subtype.ext (by simp [u,z]))

/-- In particular for q = 2, the attaching circle is already null
in the incoming end, by injectivity there. -/
theorem oldLoop (W : Window J q (r+1)) (iso : IncomingIso R)
    (F : Sheet R q (r+2)) (hF : F ∈ W.feet) :
    ∃ a : C(Sphere q,R.A.X), (∀ s, R.lo (a s) = axis F s) ∧
      ∀ s (p : Path s s), (p.map a.continuous).Homotopic (Path.refl (a s)) := by
  obtain ⟨i,hi,bi⟩ := iso
  have mark := (layerMarkings W.low).1 F hF
  have emb : IsEmbedding R.lo := by
    rw [show R.lo = R.left.j ∘ (fun x => (x,⟨0,le_rfl,R.left.pos⟩)) from
      funext fun x => (R.left.base x).symm]
    exact R.left.product.1.toIsEmbedding.comp
      (IsEmbedding.of_comp (g := Prod.fst) (continuous_id.prodMk continuous_const)
        continuous_fst IsEmbedding.id)
  have fits (s : Sphere q) : axis F s ∈ range R.lo := by
    rw [← J.bottom]
    exact mark.2.1 (mem_range_self _)
  choose a ha using fits
  have ca : Continuous a := emb.continuous_iff.mpr (by
    rw [show R.lo ∘ a = axis F from funext ha]
    exact axisContinuous mark)
  let f : C(Sphere q,R.A.X) := ⟨a,ca⟩
  obtain ⟨x,h⟩ := footNull W.low F hF
  have e : i.comp f = (⟨axis F,axisContinuous mark⟩ : C(Sphere q,R.W.X)) :=
    ContinuousMap.ext fun s => (congrFun hi (a s)).trans (ha s)
  rw [← e] at h
  refine ⟨f,ha,fun s p => reflectNull i (bi _).1 _ ?_⟩
  exact moveNull h.some.symm p (Path.Homotopic.refl _)

section
open HandleHomology JointTopology.Surgery.SDeckHomology.Spec

/-- Convert the actual surjection into coefficients of the upper
attaching classes in the left deck-module convention. -/
theorem coefficients {B E : Type} [TopologicalSpace B] [TopologicalSpace E]
    (P : Presentation B) (p : E → B) (e : Evidence P p)
    (onto : Function.Surjective (boundary P p e q))
    (m : Module (MonoidAlgebra ℤ (deckGroup p)) (C P p (q+1)))
    (act : ∀ a (x : C P p (q+1)), a • x =
      (rep (action p (MonoidHom.id _) (P.F (q+2)) (P.F (q+1))) (↑(q+1 : ℕ))).asAlgebraHom a x)
    (b : Module.Basis (Fin (P.count (q+1))) (MonoidAlgebra ℤ (deckGroup p)) (C P p (q+1)))
    (x : C P p q) :
    ∃ c : Fin (P.count (q+1)) → MonoidAlgebra ℤ (deckGroup p),
      x = ∑ i, (rep (action p (MonoidHom.id _) (P.F (q+1)) (P.F q)) q).asAlgebraHom
        (c i) (boundary P p e q (b i)) := by
  obtain ⟨y,rfl⟩ := onto x
  refine ⟨b.repr y,?_⟩
  conv_lhs => arg 2; rw [← b.sum_repr y]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [act]
  exact boundaryLinear P p e q _ _
end

open LayerPair (Incidences pairOrSingle)

section
variable {X L : Type*} [DecidableEq X] [DecidableEq L]
    (label : X → L) (sign : X → ℤ)

theorem cancelInduction (target : L) (P : Finset X → Prop)
    (single : ∀ x, label x = target → sign x = 1 → P {x})
    (stepPair : ∀ s x y, x ∈ s → y ∈ s → x ≠ y → label x = label y →
      sign x = -sign y → P ((s.erase x).erase y) → P s)
    (s : Finset X) (unit : ∀ x ∈ s, sign x = 1 ∨ sign x = -1)
    (h : Incidences label sign s target) : P s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases pairOrSingle label sign s target unit h with ⟨x,rfl,a,b⟩|⟨x,hx,y,hy,ne,a,b⟩
    · exact single x a b
    apply stepPair s x y hx hy ne a b
    apply ih _ (lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset hx))
    · exact fun z hz => unit z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz))
    intro l
    have eq := h l
    rw [← Finset.add_sum_erase _ _ hx,← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨ne.symm,hy⟩),← add_assoc,a,b] at eq
    by_cases e : label y = l <;> simpa [e] using eq
end

/-- The entire disk chart, not only the boundary parametrization, is
transported by an isotopy in the surgered level. -/
theorem testAfterIsotopy {W : Window J q (r+1)} {F : Sheet R (r+2) q}
    (chosen : F ∈ W.faces) (S : Sheet R (q+1) (r+1)) (once : Cross F S)
    (misses : ∀ G ∈ W.faces, G ≠ F → Disjoint (range (axis G)) (range (axis S)))
    {φ : V (q+1) × V r → level J.h W.c}
    (chart : openProduct (ambient id) (plotsOn R _) φ)
    (I : Isotopy J W.c)
    (transport : Through W.upper (axis S) (fun s => (I.move (φ (s.val,0),1)).val)) :
    Nonempty (Test W F) := by
  obtain ⟨g,cg,hg⟩ := I.carries 1
  apply testFromChart (φ := g ∘ φ) chosen S once misses
  · refine ⟨g.isOpenEmbedding.comp chart.1,?_⟩
    intro z n U f x hx
    exact (chart.2 z n U f x hx).trans (cg.1 _ n U (φ ∘ f) x (congrArg φ hx))
  intro s
  simp only [Function.comp_apply,hg]
  exact transport s

/-- Assemble the target from the higher test-sphere construction. -/
theorem assemble (h : higherType) : localType ∧ reduceType ∧ twoType :=
  ⟨removeWith h,reduceWith (removeWith h),twoWith (reduceWith (removeWith h))⟩

section
open scoped Manifold ContDiff
open IndexGeometry.GEO12

/-- Read the local Whitney conclusion globally on the actual parametrized
sphere. Away from the compact support even the germs are unchanged. -/
theorem movePair {L : Manifold} {k : ℕ} {A : Belt.Sphere L q} {B : Belt.Sphere L k}
    {avoid : Set L} {x y : L} (rem : Belt.Removal A B avoid x y) :
    ∃ (Φ Ψ : ℝ × L → L) (K : Set L),
      IsCompact K ∧ Disjoint K avoid ∧ K ⊆ L.model.interior L ∧
      ContMDiff (𝓘(ℝ,ℝ).prod L.model) L.model ∞ Φ ∧
      ContMDiff (𝓘(ℝ,ℝ).prod L.model) L.model ∞ Ψ ∧
      (∀ z, Φ (0,z) = z) ∧
      (∀ t ∈ Icc (0:ℝ) 1, (∀ z, Ψ (t,Φ (t,z)) = z ∧ Φ (t,Ψ (t,z)) = z) ∧
        ∀ z ∉ K, Φ (t,z) = z) ∧
      (∀ u, Φ (1,A.incl u) ∈ range B.incl ↔
        A.incl u ∈ range B.incl ∧ A.incl u ≠ x ∧ A.incl u ≠ y) ∧
      (∀ u, A.incl u ∈ range B.incl → A.incl u ≠ x → A.incl u ≠ y → A.incl u ∉ K) ∧
      ∀ t ∈ Icc (0:ℝ) 1, ∀ z, ∀ w ∈ avoid, Φ (t,z) = w ↔ z = w := by
  obtain ⟨D,a,b,U,clean,apart,hx,hy,ha,hb,e,straight,Φ,Ψ,K,_,_,compact,sub,
    smooth,inv,_,_,_,start,disj,move⟩ := rem
  have ku : K ⊆ U := sub.trans straight.2.2.1
  obtain ⟨_,_,_,_,_,inside,interior,edges⟩ := clean
  have points : U ∩ range A.incl ∩ range B.incl = {x,y} := by
    have h : U ∩ range A.incl ∩ range B.incl = U ∩ a.points ∩ b.points := by
      ext z
      simp only [mem_inter_iff]
      have ea := Set.ext_iff.mp ha z
      have eb := Set.ext_iff.mp hb z
      simp only [mem_inter_iff] at ea eb
      tauto
    rw [h,edges]
    simp [image_insert_eq,hx,hy]
  have ax : x ∈ U := (show x ∈ U ∩ range A.incl ∩ range B.incl by rw [points]; simp).1.1
  have ay : y ∈ U := (show y ∈ U ∩ range A.incl ∩ range B.incl by rw [points]; simp).1.1
  have out (u) (m : A.incl u ∈ range B.incl) (l : A.incl u ≠ x) (r : A.incl u ≠ y) :
      A.incl u ∉ U := by
    intro h
    have i : A.incl u ∈ U ∩ range A.incl ∩ range B.incl := ⟨⟨h,mem_range_self _⟩,m⟩
    rw [points] at i
    exact (mem_insert_iff.mp i).elim l r
  have last := move 1 (by simp)
  refine ⟨Φ,Ψ,K,compact,apart.mono_left ku,ku.trans interior,smooth,inv,start,
    fun t ht => ⟨(move t ht).1,(move t ht).2.1⟩,?_,
    fun u m l r h => out u m l r (ku h),?_⟩
  · intro u
    by_cases hu : A.incl u ∈ U
    · have z : Φ (1,A.incl u) ∈ U := by
        by_contra h
        have fixed := last.2.1 _ (mt (@ku _) h)
        have eq := congrArg (fun p => Ψ (1,p)) fixed
        change Ψ (1,Φ (1,Φ (1,A.incl u))) = Ψ (1,Φ (1,A.incl u)) at eq
        rw [(last.1 _).1,(last.1 _).1] at eq
        exact h (eq.symm ▸ hu)
      constructor
      · intro m
        have i : A.incl u ∈ U ∩ a.points := ha ▸ (show A.incl u ∈ U ∩ range A.incl from
          ⟨hu,mem_range_self _⟩)
        have j : Φ (1,A.incl u) ∈ U ∩ b.points := by rw [← hb]; exact ⟨z,m⟩
        exact False.elim (Set.disjoint_left.mp disj ⟨_,i.2,rfl⟩ j)
      exact fun ⟨m,l,r⟩ => (out u m l r hu).elim
    rw [last.2.1 _ (fun h => hu (ku h))]
    exact ⟨fun m => ⟨m,fun eq => hu (eq.symm ▸ ax),fun eq => hu (eq.symm ▸ ay)⟩,And.left⟩
  intro t ht z w hw
  have mt' := move t ht
  have fw := mt'.2.1 w (fun h => Set.disjoint_left.mp apart (ku h) hw)
  refine ⟨fun h => ?_,fun h => h.symm ▸ fw⟩
  have eq := congrArg (fun p => Ψ (t,p)) (h.trans fw.symm)
  change Ψ (t,Φ (t,z)) = Ψ (t,Φ (t,w)) at eq
  rwa [(mt'.1 _).1,(mt'.1 _).1] at eq

end

namespace Exterior
open TestSphere.Upper
variable {k j n : ℕ} {a b : ℝ} {g : Rel R} {A : Set (Sheet R k j)} {B : Set (Sheet R j k)}

def inside (F : Sheet R k j) : Set R.W.X := F '' {p | ‖p.2.val‖ < 1}
def shell (S : Set R.W.X) (A : Set (Sheet R k j)) : Set R.W.X :=
  {x | x ∈ S ∧ ∀ F ∈ A, x ∉ inside F}

/-- The closed exterior includes the common rim, so that a disk
pushed radially out to that rim can be transported across the layer. -/
structure Passage (g : Rel R) (S T : Set R.W.X) where
  G : Rel R
  extendsGraph : ∀ x y, g x y → G x y
  domain : ∀ x, (∃ y, G x y) ↔ x ∈ S
  codomain : ∀ y, (∃ x, G x y) ↔ y ∈ T
  forward : ∀ x y z, G x y → G x z → y = z
  back : ∀ x y z, G x z → G y z → x = y
  down : ∀ {X : Type} [TopologicalSpace X] (f h : X → R.W.X),
    Through G f h → Continuous h → Continuous f
  up : ∀ {X : Type} [TopologicalSpace X] (f : C(X,R.W.X)) (h : X → R.W.X),
    Through G f h → ∃ ch : Continuous h, f.Homotopic ⟨h,ch⟩

lemma singlePass (P : Piece J a b k j) :
    Nonempty (Passage P.graph (shell (level J.h a) {P.foot})
      (shell (level J.h b) {P.free})) := by
  let G : Rel R := fun x y => ∃ w : P.lower, w.val = x ∧ P.finish w = y
  refine ⟨⟨G,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · rintro x y ⟨_,_,z,hz,ht,e⟩
    exact ⟨z.1,hz,(congrArg P.outer (show (z.1,Exchange.last P) = z from Prod.ext rfl (Subtype.ext ht.symm))).trans e⟩
  · intro x
    constructor
    · rintro ⟨_,z,rfl,rfl⟩
      exact ⟨z.property.1,by simpa [inside] using z.property.2⟩
    intro h
    exact ⟨_,⟨x,h.1,h.2 _ rfl⟩,rfl,rfl⟩
  · intro y
    constructor
    · rintro ⟨_,z,rfl,rfl⟩
      exact ⟨(P.finish_mem z).1,by simpa [inside] using (P.finish_mem z).2⟩
    intro h
    obtain ⟨z,hz⟩ := P.finish_surj ⟨y,h.1,h.2 _ rfl⟩
    exact ⟨_,z,rfl,hz⟩
  · rintro x y z ⟨w,rfl,rfl⟩ ⟨v,e,rfl⟩
    exact congrArg P.finish (Subtype.ext e.symm)
  · rintro x y z ⟨w,rfl,rfl⟩ ⟨v,rfl,e⟩
    exact congrArg Subtype.val (P.rebase.injective (Subtype.ext e.symm))
  · intro X _ f h m ch
    choose w ew eq using m
    have c : Continuous w := P.rebase.isEmbedding.continuous_iff.mpr
      (continuous_induced_rng.mpr (ch.congr fun x => (eq x).symm))
    exact c.subtype_val.congr ew
  intro X _ f h m
  choose w ew eq using m
  have c : Continuous w := continuous_induced_rng.mpr (f.continuous.congr fun x => (ew x).symm)
  let lo : Icc a b := ⟨a,le_rfl,P.interval.2.1.le⟩
  let hi := Exchange.last P
  refine ⟨(P.exterior.1.continuous.comp (c.prodMk (continuous_const (y := hi)))).congr eq,
    ⟨⟨⟨fun p => P.outer (w p.2,Icc.convexComb lo hi p.1),?_⟩,?_,?_⟩⟩⟩
  · exact P.exterior.1.continuous.comp ((c.comp continuous_snd).prodMk
      ((Icc.continuous_convexComb lo hi).comp continuous_fst))
  · intro x
    change P.outer (w x,Icc.convexComb lo hi 0) = f x
    rw [Icc.convexComb_zero]
    exact (P.start _ rfl).trans (ew x)
  intro x
  change P.outer (w x,Icc.convexComb lo hi 1) = h x
  rw [Icc.convexComb_one]
  exact eq x

def outside (S : Set R.W.X) (A : Set (Sheet R k j)) (D : Set (Wall k j)) :=
  {x | x ∈ S ∧ ∀ F ∈ A, x ∉ F '' D}

lemma passageFor (lo : Set (Wall k j)) (hi : Set (Wall j k))
    (onePass : ∀ {s t : ℝ} (P : Piece J s t k j),
      Nonempty (Passage (R := R) P.graph (outside (level J.h s) {P.foot} lo)
        (outside (level J.h t) {P.free} hi))) (L : Layer J k j a b n g A B) :
    Nonempty (Passage (R := R) g (outside (level J.h a) A lo) (outside (level J.h b) B hi)) := by
  induction L with
  | empty a =>
    refine ⟨⟨fun x y => x ∈ level J.h a ∧ x = y,fun _ _ h => h,?_,?_,
      fun _ _ _ h e => h.2.symm.trans e.2,fun _ _ _ h e => h.2.trans e.2.symm,?_,?_⟩⟩
    · simp [outside]
    · simp [outside]
    · intro X _ f h m c
      exact c.congr fun x => (m x).2.symm
    intro X _ f h m
    rw [show h = ⇑f from funext fun x => (m x).2.symm]
    exact ⟨f.continuous,.refl f⟩
  | one P => exact onePass P
  | @join a b c n m g h A B D E L T apart l t =>
    obtain ⟨U⟩ := l
    obtain ⟨V⟩ := t
    refine ⟨⟨fun x z => ∃ y, U.G x y ∧ V.G y z,?_,?_,?_,?_,?_,?_,?_⟩⟩
    · rintro x z ⟨y,l,r⟩
      exact ⟨y,U.extendsGraph _ _ l,V.extendsGraph _ _ r⟩
    · intro x
      constructor
      · rintro ⟨z,y,u,v⟩
        have hx := (U.domain x).mp ⟨_,u⟩
        have hy := (V.domain y).mp ⟨_,v⟩
        refine ⟨hx.1,?_⟩
        rintro F (hf|⟨G,hg,pass⟩)
        · exact hx.2 _ hf
        rintro ⟨p,hp,rfl⟩
        exact hy.2 G hg ⟨p,hp,U.forward _ _ _ (U.extendsGraph _ _ (pass p)) u⟩
      intro hx
      obtain ⟨y,u⟩ := (U.domain x).mpr ⟨hx.1,fun F hF => hx.2 F (.inl hF)⟩
      have hy : y ∈ outside (level J.h b) D lo := by
        refine ⟨((U.codomain y).mp ⟨_,u⟩).1,?_⟩
        rintro F hF ⟨p,hp,rfl⟩
        have pre (w) : ∃ z, g z (F w) :=
          (apart _ (footOutside T F hF w).1).resolve_right (footOutside T F hF w).2
        choose G pass using pre
        exact hx.2 G (.inr ⟨F,hF,pass⟩) ⟨p,hp,U.back _ _ _ (U.extendsGraph _ _ (pass p)) u⟩
      obtain ⟨z,v⟩ := (V.domain y).mpr hy
      exact ⟨z,y,u,v⟩
    · intro z
      constructor
      · rintro ⟨x,y,u,v⟩
        have hy := (U.codomain y).mp ⟨_,u⟩
        have hz := (V.codomain z).mp ⟨_,v⟩
        refine ⟨hz.1,?_⟩
        rintro F (hf|⟨G,hg,pass⟩)
        · exact hz.2 _ hf
        rintro ⟨p,hp,rfl⟩
        exact hy.2 G hg ⟨p,hp,V.back _ _ _ (V.extendsGraph _ _ (pass p)) v⟩
      intro hz
      obtain ⟨y,v⟩ := (V.codomain z).mpr ⟨hz.1,fun F hF => hz.2 F (.inl hF)⟩
      have hy : y ∈ outside (level J.h b) B hi := by
        refine ⟨((V.domain y).mp ⟨_,v⟩).1,?_⟩
        rintro F hF ⟨p,hp,rfl⟩
        have post (w) : ∃ z, h (F w) z :=
          (apart _ (freeOutside L F hF w).1).resolve_left (freeOutside L F hF w).2
        choose G pass using post
        exact hz.2 G (.inr ⟨F,hF,pass⟩) ⟨p,hp,V.forward _ _ _ (V.extendsGraph _ _ (pass p)) v⟩
      obtain ⟨x,u⟩ := (U.codomain y).mpr hy
      exact ⟨x,y,u,v⟩
    · rintro x y z ⟨a,u,v⟩ ⟨b,s,t⟩
      obtain rfl := U.forward _ _ _ u s
      exact V.forward _ _ _ v t
    · rintro x y z ⟨a,u,v⟩ ⟨b,s,t⟩
      obtain rfl := V.back _ _ _ v t
      exact U.back _ _ _ u s
    · intro X _ f k m ck
      unfold Through at m
      choose y hy using m
      exact U.down f y (fun x => (hy x).1) (V.down y k (fun x => (hy x).2) ck)
    intro X _ f k m
    unfold Through at m
    choose y hy using m
    obtain ⟨cy,p⟩ := U.up f y (fun x => (hy x).1)
    obtain ⟨ck,t⟩ := V.up ⟨y,cy⟩ k (fun x => (hy x).2)
    exact ⟨ck,p.trans t⟩

lemma passage (L : Layer J k j a b n g A B) :
    Nonempty (Passage (R := R) g (shell (level J.h a) A) (shell (level J.h b) B)) := by
  exact passageFor {p | ‖p.2.val‖ < 1} {p | ‖p.2.val‖ < 1} (fun P => singlePass P) L

theorem comparison {S T : Set R.W.X} (U : Passage (R := R) g S T) :
    ∃ e : T ≃ₜ S, (inclMap T).Homotopic ((inclMap S).comp ⟨e,e.continuous⟩) := by
  choose f hf using fun x : S => (U.domain x.val).mpr x.property
  choose h hh using fun y : T => (U.codomain y.val).mpr y.property
  have ch := U.down h Subtype.val hh continuous_subtype_val
  obtain ⟨cf,_⟩ := U.up (inclMap S) f hf
  let e : T ≃ₜ S := {
    toFun y := ⟨h y,(U.domain _).mp ⟨_,hh y⟩⟩
    invFun x := ⟨f x,(U.codomain _).mp ⟨_,hf x⟩⟩
    left_inv y := Subtype.ext (U.forward _ _ _ (hf _) (hh y))
    right_inv x := Subtype.ext (U.back _ _ _ (hh _) (hf x))
    continuous_toFun := ch.subtype_mk _
    continuous_invFun := cf.subtype_mk _ }
  exact ⟨e,(U.up ((inclMap S).comp ⟨e,e.continuous⟩) Subtype.val hh).choose_spec.symm⟩

def Pushes {X : Type} [TopologicalSpace X] (S T : Set X) : Prop :=
  T ⊆ S ∧ ∀ f : Square → X, Continuous f → (∀ x, f x ∈ S) →
    ∃ H : unitInterval × Square → X, Continuous H ∧ (∀ z, H z ∈ S) ∧
      (∀ x, H (0,x) = f x) ∧ (∀ x, H (1,x) ∈ T) ∧
      ∀ x, f x ∈ T → ∀ t, H (t,x) = f x

section
variable {X : Type} [TopologicalSpace X] {S T U : Set X}

lemma Pushes.refl (S : Set X) : Pushes S S :=
  ⟨Subset.rfl,fun f c m => ⟨fun z => f z.2,c.comp continuous_snd,
    fun _ => m _,fun _ => rfl,m,fun _ _ _ => rfl⟩⟩

lemma Pushes.trans (h : Pushes S T) (k : Pushes T U) : Pushes S U := by
  refine ⟨k.1.trans h.1,fun f c m => ?_⟩
  obtain ⟨F,cF,mF,sF,eF,rF⟩ := h.2 f c m
  obtain ⟨G,cG,mG,sG,eG,rG⟩ := k.2 (fun x => F (1,x))
    (cF.comp (continuous_const.prodMk continuous_id)) eF
  let f₀ : C(Square,S) := ⟨fun x => ⟨f x,m x⟩,c.subtype_mk _⟩
  let f₁ : C(Square,S) := ⟨fun x => ⟨F (1,x),mF _⟩,
    (cF.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let f₂ : C(Square,S) := ⟨fun x => ⟨G (1,x),h.1 (mG _)⟩,
    (cG.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let A : f₀.HomotopyRel f₁ (f ⁻¹' U) :=
    ⟨⟨⟨fun z => ⟨F z,mF z⟩,cF.subtype_mk _⟩,fun x => Subtype.ext (sF x),fun _ => rfl⟩,
      fun t x hx => Subtype.ext (rF x (k.1 hx) t)⟩
  let B : f₁.HomotopyRel f₂ (f ⁻¹' U) :=
    ⟨⟨⟨fun z => ⟨G z,h.1 (mG z)⟩,cG.subtype_mk _⟩,fun x => Subtype.ext (sG x),fun _ => rfl⟩,
      fun t x hx => Subtype.ext (rG x (by rw [rF x (k.1 hx)]; exact hx) t)⟩
  let J := A.trans B
  refine ⟨fun z => (J z).val,J.continuous.subtype_val,fun z => (J z).property,
    fun x => congrArg Subtype.val (J.apply_zero x),?_,
    fun x hx t => congrArg Subtype.val (J.eq_fst t hx)⟩
  intro x
  change (J (1,x)).val ∈ U
  rw [J.apply_one]
  exact eG x

def subMap (h : T ⊆ S) : C(T,S) :=
  ⟨fun x => ⟨x.val,h x.property⟩,continuous_subtype_val.subtype_mk _⟩

theorem Pushes.loops (h : Pushes S T) : Belt.IsoOnLoops (subMap h.1) := by
  let i := subMap h.1
  intro x
  constructor
  · suffices aux : ∀ p q : Path.Homotopic.Quotient x x,
        FundamentalGroup.map i x (FundamentalGroup.fromPath p) =
        FundamentalGroup.map i x (FundamentalGroup.fromPath q) → p = q from
      fun p q e => congrArg FundamentalGroup.fromPath (aux p.toPath q.toPath e)
    intro p q
    induction p,q using Path.Homotopic.Quotient.ind₂ with
    | mk p q =>
      intro e
      obtain ⟨F⟩ : (p.map i.continuous).Homotopic (q.map i.continuous) :=
        Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath e)
      obtain ⟨H,c,_,_,m,r⟩ := h.2 (fun z => (F z).val) F.continuous.subtype_val
        (fun z => (F z).property)
      have fix (z : Square) (y : T) (hy : F z = i y) : H (1,z) = y.val := by
        have eq : (F z).val = y.val := congrArg Subtype.val hy
        exact (r z (eq.symm ▸ y.property) 1).trans eq
      apply Path.Homotopic.Quotient.eq.mpr
      refine ⟨{ toFun := fun z => ⟨H (1,z),m z⟩
                continuous_toFun := (c.comp (continuous_const.prodMk continuous_id)).subtype_mk _
                map_zero_left := fun t => Subtype.ext (fix _ (p t) (F.apply_zero t))
                map_one_left := fun t => Subtype.ext (fix _ (q t) (F.apply_one t))
                prop' := fun t y hy => Subtype.ext (fix _ (p y) (F.eq_fst t hy)) }⟩
  suffices aux : ∀ p : Path (i x) (i x), ∃ q : Path x x, (q.map i.continuous).Homotopic p by
    intro a
    obtain ⟨p,hp⟩ := Quotient.exists_rep a.toPath
    obtain ⟨q,hq⟩ := aux p
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q),?_⟩
    exact congrArg FundamentalGroup.fromPath ((Path.Homotopic.Quotient.eq.mpr hq).trans hp)
  intro p
  obtain ⟨H,c,m,s,e,r⟩ := h.2 (fun z => (p z.2).val)
    (p.continuous.subtype_val.comp continuous_snd) (fun z => (p z.2).property)
  have fix (u : unitInterval) (hu : p u = i x) (t : unitInterval) : H (t,0,u) = x.val := by
    have eq : (p u).val = x.val := congrArg Subtype.val hu
    exact (r (0,u) (eq.symm ▸ x.property) t).trans eq
  let q : Path x x := ⟨⟨fun u => ⟨H (1,0,u),e _⟩,
    (c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      Subtype.ext (fix _ p.source _),Subtype.ext (fix _ p.target _)⟩
  refine ⟨q,Path.Homotopic.symm ⟨{
                                  toFun := fun z => ⟨H (z.1,0,z.2),m _⟩
                                  continuous_toFun := (c.comp (continuous_fst.prodMk
                                    (continuous_const.prodMk continuous_snd))).subtype_mk _
                                  map_zero_left := fun u => Subtype.ext (s _)
                                  map_one_left := fun _ => rfl
                                  prop' := ?_ }⟩⟩
  rintro t u (rfl|hu)
  · exact Subtype.ext ((fix _ p.source t).trans (congrArg Subtype.val p.source.symm))
  obtain rfl : u = 1 := hu
  exact Subtype.ext ((fix _ p.target t).trans (congrArg Subtype.val p.target.symm))

end

open scoped unitInterval
def blend (t : I) (v : Disk j) (w : Sphere j) : Disk j :=
  ⟨(1-t.val) • v.val + t.val • w.val,by
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.property.2),
      Real.norm_of_nonneg t.property.1,w.property,mul_one]
    nlinarith [mul_le_of_le_one_right (sub_nonneg.mpr t.property.2) v.property]⟩

lemma blendRadial (v : Disk j) (nz : v.val ≠ 0) (t : I) (w : Sphere j)
    (eq : w.val = ‖v.val‖⁻¹ • v.val) : (blend t v w).val ≠ 0 := by
  have h := norm_pos_iff.mpr nz
  have ht : 0 < 1-t.val+t.val*‖v.val‖⁻¹ := by
    rcases t.property.1.eq_or_lt with e|e
    · rw [← e]; norm_num
    exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.property.2) (mul_pos e (inv_pos.mpr h))
  change (1-t.val) • v.val + t.val • w.val ≠ 0
  rw [eq,smul_smul,← add_smul]
  exact smul_ne_zero ht.ne' nz

/-- The only dimension bound in the square replacement is on the old
normal disk. On the free face a nonzero disk coordinate suffices. -/
lemma directions {D : Set Square} (cl : IsClosed D) (v : D → Disk j) (cv : Continuous v)
    (alt : 3 ≤ j ∨ ∀ z, (v z).val ≠ 0) :
    ∃ w : D → Sphere j, Continuous w ∧
      (∀ z, ‖(v z).val‖ = 1 → (w z).val = (v z).val) ∧
      ((∀ z, (v z).val ≠ 0) → ∀ z t, (blend t (v z) (w z)).val ≠ 0) := by
  by_cases nz : ∀ z, (v z).val ≠ 0
  · let w (z : D) : Sphere j := ⟨‖(v z).val‖⁻¹ • (v z).val,by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (nz z))]⟩
    refine ⟨w,continuous_induced_rng.mpr ((cv.subtype_val.norm.inv₀
      (fun z => norm_ne_zero_iff.mpr (nz z))).smul cv.subtype_val),?_,
      fun _ z t => blendRadial (v z) (nz z) t (w z) rfl⟩
    intro z e
    simp [w,e]
  let U := {x : D | ‖(v x).val‖ = 1}
  have cu : IsClosed U := isClosed_eq cv.subtype_val.norm continuous_const
  let S : Set Square := Subtype.val '' U
  have cs : IsClosed S := cl.isClosedEmbedding_subtypeVal.isClosedMap U cu
  have mem (x : S) : x.val ∈ D := by
    obtain ⟨z,_,e⟩ := x.property
    exact e ▸ z.property
  let i : S → D := fun x => ⟨x.val,mem x⟩
  have ci : Continuous i := continuous_subtype_val.subtype_mk _
  have norm (x : S) : ‖(v (i x)).val‖ = 1 := by
    obtain ⟨z,hz,e⟩ := x.property
    rwa [show i x = z from Subtype.ext e.symm]
  obtain ⟨w,cw,hw⟩ := extendSphere cs (alt.resolve_right nz)
    (fun x => ⟨(v (i x)).val,norm x⟩) ((cv.comp ci).subtype_val.subtype_mk _)
  exact ⟨w ∘ Subtype.val,cw.comp continuous_subtype_val,
    fun z h => congrArg Subtype.val (hw ⟨z.val,z,h,rfl⟩),fun h => (nz h).elim⟩

lemma pushWall {S : Set R.W.X} (F : Sheet R k j) (emb : IsEmbedding F)
    (rel : ∃ T : Set R.W.X, S ⊆ T ∧ IsClosed (T \ inside F))
    (keep : ∀ p, p.2.val ≠ 0 → F p ∈ S)
    (alt : (3 ≤ j ∧ range F ⊆ S) ∨ Disjoint S (range (axis F))) :
    Pushes S (S \ inside F) := by
  classical
  have := R.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere k) := Surgery.Radial.sphereCompact
  have : CompactSpace (Disk j) := Surgery.Radial.ballCompact
  obtain ⟨T,st,ct⟩ := rel
  refine ⟨sdiff_subset,fun f c m => ?_⟩
  let D := f ⁻¹' range F
  have cd : IsClosed D := (isCompact_range emb.continuous).isClosed.preimage c
  choose p hp using fun z : D => (show f z ∈ range F from z.property)
  have cp : Continuous p := emb.continuous_iff.mpr
    ((c.comp continuous_subtype_val).congr fun z => (hp z).symm)
  have nz (h : Disjoint S (range (axis F))) (x : D) : (p x).2.val ≠ 0 := by
    intro eq
    have e : (p x).2 = Crossing.disk 0 := Subtype.ext (by simp [eq,Crossing.disk])
    exact Set.disjoint_left.mp h (m x)
      ⟨(p x).1,(congrArg F (show ((p x).1,Crossing.disk 0) = p x from Prod.ext rfl e.symm)).trans (hp x)⟩
  obtain ⟨w,cw,ew,rad⟩ := directions cd (fun x => (p x).2) cp.snd (alt.imp And.left nz)
  let v (t : I) (x : D) := ((p x).1,blend t (p x).2 (w x))
  let H (z : I × Square) := if h : z.2 ∈ D then F (v z.1 ⟨z.2,h⟩) else f z.2
  have inD (t : I) (x : D) : H (t,x.val) = F (v t x) := dite_eq_left x.property
  have fix (x : Square) (h : f x ∉ inside F) (t : I) : H (t,x) = f x := by
    by_cases hx : x ∈ D
    · let z : D := ⟨x,hx⟩
      have en : ‖(p z).2.val‖ = 1 :=
        le_antisymm (p z).2.property (le_of_not_gt fun l => h ⟨p z,l,hp z⟩)
      have e : v t z = p z := by
        refine Prod.ext rfl (Subtype.ext ?_)
        change (1-t.val) • (p z).2.val + t.val • (w z).val = _
        rw [ew z en,← add_smul,sub_add_cancel,one_smul]
      exact (inD t z).trans ((congrArg F e).trans (hp z))
    exact dite_eq_right hx
  have image (z : I × Square) : H z ∈ S := by
    by_cases h : z.2 ∈ D
    · let x : D := ⟨z.2,h⟩
      rw [show H z = F (v z.1 x) from inD z.1 x]
      rcases alt with a|a
      · exact a.2 (mem_range_self _)
      exact keep _ (rad (nz a) _ _)
    exact (show H z = f z.2 from dite_eq_right h).symm ▸ m _
  refine ⟨H,?_,image,?_,?_,fun x hx => fix x hx.2⟩
  · let X : Set (I × Square) := Prod.snd ⁻¹' D
    let Y : Set (I × Square) := (f ∘ Prod.snd) ⁻¹' (T \ inside F)
    have cx : IsClosed X := cd.preimage continuous_snd
    have cy : IsClosed Y := ct.preimage (c.comp continuous_snd)
    have ax : ContinuousOn H X := by
      rw [continuousOn_iff_continuous_domRestrict]
      let u : X → D := fun z => ⟨z.val.2,z.property⟩
      have cu : Continuous u := continuous_subtype_val.snd.subtype_mk _
      have cv : Continuous (fun z : X => v z.val.1 (u z)) := by
        apply (cp.comp cu).fst.prodMk
        apply continuous_induced_rng.mpr
        change Continuous (fun z : X =>
          (1-z.val.1.val) • (p (u z)).2.val + z.val.1.val • (w (u z)).val)
        have ct' : Continuous (fun z : X => z.val.1.val) := continuous_subtype_val.fst.subtype_val
        exact ((continuous_const.sub ct').smul (cp.comp cu).snd.subtype_val).add
          (ct'.smul (cw.comp cu).subtype_val)
      exact (emb.continuous.comp cv).congr fun z => (inD _ (u z)).symm
    have ay : ContinuousOn H Y := (c.comp continuous_snd).continuousOn.congr
      fun z hz => fix _ hz.2 _
    apply continuousOn_univ.mp
    apply (ax.union_of_isClosed ay cx cy).mono
    intro z _
    by_cases h : f z.2 ∈ inside F
    · obtain ⟨x,_,e⟩ := h
      exact .inl ⟨x,e⟩
    exact .inr ⟨st (m z.2),h⟩
  · intro x
    by_cases h : x ∈ D
    · let z : D := ⟨x,h⟩
      have e : v 0 z = p z := Prod.ext rfl (Subtype.ext (by simp [v,blend]))
      exact (inD 0 z).trans ((congrArg F e).trans (hp z))
    exact dite_eq_right h
  intro x
  refine ⟨image _,?_⟩
  rintro ⟨u,hu,eu⟩
  by_cases h : x ∈ D
  · let z : D := ⟨x,h⟩
    have eq := emb.injective (eu.trans (inD 1 z))
    rw [eq] at hu
    simp [v,blend,(w z).property] at hu
  exact h ⟨u,eu.trans (dite_eq_right h)⟩

lemma pushFamily {S T : Set R.W.X} (st : S ⊆ T) (fin : A.Finite)
    (marks : ∀ F ∈ A, IsEmbedding F ∧ IsClosed (T \ inside F))
    (sep : ∀ F ∈ A, ∀ G ∈ A, ∀ p q, F p = G q → F = G)
    (keep : ∀ F ∈ A, ∀ p, p.2.val ≠ 0 → F p ∈ S)
    (alt : ∀ F ∈ A, (3 ≤ j ∧ range F ⊆ S) ∨ Disjoint S (range (axis F))) :
    Pushes S (shell S A) := by
  induction A,fin using Set.Finite.induction_on generalizing S with
  | empty => simpa [shell] using Pushes.refl S
  | @insert F A hF _ ih =>
    have left := pushWall F (marks F (.inl rfl)).1 ⟨T,st,(marks F (.inl rfl)).2⟩
      (keep F (.inl rfl)) (alt F (.inl rfl))
    have out (G) (hG : G ∈ A) (p) : G p ∉ inside F := by
      rintro ⟨z,_,e⟩
      exact hF ((sep F (.inl rfl) G (.inr hG) z p e).symm ▸ hG)
    have eq : shell S (insert F A) = shell (S \ inside F) A := by
      ext x
      simp [shell,and_assoc]
    rw [eq]
    apply left.trans
    apply ih (left.1.trans st) (fun G h => marks G (.inr h))
      (fun G h H l => sep G (.inr h) H (.inr l))
      (fun G h p nz => ⟨keep G (.inr h) p nz,out G h p⟩)
    intro G h
    rcases alt G (.inr h) with a|a
    · left
      refine ⟨a.1,?_⟩
      rintro _ ⟨p,rfl⟩
      exact ⟨a.2 (mem_range_self p),out G h p⟩
    exact .inr (a.mono_left left.1)

def punctured (S : Set R.W.X) (A : Set (Sheet R k j)) : Set R.W.X :=
  {x | x ∈ S ∧ ∀ F ∈ A, x ∉ range (axis F)}

lemma oldPush (L : Layer J k j a b n g A B) (hj : 3 ≤ j) :
    Pushes (level J.h a) (shell (level J.h a) A) := by
  obtain ⟨fin,sep⟩ := footFacts L
  have mark := (layerMarkings L).1
  refine pushFamily (Subset.refl _) fin (fun F hF => ⟨(mark F hF).1,?_⟩) sep
    (fun F hF p _ => (mark F hF).2.1 (mem_range_self p))
    (fun F hF => .inl ⟨hj,(mark F hF).2.1⟩)
  obtain ⟨M,t,P,ch,eq,_⟩ := exposeFoot L F hF
  rw [← eq,← ch.2 a (by simp)]
  exact footBaseClosed P

lemma newPush (L : Layer J k j a b n g A B) :
    Pushes (punctured (level J.h b) B) (shell (level J.h b) B) := by
  have mark := (layerMarkings L).2
  have eq : shell (level J.h b) B = shell (punctured (level J.h b) B) B := by
    ext x
    constructor
    · intro h
      refine ⟨⟨h.1,?_⟩,h.2⟩
      rintro F hf ⟨s,rfl⟩
      exact h.2 F hf ⟨(s,Crossing.disk 0),by simp [Crossing.disk],rfl⟩
    exact fun h => ⟨h.1.1,h.2⟩
  rw [eq]
  refine pushFamily (T := level J.h b) (fun _ h => h.1) (Longitude.finiteWalls L).2
    (fun F hF => ⟨(mark F hF).1,?_⟩) (freeSeparate L) ?_
    (fun F hF => .inr (Set.disjoint_left.mpr (fun _ h => h.2 F hF)))
  · obtain ⟨M,t,P,ch,ef,_⟩ := exposeFree L F hF
    rw [← ef,← ch.2 b (by simp)]
    exact freeBaseClosed P
  intro F hf p nz
  refine ⟨(mark F hf).2.1 (mem_range_self p),?_⟩
  rintro G hg ⟨s,e⟩
  obtain rfl := freeSeparate L G hg F hf _ _ e
  have z := (mark _ hg).1.injective e
  exact nz (by rw [← z]; simp [Crossing.disk])

section
open CategoryTheory
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {S T : Set X}

lemma along (f : C(X,Y)) {x y : X} (p : Path x y)
    (h : Function.Bijective (FundamentalGroup.map f x)) :
    Function.Bijective (FundamentalGroup.map f y) := by
  let a : FundamentalGroupoid.mk x ≅ FundamentalGroupoid.mk y :=
    (Groupoid.isoEquivHom ..).symm (Path.Homotopic.Quotient.mk p)
  let F := FundamentalGroupoid.map f
  have eq : ⇑(FundamentalGroup.map f y) =
      (F.mapIso a).conj ∘ ⇑(FundamentalGroup.map f x) ∘ a.conj.symm := by
    funext b
    apply End.homEquiv.injective
    simpa only [Function.comp_apply,MulEquiv.apply_symm_apply] using! F.map_conj a (a.conj.symm b)
  rw [eq]
  exact (F.mapIso a).conj.bijective.comp (h.comp a.conj.symm.bijective)

lemma Pushes.reach (h : Pushes S T) (x : S) : ∃ y : T, Joined (subMap h.1 y) x := by
  obtain ⟨H,c,m,s,e,_⟩ := h.2 (fun _ => x.val) continuous_const (fun _ => x.property)
  let z : Square := (0,0)
  exact ⟨⟨H (1,z),e z⟩,Joined.symm ⟨⟨⟨fun t => ⟨H (t,z),m _⟩,
    (c.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩,Subtype.ext (s z),rfl⟩⟩⟩

lemma Pushes.reflect (h : Pushes S T) (f : C(S,Y)) (hf : Belt.IsoOnLoops (f.comp (subMap h.1))) :
    Belt.IsoOnLoops f := by
  intro x
  obtain ⟨y,⟨p⟩⟩ := h.reach x
  apply along f p
  have eq := hf y
  rw [Belt.loop_comp] at eq
  exact ⟨fun u v huv => by
    obtain ⟨u,rfl⟩ := (h.loops y).2 u
    obtain ⟨v,rfl⟩ := (h.loops y).2 v
    exact congrArg _ (eq.1 huv),fun u => by
      obtain ⟨v,hv⟩ := eq.2 u
      exact ⟨_,hv⟩⟩
end

lemma Pushes.connected {X : Type} [TopologicalSpace X] {S T : Set X}
    (h : Pushes S T) : PathConnectedSpace S ↔ PathConnectedSpace T := by
  constructor
  · intro hs
    obtain ⟨a⟩ := hs.nonempty
    obtain ⟨z,_⟩ := h.reach a
    refine ⟨⟨z⟩,fun x y => ?_⟩
    obtain ⟨p⟩ := hs.joined (subMap h.1 x) (subMap h.1 y)
    obtain ⟨H,c,_,_,e,r⟩ := h.2 (fun z => (p z.2).val)
      (p.continuous.subtype_val.comp continuous_snd) (fun z => (p z.2).property)
    have fix (u : I) (z : T) (hu : p u = subMap h.1 z) : H (1,0,u) = z.val := by
      have eq : (p u).val = z.val := congrArg Subtype.val hu
      exact (r (0,u) (eq.symm ▸ z.property) 1).trans eq
    exact ⟨⟨⟨fun u => ⟨H (1,0,u),e _⟩,
      (c.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).subtype_mk _⟩,
      Subtype.ext (fix _ x p.source),Subtype.ext (fix _ y p.target)⟩⟩
  intro ht
  obtain ⟨z⟩ := ht.nonempty
  refine ⟨⟨subMap h.1 z⟩,fun x y => ?_⟩
  obtain ⟨a,p⟩ := h.reach x
  obtain ⟨b,q⟩ := h.reach y
  exact p.symm.trans (((ht.joined a b).map (subMap h.1).continuous).trans q)

open private IndexGeometry.TOP08.TestOldExterior.incoming from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.TestOldExterior

lemma bottom (conn : ConnectedEnds R) (iso : IncomingIso R) (J : Height R) :
    PathConnectedSpace (level J.h 0) ∧ Belt.IsoOnLoops (inclMap (level J.h 0)) := by
  obtain ⟨e,he⟩ := IndexGeometry.TOP08.TestOldExterior.incoming J
  have := SmoothManifolds.TopologicalManifold.locallyPathConnectedSpace R.A.smooth.topologicalManifold
  have : PathConnectedSpace R.A.X := pathConnectedSpace_iff_connectedSpace.mpr conn.2
  obtain ⟨i,hi,bi⟩ := iso
  have eq : inclMap (level J.h 0) = i.comp e.symm.toHomotopyEquiv.toFun := by
    ext x
    change x.val = i (e.symm x)
    rw [congrFun hi,← he,e.apply_symm_apply]
  rw [eq]
  exact ⟨e.pathConnectedSpace,Belt.IsoOnLoops.comp bi (Belt.equivalence_loops _)⟩

lemma throughShell (L : Layer J k j 0 b n g A B) (hj : 3 ≤ j)
    (conn : ConnectedEnds R) (iso : IncomingIso R) :
    PathConnectedSpace (punctured (level J.h b) B) ∧
    Belt.IsoOnLoops (inclMap (punctured (level J.h b) B)) := by
  obtain ⟨pc,ib⟩ := bottom conn iso J
  obtain ⟨U⟩ := passage L
  obtain ⟨e,⟨track⟩⟩ := comparison U
  have old := oldPush L hj
  have new := newPush L
  have : PathConnectedSpace (shell (level J.h 0) A) := old.connected.mp pc
  refine ⟨new.connected.mpr e.symm.pathConnectedSpace, new.reflect _ ?_⟩
  have lo : Belt.IsoOnLoops (inclMap (shell (level J.h 0) A)) :=
    ib.comp old.loops
  exact Belt.homotopy_loops track (lo.comp (Belt.equivalence_loops e.toHomotopyEquiv))

lemma reachOutside (L : Layer J k j a b n g A B) (hk : 0 < k)
    (x : level J.h b) :
    ∃ y : punctured (level J.h b) B, Joined (subMap (show punctured (level J.h b) B ⊆
      level J.h b from fun _ h => h.1) y) x := by
  by_cases h : ∀ F ∈ B, x.val ∉ range (axis F)
  · exact ⟨⟨x.val,x.property,h⟩,Joined.refl x⟩
  push Not at h
  obtain ⟨F,hF,s,e⟩ := h
  let v : Sphere k := ⟨EuclideanSpace.single ⟨0,hk⟩ 1,by simp⟩
  let d (t : I) : Disk k := ⟨t.val • v.val,by
    rw [norm_smul,v.property,mul_one,Real.norm_of_nonneg t.property.1]
    exact t.property.2⟩
  let y (t : I) : level J.h b := ⟨F (s,d t),(freeOutside L F hF _).1⟩
  have cy : Continuous y := continuous_induced_rng.mpr
    (((layerMarkings L).2 F hF).1.continuous.comp
      (continuous_const.prodMk (show Continuous d from continuous_induced_rng.mpr
        (continuous_subtype_val.smul continuous_const))))
  have lo : y 0 = x := by
    have z : d 0 = Crossing.disk 0 := Subtype.ext (by simp [d,Crossing.disk])
    exact Subtype.ext ((congrArg (fun u => F (s,u)) z).trans e)
  have hi : (y 1).val ∈ punctured (level J.h b) B := by
    refine ⟨(y 1).property,?_⟩
    rintro G hg ⟨w,hw⟩
    obtain rfl := freeSeparate L G hg F hF (w,Crossing.disk 0) (s,d 1) hw
    have eq := ((layerMarkings L).2 G hg).1.injective hw
    have he := congrArg (fun p : Wall j k => ‖p.2.val‖) eq
    simp [d,Crossing.disk,v.property] at he
  exact ⟨⟨_,hi⟩,Joined.symm ⟨⟨⟨y,cy⟩,lo,rfl⟩⟩⟩

/-- The complement argument uses only the old normal rank for
two-dimensional avoidance. In particular this includes q = 2. -/
theorem exteriorIso (W : Window J q (r+1)) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (conn : ConnectedEnds R) (iso : IncomingIso R) (chosen : W.faces.Nonempty) :
    PathConnectedSpace (punctured (level J.h W.b) W.faces) ∧
    PathConnectedSpace (level J.h W.b) ∧
    Belt.IsoOnLoops (inclMap (level J.h W.b)) ∧
    Belt.IsoOnLoops (subMap (show punctured (level J.h W.b) W.faces ⊆ level J.h W.b
      from fun _ h => h.1)) := by
  have dim := ((layerSize W.low).resolve_left (fun h => chosen.ne_empty h.2.2)).2
  obtain ⟨pc,both⟩ := throughShell W.low (by omega) conn iso
  let i := subMap (show punctured (level J.h W.b) W.faces ⊆ level J.h W.b from fun _ h => h.1)
  let j := inclMap (level J.h W.b)
  have comp : Belt.IsoOnLoops (j.comp i) := both
  have big (x : level J.h W.b) : Function.Bijective (FundamentalGroup.map j x) := by
    obtain ⟨y,⟨p⟩⟩ := reachOutside W.low (by omega) x
    apply along j p
    have h := comp y
    rw [Belt.loop_comp] at h
    exact ⟨middleInjection W hq bound _,fun z => by
      obtain ⟨w,e⟩ := h.2 z
      exact ⟨_,e⟩⟩
  refine ⟨pc,?_,big,?_⟩
  · obtain ⟨x⟩ := pc.nonempty
    refine ⟨⟨i x⟩,fun y z => ?_⟩
    obtain ⟨u,p⟩ := reachOutside W.low (by omega) y
    obtain ⟨v,t⟩ := reachOutside W.low (by omega) z
    exact p.symm.trans (((pc.joined u v).map i.continuous).trans t)
  intro x
  have h := comp x
  rw [Belt.loop_comp] at h
  exact ⟨fun _ _ e => h.1 (congrArg (FundamentalGroup.map j (i x)) e),fun z => by
    obtain ⟨w,e⟩ := h.2 (FundamentalGroup.map j (i x) z)
    exact ⟨w,(big _).1 e⟩⟩


open P202Specs.Topology CategoryTheory

lemma lifted {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → X} (hp : regularCover p) (S : Set X) [PathConnectedSpace S]
    (iso : Belt.IsoOnLoops (inclMap S)) :
    SimplyConnectedSpace (fullLift p S) := by
  obtain ⟨a⟩ := (inferInstance : Nonempty S)
  apply (Covering.restriction p hp.1 S a _).2
  let e := eqToIso (rfl : FundamentalGroupoid.mk a.val = FundamentalGroupoid.mk a.val)
  have h : Function.Bijective (FundamentalGroup.mapOfEq (inclMap S) (x := a) rfl) :=
    e.conj.bijective.comp (iso a)
  exact MulOpposite.opEquiv.bijective.comp (h.comp MulOpposite.opEquiv.symm.bijective)

theorem liftedLevels (W : Window J q (r+1)) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (conn : ConnectedEnds R) (iso : IncomingIso R) (chosen : W.faces.Nonempty)
    {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E]
    {p : E → R.W.X} (hp : regularCover p) :
    SimplyConnectedSpace (fullLift p (level J.h W.b)) ∧
      SimplyConnectedSpace (fullLift p (punctured (level J.h W.b) W.faces)) := by
  obtain ⟨pc,pl,big,small⟩ := exteriorIso W hq bound conn iso chosen
  exact ⟨lifted hp _ big,lifted hp _ (big.comp small)⟩

def ray (z : Rim k j) (t : I) : Wall k j :=
  (z.1,⟨t.val • z.2.val,by
    rw [norm_smul,Real.norm_of_nonneg t.property.1,z.2.property,mul_one]
    exact t.property.2⟩)

lemma rayNorm (z : Rim k j) (t : I) : ‖(ray z t).2.val‖ = t.val := by
  simp only [ray,norm_smul,Real.norm_of_nonneg t.property.1,z.2.property,mul_one]

lemma rayOne (z : Rim k j) : ray z 1 = rim z :=
  Prod.ext rfl (Subtype.ext (one_smul ℝ _))

def polar : Rim k j × Belt.Radius ≃ₜ {p : Wall k j // p.2.val ≠ 0} where
  toFun x := ⟨ray x.1 x.2.val,norm_pos_iff.mp ((rayNorm _ _).symm ▸
    (show 0 < x.2.val.val from x.2.property))⟩
  invFun p := ((p.val.1,⟨‖p.val.2.val‖⁻¹ • p.val.2.val,by
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.property)]⟩),
    ⟨⟨‖p.val.2.val‖,norm_nonneg _,p.val.2.property⟩,norm_pos_iff.mpr p.property⟩)
  left_inv := by
    rintro ⟨z,t⟩
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext (Subtype.ext (rayNorm _ _)))
    change ‖(ray z t.val).2.val‖⁻¹ • (t.val.val • z.2.val) = z.2.val
    rw [rayNorm,inv_smul_smul₀ (show t.val.val ≠ 0 from ne_of_gt t.property)]
  right_inv p := Subtype.ext (Prod.ext rfl (Subtype.ext
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr p.property) _)))
  continuous_toFun := by unfold ray; fun_prop
  continuous_invFun := by
    have cv : Continuous fun p : {p : Wall k j // p.2.val ≠ 0} => p.val.2.val :=
      continuous_subtype_val.snd.subtype_val
    exact (continuous_subtype_val.fst.prodMk
      (((cv.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul cv).subtype_mk _)).prodMk
        ((cv.norm.subtype_mk _).subtype_mk _)

lemma polarChart {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    (S : Set R.W.X) (F : Sheet R k j) (emb : IsEmbedding F) (sub : range F ⊆ S)
    (cl : IsClosed (S \ inside F)) (h : E ≃ₜ ↥(S \ inside F))
    (c : Z ≃ₜ Rim k j) (edge : Z → E) (he : ∀ z, (h (edge z)).val = F (rim (c z))) :
    ∃ u : C(E ⊕ Z × Belt.Radius,↥(punctured S {F})), IsQuotientMap u ∧
      (∀ a b, u a = u b ↔ Belt.seam edge a b) ∧
      (∀ x, (u (.inl x)).val = (h x).val) ∧
      ∀ z t, (u (.inr (z,t))).val = F (ray (c z) t.val) := by
  have := R.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere k) := Surgery.Radial.sphereCompact
  have : CompactSpace (Disk j) := Surgery.Radial.ballCompact
  let U := punctured S {F}
  let l : E → U := fun x => ⟨(h x).val,(h x).property.1,by
    rintro G (rfl : G = F) ⟨y,e⟩
    exact (h x).property.2 ⟨(y,Crossing.disk 0),by simp [Crossing.disk],e⟩⟩
  let p := (c.prodCongr (Homeomorph.refl Belt.Radius)).trans polar
  let r : Z × Belt.Radius → U := fun x => ⟨F (p x).val,sub (mem_range_self _),by
    rintro G (rfl : G = F) ⟨y,e⟩
    have eq := emb.injective (show G (y,Crossing.disk 0) = G (p x).val from e)
    apply (p x).property
    rw [← eq]
    simp [Crossing.disk]⟩
  have el : IsEmbedding l := IsEmbedding.of_comp (continuous_induced_rng.mpr
    h.continuous.subtype_val) (continuous_subtype_val (p := fun y => y ∈ U))
      (by have t := IsEmbedding.subtypeVal.comp h.isEmbedding; exact t)
  have er : IsEmbedding r := IsEmbedding.of_comp (continuous_induced_rng.mpr
    (emb.continuous.comp p.continuous.subtype_val)) (continuous_subtype_val (p := fun y => y ∈ U))
      (emb.comp (IsEmbedding.subtypeVal.comp p.isEmbedding))
  have rl : range l = Subtype.val ⁻¹' (S \ inside F) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact (h y).property
    intro hx
    have e := congrArg Subtype.val (h.apply_symm_apply ⟨x.val,hx⟩)
    exact ⟨h.symm ⟨x.val,hx⟩,Subtype.ext e⟩
  have rr : range r = Subtype.val ⁻¹' range F := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact mem_range_self _
    rintro ⟨y,hy⟩
    have nz : y.2.val ≠ 0 := by
      intro eq
      apply x.property.2 F rfl
      exact ⟨y.1,(congrArg F (show (y.1,Crossing.disk 0) = y from
        Prod.ext rfl (Subtype.ext (by simp [eq,Crossing.disk])))).trans hy⟩
    exact ⟨p.symm ⟨y,nz⟩,Subtype.ext ((congrArg (F ∘ Subtype.val) (p.apply_symm_apply _)).trans hy)⟩
  have lc : IsClosedEmbedding l := ⟨el,rl.symm ▸ cl.preimage continuous_subtype_val⟩
  have rc : IsClosedEmbedding r := ⟨er,by
    rw [rr]
    exact (isCompact_range emb.continuous).isClosed.preimage continuous_subtype_val⟩
  let u : C(E ⊕ Z × Belt.Radius,U) :=
    ⟨Sum.elim l r,el.continuous.sumElim er.continuous⟩
  have onto : Function.Surjective u := by
    intro x
    by_cases hx : x.val ∈ range F
    · obtain ⟨y,hy⟩ := (show x ∈ range r by rw [rr]; exact hx)
      exact ⟨.inr y,hy⟩
    obtain ⟨y,hy⟩ := (show x ∈ range l by
      rw [rl]
      exact ⟨x.property.1,fun h => hx (image_subset_range _ _ h)⟩)
    exact ⟨.inl y,hy⟩
  have link (x z t) : l x = r (z,t) ↔ x = edge z ∧ t = Belt.rimRadius := by
    have e : l (edge z) = r (z,Belt.rimRadius) :=
      Subtype.ext ((he z).trans (congrArg F (rayOne (c z)).symm))
    constructor
    · intro eq
      have ht : t = Belt.rimRadius := by
        refine Subtype.ext (Subtype.ext (le_antisymm t.val.property.2 (le_of_not_gt ?_)))
        intro lt
        apply (h x).property.2
        exact ⟨ray (c z) t.val,by rw [mem_ofPred_eq,rayNorm]; exact lt,congrArg Subtype.val eq.symm⟩
      subst t
      exact ⟨el.injective (eq.trans e.symm),rfl⟩
    rintro ⟨rfl,rfl⟩
    exact e
  refine ⟨u,(lc.isClosedMap.sumElim rc.isClosedMap).isQuotientMap u.continuous onto,
    ?_,fun _ => rfl,fun _ _ => rfl⟩
  intro a b
  constructor
  · rcases a with x|⟨z,t⟩ <;> rcases b with y|⟨w,s⟩ <;> intro e
    · exact .inl (congrArg Sum.inl (el.injective e))
    · obtain ⟨rfl,rfl⟩ := (link x w s).mp e
      exact .inr ⟨w,.inl ⟨rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := (link y z t).mp e.symm
      exact .inr ⟨z,.inr ⟨rfl,rfl⟩⟩
    exact .inl (congrArg Sum.inr (er.injective e))
  rintro (rfl|⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩)
  · rfl
  · exact (link _ _ _).mpr ⟨rfl,rfl⟩
  exact ((link _ _ _).mpr ⟨rfl,rfl⟩).symm

lemma toEdge {E Z : Type} [TopologicalSpace E] [TopologicalSpace Z]
    {S : Set R.W.X} (F : Sheet R k j) (cf : Continuous F)
    (c : Z ≃ₜ Rim k j) (edge : Z → E) (ce : Continuous edge)
    (base : C(E,R.W.X)) (he : ∀ z, base (edge z) = F (rim (c z)))
    (u : C(E ⊕ Z × Belt.Radius,S)) (hu : IsQuotientMap u)
    (su : ∀ a b, u a = u b ↔ Belt.seam edge a b)
    (l : ∀ x, (u (.inl x)).val = base x)
    (r : ∀ z t, (u (.inr (z,t))).val = F (ray (c z) t.val)) :
    ∃ f : C(S,E), (∀ x, f (u x) = Sum.elim id (edge ∘ Prod.fst) x) ∧
      (inclMap S).Homotopic (base.comp f) := by
  let d : C(E ⊕ Z × Belt.Radius,E) :=
    ⟨Sum.elim id (edge ∘ Prod.fst),continuous_id.sumElim (ce.comp continuous_fst)⟩
  have same : ∀ {x y}, u x = u y → d x = d y := by
    intro x y e
    rcases (su x y).mp e with rfl|⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ <;> rfl
  let f := hu.lift d @same
  have ef (x) : f (u x) = d x := DFunLike.congr_fun (hu.lift_comp d @same) x
  let A : C(E × I,R.W.X) := ⟨fun p => base p.1,base.continuous.comp continuous_fst⟩
  let B : C((Z × Belt.Radius) × I,R.W.X) :=
    ⟨fun p => F (ray (c p.1.1) (Icc.convexComb p.1.2.val 1 p.2)),by
      have ct := Icc.continuous_convexComb_prod.comp
        (show Continuous (fun p : (Z × Belt.Radius) × I => (p.1.2.val,(1 : I),p.2)) by fun_prop)
      have cr : Continuous (fun p : Rim k j × I => ray p.1 p.2) := by unfold ray; fun_prop
      exact cf.comp (cr.comp ((c.continuous.comp continuous_fst.fst).prodMk ct))⟩
  let H : C(E ⊕ Z × Belt.Radius,C(I,R.W.X)) :=
    ⟨Sum.elim A.curry B.curry,A.curry.continuous.sumElim B.curry.continuous⟩
  have eq (z) : H (.inl (edge z)) = H (.inr (z,Belt.rimRadius)) := by
    apply ContinuousMap.ext
    intro t
    change base (edge z) = F (ray (c z) (Icc.convexComb 1 1 t))
    rw [Icc.convexComb_eq,rayOne,he]
  have glue : ∀ {x y}, u x = u y → H x = H y := by
    intro x y e
    rcases (su x y).mp e with rfl|⟨z,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · rfl
    · exact eq z
    exact (eq z).symm
  let G := hu.lift H @glue
  have eg (x) : G (u x) = H x := DFunLike.congr_fun (hu.lift_comp H @glue) x
  refine ⟨f,ef,⟨⟨⟨fun p => G p.2 p.1,(G.continuous.comp continuous_snd).eval continuous_fst⟩,?_,?_⟩⟩⟩
  · intro x
    obtain ⟨a,rfl⟩ := hu.surjective x
    change G (u a) 0 = (u a).val
    rw [eg]
    rcases a with x|⟨z,t⟩
    · exact (l x).symm
    change F (ray (c z) (Icc.convexComb t.val 1 0)) = _
    rw [Icc.convexComb_zero,r]
  intro x
  obtain ⟨a,rfl⟩ := hu.surjective x
  change G (u a) 1 = base (f (u a))
  rw [eg,ef]
  rcases a with x|⟨z,t⟩
  · rfl
  change F (ray (c z) (Icc.convexComb t.val 1 1)) = base (edge z)
  rw [Icc.convexComb_one,rayOne,he]

lemma ofTrack {S T : Set R.W.X} (e : S ≃ₜ T)
    (ext : ∀ x y, g x y → ∃ w : S, w.val = x ∧ (e w).val = y)
    (track : (inclMap S).Homotopic ((inclMap T).comp ⟨e,e.continuous⟩)) :
    Nonempty (Passage (R := R) g S T) := by
  refine ⟨⟨fun x y => ∃ w : S, w.val = x ∧ (e w).val = y,ext,?_,?_,?_,?_,?_,?_⟩⟩
  · intro x
    constructor
    · rintro ⟨_,w,rfl,_⟩
      exact w.property
    exact fun h => ⟨_,⟨x,h⟩,rfl,rfl⟩
  · intro y
    constructor
    · rintro ⟨_,w,_,rfl⟩
      exact (e w).property
    intro hy
    obtain ⟨w,hw⟩ := e.surjective ⟨y,hy⟩
    exact ⟨_,w,rfl,congrArg Subtype.val hw⟩
  · rintro x y z ⟨w,rfl,rfl⟩ ⟨v,h,rfl⟩
    exact congrArg (fun u => (e u).val) (Subtype.ext h.symm)
  · rintro x y z ⟨w,rfl,rfl⟩ ⟨v,rfl,h⟩
    exact congrArg Subtype.val (e.injective (Subtype.ext h.symm))
  · intro X _ f h m ch
    choose w ew eq using m
    have c : Continuous w := e.isEmbedding.continuous_iff.mpr
      (continuous_induced_rng.mpr (ch.congr fun x => (eq x).symm))
    exact c.subtype_val.congr ew
  intro X _ f h m
  choose w ew eq using m
  have c : Continuous w := continuous_induced_rng.mpr (f.continuous.congr fun x => (ew x).symm)
  refine ⟨(e.continuous.comp c).subtype_val.congr eq,?_⟩
  have s : f = (inclMap S).comp ⟨w,c⟩ := ContinuousMap.ext fun x => (ew x).symm
  have t : (⟨h,(e.continuous.comp c).subtype_val.congr eq⟩ : C(X,R.W.X)) =
      ((inclMap T).comp ⟨e,e.continuous⟩).comp ⟨w,c⟩ :=
    ContinuousMap.ext fun x => (eq x).symm
  rw [s,t]
  exact ⟨track.some.compContinuousMap _⟩

lemma singleRadial (P : Piece J a b k j) :
    Nonempty (Passage P.graph (punctured (level J.h a) {P.foot})
      (punctured (level J.h b) {P.free})) := by
  let X := punctured (level J.h a) {P.foot}
  let Y := punctured (level J.h b) {P.free}
  let c := Homeomorph.refl (Rim k j)
  let s : Rim k j ≃ₜ Rim j k := Homeomorph.prodComm _ _
  let h : P.lower ≃ₜ P.upper := P.rebase.trans (Homeomorph.setCongr (by
    change level J.down (1-b) \ _ = _
    rw [J.downLevel,sub_sub_cancel]))
  have he (z) : (h (P.rimBase z)).val = P.free (rim (s z)) :=
    (P.seam _ z).mpr rfl
  have ce : Continuous P.rimBase := by
    apply continuous_induced_rng.mpr
    have cr : Continuous (fun z : Rim k j => ray z 1) := by unfold ray; fun_prop
    exact P.left.1.continuous.comp (cr.congr rayOne)
  obtain ⟨u,hu,su,lu,ru⟩ := polarChart (level J.h a) P.foot P.left.1 P.left.2.1
    (footBaseClosed P) (Homeomorph.refl P.lower) c P.rimBase (fun _ => rfl)
  obtain ⟨v,hv,sv,lv,rv⟩ := polarChart (level J.h b) P.free P.right.1 P.right.2.1
    (freeBaseClosed P) h s P.rimBase he
  let old : C(P.lower,R.W.X) := ⟨Subtype.val,continuous_subtype_val⟩
  let new : C(P.lower,R.W.X) := ⟨P.finish,h.continuous.subtype_val⟩
  obtain ⟨f,ef,hf⟩ := toEdge P.foot P.left.1.continuous c P.rimBase ce old
    (fun _ => rfl) u hu su lu ru
  obtain ⟨g,eg,hg⟩ := toEdge P.free P.right.1.continuous s P.rimBase ce new he v hv sv lv rv
  let K : C(P.lower ⊕ Rim k j × Belt.Radius,C(I,P.lower)) :=
    ⟨fun x => ContinuousMap.const I (f (u x)),by fun_prop⟩
  obtain ⟨e,ee,_⟩ := Belt.descend_track u v hu hv
    (fun x y => (su x y).trans (sv x y).symm) f g K
    (fun x y eq => congrArg (fun z => ContinuousMap.const I (f z)) eq)
    (fun _ => rfl) (fun x => (ef x).trans (eg x).symm)
  apply ofTrack e
  · rintro x y ⟨_,_,z,hz,ht,eq⟩
    refine ⟨u (.inl z.1),(lu _).trans hz,?_⟩
    rw [ee,lv]
    exact (congrArg P.outer (show (z.1,Exchange.last P) = z from
      Prod.ext rfl (Subtype.ext ht.symm))).trans eq
  have ef' : f = g.comp ⟨e,e.continuous⟩ := by
    apply ContinuousMap.ext
    intro x
    obtain ⟨z,rfl⟩ := hu.surjective x
    change f (u z) = g (e (u z))
    rw [ee,ef,eg]
  let lo : Icc a b := ⟨a,le_rfl,P.interval.2.1.le⟩
  let hi := Exchange.last P
  have T : old.Homotopic new := by
    refine ⟨⟨⟨fun p => P.outer (p.2,Icc.convexComb lo hi p.1),?_⟩,?_,?_⟩⟩
    · exact P.exterior.1.continuous.comp (continuous_snd.prodMk
        ((Icc.continuous_convexComb lo hi).comp continuous_fst))
    · intro x
      change P.outer (x,Icc.convexComb lo hi 0) = x.val
      rw [Icc.convexComb_zero]
      exact P.start _ rfl
    intro x
    change P.outer (x,Icc.convexComb lo hi 1) = P.finish x
    rw [Icc.convexComb_one]
    rfl
  refine hf.trans (ContinuousMap.Homotopic.trans ⟨T.some.compContinuousMap f⟩ ?_)
  rw [ef']
  exact ⟨hg.symm.some.compContinuousMap ⟨e,e.continuous⟩⟩

def center (k j : ℕ) := {p : Wall k j | p.2.val = 0}

lemma outsideCenter (S : Set R.W.X) (A : Set (Sheet R k j)) :
    outside S A (center k j) = punctured S A := by
  have eq (F : Sheet R k j) : F '' center k j = range (axis F) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      have h : p.2.val = 0 := hp
      exact ⟨p.1,congrArg F (Prod.ext rfl (Subtype.ext (by simp [Crossing.disk,h])))⟩
    rintro ⟨z,rfl⟩
    exact ⟨(z,Crossing.disk 0),by simp [center,Crossing.disk],rfl⟩
  simp only [outside,eq,punctured]

theorem radialPassage (L : Layer J k j a b n g A B) :
    Nonempty (Passage (R := R) g (punctured (level J.h a) A) (punctured (level J.h b) B)) := by
  rw [← outsideCenter,← outsideCenter]
  refine passageFor _ _ (fun P => ?_) L
  rw [outsideCenter,outsideCenter]
  exact singleRadial P

theorem radialComparison (L : Layer J k j a b n g A B) :
    ∃ e : ↥(punctured (level J.h b) B) ≃ₜ ↥(punctured (level J.h a) A),
      (inclMap (punctured (level J.h b) B)).Homotopic
        ((inclMap (punctured (level J.h a) A)).comp ⟨e,e.continuous⟩) :=
  comparison (radialPassage L).some

section
open IndexGeometry.GEO12

/-- Identification of each central sphere with its marked image, including
the ordering of the finite family. -/
structure AxisFamily {M : Manifold} {S : Set R.W.X} (e : M ≃ₜ S)
    (A : Set (Sheet R k j)) (q n : ℕ) where
  index : Fin n ≃ ↥A
  spheres : Fin n → Belt.Sphere M q
  image : ∀ i x, x ∈ range (spheres i).incl ↔ (e x).val ∈ range (axis (index i).val)

variable {M L : Manifold} {S : Set R.W.X} {e : M ≃ₜ S}

def AxisFamily.exterior (D : AxisFamily e A q n) :
    ↥((Belt.unionOf D.spheres)ᶜ) ≃ₜ ↥(punctured S A) := by
  have char (x : M) : x ∈ (Belt.unionOf D.spheres)ᶜ ↔ (e x).val ∈ punctured S A := by
    constructor
    · intro h
      refine ⟨(e x).property,fun F hf m => h ?_⟩
      obtain ⟨i,hi⟩ := D.index.surjective ⟨F,hf⟩
      apply mem_iUnion.mpr
      exact ⟨i,(D.image i x).mpr (by rw [hi]; exact m)⟩
    intro h m
    obtain ⟨i,hi⟩ := mem_iUnion.mp m
    exact h.2 _ (D.index i).property ((D.image i x).mp hi)
  let f (y : punctured S A) : S := ⟨y.val,y.property.1⟩
  have cf : Continuous f := continuous_subtype_val.subtype_mk _
  exact {
    toFun x := ⟨(e x.val).val,(char x.val).mp x.property⟩
    invFun y := ⟨e.symm (f y),(char _).mpr (by rw [e.apply_symm_apply]; exact y.property)⟩
    left_inv x := Subtype.ext (e.symm_apply_apply x.val)
    right_inv y := by
      have h := congrArg Subtype.val (e.apply_symm_apply (f y))
      exact Subtype.ext h
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_val.subtype_mk _
    continuous_invFun := (e.symm.continuous.comp cf).subtype_mk _ }

theorem beltPassage (W : Window J q (r+1)) (conn : ConnectedEnds R) (iso : IncomingIso R)
    (lo : M ≃ₜ ↥(level J.h 0)) (hi : L ≃ₜ ↥(level J.h W.b)) (dim : M.dim = L.dim)
    (D : AxisFamily lo W.feet (q-1) W.n) (E : AxisFamily hi W.faces (L.dim-q) W.n) :
    ConnectedSpace M ∧ ∃ P : Belt.Passage M L R.W.X q W.n,
      P.old = D.spheres ∧ P.belts = E.spheres ∧ Belt.IsoOnLoops P.incoming ∧
      ∀ x, P.upper x = (hi x).val := by
  obtain ⟨pc,ib⟩ := bottom conn iso J
  obtain ⟨u,⟨track⟩⟩ := radialComparison W.low
  let incoming := (inclMap (level J.h 0)).comp lo.toHomotopyEquiv.toFun
  let upper := (inclMap (level J.h W.b)).comp hi.toHomotopyEquiv.toFun
  let radial := (E.exterior.trans u).trans D.exterior.symm
  have apart : Pairwise (fun i j => Disjoint (range (E.spheres i).incl)
      (range (E.spheres j).incl)) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x h k
    obtain ⟨v,hv⟩ := (E.image i x).mp h
    obtain ⟨w,hw⟩ := (E.image j x).mp k
    exact ne (E.index.injective (Subtype.ext (freeSeparate W.low _
      (E.index i).property _ (E.index j).property (v,Crossing.disk 0)
        (w,Crossing.disk 0) (hv.trans hw.symm))))
  have ht : (upper.comp (Belt.incl (Belt.unionOf E.spheres)ᶜ)).Homotopic
      (incoming.comp ((Belt.incl (Belt.unionOf D.spheres)ᶜ).comp ⟨radial,radial.continuous⟩)) := by
    have eq : incoming.comp ((Belt.incl (Belt.unionOf D.spheres)ᶜ).comp
        ⟨radial,radial.continuous⟩) =
        ((inclMap (punctured (level J.h 0) W.feet)).comp ⟨u,u.continuous⟩).comp
          ⟨E.exterior,E.exterior.continuous⟩ := by
      apply ContinuousMap.ext
      intro x
      have h := congrArg Subtype.val (D.exterior.apply_symm_apply (u (E.exterior x)))
      exact h
    rw [eq]
    exact ⟨track.compContinuousMap ⟨E.exterior,E.exterior.continuous⟩⟩
  exact ⟨lo.symm.pathConnectedSpace.connectedSpace,
    ⟨dim,D.spheres,E.spheres,apart,incoming,upper,radial,ht.some⟩,
    rfl,rfl,ib.comp (Belt.equivalence_loops lo.toHomotopyEquiv),fun _ => rfl⟩

end

lemma footCount (T : Layer J k j a b n g A B) (p : Wall k j) : A.ncard = n := by
  classical
  induction T with
  | empty => simp
  | one => simp
  | @join a b c n m g h A B D E L T apart l t =>
    let U := {f | ∃ e ∈ D, Through g f e}
    have dis : Disjoint A U := by
      apply Set.disjoint_left.mpr
      rintro F hF ⟨G,_,u⟩
      exact (footOutside L _ hF p).2 ⟨G p,u p⟩
    have fin : U.Finite := (footFacts (Layer.join L T apart)).1.subset subset_union_right
    have card : U.ncard = D.ncard := by
      choose post mem pass using fun F (hF : F ∈ U) => hF
      refine ncard_congr post mem ?_ ?_
      · intro F G hF hG eq
        funext x
        exact (layerUnique L).2 _ _ _ (pass F hF x) (by rw [eq]; exact pass G hG x)
      intro G hG
      have pre (x) : ∃ y, g y (G x) :=
        (apart _ (footOutside T G hG x).1).resolve_right (footOutside T G hG x).2
      choose F hF using pre
      have hf : F ∈ U := ⟨G,hG,hF⟩
      exact ⟨F,hf,funext fun x => (layerUnique L).1 _ _ _ (pass _ hf x) (hF x)⟩
    exact (ncard_union_eq dis (footFacts L).1 fin).trans (congrArg₂ Nat.add l (card.trans t))

open IndexGeometry.GEO12 in
def axes {M : Manifold} {S : Set R.W.X} (e : M ≃ₜ S) (fin : A.Finite)
    (size : A.ncard = n)
    (s : ∀ F ∈ A, Belt.Sphere M q)
    (image : ∀ F hF x, x ∈ range (s F hF).incl ↔ (e x).val ∈ range (axis F)) :
    AxisFamily e A q n := by
  letI := fin.fintype
  let i : Fin n ≃ ↥A := (Fintype.equivFinOfCardEq (by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq,size])).symm
  exact ⟨i,fun a => s _ (i a).property,fun a => image _ (i a).property⟩

end Exterior

namespace SmoothLevel
open Longitude.Atlas SmoothManifolds.ModelData Filter
open SideMorse.Simultaneous.Avoidance
open scoped ContDiff Manifold Topology
variable {k j n : ℕ} {a b : ℝ}
open private JointTopology.Surgery.centered from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_10
open private IndexGeometry.TOP08.SideMorse.Piece.extendFree from MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SideMorse

lemma fromCoordinates {X Y : Type} [TopologicalSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {Q : Plots X} {x : X} (e : OpenPartialHomeomorph X Y) (hx : x ∈ e.source)
    (L : Y ≃L[ℝ] Euclidean d)
    (comp : ∀ {m} {s : Set (Euclidean m)} (f : s → X) (t : s),
      ContinuousAt f t → f t ∈ e.source → (Q s f t ↔ ambient e s f t)) :
    Covered d Q x := by
  let h := L.toHomeomorph.trans (full d).toHomeomorph.symm
  refine ⟨e.trans h.toOpenPartialHomeomorph,?_,hx,trivial⟩
  intro m s f t cf ht
  refine (comp f t cf ht.1).trans ?_
  change _ ↔ ambient (L ∘ e) s f t
  constructor
  · exact fun u => Surgery.Radial.ambient_comp u isOpen_univ (mem_univ _) L.contDiff.contDiffOn
  intro u
  have v := Surgery.Radial.ambient_comp u isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
  rwa [show (⇑L.symm ∘ ⇑L ∘ ⇑e) = e from funext fun _ => L.symm_apply_apply _] at v

theorem sphereAtlas (k : ℕ) : SmoothManifolds.AtlasData.IsAtlas
    (plotAtlas (ambient (Subtype.val : Sphere (k+1) → V (k+1))) k) := by
  intro x
  obtain ⟨e,he,hx⟩ := JointTopology.Surgery.centered x
  apply fromCoordinates e _ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ))
  · exact fun f t cf ht => he.2 f t cf ht
  rw [← hx]
  exact e.map_target he.1

theorem tubeChart {ρ : ℝ} (x : Tube (j+1) k ρ) (dim : k + (j+1) = d+1) :
    Covered d (tubePlots _ _ _) x := by
  obtain ⟨e,he,hx⟩ := JointTopology.Surgery.centered x.1
  let _ : Nonempty (Metric.ball (0 : V k) ρ) := ⟨x.2⟩
  let v : OpenPartialHomeomorph (Metric.ball (0 : V k) ρ) (V k) :=
    IsOpenEmbedding.toOpenPartialHomeomorph _ Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  let L : (V j × V k) ≃L[ℝ] Euclidean d :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [Module.finrank_prod,V,Euclidean]; omega)
  refine fromCoordinates (e.prod v) ⟨?_,trivial⟩ L ?_
  · rw [← hx]
    exact e.map_target he.1
  intro m s f t cf ht
  have h := he.2 (Prod.fst ∘ f) t cf.fst ht.1
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨U,o,u,g,dg,eg⟩ := h.mp p
    obtain ⟨T,w,y,l,dl,el⟩ := q
    refine ⟨U ∩ T,o.inter w,⟨u,y⟩,fun z => (g z,l z),
      (dg.mono inter_subset_left).prodMk (dl.mono inter_subset_right),?_⟩
    filter_upwards [eg,el] with z a b using Prod.ext a b
  rintro ⟨U,o,u,g,dg,eg⟩
  exact ⟨h.mpr ⟨U,o,u,Prod.fst ∘ g,dg.fst,eg.mono fun _ e => congrArg Prod.fst e⟩,
    U,o,u,Prod.snd ∘ g,dg.snd,eg.mono fun _ e => congrArg Prod.snd e⟩


def AtlasOn (J : Height R) (a : ℝ) :=
  ∀ x : level J.h a, Covered d (plotsOn R _) x

lemma onExterior (P : Piece J a b k j) (cov : AtlasOn J a)
    (y : level J.h b) (miss : y.val ∉ range P.free) :
    Covered d (plotsOn R _) y := by
  have := R.W.smooth.topologicalManifold.hausdorff
  have : CompactSpace (Sphere k) := Surgery.Radial.sphereCompact
  have : CompactSpace (Sphere j) := Surgery.Radial.sphereCompact
  have : CompactSpace (Disk k) := Surgery.Radial.ballCompact
  have : CompactSpace (Disk j) := Surgery.Radial.ballCompact
  let U : Set (level J.h a) := Subtype.val ⁻¹' (range P.foot)ᶜ
  have op : IsOpen U := (isCompact_range P.left.1.continuous).isClosed.isOpen_compl.preimage
    continuous_subtype_val
  let i : U → R.W.X := fun x => x.val.val
  let Q : Plots U := fun s f x => charts R.W.smooth s (i ∘ f) x
  choose v hv using fun x : U => (P.domain x.val.property).mpr x.property
  have old : Embedded J a Q i :=
    ⟨IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal,range_subset_iff.mpr (fun x => x.val.property),
      fun _ _ _ _ _ _ => Iff.rfl⟩
  have new := (throughEmbedded Q (.one P) (f := i) (y := v) hv).mp old
  let w : U → level J.h b := fun x => ⟨v x,new.2.1 (mem_range_self _)⟩
  have im : range w = Subtype.val ⁻¹' (range P.free)ᶜ := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (hv x).2.1
    intro hz
    obtain ⟨x,hx⟩ := (P.codomain z.property).mpr hz
    let u : U := ⟨⟨x,(layerLevels (.one P) _ _ hx).1⟩,hx.1⟩
    exact ⟨u,Subtype.ext ((layerUnique (.one P)).1 _ _ _ (hv u) hx)⟩
  have good : openProduct Q (plotsOn R _) w := by
    refine ⟨⟨IsEmbedding.subtypeVal.of_comp_iff.mp new.1,?_⟩,new.2.2⟩
    rw [im]
    exact (isCompact_range P.right.1.continuous).isClosed.isOpen_compl.preimage continuous_subtype_val
  obtain ⟨x,rfl⟩ := (show y ∈ range w by rw [im]; exact miss)
  apply pushChart good
  obtain ⟨c,hc,m⟩ := cov x.val
  let _ : Nonempty U := ⟨x⟩
  refine ⟨(op.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans c,?_,trivial,m⟩
  exact fun f t cf ht => hc _ t (continuousAt_subtype_val.comp cf) ht.2

theorem propagate {g A B} (L : Layer J k (j+1) a b n g A B) :
    AtlasOn J a → AtlasOn J b := by
  induction L with
  | empty => exact id
  | join _ _ _ l t => exact t ∘ l
  | one P =>
    intro cov y
    by_cases h : y.val ∈ range P.free
    · obtain ⟨p,hp⟩ := h
      obtain ⟨D⟩ := P.extendFree
      have eq : D.chart (includeWall D.large p) = y := Subtype.ext ((D.onWall p).trans hp)
      rw [← eq]
      exact pushChart D.product (tubeChart _ P.dim)
    exact onExterior P cov y h

theorem slices (W : Window J q (r+1)) :
    Nonempty (Slice J 0) ∧ Nonempty (Slice J W.b) ∧ Nonempty (Slice J W.c) := by
  have base : AtlasOn J 0 := bottomCover J
  have cut := propagate W.low base
  exact ⟨sliceOfCover base,sliceOfCover cut,sliceOfCover (propagate W.high cut)⟩


open IndexGeometry.GEO12

def unitModel (k : ℕ) : GEO12.Manifold := space (atlasSmooth (sphereAtlas k))

instance (k : ℕ) : (unitModel k).model.Boundaryless :=
  inferInstanceAs (full k).Boundaryless

def levelEquiv (D : Slice J b) : D.M ≃ₜ ↥(level J.h b) :=
  D.emb.toHomeomorph.trans (Homeomorph.setCongr D.image)

def core (D : Slice J b) (F : Sheet R (k+1) j) (h : Marked J b F) :
    unitModel k → D.M :=
  fun x => (levelEquiv D).symm ⟨axis F x,h.2.1 (mem_range_self _)⟩

theorem coreValue (D : Slice J b) (F : Sheet R (k+1) j) (h : Marked J b F) (x) :
    D.inc (core D F h x) = axis F x := by
  have e := congrArg Subtype.val ((levelEquiv D).apply_symm_apply
    ⟨axis F x,h.2.1 (mem_range_self _)⟩)
  exact e

theorem coreEmbedding (D : Slice J b) (F : Sheet R (k+1) j) (h : Marked J b F) :
    GEO12.Embedding (unitModel k) D.M (core D F h) := by
  have eq : D.inc ∘ core D F h = axis F := funext (coreValue D F h)
  have emb : IsEmbedding (core D F h) := D.emb.of_comp_iff.mp
    (by rw [eq]; exact Longitude.embeddedAxis h.1)
  let g : C(unitModel k,D.M) := ⟨core D F h,emb.continuous⟩
  have test : ∀ x ∈ (univ : Set (unitModel k)), readsPlots g x := by
    intro x _ m s p t _ cp
    refine (chartComparison (sphereAtlas k) p t cp).trans ?_
    refine Iff.trans ?_ (D.compare _ m s (g ∘ p) t rfl).symm
    change _ ↔ charts R.W.smooth s ((D.inc ∘ core D F h) ∘ p) t
    rw [eq]
    refine Iff.trans ?_ (h.2.2 _ m s (fun y => (p y,Crossing.disk 0)) t rfl)
    constructor
    · rintro ⟨U,o,u,v,dv,ev⟩
      exact ⟨U,o,u,fun z => (v z,(Crossing.disk (0 : V j)).val),
        dv.prodMk contDiffOn_const,ev.mono fun _ e => Prod.ext e rfl⟩
    rintro ⟨U,o,u,v,dv,ev⟩
    exact ⟨U,o,u,Prod.fst ∘ v,dv.fst,ev.mono fun _ e => congrArg Prod.fst e⟩
  obtain ⟨sm,inj⟩ := (regularPlots g isOpen_univ emb.injective.injOn).mpr test
  exact ⟨⟨contMDiffOn_univ.mp sm,fun x => inj x trivial⟩,emb⟩

def position (k : ℕ) : unitModel k → V (k+1) := Subtype.val

lemma positionNorm (x : unitModel k) : ‖position k x‖ = 1 :=
  (show Sphere (k+1) from x).property

lemma positionRegular (k : ℕ) :
    ContMDiff (unitModel k).model 𝓘(ℝ,V (k+1)) ∞ (position k) ∧
    ∀ x, Function.Injective (mfderiv (unitModel k).model 𝓘(ℝ,V (k+1)) (position k) x) := by
  let P := unitModel k
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k+1) => ℝ)
  have loc (x : P) :
      let c := extChartAt P.model x
      let F := position k ∘ c.symm
      ContDiffAt ℝ ∞ F (c x) ∧ Function.Injective (fderiv ℝ F (c x)) := by
    let c := extChartAt P.model x
    let F := position k ∘ c.symm
    have test : TestsAt (L ∘ F) (c x) := by
      intro m S p z e cp
      have cs : ContinuousAt c.symm (p z) := by rw [e]; exact continuousAt_extChartAt_symm x
      have ex : (c.symm ∘ p) z = x := by rw [Function.comp_apply,e]; exact extChartAt_to_inv x
      have eq : c ∘ (c.symm ∘ p) =ᶠ[𝓝 z] p := by
        have ht : c.target ∈ 𝓝 (p z) := by rw [e]; exact extChartAt_target_mem_nhds x
        filter_upwards [cp.preimage_mem_nhds ht] with y hy using c.right_inv hy
      refine (ambientEq eq).symm.trans ((atCenter P ex (cs.comp cp)).symm.trans ?_)
      refine (chartComparison (sphereAtlas k) (c.symm ∘ p) z (cs.comp cp)).trans ?_
      change ambient (position k) S (c.symm ∘ p) z ↔ ambient (L ∘ position k) S (c.symm ∘ p) z
      constructor
      · exact fun h => Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) L.contDiff.contDiffOn
      intro h
      have g := Surgery.Radial.ambient_comp h isOpen_univ (mem_univ _) L.symm.contDiff.contDiffOn
      rwa [show ⇑L.symm ∘ ⇑L ∘ position k = position k from funext fun _ => L.symm_apply_apply _] at g
    have sm := readSmooth test
    have df : ContDiffAt ℝ ∞ F (c x) := by
      have h := L.symm.contDiff.contDiffAt.comp (c x) sm
      rwa [show ⇑L.symm ∘ ⇑L ∘ F = F from funext fun _ => L.symm_apply_apply _] at h
    have inj : Function.Injective (fderiv ℝ (L ∘ F) (c x)) := by
      apply readInjective test isOpen_interior (mem_interior_iff_mem_nhds.mpr
        (show c.target ∈ 𝓝 (c x) from extChartAt_target_mem_nhds x))
      · exact L.continuous.comp_continuousOn (continuous_subtype_val.comp_continuousOn
          ((continuousOn_extChartAt_symm x).mono interior_subset))
      intro u hu v hv h
      exact c.symm.injOn (interior_subset hu) (interior_subset hv)
        (Subtype.ext (L.injective h))
    rw [fderiv_comp _ L.differentiable.differentiableAt (df.differentiableAt (by simp))] at inj
    exact ⟨df,fun _ _ e => inj (congrArg (fderiv ℝ L (F (c x))) e)⟩
  have smooth : ContMDiff P.model 𝓘(ℝ,V (k+1)) ∞ (position k) := by
    intro x
    exact contMDiffAt_iff.mpr ⟨continuousAt_subtype_val,(loc x).1.contDiffWithinAt⟩
  refine ⟨smooth,fun x => ?_⟩
  rw [mfderiv,ite_eq_left ((smooth x).mdifferentiableAt (by simp)),
    ModelWithCorners.range_eq_univ,fderivWithin_univ]
  exact (loc x).2


def orientBy (M : GEO12.Manifold)
    (form : ∀ x : M, Tangent M x [⋀^Fin M.dim]→ₗ[ℝ] ℝ)
    (nz : ∀ x (b : Frame M x), form x b ≠ 0)
    (ct : ∀ U, IsOpen U → ∀ b, FrameOn M U b → ContinuousOn (fun x => form x (b x)) U) :
    GEO12.Orientation M where
  sign x b := if 0 < form x b then 1 else -1
  unit x b := by split <;> norm_num
  change x b c := by
    have prod : form x c = form x b * (b.toMatrix c).det := by
      have h := congrArg (fun f : Tangent M x [⋀^Fin M.dim]→ₗ[ℝ] ℝ => f c)
        (AlternatingMap.eq_smul_basis_det b (form x))
      simpa [Module.Basis.det_apply] using h
    have ne : (b.toMatrix c).det ≠ 0 := by
      intro e
      exact nz x c (by rw [prod,e,mul_zero])
    rw [prod]
    rcases lt_or_gt_of_ne (nz x b) with h|h <;> rcases lt_or_gt_of_ne ne with k|k
    · simp [not_lt.mpr h.le,not_lt.mpr k.le,mul_pos_of_neg_of_neg h k]
    · simp [not_lt.mpr h.le,k,not_lt.mpr (mul_neg_of_neg_of_pos h k).le]
    · simp [h,not_lt.mpr k.le,not_lt.mpr (mul_neg_of_pos_of_neg h k).le]
    · simp [h,k,mul_pos h k]
  continuous U o b hb := by
    intro x hx
    have c := (ct U o b hb).continuousAt (o.mem_nhds hx)
    apply ContinuousAt.continuousWithinAt
    rcases lt_or_gt_of_ne (nz x (b x)) with h|h
    · apply (continuousAt_const (y := (-1:ℝ))).congr
      filter_upwards [c.eventually (gt_mem_nhds h)] with y hy using
        (ite_eq_right (not_lt.mpr hy.le)).symm
    apply (continuousAt_const (y := (1:ℝ))).congr
    filter_upwards [c.eventually (lt_mem_nhds h)] with y hy using (ite_eq_left hy).symm

def velocity (x : unitModel k) : Tangent (unitModel k) x →ₗ[ℝ] V (k+1) :=
  (mfderiv (unitModel k).model 𝓘(ℝ,V (k+1)) (position k) x).toLinearMap

lemma normal (x : unitModel k) : position k x ∉ LinearMap.range (velocity x) := by
  rintro ⟨v,hv⟩
  let N : V (k+1) → ℝ := fun y => ‖y‖ ^ 2
  have c : N ∘ position k = fun _ => 1 := by
    funext y
    simp only [Function.comp_apply,N,positionNorm,one_pow]
  have d : MDifferentiableAt 𝓘(ℝ,V (k+1)) 𝓘(ℝ,ℝ) N (position k x) :=
    (hasStrictFDerivAt_norm_sq (position k x)).hasFDerivAt.differentiableAt.mdifferentiableAt
  have eq := mfderiv_comp x d (((positionRegular k).1 x).mdifferentiableAt (by simp))
  rw [c,mfderiv_const,mfderiv_eq_fderiv] at eq
  have z : (0:ℝ) = fderiv ℝ N (position k x) (velocity x v) :=
    DFunLike.congr_fun eq v
  rw [hv,show fderiv ℝ N (position k x) = _ from fderiv_norm_sq_apply (position k x)] at z
  simp [positionNorm] at z

def volume (x : unitModel k) : Tangent (unitModel k) x [⋀^Fin k]→ₗ[ℝ] ℝ :=
  (((EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis.det.curryLeft
    (position k x))).compLinearMap (velocity x)

lemma volume_nonzero (x : unitModel k) (b : Frame (unitModel k) x) :
    volume x b ≠ 0 := by
  let v : Fin k → V (k+1) := velocity x ∘ b
  have hv : LinearIndependent ℝ v := b.linearIndependent.map' (velocity x)
    (LinearMap.ker_eq_bot.mpr ((positionRegular k).2 x))
  have miss : position k x ∉ Submodule.span ℝ (range v) := by
    exact fun h => normal x ((Submodule.span_le.mpr
      (show range v ⊆ LinearMap.range (velocity x) from range_subset_iff.mpr
        fun i => ⟨b i,rfl⟩)) h)
  have li := hv.finCons miss
  have span := li.span_eq_top_of_card_eq_finrank' (by simp [V])
  exact ((Module.Basis.is_basis_iff_det (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis).mp
    ⟨li,span⟩).ne_zero

lemma volume_continuous (U : Set (unitModel k)) (b : ∀ x, Frame (unitModel k) x)
    (hb : FrameOn (unitModel k) U b) :
    ContinuousOn (fun x => volume x (b x)) U := by
  let v (x : U) : Fin (k+1) → V (k+1) :=
    Fin.cons (position k x.val) (velocity x.val ∘ b x.val)
  have cv (j : Fin (k+1)) : Continuous fun x : U => v x j := by
    cases j using Fin.cases with
    | zero => exact (positionRegular k).1.continuous.comp continuous_subtype_val
    | succ i =>
      have c := (hb i).continuousOn.comp_continuous continuous_subtype_val (fun x : U => x.property)
      have t := ((positionRegular k).1.continuous_tangentMap (by simp)).comp c
      exact continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V (k+1))).continuous.comp t)
  let e := (EuclideanSpace.basisFun (Fin (k+1)) ℝ).toBasis
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous fun x : U => (e.toMatrix (v x)).det
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (e.coord i).continuous_of_finiteDimensional.comp (cv j)

def sphereOrientation (k : ℕ) : GEO12.Orientation (unitModel k) :=
  orientBy _ volume volume_nonzero (fun U _ => volume_continuous U)


def sphere (D : Slice J b) (F : Sheet R (k+1) j) (h : Marked J b F) :
    Belt.Sphere D.M k where
  domain := unitModel k
  closedFace := ModelWithCorners.Boundaryless.boundary_eq_empty
  incl := core D F h
  embedded := coreEmbedding D F h
  dim := rfl
  sphere := by
    refine ⟨Homeomorph.setCongr (show {x : V (k+1) | ‖x‖ = 1} =
      Metric.sphere (0 : V (k+1)) 1 by ext; simp)⟩
  inside := by rw [← ModelWithCorners.compl_boundary,D.boundary,compl_empty]; exact subset_univ _
  orient := sphereOrientation k

theorem sphereImage (D : Slice J b) (F : Sheet R (k+1) j) (h : Marked J b F) (x : D.M) :
    x ∈ range (sphere D F h).incl ↔ (levelEquiv D x).val ∈ range (axis F) := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨z,(coreValue D F h z).symm⟩
  rintro ⟨z,hz⟩
  exact ⟨z,D.emb.injective ((coreValue D F h z).trans hz)⟩

open Exterior in
def axisFamily (D : Slice J b) (A : Set (Sheet R k j)) (mark : ∀ F ∈ A, Marked J b F)
    (fin : A.Finite) (card : A.ncard = n) (dim : k = q+1) :
    AxisFamily (levelEquiv D) A q n := by
  subst k
  exact axes (levelEquiv D) fin card (fun F h => sphere D F (mark F h))
    (fun F h => sphereImage D F (mark F h))

lemma wallPoint (k j : ℕ) (hk : 0 < k) : Nonempty (Wall k j) := by
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  obtain ⟨x,hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : V k))).mpr
    (show (0:ℝ) ≤ 1 by norm_num)
  exact ⟨⟨x,by simpa using hx⟩,Crossing.disk 0⟩

end SmoothLevel

namespace SmoothLevel
open Longitude.Atlas LayerPosition LayerPair Exterior
variable {k j n : ℕ} {b : ℝ}

/-- Read the level atlas as a model of the cut for the relative position and
incidence theorems. Its inclusion is the original marked inclusion. -/
def model (D : Slice J b) : Model J b :=
  ⟨D.M,D.dim,D.boundary,D.inc,D.emb,D.image,D.compare⟩

theorem represents (D : Slice J b) (T : Sheet R (k+1) j) (h : Marked J b T) :
    Represents (model D) (sphere D T h) T := by
  refine ⟨Homeomorph.refl _,?_,coreValue D T h⟩
  intro z m s f x _
  constructor
  · intro hf
    exact (chartComparison (sphereAtlas k) f x hf.1).mp hf
  intro hf
  have ct : ContinuousAt f x := IsInducing.subtypeVal.continuousAt_iff.mpr
    (Atlas.Plot.cont (g := Subtype.val ∘ f) hf)
  exact (chartComparison (sphereAtlas k) f x ct).mpr hf

theorem familyRepresents (D : Slice J b) (A : Set (Sheet R (k+1) j))
    (mark : ∀ T ∈ A, Marked J b T) (fin : A.Finite) (card : A.ncard = n)
    (dim : k+1 = q+1) :
    let B := axisFamily D A mark fin card dim
    ∀ l, Represents (model D) (B.spheres l) (B.index l).val := by
  have e := Nat.succ.inj dim
  subst q
  intro B l
  exact represents D _ (mark _ (B.index l).property)

/-- The radial passage with actual parametrizations of all belts. -/
theorem markedPassage (W : Window J q (r+1)) (hq : 2 ≤ q)
    (conn : ConnectedEnds R) (iso : IncomingIso R) (chosen : W.faces.Nonempty)
    (D : Slice J 0) (E : Slice J W.b) :
    ConnectedSpace D.M ∧ ∃ P : Belt.Passage D.M E.M R.W.X q W.n,
      Belt.IsoOnLoops P.incoming ∧ P.upper = E.inc ∧
      ∃ i : Fin W.n ≃ ↥W.faces, ∀ l, Represents (model E) (P.belts l) (i l).val := by
  have dim := ((layerSize W.low).resolve_left (fun h => chosen.ne_empty h.2.2)).2
  obtain ⟨p⟩ := wallPoint q (r+2) (by omega)
  obtain ⟨z⟩ := wallPoint (r+2) q (by omega)
  obtain ⟨fin,num⟩ := freeCount W.low z
  let A := axisFamily D W.feet (layerMarkings W.low).1 (footFacts W.low).1
    (footCount W.low p) (show q = q-1+1 by omega)
  have size : r+1+1 = E.M.dim-q+1 := by rw [E.dim]; omega
  let B := axisFamily E W.faces (layerMarkings W.low).2 fin num size
  obtain ⟨pc,P,_,ep,ip,hp⟩ := beltPassage W conn iso (levelEquiv D) (levelEquiv E)
    (D.dim.trans E.dim.symm) A B
  refine ⟨pc,P,ip,ContinuousMap.ext hp,B.index,?_⟩
  rw [ep]
  exact familyRepresents E W.faces (layerMarkings W.low).2 fin num size

theorem upperSpheres (W : Window J q (r+1)) (E : Slice J W.b) :
    ∃ (others : Fin W.m → Belt.Sphere E.M q) (u : Fin W.m ≃ ↥W.nextFeet),
      ∀ j, Represents (model E) (others j) (u j).val := by
  obtain ⟨p⟩ := wallPoint (q+1) (r+1) (by omega)
  have card := footCount W.high p
  let B := axisFamily E W.nextFeet (layerMarkings W.high).1 (footFacts W.high).1 card
    (rfl : q+1 = q+1)
  exact ⟨B.spheres,B.index,familyRepresents E W.nextFeet (layerMarkings W.high).1
    (footFacts W.high).1 card rfl⟩

open Exterior in
theorem passage (W : Window J q (r+1)) (hq : 2 ≤ q)
    (conn : ConnectedEnds R) (iso : IncomingIso R) (chosen : W.faces.Nonempty)
    (D : Slice J 0) (E : Slice J W.b) :
    ConnectedSpace D.M ∧ ∃ P : Belt.Passage D.M E.M R.W.X q W.n,
      Belt.IsoOnLoops P.incoming ∧ P.upper = E.inc ∧
      ∃ i : Fin W.n ≃ ↥W.faces, ∀ l x,
        x ∈ range (P.belts l).incl ↔ E.inc x ∈ range (axis (i l).val) := by
  obtain ⟨pc,P,ip,ep,i,h⟩ := markedPassage W hq conn iso chosen D E
  exact ⟨pc,P,ip,ep,i,fun l => (h l).mem⟩

end SmoothLevel

namespace Clearing
open IndexGeometry.GEO12 Filter PositionSpec
open scoped Manifold ContDiff Topology unitInterval
variable {L M : Manifold} {k m n : ℕ} {K : Set L}

/-- A compactly supported family and its inverse, extended smoothly in
the time coordinate. Only the actual time interval is used for inversion. -/
structure Shift (K : Set L) where
  f : ℝ × L → L
  g : ℝ × L → L
  smooth : ContMDiff (𝓘(ℝ,ℝ).prod L.model) L.model ∞ f
  back : ContMDiff (𝓘(ℝ,ℝ).prod L.model) L.model ∞ g
  start : ∀ z, f (0,z) = z
  inv : ∀ t : I, ∀ z, g (t.val,f (t.val,z)) = z ∧ f (t.val,g (t.val,z)) = z
  support : Set L
  compact : IsCompact support
  inside : support ⊆ L.model.interior L
  away : Disjoint support K
  fixed : ∀ t : I, ∀ z ∉ support, f (t.val,z) = z

def Shift.refl (K : Set L) : Shift K where
  f := Prod.snd
  g := Prod.snd
  smooth := contMDiff_snd
  back := contMDiff_snd
  start _ := rfl
  inv _ _ := ⟨rfl,rfl⟩
  support := ∅
  compact := isCompact_empty
  inside := empty_subset _
  away := by simp
  fixed _ _ _ := rfl

def Shift.trans (S T : Shift K) : Shift K where
  f z := T.f (z.1,S.f z)
  g z := S.g (z.1,T.g z)
  smooth := T.smooth.comp (contMDiff_fst.prodMk S.smooth)
  back := S.back.comp (contMDiff_fst.prodMk T.back)
  start z := by rw [S.start,T.start]
  inv t z := by simp only [(T.inv t _).1,(S.inv t _).1,(S.inv t _).2,(T.inv t _).2,and_self]
  support := S.support ∪ T.support
  compact := S.compact.union T.compact
  inside := union_subset S.inside T.inside
  away := Disjoint.union_left S.away T.away
  fixed t z hz := by
    rw [S.fixed t z (fun h => hz (.inl h)),T.fixed t z (fun h => hz (.inr h))]

def Shift.last (S : Shift K) : Diffeomorph L.model L.model L L ∞ where
  toFun z := S.f (1,z)
  invFun z := S.g (1,z)
  left_inv z := (S.inv 1 z).1
  right_inv z := (S.inv 1 z).2
  contMDiff_toFun := S.smooth.comp (contMDiff_const.prodMk contMDiff_id)
  contMDiff_invFun := S.back.comp (contMDiff_const.prodMk contMDiff_id)

variable (S : Shift K) (A : Belt.Sphere L q)

def Shift.carry : Belt.Sphere L q where
  domain := A.domain
  closedFace := A.closedFace
  incl := S.last ∘ A.incl
  embedded := by
    refine ⟨⟨S.last.contMDiff.comp A.embedded.1.1,?_⟩,
      S.last.toHomeomorph.isEmbedding.comp A.embedded.2⟩
    intro x
    rw [mfderiv_comp x (S.last.contMDiff.mdifferentiable (by simp) _)
      (A.embedded.1.1.mdifferentiable (by simp) _)]
    exact (S.last.mfderivToContinuousLinearEquiv (by simp) _).injective.comp (A.embedded.1.2 x)
  dim := A.dim
  sphere := A.sphere
  inside := by
    rintro _ ⟨x,rfl⟩
    by_cases h : S.last (A.incl x) ∈ S.support
    · exact S.inside h
    have e : S.last (A.incl x) = A.incl x :=
      S.last.injective (S.fixed 1 _ h)
    change S.last (A.incl x) ∈ L.model.interior L
    rw [e]
    exact A.inside (mem_range_self x)
  orient := A.orient

lemma Shift.germ (u : A.domain) (hu : A.incl u ∉ S.support) :
    (S.last ∘ A.incl) =ᶠ[𝓝 u] A.incl :=
  (A.embedded.2.continuous.continuousAt.eventually
    (S.compact.isClosed.isOpen_compl.eventually_mem hu)).mono fun _ hy => S.fixed 1 _ hy

lemma Shift.crossing {B : Belt.Sphere L k} {x : L} {s : ℝ} {o : GEO12.Orientation L}
    (hx : x ∉ S.support) (h : Belt.Crossing o A B x s) :
    Belt.Crossing o (S.carry A) B x s := by
  obtain ⟨u,v,a,b,c,e,hu,hv,l,r,d,t,sg⟩ := h
  have eq := S.germ A u (hu.symm ▸ hx)
  refine ⟨u,v,a,b,c,e,eq.self_of_nhds.trans hu,hv,l,r,?_,t,sg⟩
  intro i
  change HEq _ (mfderiv A.domain.model L.model (S.last ∘ A.incl) u (a i))
  rw [eq.mfderiv_eq]
  exact d i

lemma Shift.label {W : Type} [TopologicalSpace W] {j : C(L,W)} {B : Belt.Sphere L k}
    {x y : L} (hx : x ∉ S.support) (hy : y ∉ S.support) (h : Belt.SameLabel j A B x y) :
    Belt.SameLabel j (S.carry A) B x y := by
  obtain ⟨D,t,sc,p,hp,a,b,ha,hb,h⟩ := h
  let H : C(I × A.domain,W) := ⟨fun z => j (S.f (z.1.val,A.incl z.2)),
    j.continuous.comp (S.smooth.continuous.comp
      (continuous_fst.subtype_val.prodMk (A.embedded.2.continuous.comp continuous_snd)))⟩
  have start (u) : H (0,u) = p (a u) := by
    change j (S.f (0,A.incl u)) = _
    rw [S.start]
    exact (congrFun ha u).symm
  let G := hp.liftHomotopy H a start
  have lift (t u) : p (G (t,u)) = j (S.f (t.val,A.incl u)) :=
    congrFun (hp.liftHomotopy_lifts H a start) (t,u)
  let a' : C(A.domain,D) := ⟨fun u => G (1,u),G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨D,t,sc,p,hp,a',b,funext (lift 1),hb,?_⟩
  intro z hz
  have out : z ∉ S.support := by rcases hz with rfl|hz; exact hx; rwa [mem_singleton_iff.mp hz]
  obtain ⟨u,v,hu,hv,e⟩ := h z hz
  have miss : A.incl u ∉ S.support := hu.symm ▸ out
  refine ⟨u,v,(S.fixed 1 _ miss).trans hu,hv,?_⟩
  have c : Continuous (fun t : I => G (t,u)) := G.continuous.comp (continuous_id.prodMk continuous_const)
  have same (t t' : I) : p (G (t,u)) = p (G (t',u)) := by
    rw [lift,lift,S.fixed t _ miss,S.fixed t' _ miss]
  exact (hp.const_of_comp c same 1 0).trans ((hp.liftHomotopy_zero H a start u).trans e)


variable {W : Type} [TopologicalSpace W] {G : Type} [DecidableEq L]
  (P : Belt.Passage M L W q n) (others : Fin m → Belt.Sphere L q)
  (o : GEO12.Orientation L) (label : L → Fin n × G) (sign : L → ℤ)

/-- All point data are recorded in the ambient level. Surviving points
stay fixed, even as the parametrized sphere changes. -/
structure Configuration (s : Finset L) (A : Belt.Sphere L q) : Prop where
  disjoint : Disjoint (range A.incl) (Belt.unionOf others)
  regular : ∀ i x, transverse A.domain L A.incl (P.belts i).toStratum x
  points : ∀ z i, z ∈ range A.incl ∧ z ∈ range (P.belts i).incl ↔ z ∈ s ∧ (label z).1 = i
  crossing : ∀ z ∈ s, Belt.Crossing o A (P.belts (label z).1) z (sign z)
  sheets : ∀ x ∈ s, ∀ y ∈ s, label x = label y →
    Belt.SameLabel P.upper A (P.belts (label x).1) x y

variable {P others o label sign A}

theorem erasePair {s : Finset L} (C : Configuration P others o label sign s A)
    {x y : L} (eq : label x = label y)
    (rem : Belt.Removal A (P.belts (label x).1)
      (Belt.unionOf others ∪ ⋃ j, ⋃ (_ : j ≠ (label x).1), range (P.belts j).incl) x y) :
    ∃ S : Shift (Belt.unionOf others),
      Configuration P others o label sign ((s.erase x).erase y) (S.carry A) := by
  obtain ⟨f,g,K,c,dis,inside,sm,bk,st,inv,last,out,fix⟩ := movePair rem
  let S : Shift (Belt.unionOf others) :=
    ⟨f,g,sm,bk,st,fun t => (inv _ t.property).1,K,c,inside,
      dis.mono_right subset_union_left,fun t => (inv _ t.property).2⟩
  have same {u : A.domain} {i : Fin n} (hit : S.last (A.incl u) ∈ range (P.belts i).incl) :
      A.incl u ∉ S.support ∧ A.incl u ∈ (s.erase x).erase y ∧ (label (A.incl u)).1 = i := by
    by_cases hi : i = (label x).1
    · subst i
      obtain ⟨m,l,r⟩ := (last u).mp hit
      obtain ⟨a,b⟩ := (C.points _ _).mp ⟨mem_range_self u,m⟩
      exact ⟨out _ m l r,Finset.mem_erase.mpr ⟨r,Finset.mem_erase.mpr ⟨l,a⟩⟩,b⟩
    have m : S.last (A.incl u) ∈ ⋃ j, ⋃ (_ : j ≠ (label x).1), range (P.belts j).incl :=
      mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hit⟩⟩
    have e : S.last (A.incl u) = A.incl u :=
      ((fix 1 (by simp) _ _ (.inr m)).mp rfl).symm
    obtain ⟨a,b⟩ := (C.points _ i).mp ⟨mem_range_self u,e ▸ hit⟩
    have l : A.incl u ≠ x := fun h => hi (b.symm.trans (congrArg (fun z => (label z).1) h))
    have r : A.incl u ≠ y := fun h => hi (b.symm.trans
      (congrArg Prod.fst ((congrArg label h).trans eq.symm)))
    exact ⟨fun h => Set.disjoint_left.mp dis h (.inr (e ▸ m)),
      Finset.mem_erase.mpr ⟨r,Finset.mem_erase.mpr ⟨l,a⟩⟩,b⟩
  have stays (z) (hz : z ∈ (s.erase x).erase y) : z ∈ s ∧ z ∉ S.support := by
    obtain ⟨r,h⟩ := Finset.mem_erase.mp hz
    obtain ⟨l,h⟩ := Finset.mem_erase.mp h
    obtain ⟨⟨u,rfl⟩,m⟩ := (C.points z _).mpr ⟨h,rfl⟩
    refine ⟨h,?_⟩
    by_cases hi : (label (A.incl u)).1 = (label x).1
    · rw [hi] at m
      exact out u m l r
    exact fun a => Set.disjoint_left.mp dis a (.inr (mem_iUnion.mpr
      ⟨_,mem_iUnion.mpr ⟨hi,m⟩⟩))
  refine ⟨S,⟨?_,?_,?_,?_,?_⟩⟩
  · apply Set.disjoint_left.mpr
    rintro _ ⟨u,rfl⟩ h
    have e : A.incl u = S.last (A.incl u) := (fix 1 (by simp) _ _ (.inl h)).mp rfl
    exact Set.disjoint_left.mp C.disjoint (mem_range_self u) (e.symm ▸ h)
  · intro i u v e
    have h := same (u := u) (i := i) ⟨v,e.symm⟩
    have p := S.germ A u h.1
    have t := C.regular i u v (p.self_of_nhds.symm.trans e)
    change LinearMap.range (mfderiv A.domain.model L.model (S.last ∘ A.incl) u).toLinearMap ⊔ _ = _
    rw [p.mfderiv_eq]
    exact t
  · intro z i
    constructor
    · rintro ⟨⟨u,rfl⟩,hit⟩
      have h := same (u := u) (i := i) hit
      change S.last (A.incl u) ∈ _ ∧ (label (S.last (A.incl u))).1 = i
      rw [show S.last (A.incl u) = A.incl u from S.fixed 1 _ h.1]
      exact h.2
    rintro ⟨hz,hi⟩
    obtain ⟨a,b⟩ := stays z hz
    obtain ⟨⟨u,rfl⟩,m⟩ := (C.points z i).mpr ⟨a,hi⟩
    exact ⟨⟨u,S.fixed 1 _ b⟩,m⟩
  · intro z hz
    exact S.crossing A (stays z hz).2 (C.crossing z (stays z hz).1)
  intro u hu v hv h
  exact S.label A (stays u hu).2 (stays v hv).2
    (C.sheets u (stays u hu).1 v (stays v hv).1 h)


theorem clear [ConnectedSpace M] [DecidableEq G] (hd : 5 ≤ L.dim) (hq : 2 ≤ q)
    (bound : q+3 ≤ L.dim) (iso : Belt.IsoOnLoops P.incoming)
    (reg : ∀ j i x, transverse (others j).domain L (others j).incl (P.belts i).toStratum x)
    {s : Finset L} (C : Configuration P others o label sign s A)
    (target : Fin n × G) (unit : ∀ z ∈ s, sign z = 1 ∨ sign z = -1)
    (inc : Incidences label sign s target) :
    ∃ S : Shift (Belt.unionOf others), ∃ z, label z = target ∧
      Configuration P others o label sign {z} (S.carry A) := by
  let goal (u : Finset L) := ∀ B, Configuration P others o label sign u B →
    ∃ S : Shift (Belt.unionOf others), ∃ z, label z = target ∧
      Configuration P others o label sign {z} (S.carry B)
  suffices h : goal s from h A C
  apply cancelInduction label sign target goal _ _ s unit inc
  · intro z hz _ B c
    exact ⟨Shift.refl _,z,hz,c⟩
  intro u x y hx hy ne eq opp ih B c
  have cy : Belt.Crossing o B (P.belts (label x).1) y (-(sign x : ℝ)) := by
    rw [eq,opp,Int.cast_neg,neg_neg]
    exact c.crossing y hy
  have rem := Belt.prove_cancellation P hd hq bound iso o B others c.disjoint reg
    c.regular _ x y _ ne (c.crossing x hx) cy (c.sheets x hx y hy eq)
  obtain ⟨S,hS⟩ := erasePair c eq rem
  obtain ⟨T,z,hz,single⟩ := ih _ hS
  exact ⟨S.trans T,z,hz,single⟩

end Clearing

theorem positionUpper (W : Window J q r) (chosen : W.faces.Nonempty)
    (I : Isotopy J W.b) :
    ∃ V : Window J q r, Positioned W V ∧
      ∃ e : W.nextFeet ≃ V.nextFeet, ∀ f p, ∃ x : level J.h W.b,
        x.val = f.val p ∧ (I.move (x,1)).val = (e f).val p := by
  rcases layerSize W.high with ⟨_,empty,_⟩|⟨pos,dim⟩
  · refine ⟨W,Positioned.refl W,Equiv.refl _,fun f => ?_⟩
    exact False.elim ((show f.val ∉ W.nextFeet by simp [empty]) f.property)
  have low : Batch J q 0 W.b W.n W.lower := by
    rcases layerBatch W.low with ⟨h,_,_⟩|L
    · rcases layerSize W.low with ⟨_,_,e⟩|⟨p,_⟩
      · exact (chosen.ne_empty e).elim
      exact (p.ne' h).elim
    exact L
  have high := (layerBatch W.high).resolve_left (fun h => pos.ne' h.1)
  obtain ⟨s,i,⟨P⟩⟩ := Shrink.endPiece low
  obtain ⟨t,k,⟨Q⟩⟩ := Simultaneous.firstPiece high
  obtain ⟨D⟩ := Batching.Band.existsBand P Q
  obtain ⟨g,B,L,_⟩ := Shrink.changeLayer D I W.high
  let f : Sheet R (q+1) r → Sheet R (q+1) r := fun w => D.iso I ∘ w
  have inj : Function.Injective f := fun w v h => funext fun p =>
    (D.iso I).injective (congrFun h p)
  let V : Window J q r := { W with upper := g, nextFeet := f '' W.nextFeet, nextFaces := B, high := L }
  let e : W.nextFeet ≃ V.nextFeet := Equiv.Set.image f W.nextFeet inj
  have act (w : W.nextFeet) (p) : ∃ x : level J.h W.b, x.val = w.val p ∧
      (I.move (x,1)).val = (e w).val p := by
    let x : level J.h W.b := ⟨_,((layerMarkings W.high).1 _ w.property).2.1 (mem_range_self p)⟩
    exact ⟨x,rfl,(D.atTop I x).symm⟩
  exact ⟨V,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,I,e,act⟩,e,act⟩

namespace Assembly
open LayerPosition LayerPair LayerRows Filter
variable {W : Window J q (r+1)} {F : Sheet R (r+2) q}
  {T U V : Sheet R (q+1) (r+1)} {b : ℝ} {I N : Isotopy J b}
  {E : Type} [TopologicalSpace E] {p : E → R.W.X}

lemma uniqueAct (a : Act I T U) (c : Act I T V) : U = V := by
  funext w
  obtain ⟨x,hx,ex⟩ := a w
  obtain ⟨y,hy,ey⟩ := c w
  rw [show x = y from Subtype.ext (hx.trans hy.symm)] at ex
  exact ex.symm.trans ey

lemma combineAct (a : Act I T U) (c : Act N U V) :
    Act (LayerTransport.combine I N) T V := by
  intro w
  obtain ⟨x,hx,ex⟩ := a w
  obtain ⟨y,hy,ey⟩ := c w
  refine ⟨x,hx,?_⟩
  change (N.move (I.move (x,1),1)).val = _
  rw [show I.move (x,1) = y from Subtype.ext (ex.trans hy.symm)]
  exact ey

lemma combineSupport {A : Set R.W.X} (a : Supported I A) (c : Supported N A) :
    Supported (LayerTransport.combine I N) A := by
  obtain ⟨K,hK,sK,dK,fK⟩ := a
  obtain ⟨L,hL,sL,dL,fL⟩ := c
  refine ⟨K ∪ L,hK.union hL,union_subset sK sL,disjoint_union_left.mpr ⟨dK,dL⟩,?_⟩
  intro x hx t
  change N.move (I.move (x,t),t) = x
  rw [fK x (fun h => hx (.inl h)),fL x (fun h => hx (.inr h))]

lemma staysApart {A : Set R.W.X} (s : Supported I A) (a : Act I T U)
    (h : Disjoint (range (axis T)) A) : Disjoint (range (axis U)) A := by
  obtain ⟨K,_,_,dis,fix⟩ := s
  apply disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ m
  obtain ⟨x,hx,ex⟩ := a (t,Crossing.disk 0)
  have eq : (I.move (x,1)).val = axis U t := ex
  have out : (I.move (x,1)).val ∉ K := fun e => disjoint_left.mp dis e (eq.symm ▸ m)
  have inj := I.smooth.1.1
  have same : (I.move (x,1),(1 : unitInterval)) = (x,1) :=
    inj (Prod.ext (fix _ out 1) rfl)
  rw [show I.move (x,1) = x from congrArg Prod.fst same] at eq
  exact disjoint_left.mp h ⟨t,hx.symm.trans eq⟩ m

open CategoryTheory JointTopology.DiskCopies
/-- Lift the moving axis starting at the specified lift. The domain pair
has empty subspace, so every intermediate map is a map of pairs even
when the axis crosses a belt. -/
theorem carryClass (hp : regularCover p) {I : Isotopy J W.b} (a : Act I T U)
    {z : Classes p W} (h : AxisClass p W T z) : AxisClass p W U z := by
  obtain ⟨f,w,gen,proj,rfl⟩ := h
  let X := HandleData.Sphere (q+1)
  let g : C(X,E) := ⟨fun v => (f.map v).val,continuous_subtype_val.comp f.map.hom.continuous⟩
  let j : C(X,level J.h W.b) :=
    ⟨fun v => ⟨p (g v),(f.map v).property⟩,
      ((P202.Topology.covering_to_library hp.1).continuous.comp g.continuous).subtype_mk _⟩
  have cm : Continuous I.move := continuous_fst.comp I.smooth.2.1.continuous
  let H : C(unitInterval × X,R.W.X) :=
    ⟨fun v => (I.move (j v.2,v.1)).val,
      continuous_subtype_val.comp (cm.comp ((j.continuous.comp continuous_snd).prodMk continuous_fst))⟩
  have start (v) : H (0,v) = p (g v) := congrArg Subtype.val (I.start (j v))
  let cov := P202.Topology.covering_to_library hp.1
  let L := cov.liftHomotopy H g start
  have lift (t v) : p (L (t,v)) = H (t,v) :=
    congrFun (cov.liftHomotopy_lifts H g start) (t,v)
  let G : C(unitInterval × X,fullLift p (Cut W)) :=
    ⟨fun v => ⟨L v,show p (L v) ∈ Cut W by
        rw [show p (L v) = H v from lift v.1 v.2]; exact (I.move (j v.2,v.1)).property⟩,L.continuous.subtype_mk _⟩
  let u : SpherePair q ⟶ LevelPair p W :=
    ⟨TopCat.ofHom ⟨fun v => G (1,v),G.continuous.comp (continuous_const.prodMk continuous_id)⟩,
      fun _ h => False.elim h⟩
  let motion : P202Specs.PrismHomotopy.PairHomotopy f u :=
    ⟨⟨G,fun v => Subtype.ext (cov.liftHomotopy_zero H g start v),fun _ => rfl⟩,
      fun _ x => False.elim x.property⟩
  refine ⟨u,w,gen,fun v => ?_,?_⟩
  · obtain ⟨x,hx,ex⟩ := a (v,Crossing.disk 0)
    refine (lift 1 v).trans ?_
    change (I.move (j v,1)).val = _
    rw [show j v = x from Subtype.ext ((proj v).trans hx.symm)]
    exact ex
  have eq : pushH q f = pushH q u :=
    (Singular.relativeHomology_conditional ℤ ℤ motion q).1
  rw [eq]

end Assembly

namespace Assembly
open LayerPosition LayerPair Filter
variable {W : Window J q (r+1)} {T U : Sheet R (q+1) (r+1)}
  {D : Model J W.b} {M : GEO12.Manifold} {P : Belt.Passage M D.M R.W.X q W.n}
  {l : Fin W.n ≃ ↥W.faces} {A : Belt.Sphere D.M q}
  {others : Fin W.m → Belt.Sphere D.M q} {u : Fin W.m ≃ ↥W.nextFeet}

/-- The normal derivative test only depends on the germ of the axis.
Every remaining hit is outside the compact set on which it moved. -/
lemma regularAtSurvivors {I : Isotopy J W.b} (a : Act I T U)
    (mark : Marked J W.b T) (reg : ∀ G ∈ W.faces, Regular G T)
    {K : Set R.W.X} (ck : IsCompact K)
    (fix : ∀ x : level J.h W.b, x.val ∉ K → ∀ t, I.move (x,t) = x)
    (survive : ∀ s, axis U s ∈ ⋃ G ∈ W.faces, range (axis G) → axis T s ∉ K) :
    ∀ G ∈ W.faces, Regular G U := by
  let := R.W.smooth.topologicalManifold.hausdorff
  have same (s) (hs : axis T s ∉ K) : axis U s = axis T s := by
    obtain ⟨x,hx,ex⟩ := a (s,Crossing.disk 0)
    rw [fix x (by rw [hx]; exact hs)] at ex
    exact ex.symm.trans hx
  intro G hg s hit
  have out := survive s (mem_iUnion₂.mpr ⟨G,hg,hit⟩)
  rw [same s out] at hit
  obtain ⟨e,he,hs,X,hX,sur⟩ := reg G hg s hit
  refine ⟨e,he,hs,X,?_,sur⟩
  have ct : ContinuousAt (axis T ∘ e.symm) 0 :=
    (axisContinuous mark).continuousAt.comp (e.symm.continuousAt he.1)
  rw [hs] at out
  filter_upwards [hX,ct.eventually (ck.isClosed.isOpen_compl.eventually_mem out)] with v hv off
  rw [same _ off]
  exact hv

lemma inFamily {n k i j : ℕ} {S : Set (Sheet R (i+1) j)}
    {B : Fin n → Belt.Sphere D.M k} {e : Fin n ≃ ↥S}
    (h : ∀ a, Represents D (B a) (e a).val) (x : D.M) :
    D.inc x ∈ ⋃ G ∈ S, range (axis G) ↔ x ∈ Belt.unionOf B := by
  constructor
  · intro m
    obtain ⟨G,hg,hG⟩ := mem_iUnion₂.mp m
    obtain ⟨a,ha⟩ := e.surjective ⟨G,hg⟩
    exact mem_iUnion.mpr ⟨a,((h a).mem x).mpr (by rw [ha]; exact hG)⟩
  intro m
  obtain ⟨a,ha⟩ := mem_iUnion.mp m
  exact mem_iUnion₂.mpr ⟨_,(e a).property,((h a).mem x).mp ha⟩

/-- One Whitney move on the marked level. It misses every upper core
and leaves the surviving intersections unchanged, including their germs. -/
theorem decrease (mark : Marked J W.b T) (reg : ∀ G ∈ W.faces, Regular G T)
    (belts : ∀ i, Represents D (P.belts i) (l i).val)
    (test : Represents D A T) (upper : ∀ j, Represents D (others j) (u j).val)
    {i : Fin W.n} {x y : D.M} (hx : x ∈ range A.incl ∩ range (P.belts i).incl)
    (rem : Belt.Removal A (P.belts i) (Belt.forbidden P i others) x y) :
    ∃ I : Isotopy J W.b, Supported I (Axes W) ∧
      ∃ U, Act I T U ∧ Marked J W.b U ∧ (∀ G ∈ W.faces, Regular G U) ∧
        Hits W U ⊂ Hits W T := by
  obtain ⟨f,g,K,ck,dis,_,sm,bk,st,inv,last,out,fix⟩ := movePair rem
  obtain ⟨I,act,off⟩ := LayerPosition.shift D f g K sm bk st
    (fun t => (inv _ t.property).1) ck (fun t => (inv _ t.property).2)
  have supp : Supported I (Axes W) := by
    refine ⟨D.inc '' K,ck.image D.inc.continuous,?_,?_,off⟩
    · rw [← D.image]
      exact image_subset_range _ _
    apply disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ m
    exact disjoint_left.mp dis hz (.inl ((inFamily upper z).mp m))
  obtain ⟨U,a,m⟩ := LayerPosition.marked I T mark
  have old : D.inc x ∈ Hits W T :=
    ⟨(test.mem x).mp hx.1,mem_iUnion₂.mpr ⟨_,(l i).property,((belts i).mem x).mp hx.2⟩⟩
  obtain ⟨e,_,he⟩ := test
  have move (v : A.domain) : axis U (e v) = D.inc (f (1,A.incl v)) := by
    obtain ⟨w,hw,ew⟩ := a (e v,Crossing.disk 0)
    exact ew.symm.trans (act 1 (A.incl v) w (hw.trans (he v).symm)).1
  have kept (v : A.domain) (hit : f (1,A.incl v) ∈ Belt.unionOf P.belts) :
      A.incl v ∉ K ∧ A.incl v ≠ x := by
    obtain ⟨j,hj⟩ := mem_iUnion.mp hit
    by_cases eq : j = i
    · subst j
      obtain ⟨m,l,r⟩ := (last v).mp hj
      exact ⟨out v m l r,l⟩
    have other : f (1,A.incl v) ∈ Belt.forbidden P i others :=
      .inr (mem_iUnion₂.mpr ⟨j,eq,hj⟩)
    have atStart : A.incl v = f (1,A.incl v) := (fix 1 (by simp) _ _ other).mp rfl
    rw [← atStart] at other hj
    exact ⟨fun h => disjoint_left.mp dis h other,fun h =>
      disjoint_left.mp (P.apart eq) hj (h.symm ▸ hx.2)⟩
  have survives (s) (hit : axis U s ∈ ⋃ G ∈ W.faces, range (axis G)) :
      axis T s ∉ D.inc '' K ∧ axis U s = axis T s ∧ axis U s ≠ D.inc x := by
    obtain ⟨v,rfl⟩ := e.surjective s
    rw [move] at hit ⊢
    obtain ⟨hK,hx⟩ := kept v ((inFamily belts _).mp hit)
    rw [(inv 1 (by simp)).2 _ hK]
    refine ⟨?_,he v,fun eq => hx (D.emb.injective eq)⟩
    rintro ⟨z,hz,eq⟩
    exact hK (D.emb.injective (eq.trans (he v).symm) ▸ hz)
  refine ⟨I,supp,U,a,m,regularAtSurvivors a mark reg (ck.image D.inc.continuous) off
    (fun s h => (survives s h).1),?_,?_⟩
  · rintro _ ⟨⟨s,rfl⟩,hit⟩
    exact ⟨⟨s,(survives s hit).2.1.symm⟩,hit⟩
  intro sub
  obtain ⟨⟨s,hs⟩,hit⟩ := sub old
  exact (survives s (hs.symm ▸ hit)).2.2 hs

end Assembly

namespace Assembly
open SmoothLevel LayerPosition LayerPair LayerRows LayerFramedBands
variable {W : Window J q (r+1)} {F : Sheet R (r+2) q}
  {E : Type} [TopologicalSpace E] [SimplyConnectedSpace E] {p : E → R.W.X}

/-- Iterate on the actual finite intersection set. At each stage lift the
composite isotopy from the original banded sphere, so its meridian class
is the same and the local pair theorem can be applied again. -/
theorem makeTest (hd : 6 ≤ d+1) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (dim : q+(r+2) = d+1) (conn : ConnectedEnds R) (iso : IncomingIso R)
    (chosen : F ∈ W.faces) (old : Longitude.Atlas.Slice J 0) (D : Longitude.Atlas.Slice J W.b)
    (ot : ∀ U ∈ W.nextFeet, ∀ G ∈ W.faces, Regular G U)
    (hp : regularCover p) (S : Spanning W F) {z : Classes p W}
    (axisClass : AxisClass p W S.early z) (mer : Meridian p W F z) :
    ∃ Z : Window J q (r+1), Thinned W Z ∧ Nonempty (Test Z F) := by
  obtain ⟨pc,P,ip,ep,l,belts⟩ := markedPassage W hq conn iso ⟨F,chosen⟩ old D
  obtain ⟨others,u,upper⟩ := upperSpheres W D
  have start : Marked J W.b S.early := S.thin.1 ▸ S.marked
  obtain ⟨I,supp,T,a,mark,reg⟩ :=
    LayerPosition.extra W hd hq bound dim conn iso F chosen (model D) S.early start S.apart
  suffices ∀ n : ℕ, ∀ (I : Isotopy J W.b) (T : Sheet R (q+1) (r+1)),
      Supported I (Axes W) → Act I S.early T → Marked J W.b T →
      (∀ G ∈ W.faces, Regular G T) → (Hits W T).ncard = n →
      ∃ Z : Window J q (r+1), Thinned W Z ∧ Nonempty (Test Z F) from
    this _ I T supp a mark reg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro N U s b m regular hn
    have cls := carryClass hp b axisClass
    have dis := staysApart s b S.apart
    have test := represents D U m
    obtain ⟨fin,result⟩ := LayerPair.pair W hd hq bound dim conn iso F chosen p hp U
      m dis regular ot z cls mer (model D) P ip ep l belts (sphere D U m) test others u upper
    rcases result with ⟨once,miss⟩ | ⟨i,x,y,_,hx,_,_,rem⟩
    · obtain ⟨Z,thin,_,A,_⟩ :=
        LayerTransport.transport W hd hq bound dim conn iso F chosen S N s U b m once miss
      exact ⟨Z,thin,⟨A⟩⟩
    obtain ⟨L,t,V,c,mv,rv,lt⟩ := decrease m regular belts test upper hx rem
    have smaller := Set.ncard_lt_ncard lt fin
    rw [hn] at smaller
    exact ih _ smaller _ V (combineSupport s t) (combineAct b c) mv rv rfl

theorem onRegularWindow (hd : 6 ≤ d+1) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (dim : q+(r+2) = d+1) (conn : ConnectedEnds R) (iso : IncomingIso R)
    (van : Vanishes R q) (chosen : F ∈ W.faces)
    (ot : ∀ U ∈ W.nextFeet, ∀ G ∈ W.faces, Regular G U) :
    ∃ Z : Window J q (r+1), Thinned W Z ∧ Nonempty (Test Z F) := by
  have cover : ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SimplyConnectedSpace Y)
      (f : Y → R.W.X), regularCover f := by
    let : ConnectedSpace R.W.X := conn.1
    obtain ⟨x⟩ := (inferInstance : Nonempty R.W.X)
    obtain ⟨sc,hp,_⟩ := Handles.covers R.W x
    exact ⟨_,_,sc,_,hp⟩
  obtain ⟨Y,_,sc,p,hp⟩ := cover
  obtain ⟨all,away⟩ := Exterior.liftedLevels W hq bound conn iso ⟨F,chosen⟩ hp
  have outside : SimplyConnectedSpace (p ⁻¹' LayerRows.Outside W) := by
    have eq : LayerRows.Outside W = Exterior.punctured (level J.h W.b) W.faces := by
      ext x
      simp [LayerRows.Outside,LayerRows.Cut,Exterior.punctured]
    rw [eq]
    exact away
  obtain ⟨⟨old⟩,⟨D⟩,_⟩ := slices W
  have row := LayerRows.row W hd hq bound dim conn iso van p hp F chosen
  obtain ⟨S,z,hz,mer⟩ :=
    LayerFramedBands.span W hd hq bound dim conn iso F chosen (model D) ot p hp all outside row
  exact makeTest hd hq bound dim conn iso chosen old D ot hp S hz mer

/-- The preliminary isotopy is a single motion for the entire upper batch.
It preserves the lower level, so the same marked face is selected. -/
theorem position (hd : 6 ≤ d+1) (hq : 2 ≤ q) (bound : q+4 ≤ d+1)
    (dim : q+(r+2) = d+1) (conn : ConnectedEnds R) (iso : IncomingIso R)
    (chosen : F ∈ W.faces) :
    ∃ V : Window J q (r+1), Positioned W V ∧ F ∈ V.faces ∧
      ∀ U ∈ V.nextFeet, ∀ G ∈ V.faces, Regular G U := by
  obtain ⟨D⟩ := (slices W).2.1
  obtain ⟨I,_,reg⟩ := LayerPosition.upper W hd hq bound dim conn iso F chosen (model D)
  obtain ⟨V,h,e,a⟩ := positionUpper W ⟨F,chosen⟩ I
  have faces := h.2.2.2.2.2.2.1
  refine ⟨V,h,by rw [faces]; exact chosen,?_⟩
  intro U hu G hg
  obtain ⟨T,ht⟩ := e.surjective ⟨U,hu⟩
  obtain ⟨Z,c,_,good⟩ := reg T.val T.property
  have act : Act I T.val U := by
    have r := a T
    rw [ht] at r
    exact r
  rw [uniqueAct act c]
  exact good G (faces ▸ hg)

end Assembly

theorem higher : higherType := by
  intro d q r R J W hd hq h conn iso van F chosen
  have dim := ((layerSize W.low).resolve_left (fun e => (show W.faces.Nonempty from
    ⟨F,chosen⟩).ne_empty e.2.2)).2
  have bound : q+4 ≤ d+1 := by omega
  obtain ⟨V,pos,hf,reg⟩ := Assembly.position hd hq bound dim conn iso chosen
  obtain ⟨Z,thin,test⟩ := Assembly.onRegularWindow hd hq bound dim conn iso van hf reg
  exact ⟨J,Z,⟨V,pos,thin⟩,test⟩

theorem removeLayer : localType := removeWith higher

theorem reduce : reduceType := reduceWith removeLayer

theorem two : twoType := twoWith reduce

namespace Marking
open IndexGeometry.TOP08.Geometry

/-- Change the dimension index of a smooth presentation without changing
its carrier, its topology or its markings. -/
def body (M : Space) {n : ℕ} (e : M.dim = n) : Body n :=
  ⟨M,M.kind,e ▸ M.presentation⟩

lemma boundary_eq (M : Space) {n : ℕ} (e : M.dim = n) :
    boundary (body M e).smooth = M.model.boundary M := by
  subst n
  exact (Atlas.boundary M).symm

lemma charts_iff (M : Space) {n : ℕ} (e : M.dim = n) {k : ℕ}
    (s : Set (SmoothManifolds.ModelData.Euclidean k)) (f : s → M) (x : s) :
    charts (body M e).smooth s f x ↔ charts M.presentation s f x := by
  subst n
  rfl

def collar {A M : Space} (ea : A.dim = d) (em : M.dim = d+1)
    (i : BoundaryMarking A M) (c : CollarChart i) :
    HandleData.Collar (body A ea).smooth (body M em) i.incl := by
  have h := Atlas.collars A M i c
  refine ⟨c.width,c.positive,fun p => c.enter (p.1,p.2.val),h.1,?_,h.2.2.1,?_⟩
  · rw [boundary_eq,Atlas.boundary]
    exact h.2.1
  intro z k s f x hx
  refine Iff.trans (and_congr_left' (charts_iff A ea s (Prod.fst ∘ f) x)) ?_
  exact (h.2.2.2 z k s f x hx).trans (charts_iff M em _ _ _).symm

variable {B : IncomingManifold}

/-- Use the given collars of a marked cobordism, choosing an actual chart
in each specified germ. There is no side in this specialization. -/
def ofMarked (C : MarkedCobordism B) : Region B.M.dim := by
  let D := voidLevel.{0} (B.M.dim-1)
  letI : IsEmpty D.X := inferInstanceAs (IsEmpty (ULift.{0} Empty))
  letI : CompactSpace C.W := C.compact
  let radius : Radius := ⟨1/2,by constructor <;> norm_num⟩
  have eo := Nat.succ.inj (C.outgoing.dim.symm.trans C.incoming.dim)
  refine {
    W := body C.W C.incoming.dim
    S := D
    dim := fun ⟨x⟩ => isEmptyElim x
    side := isEmptyElim
    chart := ⟨IsOpenEmbedding.of_isEmpty _,fun x => isEmptyElim x⟩
    compact := ?_
    escape := fun _ _ => ⟨radius,fun p => isEmptyElim p⟩
    A := body B.M rfl
    B := body C.M₁ eo
    leftClosed := (boundary_eq _ _).trans C.incoming.noBoundary
    rightClosed := (boundary_eq _ _).trans C.outgoing.noBoundary
    lo := C.incoming.incl
    hi := C.outgoing.incl
    left := collar rfl C.incoming.dim C.incoming C.incomingCollar.property.choose
    right := collar eo C.incoming.dim C.outgoing C.outgoingCollar.property.choose
    apart := C.disjoint
    ends := C.boundary.symm.trans (boundary_eq _ _).symm
    bottom := isEmptyElim
    top := isEmptyElim
    corners := ⟨radius,fun p => isEmptyElim p⟩ }
  intro r
  rw [Set.eq_empty_of_isEmpty {p : (D.X × Radius) × unitInterval | p.1.2.val < r.val},
    image_empty,compl_empty]
  exact (show IsCompact (univ : Set C.W) from isCompact_univ)

theorem twoMarked (C : MarkedCobordism B) (hd : 6 ≤ C.W.dim) (h : IsHCobordism C) :
    ∃ J : Height (ofMarked C), ∃ xs, Ordered J xs ∧ ∀ x ∈ xs, x.1 = 2 ∨ x.1 = 3 := by
  rw [C.incoming.dim] at hd
  exact two (ofMarked C) hd B.connected h.1 h.2

end Marking

end IndexGeometry.TOP08.LayerRemoval
