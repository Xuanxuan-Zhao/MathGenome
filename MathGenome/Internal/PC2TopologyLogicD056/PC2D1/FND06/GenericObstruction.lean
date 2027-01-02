import Mathlib.Data.List.Shortlex
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.GenericObstruction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LevelCertificates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_07
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.D01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C05_08

namespace PC2D1.FND06.GenericObstruction
open FND05.SequenceTrees GroundCodes LevelCertificates Projective Analytic MeasureTheory
open C02_01 Filter Topology
open scoped ENNReal symmDiff Ordinal
attribute [local instance] cantorPolish
noncomputable section

private lemma vnInj : Function.Injective vn := by
  have m {i j} (h : i < j) : vn i ∈ vn j := by
    have e : vn j = ZFSet.range (fun k : Fin j => vn k.val) := by rw [vn]
    rw [e,ZFSet.mem_range]
    exact ⟨⟨i,h⟩,rfl⟩
  intro i j e
  rcases lt_trichotomy i j with h|h|h
  · have t := m h
    rw [e] at t
    exact (ZFSet.mem_irrefl _ t).elim
  · exact h
  · have t := m h
    rw [e] at t
    exact (ZFSet.mem_irrefl _ t).elim

private lemma display {z : Cantor} {r : RealCode} {c : ℕ → V}
    (s : Segment (frame (bits z)) r c)
    (hn : numbers (bits z) = actual (frame (bits z)) c)
    {a} (ha : (frame (bits z)).node a) (k : ℕ) :
    extract z a k ↔ vn k ∈ c a := by
  rw [s.2.2.1.2 a ha]
  unfold extract
  rw [hn]
  exact ⟨fun ⟨y,e,_,h⟩ => ⟨y,e,h⟩,fun ⟨y,e,h⟩ => ⟨y,e,nodeOf s.1 e,h⟩⟩

private lemma proj (I r) : nongeneric I r = Prod.fst '' cert I r := by
  classical
  ext x
  constructor
  · rintro ⟨u,⟨A,c,s,a,ha,hu⟩,ht,hx⟩
    obtain ⟨w,hw,hA,hn,_⟩ := complete A r c s
    let z : Cantor := fun k => decide (w k)
    have hz : bits z = w := by ext k; simp [bits,z]
    subst A
    have he : extract z a = u := by
      funext k
      apply propext
      rw [display (by rw [hz]; exact s) (by rw [hz]; exact hn)
        (by rw [hz]; exact ha) k,hu]
      simp [vnInj.eq_iff]
    refine ⟨(x,z),?_,rfl⟩
    change valid r (bits z) ∧ _
    refine ⟨hz.symm ▸ hw,a,?_,?_,?_,?_⟩
    · simpa only [hz] using ha
    · change ∀ y, (frame (bits z)).edge y a → ∃ k, numbers (bits z) y k
      rw [hz,hn]
      intro y e
      obtain ⟨k,_,h⟩ := (hu (c y)).mp ((s.2.2.1.2 a ha _).mpr ⟨y,e,rfl⟩)
      exact ⟨k,nodeOf s.1 e,h.symm⟩
    · exact he.symm ▸ ht
    · exact he.symm ▸ hx
  · rintro ⟨⟨x,z⟩,⟨hv,a,ha,hnum,ht,hx⟩,rfl⟩
    obtain ⟨c,s,_,hn,_⟩ := sound r (bits z) hv
    refine ⟨extract z a,⟨_,c,s,a,ha,fun v => ?_⟩,ht,hx⟩
    constructor
    · intro h
      obtain ⟨y,e,rfl⟩ := (s.2.2.1.2 a ha v).mp h
      obtain ⟨k,hk⟩ := hnum y e
      refine ⟨k,⟨y,e,hk⟩,?_⟩
      change numbers (bits z) y k at hk
      rw [hn] at hk
      exact hk.2.symm
    · rintro ⟨k,hk,rfl⟩
      exact (display s hn ha k).mp hk

private lemma digit {X : Type} [MeasurableSpace X] {z : X → Cantor}
    (hz : Measurable z) (n : ℕ) : Measurable fun x => bits (z x) n :=
  measurableSet_setOfPred.mp ((measurable_pi_apply n |>.comp hz) (measurableSet_singleton true))

private lemma arBorel {X : Type} [Encodable X] {p : RealCode → RealCode → X → Prop}
    (h : Ar p) (r : RealCode) (x : X) : Measurable fun z : Cantor => p r (bits z) x := by
  induction h with
  | eq | lt | left => exact measurable_const
  | right => exact digit measurable_id _
  | and _ _ a b => exact (a x).and (b x)
  | or _ _ a b => exact (a x).or (b x)
  | imp _ _ a b => exact (a x).imp (b x)
  | iff _ _ a b => exact (a x).iff (b x)
  | neg _ a => exact (a x).not
  | all e _ a =>
    obtain ⟨D,_,f,hf,_⟩ := e
    let := Function.Surjective.countable hf
    exact Measurable.forall fun y => a (x,y)
  | ex e _ a =>
    obtain ⟨D,_,f,hf,_⟩ := e
    let := Function.Surjective.countable hf
    exact Measurable.exists fun y => a (x,y)

private lemma cylEq (x : Cantor) (n : ℕ) : cylinder (initial x n) = PiNat.cylinder x n := by
  ext y
  simp only [FND05.SequenceTrees.cylinder,initial,Set.mem_ofPred_eq,List.length_ofFn,List.ofFn_inj,
    PiNat.mem_cylinder_iff,funext_iff,Fin.forall_iff, Fin.val_cast]

private lemma openCyl (s : List Bool) : IsOpen (cylinder s) := by
  rcases (cylinder s).eq_empty_or_nonempty with e|⟨x,h⟩
  · rw [e]; exact isOpen_empty
  have e : cylinder s = PiNat.cylinder x s.length := by
    rw [← cylEq, show initial x s.length = s from h]
  rw [e]
  exact PiNat.isOpen_cylinder (fun _ => Bool) x s.length

private lemma extBorel (a k : ℕ) :
    Measurable fun p : Cantor × Cantor => extract p.2 a k :=
  Measurable.exists fun _ => (digit measurable_snd _).and (digit measurable_snd _)

private lemma testBorel (I : Ideal) (a : ℕ) :
    Measurable fun p : Cantor × Cantor => test I (extract p.2 a) := by
  cases I with
  | null =>
    exact Measurable.forall fun _ => Measurable.forall fun _ =>
      (Measurable.forall fun _ => measurable_const.imp (extBorel a _)).imp measurable_const
  | meager =>
    exact Measurable.forall fun _ => Measurable.forall fun _ =>
      Measurable.exists fun _ => (extBorel a _).and measurable_const

private lemma covBorel (I : Ideal) (a : ℕ) :
    Measurable fun p : Cantor × Cantor => p.1 ∈ covered I (extract p.2 a) := by
  have h (n : ℕ) : Measurable fun p : Cantor × Cantor => p.1 ∈ opened (extract p.2 a) n :=
    Measurable.exists fun s => (extBorel a _).and
      (measurableSet_setOfPred.mp (measurable_fst (openCyl s).measurableSet))
  cases I with
  | null => simp only [covered,Set.mem_iInter]; exact Measurable.forall h
  | meager => simp only [covered,Set.mem_iUnion,Set.mem_compl_iff]; exact Measurable.exists fun n => (h n).not


private lemma mono {I A B} (h : negligible I B) (e : A ⊆ B) : negligible I A := by
  cases I with
  | null => exact measure_mono_null e h
  | meager => exact IsMeagre.mono e h

private lemma unions {I} {ι : Type*} [Countable ι] {A : ι → Set Cantor}
    (h : ∀ i, negligible I (A i)) : negligible I (⋃ i, A i) := by
  cases I with
  | null => exact measure_iUnion_null h
  | meager => exact isMeagre_iUnion h

private lemma hull {I A} (h : negligible I A) :
    ∃ B, A ⊆ B ∧ MeasurableSet B ∧ negligible I B := by
  cases I with
  | null => exact exists_measurable_superset_of_null h
  | meager =>
    obtain ⟨S,hs,hc,hsub⟩ := isMeagre_iff_countable_union_isNowhereDense.mp h
    let := hc.to_subtype
    refine ⟨⋃ s : S, closure s.val,?_, MeasurableSet.iUnion fun _ =>
      isClosed_closure.measurableSet, isMeagre_iUnion fun s => (hs _ s.property).closure.isMeagre⟩
    intro x hx
    obtain ⟨s,ht,hx⟩ := hsub hx
    exact Set.mem_iUnion.mpr ⟨⟨s,ht⟩,subset_closure hx⟩

private lemma openBound {u} (h : test .null u) (n : ℕ) :
    coin (opened u n) ≤ (1/2 : ℝ≥0∞)^n := by
    classical
    let S := {s : List Bool // listed u n s}
    let U (l : List S) := ⋃ s ∈ l.map Subtype.val, cylinder s
    have hd : Directed (· ⊆ ·) U := by
      intro l m
      refine ⟨l ++ m,?_,?_⟩ <;> simp [U,Set.subset_def] <;> grind
    have e : opened u n = ⋃ l, U l := by
      ext x
      simp only [opened,U,Set.mem_ofPred_eq,Set.mem_iUnion,List.mem_map]
      constructor
      · rintro ⟨s,hs,hx⟩
        exact ⟨[⟨s,hs⟩],s,⟨_,List.mem_cons_self,rfl⟩,hx⟩
      · rintro ⟨l,s,⟨t,_,rfl⟩,hx⟩
        exact ⟨_,t.property,hx⟩
    rw [e,hd.measure_iUnion]
    refine iSup_le fun l => h n (l.map Subtype.val) ?_
    intro s hs
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hs
    exact t.property

private lemma elemSmall {I u} (h : test I u) : negligible I (covered I u) := by
  classical
  cases I with
  | null =>
    change coin (⋂ n, opened u n) = 0
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (1 / 2 : ℝ≥0∞) < 1 by norm_num))
    apply Eventually.of_forall
    intro n
    refine (measure_mono (Set.iInter_subset (opened u) n)).trans ?_
    exact openBound h n
  | meager =>
    apply isMeagre_iUnion
    intro n
    rw [IsMeagre,compl_compl]
    apply residual_of_dense_open
    · exact isOpen_iff_forall_mem_open.mpr fun x ⟨s,hs,hx⟩ =>
        ⟨_,fun _ hy => ⟨s,hs,hy⟩,openCyl s,hx⟩
    · intro x
      rw [mem_closure_iff]
      intro U hU hx
      obtain ⟨_,⟨y,k,rfl⟩,_,e⟩ :=
        (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).exists_subset_of_mem_open hx hU
      obtain ⟨t,ht,z,hz,hzt⟩ := h n (initial y k)
      rw [cylEq] at hz
      exact ⟨z,e hz,t,ht,hzt⟩

private lemma ltBits {X : Type} [MeasurableSpace X] {z : X → Cantor}
    {i j : X → ℕ} (hz : Measurable z) (hi : Measurable i) (hj : Measurable j) :
    Measurable fun x => (frame (bits (z x))).lt (i x) (j x) := by
  have h : Measurable fun p : Cantor × (ℕ × ℕ) =>
      (frame (bits p.1)).lt p.2.1 p.2.2 :=
    measurable_from_prod_countable_left fun p => digit (z := id) measurable_id (Encodable.encode (Query.lt p.1 p.2))
  exact h.comp (hz.prodMk (hi.prodMk hj))

private lemma checks (I r) :
    Measurable fun p : Cantor × Cantor => arithmetic r (bits p.2) ∧
      ∃ a, (frame (bits p.2)).node a ∧
      (∀ y, (frame (bits p.2)).edge y a → ∃ k, numbers (bits p.2) y k) ∧
      test I (extract p.2 a) ∧ p.1 ∈ covered I (extract p.2 a) := by
  have h : Measurable fun p : Cantor × Cantor => arithmetic r (bits p.2) := (arBorel complexity r 0).comp measurable_snd
  exact h.and (Measurable.exists fun a =>
    (Measurable.exists fun _ => digit measurable_snd _).and
    ((Measurable.forall fun _ => (digit measurable_snd _).imp
      (Measurable.exists fun _ => digit measurable_snd _)).and
      ((testBorel I a).and (covBorel I a))))


private def prior (A : Frame) (c : ℕ → V) (i : ℕ) : Set V :=
  {z | ∃ x, A.dom i x ∧ c x = z}

private def afterStage (A : Frame) (c : ℕ → V) (i : ℕ) : Set V :=
  {z | ∃ x, (A.dom i x ∨ A.born i x) ∧ c x = z}

variable {A : Frame} {c : ℕ → V} {r : RealCode}

private lemma domNode {i x} (h : A.dom i x) : A.node x := by
  obtain ⟨j,_,e⟩ := h
  exact ⟨j,e⟩

private lemma truthEq (s : Segment A r c) (i : ℕ) (p : F) (v : Env)
    (hv : ∀ x ∈ v, A.dom i x) :
    eval A (trace r (actual A c)) i p v ↔ setTruth (prior A c i) r p (v.map c) := by
  have hc := s.2.2.1
  have atom (v : Env) (hv : ∀ x ∈ v, A.dom i x) (a b : ℕ) (R : Rel) (S : V → V → Prop)
      (e : ∀ x y, A.node x → A.node y → (R x y ↔ S (c x) (c y))) :
      atom₂ R v a b ↔ ∃ x y, (v.map c)[a]? = some x ∧ (v.map c)[b]? = some y ∧ S x y := by
    simp only [List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,y,h,k,l⟩
      exact ⟨_,_,⟨x,h,rfl⟩,⟨y,k,rfl⟩,(e _ _ (domNode (hv _ (List.mem_of_getElem? h)))
        (domNode (hv _ (List.mem_of_getElem? k)))).mp l⟩
    · rintro ⟨_,_,⟨x,h,rfl⟩,⟨y,k,rfl⟩,l⟩
      exact ⟨x,y,h,k,(e _ _ (domNode (hv _ (List.mem_of_getElem? h)))
        (domNode (hv _ (List.mem_of_getElem? k)))).mpr l⟩
  induction p generalizing v with
  | eq a b =>
    exact atom v hv a b Eq Eq fun _ _ hx hy => ⟨congrArg c,fun h => hc.1 hx hy h⟩
  | mem a b =>
    apply atom v hv a b A.edge (· ∈ ·)
    intro x y hx hy
    rw [hc.2 y hy]
    constructor
    · exact fun e => ⟨x,e,rfl⟩
    · rintro ⟨z,e,h⟩
      exact (hc.1 (nodeOf s.1 e) hx h : z = x) ▸ e
  | pred a =>
    simp only [setTruth,eval,atom₁,trace,actual,List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,h,k,⟨_,e⟩,hk⟩
      exact ⟨_,⟨x,h,rfl⟩,k,e,hk⟩
    · rintro ⟨_,⟨x,h,rfl⟩,k,e,hk⟩
      exact ⟨x,h,k,⟨domNode (hv _ (List.mem_of_getElem? h)),e⟩,hk⟩
  | neg p ih => exact not_congr (ih v hv)
  | conj p q hp hq => exact and_congr (hp v hv) (hq v hv)
  | ex p ih =>
    rw [eval,setTruth]
    constructor
    · rintro ⟨x,hx,h⟩
      refine ⟨_,⟨x,hx,rfl⟩,?_⟩
      have h' : ∀ y ∈ x :: v, A.dom i y := by simp [hx]; exact hv
      exact (ih _ h').mp h
    · rintro ⟨_,⟨x,hx,rfl⟩,h⟩
      have h' : ∀ y ∈ x :: v, A.dom i y := by simp [hx]; exact hv
      exact ⟨x,hx,(ih _ h').mpr h⟩


private lemma memSubset (s : Segment A r c) {i : ℕ} {d : Datum} (hd : allowed A i d) (z : V) :
    z ∈ subset A (semantics A r c) i d c ↔
      z ∈ prior A c i ∧ setTruth (prior A c i) r d.1 (z :: d.2.map c) := by
  rw [subset,ZFSet.mem_range]
  have eq (x) (hx : A.dom i x) :=
    truthEq s i d.1 (x :: d.2) (by simp [hx]; exact hd)
  constructor
  · rintro ⟨⟨x,hx,h⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,(eq x hx).mp h⟩
  · rintro ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨⟨x,hx,(eq x hx).mpr h⟩,rfl⟩

private lemma afterSub {B : Frame} {g : ℕ → V} {i j : ℕ}
    (s : Segment A r c) (t : Segment B r g) (hi : A.stage i) (hj : B.stage j)
    (e : prior A c i = prior B g j) : afterStage A c i ⊆ afterStage B g j := by
  have lift (v : Env) (h : ∀ x ∈ v, A.dom i x) :
      ∃ w : Env, (∀ y ∈ w, B.dom j y) ∧ v.map c = w.map g := by
    induction v with
    | nil => exact ⟨[],by simp⟩
    | cons x v ih =>
      obtain ⟨y,hy,ey⟩ := (show c x ∈ prior B g j from
        e ▸ (show c x ∈ prior A c i from ⟨x,h x (by simp),rfl⟩))
      obtain ⟨w,hw,ew⟩ := ih fun a ha => h a (by simp [ha])
      exact ⟨y :: w,by simp [hy]; exact hw, by simp [ey,ew]⟩
  intro z hz
  obtain ⟨d,hd,rfl⟩ := (successors s i hi z).mp hz
  obtain ⟨w,hw,ew⟩ := lift d.2 hd
  apply (successors t j hj _).mpr
  refine ⟨(d.1,w),hw,ZFSet.ext fun u => ?_⟩
  rw [memSubset t (i := j) (d := (d.1,w)) hw,memSubset s hd,e,ew]

private abbrev height (s : Segment A r c) (i : ℕ) := (s.2.1.apply i).rank

private lemma below (s : Segment A r c) (i : ℕ) (a : Ordinal.{0})
    (h : a < height s i) : ∃ j, A.lt j i ∧ height s j = a := by
  induction i using s.2.1.induction with
  | h i ih =>
    unfold height at h
    rw [Acc.rank_eq,Ordinal.lt_iSup_iff] at h
    obtain ⟨⟨j,hj⟩,l⟩ := h
    rcases (show a ≤ height s j from Order.lt_succ_iff.mp l).eq_or_lt with e | e
    · exact ⟨j,hj,e.symm⟩
    obtain ⟨k,hk,ek⟩ := ih j hj e
    exact ⟨k,s.1.trans _ _ _ hk hj,ek⟩

private lemma agree (r : RealCode) (a : Ordinal.{0}) :
    ∀ {A B : Frame} {c g : ℕ → V} (s : Segment A r c) (t : Segment B r g)
      {i j}, A.stage i → B.stage j → height s i = a → height t j = a →
        afterStage A c i = afterStage B g j := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have sub : ∀ {A B : Frame} {c g : ℕ → V} (s : Segment A r c) (t : Segment B r g)
        {i j}, height s i = a → height t j = a → prior A c i ⊆ prior B g j := by
      rintro A B c g s t i j ei ej z ⟨x,⟨k,hk,hx⟩,rfl⟩
      have l : height s k < a := ei ▸ (show height s k < height s i from
        Acc.rank_lt_of_rel (s.2.1.apply i) hk)
      obtain ⟨m,hm,em⟩ := below t j _ (l.trans_eq ej.symm)
      have eq := ih _ l s t (s.1.typed _ _ hk).1 (t.1.typed _ _ hm).1 rfl em
      have h : c x ∈ afterStage B g m := eq ▸
        (show c x ∈ afterStage A c k from ⟨x,.inr hx,rfl⟩)
      obtain ⟨y,hy,ey⟩ := h
      refine ⟨y,?_,ey⟩
      rcases hy with ⟨n,hn,hy⟩|hy
      · exact ⟨n,t.1.trans _ _ _ hn hm,hy⟩
      · exact ⟨m,hm,hy⟩
    intro A B c g s t i j hi hj ei ej
    have e := Set.Subset.antisymm (sub s t ei ej) (sub t s ej ei)
    exact Set.Subset.antisymm (afterSub s t hi hj e) (afterSub t s hj hi e.symm)


private def pool (r : RealCode) (a : Ordinal.{0}) : Set V :=
  {z | ∃ A c, ∃ s : Segment A r c, ∃ i, A.stage i ∧ height s i = a ∧ z ∈ afterStage A c i}

private lemma poolCount (r a) : (pool r a).Countable := by
  rcases (pool r a).eq_empty_or_nonempty with e|⟨_,A,c,s,i,hi,ei,_⟩
  · rw [e]; exact Set.countable_empty
  apply (Set.countable_range c).mono
  rintro z ⟨B,g,t,j,hj,ej,hz⟩
  rw [agree r a t s hj hi ej ei] at hz
  obtain ⟨x,_,e⟩ := hz
  exact ⟨x,e⟩

private lemma coInter {X : Type} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A B : Set X} (ha : coanalytic A)
    (hb : MeasurableSet B) : coanalytic (A ∩ B) := by
  rw [coanalytic_iff,Set.compl_inter,Set.union_eq_iUnion]
  apply analytic_iUnion
  rintro (_|_)
  · exact analytic_of_borel hb.compl
  · exact ha

private lemma coCert (I r) : coanalytic (cert I r) := by
  let W : Set (Cantor × Cantor) := {p | WellFounded (frame (bits p.2)).lt}
  have hw : coanalytic W := by
    let D : Set ((Cantor × Cantor) × Baire) := {q | ∀ n,
      (frame (bits q.1.2)).lt (q.2 (n+1)) (q.2 n)}
    have hm : MeasurableSet D := (Measurable.forall fun n =>
      ltBits (measurable_fst.snd) (measurable_snd.eval (a := n+1))
        (measurable_snd.eval (a := n))).setOf
    have he : Wᶜ = Prod.fst '' D := by
      ext p
      simp only [W, Set.mem_compl_iff, Set.mem_ofPred_eq,wellFounded_iff_isEmpty_descending_chain,
        not_isEmpty_iff]
      constructor
      · rintro ⟨⟨f,hf⟩⟩
        exact ⟨(p,f),hf,rfl⟩
      · rintro ⟨⟨p,f⟩,hf,rfl⟩
        exact ⟨⟨f,hf⟩⟩
    rw [coanalytic_iff,he]
    exact analytic_projection (analytic_of_borel hm)
  convert coInter hw (checks I r).setOf using 1
  ext p
  simp only [cert,valid,W,Set.mem_ofPred_eq,Set.mem_inter_iff]
  tauto

private lemma projectCo {G : Set (Cantor × Cantor)} (h : coanalytic G) :
    sigma 2 (Prod.fst '' G) :=
  D01_01.sigma_projection 2 (D01_01.promotion 1 (A := G) (.inr h)).1

theorem certificates : Expected.certificates := by
  intro I r
  exact ⟨coCert I r,proj I r,(proj I r).symm ▸ projectCo (coCert I r)⟩


/-- Bound the disjoint sum of the selected stage orders. -/
private lemma bounded {I r} {B : Set Cantor} (hb : MeasurableSet B)
    {f : Cantor → Cantor} (hf : Measurable f) (h : ∀ x ∈ B, (x,f x) ∈ cert I r) :
    ∃ b : Ordinal.{0}, b < ω₁ ∧ ∀ x (hx : x ∈ B) i,
      (((h x hx).1.2).apply i).rank < b := by
  let R (p q : Cantor × ℕ) := p.1 = q.1 ∧ q.1 ∈ B ∧
    (frame (bits (f q.1))).lt p.2 q.2
  have m : MeasurableSet {p : (Cantor × ℕ) × (Cantor × ℕ) | R p.1 p.2} :=
    (measurableSet_eq_fun measurable_fst.fst measurable_snd.fst).inter
      ((measurable_snd.fst hb).inter (ltBits (hf.comp measurable_snd.fst)
        measurable_fst.snd measurable_snd.snd).setOf)
  have wf : WellFounded R := by
    constructor
    rintro ⟨x,i⟩
    by_cases hx : x ∈ B
    · induction i using (h x hx).1.2.induction with
      | h i ih =>
        constructor
        rintro ⟨y,j⟩ ⟨e,_,l⟩
        change y = x at e
        subst y
        exact ih j l
    · constructor
      exact fun _ e => (hx e.2.1).elim
  obtain ⟨b,hb',hr⟩ := C02_07.relation_bound R
    ((standardAnalytic_iff _).mpr (analytic_of_borel m)) wf
  refine ⟨b,hb',fun x hx i => lt_of_le_of_lt ?_ (hr (x,i))⟩
  induction i using (h x hx).1.2.induction with
  | h i ih =>
    rw [Acc.rank_eq]
    apply Ordinal.iSup_le
    rintro ⟨j,hj⟩
    exact Order.succ_le_iff.mpr ((ih j hj).trans_lt
      (Acc.rank_lt_of_rel (wf.apply (x,i)) (show R (x,j) (x,i) from ⟨rfl,hx,hj⟩)))

private lemma selectedSmall {I r} {B : Set Cantor} (hb : MeasurableSet B)
    {f : Cantor → Cantor} (hf : Measurable f) (h : ∀ x ∈ B, (x,f x) ∈ cert I r) :
    negligible I B := by
  obtain ⟨b,hb',hr⟩ := bounded hb hf h
  let D := ⋃ a ∈ Set.Iio b, pool r a
  have hd : D.Countable := (Cardinal.countable_Iio_of_lt_omega_one hb').biUnion
    fun a _ => poolCount r a
  let readSet (v : V) : RealCode := fun k => vn k ∈ v
  let S := {v ∈ D | test I (readSet v)}
  have hc : S.Countable := hd.mono fun _ e => e.1
  let := hc.to_subtype
  apply mono (B := ⋃ v : S, covered I (readSet v.val)) (unions fun v => elemSmall v.property.2)
  intro x hx
  obtain ⟨hv,a,ha,_,ht,hx'⟩ := h x hx
  obtain ⟨c,s,_,hn,_⟩ := sound r (bits (f x)) hv
  have eq : extract (f x) a = readSet (c a) := funext fun k => propext (display s hn ha k)
  obtain ⟨i,hi⟩ := ha
  have hm : c a ∈ D := Set.mem_iUnion₂.mpr
    ⟨height s i,hr x hx i,_,c,s,i,s.1.stageOf i a hi,rfl,a,.inr hi,rfl⟩
  apply Set.mem_iUnion.mpr
  refine ⟨⟨c a,hm,eq ▸ ht⟩,?_⟩
  change x ∈ covered I (readSet (c a))
  rw [← eq]
  exact hx'


private lemma unionSmall {I A B} (h : negligible I A) (k : negligible I B) :
    negligible I (A ∪ B) := by
  rw [Set.union_eq_iUnion]
  apply unions
  rintro (_|_)
  · exact k
  · exact h

private lemma bitDelta {B : Set Cantor} {G : Set (Cantor × Cantor)}
    (hb : MeasurableSet B) (hg : coanalytic G)
    (sub : ∀ x y, (x,y) ∈ G → x ∈ B)
    (total : ∀ x ∈ B, ∃! y, (x,y) ∈ G) (n : ℕ) :
    delta 2 {x | ∃ y, (x,y) ∈ G ∧ y n = true} := by
  let A (b : Bool) : Set Cantor := {x | ∃ y, (x,y) ∈ G ∧ y n = b}
  have hs (b) : sigma 2 (A b) := by
    have e : A b = Prod.fst '' (G ∩ {p | p.2 n = b}) := by
      ext x
      exact ⟨fun ⟨y,h⟩ => ⟨(x,y),h,rfl⟩,by rintro ⟨⟨x,y⟩,h,rfl⟩; exact ⟨y,h⟩⟩
    rw [e]
    exact projectCo (coInter hg ((show Measurable (fun p : Cantor × Cantor => p.2 n) from measurable_snd.eval) (measurableSet_singleton b)))
  have ec : (A true)ᶜ = Bᶜ ∪ A false := by
    ext x
    constructor
    · intro h
      by_cases hx : x ∈ B
      · obtain ⟨y,hy,_⟩ := total x hx
        exact .inr ⟨y,hy,Bool.eq_false_iff.mpr fun e => h ⟨y,hy,e⟩⟩
      · exact .inl hx
    · rintro (h|⟨z,hz,ez⟩) ⟨y,hy,ey⟩
      · exact h (sub x y hy)
      · have e := (total x (sub x y hy)).unique hy hz
        rw [e,ez] at ey
        contradiction
  refine ⟨hs true,?_⟩
  change sigma 2 (A true)ᶜ
  rw [ec,Set.union_eq_iUnion]
  apply D01_01.sigma_iUnion
  rintro (_|_)
  · exact hs false
  · exact (D01_01.promotion 1 (A := Bᶜ) (.inl (analytic_of_borel hb.compl))).1

theorem obstruction : Expected.obstruction := by
  classical
  intro I reg r B hb hsub
  let P := cert I r ∩ Prod.fst ⁻¹' B
  obtain ⟨G,hg,hgp,hunique⟩ := C05_08.uniformization P
    (coInter (coCert I r) (measurable_fst hb))
  have tot (x) (hx : x ∈ B) : ∃! y, (x,y) ∈ G := by
    apply hunique
    have hx' := hsub hx
    rw [proj] at hx'
    obtain ⟨⟨x,y⟩,hy,rfl⟩ := hx'
    exact ⟨y,hy,hx⟩
  let A (n : ℕ) : Set Cantor := {x | ∃ y, (x,y) ∈ G ∧ y n = true}
  choose C hc he using fun n => reg (A n)
    (bitDelta hb hg (fun _ _ h => (hgp h).2) tot n)
  obtain ⟨E,he',hm,hs⟩ := hull (unions he)
  let f : Cantor → Cantor := fun x n => if x ∈ C n then true else false
  have hf : Measurable f := Measurable.of_eval fun n =>
    Measurable.ite (hc n) measurable_const measurable_const
  have sel : ∀ x ∈ B \ E, (x,f x) ∈ cert I r := by
    rintro x ⟨hx,hxe⟩
    obtain ⟨y,hy,hu⟩ := tot x hx
    have eq : f x = y := by
      funext n
      have hn : x ∉ A n ∆ C n := fun h => hxe (he' (Set.mem_iUnion.mpr ⟨n,h⟩))
      unfold f
      split
      next h =>
        have ha : x ∈ A n := by
          by_contra h'
          exact hn (Set.mem_symmDiff.mpr (.inr ⟨h,h'⟩))
        obtain ⟨z,hz,e⟩ := ha
        rw [hu z hz] at e
        exact e.symm
      next h =>
        exact (Bool.eq_false_iff.mpr fun e =>
          hn (Set.mem_symmDiff.mpr (.inl ⟨⟨y,hy,e⟩,h⟩))).symm
    rw [eq]
    exact (hgp hy).1
  exact mono (unionSmall (selectedSmall (hb.diff hm) hf sel) hs) (by grind)

theorem existence : Expected.existence := by
  intro I reg r
  by_contra h
  have hs := obstruction I reg r Set.univ MeasurableSet.univ
    (fun x _ => by by_contra hx; exact h ⟨x,hx⟩)
  cases I with
  | null =>
    change coin Set.univ = 0 at hs
    unfold coin at hs
    rw [measure_univ] at hs
    exact one_ne_zero hs
  | meager => exact not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty hs

theorem smallness : Expected.smallness := by
  intro I reg r
  obtain ⟨B,hb,he⟩ := reg _ (certificates I r).2.2
  obtain ⟨E,hsub,hm,hs⟩ := hull he
  have sub : B \ E ⊆ nongeneric I r := by
    rintro x ⟨hx,hxe⟩
    by_contra hn
    exact hxe (hsub (Set.mem_symmDiff.mpr (.inr ⟨hx,hn⟩)))
  have h := obstruction I (fun A ha => reg A ha.1) r _ (hb.diff hm) sub
  apply mono (unionSmall h hs)
  intro x hx
  by_cases he' : x ∈ E
  · exact .inr he'
  refine .inl ⟨?_,he'⟩
  by_contra hn
  exact he' (hsub (Set.mem_symmDiff.mpr (.inl ⟨hx,hn⟩)))


private abbrev Wd := List Bool

private lemma coord (x : Cantor) (s : Wd) :
    x ∈ cylinder s ↔ ∀ i b, s[i]? = some b → x i = b := by
  change initial x s.length = s ↔ _
  constructor
  · intro h i b e
    rw [← h] at e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
    simp [initial]
  · intro h
    apply List.ext_getElem (by simp [initial])
    intro i _ hi
    simpa [initial] using h i _ (List.getElem?_eq_getElem hi)

private lemma inCyl (s : Wd) : (cylinder s).Nonempty := by
  refine ⟨fun i => s[i]?.getD false, (coord _ _).mpr ?_⟩
  intro i b e
  simp [e]

private lemma pref {s : Wd} {x : Cantor} {k : ℕ} (hk : s.length ≤ k) :
    s <+: initial x k ↔ x ∈ cylinder s := by
  rw [List.prefix_iff_getElem?,coord]
  constructor
  · intro h i b e
    obtain ⟨l,rfl⟩ := List.getElem?_eq_some_iff.mp e
    simpa [initial,l.trans_le hk] using h i l
  · intro h i l
    simp [initial,l.trans_le hk,h i _ (List.getElem?_eq_getElem l)]

private lemma narrower {s t : Wd} (h : s <+: t) : cylinder t ⊆ cylinder s := by
  intro x hx
  apply (pref (x := x) h.length_le).mp
  rw [show initial x t.length = t from hx]
  exact h

private lemma compatible (s t : Wd) :
    (cylinder s ∩ cylinder t).Nonempty ↔ (∃ v, s ++ v = t) ∨ (∃ v, t ++ v = s) := by
  change _ ↔ s <+: t ∨ t <+: s
  constructor
  · rintro ⟨x,h,k⟩
    exact List.prefix_or_prefix_of_prefix ((pref (le_max_left s.length t.length)).mpr h)
      ((pref (le_max_right s.length t.length)).mpr k)
  · rintro (h|h)
    · obtain ⟨x,hx⟩ := inCyl t
      exact ⟨x,narrower h hx,hx⟩
    · obtain ⟨x,hx⟩ := inCyl s
      exact ⟨x,hx,narrower h hx⟩

private lemma mass (s : Wd) : coin (cylinder s) = (1/2 : ℝ≥0∞)^s.length := by
  obtain ⟨x,h⟩ := inCyl s
  have e : cylinder s = PiNat.cylinder x s.length := by
    rw [← cylEq,show initial x s.length = s from h]
  rw [e,coin,PiNat.cylinder_eq_pi,Measure.infinitePi_pi _ (by intros; apply measurableSet_singleton)]
  have pow := Finset.prod_const (s := Finset.range s.length) (1/2 : ℝ≥0∞)
  rw [Finset.card_range] at pow
  refine Eq.trans (Finset.prod_congr rfl ?_) pow
  intro i _
  rw [ProbabilityTheory.bernoulliMeasure_apply _ (measurableSet_singleton _)]
  cases x i <;> norm_num [unitInterval.toNNReal,unitInterval.symm]
  all_goals
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.coe_toReal,NNReal.coe_mk]
    rfl

private lemma countMass (n k : ℕ) (L : List Wd) (hd : L.Nodup)
    (hl : ∀ s ∈ L, s.length = k) :
    coin (⋃ s ∈ L, cylinder s) ≤ (1/2 : ℝ≥0∞)^n ↔ L.length * 2^n ≤ 2^k := by
  have hd' : (↑L.toFinset : Set Wd).PairwiseDisjoint FND05.SequenceTrees.cylinder := by
    intro s hs t ht ne
    apply Set.disjoint_left.mpr
    intro x h g
    change initial x s.length = s at h
    change initial x t.length = t at g
    rw [hl s (List.mem_toFinset.mp hs)] at h
    rw [hl t (List.mem_toFinset.mp ht)] at g
    exact ne (h.symm.trans g)
  have e : (⋃ s ∈ L, cylinder s) = ⋃ s ∈ L.toFinset, cylinder s := by simp
  rw [e,measure_biUnion_finset hd' (fun s _ => (openCyl s).measurableSet),
    Finset.sum_congr rfl (g := fun _ => (1/2 : ℝ≥0∞)^k)
      (fun s hs => by rw [mass,hl s (List.mem_toFinset.mp hs)]),
    Finset.sum_const,List.toFinset_card_of_nodup hd,nsmul_eq_mul,
    ← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_div,ENNReal.toReal_one,
    ENNReal.toReal_natCast,ENNReal.toReal_ofNat,div_pow,one_pow,← mul_div_assoc,mul_one]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  norm_cast

private def fine (u : RealCode) :=
  ∀ n k (L : List Wd), L.Nodup → (∀ t ∈ L, t.length = k ∧
    ∃ s, listed u n s ∧ s <+: t) → L.length * 2^n ≤ 2^k

private lemma fineIff (u : RealCode) : test .null u ↔ fine u := by
  classical
  constructor
  · intro h n k L hd ht
    apply (countMass n k L hd (fun s hs => (ht s hs).1)).mp
    refine le_trans (measure_mono ?_) (openBound h n)
    apply Set.iUnion₂_subset
    intro t h'
    obtain ⟨s,hs,e⟩ := (ht t h').2
    exact fun _ hx => ⟨s,hs,narrower e hx⟩
  · intro h n L hl
    let k := L.toFinset.sup List.length
    let T : Finset Wd := (Finset.univ.image (List.ofFn (n := k) (α := Bool))).filter
      (fun t => ∃ s ∈ L, s <+: t)
    have hT (t) (ht : t ∈ T.toList) : t.length = k ∧ ∃ s, listed u n s ∧ s <+: t := by
      obtain ⟨e,s,hs,p⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp ht)
      obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp e
      exact ⟨List.length_ofFn,_,hl s hs,p⟩
    refine le_trans (measure_mono ?_) ((countMass n k _ T.nodup_toList
      (fun t ht => (hT t ht).1)).mpr (h n k _ T.nodup_toList hT))
    apply Set.iUnion₂_subset
    intro s hs x hx
    refine Set.mem_iUnion₂.mpr ⟨initial x k,Finset.mem_toList.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨fun i => x i.val,Finset.mem_univ _,rfl⟩,s,hs,?_⟩),?_⟩
    · exact (pref (show s.length ≤ k from Finset.le_sup (List.mem_toFinset.mpr hs))).mpr hx
    · rw [cylEq]; exact PiNat.self_mem_cylinder _ _


open private tPR tPair tId tFst tSnd tFixed tEncode tNumPair tQuerylt tQueryborn
  tQueryedge tQuerynumeral enumPR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.LevelCertificates

section
variable {X Y : Type} [Encodable X] [Primcodable Y]

private lemma lenT {a : X → List Y} (h : Term a) : Term (fun x => (a x).length) :=
  tPR List.length Primrec.list_length h

private lemma getT {a : X → List Y} {b : X → ℕ} (h : Term a) (k : Term b) :
    Term (fun x => (a x)[b x]?) :=
  tPR (fun p : List Y × ℕ => p.1[p.2]?) Primrec.list_getElem? (tPair h k)

private lemma someT [Inhabited Y] {a : X → Y} (h : Term a) : Term (fun x => some (a x)) :=
  tPR some Primrec.option_some h

private lemma appT {a b : X → Wd} (h : Term a) (k : Term b) :
    Term (fun x => a x ++ b x) :=
  tPR (fun p : Wd × Wd => p.1 ++ p.2) Primrec.list_append (tPair h k)

private lemma mulT {a b : X → ℕ} (h : Term a) (k : Term b) :
    Term (fun x => a x * b x) :=
  tPR (fun p : ℕ × ℕ => p.1 * p.2) Primrec.nat_mul (tPair h k)

private lemma powT {a b : X → ℕ} (h : Term a) (k : Term b) :
    Term (fun x => a x ^ b x) :=
  tPR (fun p : ℕ × ℕ => p.1 ^ p.2) (Primrec₂.unpaired'.mp Nat.Primrec.pow) (tPair h k)
end

local macro "arithCert" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumPR ℕ | exact enumPR Bool | exact enumPR (List Bool) | exact enumPR (List (List Bool))
      | exact tId | apply tFst | apply tSnd | apply getT | apply someT | apply lenT
      | apply appT | apply mulT | apply powT | apply tEncode | apply tFixed | apply tNumPair
      | apply tQuerylt | apply tQueryedge | apply tQueryborn | apply tQuerynumeral)

private lemma arShow : Ar showsCode := by
  unfold showsCode Frame.node frame numbers LevelCertificates.read
  arithCert

private lemma arTest (I : Ideal) : Ar (fun _ u (_ : ℕ) => test I u) := by
  cases I with
  | null =>
    simp only [fineIff,fine,List.nodup_iff_getElem?_ne_getElem?,Ne,List.mem_iff_getElem?,
      List.prefix_iff_exists_append_eq,← not_lt,listed]
    arithCert
    all_goals repeat' first | exact tId | apply tFst | apply tSnd
  | meager =>
    simp only [test,compatible,listed]
    arithCert

private lemma pointEq (x u : RealCode) (n : ℕ) :
    streamOf x ∈ opened u n ↔ ∃ s, listed u n s ∧
      ∀ i b, s[i]? = some b → (x i ↔ b = true) := by
  simp only [opened,Set.mem_ofPred_eq,coord]
  have e (i : ℕ) (b : Bool) : streamOf x i = b ↔ (x i ↔ b = true) := by
    cases b <;> simp [streamOf]
  simp only [e]

private lemma arPoint (I : Ideal) : Ar (fun x u (_ : ℕ) => streamOf x ∈ covered I u) := by
  cases I <;> simp only [covered,Set.mem_iUnion,Set.mem_iInter,Set.mem_compl_iff,pointEq,listed] <;>
    arithCert
  all_goals repeat' first | exact tId | apply tSnd


theorem effective : Expected.effective := by
  refine ⟨complexity,?_,arShow,fun I => ⟨Ar.and (arTest I) (arPoint I),?_⟩⟩
  · unfold frame LevelCertificates.read
    arithCert
  · intro r x
    rw [proj]
    constructor
    · rintro ⟨⟨x,z⟩,⟨⟨ha,hw⟩,a,hn,he,ht,hx⟩,rfl⟩
      exact ⟨bits z,extract z a,a,ha,hw,⟨hn,he,fun _ => Iff.rfl⟩,ht,hx⟩
    · rintro ⟨w,u,a,ha,hw,⟨hn,he,hu⟩,ht,hx⟩
      have e : bits (streamOf w) = w := by ext i; simp [bits,streamOf]
      have d : extract (streamOf w) a = u := by
        unfold extract
        rw [e]
        exact funext fun k => propext (hu k).symm
      refine ⟨(x,streamOf w),?_,rfl⟩
      simp only [cert,Set.mem_ofPred_eq,e]
      exact ⟨⟨ha,hw⟩,a,hn,he,d.symm ▸ ht,d.symm ▸ hx⟩

private lemma afterDef (s : Segment A r c) {i} (hi : A.stage i) :
    afterStage A c i = definables r (prior A c i) := by
  ext z
  change (∃ x, (A.dom i x ∨ A.born i x) ∧ c x = z) ↔ _
  rw [successors s i hi]
  constructor
  · rintro ⟨d,hd,rfl⟩
    refine ⟨d.1,d.2.map c,?_,memSubset s hd⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hd x hx,rfl⟩
  · rintro ⟨p,v,hv,h⟩
    have lift : ∃ w : Env, (∀ x ∈ w, A.dom i x) ∧ w.map c = v := by
      clear h
      induction v with
      | nil => exact ⟨[],by simp⟩
      | cons y v ih =>
        obtain ⟨x,hx,rfl⟩ := hv y (by simp)
        obtain ⟨w,hw,rfl⟩ := ih fun a ha => hv a (by simp [ha])
        exact ⟨x :: w,by simp [hx]; exact hw,by simp⟩
    obtain ⟨w,hw,rfl⟩ := lift
    refine ⟨(p,w),hw,ZFSet.ext fun y => ?_⟩
    exact (memSubset s (i := i) (d := (p,w)) hw y).trans (h y).symm

private lemma priorLevel (s : Segment A r c) (i : ℕ) :
    prior A c i = levelAt r (height s i) := by
  induction i using s.2.1.induction with
  | h i ih =>
    rw [levelAt]
    ext z
    constructor
    · rintro ⟨x,⟨j,hj,hx⟩,rfl⟩
      refine ⟨height s j,Acc.rank_lt_of_rel (s.2.1.apply i) hj,?_⟩
      rw [← ih j hj,← afterDef s (s.1.typed _ _ hj).1]
      exact ⟨x,.inr hx,rfl⟩
    · rintro ⟨b,hb,hz⟩
      obtain ⟨j,hj,rfl⟩ := below s i b hb
      rw [← ih j hj,← afterDef s (s.1.typed _ _ hj).1] at hz
      obtain ⟨x,hx,rfl⟩ := hz
      refine ⟨x,?_,rfl⟩
      rcases hx with ⟨k,hk,hx⟩|hx
      · exact ⟨k,s.1.trans _ _ _ hk hj,hx⟩
      · exact ⟨j,hj,hx⟩

private lemma heightCountable (s : Segment A r c) (i) : height s i < ω₁ := by
  induction i using s.2.1.induction with
  | h i ih =>
    unfold height
    rw [Acc.rank_eq]
    apply Ordinal.iSup_lt_omega_one
    exact fun j => (Cardinal.isSuccLimit_omega 1).succ_lt (ih j.val j.property)

theorem groundCountableStage {u : RealCode} (h : ground r u) :
    ∃ a < ω₁, realSet u ∈ levelAt r a := by
  obtain ⟨B,g,s,a,⟨i,hi⟩,hu⟩ := h
  obtain ⟨j,hj⟩ := s.1.limit _ (s.1.stageOf _ _ hi)
  refine ⟨height s j,heightCountable s j,?_⟩
  rw [← priorLevel s]
  refine ⟨a,⟨i,hj,hi⟩,ZFSet.ext fun y => ?_⟩
  rw [hu,realSet,ZFSet.mem_range]
  exact ⟨fun ⟨k,hk,e⟩ => ⟨⟨k,hk⟩,e⟩,fun ⟨k,e⟩ => ⟨k.val,k.property,e⟩⟩

theorem groundInL {u : RealCode} (h : ground r u) : inL r (realSet u) := by
  obtain ⟨a,_,ha⟩ := groundCountableStage h
  exact ⟨a,ha⟩

theorem levelMono (r : RealCode) : Monotone (levelAt r) := by
  intro a b hab x hx
  rw [levelAt] at hx
  obtain ⟨i,hi,hx⟩ := hx
  rw [levelAt]
  exact ⟨i,hi.trans_le hab,hx⟩

theorem levelTrans {a : Ordinal.{0}} {x y : V} (hx : x ∈ levelAt r a) (hy : y ∈ x) :
    y ∈ levelAt r a := by
  rw [levelAt] at hx
  obtain ⟨i,hi,p,v,_,h⟩ := hx
  exact levelMono r hi.le ((h y).mp hy).1

theorem levelSucc (r : RealCode) (a : Ordinal.{0}) :
    levelAt r (Order.succ a) = definables r (levelAt r a) := by
  ext x
  rw [levelAt]
  constructor
  · rintro ⟨i,hi,h⟩
    rcases (Order.lt_succ_iff.mp hi).eq_or_lt with e|l
    · exact e ▸ h
    have hx : x ∈ levelAt r a := by
      rw [levelAt]
      exact ⟨i,l,h⟩
    refine ⟨.mem 0 1,[x],by simpa using hx,fun y => ?_⟩
    simp only [setTruth,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,
      exists_and_left]
    constructor
    · exact fun hy => ⟨levelTrans hx hy,y,rfl,x,rfl,hy⟩
    · rintro ⟨_,_,rfl,_,rfl,hy⟩
      exact hy
  · exact fun h => ⟨a,Order.lt_succ a,h⟩

private lemma countDef {D : Set V} (hd : D.Countable) :
    (definables r D).Countable := by
  let := hd.to_subtype
  let S (d : F × List D) : Set V :=
    {x | ∀ y : V, y ∈ x ↔ y ∈ D ∧ setTruth D r d.1 (y :: d.2.map Subtype.val)}
  have hc (d) : (S d).Countable := by
    apply Set.Subsingleton.countable
    intro x hx y hy
    exact ZFSet.ext fun z => (hx z).trans (hy z).symm
  apply (Set.countable_iUnion hc).mono
  rintro x ⟨p,v,hv,h⟩
  refine Set.mem_iUnion.mpr ⟨(p,v.attach.map fun a => (⟨a.val,hv _ a.property⟩ : D)),?_⟩
  simp only [S,Set.mem_ofPred_eq,List.map_map,Function.comp_def,List.attach_map_subtype_val]
  exact h

theorem levelCountable {a : Ordinal.{0}} (ha : a < ω₁) : (levelAt r a).Countable := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have hc := (Cardinal.countable_Iio_of_lt_omega_one ha).biUnion
      (fun b hb => countDef (r := r) (ih b hb (lt_trans hb ha)))
    apply hc.mono
    rw [levelAt]
    exact fun _ ⟨b,hb,h⟩ => Set.mem_iUnion₂.mpr ⟨b,hb,h⟩

theorem elementaryWitness {I : Ideal} {x : Cantor} (hx : x ∈ nongeneric I r) :
    ∃ u, inL r (realSet u) ∧ test I u ∧ MeasurableSet (covered I u) ∧
      negligible I (covered I u) ∧ x ∈ covered I u := by
  obtain ⟨u,hu,ht,hx⟩ := hx
  refine ⟨u,groundInL hu,ht,?_,elemSmall ht,hx⟩
  have ho (n : ℕ) : IsOpen (opened u n) :=
    isOpen_iff_forall_mem_open.mpr fun _ ⟨s,hs,h⟩ =>
      ⟨_,fun _ hy => ⟨s,hs,hy⟩,openCyl s,h⟩
  cases I with
  | null => exact MeasurableSet.iInter fun n => (ho n).measurableSet
  | meager => exact MeasurableSet.iUnion fun n => (ho n).measurableSet.compl

theorem transportSource (h : Expected.identification) :
    Expected.sourceEffective ∧ Expected.sourceCertificates ∧ Expected.sourceObstruction ∧
      Expected.sourceExistence ∧ Expected.sourceSmallness := by
  have e : sourceUnion = nongeneric := funext fun I => funext fun r => (h I r).symm
  unfold Expected.sourceEffective Expected.sourceCertificates Expected.sourceObstruction
    Expected.sourceExistence Expected.sourceSmallness
  rw [e]
  exact ⟨effective,certificates,obstruction,existence,smallness⟩


namespace BirthOrder
open Classical
abbrev O := Ordinal.{0}

private def orderKey (b k : ℕ → O) (x : ℕ) := (b x,k x,x)
private def cmp (b k : ℕ → O) : Rel :=
  InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) (orderKey b k)

private def delta (b k : ℕ → O) : Datum → Datum → Prop :=
  InvImage (Prod.Lex (· < ·) (List.Shortlex (cmp b k)))
    (fun d => (Encodable.encode d.1,d.2))

private theorem wf (b k) : WellFounded (delta b k) := by
  have w : WellFounded (cmp b k) :=
    InvImage.wf _ (wellFounded_lt.prod_lex (wellFounded_lt.prod_lex wellFounded_lt))
  exact InvImage.wf _ (wellFounded_lt.prod_lex (List.Shortlex.wf w))

private theorem tri (b k) : Std.Trichotomous (delta b k) := by
  haveI : Std.Trichotomous (cmp b k) := by
    apply InvImage.trichotomous
    exact fun x y e => congrArg (fun p => p.2.2) e
  apply InvImage.trichotomous
  intro x y e
  exact Prod.ext (Encodable.encode_injective (congrArg Prod.fst e)) (congrArg (Prod.snd (α := ℕ)) e)

private def scores (b k : ℕ → O) (D : Defines) (i x : ℕ) : O :=
  if h : ∃ d, D i x d then ((wf b k).apply ((wf b k).min {d | D i x d} h)).rank else 0

private theorem scored (b k : ℕ → O) (D : Defines) (i x : ℕ) (h : ∃ d, D i x d) :
    ∃ d, D i x d ∧ (∀ e, D i x e → ¬ delta b k e d) ∧
      scores b k D i x = ((wf b k).apply d).rank := by
  rw [scores,dite_eq_left h]
  exact ⟨_,(wf b k).min_mem _ h,fun _ he => (wf b k).not_lt_min _ he,rfl⟩

private def bornAt (A : Frame) (x : ℕ) := if h : A.node x then h.choose else 0
private lemma bornEq (s : Shape A) {i x} (h : A.born i x) : bornAt A x = i := by
  have hn : A.node x := ⟨i,h⟩
  rw [bornAt,dite_eq_left hn]
  exact s.unique _ _ _ hn.choose_spec h

variable (w : WellFounded A.lt) (D : Defines)

private def stageKey (x : ℕ) := (w.apply (bornAt A x)).rank

private def keys : ℕ → ℕ → O :=
  w.fix (C := fun _ => ℕ → O) fun i prev =>
    scores (stageKey w) (fun x => if h : A.lt (bornAt A x) i then prev _ h x else 0) D i

private def localKey (i x : ℕ) :=
  if A.lt (bornAt A x) i then keys w D (bornAt A x) x else 0

private def ordered : Frame :=
  {A with before := cmp (stageKey w) (fun x => keys w D (bornAt A x) x)}

private lemma lexChange {R S : Rel} {u v : Env} (e : ∀ x ∈ u, ∀ y ∈ v, R x y → S x y)
    (h : List.Lex R u v) : List.Lex S u v := by
  induction h with
  | nil => exact .nil
  | rel h => exact .rel (e _ (by simp) _ (by simp) h)
  | cons h ih => exact .cons (ih fun x hx y hy => e x (by simp [hx]) y (by simp [hy]))

private lemma deltaEq (s : Shape A) {i d e} (hd : allowed A i d) (he : allowed A i e) :
    delta (stageKey w) (localKey w D i) d e ↔ earlier (ordered w D) d e := by
  have l (x) (h : A.dom i x) : localKey w D i x = keys w D (bornAt A x) x := by
    obtain ⟨j,hj,hx⟩ := h
    rw [localKey,ite_eq_left (by rwa [bornEq s hx])]
  simp only [delta,InvImage,Prod.lex_def,Encodable.encode_injective.eq_iff,List.shortlex_def,earlier]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr Iff.rfl ?_)))
  constructor <;> apply lexChange <;> intro x hx y hy <;>
    simp only [ordered,cmp,InvImage,orderKey,l x (hd _ hx),l y (he _ hy),imp_self]


private lemma keysEq (i : ℕ) :
    keys w D i = scores (stageKey w) (localKey w D i) D i := by
  unfold keys
  rw [WellFounded.fix_eq]
  rfl

private lemma chosen (s : Shape A) (ok : ∀ i x d, D i x d → allowed A i d)
    {i x} (h : ∃ d, D i x d) :
    ∃ d, least (ordered w D) D i x d ∧
      keys w D i x = ((wf (stageKey w) (localKey w D i)).apply d).rank := by
  obtain ⟨d,hd,hm,hr⟩ := scored (stageKey w) (localKey w D i) D i x h
  exact ⟨d,⟨hd,fun e he l => hm e he ((deltaEq w D s (ok _ _ _ he) (ok _ _ _ hd)).mpr l)⟩,
    by rw [keysEq w D i]; exact hr⟩

private lemma uniqueLeast (s : Shape A) (ok : ∀ i x d, D i x d → allowed A i d)
    {i x d e} (hd : least (ordered w D) D i x d) (he : least (ordered w D) D i x e) :
    d = e :=
  (tri (stageKey w) (localKey w D i)).trichotomous _ _
    (fun l => he.2 _ hd.1 ((deltaEq w D s (ok _ _ _ hd.1) (ok _ _ _ he.1)).mp l))
    (fun l => hd.2 _ he.1 ((deltaEq w D s (ok _ _ _ he.1) (ok _ _ _ hd.1)).mp l))

private lemma tie (s : Shape A) (ok : ∀ i x d, D i x d → allowed A i d)
    (one : ∀ i x y d, D i x d → D i y d → x = y)
    {i x y} (hx : ∃ d, D i x d) (hy : ∃ d, D i y d) :
    (keys w D i x < keys w D i y ∨ keys w D i x = keys w D i y ∧ x < y) ↔
    ∃ d e, least (ordered w D) D i x d ∧ least (ordered w D) D i y e ∧
      earlier (ordered w D) d e := by
  obtain ⟨d,hd,rd⟩ := chosen w D s ok hx
  obtain ⟨e,he,re⟩ := chosen w D s ok hy
  rw [rd,re]
  have de := deltaEq w D s (ok _ _ _ hd.1) (ok _ _ _ he.1)
  constructor
  · intro h
    refine ⟨d,e,hd,he,de.mp ?_⟩
    by_contra hn
    have ne : ¬ delta (stageKey w) (localKey w D i) e d := by
      intro l
      exact (not_lt_of_ge (h.elim le_of_lt (fun t => t.1.le)))
        (Acc.rank_lt_of_rel ((wf _ _).apply d) l)
    have eq := (tri _ _).trichotomous d e hn ne
    subst e
    have ex := one i x y d hd.1 he.1
    subst y
    simp at h
  · rintro ⟨a,b,ha,hb,l⟩
    rw [uniqueLeast w D s ok ha hd,uniqueLeast w D s ok hb he] at l
    exact Or.inl (Acc.rank_lt_of_rel ((wf _ _).apply e) (de.mpr l))

private lemma recLaws (s : Shape A) (ok : ∀ i x d, D i x d → allowed A i d)
    (one : ∀ i x y d, D i x d → D i y d → x = y)
    (allD : ∀ i, A.stage i → ∀ d, allowed A i d →
      ∃ x, (A.dom i x ∨ A.born i x) ∧ D i x d)
    (newD : ∀ i x, A.born i x → ∃ d, D i x d) :
    RecursionLaws (ordered w D) D := by
  refine ⟨allD,fun i x hx => ?_,fun i j x y hx hy => ?_⟩
  · obtain ⟨d,hd,_⟩ := chosen w D s ok (newD i x hx)
    exact ⟨d,hd⟩
  · change cmp _ _ x y ↔ A.lt i j ∨ _
    simp only [cmp,InvImage,orderKey,Prod.lex_def,stageKey,bornEq s hx,bornEq s hy]
    rcases s.total i j (s.stageOf _ _ hx) (s.stageOf _ _ hy) with e|l|l
    · subst j
      simpa only [lt_self_iff_false,s.irrefl,eq_self,true_and,false_or] using
        (tie w D s ok one (newD i x hx) (newD i y hy))
    · exact iff_of_true (.inl (Acc.rank_lt_of_rel (w.apply j) l)) (.inl l)
    · have h := Acc.rank_lt_of_rel (w.apply i) l
      have n : ¬ A.lt i j := fun t => s.irrefl i (s.trans _ _ _ t l)
      have e : i ≠ j := fun t => s.irrefl i (t.symm ▸ l)
      simp [n,e,h.ne',not_lt_of_ge h.le]


include w in
theorem finish (s : Shape A) (hc : Realization A c)
    (allD : ∀ i, A.stage i → ∀ d, allowed A i d →
      ∃ x, (A.dom i x ∨ A.born i x) ∧ byBits A (semantics A r c) i x d)
    (newD : ∀ i x, A.born i x → ∃ d, byBits A (semantics A r c) i x d)
    {u : RealCode} (a : ℕ) (ha : A.node a)
    (hu : ∀ v : V, v ∈ c a ↔ ∃ k, u k ∧ vn k = v) : ground r u := by
  let B := ordered w (byBits A (semantics A r c))
  have sb : Shape B := ⟨s.typed,s.irrefl,s.trans,s.total,s.limit,s.stageOf,s.unique,
    s.typedEdge,s.lower,s.ext⟩
  have hb : Realization B c := hc
  have eq : semantics B r c = semantics A r c := by
    funext i p v
    unfold semantics
    induction p generalizing v with
    | eq | mem | pred => rfl
    | neg p ih => rw [eval,eval,ih]
    | conj p q ih jh => rw [eval,eval,ih,jh]
    | ex p ih => rw [eval,eval]; simp only [ih]; rfl
  refine ⟨B,c,⟨sb,w,hb,?_⟩,a,ha,hu⟩
  rw [← bitsEqSets sb hb,eq]
  apply recLaws w (byBits A (semantics A r c)) s (fun _ _ _ h => h.2.1) _ allD newD
  intro i x y d hx hy
  exact s.ext x y hx.1 hy.1 fun z => (hx.2.2 z).trans (hy.2.2 z).symm

end BirthOrder

namespace Hull
open Classical
abbrev O := Ordinal.{0}

private lemma tinyDef (r : RealCode) (S : Set V) [Small.{0} S] :
    Small.{0} (definables r S) := by
  let f (d : F × List S) := ZFSet.range
    (fun y : {x : S // setTruth S r d.1 (x.val :: d.2.map Subtype.val)} => y.val.val)
  apply small_subset (t := definables r S) (s := Set.range f)
  rintro z ⟨p,v,hv,h⟩
  let t : List S := v.attach.map fun a => ⟨a.val,hv _ a.property⟩
  have et : t.map Subtype.val = v := by
    simp only [t,List.map_map,Function.comp_def,List.attach_map_subtype_val]
  refine ⟨(p,t),ZFSet.ext fun y => ?_⟩
  rw [h]
  simp only [f,ZFSet.mem_range]
  exact ⟨fun ⟨a,e⟩ => e ▸ And.intro a.val.property ((show _ from et) ▸ a.property),
    fun ⟨hy,ht⟩ => ⟨⟨⟨y,hy⟩,(by rw [et]; exact ht)⟩,rfl⟩⟩

private theorem tiny (r : RealCode) (a : O) : Small.{0} (levelAt r a) := by
  induction a using WellFoundedLT.induction with
  | ind a ih =>
    have eq : levelAt r a = ⋃ b ∈ Set.Iio a, definables r (levelAt r b) := by
      rw [levelAt]
      ext x
      exact Set.mem_iUnion₂.symm
    rw [eq]
    haveI : ∀ b : Set.Iio a, Small.{0} (definables r (levelAt r b.val)) := by
      intro b
      haveI := ih b.val b.property
      exact tinyDef _ _
    rw [Set.biUnion_eq_iUnion]
    infer_instance


private def birth (r : RealCode) (x : V) : O :=
  if h : ∃ a, x ∈ definables r (levelAt r a) then
    wellFounded_lt.min {a | x ∈ definables r (levelAt r a)} h else 0

private theorem birthSpec {x : V} (hx : inL r x) :
    x ∈ definables r (levelAt r (birth r x)) ∧
    ∀ a, x ∈ levelAt r a ↔ birth r x < a := by
  obtain ⟨a,h⟩ := hx
  rw [levelAt] at h
  obtain ⟨b,_,hb⟩ := h
  have hn : ∃ i, x ∈ definables r (levelAt r i) := ⟨b,hb⟩
  rw [birth,dite_eq_left hn]
  let S := {i | x ∈ definables r (levelAt r i)}
  refine ⟨wellFounded_lt.min_mem S hn,fun i => ?_⟩
  rw [levelAt]
  constructor
  · rintro ⟨j,hj,hx⟩
    exact lt_of_le_of_lt (le_of_not_gt (wellFounded_lt.not_lt_min S hx)) hj
  · exact fun l => ⟨_,l,wellFounded_lt.min_mem S hn⟩

private theorem lower {x y : V} (hy : inL r y) (h : x ∈ y) :
    inL r x ∧ birth r x < birth r y := by
  obtain ⟨p,v,_,e⟩ := (birthSpec hy).1
  have h' := ((e x).mp h).1
  exact ⟨⟨_,h'⟩,((birthSpec ⟨_,h'⟩).2 _).mp h'⟩

private def part (r : RealCode) (i : O) (p : F) (v : List V) : V := by
  haveI := tiny r i
  exact ZFSet.range (fun y : {x : levelAt r i // setTruth (levelAt r i) r p (x.val :: v)} =>
    y.val.val)

private lemma memPart {i : O} {p : F} {v : List V} {y : V} :
    y ∈ part r i p v ↔ y ∈ levelAt r i ∧ setTruth (levelAt r i) r p (y :: v) := by
  haveI := tiny r i
  rw [part,ZFSet.mem_range]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨a.val.property,a.property⟩
  · exact fun ⟨h,t⟩ => ⟨⟨⟨y,h⟩,t⟩,rfl⟩

private lemma singletonL {x : V} (h : inL r x) : inL r {x} := by
  obtain ⟨i,hi⟩ := h
  refine ⟨Order.succ i,?_⟩
  rw [levelSucc]
  refine ⟨.eq 0 1,[x],by simpa using hi,fun y => ?_⟩
  rw [ZFSet.mem_singleton]
  constructor
  · rintro rfl
    exact ⟨hi,y,y,rfl,rfl,rfl⟩
  · rintro ⟨_,a,b,ha,hb,e⟩
    exact (Option.some.inj ha).trans (e.trans (Option.some.inj hb).symm)


private theorem saturate (seed : Set V) (hs : seed.Countable)
    (f : List V → Set V) (hf : ∀ v, (f v).Countable) :
    ∃ S : Set V, S.Countable ∧ seed ⊆ S ∧ ∀ v, (∀ x ∈ v, x ∈ S) → f v ⊆ S := by
  let step (T : Set V) := T ∪ ⋃ v : List T, f (v.map Subtype.val)
  let seq : ℕ → Set V := Nat.rec seed (fun _ T => step T)
  have mono : Monotone seq := monotone_nat_of_le_succ fun _ => Set.subset_union_left
  have count (n : ℕ) : (seq n).Countable := by
    induction n with
    | zero => exact hs
    | succ n ih =>
      haveI := ih.to_subtype
      exact ih.union (Set.countable_iUnion fun v : List ↥(seq n) => hf (v.map Subtype.val))
  refine ⟨⋃ n, seq n,Set.countable_iUnion count,Set.subset_iUnion seq 0,fun v hv => ?_⟩
  have bound : ∃ n, ∀ x ∈ v, x ∈ seq n := by
    induction v with
    | nil => exact ⟨0,by simp⟩
    | cons x v ih =>
      obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (hv x (by simp))
      obtain ⟨j,hj⟩ := ih fun y hy => hv y (by simp [hy])
      exact ⟨max i j,fun y hy => (List.mem_cons.mp hy).elim
        (fun e => e.symm ▸ mono (le_max_left _ _) hi)
        (fun h => mono (le_max_right _ _) (hj y h))⟩
  obtain ⟨n,hn⟩ := bound
  let t : List ↥(seq n) := v.attach.map fun a => ⟨a.val,hn _ a.property⟩
  have et : t.map Subtype.val = v := by
    simp only [t,List.map_map,Function.comp_def,List.attach_map_subtype_val]
  intro x hx
  apply Set.mem_iUnion.mpr
  exact ⟨n+1,Or.inr (Set.mem_iUnion.mpr ⟨t,by rw [et]; exact hx⟩)⟩

private def args (r : RealCode) (x : V) : List V :=
  if h : inL r x then (birthSpec h).1.choose_spec.choose else []

private def diff (x y : V) := if h : ∃ z ∈ x, z ∉ y then h.choose else x

private def ops (r : RealCode) : List V → Set V
  | [] => ∅
  | x :: v => {({x} : V)} ∪ {z | z ∈ args r x} ∪
      {diff x (v.headD x)} ∪ Set.range (fun p => part r (birth r x) p v) ∪
      Set.range (fun p => if h : ∃ y ∈ levelAt r (birth r x),
        setTruth (levelAt r (birth r x)) r p (y :: v) then h.choose else x)

private theorem opsCount (r : RealCode) (v) : (ops r v).Countable := by
  cases v with
  | nil => exact Set.countable_empty
  | cons x v =>
    exact ((((Set.countable_singleton _).union (args r x).finite_toSet.countable).union
      (Set.countable_singleton _)).union (Set.countable_range _)).union (Set.countable_range _)


private structure Data (r : RealCode) where
  f : ℕ → V
  inj : Function.Injective f
  g : ℕ → O
  ginj : Function.Injective g
  nums : ∀ n, ∃ x, f x = vn n
  close : ∀ v, (∀ y ∈ v, y ∈ Set.range f) → ops r v ⊆ Set.range f
  stages : ∀ a, a ∈ Set.range g ↔ ∃ x, inL r (f x) ∧ birth r (f x) = a

private theorem make {u : RealCode} (hu : inL r (realSet u)) :
    ∃ H : Data r, realSet u ∈ Set.range H.f := by
  obtain ⟨S,hs,sub,cl⟩ := saturate (insert (realSet u) (Set.range vn))
    ((Set.countable_range _).insert _) _ (opsCount r)
  have num (n) : vn n ∈ S := sub (Set.mem_insert_of_mem _ ⟨n,rfl⟩)
  have su : realSet u ∈ S := sub (by simp)
  obtain ⟨j,hj⟩ := Set.countable_iff_exists_injective.mp hs
  have inj : Function.Injective (fun n => (⟨vn n,num n⟩ : S)) :=
    fun _ _ e => vnInj (congrArg Subtype.val e)
  obtain ⟨f,hf⟩ := Function.Embedding.schroeder_bernstein inj hj
  let F' := fun n => (f n).val
  have ef : Set.range F' = S := by
    ext x
    exact ⟨fun ⟨n,e⟩ => e ▸ (f n).property, fun h => by
      obtain ⟨n,e⟩ := hf.2 ⟨x,h⟩
      exact ⟨n,congrArg Subtype.val e⟩⟩
  let T := birth r '' {x ∈ S | inL r x}
  have ht : T.Countable := (hs.mono (show {x ∈ S | inL r x} ⊆ S from fun _ h => h.1)).image _
  have bigger (i : T) : ∃ j : T, i.val < j.val := by
    obtain ⟨x,⟨hx,h⟩,e⟩ := i.property
    have hx' : ({x} : V) ∈ S :=
      cl [x] (by simpa using hx) (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    refine ⟨⟨_,{x},⟨hx',singletonL h⟩,rfl⟩,?_⟩
    rw [← e]
    exact (lower (singletonL h) (ZFSet.mem_singleton.mpr rfl)).2
  let seq : ℕ → T := Nat.rec ⟨_,realSet u,⟨su,hu⟩,rfl⟩ (fun _ i => (bigger i).choose)
  have strict : StrictMono seq := strictMono_nat_of_lt_succ fun n => (bigger (seq n)).choose_spec
  obtain ⟨k,hk⟩ := Set.countable_iff_exists_injective.mp ht
  obtain ⟨g,hg⟩ := Function.Embedding.schroeder_bernstein strict.injective hk
  refine ⟨⟨F',fun _ _ e => hf.1 (Subtype.ext e),fun n => (g n).val,
    fun _ _ e => hg.1 (Subtype.ext e),?_,?_,?_⟩,?_⟩
  · intro n
    change vn n ∈ Set.range F'
    rw [ef]; exact num n
  · rw [ef]
    exact cl
  · intro a
    constructor
    · rintro ⟨n,rfl⟩
      obtain ⟨x,⟨hx,h⟩,e⟩ := (g n).property
      rw [← ef] at hx
      obtain ⟨i,rfl⟩ := hx
      exact ⟨i,h,e⟩
    · rintro ⟨x,h,rfl⟩
      obtain ⟨n,e⟩ := hg.2 ⟨_,F' x,⟨(f x).property,h⟩,rfl⟩
      exact ⟨n,congrArg Subtype.val e⟩
  · change realSet u ∈ Set.range F'
    rwa [ef]


namespace Data
variable (H : Data r)

private def B : Frame where
  stage := fun _ => True
  lt := fun i j => H.g i < H.g j
  born := fun i x => inL r (H.f x) ∧ birth r (H.f x) = H.g i
  edge := fun x y => inL r (H.f y) ∧ H.f x ∈ H.f y
  before := fun _ _ => False

private lemma node {x} : H.B.node x ↔ inL r (H.f x) := by
  constructor
  · exact fun ⟨_,h,_⟩ => h
  · intro h
    obtain ⟨i,e⟩ := (H.stages _).mpr ⟨x,h,rfl⟩
    exact ⟨i,h,e.symm⟩

private lemma dom {i x} : H.B.dom i x ↔ H.f x ∈ levelAt r (H.g i) := by
  constructor
  · rintro ⟨j,l,h,e⟩
    apply ((birthSpec h).2 _).mpr
    rw [e]
    exact l
  · intro h
    have hx : inL r (H.f x) := ⟨_,h⟩
    obtain ⟨j,_,e⟩ := H.node.mpr hx
    exact ⟨j,show H.g j < H.g i by rw [← e]; exact ((birthSpec hx).2 _).mp h,hx,e⟩

private lemma sep {x y} (hx : H.B.node x) (hy : H.B.node y)
    (eq : ∀ z, H.B.edge z x → H.B.edge z y) (v : V) (hv : v ∈ H.f x) : v ∈ H.f y := by
  by_contra hn
  have d : ∃ z ∈ H.f x, z ∉ H.f y := ⟨v,hv,hn⟩
  have m : diff (H.f x) (H.f y) ∈ Set.range H.f :=
    H.close [H.f x,H.f y] (by simp) (Or.inl (Or.inl (Or.inr rfl)))
  rw [diff,dite_eq_left d] at m
  obtain ⟨z,hz⟩ := m
  have he : H.B.edge z x := ⟨H.node.mp hx,hz.symm ▸ d.choose_spec.1⟩
  exact d.choose_spec.2 (hz ▸ (eq z he).2)

private lemma shape : Shape H.B := by
  constructor
  · exact fun _ _ _ => ⟨trivial,trivial⟩
  · exact fun i => lt_irrefl (H.g i)
  · exact fun _ _ _ h k => lt_trans (show H.g _ < H.g _ from h) k
  · intro i j _ _
    rcases lt_trichotomy (H.g i) (H.g j) with l|e|l
    · exact .inr (.inl l)
    · exact .inl (H.ginj e)
    · exact .inr (.inr l)
  · intro i _
    obtain ⟨x,h,e⟩ := (H.stages _).mp ⟨i,rfl⟩
    have m : ({H.f x} : V) ∈ Set.range H.f :=
      H.close [H.f x] (by simp) (Or.inl (Or.inl (Or.inl (Or.inl rfl))))
    obtain ⟨y,hy⟩ := m
    have h' : inL r (H.f y) := by rw [hy]; exact singletonL h
    obtain ⟨j,_,ej⟩ := H.node.mpr h'
    refine ⟨j,show H.g i < H.g j from ?_⟩
    rw [← e,← ej]
    exact (lower h' (by rw [hy]; simp : H.f x ∈ H.f y)).2
  · exact fun _ _ _ => trivial
  · exact fun i j x h k => H.ginj (h.2.symm.trans k.2)
  · exact fun _ _ h => H.node.mpr h.1
  · intro i x y h e
    apply H.dom.mpr
    rw [← h.2]
    obtain ⟨p,v,_,a⟩ := (birthSpec h.1).1
    exact ((a _).mp e.2).1
  · intro x y hx hy e
    exact H.inj (ZFSet.ext fun v =>
      ⟨H.sep hx hy (fun z => (e z).mp) v,H.sep hy hx (fun z => (e z).mpr) v⟩)

private lemma well : WellFounded H.B.lt := InvImage.wf H.g wellFounded_lt

private lemma fixes (hc : Realization H.B c) {x n} (hx : H.B.node x) (e : H.f x = vn n) :
    c x = vn n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    apply ZFSet.ext
    intro z
    rw [hc.2 x hx,vn,ZFSet.mem_range]
    rw [vn] at e
    constructor
    · rintro ⟨y,hy,rfl⟩
      have h : H.f y ∈ H.f x := hy.2
      rw [e,ZFSet.mem_range] at h
      obtain ⟨k,ek⟩ := h
      exact ⟨k,(ih k.val k.isLt (nodeOf H.shape hy) ek.symm).symm⟩
    · rintro ⟨k,rfl⟩
      obtain ⟨y,hy⟩ := H.nums k.val
      have he : H.B.edge y x := by
        refine ⟨H.node.mp hx,?_⟩
        rw [e,ZFSet.mem_range]
        exact ⟨k,hy.symm⟩
      exact ⟨y,he,ih k.val k.isLt (nodeOf H.shape he) hy⟩


private lemma vnL (r : RealCode) (n : ℕ) : inL r (vn n) := by
  induction n with
  | zero =>
    refine ⟨Order.succ 0,?_⟩
    rw [levelSucc]
    refine ⟨.eq 0 0,[],by simp,fun y => ?_⟩
    rw [vn,ZFSet.mem_range,levelAt]
    simp
  | succ n ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨Order.succ i,?_⟩
    rw [levelSucc]
    refine ⟨.neg (.conj (.neg (.eq 0 1)) (.neg (.mem 0 1))),[vn n],by simpa using hi,
      fun y => ?_⟩
    have e : y ∈ vn (n+1) ↔ y = vn n ∨ y ∈ vn n := by
      rw [vn,ZFSet.mem_range]
      have t : y ∈ vn n ↔ ∃ k : Fin n, vn k.val = y := by rw [vn,ZFSet.mem_range]
      rw [t]
      constructor
      · rintro ⟨k,rfl⟩
        rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with h|h
        · exact .inl (congrArg vn h)
        · exact .inr ⟨⟨k.val,h⟩,rfl⟩
      · rintro (rfl|⟨k,rfl⟩)
        · exact ⟨⟨n,Nat.lt_succ_self n⟩,rfl⟩
        · exact ⟨⟨k.val,Nat.lt_succ_of_lt k.isLt⟩,rfl⟩
    rw [e]
    simp [setTruth]
    grind [levelTrans]

private lemma numeral (hc : Realization H.B c) {x n} (hx : H.B.node x) :
    c x = vn n ↔ H.f x = vn n := by
  refine ⟨fun e => ?_,H.fixes hc hx⟩
  obtain ⟨y,hy⟩ := H.nums n
  have ny := H.node.mpr (show inL r (H.f y) by rw [hy]; exact vnL _ _)
  have eq : x = y := hc.1 hx ny (e.trans (H.fixes hc ny hy).symm)
  exact eq.symm ▸ hy

private lemma closedAt (i : ℕ) (v : List V) (hv : ∀ z ∈ v, z ∈ Set.range H.f) (p : F) :
    part r (H.g i) p v ∈ Set.range H.f ∧
    ((∃ y ∈ levelAt r (H.g i), setTruth (levelAt r (H.g i)) r p (y :: v)) →
      ∃ x, H.B.dom i x ∧ setTruth (levelAt r (H.g i)) r p (H.f x :: v)) := by
  obtain ⟨a,_,e⟩ := (H.stages _).mp ⟨i,rfl⟩
  have h := H.close (H.f a :: v) (by simp; exact hv)
  constructor
  · rw [← e]
    exact h (.inl (.inr ⟨p,rfl⟩))
  · intro hex
    rw [← e] at hex
    have m : hex.choose ∈ Set.range H.f :=
      h (.inr ⟨p,dite_eq_left hex⟩)
    obtain ⟨x,hx⟩ := m
    refine ⟨x,H.dom.mpr ?_,?_⟩ <;> rw [hx,← e]
    · exact hex.choose_spec.1
    · exact hex.choose_spec.2

private lemma transfer (hc : Realization H.B c) (i : ℕ) (p : F) (v : Env)
    (hv : ∀ x ∈ v, H.B.dom i x) :
    semantics H.B r c i p v ↔ setTruth (levelAt r (H.g i)) r p (v.map H.f) := by
  have atom (v : Env) (hv : ∀ x ∈ v, H.B.dom i x) (a b : ℕ) (R : Rel) (S : V → V → Prop)
      (e : ∀ x y, H.B.node x → H.B.node y → (R x y ↔ S (H.f x) (H.f y))) :
      atom₂ R v a b ↔ ∃ x y, (v.map H.f)[a]? = some x ∧ (v.map H.f)[b]? = some y ∧ S x y := by
    simp only [List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,y,h,k,l⟩
      exact ⟨_,_,⟨x,h,rfl⟩,⟨y,k,rfl⟩,(e _ _ (domNode (hv _ (List.mem_of_getElem? h)))
        (domNode (hv _ (List.mem_of_getElem? k)))).mp l⟩
    · rintro ⟨_,_,⟨x,h,rfl⟩,⟨y,k,rfl⟩,l⟩
      exact ⟨x,y,h,k,(e _ _ (domNode (hv _ (List.mem_of_getElem? h)))
        (domNode (hv _ (List.mem_of_getElem? k)))).mpr l⟩
  unfold semantics
  induction p generalizing v with
  | eq a b => exact atom v hv a b Eq Eq fun _ _ _ _ => H.inj.eq_iff.symm
  | mem a b =>
    exact atom v hv a b H.B.edge (· ∈ ·) fun _ _ _ hy =>
      ⟨And.right,fun h => ⟨H.node.mp hy,h⟩⟩
  | pred a =>
    simp only [setTruth,eval,atom₁,trace,actual,List.getElem?_map,Option.map_eq_some_iff]
    constructor
    · rintro ⟨x,h,k,⟨hx,e⟩,hk⟩
      exact ⟨_,⟨x,h,rfl⟩,k,(H.numeral hc hx).mp e,hk⟩
    · rintro ⟨_,⟨x,h,rfl⟩,k,e,hk⟩
      have hx := domNode (hv _ (List.mem_of_getElem? h))
      exact ⟨x,h,k,⟨hx,(H.numeral hc hx).mpr e⟩,hk⟩
  | neg p ih => exact not_congr (ih v hv)
  | conj p q hp hq => exact and_congr (hp v hv) (hq v hv)
  | ex p ih =>
    rw [eval,setTruth]
    constructor
    · rintro ⟨x,hx,h⟩
      exact ⟨_,H.dom.mp hx,(ih (x :: v) (by simp [hx]; exact hv)).mp h⟩
    · intro h
      obtain ⟨x,hx,ht⟩ := (H.closedAt i _ (fun z hz => by
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
        exact ⟨a,rfl⟩) p).2 h
      exact ⟨x,hx,(ih (x :: v) (by simp [hx]; exact hv)).mpr ht⟩


private lemma describes (hc : Realization H.B c) {i x d}
    (hx : inL r (H.f x)) (hd : allowed H.B i d)
    (he : ∀ y : V, y ∈ H.f x ↔ y ∈ levelAt r (H.g i) ∧
      setTruth (levelAt r (H.g i)) r d.1 (y :: d.2.map H.f)) :
    byBits H.B (semantics H.B r c) i x d := by
  refine ⟨H.node.mpr hx,hd,fun y => ?_⟩
  change (inL r (H.f x) ∧ H.f y ∈ H.f x) ↔ _
  rw [and_iff_right hx,he,← H.dom]
  exact and_congr_right fun hy =>
    (H.transfer hc i d.1 (y :: d.2) (by simp [hy]; exact hd)).symm

private lemma allData (hc : Realization H.B c) (i) (_ : H.B.stage i)
    (d) (hd : allowed H.B i d) :
    ∃ x, (H.B.dom i x ∨ H.B.born i x) ∧ byBits H.B (semantics H.B r c) i x d := by
  obtain ⟨x,e⟩ := (H.closedAt i (d.2.map H.f) (fun z hz => by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact ⟨a,rfl⟩) d.1).1
  have defn : H.f x ∈ definables r (levelAt r (H.g i)) := by
    rw [e]
    refine ⟨d.1,d.2.map H.f,?_,fun _ => memPart⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    exact H.dom.mp (hd _ ha)
  have l : H.f x ∈ levelAt r (Order.succ (H.g i)) := by rwa [levelSucc]
  have hx : inL r (H.f x) := ⟨_,l⟩
  refine ⟨x,?_,H.describes hc hx hd (fun y => by rw [e]; exact memPart)⟩
  rcases (Order.lt_succ_iff.mp (((birthSpec hx).2 _).mp l)).lt_or_eq with ht|he
  · exact .inl (H.dom.mpr (((birthSpec hx).2 _).mpr ht))
  · exact .inr ⟨hx,he⟩

private lemma newData (hc : Realization H.B c) (i x) (hx : H.B.born i x) :
    ∃ d, byBits H.B (semantics H.B r c) i x d := by
  have h := (birthSpec hx.1).1
  let p := h.choose
  let v := args r (H.f x)
  have hv : (∀ y ∈ v, y ∈ levelAt r (H.g i)) ∧
      ∀ z : V, z ∈ H.f x ↔ z ∈ levelAt r (H.g i) ∧
        setTruth (levelAt r (H.g i)) r p (z :: v) := by
    rw [← hx.2]
    unfold v args
    rw [dite_eq_left hx.1]
    exact h.choose_spec.choose_spec
  have hs : ∀ y ∈ v, y ∈ Set.range H.f := fun y hy =>
    H.close [H.f x] (by simp) (Or.inl (Or.inl (Or.inl (Or.inr hy))))
  let w := v.map (Function.invFun H.f)
  have ew : w.map H.f = v := by
    unfold w
    rw [List.map_map]
    exact List.map_congr_left (fun y hy => Function.invFun_eq (hs y hy)) |>.trans
      (List.map_id _)
  refine ⟨(p,w),H.describes hc hx.1 ?_ ?_⟩
  · intro y hy
    apply H.dom.mpr
    exact hv.1 _ (ew ▸ List.mem_map_of_mem (f := H.f) hy)
  · simpa only [ew] using hv.2

private theorem present {u : RealCode} (hL : inL r (realSet u)) (hu : realSet u ∈ Set.range H.f) : ground r u := by
  obtain ⟨a,ha⟩ := hu
  obtain ⟨c,hc⟩ := collapse H.shape H.well
  have hnode (hn : H.B.node a) : ground r u := by
    apply BirthOrder.finish H.well H.shape hc (H.allData hc) (H.newData hc) a hn
    intro v
    rw [hc.2 a hn]
    constructor
    · rintro ⟨y,hy,rfl⟩
      have m := hy.2
      rw [ha,realSet,ZFSet.mem_range] at m
      obtain ⟨k,ek⟩ := m
      exact ⟨k.val,k.property,(H.fixes hc (nodeOf H.shape hy) ek.symm).symm⟩
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨y,hy⟩ := H.nums k
      have e : H.B.edge y a := by
        refine ⟨H.node.mp hn,?_⟩
        rw [ha,realSet,ZFSet.mem_range]
        exact ⟨⟨k,hk⟩,hy.symm⟩
      exact ⟨y,e,H.fixes hc (nodeOf H.shape e) hy⟩
  apply hnode
  rw [H.node,ha]
  exact hL

end Data
end Hull

theorem levels : Expected.levels := by
  intro r u
  refine ⟨groundInL,fun h => ?_⟩
  obtain ⟨H,hu⟩ := Hull.make h
  exact H.present h hu

theorem elementaryIff (I : Ideal) (r : RealCode) (x : Cantor) :
    x ∈ nongeneric I r ↔ ∃ u, inL r (realSet u) ∧ test I u ∧ x ∈ covered I u := by
  simp only [nongeneric,Set.mem_ofPred_eq,levels r]


namespace Circuit
open JointFoundations.FND02.Core Recursion Classical
local notation "E" => (fun x y : V => x ∈ y)
variable {C : Code V}

private lemma pairEq {a b z : V} : kuratowski E a b z ↔ z = ZFSet.pair a b := by
  have t (x y w : V) : twoSet E x y w ↔ w = ({x,y} : V) :=
    ⟨fun h => ZFSet.ext fun u => (h u).trans ZFSet.mem_pair.symm,
      fun h u => by rw [h]; exact ZFSet.mem_pair⟩
  simp [kuratowski,t,ZFSet.pair]

lemma graph {f a b : V} : graphValue E f a b ↔ ZFSet.pair a b ∈ f := by
  simp [graphValue,pairEq]

abbrev Node (C : Code V) := {i : V // i ∈ C.nodes}
def child (i j : Node C) := ZFSet.pair i.val j.val ∈ C.edges

theorem founded (h : Valid E omegaV C) : WellFounded (child (C := C)) := by
  constructor
  intro x
  by_contra hn
  let S := {i : Node C // ¬ Acc child i}
  let b := ZFSet.range (fun i : S => i.val.val)
  obtain ⟨i,hi,hm⟩ := h.2.2 b (by
    intro y hy
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hy
    exact j.val.property) ⟨x.val,ZFSet.mem_range.mpr ⟨⟨x,hn⟩,rfl⟩⟩
  obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp hi
  apply j.property
  constructor
  intro k hk
  by_contra nk
  exact hm k.val (ZFSet.mem_range.mpr ⟨⟨k,nk⟩,rfl⟩) (graph.mpr hk)

def direct (i : Node C) (x : Cantor) :=
  ∃ n, ZFSet.pair i.val (vn n) ∈ C.indices ∧
    ZFSet.pair i.val (vn (if x n then 1 else 0)) ∈ C.digits

def value (h : Valid E omegaV C) (x : Cantor) : Node C → Prop :=
  (founded h).fix (C := fun _ => Prop) fun i prev =>
    ((∃ j, ∃ l : child j i, prev j l) ∨ direct i x) ↔ i.val ∉ C.neg

theorem valueEq (h : Valid E omegaV C) (x : Cantor) (i : Node C) :
    value h x i ↔ (((∃ j, child j i ∧ value h x j) ∨ direct i x) ↔ i.val ∉ C.neg) := by
  unfold value
  rw [WellFounded.fix_eq]
  simp only [exists_prop]

private theorem directEq (x : Cantor) (i : Node C) :
    (∃ j, j ∈ omegaV ∧ graphValue E C.indices i.val j ∧
      ∃ k, k ∈ omegaV ∧ graphValue E C.digits i.val k ∧ graphValue E (graphOf x) j k) ↔
    direct i x := by
  simp only [graph,graphOf,ZFSet.mem_range]
  constructor
  · rintro ⟨j,_,a,k,_,b,n,e⟩
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_injective e
    exact ⟨n,a,b⟩
  · rintro ⟨n,a,b⟩
    exact ⟨_,ZFSet.mem_range.mpr ⟨n,rfl⟩,a,_,ZFSet.mem_range.mpr ⟨_,rfl⟩,b,n,rfl⟩

private lemma hitEq (x : Cantor) (i : Node C) {f b g : V}
    (hb : predecessors E C.nodes C.edges i.val b) (hg : isRestriction E f b g) :
    Hit E omegaV C (graphOf x) i.val g ↔
      (∃ j : Node C, child j i ∧ graphValue E f j.val omegaV) ∨ direct i x := by
  apply or_congr _ (directEq x i)
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨hf,k,hk,t,ht⟩ := (hg _).mp (graph.mp hj)
    obtain ⟨rfl,rfl⟩ := ZFSet.pair_injective (pairEq.mp ht)
    obtain ⟨hn,he⟩ := (hb _).mp hk
    exact ⟨⟨_,hn⟩,graph.mp he,graph.mpr hf⟩
  · rintro ⟨j,hj,hf⟩
    exact ⟨_,graph.mpr ((hg _).mpr ⟨graph.mp hf,j.val,
      (hb _).mpr ⟨j.property,graph.mpr hj⟩,omegaV,pairEq.mpr rfl⟩)⟩

private lemma rootNe (h : Valid E omegaV C) : C.root ≠ omegaV := by
  have t := h.2.1 _ h.1
  intro e
  rw [e] at t
  exact ZFSet.mem_irrefl _ t

private lemma assignmentValue (h : Valid E omegaV C) {x : Cantor} {f : V}
    (a : Assignment E omegaV C (graphOf x) f) (i : Node C) :
    graphValue E f i.val omegaV ↔ value h x i := by
  induction i using (founded h).induction with
  | h i ih =>
    obtain ⟨b,hb,g,hg,y,hy,hs⟩ := a.2 _ i.property
    have hval : graphValue E f i.val omegaV ↔ y = omegaV :=
      ⟨fun ho => (a.1.1.2 _ i.property).unique hy ho,fun e => e ▸ hy⟩
    have step : y = omegaV ↔ (Hit E omegaV C (graphOf x) i.val g ↔ i.val ∉ C.neg) := by
      rcases hs with ⟨t,e⟩|⟨t,e⟩
      · exact iff_of_true e t
      · exact iff_of_false (e ▸ rootNe h) t
    rw [hval,step,hitEq x i hb hg,valueEq h x i]
    exact iff_congr (or_congr (exists_congr fun j => and_congr_right fun l => ih j l) Iff.rfl)
      Iff.rfl


private lemma assignmentExists (h : Valid E omegaV C) (x : Cantor) :
    ∃ f, Assignment E omegaV C (graphOf x) f := by
  let tag (i : Node C) := if value h x i then omegaV else C.root
  let f := ZFSet.range fun i : Node C => ZFSet.pair i.val (tag i)
  have reads (i : Node C) (y : V) : graphValue E f i.val y ↔ tag i = y := by
    rw [graph,ZFSet.mem_range]
    constructor
    · rintro ⟨j,e⟩
      obtain ⟨e,t⟩ := ZFSet.pair_injective e
      exact (Subtype.ext e : j = i) ▸ t
    · rintro rfl
      exact ⟨i,rfl⟩
  have tells (i : Node C) : graphValue E f i.val omegaV ↔ value h x i := by
    rw [reads]
    simp [tag,rootNe h]
  refine ⟨f,⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro a
    constructor
    · intro ha
      exact ⟨_,(reads ⟨a,ha⟩ _).mpr rfl⟩
    · rintro ⟨y,hy⟩
      obtain ⟨i,hi⟩ := ZFSet.mem_range.mp (graph.mp hy)
      exact (ZFSet.pair_injective hi).1 ▸ i.property
  · intro a ha
    exact ⟨_,(reads ⟨a,ha⟩ _).mpr rfl,fun y hy => ((reads ⟨a,ha⟩ y).mp hy).symm⟩
  · intro z hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨_,i.property,_,pairEq.mpr rfl⟩
  intro a ha
  let i : Node C := ⟨a,ha⟩
  let b := ZFSet.sep (fun j => graphValue E C.edges j a) C.nodes
  let g := ZFSet.sep (fun z => ∃ j ∈ b, ∃ y, kuratowski E j y z) f
  have hb : predecessors E C.nodes C.edges a b := fun _ => ZFSet.mem_sep
  have hg : isRestriction E f b g := fun _ => ZFSet.mem_sep
  refine ⟨b,hb,g,hg,tag i,(reads i _).mpr rfl,?_⟩
  have eq : (Hit E omegaV C (graphOf x) i.val g ↔ i.val ∉ C.neg) ↔ value h x i := by
    rw [hitEq x i hb hg,valueEq h x i]
    exact iff_congr (or_congr (exists_congr fun j => and_congr Iff.rfl (tells j)) Iff.rfl)
      Iff.rfl
  by_cases t : value h x i
  · exact .inl ⟨eq.mpr t,ite_eq_left t⟩
  · exact .inr ⟨mt eq.mp t,ite_eq_right t⟩

theorem memInterpretation (h : Valid E omegaV C) (x : Cantor) :
    x ∈ interpretation C ↔ value h x ⟨C.root,h.1⟩ := by
  constructor
  · rintro ⟨f,hf,ht⟩
    exact (assignmentValue h hf ⟨C.root,h.1⟩).mp ht
  · intro ht
    obtain ⟨f,hf⟩ := assignmentExists h x
    exact ⟨f,hf,(assignmentValue h hf ⟨C.root,h.1⟩).mpr ht⟩

private lemma measurableDirect (i : Node C) : Measurable (direct i) := by
  unfold direct
  apply Measurable.exists
  intro n
  apply Measurable.and measurable_const
  exact (measurable_of_countable (fun b : Bool =>
    ZFSet.pair i.val (vn (if b then 1 else 0)) ∈ C.digits)).comp (measurable_pi_apply n)

theorem measurableValue (h : Valid E omegaV C) (i : Node C) :
    Measurable (fun x => value h x i) := by
  have hc : {v : V | v ∈ C.nodes}.Countable := (Set.countable_range vn).mono fun v hv =>
    ZFSet.mem_range.mp (h.2.1 v hv)
  haveI : Countable (Node C) := hc.to_subtype
  induction i using (founded h).induction with
  | h i ih =>
    simp_rw [valueEq h _ i]
    apply Measurable.iff _ measurable_const
    apply Measurable.or _ (measurableDirect i)
    apply Measurable.exists
    intro j
    by_cases hj : child j i
    · exact Measurable.and measurable_const (ih j hj)
    · simp only [hj,false_and]
      exact measurable_const

theorem borel (h : Valid E omegaV C) : MeasurableSet (interpretation C) := by
  have eq : interpretation C = {x | value h x ⟨C.root,h.1⟩} :=
    Set.ext fun x => memInterpretation h x
  rw [eq]
  exact (measurableValue h _).setOf

end Circuit

namespace Reflection
open Classical
abbrev O := Ordinal.{0}

private theorem bound (r : RealCode) {α : Type*} [Small.{0} α] (f : α → V)
    (h : ∀ i, inL r (f i)) : ∃ a : O, ∀ i, f i ∈ levelAt r a := by
  choose a ha using h
  exact ⟨⨆ i, a i,fun i => levelMono r (Ordinal.le_iSup a i) (ha i)⟩

private def witness (r : RealCode) (p : F) (v : List V) : V :=
  if h : ∃ x, inL r x ∧ setTruth {z | inL r z} r p (x :: v) then h.choose else vn 0

private theorem enlarge (r : RealCode) (a : O) :
    ∃ b : O, a ≤ b ∧ ∀ p v, (∀ x ∈ v, x ∈ levelAt r a) →
      witness r p v ∈ levelAt r b := by
  haveI := Hull.tiny r a
  let f (d : F × List ↥(levelAt r a)) := witness r d.1 (d.2.map Subtype.val)
  have h (d) : inL r (f d) := by
    unfold f witness
    split
    · next h => exact h.choose_spec.1
    · exact Hull.Data.vnL r _
  obtain ⟨b,hb⟩ := bound r f h
  refine ⟨max a b,le_max_left _ _,fun p v hv => levelMono r (le_max_right _ _) ?_⟩
  let t : List ↥(levelAt r a) := v.attach.map fun x => ⟨x.val,hv _ x.property⟩
  have et : t.map Subtype.val = v := by
    simp only [t,List.map_map,Function.comp_def,List.attach_map_subtype_val]
  exact et ▸ (show witness r p (t.map Subtype.val) ∈ levelAt r b from hb (p,t))

private theorem reflect (r : RealCode) (a : O) :
    ∃ b : O, a ≤ b ∧ ∀ p v, (∀ x ∈ v, x ∈ levelAt r b) →
      (setTruth (levelAt r b) r p v ↔ setTruth {z | inL r z} r p v) := by
  choose step stepLe out using enlarge r
  let seq : ℕ → O := Nat.rec a (fun _ t => step t)
  have mono : Monotone seq := monotone_nat_of_le_succ fun n => stepLe (seq n)
  let b := ⨆ n, seq n
  have sub (n) : levelAt r (seq n) ⊆ levelAt r b := levelMono r (Ordinal.le_iSup seq n)
  have finite (v : List V) (h : ∀ x ∈ v, x ∈ levelAt r b) :
      ∃ n, ∀ x ∈ v, x ∈ levelAt r (seq n) := by
    induction v with
    | nil => exact ⟨0,by simp⟩
    | cons x v ih =>
      have hx := h x (by simp)
      rw [levelAt] at hx
      obtain ⟨i,hi,hd⟩ := hx
      obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.mp hi
      have m : x ∈ levelAt r (seq n) := by rw [levelAt]; exact ⟨i,hn,hd⟩
      obtain ⟨k,hk⟩ := ih fun y hy => h y (by simp [hy])
      refine ⟨max n k,fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with e|e
      · subst y
        exact levelMono r (mono (le_max_left _ _)) m
      · exact levelMono r (mono (le_max_right _ _)) (hk _ e)
  refine ⟨b,Ordinal.le_iSup seq 0,fun p v hv => ?_⟩
  induction p generalizing v with
  | eq | mem | pred => rfl
  | neg p ih => exact not_congr (ih v hv)
  | conj p q ih jh => exact and_congr (ih v hv) (jh v hv)
  | ex p ih =>
    simp only [setTruth]
    constructor
    · rintro ⟨x,hx,t⟩
      exact ⟨x,⟨_,hx⟩,(ih (x :: v) (by simp [hx]; exact hv)).mp t⟩
    · intro h
      obtain ⟨n,hn⟩ := finite v hv
      have hx := sub (n+1) (out (seq n) p v hn)
      change ∃ x, inL r x ∧ setTruth {z | inL r z} r p (x :: v) at h
      rw [witness,dite_eq_left h] at hx
      exact ⟨_,hx,(ih (h.choose :: v) (by simp [hx]; exact hv)).mpr h.choose_spec.2⟩

theorem definable {z : V} (hz : ∀ x ∈ z, inL r x) (p : F) (v : List V)
    (hv : ∀ x ∈ v, inL r x)
    (hp : ∀ x, inL r x → (x ∈ z ↔ setTruth {z | inL r z} r p (x :: v))) : inL r z := by
  obtain ⟨a,ha⟩ := bound r (fun x : z => x.val) (fun x => hz _ x.property)
  obtain ⟨b,hb⟩ := bound r (fun i : Fin v.length => v.get i) (fun i => hv _ (List.get_mem _ i))
  obtain ⟨d,hd,he⟩ := reflect r (max a b)
  have hm (x) (h : x ∈ v) : x ∈ levelAt r d := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact levelMono r ((le_max_right _ _).trans hd) (hb i)
  refine ⟨Order.succ d,?_⟩
  rw [levelSucc]
  refine ⟨p,v,hm,fun x => ?_⟩
  have e (hx : x ∈ levelAt r d) : x ∈ z ↔ setTruth (levelAt r d) r p (x :: v) :=
    (hp x ⟨_,hx⟩).trans (he p (x :: v) (by simp [hx]; exact hm)).symm
  constructor
  · intro h
    have hx : x ∈ levelAt r d := levelMono r ((le_max_left _ _).trans hd) (ha ⟨x,h⟩)
    exact ⟨hx,(e hx).mp h⟩
  · exact fun h => (e h.1).mpr h.2


theorem transitive {x y : V} (hy : inL r y) (h : x ∈ y) : inL r x :=
  (Hull.lower hy h).1

theorem doubleton {a b : V} (ha : inL r a) (hb : inL r b) : inL r {a,b} := by
  apply definable _ (.neg (.conj (.neg (.eq 0 1)) (.neg (.eq 0 2)))) [a,b]
  · simp [ha,hb]
  · intro x _
    simp [setTruth]
    tauto
  · intro x h
    rcases ZFSet.mem_pair.mp h with e|e
    · exact e.symm ▸ ha
    · exact e.symm ▸ hb

theorem pair {a b : V} (ha : inL r a) (hb : inL r b) : inL r (ZFSet.pair a b) :=
  doubleton (Hull.singletonL ha) (doubleton ha hb)

theorem parameter (r : RealCode) : inL r (realSet r) := by
  refine definable ?_ (.pred 0) [] (by simp) ?_
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact Hull.Data.vnL _ _
  · intro x _
    rw [realSet,ZFSet.mem_range,setTruth]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨_,rfl,n.val,rfl,n.property⟩
    · rintro ⟨y,h,n,e,t⟩
      exact ⟨⟨n,t⟩,e.symm.trans (Option.some.inj h).symm⟩


private def proper (x : V) := x = ∅ ∨ ∃ y : V, x = insert y y

private lemma vnZero : vn 0 = ∅ := by
  apply ZFSet.ext
  intro t
  rw [vn,ZFSet.mem_range]
  simp

private lemma vnStep (n : ℕ) : vn (n+1) = insert (vn n) (vn n) := by
  apply ZFSet.ext
  intro t
  rw [vn,ZFSet.mem_range,ZFSet.mem_insert_iff]
  have e : t ∈ vn n ↔ ∃ k : Fin n, vn k.val = t := by rw [vn,ZFSet.mem_range]
  rw [e]
  constructor
  · rintro ⟨k,rfl⟩
    rcases (Nat.le_of_lt_succ k.isLt).eq_or_lt with h|h
    · exact .inl (congrArg vn h)
    · exact .inr ⟨⟨k.val,h⟩,rfl⟩
  · rintro (rfl|⟨k,rfl⟩)
    · exact ⟨⟨n,Nat.lt_succ_self n⟩,rfl⟩
    · exact ⟨⟨k.val,Nat.lt_succ_of_lt k.isLt⟩,rfl⟩

private lemma properIff (x : V) :
    x ∈ omegaV ↔ proper x ∧ ∀ y ∈ x, proper y := by
  rw [omegaV,ZFSet.mem_range]
  constructor
  · rintro ⟨n,rfl⟩
    have good (k : ℕ) : proper (vn k) := by
      cases k with
      | zero => exact .inl vnZero
      | succ m => exact .inr ⟨_,vnStep m⟩
    refine ⟨good n,fun y hy => ?_⟩
    rw [vn,ZFSet.mem_range] at hy
    obtain ⟨k,rfl⟩ := hy
    exact good _
  · induction x using ZFSet.inductionOn with
    | _ x ih =>
      rintro ⟨h,hs⟩
      rcases h with rfl|⟨y,rfl⟩
      · exact ⟨_,vnZero⟩
      have hy : y ∈ insert y y := ZFSet.mem_insert_iff.mpr (.inl rfl)
      obtain ⟨n,rfl⟩ := ih y hy ⟨hs y hy,fun t ht => hs t (ZFSet.mem_insert_iff.mpr (.inr ht))⟩
      exact ⟨_,vnStep n⟩

private def properF : F :=
  let memX := F.mem 0 2
  let memY := F.neg (.conj (.neg (.eq 0 1)) (.neg (.mem 0 1)))
  let mismatch := F.neg (.conj (.neg (.conj memX (.neg memY))) (.neg (.conj memY (.neg memX))))
  .neg (.conj (.ex (.mem 0 1)) (.neg (.ex (.neg (.ex mismatch)))))

private lemma properTruth {x : V} (hx : inL r x) (v : List V) :
    setTruth {z | inL r z} r properF (x :: v) ↔ proper x := by
  simp only [properF,setTruth,List.getElem?_cons_zero,List.getElem?_cons_succ,
    Option.some.injEq,Set.mem_ofPred_eq]
  simp


  constructor
  · intro h
    by_cases e : x = ∅
    · exact .inl e
    obtain ⟨a,ha⟩ : ∃ a, a ∈ x := by
      by_contra! hn
      exact e (ZFSet.ext fun z => iff_of_false (hn z) (ZFSet.notMem_empty z))
    obtain ⟨y,hy,he⟩ := h a (transitive hx ha) ha
    refine .inr ⟨y,ZFSet.ext fun z => ?_⟩
    rw [ZFSet.mem_insert_iff]
    constructor
    · intro hz
      exact or_iff_not_imp_left.mpr ((he z (transitive hx hz)).1 hz)
    · rintro (rfl|hz)
      · exact (he z hy).2 fun h => (h rfl).elim
      · exact (he z (transitive hy hz)).2 fun _ => hz
  · rintro (rfl|⟨y,rfl⟩) a _ ha
    · exact (ZFSet.notMem_empty _ ha).elim
    refine ⟨y,transitive hx (ZFSet.mem_insert_iff.mpr (.inl rfl)),fun z _ => ?_⟩
    rw [ZFSet.mem_insert_iff]
    tauto

theorem omega (r : RealCode) : inL r omegaV := by
  refine definable ?_ (.conj properF (.neg (.ex (.conj (.mem 0 1) (.neg properF))))) []
    (by simp) ?_
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact Hull.Data.vnL r _
  · intro x hx
    rw [properIff,setTruth,properTruth hx]
    refine and_congr Iff.rfl ?_
    simp only [setTruth,Set.mem_ofPred_eq,List.getElem?_cons_zero,List.getElem?_cons_succ,
      Option.some.injEq]
    constructor
    · rintro h ⟨y,hy,⟨a,b,ha,hb,t⟩,hn⟩
      subst a b
      exact hn ((properTruth hy [x]).mpr (h y t))
    · intro h y hy
      have hl := transitive hx hy
      apply (properTruth hl [x]).mp
      exact Classical.by_contradiction fun hn => h ⟨y,hl,⟨_,_,rfl,rfl,hy⟩,hn⟩

end Reflection

namespace ArithmeticL
open Reflection Classical
abbrev L (r : RealCode) := {x : V // inL r x}
abbrev ctx (X : Type*) := X → List V
variable {X : Type*} {v : ctx X} {p q : X → Prop}

def D (r : RealCode) (v : ctx X) (p : X → Prop) :=
  ∃ f, ∀ x, p x ↔ setTruth {z | inL r z} r f (v x)

def Var (v : ctx X) (a : X → V) := ∃ i : ℕ, ∀ x, (v x)[i]? = some (a x)
def N (v : ctx X) (n : X → ℕ) := Var v (fun x => vn (n x))
def W (v : ctx X) := Var v (fun _ => omegaV) ∧ N v (fun _ => 0)

def push {Y : Type*} (v : ctx X) (f : Y → V) (x : X × Y) := f x.2 :: v x.1

variable {a b zv : X → V} {m n : X → ℕ}

lemma Var.up {Y : Type*} (h : Var v a) (f : Y → V) : Var (push v f) (fun x => a x.1) := by
  obtain ⟨i,hi⟩ := h
  exact ⟨i+1,fun x => hi x.1⟩
lemma N.up {Y : Type*} (h : N v n) (f : Y → V) : N (push v f) (fun x => n x.1) :=
  Var.up h f
lemma W.up {Y : Type*} (h : W v) (f : Y → V) : W (push v f) :=
  ⟨h.1.up f,h.2.up f⟩
lemma head {Y : Type*} (f : Y → V) : Var (push v f) (fun x => f x.2) :=
  ⟨0,fun _ => rfl⟩
lemma num : N (push v vn) (fun x => x.2) := head vn

lemma D.congr (h : D r v p) (e : ∀ x, p x ↔ q x) : D r v q := by
  obtain ⟨f,hf⟩ := h
  exact ⟨f,fun x => (e x).symm.trans (hf x)⟩
lemma D.and (h : D r v p) (k : D r v q) : D r v (fun x => p x ∧ q x) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  exact ⟨.conj f g,fun x => and_congr (hf x) (hg x)⟩
lemma D.neg (h : D r v p) : D r v (fun x => ¬ p x) := by
  obtain ⟨f,hf⟩ := h
  exact ⟨.neg f,fun x => not_congr (hf x)⟩
lemma D.or (h : D r v p) (k : D r v q) : D r v (fun x => p x ∨ q x) :=
  (h.neg.and k.neg).neg.congr (by intro; tauto)
lemma D.imp (h : D r v p) (k : D r v q) : D r v (fun x => p x → q x) :=
  (h.and k.neg).neg.congr (by intro; tauto)
lemma D.iff (h : D r v p) (k : D r v q) : D r v (fun x => p x ↔ q x) :=
  ((h.imp k).and (k.imp h)).congr (by intro; tauto)

lemma eqD (h : Var v a) (k : Var v b) : D r v (fun x => a x = b x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨.eq i j,fun x => by simp [setTruth,hi,hj,eq_comm]⟩
lemma memD (h : Var v a) (k : Var v b) : D r v (fun x => a x ∈ b x) := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  exact ⟨.mem i j,fun x => by simp [setTruth,hi,hj]⟩

lemma exL {P : X → L r → Prop}
    (h : D r (push v Subtype.val) (fun z : X × L r => P z.1 z.2)) :
    D r v (fun x => ∃ y, P x y) := by
  obtain ⟨f,hf⟩ := h
  refine ⟨.ex f,fun x => ?_⟩
  rw [setTruth]
  exact ⟨fun ⟨y,t⟩ => ⟨y.val,y.property,(hf (x,y)).mp t⟩,
    fun ⟨y,hy,t⟩ => ⟨⟨y,hy⟩,(hf (x,⟨y,hy⟩)).mpr t⟩⟩

lemma allL {P : X → L r → Prop}
    (h : D r (push v Subtype.val) (fun z : X × L r => P z.1 z.2)) :
    D r v (fun x => ∀ y, P x y) :=
  (exL (P := fun x y => ¬ P x y) h.neg).neg.congr (by simp)

lemma exN {P : X → ℕ → Prop} (hw : W v)
    (h : D r (push v vn) (fun z => P z.1 z.2)) : D r v (fun x => ∃ y, P x y) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨i,hi⟩ := hw.1
  refine ⟨.ex (.conj (.mem 0 (i+1)) f),fun x => ?_⟩
  simp only [setTruth,List.getElem?_cons_zero,List.getElem?_cons_succ,hi,Option.some.injEq]
  constructor
  · rintro ⟨n,t⟩
    exact ⟨_,Hull.Data.vnL r n,⟨_,_,rfl,rfl,ZFSet.mem_range.mpr ⟨n,rfl⟩⟩,(hf (x,n)).mp t⟩
  · rintro ⟨y,_,⟨a,b,rfl,rfl,hm⟩,t⟩
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hm
    exact ⟨n,(hf (x,n)).mpr t⟩

lemma allN {P : X → ℕ → Prop} (hw : W v)
    (h : D r (push v vn) (fun z => P z.1 z.2)) : D r v (fun x => ∀ y, P x y) :=
  (exN (P := fun x y => ¬ P x y) hw h.neg).neg.congr (by simp)

lemma same (h : N v m) (k : N v n) : D r v (fun x => m x = n x) :=
  (eqD (r := r) h k).congr fun _ => vnInj.eq_iff
lemma less (h : N v m) (k : N v n) : D r v (fun x => m x < n x) :=
  (memD (r := r) h k).congr fun x => by
    rw [show vn (n x) = ZFSet.range (fun i : Fin (n x) => vn i.val) by rw [vn],ZFSet.mem_range]
    exact ⟨fun ⟨i,e⟩ => (vnInj e) ▸ i.isLt,fun l => ⟨⟨_,l⟩,rfl⟩⟩


lemma doubleD (ha : Var v a) (hb : Var v b) (hc : Var v zv)
    (hL : ∀ x, inL r (a x) ∧ inL r (b x) ∧ inL r (zv x)) :
    D r v (fun x => zv x = ({a x,b x} : V)) := by
  let s := @Subtype.val V (inL r)
  have d : D r v (fun x => ∀ y : L r, y.val ∈ zv x ↔ y.val = a x ∨ y.val = b x) :=
    allL ((memD (head s) (hc.up s)).iff
      ((eqD (head s) (ha.up s)).or (eqD (head s) (hb.up s))))
  apply d.congr
  intro x
  constructor
  · intro e
    apply ZFSet.ext
    intro y
    rw [ZFSet.mem_pair]
    obtain ⟨h1,h2,h3⟩ := hL x
    constructor
    · intro hy
      exact (e ⟨y,transitive h3 hy⟩).mp hy
    · rintro (rfl|rfl)
      · exact (e ⟨_,h1⟩).mpr (.inl rfl)
      · exact (e ⟨_,h2⟩).mpr (.inr rfl)
  · intro e y
    rw [e,ZFSet.mem_pair]

lemma pairD (ha : Var v a) (hb : Var v b) (hc : Var v zv)
    (hL : ∀ x, inL r (a x) ∧ inL r (b x) ∧ inL r (zv x)) :
    D r v (fun x => zv x = ZFSet.pair (a x) (b x)) := by
  let s := @Subtype.val V (inL r)
  have d : D r v (fun x => ∃ y z : L r, y.val = ({a x,a x} : V) ∧
      z.val = ({a x,b x} : V) ∧ zv x = ({y.val,z.val} : V)) := by
    apply exL
    apply exL
    exact (doubleD ((ha.up s).up s) ((ha.up s).up s) ((head s).up s)
      (fun x => ⟨(hL x.1.1).1,(hL x.1.1).1,x.1.2.property⟩)).and
      ((doubleD ((ha.up s).up s) ((hb.up s).up s) (head s)
        (fun x => ⟨(hL x.1.1).1,(hL x.1.1).2.1,x.2.property⟩)).and
      (doubleD ((head s).up s) (head s) ((hc.up s).up s)
        (fun x => ⟨x.1.2.property,x.2.property,(hL x.1.1).2.2⟩)))
  apply d.congr
  intro x
  obtain ⟨h1,h2,_⟩ := hL x
  constructor
  · rintro ⟨y,z,hy,hz,e⟩
    simp [e,hy,hz,ZFSet.pair]
  · intro e
    exact ⟨⟨_,doubleton h1 h1⟩,⟨_,doubleton h1 h2⟩,rfl,rfl,by simpa [ZFSet.pair] using e⟩

lemma graphD (hf : Var v a) (hm : N v m) (hn : N v n) :
    D r v (fun x => ZFSet.pair (vn (m x)) (vn (n x)) ∈ a x) := by
  let s := @Subtype.val V (inL r)
  have d : D r v (fun x => ∃ z : L r,
      z.val = ZFSet.pair (vn (m x)) (vn (n x)) ∧ z.val ∈ a x) := by
    apply exL
    exact (pairD (Var.up hm s) (Var.up hn s) (head s)
      (fun x => ⟨Hull.Data.vnL _ _,Hull.Data.vnL _ _,x.2.property⟩)).and (memD (head s) (hf.up s))
  exact d.congr fun _ => ⟨fun ⟨_,e,h⟩ => e ▸ h,
    fun h => ⟨⟨_,Reflection.pair (Hull.Data.vnL _ _) (Hull.Data.vnL _ _)⟩,rfl,h⟩⟩


lemma insertL {x y : V} (hx : inL r x) (hy : inL r y) : inL r (insert x y) := by
  refine definable ?_ (.neg (.conj (.neg (.eq 0 1)) (.neg (.mem 0 2)))) [x,y]
    (by simp [hx,hy]) ?_
  · intro z hz
    rcases ZFSet.mem_insert_iff.mp hz with e|e
    · exact e.symm ▸ hx
    · exact transitive hy e
  · intro z _
    simp [ZFSet.mem_insert_iff,setTruth]
    tauto

def atNum (z : V) (i y : ℕ) := ZFSet.pair (vn i) (vn y) ∈ z

private lemma finiteTrace (r : RealCode) (f : ℕ → ℕ) (n : ℕ) :
    ∃ z : L r, ∀ i y, atNum z.val i y ↔ i < n ∧ f i = y := by
  induction n with
  | zero =>
    have h : inL r ∅ := vnZero ▸ Hull.Data.vnL r 0
    exact ⟨⟨∅,h⟩,by simp [atNum]⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨⟨_,insertL (Reflection.pair (Hull.Data.vnL r n) (Hull.Data.vnL r (f n))) z.property⟩,
      fun i y => ?_⟩
    change _ ∈ insert _ _ ↔ _
    rw [ZFSet.mem_insert_iff,show _ ∈ z.val ↔ _ from hz i y]
    have eq : ZFSet.pair (vn i) (vn y) = ZFSet.pair (vn n) (vn (f n)) ↔ i = n ∧ y = f n := by
      constructor
      · intro h
        exact ⟨vnInj (ZFSet.pair_injective h).1,vnInj (ZFSet.pair_injective h).2⟩
      · rintro ⟨rfl,rfl⟩
        rfl
    rw [eq]
    grind

def Unary (r : RealCode) (f : ℕ → ℕ) := ∀ {X : Type 1} {v : ctx X} {a b : X → ℕ},
  W v → N v a → N v b → D r v (fun x => f (a x) = b x)
def Binary (r : RealCode) (f : ℕ → ℕ → ℕ) :=
  ∀ {X : Type 1} {v : ctx X} {a b t : X → ℕ},
  W v → N v a → N v b → N v t → D r v (fun x => f (a x) (b x) = t x)
def Ternary (r : RealCode) (f : ℕ → ℕ → ℕ → ℕ) :=
  ∀ {X : Type 1} {v : ctx X} {a b t u : X → ℕ},
  W v → N v a → N v b → N v t → N v u → D r v (fun x => f (a x) (b x) (t x) = u x)

lemma successor (r : RealCode) : Unary r Nat.succ := by
  intro X v a b hw ha hb
  have h : D r v (fun x => a x < b x ∧ ¬ ∃ n, a x < n ∧ n < b x) := by
    apply D.and (less ha hb)
    apply D.neg
    apply exN hw
    exact (less (ha.up vn) num).and (less num (hb.up vn))
  apply h.congr
  intro x
  constructor
  · rintro ⟨hl,hn⟩
    by_contra ne
    exact hn ⟨(a x)+1,by omega,by omega⟩
  · rintro e
    exact ⟨by omega,fun ⟨i,h,k⟩ => by omega⟩

private lemma recIff (r : RealCode) (f : ℕ → ℕ) (g : ℕ → ℕ → ℕ → ℕ)
    (a n t : ℕ) :
    Nat.rec (f a) (g a) n = t ↔
      ∀ z : L r, (∃ y, f a = y ∧ atNum z.val 0 y) →
        (∀ i y j w, i < n → atNum z.val i y → i.succ = j → g a i y = w → atNum z.val j w) →
        atNum z.val n t := by
  let F : ℕ → ℕ := Nat.rec (f a) (g a)
  constructor
  · rintro rfl z ⟨y,rfl,hy⟩ step
    suffices ∀ k ≤ n, atNum z.val k (F k) from this n le_rfl
    intro k
    induction k with
    | zero => exact fun _ => hy
    | succ k ih => exact fun l => step k (F k) _ _ l (ih (by omega)) rfl rfl
  · intro h
    obtain ⟨z,hz⟩ := finiteTrace r F (n+1)
    apply ((hz n t).mp (h z ⟨_,rfl,(hz _ _).mpr ⟨by omega,rfl⟩⟩ ?_)).2
    rintro i y j w l hy rfl rfl
    rw [← ((hz i y).mp hy).2]
    exact (hz _ _).mpr ⟨by omega,rfl⟩

lemma recD {f : ℕ → ℕ} {g : ℕ → ℕ → ℕ → ℕ} (hf : Unary r f) (hg : Ternary r g) :
    Binary r (fun a n => Nat.rec (f a) (g a) n) := by
  intro X v a n t hw ha hn ht
  simp only [recIff r f g]
  let s := @Subtype.val V (inL r)
  apply allL
  have w := hw.up s
  apply D.imp
  · apply exN w
    exact (hf (w.up vn) ((ha.up s).up vn) num).and
      (graphD ((head s).up vn) (w.2.up vn) num)
  apply D.imp
  · apply allN w
    apply allN (w.up vn)
    apply allN ((w.up vn).up vn)
    apply allN (((w.up vn).up vn).up vn)
    have w4 := (((w.up vn).up vn).up vn).up vn
    apply D.imp (less (((num.up vn).up vn).up vn) (((((hn.up s).up vn).up vn).up vn).up vn))
    apply D.imp (graphD (((((head s).up vn).up vn).up vn).up vn)
      (((num.up vn).up vn).up vn) ((num.up vn).up vn))
    apply D.imp (successor r w4 (((num.up vn).up vn).up vn) (num.up vn))
    apply D.imp (hg w4 (((((ha.up s).up vn).up vn).up vn).up vn)
      (((num.up vn).up vn).up vn) ((num.up vn).up vn) num)
    exact graphD (((((head s).up vn).up vn).up vn).up vn) (num.up vn) num
  exact graphD (head s) (hn.up s) (ht.up s)


lemma addition (r : RealCode) : Binary r Nat.add := by
  have h : Unary r id := fun _ ha hb => same ha hb
  have g : Ternary r (fun _ _ n => n.succ) := fun w _ _ ht hu => successor r w ht hu
  have e : Nat.add = fun a n => Nat.rec a (fun _ t => Nat.succ t) n := by
    funext a n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg Nat.succ ih
  rw [e]
  intro X v a b t w ha hb ht
  exact recD (f := id) (g := fun _ _ n => n.succ) h g w ha hb ht

lemma multiplication (r : RealCode) : Binary r Nat.mul := by
  have h : Unary r (fun _ => 0) := fun w _ hb => same w.2 hb
  have g : Ternary r (fun a _ n => n+a) := fun w ha _ ht hu => addition r w ht ha hu
  have e : Nat.mul = fun a n => Nat.rec 0 (fun _ t => t+a) n := by
    funext a n; induction n with
    | zero => rfl
    | succ n ih => exact congrArg (fun t => t+a) ih
  rw [e]
  intro X v a b t w ha hb ht
  exact recD (f := fun _ => 0) (g := fun a _ n => n+a) h g w ha hb ht

lemma pairing (r : RealCode) : Binary r Nat.pair := by
  intro X v a b t w ha hb ht
  have h : D r v (fun x =>
      (a x < b x ∧ ∃ i, b x * b x = i ∧ i + a x = t x) ∨
      (¬ a x < b x) ∧ ∃ i j, a x * a x = i ∧ i + a x = j ∧ j + b x = t x) := by
    apply D.or
    · apply D.and (less ha hb)
      apply exN w
      exact (multiplication r (w.up vn) (hb.up vn) (hb.up vn) num).and
        (addition r (w.up vn) num (ha.up vn) (ht.up vn))
    · apply D.and (less ha hb).neg
      apply exN w
      apply exN (w.up vn)
      have w2 := (w.up vn).up vn
      have a2 := (ha.up vn).up vn
      exact (multiplication r w2 a2 a2 (num.up vn)).and
        ((addition r w2 (num.up vn) a2 num).and
        (addition r w2 num ((hb.up vn).up vn) ((ht.up vn).up vn)))
  apply h.congr
  intro x
  by_cases l : a x < b x <;> simp [Nat.pair,l]

lemma unpairD {f : ℕ → ℕ → ℕ} (h : Binary r f) : Unary r (Nat.unpaired f) := by
  intro X v a t w ha ht
  have d : D r v (fun x => ∃ i j, Nat.pair i j = a x ∧ f i j = t x) := by
    apply exN w
    apply exN (w.up vn)
    have w2 := (w.up vn).up vn
    exact (pairing r w2 (num.up vn) num ((ha.up vn).up vn)).and
      (h w2 (num.up vn) num ((ht.up vn).up vn))
  apply d.congr
  intro x
  constructor
  · rintro ⟨i,j,e,hf⟩
    simpa [← e,Nat.unpaired] using hf
  · exact fun h => ⟨_,_,Nat.pair_unpair _,h⟩

lemma primitive {f : ℕ → ℕ} (r : RealCode) (hf : Nat.Primrec f) : Unary r f := by
  induction hf with
  | zero => exact fun w _ hb => same w.2 hb
  | succ => exact successor r
  | left => exact unpairD (f := fun i _ => i) fun _ ha _ ht => same ha ht
  | right => exact unpairD (f := fun _ j => j) fun _ _ hb ht => same hb ht
  | @comp f g _ _ ih jh =>
    intro X v a t w ha ht
    have d : D r v (fun x => ∃ i, g (a x) = i ∧ f i = t x) := by
      apply exN w
      exact (jh (w.up vn) (ha.up vn) num).and (ih (w.up vn) num (ht.up vn))
    exact d.congr (by simp)
  | @pair f g _ _ ih jh =>
    intro X v a t w ha ht
    have d : D r v (fun x => ∃ i j, f (a x) = i ∧ g (a x) = j ∧ Nat.pair i j = t x) := by
      apply exN w
      apply exN (w.up vn)
      have w2 := (w.up vn).up vn
      have a2 := (ha.up vn).up vn
      exact (ih w2 a2 (num.up vn)).and ((jh w2 a2 num).and
        (pairing r w2 (num.up vn) num ((ht.up vn).up vn)))
    exact d.congr (by simp)
  | @prec f g _ _ ih jh =>
    apply unpairD
    apply recD ih
    intro X v a b t u w ha hb ht hu
    have d : D r v (fun x => ∃ i j, Nat.pair (b x) (t x) = i ∧
        Nat.pair (a x) i = j ∧ g j = u x) := by
      apply exN w
      apply exN (w.up vn)
      have w2 := (w.up vn).up vn
      exact (pairing r w2 ((hb.up vn).up vn) ((ht.up vn).up vn) (num.up vn)).and
        ((pairing r w2 ((ha.up vn).up vn) (num.up vn) num).and
          (jh w2 num ((hu.up vn).up vn)))
    exact d.congr (by simp)


lemma unionL {x y : V} (hx : inL r x) (hy : inL r y) : inL r (x ∪ y) := by
  refine definable ?_ (.neg (.conj (.neg (.mem 0 1)) (.neg (.mem 0 2)))) [x,y]
    (by simp [hx,hy]) ?_
  · intro z hz
    exact (ZFSet.mem_union.mp hz).elim (transitive hx) (transitive hy)
  · intro z _
    simp [ZFSet.mem_union,setTruth]
    tauto

lemma collect {z : V} (hz : ∀ y ∈ z, inL r y) {u : V} (hu : inL r u)
    (h : D r (fun y : L r => [y.val,omegaV,vn 0,u]) (fun y => y.val ∈ z)) :
    inL r z := by
  obtain ⟨f,hf⟩ := h
  exact definable hz f [omegaV,vn 0,u] (by simp [omega r,Hull.Data.vnL,hu])
    (fun x hx => hf ⟨x,hx⟩)

variable {α : Type} [Primcodable α] [Inhabited α]
def decodeAll (α : Type) [Primcodable α] [Inhabited α] (i : ℕ) :=
  (Encodable.decode (α := α) i).getD default
lemma decodePR : Primrec (decodeAll α) := Primrec.option_getD_default.comp Primrec.decode
lemma onto : Function.Surjective (decodeAll α) := fun a =>
  ⟨Encodable.encode a,by simp [decodeAll]⟩

def imageV {β : Type} (f : β → V) (p : β → Prop) :=
  ZFSet.range (fun a : {a // p a} => f a.val)
lemma imageIff {β : Type} {f : β → V} {p : β → Prop} {z : V} :
    z ∈ imageV f p ↔ ∃ a, p a ∧ z = f a := by
  rw [imageV,ZFSet.mem_range]
  exact ⟨fun ⟨a,e⟩ => ⟨a.val,a.property,e.symm⟩,fun ⟨a,h,e⟩ => ⟨⟨a,h⟩,e.symm⟩⟩

lemma guarded {f g k : α → ℕ} {u : V} (hu : inL r u)
    (hf : Primrec f) (hg : Primrec g) (hk : Primrec k) :
    inL r (imageV (fun a => ZFSet.pair (vn (f a)) (vn (g a))) (fun a => vn (k a) ∈ u)) := by
  apply collect _ hu
  · let v := fun y : L r => [y.val,omegaV,vn 0,u]
    have w : W v := ⟨⟨1,fun _ => rfl⟩,⟨2,fun _ => rfl⟩⟩
    have y : Var v (fun x => x.val) := ⟨0,fun _ => rfl⟩
    have z : Var v (fun _ => u) := ⟨3,fun _ => rfl⟩
    have d : D r v (fun x => ∃ i a b t, f (decodeAll α i) = a ∧ g (decodeAll α i) = b ∧
        k (decodeAll α i) = t ∧ vn t ∈ u ∧ x.val = ZFSet.pair (vn a) (vn b)) := by
      apply exN w
      apply exN (w.up vn)
      apply exN ((w.up vn).up vn)
      apply exN (((w.up vn).up vn).up vn)
      have w4 := (((w.up vn).up vn).up vn).up vn
      apply D.and (primitive r (Primrec.nat_iff.mp (hf.comp decodePR)) w4
        (((num.up vn).up vn).up vn) ((num.up vn).up vn))
      apply D.and (primitive r (Primrec.nat_iff.mp (hg.comp decodePR)) w4
        (((num.up vn).up vn).up vn) (num.up vn))
      apply D.and (primitive r (Primrec.nat_iff.mp (hk.comp decodePR)) w4
        (((num.up vn).up vn).up vn) num)
      apply D.and (memD (head vn) ((((z.up vn).up vn).up vn).up vn))
      exact pairD (((head vn).up vn).up vn) ((head vn).up vn)
        ((((y.up vn).up vn).up vn).up vn)
        (fun x => ⟨Hull.Data.vnL _ _,Hull.Data.vnL _ _,x.1.1.1.1.property⟩)
    apply d.congr
    intro x
    rw [imageIff]
    constructor
    · rintro ⟨i,_,_,_,rfl,rfl,rfl,h,e⟩
      exact ⟨_,h,e⟩
    · rintro ⟨a,h,e⟩
      obtain ⟨i,rfl⟩ := onto a
      exact ⟨i,_,_,_,rfl,rfl,rfl,h,e⟩
  · intro y hy
    obtain ⟨a,_,rfl⟩ := imageIff.mp hy
    exact Reflection.pair (Hull.Data.vnL _ _) (Hull.Data.vnL _ _)

lemma imagePred {f g : α → ℕ} {P : α → Prop} (hf : Primrec f) (hg : Primrec g)
    (hp : PrimrecPred P) :
    inL r (imageV (fun a => ZFSet.pair (vn (f a)) (vn (g a))) P) := by
  letI := hp.choose
  have e : P = (fun a => vn (Encodable.encode (decide (P a))) ∈
      ({vn (Encodable.encode true)} : V)) := by
    ext a
    by_cases h : P a <;> simp [h,vnInj.eq_iff]
  rw [e]
  exact guarded (Hull.singletonL (Hull.Data.vnL _ _)) hf hg (Primrec.encode.comp hp.decide)

end ArithmeticL


namespace TableCircuit
open ArithmeticL Reflection Encodable
private def row (n : ℕ) := 4*n + 1
private def word (s : Wd) := 4*encode s + 2
private def bit (b : Bool) : ℕ := if b then 1 else 0
private def leaf (i : ℕ) (b : Bool) := 4*i + 3 + bit b

private lemma rowPR : Primrec row :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.id) (Primrec.const _)
private lemma wordPR : Primrec word :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.encode) (Primrec.const _)
private lemma bitPR : Primrec bit := Primrec.dom_bool _
private lemma leafPR : Primrec₂ leaf :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const _)
    Primrec.fst) (Primrec.const _)) (bitPR.comp Primrec.snd)

private def pairs {α : Type} (f g : α → ℕ) (P : α → Prop) : V :=
  imageV (fun a => ZFSet.pair (vn (f a)) (vn (g a))) P
private lemma pairsL {α : Type} [Primcodable α] [Inhabited α] {f g : α → ℕ}
    (h : Primrec f) (k : Primrec g) : inL r (pairs f g (fun _ => True)) :=
  imagePred h k ((Primrec.eq.comp Primrec.id Primrec.id).of_eq fun _ => by simp)

private def edges (u : RealCode) : V :=
  pairs row (fun _ => 0) (fun _ => True) ∪
  pairs (fun p : ℕ × Wd => word p.2) (fun p => row p.1) (fun p => listed u p.1 p.2) ∪
  pairs (fun p : Wd × ℕ × Bool => leaf p.2.1 p.2.2) (fun p => word p.1)
    (fun p => p.1[p.2.1]? = some p.2.2)

private lemma edgesL {u} (h : inL r (realSet u)) : inL r (edges u) := by
  apply unionL
  · apply unionL (pairsL rowPR (Primrec.const _))
    have e : (fun p : ℕ × Wd => listed u p.1 p.2) =
        (fun p => vn (Nat.pair p.1 (encode p.2)) ∈ realSet u) := by
      ext p
      simp [listed,realSet,vnInj.eq_iff]
    rw [e]
    exact guarded h (wordPR.comp Primrec.snd) (rowPR.comp Primrec.fst)
      (Primrec₂.natPair.comp Primrec.fst (Primrec.encode.comp Primrec.snd))
  · exact imagePred (leafPR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (wordPR.comp Primrec.fst)
      (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
        (Primrec.option_some.comp (Primrec.snd.comp Primrec.snd)))

private def negs (I : Ideal) : V :=
  match I with
  | .null => omegaV
  | .meager => ZFSet.sep (fun y => y ≠ vn 0) omegaV

private lemma negsL (I : Ideal) : inL r (negs I) := by
  cases I with
  | null => exact Reflection.omega r
  | meager =>
    refine definable (fun _ h => Reflection.transitive (Reflection.omega r)
      ((ZFSet.mem_sep (p := fun y => y ≠ vn 0)).mp h).1) (.conj (.mem 0 1) (.neg (.eq 0 2))) [omegaV,vn 0]
      (by simp [Reflection.omega,Hull.Data.vnL]) ?_
    intro x _
    simp [negs,setTruth,ne_eq,eq_comm]

def code (I : Ideal) (u : RealCode) : Code V :=
  ⟨omegaV,edges u,vn 0,negs I,
    pairs (fun p : ℕ × Bool => leaf p.1 p.2) Prod.fst (fun _ => True),
    pairs (fun p : ℕ × Bool => leaf p.1 p.2) (fun p => bit p.2) (fun _ => True)⟩

private lemma pairsEq {α : Type} {f g : α → ℕ} {P : α → Prop} {x y : V} :
    ZFSet.pair x y ∈ pairs f g P ↔ ∃ a, P a ∧ x = vn (f a) ∧ y = vn (g a) := by
  rw [pairs,imageIff]
  exact exists_congr fun a => and_congr Iff.rfl
    ⟨fun e => ZFSet.pair_injective e,fun ⟨e,t⟩ => congrArg₂ ZFSet.pair e t⟩


variable {I : Ideal} {u : RealCode}
private lemma edgesEq {x y : V} :
    ZFSet.pair x y ∈ edges u ↔
      (∃ n, x = vn (row n) ∧ y = vn 0) ∨
      (∃ n s, listed u n s ∧ x = vn (word s) ∧ y = vn (row n)) ∨
      (∃ s i b, s[i]? = some b ∧ x = vn (leaf i b) ∧ y = vn (word s)) := by
  simp only [edges,ZFSet.mem_union,pairsEq,Prod.exists,true_and,or_assoc]

private lemma leafPos (i b) : 0 ≠ leaf i b := by unfold leaf; omega
private lemma rowPos (n) : 0 ≠ row n := by unfold row; omega
private lemma wordPos (s) : 0 ≠ word s := by unfold word; omega
private lemma rowLeaf (n i b) : row n ≠ leaf i b := by
  cases b <;> simp [row,leaf,bit] <;> omega
private lemma wordLeaf (s i b) : word s ≠ leaf i b := by
  cases b <;> simp [word,leaf,bit] <;> omega
private lemma rowWord (n s) : row n ≠ word s := by unfold row word; omega
private lemma leafInj {i j a b} (e : leaf i a = leaf j b) : i = j ∧ a = b := by
  cases a <;> cases b <;> simp [leaf,bit] at * <;> omega
private lemma rowInj : Function.Injective row := by
  intro i j h
  unfold row at h
  omega
private lemma wordInj : Function.Injective word := by
  intro i j h
  apply encode_injective
  unfold word at h
  omega

open Classical in
private def depth (x : V) : ℕ :=
  if x = vn 0 then 3 else if ∃ n, x = vn (row n) then 2 else
    if ∃ s, x = vn (word s) then 1 else 0

private lemma decreases {x y : V} (h : ZFSet.pair x y ∈ edges u) : depth x < depth y := by
  rcases edgesEq.mp h with ⟨n,rfl,rfl⟩|⟨n,s,_,rfl,rfl⟩|⟨s,i,b,_,rfl,rfl⟩ <;>
    simp [depth,vnInj.eq_iff,rowInj.eq_iff,wordInj.eq_iff,
      Ne.symm (rowPos _),Ne.symm (wordPos _),Ne.symm (leafPos _ _),
      Ne.symm (rowWord _ _),Ne.symm (rowLeaf _ _ _),Ne.symm (wordLeaf _ _ _)]

private lemma vnOmega (n : ℕ) : vn n ∈ omegaV := ZFSet.mem_range.mpr ⟨n,rfl⟩

theorem validCode (I u) : Valid (· ∈ ·) omegaV (code I u) := by
  refine ⟨vnOmega _,fun _ h => h,?_⟩
  intro b _ hb
  let S : Set ℕ := {n | ∃ x ∈ b, depth x = n}
  have hs : S.Nonempty := by
    obtain ⟨x,hx⟩ := hb
    exact ⟨_,x,hx,rfl⟩
  obtain ⟨x,hx,e⟩ := wellFounded_lt.min_mem S hs
  refine ⟨x,hx,fun y hy h => ?_⟩
  have l := decreases (u := u) (Circuit.graph.mp h)
  exact wellFounded_lt.not_lt_min S (show depth y ∈ S from ⟨_,hy,rfl⟩) (l.trans_eq e)

set_option maxHeartbeats 600000 in
theorem constructible (I) (hu : inL r (realSet u)) : groundCircuit r (code I u) :=
  ⟨Reflection.omega _,edgesL hu,Hull.Data.vnL r 0,negsL I,
    pairsL (α := ℕ × Bool) (leafPR.comp Primrec.fst Primrec.snd) Primrec.fst,
    pairsL (α := ℕ × Bool) (leafPR.comp Primrec.fst Primrec.snd) (bitPR.comp Primrec.snd),validCode _ _⟩


private def node (I u) (n : ℕ) : Circuit.Node (code I u) := ⟨vn n,vnOmega n⟩
private def val (I u x n) := Circuit.value (validCode I u) x (node I u n)

private lemma bitInj : Function.Injective bit := by
  intro a b h
  cases a <;> cases b <;> simp [bit] at *

private lemma direct (I u x n) :
    Circuit.direct (node I u n) x ↔ ∃ i, n = leaf i (x i) := by
  unfold Circuit.direct node code
  simp only [pairsEq,Prod.exists,true_and,vnInj.eq_iff]
  constructor
  · rintro ⟨i,⟨j,b,e,rfl⟩,k,d,l,t⟩
    obtain ⟨rfl,rfl⟩ := leafInj (e.symm.trans l)
    have eq : x i = b := bitInj t
    exact ⟨i,eq.symm ▸ e⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,⟨i,x i,rfl,rfl⟩,i,x i,rfl,rfl⟩

private lemma kids (I u x n) :
    (∃ j, Circuit.child j (node I u n) ∧ Circuit.value (validCode I u) x j) ↔
    ((n = 0 ∧ ∃ k, val I u x (row k)) ∨
      (∃ k s, listed u k s ∧ n = row k ∧ val I u x (word s)) ∨
      (∃ s i b, s[i]? = some b ∧ n = word s ∧ val I u x (leaf i b))) := by
  constructor
  · rintro ⟨⟨z,hz⟩,e,t⟩
    change ZFSet.pair z (vn n) ∈ edges u at e
    rcases edgesEq.mp e with ⟨k,rfl,h⟩|⟨k,s,l,rfl,h⟩|⟨s,i,b,l,rfl,h⟩
    · exact .inl ⟨vnInj h,k,t⟩
    · exact .inr (.inl ⟨k,s,l,vnInj h,t⟩)
    · exact .inr (.inr ⟨s,i,b,l,vnInj h,t⟩)
  · rintro (⟨rfl,k,t⟩|⟨k,s,l,rfl,t⟩|⟨s,i,b,l,rfl,t⟩)
    · exact ⟨node I u (row k),(edgesEq (u := u)).mpr (.inl ⟨k,rfl,rfl⟩),t⟩
    · exact ⟨node I u (word s),(edgesEq (u := u)).mpr (.inr (.inl ⟨k,s,l,rfl,rfl⟩)),t⟩
    · exact ⟨node I u (leaf i b),(edgesEq (u := u)).mpr (.inr (.inr ⟨s,i,b,l,rfl,rfl⟩)),t⟩

private lemma nonroot (I u x n) (hn : 0 ≠ n) : val I u x n ↔
    ¬ ((∃ k s, listed u k s ∧ n = row k ∧ val I u x (word s)) ∨
      (∃ s i b, s[i]? = some b ∧ n = word s ∧ val I u x (leaf i b)) ∨
      ∃ i, n = leaf i (x i)) := by
  have neg : (node I u n).val ∈ (code I u).neg := by
    change vn n ∈ negs I
    cases I with
    | null => exact vnOmega n
    | meager => exact (ZFSet.mem_sep (p := fun z => z ≠ vn 0)).mpr ⟨vnOmega n,fun e => hn (vnInj e).symm⟩
  unfold val
  rw [Circuit.valueEq,kids,direct]
  simp only [val,hn.symm,neg,false_and,false_or,not_true_eq_false,iff_false,or_assoc]

private lemma atLeaf (I u x i b) : val I u x (leaf i b) ↔ x i ≠ b := by
  rw [nonroot _ _ _ _ (leafPos _ _)]
  have noRow (k) := (rowLeaf k i b).symm
  have noWord (s) := (wordLeaf s i b).symm
  simp only [noRow,noWord,false_and,and_false,exists_false,false_or]
  constructor
  · intro h e
    exact h ⟨i,by rw [e]⟩
  · rintro h ⟨j,e⟩
    obtain ⟨rfl,rfl⟩ := leafInj e
    exact h rfl

private lemma atWord (I u x s) : val I u x (word s) ↔ x ∈ cylinder s := by
  rw [nonroot _ _ _ _ (wordPos _),coord]
  have noRow (k) := (rowWord k s).symm
  simp only [noRow,wordLeaf,wordInj.eq_iff,atLeaf,false_and,and_false,exists_false,
    false_or,or_false]
  constructor
  · intro h i b e
    by_contra hn
    exact h ⟨s,i,b,e,rfl,hn⟩
  · rintro h ⟨t,i,b,e,rfl,hn⟩
    exact hn (h i b e)

private lemma atRow (I u x k) : val I u x (row k) ↔ x ∉ opened u k := by
  rw [nonroot _ _ _ _ (rowPos _)]
  simp only [rowLeaf,rowWord,rowInj.eq_iff,atWord,false_and,and_false,exists_false,
    false_or,or_false,opened,Set.mem_ofPred_eq]
  exact not_congr ⟨fun ⟨_,s,l,e,h⟩ => ⟨s,e.symm ▸ l,h⟩,fun ⟨s,l,h⟩ => ⟨_,s,l,rfl,h⟩⟩


theorem realizes (I u) : interpretation (code I u) = covered I u := by
  ext x
  rw [Circuit.memInterpretation (validCode I u)]
  change val I u x 0 ↔ _
  unfold val
  rw [Circuit.valueEq,kids,direct]
  simp only [rowPos,wordPos,leafPos,false_and,and_false,exists_false,or_false,
    true_and,atRow]
  change ((∃ n, x ∉ opened u n) ↔ vn 0 ∉ negs I) ↔ _
  cases I with
  | null => simp [negs,vnOmega,covered]
  | meager => simp [negs,covered]

theorem subsetSource (I r) : nongeneric I r ⊆ sourceUnion I r := by
  intro x hx
  obtain ⟨u,hu,ht,hx⟩ := (elementaryIff I r x).mp hx
  exact ⟨code I u,constructible I hu,by rw [realizes]; exact elemSmall ht,
    by rw [realizes]; exact hx⟩

end TableCircuit

namespace Definability
open ArithmeticL Encodable Reflection
variable {X : Type 1} {v : ctx X} {m n : X → ℕ}

def K (r : RealCode) (v : ctx X) (n : X → ℕ) :=
  ∀ ⦃Y : Type 1⦄ ⦃w : ctx Y⦄ (π : Y → X), (∀ f, N v f → N w (fun y => f (π y))) →
    W w → ∀ t, N w t → D r w (fun y => n (π y) = t y)

lemma fromVar (hn : N v n) : K r v n := by
  intro _ _ π e _ _ ht
  exact same (e _ hn) ht

lemma K.up {Y : Type} (h : K r v n) (f : Y → V) : K r (push v f) (fun y => n y.1) := by
  intro _ _ π e hw t ht
  exact h (fun y => (π y).1) (fun _ k => e _ (k.up f)) hw t ht

lemma K.over (h : K r v n) : K r (push v (fun z : L r => z.val)) (fun y => n y.1) := by
  intro _ _ π e hw t ht
  exact h (fun y => (π y).1) (fun _ k => e _ (k.up _)) hw t ht

lemma K.use (h : K r v n) (hw : W v) {t} (ht : N v t) :
    D r v (fun x => n x = t x) := h id (fun _ k => k) hw t ht

lemma K.comp (h : K r v n) {f : ℕ → ℕ} (hf : Primrec f) :
    K r v (fun x => f (n x)) := by
  intro Y w π e hw t ht
  have d : D r w (fun y => ∃ i, n (π y) = i ∧ f i = t y) := by
    apply exN hw
    exact (h (fun z => π z.1) (fun a k => (e a k).up vn) (hw.up vn) _ num).and
      (primitive r (Primrec.nat_iff.mp hf) (hw.up vn) num (ht.up vn))
  exact d.congr (by simp)

lemma K.pair (h : K r v m) (k : K r v n) :
    K r v (fun x => Nat.pair (m x) (n x)) := by
  intro Y w π e hw t ht
  have d : D r w (fun y => ∃ i j, m (π y) = i ∧ n (π y) = j ∧ Nat.pair i j = t y) := by
    apply exN hw
    apply exN (hw.up vn)
    have w2 := (hw.up vn).up vn
    exact (h (fun z => π z.1.1) (fun a l => ((e a l).up vn).up vn) w2 _ (num.up vn)).and
      ((k (fun z => π z.1.1) (fun a l => ((e a l).up vn).up vn) w2 _ num).and
      (pairing r w2 (num.up vn) num ((ht.up vn).up vn)))
  exact d.congr (by simp)

lemma K.compare (h : K r v m) (k : K r v n) (hw : W v) (R : ℕ → ℕ → Prop)
    (d : ∀ {Y : Type 1} {w : ctx Y} {a b}, N w a → N w b → D r w (fun x => R (a x) (b x))) :
    D r v (fun x => R (m x) (n x)) := by
  have hd : D r v (fun x => ∃ i j, m x = i ∧ n x = j ∧ R i j) := by
    apply exN hw
    apply exN (hw.up vn)
    have w2 := (hw.up vn).up vn
    exact (((h.up vn).up vn).use w2 (num.up vn)).and
      ((((k.up vn).up vn).use w2 num).and (d (num.up vn) num))
  exact hd.congr (by simp)

def readV (z : V) : RealCode := fun n => vn n ∈ z

lemma K.read (h : K r v n) (hw : W v) {a} (ha : Var v a) :
    D r v (fun x => readV (a x) (n x)) := by
  have d : D r v (fun x => ∃ i, n x = i ∧ vn i ∈ a x) := by
    apply exN hw
    exact ((h.up vn).use (hw.up vn) num).and (memD (head vn) (ha.up vn))
  exact d.congr (by simp [readV])

lemma K.term {α β : Type} [Encodable α] [Encodable β] {g : X → α}
    (h : K r v (fun x => encode (g x))) {f : α → β} (hf : Term f) :
    K r v (fun x => encode (f (g x))) := by
  obtain ⟨u,hu,e⟩ := hf
  have eq : (fun x => encode (f (g x))) = fun x => u (encode (g x)) := funext fun _ => (e _).symm
  rw [eq]
  exact h.comp hu

private lemma enumerate {Y : Type} [Encodable Y] [Nonempty Y] (e : Enumerated Y) :
    ∃ f : ℕ → Y, Function.Surjective f ∧ Primrec (fun n => encode (f n)) := by
  obtain ⟨B,inst,f,hf,hp⟩ := e
  obtain ⟨b,_⟩ := hf (Classical.arbitrary Y)
  letI : Inhabited B := ⟨b⟩
  exact ⟨fun n => f (decodeAll B n),hf.comp onto,hp.comp decodePR⟩

theorem arD {α : Type} [Encodable α] {P : RealCode → RealCode → α → Prop} (h : Ar P)
    {a b : X → V} {g : X → α} (hw : W v) (ha : Var v a) (hb : Var v b)
    (hg : K r v (fun x => encode (g x))) :
    D r v (fun x => P (readV (a x)) (readV (b x)) (g x)) := by
  induction h generalizing X with
  | eq hf hk =>
    exact ((hg.term hf).compare (hg.term hk) hw Eq (fun x y => same x y)).congr
      fun _ => encode_injective.eq_iff
  | lt hf hk => exact (hg.term hf).compare (hg.term hk) hw (· < ·) (fun x y => less x y)
  | left hf => exact (hg.term hf).read hw ha
  | right hf => exact (hg.term hf).read hw hb
  | and _ _ i j => exact (i hw ha hb hg).and (j hw ha hb hg)
  | or _ _ i j => exact (i hw ha hb hg).or (j hw ha hb hg)
  | imp _ _ i j => exact (i hw ha hb hg).imp (j hw ha hb hg)
  | iff _ _ i j => exact (i hw ha hb hg).iff (j hw ha hb hg)
  | neg _ i => exact (i hw ha hb hg).neg
  | @ex α Y _ _ p e _ ih =>
    cases isEmpty_or_nonempty Y with
    | inl h => exact (same (r := r) hw.2 hw.2).neg.congr (by simp)
    | inr h =>
      obtain ⟨f,hf,hp⟩ := enumerate e
      have d := ih (g := fun x : X × ℕ => (g x.1,f x.2)) (hw.up vn) (ha.up vn) (hb.up vn)
        ((hg.up vn).pair ((fromVar num).comp hp))
      exact (exN (P := fun x n => p (readV (a x)) (readV (b x)) (g x) (f n)) hw d).congr
        fun _ => hf.exists.symm
  | @all α Y _ _ p e _ ih =>
    cases isEmpty_or_nonempty Y with
    | inl h => exact (same (r := r) hw.2 hw.2).congr (by simp)
    | inr h =>
      obtain ⟨f,hf,hp⟩ := enumerate e
      have d := ih (g := fun x : X × ℕ => (g x.1,f x.2)) (hw.up vn) (ha.up vn) (hb.up vn)
        ((hg.up vn).pair ((fromVar num).comp hp))
      exact (allN (P := fun x n => p (readV (a x)) (readV (b x)) (g x) (f n)) hw d).congr
        fun _ => hf.forall.symm


lemma readReal (u : RealCode) : readV (realSet u) = u := by
  ext n
  simp [readV,realSet,vnInj.eq_iff]

def base (u w : V) (x : L r) := [x.val,omegaV,vn 0,u,w]
lemma closeReal {u w : V} (hu : inL r u) (hw : inL r w) {P : RealCode}
    (h : D r (push (base (r := r) u w) vn) (fun x => P x.2)) :
    inL r (realSet P) := by
  let v := base (r := r) u w
  have ww : W v := ⟨⟨1,fun _ => rfl⟩,⟨2,fun _ => rfl⟩⟩
  have y : Var v (fun x => x.val) := ⟨0,fun _ => rfl⟩
  have d : D r v (fun x => ∃ n, P n ∧ vn n = x.val) :=
    exN ww (h.and (eqD (head vn) (y.up vn)))
  obtain ⟨p,hp⟩ := d
  refine definable ?_ p [omegaV,vn 0,u,w] (by simp [Reflection.omega,Hull.Data.vnL,hu,hw]) ?_
  · intro x hx
    obtain ⟨n,rfl⟩ := ZFSet.mem_range.mp hx
    exact Hull.Data.vnL _ _
  · intro x hx
    rw [realSet,ZFSet.mem_range]
    exact Iff.trans ⟨fun ⟨i,e⟩ => ⟨i.val,i.property,e⟩,fun ⟨i,hi,e⟩ => ⟨⟨i,hi⟩,e⟩⟩
      (hp ⟨x,hx⟩)

lemma arClosed {P : RealCode → RealCode → ℕ → Prop} (h : Ar P)
    {u w : RealCode} (hu : inL r (realSet u)) (hw : inL r (realSet w)) :
    inL r (realSet (P u w)) := by
  apply closeReal hu hw
  let v := base (r := r) (realSet u) (realSet w)
  have ww : W v := ⟨⟨1,fun _ => rfl⟩,⟨2,fun _ => rfl⟩⟩
  have a : Var v (fun _ => realSet u) := ⟨3,fun _ => rfl⟩
  have b : Var v (fun _ => realSet w) := ⟨4,fun _ => rfl⟩
  simpa only [readReal] using arD h (g := fun x => x.2) (ww.up vn) (a.up vn) (b.up vn)
    (fromVar num)


namespace Recursion
open Classical

abbrev Rule := RealCode → RealCode → ℕ → Prop
abbrev Links := RealCode → ℕ → Prop

def rel (R : Links) (u : RealCode) (j i : ℕ) := R u (Nat.pair j i)
def active (w : RealCode) (i : ℕ) := w (Nat.pair i 0)
def sameRow (w z : RealCode) (i : ℕ) := ∀ t, w (Nat.pair i t) ↔ z (Nat.pair i t)

def LocalRule (R : Links) (F : Rule) (u : RealCode) :=
  ∀ w z i, (∀ j, rel R u j i → sameRow w z j) →
    ∀ t, F u w (Nat.pair i t) ↔ F u z (Nat.pair i t)

def Good (R : Links) (F : Rule) (u w : RealCode) :=
  (∀ k, w k → active w k.unpair.1) ∧
  (∀ k, R u k → active w k.unpair.2 → active w k.unpair.1) ∧
  (∀ k, active w k.unpair.1 → (w k ↔ F u w k))

def maximal (r : RealCode) (R : Links) (F : Rule) (u : RealCode) : RealCode :=
  fun k => ∃ z : L r, Good R F u (readV z.val) ∧ readV z.val k

variable {R : Links} {F : Rule} {u w z : RealCode}

private lemma activeD (hw : W v) {a} (ha : Var v a) (hn : K r v n) :
    D r v (fun x => active (readV (a x)) (n x)) :=
  (hn.pair (fromVar hw.2)).read hw ha

private lemma goodD (hR : Ar (fun u _ k => R u k)) (hF : Ar F)
    (hw : W v) {a b} (ha : Var v a) (hb : Var v b) :
    D r v (fun x => Good R F (readV (a x)) (readV (b x))) := by
  have ww := hw.up vn
  have a1 := ha.up vn
  have b1 := hb.up vn
  have h1 := activeD (r := r) ww b1 ((fromVar num).comp (Primrec.fst.comp Primrec.unpair))
  have h2 := activeD (r := r) ww b1 ((fromVar num).comp (Primrec.snd.comp Primrec.unpair))
  have h := memD (r := r) (head vn) b1
  unfold Good
  apply D.and
  · apply allN hw
    exact h.imp h1
  apply D.and
  · apply allN hw
    exact (arD hR (g := fun x => x.2) ww a1 b1 (fromVar num)).imp (h2.imp h1)
  · apply allN hw
    exact h1.imp (h.iff (arD hF (g := fun x => x.2) ww a1 b1 (fromVar num)))

theorem maximalL (hR : Ar (fun u _ k => R u k)) (hF : Ar F)
    (hu : inL r (realSet u)) : inL r (realSet (maximal r R F u)) := by
  apply closeReal hu hu
  let v := base (r := r) (realSet u) (realSet u)
  have ww : W v := ⟨⟨1,fun _ => rfl⟩,⟨2,fun _ => rfl⟩⟩
  have a : Var v (fun _ => realSet u) := ⟨3,fun _ => rfl⟩
  let s := fun x : L r => x.val
  unfold maximal
  apply exL
  have d := goodD (r := r) (R := R) hR hF ((ww.up vn).up s) ((a.up vn).up s) (head s)
  simp only [readReal] at d
  exact d.and (memD ((head vn).up s) (head s))

private lemma extendL (hF : Ar F) (hu : inL r (realSet u)) (hw : inL r (realSet w))
    (i : ℕ) : inL r (realSet (fun k => w k ∨ k.unpair.1 = i ∧ F u w k)) := by
  apply arClosed (P := fun a b k => b k ∨ k.unpair.1 = i ∧ F a b k) _ hu hw
  refine Ar.or (Ar.right tId) (Ar.and (Ar.eq ?_ (tFixed i)) hF)
  exact tPR (fun n : ℕ => n.unpair.1) (Primrec.fst.comp Primrec.unpair) tId

lemma Good.down (h : Good R F u w) {j i} (l : rel R u j i) (a : active w i) : active w j := by
  simpa using h.2.1 (Nat.pair j i) l (by simpa using a)

lemma Good.row (h : Good R F u w) {i} (a : active w i) (t) :
    w (Nat.pair i t) ↔ F u w (Nat.pair i t) :=
  h.2.2 _ (by simpa using a)

lemma Good.agree (hw : Good R F u w) (hz : Good R F u z)
    (wf : WellFounded (rel R u)) (loc : LocalRule R F u)
    (i) (a : active w i) (b : active z i) : sameRow w z i := by
  induction i using wf.induction with
  | h i ih =>
    intro t
    exact (hw.row a t).trans ((loc w z i
      (fun j l => ih j l (hw.down l a) (hz.down l b)) t).trans (hz.row b t).symm)


private lemma joinRow {x : L r} (hw : Good R F u (readV x.val))
    (wf : WellFounded (rel R u)) (loc : LocalRule R F u)
    {i} (a : active (readV x.val) i) : sameRow (readV x.val) (maximal r R F u) i := by
  intro t
  constructor
  · exact fun h => ⟨x,hw,h⟩
  · rintro ⟨z,hz,h⟩
    have b := hz.1 _ h
    rw [Nat.unpair_pair] at b
    exact (hw.agree hz wf loc i a b t).mpr h

private lemma maximalGood (r : RealCode) (wf : WellFounded (rel R u)) (loc : LocalRule R F u) :
    Good R F u (maximal r R F u) := by
  refine ⟨?_,?_,?_⟩
  · rintro k ⟨z,hz,h⟩
    exact ⟨z,hz,hz.1 k h⟩
  · rintro k l ⟨z,hz,h⟩
    exact ⟨z,hz,hz.2.1 k l h⟩
  · intro k
    obtain ⟨i,t,rfl⟩ : ∃ i t, Nat.pair i t = k := ⟨_,_,Nat.pair_unpair k⟩
    rw [Nat.unpair_pair]
    rintro ⟨z,hz,h⟩
    have a : active (readV z.val) i := h
    exact (joinRow (x := z) hz wf loc a t).symm.trans ((hz.row a t).trans
      (loc _ _ i (fun j l => joinRow (x := z) hz wf loc (hz.down l a)) t))

private lemma extendedGood (hw : Good R F u w) (loc : LocalRule R F u)
    (i : ℕ) (inactive : ¬active w i) (hi : ∀ j, rel R u j i → active w j)
    (flag : F u w (Nat.pair i 0)) :
    Good R F u (fun k => w k ∨ k.unpair.1 = i ∧ F u w k) := by
  let z : RealCode := fun k => w k ∨ k.unpair.1 = i ∧ F u w k
  have act (j) : active z j ↔ active w j ∨ j = i := by
    simp only [active,z,Nat.unpair_pair]
    constructor
    · exact fun h => h.imp_right And.left
    · rintro (a|rfl)
      · exact .inl a
      · exact .inr ⟨rfl,flag⟩
  have step {j k} (hj : active z j) (l : rel R u k j) : active w k := by
    rcases (act j).mp hj with a|rfl
    · exact hw.down l a
    · exact hi k l
  have stable (j) (a : active w j) : sameRow w z j := by
    have ne : j ≠ i := fun e => inactive (e ▸ a)
    intro t
    simp [z,ne]
  change Good R F u z
  refine ⟨?_,?_,?_⟩
  · rintro k (h|h)
    · exact (act _).mpr (.inl (hw.1 k h))
    · exact (act _).mpr (.inr h.1)
  · intro k h a
    exact (act _).mpr (.inl (step a (by unfold rel; rwa [Nat.pair_unpair])))
  · intro k
    obtain ⟨j,t,rfl⟩ : ∃ j t, Nat.pair j t = k := ⟨_,_,Nat.pair_unpair k⟩
    rw [Nat.unpair_pair]
    intro a
    refine Iff.trans ?_ (loc w z j (fun k l => stable k (step a l)) t)
    rcases (act j).mp a with h|rfl
    · exact (stable j h t).symm.trans (hw.row h t)
    · have h : ¬w (Nat.pair j t) := fun e => inactive (by simpa using hw.1 _ e)
      simp [z,h]

theorem solve (hR : Ar (fun u _ k => R u k)) (hF : Ar F)
    (hu : inL r (realSet u)) (wf : WellFounded (rel R u)) (loc : LocalRule R F u)
    (flags : ∀ w i, F u w (Nat.pair i 0)) :
    ∃ w, inL r (realSet w) ∧ ∀ k, w k ↔ F u w k := by
  let M := maximal r R F u
  have hM : inL r (realSet M) := maximalL (R := R) hR hF hu
  have good : Good R F u M := maximalGood r wf loc
  have total (i) : active M i := by
    induction i using wf.induction with
    | h i ih =>
      by_contra hn
      let z : RealCode := fun k => M k ∨ k.unpair.1 = i ∧ F u M k
      have hz : inL r (realSet z) := extendL hF hu hM i
      have gz : Good R F u z := extendedGood good loc i hn ih (flags M i)
      apply hn
      refine ⟨⟨_,hz⟩,?_,?_⟩
      · simpa only [readReal] using gz
      · have h : z (Nat.pair i 0) := .inr ⟨by simp,flags M i⟩
        simpa only [readReal] using h
  exact ⟨M,hM,fun k => good.2.2 k (total _)⟩

end Recursion
end Definability

namespace GroundRec
open ArithmeticL Definability Definability.Recursion Encodable
variable {C : Code V}

private lemma readL {z : V} (hz : inL r z) : inL r (realSet (readV z)) := by
  apply closeReal hz hz
  exact memD (head vn) ⟨4,fun _ => rfl⟩

def relationBits (z : V) : RealCode := fun k =>
  ZFSet.pair (vn k.unpair.1) (vn k.unpair.2) ∈ z

private lemma relationL {z : V} (hz : inL r z) : inL r (realSet (relationBits z)) := by
  apply closeReal hz hz
  let v := push (base (r := r) z z) vn
  have w : W v := ⟨⟨2,fun _ => rfl⟩,⟨3,fun _ => rfl⟩⟩
  have h : Var v (fun _ => z) := ⟨4,fun _ => rfl⟩
  have d : D r v (fun x => ∃ i j, Nat.pair i j = x.2 ∧ atNum z i j) := by
    apply exN w
    apply exN (w.up vn)
    exact (pairing r ((w.up vn).up vn) (num.up vn) num ((num.up vn).up vn)).and
      (graphD ((h.up vn).up vn) (num.up vn) num)
  apply d.congr
  intro x
  constructor
  · rintro ⟨i,j,e,l⟩
    simp only [relationBits,← e,Nat.unpair_pair]
    exact l
  · exact fun l => ⟨_,_,Nat.pair_unpair _,l⟩

private lemma leftT {X : Type} [Encodable X] {f : X → ℕ} (h : Term f) :
    Term (fun x => (f x).unpair.1) :=
  tPR (fun n : ℕ => n.unpair.1) (Primrec.fst.comp Primrec.unpair) h

private lemma rightT {X : Type} [Encodable X] {f : X → ℕ} (h : Term f) :
    Term (fun x => (f x).unpair.2) :=
  tPR (fun n : ℕ => n.unpair.2) (Primrec.snd.comp Primrec.unpair) h

private lemma succT {X : Type} [Encodable X] {f : X → ℕ} (h : Term f) :
    Term (fun x => (f x).succ) := tPR Nat.succ Primrec.succ h

private lemma predT {X : Type} [Encodable X] {f : X → ℕ} (h : Term f) :
    Term (fun x => (f x).pred) :=
  tPR Nat.pred (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)) h

private lemma unpairT {X : Type} [Encodable X] {f : X → ℕ} (h : Term f) :
    Term (fun x => (f x).unpair) := tPR Nat.unpair Primrec.unpair h

local macro "arithRow" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumPR ℕ | exact enumPR Bool | exact enumPR (List Bool) | exact enumPR (List (List Bool))
      | exact tId | apply tFst | apply tSnd | apply getT | apply someT | apply lenT
      | apply appT | apply mulT | apply powT | apply tEncode | apply tFixed | apply tNumPair
      | apply unpairT | apply leftT | apply rightT | apply succT | apply predT)

def tag (i : ℕ) (a : RealCode) : RealCode := fun k => k.unpair.1 = i ∧ a k.unpair.2

private lemma tagL (i : ℕ) {a : RealCode} (ha : inL r (realSet a)) :
    inL r (realSet (tag i a)) := by
  apply arClosed (P := fun u _ => tag i u) _ ha ha
  unfold tag
  arithRow

private lemma orL {a b : RealCode} (ha : inL r (realSet a)) (hb : inL r (realSet b)) :
    inL r (realSet (fun k => a k ∨ b k)) :=
  arClosed (P := fun u w k => u k ∨ w k) (Ar.or (Ar.left tId) (Ar.right tId)) ha hb

def packed (C : Code V) : RealCode := fun k =>
  tag 0 (readV C.nodes) k ∨ tag 1 (readV C.neg) k ∨ tag 2 (relationBits C.edges) k ∨
    tag 3 (relationBits C.indices) k ∨ tag 4 (relationBits C.digits) k

theorem packedL (h : groundCircuit r C) : inL r (realSet (packed C)) :=
  orL (tagL 0 (readL h.1)) (orL (tagL 1 (readL h.2.2.2.1))
    (orL (tagL 2 (relationL h.2.1)) (orL (tagL 3 (relationL h.2.2.2.2.1))
      (tagL 4 (relationL h.2.2.2.2.2.1)))))

def edge : Links := fun u k =>
  u (Nat.pair 0 k.unpair.1) ∧ u (Nat.pair 0 k.unpair.2) ∧ u (Nat.pair 2 k)

theorem arEdge : Ar (fun u _ k => edge u k) := by
  unfold edge
  arithRow

theorem edgeEq (C : Code V) (j i : ℕ) :
    rel edge (packed C) j i ↔ vn j ∈ C.nodes ∧ vn i ∈ C.nodes ∧
      ZFSet.pair (vn j) (vn i) ∈ C.edges := by
  simp [rel,edge,packed,tag,readV,relationBits]

theorem wf (h : Valid (· ∈ ·) omegaV C) : WellFounded (rel edge (packed C)) := by
  have aux (i : Circuit.Node C) : ∀ n, i.val = vn n → Acc (rel edge (packed C)) n := by
    induction i using (Circuit.founded h).induction with
    | h i ih =>
      intro n e
      constructor
      intro j l
      obtain ⟨hj,_,he⟩ := (edgeEq _ _ _).mp l
      exact ih ⟨_,hj⟩ (show ZFSet.pair (vn j) i.val ∈ C.edges by rw [e]; exact he) j rfl
  constructor
  intro n
  constructor
  intro j l
  exact aux ⟨_,((edgeEq _ _ _).mp l).1⟩ j rfl


def disagree (u : RealCode) (i : ℕ) := u (Nat.pair 1 i)

def atom (u : RealCode) (i : ℕ) (s : Wd) :=
  ∃ k, u (Nat.pair 3 (Nat.pair i k)) ∧
    ((s[k]? = some false ∧ u (Nat.pair 4 (Nat.pair i 0))) ∨
      (s[k]? = some true ∧ u (Nat.pair 4 (Nat.pair i 1))))

def raw (u w : RealCode) (i : ℕ) (s : Wd) :=
  atom u i s ∨ ∃ j, rel edge u j i ∧ w (Nat.pair j (encode s).succ)

def exterior (p : Wd → Prop) (s : Wd) :=
  ∀ t, p t → ¬(cylinder s ∩ cylinder t).Nonempty

def approx (u w : RealCode) (i : ℕ) (s : Wd) :=
  (¬disagree u i ∧ raw u w i s) ∨ (disagree u i ∧ exterior (raw u w i) s)

def categoryStep : Rule := fun u w k =>
  k.unpair.2 = 0 ∨ ∃ s : Wd, k.unpair.2 = (encode s).succ ∧ approx u w k.unpair.1 s

def avoid : Rule := fun u w k =>
  ∃ s : Wd, k.unpair.2 = encode s ∧
    (raw u w k.unpair.1 s ∨ exterior (raw u w k.unpair.1) s)

set_option maxHeartbeats 1000000 in
lemma arCategory : Ar categoryStep := by
  unfold categoryStep
  simp only [categoryStep,approx,disagree,exterior,compatible,raw,atom,rel,edge]
  arithRow
  all_goals first | exact tFixed true | exact tFixed false

set_option maxHeartbeats 1000000 in
lemma arAvoid : Ar avoid := by
  unfold avoid
  simp only [avoid,exterior,compatible,raw,atom,rel,edge]
  arithRow
  all_goals first | exact tFixed true | exact tFixed false

lemma localCategory (u) : LocalRule edge categoryStep u := by
  intro w z i e t
  have eq : raw u w i = raw u z i := by
    ext s
    exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun h => e j h _)
  simp only [categoryStep,Nat.unpair_pair,approx,eq]

lemma listedAvoid (u w i s) :
    listed (avoid u w) i s ↔ raw u w i s ∨ exterior (raw u w i) s := by
  simp [listed,avoid,encode_injective.eq_iff]

lemma testAvoid (u w) : test .meager (avoid u w) := by
  intro i s
  by_cases h : exterior (raw u w i) s
  · exact ⟨s,(listedAvoid _ _ _ _).mpr (.inr h),by simpa using inCyl s⟩
  · unfold exterior at h
    push Not at h
    obtain ⟨t,ht,e⟩ := h
    exact ⟨t,(listedAvoid _ _ _ _).mpr (.inl ht),e⟩

def opens (p : Wd → Prop) : Set Cantor := {x | ∃ s, p s ∧ x ∈ cylinder s}

lemma opensOpen (p) : IsOpen (opens p) :=
  isOpen_iff_forall_mem_open.mpr fun _ ⟨s,h,t⟩ =>
    ⟨_,fun _ ht => ⟨s,h,ht⟩,openCyl s,t⟩

lemma outside {u w x} (hx : x ∉ covered .meager (avoid u w)) (i) :
    x ∈ opens (exterior (raw u w i)) ↔ x ∉ opens (raw u w i) := by
  constructor
  · rintro ⟨s,hs,h⟩ ⟨t,ht,k⟩
    exact hs t ht ⟨x,h,k⟩
  · intro h
    have a : x ∈ opened (avoid u w) i := by
      by_contra hn
      exact hx (Set.mem_iUnion.mpr ⟨i,hn⟩)
    obtain ⟨s,hs,t⟩ := a
    exact ⟨s,((listedAvoid _ _ _ _).mp hs).resolve_left (fun l => h ⟨s,l,t⟩),t⟩


private lemma atomEq (C : Code V) (i : ℕ) (hi : vn i ∈ C.nodes) (x : Cantor) :
    x ∈ opens (atom (packed C) i) ↔ Circuit.direct (C := C) ⟨_,hi⟩ x := by
  simp only [opens,Set.mem_ofPred_eq,atom,packed,tag,relationBits,Nat.unpair_pair]
  simp only [show (3:ℕ) ≠ 0 by decide,show (3:ℕ) ≠ 1 by decide,show (3:ℕ) ≠ 2 by decide,
    show (3:ℕ) ≠ 4 by decide,show (4:ℕ) ≠ 0 by decide,show (4:ℕ) ≠ 1 by decide,
    show (4:ℕ) ≠ 2 by decide,show (4:ℕ) ≠ 3 by decide,eq_self,false_and,true_and,
    false_or,or_false]
  constructor
  · rintro ⟨s,⟨k,hk,(⟨e,t⟩|⟨e,t⟩)⟩,h⟩ <;>
      refine ⟨k,hk,?_⟩ <;> rw [(coord _ _).mp h k _ e] <;> exact t
  · rintro ⟨k,hk,t⟩
    have m : (initial x (k+1))[k]? = some (x k) := by simp only [initial,List.getElem?_ofFn]; simp
    refine ⟨initial x (k+1),⟨k,hk,?_⟩,?_⟩
    · cases e : x k
      · exact .inl ⟨m.trans (congrArg some e),by simpa [e] using t⟩
      · exact .inr ⟨m.trans (congrArg some e),by simpa [e] using t⟩
    · rw [cylEq]; exact PiNat.self_mem_cylinder _ _

private lemma negEq (C : Code V) (i) : disagree (packed C) i ↔ vn i ∈ C.neg := by
  simp [disagree,packed,tag,readV]

private lemma rawEq {u w x i} :
    x ∈ opens (raw u w i) ↔ x ∈ opens (atom u i) ∨
      ∃ j, rel edge u j i ∧ x ∈ opens (fun s => w (Nat.pair j (encode s).succ)) := by
  constructor
  · rintro ⟨s,h,t⟩
    rcases h with a|⟨j,e,b⟩
    · exact .inl ⟨s,a,t⟩
    · exact .inr ⟨j,e,s,b,t⟩
  · rintro (⟨s,a,t⟩|⟨j,e,s,b,t⟩)
    · exact ⟨s,.inl a,t⟩
    · exact ⟨s,.inr ⟨j,e,b⟩,t⟩

private lemma approxEq {u w x} (hx : x ∉ covered .meager (avoid u w)) (i) :
    x ∈ opens (approx u w i) ↔ (x ∈ opens (raw u w i) ↔ ¬disagree u i) := by
  by_cases h : disagree u i
  · have e : approx u w i = exterior (raw u w i) := by ext; simp [approx,h]
    rw [e,outside hx]
    simp [h]
  · have e : approx u w i = raw u w i := by ext; simp [approx,h]
    rw [e]
    simp [h]

private lemma childEq (h : Valid (· ∈ ·) omegaV C) (x : Cantor) (i : ℕ)
    (hi : vn i ∈ C.nodes) (P : ℕ → Prop)
    (ih : ∀ j, rel edge (packed C) j i → ∀ hj : vn j ∈ C.nodes,
      P j ↔ Circuit.value h x ⟨_,hj⟩) :
    (∃ j, rel edge (packed C) j i ∧ P j) ↔
    ∃ y, Circuit.child y (⟨_,hi⟩ : Circuit.Node C) ∧ Circuit.value h x y := by
  constructor
  · rintro ⟨j,l,b⟩
    obtain ⟨hj,_,e⟩ := (edgeEq _ _ _).mp l
    exact ⟨⟨_,hj⟩,e,(ih j l hj).mp b⟩
  · rintro ⟨⟨z,hz⟩,e,t⟩
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp (h.2.1 z hz)
    have l := (edgeEq C j i).mpr ⟨hz,hi,e⟩
    exact ⟨j,l,(ih j l hz).mpr t⟩

private lemma comparison (h : Valid (· ∈ ·) omegaV C) {w}
    (hw : ∀ k, w k ↔ categoryStep (packed C) w k) {x}
    (hx : x ∉ covered .meager (avoid (packed C) w)) (i) (hi : vn i ∈ C.nodes) :
    x ∈ opens (approx (packed C) w i) ↔ Circuit.value h x ⟨_,hi⟩ := by
  have eq (j) : (fun s : Wd => w (Nat.pair j (encode s).succ)) = approx (packed C) w j := by
    ext s
    rw [hw]
    simp [categoryStep,encode_injective.eq_iff]
  induction i using (wf h).induction with
  | h i ih =>
    rw [approxEq hx,rawEq,atomEq C i hi,negEq,Circuit.valueEq h x]
    simp_rw [eq]
    exact iff_congr (or_comm.trans (or_congr (childEq h x i hi _ ih) Iff.rfl)) Iff.rfl

theorem meagerCover (h : groundCircuit r C) (hs : negligible .meager (interpretation C)) :
    ∃ u, inL r (realSet u) ∧ test .meager u ∧ interpretation C ⊆ covered .meager u := by
  have validC := h.2.2.2.2.2.2
  obtain ⟨w,hw,eq⟩ := solve (R := edge) arEdge arCategory (packedL h) (wf validC)
    (localCategory _) (fun _ _ => .inl (by simp))
  let u := avoid (packed C) w
  have ht : test .meager u := testAvoid _ _
  refine ⟨u,arClosed arAvoid (packedL h) hw,ht,?_⟩
  obtain ⟨i,hi⟩ := ZFSet.mem_range.mp (validC.2.1 _ validC.1)
  have hn : vn i ∈ C.nodes := hi.symm ▸ validC.1
  have same (x) (hx : x ∉ covered .meager u) :
      x ∈ opens (approx (packed C) w i) ↔ x ∈ interpretation C := by
    rw [comparison validC eq hx i hn,Circuit.memInterpretation validC]
    exact iff_of_eq (congrArg (Circuit.value validC x) (Subtype.ext hi))
  intro x hx
  by_contra he
  apply not_isMeagre_of_isOpen (opensOpen (approx (packed C) w i))
    ⟨x,(same x he).mpr hx⟩
  apply mono (I := .meager) (unionSmall hs (elemSmall ht))
  intro y hy
  exact or_iff_not_imp_right.mpr fun e => (same y e).mp hy

theorem meagerIdentification (r : RealCode) : nongeneric .meager r = sourceUnion .meager r := by
  apply Set.Subset.antisymm (TableCircuit.subsetSource _ _)
  rintro x ⟨C,h,hs,hx⟩
  obtain ⟨u,hu,t,sub⟩ := meagerCover h hs
  exact (elementaryIff _ _ _).mpr ⟨u,hu,t,sub hx⟩


private abbrev eps (n : ℕ) : ℝ≥0∞ := (1/2 : ℝ≥0∞)^n
private def precision (n k : ℕ) := n + 2 + k

private lemma errors (n : ℕ) : (∑' k : ℕ, eps (precision n k)) < eps n := by
  have h : (1:ℝ≥0∞) - 1/2 = 1/2 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_sub_of_le (by norm_num) (by simp)]
    norm_num
  simp only [precision,eps,pow_add,ENNReal.tsum_mul_left,ENNReal.tsum_geometric,h]
  rw [show ((1/2 : ℝ≥0∞)⁻¹) = 2 by simp]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_div,
    ENNReal.toReal_one,ENNReal.toReal_ofNat]
  nlinarith [show 0 < (1/2 : ℝ)^n by positivity]

private lemma truncation (n : ℕ) (U V : ℕ → Set Cantor)
    (hu : ∀ k, IsOpen (U k)) (hv : ∀ k, IsOpen (V k))
    (he : ∀ k, coin (U k ∩ V k) ≤ eps (precision n k)) :
    ∃ m : ℕ, coin ((⋃ k, U k) ∩ ⋂ k < m, V k) ≤ eps n := by
  let S (m : ℕ) := (⋃ k, U k) ∩ ⋂ k < m, V k
  have anti : Antitone S := by
    intro i j h x hx
    exact ⟨hx.1,Set.mem_iInter₂.mpr fun k hk => Set.mem_iInter₂.mp hx.2 k (hk.trans_le h)⟩
  have ms (m) : MeasurableSet (S m) := (isOpen_iUnion hu).measurableSet.inter
    (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hv k).measurableSet)
  haveI : IsProbabilityMeasure coin := by unfold coin; infer_instance
  have lim := tendsto_measure_iInter_atTop (μ := coin) (fun m => (ms m).nullMeasurableSet)
    anti ⟨0,measure_ne_top _ _⟩
  have lt : coin (⋂ m, S m) < eps n := by
    refine lt_of_le_of_lt (measure_mono (t := ⋃ k, U k ∩ V k) ?_)
      ((measure_iUnion_le _).trans_lt ((ENNReal.tsum_le_tsum he).trans_lt (errors n)))
    intro x hx
    obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hx 0).1
    exact Set.mem_iUnion.mpr ⟨k,hk,Set.mem_iInter₂.mp (Set.mem_iInter.mp hx (k+1)).2 k
      (Nat.lt_succ_self _)⟩
  obtain ⟨m,hm⟩ := (lim.eventually (gt_mem_nhds lt)).exists
  exact ⟨m,le_of_lt hm⟩

private def fits (n : ℕ) (P : Wd → Prop) :=
  ∀ k (L : List Wd), L.Nodup → (∀ t ∈ L, t.length = k ∧
    ∃ s, P s ∧ s <+: t) → L.length * 2^n ≤ 2^k

private lemma fitsIff (n : ℕ) (P : Wd → Prop) :
    fits n P ↔ coin (opens P) ≤ eps n := by
  let u : RealCode := fun a => ∃ s : Wd, P s ∧ a = Nat.pair n (encode s)
  have l (i s) : listed u i s ↔ P s ∧ i = n := by
    simp [listed,u,Nat.pair_eq_pair,encode_injective.eq_iff]
  have o : opened u n = opens P := by ext; simp [opens,opened,l]
  constructor
  · intro hf
    rw [← o]
    apply openBound (u := u) _ n
    apply (fineIff u).mpr
    intro i k L hd ht
    by_cases e : i = n
    · subst i
      apply hf k L hd
      simpa only [l,eq_self,and_true] using ht
    · have emp : L = [] := by
        by_contra h
        obtain ⟨t,ht'⟩ := List.exists_mem_of_ne_nil L h
        obtain ⟨s,hs,_⟩ := (ht t ht').2
        exact e ((l _ _).mp hs).2
      simp [emp]
  · intro h k L hd ht
    apply (countMass n k L hd (fun s hs => (ht s hs).1)).mp
    refine le_trans (measure_mono ?_) h
    apply Set.iUnion₂_subset
    intro t ht'
    obtain ⟨s,hs,e⟩ := (ht t ht').2
    exact fun _ hx => ⟨s,hs,narrower e hx⟩


private def belowWord (P : Wd → Prop) (s : Wd) := ∃ t, P t ∧ t <+: s
private def front (V : ℕ → Wd → Prop) (m : ℕ) (s : Wd) :=
  ∀ k < m, belowWord (V k) s
private def joint (U V : ℕ → Wd → Prop) (m : ℕ) (s : Wd) :=
  (∃ k, belowWord (U k) s) ∧ front V m s
private def upper (U : ℕ → Wd → Prop) (s : Wd) := ∃ k, U k s
private def lowerOpen (n : ℕ) (U V : ℕ → Wd → Prop) (s : Wd) :=
  ∃ m, fits n (joint U V m) ∧ front V m s

private lemma initialMem (x : Cantor) (n : ℕ) : x ∈ cylinder (initial x n) := by
  rw [cylEq]
  exact PiNat.self_mem_cylinder _ _

private lemma boundFront (V : ℕ → Wd → Prop) (x : Cantor) (m : ℕ)
    (h : ∀ k < m, x ∈ opens (V k)) : ∃ l, ∀ n ≥ l, front V m (initial x n) := by
  induction m with
  | zero => exact ⟨0,fun _ _ k hk => (Nat.not_lt_zero k hk).elim⟩
  | succ m ih =>
    obtain ⟨l,hl⟩ := ih fun k hk => h k (by omega)
    obtain ⟨s,hs,t⟩ := h m (by omega)
    refine ⟨max l s.length,fun n hn k hk => ?_⟩
    rcases (Nat.le_of_lt_succ hk).lt_or_eq with lt|rfl
    · exact hl n (by omega) k lt
    · exact ⟨s,hs,(pref (by omega : s.length ≤ n)).mpr t⟩

private lemma frontMem {V : ℕ → Wd → Prop} {x : Cantor} {s : Wd} {m : ℕ}
    (h : front V m s) (hx : x ∈ cylinder s) :
    x ∈ ⋂ k < m, opens (V k) := by
  apply Set.mem_iInter₂.mpr
  intro k hk
  obtain ⟨t,ht,e⟩ := h k hk
  exact ⟨t,ht,narrower e hx⟩

private lemma upperEq (U : ℕ → Wd → Prop) : opens (upper U) = ⋃ k, opens (U k) := by
  ext x
  exact ⟨fun ⟨s,⟨k,h⟩,t⟩ => Set.mem_iUnion.mpr ⟨k,s,h,t⟩,fun h => by
    obtain ⟨k,s,h,t⟩ := Set.mem_iUnion.mp h
    exact ⟨s,⟨k,h⟩,t⟩⟩

private lemma jointEq (U V : ℕ → Wd → Prop) (m : ℕ) :
    opens (joint U V m) = (⋃ k, opens (U k)) ∩ ⋂ k < m, opens (V k) := by
  ext x
  constructor
  · rintro ⟨s,⟨⟨k,t,ht,e⟩,hv⟩,hx⟩
    exact ⟨Set.mem_iUnion.mpr ⟨k,t,ht,narrower e hx⟩,frontMem hv hx⟩
  · rintro ⟨h,g⟩
    obtain ⟨k,s,hs,t⟩ := Set.mem_iUnion.mp h
    obtain ⟨l,hl⟩ := boundFront V x m (Set.mem_iInter₂.mp g)
    exact ⟨_,⟨⟨k,s,hs,(pref (le_max_left s.length l)).mpr t⟩,hl _ (le_max_right _ _)⟩,
      initialMem _ _⟩

private lemma sandwich (n : ℕ) (U V : ℕ → Wd → Prop)
    (he : ∀ k, coin (opens (U k) ∩ opens (V k)) ≤ eps (precision n k)) :
    (⋂ k, opens (V k)) ⊆ opens (lowerOpen n U V) ∧
    coin (opens (upper U) ∩ opens (lowerOpen n U V)) ≤ eps n := by
  classical
  let S := {m | fits n (joint U V m)}
  have hs : S.Nonempty := by
    obtain ⟨m,hm⟩ := truncation n (fun k => opens (U k)) (fun k => opens (V k))
      (fun k => opensOpen _) (fun k => opensOpen _) he
    exact ⟨m,(fitsIff _ _).mpr (by rw [jointEq]; exact hm)⟩
  let m := wellFounded_lt.min S hs
  have hm : fits n (joint U V m) := wellFounded_lt.min_mem S hs
  constructor
  · intro x hx
    obtain ⟨l,hl⟩ := boundFront V x m (fun k _ => Set.mem_iInter.mp hx k)
    exact ⟨_,⟨m,hm,hl l le_rfl⟩,initialMem _ _⟩
  · apply le_trans (measure_mono _) ((fitsIff _ _).mp hm)
    rw [upperEq,jointEq]
    rintro x ⟨a,s,⟨j,hj,h⟩,hx⟩
    have le : m ≤ j := le_of_not_gt (wellFounded_lt.not_lt_min S hj)
    exact ⟨a,frontMem (m := m) (fun k hk => h k (hk.trans_le le)) hx⟩


private def address (n b : ℕ) (s : Wd) := (Nat.pair n (Nat.pair b (encode s))).succ

private def entry (w : RealCode) (i n b : ℕ) (s : Wd) :=
  w (Nat.pair i (address n b s))

private def selected (u : RealCode) (i k : ℕ) (s : Wd) :=
  u (Nat.pair 3 (Nat.pair i k)) ∧
    ((s[k]? = some false ∧ u (Nat.pair 4 (Nat.pair i 0))) ∨
     (s[k]? = some true ∧ u (Nat.pair 4 (Nat.pair i 1))))

private def pos (u w : RealCode) (i n k : ℕ) (s : Wd) :=
  selected u i k s ∨ rel edge u k i ∧ entry w k (precision n k) 0 s

private def neg (u w : RealCode) (i n k : ℕ) (s : Wd) :=
  k < s.length ∧ ¬selected u i k s ∧
    (rel edge u k i → belowWord (entry w k (precision n k) 1) s)

private def side (u : RealCode) (i b : ℕ) := (b = 0 ↔ ¬disagree u i)

private def result (u w : RealCode) (i n b : ℕ) (s : Wd) :=
  (side u i b ∧ upper (pos u w i n) s) ∨
  (¬side u i b ∧ lowerOpen n (pos u w i n) (neg u w i n) s)

private def measureStep : Rule := fun u w k =>
  k.unpair.2 = 0 ∨ ∃ n b s, k.unpair.2 = address n b s ∧ result u w k.unpair.1 n b s

private def extractCover (i : ℕ) : RealCode → RealCode → ℕ → Prop := fun _ w k =>
  ∃ s : Wd, k.unpair.2 = encode s ∧ entry w i k.unpair.1 0 s

private lemma addT {X : Type} [Encodable X] {a b : X → ℕ} (h : Term a) (k : Term b) :
    Term (fun x => a x + b x) :=
  tPR (fun p : ℕ × ℕ => p.1 + p.2) Primrec.nat_add (tPair h k)

set_option maxHeartbeats 2500000 in
private lemma arMeasure : Ar measureStep := by
  unfold measureStep
  simp only [result,side,disagree,upper,lowerOpen,fits,joint,front,belowWord,pos,neg,selected,
    rel,edge,entry,precision,address,List.nodup_iff_getElem?_ne_getElem?,Ne,List.mem_iff_getElem?,
    List.prefix_iff_exists_append_eq,← not_lt]
  arithRow
  all_goals
    repeat' first | exact tId | apply tFst | apply tSnd | apply addT | exact tFixed true | exact tFixed false | apply tFixed

private lemma arExtract (i) : Ar (extractCover i) := by
  unfold extractCover
  simp only [entry,address]
  arithRow

private lemma localMeasure (u) : LocalRule edge measureStep u := by
  intro w z i h t
  have hp (n) : pos u w i n = pos u z i n := by
    ext k s
    exact or_congr Iff.rfl (and_congr_right fun l => h k l _)
  have hn (n) : neg u w i n = neg u z i n := by
    ext k s
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    have e (l : rel edge u k i) :
        entry w k (precision n k) 1 = entry z k (precision n k) 1 :=
      funext fun _ => propext (h k l _)
    exact ⟨fun a l => by rw [← e l]; exact a l,fun a l => by rw [e l]; exact a l⟩
  simp only [measureStep,Nat.unpair_pair,result,hp,hn]

private lemma readStep {u w} (hw : ∀ k, w k ↔ measureStep u w k) (i n b) :
    entry w i n b = result u w i n b := by
  ext s
  rw [entry,hw]
  simp [measureStep,address,Nat.pair_eq_pair,encode_injective.eq_iff]


private def accurate (n : ℕ) (A : Set Cantor) (U V : Wd → Prop) :=
  A ⊆ opens U ∧ Aᶜ ⊆ opens V ∧ coin (opens U ∩ opens V) ≤ eps n

private lemma selectedOfMem {u i k s x} (hx : x ∈ cylinder (α := Bool) s) (hk : k < s.length)
    (h : x ∈ opens (selected u i k)) : selected u i k s := by
  have e : s[k]? = some (x k) := by
    have g := List.getElem?_eq_getElem hk
    exact g.trans (congrArg some ((coord x s).mp hx k _ g).symm)
  obtain ⟨t,⟨a,b⟩,ht⟩ := h
  refine ⟨a,?_⟩
  rcases b with ⟨f,hf⟩|⟨f,hf⟩
  · exact .inl ⟨e.trans (congrArg some ((coord x t).mp ht k _ f)),hf⟩
  · exact .inr ⟨e.trans (congrArg some ((coord x t).mp ht k _ f)),hf⟩

private def partSet (u : RealCode) (A : ℕ → Set Cantor) (i k : ℕ) : Set Cantor :=
  {x | x ∈ opens (selected u i k) ∨ rel edge u k i ∧ x ∈ A k}

private lemma piece {u w : RealCode} {A : ℕ → Set Cantor} {i n : ℕ} (k : ℕ)
    (ih : rel edge u k i → ∀ l, accurate l (A k) (entry w k l 0) (entry w k l 1)) :
    accurate (precision n k) (partSet u A i k) (pos u w i n k) (neg u w i n k) := by
  let l := precision n k
  have get {x : Cantor} (h : x ∈ opens (neg u w i n k)) :
      x ∉ opens (selected u i k) ∧ (rel edge u k i → x ∈ opens (entry w k l 1)) := by
    obtain ⟨s,⟨hk,hn,hv⟩,hs⟩ := h
    refine ⟨fun t => hn (selectedOfMem hs hk t),fun he => ?_⟩
    obtain ⟨t,ht,e⟩ := hv he
    exact ⟨t,ht,narrower e hs⟩
  refine ⟨?_,?_,?_⟩
  · rintro x (⟨s,h,t⟩|⟨he,hx⟩)
    · exact ⟨s,.inl h,t⟩
    · obtain ⟨s,h,t⟩ := (ih he l).1 hx
      exact ⟨s,.inr ⟨he,h⟩,t⟩
  · intro x hx
    have aux : ∃ m, ∀ j ≥ m, rel edge u k i → belowWord (entry w k l 1) (initial x j) := by
      by_cases he : rel edge u k i
      · have t : x ∈ (A k)ᶜ := fun h => hx (.inr ⟨he,h⟩)
        obtain ⟨s,hs,h⟩ := (ih he l).2.1 t
        exact ⟨s.length,fun j hj _ => ⟨s,hs,(pref hj).mpr h⟩⟩
      · exact ⟨0,fun _ _ h => (he h).elim⟩
    obtain ⟨m,hm⟩ := aux
    let j := max m (k+1)
    refine ⟨initial x j,⟨?_,?_,hm j (le_max_left _ _)⟩,initialMem _ _⟩
    · simp only [initial,List.length_ofFn,j]
      omega
    · exact fun h => hx (.inl ⟨_,h,initialMem _ _⟩)
  · by_cases he : rel edge u k i
    · apply le_trans (measure_mono _) (ih he l).2.2
      rintro x ⟨⟨s,h,hs⟩,hx⟩
      have a := get hx
      exact ⟨⟨s,(Or.resolve_left h (fun e => a.1 ⟨s,e,hs⟩)).2,hs⟩,a.2 he⟩
    · have empty : opens (pos u w i n k) ∩ opens (neg u w i n k) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro x ⟨⟨s,h,hs⟩,hx⟩
        exact (get hx).1 ⟨s,Or.resolve_right h (fun e => he e.1),hs⟩
      simp [empty]

private lemma combine {u w : RealCode} {A : ℕ → Set Cantor} {i n : ℕ}
    (ih : ∀ k, rel edge u k i → ∀ l, accurate l (A k) (entry w k l 0) (entry w k l 1)) :
    accurate n (⋃ k, partSet u A i k) (upper (pos u w i n))
      (lowerOpen n (pos u w i n) (neg u w i n)) := by
  have all (k) := piece (n := n) k (ih k)
  obtain ⟨sub,h⟩ := sandwich n _ _ (fun k => (all k).2.2)
  refine ⟨?_,?_,h⟩
  · rw [upperEq]
    exact Set.iUnion_mono fun k => (all k).1
  · intro x hx
    exact sub (Set.mem_iInter.mpr fun k => (all k).2.1
      (fun t => hx (Set.mem_iUnion.mpr ⟨k,t⟩)))

private def truthAt (h : Valid (· ∈ ·) omegaV C) (i : ℕ) : Set Cantor :=
  {x | ∃ hi : vn i ∈ C.nodes, Circuit.value h x ⟨_,hi⟩}

private lemma partsEq (h : Valid (· ∈ ·) omegaV C) {i} (hi : vn i ∈ C.nodes) (x : Cantor) :
    x ∈ truthAt h i ↔
      (x ∈ ⋃ k, partSet (packed C) (truthAt h) i k ↔ ¬disagree (packed C) i) := by
  have child := childEq h x i hi (fun j => x ∈ truthAt h j) (fun j _ hj =>
    ⟨fun ⟨_,t⟩ => t,fun t => ⟨hj,t⟩⟩)
  have eq : x ∈ ⋃ k, partSet (packed C) (truthAt h) i k ↔
      (∃ j, rel edge (packed C) j i ∧ x ∈ truthAt h j) ∨ x ∈ opens (atom (packed C) i) := by
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨k,(⟨s,t,hx⟩|b)⟩
      · exact .inr ⟨s,⟨k,t⟩,hx⟩
      · exact .inl ⟨k,b⟩
    · rintro (⟨k,b⟩|⟨s,⟨k,t⟩,hx⟩)
      · exact ⟨k,.inr b⟩
      · exact ⟨k,.inl ⟨s,t,hx⟩⟩
  rw [eq,child,atomEq C i hi,negEq,← Circuit.valueEq]
  exact ⟨fun ⟨_,t⟩ => t,fun t => ⟨hi,t⟩⟩

private lemma accurateAt (h : Valid (· ∈ ·) omegaV C) {w}
    (hw : ∀ k, w k ↔ measureStep (packed C) w k) (i) (hi : vn i ∈ C.nodes) (n) :
    accurate n (truthAt h i) (entry w i n 0) (entry w i n 1) := by
  induction i using (wf h).induction generalizing n with
  | h i ih =>
    have a := combine (n := n) (u := packed C) (w := w) (A := truthAt h) (i := i)
      (fun j l => ih j l ((edgeEq _ _ _).mp l).1)
    rw [readStep hw,readStep hw]
    by_cases d : disagree (packed C) i
    · have et : truthAt h i = (⋃ k, partSet (packed C) (truthAt h) i k)ᶜ := by
        ext x
        simp only [partsEq h hi x,d,not_true_eq_false,iff_false,Set.mem_compl_iff]
      have ep : result (packed C) w i n 0 =
          lowerOpen n (pos (packed C) w i n) (neg (packed C) w i n) := by
        ext; simp [result,side,d]
      have en : result (packed C) w i n 1 = upper (pos (packed C) w i n) := by
        ext; simp [result,side,d]
      rw [et,ep,en]
      exact ⟨a.2.1,by rw [compl_compl]; exact a.1,by rw [Set.inter_comm]; exact a.2.2⟩
    · have et : truthAt h i = ⋃ k, partSet (packed C) (truthAt h) i k := by
        ext x
        simpa [d] using partsEq h hi x
      have ep : result (packed C) w i n 0 = upper (pos (packed C) w i n) := by
        ext; simp [result,side,d]
      have en : result (packed C) w i n 1 =
          lowerOpen n (pos (packed C) w i n) (neg (packed C) w i n) := by
        ext; simp [result,side,d]
      rw [et,ep,en]
      exact a


private lemma rootTruth (h : Valid (· ∈ ·) omegaV C) {i} (hi : vn i = C.root) :
    truthAt h i = interpretation C := by
  ext x
  rw [Circuit.memInterpretation h]
  have hn : vn i ∈ C.nodes := hi.symm ▸ h.1
  have e : (⟨vn i,hn⟩ : Circuit.Node C) = ⟨C.root,h.1⟩ := Subtype.ext hi
  rw [← e]
  exact ⟨fun ⟨_,t⟩ => t,fun t => ⟨hn,t⟩⟩

theorem nullCover (h : groundCircuit r C) (hs : negligible .null (interpretation C)) :
    ∃ u, inL r (realSet u) ∧ test .null u ∧ interpretation C ⊆ covered .null u := by
  have validC := h.2.2.2.2.2.2
  obtain ⟨w,hw,eq⟩ := solve (R := edge) arEdge arMeasure (packedL h) (wf validC)
    (localMeasure _) (fun _ _ => .inl (by simp))
  obtain ⟨i,hi⟩ := ZFSet.mem_range.mp (validC.2.1 _ validC.1)
  have hn : vn i ∈ C.nodes := hi.symm ▸ validC.1
  let u := extractCover i (packed C) w
  have op (n) : opened u n = opens (entry w i n 0) := by
    ext x
    simp [opened,opens,listed,u,extractCover,encode_injective.eq_iff]
  have bounds (n : ℕ) : interpretation C ⊆ opened u n ∧ coin (opened u n) ≤ eps n := by
    have hacc := accurateAt validC eq i hn n
    rw [rootTruth validC hi] at hacc
    rw [op]
    refine ⟨hacc.1,?_⟩
    have sub : opens (entry w i n 0) ⊆ interpretation C ∪
        (opens (entry w i n 0) ∩ opens (entry w i n 1)) :=
      fun x hx => or_iff_not_imp_left.mpr fun e => ⟨hx,hacc.2.1 e⟩
    change coin (interpretation C) = 0 at hs
    refine (measure_mono sub).trans ((measure_union_le _ _).trans ?_)
    rw [hs,zero_add]
    exact hacc.2.2
  refine ⟨u,arClosed (arExtract i) (packedL h) hw,?_,?_⟩
  · intro n L hl
    refine le_trans (measure_mono ?_) (bounds n).2
    apply Set.iUnion₂_subset
    exact fun s h _ hx => ⟨s,hl s h,hx⟩
  · exact Set.subset_iInter fun n => (bounds n).1

end GroundRec

theorem identification : Expected.identification := by
  intro I r
  cases I with
  | meager => exact GroundRec.meagerIdentification r
  | null =>
    apply Set.Subset.antisymm (TableCircuit.subsetSource _ _)
    rintro x ⟨C,h,hs,hx⟩
    obtain ⟨u,hu,t,sub⟩ := GroundRec.nullCover h hs
    exact (elementaryIff _ _ _).mpr ⟨u,hu,t,sub hx⟩

theorem sourceEffective : Expected.sourceEffective := (transportSource identification).1

theorem sourceCertificates : Expected.sourceCertificates := (transportSource identification).2.1

theorem sourceObstruction : Expected.sourceObstruction := (transportSource identification).2.2.1

theorem sourceExistence : Expected.sourceExistence := (transportSource identification).2.2.2.1

theorem sourceSmallness : Expected.sourceSmallness := (transportSource identification).2.2.2.2

end
end PC2D1.FND06.GenericObstruction
