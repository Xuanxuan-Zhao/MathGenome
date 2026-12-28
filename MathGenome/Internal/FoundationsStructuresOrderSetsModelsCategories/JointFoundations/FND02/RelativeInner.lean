import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.RelativeInner
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HierarchyZF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C04_01
import Batteries.Tactic.OpenPrivate
universe w
namespace JointFoundations.FND02
open Core Core.Absolute Core.Canonical Core.Truth Core.Omega Core.Constructible Codes Codes.Grid
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private nextEx nextOrd nextIn stepClause SliceFor Section Pad padOne sequenceEx Sequence.law
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private wellIff from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.HartogsChoice
namespace Relative
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {P : Programs}
  {o a t i j m d : M} {D : Machine E o}
open Reflection
open private voidEq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private emptySeq makeSeq readTerm from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
set_option maxHeartbeats 300000
variable (C : Context D P)
include C

theorem changeStage (h : level E P false true a i m)
    (eq : ∀ x, E x m → (E x a ↔ E x t)) : level E P false true t i m := by
  let F := level E P false true a
  let G := level E P false true t
  let Q := fun k => ∀ y, F k y → (∀ x, E x y → (E x a ↔ E x t)) → G k y
  have dq : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    apply Reflection.D.all
    apply (Verify.levelD E P false true a (some ()) none).imp
    refine Reflection.D.imp ?_ (Verify.levelD E P false true t (some ()) none)
    apply Reflection.D.all
    exact (Reflection.D.mem E none (some none)).imp
      (Verify.iffD (Verify.memberD E none a) (Verify.memberD E none t))
  obtain ⟨k,p,v,hp⟩ := one (P := Q) dq
  let c : ClassCode M := ⟨k,p,v⟩
  have hc (j) : j ∈ classSet E c ↔ Q j := hp j
  have L := hierarchyLaws C false true a
  have T := hierarchyLaws C false true t
  have step (j) (oj : isOrdSet E j) (ih : ∀ l, E l j → l ∈ classSet E c) :
      j ∈ classSet E c := by
    apply (hc j).mpr
    intro y hy e
    have prev (l) (lj : E l j) (z) (hz : F l z) : G l z :=
      (hc l).mp (ih l lj) z hz fun x hx => e x (((L.2.1 j y hy).2.2.2.1 l z lj hz).1 x hx)
    obtain ⟨w,hw,_⟩ := T.1 j oj
    suffices y = w by rwa [this]
    rcases Sequence.law (sequenceEx C false true a) hy with ((⟨z,_⟩|⟨l,lj,n,z,hz,op⟩)|⟨lim,_⟩)
    · exact voidEq C.H ((L.2.1 j y hy).2.2.1 z) ((T.2.1 j w hw).2.2.1 z)
    · have op' := ((T.2.1 j w hw).2.2.2.1 l z lj (prev l lj z hz)).2.2 n
      apply (operationExists C true t z).unique _ op'
      apply (stepClause C true ![t,z,y] 0 1 2).mpr
      rcases (stepClause C true ![a,z,y] 0 1 2).mp op with zero|⟨ne,r,sl,col⟩
      · exact .inl zero
      refine .inr ⟨ne,r,?_,col⟩
      change ∀ x, E x r ↔ E x z ∧ E x a at sl
      exact fun x => (sl x).trans (and_congr_right fun hx =>
        e x (((L.2.1 j y hy).2.2.2.1 l z lj hz).1 x hx))
    · apply extSet C.H
      intro x
      rw [(L.2.1 j y hy).2.2.2.2.1 lim,(T.2.1 j w hw).2.2.2.2.1 lim]
      constructor
      · exact fun ⟨l,lj,z,hz,u⟩ => ⟨l,lj,z,prev l lj z hz,u⟩
      rintro ⟨l,lj,z,hz,u⟩
      obtain ⟨s,hs,_⟩ := L.1 l (ordMember oj lj)
      obtain rfl := (T.1 l (ordMember oj lj)).unique hz (prev l lj s hs)
      exact ⟨l,lj,z,hs,u⟩
  exact (hc i).mp (transfiniteInduction E C.H c step i (L.2.1 i m h).1) m h eq

local notation "η" => D.ops.num
open private SyntaxOK from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy

theorem slice (op : Constructible.operation E P true a m d) :
    ∃ s, E s d ∧ ∀ x, E x s ↔ E x a ∧ E x m := by
  rcases (stepClause C true ![a,m,d] 0 1 2).mp op with ⟨z,q⟩|⟨ne,r,sl,f,hf,q⟩
  · exact ⟨m,(q m).mpr rfl,fun x => ⟨fun h => (z x h).elim,And.right⟩⟩
  change ∀ x, E x r ↔ E x m ∧ E x a at sl
  change ∀ x, E x d ↔ Section D P true m f r x at q
  change ¬ voidSet E m at ne
  have ok : StructureOK E true m f r := by
    refine ⟨ne,?_,fun _ x h => ((sl x).mp h).1⟩
    intro p hp
    obtain ⟨x,hx,y,hy,_,k⟩ := (hf p).mp hp
    exact ⟨x,hx,y,hy,k⟩
  refine ⟨r,(q r).mpr ?_,fun x => (sl x).trans and_comm⟩
  let c := code (.unary (.inl 0))
  have ac : D.accepts true (η 0) (η c) :=
    (C.Lw.accept_num ..).mpr ((treeAgreement.2.2 ..).mpr
      ⟨.unary (.inl 0),rfl,le_refl _,.inl rfl⟩)
  have syn : SyntaxOK D true (η 1) (η c) := by
    refine ⟨ac,?_⟩
    change ¬ E (η 2).val (D.compute .width (η 0) (η 0) (η c)).val
    rw [C.Lw.compute_num,C.Lw.lt_num,not_lt,show c = _ from rfl,treeAgreement.2.1]
    exact Nat.le_succ 1
  obtain ⟨y,ny⟩ := not_forall.mp ne
  have hy := Classical.not_not.mp ny
  obtain ⟨t,ht,vt⟩ := makeSeq C (m := m) (n := 1) (fun _ => ⟨y,hy⟩)
  obtain ⟨R,hr,_⟩ := graphExists C true m f r
  refine ⟨_,_,syn,t,ht,?_⟩
  intro x
  have agree (hx : E x m) (s) (hs : Pad E o (η 0).val m (η 1).val t x s) :
      TrueAt E P true m f r (η c).val s ↔ E x r := by
    have rv (v) : readVar D s (η 0).val (η (varCode (.inl 0))) v ↔ v = x :=
      readTerm C (fun _ : Unit => 0) (fun _ => ⟨x,hx⟩) (n := 0) Fin.elim0
        hs.1.1 (fun _ => hs.1.2) (emptySeq C m) (fun i => i.elim0)
        (fun u w => E u.val w.val) (.var (.inl ())) v
    erw [trueSpec C ok hr,holdsStep C hr ac hs.1.1 (emptySeq C m),
      show η c = D.ops.mkNode (η 2) (η (varCode (.inl 0))) (η 0) by
        rw [Ops.mkNode,C.Lw.standardPair,C.Lw.standardPair]; rfl,nodeBranch C]
    simp [Branch,C.Lw.inject.eq_iff,rv]
  constructor
  · intro h
    have hx := ((sl x).mp h).1
    obtain ⟨s,hs⟩ := padOne C hx hy (vt 0)
    exact ⟨hx,s,hs,(agree hx s hs).mpr h⟩
  · rintro ⟨hx,s,hs,h⟩
    exact (agree hx s hs).mp h

omit C in
theorem restrictOrder (H : modelsZF E) {r : M} (h : wellOrdersSet E m r)
    (inc : setIncl E a m) : ∃ s, wellOrdersSet E a s := by
  obtain ⟨z,hz,_⟩ := existsProduct E H a a
  let f : Form (Option (Fin 2)) :=
    bex (some 0) (bex (some (some 0)) (pair (some none) none (some (some none)) ⊓
      eval (some (some (some 1))) (some none) none))
  obtain ⟨s,hs,_⟩ := exactSubset E H f ![a,r] z
  have enc : Encode E a (graphValue E r) s := by
    intro w
    rw [hs]
    simp only [f,sat_bex,sat_inf,sat_pair,sat_eval,Option.elim]
    refine ⟨And.right,fun l => ⟨?_,l⟩⟩
    obtain ⟨x,hx,y,hy,k,_⟩ := l
    exact (hz w).mpr ⟨x,hx,y,hy,k⟩
  have W : Well E a (graphValue E r) :=
    ⟨fun b hb => h.2.1 b (fun x hx => inc x (hb x hx)),
      fun x hx => h.2.2.1 x (inc x hx),
      fun x hx y hy => h.2.2.2.1 x (inc x hx) y (inc y hy),
      fun x hx y hy z hz => h.2.2.2.2 x (inc x hx) y (inc y hy) z (inc z hz)⟩
  exact ⟨s,enc.onSet,W.congr fun _ hx _ hy => enc.eval H hx hy⟩

variable (A : ∀ (S : Set M) [Nonempty S], innerModel E ZF S → Agreement E S P)
include A

theorem contains {u b : Bool} {S : Set M} (hs : innerModel E ZF S) (ha : a ∈ S)
    (l : level E P u b a i m) : m ∈ S := by
  let : Nonempty S := ⟨⟨a,ha⟩⟩
  have L := hierarchyLaws C u b a
  have oi := (L.2.1 i m l).1
  let k : S := ⟨i,hs.2.1 i ((Reflection.ordIff E i).mpr oi)⟩
  obtain ⟨_,_,_,_,_,st⟩ := A S hs
  have g := st.2.2.2 u b ⟨a,ha⟩ k
  obtain ⟨n,hn,_⟩ := g.2.1 oi
  rw [(L.1 i oi).unique l ((g.2.2 n).mp hn)]
  exact n.property

theorem least (a : M) :
    let B := {x | ∃ i m, level E P true false a i m ∧ E x m}
    innerModel E ZF B ∧ a ∈ B ∧ ∀ S, innerModel E ZF S → a ∈ S → B ⊆ S := by
  have L := hierarchyLaws C true false a
  obtain ⟨z,zo,hz⟩ := C.ho.1.1
  obtain ⟨m,hm,_⟩ := L.1 z (ordMember (Verify.omegaOrd C.H C.ho) zo)
  refine ⟨(Verify.model C L).1,⟨z,m,hm,?_⟩,?_⟩
  · exact ((L.2.1 z m hm).2.2.1 hz).2
  rintro S hs ha x ⟨i,n,l,h⟩
  exact hs.1 x n h (contains C A hs ha l)

theorem trace (a : M) :
    let F := level E P false true a
    let K := {x | ∃ i m, F i m ∧ E x m}
    (∃ t ∈ K, (∀ x, E x t ↔ E x a ∧ x ∈ K) ∧
      (∀ i m, level E P false true t i m ↔ F i m) ∧
      K = {x | ∃ i m, level E P true false t i m ∧ E x m}) ∧
    ((∀ x, E x a → isOrdSet E x) → a ∈ K ∧
      {x | ∃ i m, level E P true false a i m ∧ E x m} = K) := by
  intro F K
  have L := hierarchyLaws C false true a
  have Z := (Verify.model C L).1
  obtain ⟨c,T,hc⟩ := Verify.towerOf L
  obtain ⟨i,m,oi,l,bound⟩ := Verify.bounds C.H T a
  rw [hc] at bound
  obtain ⟨j,hj⟩ := nextEx C.H i
  obtain ⟨d,hd,_⟩ := L.1 j (nextOrd C.H oi hj)
  obtain ⟨t,ht,e⟩ := slice C (((L.2.1 j d hd).2.2.2.1 i m (nextIn hj) l).2.2 hj)
  have tk : t ∈ K := ⟨j,d,hd,ht⟩
  have tr (x) : E x t ↔ E x a ∧ x ∈ K :=
    (e x).trans ⟨fun h => ⟨h.1,i,m,l,h.2⟩,fun h => ⟨h.1,bound x h.1 h.2⟩⟩
  have same (i m) (h : F i m) : level E P false true t i m :=
    changeStage C h fun x hx => ((tr x).trans (and_iff_left (show x ∈ K from ⟨i,m,h,hx⟩))).symm
  have R := hierarchyLaws C false true t
  have iffL (i m) : level E P false true t i m ↔ F i m := by
    refine ⟨fun h => ?_,same i m⟩
    have oi := (R.2.1 i m h).1
    obtain ⟨n,hn,_⟩ := L.1 i oi
    rwa [(R.1 i oi).unique h (same i n hn)]
  obtain ⟨B,bt,minimal⟩ := least C A t
  have eq : K = {x | ∃ i m, level E P true false t i m ∧ E x m} := by
    refine Set.Subset.antisymm ?_ (minimal K Z tk)
    rintro x ⟨i,m,h,hx⟩
    exact B.1 x m hx (contains C A B bt (same i m h))
  refine ⟨⟨t,tk,tr,iffL,eq⟩,fun ord => ?_⟩
  have ta := extSet C.H (a := t) (b := a) fun x =>
    (tr x).trans ⟨And.left,fun h => ⟨h,L.2.2.1 x (ord x h)⟩⟩
  subst t
  exact ⟨tk,eq.symm⟩

end Relative

set_option maxHeartbeats 600000 in
theorem relativeInner : Specs.JointFoundations.FND02.relativeInner_type.{w} := by
  obtain ⟨P,T,hT,H⟩ := hierarchyAbsoluteness.{w}
  obtain ⟨q,Q⟩ := ordersExist.{w} P true
  refine ⟨P,q,classOrder true q,?_⟩
  intro M _ E Z
  have A (S : Set M) [Nonempty S] (h : innerModel E ZF S) : Agreement E S P :=
    (H E Z).2 S h.1 fun σ hs => h.2.2 σ (hT hs)
  refine ⟨(H E Z).1,A,?_⟩
  intro a B F K
  obtain ⟨o,⟨ho,_⟩,_⟩ := omegaExists E Z
  obtain ⟨D,l,r,_⟩ := (H E Z).1 o ho
  have C : Context D P := ⟨Z,ho,l,r⟩
  have L := hierarchyLaws C false true a
  have ZK : innerModel E ZF K := (Verify.model C L).1
  have stages (i m) (f : F i m) (j d) (n : nextSet E i j) (g : F j d) :
      ∃ s, E s d ∧ (∀ x, E x s ↔ E x a ∧ E x m) ∧
      ∀ [Nonempty K], ∃ t k y u : K, t.val = s ∧ k.val = i ∧ y.val = m ∧
        level (sub E K) P false true t k y ∧ At (sub E K) true t q k u ∧
        At E true a q i u.val ∧ wellOrdersSet (sub E K) y u := by
    have edge := (L.2.1 j d g).2.2.2.1 i m (nextIn n) f
    obtain ⟨s,sd,sl⟩ := Relative.slice C (edge.2.2 n)
    refine ⟨s,sd,sl,?_⟩
    intro _
    let t : K := ⟨s,j,d,g,sd⟩
    have oi := (L.2.1 i m f).1
    let k : K := ⟨i,L.2.2.1 i oi⟩
    let y : K := ⟨m,j,d,g,edge.2.1⟩
    obtain ⟨w,hi,hw,pw,⟨U,lu,ru,_,I,S,_⟩,st⟩ := A K ZK
    have X : Context U P := ⟨Z,hw,lu,ru⟩
    have Y : Context I P := ⟨ZK.2.2,hi,S.1,S.2.1⟩
    have sl' (x) (hx : E x m) : E x a ↔ E x t.val :=
      ((sl x).trans (and_iff_left hx)).symm
    have ft : level (sub E K) P false true t k y :=
      ((st.2.2.2 false true t k).2.2 y).mpr (Relative.changeStage C f sl')
    have abs := absolute ZK.1 X Y S pw (Q X a) (Q Y t) k
    have same (p : K) (hp : E p.val k.val ∨ p = k) :
        ∃ z : K, level (sub E K) P false true t p z ∧ F p.val z.val ∧
          (true = true → ∀ x, E x z.val → (E x a ↔ E x t.val)) := by
      rcases hp with h|rfl
      · obtain ⟨v,hv,_⟩ := L.1 p.val (ordMember oi h)
        have e := (L.2.1 i m f).2.2.2.1 p.val v h hv
        let z : K := ⟨v,i,m,f,e.2.1⟩
        have ss (x) (hx : E x v) := sl' x (e.1 x hx)
        exact ⟨z,((st.2.2.2 false true t p).2.2 z).mpr
          (Relative.changeStage C hv ss),hv,fun _ => ss⟩
      · exact ⟨y,ft,f,fun _ => sl'⟩
    obtain ⟨u,hu,hu'⟩ := abs same k (.inr rfl)
    have wo := ((orderLaws Y (Q Y t)).2.1 k u hu).2 y ft
    exact ⟨t,k,y,u,rfl,rfl,rfl,ft,hu,hu',wo.1,wo.2.1⟩
  refine ⟨Relative.least C A a,?_,orderLaws C (Q C a),stages,Relative.trace C A a⟩
  let : Nonempty K := ⟨⟨o,L.2.2.1 o (Verify.omegaOrd Z ho)⟩⟩
  have inner : modelsZF (sub E K) := ZK.2.2
  refine ⟨ZK.1,ZK.2.1,?_⟩
  intro σ hσ
  rcases Set.mem_insert_iff.mp hσ with rfl|h
  · apply (choiceEquivalences (sub E K) inner).1.mpr
    apply wellIff.mpr
    intro x
    obtain ⟨i,m,f,hx⟩ := x.property
    obtain ⟨j,n⟩ := nextEx Z i
    obtain ⟨d,g,_⟩ := L.1 j (nextOrd Z (L.2.1 i m f).1 n)
    obtain ⟨s,_,_,ord⟩ := stages i m f j d n g
    obtain ⟨_,_,y,u,_,_,ey,_,_,_,wo⟩ := ord
    apply Relative.restrictOrder inner wo
    intro z hz
    change E z.val y.val
    rw [ey]
    exact (L.2.1 i m f).2.1 x.val hx z.val hz
  · exact ZK.2.2 σ h

end JointFoundations.FND02
