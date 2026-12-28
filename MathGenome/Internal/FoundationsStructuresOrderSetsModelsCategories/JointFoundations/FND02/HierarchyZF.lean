import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.HierarchyZF
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ClassReflection
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.Truth Codes Codes.Grid Core.Omega Core.Constructible Reflection
open private emptySeq makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
open private voidEq nextEq noLoop cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private extSet two power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Section SyntaxOK Edges Pad accepted forget stepClause nextEx nextOrd limSpec
  from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
namespace Verify
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {α : Type} {u b : Bool} {a m d e r : M}
  {n : ℕ}
local notation "η" => D.ops.num
local notation "U" => {x // E x m}
local notation "N" => Num E o
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
set_option maxHeartbeats 1000000
variable (C : Context D P)
include C

theorem belowStd (i : M) (h : E i (η n).val) : ∃ j : Fin n, i = (η j.val).val := by
  induction n with
  | zero => exact (C.Lw.empty i h).elim
  | succ n ih =>
    rcases (C.Lw.next (η n) i).mp h with h|h
    · obtain ⟨j,hj⟩ := ih h
      exact ⟨j.castSucc,hj⟩
    exact ⟨Fin.last n,h⟩

theorem paddedSeq (v : Fin n → U) {t : M}
    (vt : ∀ i, graphValue E t (η i.val).val (v i).val) (x : U) :
    ∃ s, Pad E o (η 0).val m (η n).val t x.val s := by
  obtain ⟨q,hq,vq⟩ := makeSeq C (m := m) (Fin.cons x v)
  let k := η (n+1)
  let p : BinaryForm (Fin 3) :=
    (mem v1 (some (some 0)) ⊓ Core.eval (some (some 1)) v1 v0) ⊔
    ((mem v1 (some (some 0))).not ⊓ Core.eq v0 (some (some 2)))
  let w := ![k.val,q,x.val]
  have spec (i y : M) : instanceRel E p w i y ↔
      (E i k.val ∧ graphValue E q i y) ∨ (¬ E i k.val ∧ y = x.val) := by
    simp only [instanceRel,p,sat_or,sat_inf,sat_eval,sat_not,sat_eq,memClause,Option.elim]
    rfl
  have tot (i : M) (_ : E i o) : ∃! y, instanceRel E p w i y := by
    by_cases h : E i k.val
    · simpa only [spec,h,true_and,not_true,false_and,or_false] using
        (show ∃! y, graphValue E q i y from hq.1.1.2 i h)
    · simp only [spec,h,false_and,not_false_eq_true,true_and,false_or]
      exact ⟨_,rfl,fun _ e => e⟩
  obtain ⟨s,⟨hs,he⟩,_⟩ := exactGraph E C.H p w o tot
  have read (j : Fin (n+1)) :
      graphValue E s (η j.val).val ((Fin.cons x v : Fin (n+1) → U) j).val :=
    (he _ _).mpr ⟨(η j.val).property,(spec _ _).mpr (.inl ⟨(C.Lw.lt_num ..).mpr j.isLt,vq j⟩)⟩
  refine ⟨s,⟨⟨hs,?_⟩,read 0⟩,?_⟩
  · intro i y h
    rcases (spec i y).mp ((he i y).mp h).2 with ⟨_,g⟩|⟨_,rfl⟩
    · exact hq.2 _ _ g
    exact x.property
  intro i hi
  let z : N := ⟨i,hi⟩
  refine ⟨_,(D.ops.succ z).property,C.Lw.next z,?_⟩
  by_cases h : E i (η n).val
  · obtain ⟨j,hj⟩ := belowStd C i h
    have hz : z = η j.val := Subtype.ext hj
    refine .inl ⟨h,_,(v j).property,hj.symm ▸ vt j,?_⟩
    rw [hz]
    simpa only [Fin.cons_succ] using! read j.succ
  · exact .inr ⟨h,(he _ _).mpr ⟨(D.ops.succ z).property,
      (spec _ _).mpr (.inr ⟨fun l => h (((base C).sLt z (η n)).mp l),rfl⟩)⟩⟩


private theorem many (ok : StructureOK E b m e r) (edges : Edges E m e)
    (p : TupleForm (n+1)) (v : Fin n → U)
    (spec : ∀ x, E x d ↔ ∃ hx : E x m, inside E {z | E z m} p (Fin.cons ⟨x,hx⟩ v)) :
    Section D P b m e r d := by
  let c := code (tree Fin.val p)
  have syn : SyntaxOK D b (η n) (η c) := by
    refine ⟨accepted C b p Fin.val,?_⟩
    change ¬ E (η (n+1)).val (D.compute .width (η 0) (η 0) (η c)).val
    rw [C.Lw.compute_num,C.Lw.lt_num,not_lt]
    simpa only [sectionCode,Nat.unpair_pair,c] using (tuple_section n p).2.2
  obtain ⟨t,ht,vt⟩ := makeSeq C (m := m) v
  refine ⟨_,_,syn,t,ht,?_⟩
  have plain : StructureOK E false m e m := ⟨ok.1,ok.2.1,fun _ _ h => h⟩
  obtain ⟨R,hr,_⟩ := graphExists C b m e r
  obtain ⟨T,hT,_⟩ := graphExists C false m e m
  have edge (x y : U) : graphValue E e x.val y.val ↔ E x.val y.val := by
    constructor
    · rintro ⟨q,hq,h⟩
      obtain ⟨i,_,j,_,hij,k⟩ := (edges q).mp hq
      obtain ⟨ex,ey⟩ := (pairEquality E C.H _ _ _ _ _ _ h k).mp rfl
      rwa [ex,ey]
    · intro h
      obtain ⟨q,hq,_⟩ := pairExists E C.H x.val y.val
      exact ⟨q,(edges q).mpr ⟨_,x.property,_,y.property,h,hq⟩,hq⟩
  intro x
  have agree (hx : E x m) (s : M) (hs : Pad E o (η 0).val m (η n).val t x s) :
      TrueAt E P b m e r (η c).val s ↔
        inside E {z | E z m} p (Fin.cons ⟨x,hx⟩ v) := by
    erw [trueSpec C ok hr,forget C hr hT hs.1.1 p Fin.val _ (emptySeq C m),
      ← trueSpec C plain hT]
    apply standardSat E C.H o C.ho D P C.Lw C.R m e plain _ edge p Fin.val _ s hs.1.1
    intro i
    cases i using Fin.cases with
    | zero => exact hs.1.2
    | succ j =>
      obtain ⟨k,_,hk,q⟩ := hs.2 _ (η j.val).property
      have je := nextEq C.H hk (C.Lw.next (η j.val))
      subst k
      have l := (C.Lw.lt_num _ _).mpr j.isLt
      obtain ⟨_,z,_,hz,vs⟩ := q.resolve_right (fun a => a.1 l)
      obtain rfl := (ht.1.1.2 _ l).unique hz (vt j)
      simpa only [Fin.cons_succ] using! vs
  rw [spec]
  constructor
  · rintro ⟨hx,h⟩
    obtain ⟨s,hs⟩ := paddedSeq C v vt ⟨x,hx⟩
    exact ⟨hx,s,hs,(agree hx s hs).mpr h⟩
  · rintro ⟨hx,s,hs,h⟩
    exact ⟨hx,(agree hx s hs).mp h⟩

theorem sectionMem (op : operation E P b a m d) (ne : ¬ voidSet E m)
    (p : Form (Option (Fin n))) (v : Fin n → U) {y : M}
    (spec : ∀ x, E x y ↔ ∃ hx : E x m,
      inside E {z | E z m} p (fun i => i.elim ⟨x,hx⟩ v)) : E y d := by
  rcases (stepClause C b ![a,m,d] 0 1 2).mp op with ⟨h,_⟩|⟨_,l,hl,f,hf,q⟩
  · exact (ne h).elim
  change ∀ x, E x d ↔ Section D P b m f l x at q
  have ok : StructureOK E b m f l := by
    refine ⟨ne,?_,?_⟩
    · intro t ht
      obtain ⟨x,hx,z,hz,_,k⟩ := (hf t).mp ht
      exact ⟨x,hx,z,hz,k⟩
    · intro hb
      subst b
      exact fun x hx => ((hl x).mp hx).1
  let _ := Core.interpret (fun x y : ({z | E z m} : Set M) => E x.val y.val)
  apply (q y).mpr
  apply many C ok hf (Formula.relabel (fun i => i.elim 0 Fin.succ) p) v
  intro x
  rw [spec]
  apply exists_congr
  intro hx
  refine Iff.trans ?_ Formula.realize_relabel.symm
  apply iff_of_eq
  unfold inside truth
  congr 1
  funext i
  cases i <;> simp [Option.elim]

omit C in
theorem separate (H : modelsZF E) {Q : M → Prop}
    (h : Reflection.D E (fun s : Unit → M => Q (s ()))) (x : M) :
    ∃ y, ∀ z, E z y ↔ E z x ∧ Q z := by
  obtain ⟨_,p,v,hp⟩ := one (P := Q) h
  exact cut H x Q p v hp

omit C in
theorem omegaOrd (H : modelsZF E) (ho : leastInductive E o) : isOrdSet E o := by
  have h := omegaOrder E H o ho
  exact (ordinalRealize E (fun _ => o) ()).2.1.mp
    ((ordinalBoundedTest E H (fun _ => o) ()).mpr
    ((ordinalRealize E (fun _ => o) ()).2.2.mpr ⟨h.1,fun _ hx => (h.2 _ hx).1⟩))

omit C in
theorem levelD (E : M → M → Prop) (P : Programs) (u b : Bool) (a : M) :
    Def₂ E (level E P u b a) := by
  intro ι x y
  refine ⟨Fin 3,inferInstance,stage P (param u 0) (param b 0) 1 2,
    ![.inr a,.inl x,.inl y],fun s => ?_⟩
  apply iff_of_eq
  unfold level
  congr 1
  funext i
  fin_cases i <;> rfl

variable {W : Set M} {c : ClassCode M} {G : M → M → Prop}
omit C in
theorem towerOf (L : HierarchyLaws E P u b a) :
    ∃ c : ClassCode M, Tower E (classSet E c) (level E P u b a) ∧
      classSet E c = {x | ∃ i m, level E P u b a i m ∧ E x m} := by
  let F := level E P u b a
  have h : Reflection.D E (fun s : Unit → M => ∃ i m, F i m ∧ E (s ()) m) := by
    apply Reflection.D.ex
    apply Reflection.D.ex
    exact (levelD E P u b a v1 v0).and (Reflection.D.mem E (some (some ())) v0)
  obtain ⟨k,p,v,f⟩ := one (P := fun x => ∃ i m, F i m ∧ E x m) h
  let c : ClassCode M := ⟨k,p,v⟩
  refine ⟨c,⟨levelD E P u b a,L.1,?_,?_,?_⟩,Set.ext f⟩
  · exact fun i j s t _ _ l g h => ((L.2.1 j t h).2.2.2.1 i s l g).1
  · intro j t l g x
    have q := (limSpec (E := E) (fun _ => j) ()).mp l
    rw [(L.2.1 j t g).2.2.2.2.1 q.2]
    exact ⟨fun ⟨i,h,s,e,k⟩ => ⟨i,s,h,e,k⟩,fun ⟨i,s,h,e,k⟩ => ⟨i,h,s,e,k⟩⟩
  · intro x
    exact (f x).trans ⟨fun ⟨i,m,h,k⟩ => ⟨i,m,(L.2.1 i m h).1,h,k⟩,
      fun ⟨i,m,_,h,k⟩ => ⟨i,m,h,k⟩⟩

omit C in
theorem bounds (H : modelsZF E) (T : Tower E (classSet E c) G) (A : M) :
    ∃ i m, isOrdSet E i ∧ G i m ∧ ∀ x, E x A → x ∈ classSet E c → E x m := by
  let R := fun x i => x ∈ classSet E c → ∃ m, G i m ∧ E x m
  have dr : Def₂ E R := by
    intro ι x i
    apply (classD E c x).imp
    apply Reflection.D.ex
    exact (T.defin (some i) v0).and (Reflection.D.mem E (some x) v0)
  obtain ⟨i,hi,q⟩ := Reflection.collect H A dr (by
    intro x _
    by_cases h : x ∈ classSet E c
    · obtain ⟨i,m,hi,g,k⟩ := (T.cover x).mp h
      exact ⟨i,hi,fun _ => ⟨m,g,k⟩⟩
    obtain ⟨w,⟨ho,_⟩,_⟩ := omegaExists E H
    exact ⟨w,omegaOrd H ho,fun hx => (h hx).elim⟩) (by
      intro x _ i j hi hj l r h
      obtain ⟨m,g,k⟩ := r h
      obtain ⟨t,f,_⟩ := T.stage j hj
      exact ⟨t,f,T.mono i j m t hi hj l g f x k⟩)
  obtain ⟨m,g,_⟩ := T.stage i hi
  refine ⟨i,m,hi,g,?_⟩
  intro x hx h
  obtain ⟨t,f,k⟩ := q x hx h
  rwa [← (T.stage i hi).unique f g]

omit C in
theorem enlarge (H : modelsZF E) (T : Tower E W G) {i : M} (hi : isOrdSet E i)
    (v : Fin n → W) :
    ∃ j t, isOrdSet E j ∧ E i j ∧ G j t ∧ ∀ k, E (v k).val t := by
  induction n with
  | zero =>
    obtain ⟨j,h,l⟩ := bigger H hi
    obtain ⟨t,g,_⟩ := T.stage j h
    exact ⟨j,t,h,l,g,fun k => Fin.elim0 k⟩
  | succ n ih =>
    obtain ⟨j,t,h,l,g,k⟩ := ih (v ∘ Fin.succ)
    obtain ⟨r,m,o,f,y⟩ := (T.cover _).mp (v 0).property
    obtain ⟨b,hb,jb,rb⟩ := common H h o
    obtain ⟨s,p,_⟩ := T.stage b hb
    refine ⟨b,s,hb,hb.1 _ jb _ l,p,?_⟩
    intro z
    cases z using Fin.cases with
    | zero => exact T.mono _ _ _ _ o hb rb f p _ y
    | succ z => exact T.mono _ _ _ _ h hb jb g p _ (k z)

local notation "K" => classSet E c
local notation "B" => (fun x y : K => E (Subtype.val x) (Subtype.val y))

theorem close (L : HierarchyLaws E P u b a) (T : Tower E K (level E P u b a))
    [Nonempty K] {Q : K → Prop} (dq : Reflection.D B (fun s : Unit → K => Q (s ())))
    (A : M) (bound : ∀ x, Q x → E x.val A) :
    ∃ y : K, ∀ x : K, E x.val y.val ↔ Q x := by
  obtain ⟨n,p,v,hp⟩ := one (P := Q) dq
  obtain ⟨i,m,hi,g,k⟩ := bounds C.H T A
  obtain ⟨j,t,hj,l,f,kv⟩ := enlarge C.H T hi v
  obtain ⟨R,r,hR⟩ := reflectBounded C.H T hj p
  obtain ⟨z,s,_,hz,jz,gs,cl⟩ := closedStage C.H T r hj
  have ts := T.mono _ _ _ _ hj hz jz f gs
  have sk : ∀ x, E x s → x ∈ K := fun x hx => (T.cover x).mpr ⟨z,s,hz,gs,hx⟩
  let w : Fin n → {x // E x s} := fun i => ⟨_,ts _ (kv i)⟩
  have agree (x : M) (h : E x s) :
      inside E {z | E z s} p (fun i => i.elim ⟨x,h⟩ w) ↔ Q ⟨x,sk x h⟩ := by
    let q : Option (Fin n) → {x // E x s} := fun i => i.elim ⟨x,h⟩ w
    have eqv : liftVal sk ∘ q = fun i : Option (Fin n) => i.elim ⟨x,sk x h⟩ v := by
      funext i
      cases i <;> rfl
    have hr := hR s cl sk q default
    rw [eqv,show liftVal sk ∘ (default : Fin 0 → {x // E x s}) = (default : Fin 0 → K) from Subsingleton.elim _ _] at hr
    exact hr.symm.trans (hp ⟨x,sk x h⟩)
  let F := fun x => translated E c p (fun i => i.elim x (Subtype.val ∘ v))
  have df : Reflection.D E (fun q : Unit → M => F (q ())) := by
    apply ((transD E c p id).sub (β := Unit) (fun i => i.elim (.inl ()) (Sum.inr ∘ Subtype.val ∘ v))).cong
    intro s
    unfold F
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  have iffF (x : K) : F x.val ↔ Q x := by
    refine Iff.trans ?_ (hp x)
    refine Iff.trans ?_ (classInterpretation E c p (fun i => i.elim x v)).symm
    change F x.val ↔ translated E c p (Subtype.val ∘ (fun i => i.elim x v))
    unfold F
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  obtain ⟨y,hy⟩ := separate C.H (Q := F) df s
  obtain ⟨j',hj'⟩ := nextEx C.H z
  have oj := nextOrd C.H hz hj'
  obtain ⟨d,gd,_⟩ := T.stage j' oj
  have op := ((L.2.1 _ _ gd).2.2.2.1 _ _ ((hj' z).mpr (.inr rfl)) gs).2.2 hj'
  have ne : ¬ voidSet E s := fun he => he t ((L.2.1 _ _ gs).2.2.2.1 j t jz f).2.1
  have yd : E y d := by
    apply sectionMem C op ne p w
    intro x
    rw [hy]
    exact ⟨fun ⟨h,l⟩ => ⟨h,(agree x h).mpr ((iffF ⟨x,sk x h⟩).mp l)⟩,
      fun ⟨h,l⟩ => ⟨h,(iffF ⟨x,sk x h⟩).mpr ((agree x h).mp l)⟩⟩
  refine ⟨⟨y,(T.cover y).mpr ⟨_,_,oj,gd,yd⟩⟩,fun x => (hy x.val).trans ?_⟩
  rw [iffF x]
  exact and_iff_right_of_imp fun h =>
    ts _ (T.mono _ _ _ _ hi hj l g f _ (k _ (bound x h) x.property))

theorem stageIn (L : HierarchyLaws E P u b a) (T : Tower E K (level E P u b a))
    {i : M} (g : level E P u b a i m) : m ∈ K := by
  obtain ⟨j,hj,l⟩ := bigger C.H (L.2.1 i m g).1
  obtain ⟨t,f,_⟩ := T.stage j hj
  exact (T.cover m).mpr ⟨j,t,hj,f,((L.2.1 j t f).2.2.2.1 i m l g).2.1⟩

theorem collection (L : HierarchyLaws E P u b a) (T : Tower E K (level E P u b a))
    (tr : transitiveClass E K) (p : BinaryForm (Fin n)) (v : Fin n → K) (x : K)
    (total : ∀ i : K, E i.val x.val → ∃ y : K,
      inside E K p (fun j => j.elim y (fun k => k.elim i v))) :
    ∃ t : K, ∀ i : K, E i.val x.val → ∃ y : K, E y.val t.val ∧
      inside E K p (fun j => j.elim y (fun k => k.elim i v)) := by
  let F := fun i y => translated E c p (fun j => j.elim y (fun k => k.elim i (Subtype.val ∘ v)))
  have df : Def₂ E F := by
    intro ι x y
    apply ((transD E c p id).sub (β := ι) (fun j => j.elim (.inl y)
      (fun k => k.elim (.inl x) (Sum.inr ∘ Subtype.val ∘ v)))).cong
    intro s
    unfold F
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|k) <;> rfl
  have iffF (i y : K) :
      inside E K p (fun j => j.elim y (fun k => k.elim i v)) ↔ F i.val y.val := by
    refine (classInterpretation E c p _).trans ?_
    change translated E c p (Subtype.val ∘ (fun j => j.elim y (fun k => k.elim i v))) ↔ _
    unfold F
    apply iff_of_eq
    congr 1
    funext j
    rcases j with _|(_|k) <;> rfl
  let R := fun i j => ∃ t, level E P u b a j t ∧ ∃ y, E y t ∧ F i y
  have dr : Def₂ E R := by
    intro ι i j
    apply Reflection.D.ex
    apply (T.defin (some j) v0).and
    apply Reflection.D.ex
    exact (Reflection.D.mem E v0 v1).and (df (some (some i)) v0)
  obtain ⟨j,hj,w⟩ := Reflection.collect C.H x.val dr (by
    intro i hi
    let z : K := ⟨i,tr _ _ hi x.property⟩
    obtain ⟨y,hy⟩ := total z hi
    obtain ⟨j,t,hj,g,h⟩ := (T.cover _).mp y.property
    exact ⟨j,hj,t,g,y.val,h,(iffF z y).mp hy⟩) (by
      rintro i _ j k hj hk l ⟨s,g,y,h,f⟩
      obtain ⟨t,q,_⟩ := T.stage k hk
      exact ⟨t,q,y,T.mono _ _ _ _ hj hk l g q _ h,f⟩)
  obtain ⟨t,g,_⟩ := T.stage j hj
  refine ⟨⟨t,stageIn C L T g⟩,?_⟩
  intro i hi
  obtain ⟨s,f,y,h,q⟩ := w i.val hi
  obtain rfl := (T.stage j hj).unique f g
  exact ⟨⟨y,(T.cover y).mpr ⟨_,_,hj,f,h⟩⟩,h,(iffF i _).mpr q⟩

omit C in
theorem memberD (E : M → M → Prop) (x : α) (a : M) :
    Reflection.D E (fun s => E (s x) a) :=
  ⟨Bool,inferInstance,mem true false,fun i => if i then .inl x else .inr a,fun _ => Iff.rfl⟩

omit C in
theorem inclD (E : M → M → Prop) (x y : α) :
    Reflection.D E (fun s => setIncl E (s x) (s y)) := by
  apply Reflection.D.all
  exact (Reflection.D.mem E v0 (some x)).imp (Reflection.D.mem E v0 (some y))

omit C [Nonempty M] in
theorem subIff (tr : transitiveClass E W) (x y : W) :
    (∀ t : W, E t.val x.val → E t.val y.val) ↔ setIncl E x.val y.val :=
  ⟨fun h t ht => h ⟨t,tr _ _ ht x.property⟩ ht,fun h t => h t.val⟩

theorem powers (L : HierarchyLaws E P u b a) (T : Tower E K (level E P u b a))
    [Nonempty K] (tr : transitiveClass E K) (x : K) :
    ∃ y ∈ K, ∀ t, E t y ↔ t ∈ K ∧ setIncl E t x.val := by
  obtain ⟨p,hp⟩ := power C.H x.val
  obtain ⟨y,hy⟩ := close C L T (Q := fun t => setIncl B t x) (by
    apply Reflection.D.all
    exact (Reflection.D.mem B v0 (some ())).imp (memberD B v0 x))
    p (fun t h => (hp _).mpr ((subIff tr t x).mp h))
  refine ⟨y.val,y.property,fun t => ?_⟩
  constructor
  · intro h
    have k := tr t _ h y.property
    exact ⟨k,(subIff tr ⟨t,k⟩ x).mp ((hy ⟨t,k⟩).mp h)⟩
  · rintro ⟨k,h⟩
    exact (hy ⟨t,k⟩).mpr ((subIff tr ⟨t,k⟩ x).mpr h)

theorem model (L : HierarchyLaws E P u b a) :
    hierarchyModel E {x | ∃ i m, level E P u b a i m ∧ E x m} := by
  obtain ⟨c,T,hc⟩ := towerOf L
  rw [← hc]
  have tr : transitiveClass E (classSet E c) := by
    rw [hc]
    exact fun x y h k => L.2.2.2 x y k h
  have ord : ∀ x, isOrdSet E x → x ∈ (classSet E c) := by
    rw [hc]
    exact L.2.2.1
  have wo := omegaOrd C.H C.ho
  let w : (classSet E c) := ⟨o,ord o wo⟩
  let : Nonempty (classSet E c) := ⟨w⟩
  have pow := powers C L T tr
  refine ⟨⟨tr,fun x h => ord x ((ordIff E x).mp h),?_⟩,
    fun x h => pow ⟨x,h⟩,fun p v x => collection C L T tr p v x⟩
  intro σ hσ
  change satisfies (fun x y : classSet E c => E x.val y.val) σ default
  obtain ⟨z,zo,hz⟩ := C.ho.1.1
  let z' : (classSet E c) := ⟨z,tr z o zo w.property⟩
  rcases (memZF σ).mp hσ with rfl|rfl|rfl|rfl|rfl|rfl|rfl|⟨n,p,rfl⟩|⟨n,p,rfl⟩
  · apply (extensionalitySemantics (fun x y : classSet E c => E x.val y.val)).mpr
    intro x y h
    apply Subtype.ext
    apply extSet C.H
    intro t
    exact ⟨fun ht => (h ⟨t,tr _ _ ht x.property⟩).mp ht,
      fun ht => (h ⟨t,tr _ _ ht y.property⟩).mpr ht⟩
  · exact (emptySetSemantics (fun x y : classSet E c => E x.val y.val)).mpr ⟨z',fun t => hz t.val⟩
  · apply (pairingSemantics (fun x y : classSet E c => E x.val y.val)).mpr
    intro x y
    obtain ⟨A,hA⟩ := two C.H x.val y.val
    apply close C L T (Q := fun t => t = x ∨ t = y) _ A
    · intro t h
      exact (hA _).mpr (h.imp (congrArg Subtype.val) (congrArg Subtype.val))
    refine ⟨Fin 3,inferInstance,Core.eq 0 1 ⊔ Core.eq 0 2,![.inl (),.inr x,.inr y],?_⟩
    intro s
    exact sat_or _ _ _
  · apply (unionSemantics (fun x y : classSet E c => E x.val y.val)).mpr
    intro x
    obtain ⟨A,hA⟩ := unionSet C.H x.val
    apply close C L T (Q := fun t => ∃ i : (classSet E c), E i.val x.val ∧ E t.val i.val) _ A
    · rintro t ⟨i,h,k⟩
      exact (hA _).mpr ⟨_,h,k⟩
    apply Reflection.D.ex
    exact (memberD (fun x y : classSet E c => E x.val y.val) v0 x).and (Reflection.D.mem (fun x y : classSet E c => E x.val y.val) (some ()) v0)
  · apply (powerSetSemantics (fun x y : classSet E c => E x.val y.val)).mpr
    intro x
    obtain ⟨y,k,h⟩ := pow x
    exact ⟨⟨y,k⟩,fun t => (h t.val).trans ((and_iff_right t.property).trans (subIff tr t x).symm)⟩
  · apply (infinitySemantics (fun x y : classSet E c => E x.val y.val)).mpr
    refine ⟨w,⟨z',zo,fun t => hz _⟩,?_⟩
    intro t h
    obtain ⟨s,k,l⟩ := C.ho.1.2 t.val h
    refine ⟨⟨s,tr _ _ k w.property⟩,k,fun i => (l i.val).trans ?_⟩
    exact or_congr Iff.rfl Subtype.val_inj
  · apply (foundationSemantics (fun x y : classSet E c => E x.val y.val)).mpr
    rintro x ⟨i,h⟩
    obtain ⟨t,k,l⟩ := (foundationSemantics E).mp
      (C.H _ ((memZF _).mpr (by right; right; right; right; right; right; left; rfl))) x.val ⟨i.val,h⟩
    exact ⟨⟨t,tr _ _ k x.property⟩,k,fun y => l y.val⟩
  · apply (separationSemantics (fun x y : classSet E c => E x.val y.val) p).mpr
    intro x v
    apply close C L T (Q := fun t => (fun x y : classSet E c => E x.val y.val) t x ∧ satisfies (fun x y : classSet E c => E x.val y.val) p (fun j => j.elim t v))
      _ x.val (fun _ h => h.1)
    apply (memberD (fun x y : classSet E c => E x.val y.val) () x).and
    refine ⟨_,inferInstanceAs (Finite (Option (Fin n))),p,fun j => j.elim (.inl ()) (Sum.inr ∘ v),?_⟩
    intro s
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  · apply (replacementSemantics (fun x y : classSet E c => E x.val y.val) p).mpr
    intro x v h
    obtain ⟨t,ht⟩ := collection C L T tr p v x (fun i hi => (h i hi).exists)
    apply close C L T (Q := fun y => ∃ i : (classSet E c), (fun x y : classSet E c => E x.val y.val) i x ∧
      satisfies (fun x y : classSet E c => E x.val y.val) p (fun j => j.elim y (fun k => k.elim i v))) _ t.val
    · rintro y ⟨i,hi,q⟩
      obtain ⟨z,hz,r⟩ := ht i hi
      rwa [(h i hi).unique q r]
    apply Reflection.D.ex
    apply (memberD (fun x y : classSet E c => E x.val y.val) v0 x).and
    refine ⟨Option (Option (Fin n)),inferInstance,p,
      fun j => j.elim (.inl (some ())) (fun k => k.elim (.inl v0) (Sum.inr ∘ v)),?_⟩
    intro s
    apply iff_of_eq
    congr 1
    funext i
    rcases i with _|(_|k) <;> rfl

omit C
section Finite
variable {x y z t i j : M}

def Adjoin (E : M → M → Prop) (x i y : M) :=
  ∀ t, E t y ↔ E t x ∨ t = i

def Pow (E : M → M → Prop) (x p : M) :=
  ∀ t, E t p ↔ setIncl E t x

/-- Kuratowski finiteness relative to the model's empty set z. -/
def KF (E : M → M → Prop) (z x : M) :=
  ∀ s, E z s → (∀ y i t, E y s → E i x → Adjoin E y i t → E t s) → E x s

theorem adj (H : modelsZF E) (x i : M) : ∃ y, Adjoin E x i y := by
  obtain ⟨s,hs⟩ := two H i i
  obtain ⟨p,hp⟩ := two H x s
  obtain ⟨y,hy⟩ := unionSet H p
  refine ⟨y,fun t => (hy t).trans ?_⟩
  constructor
  · rintro ⟨u,h,k⟩
    rcases (hp u).mp h with rfl|rfl
    · exact .inl k
    exact .inr (((hs t).mp k).elim id id)
  · rintro (h|rfl)
    · exact ⟨x,(hp x).mpr (.inl rfl),h⟩
    exact ⟨s,(hp s).mpr (.inr rfl),(hs t).mpr (.inl rfl)⟩

theorem diff (H : modelsZF E) (x i : M) : ∃ y, ∀ t, E t y ↔ E t x ∧ t ≠ i := by
  apply separate H (Q := fun t => t ≠ i) _ x
  exact ⟨Bool,inferInstance,(Core.eq true false).not,
    fun b => if b then .inl () else .inr i,fun _ => Iff.rfl⟩

theorem adD (E : M → M → Prop) (x i y : α) :
    Reflection.D E (fun s => Adjoin E (s x) (s i) (s y)) := by
  refine ⟨Fin 3,inferInstance,univ ((mem v0 (some 2)).iff
    (mem v0 (some 0) ⊔ Core.eq v0 (some 1))),![.inl x,.inl i,.inl y],?_⟩
  intro s
  simp only [sat_all,sat_iff,sat_or,memClause,sat_eq,Option.elim]
  rfl

theorem kD (E : M → M → Prop) (z : M) (x : α) :
    Reflection.D E (fun s => KF E z (s x)) := by
  apply Reflection.D.all
  apply Reflection.D.imp
  · exact (Reflection.D.mem E true false).sub (fun b => if b then .inr z else .inl v0)
  apply Reflection.D.imp _ (Reflection.D.mem E (some x) v0)
  apply Reflection.D.all
  apply Reflection.D.all
  apply Reflection.D.all
  exact (Reflection.D.mem E v2 v3).imp ((Reflection.D.mem E v1
    (some (some (some (some x))))).imp ((adD E v2 v1 v0).imp (Reflection.D.mem E v0 v3)))

theorem iffD {F G : (α → M) → Prop} (h : Reflection.D E F) (g : Reflection.D E G) :
    Reflection.D E (fun s => F s ↔ G s) :=
  ((h.imp g).and (g.imp h)).cong fun _ => iff_iff_implies_and_implies.symm

theorem orD {F G : (α → M) → Prop} (h : Reflection.D E F) (g : Reflection.D E G) :
    Reflection.D E (fun s => F s ∨ G s) :=
  (h.neg.and g.neg).neg.cong fun s => by by_cases e : F s <;> simp [e]

theorem powD (E : M → M → Prop) (x y : α) :
    Reflection.D E (fun s => Pow E (s x) (s y)) := by
  apply Reflection.D.all
  exact iffD (Reflection.D.mem E v0 (some y)) (inclD E v0 (some x))

theorem kInd (H : modelsZF E) (hz : voidSet E z) (hx : KF E z x)
    (Q : M → Prop) (dq : Reflection.D E (fun s : Unit → M => Q (s ()))) (qz : Q z)
    (step : ∀ a i b, E i x → Adjoin E a i b → Q a → Q b) : Q x := by
  obtain ⟨p,hp⟩ := power H x
  obtain ⟨s,hs⟩ := separate H (Q := Q) dq p
  apply ((hs x).mp (hx s ((hs z).mpr ⟨(hp z).mpr (fun t h => (hz t h).elim),qz⟩) _)).2
  intro a i b ha hi h
  obtain ⟨l,r⟩ := (hs a).mp ha
  refine (hs b).mpr ⟨(hp b).mpr ?_,step a i b hi h r⟩
  intro t ht
  rcases (h t).mp ht with k|rfl
  · exact (hp a).mp l t k
  exact hi

omit [Nonempty M] in
theorem kAdd (hx : KF E z x) (h : Adjoin E x i y) : KF E z y := by
  intro s zs f
  exact f x i y (hx s zs (fun a j t ha hj => f a j t ha ((h j).mpr (.inl hj))))
    ((h i).mpr (.inr rfl)) h

omit [Nonempty M] in
theorem kEmpty (E : M → M → Prop) (z : M) : KF E z z := fun _ h _ => h

theorem kSubset (H : modelsZF E) (hz : voidSet E z) (hx : KF E z x) :
    ∀ y, setIncl E y x → KF E z y := by
  apply kInd H hz hx (fun a => ∀ y, setIncl E y a → KF E z y)
  · apply Reflection.D.all
    exact (inclD E v0 (some ())).imp (kD E z v0)
  · intro y hy
    have e : y = z := extSet H fun t => ⟨hy t,fun h => (hz t h).elim⟩
    rw [e]
    exact kEmpty E z
  intro a i b _ hb ih y hy
  by_cases h : E i y
  · obtain ⟨d,hd⟩ := diff H y i
    apply kAdd (i := i) (ih d (fun t ht =>
      ((hb t).mp (hy t ((hd t).mp ht).1)).resolve_right ((hd t).mp ht).2))
    intro t
    rw [hd]
    by_cases e : t = i
    · subst t
      simp [h]
    simp [e]
  apply ih
  intro t ht
  exact ((hb t).mp (hy t ht)).resolve_right (fun e => h (e ▸ ht))

/-- Add all sets u ∪ {i}, with u ranging through a finite family, to p. -/
theorem kExtend (H : modelsZF E) (hz : voidSet E z) (hx : KF E z x) (i : M) :
    ∃ w, KF E z w ∧ ∀ t, E t w ↔ E t x ∨ ∃ u, E u x ∧ Adjoin E u i t := by
  apply kInd H hz hx (fun b => ∃ w, KF E z w ∧
    ∀ t, E t w ↔ E t x ∨ ∃ u, E u b ∧ Adjoin E u i t)
  · apply Reflection.D.ex
    apply (kD E z v0).and
    apply Reflection.D.all
    apply iffD (Reflection.D.mem E v0 v1)
    apply orD (memberD E v0 x)
    apply Reflection.D.ex
    apply (Reflection.D.mem E v0 (some (some (some ())))).and
    exact (adD E (0 : Fin 3) 1 2).sub ![.inl v0,.inr i,.inl v1]
  · exact ⟨x,hx,fun t => ⟨Or.inl,fun h => h.resolve_right (fun ⟨u,k,_⟩ => hz u k)⟩⟩
  rintro a j b _ hb ⟨w,hw,f⟩
  obtain ⟨k,hk⟩ := adj H j i
  obtain ⟨r,hr⟩ := adj H w k
  refine ⟨r,kAdd hw hr,fun t => ?_⟩
  rw [hr,f]
  constructor
  · rintro ((h|⟨u,l,g⟩)|e)
    · exact .inl h
    · exact .inr ⟨u,(hb u).mpr (.inl l),g⟩
    · subst t
      exact .inr ⟨j,(hb j).mpr (.inr rfl),hk⟩
  · rintro (h|⟨u,l,g⟩)
    · exact .inl (.inl h)
    rcases (hb u).mp l with h|e
    · exact .inl (.inr ⟨u,h,g⟩)
    subst u
    exact .inr (extSet H fun s => (g s).trans (hk s).symm)

theorem kPow (H : modelsZF E) (hz : voidSet E z) (hx : KF E z x) :
    ∀ p, Pow E x p → KF E z p := by
  apply kInd H hz hx (fun a => ∀ p, Pow E a p → KF E z p)
  · apply Reflection.D.all
    exact (powD E (some ()) v0).imp (kD E z v0)
  · intro p hp
    apply kAdd (i := z) (kEmpty E z)
    intro t
    rw [hp]
    constructor
    · intro h
      exact .inr (extSet H fun s => ⟨h s,fun k => (hz s k).elim⟩)
    · rintro (h|e)
      · exact (hz t h).elim
      subst t
      exact fun _ => id
  intro a i b _ hb ih q hq
  obtain ⟨p,hp⟩ := power H a
  obtain ⟨w,hw,f⟩ := kExtend H hz (ih p hp) i
  suffices q = w by rwa [this]
  apply extSet H
  intro t
  rw [hq,f,hp]
  constructor
  · intro h
    by_cases l : E i t
    · obtain ⟨u,hu⟩ := diff H t i
      refine .inr ⟨u,(hp _).mpr (fun j hj =>
        ((hb j).mp (h j ((hu j).mp hj).1)).resolve_right ((hu j).mp hj).2),?_⟩
      intro j
      rw [hu]
      by_cases e : j = i
      · subst j
        simp [l]
      simp [e]
    exact .inl fun j hj => ((hb j).mp (h j hj)).resolve_right (fun e => l (e ▸ hj))
  · rintro (h|⟨u,l,g⟩) j hj
    · exact (hb j).mpr (.inl (h j hj))
    exact (hb j).mpr (((g j).mp hj).imp ((hp u).mp l j) id)

end Finite
include C

omit C in
theorem kInto (H : modelsZF E) {s x z : M} (hs : adjClosed E s) (hz : voidSet E z)
    (hx : KF E z x) (h : setIncl E x s) : E x s := by
  obtain ⟨⟨e,he,es⟩,ad⟩ := hs
  obtain rfl := voidEq H he hz
  apply hx s es
  intro a i b ha hi hb
  obtain ⟨t,k,g⟩ := ad a i ha (h i hi)
  rwa [show b = t from extSet H fun j => (hb j).trans (g j).symm]

theorem finiteLevels (L : HierarchyLaws E P false false o) {s z : M}
    (hs : adjClosed E s) (hz : voidSet E z) :
    ∀ i, E i o → ∀ t, level E P false false o i t → KF E z t ∧ setIncl E t s := by
  let F := level E P false false o
  let Q := fun i => ∀ t, F i t → KF E z t ∧ setIncl E t s
  have dq : Reflection.D E (fun v : Unit → M => Q (v ())) := by
    apply Reflection.D.all
    apply (levelD E P false false o (some ()) v0).imp
    apply (kD E z v0).and
    apply Reflection.D.all
    exact (Reflection.D.mem E v0 v1).imp (memberD E v0 s)
  obtain ⟨k,p,v,hp⟩ := one (P := Q) dq
  let c : ClassCode M := ⟨k,p,v⟩
  have eqc (i : M) : i ∈ classSet E c ↔ Q i := hp i
  suffices ∀ i, E i o → i ∈ classSet E c from fun i h => (eqc i).mp (this i h)
  apply omegaInduction E C.H o C.ho c
  · intro i hi
    apply (eqc i).mpr
    intro t g
    have he : voidSet E t := (L.2.1 i t g).2.2.1 hi
    rw [voidEq C.H he hz]
    exact ⟨kEmpty E z,fun j h => (hz j h).elim⟩
  intro i j hi step ih
  apply (eqc j).mpr
  intro t gt
  obtain ⟨r,gr,_⟩ := L.1 i (ordMember (omegaOrd C.H C.ho) hi)
  obtain ⟨kr,sr⟩ := (eqc i).mp ih r gr
  have op := ((L.2.1 j t gt).2.2.2.1 i r ((step i).mpr (.inr rfl)) gr).2.2 step
  have sub := ((operationLaws C false o r).2 t op).1
  obtain ⟨b,hb⟩ := power C.H r
  exact ⟨kSubset C.H hz (kPow C.H hz kr b hb) t (fun x h => (hb x).mpr (sub x h)),
    fun x h => kInto C.H hs hz (kSubset C.H hz kr x (sub x h))
      (fun y l => sr y (sub x h y l))⟩

theorem adjSection {x y : M} (op : operation E P false o m d) (tr : Core.transSet E m)
    (hx : E x m) (hy : E y m) : ∃ z, E z d ∧ Adjoin E x y z := by
  obtain ⟨z,hz⟩ := adj C.H x y
  refine ⟨z,?_,hz⟩
  let v : Fin 2 → U := ![⟨x,hx⟩,⟨y,hy⟩]
  apply sectionMem C op (fun h => h x hx) (mem v0 (some 0) ⊔ Core.eq v0 (some 1)) v
  intro t
  rw [hz]
  have agree (ht : E t m) :
      inside E {r | E r m} (mem v0 (some 0) ⊔ Core.eq v0 (some 1))
      (fun i => i.elim ⟨t,ht⟩ v) ↔ E t x ∨ t = y := by
    let R := fun i j : U => E i.val j.val
    let : Nonempty U := ⟨⟨x,hx⟩⟩
    refine (sat_or (E := R) (fun i : Option (Fin 2) => i.elim (⟨t,ht⟩ : U) v) (mem v0 (some 0)) (Core.eq v0 (some 1))).trans ?_
    exact or_congr Iff.rfl (show ((⟨t,ht⟩ : U) = ⟨y,hy⟩ ↔ t = y) from Subtype.val_inj.symm)
  constructor
  · intro h
    have ht : E t m := h.elim (tr x hx t) (fun e => e.symm ▸ hy)
    exact ⟨ht,(agree ht).mpr h⟩
  · exact fun ⟨ht,k⟩ => (agree ht).mp k

theorem hf (L : HierarchyLaws E P false false o) :
    ∃ t, level E P false false o o t ∧ hereditarilyFiniteSets E t := by
  have ho := omegaOrd C.H C.ho
  obtain ⟨z,zo,hz⟩ := C.ho.1.1
  have lim : OrdinalRec.limitAt E o := by
    apply ((limSpec (E := E) (fun _ => o) ()).mp _).2
    apply limitTruth ho ⟨z,zo⟩
    intro i hi
    obtain ⟨j,hj,q⟩ := C.ho.1.2 i hi
    exact ⟨j,(q i).mpr (.inr rfl),hj⟩
  obtain ⟨t,g,_⟩ := L.1 o ho
  have cont := (L.2.1 _ _ g).2.2.2.2.1 lim
  refine ⟨t,g,⟨⟨z,hz,(((L.2.1 _ _ g).2.2.2.2.2 rfl z).mp zo).1⟩,?_⟩,?_⟩
  · intro x y hx hy
    obtain ⟨i,hi,m,f,xm⟩ := (cont x).mp hx
    obtain ⟨j,hj,d,k,yd⟩ := (cont y).mp hy
    have both : ∃ r, E r o ∧ ∃ s, level E P false false o r s ∧ E x s ∧ E y s := by
      rcases ((omegaOrder E C.H o C.ho).2 _ hi).2.2.2.1 _ hj with h|h|h
      · exact ⟨i,hi,m,f,xm,((L.2.1 _ _ f).2.2.2.1 j d h k).1 y yd⟩
      · subst j
        obtain rfl := (L.1 i (ordMember ho hi)).unique f k
        exact ⟨i,hi,_,f,xm,yd⟩
      exact ⟨j,hj,d,k,((L.2.1 _ _ k).2.2.2.1 i m h f).1 x xm,yd⟩
    obtain ⟨r,hr,s,gs,xs,ys⟩ := both
    obtain ⟨l,hl,q⟩ := C.ho.1.2 r hr
    obtain ⟨w,gw,_⟩ := L.1 l (ordMember ho hl)
    have op := ((L.2.1 l w gw).2.2.2.1 r s ((q r).mpr (.inr rfl)) gs).2.2 q
    obtain ⟨p,hp,ad⟩ := adjSection C op (L.2.1 _ _ gs).2.1 xs ys
    exact ⟨p,(cont p).mpr ⟨l,hl,w,gw,hp⟩,ad⟩
  intro s hs x hx
  obtain ⟨i,hi,m,f,xm⟩ := (cont x).mp hx
  exact (finiteLevels C L hs hz i hi m f).2 _ xm

end Verify

theorem hierarchyZF : Specs.JointFoundations.FND02.hierarchyZF_type.{w} := by
  intro M _ E H o ho D P h r
  have C : Context D P := ⟨H,ho,h,r⟩
  exact ⟨Verify.hf C (hierarchyLaws C false false o),fun a =>
    ⟨Verify.model C (hierarchyLaws C false false a),
     Verify.model C (hierarchyLaws C true false a),
     Verify.model C (hierarchyLaws C false true a)⟩⟩

end JointFoundations.FND02

namespace JointFoundations.FND02.Verify
open Core Core.Omega Core.Constructible Reflection
open private indBy voidEq closeZero closeNext restrOn from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private prevEq graphSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private extSet power unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {o z : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
set_option maxHeartbeats 800000

/-- Internal iteration of power set starting with the empty set. -/
theorem powerSequence (H : modelsZF E) (ho : leastInductive E o) (hz : voidSet E z) :
    ∃ f, graphOn E f o ∧ graphValue E f z z ∧
      ∀ i j x y, E i o → nextSet E i j → graphValue E f i x → graphValue E f j y →
        Pow E x y := by
  let R := fun r y => ∃ j i x, graphOn E r j ∧ nextSet E i j ∧ graphValue E r i x ∧ Pow E x y
  have dr : Def₂ E R := by
    intro ι r y
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.ex
    apply Reflection.D.and
    · exact ⟨Bool,inferInstance,Core.functionGraph true false,
        fun b => .inl (if b then some (some (some r)) else v2),fun s => graphSpec _ _ _⟩
    exact (adD E v1 v1 v2).and ((graphD E (some (some (some r))) v1 v0).and
      (powD E v0 (some (some (some y)))))
  obtain ⟨k,p,v,hp⟩ := Reflection.D.binary (R := R) (dr true false)
  have spec {r i j x : M} (hr : graphOn E r j) (hj : E j o)
      (q : nextSet E i j) (h : graphValue E r i x) (y : M) :
      instanceRel E p v r y ↔ Pow E x y := by
    rw [hp]
    constructor
    · rintro ⟨d,n,t,hd,hn,g,w⟩
      have e : d = j := extSet H fun a => (hd.1.1 a).trans (hr.1.1 a).symm
      subst d
      obtain rfl := prevEq H (ordMember (omegaOrd H ho) hj) hn q
      obtain rfl := (hr.1.2 _ ((hn _).mpr (.inr rfl))).unique g h
      exact w
    exact fun h' => ⟨j,i,x,hr,q,h,h'⟩
  have total (j : M) (hj : E j o) (ne : ¬ voidSet E j) (r : M) (hr : graphOn E r j) :
      ∃! y, instanceRel E p v r y := by
    obtain ⟨i,_,q⟩ := ((omegaOrder E H o ho).2 j hj).2.2.1.resolve_left ne
    obtain ⟨x,h⟩ := (hr.1.1 i).mp ((q i).mpr (.inr rfl))
    obtain ⟨y,hy⟩ := power H x
    refine ⟨y,(spec hr hj q h y).mpr hy,?_⟩
    exact fun t ht => extSet H fun u => ((spec hr hj q h t).mp ht u).trans (hy u).symm
  obtain ⟨f,g,_⟩ := (omegaRecursion E H o ho p v z total).2.1
  refine ⟨f,g.1,?_,?_⟩
  · obtain ⟨t,h,r,_,l⟩ := g.2 z (closeZero H ho.1 hz)
    rw [(l.resolve_right (fun a => a.1 hz)).2] at h
    exact h
  intro i j x y hi q xh yh
  have hj := closeNext H ho.1 hi q
  obtain ⟨t,h,r,hr,l⟩ := g.2 j hj
  have e := (g.1.1.2 _ hj).unique h yh
  subst t
  have ij := (q i).mpr (.inr rfl)
  have xr : graphValue E r i x := by
    obtain ⟨b,hb,pb⟩ := xh
    exact ⟨b,(hr b).mpr ⟨hb,i,ij,x,pb⟩,pb⟩
  exact (spec (restrOn H g.1 ((omegaOrder E H o ho).1 _ hj) hr) hj q xr y).mp
    (l.resolve_left (fun a => a.1 i ij)).2

/-- Explicit cumulative-hierarchy interpretation of the Vω conclusion,
including all stages indexed by the model's own natural numbers. -/
theorem finiteHierarchyUnion (H : modelsZF E) (ho : leastInductive E o) {m : M}
    (hm : hereditarilyFiniteSets E m) :
    ∃ z f, voidSet E z ∧ graphOn E f o ∧ graphValue E f z z ∧
      (∀ i j x y, E i o → nextSet E i j → graphValue E f i x → graphValue E f j y →
        ∀ t, E t y ↔ setIncl E t x) ∧
      ∀ t, E t m ↔ ∃ i, E i o ∧ ∃ x, graphValue E f i x ∧ E t x := by
  obtain ⟨z,zo,hz⟩ := ho.1.1
  obtain ⟨f,g,h0,step⟩ := powerSequence H ho hz
  refine ⟨z,f,hz,g,h0,step,?_⟩
  let Q := fun i => ∀ x, graphValue E f i x → KF E z x ∧ setIncl E x m ∧
    Core.transSet E x ∧ ∀ j y, E j i → graphValue E f j y → setIncl E y x
  have dg {α : Type} (i j : α) :
      Reflection.D E (fun s => graphValue E f (s i) (s j)) :=
    (graphD E (0 : Fin 3) 1 2).sub ![.inr f,.inl i,.inl j]
  have dq : Reflection.D E (fun s : Unit → M => Q (s ())) := by
    apply Reflection.D.all
    apply (dg (some ()) v0).imp
    apply (kD E z v0).and
    apply Reflection.D.and
    · apply Reflection.D.all
      exact (Reflection.D.mem E v0 v1).imp (memberD E v0 m)
    apply Reflection.D.and
    · apply Reflection.D.all
      exact (Reflection.D.mem E v0 v1).imp (inclD E v0 v1)
    apply Reflection.D.all
    apply Reflection.D.all
    exact (Reflection.D.mem E v1 (some (some (some ())))).imp
      ((dg v1 v0).imp (inclD E v0 v2))
  obtain ⟨n,p,v,hp⟩ := one (P := Q) dq
  have good : ∀ i, E i o → Q i := by
    apply indBy H ho Q p v hp
    · intro i hi x h
      have e := voidEq H hi hz
      subst i
      have e := (g.1.2 z zo).unique h h0
      subst x
      exact ⟨kEmpty E z,fun t ht => (hz t ht).elim,fun t ht => (hz t ht).elim,
        fun j _ hj => (hz j hj).elim⟩
    intro i j hi q ih y h
    obtain ⟨x,hx⟩ := (g.1.1 i).mp hi
    obtain ⟨kx,sx,tr,early⟩ := ih x hx
    have py := step i j x y hi q hx h
    have sub : setIncl E x y := fun t ht => (py t).mpr (tr t ht)
    refine ⟨kPow H hz kx y py,?_,?_,?_⟩
    · intro t ht
      have l := (py t).mp ht
      exact kInto H hm.1 hz (kSubset H hz kx t l) (fun a ha => sx a (l a ha))
    · exact fun t ht a ha => sub a ((py t).mp ht a ha)
    intro k a hk ha b hb
    apply sub
    rcases (q k).mp hk with l|e
    · exact early k a l ha b hb
    subst k
    rwa [← (g.1.2 i hi).unique ha hx]
  obtain ⟨r,hr,_⟩ := existsRange E H f
  obtain ⟨w,hw⟩ := unionSet H r
  have entry (t : M) : E t w ↔ ∃ i, E i o ∧ ∃ x, graphValue E f i x ∧ E t x := by
    rw [hw]
    constructor
    · rintro ⟨x,h,k⟩
      obtain ⟨i,l⟩ := (hr x).mp h
      exact ⟨i,(g.1.1 i).mpr ⟨x,l⟩,x,l,k⟩
    exact fun ⟨i,_,x,h,k⟩ => ⟨x,(hr x).mpr ⟨i,h⟩,k⟩
  have enter {i x t : M} (hi : E i o) (h : graphValue E f i x) (l : setIncl E t x) :
      E t w := by
    obtain ⟨j,hj,q⟩ := ho.1.2 i hi
    obtain ⟨y,k⟩ := (g.1.1 j).mp hj
    exact (entry t).mpr ⟨j,hj,y,k,(step i j x y hi q h k t).mpr l⟩
  have closed : adjClosed E w := by
    refine ⟨⟨z,hz,enter zo h0 (fun _ => id)⟩,?_⟩
    intro a b ha hb
    obtain ⟨i,hi,x,hx,ax⟩ := (entry a).mp ha
    obtain ⟨j,hj,y,hy,by'⟩ := (entry b).mp hb
    have both : ∃ k, E k o ∧ ∃ d, graphValue E f k d ∧ E a d ∧ E b d := by
      rcases ((omegaOrder E H o ho).2 i hi).2.2.2.1 j hj with l|l|l
      · exact ⟨i,hi,x,hx,ax,(good i hi x hx).2.2.2 j y l hy b by'⟩
      · subst j
        have e := (g.1.2 i hi).unique hx hy
        subst y
        exact ⟨i,hi,x,hx,ax,by'⟩
      exact ⟨j,hj,y,hy,(good j hj y hy).2.2.2 i x l hx a ax,by'⟩
    obtain ⟨k,hk,d,hd,ad,bd⟩ := both
    obtain ⟨t,ht⟩ := adj H a b
    refine ⟨t,enter hk hd ?_,ht⟩
    intro u hu
    exact ((ht u).mp hu).elim ((good k hk d hd).2.2.1 a ad u) (fun e => e.symm ▸ bd)
  intro t
  refine ⟨fun h => (entry t).mp (hm.2 w closed t h),?_⟩
  rintro ⟨i,hi,x,hx,h⟩
  exact (good i hi x hx).2.1 t h

end JointFoundations.FND02.Verify

namespace JointFoundations.FND02
open Core Core.Omega Core.Constructible Codes Core.Truth

theorem lOmega_eq_vOmega {M : Type w} [Nonempty M] (E : M → M → Prop)
    (H : modelsZF E) (o : M) (ho : leastInductive E o) (D : Machine E o) (P : Programs)
    (h : D.Laws) (r : D.represents P) :
    ∃ m z f, level E P false false o o m ∧ voidSet E z ∧ graphOn E f o ∧ graphValue E f z z ∧
      (∀ i j x y, E i o → nextSet E i j → graphValue E f i x → graphValue E f j y →
        ∀ t, E t y ↔ setIncl E t x) ∧
      ∀ t, E t m ↔ ∃ i, E i o ∧ ∃ x, graphValue E f i x ∧ E t x := by
  obtain ⟨m,g,k⟩ := (hierarchyZF E H o ho D P h r).1
  obtain ⟨z,f,l⟩ := Verify.finiteHierarchyUnion H ho k
  exact ⟨m,z,f,g,l⟩

end JointFoundations.FND02
