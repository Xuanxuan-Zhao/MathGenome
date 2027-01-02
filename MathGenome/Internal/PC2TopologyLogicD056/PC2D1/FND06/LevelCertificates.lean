import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.LevelCertificates
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CountableLevels
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Mostowski
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CertificateCollapse
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.CertificateSegment
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.InternalCertificateChecks

namespace PC2D1.FND06.LevelCertificates

theorem internal.{u} : Expected.internal.{u} := CountableLevels.countableLevels

variable {A : Frame} {c : ℕ → V} {r : RealCode}

theorem nodeOf (h : Shape A) {x y} (e : A.edge x y) : A.node x := by
  obtain ⟨i,hi⟩ := h.typedEdge x y e
  obtain ⟨j,_,hj⟩ := h.lower i x y hi e
  exact ⟨j,hj⟩

theorem collapse (h : Shape A) (wf : WellFounded A.lt) : ∃ c, Realization A c := by
  classical
  let D := {x // A.node x}
  let R : D → D → Prop := fun x y => A.edge x.val y.val
  let b : D → ℕ := fun x => x.property.choose
  have hb (x : D) : A.born (b x) x.val := x.property.choose_spec
  have w : WellFounded R := by
    apply (InvImage.wf b wf).mono
    intro x y e
    obtain ⟨j,l,hj⟩ := h.lower _ _ _ (hb y) e
    change A.lt (b x) (b y)
    rwa [h.unique _ _ _ (hb x) hj]
  have extR : ∀ x y, (∀ t, R t x ↔ R t y) → x = y := by
    intro x y e
    apply Subtype.ext
    apply h.ext _ _ x.property y.property
    intro t
    exact ⟨fun a => (e ⟨t,nodeOf h a⟩).mp a,fun a => (e ⟨t,nodeOf h a⟩).mpr a⟩
  obtain ⟨_,g,iso,im,_⟩ := Mostowski.externalCollapse R w extR
  let f : ℕ → V := fun x => if hx : A.node x then g ⟨x,hx⟩ else ∅
  have fg (x) (hx : A.node x) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  refine ⟨f,?_,?_⟩
  · intro x hx y hy e
    rw [fg x hx,fg y hy] at e
    exact congrArg Subtype.val (iso.2.2.1 e)
  intro x hx z
  rw [fg x hx,im]
  constructor
  · rintro ⟨y,ey,rfl⟩
    exact ⟨y.val,ey,fg _ y.property⟩
  · rintro ⟨y,ey,rfl⟩
    exact ⟨⟨y,nodeOf h ey⟩,ey,(fg _ (nodeOf h ey)).symm⟩

theorem actualRules (h : Shape A) (hc : Realization A c) : NatRules A (actual A c) := by
  intro x n
  have natmem (z : V) : z ∈ vn n ↔ ∃ k < n, vn k = z := by
    rw [vn, ZFSet.mem_range]
    exact ⟨fun ⟨k,e⟩ => ⟨k,k.isLt,e⟩,fun ⟨k,l,e⟩ => ⟨⟨k,l⟩,e⟩⟩
  constructor
  · rintro ⟨hx,eq⟩
    have mem (z : V) := hc.2 x hx z
    simp only [eq,natmem] at mem
    refine ⟨hx,fun y => ⟨fun e => ?_,?_⟩,?_⟩
    · obtain ⟨k,l,ek⟩ := (mem (c y)).mpr ⟨y,e,rfl⟩
      exact ⟨k,l,nodeOf h e,ek.symm⟩
    · rintro ⟨k,l,hy,ek⟩
      obtain ⟨t,et,eqt⟩ := (mem (vn k)).mp ⟨k,l,rfl⟩
      have : t = y := hc.1 (nodeOf h et) hy (eqt.trans ek.symm)
      exact this ▸ et
    · intro k l
      obtain ⟨y,ey,eqy⟩ := (mem (vn k)).mp ⟨k,l,rfl⟩
      exact ⟨y,ey,nodeOf h ey,eqy⟩
  · rintro ⟨hx,edges,cover⟩
    refine ⟨hx,ZFSet.ext fun z => ?_⟩
    rw [hc.2 x hx,natmem]
    constructor
    · rintro ⟨y,e,rfl⟩
      obtain ⟨k,l,_,eq⟩ := (edges y).mp e
      exact ⟨k,l,eq.symm⟩
    · rintro ⟨k,l,rfl⟩
      obtain ⟨y,e,_,eq⟩ := cover k l
      exact ⟨y,e,eq⟩

theorem uniqueNumbers {N M : Rel} (a : NatRules A N) (b : NatRules A M) : N = M := by
  funext x n
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    apply propext
    rw [a x n,b x n]
    have eq (y k : ℕ) (l : k < n) : N y k = M y k := ih k l y
    apply and_congr_right
    intro _
    apply and_congr
    · exact forall_congr' fun y => iff_congr Iff.rfl (exists_congr fun k => and_congr_right fun l => Iff.of_eq (eq y k l))
    · exact forall_congr' fun k => forall_congr' fun l => exists_congr fun y => and_congr Iff.rfl (Iff.of_eq (eq y k l))

theorem evalRules (P : RealCode) (i p v) :
    eval A P i p v ↔ truthStep A P (eval A P) i v p := by
  cases p <;> simp only [eval,truthStep]

theorem uniqueTruth {P : RealCode} {T : Table}
    (t : ∀ i p v, T i p v ↔ truthStep A P T i v p) : T = eval A P := by
  funext i p v
  induction p generalizing v <;> apply propext <;> rw [t] <;> clear t <;> simp only [truthStep,eval, *]

theorem bitsEqSets (h : Shape A) (hc : Realization A c) (r : RealCode) :
    byBits A (semantics A r c) = bySets A r c := by
  funext i x d
  apply propext
  unfold byBits bySets
  refine and_congr_right fun hx => and_congr_right fun _ => ?_
  let U := fun y => A.dom i y ∧ semantics A r c i d.1 (y :: d.2)
  have mem (z : V) : z ∈ subset A (semantics A r c) i d c ↔ ∃ y, U y ∧ c y = z := by
    rw [subset,ZFSet.mem_range]
    exact ⟨fun ⟨y,e⟩ => ⟨y,y.property,e⟩,fun ⟨y,l,e⟩ => ⟨⟨y,l⟩,e⟩⟩
  change (∀ y, A.edge y x ↔ U y) ↔ _
  constructor
  · intro a
    apply ZFSet.ext
    intro z
    simp only [hc.2 x hx,mem,a]
  · intro e y
    have eq := hc.2 x hx (c y)
    rw [e,mem] at eq
    have nd (z) (hz : U z) : A.node z := by
      obtain ⟨j,_,hj⟩ := hz.1
      exact ⟨j,hj⟩
    constructor
    · intro ey
      obtain ⟨t,ht,et⟩ := eq.mpr ⟨y,ey,rfl⟩
      have : t = y := hc.1 (nd _ ht) (nodeOf h ey) et
      exact this ▸ ht
    · intro hy
      obtain ⟨t,et,eqt⟩ := eq.mp ⟨y,hy,rfl⟩
      have : t = y := hc.1 (nodeOf h et) (nd _ hy) eqt
      exact this ▸ et

theorem successors (s : Segment A r c) : Successors A r c := by
  obtain ⟨h,_,hc,laws⟩ := s
  intro i hi z
  constructor
  · rintro ⟨x,hx,rfl⟩
    suffices ∃ d, bySets A r c i x d by
      obtain ⟨d,_,a,e⟩ := this
      exact ⟨d,a,e.symm⟩
    rcases hx with old | new
    · let d : Datum := (.mem 0 1,[x])
      rw [← bitsEqSets h hc]
      obtain ⟨j,lt,hj⟩ := old
      refine ⟨d,⟨j,hj⟩,?_,?_⟩
      · intro y hy
        have : y = x := List.mem_singleton.mp hy
        exact this.symm ▸ (show A.dom i x from ⟨j,lt,hj⟩)
      · intro y
        simp [d,semantics,eval,atom₂]
        intro e
        obtain ⟨k,kl,hk⟩ := h.lower _ _ _ hj e
        exact ⟨k,h.trans _ _ _ kl lt,hk⟩
    · obtain ⟨d,hd,_⟩ := laws.newData i x new
      exact ⟨d,hd⟩
  · rintro ⟨d,a,rfl⟩
    obtain ⟨x,hx,_,_,eq⟩ := laws.allData i hi d a
    exact ⟨x,hx,eq⟩

theorem sound : Expected.sound := by
  rintro r w ⟨⟨h,n,t,laws⟩,wf⟩
  obtain ⟨c,hc⟩ := collapse h wf
  have hn := uniqueNumbers n (actualRules h hc)
  rw [hn] at t
  have ht : table w = semantics (frame w) r c := uniqueTruth t
  rw [ht,bitsEqSets h hc] at laws
  have s : Segment (frame w) r c := ⟨h,wf,hc,laws⟩
  exact ⟨c,s,successors s,hn,ht⟩

def entries (B : Frame) (N : Rel) (T : Table) : Query → Prop
  | .stage i => B.stage i
  | .lt i j => B.lt i j
  | .born i x => B.born i x
  | .edge x y => B.edge x y
  | .before x y => B.before x y
  | .numeral x n => N x n
  | .sat i p v => T i p v

theorem complete : Expected.complete := by
  rintro B r c ⟨h,wf,hc,laws⟩
  let f := entries B (actual B c) (semantics B r c)
  let w : RealCode := fun n => ∃ q, Encodable.encode q = n ∧ f q
  have e : read w = f := by
    funext q
    apply propext
    exact ⟨fun ⟨p,hp,a⟩ => Encodable.encode_injective hp ▸ a, fun a => ⟨q,rfl,a⟩⟩
  have b : frame w = B := by rw [frame,e]; rfl
  have n : numbers w = actual B c := by unfold numbers; rw [e]; rfl
  have t : table w = semantics B r c := by unfold table; rw [e]; rfl
  refine ⟨w,?_,b,n,t⟩
  rw [valid,arithmetic,b,n,t,bitsEqSets h hc]
  exact ⟨⟨h,actualRules h hc,evalRules _,laws⟩,wf⟩

private def push {I : Type*} (a : I → ℕ) (L : I → I → Prop) : Rel :=
  fun m n => ∃ i j, a i = m ∧ a j = n ∧ L i j

private theorem pushAt {I : Type*} {a : I → ℕ} (ha : Function.Injective a)
    (L : I → I → Prop) (i j) : push a L (a i) (a j) ↔ L i j := by
  simp [push,ha.eq_iff]

private theorem pushWf {I : Type*} {a : I → ℕ} (ha : Function.Injective a)
    {L : I → I → Prop} (wf : WellFounded L) : WellFounded (push a L) := by
  have acc (i) : Acc (push a L) (a i) := by
    induction i using wf.induction with
    | h i ih =>
      constructor
      rintro _ ⟨j,k,rfl,e,l⟩
      exact ih j (ha e ▸ l)
  constructor
  intro n
  constructor
  rintro _ ⟨j,k,rfl,_,_⟩
  exact acc j

theorem external.{u,v} : Expected.external.{u,v} := by
  classical
  intro I X _ _ L b g R wf tr tot lim inj down dec
  obtain ⟨a,ha⟩ := exists_injective_nat I
  obtain ⟨e,he⟩ := exists_injective_nat X
  let c := Function.extend e g (fun _ => (∅ : V))
  have ce (x) : c (e x) = g x := he.extend_apply _ _ _
  let B : Frame := ⟨Set.range a,push a L,fun m n => ∃ x, a (b x) = m ∧ e x = n,
    fun m n => m ∈ Set.range e ∧ n ∈ Set.range e ∧ c m ∈ c n,push e R⟩
  have nodes : B.node = Set.range e := by
    funext n
    apply propext
    exact ⟨fun ⟨_,x,_,h⟩ => ⟨x,h⟩, fun ⟨x,h⟩ => ⟨_,x,rfl,h⟩⟩
  have hc : Realization B c := by
    constructor
    · rw [nodes]
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ eq
      rw [ce,ce] at eq
      exact congrArg e (inj eq)
    · rw [nodes]
      rintro _ ⟨x,rfl⟩ z
      constructor
      · intro hz
        rw [ce] at hz
        obtain ⟨y,rfl⟩ := down _ _ hz
        exact ⟨e y,⟨⟨y,rfl⟩,⟨x,rfl⟩,by rwa [ce,ce]⟩,ce y⟩
      · rintro ⟨y,hy,rfl⟩
        exact hy.2.2
  have lt := pushAt ha L
  have shape : Shape B := by
    constructor
    · rintro _ _ ⟨i,j,rfl,rfl,_⟩
      exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    · rintro _ ⟨i,j,rfl,eq,l⟩
      exact wf.irrefl.irrefl i (ha eq ▸ l)
    · rintro _ _ _ ⟨i,j,rfl,rfl,l⟩ ⟨k,m,eq,rfl,l'⟩
      exact (lt i m).mpr (tr i j m l (ha eq ▸ l'))
    · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
      exact (tot i j).imp (congrArg a) (Or.imp (lt i j).mpr (lt j i).mpr)
    · rintro _ ⟨i,rfl⟩
      obtain ⟨j,l⟩ := lim i
      exact ⟨a j,(lt i j).mpr l⟩
    · rintro _ _ ⟨x,rfl,rfl⟩
      exact ⟨b x,rfl⟩
    · rintro _ _ _ ⟨x,rfl,rfl⟩ ⟨y,rfl,eq⟩
      rw [he eq]
    · intro m n h
      rw [nodes]
      exact h.2.1
    · rintro _ _ _ ⟨y,rfl,rfl⟩ ⟨⟨x,rfl⟩,_,mem⟩
      rw [ce,ce] at mem
      exact ⟨_,(lt _ _).mpr (dec x y mem),x,rfl,rfl⟩
    · intro x y hx hy H
      apply hc.1 hx hy
      apply ZFSet.ext
      intro z
      simp only [hc.2 x hx,hc.2 y hy,H]
  have w := pushWf ha wf
  refine ⟨B,c,a,e,ha,he,shape,w,hc,rfl,nodes,lt,fun x => ⟨ce x,x,rfl,rfl⟩,
    ?_,pushAt he R,?_⟩
  · intro x y
    change (_ ∧ _ ∧ c (e x) ∈ c (e y)) ↔ _
    rw [ce,ce]
    exact ⟨fun h => h.2.2,fun h => ⟨⟨x,rfl⟩,⟨y,rfl⟩,h⟩⟩
  · intro r laws
    obtain ⟨code,hv,eq,_⟩ := complete B r c ⟨shape,w,hc,laws⟩
    exact ⟨code,hv,eq⟩

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open Encodable

private def leaf (n : ℕ) := Nat.pair 0 n
private def branch (a b : ℕ) := Nat.pair a.succ b
private def unary (i x : ℕ) := branch (leaf i) (branch x (leaf 0))
private def binary (i x y : ℕ) := branch (leaf i) (branch x (branch y (leaf 0)))

private abbrev Op := ℕ × ℕ × ℕ
private def baseF := F.pred 0
private def step (t : Op) (s : List F) : List F :=
  if t.1 = 0 then .eq t.2.1 t.2.2 :: s else
  if t.1 = 1 then .mem t.2.1 t.2.2 :: s else
  if t.1 = 2 then .pred t.2.1 :: s else
  if t.1 = 3 then .neg (s.getD 0 baseF) :: s.tail else
  if t.1 = 4 then .conj (s.getD 0 baseF) (s.getD 1 baseF) :: s.tail.tail else
  .ex (s.getD 0 baseF) :: s.tail

private def emit : F → List Op
  | .eq a b => [(0,a,b)]
  | .mem a b => [(1,a,b)]
  | .pred a => [(2,a,0)]
  | .neg p => (3,0,0) :: emit p
  | .conj p q => (4,0,0) :: (emit p ++ emit q)
  | .ex p => (5,0,0) :: emit p

private theorem runEmit (p : F) (s : List F) : (emit p).foldr step s = p :: s := by
  induction p generalizing s <;> simp only [emit,List.foldr_cons,List.foldr_nil,
    List.foldr_append, *] <;> rfl

private def machine (t : Op) (s : List ℕ) : List ℕ :=
  if t.1 = 0 then binary 0 (leaf t.2.1) (leaf t.2.2) :: s else
  if t.1 = 1 then binary 1 (leaf t.2.1) (leaf t.2.2) :: s else
  if t.1 = 2 then unary 2 (leaf t.2.1) :: s else
  if t.1 = 3 then unary 3 (s.getD 0 (encode baseF)) :: s.tail else
  if t.1 = 4 then binary 4 (s.getD 0 (encode baseF)) (s.getD 1 (encode baseF)) :: s.tail.tail else
  unary 5 (s.getD 0 (encode baseF)) :: s.tail

private theorem simStep (t : Op) (s : List F) :
    machine t (s.map encode) = (step t s).map encode := by
  unfold machine step
  simp only [apply_ite (List.map encode),List.map_cons,List.map_tail,List.getD_map]
  split_ifs <;> rfl

private theorem simRun (l : List Op) :
    l.foldr machine [] = (l.foldr step []).map encode := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [List.foldr_cons,List.foldr_cons,ih,simStep]

private theorem machinePR : Primrec₂ machine := by
  change Primrec (fun x : Op × List ℕ => machine x.1 x.2)
  have leafP {f : Op × List ℕ → ℕ} (h : Primrec f) : Primrec (fun x => leaf (f x)) :=
    Primrec₂.natPair.comp (Primrec.const 0) h
  have br {f g : Op × List ℕ → ℕ} (h : Primrec f) (k : Primrec g) :
      Primrec (fun x => branch (f x) (g x)) := Primrec₂.natPair.comp (Primrec.succ.comp h) k
  have un (i : ℕ) {f : Op × List ℕ → ℕ} (h : Primrec f) :
      Primrec (fun x => unary i (f x)) :=
    br (Primrec.const (leaf i)) (br h (Primrec.const (leaf 0)))
  have bi (i : ℕ) {f g : Op × List ℕ → ℕ} (h : Primrec f) (k : Primrec g) :
      Primrec (fun x => binary i (f x) (g x)) :=
    br (Primrec.const (leaf i)) (br h (br k (Primrec.const (leaf 0))))
  have tag (i : ℕ) : PrimrecPred (fun x : Op × List ℕ => x.1.1 = i) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const i)
  have a := leafP (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
  have b := leafP (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have v (i : ℕ) : Primrec (fun x : Op × List ℕ => x.2.getD i (encode baseF)) :=
    (Primrec.list_getD _).comp Primrec.snd (Primrec.const i)
  unfold machine
  exact Primrec.ite (tag 0) (Primrec.list_cons.comp (bi 0 a b) Primrec.snd) <|
    Primrec.ite (tag 1) (Primrec.list_cons.comp (bi 1 a b) Primrec.snd) <|
    Primrec.ite (tag 2) (Primrec.list_cons.comp (un 2 a) Primrec.snd) <|
    Primrec.ite (tag 3) (Primrec.list_cons.comp (un 3 (v 0)) (Primrec.list_tail.comp Primrec.snd)) <|
    Primrec.ite (tag 4) (Primrec.list_cons.comp (bi 4 (v 0) (v 1))
      (Primrec.list_tail.comp (Primrec.list_tail.comp Primrec.snd)))
      (Primrec.list_cons.comp (un 5 (v 0)) (Primrec.list_tail.comp Primrec.snd))

private theorem enumF : Enumerated F := by
  refine ⟨List Op,inferInstance,fun l => (l.foldr step []).getD 0 baseF,?_,?_⟩
  · intro p
    exact ⟨emit p,by dsimp only; rw [runEmit]; rfl⟩
  · have h : Primrec (fun l : List Op => l.foldr machine []) :=
      Primrec.list_foldr (h := fun _ p => machine p.1 p.2) Primrec.id (Primrec.const [])
        (Primrec.to₂ (machinePR.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))
    apply ((Primrec.list_getD (encode baseF)).comp h (Primrec.const 0)).of_eq
    intro l
    rw [simRun,List.getD_map]

variable {X Y Z : Type} [Encodable X] [Encodable Y] [Encodable Z]
private theorem enumPR (D : Type) [Primcodable D] : Enumerated D :=
  ⟨D,inferInstance,id,Function.surjective_id,Primrec.encode⟩

private theorem enumDatum : Enumerated Datum := by
  obtain ⟨D,inst,f,hf,h⟩ := enumF
  refine ⟨D × Env,inferInstance,fun x => (f x.1,x.2),?_,?_⟩
  · rintro ⟨p,v⟩
    obtain ⟨d,rfl⟩ := hf p
    exact ⟨(d,v),rfl⟩
  · exact Primrec₂.natPair.comp (h.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)

private theorem tId : Term (fun x : X => x) := ⟨id,Primrec.id,fun _ => rfl⟩
private theorem tFst {f : X → Y × Z} (h : Term f) : Term (fun x => (f x).1) := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨_,Primrec.fst.comp (Primrec.unpair.comp hg),fun x => ?_⟩
  dsimp only; rw [e]; cases f x; rw [encode_prod_val,Nat.unpair_pair]
private theorem tSnd {f : X → Y × Z} (h : Term f) : Term (fun x => (f x).2) := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨_,Primrec.snd.comp (Primrec.unpair.comp hg),fun x => ?_⟩
  dsimp only
  rw [e]
  cases f x
  rw [encode_prod_val,Nat.unpair_pair]
private theorem tEncode {f : X → Y} (h : Term f) : Term (fun x => encode (f x)) := h

private theorem tPR {B C : Type} [Primcodable B] [Primcodable C] [Inhabited B]
    {f : X → B} (k : B → C) (hk : Primrec k) (h : Term f) : Term (fun x => k (f x)) := by
  obtain ⟨g,hg,e⟩ := h
  refine ⟨_,Primrec.encode.comp (hk.comp (Primrec.option_getD_default.comp
    (Primrec.decode.comp hg))),fun x => ?_⟩
  simp only [e,encodek,Option.getD_some]

private theorem tPair {f : X → Y} {g : X → Z} (a : Term f) (b : Term g) :
    Term (fun x => (f x,g x)) := by
  obtain ⟨u,hu,e⟩ := a
  obtain ⟨v,hv,d⟩ := b
  exact ⟨_,Primrec₂.natPair.comp hu hv,fun x => by rw [e,d,encode_prod_val]⟩
private theorem tFeq {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => F.eq (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 0) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tFmem {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => F.mem (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 1) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tFpred {a : X → ℕ} (ha : Term a) :
    Term (fun x => F.pred (a x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 2) (branch (leaf (ga n)) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tFneg {a : X → F} (ha : Term a) :
    Term (fun x => F.neg (a x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 3) (branch (ga n) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tFconj {a : X → F} (ha : Term a) {b : X → F} (hb : Term b) :
    Term (fun x => F.conj (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 4) (branch (ga n) (branch (gb n) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tFex {a : X → F} (ha : Term a) :
    Term (fun x => F.ex (a x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 5) (branch (ga n) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tQuerystage {a : X → ℕ} (ha : Term a) :
    Term (fun x => Query.stage (a x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 0) (branch (leaf (ga n)) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tQuerylt {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Query.lt (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 1) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tQueryborn {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Query.born (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 2) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tQueryedge {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Query.edge (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 3) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tQuerybefore {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Query.before (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 4) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tQuerynumeral {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Query.numeral (a x) (b x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 5) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tQuerysat {a : X → ℕ} (ha : Term a) {b : X → F} (hb : Term b) {c : X → Env} (hc : Term c) :
    Term (fun x => Query.sat (a x) (b x) (c x) ) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  obtain ⟨gc,pc,ec⟩ := hc
  refine ⟨fun n => branch (leaf 6) (branch (leaf (ga n)) (branch (leaf (gb n)) (branch (leaf (gc n)) (leaf 0)))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb, ec]; rfl


private theorem tGet {a : X → Env} {b : X → ℕ} (ha : Term a) (hb : Term b) :
    Term (fun x => (a x)[b x]?) :=
  tPR (fun y : Env × ℕ => y.1[y.2]?) Primrec.list_getElem? (tPair ha hb)
private theorem tSome {a : X → ℕ} (ha : Term a) : Term (fun x => some (a x)) :=
  tPR some Primrec.option_some ha
private theorem tCons {a : X → ℕ} {b : X → Env} (ha : Term a) (hb : Term b) :
    Term (fun x => a x :: b x) :=
  tPR (fun y : ℕ × Env => y.1 :: y.2) Primrec.list_cons (tPair ha hb)
private theorem tAppend {a b : X → Env} (ha : Term a) (hb : Term b) :
    Term (fun x => a x ++ b x) :=
  tPR (fun y : Env × Env => y.1 ++ y.2) Primrec.list_append (tPair ha hb)
private theorem tLen {a : X → Env} (ha : Term a) : Term (fun x => (a x).length) :=
  tPR List.length Primrec.list_length ha

local macro "checkAr" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumF | exact enumDatum | exact enumPR ℕ | exact enumPR Env
      | exact tId | apply tFst | apply tSnd | apply tGet | apply tSome | apply tCons
      | apply tAppend | apply tLen | apply tEncode
      | apply tQuerysat | apply tQuerystage | apply tQuerylt | apply tQueryedge
      | apply tQueryborn | apply tQuerybefore | apply tQuerynumeral
      | apply tFeq | apply tFmem | apply tFpred | apply tFneg | apply tFconj | apply tFex)

private theorem lexBits (R : Rel) (l m : Env) :
    List.Lex R l m ↔
    (∃ a t, m = l ++ a :: t) ∨
    ∃ s a b t u, l = s ++ a :: t ∧ m = s ++ b :: u ∧ R a b := by
  constructor
  · intro h
    induction h with
    | nil => exact .inl ⟨_,_,rfl⟩
    | rel h => exact .inr ⟨[],_,_,_,_,rfl,rfl,h⟩
    | @cons a l m _ ih =>
      rcases ih with ⟨b,t,rfl⟩ | ⟨s,b,c,t,u,rfl,rfl,h⟩
      · exact .inl ⟨b,t,rfl⟩
      · exact .inr ⟨a :: s,b,c,t,u,rfl,rfl,h⟩
  · rintro (⟨a,t,rfl⟩ | ⟨s,a,b,t,u,rfl,rfl,h⟩)
    · simpa using List.Lex.append_left R (List.Lex.nil (a := a) (l := t)) l
    · exact List.Lex.append_left R (.rel h) s

private theorem splitF (p : F → Prop) :
    (∀ a, p a) ↔ (∀ a b, p (.eq a b)) ∧ (∀ a b, p (.mem a b)) ∧
      (∀ a, p (.pred a)) ∧ (∀ a, p (.neg a)) ∧ (∀ a b, p (.conj a b)) ∧
      (∀ a, p (.ex a)) := by
  constructor
  · exact fun h => ⟨fun _ _ => h _,fun _ _ => h _,fun _ => h _,fun _ => h _,fun _ _ => h _,fun _ => h _⟩
  · rintro ⟨a,b,c,d,e,f⟩ x
    cases x <;> first | apply a | apply b | apply c | apply d | apply e | apply f

set_option maxHeartbeats 3000000 in
private theorem arTruth : Ar (fun r w (_ : ℕ) => ∀ i p v,
    table w i p v ↔ truthStep (frame w) (trace r (numbers w)) (table w) i v p) := by
  have split (r w : RealCode) (i : ℕ) := splitF (fun p => ∀ v,
    table w i p v ↔ truthStep (frame w) (trace r (numbers w)) (table w) i v p)
  simp only [split]
  simp only [truthStep,atom₁,atom₂,trace,Frame.dom,table,numbers,frame,read]
  checkAr

set_option maxHeartbeats 1000000 in
private theorem arNat : Ar (fun _ w (_ : ℕ) => NatRules (frame w) (numbers w)) := by
  simp only [NatRules,Frame.node,numbers,frame,read]
  checkAr

private theorem unpackShape (A : Frame) : Shape A ↔
    (∀ i j, A.lt i j → A.stage i ∧ A.stage j) ∧
    (∀ i, ¬ A.lt i i) ∧
    (∀ i j k, A.lt i j → A.lt j k → A.lt i k) ∧
    (∀ i j, A.stage i → A.stage j → i = j ∨ A.lt i j ∨ A.lt j i) ∧
    (∀ i, A.stage i → ∃ j, A.lt i j) ∧
    (∀ i x, A.born i x → A.stage i) ∧
    (∀ i j x, A.born i x → A.born j x → i = j) ∧
    (∀ x y, A.edge x y → A.node y) ∧
    (∀ i x y, A.born i y → A.edge x y → A.dom i x) ∧
    (∀ x y, A.node x → A.node y → (∀ z, A.edge z x ↔ A.edge z y) → x = y) := by
  constructor <;> rintro ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ <;> exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩

private theorem unpackRecursionLaws (A : Frame) (D : Defines) : RecursionLaws A D ↔
    (∀ i, A.stage i → ∀ d, allowed A i d → ∃ x, (A.dom i x ∨ A.born i x) ∧ D i x d) ∧
    (∀ i x, A.born i x → ∃ d, least A D i x d) ∧
    (∀ i j x y, A.born i x → A.born j y → (A.before x y ↔ A.lt i j ∨ (i = j ∧ ∃ d e, least A D i x d ∧ least A D j y e ∧ earlier A d e))) := by
  constructor <;> rintro ⟨h0,h1,h2⟩ <;> exact ⟨h0,h1,h2⟩

set_option maxHeartbeats 3000000 in
private theorem arShape : Ar (fun _ w (_ : ℕ) => Shape (frame w)) := by
  simp only [unpackShape,Frame.dom,Frame.node,frame,read]
  checkAr

set_option maxHeartbeats 6000000 in
private theorem arRec : Ar (fun _ w (_ : ℕ) => RecursionLaws (frame w) (byBits (frame w) (table w))) := by
  simp only [unpackRecursionLaws,least,byBits,allowed,earlier,lexBits,List.mem_iff_append,
    Frame.dom,Frame.node,table,frame,read]
  checkAr

theorem complexity : Expected.complexity := Ar.and arShape (Ar.and arNat (Ar.and arTruth arRec))
end PC2D1.FND06.LevelCertificates

universe u
namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Codes.Grid
open PC2D1.FND06.Constructible
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private levelReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {P : Programs} {D : Machine E o}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u5" x:max => some (some (some (some (some x))))

private abbrev Slots := Option (Option (Option (Option (Option (Fin 4)))))
private theorem matrix (C : Context D P) (m f k : M) (R : M → M → Prop)
    (p : Form Slots)
    (hp : ∀ v : Slots → M, v (u5 3) = k →
      (Core.satisfies E p v ↔ R (v v3) (v v2))) : MatrixCode D m f R := by
  let Fm : Form (Option (Fin 4)) := Core.bex (some 0) (Core.bex (some (some 0))
    (Core.bex (some (some (some 1))) (Core.bex (some (some (some (some 1))))
      (p ⊓ Core.eval (u5 2) v3 v1 ⊓ Core.eval (u5 2) v2 v0 ⊓
        paired P (u5 1) v1 v0 v4))))
  let B := fun z => ∃ x y, E x m ∧ E y m ∧ R x y ∧
    ∃ a b : Num E o, graphValue E f x a.val ∧ graphValue E f y b.val ∧
      z = (D.ops.pair a b).val
  have test (z) : Core.satisfies E Fm (fun i => i.elim z ![m,o,f,k]) ↔ B z := by
    simp only [Fm,sat_bex,sat_inf,sat_eval,Option.elim]
    let env := fun x y a b (i : Slots) => i.elim b (fun j => j.elim a (fun l =>
      l.elim y (fun d => d.elim x (fun e => e.elim z ![m,o,f,k]))))
    have pairTest (x y) (a b : Num E o) :
        Core.satisfies E (paired P (u5 1) v1 v0 v4) (env x y a.val b.val) ↔
        z = (D.ops.pair a b).val :=
      (call_clause (env x y a.val b.val) .pair (u5 1) v1 v0 v1 v4).trans (C.R .pair a b a z)
    constructor
    · rintro ⟨x,hx,y,hy,a,ha,b,hb,⟨⟨h,g⟩,l⟩,t⟩
      refine ⟨x,y,hx,hy,(hp (env x y a b) rfl).mp h,⟨a,ha⟩,⟨b,hb⟩,g,l,?_⟩
      exact (pairTest x y ⟨a,ha⟩ ⟨b,hb⟩).mp t
    · rintro ⟨x,y,hx,hy,h,a,b,g,l,t⟩
      refine ⟨x,hx,y,hy,a.val,a.property,b.val,b.property,⟨⟨(hp (env x y a.val b.val) rfl).mpr h,g⟩,l⟩,?_⟩
      exact (pairTest x y a b).mpr t
  obtain ⟨w,hw⟩ := cut C.H o B Fm ![m,o,f,k] test
  refine ⟨w,fun x h => ((hw x).mp h).1, fun z => (hw z).trans ?_⟩
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨_,_,_,_,_,a,b,_,_,rfl⟩ := h
  exact (D.ops.pair a b).property

private theorem diagram (C : Context D P) {r i m : M} {q c : Form (Fin 3)}
    (W : Laws E P true r q c) (hm : level E P false true r i m)
    (small : injectsInto E m o) : LevelDiagram P D r i m c := by
  have L := hierarchyLaws C false true r
  obtain ⟨oi,_,_,sub,_,height⟩ := L.2.1 i m hm
  obtain ⟨s,hs,_⟩ := W.1 i oi
  obtain ⟨f,hf,ran,inj⟩ := small
  refine ⟨f,hf,ran,inj, matrix C m f r _ (Core.eq v3 v2) (fun v _ => sat_eq _ _ _),
    matrix C m f r _ (Core.mem v3 v2) (fun v _ => memClause E v v3 v2),
    matrix C m f r _ (Core.mem v3 (u5 3)) ?_,matrix C m f i _ (Core.mem v3 (u5 3)) ?_,
    matrix C m f r _ (stage P (param false (u5 3)) (param true (u5 3)) v3 v2) ?_,?_,?_⟩
  · intro v h
    rw [← h]; rfl
  · intro v h
    rw [← h]; rfl
  · intro v h
    rw [levelReal C v false true (u5 3) v3 v2,h]
  · obtain ⟨w,sw,hw⟩ := matrix C m f s (graphValue E s) (Core.eval (u5 3) v3 v2)
      (by intro v h; rw [sat_eval,h])
    refine ⟨w,sw,fun z => (hw z).trans (exists_congr fun x => exists_congr fun y =>
      and_congr_right fun _ => and_congr_right fun hy => and_congr ?_ Iff.rfl)⟩
    exact (W.2.2.2.1 i m s hm hs y hy x).symm
  · intro j hj
    obtain ⟨n,hn,_⟩ := L.1 j (ordMember oi hj)
    exact ⟨((height rfl j).mp hj).1,n,(sub j n hj hn).2.1,hn⟩

theorem diagrams : Expected.diagrams.{u} := by
  obtain ⟨P,T,q,c,hT,H⟩ := CountableLevels.countableLevels.{u}
  refine ⟨P,q,c,?_⟩
  intro M _ E Z o ho r hr
  obtain ⟨ag,H'⟩ := H E Z
  obtain ⟨K,_,_,inst,w,a,hw,ha,cl⟩ := H' o ho r hr
  let S := relativeL E P r
  let I := sub E S
  have ZI : modelsZF I := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  obtain ⟨b,hb,_,_,⟨_,_,_,_,D,hD,_⟩,_⟩ := ag S K.1 (fun σ h => ZI σ (hT h))
  have eq : b = w := (extensionalitySemantics I).mp (ZI _ (by simp [memZF])) _ _ fun x =>
    ⟨hb.2 w cl.1.1 x,cl.1.2 b hb.1 x⟩
  subst b
  refine ⟨K,inst,w,a,hw,ha,cl,D,hD.1,hD.2.1,?_⟩
  intro i m hm hi
  exact diagram ⟨ZI,cl.1,hD.1,hD.2.1⟩ cl.2.2.2.1 hm (cl.2.2.2.2.1.1 i m hm hi)

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
open private graphExt extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {P : Programs} {D : Machine E o}

private theorem standard (C : Context D P) (wf : FoundedOn E o) :
    Function.Surjective D.ops.num ∧ ∀ n : Num E o, Finite (Members E n.val) := by
  have h (n : Num E o) : (∃ k, D.ops.num k = n) ∧ Set.Finite {x | E x n.val} := by
    induction n using WellFounded.induction wf with
    | h n ih =>
      rcases (omegaOrder E C.H o C.ho).2 n.val n.property |>.2.2.1 with hn | ⟨i,hi,next⟩
      · refine ⟨⟨0,Subtype.ext (extSet C.H fun x => iff_of_false (C.Lw.empty x) (hn x))⟩,?_⟩
        exact Set.finite_empty.subset fun x hx => (hn x hx).elim
      · let t : Num E o := ⟨i,hi⟩
        obtain ⟨⟨k,hk⟩,fin⟩ := ih t ((next i).mpr (.inr rfl))
        refine ⟨⟨k+1,?_⟩,(fin.insert i).subset ?_⟩
        · change D.ops.succ (D.ops.num k) = n
          rw [hk]
          exact Subtype.ext (extSet C.H fun x => (C.Lw.next t x).trans (next x).symm)
        · intro x hx
          exact ((next x).mp hx).symm
  exact ⟨fun n => (h n).1, fun n => (h n).2.to_subtype⟩

private theorem tuples (H : modelsZF E) {n m : M} [Finite (Members E n)]
    [Countable (Members E m)] : Countable {t // finiteSeq E m n t} := by
  classical
  let T := {t // finiteSeq E m n t}
  have ex (t : T) (i : Members E n) := (t.property.1.1.2 i.val i.property).exists
  let val : T → Members E n → Members E m := fun t i =>
    ⟨(ex t i).choose,t.property.2 _ _ (ex t i).choose_spec⟩
  have spec (t : T) (i : Members E n) (x) :
      graphValue E t.val i.val x ↔ (val t i).val = x :=
    ⟨fun h => (t.property.1.1.2 _ i.property).unique (ex t i).choose_spec h,
     fun h => h ▸ (show graphValue E t.val i.val (val t i).val from (ex t i).choose_spec)⟩
  apply Function.Injective.countable (f := val)
  intro s t eq
  apply Subtype.ext
  apply graphExt H s.property.1 t.property.1
  intro i y
  by_cases hi : E i n
  · exact (spec s ⟨i,hi⟩ y).trans (by rw [eq]; exact (spec t ⟨i,hi⟩ y).symm)
  · exact iff_of_false (fun g => hi ((s.property.1.1.1 i).mpr ⟨y,g⟩))
      (fun g => hi ((t.property.1.1.1 i).mpr ⟨y,g⟩))

private theorem countStep (C : Context D P) (wf : FoundedOn E o)
    {r m n : M} (op : Core.Constructible.operation E P true r m n)
    (small : Countable (Members E m)) : Countable (Members E n) := by
  classical
  by_cases z : voidSet E m
  · obtain ⟨_,s⟩ := ((opNormal C true r m n).mp op).resolve_right (fun h => h.1 z)
    exact Set.Subsingleton.countable (s := {x | E x n})
      fun x hx y hy => ((s x).mp hx).trans ((s y).mp hy).symm
  have std := standard C wf
  let : Countable (Num E o) := std.1.countable
  let : ∀ k : Num E o, Finite (Members E k.val) := std.2
  let : ∀ k : Num E o, Countable {t // finiteSeq E m k.val t} := fun k => tuples C.H
  let A := Num E o × (Σ k : Num E o, {t // finiteSeq E m k.val t})
  let data := fun d : A => Presentation.mk d.1.val d.2.1.val d.2.2.val
  let s := fun d : A => {x | Presents E P true r m x (data d)}
  have hs (d : A) : (s d).Countable :=
    Set.Subsingleton.countable fun _ h _ g => presentsUnique C h g
  refine Set.Countable.mono ?_ (Set.countable_iUnion hs)
  intro x hx
  obtain ⟨p,hp⟩ := hasPresentation C op z hx
  obtain ⟨hc,hk,ht⟩ := Canonical.bounds C hp
  exact Set.mem_iUnion.mpr ⟨(⟨p.code,hc⟩,⟨⟨p.arity,hk⟩,⟨p.tuple,ht⟩⟩),hp⟩

private theorem countLevel (C : Context D P) (wf : FoundedOn E o)
    {r i m : M} (hm : level E P false true r i m) (wi : FoundedOn E i)
    (ci : Countable (Members E i)) : Countable (Members E m) := by
  classical
  have L := hierarchyLaws C false true r
  let Good := fun j => ∀ n, level E P false true r j n → Countable (Members E n)
  have step (j) (small : Countable (Members E j)) (ih : ∀ k, E k j → Good k) : Good j := by
    intro n hn
    obtain ⟨oj,_,zero,sub,lim,_⟩ := L.2.1 j n hn
    by_cases hz : voidSet E j
    · have z : voidSet E n := zero hz
      exact (Set.countable_empty (α := M)).mono fun x hx => (z x hx).elim
    by_cases succ : ∃ k, nextSet E k j
    · obtain ⟨k,hk⟩ := succ
      have kj := (hk k).mpr (.inr rfl)
      obtain ⟨a,ha,_⟩ := L.1 k (ordMember oj kj)
      exact countStep C wf ((sub k a kj ha).2.2 hk) (ih k kj a ha)
    have ex (k : Members E j) := L.1 k.val (ordMember oj k.property)
    let s := fun k : Members E j => {x | E x (ex k).choose}
    have hs (k : Members E j) : (s k).Countable :=
      ih k.val k.property _ (ex k).choose_spec.1
    refine Set.Countable.mono ?_ (Set.countable_iUnion hs)
    intro x hx
    obtain ⟨k,hk,a,ha,hx⟩ := (lim ⟨hz,succ⟩ x).mp hx
    exact Set.mem_iUnion.mpr ⟨⟨k,hk⟩,show E x (ex ⟨k,hk⟩).choose from
      (ex ⟨k,hk⟩).choose_spec.2 a ha ▸ hx⟩
  have oi := (L.2.1 i m hm).1
  have aux (j : Members E i) : Good j.val := by
    induction j using WellFounded.induction wi with
    | h j ih =>
      apply step
      · exact Set.Countable.mono (show {x | E x j.val} ⊆ {x | E x i} from
          fun x hx => oi.1 j.val j.property x hx) ci
      · intro k hk
        exact ih ⟨k,oi.1 _ j.property k hk⟩ hk
  exact step i ci (fun k hk => aux ⟨k,hk⟩) m hm

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Canonical Core.Constructible Core.Omega Core.Truth Codes

theorem ambient : Expected.ambient.{u} := by
  classical
  intro M inst E o D P Z ho laws rep wf
  have C : Context D P := ⟨Z,ho,laws,rep⟩
  refine ⟨(standard C wf).1,?_⟩
  intro r i m hm wi ci
  have cm := countLevel C wf hm wi ci
  refine ⟨cm,?_⟩
  intro c
  obtain ⟨e,he⟩ := exists_injective_nat (Members E m)
  let d := Function.extend e Subtype.val (fun _ => Classical.choice inst)
  have de (x) : d (e x) = x.val := he.extend_apply _ _ _
  let bits : Row → Prop
    | .domain k => k ∈ Set.range e
    | .edge x y => E (d x) (d y)
    | .predicate x => E (d x) r
    | .indexOf j => E (d j) i
    | .levelAt j n => level E P false true r (d j) (d n)
    | .before x y => At E true r c (d x) (d y)
    | .sectionAt n x k v => ∃ t, Presents E P true r (d n) (d x)
        ⟨(D.ops.num k).val,(D.ops.num v.length).val,t⟩ ∧
        ∀ l : Fin v.length, ∃ y, e y = v[l] ∧ graphValue E t (D.ops.num l.val).val y.val
  let w : RealCode := fun z => ∃ q, Encodable.encode q = z ∧ bits q
  have hw (q : Row) : w (Encodable.encode q) ↔ bits q :=
    ⟨fun ⟨p,hp,h⟩ => Encodable.encode_injective hp ▸ h,fun h => ⟨q,rfl,h⟩⟩
  refine ⟨e,w,he,?_⟩
  simp only [hw,bits,de,iff_self,implies_true,and_self]

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Canonical Core.Constructible Core.Omega Core.Truth Codes

theorem presentations : Expected.presentations.{u} := by
  classical
  intro M inst E o D P Z ho laws rep wf r n m sub e inj
  have C : Context D P := ⟨Z,ho,laws,rep⟩
  have st := (standard C wf).1
  constructor
  · intro x p hp
    obtain ⟨hc,hk,ht⟩ := Canonical.bounds C hp
    obtain ⟨k,ek⟩ := st ⟨p.code,hc⟩
    obtain ⟨a,ea⟩ := st ⟨p.arity,hk⟩
    have ar : p.arity = (D.ops.num a).val := congrArg Subtype.val ea.symm
    have entry (i : Fin a) : ∃ y : Members E m,
        graphValue E p.tuple (D.ops.num i.val).val y.val := by
      have hi := (laws.lt_num i.val a).mpr i.isLt
      rw [← ar] at hi
      obtain ⟨z,hz,_⟩ := ht.1.1.2 _ hi
      exact ⟨⟨z,sub z (ht.2 _ _ hz)⟩,hz⟩
    let v := List.ofFn fun i => e (entry i).choose
    have len : v.length = a := List.length_ofFn
    refine ⟨k,v,congrArg Subtype.val ek.symm,by rw [len,ar],?_⟩
    intro i
    let j : Fin a := ⟨i.val,len ▸ i.isLt⟩
    exact ⟨(entry j).choose,by simp [v,j],(entry j).choose_spec⟩
  intro s R rel x y p q k v l w hp hq pv qw
  have below {a : ℕ} {z : M} (hz : E z (D.ops.num a).val) :
      ∃ i : ℕ, i < a ∧ (D.ops.num i).val = z := by
    have zo := (omegaOrder E Z o ho).1 _ (D.ops.num a).property z hz
    obtain ⟨i,hi⟩ := st ⟨z,zo⟩
    have eq : (D.ops.num i).val = z := congrArg Subtype.val hi
    exact ⟨i,(laws.lt_num _ _).mp (eq.symm ▸ hz),eq⟩
  have entries {t u d b} (pt : Presents E P true r n u t) (h : Coordinates D e t d b)
      (i : ℕ) (hi : i < b.length) :
      ∃ z : Members E m, e z = b[i] ∧
        ∀ a, graphValue E t.tuple (D.ops.num i).val a ↔ z.val = a := by
    obtain ⟨z,hz,g⟩ := h.2.2 ⟨i,hi⟩
    have pos : E (D.ops.num i).val t.arity := by
      rw [h.2.1]
      exact (laws.lt_num _ _).mpr hi
    have fn := (Canonical.bounds C pt).2.2.1.1.2 _ pos
    exact ⟨z,hz,fun a => ⟨fun ga => fn.unique g ga, fun h => h ▸ g⟩⟩
  unfold Earlier precedes
  rw [pv.1,qw.1,pv.2.1,qw.2.1,laws.lt_num,laws.lt_num,Subtype.val_inj,Subtype.val_inj,
    laws.inject.eq_iff,laws.inject.eq_iff]
  refine or_congr Iff.rfl (and_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun len => ?_)))
  have same (j : ℕ) (a : j < v.length) (b : j < w.length) :
      (∀ z, graphValue E p.tuple (D.ops.num j).val z ↔
        graphValue E q.tuple (D.ops.num j).val z) ↔ v[j] = w[j] := by
    obtain ⟨u,hu,gu⟩ := entries hp pv j a
    obtain ⟨t,ht,gt⟩ := entries hq qw j b
    rw [← hu,← ht,inj.eq_iff,← Subtype.val_inj]
    exact ⟨fun h => (gu _).mp ((h _).mpr ((gt _).mpr rfl)),
      fun h z => by rw [gu,gt,h]⟩
  constructor
  · rintro ⟨z,hz,ag,a,b,ga,gb,h⟩
    obtain ⟨i,iv,rfl⟩ := below hz
    have iw : i < w.length := len ▸ iv
    obtain ⟨u,hu,gu⟩ := entries hp pv i iv
    obtain ⟨t,ht,gt⟩ := entries hq qw i iw
    refine ⟨i,iv,iw,fun j hj => (same j _ _).mp (ag _ ((laws.lt_num j i).mpr hj)),?_⟩
    rw [← hu,← ht,rel,(gu a).mp ga,(gt b).mp gb]
    exact h
  · rintro ⟨i,iv,iw,ag,h⟩
    obtain ⟨u,hu,gu⟩ := entries hp pv i iv
    obtain ⟨t,ht,gt⟩ := entries hq qw i iw
    rw [← hu,← ht,rel] at h
    refine ⟨_,(laws.lt_num i _).mpr iv,?_,_,_,(gu _).mpr rfl,(gt _).mpr rfl,h⟩
    intro z hz
    obtain ⟨j,hj,rfl⟩ := below hz
    exact (same j (hj.trans iv) (hj.trans iw)).mpr (ag j hj)

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates.Internal
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Codes.Grid
open PC2D1.FND06.Constructible
open private cut from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private levelReal edgesSpec padSpec satSpec exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private LevelCount.omegaInitial from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.LevelSizes

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {P : Programs} {D : Machine E o} {α : Type}

local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)
local notation "v3" => some (some (some none))
local notation "v4" => some (some (some (some none)))
local notation "u1" x:max => some (x)
local notation "u2" x:max => some (some (x))
local notation "u3" x:max => some (some (some (x)))
local notation "u5" x:max => some (some (some (some (some (x)))))

private def unpack (P : Programs) (w z : α) (p : Form (Option (Option α))) : Form α :=
  Core.bex w (Core.bex (some w) (paired P (u2 w) v1 v0 (u2 z) ⊓ p))

private def push2 (v : α → M) (a b : M) (x : Option (Option α)) :=
  x.elim b (fun i => i.elim a v)

private theorem unpackSpec (C : Context D P) (v : α → M) (w z : α)
    (p : Form (Option (Option α))) (a b : Num E o) (hw : v w = o)
    (hz : v z = (D.ops.pair a b).val) :
    Core.satisfies E (unpack P w z p) v ↔ Core.satisfies E p (push2 v a.val b.val) := by
  have test (x y : Num E o) :
      Core.satisfies E (paired P (u2 w) v1 v0 (u2 z)) (push2 v x.val y.val) ↔
      D.ops.pair a b = D.ops.pair x y := by
    unfold paired
    change Core.satisfies E (call P .pair _ _ _ _ _) _ ↔ _
    rw [call_clause]
    simp only [push2,Option.elim,hw,hz]
    exact (C.R .pair x y x _).trans Subtype.val_inj
  simp only [unpack,sat_bex,sat_inf,Option.elim,hw]
  constructor
  · rintro ⟨x,hx,y,hy,h,g⟩
    have eq := (test ⟨x,hx⟩ ⟨y,hy⟩).mp h
    have ex := congrArg D.ops.left eq
    have ey := congrArg D.ops.right eq
    rw [C.Lw.fst,C.Lw.fst] at ex
    rw [C.Lw.snd,C.Lw.snd] at ey
    rw [ex,ey]
    exact g
  · exact fun h => ⟨_,a.property,_,b.property,(test a b).mpr rfl,h⟩

private def hitForm (P : Programs) (w z r n x c k t : α) : Form α :=
  Core.exist (Core.exist (Core.exist (
    membershipEdges (u3 n) v2 ⊓ (slice (u3 r) (u3 n) v1 ⊓
    (padded (u3 w) (u3 z) (u3 n) (u3 k) (u3 t) (u3 x) v0 ⊓
      satisfaction P true (u3 n) v2 v1 (u3 c) v0)))))

private theorem nodeMemClause (v : α → M) (x y : α) : Core.satisfies E (Core.mem x y) v ↔ E (v x) (v y) := Iff.rfl

private theorem hitSpec (C : Context D P) (v : α → M) (w z r n x c k t : α) :
    Core.satisfies E (hitForm P w z r n x c k t) v ↔
      Hit E P (v w) (v z) (v r) (v n) (v x) (v c) (v k) (v t) := by
  simp only [hitForm,Hit,sat_ex,sat_inf,edgesSpec,slice,exactSpec,nodeMemClause,
    padSpec C,satSpec C,Option.elim]
  rfl

private def entryForm (P : Programs) (q ord : Form (Fin 3))
    (w z r i f g tag a b c k t : α) : Form α :=
  (Core.numeral 0 tag ⊓ Core.exist (Core.eval (u1 f) v0 (u1 a))) ⊔
  (Core.numeral 1 tag ⊓ Core.exist (Core.exist (Core.eval (u2 f) v1 (u2 a) ⊓
    Core.eval (u2 f) v0 (u2 b) ⊓ Core.mem v1 v0))) ⊔
  (Core.numeral 2 tag ⊓ Core.exist (Core.eval (u1 f) v0 (u1 a) ⊓ Core.mem v0 (u1 i))) ⊔
  (Core.numeral 3 tag ⊓ Core.exist (Core.eval (u1 f) v0 (u1 a) ⊓ Core.mem v0 (u1 r))) ⊔
  (Core.numeral 4 tag ⊓ Core.eval f c a) ⊔
  (Core.numeral 5 tag ⊓ Core.exist (Core.exist (Core.eval (u2 f) v1 (u2 a) ⊓
    Core.eval (u2 f) v0 (u2 b) ⊓ stage P (param false (u2 r)) (param true (u2 r)) v1 v0))) ⊔
  (Core.numeral 6 tag ⊓ Core.exist (Core.exist (Core.eval (u2 f) v1 (u2 a) ⊓
    Core.eval (u2 f) v0 (u2 b) ⊓ atForm true ord (u2 r) v1 v0))) ⊔
  (Core.numeral 7 tag ⊓ Core.exist (Core.eval (u1 g) v0 (u1 t) ⊓ Core.functionGraph v0 (u1 k))) ⊔
  (Core.numeral 8 tag ⊓ Core.exist (Core.exist (Core.eval (u2 g) v1 (u2 t) ⊓
    Core.eval (u2 f) v0 (u2 b) ⊓ Core.eval v1 (u2 c) v0))) ⊔
  (Core.numeral 9 tag ⊓ Core.exist (Core.exist (Core.exist (Core.eval (u3 f) v2 (u3 a) ⊓
    Core.eval (u3 f) v1 (u3 b) ⊓ Core.eval (u3 g) v0 (u3 t) ⊓
    hitForm P (u3 w) (u3 z) (u3 r) v2 v1 (u3 c) (u3 k) v0)))) ⊔
  (Core.numeral 10 tag ⊓ Core.exist (Core.exist (Core.exist (Core.eval (u3 f) v2 (u3 a) ⊓
    Core.eval (u3 f) v1 (u3 b) ⊓ Core.eval (u3 g) v0 (u3 t) ⊓
    presentForm P true (u3 r) v2 v1 (u3 c) (u3 k) v0)))) ⊔
  (Core.numeral 11 tag ⊓ Core.exist (Core.exist (Core.exist (Core.exist (Core.exist (
    Core.eval (u5 f) v4 (u5 a) ⊓ Core.eval (u5 f) v3 (u5 b) ⊓ Core.eval (u5 g) v2 (u5 t) ⊓
    Core.mem v1 (u5 i) ⊓ stage P (param false (u5 r)) (param true (u5 r)) v1 v4 ⊓
    atForm true q (u5 r) v1 v0 ⊓ leastForm P true (u5 r) v4 v0 v3 (u5 c) (u5 k) v2))))))

private theorem graphClause (v : α → M) (f n : α) :
    Core.satisfies E (Core.functionGraph f n) v ↔ graphOn E (v f) (v n) :=
  (graphFormulas E v f n n).2.2.1

set_option maxHeartbeats 900000 in
private theorem entrySpec (C : Context D P) (v : α → M) (q ord : Form (Fin 3))
    (w z r i f g tag a b c k t : α) (hw : v w = o) (hz : v z = D.ops.zero.val) :
    Core.satisfies E (entryForm P q ord w z r i f g tag a b c k t) v ↔
      Entry D P q ord (v r) (v i) (v f) (v g) (v tag) (v a) (v b) (v c) (v k) (v t) := by
  simp only [entryForm,Entry,sat_or,sat_inf,sat_ex,numSpec C,sat_eval,nodeMemClause,
    graphClause,levelReal C,Canonical.atSpec,hitSpec C,presentSpec,leastSpec,
    Option.elim,hw,hz,and_assoc,or_assoc]


local notation "v5" => u5 v0
local notation "v7" => u2 v5
local notation "v9" => u2 v7
local notation "u7" x:max => u2 (u5 x)
local notation "u9" x:max => u2 (u7 x)
local notation "u11" x:max => u2 (u9 x)

private def recordForm (P : Programs) (q ord : Form (Fin 3)) : Form (Option (Fin 6)) :=
  unpack P (u1 0) v0 (unpack P (u3 0) v0 (unpack P (u5 0) v0
    (unpack P (u7 0) v0 (unpack P (u9 0) v0
      (entryForm P q ord (u11 0) (u11 1) (u11 2) (u11 3) (u11 4) (u11 5)
        v9 v7 v5 v3 v1 v0)))))

set_option maxHeartbeats 1200000 in
private theorem recordSpec (C : Context D P) (q ord : Form (Fin 3)) (r i f g : M)
    (tag a b c k t : Num E o) :
    Core.satisfies E (recordForm P q ord)
        (fun j => j.elim (address D tag a b c k t).val ![o,D.ops.zero.val,r,i,f,g]) ↔
      Entry D P q ord r i f g tag.val a.val b.val c.val k.val t.val := by
  unfold recordForm
  rw [unpackSpec C _ _ _ _ tag (D.ops.pair a (D.ops.pair b (D.ops.pair c (D.ops.pair k t)))) rfl rfl]
  rw [unpackSpec C _ _ _ _ a (D.ops.pair b (D.ops.pair c (D.ops.pair k t))) rfl rfl]
  rw [unpackSpec C _ _ _ _ b (D.ops.pair c (D.ops.pair k t)) rfl rfl]
  rw [unpackSpec C _ _ _ _ c (D.ops.pair k t) rfl rfl]
  rw [unpackSpec C _ _ _ _ k t rfl rfl]
  exact entrySpec C _ q ord (u11 0) (u11 1) (u11 2) (u11 3) (u11 4) (u11 5)
    v9 v7 v5 v3 v1 v0 rfl rfl

theorem pack (C : Context D P) (ac : Core.satisfies E Core.choiceAx default)
    (q ord : Form (Fin 3)) (r i m : M) (small : injectsInto E m o) :
    Packed D P q ord r i m := by
  obtain ⟨s,hs,sg,_⟩ := (finitePowers E C.H ac o o (LevelCount.omegaInitial C.H C.ho)
    C.ho (fun _ => id) m small).2
  obtain ⟨f,hf⟩ := small
  obtain ⟨g,hg⟩ := sg
  obtain ⟨w,hw,_⟩ := exactSubset E C.H (recordForm P q ord) ![o,D.ops.zero.val,r,i,f,g] o
  refine ⟨s,f,g,w,hs,hf,hg,fun z h => ((hw z).mp h).1,?_⟩
  intro tag a b c k t
  exact (hw _).trans ((and_iff_right (address D tag a b c k t).property).trans
    (recordSpec C q ord r i f g tag a b c k t))

theorem packed : Expected.packed.{u} := by
  obtain ⟨P,q,c,H⟩ := diagrams.{u}
  refine ⟨P,q,c,?_⟩
  intro M _ E Z o ho r hr
  obtain ⟨K,inst,w,a,hw,ha,cl,D,hd,rep,_⟩ := H E Z o ho r hr
  let S := relativeL E P r
  let I := sub E S
  have ZI : modelsZF I := fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have ac : Core.satisfies I Core.choiceAx default :=
    K.2.2 _ ((memZFC _).mpr (.inl rfl))
  refine ⟨K,inst,w,a,hw,ha,cl,D,hd,rep,?_⟩
  intro i m hm hi
  exact pack ⟨ZI,cl.1,hd,rep⟩ ac q c a i m (cl.2.2.2.2.1.1 i m hm hi)

end PC2D1.FND06.LevelCertificates.Internal

namespace PC2D1.FND06.LevelCertificates.Internal
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Codes.Grid
open private Edges SliceFor edgesEx sliceEx edgesSpec padSpec exactSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
open private presentData from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.CanonicalOrder
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs

theorem rows : Expected.rows.{u} := by
  intro M inst E o D P Z ho L R r n d op
  have C : Context D P := ⟨Z,ho,L,R⟩
  obtain ⟨e,he,ue⟩ := edgesEx Z n
  obtain ⟨s,hs,us⟩ := sliceEx Z true r n
  have sliceIff (a : M) :
      Core.satisfies E (slice 0 1 2) ![r,n,a] ↔ SliceFor E true r n a := by
    simp only [slice,exactSpec,sat_inf,nodeMemClause,Option.elim]
    rfl
  have edgeIff (a : M) :
      Core.satisfies E (membershipEdges 0 1) ![n,a] ↔ Edges E n a :=
    edgesSpec ![n,a] 0 1
  have hitIff (k c : Num E o) (t x : M) :
      Hit E P o D.ops.zero.val r n x c.val k.val t ↔
        Pick E P true o D.ops.zero.val n e s k.val c.val t x := by
    unfold Hit Pick
    simp only [edgeIff,sliceIff,padSpec C]
    constructor
    · rintro ⟨a,b,h,ha,hb,p,g⟩
      obtain rfl := ue a ha
      obtain rfl := us b hb
      exact ⟨h,p,g⟩
    · rintro ⟨h,p,g⟩
      exact ⟨e,s,h,he,hs,p,g⟩
  dsimp only
  have present (k c : Num E o) (t y : M) :
      Presents E P true r n y ⟨c.val,k.val,t⟩ ↔
      (D.accepts true D.ops.zero c ∧ ¬ E (D.ops.succ k).val (width D c).val ∧
        finiteSeq E n k.val t) ∧
      ∀ x, E x y ↔ E x n ∧ Hit E P o D.ops.zero.val r n x c.val k.val t := by
    rw [presentData C he hs k c t y]
    simp only [hitIff,and_assoc]
    exact and_assoc
  have allY (y) : E y d ↔ ∃ k c : Num E o, ∃ t,
      (D.accepts true D.ops.zero c ∧ ¬ E (D.ops.succ k).val (width D c).val ∧
        finiteSeq E n k.val t) ∧
      ∀ x, E x y ↔ E x n ∧ Hit E P o D.ops.zero.val r n x c.val k.val t := by
    rcases (opNormal C true r n d).mp op with ⟨z,one⟩ | ⟨_,a,ha,b,hb,h⟩
    · rw [one]
      constructor
      · intro yn
        subst y
        let k := D.ops.zero
        let c := D.ops.num 0
        have syn : D.accepts true k c ∧ ¬ E (D.ops.succ k).val (width D c).val := by
          constructor
          · exact (L.accept_num true 0 0).mpr (by simp [Codes.valid,Codes.run])
          · change ¬ E (D.ops.num 1).val
              (D.compute .width (D.ops.num 0) (D.ops.num 0) (D.ops.num 0)).val
            rw [L.compute_num,L.lt_num,Codes.run]
            exact Nat.not_lt_zero _
        refine ⟨k,c,n,⟨syn.1,syn.2,?_
          ⟩,fun x => iff_of_false (z x) (fun h => z x h.1)⟩
        exact ⟨⟨⟨fun i => iff_of_false (L.empty i) (fun ⟨_,p,hp,_⟩ => z p hp),
          fun i h => (L.empty i h).elim⟩, fun p h => (z p h).elim⟩,
          fun _ _ ⟨p,hp,_⟩ => (z p hp).elim⟩
      · rintro ⟨_,_,_,_,g⟩
        exact extSet Z fun x => (g x).trans (iff_of_false (fun h => z x h.1) (z x))
    · obtain rfl := ue b hb
      obtain rfl := us a ha
      rw [h]
      simp only [hitIff]
      constructor
      · rintro ⟨k,c,⟨a,b⟩,t,ht,g⟩
        exact ⟨k,c,t,⟨a,b,ht⟩,g⟩
      · rintro ⟨k,c,t,⟨a,b,ht⟩,g⟩
        exact ⟨k,c,⟨a,b⟩,t,ht,g⟩
  refine ⟨present,?_,allY,?_⟩
  · intro k c t ok
    obtain ⟨y,h⟩ := pickSep (E := E) (P := P) true
      (Z _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨8,pickPred P true,rfl⟩)))
      o D.ops.zero.val n e s k.val c.val t
    simp only [← hitIff k c t] at h
    refine ⟨y,⟨(allY y).mpr ⟨k,c,t,ok,h⟩,h⟩,?_⟩
    exact fun z hz => extSet Z fun x => (hz.2 x).trans (h x).symm
  · intro ne
    obtain ⟨h,gh,_⟩ := graphExists C true n e s
    have ok : StructureOK E true n e s := by
      refine ⟨ne,?_,fun _ x hx => ((hs x).mp hx).1⟩
      intro z hz
      obtain ⟨x,hx,y,hy,_,p⟩ := (he z).mp hz
      exact ⟨x,hx,y,hy,p⟩
    refine ⟨e,s,h,he,hs,gh,fun _ _ _ _ a b d => holdsStep C gh a b d,?_⟩
    intro k c t x
    rw [hitIff]
    simp only [Pick,padSpec C,trueSpec C ok gh]
    rfl

end PC2D1.FND06.LevelCertificates.Internal

namespace PC2D1.FND06.LevelCertificates
open Encodable
open Birth

private theorem diffIff (R : Rel) (v w : Env) : FirstDifference R v w ↔
    ∃ l x y, v[l]? = some x ∧ w[l]? = some y ∧
      (∀ j : ℕ, j < l → v[j]? = w[j]?) ∧ R x y := by
  constructor
  · rintro ⟨l,a,b,h,r⟩
    refine ⟨l,_,_,List.getElem?_eq_getElem a,List.getElem?_eq_getElem b,?_,r⟩
    intro j hj
    rw [List.getElem?_eq_getElem (hj.trans a),List.getElem?_eq_getElem (hj.trans b),h j hj]
  · rintro ⟨l,x,y,hx,hy,h,r⟩
    obtain ⟨a,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    obtain ⟨b,rfl⟩ := List.getElem?_eq_some_iff.mp hy
    refine ⟨l,a,b,?_,r⟩
    intro j hj
    have e := h j hj
    rw [List.getElem?_eq_getElem (hj.trans a),List.getElem?_eq_getElem (hj.trans b)] at e
    exact Option.some.inj e

variable {X : Type} [Encodable X]
private theorem tRowdomain {a : X → ℕ} (ha : Term a) :
    Term (fun x => Row.domain (a x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 0) (branch (leaf (ga n)) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tRowedge {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Row.edge (a x) (b x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 1) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tRowindexOf {a : X → ℕ} (ha : Term a) :
    Term (fun x => Row.indexOf (a x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  refine ⟨fun n => branch (leaf 3) (branch (leaf (ga n)) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem tRowlevelAt {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Row.levelAt (a x) (b x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 4) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tRowbefore {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) :
    Term (fun x => Row.before (a x) (b x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  refine ⟨fun n => branch (leaf 5) (branch (leaf (ga n)) (branch (leaf (gb n)) (leaf 0))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb]; rfl

private theorem tRowsectionAt {a : X → ℕ} (ha : Term a) {b : X → ℕ} (hb : Term b) {c : X → ℕ} (hc : Term c) {d : X → Env} (hd : Term d) :
    Term (fun x => Row.sectionAt (a x) (b x) (c x) (d x)) := by
  obtain ⟨ga,pa,ea⟩ := ha
  obtain ⟨gb,pb,eb⟩ := hb
  obtain ⟨gc,pc,ec⟩ := hc
  obtain ⟨gd,pd,ed⟩ := hd
  refine ⟨fun n => branch (leaf 6) (branch (leaf (ga n)) (branch (leaf (gb n)) (branch (leaf (gc n)) (branch (leaf (gd n)) (leaf 0))))),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea, eb, ec, ed]; rfl

local macro "birthAr" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumF | exact enumDatum | exact enumPR ℕ | exact enumPR Env
      | exact tId | apply tFst | apply tSnd | apply tGet | apply tSome | apply tCons
      | apply tAppend | apply tLen | apply tEncode
      | apply tRowsectionAt | apply tRowdomain | apply tRowedge | apply tRowindexOf
      | apply tRowlevelAt | apply tRowbefore)

set_option maxHeartbeats 7500000 in
theorem Birth.orderArithmetic : Birth.Expected.orderArithmetic := by
  unfold Birth.Expected.orderArithmetic
  simp only [Birth.check,Birth.next,advance,compareNew,minimal,precedes,diffIff,
    below,sectionBit,dom,Birth.lt,edge,bit]
  birthAr
end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates.Birth
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
  {D : Machine E o} {P : Programs} {r i m : M} {q c : Form (Fin 3)}
  {w : RealCode} {e : Members E m → ℕ}
local notation "X" => Members E m

private def Correct (E : M → M → Prop) (r m : M) (c : Form (Fin 3))
    (w : RealCode) (e : Members E m → ℕ) (n : M) :=
  ∀ x y : Members E m, E x.val n → E y.val n → (lt w (e x) (e y) ↔ At E true r c x.val y.val)

private theorem newIff (C : Context D P) (wf : FoundedOn E o)
    (B : Data w P D r i m e) (n x y : X) (sub : setIncl E n.val m)
    (s : M) (agree : ∀ a b, below w (e n) (e a) (e b) ↔ graphValue E s a.val b.val) :
    compareNew w (e n) (e x) (e y) ↔
      ∃ p t, Least E P true r n.val s x.val p ∧ Least E P true r n.val s y.val t ∧
        Earlier E s p t := by
  obtain ⟨cover,cmp⟩ := presentations C.H C.ho C.Lw C.R wf r n.val m sub e B.inj
  have cmp' := cmp s _ agree
  have best (a : X) (k v) : minimal w (e n) (e a) k v ↔
      ∃ p, Least E P true r n.val s a.val p ∧ Coordinates D e p k v := by
    constructor
    · rintro ⟨h,hmin⟩
      obtain ⟨p,hp,pv⟩ := (B.sections n a k v).mp h
      refine ⟨p,⟨hp,?_⟩,pv⟩
      intro t ht lt'
      obtain ⟨l,u,tu⟩ := cover _ _ ht
      exact hmin l u ((B.sections n a l u).mpr ⟨t,ht,tu⟩)
        ((cmp' _ _ _ _ _ _ _ _ ht hp tu pv).mp lt')
    · rintro ⟨p,⟨hp,hmin⟩,pv⟩
      refine ⟨(B.sections n a k v).mpr ⟨p,hp,pv⟩,?_⟩
      intro l u h lt'
      obtain ⟨t,ht,tu⟩ := (B.sections n a l u).mp h
      exact hmin t ht ((cmp' _ _ _ _ _ _ _ _ ht hp tu pv).mpr lt')
  constructor
  · rintro ⟨k,v,l,u,h,g,b⟩
    obtain ⟨p,hp,pv⟩ := (best x k v).mp h
    obtain ⟨t,ht,tu⟩ := (best y l u).mp g
    exact ⟨p,t,hp,ht,(cmp' _ _ _ _ _ _ _ _ hp.1 ht.1 pv tu).mpr b⟩
  · rintro ⟨p,t,hp,ht,b⟩
    obtain ⟨k,v,pv⟩ := cover _ _ hp.1
    obtain ⟨l,u,tu⟩ := cover _ _ ht.1
    exact ⟨k,v,l,u,(best x k v).mpr ⟨p,hp,pv⟩,(best y l u).mpr ⟨t,ht,tu⟩,
      (cmp' _ _ _ _ _ _ _ _ hp.1 ht.1 pv tu).mp b⟩

private theorem advanceIff (C : Context D P) (wf : FoundedOn E o)
    (B : Data w P D r i m e) (W : Laws E P true r q c)
    {j l : M} (n : X) {d : M} (hn : level E P false true r j n.val)
    (hd : level E P false true r l d) (jl : nextSet E j l)
    (sub : setIncl E n.val m) (prev : Correct E r m c w e n.val)
    (x y : X) (hx : E x.val d) (hy : E y.val d) :
    advance w (e n) (e x) (e y) ↔ At E true r c x.val y.val := by
  have L := hierarchyLaws C false true r
  obtain ⟨s,hs,_⟩ := W.1 j (L.2.1 _ _ hn).1
  obtain ⟨t,ht,_⟩ := W.1 l (L.2.1 _ _ hd).1
  have mem := (jl j).mpr (.inr rfl)
  obtain ⟨_,well,earlier,_⟩ := (W.2.1 l t ht).2 d hd
  obtain ⟨initial,fresh⟩ := earlier j n.val s mem hn hs
  have now := W.2.2.2.1 l d t hd ht
  have old := W.2.2.2.1 j n.val s hn hs
  have typed := ((W.2.1 j s hs).2 _ hn).1
  have agree (a b : X) :
      below w (e n) (e a) (e b) ↔ graphValue E s a.val b.val := by
    rw [below,B.mem,B.mem]
    constructor
    · rintro ⟨ha,hb,lt'⟩
      exact (old _ hb _).mp ((prev a b ha hb).mp lt')
    · intro g
      obtain ⟨ha,hb⟩ := Canonical.On.ends C.H typed g
      exact ⟨ha,hb,(prev a b ha hb).mpr ((old _ hb _).mpr g)⟩
  rw [advance,B.mem,B.mem,now _ hy]
  by_cases a : E x.val n.val
  · by_cases b : E y.val n.val
    · simp only [a,b,prev x y a b,now _ hy,not_true,false_and,true_and,false_or,or_false]
    · exact iff_of_true (.inl ⟨a,.inl b⟩) (initial.2.2 _ a _ hy b)
  by_cases b : E y.val n.val
  · have ba := initial.2.2 _ b _ hx a
    exact iff_of_false (fun h => h.elim (fun g => a g.1) (fun g => g.2.1 b))
      (fun ab => well.2.1 _ hx (well.2.2.2 _ hx _ hy _ hx ab ba))
  by_cases eq : x = y
  · subst y
    exact iff_of_false (fun h => h.elim (fun g => a g.1) (fun g => g.2.2.1 rfl))
      (well.2.1 _ hx)
  have ne : ¬ voidSet E n.val := by
    intro z
    have op := ((L.2.1 l d hd).2.2.2.1 j n.val mem hn).2.2 jl
    obtain ⟨_,single⟩ := ((opNormal C true r _ _).mp op).resolve_right (fun p => p.1 z)
    exact eq (Subtype.ext (((single _).mp hx).trans ((single _).mp hy).symm))
  obtain ⟨get,comp⟩ := fresh jl ne
  rw [newIff C wf B n x y sub s agree]
  constructor
  · rintro (h | ⟨_,_,_,p,u,hp,hu,h⟩)
    · exact (a h.1).elim
    exact (comp _ _ p u hx a hy b hp hu).mpr h
  · intro h
    obtain ⟨p,hp,_⟩ := get _ hx a
    obtain ⟨u,hu,_⟩ := get _ hy b
    exact .inr ⟨a,b,fun h => eq (B.inj h),p,u,hp,hu,(comp _ _ p u hx a hy b hp hu).mp h⟩


private theorem nextIff (B : Data w P D r i m e) (tr : Core.transSet E m) (j l : X) :
    next w (e j) (e l) ↔ nextSet E j.val l.val := by
  constructor
  · intro h z
    by_cases hz : E z m
    · have a := h (e ⟨z,hz⟩) ((B.domain _).mpr ⟨_,rfl⟩)
      rw [B.mem,B.mem,B.inj.eq_iff,← Subtype.val_inj] at a
      exact a
    · exact iff_of_false (fun h => hz (tr _ l.property z h))
        (fun h => hz (h.elim (tr _ j.property z) (fun u => u.symm ▸ j.property)))
  · intro h k hk
    obtain ⟨x,rfl⟩ := (B.domain k).mp hk
    rw [B.mem,B.mem,B.inj.eq_iff,← Subtype.val_inj]
    exact h _

theorem verify : Expected.verify.{u} := by
  intro M _ E o D P Z ho laws rep wf r i m q c W hm lim wi w e B
  have C : Context D P := ⟨Z,ho,laws,rep⟩
  have L := hierarchyLaws C false true r
  obtain ⟨oi,tr,_,sub,_,height⟩ := L.2.1 i m hm
  have inside (x : Members E m) : dom w (e x) := (B.domain _).mpr ⟨x,rfl⟩
  constructor
  · intro checkW
    let good := fun j => ∀ d, level E P false true r j d → Correct E r m c w e d
    have step (j : M) (hj : E j i ∨ j = i) (ih : ∀ k, E k j → good k) : good j := by
      intro d hd x y hx hy
      obtain ⟨oj,_,zero,down,union,_⟩ := L.2.1 j d hd
      by_cases hz : voidSet E j
      · exact (show voidSet E d from zero hz) _ hx |>.elim
      by_cases sn : ∃ k, nextSet E k j
      · have ji : E j i := hj.resolve_right (fun eq => lim.2 (eq ▸ sn))
        obtain ⟨k,hk⟩ := sn
        have kj := (hk k).mpr (.inr rfl)
        have ki := oi.1 j ji k kj
        obtain ⟨n,hn,_⟩ := L.1 k (ordMember oj kj)
        let a : Members E m := ⟨k,((height rfl k).mp ki).1⟩
        let b : Members E m := ⟨j,((height rfl j).mp ji).1⟩
        let u : Members E m := ⟨n,(sub k n ki hn).2.1⟩
        let v : Members E m := ⟨d,(sub j d ji hd).2.1⟩
        have rule := checkW _ _ _ _ (inside a) (inside b) (inside u) (inside v)
          ((B.index a).mpr ki) ((B.index b).mpr ji) ((nextIff B tr a b).mpr hk)
          ((B.stage a u).mpr hn) ((B.stage b v).mpr hd) _ _ (inside x) (inside y)
          ((B.mem x v).mpr hx) ((B.mem y v).mpr hy)
        exact rule.trans (advanceIff C wf B W u hn hd hk (sub k n ki hn).1
          (ih k kj n hn) x y hx hy)
      · obtain ⟨a,aj,s,hs,xs⟩ := (union ⟨hz,sn⟩ _).mp hx
        obtain ⟨b,bj,t,ht,yt⟩ := (union ⟨hz,sn⟩ _).mp hy
        rcases oj.2.2.2.1 a aj b bj with rfl | ab | ba
        · have eq := (L.1 a (ordMember oj aj)).unique hs ht
          exact ih a aj s hs x y xs (eq.symm ▸ yt)
        · exact ih b bj t ht x y (((L.2.1 _ _ ht).2.2.2.1 a s ab hs).1 _ xs) yt
        · exact ih a aj s hs x y xs (((L.2.1 _ _ hs).2.2.2.1 b t ba ht).1 _ yt)
    have aux (j : Members E i) : good j.val := by
      induction j using WellFounded.induction wi with
      | h j ih =>
        exact step j.val (.inl j.property) fun k hk => ih ⟨k,oi.1 _ j.property k hk⟩ hk
    exact fun x y => step i (.inr rfl) (fun k hk => aux ⟨k,hk⟩) m hm x y x.property y.property
  · intro agree j l n d hj hl hn hd a b ne st su x y hx hy hxd hyd
    obtain ⟨j,rfl⟩ := (B.domain _).mp hj
    obtain ⟨l,rfl⟩ := (B.domain _).mp hl
    obtain ⟨n,rfl⟩ := (B.domain _).mp hn
    obtain ⟨d,rfl⟩ := (B.domain _).mp hd
    obtain ⟨x,rfl⟩ := (B.domain _).mp hx
    obtain ⟨y,rfl⟩ := (B.domain _).mp hy
    have nj := (B.stage j n).mp st
    exact (agree x y).trans (advanceIff C wf B W n nj ((B.stage l d).mp su)
      ((nextIff B tr j l).mp ne) (sub _ _ ((B.index j).mp a) nj).1
      (fun v u _ _ => agree v u) x y ((B.mem x d).mp hxd) ((B.mem y d).mp hyd)).symm

theorem existsChecked : Expected.existsChecked.{u} := by
  intro M _ E o D P Z ho laws rep wf r i m q c W hm lim wi ci
  obtain ⟨e,w,inj,domW,mem,pred,index,st,order,sections⟩ :=
    ((ambient Z ho laws rep wf).2 r i m hm wi ci).2 c
  have B : Data w P D r i m e := by
    refine ⟨inj,domW,mem,index,st,?_⟩
    intro n x k v
    refine (sections n x k v).trans ⟨?_,?_⟩
    · rintro ⟨t,h,g⟩
      exact ⟨_,h,rfl,rfl,g⟩
    · rintro ⟨⟨code,arity,t⟩,h,hc,ha,g⟩
      dsimp only at hc ha
      subst code arity
      exact ⟨t,h,g⟩
  exact ⟨w,e,B,(verify Z ho laws rep wf r i m q c W hm lim wi w e B).mpr order,pred,order⟩

end PC2D1.FND06.LevelCertificates.Birth

namespace PC2D1.FND06.LevelCertificates.TruthBits
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Birth

private theorem child (t x y : ℕ) : x < Codes.node t x y ∧ y < Codes.node t x y :=
  ⟨Nat.lt_succ_of_le ((Nat.left_le_pair x y).trans (Nat.right_le_pair _ _)),
   Nat.lt_succ_of_le ((Nat.right_le_pair x y).trans (Nat.right_le_pair _ _))⟩

private def compute (w : RealCode) (n a : ℕ) (v : Env) (c : ℕ) (h : Env) : Prop :=
  Codes.valid true h.length c ∧ ∃ t x y, ∃ _eq : Codes.node t x y = c,
    clause w n a v h t x y (compute w n a v x h) (compute w n a v y h)
      (fun b => compute w n a v x (h ++ [b]))
termination_by c
decreasing_by all_goals subst c; first | exact (child _ _ _).1 | exact (child _ _ _).2

theorem tableExists : Expected.tableExists := by
  intro w
  let f := compute w
  have hf : honest w f := by
    intro n a v c h
    unfold f
    rw [compute]
    simp only [exists_prop]
  let A := ℕ × ℕ × Env × ℕ × Env
  let val := fun p : A => f p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  let z := fun i => ∃ p : A, Encodable.encode p = i ∧ val p
  have hz : answers z = f := by
    funext n a v c h
    apply propext
    exact ⟨fun ⟨p,e,g⟩ => show val (n,a,v,c,h) from Encodable.encode_injective e ▸ g,
      fun g => ⟨_,rfl,g⟩⟩
  refine ⟨z,hz.symm ▸ hf,?_⟩
  intro T ht
  rw [hz]
  funext n a v c h
  induction c using Nat.strong_induction_on generalizing h with
  | h c ih =>
    apply propext
    rw [ht,hf]
    refine and_congr_right fun _ => exists_congr fun t => exists_congr fun x =>
      exists_congr fun y => and_congr_right fun e => ?_
    subst c
    simp only [ih x (child t x y).1,ih y (child t x y).2]

end PC2D1.FND06.LevelCertificates.TruthBits

namespace PC2D1.FND06.LevelCertificates
open Encodable JointFoundations.FND02 JointFoundations.FND02.Codes Birth TruthBits
variable {X Y : Type} [Encodable X] [Encodable Y]

private theorem tFixed (y : Y) : Term (fun _ : X => y) :=
  ⟨_,Primrec.const (encode y),fun _ => rfl⟩

private theorem tNumPair {a b : X → ℕ} (ha : Term a) (hb : Term b) :
    Term (fun x => Nat.pair (a x) (b x)) :=
  tPR (fun p : ℕ × ℕ => Nat.pair p.1 p.2) Primrec₂.natPair (tPair ha hb)

private theorem tInc {a : X → ℕ} (h : Term a) : Term (fun x => a x + 1) :=
  tPR Nat.succ Primrec.succ h

private theorem tStat (m : Test) {a : X → ℕ} (h : Term a) :
    Term (fun x => run m 0 0 (a x)) :=
  tPR (run m 0 0) ((prRun m).comp (Primrec.const (0,0)) Primrec.id) h

private theorem tGetD {a : X → Env} {b d : X → ℕ} (ha : Term a) (hb : Term b) (hd : Term d) :
    Term (fun x => (a x).getD (b x) (d x)) := by
  simp only [List.getD_eq_getElem?_getD]
  exact tPR (fun p : Option ℕ × ℕ => p.1.getD p.2) Primrec.option_getD (tPair (tGet ha hb) hd)

private theorem tRowPredicate {a : X → ℕ} (h : Term a) :
    Term (fun x => Row.predicate (a x)) := by
  obtain ⟨ga,pa,ea⟩ := h
  refine ⟨fun n => branch (leaf 2) (branch (leaf (ga n)) (leaf 0)),?_,fun x => ?_⟩
  · unfold branch leaf
    repeat' first | assumption | apply Primrec.const | apply Primrec₂.natPair.comp | apply Primrec.succ.comp
  · dsimp only; rw [ea]; rfl

private theorem validNumbers (n c : ℕ) :
    Codes.valid true n c ↔ run .malformed 0 0 c = 0 ∧ ¬ n < run .levels 0 0 c := by
  simp [Codes.valid]

local macro "tableAr" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumPR ℕ | exact enumPR Env
      | exact tId | apply tFst | apply tSnd | apply tGet | apply tSome | apply tCons
      | apply tAppend | apply tLen | apply tEncode | apply tPair | apply tFixed
      | apply tRowsectionAt | apply tRowdomain | apply tRowedge | apply tRowPredicate
      | apply tNumPair | apply tStat | apply tGetD | apply tInc)

set_option maxHeartbeats 6000000 in
theorem TruthBits.arithmeticTables : TruthBits.Expected.arithmeticTables := by
  unfold TruthBits.Expected.arithmeticTables
  simp only [honest,sections,extension,clause,lookup,validNumbers,answers,Codes.node,
    ← Nat.add_one,sectionBit,dom,edge,bit,List.mem_iff_append]
  tableAr

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates.TruthBits
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Constructible Core.Omega Core.Truth Codes Birth
open private emptySeq makeSeq from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_02
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private Pad padSpec from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o m r : M}
  {D : Machine E o} {P : Programs} {w : RealCode} {e : Members E m → ℕ}
local notation "X" => Members E m
local notation "η" => D.ops.num

private structure Base (P : Programs) (D : Machine E o) (r m : M) (w : RealCode)
    (e : Members E m → ℕ) : Prop where
  ctx : Context D P
  onto : Function.Surjective D.ops.num
  tr : Core.transSet E m
  inj : Function.Injective e
  domEq : ∀ k, dom w k ↔ k ∈ Set.range e
  edgeEq : ∀ x y, edge w (e x) (e y) ↔ E x.val y.val
  predEq : ∀ x, bit w (.predicate (e x)) ↔ E x.val r

private def Seq (D : Machine E o) (e : Members E m → ℕ) (n : X) (v : Env) (t : M) :=
  finiteSeq E n.val (D.ops.num v.length).val t ∧
    ∀ j : Fin v.length, ∃ x, e x = v[j] ∧ graphValue E t (D.ops.num j.val).val x.val

private def Free (D : Machine E o) (e : Members E m → ℕ) (n : X) (a : ℕ) (v : Env) (s : M) :=
  finiteSeq E n.val o s ∧
    ∀ j (x : X), graphValue E s (D.ops.num j).val x.val ↔ (a :: v).getD j a = e x

variable (B : Base P D r m w e)
include B

private theorem seqIff (n : X) (v : Env) :
    (∀ b ∈ v, dom w b ∧ edge w b (e n)) ↔ ∃ t, Seq D e n v t := by
  constructor
  · intro h
    have ex (j : Fin v.length) : ∃ x : X, E x.val n.val ∧ e x = v[j] := by
      obtain ⟨hd,he⟩ := h v[j] (List.getElem_mem _)
      obtain ⟨x,eq⟩ := (B.domEq _).mp hd
      exact ⟨x,(B.edgeEq _ _).mp (eq.symm ▸ he),eq⟩
    let b : Fin v.length → Members E n.val := fun j =>
      ⟨(ex j).choose.val,(ex j).choose_spec.1⟩
    obtain ⟨t,ht,u⟩ := makeSeq B.ctx b
    exact ⟨t,ht,fun j => ⟨_,(ex j).choose_spec.2,u j⟩⟩
  · rintro ⟨t,ht,g⟩ b hb
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hb
    obtain ⟨x,hx,gv⟩ := g ⟨j,hj⟩
    change e x = v[j] at hx
    rw [← hx]
    exact ⟨(B.domEq _).mpr ⟨x,rfl⟩,(B.edgeEq _ _).mpr (ht.2 _ _ gv)⟩

private theorem seqRead {n : X} {v : Env} {t : M} (h : Seq D e n v t) (i : ℕ) (x : X) :
    graphValue E t (η i).val x.val ↔ v[i]? = some (e x) := by
  by_cases hi : i < v.length
  · obtain ⟨y,hy,g⟩ := h.2 ⟨i,hi⟩
    have fn := h.1.1.1.2 _ ((B.ctx.Lw.lt_num i _).mpr hi)
    change e y = v[i] at hy
    rw [List.getElem?_eq_getElem hi,Option.some.injEq,← hy,B.inj.eq_iff]
    exact ⟨fun a => Subtype.ext (fn.unique g a),fun h' => h' ▸ g⟩
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hi)]
    exact iff_of_false (fun g => hi ((B.ctx.Lw.lt_num _ _).mp
      ((h.1.1.1.1 _).mpr ⟨_,g⟩))) (by simp)

private theorem seqSnoc {n : X} {v : Env} {t : M} (h : Seq D e n v t) (x : X)
    (hx : E x.val n.val) :
    ∃ u, appended E t (η v.length).val x.val u ∧ Seq D e n (v ++ [e x]) u := by
  obtain ⟨u,⟨hu,f⟩,_⟩ := (((finiteSequences E B.ctx.H o B.ctx.ho n.val).2 _
    (η v.length).property).2 t h.1).2.2 x.val hx _ (B.ctx.Lw.next _)
  refine ⟨u,hu,?_,?_⟩
  · rw [List.length_append,List.length_singleton]; exact f
  · intro j
    by_cases hj : j.val < v.length
    · obtain ⟨y,hy,p,hp,k⟩ := h.2 ⟨j.val,hj⟩
      exact ⟨y,by change e y = (v ++ [e x])[j.val]; rw [List.getElem_append_left hj]; exact hy,p,(hu p).mpr (.inl hp),k⟩
    · have eq : j.val = v.length := by
        have l := j.isLt
        simp only [List.length_append,List.length_singleton] at l
        omega
      obtain ⟨p,hp,_⟩ := pairExists E B.ctx.H (η v.length).val x.val
      refine ⟨x,?_,p,(hu p).mpr (.inr hp),?_⟩
      · change e x = (v ++ [e x])[j.val]
        rw [List.getElem_append_right (Nat.le_of_not_lt hj)]
        simp [eq]
      · rw [eq]; exact hp

private theorem freeOfPad {n a : X} {v : Env} {t s : M} (ht : Seq D e n v t)
    (p : Pad E o D.ops.zero.val n.val (η v.length).val t a.val s) :
    Free D e n (e a) v s := by
  refine ⟨p.1.1,?_⟩
  have read (i : ℕ) (y x : X) (g : graphValue E s (η i).val y.val) :
      graphValue E s (η i).val x.val ↔ e y = e x := by
    rw [B.inj.eq_iff]
    exact ⟨fun gx => Subtype.ext ((p.1.1.1.1.2 _ (η i).property).unique g gx),fun h => h ▸ g⟩
  intro i x
  cases i with
  | zero => exact read 0 a x p.1.2
  | succ j =>
    obtain ⟨l,hl,hnext,g⟩ := p.2 _ (η j).property
    have eq : l = (η (j+1)).val :=
      extSet B.ctx.H fun y => (hnext y).trans (B.ctx.Lw.next (η j) y).symm
    subst l
    rw [List.getD_cons_succ,List.getD_eq_getElem?_getD]
    rcases g with ⟨_,y,hy,gy,sy⟩ | ⟨hj,sy⟩
    · let b : X := ⟨y,B.tr n.val n.property _ hy⟩
      rw [(seqRead B ht j b).mp gy,Option.getD_some]
      exact read _ b x sy
    · rw [List.getElem?_eq_none (Nat.le_of_not_lt (mt (B.ctx.Lw.lt_num j _).mpr hj))]
      exact read _ a x sy


private theorem lookupIff {n : X} {v h : Env} {s b : M} {a : ℕ}
    (hs : Free D e n a v s) (hb : Seq D e n h b) (x : ℕ) (u : X) :
    readVar D s b (η x) u.val ↔ lookup a v h x (e u) := by
  have un (j : ℕ) :
      D.ops.pair D.ops.zero (η j) = η x ↔ Nat.pair 0 j = x := by
    change D.ops.pair (η 0) (η j) = η x ↔ _
    rw [B.ctx.Lw.standardPair,B.ctx.Lw.inject.eq_iff]
  have bd (j : ℕ) :
      D.ops.pair (D.ops.succ (η j)) D.ops.zero = η x ↔ Nat.pair (j+1) 0 = x := by
    change D.ops.pair (η (j+1)) (η 0) = η x ↔ _
    rw [B.ctx.Lw.standardPair,B.ctx.Lw.inject.eq_iff]
  constructor
  · rintro ⟨i,g⟩
    obtain ⟨j,rfl⟩ := B.onto i
    exact ⟨j,by rwa [← un,← bd,← hs.2,← seqRead B hb]⟩
  · rintro ⟨j,g⟩
    exact ⟨η j,by rwa [un,bd,hs.2,seqRead B hb]⟩

private theorem normalize {n : X} {d p g : M} (hg : Graph D true n.val d p g)
    {v h : Env} {s b : M} {a : ℕ} (hs : Free D e n a v s) (hb : Seq D e n h b) (c : ℕ) :
    Holds E g (η c).val s b ↔ Codes.valid true h.length c ∧
      ∃ t x y, Codes.node t x y = c ∧ Branch D n.val d p g (η h.length) s b (η t) (η x) (η y) := by
  have node (t x y) : D.ops.mkNode (η t) (η x) (η y) = η (Codes.node t x y) := by
    rw [Ops.mkNode,B.ctx.Lw.standardPair,B.ctx.Lw.standardPair]
    rfl
  rw [← B.ctx.Lw.accept_num]
  constructor
  · intro hold
    obtain ⟨_,_,j,ok,hj,step⟩ := (readRows B.ctx (F := fun _ => True) hg (η c) s b).mp hold
    have eq : j = η h.length := Subtype.ext
      ((((finiteSequences E B.ctx.H o B.ctx.ho n.val).2 _ (η h.length).property).2 b hb.1).1 _ hj.1)
    subst j
    obtain ⟨t,x,y,q,hxy⟩ := step
    obtain ⟨t,rfl⟩ := B.onto t
    obtain ⟨x,rfl⟩ := B.onto x
    obtain ⟨y,rfl⟩ := B.onto y
    exact ⟨ok,t,x,y,B.ctx.Lw.inject ((node _ _ _).symm.trans q),hxy⟩
  · rintro ⟨ok,t,x,y,rfl,g⟩
    exact (holdsStep B.ctx hg ok hs.1 hb.1).mpr ⟨_,_,_,node t x y,g⟩

private theorem transfer {n : X} {d p g : M}
    (hd : ∀ z, E z d ↔ ∃ x, E x n.val ∧ ∃ y, E y n.val ∧ E x y ∧ kuratowski E x y z)
    (hp : ∀ z, E z p ↔ E z n.val ∧ E z r) (hg : Graph D true n.val d p g)
    {v : Env} {s : M} {a : ℕ} (hs : Free D e n a v s)
    {T : Answers} (ht : honest w T) (c : ℕ) {h : Env} {b : M} (hb : Seq D e n h b) :
    Holds E g (η c).val s b ↔ T (e n) a v c h := by
  have inside (u : X) : dom w (e u) := (B.domEq _).mpr ⟨u,rfl⟩
  induction c using Nat.strong_induction_on generalizing h b with
  | h c ih =>
    rw [normalize B hg hs hb,ht]
    refine and_congr_right fun _ => exists_congr fun t => exists_congr fun x =>
      exists_congr fun y => and_congr_right fun eq => ?_
    subst c
    have typed {u : M} {i} (l : readVar D s b i u) : E u n.val := by
      obtain ⟨j,⟨_,l⟩|⟨_,l⟩⟩ := l
      · exact hs.1.2 _ _ l
      · exact hb.1.2 _ _ l
    have lift {u : M} (hu : E u n.val) : E u m := B.tr _ n.property u hu
    have mem {u z : M} (hu : E u n.val) (hz : E z n.val) :
        graphValue E d u z ↔ E u z := by
      constructor
      · rintro ⟨k,hk,q⟩
        obtain ⟨x,_,y,_,l,q'⟩ := (hd k).mp hk
        obtain ⟨rfl,rfl⟩ := (pairEquality E B.ctx.H _ _ _ _ _ _ q q').mp rfl
        exact l
      · intro l
        obtain ⟨k,q,_⟩ := pairExists E B.ctx.H u z
        exact ⟨k,(hd k).mpr ⟨u,hu,z,hz,l,q⟩,q⟩
    simp only [Branch,clause,B.ctx.Lw.inject.eq_iff,ih x (child t x y).1 hb,
      ih y (child t x y).2 hb]
    refine or_congr ?_ (or_congr (and_congr Iff.rfl ?_) (or_congr Iff.rfl (and_congr Iff.rfl ?_)))
    · constructor
      · rintro ⟨u,z,ru,rz,huz⟩
        let U : X := ⟨u,lift (typed ru)⟩
        let V : X := ⟨z,lift (typed rz)⟩
        refine ⟨e U,e V,inside U,inside V,(lookupIff B hs hb x U).mp ru,
          (lookupIff B hs hb y V).mp rz,?_⟩
        rw [B.inj.eq_iff,← Subtype.val_inj,B.edgeEq,← mem (typed ru) (typed rz)]
        exact huz
      · rintro ⟨u,z,du,dz,ru,rz,huz⟩
        obtain ⟨u,rfl⟩ := (B.domEq _).mp du
        obtain ⟨z,rfl⟩ := (B.domEq _).mp dz
        have a' := (lookupIff B hs hb x u).mpr ru
        have b' := (lookupIff B hs hb y z).mpr rz
        rw [B.inj.eq_iff,← Subtype.val_inj,B.edgeEq] at huz
        exact ⟨_,_,a',b',by rwa [mem (typed a') (typed b')]⟩
    · constructor
      · rintro ⟨u,hu,ru⟩
        let U : X := ⟨u,lift (typed ru)⟩
        exact ⟨_,inside U,(B.predEq U).mpr ((hp _).mp hu).2,(lookupIff B hs hb x U).mp ru⟩
      · rintro ⟨u,du,hu,ru⟩
        obtain ⟨u,rfl⟩ := (B.domEq _).mp du
        have a' := (lookupIff B hs hb x u).mpr ru
        exact ⟨_,(hp _).mpr ⟨typed a',(B.predEq _).mp hu⟩,a'⟩
    · constructor
      · intro allH k dk hk
        obtain ⟨z,rfl⟩ := (B.domEq _).mp dk
        have hz := (B.edgeEq z n).mp hk
        obtain ⟨u,app,seq⟩ := seqSnoc B hb z hz
        obtain ⟨f,af,rh⟩ := allH z.val hz
        have ef : f = u := extSet B.ctx.H fun i => (af i).trans (app i).symm
        exact (ih x (child t x y).1 seq).mp (ef ▸ rh)
      · intro allT z hz
        let Z : X := ⟨z,lift hz⟩
        obtain ⟨u,app,seq⟩ := seqSnoc B hb Z hz
        exact ⟨u,app,(ih x (child t x y).1 seq).mpr (allT _ (inside Z) ((B.edgeEq _ _).mpr hz))⟩


private theorem hitTable {n a : X} {v : Env} {t : M} (ht : Seq D e n v t)
    (ha : E a.val n.val) {T : Answers} (hon : honest w T) (c : ℕ) :
    Internal.Hit E P o D.ops.zero.val r n.val a.val (η c).val (η v.length).val t ↔
      T (e n) (e a) v c [] := by
  obtain ⟨d,op,_⟩ := operationExists B.ctx true r n.val
  obtain ⟨ed,p,g,he,hp,hg,_,hit⟩ :=
    (Internal.rows B.ctx.H B.ctx.ho B.ctx.Lw B.ctx.R r n.val d op).2.2.2 (fun z => z _ ha)
  have empty : Seq D e n [] D.ops.zero.val :=
    ⟨emptySeq B.ctx n.val,fun i => Fin.elim0 i⟩
  refine (hit (η v.length) (η c) t a.val).trans ?_
  have aux (s) (h : Pad E o D.ops.zero.val n.val (η v.length).val t a.val s) :=
    transfer B he hp hg (freeOfPad B (a := a) ht h) hon c empty
  constructor
  · rintro ⟨s,h,q⟩
    exact (aux s ((padSpec B.ctx ![o,D.ops.zero.val,n.val,(η v.length).val,t,a.val,s] 0 1 2 3 4 5 6).mp h)).mp q
  · intro q
    obtain ⟨s,h⟩ := padExists B.ctx (η v.length) ht.1 ha
    refine ⟨s,?_,(aux s h).mpr q⟩
    rw [padSpec B.ctx]
    exact h

private theorem extTest {n y : X} {v : Env} {t : M} (ht : Seq D e n v t)
    {T : Answers} (hon : honest w T) (c : ℕ) :
    (∀ x, E x y.val ↔ E x n.val ∧
      Internal.Hit E P o D.ops.zero.val r n.val x (η c).val (η v.length).val t) ↔
    ∀ b, dom w b → (edge w b (e y) ↔ edge w b (e n) ∧ T (e n) b v c []) := by
  constructor
  · intro h b hb
    obtain ⟨x,rfl⟩ := (B.domEq b).mp hb
    rw [B.edgeEq,B.edgeEq,h]
    exact and_congr_right fun hx => hitTable B ht hx hon c
  · intro h x
    by_cases hx : E x m
    · let a : X := ⟨x,hx⟩
      have g := h (e a) ((B.domEq _).mpr ⟨a,rfl⟩)
      rw [B.edgeEq,B.edgeEq] at g
      exact g.trans (and_congr_right fun hn => (hitTable B (a := a) ht hn hon c).symm)
    · exact iff_of_false (fun g => hx (B.tr _ y.property x g))
        (fun g => hx (B.tr _ n.property x g.1))

omit B in
theorem sectionCorrect : Expected.sectionCorrect.{u} := by
  intro M _ E o D P Z ho L R wf r m tr w e inj domW mem pred T hon n y c v
  have C : Context D P := ⟨Z,ho,L,R⟩
  have B : Base P D r m w e := ⟨C,(standard C wf).1,tr,inj,domW,mem,pred⟩
  obtain ⟨d,op,_⟩ := operationExists C true r n.val
  have pres := (Internal.rows Z ho L R r n.val d op).1
    (D.ops.num v.length) (D.ops.num c)
  have widthEq : (width D (D.ops.num c)).val = (D.ops.num (run .width 0 0 c)).val :=
    congrArg Subtype.val (L.compute_num .width 0 0 c)
  have ok : (¬ E (D.ops.succ (D.ops.num v.length)).val (width D (D.ops.num c)).val) ↔
      ¬ v.length + 1 < run .width 0 0 c := by
    rw [widthEq]
    exact not_congr (L.lt_num (v.length + 1) _)
  constructor
  · rintro ⟨hc,hl,hv,g⟩
    obtain ⟨t,st⟩ := (seqIff B n v).mp hv
    refine ⟨_,(pres t y.val).mpr ⟨⟨(L.accept_num true 0 c).mpr hc,ok.mpr hl,st.1⟩,
      (extTest B (y := y) st hon c).mpr g⟩,rfl,rfl,st.2⟩
  · rintro ⟨⟨code,arity,t⟩,hp,ec,ea,hv⟩
    dsimp only at ec ea
    subst code arity
    obtain ⟨⟨hc,hl,ht⟩,g⟩ := (pres t y.val).mp hp
    have st : Seq D e n v t := ⟨ht,hv⟩
    exact ⟨(L.accept_num true 0 c).mp hc,ok.mp hl,(seqIff B n v).mpr ⟨t,st⟩,
      (extTest B (y := y) st hon c).mp g⟩

end PC2D1.FND06.LevelCertificates.TruthBits

namespace PC2D1.FND06.LevelCertificates
open Certificate Birth TruthBits

private theorem remap {X : Type} [Encodable X] {p : RealCode → RealCode → X → Prop}
    (i j : ℕ) (h : Ar p) : Ar (fun _ z x => p (page z i) (page z j) x) := by
  induction h with
  | eq a b => exact Ar.eq a b
  | lt a b => exact Ar.lt a b
  | left a => exact Ar.right (tNumPair (tFixed i) a)
  | right a => exact Ar.right (tNumPair (tFixed j) a)
  | and _ _ a b => exact Ar.and a b
  | or _ _ a b => exact Ar.or a b
  | iff _ _ a b => exact Ar.iff a b
  | imp _ _ a b => exact Ar.imp a b
  | neg _ a => exact Ar.neg a
  | all e _ a => exact Ar.all e a
  | ex e _ a => exact Ar.ex e a

local macro "geometryAr" : tactic => `(tactic|
  with_reducible
    repeat' first
      | apply Ar.and | apply Ar.or | apply Ar.iff | apply Ar.neg | apply Ar.imp
      | apply Ar.all | apply Ar.ex | apply Ar.lt | apply Ar.eq | apply Ar.left | apply Ar.right
      | exact enumPR ℕ | exact enumPR Env
      | exact tId | apply tFst | apply tSnd | apply tGet | apply tSome | apply tCons
      | apply tAppend | apply tLen | apply tEncode | apply tFixed
      | apply tRowsectionAt | apply tRowdomain | apply tRowedge | apply tRowPredicate
      | apply tNumPair | apply tStat | apply tInc | apply tRowlevelAt | apply tRowindexOf)

set_option maxHeartbeats 5000000 in
private theorem arShapeCode : Ar (fun _ w (_ : ℕ) => shape w) := by
  simp only [shape,Certificate.stage,time,index,member,dom,edge,bit]
  geometryAr

set_option maxHeartbeats 5000000 in
private theorem arRecCode : Ar (fun _ w (_ : ℕ) => recursion w) := by
  simp only [recursion,Certificate.stage,time,index,Birth.next,member,legal,validNumbers,
    List.mem_iff_append,sectionBit,dom,edge,bit]
  geometryAr

set_option maxHeartbeats 2000000 in
private theorem arNumbersCode : Ar (fun r z (_ : ℕ) => numeric (page z 0) r (page z 2)) := by
  simp only [numeric,member,dom,edge,bit,page]
  geometryAr

theorem Certificate.complexity : Certificate.Expected.complexity :=
  Ar.and (remap 0 0 arShapeCode) (Ar.and (remap 0 0 arRecCode)
    (Ar.and arNumbersCode (Ar.and (remap 0 0 Birth.orderArithmetic)
      (remap 0 1 TruthBits.arithmeticTables))))

end PC2D1.FND06.LevelCertificates

namespace PC2D1.FND06.LevelCertificates.Certificate
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Omega Core.Truth Codes Birth TruthBits
open Core.Constructible (level hierarchyLaws)
open private extSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private later from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Hierarchy
variable {M : Type u} [Nonempty M] {E : M → M → Prop} {o m r i : M}
  {D : Machine E o} {P : Programs} {w : RealCode} {e : Members E m → ℕ}
local notation "X" => Members E m
local notation "η" => D.ops.num
variable (C : Context D P) (B : Data w P D r i m e)
  (hm : level E P false true r i m)

include B in
private theorem inDom (x : X) : dom w (e x) := (B.domain _).mpr ⟨x,rfl⟩
include B in
private theorem atIndex (x : X) : index w (e x) ↔ E x.val i :=
  (and_iff_right (inDom B x)).trans (B.index x)
include B in
private theorem atTime (x y : X) : time w (e x) (e y) ↔ E x.val i ∧ E y.val i ∧ E x.val y.val :=
  and_congr (atIndex B x) (and_congr (atIndex B y) (B.mem x y))
include B in
private theorem atStage (x y : X) : stage w (e x) (e y) ↔
    E x.val i ∧ level E P false true r x.val y.val :=
  and_congr (atIndex B x) ((and_iff_right (inDom B y)).trans (B.stage x y))

include C B hm in
private theorem encodeShape (lim : OrdinalRec.limitAt E i) (wf : FoundedOn E i) :
    shape w ∧ WellFounded (time w) := by
  have L := hierarchyLaws C false true r
  obtain ⟨oi,tr,_,sub,un,ht⟩ := L.2.1 i m hm
  have idx (j) (hj : E j i) := ((ht rfl j).mp hj).1
  constructor
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro a b ha hb same
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha
      obtain ⟨y,rfl⟩ := (B.domain _).mp hb
      apply congrArg e
      apply Subtype.ext
      apply extSet C.H
      intro z
      by_cases hz : E z m
      · let Z : X := ⟨z,hz⟩
        simpa only [member,inDom B,B.mem,true_and] using same (e Z)
      · exact iff_of_false (fun h => hz (tr _ x.property _ h)) (fun h => hz (tr _ y.property _ h))
    · intro a b ha hb
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha.1
      obtain ⟨y,rfl⟩ := (B.domain _).mp hb.1
      exact (atIndex B y).mpr (oi.1 _ ((atIndex B x).mp ha) _ ((B.mem y x).mp hb.2))
    · intro a b ha hb
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha.1
      obtain ⟨y,rfl⟩ := (B.domain _).mp hb.1
      rw [B.mem,B.mem,B.inj.eq_iff,← Subtype.val_inj]
      exact oi.2.2.2.1 _ ((atIndex B x).mp ha) _ ((atIndex B y).mp hb)
    · intro a b c hab hbc
      obtain ⟨x,rfl⟩ := (B.domain _).mp hab.1.1
      obtain ⟨y,rfl⟩ := (B.domain _).mp hab.2.1.1
      obtain ⟨z,rfl⟩ := (B.domain _).mp hbc.2.1.1
      obtain ⟨hx,hy,hxy⟩ := (atTime B x y).mp hab
      obtain ⟨_,hz,hyz⟩ := (atTime B y z).mp hbc
      exact (atTime B x z).mpr ⟨hx,hz,oi.2.2.2.2 _ hx _ hy _ hz ⟨hxy,hyz⟩⟩
    · intro a ha
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha.1
      have hx := (atIndex B x).mp ha
      obtain ⟨l,hl,xl⟩ := later C.H oi lim hx
      exact ⟨_,(atTime B x ⟨l,idx l hl⟩).mpr ⟨hx,hl,xl⟩⟩
    · intro a ha
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha.1
      have hx := (atIndex B x).mp ha
      obtain ⟨n,hn,_⟩ := L.1 _ (ordMember oi hx)
      exact ⟨_,(atStage B x ⟨n,(sub _ _ hx hn).2.1⟩).mpr ⟨hx,hn⟩⟩
    · intro a b c hab hac
      obtain ⟨x,rfl⟩ := (B.domain _).mp hab.1.1
      obtain ⟨y,rfl⟩ := (B.domain _).mp hab.2.1
      obtain ⟨z,rfl⟩ := (B.domain _).mp hac.2.1
      obtain ⟨hx,hy⟩ := (atStage B x y).mp hab
      exact congrArg e (Subtype.ext ((L.1 _ (ordMember oi hx)).unique hy ((B.stage _ _).mp hac.2.2)))
    · intro a ha
      obtain ⟨x,rfl⟩ := (B.domain _).mp ha
      obtain ⟨j,hj,n,hn,hx⟩ := (un lim _).mp x.property
      let N : X := ⟨n,(sub _ _ hj hn).2.1⟩
      exact ⟨_,_,(atStage B ⟨j,idx j hj⟩ N).mpr ⟨hj,hn⟩,(B.mem x N).mpr hx⟩
  · have acc (x : Members E i) : Acc (time w) (e ⟨x.val,idx _ x.property⟩) := by
      induction x using WellFounded.induction wf with
      | h x ih =>
        constructor
        intro b hb
        obtain ⟨y,rfl⟩ := (B.domain _).mp hb.1.1
        obtain ⟨hy,_,hyx⟩ := (atTime B _ _).mp hb
        exact ih ⟨y.val,hy⟩ hyx
    constructor
    intro a
    constructor
    intro b hb
    obtain ⟨x,rfl⟩ := (B.domain _).mp hb.1.1
    exact acc ⟨x.val,(atIndex B x).mp hb.1⟩


include C B hm in
private theorem encodeNum (wf : FoundedOn E o) (hr : setIncl E r o)
    (pred : ∀ x, bit w (.predicate (e x)) ↔ E x.val r) :
    ∃ u, numeric w (fun k => E (η k).val r) u := by
  classical
  have tr := ((hierarchyLaws C false true r).2.1 i m hm).2.1
  have st := (standard C wf).1
  let u := fun l : ℕ => ∃ x, e x = l.unpair.1 ∧ x.val = (η l.unpair.2).val
  have read (j k) : u (Nat.pair j k) ↔ ∃ x, e x = j ∧ x.val = (η k).val := by
    simp only [u,Nat.unpair_pair]
  have mem (z : M) (k : ℕ) : E z (η k).val ↔ ∃ l < k, z = (η l).val := by
    constructor
    · intro h
      obtain ⟨l,hl⟩ := st ⟨z,(omegaOrder E C.H o C.ho).1 _ (η k).property _ h⟩
      have eq : (η l).val = z := congrArg Subtype.val hl
      exact ⟨l,(C.Lw.lt_num l k).mp (eq.symm ▸ h),eq.symm⟩
    · rintro ⟨l,h,rfl⟩
      exact (C.Lw.lt_num l k).mpr h
  refine ⟨u,?_,?_⟩
  · intro a k
    rw [read]
    constructor
    · rintro ⟨x,rfl,hx⟩
      refine ⟨inDom B x,?_,?_⟩
      · intro b
        constructor
        · rintro ⟨db,hb⟩
          obtain ⟨y,rfl⟩ := (B.domain b).mp db
          have g := (B.mem y x).mp hb
          rw [hx,mem] at g
          obtain ⟨j,hj,eq⟩ := g
          exact ⟨j,hj,(read _ _).mpr ⟨y,rfl,eq⟩⟩
        · rintro ⟨j,hj,h⟩
          obtain ⟨y,rfl,eq⟩ := (read _ _).mp h
          exact ⟨inDom B y,(B.mem _ _).mpr (by rw [hx,eq]; exact (C.Lw.lt_num j k).mpr hj)⟩
      · intro j hj
        have g : E (η j).val x.val := by rw [hx]; exact (C.Lw.lt_num _ _).mpr hj
        let y : X := ⟨_,tr _ x.property _ g⟩
        exact ⟨_,⟨inDom B y,(B.mem y x).mpr g⟩,(read _ _).mpr ⟨y,rfl,rfl⟩⟩
    · rintro ⟨da,edgeAll,allEdge⟩
      obtain ⟨x,rfl⟩ := (B.domain a).mp da
      refine ⟨x,rfl,extSet C.H fun z => ?_⟩
      rw [mem]
      constructor
      · intro h
        let y : X := ⟨z,tr _ x.property _ h⟩
        obtain ⟨j,hj,q⟩ := (edgeAll _).mp ⟨inDom B y,(B.mem y x).mpr h⟩
        obtain ⟨t,et,eq⟩ := (read _ _).mp q
        exact ⟨j,hj,(congrArg Subtype.val (B.inj et)).symm.trans eq⟩
      · rintro ⟨j,hj,rfl⟩
        obtain ⟨b,h,q⟩ := allEdge j hj
        obtain ⟨t,rfl,eq⟩ := (read _ _).mp q
        exact eq ▸ (B.mem t x).mp h.2
  · intro a da
    obtain ⟨x,rfl⟩ := (B.domain a).mp da
    rw [pred]
    constructor
    · intro h
      obtain ⟨k,hk⟩ := st ⟨x.val,hr _ h⟩
      have eq : (η k).val = x.val := congrArg Subtype.val hk
      exact ⟨k,(read _ _).mpr ⟨x,rfl,eq.symm⟩,by change E (η k).val r; rwa [eq]⟩
    · rintro ⟨k,q,h⟩
      obtain ⟨y,hy,eq⟩ := (read _ _).mp q
      rwa [← B.inj hy,eq]


include C B hm in
private theorem encodeRec (wf : FoundedOn E o)
    (pred : ∀ x, bit w (.predicate (e x)) ↔ E x.val r) : recursion w := by
  have L := hierarchyLaws C false true r
  obtain ⟨oi,tr,_,sub,_,ht⟩ := L.2.1 i m hm
  have idx (j) (hj : E j i) := ((ht rfl j).mp hj).1
  constructor
  · intro a b st noPrev x
    obtain ⟨j,rfl⟩ := (B.domain _).mp st.1.1
    obtain ⟨n,rfl⟩ := (B.domain _).mp st.2.1
    obtain ⟨ji,hn⟩ := (atStage B j n).mp st
    have oj := ordMember oi ji
    have noSn : ¬ ∃ k, nextSet E k j.val := by
      rintro ⟨k,hk⟩
      have ki := oi.1 j.val ji k ((hk k).mpr (.inr rfl))
      let u : X := ⟨k,idx k ki⟩
      exact noPrev ⟨_,(atIndex B u).mpr ki,(Birth.nextIff B tr u j).mpr hk⟩
    constructor
    · rintro ⟨dx,g⟩
      obtain ⟨x,rfl⟩ := (B.domain _).mp dx
      have hx := (B.mem x n).mp g
      have ne : ¬ voidSet E j.val :=
        fun h => (show voidSet E n.val from (L.2.1 _ _ hn).2.2.1 h) _ hx
      obtain ⟨k,kj,s,hs,h⟩ := ((L.2.1 _ _ hn).2.2.2.2.1 ⟨ne,noSn⟩ _).mp hx
      have ki := oi.1 _ ji _ kj
      let u : X := ⟨k,idx k ki⟩
      let v : X := ⟨s,(sub _ _ ki hs).2.1⟩
      exact ⟨_,_,(atTime B u j).mpr ⟨ki,ji,kj⟩,(atStage B u v).mpr ⟨ki,hs⟩,
        inDom B x,(B.mem x v).mpr h⟩
    · rintro ⟨k,s,t,f,dx,hx⟩
      obtain ⟨k,rfl⟩ := (B.domain _).mp f.1.1
      obtain ⟨s,rfl⟩ := (B.domain _).mp f.2.1
      obtain ⟨x,rfl⟩ := (B.domain _).mp dx
      have kj := ((atTime B k j).mp t).2.2
      have hs := (B.stage k s).mp f.2.2
      exact ⟨inDom B _,(B.mem x n).mpr (((L.2.1 _ _ hn).2.2.2.1 _ _ kj hs).1 _
        ((B.mem x s).mp hx))⟩
  · intro a b u v h g next'
    obtain ⟨j,rfl⟩ := (B.domain _).mp h.1.1
    obtain ⟨n,rfl⟩ := (B.domain _).mp h.2.1
    obtain ⟨l,rfl⟩ := (B.domain _).mp g.1.1
    obtain ⟨d,rfl⟩ := (B.domain _).mp g.2.1
    obtain ⟨ji,hn⟩ := (atStage B _ _).mp h
    obtain ⟨li,hd⟩ := (atStage B _ _).mp g
    have jl := (Birth.nextIff B tr j l).mp next'
    have op := ((L.2.1 _ _ hd).2.2.2.1 _ _ ((jl _).mpr (.inr rfl)) hn).2.2 jl
    obtain ⟨pres,total,exhaust,_⟩ := Internal.rows C.H C.ho C.Lw C.R r n.val d.val op
    have subn := (sub _ _ ji hn).1
    have cover := (presentations C.H C.ho C.Lw C.R wf r n.val m subn e B.inj).1
    constructor
    · intro y dy
      obtain ⟨y,rfl⟩ := (B.domain _).mp dy
      rw [B.mem,exhaust]
      constructor
      · rintro ⟨k,c,t,hc⟩
        have hp := (pres k c t y.val).mpr hc
        obtain ⟨a,b,coord⟩ := cover _ _ hp
        exact ⟨a,b,(B.sections n y a b).mpr ⟨_,hp,coord⟩⟩
      · rintro ⟨c,v,s⟩
        obtain ⟨⟨a,k,t⟩,hp,_⟩ := (B.sections n y c v).mp s
        obtain ⟨ha,hk,_⟩ := Canonical.bounds C hp
        exact ⟨⟨k,hk⟩,⟨a,ha⟩,t,(pres _ _ _ _).mp hp⟩
    · rintro c v ⟨validC,wid,entries⟩
      have base : TruthBits.Base P D r m w e :=
        ⟨C,(standard C wf).1,tr,B.inj,B.domain,B.mem,pred⟩
      obtain ⟨t,ht'⟩ := (TruthBits.seqIff base n v).mp entries
      have hw : ¬ E (D.ops.succ (η v.length)).val (width D (η c)).val := by
        change ¬ E (η (v.length + 1)).val (D.compute .width (η 0) (η 0) (η c)).val
        rwa [C.Lw.compute_num,C.Lw.lt_num]
      obtain ⟨y,⟨hy,ext⟩,_⟩ := total (η v.length) (η c) t
        ⟨(C.Lw.accept_num true _ _).mpr validC,hw,ht'.1⟩
      let Y : X := ⟨y,tr _ d.property _ hy⟩
      have hp := (pres (η v.length) (η c) t y).mpr
        ⟨⟨(C.Lw.accept_num true _ _).mpr validC,hw,ht'.1⟩,ext⟩
      exact ⟨_,⟨inDom B Y,(B.mem Y d).mpr hy⟩,
        (B.sections n Y c v).mpr ⟨_,hp,rfl,rfl,ht'.2⟩⟩

private theorem join (w a u : RealCode) : ∃ z, page z 0 = w ∧ page z 1 = a ∧ page z 2 = u := by
  let z := fun n : ℕ => (if n.unpair.1 = 0 then w else if n.unpair.1 = 1 then a else u) n.unpair.2
  refine ⟨z,?_,?_,?_⟩ <;> funext k <;> simp [page,z]

theorem existence : Expected.existence.{u} := by
  intro M _ E o D P Z ho laws rep wf r i m q c hr W hm lim wi ci
  have C : Context D P := ⟨Z,ho,laws,rep⟩
  obtain ⟨w,e,B,checkW,pred,ord⟩ :=
    Birth.existsChecked Z ho laws rep wf r i m q c W hm lim wi ci
  obtain ⟨sh,fw⟩ := encodeShape C B hm lim wi
  have recW := encodeRec C B hm wf pred
  obtain ⟨u,num⟩ := encodeNum C B hm wf hr pred
  obtain ⟨a,hon,_⟩ := tableExists w
  have tr := ((hierarchyLaws C false true r).2.1 _ _ hm).2.1
  have sec : sections w (answers a) := by
    intro n y k v dn dy
    obtain ⟨n,rfl⟩ := (B.domain _).mp dn
    obtain ⟨y,rfl⟩ := (B.domain _).mp dy
    exact (B.sections n y k v).trans
      (sectionCorrect Z ho laws rep wf r m tr w e B.inj B.domain B.mem pred _ hon n y k v).symm
  obtain ⟨z,h0,h1,h2⟩ := join w a u
  refine ⟨z,e,?_⟩
  rw [accepts,tests,h0,h1,h2]
  exact ⟨⟨⟨sh,recW,num,checkW,hon,sec⟩,fw⟩,B,pred,ord⟩

end PC2D1.FND06.LevelCertificates.Certificate

namespace PC2D1.FND06.LevelCertificates.Certificate
open JointFoundations.FND02 JointFoundations.FND02.Core
open Core.Absolute Core.Canonical Core.Omega Core.Truth Codes Birth TruthBits
open Core.Constructible (level hierarchyLaws)
open PC2D1.FND06.Constructible

/-- In the inner model both the certificate and the enumerations are sets of
that model. Its own omega and its own notion of well-foundedness are used. -/
theorem internalCertificates :
    ∃ (P : Programs) (q c : Form (Fin 3)),
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ o, leastInductive E o → ∀ r, setIncl E r o →
        let S := relativeL E P r
        Core.innerModel E Core.ZFC S ∧
        ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧
          CountableLevels.InClass E P q c S w a ∧
          ∃ D : Machine (sub E S) w, D.Laws ∧ D.represents P ∧
            InternalCertificateChecks.Result D P c a :=
  InternalCertificateChecks.bridge Internal.packed Internal.rows

/-- The checks on diagrams use exactly the arithmetic predicate on the three
pages when the number and string sorts are interpreted in standard coordinates. -/
theorem diagramArithmetic :
    Ar (fun r z (_ : ℕ) =>
      (InternalCertificateChecks.pages z).tests InternalCertificateChecks.standard r) := by
  have same (r z : RealCode) : (InternalCertificateChecks.pages z).tests
      InternalCertificateChecks.standard r ↔ tests r z := InternalCertificateChecks.agreement r z
  simp only [same]
  exact complexity

/-- A single interpretation simultaneously realizes the truth and order bits,
the limit ordinal and the initial segments of the resulting well-order. -/
theorem interpretation (r z : RealCode) (hz : accepts r z) :
    let w := page z 0
    ∃ f R, Copy w f ∧ Segment (dom w) f r w R ∧
      (∀ x y, dom w x → dom w y → (lt w x y ↔ R (f x) (f y))) ∧
      (∀ x, dom w x → (bit w (.predicate x) ↔ ∃ k, f x = vn k ∧ r k)) ∧
      (∀ n, dom w n → ∀ a v c h,
        answers (page z 1) n a v c h ↔ setTruth (dom w) f r (f n) a v c h) ∧
      (∃ I : V, I.IsOrdinal ∧ Countable {x : V // x ∈ I} ∧
        (∀ x ∈ I, ∃ y ∈ I, x ∈ y) ∧
        (∀ x : V, x ∈ I ↔ ∃ j, index w j ∧ f j = x) ∧
        ∀ j l, index w j → index w l → (time w j l ↔ f j ∈ f l)) ∧
      (∀ X, (∃ x, dom w x ∧ f x = X) ↔ ∃ j n, stage w j n ∧ X ∈ f n) ∧
      (∀ j n, stage w j n → (∀ X ∈ f n, ∀ Y ∈ X, Y ∈ f n) ∧
        IsWellOrder {X : V // X ∈ f n} (fun X Y => R X.val Y.val) ∧
        ∀ k s, time w k j → stage w k s → ∀ X ∈ f s,
          X ∈ f n ∧ ∀ Y ∈ f n, Y ∉ f s → R X Y ∧ ¬ R Y X) ∧
      IsWellOrder {X : V // ∃ x, dom w x ∧ f x = X} (fun X Y => R X.val Y.val) ∧
      ∀ j l n d, stage w j n → stage w l d → Birth.next w j l →
        ∀ X ∈ f d, X ∉ f n → ∃ c v, leastData (dom w) f r R (f n) X c v := by
  obtain ⟨f,R,C,S,ord,pred,sat⟩ := CertificateSegment.segmentSound r z hz
  obtain ⟨height,cover,levels,order,least⟩ :=
    CertificateSegment.hierarchy _ _ _ _ hz.1.1 hz.2 C S
  refine ⟨f,R,C,S,ord,pred,sat,height,cover,?_,order.isWellOrder,least⟩
  intro j n hn
  obtain ⟨tr,wo,ini⟩ := levels j n hn
  exact ⟨tr,wo.isWellOrder,ini⟩

theorem sound : Expected.sound := by
  intro r z hz
  obtain ⟨f,R,C,S,ord,pred,sat,_⟩ := interpretation r z hz
  exact ⟨f,R,C,S,ord,pred,sat⟩

/-- In a nonzero limit ordinal, external well-foundedness of the indices
already gives standard natural numbers. -/
theorem foundedOmega {M : Type u} [Nonempty M] {E : M → M → Prop} {o i : M}
    (Z : modelsZF E) (ho : leastInductive E o) (oi : isOrdSet E i)
    (lim : OrdinalRec.limitAt E i) (wi : FoundedOn E i) : FoundedOn E o := by
  have cmp := ordinalComparison E Z o i (Verify.omegaOrd Z ho) oi
  have sub : setIncl E o i := by
    apply cmp.2.2.2.1.mpr
    rcases cmp.1 with h | h | h
    · exact .inl h
    · exact .inr h
    rcases ((omegaOrder E Z o ho).2 i h).2.2.1 with zero | ⟨j,_,succ⟩
    · exact (lim.1 zero).elim
    · exact (lim.2 ⟨j,succ⟩).elim
  exact InvImage.wf (fun x : Members E o => (⟨x.val,sub x.val x.property⟩ : Members E i)) wi

/-- The ambient version needs only the externally countable well-ordered
height. The enumerated level need not be countable inside L[r]. -/
theorem atLimit {M : Type u} [Nonempty M] {E : M → M → Prop} {o : M}
    {D : Machine E o} {P : Programs} {q c : Form (Fin 3)} {r i m : M}
    (C : Context D P) (hr : setIncl E r o) (W : Laws E P true r q c)
    (hm : level E P false true r i m) (lim : OrdinalRec.limitAt E i)
    (wi : FoundedOn E i) (ci : Countable (Members E i)) :
    ∃ z e, accepts (fun k => E (D.ops.num k).val r) z ∧
      Data (page z 0) P D r i m e ∧
      (∀ x, bit (page z 0) (.predicate (e x)) ↔ E x.val r) ∧
      ∀ x y, lt (page z 0) (e x) (e y) ↔ At E true r c x.val y.val := by
  have wf := foundedOmega C.H C.ho ((hierarchyLaws C false true r).2.1 i m hm).1 lim wi
  exact existence C.H C.ho C.Lw C.R wf r i m q c hr W hm lim wi ci


/-- Both meanings of countability for the same levels and order. The first
certificate lives in the inner model. The second is a real in the ambient
universe and uses only the ambient countability of the limit ordinal. -/
theorem certificates :
    ∃ (P : Programs) (q c : Form (Fin 3)),
    ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E →
      ∀ o, leastInductive E o → ∀ r, setIncl E r o →
        let S := relativeL E P r
        let I := sub E S
        Core.innerModel E Core.ZFC S ∧
        ∃ (_ : Nonempty S) (w a : S), w.val = o ∧ a.val = r ∧
          CountableLevels.InClass E P q c S w a ∧
          ∃ D : Machine I w, D.Laws ∧ D.represents P ∧
            InternalCertificateChecks.Result D P c a ∧
            ∀ i m, level I P false true a i m → OrdinalRec.limitAt I i →
              FoundedOn I i → Countable (Members I i) →
              ∃ z e, accepts (fun k => I (D.ops.num k).val a) z ∧
                Data (page z 0) P D a i m e ∧
                (∀ x, bit (page z 0) (.predicate (e x)) ↔ I x.val a) ∧
                ∀ x y, lt (page z 0) (e x) (e y) ↔ At I true a c x.val y.val := by
  obtain ⟨P,q,c,H⟩ := internalCertificates.{u}
  refine ⟨P,q,c,?_⟩
  intro M _ E Z o ho r hr
  obtain ⟨K,inst,w,a,hw,ha,cl,D,law,rep,inside⟩ := H E Z o ho r hr
  have ZI : modelsZF (sub E (relativeL E P r)) :=
    fun σ h => K.2.2 σ ((memZFC σ).mpr (.inr h))
  have C : Context D P := ⟨ZI,cl.1,law,rep⟩
  refine ⟨K,inst,w,a,hw,ha,cl,D,law,rep,inside,?_⟩
  intro i m hm lim wi ci
  exact atLimit C cl.2.1 cl.2.2.2.1 hm lim wi ci

end PC2D1.FND06.LevelCertificates.Certificate
