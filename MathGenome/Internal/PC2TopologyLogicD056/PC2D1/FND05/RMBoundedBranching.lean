import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMBoundedBranching
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMTrees
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.RMBoundedBranching
open PC2D1.FND04 TwoSort RM RMRecords Henkin RMGraphs RMTrees Function
open Arithmetic (zero succ)
open RMLogic.Derivation FOL.SubProof
open FOL.Formula (leafCode)
open HilbertSyntax (Pattern)
open private Cond refineOne extend refute Witness from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMRecords
open private code liftSet unchanged from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RMLogicDerivation
open private liftSub from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
local notation "D" => Derives RCA0
local infixr:40 " ⟹ " => Formula.imp
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

def Full (w : World) := ∀ i a, w.holds (.allSet i a) ↔ ∀ j, w.holds (a.instSet i j)

private theorem renameSet (a : Formula) (i j : Nat) (hj : j ∉ a.fs) :
    (Formula.allSet j (a.instSet i j)).Alpha (.allSet i a) := by
  have h := code a v v (update id i j) id [] [] [i] [j]
  have k := code a v v id id [] [] [i] [i]
  have f (z : Nat) (_ : z ∈ a.fv) :
      (v z).relabel (leafCode []) = liftSub v (leafCode [] z) := by
    simp [v,FirstOrder.Language.Term.relabel,leafCode,liftSub]
  have g (z : Nat) : leafCode [i] (id z) = liftSet id (leafCode [i] z) := by
    by_cases e : z = i <;> simp [leafCode,liftSet,e]
  have r := k f (fun z _ => g z)
  rw [show v = (FirstOrder.Language.Term.var : Nat → Tm) from rfl, unchanged] at r
  unfold Formula.Alpha
  simp only [Formula.alphaCode,Formula.instSet]
  congr 1
  refine (h f ?_).trans r.symm
  intro z hz
  rw [← g]
  have e : z ≠ j := fun eq => hj (eq ▸ hz)
  by_cases u : z = i
  · subst z; simp [leafCode]
  · simp [leafCode,u,e]

private def SW (a q : Formula) := ∀ i b, a = Formula.allSet i b →
  D (q ⟹ a) ∨ ∃ j, D (q ⟹ (b.instSet i j).neg)

private theorem stage (p : Cond) (a : Formula) :
    ∃ q : Cond, D (q.val ⟹ p.val) ∧ (D (q.val ⟹ a) ∨ D (q.val ⟹ a.neg)) ∧
      Witness a q.val ∧ SW a q.val := by
  by_cases e : ∃ i b, a = Formula.allSet i b
  · obtain ⟨i,b,rfl⟩ := e
    by_cases h : D (p.val ⟹ .allSet i b)
    · exact ⟨p,assumeD _,.inl h,fun _ _ _ => .inl h,fun _ _ _ => .inl h⟩
    let j := fresh (p.val.fs ∪ b.fs)
    have hj : j ∉ p.val.fs ∪ b.fs := fun u => lt_irrefl j (freshGt _ _ u)
    simp only [Finset.mem_union,not_or] at hj
    have bad : ¬ D (p.val ⟹ b.instSet i j) := fun d => h
      (composeD (alphaImp (renameSet b i j hj.2))
        ⟨.mp (.distSet j _ _ hj.1) (.genSet j d.some)⟩)
    have ins : D (Formula.allSet i b ⟹ b.instSet i j) := ⟨.instSet i b _ _ rfl⟩
    refine ⟨⟨_,extend bad⟩,leftD ..,.inr (composeD (contraposeD ins) (rightD ..)),
      (fun _ _ e => nomatch e),?_⟩
    rintro _ _ e
    cases e
    exact .inr ⟨j,rightD ..⟩
  obtain ⟨q,h,k,u⟩ := refineOne p a
  exact ⟨q,h,k,u,fun i b r => (e ⟨i,b,r⟩).elim⟩

private theorem fullProof (a : Formula) (h : ∀ w : World, Full w → w.holds a) : D a := by
  classical
  by_contra fail
  have ini : ¬ D a.neg.neg := fun d => fail (mp
    ⟨.taut (n := 1) (.imp (.neg (.neg (.letter 0))) (.letter 0)) (fun _ => a)
      (by intro u; simp only [Pattern.eval]; cases u 0 <;> decide)⟩ d)
  have : Nonempty Formula := ⟨a⟩
  obtain ⟨f,hf⟩ := exists_surjective_nat Formula
  let c : Nat → Cond := Nat.rec ⟨_,ini⟩ (fun n p => (stage p (f n)).choose)
  have st (n) : D ((c (n+1)).val ⟹ (c n).val) ∧
      (D ((c (n+1)).val ⟹ f n) ∨ D ((c (n+1)).val ⟹ (f n).neg)) ∧
      Witness (f n) (c (n+1)).val ∧ SW (f n) (c (n+1)).val :=
    (stage (c n) (f n)).choose_spec
  let H := fun b => ∃ n, D ((c n).val ⟹ b)
  have later {b n} (d : D ((c n).val ⟹ b)) {m} (l : n ≤ m) : D ((c m).val ⟹ b) := by
    induction l with
    | refl => exact d
    | step _ ih => exact composeD ih (st _).1
  have hn (b : Formula) : H b.neg ↔ ¬ H b := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      exact (c (max i j)).property (refute (later y (le_max_right ..)) (later x (le_max_left ..)))
    · obtain ⟨n,rfl⟩ := hf b
      exact fun no => ⟨n+1,(st n).2.1.resolve_left (fun d => no ⟨n+1,d⟩)⟩
  have hs : ∀ {b}, D b → H b := fun {_} d => ⟨0,liftD _ d⟩
  have hi (b d : Formula) : H (b ⟹ d) ↔ (H b → H d) := by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩
      exact ⟨max i j,applyD (later x (le_max_left ..)) (later y (le_max_right ..))⟩
    · intro k
      by_cases u : H b
      · obtain ⟨n,r⟩ := k u
        exact ⟨n,flipD (liftD _ r)⟩
      obtain ⟨n,r⟩ := (hn b).mpr u
      refine ⟨n,composeD ?_ r⟩
      exact ⟨.taut (n := 2) (.imp (.neg (.letter 0)) (.imp (.letter 0) (.letter 1)))
        ![b,d] (by intro z; simp only [Pattern.eval]; cases z 0 <;> cases z 1 <;> decide)⟩
  have quant {α : Type} (b : Formula) (g : α → Formula)
      (ins : ∀ t, D (b ⟹ g t))
      (wit : ∀ n, f n = b → D ((c (n+1)).val ⟹ f n) ∨ ∃ t, D ((c (n+1)).val ⟹ (g t).neg)) :
      H b ↔ ∀ t, H (g t) := by
    refine ⟨fun k t => (hi ..).mp (hs (ins t)) k,fun k => ?_⟩
    obtain ⟨n,en⟩ := hf b
    rcases wit n en with u|⟨t,u⟩
    · exact ⟨n+1,en ▸ u⟩
    · exact ((hn _).mp ⟨n+1,u⟩ (k t)).elim
  exact (hn a).mp ⟨0,assumeD _⟩ (h ⟨H,hs,hn,hi,fun i b =>
    quant _ _ (fun t => ⟨.inst i b t _ rfl⟩) (fun n => (st n).2.2.1 i b)⟩
    (fun i b => quant _ _ (fun t => ⟨.instSet i b t _ rfl⟩) (fun n => (st n).2.2.2 i b)))

variable (w : World)
local notation "N" => w.Num
local notation "pr" => pairN w
local notation "rd" => entry w
def M (u : Nat) (x : N) := w.holds (.mem (rep w x) u)
theorem sMem (r : Env w) (t : Tm) (u : Nat) : S w r (.mem t u) ↔ M w u (E w r t) := by
  exact congSat w (.mem (v 0) u) (fun _ => t.subst (rep w ∘ r))
    (fun _ => rep w (E w r t)) (fun _ _ => (vr ..).symm)

def R (r : Env w) (τ : Nat → Nat) (a : Formula) := S w r (a.subst (FirstOrder.Language.Term.var) τ)
variable (r : Env w) (τ : Nat → Nat)
open private tid from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.FOSub
theorem rEqv (a : Formula) : R w r τ a ↔ w.holds (a.subst (rep w ∘ r) τ) := by
  apply w.alpha
  simpa only [v,FirstOrder.Language.Term.subst,id_comp] using
    substComp a FirstOrder.Language.Term.var τ (rep w ∘ r) id

theorem rId (a) : R w r id a ↔ S w r a := by simp [R,unchanged]
theorem rSet (hw : Full w) (i : Nat) (a : Formula) :
    R w r τ (.allSet i a) ↔ ∀ j, R w r (update τ i j) a := by
  let k := Formula.binder i ((a.fs.erase i).image τ)
  have hk : k ∉ (a.fs.erase i).image τ := by
    unfold k Formula.binder
    split
    · exact fun h => Nat.not_succ_le_self _ (Finset.le_sup (f := id) h)
    · assumption
  rw [rEqv]
  change w.holds (.allSet k (a.subst (rep w ∘ r) (update τ i k))) ↔ _
  rw [hw]
  apply forall_congr'
  intro j
  rw [rEqv]
  refine (w.alpha (substComp a _ _ _ _)).trans (w.alpha ?_)
  apply substCongr _ _ _ _ _ _ rfl (fun _ _ => tid _) 
  intro z hz
  by_cases e : z = i
  · simp [e]
  have ne : τ z ≠ k := fun eq => hk (Finset.mem_image.mpr ⟨z,Finset.mem_erase.mpr ⟨e,hz⟩,eq⟩)
  simp [e,ne]
theorem rNeg (a) : R w r τ (.neg a) ↔ ¬ R w r τ a := by simp [R,Formula.subst,sNeg]
theorem rES (hw : Full w) (i : Nat) (a : Formula) :
    R w r τ (.exSet i a) ↔ ∃ j, R w r (update τ i j) a := by
  simp [Formula.exSet,rNeg,rSet _ _ _ hw]
theorem rImp (a b) : R w r τ (.imp a b) ↔ (R w r τ a → R w r τ b) := by
  simp [R,Formula.subst,sImp]
theorem rAnd (a b) : R w r τ (.conj a b) ↔ R w r τ a ∧ R w r τ b := by
  simp [Formula.conj,rNeg,rImp]
theorem rOr (a b) : R w r τ (.disj a b) ↔ R w r τ a ∨ R w r τ b := by
  simp [Formula.disj,rNeg,rImp,imp_iff_not_or]
theorem rAll (i a) : R w r τ (.all i a) ↔ ∀ x, R w (update r i x) τ a := by
  simp [R,Formula.subst,Formula.binder,sAll]
theorem rEx (i a) : R w r τ (.ex i a) ↔ ∃ x, R w (update r i x) τ a := by
  simp [Formula.ex,rNeg,rAll]
theorem rMem (t u) : R w r τ (.mem t u) ↔ M w (τ u) (E w r t) := by
  simp [R,Formula.subst,tid,sMem]
theorem rEq (t u) : R w r τ (.equal t u) ↔ E w r t = E w r u := by
  simp [R,Formula.subst,tid,sEq]
theorem pureR (a : Formula) (h : a.fs = ∅) : R w r τ a ↔ S w r a := by
  rw [rEqv]
  exact w.alpha (substCongr _ _ _ _ _ _ rfl (by intros; rfl) (by simp [h]))
theorem noSets (a : Arithmetic.Fm []) : (ofArithmetic a).fs = ∅ := by
  induction a <;> simp_all [ofArithmetic,Formula.fs]
  case atom r _ => exact Fin.elim0 r.val
theorem rLt (t u) : R w r τ (lt t u) ↔ E w r t < E w r u :=
  (pureR w r τ _ (noSets _)).trans (sLt ..)
theorem rLe (t u) : R w r τ (le t u) ↔ E w r t ≤ E w r u :=
  (pureR w r τ _ (noSets _)).trans (sLe ..)
theorem rRead (b d i x) :
    R w r τ (read b d i x) ↔ E w r x = rd (E w r b) (E w r d) (E w r i) := by
  apply Iff.trans _ (sRead ..)
  apply pureR
  simp [RMRecords.read,residue,division,boundedEx,Formula.ex,Formula.conj,Formula.fs,comparison,lt,le,noSets]

theorem rBA (i t a) : R w r τ (boundedAll false i t a) ↔
    ∀ x, x ≤ E w (update r i x) t → R w (update r i x) τ a := by
  change R w r τ (.all i (.imp (le (v i) t) a)) ↔ _
  simp [rAll,rImp,rLe]
theorem rBL (i t a) : R w r τ (boundedAll true i t a) ↔
    ∀ x, x < E w (update r i x) t → R w (update r i x) τ a := by
  change R w r τ (.all i (.imp (lt (v i) t) a)) ↔ _
  simp [rAll,rImp,rLt]

theorem obtainSet (hw : Full w) (i : Nat) (a : Formula) (ha : Delta0 a) :
    ∃ u, ∀ x, M w u x ↔ S w (update r i x) a := by
  let u := fresh a.fs
  have hu : u ∉ a.fs := fun h => lt_irrefl _ (freshGt _ _ h)
  have mem : deltaInstance i u a a.neg ∈ RCA0 :=
    Or.inr ⟨i,u,a,a.neg,sd ha,sd (.neg ha),hu,hu,rfl⟩
  have d := sound w r (RMLogic.specializeClosure ⟨.premise _ mem⟩)
  rw [sImp] at d
  have g := d (by simp [sAll,sIff,sNeg])
  rw [← rId,rES _ _ _ hw] at g
  obtain ⟨j,h⟩ := g
  have fixA (s : Env w) : R w s (update id u j) a ↔ S w s a := by
    rw [rEqv]
    exact w.alpha (substCongr _ _ _ _ _ _ rfl (fun _ _ => rfl)
      (fun z hz => update_of_ne (fun e : z = u => hu (e ▸ hz)) _ _))
  refine ⟨j,?_⟩
  simpa only [rAll,Formula.iff,rAnd,rImp,rMem,show ∀ s i, E w s (.var i) = s i from ev w,update_self,fixA,
    iff_iff_implies_and_implies] using h

def Ag (l b d c e : N) := ∀ i, i < l → rd b d i = rd c e i
def enc (l b d : N) := pr l (pr b d)
def Can (l b d : N) := ∀ c, c ≤ enc w l b d → ∀ e, e ≤ enc w l b d →
  Ag w l b d c e → enc w l b d ≤ enc w l c e
def Nd (T : Nat) (l b d : N) := Can w l b d ∧ M w T (enc w l b d)

theorem fixE (t : Tm) (i : Nat) (hi : i ∉ t.varFinset) (x : N) :
    E w (update r i x) t = E w r t := by
  unfold E
  rw [Function.comp_update,w.eUpd _ _ _ _ hi]

theorem rAg (l b d c e : Tm) :
    R w r τ (agrees l b d c e) ↔ Ag w (E w r l) (E w r b) (E w r d) (E w r c) (E w r e) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset ∪ c.varFinset ∪ e.varFinset
  have f : fresh s ∉ s := fun h => lt_irrefl _ (freshGt _ _ h)
  have g : fresh s + 1 ∉ s := fun h => Nat.not_succ_lt_self (freshGt _ _ h)
  simp only [s,Finset.mem_union,not_or] at f g
  rcases f with ⟨⟨⟨⟨fl,fb⟩,fd⟩,fc⟩,fe⟩
  rcases g with ⟨⟨⟨⟨_,gb⟩,gd⟩,gc⟩,ge⟩
  simp only [agrees,rBL,rBA,rImp,rRead,ev,update_self,update_of_ne (Nat.ne_of_lt
    (Nat.lt_succ_self _)),fixE _ _ _ _ fl,fixE _ _ _ _ gb,fixE _ _ _ _ gd,
    fixE _ _ _ _ gc,fixE _ _ _ _ ge,fixE _ _ _ _ fb,fixE _ _ _ _ fd,
    fixE _ _ _ _ fc,fixE _ _ _ _ fe]
  exact ⟨fun h i hi => h i hi _ (remEntry ..).le rfl,fun h i hi _ _ u => u.trans (h i hi)⟩

theorem rCan (l b d : Tm) :
    R w r τ (canonical l b d) ↔ Can w (E w r l) (E w r b) (E w r d) := by
  let s := l.varFinset ∪ b.varFinset ∪ d.varFinset
  have f : fresh s ∉ s := fun h => lt_irrefl _ (freshGt _ _ h)
  have g : fresh s + 1 ∉ s := fun h => Nat.not_succ_lt_self (freshGt _ _ h)
  simp only [s,Finset.mem_union,not_or] at f g
  rcases f with ⟨⟨fl,fb⟩,fd⟩
  rcases g with ⟨⟨gl,gb⟩,gd⟩
  simp only [canonical,recordCode,rBA,rImp,rAg,rLe,ep,ev,update_self,
    update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),fixE _ _ _ _ gl,fixE _ _ _ _ gb,
    fixE _ _ _ _ gd,fixE _ _ _ _ fl,fixE _ _ _ _ fb,fixE _ _ _ _ fd,Can,enc]
theorem rNode (T l b d) :
    R w r τ (node T l b d) ↔ Nd w (τ T) (E w r l) (E w r b) (E w r d) := by
  simp only [node,rAnd,rCan,rMem,recordCode,ep,Nd,enc]

def Tr (T : Nat) := ∀ n, M w T n → ∃ l b d, n = enc w l b d ∧ Can w l b d ∧
  ∀ k, k ≤ l → ∃ c e, Nd w T k c e ∧ Ag w k b d c e
def InfT (T : Nat) := Tr w T ∧ ∀ n, ∃ b d, Nd w T n b d
def Gph (G : Nat) (x y : N) := M w G (pr x y)
def Total (G : Nat) := ∀ x, ∃ y, Gph w G x y ∧ ∀ z, Gph w G x z → z = y
def PathT (T G : Nat) := Total w G ∧ ∀ n, ∃ b d, Nd w T n b d ∧
  ∀ i, i < n → Gph w G i (rd b d i)
def Bin (T : Nat) := Tr w T ∧ ∀ n b d, Nd w T n b d → ∀ i, i < n →
  rd b d i = 0 ∨ rd b d i = 1
def Bdd (T B : Nat) := Tr w T ∧ Total w B ∧ ∀ n b d, Nd w T n b d → ∀ i, i < n →
  ∃ y, Gph w B i y ∧ rd b d i < y

theorem rTree (T) : R w r τ (tree T) ↔ Tr w (τ T) := by
  simp [tree,rAll,rImp,rMem,rEx,rAnd,rEq,rCan,rBA,rNode,rAg,recordCode,ep,Tr,enc]
theorem rInf (T) : R w r τ (infiniteTree T) ↔ InfT w (τ T) := by
  simp [infiniteTree,rAnd,rTree,rAll,rEx,rNode,InfT]
theorem rTotal (G) : R w r τ (totalGraph G) ↔ Total w (τ G) := by
  simp [totalGraph,functionOn,graphAt,pairMem,rAll,rImp,rEq,rEx,rAnd,rMem,ep,Total,Gph,
    show ∀ s i, E w s (.var i) = s i from ev w]
theorem readTest (b d i : N) (P : N → Prop) :
    (∀ x, x ≤ b → x = rd b d i → P x) ↔ P (rd b d i) :=
  ⟨fun h => h _ (remEntry ..).le rfl,fun h _ _ e => e.symm ▸ h⟩
theorem rPath (T G) : R w r τ (path T G) ↔ PathT w (τ T) (τ G) := by
  simp only [path,rAnd,rTotal,rAll,rEx,rNode,rBL,rBA,rImp,rRead,graphAt,pairMem,rMem,ep,ev,
    update_self]
  simp [PathT,Gph,readTest]
theorem rBin (T) : R w r τ (binaryTree T) ↔ Bin w (τ T) := by
  simp [binaryTree,rAnd,rTree,allNodes,rAll,rImp,rNode,rBL,rOr,rRead,Bin,eq_comm]
theorem rBdd (T B) : R w r τ (levelBounded T B) ↔ Bdd w (τ T) (τ B) := by
  simp [levelBounded,rAnd,rTree,rTotal,allNodes,rAll,rImp,rNode,rBL,rBA,rRead,rEx,
    graphAt,pairMem,rMem,ep,rLt,Bdd,Gph,readTest]

theorem up (x : N) : x < x+1 := (w.discrete ..).mp le_rfl
theorem unique {G} (h : Total w G) {i a b} (ha : Gph w G i a) (hb : Gph w G i b) :
    a = b := by
  obtain ⟨_,_,k⟩ := h i
  exact (k _ ha).trans (k _ hb).symm

theorem leastMem (G : Nat) (n : N) (hn : M w G n) :
    ∃ m, M w G m ∧ ∀ k, M w G k → m ≤ k := by
  by_contra bad
  let a := boundedAll true 1 (v 0) (Formula.mem (v 1) G).neg
  have d : Delta0 a := .all true _ _ (by decide) (.neg (.mem ..))
  have all := inductionS w (fun _ => 0) 0 a (sd d) (fun x => ∀ j, j < x → ¬ M w G j)
    (by intro x; simp [a,sLoop _ _ 1 0 _ (by decide),sNeg,sMem])
    (fun j h => ((w.nn j).not_gt h).elim) (by
      intro x ih j hj h
      rcases below w hj with e|e
      · exact ih j e h
      subst j
      exact bad ⟨x,h,fun k hk => le_of_not_gt fun p => ih k p hk⟩) (n+1)
  exact all n (up w n) hn

theorem coords (l b d : N) :
    l ≤ enc w l b d ∧ b ≤ enc w l b d ∧ d ≤ enc w l b d := by
  have h := pBound w l (pr b d)
  exact ⟨h.1,(pBound w b d).1.trans h.2,(pBound w b d).2.trans h.2⟩

theorem encInj {l b d k c e : N} (h : enc w l b d = enc w k c e) :
    l = k ∧ b = c ∧ d = e :=
  ⟨(pInj w h).1,pInj w (pInj w h).2⟩

theorem canonize (hw : Full w) (l b d : N) :
    ∃ c e, Can w l c e ∧ Ag w l b d c e := by
  let a := boundedEx false 1 (v 0) (boundedEx false 2 (v 0)
    (.conj (.equal (v 0) (recordCode (v 3) (v 1) (v 2)))
      (agrees (v 3) (v 4) (v 5) (v 1) (v 2))))
  have da : Delta0 a := .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.equal ..) (agreesD ..)))
  let s : Env w := update (update (update (fun _ => 0) 3 l) 4 b) 5 d
  obtain ⟨G,hG⟩ := obtainSet w s hw 0 a da
  have test (x) : M w G x ↔ ∃ c, c ≤ x ∧ ∃ e, e ≤ x ∧ x = enc w l c e ∧ Ag w l b d c e := by
    rw [hG,← rId]
    simp [a,s,boundedEx,show ∀ t u, comparison false t u = le t u from fun _ _ => rfl,
      rEx,rAnd,rLe,rEq,rAg,recordCode,ep,enc,show ∀ s i, E w s (.var i) = s i from ev w]
  have inG (c e) (h : Ag w l b d c e) : M w G (enc w l c e) :=
    (test _).mpr ⟨c,(coords ..).2.1,e,(coords ..).2.2,rfl,h⟩
  obtain ⟨m,hm,hmin⟩ := leastMem w G _ (inG b d (fun _ _ => rfl))
  obtain ⟨c,_,e,_,rfl,h⟩ := (test _).mp hm
  exact ⟨c,e,fun u _ v' _ hu => hmin _ (inG u v' (fun i hi => (h i hi).trans (hu i hi))),h⟩

theorem canMin {l b d : N} (h : Can w l b d) {c e} (ha : Ag w l b d c e) :
    enc w l b d ≤ enc w l c e := by
  by_contra! z
  exact z.not_ge (h c ((coords ..).2.1.trans z.le) e ((coords ..).2.2.trans z.le) ha)

theorem restrictNode {T} (ht : Tr w T) {l b d} (h : Nd w T l b d) {k} (hk : k ≤ l) :
    ∃ c e, Nd w T k c e ∧ Ag w k b d c e := by
  obtain ⟨_,_,_,eq,_,p⟩ := ht _ h.2
  obtain ⟨rfl,rfl,rfl⟩ := encInj w eq
  exact p _ hk

theorem tabulate (G : Nat) (h : Total w G) (n : N) :
    ∃ b d, ∀ i, i < n → Gph w G i (rd b d i) := by
  let a := Formula.ex 1 (.ex 2 (boundedAll true 3 (v 0)
    (.ex 4 (.conj (read (v 1) (v 2) (v 3) (v 4)) (graphAt G (v 3) (v 4))))))
  have ha : Pos a := .ex _ (.ex _ (.loop _ _ (by decide)
    (.ex _ (.basic (dc (readD ..) (.mem ..))))))
  apply D03.ind w (fun _ => 0) 0 ha
    (fun k => ∃ b d, ∀ i, i < k → Gph w G i (rd b d i)) _ _ _ n
  · intro x
    simp [a,sEx,sLoop _ _ 3 0 _ (by decide),sAnd,sRead,graphAt,pairMem,sMem,ep,Gph]
  · exact ⟨0,0,fun i hi => ((w.nn i).not_gt hi).elim⟩
  · rintro k ⟨b,d,hb⟩
    obtain ⟨x,hx,_⟩ := h k
    obtain ⟨c,e,hc,he⟩ := push w b d k x
    refine ⟨c,e,fun i hi => ?_⟩
    rcases below w hi with u|rfl
    · rw [hc _ u]; exact hb _ u
    · rw [he]; exact hx

theorem pairMono {i j x y : N} (a : i ≤ j) (b : x ≤ y) : pr i x ≤ pr j y := by
  have h := add_le_add a b
  exact add_le_add_left (add_le_add (mul_le_mul h h (w.nn _) (w.nn _)) a) _

theorem bitRecord (hw : Full w) (b d n : N) :
    ∃ c e, (∀ z, z < n → rd c e z = 0 ∨ rd c e z = 1) ∧
      ∀ i x, pr i x < n → (rd c e (pr i x) = 1 ↔ x = rd b d i) := by
  let t := boundedEx false 2 (v 1) (boundedEx false 3 (v 1)
    (.conj (.equal (v 1) (pair (v 2) (v 3))) (read (v 5) (v 6) (v 2) (v 3))))
  let a := boundedEx false 1 (v 0) (boundedEx false 4 (v 0)
    (.conj (.equal (v 0) (pair (v 1) (v 4)))
      (.conj (.imp t (.equal (v 4) one)) (.imp t.neg (.equal (v 4) zero)))))
  have dt : Delta0 t := .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.equal ..) (readD ..)))
  have da : Delta0 a := .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (dc (.equal ..) (dc (.imp dt (.equal ..)) (.imp (.neg dt) (.equal ..)))))
  let s : Env w := update (update (fun _ => 0) 5 b) 6 d
  obtain ⟨G,hG⟩ := obtainSet w s hw 0 a da
  let P := fun z => ∃ i, i ≤ z ∧ ∃ x, x ≤ z ∧ z = pr i x ∧ x = rd b d i
  have test (z y) : Gph w G z y ↔ (P z → y = 1) ∧ (¬P z → y = 0) := by
    unfold Gph
    rw [hG]
    simp only [a,t,s,sBound _ _ 1 0 _ (by decide),sBound _ _ 4 0 _ (by decide),
      sBound _ _ 2 1 _ (by decide),sBound _ _ 3 1 _ (by decide),sAnd,sEq,sImp,sNeg,sRead,
      ep,ev,eo,ez]
    simp [P]
    constructor
    · rintro ⟨i,_,x,_,eq,p⟩
      obtain ⟨rfl,rfl⟩ := pInj w eq
      exact p
    · exact fun h => ⟨z,(pBound ..).1,y,(pBound ..).2,rfl,h⟩
  have tot : Total w G := by
    intro z
    by_cases p : P z
    · exact ⟨1,(test ..).mpr ⟨fun _ => rfl,fun h => (h p).elim⟩,fun _ h => ((test ..).mp h).1 p⟩
    exact ⟨0,(test ..).mpr ⟨fun h => (p h).elim,fun _ => rfl⟩,fun _ h => ((test ..).mp h).2 p⟩
  obtain ⟨c,e,h⟩ := tabulate w G tot n
  have g z hz := (test ..).mp (h z hz)
  refine ⟨c,e,fun z hz => or_iff_not_imp_left.mpr fun u => (g z hz).1
    (Classical.byContradiction fun v' => u ((g z hz).2 v')),?_⟩
  intro i x hx
  constructor
  · intro eq
    have p : P (pr i x) := Classical.byContradiction fun z =>
      one_ne_zero (eq.symm.trans ((g _ hx).2 z))
    obtain ⟨j,_,y,_,u,v'⟩ := p
    obtain ⟨rfl,rfl⟩ := pInj w u
    exact v'
  · exact fun u => (g _ hx).1 ⟨i,(pBound ..).1,x,(pBound ..).2,rfl,u⟩

/- A binary prefix is a partial characteristic function on pair codes.
Only enforce a test once its entire finite query is visible. -/
def Mark (n b d i x : N) := pr i x < n ∧ rd b d (pr i x) = 1
def Good (T B : Nat) (n b d : N) :=
  (∀ i, i < n → rd b d i = 0 ∨ rd b d i = 1) ∧
  (∀ i, i < n → ∀ y, y < n → Gph w B i y → pr i y < n →
    ∃ x, x < y ∧ Mark w n b d i x) ∧
  (∀ i, i < n → ∀ x, x < n → ∀ y, y < n →
    Mark w n b d i x → Mark w n b d i y → x = y) ∧
  (∀ k, k < n → ∀ c, c < n → ∀ e, e < n → Can w k c e →
    (∀ i, i < k → Mark w n b d i (rd c e i)) → M w T (enc w k c e))

private def flag (i x : Nat) :=
  Formula.conj (lt (pair (v i) (v x)) (v 1)) (read (v 2) (v 3) (pair (v i) (v x)) one)
private def checkBits :=
  boundedAll true 4 (v 1) (.disj (read (v 2) (v 3) (v 4) zero) (read (v 2) (v 3) (v 4) one))
private def checkTotal (B : Nat) :=
  boundedAll true 4 (v 1) (boundedAll true 5 (v 1) (.imp (graphAt B (v 4) (v 5))
    (.imp (lt (pair (v 4) (v 5)) (v 1)) (boundedEx true 6 (v 5) (flag 4 6)))))
private def checkUnique :=
  boundedAll true 4 (v 1) (boundedAll true 5 (v 1) (boundedAll true 6 (v 1)
    (.imp (flag 4 5) (.imp (flag 4 6) (.equal (v 5) (v 6))))))
private def checkNodes (T : Nat) :=
  boundedAll true 4 (v 1) (boundedAll true 5 (v 1) (boundedAll true 6 (v 1)
    (.imp (canonical (v 4) (v 5) (v 6))
      (.imp (boundedAll true 7 (v 4) (boundedAll false 8 (v 5)
        (.imp (read (v 5) (v 6) (v 7) (v 8)) (flag 7 8))))
        (.mem (recordCode (v 4) (v 5) (v 6)) T)))))
private def checkAll (T B : Nat) := Formula.conj checkBits
  (.conj (checkTotal B) (.conj checkUnique (checkNodes T)))

theorem rBE (i t a) : R w r τ (boundedEx false i t a) ↔
    ∃ x, x ≤ E w (update r i x) t ∧ R w (update r i x) τ a := by
  change R w r τ (.ex i (.conj (le (v i) t) a)) ↔ _
  simp [rEx,rAnd,rLe]
theorem rEL (i t a) : R w r τ (boundedEx true i t a) ↔
    ∃ x, x < E w (update r i x) t ∧ R w (update r i x) τ a := by
  change R w r τ (.ex i (.conj (lt (v i) t) a)) ↔ _
  simp [rEx,rAnd,rLt]

private theorem checkD (T B) : Delta0 (checkAll T B) := by
  have fl (i x) : Delta0 (flag i x) := dc (.cmp true ..) (readD ..)
  have cn : Delta0 (canonical (v 4) (v 5) (v 6)) :=
    .all false _ _ (by decide) (.all false _ _ (by decide) (.imp (agreesD ..) (.cmp false ..)))
  refine dc (.all true _ _ (by decide) (.imp (.neg (readD ..)) (readD ..))) (dc ?_ (dc ?_ ?_))
  · exact .all true _ _ (by decide) (.all true _ _ (by decide)
      (.imp (.mem ..) (.imp (.cmp true ..) (.ex true _ _ (by decide) (fl ..)))))
  · exact .all true _ _ (by decide) (.all true _ _ (by decide) (.all true _ _ (by decide)
      (.imp (fl ..) (.imp (fl ..) (.equal ..)))))
  · exact .all true _ _ (by decide) (.all true _ _ (by decide) (.all true _ _ (by decide)
      (.imp cn (.imp (.all true _ _ (by decide) (.all false _ _ (by decide)
        (.imp (readD ..) (fl ..)))) (.mem ..)))))

private theorem rFlag (i x) : R w r τ (flag i x) ↔ Mark w (r 1) (r 2) (r 3) (r i) (r x) := by
  simp [flag,rAnd,rLt,rRead,ep,Mark,eq_comm]

private theorem rCheck (T B) :
    R w r τ (checkAll T B) ↔ Good w (τ T) (τ B) (r 1) (r 2) (r 3) := by
  simp only [checkAll,rAnd,Good]
  apply and_congr
  · simp [checkBits,rBL,rOr,rRead,eq_comm]
  apply and_congr
  · simp [checkTotal,rBL,rImp,graphAt,pairMem,rMem,ep,rLt,rEL,rFlag,Gph]
  apply and_congr
  · simp [checkUnique,rBL,rImp,rFlag,rEq]
  · simp [checkNodes,rBL,rImp,rCan,rBA,rRead,rFlag,rMem,recordCode,ep,enc,readTest]

theorem makeTree (hw : Full w) (T B : Nat) :
    ∃ U, ∀ x, M w U x ↔ ∃ n b d, x = enc w n b d ∧ Can w n b d ∧ Good w T B n b d := by
  let a := boundedEx false 1 (v 0) (boundedEx false 2 (v 0) (boundedEx false 3 (v 0)
    (.conj (.equal (v 0) (recordCode (v 1) (v 2) (v 3)))
      (.conj (canonical (v 1) (v 2) (v 3)) (checkAll T B)))))
  have da : Delta0 a := .ex false _ _ (by decide) (.ex false _ _ (by decide)
    (.ex false _ _ (by decide) (dc (.equal ..) (dc
      (.all false _ _ (by decide) (.all false _ _ (by decide) (.imp (agreesD ..) (.cmp false ..))))
      (checkD ..)))))
  obtain ⟨U,hU⟩ := obtainSet w (fun _ => 0) hw 0 a da
  refine ⟨U,fun x => ?_⟩
  rw [hU,← rId]
  simp [a,rBE,rAnd,rEq,recordCode,ep,rCan,rCheck,enc]
  constructor
  · rintro ⟨n,_,b,_,d,_,h⟩
    exact ⟨n,b,d,h⟩
  · rintro ⟨n,b,d,rfl,h⟩
    exact ⟨n,(coords ..).1,b,(coords ..).2.1,d,(coords ..).2.2,rfl,h⟩

theorem hereditary {T B} {n b d k c e : N} (g : Good w T B n b d)
    (h : k ≤ n) (a : Ag w k b d c e) : Good w T B k c e := by
  have back {i x} (p : Mark w k c e i x) : Mark w n b d i x :=
    ⟨p.1.trans_le h,(a _ p.1).trans p.2⟩
  refine ⟨fun i hi => ?_,?_,?_,?_⟩
  · rw [← a _ hi]
    exact g.1 i (hi.trans_le h)
  · intro i hi y hy gy py
    obtain ⟨x,hx,m⟩ := g.2.1 i (hi.trans_le h) y (hy.trans_le h) gy (py.trans_le h)
    have px := (pairMono w (le_refl i) hx.le).trans_lt py
    exact ⟨x,hx,px,(a _ px).symm.trans m.2⟩
  · intro i hi x hx y hy mx my
    exact g.2.2.1 i (hi.trans_le h) x (hx.trans_le h) y (hy.trans_le h) (back mx) (back my)
  · intro l hl u hu v' hv can ma
    exact g.2.2.2 l (hl.trans_le h) u (hu.trans_le h) v' (hv.trans_le h) can
      (fun i hi => back (ma i hi))

theorem goodLevel (hw : Full w) {T B} (bd : Bdd w T B) {n b d : N} (nd : Nd w T n b d) :
    ∃ c e, Good w T B n c e := by
  obtain ⟨c,e,bin,bits⟩ := bitRecord w hw b d n
  have get {i x} (m : Mark w n c e i x) := (bits i x m.1).mp m.2
  refine ⟨c,e,bin,?_,?_,?_⟩
  · intro i hi y _ gy py
    obtain ⟨z,gz,hz⟩ := bd.2.2 n b d nd i hi
    obtain rfl := unique w bd.2.1 gy gz
    have px := (pairMono w (le_refl i) hz.le).trans_lt py
    exact ⟨_,hz,px,(bits _ _ px).mpr rfl⟩
  · exact fun _ _ _ _ _ _ mx my => (get mx).trans (get my).symm
  · intro k hk u _ v' _ can ma
    obtain ⟨s,t,hst,p⟩ := restrictNode w bd.1 nd hk.le
    have ag : Ag w k u v' s t := fun i hi => (get (ma i hi)).trans (p i hi)
    have eq := le_antisymm (canMin w can ag)
      (canMin w hst.1 (fun i hi => (ag i hi).symm))
    rw [eq]
    exact hst.2

def W (w : World) := ∀ T, InfT w T ∧ Bin w T → ∃ G, PathT w T G
def L (w : World) := ∀ T B, InfT w T ∧ Bdd w T B → ∃ G, PathT w T G

theorem binarySolution (hw : Full w) (wk : W w) {T B} (ht : InfT w T) (bd : Bdd w T B) :
    ∃ G, Total w G ∧ ∀ n, ∃ b d, Good w T B n b d ∧ ∀ i, i < n → Gph w G i (rd b d i) := by
  obtain ⟨U,hU⟩ := makeTree w hw T B
  have build {n b d} (g : Good w T B n b d) :
      ∃ c e, Nd w U n c e ∧ Ag w n b d c e := by
    obtain ⟨c,e,h,a⟩ := canonize w hw n b d
    exact ⟨c,e,⟨h,(hU _).mpr ⟨n,c,e,rfl,h,hereditary w g le_rfl a⟩⟩,a⟩
  have check {n b d} (h : Nd w U n b d) : Good w T B n b d := by
    obtain ⟨_,_,_,eq,_,g⟩ := (hU _).mp h.2
    obtain ⟨rfl,rfl,rfl⟩ := encInj w eq
    exact g
  have tr : Tr w U := by
    intro x hx
    obtain ⟨n,b,d,rfl,h,g⟩ := (hU _).mp hx
    exact ⟨n,b,d,rfl,h,fun k hk => build (hereditary w g hk (c := b) (e := d) (fun _ _ => rfl))⟩
  have inf : InfT w U := by
    refine ⟨tr,fun n => ?_⟩
    obtain ⟨b,d,h⟩ := ht.2 n
    obtain ⟨_,_,g⟩ := goodLevel w hw bd h
    obtain ⟨c,e,u,_⟩ := build g
    exact ⟨c,e,u⟩
  obtain ⟨G,t,p⟩ := wk U ⟨inf,tr,fun _ _ _ h => (check h).1⟩
  refine ⟨G,t,fun n => ?_⟩
  obtain ⟨b,d,h,k⟩ := p n
  exact ⟨b,d,check h,k⟩

theorem forward (hw : Full w) (wk : W w) : L w := by
  rintro T B ⟨ht,bd⟩
  obtain ⟨G,t,p⟩ := binarySolution w hw wk ht bd
  obtain ⟨F,hF⟩ := obtainSet w (fun _ => 0) hw 0 (graphAt G (v 0) one) (.mem ..)
  have dec (i x) : Gph w F i x ↔ Gph w G (pr i x) 1 := by
    simpa [graphAt,pairMem,sMem,ep,Gph] using hF (pr i x)
  have mark {n b d} (g : ∀ i, i < n → Gph w G i (rd b d i)) {i x} (q : pr i x < n)
      (f : Gph w F i x) : Mark w n b d i x :=
    ⟨q,unique w t (g _ q) ((dec ..).mp f)⟩
  have totalF : Total w F := by
    intro i
    obtain ⟨y,gy,_⟩ := bd.2.1 i
    have a := up w (pr i y)
    obtain ⟨b,d,h,g⟩ := p (pr i y + 1)
    obtain ⟨x,_,m⟩ := h.2.1 i ((pBound ..).1.trans_lt a) y ((pBound ..).2.trans_lt a) gy a
    have fx := (dec i x).mpr (m.2 ▸ g _ m.1 : Gph w G (pr i x) 1)
    refine ⟨x,fx,fun z fz => ?_⟩
    let n := max (pr i x) (pr i z)
    have ax := (le_max_left (pr i x) (pr i z)).trans_lt (up w n)
    have az := (le_max_right (pr i x) (pr i z)).trans_lt (up w n)
    obtain ⟨_,_,c,r'⟩ := p (n+1)
    exact c.2.2.1 i ((pBound ..).1.trans_lt az) z ((pBound ..).2.trans_lt az)
      x ((pBound ..).2.trans_lt ax) (mark r' az fz) (mark r' ax fx)
  refine ⟨F,totalF,fun k => ?_⟩
  obtain ⟨s,u,hs⟩ := tabulate w F totalF k
  obtain ⟨c,e,can,ag⟩ := canonize w hw k s u
  have fc (i) (hi : i < k) : Gph w F i (rd c e i) := by
    rw [← ag i hi]; exact hs i hi
  let n := max (pr k c) e
  have a := (le_max_left (pr k c) e).trans_lt (up w n)
  obtain ⟨_,_,h,g⟩ := p (n+1)
  refine ⟨c,e,⟨can,h.2.2.2 k ((pBound ..).1.trans_lt a) c ((pBound ..).2.trans_lt a)
    e ((le_max_right ..).trans_lt (up w n)) can ?_⟩,fc⟩
  intro i hi
  exact mark g ((pairMono w hi.le (remEntry ..).le).trans_lt a) (fc i hi)

theorem reverse (hw : Full w) (h : L w) : W w := by
  rintro T ⟨inf,bin⟩
  let a := boundedEx false 1 (v 0) (.equal (v 0) (pair (v 1) (succ one)))
  obtain ⟨B,hB⟩ := obtainSet w (fun _ => 0) hw 0 a (.ex false _ _ (by decide) (.equal ..))
  have graph (i y) : Gph w B i y ↔ y = 1+1 := by
    unfold Gph
    rw [hB]
    simp [a,sBound _ _ 1 0 _ (by decide),sEq,ep]
    exact ⟨fun ⟨_,_,u⟩ => (pInj w u).2,fun e => ⟨i,(pBound ..).1,by rw [e]⟩⟩
  have g (i) := (graph i _).mpr rfl
  refine h T B ⟨inf,bin.1,fun i => ⟨_,g i,fun y => (graph i y).mp⟩,?_⟩
  intro n b d nd i hi
  refine ⟨_,g i,?_⟩
  rcases bin.2 _ _ _ nd _ hi with q|q <;> rw [q]
  · exact (w.nn _).trans_lt (up w 1)
  · exact up w 1

theorem closure (hw : Full w) (a : Formula) :
    R w r τ (close a).val ↔ ∀ s σ, R w s σ a := by
  have nums (l : List Nat) :
      (∀ s σ, R w s σ (l.foldr Formula.all a)) ↔ ∀ s σ, R w s σ a := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons,rAll]
      exact ⟨fun h => ih.mp (fun s σ => by simpa using h s σ (s i)),
        fun h _ _ _ => ih.mpr h _ _⟩
  have sets (b : Formula) (l : List Nat) :
      (∀ s σ, R w s σ (l.foldr Formula.allSet b)) ↔ ∀ s σ, R w s σ b := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.foldr_cons,rSet _ _ _ hw]
      exact ⟨fun h => ih.mp (fun s σ => by simpa using h s σ (σ i)),
        fun h _ _ _ => ih.mpr h _ _⟩
  refine Iff.trans (b := ∀ s σ, R w s σ (close a).val) ⟨?_,fun h => h r τ⟩
    ((sets _ _).trans (nums _))
  intro h s σ
  rw [rEqv] at h ⊢
  exact (w.alpha (substCongr _ _ _ _ _ _ rfl (by simp [(close a).property.1])
    (by simp [(close a).property.2]))).mp h

theorem weakMeaning (hw : Full w) : R w r τ weakKonig.val ↔ W w := by
  rw [weakKonig,closure _ _ _ hw]
  simp only [rImp,rAnd,rInf,rBin,rES _ _ _ hw,rPath,update_self,
    update_of_ne (by decide : (0:Nat) ≠ 1)]
  exact ⟨fun h T => h r (fun _ => T),fun h _ _ => h _⟩

theorem boundMeaning (hw : Full w) : R w r τ boundedPaths.val ↔ L w := by
  rw [boundedPaths,closure _ _ _ hw]
  simp only [rImp,rAnd,rInf,rBdd,rES _ _ _ hw,rPath,update_self,
    update_of_ne (by decide : (0:Nat) ≠ 2)]
  constructor
  · intro h T B
    simpa using h r (update (fun _ => B) 0 T)
  · exact fun h _ _ => h _ _

theorem equivalence : Expected.equivalence := by
  apply fullProof
  intro u hu
  let s := u.val ∘ v
  have bridge (a : Formula) : u.holds a ↔ R u s id a := by
    rw [rId,← u.satId]
    exact congSat u a v (rep u ∘ s) (by simp [s])
  rw [bridge,Formula.iff,rAnd,rImp,rImp,weakMeaning _ _ _ hu,boundMeaning _ _ _ hu]
  exact ⟨forward u hu,reverse u hu⟩

end
end PC2D1.FND05.RMBoundedBranching
