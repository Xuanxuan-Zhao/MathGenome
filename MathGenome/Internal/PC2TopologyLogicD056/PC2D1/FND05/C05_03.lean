import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C05_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C05_03
open Lightface SequenceTrees Oracle KBOrder StringCodes C05_01 C05_02 FND04.PairData FND04.Pair
open private Test Test.ask Test.pr Test.conj Test.out from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KBOrder
noncomputable section
set_option maxHeartbeats 800000

def row (a : ℕ) : Numbers 2 := Fin.cons (fstT a) (one (fstT (sndT a)))
def digit (a : ℕ) := sndT (sndT a)
def addr (s : List ℕ) (i : ℕ) :=
  pairT (digit (s.getD (i+1) 0) + 1) (digit (s.getD i 0))

/-- Defer comparisons until the corresponding order bit is available.
Support of the order then also guarantees field membership on a path. -/
def visible (s : List ℕ) :=
  ∀ i < s.length - 1, ¬ addr s i < s.length ∨ fstT (sndT (s.getD (addr s i) 0)) = 1

def joint (T : Trees 0 1) : SequenceTrees.Tree ℕ :=
  ⟨{s | s.map row ∈ (T Fin.elim0).val ∧ visible s}, by
    rintro s _ ⟨u,rfl⟩ ⟨ht,hv⟩
    refine ⟨(T Fin.elim0).property ⟨u.map row,List.map_append.symm⟩ ht,?_⟩
    intro i hi
    by_cases h : addr s i < s.length
    · right
      have eq : addr (s ++ u) i = addr s i := by
        simp only [addr,List.getD,List.getElem?_append_left (show i+1 < s.length by omega),
          List.getElem?_append_left (show i < s.length by omega)]
      have v := hv i (by simp; omega)
      rw [eq] at v
      simpa only [List.getD,List.getElem?_append_left h] using
        v.resolve_left (by simp; omega)
    · exact Or.inl h⟩

open Primrec in
theorem visiblePR : PrimrecPred (fun q => visible (decode q)) := by
  have l := list_length.comp decode_pr
  have get : Primrec (fun p : ℕ × ℕ => (decode p.2).getD p.1 0) :=
    (list_getD 0).comp (decode_pr.comp snd) fst
  have d := sndT_pr.comp (sndT_pr.comp get)
  have a : Primrec (fun p : ℕ × ℕ => addr (decode p.2) p.1) :=
    pairT_pr.comp (succ.comp (d.comp ((succ.comp fst).pair snd))) d
  have h : PrimrecRel (fun i q => ¬ addr (decode q) i < (decode q).length ∨
      fstT (sndT ((decode q).getD (addr (decode q) i) 0)) = 1) := (nat_lt.comp a (l.comp snd)).not.or
    (Primrec.eq.comp (fstT_pr.comp (sndT_pr.comp (get.comp (a.pair snd)))) (.const 1))
  exact PrimrecRel.forall_lt h |>.comp (nat_sub.comp l (.const 1)) .id

open Primrec in
theorem rowPR : Primrec row := by
  apply fin_curry.mpr
  apply (Primrec.ite (Primrec.eq.comp (fin_val.comp (Primrec.snd (α := ℕ) (β := Fin 2))) (.const 0))
    (fstT_pr.comp fst) (fstT_pr.comp (sndT_pr.comp fst))).of_eq
  rintro ⟨q,j⟩
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [row]
  · simp [row,one]

theorem jointRecursive {T : Trees 0 1} {z} (h : RecursiveFamily z T) :
    RecursiveTree z (joint T) := by
  have hT : turingLE (nodeSet T) (oracle z) := h
  have pr : Primrec (fun q => recode (m := 0) (r := 1) Fin.elim0 ((decode q).map row)) :=
    (recodePR 0 1).comp (.const _) (Primrec.list_map decode_pr (rowPR.comp .snd).to₂)
  obtain ⟨e,he⟩ := Test.out (fun _ : Unit => code '' (joint T).val)
    (Test.conj (Test.ask (A := fun _ : Unit => nodeSet T) pr) (Test.pr visiblePR))
    (by
      intro a q
      constructor
      · rintro ⟨⟨b,s,hs,eq⟩,hv⟩
        have r := congrArg (rest 0 1) (show recode (m := 0) (r := 1) Fin.elim0
          ((decode q).map row) = recode b s from eq)
        rw [restOk,restOk] at r
        have eb : b = Fin.elim0 := Subsingleton.elim _ _
        subst b s
        exact ⟨decode q,⟨hs,hv⟩,code_decode q⟩
      · rintro ⟨s,⟨hs,hv⟩,rfl⟩
        rw [decode_code]
        exact ⟨⟨Fin.elim0,_,hs,rfl⟩,hv⟩)
  exact transfer hT ⟨e,he ()⟩

abbrev dataRows (w x : Baire) := rows (Fin.cons w (one x) : Reals 2)
abbrev bitsOf (x : Baire) := ofName {i | x i = 1}
def triple (w x d : Baire) : Baire := fun i => pairT (w i) (pairT (x i) (d i))
def node (w x d : Baire) (n : ℕ) := SequenceTrees.initial (triple w x d) n

theorem mapNode (w x d n) :
    (node w x d n).map row = SequenceTrees.initial (dataRows w x) n := by
  simp only [node,SequenceTrees.initial,List.map_ofFn]
  congr 1
  funext i j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [row,triple,rows]
  · simp [row,triple,rows,one]

theorem addrNode (w x d n i) (h : i+1 < n) :
    addr (node w x d n) i = pairT (d (i+1)+1) (d i) := by
  simp [addr,node,SequenceTrees.initial,triple,digit,List.getD,h,show i < n by omega]

theorem readNode (w x d n i) (h : i < n) :
    fstT (sndT ((node w x d n).getD i 0)) = x i := by
  simp [node,SequenceTrees.initial,triple,List.getD,h]

theorem noPath {T : Trees 0 1} {A} (eq : reals A = projects T)
    (sub : A ⊆ wellOrders) : WellFoundedTree (joint T) := by
  rintro ⟨y,hy⟩
  let w := fun i => fstT (y i)
  let x := fun i => fstT (sndT (y i))
  let d := fun i => digit (y i)
  have e : y = triple w x d := by
    funext i
    simp [triple,w,x,d,digit,(reconstruction _).1]
  have mem (n) : node w x d n ∈ (joint T).val := by
    simpa only [node,← e] using hy n
  have hx : reals A Fin.elim0 (one x) := by
    rw [eq]
    exact ⟨w,fun n => (mapNode w x d n) ▸ (mem n).1⟩
  apply ((woIff x).mp (sub hx)).2
  refine ⟨d,fun i => ?_⟩
  let j := pairT (d (i+1)+1) (d i)
  let n := j+i+2
  have l : (node w x d n).length = n := by exact List.length_ofFn
  have v := (mem n).2 i (by rw [l]; unfold n; omega)
  rw [addrNode _ _ _ _ _ (by unfold n; omega),l] at v
  have h : j < n := by unfold n; omega
  exact (readNode w x d n j h).symm.trans (v.resolve_left (not_not.mpr h))

def Good (x d : Baire) (n : ℕ) :=
  ∀ i, i+1 < n → (bitsOf x).rel (d (i+1)) (d i)

theorem nodeMem {T : Trees 0 1} {w x} (p : dataRows w x ∈ body (T Fin.elim0))
    {d n} (g : Good x d n) : node w x d n ∈ (joint T).val := by
  refine ⟨by rw [mapNode]; exact p n,?_⟩
  intro i hi
  have l : (node w x d n).length = n := by simp [node,SequenceTrees.initial]
  have h : i+1 < n := by omega
  rw [addrNode _ _ _ _ _ h,l]
  by_cases v : pairT (d (i+1)+1) (d i) < n
  · exact Or.inr ((readNode w x d n _ v).trans (g i h))
  · exact Or.inl v

abbrev jointCode (T : Trees 0 1) := kbCode (code '' (joint T).val)

open private init_take from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface

theorem earlier {T : Trees 0 1} {w x d n} {u v : (jointCode T).dom}
    (hu : u.val = code (node w x d (n+1))) (hv : v.val = code (node w x d n)) :
    onField (jointCode T) u v := by
  refine ⟨u.property,v.property,?_⟩
  rw [hu,hv,decode_code,decode_code]
  exact ⟨n,by simp [node,SequenceTrees.initial],
    (init_take _ (Nat.le_succ n)).trans (init_take _ (le_refl n)).symm,
    Or.inl List.length_ofFn.symm⟩

/-- Along a fixed witness, the rank of the next element cannot equal
the position of the current node. Otherwise appending that element
would give a smaller counterexample. -/
theorem rankBound {T : Trees 0 1} {w x} (p : dataRows w x ∈ body (T Fin.elim0))
    (hx : bitsOf x ∈ WO) (ht : jointCode T ∈ WO) :
    orderType (bitsOf x) hx < orderType (jointCode T) ht := by
  let _ : IsWellOrder _ (onField (bitsOf x)) := hx.2
  let _ : IsWellOrder _ (onField (jointCode T)) := ht.2
  let r := onField (bitsOf x)
  let s := onField (jointCode T)
  have avoid (a : (bitsOf x).dom) :
      ∀ (d : Baire) (n : ℕ) (t : (jointCode T).dom),
        Good x d (n+1) → d n = a.val → t.val = code (node w x d n) →
        Ordinal.typein r a ≠ Ordinal.typein s t := by
    induction a using hx.2.wf.induction with
    | h a ih =>
      intro d n t gd da et eq
      let u : (jointCode T).dom := ⟨_,node w x d (n+1),nodeMem p gd,rfl⟩
      have lt : Ordinal.typein s u < Ordinal.typein r a := by
        rw [eq,Ordinal.typein_lt_typein]
        exact earlier rfl et
      obtain ⟨b,eb⟩ := Ordinal.typein_surj r (lt.trans (Ordinal.typein_lt_type r a))
      have ba := (Ordinal.typein_lt_typein r).mp (eb.trans_lt lt)
      let f : Baire := fun i => if i ≤ n then d i else b.val
      have gf : Good x f (n+2) := by
        intro i hi
        by_cases h : i < n
        · simpa only [f,ite_eq_left h.le,ite_eq_left (show i+1 ≤ n by omega)] using gd i (by omega)
        · obtain rfl : i = n := by omega
          simpa [f,da] using (show (bitsOf x).rel b.val a.val from ba)
      apply ih b ba f (n+1) u gf (by simp [f]) _ eb
      change code (node w x d (n+1)) = _
      congr 1
      unfold node SequenceTrees.initial
      congr 1
      funext i
      simp [triple,f,show i.val ≤ n from Nat.le_of_lt_succ i.isLt]
  let root : (jointCode T).dom :=
    ⟨_,node w x (fun _ => 0) 0,nodeMem p (by intro i hi; omega),rfl⟩
  apply lt_of_le_of_lt _ (Ordinal.typein_lt_type s root)
  apply le_of_not_gt
  intro h
  obtain ⟨a,ea⟩ := Ordinal.typein_surj r h
  exact avoid a (fun _ => a.val) 0 root (by intro i hi; omega) rfl
    (by simp [root,node,SequenceTrees.initial]) ea

theorem boundedness : Expected.boundedness := by
  intro z A ha sub
  obtain ⟨T,recT,eq⟩ := (trees z (reals A)).mp ha
  have ht : jointCode T ∈ WO := (detection _).mpr (noPath eq sub)
  refine ⟨orderType _ ht,⟨_,ht,recursiveKB (jointRecursive recT),rfl⟩,?_⟩
  intro x hx hw
  have h : reals A Fin.elim0 (one x) := hx
  rw [eq] at h
  obtain ⟨w,p⟩ := h
  exact rankBound (w := w) (x := x) p hw ht

end
end PC2D1.FND05.C05_03
