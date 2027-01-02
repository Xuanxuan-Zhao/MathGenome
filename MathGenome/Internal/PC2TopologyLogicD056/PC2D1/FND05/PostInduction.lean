import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PostInduction
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.PostInduction
open OracleBlocks FND04 PairData Pair Oracle Hierarchy RelativeEnumeration
open private pr comp joinF complement snocCodes repack from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BlockClosure
noncomputable section

theorem lists : Expected.lists := BlockClosure.closure

variable {A B X : Set ℕ} {n : ℕ} {b : Bool}

-- Use left-associated inputs internally, so that projection always strips one pair.
private def quant (b : Bool) (R : Set ℕ) (x : ℕ) : Prop :=
  if b then ∃ y, pairT x y ∈ R else ∀ y, pairT x y ∈ R

private def level (X : Set ℕ) : ℕ → Bool → Set ℕ → Prop
  | 0, _, A => turingLE A X
  | n+1, b, A => ∃ R, level X n (!b) R ∧ ∀ x, x ∈ A ↔ quant b R x

private theorem pull {f : ℕ → ℕ} (hf : Primrec f) (h : level X n b A) :
    level X n b {x | f x ∈ A} := by
  induction n generalizing A b f with
  | zero =>
    rw [level] at *
    obtain ⟨e,he⟩ := comp h (pr hf)
    exact ⟨e,fun x => he x⟩
  | succ n ih =>
    rw [level] at h ⊢
    obtain ⟨R,hr,e⟩ := h
    refine ⟨_,ih (pairT_pr.comp (hf.comp fstT_pr) sndT_pr) hr,fun x => ?_⟩
    simp [quant,e]

private theorem negate (h : level X n b A) : level X n (!b) Aᶜ := by
  induction n generalizing A b with
  | zero => rw [level] at *; exact complement h
  | succ n ih =>
    rw [level] at h ⊢
    obtain ⟨R,hr,e⟩ := h
    refine ⟨_,ih hr,fun x => ?_⟩
    cases b <;> simp [quant,e]

private theorem dummy (h : turingLE A X) (n : ℕ) (b : Bool) : level X n b A := by
  induction n generalizing b with
  | zero => rw [level]; exact h
  | succ n ih =>
    rw [level]
    refine ⟨_,pull fstT_pr (ih (!b)),fun x => ?_⟩
    cases b <;> simp [quant]

private theorem pad (h : level X n b A) : level X (n+1) b A := by
  induction n generalizing A b with
  | zero => rw [level] at h; exact dummy h _ _
  | succ n ih =>
    rw [level] at h ⊢
    obtain ⟨R,hr,e⟩ := h
    exact ⟨R,ih hr,e⟩

private theorem meet (h : level X n b A) (g : level X n b B) :
    level X n b (A ∩ B) := by
  induction n generalizing A B b with
  | zero =>
    rw [level] at *
    obtain ⟨e,he⟩ := joinF Primrec.nat_mul h g
    refine ⟨e,fun x => ?_⟩
    have t := he x
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;>
      simpa [characteristic,bit,ha,hb] using t
  | succ n ih =>
    rw [level] at h g ⊢
    obtain ⟨R,hr,e⟩ := h
    obtain ⟨S,hs,d⟩ := g
    refine ⟨_,ih (pull (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr)) hr)
      (pull (pairT_pr.comp fstT_pr (sndT_pr.comp sndT_pr)) hs),fun x => ?_⟩
    cases b <;> simp only [Set.mem_inter_iff,e,d,quant, Bool.false_eq_true,
      ↓reduceIte, Set.mem_ofPred_eq, Machine.left,Machine.right]
    · exact ⟨fun ⟨u,v⟩ y => ⟨u _,v _⟩,fun t =>
        ⟨fun y => by simpa using (t (pairT y 0)).1,
         fun y => by simpa using (t (pairT 0 y)).2⟩⟩
    · exact ⟨fun ⟨⟨i,u⟩,⟨j,v⟩⟩ => ⟨pairT i j,by simp [u,v]⟩,
        fun ⟨_,u,v⟩ => ⟨⟨_,u⟩,⟨_,v⟩⟩⟩

private theorem fromSearch {D : Set ℕ} (hd : turingLE D X) (n : ℕ) (b : Bool)
    (k : ℕ) (p : ℕ → List ℕ) (hp : Primrec fun x => tupleT (p x))
    (hk : ∀ x, (p x).length = k) :
    level X n b {x | Hierarchy.search D n b (p x)} := by
  induction n generalizing b k p with
  | zero =>
    simp only [level, Hierarchy.search]
    obtain ⟨e,he⟩ := comp hd (pr hp)
    exact ⟨e,fun x => he x⟩
  | succ n ih =>
    obtain ⟨a,_,_,ha,_,_,push⟩ := snocCodes k
    let q := fun z => p (fstT z) ++ [sndT z]
    have hq : Primrec fun z => tupleT (q z) :=
      (ha.comp (hp.comp fstT_pr) sndT_pr).of_eq fun z => (push _ (hk _) _).1
    rw [level]
    refine ⟨_,ih (!b) (k+1) q hq (fun z => by simp [q,hk]),fun x => ?_⟩
    cases b <;> simp [quant,Hierarchy.search,q]

private theorem toSearch (h : level X n b A) (k : ℕ) (f : ℕ → ℕ) (hf : Primrec f) :
    ∃ D, turingLE D X ∧ ∀ xs : List ℕ, xs.length = k →
      (f (tupleT xs) ∈ A ↔ Hierarchy.search D n b xs) := by
  induction n generalizing A b f k with
  | zero =>
    have t := pull hf h
    rw [level] at t
    exact ⟨_,t,fun xs _ => by rw [Hierarchy.search]; rfl⟩
  | succ n ih =>
    rw [level] at h
    obtain ⟨R,hr,e⟩ := h
    obtain ⟨_,c,d,_,hc,hd,split⟩ := snocCodes k
    obtain ⟨D,hD,u⟩ := ih hr (k+1) _ (pairT_pr.comp (hf.comp hc) hd)
    refine ⟨D,hD,fun xs hx => ?_⟩
    have step (y : ℕ) := u (xs ++ [y]) (by simp [hx])
    simp only [(split xs hx _).2.1,(split xs hx _).2.2] at step
    rw [e]
    cases b <;> simp only [Bool.not_true,Bool.not_false] at step <;> simp [quant,Hierarchy.search,← step]

private theorem packed {k : ℕ} (A : Set (Fin (k+1) → ℕ)) (hn : 0 < n) :
    alternating b n X A ↔ level X n b (Enumeration.relationCode (fun x => x ∈ A)) := by
  have eq (u : ℕ) : tupleT (List.ofFn (PartialTree.unpackTuple (k+1) u)) = u := by
    simpa using repack (k+1) u
  have mem (x : Fin (k+1) → ℕ) :
      tupleT (List.ofFn x) ∈ Enumeration.relationCode (fun y => y ∈ A) ↔ x ∈ A := by
    refine ⟨fun ⟨y,hy,e⟩ => ?_,fun h => ⟨x,h,rfl⟩⟩
    have t := congrArg (PartialTree.unpackTuple (k+1)) e
    rw [PartialTree.unpack_ofFn,PartialTree.unpack_ofFn] at t
    exact t ▸ hy
  constructor
  · rintro ⟨_,D,hd,e⟩
    let p := fun u => List.ofFn (PartialTree.unpackTuple (k+1) u)
    have hp : Primrec fun u => tupleT (p u) := Primrec.id.of_eq fun u => (eq u).symm
    have t := fromSearch hd n b (k+1) p hp (fun _ => List.length_ofFn)
    have E : Enumeration.relationCode (fun y => y ∈ A) =
        {u | Hierarchy.search D n b (p u)} := by
      ext u
      simpa only [eq,Set.mem_ofPred_eq,p] using (mem (PartialTree.unpackTuple (k+1) u)).trans
        (e _)
    rw [E]
    exact t
  · intro h
    obtain ⟨D,hd,e⟩ := toSearch h (k+1) id .id
    exact ⟨hn,D,hd,fun x => (mem x).symm.trans (e _ List.length_ofFn)⟩

private theorem unaryLevel (hn : 0 < n) :
    alternating b n X (unary A) ↔ level X n b A := by
  rw [packed _ hn]
  have e : Enumeration.relationCode (fun x => x ∈ unary A) = A := by
    ext x
    simp [Enumeration.relationCode,unary,List.ofFn_succ,tupleT]
    exact ⟨fun ⟨y,h,hy⟩ => hy ▸ h,fun h => ⟨fun _ => x,h,rfl⟩⟩
  rw [e]

private theorem answers (hn : 0 < n) (h : level X n b A) {l : ℕ → Log}
    (hl : Primrec l) (v : Bool) :
    level X n b {x | ∀ q ∈ l x, q.2 = v → q.1 ∈ A} := by
  let w := fun x => (l x).filter (fun q => decide (q.2 = v))
  have hw : Primrec w :=
    (Primrec.listFilter (Primrec.eq.comp Primrec.snd (.const v))).comp hl
  let p := fun z => ((w (fstT z)).getD (sndT z) (0,false)).1
  have hp : Primrec p := Primrec.fst.comp
    ((Primrec.list_getD (0,false)).comp (hw.comp fstT_pr) sndT_pr)
  have t := (lists X b n 1 1 (unary A) (fun x => (w x).length) p
    ((unaryLevel hn).mpr h) (pr (Primrec.list_length.comp hw)) (pr hp)).1
  apply (unaryLevel hn).mp
  convert t using 1
  ext x
  simp only [unary,Set.mem_ofPred_eq,List.ofFn_succ,List.ofFn_zero,
    tupleT,PartialTree.unpackTuple,p,Machine.left,Machine.right]
  constructor
  · intro a i hi
    have m := List.getElem_mem hi
    simp only [w,List.mem_filter,decide_eq_true_eq] at m
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
    exact a _ m.1 m.2
  · intro a q hq hv
    have m : q ∈ w (x 0) := List.mem_filter.mpr ⟨hq,decide_eq_true hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
    simpa [List.getD_eq_getElem?_getD,hi] using a i hi

-- Merge the transcript and the first positive witness into one existential block.
private theorem merge (p : level X (n+1) true A) (q : level X n false B) :
    level X (n+1) true (projection (A ∩ B)) := by
  rw [level] at p ⊢
  obtain ⟨R,hR,e⟩ := p
  let u := fun z => pairT (fstT z) (fstT (sndT z))
  have hu : Primrec u := pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr)
  refine ⟨_,meet (pull (pairT_pr.comp hu (sndT_pr.comp sndT_pr)) hR)
    (pull hu q),fun x => ?_⟩
  simp only [projection,Set.mem_ofPred_eq,Set.mem_inter_iff,e,quant,↓reduceIte,
    u,Machine.left,Machine.right]
  exact ⟨fun ⟨i,⟨j,a⟩,d⟩ => ⟨pairT i j,by simpa using And.intro a d⟩,
    fun ⟨_,a,d⟩ => ⟨_,⟨_,a⟩,d⟩⟩

private theorem boolTest {f : ℕ → Bool} (h : Primrec f) :
    turingLE {x | f x = true} X := by
  obtain ⟨e,he⟩ := pr (X := X) ((Primrec.dom_bool Bool.toNat).comp h)
  refine ⟨e,fun x => ?_⟩
  have t := he x
  cases hx : f x <;> simpa [characteristic,bit,hx] using t

private theorem logLevel {H : Set ℕ} (hn : 0 < n) (h : level X n true H)
    {l : ℕ → Log} {check : ℕ → Bool} (hl : Primrec l) (hc : Primrec check) :
    level X (n+1) true (projection {z | check z = true ∧ agrees (full H) (l z)}) := by
  let P : Set ℕ := {z | ∀ q ∈ l z, q.2 = true → q.1 ∈ H}
  let N : Set ℕ := {z | ∀ q ∈ l z, q.2 = false → q.1 ∈ Hᶜ}
  let V : Set ℕ := {z | check z = true}
  have hp : level X n true P := answers hn h hl true
  have hN : level X n false N := answers hn (negate h) hl false
  have hv : level X n false V := dummy (boolTest hc) _ _
  have ok (z : ℕ) : z ∈ P ∩ (N ∩ V) ↔ check z = true ∧ agrees (full H) (l z) := by
    constructor
    · rintro ⟨p,d,c⟩
      refine ⟨c,?_⟩
      rintro ⟨i,_|_⟩ m
      · have hi : i ∉ H := d _ m rfl
        simp [full,bit,hi]
      · have hi : i ∈ H := p _ m rfl
        simp [full,bit,hi]
    · rintro ⟨c,a⟩
      refine ⟨fun q m u => ?_,fun q m u => ?_,c⟩
      · simpa [full,bit,u] using a q m
      · simpa [full,bit,u] using a q m
  rw [show {z | check z = true ∧ agrees (full H) (l z)} = P ∩ (N ∩ V) from
    (Set.ext ok).symm]
  exact merge (pad hp) (meet hN hv)

private theorem packExists (x : ℕ) (R : ℕ → ℕ → Log → ℕ → Prop) :
    (∃ y s qs, R x s qs y) ↔ ∃ w,
      R (fstT (pairT x w)) (decodeTranscript (sndT (sndT (pairT x w)))).1
        (decodeTranscript (sndT (sndT (pairT x w)))).2 (fstT (sndT (pairT x w))) := by
  simp only [Machine.left,Machine.right]
  constructor
  · rintro ⟨y,s,qs,hq⟩
    exact ⟨pairT y (transcriptCode s qs),by simpa only [Machine.left,Machine.right,decode_code_log] using hq⟩
  · rintro ⟨w,hw⟩
    exact ⟨_,_,_,hw⟩

private theorem checkPR (e : ℕ) (v : ℕ → ℕ → ℕ → Log → ℕ → Bool)
    (hv : Primrec (fun p : ℕ × ℕ × ℕ × Log × ℕ => v p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))
    {r : ℕ → ℕ × Log} (hr : Primrec r) :
    Primrec (fun z => v e (fstT z) (r z).1 (r z).2 (fstT (sndT z))) :=
  hv.comp (.pair (.const e) (fstT_pr.pair ((Primrec.fst.comp hr).pair
    ((Primrec.snd.comp hr).pair (fstT_pr.comp sndT_pr)))))

private theorem transcript {H : Set ℕ} (hn : 0 < n) (h : level X n true H)
    (e : ℕ) : level X (n+1) true (domain e H) := by
  -- z packs input, output and a time-stamped log.
  let recd := fun z => decodeTranscript (sndT (sndT z))
  let l := fun z => (recd z).2
  let check := fun z => verify e (fstT z) (recd z).1 (l z) (fstT (sndT z))
  have hr : Primrec recd := primitive.2.1.comp (sndT_pr.comp sndT_pr)
  have hl : Primrec l := Primrec.snd.comp hr
  have hc : Primrec check := checkPR e verify primitive.2.2.2 hr
  have E : domain e H = projection {z | check z = true ∧ agrees (full H) (l z)} := by
    ext x
    change (eval e (full H) x).Dom ↔ ∃ w, check (pairT x w) = true ∧ agrees (full H) (l (pairT x w))
    simp only [Part.dom_iff_mem,exactness.2.2]
    exact packExists x (fun u s qs y => verify e u s qs y = true ∧ agrees (full H) qs)
  rw [E]
  exact logLevel hn h hl hc

private theorem decidedByJump (h : enumerable A X) : turingLE A (jump X) := by
  obtain ⟨e,rfl⟩ := (presentations _ _).1.mp h
  obtain ⟨f,hf,_,he⟩ := C03_02.freezeInput
  have eq : domain e X = {x | f e x ∈ jump X} := by
    ext x
    change (phi e X x).Dom ↔ (phi (f e x) X (f e x)).Dom
    rw [he]
  rw [eq]
  obtain ⟨i,hi⟩ := comp (turingLE.refl (jump X)) (pr (hf.comp (.const e) Primrec.id))
  exact ⟨i,fun x => hi x⟩

private theorem post (X : Set ℕ) (m : ℕ) (A : Set ℕ) :
    level X (m+1) true A ↔ enumerable A (iterJump X m) := by
  induction m generalizing A with
  | zero =>
    rw [level, iterJump, (presentations _ _).2]
    constructor
    · rintro ⟨R,hR,e⟩
      rw [level] at hR
      exact ⟨R,hR,Set.ext fun x => (e x).symm⟩
    · rintro ⟨R,hR,rfl⟩
      exact ⟨R,by rw [level]; exact hR,fun _ => Iff.rfl⟩
  | succ m ih =>
    rw [iterJump]
    constructor
    · intro h
      rw [level] at h
      obtain ⟨R,hR,e⟩ := h
      have hc : level X (m+1) true Rᶜ := negate hR
      have hd := complement (decidedByJump ((ih _).mp hc))
      rw [compl_compl] at hd
      exact (presentations _ _).2.mpr ⟨R,hd,Set.ext fun x => (e x).symm⟩
    · intro h
      obtain ⟨e,rfl⟩ := (presentations _ _).1.mp h
      exact transcript (Nat.succ_pos _) ((ih _).mpr (C03_02.jumpEnumerable _)) e

-- At arity zero the only valid input code is zero.
private theorem allArities {k : ℕ} (A : Set (Fin k → ℕ)) (hn : 0 < n) :
    alternating b n X A ↔ level X n b (Enumeration.relationCode (fun x => x ∈ A)) := by
  cases k with
  | succ k => exact packed A hn
  | zero =>
    let R := Enumeration.relationCode (fun x => x ∈ A)
    have e (x : Fin 0 → ℕ) (z : ℕ) : z ∈ R ↔ x ∈ A ∧ z = 0 := by
      constructor
      · rintro ⟨y,h,rfl⟩
        rw [Subsingleton.elim x y]
        exact ⟨h,by simp [tupleT]⟩
      · rintro ⟨h,rfl⟩
        exact ⟨x,h,by simp [tupleT]⟩
    have h : turingLE R X := by
      by_cases a : (Fin.elim0 : Fin 0 → ℕ) ∈ A
      · have E : R = {z | decide (z = 0) = true} := by
          ext z
          simp [e Fin.elim0,a]
        rw [E]
        exact boolTest (Primrec.eq.comp .id (.const 0)).decide
      · have E : R = { _z : ℕ | false = true } := by
          ext z
          simp [e Fin.elim0,a]
        rw [E]
        exact boolTest (.const false)
    have t := dummy h n b
    obtain ⟨D,hd,u⟩ := toSearch t 0 id .id
    refine ⟨fun _ => t,fun _ => ⟨hn,D,hd,fun x => ?_⟩⟩
    apply Iff.trans _ (u _ List.length_ofFn)
    simp [e x,tupleT]

theorem sigmaEnumeration : Expected.sigmaEnumeration := by
  rintro X (_|m) hn k A
  · exact (Nat.lt_irrefl _ hn).elim
  exact (allArities A hn).trans (post X m _)

private theorem coLevel : level X n false A ↔ level X n true Aᶜ := by
  refine ⟨fun h => negate h,fun h => ?_⟩
  have t : level X n false Aᶜᶜ := negate h
  rwa [compl_compl] at t

theorem deltaDecision : Expected.deltaDecision := by
  rintro X (_|m) hn k A
  · exact (Nat.lt_irrefl _ hn).elim
  unfold delta sigma pi
  rw [allArities A hn,allArities A hn,coLevel,post,post,decisions.2.2]
  rfl

end
end PC2D1.FND05.PostInduction
