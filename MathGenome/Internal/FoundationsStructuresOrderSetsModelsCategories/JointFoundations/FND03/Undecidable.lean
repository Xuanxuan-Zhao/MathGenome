import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Undecidable
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.Effective

namespace JointFoundations.FND03
open Specs.JointFoundations.FND03 Control Effective Primrec
namespace Loader
variable (T : Machine) (w : Word)

-- Keep the old rows verbatim. The last 2|w|+1 states form the initial
-- program, with one final stationary step even when the word is empty.
def size := T.q + (w.length + w.length + 1)
def old (s : State T.q) : State (size T w) := ⟨s.val, by unfold size; omega⟩
def fresh (i : ℕ) (h : i ≤ w.length + w.length) : State (size T w) :=
  ⟨T.q+2+i, by unfold size; omega⟩
def liftI (j : Instruction T.q T.a) : Instruction (size T w) T.a :=
  (old T w j.1,j.2)
def act (i : ℕ) (x : Letter T.a) : Instruction (size T w) T.a :=
  (if h : i < w.length + w.length then fresh T w (i+1) h else old T w T.start,
   if i < w.length then (initial T w).tape i else x,
   if i < w.length then 2 else if i < w.length + w.length then 0 else 1)

abbrev build : Machine :=
  ⟨size T w,T.a,fresh T w 0 (Nat.zero_le _),fun j x =>
    if h : j.val < T.q+2 then (T.table ⟨j.val,h⟩ x).map (liftI T w)
    else [act T w (j.val - (T.q+2)) x]⟩

theorem det (h : deterministic T) : deterministic (build T w) := by
  apply (det_iff _).mpr
  intro j x
  simp only [build,rowOK]
  split
  · next hj =>
    simpa only [List.length_map,rowOK] using (det_iff T).mp h ⟨j.val,hj⟩ x
  · exact .inr (.inr le_rfl)

def liftC (c : Config T) : Config (build T w) := ⟨old T w c.state,c.pos,c.tape⟩

theorem stepOld {c d : Config T} (h : step T c d) :
    step (build T w) (liftC T w c) (liftC T w d) := by
  obtain ⟨j,hj,rfl⟩ := h
  refine ⟨liftI T w j,?_,rfl⟩
  have e : instructions (build T w) (old T w c.state) (c.tape c.pos) =
      (instructions T c.state (c.tape c.pos)).map (liftI T w) := by
    have h0 : old T w c.state = 0 ↔ c.state = 0 := by rw [Fin.ext_iff,Fin.ext_iff]; rfl
    have h1 : old T w c.state = 1 ↔ c.state = 1 := by rw [Fin.ext_iff,Fin.ext_iff]; rfl
    simp only [instructions,instructions_value,build,h0,h1]
    split
    · rfl
    · rw [dite_eq_left (show (old T w c.state).val < T.q+2 from c.state.isLt)]
      simp only [old,Fin.eta]
      cases T.table c.state (c.tape c.pos) <;> rfl
  change _ ∈ instructions (build T w) (old T w c.state) (c.tape c.pos)
  rw [e]
  exact List.mem_map_of_mem hj

-- At time i the head is moving right or returning. Once i reaches the
-- word length, the initial tape is already blank beyond the written word.
def stage (i : ℕ) (h : i ≤ w.length + w.length) : Config (build T w) :=
  ⟨fresh T w i h, if i < w.length then i else w.length+w.length-i,
    fun k => if k < i then (initial T w).tape k else 0⟩

theorem stageStep (i : ℕ) (h : i ≤ w.length+w.length) :
    step (build T w) (stage T w i h)
      (if g : i < w.length+w.length then stage T w (i+1) g
       else liftC T w (initial T w)) := by
  let c := stage T w i h
  refine ⟨act T w i (c.tape c.pos),?_,?_⟩
  · have h0 : fresh T w i h ≠ 0 := by simp [fresh,Fin.ext_iff]
    have h1 : fresh T w i h ≠ 1 := by simp [fresh,Fin.ext_iff]; omega
    simp only [c,stage,instructions_value,build,h0,h1,or_self,ite_false]
    simp only [fresh,
      Nat.not_lt.mpr (Nat.le_add_right _ i),dite_false,Nat.add_sub_cancel_left,
      List.mem_singleton]
  · by_cases hi : i < w.length
    · have g : i < w.length+w.length := by omega
      have ep : (if i+1 < w.length then i+1 else w.length+w.length-(i+1)) = i+1 := by
        split <;> omega
      simp only [dite_eq_left g,c,stage,act,execute_value,ite_eq_left hi,ep]
      congr 1
      funext k
      by_cases hk : k = i
      · subst k; simp
      · simp [hk,show k < i+1 ↔ k < i by omega]
    · have et : (fun k => if k < i then (initial T w).tape k else 0) =
          (initial T w).tape := by
        funext k
        split
        · rfl
        · simp [initial,initial_value,List.getElem?_eq_none (show w.length ≤ k by omega)]
      have eu (p : ℕ) : (fun k => if k = p then (initial T w).tape p else
          (initial T w).tape k) = (initial T w).tape := by
        funext k
        split <;> simp_all
      by_cases g : i < w.length+w.length
      · simp only [dite_eq_left g,c,stage,act,execute_value,ite_eq_right hi,et,ite_eq_left g,eu,
          ite_eq_right (show ¬ i+1 < w.length by omega)]
        congr 1
        · funext k
          split
          · rfl
          · simp [initial,initial_value,List.getElem?_eq_none (show w.length ≤ k by omega)]
      · simp only [dite_eq_right g,c,stage,act,execute_value,ite_eq_right hi,et,ite_eq_right g,eu,liftC]
        rw [show w.length+w.length-i = 0 by omega]
        rfl

theorem correct (h : deterministic T) : accepts (build T w) [] ↔ accepts T w := by
  let B := build T w
  obtain ⟨r,hr⟩ := branch_exists B []
  obtain ⟨v,hv⟩ := branch_exists T w
  have next {i c d} (e : r i = c) (a : step B c d) : r (i+1) = d := by
    rw [← pick_step B (det T w h) _ _ (hr.2 i),e,pick_step B (det T w h) _ _ a]
  let n := w.length+w.length
  have run (i) (hi : i ≤ n) : r i = stage T w i hi := by
    induction i with
    | zero =>
      rw [hr.1]
      simp [stage,initial_value,B,build]; rintro rfl; rfl
    | succ i ih =>
      apply next (ih (by omega))
      simpa only [dite_eq_left (show i < w.length+w.length from hi)] using
        stageStep T w i (Nat.le_of_lt hi)
  have sim (i) : r (n+1+i) = liftC T w (v i) := by
    induction i with
    | zero =>
      rw [hv.1]
      apply next (run n le_rfl)
      simpa only [n,dite_eq_right (lt_irrefl (w.length+w.length))] using stageStep T w n le_rfl
    | succ i ih => exact next ih (stepOld T w (hv.2 i))
  constructor
  · rintro ⟨u,hu,i,hi⟩
    rw [branch_unique B (det T w h) hu hr i,← later B hr
      (.inl (show (r i).state = 0 from (branch_unique B (det T w h) hu hr i) ▸ hi))
      (Nat.le_add_left i (n+1)),sim] at hi
    have he := congrArg Fin.val hi
    exact ⟨v,hv,i,Fin.ext he⟩
  · rintro ⟨u,hu,i,hi⟩
    refine ⟨r,hr,n+1+i,?_⟩
    rw [sim,branch_unique T h hv hu i]
    have he := congrArg Fin.val hi
    exact Fin.ext he

def line (q start : ℕ) (u : Word) (i x : ℕ) : Word :=
  fields [1, if i < u.length+u.length then q+2+(i+1) else start,
    if i < u.length then (if u.getD i false then 2 else 1) else x,
    if i < u.length then 2 else if i < u.length+u.length then 0 else 1]

def extend (e u : Word) : Word :=
  let q := first e
  let a := first (rest e)
  let s := first (rest (rest e))
  fields [q+(u.length+u.length+1),a,q+2] ++ rest (rest (rest e)) ++
    (List.range (u.length+u.length+1)).flatMap fun i =>
      (List.range (a+3)).flatMap (line q s u i)

theorem line_eq (i : ℕ) (x : Letter T.a) :
    rowBits [act T w i x] = line T.q T.start.val w i x.val := by
  have he : i < w.length → ((initial T w).tape i).val =
      (if w.getD i false then 2 else 1) := by
    intro h
    simp [initial,initial_value,List.getD,List.getElem?_eq_getElem h]
    cases w[i] <;> rfl
  unfold act line
  split_ifs <;> simp_all [rowBits,fields,fresh,old]

def extra (i : Fin (w.length+w.length+1)) := fresh T w i (Nat.le_of_lt_succ i.isLt)

theorem splitStates :
    List.finRange (size T w + 2) =
      (List.finRange (T.q+2)).map (old T w) ++
      (List.finRange (w.length+w.length+1)).map (extra T w) := by
  apply List.ext_getElem
  · rw [List.length_append,List.length_map,List.length_map,List.length_finRange,List.length_finRange,List.length_finRange]; unfold size; omega
  intro i h k
  apply Fin.ext
  by_cases hi : i < T.q+2
  · rw [List.getElem_append_left (by simpa)]
    simp [old]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [extra,fresh]; omega

theorem code : machineCode (build T w) = extend (machineCode T) w := by
  have e (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
    apply List.ext_getElem <;> simp
  have repr (M : Machine) : machineCode M = fieldBits M.q ++ (fieldBits M.a ++
      (fieldBits M.start.val ++ tableBits M.table)) := by
    simp [machineCode,machineCode_value,tableBits,rowBits,fields,List.append_assoc]
  rw [repr,repr T]
  simp only [extend,first_field,rest_field,tableBits,build,splitStates,
    List.flatMap_append,List.flatMap_map,e]
  have head : fields [T.q+(w.length+w.length+1),T.a,T.q+2] =
      fieldBits (size T w) ++ fieldBits T.a ++ fieldBits (fresh T w 0 (Nat.zero_le _)).val := by
    simp [fields,size,fresh]
  rw [head]
  simp only [List.append_assoc]
  refine congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg (_ ++ ·) (congrArg₂ List.append ?_ ?_)))
  · apply List.flatMap_congr
    intro j _
    apply List.flatMap_congr
    intro x _
    rw [dite_eq_left (show (old T w j).val < T.q+2 from j.isLt)]
    simp [old,rowBits,List.flatMap_map,liftI]
  · apply List.flatMap_congr
    intro i _
    apply List.flatMap_congr
    intro x _
    rw [dite_eq_right (show ¬ (extra T w i).val < T.q+2 by simp [extra,fresh])]
    simpa [extra,fresh] using line_eq T w i x

theorem linePR {X : Type} [Primcodable X] {q s i x : X → ℕ} {u : X → Word}
    (hq : Primrec q) (hs : Primrec s) (hu : Primrec u) (hi : Primrec i) (hx : Primrec x) :
    Primrec fun y => line (q y) (s y) (u y) (i y) (x y) := by
  have l := list_length.comp hu
  have g := nat_lt.comp hi (nat_add.comp l l)
  have h := nat_lt.comp hi l
  have a := Primrec.ite g (nat_add.comp (nat_add.comp hq (.const 2))
    (nat_add.comp hi (.const 1))) hs
  have b := Primrec.ite h (Primrec.ite (Primrec.eq.comp ((list_getD false).comp hu hi)
    (.const true)) (.const 2) (.const 1)) hx
  have c := Primrec.ite h (.const 2) (Primrec.ite g (.const 0) (.const 1))
  exact fieldsPR.comp (list_cons.comp (.const 1) (list_cons.comp a
    (list_cons.comp b (list_cons.comp c (.const [])))))

set_option maxHeartbeats 1000000 in
theorem extendPR : Primrec₂ extend := by
  have q : Primrec fun p : Word × Word => first p.1 := firstPR.comp fst
  have a : Primrec fun p : Word × Word => first (rest p.1) := firstPR.comp (restPR.comp fst)
  have s : Primrec fun p : Word × Word => first (rest (rest p.1)) :=
    firstPR.comp (restPR.comp (restPR.comp fst))
  have l : Primrec fun p : Word × Word => p.2.length := list_length.comp snd
  have n := nat_add.comp (nat_add.comp l l) (.const 1)
  have head := fieldsPR.comp (list_cons.comp (nat_add.comp q n)
    (list_cons.comp a (list_cons.comp (nat_add.comp q (.const 2)) (.const []))))
  have rows := list_flatMap (list_range.comp n)
    (g := fun p i => (List.range (first (rest p.1)+3)).flatMap
      (line (first p.1) (first (rest (rest p.1))) p.2 i))
    (list_flatMap (list_range.comp (nat_add.comp (a.comp fst) (.const 3)))
      (g := fun p x => line (first p.1.1) (first (rest (rest p.1.1))) p.1.2 p.2 x)
      (linePR (q.comp (fst.comp fst)) (s.comp (fst.comp fst))
        (snd.comp (fst.comp fst)) (snd.comp fst) snd).to₂).to₂
  exact (list_append.comp (list_append.comp head
    (restPR.comp (restPR.comp (restPR.comp fst)))) rows).to₂

end Loader

theorem effectiveHardcode : effectiveHardcode_type :=
  ⟨Loader.extend,Loader.extendPR,fun T h w =>
    ⟨_,Loader.det T w h,Loader.code T w,Loader.correct T w h⟩⟩

namespace Subroutine
variable {S A B : Type}

/-- A cell is decoded from the first track until the simulated machine writes
its own symbol there. -/
def overlay (f : Row S B) (decode : A → B) (post : Bool → Bool) :
    Row S (A × Option B) := fun s a =>
  match f s (a.2.getD (decode a.1)) with
  | .inl b => .inl (post b)
  | .inr (r,x,d) => .inr (r,(a.1,some x),d)

theorem runOverlay {f : Row S B} (decode : A → B) (post : Bool → Bool)
    {s p t n z q u b} (h : Run f s p t n z q u) (e : f z (u q) = .inl b)
    (v : ℕ → A × Option B) (hv : ∀ i, (v i).2.getD (decode (v i).1) = t i) :
    Returns (overlay f decode post) s p v n (post b) := by
  induction h generalizing v with
  | refl s p t => exact ⟨_,_,_,.refl ..,by simp [overlay,hv,e]⟩
  | @cons s p t r x d n z q u a _ ih =>
    obtain ⟨y,l,w,hr,he⟩ := ih e (Function.update v p ((v p).1,some x)) (by
      intro i
      by_cases hi : i = p <;> simp [hi,hv])
    exact ⟨y,l,w,.cons (r := r) (x := ((v p).1,some x)) (d := d)
      (by simp [overlay,hv,a]) hr,he⟩

theorem decideRun (T : Machine) (h : deterministic T) (hs : stops T) (w : Word) :
    ∃ n b, Returns (emulate T) T.start 0 (initial T w).tape n b ∧
      (b = true ↔ accepts T w) := by
  classical
  obtain ⟨v,hv⟩ := branch_exists T w
  have ex := hs w v hv
  let n := Nat.find ex
  have hr := emulateRun T h hv n (fun _ hi => Nat.find_min ex hi)
  rcases Nat.find_spec ex with yes|no
  · exact ⟨n,true,⟨_,_,_,hr,by simp [emulate,n,yes]⟩,iff_of_true rfl ⟨v,hv,n,yes⟩⟩
  · refine ⟨n,false,⟨_,_,_,hr,by simp [emulate,n,no]⟩,iff_of_false (by decide) ?_⟩
    rintro ⟨r,e,i,hi⟩
    rw [branch_unique T h e hv i] at hi
    change (v n).state = 1 at no
    rcases le_total n i with le|le
    · rw [later T hv (.inr no) le,no] at hi
      exact one_ne_zero hi
    · rw [later T hv (.inl hi) le,hi] at no
      exact zero_ne_one no

theorem compose (P Q : Word → Prop) (f : Word → Word) (hf : Primrec f)
    (post : Bool → Bool) (hp : machineDecidable P)
    (spec : ∀ w b, (b = true ↔ P (f w)) → (post b = true ↔ Q w)) :
    machineDecidable Q := by
  obtain ⟨T,h,hs,hp⟩ := hp
  obtain ⟨S,A,i,j,m,s,read,out,H⟩ := wordCompiler f hf
  let d := Race.readBit T ∘ out
  let g := overlay (emulate T) d post
  let F := Control.seq (track m) g (fun _ => T.start)
  obtain ⟨M,hd,halt,_⟩ := compileControl F (.inl s) (fun a => (read a,none))
  have finish (w : Word) : ∃ n b, (b = true ↔ Q w) ∧
      ∀ r, branch M w r → (r n).state = if b then 0 else 1 := by
    obtain ⟨n,z,t,hr,he,ht⟩ := H w
    obtain ⟨l,b,⟨y,q,u,hu,hb⟩,eb⟩ := decideRun T h hs (f w)
    have h1 := trackRun m (fun _ => (none : Option (Letter T.a))) _ _ _ _ _ _ _ hr
    have h2 := runOverlay d post hu hb (fun i => (t i,none)) (by
      intro i
      simp only [Option.getD_none,d,Function.comp_apply,ht]
      rfl)
    exact ⟨_,post b,spec w b (eb.trans (hp _)),halt w _ _
      (sequenceRun (track m) g (fun _ => T.start) _ _ _ _ _ _ _ true _ _ h1
        (by simp [track,he]) h2)⟩
  refine ⟨M,hd,?_,?_⟩
  · intro w r hr
    obtain ⟨n,b,_,hb⟩ := finish w
    refine ⟨n,?_⟩
    cases b
    · exact .inr (hb r hr)
    · exact .inl (hb r hr)
  · intro w
    obtain ⟨n,b,e,hb⟩ := finish w
    rw [← e]
    constructor
    · rintro ⟨r,hr,i,hi⟩
      cases b
      · have no : (r n).state = 1 := hb r hr
        exfalso
        rcases le_total n i with le|le
        · rw [later M hr (.inr no) le,no] at hi
          exact one_ne_zero hi
        · rw [later M hr (.inl hi) le,hi] at no
          exact zero_ne_one no
      · rfl
    · rintro rfl
      obtain ⟨r,hr⟩ := branch_exists M w
      exact ⟨r,hr,n,hb r hr⟩
end Subroutine

theorem decidablePreimage : decidablePreimage_type := by
  intro P f hf hp
  exact Subroutine.compose P _ f hf id hp (fun _ _ e => e)

theorem blankUndecidable : blankUndecidable_type := by
  intro P good hp
  obtain ⟨f,hf,correct⟩ := effectiveHardcode
  obtain ⟨check,hcheck,valid⟩ := machineCheck
  obtain ⟨Y,hy,_,ey⟩ := decisionCompiler (fun _ => true) (.const true)
  have yes : P (machineCode Y) := (good Y hy).mpr ((ey []).mpr rfl)
  -- Map malformed words to an accepting machine so negating the result rejects them.
  let query := fun e => if check e = true then f e e else machineCode Y
  have hq : Primrec query := Primrec.ite (Primrec.eq.comp hcheck (.const true))
    (hf.comp .id .id) (.const _)
  have neg : machineDecidable (fun e => ¬ P (query e)) := by
    apply Subroutine.compose P _ query hq Bool.not hp
    intro w b e
    rw [← e]
    cases b <;> simp
  obtain ⟨D,hd,_,diag⟩ := neg
  have malformed (e) (h : check e ≠ true) : ¬ accepts D e := by
    intro ha
    apply (diag e).mp ha
    simpa [query,h] using yes
  let e := machineCode D
  have ok : check e = true := (valid e).mpr ⟨D,rfl,hd⟩
  obtain ⟨M,hm,code,em⟩ := correct D hd e
  have eq : query e = machineCode M := by simp only [query,ok,ite_true]; exact code.symm
  have contradiction := diag e
  change accepts D e ↔ ¬ P (query e) at contradiction
  rw [eq,good M hm,em] at contradiction
  exact iff_not_self contradiction

namespace MachineEncoding

-- A complete block determines both its contents and the unconsumed suffix.
def UniquePrefix {A : Type} (c : A → Word) : Prop :=
  ∀ a b u v, c a ++ u = c b ++ v → a = b ∧ u = v

theorem field : UniquePrefix fieldBits := by
  intro a b u v e
  exact ⟨by simpa using congrArg first e,by simpa using congrArg rest e⟩

theorem fixedList {A : Type} {c : A → Word} (h : UniquePrefix c)
    (a b : List A) (u v : Word) (l : a.length = b.length)
    (e : a.flatMap c ++ u = b.flatMap c ++ v) : a = b ∧ u = v := by
  induction a generalizing b u v with
  | nil =>
    cases b
    · exact ⟨rfl,e⟩
    · simp at l
  | cons x a ih =>
    cases b with
    | nil => simp at l
    | cons y b =>
      simp only [List.flatMap_cons,List.append_assoc] at e
      obtain ⟨rfl,e'⟩ := h _ _ _ _ e
      obtain ⟨rfl,rfl⟩ := ih b u v (Nat.succ.inj l) e'
      exact ⟨rfl,rfl⟩

theorem vector {A : Type} {c : A → Word} (h : UniquePrefix c) (n : ℕ) :
    UniquePrefix (fun t : Fin n → A => (List.finRange n).flatMap fun i => c (t i)) := by
  intro a b u v e
  obtain ⟨eq,ev⟩ := fixedList h ((List.finRange n).map a) ((List.finRange n).map b)
    u v (by simp) (by simpa only [List.flatMap_map] using e)
  refine ⟨funext fun i => ?_,ev⟩
  have hi : i.val < ((List.finRange n).map a).length := by simp
  simpa using List.getElem_of_eq eq hi

theorem row (q a : ℕ) : UniquePrefix (@rowBits q a) := by
  intro r s u v e
  simp only [rowBits,List.append_assoc] at e
  obtain ⟨l,h⟩ := field _ _ _ _ e
  refine fixedList (c := fun i : Instruction q a => fields [i.1.val,i.2.1.val,i.2.2.val])
    ?_ r s u v l h
  rintro ⟨j,x,d⟩ ⟨k,y,g⟩ w z e
  simp only [fields,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at e
  obtain ⟨ej,e⟩ := field _ _ _ _ e
  obtain ⟨ex,e⟩ := field _ _ _ _ e
  obtain ⟨ed,rfl⟩ := field _ _ _ _ e
  rw [Fin.ext ej,Fin.ext ex,Fin.ext ed]
  exact ⟨rfl,rfl⟩

theorem injective : Function.Injective machineCode := by
  rintro ⟨q,a,j,t⟩ ⟨r,b,k,s⟩ e
  simp only [machineCode,machineCode_value,List.append_assoc] at e
  obtain ⟨rfl,e⟩ := field _ _ _ _ e
  obtain ⟨rfl,e⟩ := field _ _ _ _ e
  obtain ⟨ej,e⟩ := field _ _ _ _ e
  have h := vector (vector (row q a) (a+3)) (q+2)
  have et := (h t s [] [] (by
    simpa only [rowBits,fields,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.append_assoc] using e)).1
  rw [et,Fin.ext ej]
end MachineEncoding

theorem blankLanguageUndecidable : blankLanguageUndecidable_type := by
  apply blankUndecidable
  intro T h
  constructor
  · rintro ⟨M,e,_,ha⟩
    exact MachineEncoding.injective e ▸ ha
  · exact fun ha => ⟨T,rfl,h,ha⟩

end JointFoundations.FND03
