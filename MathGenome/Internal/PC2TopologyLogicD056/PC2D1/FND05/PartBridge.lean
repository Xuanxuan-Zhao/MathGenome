import Mathlib.Data.Fin.VecNotation
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartBridge
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartialTrees
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.PartBridge
open FND04 FND04.PairData PartialTree Nat.Partrec
open PRScheme (pack unpack unpack_pack arity)
open private smaller from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
open Code (primrec₂_pair primrec₂_comp primrec₂_prec primrec_rfind')
variable {n m : ℕ}

private def stack (x : Fin n → ℕ) := (List.ofFn x).foldl Nat.pair 0

private theorem stack_snoc (x : Fin n → ℕ) (j : ℕ) :
    stack (Fin.snoc x j) = Nat.pair (stack x) j := by
  simp only [stack, List.ofFn_succ', List.concat_eq_append, Fin.snoc_castSucc, Fin.snoc_last, List.foldl_append, List.foldl_cons, List.foldl_nil]

private def move (p : ℕ × ℕ) := (Nat.pair p.1 (fstT p.2), sndT p.2)
private def convertInput (n u : ℕ) :=
  if n = 0 then 0 else
    let p := move^[n-1] (0,u)
    Nat.pair p.1 p.2

private theorem move_eq (k a u : ℕ) :
    Nat.pair (move^[k] (a,u)).1 (move^[k] (a,u)).2 =
      (List.ofFn (unpackTuple (k+1) u)).foldl Nat.pair a := by
  induction k generalizing a u with
  | zero => simp [unpackTuple, List.ofFn_succ]
  | succ k ih =>
    rw [Function.iterate_succ_apply, move, ih, unpackTuple, List.ofFn_succ]
    simp

private theorem convert_eq (n u : ℕ) :
    convertInput n u = stack (unpackTuple n u) := by
  cases n with
  | zero => simp [convertInput, stack]
  | succ n => exact move_eq n 0 u

private theorem convert_pr : Primrec₂ convertInput := by
  have hm : Primrec move :=
    (Primrec₂.natPair.comp .fst (Pair.fstT_pr.comp .snd)).pair (Pair.sndT_pr.comp .snd)
  have hi : Primrec (fun p : ℕ × ℕ => move^[p.1-1] (0,p.2)) :=
    Primrec.nat_iterate (Primrec.nat_sub.comp .fst (.const 1))
      ((Primrec.const 0).pair .snd) (hm.comp .snd).to₂
  exact (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (.const 0)
    (Primrec₂.natPair.comp (Primrec.fst.comp hi) (Primrec.snd.comp hi))).to₂

private theorem evalComp (a b : Code) (u : ℕ) : (a.comp b).eval u = (b.eval u).bind (fun v => a.eval v) := by rw [Code.eval]; rfl
private def project : ℕ → Code
  | 0 => .right
  | k+1 => .comp (project k) .left

private theorem project_ok (x : Fin n → ℕ) (i : Fin n) :
    (project (n-1-i.val)).eval (stack x) = Part.some (x i) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [← Fin.snoc_init_self x, stack_snoc]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [project, Code.eval]
    · rw [show n+1-1-j.castSucc.val = (n-1-j.val)+1 by simp; omega]
      rw [project, evalComp]; simp [Code.eval, ih]

private def collect (l : List Code) := l.foldl Code.pair Code.zero

private theorem collect_ok (c : Fin n → Code) (u v : ℕ) :
    v ∈ (collect (List.ofFn c)).eval u ↔
    ∃ y : Fin n → ℕ, (∀ i, y i ∈ (c i).eval u) ∧ stack y = v := by
  induction n generalizing v with
  | zero =>
    simp [collect, stack, eq_comm]; exact Part.mem_some_iff
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, collect, List.foldl_append, List.foldl_cons,
      List.foldl_nil, Code.eval]
    simp only [Seq.seq, Part.map_eq_map, Part.mem_bind_iff, Part.mem_map_iff]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, b, hb, e⟩
      obtain ⟨y, hy, rfl⟩ := (ih _ a).mp ha
      refine ⟨Fin.snoc y b, ?_, by rw [stack_snoc]; exact e⟩
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hb
      · simpa using hy j
    · rintro ⟨y, hy, rfl⟩
      refine ⟨_, ⟨stack (Fin.init y), (ih _ _).mpr ⟨_, fun i => hy i.castSucc, rfl⟩, rfl⟩,
        _, hy (Fin.last n), ?_⟩
      rw [← stack_snoc, Fin.snoc_init_self]

private def shuffle : Code :=
  .pair (.pair .left (.comp .left .right)) (.comp .right .right)

private theorem shuffle_ok (a j v : ℕ) :
    shuffle.eval (Nat.pair a (Nat.pair j v)) = Part.some (Nat.pair (Nat.pair a j) v) := by
  simp only [shuffle, Code.eval.eq_5, Seq.seq, Part.map_eq_map, evalComp]
  simp [Code.eval]

private def node (d : PRScheme.Node) (l : List Code) :=
  let a := d.2.2.1
  let b := d.2.2.2
  let f := l.getD a Code.zero
  if d.2.1 = 1 then Code.comp .succ .right
  else if d.2.1 = 2 then project (d.1-1-a)
  else if d.2.1 = 3 then Code.comp f (collect (b.map fun i => l.getD i Code.zero))
  else if d.2.1 = 4 then Code.prec f (.comp (l.getD (b.getD 0 0) Code.zero) shuffle)
  else if d.2.1 = 5 then Code.comp (.rfind' f) (.pair Code.id .zero)
  else Code.zero

private theorem node_pr : Primrec₂ node := by
  have hp : Primrec project := by
    apply (Primrec.nat_iterate (h := fun (_ : ℕ) c => Code.comp c .left) .id
      (.const Code.right) (primrec₂_comp.comp .snd (.const _)).to₂).of_eq
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [id_eq, Function.iterate_succ_apply', project]; exact congrArg (Code.comp · .left) ih
  have hc : Primrec collect := Primrec.list_foldl (h := fun _ p => Code.pair p.1 p.2)
    .id (.const _) (primrec₂_pair.comp (Primrec.fst.comp .snd) (Primrec.snd.comp .snd)).to₂
  have hd : Primrec (fun p : PRScheme.Node × List Code => p.1.2) := Primrec.snd.comp .fst
  have ht := Primrec.fst.comp hd
  have ha := Primrec.fst.comp (Primrec.snd.comp hd)
  have hb := Primrec.snd.comp (Primrec.snd.comp hd)
  have get := Primrec.list_getD Code.zero
  have hf := get.comp Primrec.snd ha
  have hm : Primrec (fun p : PRScheme.Node × List Code =>
      p.1.2.2.2.map fun i => p.2.getD i Code.zero) :=
    Primrec.list_map hb (get.comp (Primrec.snd.comp .fst) .snd).to₂
  exact (Primrec.ite (Primrec.eq.comp ht (.const 1)) (.const _)
    (Primrec.ite (Primrec.eq.comp ht (.const 2))
      (hp.comp (Primrec.nat_sub.comp (Primrec.nat_sub.comp (Primrec.fst.comp .fst) (.const 1)) ha))
    (Primrec.ite (Primrec.eq.comp ht (.const 3)) (primrec₂_comp.comp hf (hc.comp hm))
    (Primrec.ite (Primrec.eq.comp ht (.const 4))
      (primrec₂_prec.comp hf (primrec₂_comp.comp
        (get.comp .snd ((Primrec.list_getD 0).comp hb (.const 0))) (.const shuffle)))
    (Primrec.ite (Primrec.eq.comp ht (.const 5))
      (primrec₂_comp.comp (primrec_rfind'.comp hf) (.const _)) (.const _)))))).to₂

private def table : ℕ → List Code
  | 0 => []
  | k+1 => table k ++ [node (unpack k) (table k)]

private def build (k : ℕ) := node (unpack k) (table k)

private theorem lookup {i k : ℕ} (h : i < k) : (table k).getD i Code.zero = build i := by
  have e : ∀ j, table j = (List.range j).map build := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [table, List.range_succ, List.map_append, ← ih]; rfl
  simp [e, List.getD, h]

private theorem build_pr : Primrec build := by
  have hu := PRScheme.syntaxPR.2.1
  have ht : Primrec table := by
    apply (Primrec.nat_rec₁ (f := fun k l => l ++ [node (unpack k) l]) []
      (Primrec.list_append.comp .snd
        (Primrec.list_cons.comp (node_pr.comp (hu.comp .fst) .snd) (.const []))).to₂).of_eq
    intro k
    induction k <;> simp_all [table]
  exact node_pr.comp hu ht


private theorem build_ok (s : PartialTree n) (x : Fin n → ℕ) :
    (build s.code).eval (stack x) = s.eval x := by
  induction s with
  | zero => simp [build, code, node, eval]; rfl
  | succ =>
    simp [build, code, node, stack, eval, evalComp, Code.eval]
  | proj i => simpa [build, code, node, eval] using project_ok x i
  | @comp n m f gs hf hg =>
    let l := List.ofFn fun i => (gs i).code
    have h := smaller n 3 f.code l
    have hl : l.map (fun i => (table (pack (n,3,f.code,l))).getD i Code.zero) =
        List.ofFn (fun i => build (gs i).code) := by
      unfold l
      rw [List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      exact lookup (h.2 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
    rw [code, build, unpack_pack]
    change (node (n,3,f.code,l) (table (pack (n,3,f.code,l)))).eval _ = _
    simp only [node, show (3:ℕ) ≠ 1 by decide, show (3:ℕ) ≠ 2 by decide,
      ite_false, ite_true, lookup h.1, hl, evalComp]
    apply Part.ext
    intro v
    rw [mem_comp, Part.mem_bind_iff]
    simp only [collect_ok, hg]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hv⟩
      exact ⟨y, hy, hf y ▸ hv⟩
    · rintro ⟨y, hy, hv⟩
      exact ⟨_, ⟨y,hy,rfl⟩, by rw [hf]; exact hv⟩
  | @prec n g h hg hh =>
    have b := smaller (n+1) 4 g.code [h.code]
    rw [code, build, unpack_pack]
    simp only [node, Nat.reduceEqDiff, ite_false, ite_true,
      List.getD_cons_zero, lookup b.1, lookup (b.2 h.code (by simp))]
    rw [← Fin.snoc_init_self x]
    generalize Fin.init x = y
    generalize x (Fin.last n) = j
    induction j with
    | zero => rw [stack_snoc, Code.eval_prec_zero, prec_zero, hg]
    | succ j ih =>
      rw [stack_snoc, Code.eval_prec_succ, prec_succ, ← ih, stack_snoc]
      change Part.bind _ _ = Part.bind _ _
      congr 1
      funext v
      rw [evalComp, shuffle_ok, Part.bind_some, ← stack_snoc, ← stack_snoc, hh]
  | @mu n g hg =>
    have b := smaller n 5 g.code []
    rw [code, build, unpack_pack]
    simp only [node, Nat.reduceEqDiff, ite_false, ite_true, lookup b.1, evalComp]
    have e : ∀ u, (Code.pair Code.id .zero).eval u = Part.some (Nat.pair u 0) := by
      intro u; simp [Code.eval, Seq.seq]; rfl
    rw [e, Part.bind_some, Code.eval, Nat.unpaired, Nat.unpair_pair, eval]
    simp only [Nat.add_zero, ← stack_snoc, hg, Part.map_eq_map]
    exact Part.map_id' (fun _ => rfl) _

theorem forwardBridge : forwardSpec := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Nat.Partrec.of_primrec
    (Primrec₂.unpaired'.mpr convert_pr))
  refine ⟨fun k => (build k).comp (c.curry (arity k)),
    (primrec₂_comp.comp build_pr (Code.primrec₂_curry.comp (.const c)
      PRScheme.syntaxPR.2.2.1)).to_comp, ?_⟩
  intro n s u
  rw [evalComp, arity_code, Code.eval_curry, hc]
  change (Part.some (Nat.unpaired convertInput (Nat.pair n u))).bind _ = _
  rw [Nat.unpaired, Nat.unpair_pair, convert_eq, Part.bind_some]
  exact build_ok s _



private theorem represent {k} {f : (Fin k → ℕ) → ℕ} (h : Primrec f) :
    ∃ s : PartialTree k, ∀ x, s.eval x = Part.some (f x) := by
  obtain ⟨t,ht⟩ := (PRScheme.tuple_iff f).mpr h
  exact ⟨liftPR t, fun x => by rw [eval_liftPR, ht]⟩

private def app (s : PartialTree 1) (a : PartialTree n) := s.comp (fun _ => a)
private def bin (s : PartialTree 2) (a b : PartialTree n) := s.comp ![a,b]

private theorem app_mem (s : PartialTree 1) (a : PartialTree n) (x : Fin n → ℕ) (v : ℕ) :
    v ∈ (app s a).eval x ↔ ∃ j ∈ a.eval x, v ∈ s.eval ![j] := by
  rw [app, mem_comp]
  constructor
  · rintro ⟨y, hy, hv⟩
    refine ⟨y 0, hy 0, ?_⟩
    rwa [show ![y 0] = y from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  · rintro ⟨j,hj,hv⟩
    exact ⟨![j], fun i => by rw [Subsingleton.elim i 0]; exact hj, hv⟩

private theorem bin_eq (s : PartialTree 2) {a b : PartialTree n} {x : Fin n → ℕ}
    {i j : ℕ} (ha : a.eval x = Part.some i) (hb : b.eval x = Part.some j) :
    (bin s a b).eval x = s.eval ![i,j] := by
  have e : gather (fun k => (![a,b] k).eval x) = Part.some ![i,j] := by
    apply Part.eq_some_iff.mpr
    rw [mem_gather]
    intro k
    refine Fin.cases ?_ (fun l => ?_) k
    · exact Part.eq_some_iff.mp ha
    · rw [Subsingleton.elim l 0]
      exact Part.eq_some_iff.mp hb
  rw [bin, eval, e, Part.bind_some]

open Denumerable Encodable

private def valid (c u j : ℕ) :=
  Code.evaln j.unpair.1 (ofNat Code c) u = some j.unpair.2

private theorem universal :
    ∃ s : PartialTree 2, ∀ (c : Code) (u : ℕ), s.eval ![encode c,u] = c.eval u := by
  classical
  have p (i : Fin 3) : Primrec (fun x : Fin 3 → ℕ => x i) :=
    Primrec.fin_app.comp .id (.const i)
  have h : PrimrecPred (fun x : Fin 3 → ℕ => valid (x 0) (x 1) (x 2)) :=
    Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp (p 2))).pair
        ((Primrec.ofNat Code).comp (p 0))).pair (p 1)))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp (p 2))))
  obtain ⟨t, ht⟩ := represent (Primrec.ite h (.const 0) (.const (1:ℕ)))
  obtain ⟨r, hr⟩ := represent (k := 1) (Primrec.snd.comp
    (Primrec.unpair.comp (Primrec.fin_app.comp .id (.const 0))))
  refine ⟨app r t.mu, fun c u => ?_⟩
  have test (j : ℕ) : t.eval (Fin.snoc ![encode c,u] j) =
      Part.some (if valid (encode c) u j then 0 else 1) := by rw [ht]; rfl
  have sound (j : ℕ) (hj : valid (encode c) u j) : j.unpair.2 ∈ c.eval u := by
    apply Code.evaln_sound (k := j.unpair.1)
    simpa [valid] using hj
  apply Part.ext
  intro v
  rw [app_mem]
  constructor
  · rintro ⟨j,hj,hv⟩
    have hz := (mem_mu _ _ _).mp hj |>.1
    rw [test, Part.mem_some_iff] at hz
    rw [hr, Part.mem_some_iff] at hv
    subst v
    exact sound j (by split at hz <;> simp_all)
  · intro hv
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hv
    have ex : ∃ j, valid (encode c) u j := ⟨Nat.pair k v, by simpa [valid] using hk⟩
    let j := Nat.find ex
    have hj : valid (encode c) u j := Nat.find_spec ex
    refine ⟨j, (mem_mu _ _ _).mpr ⟨?_, ?_⟩, ?_⟩
    · rw [test, ite_eq_left hj]; exact Part.mem_some _
    · intro i hi
      rw [test, ite_eq_right (Nat.find_min ex hi)]
      exact ⟨1, Part.mem_some _, by decide⟩
    · rw [hr, Part.mem_some_iff]
      exact Part.mem_unique hv (sound j hj)



private def num (n : ℕ) : ℕ → PartialTree n
  | 0 => zero
  | j+1 => app succ (num n j)

private theorem num_ok (x : Fin n → ℕ) (j : ℕ) : (num n j).eval x = Part.some j := by
  induction j with
  | zero => rw [num, eval]
  | succ j ih =>
    rw [num, Part.eq_some_iff, app_mem]
    exact ⟨j, Part.eq_some_iff.mp ih, by rw [eval]; exact Part.mem_some _⟩

private def revProj (n j : ℕ) : PartialTree n :=
  if h : n = 0 then zero else proj ⟨n-1-j, by omega⟩

private def suffixTree (s : PartialTree 2) (n : ℕ) : ℕ → PartialTree n
  | 0 => zero
  | j+1 => if j = 0 then revProj n j else bin s (revProj n j) (suffixTree s n j)

private theorem suffix_ok {s : PartialTree 2}
    (hs : ∀ x, s.eval x = Part.some (pairT (x 0) (x 1)))
    (x : Fin n → ℕ) (k : ℕ) (y : Fin k → ℕ) (h : k ≤ n)
    (hy : ∀ (i : Fin k) (j : Fin n), j.val = n-k+i.val → x j = y i) :
    (suffixTree s n k).eval x = Part.some (tupleT (List.ofFn y)) := by
  induction k with
  | zero => simp [suffixTree, eval, tupleT]
  | succ k ih =>
    have he : (revProj n k).eval x = Part.some (y 0) := by
      rw [revProj, dif_neg (by omega), eval, hy 0 _ (by simp; omega)]
    rw [suffixTree, List.ofFn_succ]
    split
    · subst k; simpa [tupleT] using he
    · have ht := ih (fun i => y i.succ) (by omega)
        (fun i j e => hy i.succ j (by simp; omega))
      rw [bin_eq s he ht, hs]
      cases k with
      | zero => contradiction
      | succ k => rw [List.ofFn_succ, tupleT]; rfl

private def combine (s : PartialTree 2) (p : ℕ × ℕ × ℕ) :=
  pack (p.1, 3, s.code, [p.2.1,p.2.2])

private theorem bin_code (s : PartialTree 2) (a b : PartialTree n) :
    (bin s a b).code = combine s (n,a.code,b.code) := by
  simp [bin, code, List.ofFn_succ, combine]

private theorem combine_pr (s : PartialTree 2) : Primrec (combine s) :=
  PRScheme.compCodePR.comp (Primrec.fst.pair ((Primrec.const s.code).pair
    (Primrec.list_cons.comp (Primrec.fst.comp .snd)
      (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const [])))))

private theorem zero_pr : Primrec (fun n => (zero (n := n)).code) := by
  simp only [code]
  exact PRScheme.syntaxPR.1.comp (Primrec.id.pair (.const _))

private theorem num_pr : Primrec₂ (fun n j => (num n j).code) := by
  apply (Primrec.nat_rec zero_pr (g := fun n p => pack (n,3,succ.code,[p.2]))
    (PRScheme.compCodePR.comp (Primrec.fst.pair ((Primrec.const succ.code).pair
      (Primrec.list_cons.comp (Primrec.snd.comp .snd) (.const []))))).to₂).of_eq
  intro n j
  induction j <;> simp_all [num, app, code, List.ofFn_succ]

private theorem suffix_pr (s : PartialTree 2) : Primrec₂ (fun n j => (suffixTree s n j).code) := by
  have hp : Primrec₂ (fun n j => (revProj n j).code) := by
    apply (Primrec.ite (Primrec.eq.comp .fst (.const 0)) (zero_pr.comp .fst)
      (PRScheme.syntaxPR.1.comp (Primrec.fst.pair ((Primrec.const 2).pair
        ((Primrec.nat_sub.comp (Primrec.nat_sub.comp .fst (.const 1)) .snd).pair
          (.const [])))))).to₂.of_eq
    intro n j
    simp only [revProj]; split <;> simp_all [code]
  have hr := hp.comp (Primrec.fst (α := ℕ) (β := ℕ × ℕ)) (Primrec.fst.comp .snd)
  apply (Primrec.nat_rec zero_pr (Primrec.ite
    (Primrec.eq.comp (Primrec.fst.comp .snd) (.const 0)) hr
    ((combine_pr s).comp (Primrec.fst.pair (hr.pair (Primrec.snd.comp .snd))))).to₂).of_eq
  intro n j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [suffixTree]
    split <;> simp_all [bin_code]


theorem backwardBridge : backwardSpec := by
  obtain ⟨s, hs⟩ := universal
  have p (i : Fin 2) : Primrec (fun x : Fin 2 → ℕ => x i) :=
    Primrec.fin_app.comp .id (.const i)
  obtain ⟨t, ht⟩ := represent (Pair.pairT_pr.comp (p 0) (p 1))
  refine ⟨fun n c => bin s (num n (encode c)) (suffixTree t n n), ?_, ?_⟩
  · simp only [bin_code]
    exact ((combine_pr s).comp (Primrec.fst.pair
      ((num_pr.comp .fst (Primrec.encode.comp .snd)).pair
        ((suffix_pr t).comp .fst .fst)))).to_comp
  · intro n c x
    have h := suffix_ok ht x n x le_rfl (fun i j e => by
      have : j = i := Fin.ext (by simpa using e)
      rw [this])
    rw [bin_eq s (num_ok x _) h, hs]

private theorem unpack_pr (n : ℕ) : Primrec (unpackTuple n) := by
  induction n with
  | zero =>
    apply Primrec.fin_curry.mpr
    exact (Primrec.fin_curry₁.mpr (fun i => Fin.elim0 i)).swap
  | succ n ih =>
    apply Primrec.fin_curry.mpr
    apply Primrec₂.swap
    apply Primrec.fin_curry₁.mpr
    intro i
    cases n with
    | zero => simp only [unpackTuple]; exact .id
    | succ n =>
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [unpackTuple] using Pair.fstT_pr
      · simp only [unpackTuple, Fin.cons_succ]
        exact Primrec.fin_app.comp (ih.comp Pair.sndT_pr) (.const j)

theorem partialBridge : partialSpec := by
  intro n f
  constructor
  · rintro ⟨s,rfl⟩
    obtain ⟨compile,_,hc⟩ := forwardBridge
    have h : Partrec (compile s.code).eval :=
      Partrec.nat_iff.mpr (Code.exists_code.mpr ⟨_,rfl⟩)
    have hp : Primrec (fun x : Fin n → ℕ => tupleT (List.ofFn x)) :=
      Pair.primitive.2.2.2.2.2.1.comp
        (Primrec.list_ofFn (fun i => Primrec.fin_app.comp .id (.const i)))
    exact (h.comp hp.to_comp).of_eq fun x => (hc s _).trans (packed_eval s x)
  · intro hf
    obtain ⟨c,hc⟩ := Code.exists_code.mp
      (Partrec.nat_iff.mp (hf.comp (unpack_pr n).to_comp))
    obtain ⟨translate,_,ht⟩ := backwardBridge
    refine ⟨translate n c, funext fun x => ?_⟩
    rw [ht, hc]
    simp only [unpack_ofFn]

theorem totalBridge : totalSpec := by
  intro n f
  change _ ↔ Partrec (fun x => Part.some (f x))
  rw [← partialBridge]
  exact exists_congr fun _ => funext_iff.symm

end PC2D1.FND05.PartBridge

