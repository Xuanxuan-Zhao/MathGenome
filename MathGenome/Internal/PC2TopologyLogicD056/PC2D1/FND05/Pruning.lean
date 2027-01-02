import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.D02_01
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Pruning
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Weihrauch
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.Pruning
open Weihrauch MetricNames CompactExamples BinaryTrees SequenceTrees
open FND04.PairData FND04.Pair OracleBlocks Encodable
noncomputable section
attribute [local instance] PiNat.metricSpace
open private toBallPR toWordC pad_initial from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompactExamples

private abbrev U (f : Name → Name) := UniformOn (fun p : Name => p) f

private theorem purePR {f : Name} (h : Primrec f) : U (fun _ => f) := by
  obtain ⟨e,he⟩ := OracleBlocks.basic.1 f h
  exact ⟨e, fun p i => by rw [he]; exact Part.mem_some _⟩

private theorem applyU {f g : Name → Name} (hf : U f) (hg : U g) :
    U (fun p i => g p (f p i)) := by
  obtain ⟨e,he⟩ := hf
  obtain ⟨d,hd⟩ := hg
  obtain ⟨r,hr⟩ := (composition (Oracle.phi e) (Oracle.phi d)
    ⟨e, fun _ _ => rfl⟩ ⟨d, fun _ _ => rfl⟩).1
  exact ⟨r,fun p i => by simp only [hr, Part.eq_some_iff.mpr (he p i), Part.bind_some]; exact hd p _⟩

open Nat.Partrec in
theorem uniformComputable {f : Name} (h : Computable f) :
    UniformOn (fun p : Name => p) (fun _ => f) := by
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h)
  let ok := fun x j : ℕ => Code.evaln j.unpair.1 c x = some j.unpair.2
  have pr : PrimrecPred (fun z => ok (fstT z) (sndT z)) :=
    Primrec.eq.comp (Code.primrec_evaln.comp
      (((Primrec.fst.comp (Primrec.unpair.comp sndT_pr)).pair (.const c)).pair fstT_pr))
      (Primrec.option_some.comp (Primrec.snd.comp (Primrec.unpair.comp sndT_pr)))
  let test : Name := fun z => if ok (fstT z) (sndT z) then 0 else 1
  have ht : Primrec test := Primrec.ite pr (.const 0) (.const 1)
  obtain ⟨e,he⟩ := minimization _ (OracleBlocks.basic.1 test ht)
  have ex (x : ℕ) : ∃ j, ok x j := by
    have hx : f x ∈ c.eval x := by rw [hc]; exact Part.mem_some _
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp hx
    exact ⟨Nat.pair k (f x), by simpa [ok] using hk⟩
  let j := fun x => Nat.find (ex x)
  have hj : U (fun _ => j) := by
    refine ⟨e,fun p x => ?_⟩
    rw [he]
    apply Nat.mem_rfind.mpr
    constructor
    · simp [test, j, Nat.find_spec (ex x)]
    · intro m hm
      simp [test, Nat.find_min (ex x) hm]
  suffices hh : (fun p : Name => fun x => (j x).unpair.2) = (fun _ : Name => f) by
    rw [← hh]
    exact applyU hj (purePR (Primrec.snd.comp Primrec.unpair))
  funext p x
  have hx : (j x).unpair.2 ∈ c.eval x :=
    Code.evaln_sound (k := (j x).unpair.1) (Nat.find_spec (ex x))
  rw [hc] at hx
  exact Part.mem_some_iff.mp hx

private def word (n : ℕ) : BitWord :=
  (StringCodes.decode n).map (fun a => decide (a = 1))

@[simp] private theorem word_code (w : BitWord) : word (code w) = w := by
  simp only [word, code, StringCodes.decode_code, List.map_map]
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [ih, Function.comp_def] at *

private theorem wordPR : Primrec word :=
  Primrec.list_map StringCodes.decode_pr
    (g := fun _ a => decide (a = 1)) (Primrec.eq.comp Primrec.snd (.const 1)).decide

private theorem codePR : Primrec code := by
  have hb : Primrec Bool.toNat := by
    apply (Primrec.cond Primrec.id (.const (1 : ℕ)) (.const 0)).of_eq
    intro b
    cases b <;> rfl
  exact StringCodes.code_pr.comp (Primrec.list_map Primrec.id
    (g := fun _ b => Bool.toNat b) (hb.comp Primrec.snd))

private def start (i : ℕ) : ℕ := if code (word i) = i then 1 else 0

private def update (i v a : ℕ) : ℕ :=
  if a = 0 then v else
    if toWord a.pred = (word i).take (toWord a.pred).length then 0 else v

private def scan (p : Name) (i : ℕ) : ℕ → ℕ
  | 0 => start i
  | j+1 => update i (scan p i j) (p j)

private def step (p : Name) (z : ℕ) :=
  update (fstT z) (sndT (sndT z)) (p (fstT (sndT z)))

private theorem stepU : U step := by
  let slot := fun (p : Name) z => p (fstT (sndT z))
  have hs : U slot := applyU (purePR (fstT_pr.comp sndT_pr)) (UniformOn.self _)
  have hw : U (fun p z => code (toWord (slot p z).pred)) :=
    applyU hs (uniformComputable (codePR.to_comp.comp (toWordC.comp Primrec.pred.to_comp)))
  let v := fun z => sndT (sndT (fstT z))
  let w := fun z => word (sndT (sndT z))
  let test := fun z => if fstT (sndT z) = 0 then v z else
    if w z = (word (fstT (fstT z))).take (w z).length then 0 else v z
  have hv := sndT_pr.comp (sndT_pr.comp fstT_pr)
  have hword := wordPR.comp (sndT_pr.comp sndT_pr)
  have ht : Primrec test :=
    Primrec.ite (Primrec.eq.comp (fstT_pr.comp sndT_pr) (.const 0)) hv
      (Primrec.ite (Primrec.eq.comp hword (Primrec.list_take.comp
        (Primrec.list_length.comp hword) (wordPR.comp (fstT_pr.comp fstT_pr)))) (.const 0) hv)
  have h := applyU ((purePR Primrec.id).pair (hs.pair hw)) (purePR ht)
  unfold step
  simpa [pack, test, w, v, slot, step, update] using h

private theorem scanU : U (fun p z => scan p (fstT z) (sndT z)) := by
  obtain ⟨e,he⟩ := stepU
  have hs : Primrec start :=
    Primrec.ite (Primrec.eq.comp (codePR.comp wordPR) .id) (.const 1) (.const 0)
  obtain ⟨r,hr⟩ := recursion _ (Oracle.phi e) (OracleBlocks.basic.1 _ hs)
    ⟨e,fun _ _ => rfl⟩
  refine ⟨r,fun p z => ?_⟩
  simp only [hr]
  generalize fstT z = i
  generalize sndT z = j
  induction j with
  | zero => exact Part.mem_some _
  | succ j ih =>
    simp only [iteration, Part.eq_some_iff.mpr ih, Part.bind_some]
    simpa [step,scan] using he p (pairT i (pairT j (scan p i j)))

def allowed (p : Name) (w : BitWord) (n : ℕ) : Prop :=
  ∀ j < n, p j ≠ 0 → ¬ List.IsPrefix (toWord (p j).pred) w

def delayed (p : Name) : BitTree :=
  ⟨{w | allowed p w w.length}, by
    intro s t h ht j hj ha hp
    exact ht j (hj.trans_le h.length_le) ha (hp.trans h)⟩

private theorem scan_eq (p : Name) (i n : ℕ) :
    scan p i n = (bits {k | code (word k) = k ∧ allowed p (word k) n} i).toNat := by
  classical
  have b (n : ℕ) : bits {k | code (word k) = k ∧ allowed p (word k) n} i =
      decide (code (word i) = i ∧ allowed p (word i) n) := by
    apply Bool.eq_iff_iff.mpr
    simp [bits_true]
  induction n with
  | zero => rw [b]; simp [scan, start, allowed, Bool.toNat]
  | succ n ih =>
    have a : allowed p (word i) (n+1) ↔ allowed p (word i) n ∧
        (p n ≠ 0 → ¬ List.IsPrefix (toWord (p n).pred) (word i)) := by
      simp only [allowed, Nat.forall_lt_succ_right]
    rw [scan, ih, b, b, a, List.prefix_iff_eq_take]
    unfold update
    split
    · rename_i h; simp [h]
    · rename_i h
      split
      · rename_i he
        rw [eq_true he]
        simp [h]
      · rename_i he
        rw [eq_false he]
        simp

theorem delayedUniform : UniformOn (fun p : Name => p) (fun p => treeName (delayed p)) := by
  have h := applyU (purePR (pairT_pr.comp Primrec.id
    (Primrec.list_length.comp wordPR))) scanU
  have eq : (fun p : Name => treeName (delayed p)) =
      (fun p i => scan p i (word i).length) := by
    funext p i
    rw [scan_eq]
    unfold treeName characteristic
    apply congrArg Bool.toNat
    apply Bool.eq_iff_iff.mpr
    rw [bits_true,bits_true]
    change _ ↔ code (word i) = i ∧ allowed p (word i) (word i).length
    constructor
    · rintro ⟨s,hs,rfl⟩
      simp only [word_code]
      exact ⟨trivial, hs⟩
    · rintro ⟨hk,ha⟩
      exact ⟨word i,ha,hk⟩
  rw [eq]
  simpa using h

private theorem take_initial (x : Cantor) {m n : ℕ} (h : m ≤ n) :
    (initial x n).take m = initial x m := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj
    simp [initial]

private theorem initial_prefix (x : Cantor) {m n : ℕ} (h : m ≤ n) :
    List.IsPrefix (initial x m) (initial x n) := by
  rw [List.prefix_iff_eq_take, length_initial, take_initial x h]

theorem delayed_body {p : Name} {F : Set Cantor} (hp : NegativeName point p F) :
    BinaryTrees.body (delayed p) = F := by
  ext x
  constructor
  · intro hx
    by_contra hn
    obtain ⟨j,k,hj,hk⟩ := (hp x).mp hn
    rw [← toWord_correct] at hk
    let n := max (j+1) (toWord k).length
    apply hx n j (by rw [length_initial]; exact Nat.lt_of_succ_le (le_max_left ..))
      (by simp [hj])
    rw [hj,Nat.pred_succ]
    change initial x (toWord k).length = toWord k at hk
    exact hk ▸ initial_prefix x (show (toWord k).length ≤ n from le_max_right ..)
  · intro hx n j _ hj hpre
    apply (hp x).mpr _ hx
    refine ⟨j,(p j).pred,(Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hj)).symm,?_⟩
    rw [← toWord_correct]
    have hl := hpre.length_le
    rw [length_initial] at hl
    exact ((List.prefix_iff_eq_take.mp hpre).trans (take_initial x hl)).symm

theorem pathExists (T : BitTree) (h : IsInfinite T) :
    (BinaryTrees.body T).Nonempty := by
  let A : ℕ → Set Cantor := fun n => {x | initial x n ∈ T.val}
  have hc (n : ℕ) : IsClosed (A n) := by
    rw [← isOpen_compl_iff]
    apply isOpen_iff_forall_mem_open.mpr
    intro x hx
    refine ⟨SequenceTrees.cylinder (initial x n), ?_, ?_, ?_⟩
    · intro y hy
      change initial y (initial x n).length = initial x n at hy
      rw [length_initial] at hy
      intro hm
      apply hx
      change initial x n ∈ T.val
      rw [← hy]
      exact hm
    · rw [cylinder_initial]
      exact PiNat.isOpen_cylinder _ _ _
    · change initial x (initial x n).length = _
      rw [length_initial]
  have hn (n : ℕ) : (A n).Nonempty := by
    obtain ⟨s,hs,hl⟩ := (levelTest_true T n).mp ((infinite_iff_levels T).mp h n)
    subst n
    exact ⟨pad s, by change initial (pad s) s.length ∈ T.val; rwa [pad_initial]⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed A
    (fun n x hx => T.property (initial_prefix x (Nat.le_succ n)) hx) hn (hc 0).isCompact hc
  exact ⟨x,Set.mem_iInter.mp hx⟩

def missing (p : Name) : Name := fun i =>
  if p (code (word i)) = 0 then toBall (word i) + 1 else 0

theorem missingUniform : UniformOn (fun p : Name => p) missing := by
  have h := applyU (purePR (codePR.comp wordPR)) (UniformOn.self _)
  let f : Name := fun z => if sndT z = 0 then toBall (word (fstT z)) + 1 else 0
  have hf : Primrec f := Primrec.ite (Primrec.eq.comp sndT_pr (.const 0))
    (Primrec.succ.comp (toBallPR.comp (wordPR.comp fstT_pr))) (.const 0)
  unfold missing
  simpa [f,pack] using applyU ((purePR Primrec.id).pair h) (purePR hf)

theorem missingName (T : BitTree) :
    NegativeName point (missing (treeName T)) (BinaryTrees.body T) := by
  have zero (w : BitWord) : treeName T (code w) = 0 ↔ w ∉ T.val := by
    rw [← nodeTest_true]
    change (nodeTest (characteristic T) w).toNat = 0 ↔ _
    cases nodeTest (characteristic T) w <;> decide
  intro x
  constructor
  · intro hx
    change ¬ ∀ n, initial x n ∈ T.val at hx
    obtain ⟨n,hn⟩ := not_forall.mp hx
    refine ⟨code (initial x n),toBall (initial x n),by simp [missing,zero,hn],?_⟩
    rw [toBall_correct]
    change initial x (initial x n).length = _
    rw [length_initial]
  · rintro ⟨j,k,hj,hk⟩ hx
    unfold missing at hj
    split at hj
    · rename_i h
      obtain rfl := Nat.succ.inj hj
      rw [toBall_correct] at hk
      apply (zero _).mp h
      exact (show initial x (word j).length = word j from hk) ▸ hx (word j).length
    · omega

private theorem pass (P Q : Problem) (K : Name → Name) :
    UniformOn (fun z : replies P Q K => pack z.val.1 z.val.2)
      (fun z => z.val.2) :=
  (UniformOn.projections (fun z : replies P Q K => z.val.1) (fun z => z.val.2)).2

private theorem infiniteDelayed {p : Name} {F : Set Cantor} (hp : NegativeName point p F)
    (hne : F.Nonempty) : IsInfinite (delayed p) := by
  rw [← delayed_body hp] at hne
  obtain ⟨x,hx⟩ := hne
  exact fun n => ⟨initial x n,hx n,(length_initial x n).ge⟩

private theorem closedBody (T : BitTree) : IsClosed (BinaryTrees.body T) :=
  isOpen_compl_iff.mp (D02_01.named_open (missingName T))

theorem equivalence : equivalenceSpec := by
  constructor
  · let K := fun p => treeName (delayed p)
    refine ⟨K,fun _ q => q,delayedUniform.reindex (fun p : (closedChoice point).dom => p.val),
      pass _ _ K,?_,?_⟩
    · rintro p ⟨F,hp,_,hne⟩
      exact ⟨delayed p,rfl,infiniteDelayed hp hne⟩
    · intro p _ q hq F hp hF
      obtain ⟨x,hx,hpath⟩ := hq (delayed p) rfl (infiniteDelayed hp hF.2)
      exact ⟨x,hx,by rw [← delayed_body hp]; exact hpath⟩
  · refine ⟨missing,fun _ q => q,missingUniform.reindex (fun p : pathChoice.dom => p.val),
      pass _ _ missing,?_,?_⟩
    · rintro p ⟨T,rfl,hT⟩
      exact ⟨BinaryTrees.body T,missingName T,closedBody T,pathExists T hT⟩
    · intro p _ q hq T hp hT
      subst p
      exact hq (BinaryTrees.body T) (missingName T) ⟨closedBody T,pathExists T hT⟩

end
end PC2D1.FND05.Pruning
