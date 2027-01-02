import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBMachine
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C01_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 FND04.PairData
noncomputable section
namespace Machine
open StringCodes Pair

@[simp] theorem left (a b : ℕ) : fstT (pairT a b) = a := (Pair.projections a b).1
@[simp] theorem right (a b : ℕ) : sndT (pairT a b) = b := (Pair.projections a b).2

def write (u r v : ℕ) :=
  code ((List.range (length u + r + 1)).map fun i => if i = r then v else read u i)

theorem read_write (u r v i : ℕ) :
    read (write u r v) i = if i = r then v else read u i := by
  obtain ⟨l,rfl⟩ := code_surjective u
  by_cases h : i < l.length + r + 1
  · simp [write, read_code, List.getD_eq_getElem?_getD, h]
  · have h' : l.length ≤ i := by omega
    have h'' : i ≠ r := by omega
    simp [write, read_code, List.getD_eq_getElem?_getD, List.getElem?_eq_none, h', h'', Nat.le_of_not_gt h]

variable {α : Type} [Primcodable α] {u r v : α → ℕ}

theorem write_pr (hu : Primrec u) (hr : Primrec r) (hv : Primrec v) :
    Primrec fun a => write (u a) (r a) (v a) := by
  unfold write
  exact tabulation (Primrec.nat_add.comp (Primrec.nat_add.comp (length_pr.comp hu) hr) (.const 1))
    (Primrec.ite (Primrec.eq.comp .snd (hr.comp .fst)) (hv.comp .fst)
      (read_pr.comp (hu.comp .fst) .snd)).to₂

def pack (k t i w : ℕ) := pairT k (pairT t (pairT i w))
def more (k t i w : ℕ) := pairT 1 (pack k t i w)
def question (z : ℕ) :=
  let k := fstT z
  let i := fstT (sndT (sndT z))
  let w := sndT (sndT (sndT z))
  let n := read (fstT (sndT k)) i
  pairT (fstT k) (read w (fstT (n / 2)))

def advance (k t i w b : ℕ) :=
  let p := fstT (sndT k)
  let n := read p i
  let a := n / 2
  if t = 1 then pairT 0 (read w 0)
  else if t = 2 then more k 2 i w
  else if i < length p then
    if n % 2 = 0 then
      if a = 0 then more k 1 i w
      else if a % 2 = 1 then
        let j := a / 2
        let s := fstT j
        more k 0 (sndT j) (write w s (read w s + 1))
      else
        let j := (a - 2) / 2
        let s := fstT j
        if read w s = 0 then more k 0 (sndT (sndT j)) w
        else more k 0 (fstT (sndT j)) (write w s (read w s - 1))
    else more k 0 (if b = 1 then fstT (sndT a) else sndT (sndT a)) w
  else more k 2 i w

def update (y : ℕ) :=
  let z := fstT y
  advance (fstT z) (fstT (sndT z)) (fstT (sndT (sndT z))) (sndT (sndT (sndT z))) (sndT y)

def init (y : ℕ) :=
  pack (pairT (fstT y) (fstT (sndT y))) 0 0 (write 0 0 (sndT (sndT y)))

theorem question_pr : Primrec question :=
  pairT_pr.comp (fstT_pr.comp fstT_pr)
    (read_pr.comp (sndT_pr.comp (sndT_pr.comp sndT_pr))
      (fstT_pr.comp (Primrec.nat_div.comp (read_pr.comp (fstT_pr.comp (sndT_pr.comp fstT_pr))
        (fstT_pr.comp (sndT_pr.comp sndT_pr))) (.const 2))))

theorem init_pr : Primrec init :=
  pairT_pr.comp (pairT_pr.comp fstT_pr (fstT_pr.comp sndT_pr))
    (pairT_pr.comp (.const 0) (pairT_pr.comp (.const 0)
      (write_pr (.const 0) (.const 0) (sndT_pr.comp sndT_pr))))

theorem more_pr {k t i w : α → ℕ} (hk : Primrec k) (ht : Primrec t)
    (hi : Primrec i) (hw : Primrec w) : Primrec fun a => more (k a) (t a) (i a) (w a) :=
  pairT_pr.comp (.const 1) (pairT_pr.comp hk (pairT_pr.comp ht (pairT_pr.comp hi hw)))

theorem update_pr : Primrec update := by
  have k := fstT_pr.comp fstT_pr
  have t := fstT_pr.comp (sndT_pr.comp fstT_pr)
  have i := fstT_pr.comp (sndT_pr.comp (sndT_pr.comp fstT_pr))
  have w := sndT_pr.comp (sndT_pr.comp (sndT_pr.comp fstT_pr))
  have p := fstT_pr.comp (sndT_pr.comp k)
  have n := read_pr.comp p i
  have a := Primrec.nat_div.comp n (.const 2)
  have j := Primrec.nat_div.comp a (.const 2)
  have s := fstT_pr.comp j
  have l := Primrec.nat_div.comp (Primrec.nat_sub.comp a (.const 2)) (.const 2)
  have r := fstT_pr.comp l
  have v := read_pr.comp w r
  exact Primrec.ite (Primrec.eq.comp t (.const 1))
    (pairT_pr.comp (.const 0) (read_pr.comp w (.const 0)))
    (Primrec.ite (Primrec.eq.comp t (.const 2)) (more_pr k (.const 2) i w)
      (Primrec.ite (Primrec.nat_lt.comp i (length_pr.comp p))
        (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp n (.const 2)) (.const 0))
          (Primrec.ite (Primrec.eq.comp a (.const 0)) (more_pr k (.const 1) i w)
            (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp a (.const 2)) (.const 1))
              (more_pr k (.const 0) (sndT_pr.comp j)
                (write_pr w s (Primrec.nat_add.comp (read_pr.comp w s) (.const 1))))
              (Primrec.ite (Primrec.eq.comp v (.const 0))
                (more_pr k (.const 0) (sndT_pr.comp (sndT_pr.comp l)) w)
                (more_pr k (.const 0) (fstT_pr.comp (sndT_pr.comp l))
                  (write_pr w r (Primrec.nat_sub.comp v (.const 1)))))))
          (more_pr k (.const 0) (Primrec.ite (Primrec.eq.comp sndT_pr (.const 1))
            (fstT_pr.comp (sndT_pr.comp a)) (sndT_pr.comp (sndT_pr.comp a))) w))
        (more_pr k (.const 2) i w)))

def body (q : Family) : Family := fun X z =>
  (q X (question z)).bind fun b => Part.some (update (pairT z b))

theorem body_gen {q : Family} (hq : Generated q) : Generated (body q) := by
  have h := Generated.bind (Generated.pair (Generated.pr id Primrec.id)
    (Generated.bind (Generated.pr question question_pr) hq)) (Generated.pr update update_pr)
  convert h using 1
  funext X z
  simp [body]

def tag : Register.Tag → ℕ
  | .running => 0
  | .halted => 1
  | .looping => 2

def Valid (w : ℕ) (c : Register.Config) := ∀ j, read w j = c.regs j
def Rep (d e z : ℕ) (c : Register.Config) :=
  ∃ w, Valid w c ∧ z = pack (pairT d e) (tag c.tag) c.pc w

def Next (d e y : ℕ) (c : Register.Config) :=
  ∃ w, Valid w c ∧ y = more (pairT d e) (tag c.tag) c.pc w

theorem initial_rep (d e x : ℕ) :
    Rep d e (init (pairT d (pairT e x))) (initial x).cfg := by
  refine ⟨write 0 0 x, ?_, by simp [init, initial, Register.initial, Register.start, tag]⟩
  intro i
  rw [read_write]
  change (if i = 0 then x else read (code []) i) = (Finsupp.single 0 x) i
  simp [read_code, List.getD_eq_getElem?_getD, Finsupp.single_apply, eq_comm]

theorem fetch (e i : ℕ) :
    (decodeProgram e)[i]? =
      if i < length (fstT e) then some (decodeInstr (read (fstT e) i)) else none := by
  unfold decodeProgram
  obtain ⟨l,h⟩ := code_surjective (fstT e)
  rw [← h, decode_code, length_code, read_code, List.getElem?_map, List.getD_eq_getElem?_getD]
  split
  · simp [*]
  · simp [*]

set_option maxHeartbeats 1000000 in
theorem advance_ok (d e w : ℕ) (Y : Set ℕ) (c : State)
    (hw : Valid w c.cfg) (ht : c.cfg.tag ≠ .halted) :
    Next d e (advance (pairT d e) (tag c.cfg.tag) c.cfg.pc w
      (characteristic Y (read w (fstT (read (fstT e) c.cfg.pc / 2)))))
      (step (decodeProgram e) (full Y) c).cfg := by
  rcases c with ⟨⟨i,s,t⟩,l⟩
  change ∀ j, read w j = s j at hw
  change t ≠ .halted at ht
  cases t with
  | halted => contradiction
  | looping => exact ⟨w, hw, by simp [step, advance, tag]⟩
  | running =>
    simp only [step, Register.step, eraseQueries, List.getElem?_map, fetch, advance,
      right, tag, Nat.zero_ne_one, OfNat.zero_ne_ofNat, ite_false, decodeInstr,
      Register.decodeInstr, full, characteristic, hw]
    by_cases h : i < length (fstT e)
    · simp only [ite_eq_left h, Option.map_some]
      by_cases hn : read (fstT e) i % 2 = 0
      · simp only [ite_eq_left hn]
        by_cases ha : read (fstT e) i / 2 = 0
        · simp only [ite_eq_left ha]
          exact ⟨w,hw,rfl⟩
        simp only [ite_eq_right ha]
        by_cases hj : read (fstT e) i / 2 % 2 = 1
        · simp only [ite_eq_left hj]
          refine ⟨write w _ _, ?_, rfl⟩
          intro j
          simp [Register.start, Finsupp.update_apply, read_write, hw]
        simp only [ite_eq_right hj]
        by_cases hz : s (fstT ((read (fstT e) i / 2 - 2) / 2)) = 0
        · simp only [ite_eq_left hz]
          exact ⟨w,hw,rfl⟩
        simp only [ite_eq_right hz]
        refine ⟨write w _ _, ?_, rfl⟩
        intro j
        simp [Register.start, Finsupp.update_apply, read_write, hw]
      · simp only [ite_eq_right hn]
        refine ⟨w,hw,?_⟩
        simp [Register.start, tag]
    · simp only [ite_eq_right h]
      exact ⟨w,hw,rfl⟩

def action (q : Family) (X : Set ℕ) (z : ℕ) : Part (ℕ ⊕ ℕ) :=
  (body q X z).map fun y => if fstT y = 0 then Sum.inl (sndT y) else Sum.inr (sndT y)

variable {q : Family} {X Y : Set ℕ} {d e x z : ℕ}
variable (hq : ∀ n, q X (pairT d n) = Part.some (characteristic Y n))
include hq

theorem action_ok {c : State} (hz : Rep d e z c.cfg) :
    if c.cfg.tag = .halted then action q X z = Part.some (.inl (c.cfg.regs 0))
    else ∃ z', Rep d e z' (step (decodeProgram e) (full Y) c).cfg ∧
      action q X z = Part.some (.inr z') := by
  obtain ⟨w,hw,rfl⟩ := hz
  simp only [action, body, question, pack, left, right, hq, Part.bind_some,
    update, Part.map_some]
  split
  next ht => simp [ht, tag, advance, hw 0]
  next ht =>
    obtain ⟨v,hv,he⟩ := advance_ok d e w Y c hw ht
    refine ⟨_, ⟨v,hv,rfl⟩, ?_⟩
    simp [he, more, pack]

theorem trace (e x n : ℕ) (hn : ∀ j < n, ¬ haltsAt e (full Y) x j) :
    ∃ z, Rep d e z (stage e (full Y) x n).cfg ∧
      loopF (body q) X (init (pairT d (pairT e x))) = loopF (body q) X z := by
  induction n with
  | zero => exact ⟨_,initial_rep d e x,rfl⟩
  | succ n ih =>
    obtain ⟨z,hz,he⟩ := ih fun j hj => hn j (Nat.lt_succ_of_lt hj)
    have a := action_ok hq (c := stage e (full Y) x n) hz
    unfold haltsAt at hn
    rw [ite_eq_right (hn n (Nat.lt_succ_self _))] at a
    obtain ⟨z',hz',ha⟩ := a
    exact ⟨z',hz',he.trans (PFun.fix_fwd_eq (f := action q X) (Part.eq_some_iff.mp ha))⟩

theorem sound {y : ℕ} (h : y ∈ PFun.fix (action q X) z) (e x : ℕ) :
    ∀ n, Rep d e z (stage e (full Y) x n).cfg → ∃ s, haltsAt e (full Y) x s := by
  refine PFun.fixInduction (C := fun a => ∀ n, Rep d e a (stage e (full Y) x n).cfg →
    ∃ s, haltsAt e (full Y) x s) h ?_
  · intro a _ ih n hz
    by_cases ht : haltsAt e (full Y) x n
    · exact ⟨n,ht⟩
    have ha := action_ok hq (c := stage e (full Y) x n) hz
    unfold haltsAt at ht
    rw [ite_eq_right ht] at ha
    obtain ⟨z',hz',he⟩ := ha
    exact ih z' (Part.eq_some_iff.mp he) (n+1) hz'

theorem correct (e x : ℕ) :
    loopF (body q) X (init (pairT d (pairT e x))) = phi e Y x := by
  classical
  by_cases h : ∃ s, haltsAt e (full Y) x s
  · obtain ⟨z,hz,he⟩ := trace hq e x (Nat.find h) (fun _ hj => Nat.find_min h hj)
    have ha := action_ok hq (c := stage e (full Y) x (Nat.find h)) hz
    have ht : (stage e (full Y) x (Nat.find h)).cfg.tag = .halted := Nat.find_spec h
    rw [ite_eq_left ht] at ha
    rw [he]
    exact (Part.eq_some_iff.mpr (PFun.fix_stop (f := action q X) (Part.eq_some_iff.mp ha))).trans
      (Part.eq_some_iff.mpr (Part.get_mem (show (phi e Y x).Dom from h))).symm
  · apply Part.ext
    intro y
    exact ⟨fun hy => (h (sound hq (z := init (pairT d (pairT e x))) hy e x 0
      (initial_rep d e x))).elim, fun hy => (h (Part.dom_iff_mem.mpr ⟨y,hy⟩ :
        (phi e Y x).Dom)).elim⟩
end Machine

open Machine

theorem simulateWith (q : Family) (hq : Generated q) :
    ∃ sim : Family, Generated sim ∧
      ∀ X d Y, (∀ n, q X (pairT d n) = Part.some (characteristic Y n)) →
        ∀ e x, sim X (pairT d (pairT e x)) = phi e Y x := by
  refine ⟨_, Generated.bind (Generated.pr init init_pr) (Generated.loop (body_gen hq)), ?_⟩
  intro X d Y h e x
  rw [Part.bind_some]
  exact correct h e x

theorem generatedInterpreter :
    Generated (fun X z => phi (fstT z) X (sndT z)) := by
  obtain ⟨sim,hs,he⟩ := simulateWith _ (Generated.bind
    (Generated.pr sndT Pair.sndT_pr) Generated.ask)
  have hg := Generated.bind (Generated.pr _ (Pair.pairT_pr.comp (.const 0) Primrec.id)) hs
  convert hg using 1
  funext X z
  have h := he X 0 X (fun n => by simp) (fstT z) (sndT z)
  rw [(Pair.reconstruction z).1] at h
  rw [Part.bind_some]
  exact h.symm

theorem simulateProgram :
    ∃ sim : Family, Generated sim ∧ ∀ X d Y, computes d X (characteristic Y) →
      ∀ e x, sim X (pairT d (pairT e x)) = phi e Y x := by
  obtain ⟨sim,hs,he⟩ := simulateWith _ generatedInterpreter
  refine ⟨sim,hs,fun X d Y h => he X d Y ?_⟩
  intro n
  simp only [left, right]
  exact Part.eq_some_iff.mpr (h n)

end
end PC2D1.FND05.OracleBlocks
