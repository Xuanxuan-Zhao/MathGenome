import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C01_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterToExpr
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.PartBridge
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.CompileBlocks
import Batteries.Tactic.OpenPrivate

namespace PC2D1.FND05.C01_02
open FND04 PartialTree
open PRScheme (arity pack unpack unpack_pack)
open private smaller seen seenPR check checkNode checkPR from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.PR
noncomputable section

private def valid (k : ℕ) := ∃ s : PartialTree (arity k), s.code = k
open scoped Classical in
private def flags (k : ℕ) := (List.range k).map fun i => decide (valid i)

private theorem child {k i n : ℕ} (h : i < k) :
    seen (flags k) n i ↔ ∃ s : PartialTree n, s.code = i := by
  classical
  simp only [seen, flags, List.getD, List.getElem?_map, List.getElem?_range h,
    Option.map_some, Option.getD_some, decide_eq_true_eq]
  constructor
  · rintro ⟨v,rfl⟩
    exact v
  · rintro ⟨s,rfl⟩
    unfold valid
    rw [arity_code]
    exact ⟨⟨s,rfl⟩,rfl⟩

-- Extend the shared primitive syntax checker by one strict search clause.
private def extra (l : List Bool) (d : PRScheme.Node) :=
  d.2.1 = 5 ∧ d.2.2.2 = [] ∧ seen l (d.1+1) d.2.2.1

private def test (l : List Bool) :=
  check l ∨ (pack (unpack l.length) = l.length ∧ extra l (unpack l.length))

private theorem test_pr : PrimrecPred test := by
  have b : Primrec (@List.length Bool) := Primrec.list_length
  have d := PRScheme.syntaxPR.2.1.comp b
  have u := Primrec.snd.comp d
  have v := Primrec.snd.comp u
  exact checkPR.or ((Primrec.eq.comp (PRScheme.syntaxPR.1.comp d) b).and
    ((Primrec.eq.comp (Primrec.fst.comp u) (.const 5)).and
    ((Primrec.eq.comp (Primrec.snd.comp v) (.const [])).and
    (seenPR .id (Primrec.succ.comp (Primrec.fst.comp d)) (Primrec.fst.comp v)))))


private theorem validNode (d : PRScheme.Node)
    (h : checkNode (flags (pack d)) d ∨ extra (flags (pack d)) d) :
    valid (pack d) := by
  obtain ⟨n,t,a,l⟩ := d
  obtain ⟨ha,hl⟩ := smaller n t a l
  unfold valid arity
  rw [unpack_pack]
  change ∃ s : PartialTree n, s.code = _
  simp only [checkNode, extra] at h
  rcases h with (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,hi,rfl⟩ |
    ⟨rfl,hf,hargs⟩ | ⟨rfl,hn,he,hb,hs⟩) | ⟨rfl,rfl,hm⟩
  · exact ⟨.zero,rfl⟩
  · exact ⟨.succ,rfl⟩
  · exact ⟨.proj ⟨a,hi⟩,rfl⟩
  · obtain ⟨f,rfl⟩ := (child ha).mp hf
    have args (i : Fin l.length) : ∃ g : PartialTree n, g.code = l.get i :=
      (child (hl _ (List.get_mem _ i))).mp (hargs _ (List.get_mem _ i))
    choose gs hg using args
    exact ⟨.comp f gs, by rw [code, funext hg, List.ofFn_get]⟩
  · cases n with
    | zero => omega
    | succ n =>
      have mem : l.getD 0 0 ∈ l := he.symm ▸ List.mem_singleton_self _
      obtain ⟨b,eb⟩ := (child ha).mp hb
      obtain ⟨s,es⟩ := (child (hl _ mem)).mp hs
      exact ⟨.prec b s, by rw [code, eb, es, ← he]; rfl⟩
  · obtain ⟨g,eg⟩ := (child ha).mp hm
    exact ⟨.mu g, by rw [code,eg]⟩

private theorem test_iff (k : ℕ) : test (flags k) ↔ valid k := by
  have len : (flags k).length = k := by simp [flags]
  rw [test,check,len,← and_or_left]
  constructor
  · rintro ⟨e,h⟩
    exact e ▸ validNode (unpack k) (by rw [e]; exact h)
  · rintro ⟨s,e⟩
    rw [← e]
    generalize arity k = n at s
    cases s with
    | zero | succ | proj => simp [code,checkNode]
    | @mu n g =>
      rw [code,unpack_pack]
      exact ⟨rfl,.inr ⟨rfl,rfl,(child (smaller n 5 g.code []).1).mpr ⟨g,rfl⟩⟩⟩
    | @prec n b s =>
      rw [code,unpack_pack]
      obtain ⟨ha,hl⟩ := smaller (n+1) 4 b.code [s.code]
      refine ⟨rfl,.inl (.inr (.inr (.inr (.inr ⟨rfl,Nat.zero_lt_succ _,rfl,?_,?_⟩))))⟩
      · exact (child ha).mpr ⟨b,rfl⟩
      · exact (child (hl _ (List.mem_singleton_self _))).mpr ⟨s,rfl⟩
    | @comp n m f gs =>
      rw [code,unpack_pack]
      obtain ⟨ha,hl⟩ := smaller n 3 f.code (List.ofFn fun i => (gs i).code)
      refine ⟨rfl,.inl (.inr (.inr (.inr (.inl ⟨rfl,?_,?_⟩))))⟩
      · dsimp only
        rw [child ha,List.length_ofFn]
        exact ⟨f,rfl⟩
      · intro a h
        rw [child (hl a h)]
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
        exact ⟨gs i,rfl⟩

private theorem valid_pr : PrimrecPred valid := by
  classical
  have aux : Primrec₂ (fun (_ : ℕ) k => decide (valid k)) := by
    refine Primrec.nat_strong_rec _ (g := fun _ l => some (decide (test l)))
      (Primrec.option_some.comp (test_pr.decide.comp .snd)) ?_
    intro _ k
    exact congrArg some (Bool.eq_iff_iff.mpr (by
      rw [decide_eq_true_eq,decide_eq_true_eq]; exact test_iff k))
  exact (Primrec.eq.comp (aux.comp (.const 0) .id) (.const true)).of_eq
    fun _ => by simp

open Register Register.Macros Blocks
open private roundtrip from MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.RegisterToExpr

private theorem closeBlock {p : Program} {x : ℕ} {a : Part ℕ} {f : ℕ → Registers}
    (r : Real p (Finsupp.single 0 x) a f) (out : ∀ v, f v 0 = v) :
    Register.eval (seq p [.halt]) x = a := by
  classical
  let q := seq p [.halt]
  rcases r with ⟨v,hv,⟨n,tr⟩⟩ | ⟨hn,hi⟩
  · have er : run q (initial x) n = start p.length (f v) := by
      have z : shift 0 = id := by funext i; cases i <;> simp [shift]
      have h := embedding tr [] [.halt]
      simp [relocate,z] at h
      exact sound h
    have stop : run q (initial x) (n+1) = ⟨p.length,f v,.halted⟩ := by
      rw [run,er]
      simp [q,seq,step,start,relocate,shift]
    have he : ∃ t, haltsAt q (initial x) t := ⟨n+1, by unfold haltsAt; rw [stop]⟩
    have hm := Nat.find_spec he
    unfold haltsAt at hm
    have last := BoundedRun.permanent q (initial x) _ _ (Nat.find_min' he
      (show haltsAt q (initial x) (n+1) by unfold haltsAt; rw [stop]))
      (fun h => Tag.noConfusion (hm.symm.trans h))
    rw [stop] at last
    rw [Part.eq_some_iff.mpr hv]
    apply Part.eq_some_iff.mpr
    refine ⟨he,?_⟩
    change (run q (initial x) (Nat.find he)).regs 0 = v
    rw [← last]
    exact out v
  · rw [Part.eq_none_iff'.mpr hn,Part.eq_none_iff']
    rintro ⟨n,h⟩
    obtain ⟨j,t,tr⟩ := leftInf [.halt] hi n
    unfold haltsAt initial at h
    rw [sound tr] at h
    cases h

private def body (s : PartialTree 2) :=
  seq (Blocks.compile s Fin.val 2 (fun j => j+3)) (seq (clear 0) (move 2 0))

private def index (s : PartialTree 2) (c : ℕ) :=
  encodeProgram (seq (seq (load 1 c) (body s)) [.halt]) 0

private theorem index_pr (s : PartialTree 2) : Primrec (index s) := by
  have l : Primrec (fun c => raw (load 1 c)) := load_pr.comp (.const 1) .id
  apply (Pair.pairT_pr.comp (seqCode_pr.comp
    (seqCode_pr.comp l (.const (raw (body s)))) (.const (raw [.halt]))) (.const 0)).of_eq
  intro c
  simp only [seq_raw]
  rfl

private theorem index_eval (s : PartialTree 2) (c x : ℕ) :
    phi (index s c) x = s.eval (fun i => ((Finsupp.single 0 x : Registers).update 1 c) i.val) := by
  let t : Registers := Finsupp.single 0 x
  let u := t.update 1 c
  have fit : Fits (Fin.val : Fin 2 → ℕ) 2 (fun j => j+3) (width s.code) := by
    dsimp only [Fits]
    refine ⟨fun i => by omega, fun j _ => ⟨by omega,fun i => by omega⟩,
      fun i _ j _ _ => by omega⟩
  have z (j : ℕ) : u (j+3) = 0 := by
    simp [u,t,Finsupp.update_apply,show j+3 ≠ 1 by omega]
  have block := Blocks.good s _ _ _ u fit (fun j _ => z j)
  have tail := block.after (u' := u.update 0) (fun v _ =>
    replaceOut (by decide : (2 : ℕ) ≠ 0) (by simp [u,t,Finsupp.update_apply]))
  have init : Executes (load 1 c) t u := by
    simpa [u,t] using loading t 1 c
  rw [phi,index,roundtrip]
  exact closeBlock (before init tail) (by simp)

theorem forward : Spec.forward := by
  classical
  obtain ⟨encode,hc,he⟩ := PartBridge.forwardBridge
  have proj (i : Fin 2) : Computable (fun x : Fin 2 → ℕ => x i) :=
    (Primrec.fin_app.comp .id (.const i)).to_comp
  obtain ⟨s,hs⟩ := (PartBridge.partialBridge _).mpr
    (Nat.Partrec.Code.eval_part.comp (hc.comp (proj 1)) (proj 0))
  let emit := fun c => if valid c then index s c else 0
  have eff : Primrec emit := Primrec.ite valid_pr (index_pr s) (.const 0)
  have eq {k} (g : PartialTree k) (u : ℕ) : phi (emit g.code) u = g.packedEval u := by
    have h : valid g.code := by
      unfold valid
      rw [arity_code]
      exact ⟨g,rfl⟩
    unfold emit
    rw [ite_eq_left h,index_eval,hs]
    simp [Finsupp.update_apply,he]
  refine ⟨emit,eff.to_comp,@eq,?_,?_⟩
  · intro k g x
    exact (eq g _).trans (packed_eval g x)
  · intro c h
    exact ite_eq_right (fun (v : valid c) => h ⟨arity c,v⟩)

theorem reverse : Spec.reverse := RegisterToExpr.effective

theorem equivalence : Spec.equivalence := by
  intro k f
  constructor
  · rintro ⟨e,h⟩
    obtain ⟨tr,_,ht,_⟩ := reverse
    exact ⟨tr k e,funext fun x => (ht k e x).trans (h x)⟩
  · rintro ⟨s,rfl⟩
    obtain ⟨tr,_,_,ht,_⟩ := forward
    exact ⟨tr s.code,ht s⟩

theorem partialEquiv : Spec.partialEquiv :=
  fun f => (equivalence f).trans (PartBridge.partialBridge f)

theorem total : Spec.total := by
  intro k f
  exact partialEquiv (fun x => Part.some (f x))

theorem enumerable : Spec.enumerable := by
  intro k p
  constructor
  · rintro ⟨e,h⟩
    have hp := (partialEquiv (fun x : Fin k → ℕ => phiTuple e (List.ofFn x))).mp
      ⟨e,fun _ => rfl⟩
    exact hp.dom_re.of_eq h
  · intro h
    have hp : Partrec (fun x => Part.assert (p x) fun _ => Part.some ()) := h
    obtain ⟨e,he⟩ := (partialEquiv _).mpr (hp.map (Computable.const (0 : ℕ)).to₂)
    exact ⟨e,fun x => by rw [he]; simp [Part.dom_iff_mem]⟩

end
end PC2D1.FND05.C01_02
