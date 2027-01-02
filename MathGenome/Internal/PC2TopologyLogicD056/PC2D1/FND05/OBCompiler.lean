import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.OBCompiler
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.OBCore

namespace PC2D1.FND05.OracleBlocks
open Oracle FND04 FND04.PairData
open Register (Registers start)
open Register.Macros (Executes composition clear clearing)
noncomputable section

variable {f g : Family} {r d : ℕ} {P : Program} {X : Set ℕ} {s : Registers}

@[simp] private theorem embed_len (p : Register.Program) : (embed p).length = p.length := by
  simp [embed]

private theorem writeTwo (F : ℕ → ℕ → ℕ) (h : Primrec₂ F) (a b o z : ℕ)
    (ha : a < z) (hb : b < z) (ho : o < z) :
    ∃ p, ∀ s : Registers, (∀ j ≥ z, s j = 0) →
      Executes p s (s.update o (F (s a) (s b))) := by
  obtain ⟨p,hp⟩ := prMacro (fun x : Fin 2 → ℕ => F (x 0) (x 1))
    (h.comp (Primrec.fin_app.comp .id (.const 0)) (Primrec.fin_app.comp .id (.const 1)))
    (fun i => if i = 0 then a else b) z (by intro i; split <;> assumption)
  refine ⟨Register.Macros.seq p (Register.Macros.seq (clear o) (Register.Macros.move z o)),
    fun s hs => composition (hp s fun j hj => hs j hj.le) ?_⟩
  exact Blocks.replaceOut ho.ne' (hs z le_rfl)

private theorem prBlock (F : ℕ → ℕ) (h : Primrec F) :
    Block fun _ x => Part.some (F x) := by
  intro r
  obtain ⟨p,hp⟩ := writeTwo (fun x _ => F x) (h.comp Primrec.fst).to₂ r r r (r+1)
    (by omega) (by omega) (by omega)
  refine ⟨embed p, fun P d hd X s hs => ?_⟩
  simp only [embed_len, Part.mem_some_iff]
  exact ⟨fun y e => e.symm ▸ liftExec (hp s hs) hd X, fun hn => (hn trivial).elim⟩

private theorem askBlock : Block fun X x => Part.some (characteristic X x) := by
  intro r
  let b : Program := [.query r 1 2, .ordinary (.inc (r+1) 2)]
  let q := Register.Macros.seq (clear r) (Register.Macros.move (r+1) r)
  refine ⟨seq b (embed q), fun P d hd X s hs => ?_⟩
  obtain ⟨hb,hq⟩ := hd.seq
  have hz := hs (r+1) (by omega)
  have w : Walk P X d s (d+b.length) (s.update (r+1) (characteristic X (s r))) := by
    have e := queryStep (i := d) (r := r) (a := d+1) (b := d+2)
      (hb 0 (.query r 1 2) rfl) X s
    unfold characteristic
    cases h : bit X (s r) <;> rw [h] at e
    · rw [show Bool.toNat false = 0 from rfl, Blocks.reset hz]
      exact e.walk
    · refine .next e (One.walk ?_)
      apply ordinaryStep (op := .inc (r+1) (d+2)) (hb 1 (.ordinary (.inc (r+1) 2)) rfl)
      simp [Register.step,start,hz,b]
  simp only [seq_length,embed_len,← Nat.add_assoc,Part.mem_some_iff]
  refine ⟨?_,fun hn => (hn trivial).elim⟩
  rintro y rfl
  exact w.trans (liftExec (p := q) (Blocks.replaceOut (by omega) hz) hq X)

private theorem bindBlock (hf : Block f) (hg : Block g) :
    Block fun X x => (f X x).bind (g X) := by
  intro r
  obtain ⟨p,hp⟩ := hf r
  obtain ⟨q,hq⟩ := hg r
  refine ⟨seq p q, fun P d hd X s hs => ?_⟩
  have a := hp P d hd.seq.1 X s hs
  have b (v : ℕ) := hq P _ hd.seq.2 X (s.update r v) (by
    intro j hj
    simp [Finsupp.update_apply,hj.ne',hs j hj])
  simp only [Finsupp.coe_update, Function.update_self, Finsupp.update_idem] at b
  rw [seq_length, ← Nat.add_assoc]
  constructor
  · intro y hy
    obtain ⟨v,hv,hw⟩ := Part.mem_bind_iff.mp hy
    exact (a.1 v hv).trans ((b v).1 y hw)
  · intro hn
    by_cases e : (f X (s r)).Dom
    · exact (a.1 _ (Part.get_mem e)).never ((b _).2 fun h => hn (Part.bind_dom.mpr ⟨e,h⟩))
    exact a.2 e

private theorem saved (hf : Block f) (r a : ℕ) (ha : r < a) :
    ∃ p, ∀ P d, Placed P d p → ∀ X (s : Registers), (∀ j > a, s j = 0) →
      (∀ y ∈ f X (s r), Walk P X d s (d+p.length) (s.update a y)) ∧
      (¬ (f X (s r)).Dom → Never P X d s) := by
  obtain ⟨p,hp⟩ := hf a
  let c := Register.Macros.copy r a (a+1)
  refine ⟨seq (embed c) p, fun P d hd X s hs => ?_⟩
  have w := liftExec (p := c) (Blocks.cleanCopy ha.ne (by omega) (by omega)
    (hs _ (by omega))) hd.seq.1 X
  have b := hp P _ hd.seq.2 X (s.update a (s r)) (by
    intro j hj
    simp [Finsupp.update_apply,hj.ne',hs j hj])
  simp only [Finsupp.coe_update, Function.update_self, Finsupp.update_idem,embed_len] at b
  rw [seq_length,embed_len,← Nat.add_assoc]
  exact ⟨fun y hy => w.trans (b.1 y hy), fun hn => w.never (b.2 hn)⟩

private theorem pack (r : ℕ) :
    ∃ p, ∀ (s : Registers), (∀ j > r, s j = 0) → ∀ y z,
      Executes p ((s.update (r+1) y).update (r+2) z) (s.update r (pairT y z)) := by
  obtain ⟨p,hp⟩ := writeTwo pairT Pair.pairT_pr (r+1) (r+2) r (r+3)
    (by omega) (by omega) (by omega)
  refine ⟨Register.Macros.seq p (Register.Macros.seq (clear (r+1)) (clear (r+2))),
    fun s hs y z => ?_⟩
  let t := (s.update (r+1) y).update (r+2) z
  have h := hp t (by
    intro j hj
    simp [t,Finsupp.update_apply,show j ≠ r+2 by omega,show j ≠ r+1 by omega,hs j (by omega)])
  have e := composition h (composition (clearing _ (r+1)) (clearing _ (r+2)))
  convert e using 1
  ext i
  by_cases a : i = r+2
  · subst i; simp [hs _ (show r+2 > r by omega),Finsupp.update_apply]
  by_cases b : i = r+1
  · subst i; simp [hs _ (show r+1 > r by omega),Finsupp.update_apply]
  simp [t,Finsupp.update_apply,a,b]

private theorem pairBlock (hf : Block f) (hg : Block g) :
    Block fun X x => (f X x).bind fun y => (g X x).map (pairT y) := by
  intro r
  obtain ⟨p,hp⟩ := saved hf r (r+1) (by omega)
  obtain ⟨q,hq⟩ := saved hg r (r+2) (by omega)
  obtain ⟨k,hk⟩ := pack r
  refine ⟨seq (seq p q) (embed k), fun P d hd X s hs => ?_⟩
  obtain ⟨hpq,he⟩ := hd.seq
  have a := hp P _ hpq.seq.1 X s (fun j hj => hs j (by omega))
  have b (y : ℕ) := hq P _ hpq.seq.2 X (s.update (r+1) y) (by
    intro j hj
    simp [Finsupp.update_apply,show j ≠ r+1 by omega,hs j (by omega)])
  simp only [Finsupp.update_apply, show r ≠ r+1 by omega, if_false] at b
  rw [seq_length,embed_len,← Nat.add_assoc]
  constructor
  · intro v hv
    obtain ⟨y,hy,hy'⟩ := Part.mem_bind_iff.mp hv
    obtain ⟨z,hz,rfl⟩ := (Part.mem_map_iff _).mp hy'
    refine Walk.trans ?_ (liftExec (hk s hs y z) he X)
    rw [seq_length,← Nat.add_assoc]
    exact (a.1 y hy).trans ((b y).1 z hz)
  · intro hn
    by_cases e : (f X (s r)).Dom
    · exact (a.1 _ (Part.get_mem e)).never ((b _).2 fun h => hn (Part.bind_dom.mpr ⟨e,h⟩))
    exact a.2 e

private theorem feedback {F : ℕ → Part (ℕ ⊕ ℕ)} {S : ℕ → Registers} {endPC : ℕ}
    (stop : ∀ x y, Sum.inl y ∈ F x → Walk P X d (S x) endPC (S y))
    (again : ∀ x y, Sum.inr y ∈ F x →
      ∃ i t, Walk P X d (S x) i t ∧ One P X i t d (S y))
    (stuck : ∀ x, ¬ (F x).Dom → Never P X d (S x)) (x : ℕ) :
    (∀ y ∈ PFun.fix F x, Walk P X d (S x) endPC (S y)) ∧
    (¬ (PFun.fix F x).Dom → Never P X d (S x)) := by
  constructor
  · intro y hy
    refine PFun.fixInduction' (C := fun z => Walk P X d (S z) endPC (S y)) hy
      (fun z => stop z y) ?_
    intro a b _ h ih
    obtain ⟨i,t,w,e⟩ := again a b h
    exact w.trans (.next e ih)
  · intro hn l n
    induction n using Nat.strong_induction_on generalizing x l with
    | h n ih =>
      intro halt
      by_cases h : (F x).Dom
      · have m := Part.get_mem h
        cases eq : (F x).get h with
        | inl y =>
          rw [eq] at m
          exact hn (Part.dom_iff_mem.mpr ⟨y,PFun.fix_stop m⟩)
        | inr y =>
          rw [eq] at m
          obtain ⟨i,t,w,e⟩ := again x y m
          obtain ⟨k,hk,l',a⟩ := w.halts halt
          obtain ⟨j,hj,l'',b⟩ := e.halts a
          rw [PFun.fix_fwd_eq m] at hn
          exact ih j (hj.trans_le hk) y hn l'' b
      exact stuck x h l n halt

private def flag (z : ℕ) := min (fstT z) 1

private theorem unpack (r : ℕ) :
    ∃ p, ∀ (s : Registers), (∀ j > r, s j = 0) → ∀ z,
      Executes p (s.update r z) ((s.update r (sndT z)).update (r+1) (flag z)) := by
  obtain ⟨p,hp⟩ := prMacro (fun x : Fin 1 → ℕ => flag (x 0))
    (Primrec.nat_min.comp (Pair.fstT_pr.comp (Primrec.fin_app.comp .id (.const 0))) (.const 1))
    (fun _ => r) (r+1) (fun _ => by omega)
  obtain ⟨q,hq⟩ := writeTwo (fun x _ => sndT x) (Pair.sndT_pr.comp Primrec.fst).to₂
    r r r (r+2) (by omega) (by omega) (by omega)
  refine ⟨Register.Macros.seq p q, fun s hs z => ?_⟩
  have a := hp (s.update r z) (by
    intro j hj
    simp [Finsupp.update_apply,show j ≠ r by omega,hs j (by omega)])
  simp only [Finsupp.coe_update, Function.update_self] at a
  have b := hq ((s.update r z).update (r+1) (flag z)) (by
    intro j hj
    simp [Finsupp.update_apply,show j ≠ r by omega,show j ≠ r+1 by omega,hs j (by omega)])
  simp only [Finsupp.update_apply,show r ≠ r+1 by omega,if_false,if_true] at b
  rw [Finsupp.update_comm _ (show r+1 ≠ r by omega), Finsupp.update_idem] at b
  exact composition a b

private theorem loopBlock (hf : Block f) : Block (loopF f) := by
  intro r
  obtain ⟨p,hp⟩ := hf r
  obtain ⟨q,hq⟩ := unpack r
  let body := seq p (embed q)
  let test : Instr := .ordinary (.dec (r+1) 0 (body.length+1))
  refine ⟨body ++ [test], fun P d hd X s hs => ?_⟩
  have hb : Placed P d body := by
    intro i a ha
    apply hd
    have lt : i < body.length := by
      by_contra! hn
      simp [List.getElem?_eq_none hn] at ha
    rwa [List.getElem?_append_left lt]
  have ht : P[d+body.length]? =
      some (.ordinary (.dec (r+1) d (d+(body.length+1)))) := by
    apply hd body.length test
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]
    rfl
  let S := s.update r
  let F := fun x => (f X x).map fun z =>
    if fstT z = 0 then Sum.inl (sndT z) else Sum.inr (sndT z)
  have a (x : ℕ) := hp P d hb.seq.1 X (s.update r x) (by
    intro j hj
    simp [Finsupp.update_apply,hj.ne',hs j hj])
  simp only [Finsupp.coe_update, Function.update_self, Finsupp.update_idem] at a
  have w (x z : ℕ) (h : z ∈ f X x) :
      Walk P X d (S x) (d+body.length) ((S (sndT z)).update (r+1) (flag z)) := by
    rw [show body.length = p.length + q.length by simp [body], ← Nat.add_assoc]
    exact ((a x).1 z h).trans (liftExec (hq s hs z) hb.seq.2 X)
  have hz (x : ℕ) : S x (r+1) = 0 := by
    simp [S,Finsupp.update_apply,hs _ (show r+1 > r by omega)]
  have stop (x y : ℕ) (h : Sum.inl y ∈ F x) :
      Walk P X d (S x) (d+(body.length+1)) (S y) := by
    obtain ⟨z,hz',e⟩ := (Part.mem_map_iff _).mp h
    split at e
    next he =>
      cases e
      have u := w x z hz'
      rw [show flag z = 0 by simp [flag,he], Blocks.reset (hz _)] at u
      refine u.trans (One.walk ?_)
      apply ordinaryStep ht
      simp [Register.step,start,hz]
    next => contradiction
  have again (x y : ℕ) (h : Sum.inr y ∈ F x) :
      ∃ i t, Walk P X d (S x) i t ∧ One P X i t d (S y) := by
    obtain ⟨z,hz',e⟩ := (Part.mem_map_iff _).mp h
    split at e
    next => contradiction
    next he =>
      cases e
      refine ⟨_,_,w x z hz',?_⟩
      apply ordinaryStep ht
      have e1 : flag z = 1 := by unfold flag; omega
      simp [Register.step,start,e1,Finsupp.update_idem,Blocks.reset (hz _)]
  have result := feedback stop again (fun x => (a x).2) (s r)
  simp only [S,Finsupp.update_self] at result
  rw [List.length_append,List.length_singleton]
  exact result

theorem Generated.block {f : Family} (h : Generated f) : Block f := by
  induction h with
  | pr F h => exact prBlock F h
  | ask => exact askBlock
  | bind _ _ a b => exact bindBlock a b
  | pair _ _ a b => exact pairBlock a b
  | loop _ a => exact loopBlock a

theorem Generated.uniform {f : Family} (h : Generated f) : Uniform f :=
  h.block.uniform

end
end PC2D1.FND05.OracleBlocks
