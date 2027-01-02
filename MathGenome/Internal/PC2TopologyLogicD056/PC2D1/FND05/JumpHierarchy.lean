import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.JumpHierarchy
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.KBOrder
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02

namespace PC2D1.FND05.JumpHierarchy
open Lightface KBOrder Oracle FND04.PairData FND04.Pair SequenceTrees
noncomputable section
open scoped Classical
namespace Impl
abbrev withBase := JumpHierarchy.withBase
abbrev earlier := JumpHierarchy.earlier
abbrev fullJoin := JumpHierarchy.fullJoin
abbrev Hierarchy := JumpHierarchy.Hierarchy
abbrev readSet := JumpHierarchy.readSet
end Impl

theorem unique : Expected.unique := by
  intro z c hc
  have wf : WellFounded c.rel := by
    apply wellFounded_iff_isEmpty_descending_chain.mpr
    exact ⟨fun f => (descent c).mp hc |>.2 ⟨f.val,f.property⟩⟩
  let step (a : ℕ) (g : ∀ b, c.rel b a → Set ℕ) : Set ℕ :=
    {i | a ∈ c.dom ∧ i ∈ jump (withBase z {q | ∃ h : c.rel (fstT q) a, sndT q ∈ g _ h})}
  let F : ℕ → Set ℕ := wf.fix step
  let H : Set ℕ := {q | sndT q ∈ F (fstT q)}
  have eq (a i) : pairT a i ∈ H ↔ i ∈ F a := by simp [H]
  have hh : Hierarchy z c H := by
    intro a i
    rw [eq, show F a = step a (fun b _ => F b) from wf.fix_eq step a]
    simp [step, earlier, H]
  refine ⟨H,hh,?_⟩
  intro G hg
  have col (a : ℕ) : ∀ i, pairT a i ∈ G ↔ pairT a i ∈ H := by
    induction a using wf.induction with
    | h a ih =>
      have e : earlier z c G a = earlier z c H a := by
        apply congrArg (withBase z)
        ext q
        exact and_congr_right fun h => by
          simpa only [(reconstruction q).1] using ih _ h (sndT q)
      intro i
      rw [hg,hh,e]
  ext q
  simpa only [(reconstruction q).1] using col (fstT q) (sndT q)

-- Arithmetic formulas with a primitive recursive change of number coordinates.
private def Form (z : Base) {α : Type} [Primcodable α] (P : α → Reals 1 → Prop) :=
  ∀ (m : ℕ) (f : ℕ → α), Primrec f →
    Arith (m := m) (r := 1) z (fun a x => P (f (tupleT (List.ofFn a))) x)

variable {z : Base} {α β : Type} [Primcodable α] [Primcodable β]
  {P Q : α → Reals 1 → Prop}

private theorem Form.pull (h : Form z P) {g : β → α} (hg : Primrec g) :
    Form z (fun b x => P (g b) x) :=
  fun m _f hf => h m _ (hg.comp hf)

private theorem Form.congr (h : Form z P) (e : ∀ a x, P a x ↔ Q a x) : Form z Q :=
  (show P = Q by funext a x; exact propext (e a x)) ▸ h

private theorem Form.neg (h : Form z P) : Form z (fun a x => ¬ P a x) :=
  fun m f hf => .neg (h m f hf)

private theorem Form.and (h : Form z P) (k : Form z Q) :
    Form z (fun a x => P a x ∧ Q a x) :=
  fun m f hf => .conj (h m f hf) (k m f hf)

private theorem Form.iff (h : Form z P) (k : Form z Q) :
    Form z (fun a x => P a x ↔ Q a x) :=
  ((h.and k.neg).neg.and (k.and h.neg).neg).congr (by intros; tauto)

private theorem Form.or (h : Form z P) (k : Form z Q) :
    Form z (fun a x => P a x ∨ Q a x) :=
  (h.neg.and k.neg).neg.congr (by intros; tauto)

private theorem Form.ex {R : ℕ × α → Reals 1 → Prop} (h : Form z R) :
    Form z (fun a x => ∃ i, R (i,a) x) := by
  intro m f hf
  cases m with
  | zero =>
    have w := Arith.ex (m := 0) (h 1 _ (Primrec.id.pair (.const (f 0))))
    simpa [List.ofFn_succ,tupleT] using w
  | succ m =>
    have w := Arith.ex (m := m+1) (h (m+2) _ (fstT_pr.pair (hf.comp sndT_pr)))
    simpa [List.ofFn_succ,tupleT] using w

private theorem Form.all {R : ℕ × α → Reals 1 → Prop} (h : Form z R) :
    Form z (fun a x => ∀ i, R (i,a) x) :=
  h.neg.ex.neg.congr (by simp)

private theorem Form.pr {p : α → Prop} (hp : PrimrecPred p) :
    Form z (fun a _ => p a) := by
  intro m f hf
  obtain ⟨e,he⟩ := OracleBlocks.basic.1 _ (show Primrec (fun n => if p (f n) then 1 else 0)
    from Primrec.ite (hp.comp hf) (.const 1) (.const 0))
  refine .atom ⟨e,fun a x => ?_⟩
  rw [he]
  by_cases h : p (f (tupleT (List.ofFn a))) <;> simp [characteristic,bit,h]

private theorem Form.query {A : Reals 1 → Set ℕ}
    (h : ∃ d, ∀ x, computes d (inputOracle z x) (characteristic (A x)))
    {g : α → ℕ} (hg : Primrec g) : Form z (fun a x => g a ∈ A x) := by
  intro m f hf
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := OracleBlocks.basic.1 _ (hg.comp hf)
  obtain ⟨k,_,hk⟩ := OraclePrograms.strictComposition
  refine .atom ⟨k e d,fun a x => ?_⟩
  rw [hk,he,Part.bind_some]
  simpa only [characteristic,bit,Set.mem_ofPred_eq] using hd x (g (f (tupleT (List.ofFn a))))

private theorem Form.fixed {B : Set ℕ} (h : turingLE B (oracle z))
    {g : α → ℕ} (hg : Primrec g) : Form z (fun a _ => g a ∈ B) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨e,he⟩ := OracleBlocks.basic.1 _ (Primrec.nat_mul.comp (.const 2) .id)
  obtain ⟨k,_,hk⟩ := OraclePrograms.strictComposition
  obtain ⟨u,hu⟩ := OracleBlocks.basic.2
  obtain ⟨s,_,hs⟩ := OraclePrograms.substitution
  refine Form.query (A := fun _ => B) ⟨s (k e u) d,fun x n => ?_⟩ hg
  rw [hs _ _ _ (oracle z) _]
  · exact hd n
  intro i
  rw [hk,he,Part.bind_some,hu]
  have eq : 2*i ∈ inputOracle z x ↔ i ∈ oracle z := by
    simp only [inputOracle,join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨j,hj,h⟩|⟨j,hj,h⟩)
      · rwa [show i = j by omega]
      · omega
    · exact fun h => .inl ⟨i,h,rfl⟩
  simp [characteristic,bit,eq]

private theorem Form.read {g : α → ℕ} (hg : Primrec g) :
    Form z (fun a x => g a ∈ readSet (x 0)) := by
  have h := Form.query (z := z) (A := inputOracle z)
    (by obtain ⟨u,hu⟩ := OracleBlocks.basic.2
        exact ⟨u,fun x n => by rw [hu]; exact Part.mem_some _⟩)
    (Primrec.succ.comp (Primrec.nat_mul.comp (.const 2) (pairT_pr.comp hg (.const 1))))
  apply h.congr
  intro a x
  change 2 * pairT (g a) 1 + 1 ∈ inputOracle z x ↔ x 0 (g a) = 1
  have eq : interleave (m := 0) Fin.elim0 x = x 0 := by
    funext n
    simp [interleave]
    rw [Subsingleton.elim (⟨n % 1, Nat.mod_lt _ (by decide)⟩ : Fin 1) 0]
  simp only [inputOracle,eq,join,Set.mem_union,Set.mem_image,Lightface.graph,Set.mem_ofPred_eq]
  constructor
  · rintro (⟨j,hj,h⟩|⟨j,⟨i,rfl⟩,h⟩)
    · omega
    have w : pairT i (x 0 i) = pairT (g a) 1 := by omega
    have t := congrArg fstT w
    have r := congrArg sndT w
    simp at t r
    rwa [← t]
  · intro h
    exact .inr ⟨_,⟨g a,rfl⟩,by rw [h]⟩

private def Access (z : Base) (A : α → Reals 1 → Set ℕ) :=
  Form z (fun p : ℕ × α => fun x => p.1 ∈ A p.2 x)

variable {A : α → Reals 1 → Set ℕ}

private theorem Access.pull (h : Access z A) {g : β → α} (hg : Primrec g) :
    Access z (fun b => A (g b)) :=
  Form.pull h (Primrec.fst.pair (hg.comp .snd))

private theorem Access.base (h : Access z A) : Access z (fun a x => withBase z (A a x)) := by
  cases z with
  | none => exact h
  | some Z =>
    have d : Primrec (fun p : ℕ × α => p.1 / 2) := Primrec.nat_div.comp .fst (.const 2)
    have j := Form.fixed (z := some Z) (turingLE.refl Z) d
    have k := Form.pull h (d.pair Primrec.snd)
    have r := Form.pr (z := some Z) (Primrec.eq.comp (Primrec.nat_mod.comp
      (Primrec.fst (α := ℕ) (β := α)) (.const 2)) (.const 0))
    apply ((r.and j).or (r.neg.and k)).congr
    rintro ⟨n,a⟩ x
    change (n % 2 = 0 ∧ n / 2 ∈ Z ∨ n % 2 ≠ 0 ∧ n / 2 ∈ A a x) ↔ n ∈ join Z (A a x)
    simp only [join, Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨he,hz⟩|⟨he,ha⟩)
      · exact .inl ⟨_,hz,by omega⟩
      · exact .inr ⟨_,ha,by omega⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact .inl ⟨by omega, by rwa [show 2*i/2=i by omega]⟩
      · exact .inr ⟨by omega, by rwa [show (2*i+1)/2=i by omega]⟩

private theorem Access.agree (h : Access z A) {l : α → Log} (hl : Primrec l) :
    Form z (fun a x => agrees (full (A a x)) (l a)) := by
  have mem (b : Bool) : Form z (fun p : ℕ × α => fun _ => (p.1,b) ∈ l p.2) := by
    apply Form.pr
    exact (Primrec.eq.exists_mem_list.comp (hl.comp .snd)
      (Primrec.fst.pair (.const b))).of_eq (by simp)
  have yes := ((mem true).and (Form.neg h)).neg.all
  have no := ((mem false).and h).neg.all
  apply (yes.and no).congr
  intro a x
  constructor
  · rintro ⟨hy,hn⟩ ⟨i,b⟩ hi
    cases b with
    | false =>
      have w : i ∉ A a x := fun u => hn i ⟨hi,u⟩
      simp [full,bit,w]
    | true =>
      have w : i ∈ A a x := Classical.byContradiction fun u => hy i ⟨hi,u⟩
      simp [full,bit,w]
  · intro he
    constructor
    · rintro i ⟨hi,hu⟩
      simpa [full,bit,hu] using he (i,true) hi
    · rintro i ⟨hi,hu⟩
      simpa [full,bit,hu] using he (i,false) hi

private theorem Access.run (h : Access z A) {e n y : α → ℕ}
    (he : Primrec e) (hn : Primrec n) (hy : Primrec y) :
    Form z (fun a x => y a ∈ phi (e a) (A a x) (n a)) := by
  have d : Primrec (fun p : ℕ × α => decodeTranscript p.1) := Oracle.primitive.2.1.comp .fst
  have v := Oracle.primitive.2.2.2.comp ((he.comp .snd).pair ((hn.comp .snd).pair
    ((Primrec.fst.comp d).pair ((Primrec.snd.comp d).pair (hy.comp .snd)))))
  have hv := Form.pr (z := z) (Primrec.eq.comp v (.const true))
  have ha := (h.pull Primrec.snd).agree (Primrec.snd.comp d)
  apply (hv.and ha).ex.congr
  intro a x
  rw [phi,Oracle.exactness.2.2]
  constructor
  · rintro ⟨t,ht⟩
    exact ⟨(decodeTranscript t).1,(decodeTranscript t).2,ht⟩
  · rintro ⟨s,l,hs⟩
    refine ⟨transcriptCode s l,?_⟩
    simpa only [Function.comp_apply,Oracle.exactness.1] using hs

private theorem Access.jumpAt (h : Access z A) {e : α → ℕ} (he : Primrec e) :
    Form z (fun a x => e a ∈ jump (A a x)) := by
  have v : Primrec (fun p : ℕ × α => e p.2) := he.comp .snd
  exact ((h.pull Primrec.snd).run v v Primrec.fst).ex.congr
    (fun a x => (Part.dom_iff_mem (o := phi (e a) (A a x) (e a))).symm)

private theorem equations {c : Code} (hc : turingLE (name c) (oracle z)) :
    Form z (fun _ : ℕ => fun x => Hierarchy z c (readSet (x 0))) := by
  -- The two number binders introduce a column a and a program i.
  have i : Primrec (fun p : ℕ × ℕ × ℕ => p.1) := .fst
  have a : Primrec (fun p : ℕ × ℕ × ℕ => p.2.1) := .comp .fst .snd
  have dom : Form z (fun p : ℕ × ℕ × ℕ => fun _ => p.2.1 ∈ c.dom) :=
    (Form.fixed hc (pairT_pr.comp (.const 0) a)).congr (fun _ _ => (bits c _ 0).1)
  have q : Primrec (fun t : ℕ × ℕ × ℕ × ℕ => t.1) := .fst
  have rel : Form z (fun t : ℕ × ℕ × ℕ × ℕ => fun _ => c.rel (fstT t.1) t.2.2.1) :=
    (Form.fixed hc (pairT_pr.comp (Primrec.succ.comp (fstT_pr.comp q))
      (a.comp .snd))).congr (fun _ _ => (bits c _ _).2)
  have access : Access z (fun p : ℕ × ℕ × ℕ => fun x =>
      earlier z c (readSet (x 0)) p.2.1) :=
    Access.base (A := fun (p : ℕ × ℕ × ℕ) x => {n | c.rel (fstT n) p.2.1 ∧ n ∈ readSet (x 0)})
      (rel.and (Form.read q))
  exact ((Form.read (pairT_pr.comp a i)).iff (dom.and (access.jumpAt i))).all.all

theorem arithmetic : Expected.arithmetic := by
  intro z c hc
  exact equations hc 0 _ (.const 0)

theorem delta : Expected.delta := by
  intro z c hw hc H hh B hB
  obtain ⟨e,he⟩ := hB
  have access : Access z (fun _ : ℕ => fun x => fullJoin z (readSet (x 0))) :=
    Access.base (A := fun _ x => readSet (x 0)) (Form.read Primrec.fst)
  have sig (b : ℕ) : Sigma11 (m := 1) (r := 0) z (fun a _ => characteristic B (a 0) = b) := by
    have h := (equations hc).and (access.run (.const e) .id (.const b))
    refine ⟨fun a x => Hierarchy z c (readSet (x 0)) ∧
      b ∈ phi e (fullJoin z (readSet (x 0))) (a 0), ?_, ?_⟩
    · simpa [Arithmetic,List.ofFn_succ,tupleT] using h 1 _ Primrec.id
    intro a x
    simp only [Fin.cons_zero]
    constructor
    · intro hb
      have eq : readSet (characteristic H) = H := by
        ext n
        by_cases hn : n ∈ H <;> simp [readSet,characteristic,bit,hn]
      refine ⟨characteristic H,?_⟩
      rw [eq,← hb]
      exact ⟨hh,he _⟩
    · rintro ⟨y,hy,hb⟩
      rw [(unique z c hw).unique hy hh] at hb
      exact Part.mem_unique (he _) hb
  have one (n) : characteristic B n = 1 ↔ n ∈ B := by
    by_cases h : n ∈ B <;> simp [characteristic,bit,h]
  have zero (n) : characteristic B n = 0 ↔ n ∉ B := by
    by_cases h : n ∈ B <;> simp [characteristic,bit,h]
  constructor
  · simpa only [one] using sig 1
  · unfold Pi11
    simpa only [zero] using sig 0

end
end PC2D1.FND05.JumpHierarchy
