import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.Lightface
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.BorelTruth
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BorelSyntax
import Mathlib.Order.WellFounded

namespace PC2D1.FND05.BorelTruth
open SequenceTrees Lightface BorelSyntax
noncomputable section

private def child (C : SyntaxTree) (t s : Word ℕ) :=
  t ∈ C.tree.val ∧ ∃ i : ℕ, t = s ++ [i]

-- An infinite chain supplies a coherent digit at position i from its (i+1)st word.
private theorem wf (C : SyntaxTree) (h : WellFoundedTree C.tree) : WellFounded (child C) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f, hf⟩
  have step (i : ℕ) : List.IsPrefix (f i) (f (i+1)) ∧ (f i).length < (f (i+1)).length := by
    obtain ⟨a, ha⟩ := (hf i).2
    rw [ha]
    exact ⟨⟨[a], rfl⟩, by simp⟩
  have len (n : ℕ) : n ≤ (f n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.lt_of_le_of_lt ih (step n).2
  have pre (i j : ℕ) (hij : i ≤ j) : List.IsPrefix (f i) (f j) := by
    induction j, hij using Nat.le_induction with
    | base => exact List.prefix_refl _
    | succ j _ ih => exact ih.trans (step j).1
  apply h
  refine ⟨fun i => (f (i+1))[i]'(len (i+1)), ?_⟩
  intro n
  apply C.tree.property _ (hf n).1
  apply List.prefix_iff_getElem.mpr
  simp only [initial, List.length_ofFn, List.getElem_ofFn]
  exact ⟨Nat.le_trans (Nat.le_succ n) (len _), fun i hi =>
    (pre (i+1) (n+1) (by omega)).getElem (len (i+1))⟩

private theorem localRule {C : SyntaxTree} {x : Baire} {s : Word ℕ} {A B : Set (Word ℕ)}
    (h : ∀ t, child C t s → (t ∈ A ↔ t ∈ B)) :
    rule C.tree x A s (C.label s) ↔ rule C.tree x B s (C.label s) := by
  have e (i : ℕ) (hi : s ++ [i] ∈ C.tree.val) := h _ ⟨hi,i,rfl⟩
  cases C.label s <;> simp only [rule] <;> grind

private def stepTruth (C : SyntaxTree) (x : Baire) (s : Word ℕ)
    (recVal : ∀ t, child C t s → Prop) : Prop :=
  s ∈ C.tree.val ∧ rule C.tree x {t | ∃ h, recVal t h} s (C.label s)

theorem unique : Expected.unique := by
  intro z C x
  have w := wf C.val C.property.2.1
  let A : Set (Word ℕ) := {s | w.fix (stepTruth C.val x) s}
  have eq (s : Word ℕ) : s ∈ A ↔ s ∈ C.val.tree.val ∧
      rule C.val.tree x A s (C.val.label s) := by
    change w.fix (stepTruth C.val x) s ↔ _
    rw [WellFounded.fix_eq]
    apply and_congr_right
    intro _
    apply localRule
    intro t ht
    exact ⟨fun ⟨_,h⟩ => h, fun h => ⟨ht,h⟩⟩
  refine ⟨A, ⟨fun s hs => ((eq s).mp hs).1, fun s hs =>
    (eq s).trans (and_iff_right hs)⟩, ?_⟩
  rintro B ⟨hb,hr⟩
  ext s
  induction s using w.induction with
  | h s ih =>
    rw [eq]
    by_cases hs : s ∈ C.val.tree.val
    · rw [and_iff_right hs, hr s hs]
      exact localRule ih
    · exact iff_of_false (fun h => hs (hb h)) (fun h => hs h.1)

theorem empty : Expected.empty := by
  intro z C x A h s hs he
  obtain ⟨hu,hi⟩ := BorelSyntax.Impl.emptyOps C.val.tree x A s he
  constructor
  · intro e
    rw [h.2 s hs, e]
    exact hu
  · intro e
    rw [h.2 s hs, e]
    exact hi

open StringCodes FND04.PairData FND04.Pair Oracle OracleBlocks
-- E tracks one program on the packed numerical tuple with the two displayed reals.
private abbrev Term (m : ℕ) := Numbers m → Reals 2 → ℕ
private def E (z : Base) {m} (f : Term m) :=
  ∃ e, ∀ a x, f a x ∈ phi e (inputOracle z x) (tupleT (List.ofFn a))

variable {z : Base} {m : ℕ} {f g : Term m}
private theorem fromPR {p : ℕ → ℕ} (hp : Primrec p)
    (h : ∀ a x, p (tupleT (List.ofFn a)) = f a x) : E z f := by
  obtain ⟨e, he⟩ := OracleBlocks.basic.1 p hp
  exact ⟨e, fun a x => by simp only [he, h a x]; exact Part.mem_some _⟩

private theorem constE (n : ℕ) : E z (m := m) (fun _ _ => n) :=
  fromPR (.const n) (by intros; rfl)

private theorem E.run (hf : E z f) (e : ℕ)
    (he : ∀ a x, g a x ∈ phi e (inputOracle z x) (f a x)) : E z g := by
  obtain ⟨d, hd⟩ := hf
  obtain ⟨k,hk⟩ := (OracleBlocks.composition (phi d) (phi e)
    ⟨d,by intros; rfl⟩ ⟨e,by intros; rfl⟩).1
  exact ⟨k, fun a x => by simp only [hk, Part.eq_some_iff.mpr (hd a x), Part.bind_some]; exact he a x⟩

private theorem E.map (hf : E z f) {p : ℕ → ℕ} (hp : Primrec p) :
    E z (m := m) (fun a x => p (f a x)) := by
  obtain ⟨e, he⟩ := OracleBlocks.basic.1 p hp
  exact hf.run e fun a x => by rw [he]; exact Part.mem_some _

private theorem E.map₂ (hf : E z f) (hg : E z g) {p : ℕ → ℕ → ℕ} (hp : Primrec₂ p) :
    E z (m := m) (fun a x => p (f a x) (g a x)) := by
  have u : E z (m := m) (fun a x => pairT (f a x) (g a x)) := by
    obtain ⟨d, hd⟩ := hf
    obtain ⟨e, he⟩ := hg
    obtain ⟨k,hk⟩ := (OracleBlocks.composition (phi d) (phi e)
      ⟨d,by intros; rfl⟩ ⟨e,by intros; rfl⟩).2
    exact ⟨k, fun a x => by
      simp only [hk, Part.eq_some_iff.mpr (hd a x), Part.eq_some_iff.mpr (he a x),
        Part.bind_some, Part.map_some]
      exact Part.mem_some _⟩
  obtain ⟨e, he⟩ := u.map (hp.comp fstT_pr sndT_pr)
  refine ⟨e, fun a x => ?_⟩
  simpa only [(projections (f a x) (g a x)).1, (projections (f a x) (g a x)).2] using he a x

private theorem query (p : ℕ → ℕ) (hp : Primrec p) :
    ∃ d, ∀ X, computes d X (fun i => characteristic X (p i)) := by
  obtain ⟨d,hd⟩ := (OracleBlocks.composition _ _ (OracleBlocks.basic.1 p hp)
    OracleBlocks.basic.2).1
  exact ⟨d, fun X i => by simp only [hd, Part.bind_some]; exact Part.mem_some _⟩

private theorem E.base (hf : E z f) (e : ℕ)
    (he : ∀ a x, g a x ∈ phi e (oracle z) (f a x)) : E z g := by
  obtain ⟨d,hd⟩ := query _ (Primrec.nat_mul.comp (.const 2) .id)
  obtain ⟨k,_,hk⟩ := OracleBlocks.substitution
  apply hf.run (k d e)
  intro a x
  have h : computes d (inputOracle z x) (characteristic (oracle z)) := by
    intro i
    have eq : 2*i ∈ inputOracle z x ↔ i ∈ oracle z := by
      simp only [inputOracle, join, Set.mem_union, Set.mem_image]
      constructor
      · rintro (⟨j,hj,heq⟩|⟨j,hj,heq⟩)
        · rwa [show i = j by omega]
        · omega
      · exact fun hi => .inl ⟨i,hi,rfl⟩
    have h := hd (inputOracle z x) i
    by_cases hi : i ∈ oracle z
    · simpa [characteristic, bit, hi, eq.mpr hi] using h
    · simpa [characteristic, bit, hi, mt eq.mp hi] using h
  rw [hk d e _ _ h]
  exact he a x

private abbrev A (z : Base) {m} (P : Lightface.Relation m 2) := Arith z P
variable {P Q : Lightface.Relation m 2}

private theorem transfer (hp : A z P) (h : ∀ a x, P a x ↔ Q a x) : A z Q :=
  (show P = Q from funext fun a => funext fun x => propext (h a x)) ▸ hp

private theorem impA (hp : A z P) (hq : A z Q) :
    A z (m := m) (fun a x => P a x → Q a x) :=
  transfer (.neg (.conj hp (.neg hq))) (by intros; tauto)

private theorem orA (hp : A z P) (hq : A z Q) :
    A z (m := m) (fun a x => P a x ∨ Q a x) :=
  transfer (.neg (.conj (.neg hp) (.neg hq))) (by intros; tauto)

private theorem iffA (hp : A z P) (hq : A z Q) :
    A z (m := m) (fun a x => P a x ↔ Q a x) :=
  transfer (.conj (impA hp hq) (impA hq hp)) (by intros; tauto)

private theorem allA {R : Lightface.Relation (m+1) 2} (hr : A z R) :
    A z (m := m) (fun a x => ∀ n, R (Fin.cons n a) x) :=
  transfer (.neg (.ex (.neg hr))) (by intros; simp)

private theorem atomA (hf : E z f) (h : ∀ a x, f a x = characteristic {_t : ℕ | P a x} 0) :
    A z P := by
  obtain ⟨e,he⟩ := hf
  exact .atom ⟨e, fun a x => (h a x) ▸ he a x⟩

private theorem eqA (hf : E z f) (hg : E z g) :
    A z (m := m) (fun a x => f a x = g a x) := by
  have p : Primrec₂ (fun i j : ℕ => if i = j then 1 else (0 : ℕ)) :=
    Primrec.ite (Primrec.eq.comp .fst .snd) (.const 1) (.const 0)
  apply atomA (hf.map₂ hg p)
  intro a x
  by_cases h : f a x = g a x <;> simp [characteristic,bit,h]

-- The odd half of the join answers graph queries at interleaved addresses.
private theorem digitA (j : Fin 2) (hf : E z f) (hg : E z g) :
    A z (m := m) (fun a x => x j (f a x) = g a x) := by
  have p : Primrec (fun i => address 0 2 i j.val) :=
    Primrec.nat_add.comp (.const 0) (Primrec.nat_add.comp
      (Primrec.nat_mul.comp .id (.const 2)) (.const j.val))
  obtain ⟨d,hd⟩ := query (fun n => 2*n+1)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 1))
  apply atomA (((hf.map p).map₂ hg pairT_pr).run d
    (g := fun a x => characteristic (inputOracle z x)
      (2 * pairT (address 0 2 (f a x) j.val) (g a x) + 1)) (fun a x => hd _ _))
  intro a x
  let y := interleave (m := 0) Fin.elim0 x
  let k := address 0 2 (f a x) j.val
  have hy : y k = x j (f a x) := congrFun (congrFun (unpack (m := 0) Fin.elim0 x).2 j) _
  have eg : pairT k (g a x) ∈ Lightface.graph y ↔ x j (f a x) = g a x := by
    constructor
    · rintro ⟨i,hi⟩
      have h1 := congrArg fstT hi
      have h2 := congrArg sndT hi
      rw [(projections _ _).1,(projections _ _).1] at h1
      rw [(projections _ _).2,(projections _ _).2,← h1,hy] at h2
      exact h2.symm
    · intro h
      exact ⟨k,by rw [hy,h]⟩
  have odd (n : ℕ) : 2*n+1 ∈ inputOracle z x ↔ n ∈ Lightface.graph y := by
    simp only [inputOracle,join,Set.mem_union,Set.mem_image]
    constructor
    · rintro (⟨i,hi,he⟩|⟨i,hi,he⟩)
      · omega
      · rw [show n = i by omega]; exact hi
    · exact fun h => .inr ⟨n,h,rfl⟩
  change characteristic _ (2 * pairT k (g a x) + 1) = _
  simp only [characteristic,bit,odd,eg,Set.mem_ofPred_eq]
  congr 2 <;> apply Subsingleton.elim

private theorem singleE : E z (m := 1) (fun a _ => a 0) :=
  fromPR Primrec.id (by intros; rfl)
private theorem firstE : E z (m := 2) (fun a _ => a 0) :=
  fromPR fstT_pr (fun a _ => (projections (a 0) (a 1)).1)
private theorem secondE : E z (m := 2) (fun a _ => a 1) :=
  fromPR sndT_pr (fun a _ => (projections (a 0) (a 1)).2)

private def inside (C : SyntaxTree) (n : ℕ) := decode n ∈ C.tree.val
private def flag (C : SyntaxTree) := characteristic (code '' C.tree.val)

private theorem flagEq (C : SyntaxTree) (n) :
    flag C n = 1 ↔ inside C n := by
  have h : n ∈ code '' C.tree.val ↔ inside C n := by
    constructor
    · rintro ⟨s,hs,rfl⟩
      simpa [inside] using hs
    · exact fun hn => ⟨_,hn,code_decode n⟩
  by_cases a : n ∈ code '' C.tree.val <;> simp [flag,characteristic,bit,a,← h]

private theorem flagE (C : Code z) (hf : E z f) :
    E z (m := m) (fun a x => flag C.val (f a x)) := by
  obtain ⟨e, he⟩ := C.property.2.2.1
  exact hf.base e fun a x => he _

private theorem inA (C : Code z) (hf : E z f) :
    A z (m := m) (fun a x => decode (f a x) ∈ C.val.tree.val) :=
  transfer (eqA (flagE C hf) (constE 1)) fun _ _ => flagEq _ _

-- The label program may diverge outside the tree. Redirect those inputs to the root.
private def safe (C : SyntaxTree) (n : ℕ) := if flag C n = 1 then n else 0

private theorem labelE (C : Code z) :
    ∃ b, ∀ {k} {t : Term k}, E z t → E z (m := k)
      (fun a x => BorelSyntax.encode b (C.val.label (decode (safe C.val (t a x))))) := by
  obtain ⟨b,e,he⟩ := C.property.2.2.2.1
  refine ⟨b, ?_⟩
  intro k t ht
  have p : Primrec₂ (fun i j : ℕ => if i = 1 then j else 0) :=
    Primrec.ite (Primrec.eq.comp .fst (.const 1)) .snd (.const 0)
  apply ((flagE C ht).map₂ ht p).base e
  intro a x
  have h : decode (safe C.val (t a x)) ∈ C.val.tree.val := by
    unfold safe
    split
    · exact (flagEq _ _).mp (by assumption)
    · simpa only [← code.eq_1, decode_code] using C.property.1
  have v := he _ h
  rw [code_decode] at v
  exact v

private def payload (l : ℕ) := (l-4)/2
private theorem payloadPR : Primrec payload :=
  Primrec.nat_div.comp (Primrec.nat_sub.comp .id (.const 4)) (.const 2)

private theorem cyl (x : Baire) (u : Word ℕ) :
    (∀ i, i < length (code u) → x i = read (code u) i) ↔ x ∈ cylinder u := by
  simp only [length_code,read_code,cylinder,Set.mem_ofPred_eq]
  constructor
  · intro h
    apply List.ext_getElem
    · simp [SequenceTrees.initial]
    intro i _ hi
    simpa [SequenceTrees.initial,List.getD_eq_getElem?_getD,hi] using h i hi
  · intro h i hi
    have e := congrArg (fun l : List ℕ => l.getD i 0) h
    simpa [SequenceTrees.initial,List.getD_eq_getElem?_getD,hi] using e

private theorem cylA (t : ℕ → ℕ) (ht : E z (m := 2) (fun a _ => t (a 1))) :
    A z (m := 1) (fun a x => x 1 ∈ cylinder (decode (t (a 0)))) := by
  have lt : A z (m := 2) (fun a _ => a 0 < length (t (a 1))) := by
    have p : Primrec₂ (fun i j : ℕ => if i < j then 1 else (0 : ℕ)) :=
      Primrec.ite (Primrec.nat_lt.comp .fst .snd) (.const 1) (.const 0)
    apply atomA (firstE.map₂ (ht.map length_pr) p)
    intro a x
    by_cases h : a 0 < length (t (a 1)) <;> simp [characteristic,bit,h]
  apply transfer (allA (m := 1) (impA lt (digitA 1 firstE (ht.map₂ firstE read_pr))))
  intro a x
  simpa using cyl (x 1) (decode (t (a 0)))

private theorem encEq (b : Bool) (l r : Label) :
    BorelSyntax.encode b l = BorelSyntax.encode b r ↔ l = r := by
  refine ⟨?_,congrArg _⟩
  cases b <;> cases l <;> cases r <;> simp [BorelSyntax.encode] <;> intro h
  all_goals first | omega | simpa using congrArg decode h

-- Recover the word parameter by stripping the offset and the polarity bit.
private def formula (b : Bool) (l : ℕ) (U I D : Prop) :=
  (l = BorelSyntax.encode b .union ∧ U) ∨
  (l = BorelSyntax.encode b .inter ∧ I) ∨
  (l = BorelSyntax.encode b (.test (decode (payload l))) ∧ D) ∨
  (l = BorelSyntax.encode b (.avoid (decode (payload l))) ∧ ¬ D) ∨
  l = BorelSyntax.encode b .yes

private theorem formulaEq (b : Bool) (C : SyntaxTree) (s : Word ℕ) (x : Baire)
    (S : Set (Word ℕ)) (l : Label) :
    formula b (BorelSyntax.encode b l) (rule C.tree x S s .union)
      (rule C.tree x S s .inter)
      (x ∈ cylinder (decode (payload (BorelSyntax.encode b l)))) ↔ rule C.tree x S s l := by
  have ht (u) : payload (BorelSyntax.encode b (.test u)) = code u := by
    cases b <;> simp [payload,BorelSyntax.encode] <;> omega
  have ha (u) : payload (BorelSyntax.encode b (.avoid u)) = code u := by
    cases b <;> simp [payload,BorelSyntax.encode] <;> omega
  cases l <;> simp [formula,encEq,ht,ha,rule]

private theorem childrenA (C : Code z) :
    A z (m := 1) (fun a x => rule C.val.tree (x 1) (nodes (x 0)) (decode (a 0)) .union) ∧
    A z (m := 1) (fun a x => rule C.val.tree (x 1) (nodes (x 0)) (decode (a 0)) .inter) := by
  have u : E z (m := 2) (fun a _ => code (decode (a 1) ++ [a 0])) := by
    have p : Primrec (fun i => code [i]) := cons_pr.comp .id (.const 0)
    obtain ⟨e,he⟩ := (secondE (z := z)).map₂ (firstE.map p) concat_pr
    exact ⟨e,fun a x => by simpa [concat] using he a x⟩
  have t := inA C u
  have v := digitA 0 u (constE 1)
  constructor
  · apply transfer (Arith.ex (m := 1) (.conj t v))
    intro a x
    simp [rule,nodes]
  · apply transfer (allA (m := 1) (impA t v))
    intro a x
    simp [rule,nodes]

private theorem formulaA (C : Code z) (b : Bool) (l : ℕ → ℕ)
    (hl : ∀ {k} {t : Term k}, E z t → E z (m := k) (fun a x => l (t a x))) :
    A z (m := 1) (fun a x => formula b (l (a 0))
      (rule C.val.tree (x 1) (nodes (x 0)) (decode (a 0)) .union)
      (rule C.val.tree (x 1) (nodes (x 0)) (decode (a 0)) .inter)
      (x 1 ∈ cylinder (decode (payload (l (a 0)))))) := by
  have d := cylA (fun n => payload (l n)) ((hl secondE).map payloadPR)
  have u := hl singleE
  have lab (c : Bool) : E z (m := 1) (fun a _ =>
      4 + 2 * code (decode (payload (l (a 0)))) + c.toNat) := by
    simp only [code_decode]
    exact (u.map payloadPR).map (Primrec.nat_add.comp
      (Primrec.nat_add.comp (.const 4) (Primrec.nat_mul.comp (.const 2) .id)) (.const _))
  obtain ⟨hu,hi⟩ := childrenA C
  exact orA (.conj (eqA u (constE _)) hu) (orA (.conj (eqA u (constE _)) hi)
    (orA (.conj (eqA u (lab b)) d) (orA (.conj (eqA u (lab (!b))) (.neg d))
      (eqA u (constE _)))))

-- The tree guard also forces the set represented by y to contain no extraneous nodes.
private theorem assignmentIff (C : SyntaxTree) (x y : Baire) :
    (∀ n, y n = 1 ↔ decode n ∈ C.tree.val ∧
      rule C.tree x (nodes y) (decode n) (C.label (decode n))) ↔
      Assignment C x (nodes y) := by
  constructor
  · intro h
    have hh (s : Word ℕ) : s ∈ nodes y ↔ s ∈ C.tree.val ∧
        rule C.tree x (nodes y) s (C.label s) := by
      simpa [nodes] using h (code s)
    exact ⟨fun s hs => ((hh s).mp hs).1, fun s hs => (hh s).trans (and_iff_right hs)⟩
  · intro h n
    have e : y n = 1 ↔ decode n ∈ nodes y := by simp [nodes]
    rw [e]
    exact ⟨fun hn => ⟨h.1 hn, (h.2 _ (h.1 hn)).mp hn⟩,
      fun ⟨hn,hr⟩ => (h.2 _ hn).mpr hr⟩

theorem arithmetic : Expected.arithmetic := by
  intro z C
  obtain ⟨b,hb⟩ := labelE C
  let l := fun n => BorelSyntax.encode b (C.val.label (decode (safe C.val n)))
  have r := formulaA C b l hb
  have u := iffA (digitA 0 singleE (constE 1)) (Arith.conj (inA C singleE) r)
  apply transfer (allA (m := 0) u)
  intro a x
  apply Iff.trans _ (assignmentIff C.val (x 1) (x 0))
  apply forall_congr'
  intro n
  simp only [Fin.cons_zero]
  apply iff_congr Iff.rfl
  apply and_congr_right
  intro hn
  have hs : safe C.val n = n := if_pos ((flagEq _ _).mpr hn)
  unfold l
  rw [hs]
  exact formulaEq _ _ _ _ _ _

private theorem represent (S : Set (Word ℕ)) : ∃ y, nodes y = S := by
  classical
  refine ⟨fun n => if decode n ∈ S then 1 else 0, ?_⟩
  ext s
  simp [nodes]

theorem roots : Expected.roots := by
  intro z C x
  obtain ⟨S,ha,hu⟩ := unique C x
  obtain ⟨y,rfl⟩ := represent S
  constructor
  · constructor
    · rintro ⟨T,ht,hr⟩
      exact ⟨y,ha,hu T ht ▸ hr⟩
    · rintro ⟨v,hv,hr⟩
      exact ⟨nodes v,hv,hr⟩
  · constructor
    · exact fun h => ⟨y,ha,fun hr => h ⟨_,ha,hr⟩⟩
    · rintro ⟨v,hv,hr⟩ ⟨T,ht,hT⟩
      exact hr (((hu T ht).trans (hu _ hv).symm) ▸ hT)

theorem delta : Expected.delta := by
  intro z C
  have root : A z (m := 0) (fun _ x => [] ∈ nodes (x 0)) :=
    digitA 0 (constE (code [])) (constE 1)
  constructor
  · refine ⟨_, Arith.conj (arithmetic C) root, ?_⟩
    intro a x
    simpa [correct] using (roots C (x 0)).1
  · refine ⟨_, Arith.conj (arithmetic C) (.neg root), ?_⟩
    intro a x
    simpa [correct] using (roots C (x 0)).2

end
end PC2D1.FND05.BorelTruth
