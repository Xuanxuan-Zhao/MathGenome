import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.D01_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C03_01
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.BinaryTrees

namespace PC2D1.FND05.D01_03
open Oracle hiding initial
open OracleBlocks FND04.PairData FND04.Pair Encodable
open BinaryTrees (BitTree BitWord asSet code level)
open SequenceTrees (Cantor initial)
noncomputable section
set_option maxHeartbeats 800000

def mix (p x : BitWord) : Answers := fun k =>
  if k % 2 = 0 then p[k/2]? else x[k/2]?

def fails (i : ℕ) (l : List ℕ) (n : ℕ) (x p : BitWord) : Bool :=
  ((List.range (n+1)).any fun k =>
    decide (phiPrefixStage i x (code (p.take k)) n = some 0)) ||
  (l.any fun e => (bounded e (mix p x) e n).isSome)

def emptyTest (i : ℕ) (l : List ℕ) (n : ℕ) (x : BitWord) : Bool :=
  !(level n).any fun p => !(fails i l n x p)

theorem any_pr {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) := by
  apply (Primrec.list_foldr hf (.const false)
    (((Primrec.dom_bool₂ (· || ·)).comp (hg.comp .fst (Primrec.fst.comp .snd))
      (Primrec.snd.comp .snd)).to₂)).of_eq
  intro a
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem level_pr : Primrec level := by
  have h : Primrec₂ (fun (_ : ℕ) (l : List BitWord) =>
      l.map (false :: ·) ++ l.map (true :: ·)) :=
    (Primrec.list_append.comp
      (Primrec.list_map .snd (Primrec.list_cons.comp (.const false) .snd).to₂)
      (Primrec.list_map .snd (Primrec.list_cons.comp (.const true) .snd).to₂)).to₂
  apply (Primrec.nat_rec₁ [[]] h).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [level, ih]

theorem mix_pr : Primrec₂ (fun z : BitWord × BitWord => mix z.1 z.2) :=
  (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp .snd (.const 2)) (.const 0))
    (Primrec.list_getElem?.comp (Primrec.fst.comp .fst) (Primrec.nat_div.comp .snd (.const 2)))
    (Primrec.list_getElem?.comp (Primrec.snd.comp .fst) (Primrec.nat_div.comp .snd (.const 2)))).to₂

theorem fails_pr {α : Type} [Primcodable α] {i n : α → ℕ} {l : α → List ℕ}
    {x p : α → BitWord} (hi : Primrec i) (hl : Primrec l) (hn : Primrec n)
    (hx : Primrec x) (hp : Primrec p) :
    Primrec fun a => fails (i a) (l a) (n a) (x a) (p a) := by
  have hc : Primrec code :=
    StringCodes.code_pr.comp (Primrec.list_map .id ((Primrec.dom_bool Bool.toNat).comp .snd).to₂)
  have hb : Primrec (fun z : ℕ × (BitWord × BitWord) × ℕ × ℕ =>
      bounded z.1 (mix z.2.1.1 z.2.1.2) z.2.2.1 z.2.2.2) :=
    (output_pr.comp (Oracle.uniform _ mix_pr).2).of_eq fun _ => (correspondence ..).2
  exact (Primrec.dom_bool₂ (· || ·)).comp
    (any_pr (Primrec.list_range.comp (Primrec.succ.comp hn))
      (Primrec.eq.decide.comp (primitive.1.comp ((hi.comp .fst).pair ((hx.comp .fst).pair
        ((hc.comp (Primrec.list_take.comp .snd (hp.comp .fst))).pair (hn.comp .fst)))))
        (.const (some 0))).to₂)
    (any_pr hl (Primrec.option_isSome.comp (hb.comp (Primrec.snd.pair
      (((hp.pair hx).comp .fst).pair (Primrec.snd.pair (hn.comp .fst)))))).to₂)


def readList (α : Type) [Primcodable α] (z : ℕ) := (@decode (List α) _ z).getD []
theorem read_pr (α : Type) [Primcodable α] : Primrec (readList α) :=
  Primrec.option_getD.comp Primrec.decode (.const [])
@[simp] theorem read_enc {α : Type} [Primcodable α] (l : List α) :
    readList α (encode l) = l := by simp [readList]

def G (f : Set ℕ → ℕ → ℕ) := Generated fun X z => Part.some (f X z)
theorem G.pr {f : ℕ → ℕ} (h : Primrec f) : G fun _ => f := Generated.pr _ h
theorem G.comp {f g : Set ℕ → ℕ → ℕ} (h : G f) (k : G g) :
    G fun X z => f X (g X z) := by
  unfold G at *
  simpa only [Part.bind_some] using k.bind h
theorem G.pair {f g : Set ℕ → ℕ → ℕ} (h : G f) (k : G g) :
    G fun X z => pairT (f X z) (g X z) := by
  unfold G at *
  simpa using h.pair k
theorem G.ask {f : Set ℕ → ℕ → ℕ} (h : G f) :
    G fun X z => characteristic X (f X z) := G.comp (show G characteristic from Generated.ask) h

theorem G.iter (a : ℕ) (f : Set ℕ → ℕ → ℕ → ℕ) (b : Set ℕ → ℕ → ℕ)
    (h : G b) (h0 : ∀ X i, f X i 0 = a)
    (hs : ∀ X i n, f X i (n+1) = b X (pairT i (pairT n (f X i n)))) :
    G fun X z => f X (fstT z) (sndT z) := by
  let u : Family := fun _ _ => Part.some a
  let v : Family := fun X z => Part.some (b X z)
  have eq (X i n) : iteration u v X i n = Part.some (f X i n) := by
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [iteration, ih, Part.bind_some, hs]
  unfold G
  simp_rw [← eq]
  exact generatedIteration u v (.pr _ (.const _)) h

def xs (X : Set ℕ) := initial (bit X)
theorem prefix_g : G fun X n => encode (xs X n) := by
  let b := fun z => encode (readList Bool (fstT z) ++ [decide (sndT z = 1)])
  have hb : Primrec b := Primrec.encode.comp (Primrec.list_concat.comp
    ((read_pr Bool).comp fstT_pr) (Primrec.eq.comp sndT_pr (.const 1)).decide)
  have h := G.iter (encode ([] : BitWord)) (fun X _ n => encode (xs X n)) _
    ((G.pr hb).comp ((G.pr (sndT_pr.comp sndT_pr)).pair
      (G.pr (fstT_pr.comp sndT_pr)).ask)) (by intros; rfl) (by
        intro X i n
        simp only [b,Machine.left,Machine.right,read_enc, xs, initial, List.ofFn_succ',
          List.concat_eq_append, Fin.val_castSucc, Fin.val_last, characteristic]
        cases bit X n <;> simp)
  simpa using h.comp (G.pr (pairT_pr.comp (.const 0) Primrec.id))

def test (z : ℕ) (X : Set ℕ) (n : ℕ) :=
  emptyTest (fstT z) (readList ℕ (sndT z)) n (xs X n)

theorem decideEmpty : ∃ q : ℕ → ℕ, Primrec q ∧ ∀ X z,
    q z ∈ jump X ↔ ∃ n, test z X n = true := by
  let b := fun u => (!(emptyTest (fstT (fstT (fstT u)))
    (readList ℕ (sndT (fstT (fstT u)))) (sndT (fstT u)) (readList Bool (sndT u)))).toNat
  have hb : Primrec b := by
    have z := fstT_pr.comp fstT_pr
    have n := sndT_pr.comp fstT_pr
    exact (Primrec.dom_bool (fun a => (!(!a)).toNat)).comp
      (any_pr (level_pr.comp n) ((Primrec.dom_bool (!·)).comp
        (fails_pr ((fstT_pr.comp z).comp .fst)
          (((read_pr ℕ).comp (sndT_pr.comp z)).comp .fst) (n.comp .fst)
          (((read_pr Bool).comp sndT_pr).comp .fst) .snd)).to₂)
  have hg : G fun X u => (!(test (fstT u) X (sndT u))).toNat := by
    simpa [b,test] using (G.pr hb).comp ((G.pr Primrec.id).pair (prefix_g.comp (G.pr sndT_pr)))
  obtain ⟨e,he⟩ := (generatedSearch _ hg).uniform
  obtain ⟨f,hf,_,h⟩ := C03_02.freezeInput
  refine ⟨f e,hf.comp (.const _) .id,fun X z => ?_⟩
  change (phi (f e z) X (f e z)).Dom ↔ _
  rw [h, he, search]
  refine Iff.trans Nat.rfind_dom ?_
  simp


theorem pref_eq (p : Cantor) (n j : ℕ) :
    (initial p n)[j]? = if j < n then some (p j) else none := by
  split
  · rw [List.getElem?_eq_getElem (by simp [*])]
    simp [initial]
  · rw [List.getElem?_eq_none (by simp; omega)]

theorem mix_eq (p : Cantor) (X : Set ℕ) (n j : ℕ) :
    mix (initial p n) (xs X n) j =
    if j/2 < n then full (join (asSet p) X) j else none := by
  simp only [mix,xs,pref_eq,full]
  split_ifs with h k k <;> try rfl
  all_goals
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp only [show ∀ A j, bit A j = true ↔ j ∈ A from BinaryTrees.bits_true, join, Set.mem_union, Set.mem_image, asSet, Set.mem_ofPred_eq]
  · constructor
    · exact fun hp => Or.inl ⟨j/2,hp,by omega⟩
    · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
      · rwa [show j/2 = a by omega]
      · omega
  · constructor
    · exact fun hp => Or.inr ⟨j/2,hp,by omega⟩
    · rintro (⟨a,ha,he⟩|⟨a,ha,he⟩)
      · omega
      · rwa [show j/2 = a by omega]

theorem lift_bound {a b : Answers} {e x n m y : ℕ}
    (h : bounded e a x n = some y) (hn : n ≤ m)
    (hab : ∀ j v, a j = some v → b j = some v) :
    bounded e b x m = some y := by
  obtain ⟨hh,hy⟩ := (bounded_iff ..).mp h
  have he := replay_halt e a b x n hh fun q hq => hab _ _ (stage_agrees e a x n q hq)
  rw [bounded_iff,haltsAt,← he, frozen e a x n hh m hn]
  exact ⟨hh,hy⟩

theorem capture {a : ℕ → Answers} {b : Answers} {e x y : ℕ}
    (h : y ∈ eval e b x) (k : ℕ) (ha : ∀ n j, j < n → a n j = b j) :
    ∃ n ≥ k, bounded e (a n) x n = some y := by
  obtain ⟨s,hs⟩ := (mem_eval_iff ..).mp h
  have hh := ((bounded_iff ..).mp hs).1
  let u := use (stage e b x s).log
  let n := k+s+u
  have he := (persistence e b (a n) x s hh fun j hj =>
    (ha n j (lt_of_lt_of_le hj (show u ≤ n by unfold n; omega))).symm).1
  refine ⟨n,by unfold n; omega,?_⟩
  rw [bounded_iff,haltsAt,← he, frozen e b x s hh n (by unfold n; omega)]
  exact (bounded_iff ..).mp hs

theorem take_init (p : Cantor) {k n : ℕ} (h : k ≤ n) :
    (initial p n).take k = initial p k := by
  apply List.ext_getElem
  · simp [h]
  · intros; simp [initial]

def bad (i : ℕ) (X : Set ℕ) (l : List ℕ) (n : ℕ) (p : Cantor) :=
  fails i l n (xs X n) (initial p n) = true

theorem bad_iff (i X l n p) : bad i X l n p ↔
    (∃ k ≤ n, bounded i (finite (xs X n)) (code (initial p k)) n = some 0) ∨
    ∃ e ∈ l, ∃ y, bounded e (mix (initial p n) (xs X n)) e n = some y := by
  simp only [bad,fails,Bool.or_eq_true,List.any_eq_true,List.mem_range,
    Nat.lt_succ_iff,phiPrefixStage,Option.isSome_iff_exists]
  exact or_congr (exists_congr fun k => and_congr_right fun h => by rw [take_init p h]; exact ⟨of_decide_eq_true,decide_eq_true⟩) Iff.rfl

theorem bad_mono {i X l n p} (h : bad i X l n p) : bad i X l (n+1) p := by
  rw [bad_iff] at h ⊢
  rcases h with ⟨k,hk,h⟩|⟨e,he,y,h⟩
  · refine Or.inl ⟨k,by omega,lift_bound h (by omega) ?_⟩
    intro j v
    simp only [finite,xs,pref_eq]
    split_ifs <;> simp_all; omega
  · refine Or.inr ⟨e,he,y,lift_bound h (by omega) ?_⟩
    intro j v
    rw [mix_eq,mix_eq]
    split_ifs <;> simp_all; omega

def keep (i : ℕ) (X : Set ℕ) (l : List ℕ) : Set Cantor :=
  {p | ∀ n, ¬ bad i X l n p}

theorem closedLevel (i X l n) : IsClosed {p | ¬ bad i X l n p} := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_forall_mem_open.mpr
  intro p hp
  refine ⟨PiNat.cylinder p n,?_,PiNat.isOpen_cylinder ..,PiNat.self_mem_cylinder p n⟩
  intro q hq
  rw [← SequenceTrees.cylinder_initial] at hq
  have eq : initial q (initial p n).length = initial p n := hq
  rw [SequenceTrees.length_initial] at eq
  change ¬¬bad i X l n q
  unfold bad
  rw [eq]
  exact hp

theorem keep_closed (i X l) : IsClosed (keep i X l) := by
  simp only [keep,Set.ofPred_forall]
  exact isClosed_iInter (closedLevel i X l)

theorem extendWord (s : BitWord) (n : ℕ) (h : s.length = n) :
    ∃ p : Cantor, initial p n = s := by
  subst n
  refine ⟨fun j => s[j]?.getD false, ?_⟩
  apply List.ext_getElem
  · simp
  · intro j hj hk
    simp [initial]

theorem empty_iff (i X l) :
    (∃ n, test (pairT i (encode l)) X n = true) ↔ ¬ (keep i X l).Nonempty := by
  have lev (n) : test (pairT i (encode l)) X n = true ↔ ∀ p, bad i X l n p := by
    simp [test,emptyTest,bad]
    constructor
    · intro h p
      exact h _ ((BinaryTrees.mem_level ..).mpr (by simp))
    · intro h s hs
      obtain ⟨p,rfl⟩ := extendWord s n ((BinaryTrees.mem_level ..).mp hs)
      exact h p
  simp_rw [lev]
  constructor
  · rintro ⟨n,h⟩ ⟨p,hp⟩
    exact hp n (h p)
  · contrapose!
    intro h
    obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => {p | ¬ bad i X l n p}) (fun _ _ ht hb => ht (bad_mono hb))
      h (closedLevel i X l 0).isCompact (closedLevel i X l)
    exact ⟨p,Set.mem_iInter.mp hp⟩

theorem start {i X} {T : BitTree} (hinf : BinaryTrees.IsInfinite T)
    (hi : computes i X (characteristic (code '' T.val))) : (keep i X []).Nonempty := by
  by_contra h
  obtain ⟨n,hn⟩ := (empty_iff i X []).mpr h
  obtain ⟨s,hs,he⟩ := (BinaryTrees.levelTest_true T n).mp
    ((BinaryTrees.infinite_iff_levels T).mp hinf n)
  obtain ⟨p,rfl⟩ := extendWord s n he
  simp only [test,Machine.left,Machine.right,read_enc] at hn
  simp [emptyTest] at hn
  have hb : bad i X [] n p := hn _ ((BinaryTrees.mem_level ..).mpr (by simp))
  rcases (bad_iff ..).mp hb with ⟨k,hk,h0⟩ | ⟨e,he,_⟩
  · have ht : initial p k ∈ T.val := T.property (by
      rw [← take_init p hk]
      exact List.take_prefix ..) hs
    have hm : code (initial p k) ∈ code '' T.val := ⟨_,ht,rfl⟩
    have hz : 0 ∈ phi i X (code (initial p k)) := by
      refine (mem_eval_iff ..).mpr ⟨n,lift_bound h0 le_rfl ?_⟩
      intro j v
      simp only [finite,xs,pref_eq,full]
      split <;> simp
    have eq := Part.mem_unique (hi _) hz
    simp [characteristic,bit,hm] at eq
  · simp at he

theorem path {i X l p} {T : BitTree} (hi : computes i X (characteristic (code '' T.val)))
    (hp : p ∈ keep i X l) : BinaryTrees.IsPath T p := by
  intro k
  by_contra h
  have hn : code (initial p k) ∉ code '' T.val := by
    rintro ⟨s,hs,he⟩
    exact h (BinaryTrees.code_injective he ▸ hs)
  have hz : 0 ∈ phi i X (code (initial p k)) := by
    have hh := hi (code (initial p k))
    simpa [characteristic,bit,hn] using hh
  obtain ⟨n,hk,hb⟩ := capture (a := fun n => finite (xs X n)) hz k
    (by intro n j hj; simp [finite,xs,initial,hj,full])
  exact hp n ((bad_iff ..).mpr (Or.inl ⟨k,hk,hb⟩))

theorem cons_iff (i X l e p) :
    p ∈ keep i X (e::l) ↔ p ∈ keep i X l ∧ e ∉ jump (join (asSet p) X) := by
  constructor
  · intro hp
    constructor
    · intro n hn
      apply hp n
      rw [bad_iff] at hn ⊢
      exact hn.imp_right fun ⟨j,hj,h⟩ => ⟨j,List.mem_cons_of_mem _ hj,h⟩
    · intro he
      obtain ⟨y,hy⟩ := Part.dom_iff_mem.mp (show (phi e (join (asSet p) X) e).Dom from he)
      obtain ⟨n,_,hb⟩ := capture (a := fun n => mix (initial p n) (xs X n)) hy 0
        (by intro n j hj; rw [mix_eq,ite_eq_left (by omega)])
      exact hp n ((bad_iff ..).mpr (Or.inr ⟨e,by simp,y,hb⟩))
  · rintro ⟨hp,he⟩ n hn
    rcases (bad_iff ..).mp hn with h|⟨j,hj,y,h⟩
    · exact hp n ((bad_iff ..).mpr (.inl h))
    rcases List.mem_cons.mp hj with rfl|hj
    · apply he
      apply Part.dom_iff_mem.mpr
      refine ⟨y,(mem_eval_iff ..).mpr ⟨n,lift_bound h le_rfl ?_⟩⟩
      intro k v
      rw [mix_eq]
      split <;> simp
    · exact hp n ((bad_iff ..).mpr (.inr ⟨j,hj,y,h⟩))

theorem jumpMono {A B} (h : turingLE A B) : turingLE (jump A) (jump B) := by
  obtain ⟨d,hd⟩ := h
  obtain ⟨s,hs,he⟩ := OraclePrograms.substitution
  obtain ⟨u,hu⟩ := C03_02.diagonalIndex
  obtain ⟨f,hf,_,h⟩ := C03_02.freezeInput
  obtain ⟨e,he'⟩ := (G.ask (G.pr (hf.comp (.const (s d u)) Primrec.id)) :
    Generated _).uniform
  refine ⟨e,fun x => ?_⟩
  have hx : f (s d u) x ∈ jump B ↔ x ∈ jump A := by
    change (phi _ B _).Dom ↔ (phi x A x).Dom
    rw [h,he d u B A hd,hu]
  rw [he']
  by_cases hy : x ∈ jump A
  · simp [characteristic,bit,hy,hx.mpr hy]
  · simp [characteristic,bit,hy,mt hx.mp hy]


/-- At stage e we try adding e to the list of required divergences. -/
def question (q : ℕ → ℕ) (i e : ℕ) (l : List ℕ) := q (pairT i (encode (e::l)))

def record (q : ℕ → ℕ) (Y : Set ℕ) (i : ℕ) : ℕ → List ℕ
  | 0 => []
  | e+1 =>
    let l := record q Y i e
    if characteristic Y (question q i e l) = 0 then e::l else l

theorem question_pr {α : Type} [Primcodable α] {q : ℕ → ℕ} (hq : Primrec q)
    {i e : α → ℕ} {l : α → List ℕ} (hi : Primrec i) (he : Primrec e) (hl : Primrec l) :
    Primrec fun a => question q (i a) (e a) (l a) :=
  hq.comp (pairT_pr.comp hi (Primrec.encode.comp (Primrec.list_cons.comp he hl)))

theorem program {q : ℕ → ℕ} (hq : Primrec q) :
    ∃ f : ℕ → ℕ, Primrec f ∧ ∀ i Y e, phi (f i) Y e =
      Part.some (characteristic Y (question q i e (record q Y i e))) := by
  let b := fun z => encode (if sndT z = 0 then
    fstT (fstT z) :: readList ℕ (sndT (fstT z)) else readList ℕ (sndT (fstT z)))
  have hb : Primrec b := by
    have l := (read_pr ℕ).comp (sndT_pr.comp fstT_pr)
    exact Primrec.encode.comp (Primrec.ite (Primrec.eq.comp sndT_pr (.const 0))
      (Primrec.list_cons.comp (fstT_pr.comp fstT_pr) l) l)
  have hstep := (G.pr hb).comp ((G.pr sndT_pr).pair
    (G.pr (question_pr hq fstT_pr (fstT_pr.comp sndT_pr)
      ((read_pr ℕ).comp (sndT_pr.comp sndT_pr)))).ask)
  have hr := G.iter (encode ([] : List ℕ)) (fun Y i e => encode (record q Y i e)) _
    hstep (by intros; rfl) (by
      intro Y i e
      simp only [b,Machine.left,Machine.right,read_enc,record])
  have hg := ((G.pr (question_pr hq (fstT_pr.comp fstT_pr) (sndT_pr.comp fstT_pr)
    ((read_pr ℕ).comp sndT_pr))).comp ((G.pr Primrec.id).pair hr)).ask
  unfold G at hg
  obtain ⟨f,hf,h⟩ := hg.uniform.parameters
  exact ⟨f,hf,by intro i Y e; simpa using h i Y e⟩

theorem relativeLowBasis : Expected.relativeLowBasis := by
  classical
  obtain ⟨q,hq,hdec⟩ := decideEmpty
  obtain ⟨f,hf,hprog⟩ := program hq
  refine ⟨f,hf.to_comp,?_⟩
  intro X T i hinf hi
  let L := record q (jump X) i
  let C := fun n => keep i X (L n)
  have step (n) : L (n+1) = if characteristic (jump X) (question q i n (L n)) = 0
      then n :: L n else L n := by unfold L; rw [record]
  have testEq (n) : question q i n (L n) ∈ jump X ↔
      ¬ (keep i X (n :: L n)).Nonempty :=
    (hdec X _).trans (empty_iff ..)
  have nested (n) : C (n+1) ⊆ C n := by
    unfold C
    rw [step]
    split
    · exact fun p hp => ((cons_iff ..).mp hp).1
    · exact Set.Subset.rfl
  have ne (n) : (C n).Nonempty := by
    induction n with
    | zero => exact start hinf hi
    | succ n ih =>
      unfold C
      rw [step]
      by_cases h : question q i n (L n) ∈ jump X
      · simpa [characteristic,bit,h] using (show (keep i X (L n)).Nonempty from ih)
      · simpa [characteristic,bit,h] using not_not.mp (mt (testEq n).mpr h)
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    C nested ne (keep_closed ..).isCompact (fun _ => keep_closed ..)
  have hall := Set.mem_iInter.mp hp
  have calcJump : computes (f i) (jump X) (characteristic (jump (join (asSet p) X))) := by
    intro n
    rw [hprog]
    have hn : p ∈ keep i X (L (n+1)) := hall _
    rw [step] at hn
    change characteristic _ n ∈ Part.some (characteristic (jump X) (question q i n (L n)))
    by_cases h : question q i n (L n) ∈ jump X
    · have hj : n ∈ jump (join (asSet p) X) := by
        by_contra hh
        exact (testEq n).mp h ⟨p,(cons_iff ..).mpr ⟨hall n,hh⟩⟩
      simp [characteristic,bit,h,hj]
    · have hkeep : p ∈ keep i X (n::L n) := by simpa [characteristic,bit,h] using hn
      have hj := ((cons_iff ..).mp hkeep).2
      simp [characteristic,bit,h,hj]
  exact ⟨p,path hi (hall 0),calcJump,⟨f i,calcJump⟩,jumpMono (leJoinRight ..)⟩

end
end PC2D1.FND05.D01_03
