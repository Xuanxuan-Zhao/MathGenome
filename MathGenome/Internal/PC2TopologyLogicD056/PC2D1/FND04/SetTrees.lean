import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.SetTrees

universe u
namespace PC2D1.FND04.SetTrees
open SetFamilies
noncomputable section
variable {A : ZFSet.{u}} {B : Family A}

theorem word_mem (w : Word B) (i : ℕ) (e : extend B) :
    ZFSet.pair (i : Ordinal.{u}).toZFSet e.val ∈ wordCode B w ↔ w[i]? = some e := by
  rw [wordCode, ZFSet.mem_range, List.getElem?_eq_some_iff]
  constructor
  · rintro ⟨j, h⟩
    obtain ⟨hj, he⟩ := ZFSet.pair_inj.mp h
    have hij : j.val = i := Nat.cast_injective (Ordinal.toZFSet_injective hj)
    subst i
    exact ⟨j.isLt, Subtype.ext he⟩
  · rintro ⟨hi, rfl⟩
    exact ⟨⟨i,hi⟩, rfl⟩

theorem word_inj (B : Family A) : Function.Injective (wordCode B) := by
  intro v w h
  apply List.ext_getElem?
  intro i
  have eq : ∀ e, v[i]? = some e ↔ w[i]? = some e := by
    intro e
    rw [← word_mem, ← word_mem, h]
  cases hv : v[i]? with
  | some e => exact ((eq e).mp hv).symm
  | none =>
    cases hw : w[i]? with
    | none => rfl
    | some e => exact absurd ((eq e).mpr hw) (by simp [hv])

theorem code_mem (t : Tree B) (w : Word B) (a : A) :
    ZFSet.pair (wordCode B w) a.val ∈ code B t ↔ t.val w a := by
  rw [code, ZFSet.mem_range]
  constructor
  · rintro ⟨⟨⟨v,c⟩,hc⟩,h⟩
    obtain ⟨hw,ha⟩ := ZFSet.pair_inj.mp h
    have : v = w := word_inj B hw
    have : c = a := Subtype.ext ha
    subst v c
    exact hc
  · exact fun h => ⟨⟨(w,a),h⟩,rfl⟩

theorem encoding (B : Family A) : Function.Bijective (encode B) := by
  constructor
  · intro t s h
    have he : code B t = code B s := congrArg Subtype.val h
    apply Subtype.ext
    funext w a
    exact propext (by rw [← code_mem, ← code_mem, he])
  · intro z
    obtain ⟨t,h⟩ := ZFSet.mem_range.mp z.property
    exact ⟨t, Subtype.ext h⟩

theorem coding : Expected.coding.{u} :=
  fun B => ⟨word_inj B, encoding B, code_mem⟩

theorem parent (t : Tree B) (v w : Word B) :
    Node t.val (v ++ w) → Node t.val v := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w e ih =>
    rw [← List.append_assoc]
    intro h
    obtain ⟨a,ha,_⟩ := (t.property.edges _ _).mp h
    exact ih ⟨a,ha⟩

theorem subtree_wf (B : Family A) : WellFounded (Subtree B) := by
  constructor
  intro t
  have aux : ∀ v : Word B, ∀ s : Tree B,
      (∀ w c, s.val w c ↔ t.val (v ++ w) c) → Acc (Subtree B) s := by
    intro v
    induction v using t.property.wf.induction with
    | h v ih =>
      intro s hs
      constructor
      rintro r ⟨a,_,b,hb⟩
      let e := tag B a b
      have hr : ∀ w c, r.val w c ↔ t.val ((v ++ [e]) ++ w) c := by
        intro w c
        rw [hb, hs, List.append_assoc]
        rfl
      obtain ⟨c,hc⟩ := r.property.root
      apply ih (v ++ [e]) ⟨e,rfl,c,?_⟩ r hr
      simpa using (hr [] c).mp hc
  exact aux [] t (by simp)

theorem no_leaves (h : ∀ a, Nonempty ↥(B a)) : W B = ∅ := by
  ext z
  simp only [W, ZFSet.mem_range, ZFSet.notMem_empty, iff_false]
  rintro ⟨t,_⟩
  suffices ∀ v, ¬ Node t.val v from this [] t.property.root
  intro v
  induction v using t.property.wf.induction with
  | h v ih =>
    rintro ⟨a,ha⟩
    obtain ⟨b⟩ := h a
    have hn := (t.property.edges v (tag B a b)).mpr ⟨a,ha,b,rfl⟩
    exact ih _ ⟨_,rfl,hn⟩ hn

def joinGraph (p : Polynomial B (Tree B)) : Graph B
  | [], c => p.1 = c
  | e :: w, c => ∃ b, e = tag B p.1 b ∧ (p.2 b).val w c

variable (p : Polynomial B (Tree B))
theorem join_tag (b : B p.1) (w : Word B) (c : A) :
    joinGraph p (tag B p.1 b :: w) c ↔ (p.2 b).val w c := by
  constructor
  · rintro ⟨d,hd,hc⟩
    have he : ZFSet.pair p.1.val b.val = ZFSet.pair p.1.val d.val :=
      congrArg Subtype.val hd
    have : b = d := Subtype.ext (ZFSet.pair_inj.mp he).2
    subst d
    exact hc
  · exact fun h => ⟨b,rfl,h⟩

theorem join_acc (b : B p.1) (w : Word B) :
    Acc (Child (joinGraph p)) (tag B p.1 b :: w) := by
  induction w using (p.2 b).property.wf.induction with
  | h w ih =>
    constructor
    rintro v ⟨e,rfl,c,hc⟩
    exact ih (w ++ [e]) ⟨e,rfl,c,(join_tag p b _ c).mp hc⟩

theorem join_valid : Valid (joinGraph p) := by
  refine ⟨⟨p.1,rfl⟩,?_,?_,?_⟩
  · rintro (_|⟨e,w⟩) a c ha hc
    · exact Eq.trans (Eq.symm ha) hc
    obtain ⟨b,rfl,hb⟩ := ha
    exact (p.2 b).property.single w a c hb ((join_tag p b w c).mp hc)
  · rintro (_|⟨d,w⟩) e
    · constructor
      · rintro ⟨c,b,rfl,_⟩
        exact ⟨p.1,rfl,b,rfl⟩
      · rintro ⟨a,ha,b,rfl⟩
        change p.1 = a at ha
        subst a
        obtain ⟨c,hc⟩ := (p.2 b).property.root
        exact ⟨c,b,rfl,hc⟩
    · constructor
      · rintro ⟨c,b,rfl,hc⟩
        obtain ⟨a,ha,hs⟩ := ((p.2 b).property.edges w e).mp ⟨c,hc⟩
        exact ⟨a,⟨b,rfl,ha⟩,hs⟩
      · rintro ⟨a,⟨b,rfl,ha⟩,hs⟩
        obtain ⟨c,hc⟩ := ((p.2 b).property.edges w e).mpr ⟨a,ha,hs⟩
        exact ⟨c,b,rfl,hc⟩
  · constructor
    intro w
    constructor
    rintro v ⟨e,rfl,c,hc⟩
    cases w with
    | nil =>
      obtain ⟨b,rfl,_⟩ := hc
      exact join_acc p b []
    | cons d w =>
      obtain ⟨b,rfl,_⟩ := hc
      exact join_acc p b (w ++ [e])

def graft : Tree B := ⟨joinGraph p, join_valid p⟩

def branch (t : Tree B) {a : A} (ha : t.val [] a) (b : B a) : Tree B := by
  let e := tag B a b
  refine ⟨fun w => t.val (e :: w), ?_⟩
  refine ⟨(t.property.edges [] e).mpr ⟨a,ha,b,rfl⟩,
    fun w => t.property.single (e :: w), fun w => t.property.edges (e :: w), ?_⟩
  apply (InvImage.wf (List.cons e) t.property.wf).mono
  rintro v w ⟨d,rfl,hn⟩
  exact ⟨d,rfl,hn⟩

theorem graft_branch (t : Tree B) {a : A} (ha : t.val [] a) :
    graft ⟨a,branch t ha⟩ = t := by
  apply Subtype.ext
  funext w c
  apply propext
  cases w with
  | nil =>
    exact ⟨fun (h : a = c) => h ▸ ha, fun h => t.property.single [] a c ha h⟩
  | cons e w =>
    constructor
    · rintro ⟨b,rfl,h⟩
      exact h
    · intro hc
      have hn := parent t [e] w ⟨c,hc⟩
      obtain ⟨d,hd,b,he⟩ := (t.property.edges [] e).mp hn
      have : a = d := t.property.single [] a d ha hd
      subst d e
      exact ⟨b,rfl,hc⟩

theorem graft_bijective (B : Family A) : Function.Bijective (graft (B := B)) := by
  constructor
  · rintro ⟨a,f⟩ ⟨c,g⟩ h
    have hc : (graft (B := B) ⟨a,f⟩).val [] c := by rw [h]; exact rfl
    change a = c at hc
    subst c
    suffices f = g by rw [this]
    funext b
    apply Subtype.ext
    funext w d
    apply propext
    rw [← join_tag (B := B) ⟨a,f⟩ b w d, ← join_tag (B := B) ⟨a,g⟩ b w d]
    exact Iff.of_eq (congrArg (fun t : Tree B => t.val (tag B a b :: w) d) h)
  · intro t
    obtain ⟨a,ha⟩ := t.property.root
    exact ⟨⟨a,branch t ha⟩,graft_branch t ha⟩

def graftEquiv (B : Family A) : Polynomial B (Tree B) ≃ Tree B :=
  Equiv.ofBijective graft (graft_bijective B)

theorem trees : Expected.trees.{u} := by
  intro A B
  exact ⟨⟨graftEquiv B, fun p => ⟨rfl,join_tag p⟩⟩,subtree_wf B,no_leaves,parent⟩
end
end PC2D1.FND04.SetTrees
