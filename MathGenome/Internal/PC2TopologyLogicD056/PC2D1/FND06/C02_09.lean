import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.C02_09
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.C02_06

namespace PC2D1.FND06.C02_09
open FND05.SequenceTrees Analytic TopologicalSpace Set C02_01
open scoped Classical
universe u
variable {X : Type u}

theorem basis_exists (X : Type u) [TopologicalSpace X] [PolishSpace X] :
    ∃ b : ℕ → Set X, BasisList b := by
  obtain ⟨b,h⟩ := ((countable_countableBasis X).insert ∅).exists_eq_range
    (insert_nonempty _ _)
  exact ⟨b,h.symm⟩

section
variable {Y : Type u} [MeasurableSpace Y]

private theorem allM {ι : Type} [Countable ι] {P : Y → ι → Prop}
    (h : ∀ i, MeasurableSet {y | P y i}) : MeasurableSet {y | ∀ i, P y i} := by
  rw [ofPred_forall]
  exact MeasurableSet.iInter h

private theorem exM {ι : Type} [Countable ι] {P : Y → ι → Prop}
    (h : ∀ i, MeasurableSet {y | P y i}) : MeasurableSet {y | ∃ i, P y i} := by
  rw [ofPred_exists]
  exact MeasurableSet.iUnion h

private theorem andM {P Q : Y → Prop} (h : MeasurableSet {y | P y})
    (g : MeasurableSet {y | Q y}) : MeasurableSet {y | P y ∧ Q y} := h.inter g

private theorem orM {P Q : Y → Prop} (h : MeasurableSet {y | P y})
    (g : MeasurableSet {y | Q y}) : MeasurableSet {y | P y ∨ Q y} := h.union g

private theorem impM {P Q : Y → Prop} (h : MeasurableSet {y | P y})
    (g : MeasurableSet {y | Q y}) : MeasurableSet {y | P y → Q y} := by
  simp_rw [imp_iff_not_or]
  exact h.compl.union g

private theorem iffM {P Q : Y → Prop} (h : MeasurableSet {y | P y})
    (g : MeasurableSet {y | Q y}) : MeasurableSet {y | P y ↔ Q y} := by
  simp_rw [iff_iff_implies_and_implies]
  exact (impM h g).inter (impM g h)

private theorem branchM {f : Y → ℕ} (hf : Measurable f) (i : ℕ) :
    MeasurableSet {y | branches (f y) i} :=
  hf (Set.to_countable {k | branches k i}).measurableSet

end

theorem validity : coanalytic valid := by
  let D : Set (LabelTree × (ℕ → LabelTree)) :=
    {p | p.2 0 = p.1 ∧ ∀ n, child (p.2 (n+1)) (p.2 n)}
  have hd : MeasurableSet D := by
    unfold D
    refine andM (measurableSet_eq_fun (by fun_prop) (by fun_prop)) (allM fun n => ?_)
    unfold child
    refine exM fun i => andM (branchM ?_ i) (measurableSet_eq_fun ?_ ?_)
    · fun_prop
    · fun_prop
    · fun_prop
  have e : validᶜ = Prod.fst '' D := by
    ext c
    change ¬ Acc child c ↔ _
    rw [not_acc_iff_exists_descending_chain]
    constructor
    · rintro ⟨f,h⟩
      exact ⟨(c,f),h,rfl⟩
    · rintro ⟨⟨c,f⟩,h,rfl⟩
      exact ⟨f,h⟩
  change analytic validᶜ
  rw [e]
  exact analytic_projection (analytic_of_borel hd)

section
variable [TopologicalSpace X] [PolishSpace X] {b : ℕ → Set X}

private theorem basic_open (hb : BasisList b) (n : ℕ) : IsOpen (b n) := by
  have h : b n ∈ range b := ⟨n,rfl⟩
  unfold BasisList at hb
  rw [hb] at h
  rcases h with h | h
  · rw [h]
    exact isOpen_empty
  · exact (isBasis_countableBasis X).isOpen h

private theorem analytic_test (hb : BasisList b) (v : Bool) : analytic (test b v) := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let D : Set ((LabelTree × X) × Assignment) :=
    {p | checks b p.1.2 p.1.1 p.2 ∧ (p.2 []).1 = true ∧ (p.2 []).2 = v}
  have e : test b v = Prod.fst '' D := by
    ext p
    constructor
    · rintro ⟨a,h⟩
      exact ⟨(p,a),h,rfl⟩
    · rintro ⟨⟨p,a⟩,h,rfl⟩
      exact ⟨a,h⟩
  rw [e]
  apply analytic_projection
  apply analytic_of_borel
  unfold D checks
  refine andM (allM fun s => impM ?_ (andM (allM fun i => impM (branchM ?_ i) ?_)
    (iffM ?_ (orM (andM ?_ (exM fun i => ?_))
      (orM (andM ?_ ?_) (exM fun n => andM ?_ ?_)))))) (andM ?_ ?_)
  all_goals first
    | exact measurableSet_eq_fun (by fun_prop) measurable_const
    | exact (measurableSet_eq_fun (by fun_prop) measurable_const).compl
    | fun_prop
    | exact ((basic_open hb _).measurableSet).preimage (measurable_snd.comp measurable_fst)
end

private def sub (c : LabelTree) (i : ℕ) : LabelTree := fun s => c (i :: s)

private def graft {α : Type} (k : α) (f : ℕ → Word ℕ → α) : Word ℕ → α
  | [] => k
  | i :: s => f i s

variable {c : LabelTree} {b : ℕ → Set X} {A : Set X}

private theorem hasEval (hc : Acc child c) (b : ℕ → Set X) (x : X) :
    ∃ a, checks b x c a ∧ (a []).1 = true := by
  induction hc with
  | intro c _ ih =>
    have aux (i : ℕ) : ∃ a, checks b x (sub c i) a ∧
        (branches (c []) i → (a []).1 = true) := by
      by_cases hi : branches (c []) i
      · obtain ⟨a,h,t⟩ := ih (sub c i) ⟨i,hi,rfl⟩
        exact ⟨a,h,fun _ => t⟩
      · exact ⟨fun _ => (false,false), by simp [checks], by simp [hi]⟩
    choose a ha ht using aux
    let P := (c [] = 0 ∧ ∃ i, (a i []).2 = true) ∨
      (c [] = 1 ∧ ¬ (a 0 []).2 = true) ∨ ∃ n, c [] = n + 2 ∧ x ∈ b n
    refine ⟨graft (true, decide P) a, ?_, rfl⟩
    rintro (_ | ⟨i,s⟩) h
    · exact ⟨ht, show decide P = true ↔ P from decide_eq_true_iff⟩
    · exact ha i s h

private def Correct (b : ℕ → Set X) (c : LabelTree) (A : Set X) : Prop :=
  ∀ x a, checks b x c a → (a []).1 = true → ((a []).2 = true ↔ x ∈ A)

private theorem correct_leaf {n : ℕ} (h : c [] = n + 2) : Correct b c (b n) := by
  intro x a ha ht
  simpa [h] using (ha [] ht).2

private theorem correct_compl (h : c [] = 1) (hc : Correct b (sub c 0) A) :
    Correct b c Aᶜ := by
  intro x a ha ht
  have e := hc x (fun s => a (0 :: s)) (fun s => ha (0 :: s))
    ((ha [] ht).1 0 (Or.inr ⟨h,rfl⟩))
  simpa [h,e] using (ha [] ht).2

private theorem correct_union {S : ℕ → Set X} (h : c [] = 0)
    (hc : ∀ i, Correct b (sub c i) (S i)) : Correct b c (⋃ i, S i) := by
  intro x a ha ht
  have e (i : ℕ) : (a [i]).2 = true ↔ x ∈ S i :=
    hc i x (fun s => a (i :: s)) (fun s => ha (i :: s))
      ((ha [] ht).1 i (Or.inl h))
  simpa [h,e] using (ha [] ht).2

private theorem correct_exists [TopologicalSpace X] [PolishSpace X] (hb : BasisList b)
    (hc : Acc child c) : ∃ A, @MeasurableSet X (borel X) A ∧ Correct b c A := by
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  induction hc with
  | intro c _ ih =>
    match h : c [] with
    | 0 =>
      choose S hm hs using fun i => ih (sub c i) ⟨i,Or.inl h,rfl⟩
      exact ⟨_,MeasurableSet.iUnion hm,correct_union h hs⟩
    | 1 =>
      obtain ⟨A,hm,hs⟩ := ih (sub c 0) ⟨0,Or.inr ⟨h,rfl⟩,rfl⟩
      exact ⟨_,hm.compl,correct_compl h hs⟩
    | n+2 => exact ⟨_,(basic_open hb n).measurableSet,correct_leaf h⟩

private theorem decode_eq (hc : c ∈ valid) (h : Correct b c A) : decode b c = A := by
  ext x
  constructor
  · rintro ⟨a,ha,ht,hv⟩
    exact (h x a ha ht).mp hv
  · intro hx
    obtain ⟨a,ha,ht⟩ := hasEval hc b x
    exact ⟨a,ha,ht,(h x a ha ht).mpr hx⟩

theorem membership [TopologicalSpace X] [PolishSpace X] (b : ℕ → Set X) (hb : BasisList b) :
    analytic (test b true) ∧ analytic (test b false) ∧ coanalytic (test b false)ᶜ ∧
    ∀ c ∈ valid, ∀ x, x ∈ decode b c ↔ (c,x) ∈ (test b false)ᶜ := by
  refine ⟨analytic_test hb true,analytic_test hb false,?_,?_⟩
  · change analytic (test b false)ᶜᶜ
    rw [compl_compl]
    exact analytic_test hb false
  intro c hc x
  obtain ⟨A,_,h⟩ := correct_exists hb hc
  rw [decode_eq hc h]
  constructor
  · rintro hx ⟨a,ha,ht,hv⟩
    have e := (h x a ha ht).mpr hx
    simp [e] at hv
  · intro hx
    obtain ⟨a,ha,ht⟩ := hasEval hc b x
    apply (h x a ha ht).mp
    by_contra hn
    exact hx ⟨a,ha,ht,by simpa using hn⟩

private theorem graft_valid (k : ℕ) (f : ℕ → LabelTree)
    (h : ∀ i, branches k i → f i ∈ valid) : graft k f ∈ valid := by
  apply Acc.intro
  rintro _ ⟨i,hi,rfl⟩
  exact h i hi

private def Represents (b : ℕ → Set X) (A : Set X) : Prop :=
  ∃ c ∈ valid, Correct b c A

private theorem leaf_rep (b : ℕ → Set X) (n : ℕ) : Represents b (b n) :=
  ⟨graft (n+2) (fun _ _ => 0), graft_valid _ _ (by simp [branches]), correct_leaf rfl⟩

private theorem compl_rep (h : Represents b A) : Represents b Aᶜ := by
  obtain ⟨c,hc,he⟩ := h
  exact ⟨graft 1 (fun _ => c), graft_valid _ _ (fun _ _ => hc), correct_compl rfl he⟩

private theorem union_rep {S : ℕ → Set X} (h : ∀ i, Represents b (S i)) :
    Represents b (⋃ i, S i) := by
  unfold Represents at h
  choose f hf he using h
  exact ⟨graft 0 f, graft_valid _ _ (fun i _ => hf i), correct_union rfl he⟩

theorem exhaustion [TopologicalSpace X] [PolishSpace X] (b : ℕ → Set X) (hb : BasisList b)
    (A : Set X) : @MeasurableSet X (borel X) A ↔ ∃ c ∈ valid, decode b c = A := by
  constructor
  · intro hm
    have base (t : Set X) (ht : t ∈ insert ∅ (countableBasis X)) : Represents b t := by
      rw [← show range b = insert ∅ (countableBasis X) from hb] at ht
      obtain ⟨n,rfl⟩ := ht
      exact leaf_rep b n
    rw [(isBasis_countableBasis X).borel_eq_generateFrom] at hm
    obtain ⟨c,hc,he⟩ := MeasurableSpace.generateFrom_induction (countableBasis X)
      (fun s _ => Represents b s) (fun t ht _ => base t (Or.inr ht))
      (base ∅ (Or.inl rfl)) (fun _ _ => compl_rep) (fun _ _ => union_rep) A hm
    exact ⟨c,hc,decode_eq hc he⟩
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨S,hm,he⟩ := correct_exists hb hc
    rwa [decode_eq hc he]

end PC2D1.FND06.C02_09
