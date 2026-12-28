import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.D07_01
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.FiniteLogic
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND03.C01_01

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure
open Specs.JointFoundations.FND03
universe u v w z
namespace JointFoundations.FND03
noncomputable section
open scoped Classical
variable {L : Language.{u,v}} {m n q : ℕ}

private theorem rankRelabel {α β : Type} {k : ℕ} (g : α → β ⊕ Fin k)
    (p : L.BoundedFormula α n) :
    quantifierRank_value (p.relabel g) = quantifierRank_value p := by
  induction p with
  | falsum | equal | rel => rfl
  | imp p r ih jh => rw [BoundedFormula.relabel_imp, quantifierRank_value,
      quantifierRank_value, ih, jh]
  | all p ih => rw [BoundedFormula.relabel_all, quantifierRank_value,
      quantifierRank_value, ih]

private theorem rankNot {α : Type} (p : L.BoundedFormula α n) :
    quantifierRank_value p.not = quantifierRank_value p := by
  change max (quantifierRank_value p) 0 = _
  exact max_eq_left (Nat.zero_le _)

private def projectLast (p : TupleFormula L (m+1)) : TupleFormula L m :=
  (BoundedFormula.relabel (Fin.snoc (fun i : Fin m => Sum.inl i) (Sum.inr (0 : Fin 1))) p).ex

private theorem projectRank (p : TupleFormula L (m+1)) :
    quantifierRank_value (projectLast p) = quantifierRank_value p + 1 := by
  unfold projectLast BoundedFormula.ex
  rw [rankNot, quantifierRank_value, rankNot, rankRelabel]

variable {M : Type w} [L.Structure M] {N : Type z} [L.Structure N]

private theorem projectTruth (p : TupleFormula L (m+1)) (a : Fin m → M) :
    (projectLast p).Realize a ↔ ∃ x, p.Realize (Fin.snoc a x) := by
  unfold projectLast Formula.Realize
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro x
  rw [BoundedFormula.realize_relabel]
  apply iff_of_eq
  congr 1
  · funext i
    cases i using Fin.lastCases <;> simp
    exact Fin.snoc_last (n := 0) (α := fun _ => M) x default
  · exact Subsingleton.elim _ _

private def conjunction {I : Type v} (f : I → TupleFormula L m) :
    List I → TupleFormula L m
  | [] => ⊤
  | i :: l => f i ⊓ conjunction f l

private theorem conjRank {I : Type v} (f : I → TupleFormula L m)
    (h : ∀ i, quantifierRank_value (f i) ≤ q) (l : List I) :
    quantifierRank_value (conjunction f l) ≤ q := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    change quantifierRank_value ((f i).imp (conjunction f l).not).not ≤ _
    rw [rankNot, quantifierRank_value, rankNot]
    exact max_le (h i) ih

private theorem conjTruth {I : Type v} (f : I → TupleFormula L m)
    (l : List I) (a : Fin m → M) :
    (conjunction f l).Realize a ↔ ∀ i ∈ l, (f i).Realize a := by
  induction l with
  | nil => simp [conjunction, Formula.Realize]
  | cons i l ih =>
    rw [conjunction, Formula.realize_inf, ih]
    simp

private def diagram {I : Type v} [Finite I] (f : I → TupleFormula L m) (s : Set I) :=
  letI := Fintype.ofFinite I
  conjunction (fun i => if i ∈ s then f i else (f i).not) Finset.univ.toList

private theorem diagramRank {I : Type v} [Finite I] (f : I → TupleFormula L m)
    (h : ∀ i, quantifierRank_value (f i) ≤ q) (s : Set I) :
    quantifierRank_value (diagram f s) ≤ q := by
  apply conjRank
  intro i
  split
  · exact h i
  · rw [rankNot]; exact h i

private def record {I : Type v} (f : I → TupleFormula L m) (a : Fin m → M) : Set I :=
  {i | (f i).Realize a}

private theorem diagramTruth {I : Type v} [Finite I] (f : I → TupleFormula L m)
    (s : Set I) (a : Fin m → M) :
    (diagram f s).Realize a ↔ s = record f a := by
  unfold diagram
  rw [conjTruth, Set.ext_iff]
  simp only [Finset.mem_toList, Finset.mem_univ, true_implies, record, Set.mem_ofPred_eq]
  apply forall_congr'
  intro i
  split <;> simp_all [Formula.realize_not]

variable [L.IsRelational] [Finite (Σ n, L.Relations n)]
  [Finite M] [Nonempty M] [Finite N] [Nonempty N]

private theorem initial {a : Fin m → M} {b : Fin m → N}
    (h : efWin_value L q a b) : tuplePartialIso_value L a b := by
  induction q generalizing m with
  | zero => exact h
  | succ q ih =>
    rw [efWin_value] at h
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨y, hy⟩ := h.1 x
    have e := ih hy
    constructor
    · intro i j
      simpa using e.1 i.castSucc j.castSucc
    · intro k R f
      simpa [Function.comp_def] using e.2 R (Fin.castSucc ∘ f)

omit [Finite (Σ n, L.Relations n)] in
private theorem varTerm {α : Type} (t : L.Term α) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨i,rfl⟩
  | func f ts => exact isEmptyElim f

private theorem snocComp {X : Type w} (g : Fin n → Fin m) (c : Fin m → X) (d : X) :
    Fin.snoc c d ∘ Fin.snoc (Fin.castSucc ∘ g) (Fin.last m) = Fin.snoc (c ∘ g) d := by
  funext j
  cases j using Fin.lastCases <;> simp

private theorem gameTruth {α : Type} (p : L.BoundedFormula α n)
    {a : Fin m → M} {b : Fin m → N} (h : efWin_value L q a b)
    (hr : quantifierRank_value p ≤ q) (f : α → Fin m) (g : Fin n → Fin m) :
    p.Realize (a ∘ f) (a ∘ g) ↔ p.Realize (b ∘ f) (b ∘ g) := by
  induction p generalizing q m with
  | falsum => exact Iff.rfl
  | equal t r =>
    obtain ⟨i,rfl⟩ := varTerm t
    obtain ⟨j,rfl⟩ := varTerm r
    cases i <;> cases j <;> exact (initial h).1 _ _
  | rel R ts =>
    choose i hi using fun j => varTerm (ts j)
    rw [funext hi]
    simp only [BoundedFormula.Realize, Term.realize]
    have e : ∀ j, Sum.elim (a ∘ f) (a ∘ g) (i j) = a (Sum.elim f g (i j)) := by
      intro j
      cases i j <;> rfl
    have d : ∀ j, Sum.elim (b ∘ f) (b ∘ g) (i j) = b (Sum.elim f g (i j)) := by
      intro j
      cases i j <;> rfl
    rw [funext e, funext d]
    exact (initial h).2 R (Sum.elim f g ∘ i)
  | imp p r ih jh =>
    rw [quantifierRank_value, max_le_iff] at hr
    exact imp_congr (ih h hr.1 f g) (jh h hr.2 f g)
  | all p ih =>
    rw [quantifierRank_value] at hr
    cases q with
    | zero => omega
    | succ q =>
      rw [efWin_value] at h
      have step (x : M) (y : N)
          (e : efWin_value L q (Fin.snoc a x) (Fin.snoc b y)) :
          p.Realize (a ∘ f) (Fin.snoc (a ∘ g) x) ↔
          p.Realize (b ∘ f) (Fin.snoc (b ∘ g) y) := by
        have r := ih e (Nat.le_of_succ_le_succ hr) (Fin.castSucc ∘ f)
          (Fin.snoc (Fin.castSucc ∘ g) (Fin.last m))
        rw [snocComp, snocComp] at r
        simpa [Function.comp_def] using r
      constructor
      · intro H y
        obtain ⟨x,e⟩ := h.2 y
        exact (step x y e).mp (H x)
      · intro H x
        obtain ⟨y,e⟩ := h.1 x
        exact (step x y e).mpr (H y)

private theorem winAgree {a : Fin m → M} {b : Fin m → N}
    (h : efWin_value L q a b) (p : TupleFormula L m) (hr : quantifierRank_value p ≤ q) :
    p.Realize a ↔ p.Realize b := by
  have r := gameTruth p h hr id Fin.elim0
  rw [show a ∘ (Fin.elim0 : Fin 0 → Fin m) = default from Subsingleton.elim _ _,
    show b ∘ (Fin.elim0 : Fin 0 → Fin m) = default from Subsingleton.elim _ _] at r
  exact r

private abbrev AtomIndex (L : Language.{u,v}) (m : ℕ) :=
  (Fin m × Fin m) ⊕ (Σ R : (Σ k, L.Relations k), Fin R.1 → Fin m)

private def atom : AtomIndex L m → TupleFormula L m
  | .inl (i,j) => .equal (.var (.inl i)) (.var (.inl j))
  | .inr ⟨⟨_,R⟩,f⟩ => .rel R (fun i => .var (.inl (f i)))

/-- The tests at a successor rank ask, for each possible pattern of answers
at the preceding rank, whether some one-point extension realizes it.
Impossible patterns simply contribute uniformly false tests. -/
private theorem tests (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (q m : ℕ) :
    ∃ (I : Type v) (_ : Finite I) (f : I → TupleFormula L m),
      (∀ i, quantifierRank_value (f i) ≤ q) ∧
      ∀ {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
        {N : Type z} [L.Structure N] [Finite N] [Nonempty N]
        (a : Fin m → M) (b : Fin m → N),
        record f a = record f b → efWin_value L q a b := by
  let _ := Fintype.ofFinite (Σ k, L.Relations k)
  induction q generalizing m with
  | zero =>
    refine ⟨AtomIndex L m, by unfold AtomIndex; infer_instance, atom, ?_, ?_⟩
    · rintro (⟨i,j⟩ | ⟨⟨k,R⟩,f⟩) <;> exact le_rfl
    · intro M _ _ _ N _ _ _ a b e
      rw [efWin_value]
      constructor
      · intro i j
        exact Set.ext_iff.mp e (.inl (i,j))
      · intro k R f
        exact Set.ext_iff.mp e (.inr ⟨⟨k,R⟩,f⟩)
  | succ q ih =>
    obtain ⟨I,inst,f,hr,hw⟩ := ih (m+1)
    let g := fun s : Set I => projectLast (diagram f s)
    let _ := Fintype.ofFinite I
    refine ⟨AtomIndex L m ⊕ Set I, by unfold AtomIndex; infer_instance, Sum.elim atom g, ?_, ?_⟩
    · rintro (i | s)
      · rcases i with (⟨i,j⟩ | ⟨⟨k,R⟩,t⟩) <;> exact Nat.zero_le _
      · change quantifierRank_value (projectLast (diagram f s)) ≤ q + 1
        rw [projectRank]
        exact Nat.succ_le_succ (diagramRank f hr s)
    · intro M _ _ _ N _ _ _ a b e
      have matchSet (s : Set I) :
          (∃ x, s = record f (Fin.snoc a x)) ↔ (∃ y, s = record f (Fin.snoc b y)) := by
        have r : (g s).Realize a ↔ (g s).Realize b := Set.ext_iff.mp e (.inr s)
        simpa only [g, projectTruth, diagramTruth] using r
      rw [efWin_value]
      constructor
      · intro x
        obtain ⟨y,hy⟩ := (matchSet (record f (Fin.snoc a x))).mp ⟨x,rfl⟩
        exact ⟨y,hw _ _ hy⟩
      · intro y
        obtain ⟨x,hx⟩ := (matchSet (record f (Fin.snoc b y))).mpr ⟨y,rfl⟩
        exact ⟨x,hw _ _ hx.symm⟩

private theorem typeEq {a : Fin m → M} {b : Fin m → N} :
    rankType_value L q a = rankType_value L q b ↔
      ∀ p : TupleFormula L m, quantifierRank_value p ≤ q → (p.Realize a ↔ p.Realize b) := by
  rw [Set.ext_iff]
  constructor
  · intro h p hr
    exact ⟨fun ha => ((h p).mp ⟨hr,ha⟩).2, fun hb => ((h p).mpr ⟨hr,hb⟩).2⟩
  · intro h p
    exact ⟨fun ⟨hr,ha⟩ => ⟨hr,(h p hr).mp ha⟩, fun ⟨hr,hb⟩ => ⟨hr,(h p hr).mpr hb⟩⟩

theorem efWin_iff (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M]
    {N : Type z} [L.Structure N] [Finite N] [Nonempty N]
    (q : ℕ) {m : ℕ} (a : Fin m → M) (b : Fin m → N) :
    efWin L q a b ↔ ∀ p : TupleFormula L m, quantifierRank p ≤ q →
      (p.Realize a ↔ p.Realize b) := by
  refine ⟨fun h => winAgree h, fun h => ?_⟩
  obtain ⟨I,_,f,hr,hw⟩ := tests.{u,v,w,z} L q m
  exact hw a b (Set.ext fun i => h (f i) (hr i))

theorem characteristicFormula (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    {M : Type w} [L.Structure M] [Finite M] [Nonempty M] (q : ℕ) {m : ℕ} (a : Fin m → M) :
    ∃ p : TupleFormula L m, quantifierRank p ≤ q ∧
      ∀ {N : Type z} [L.Structure N] [Finite N] [Nonempty N] (b : Fin m → N),
        p.Realize b ↔ rankType L q a = rankType L q b := by
  obtain ⟨I,inst,f,hr,hw⟩ := tests.{u,v,w,z} L q m
  refine ⟨diagram f (record f a), diagramRank f hr _, ?_⟩
  intro N _ _ _ b
  rw [diagramTruth, rankType, rankType, typeEq]
  exact ⟨fun e => winAgree (hw a b e), fun h => Set.ext fun i => h _ (hr i)⟩

theorem finiteRankTypes (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)] (q m : ℕ) :
    Set.Finite {t : Set (TupleFormula L m) |
      ∃ (M : Type w) (_ : L.Structure M) (_ : Finite M) (_ : Nonempty M)
        (a : Fin m → M), rankType L q a = t} := by
  obtain ⟨I,_,f,hr,hw⟩ := tests.{u,v,w,w} L q m
  apply Set.Finite.of_injOn (f := fun t => f ⁻¹' t) (Set.mapsTo_univ _ _) _ (Set.finite_univ)
  rintro _ ⟨M,s,fin,ne,a,rfl⟩ _ ⟨N,t,fin',ne',b,rfl⟩ e
  apply typeEq.mpr
  apply winAgree
  apply hw
  ext i
  have r := Set.ext_iff.mp e i
  exact ⟨fun ha => (r.mp ⟨hr i,ha⟩).2, fun hb => (r.mpr ⟨hr i,hb⟩).2⟩

theorem efWin_sentences (L : Language.{u,v}) [L.IsRelational] [Finite (Σ n, L.Relations n)]
    (M : Type w) [L.Structure M] [Finite M] [Nonempty M]
    (N : Type z) [L.Structure N] [Finite N] [Nonempty N] (q : ℕ) :
    efWin L q (Fin.elim0 : Fin 0 → M) (Fin.elim0 : Fin 0 → N) ↔
      ∀ p : L.Sentence, quantifierRank p ≤ q → (M ⊨ p ↔ N ⊨ p) := by
  rw [efWin_iff]
  constructor
  · intro H p hp
    have r := H (Formula.relabel (Empty.elim : Empty → Fin 0) p)
      (by unfold quantifierRank Formula.relabel; rw [rankRelabel]; exact hp)
    rw [Formula.realize_relabel, Formula.realize_relabel,
      show (Fin.elim0 : Fin 0 → M) ∘ (Empty.elim : Empty → Fin 0) = default from Subsingleton.elim _ _,
      show (Fin.elim0 : Fin 0 → N) ∘ (Empty.elim : Empty → Fin 0) = default from Subsingleton.elim _ _] at r
    exact r
  · intro H p hp
    have r := H (Formula.relabel (Fin.elim0 : Fin 0 → Empty) p)
      (by unfold quantifierRank Formula.relabel; rw [rankRelabel]; exact hp)
    unfold Sentence.Realize at r
    rw [Formula.realize_relabel, Formula.realize_relabel,
      show (default : Empty → M) ∘ (Fin.elim0 : Fin 0 → Empty) = Fin.elim0 from Subsingleton.elim _ _,
      show (default : Empty → N) ∘ (Fin.elim0 : Fin 0 → Empty) = Fin.elim0 from Subsingleton.elim _ _] at r
    exact r

end
end JointFoundations.FND03
