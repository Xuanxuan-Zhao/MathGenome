import Mathlib.Basic.Finite.Sum
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND02.ClassLos
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.ScottRepresentatives
import Batteries.Tactic.OpenPrivate

open FirstOrder FirstOrder.Language
universe w
namespace JointFoundations.FND02
open Core Core.ClassRec
open private extSet power memReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
open private cut realEval from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Omega
open private HierarchyProof.app HierarchyProof.appReal from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.C01_05
namespace Los
variable {M : Type w} [Nonempty M] {E : M → M → Prop} {I U : M}
local notation "v0" => none
local notation "v1" => some none
local notation "v2" => some (some none)

def Large (E : M → M → Prop) (U : M) (P : M → Prop) :=
  ∃ a, E a U ∧ ∀ i, E i a → P i

def CutOn (E : M → M → Prop) (I : M) (P : M → Prop) :=
  ∃ a, ∀ i, E i a ↔ E i I ∧ P i

variable {P Q : M → Prop} (H : modelsZF E) (u : Core.powerUltrafilter E I U)
omit [Nonempty M] in
include u in
theorem mono (h : Large E U P) (imp : ∀ i, E i I → P i → Q i) : Large E U Q := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,ha,fun i hi => imp i (u.1.1.1 a ha i hi) (h i hi)⟩

omit [Nonempty M] in
include u in
theorem testIff (d : CutOn E I P) : Scott.test E I U P ↔ Large E U P := by
  obtain ⟨a,ha⟩ := d
  constructor
  · rintro ⟨b,hb,h⟩
    exact ⟨b,hb,fun i hi => ((h i).mp hi).2⟩
  · rintro ⟨b,hb,h⟩
    exact ⟨a,u.1.1.2.2.1 b a hb (fun i hi => ((ha i).mp hi).1)
      (fun i hi => (ha i).mpr ⟨u.1.1.1 b hb i hi,h i hi⟩),ha⟩

omit [Nonempty M] in
include u in
theorem meet (h : Large E U P) (k : Large E U Q) : Large E U (fun i => P i ∧ Q i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  obtain ⟨c,hc,e⟩ := u.1.1.2.2.2 a b ha hb
  exact ⟨c,hc,fun i hi => ⟨h i ((e i).mp hi).1,k i ((e i).mp hi).2⟩⟩

omit [Nonempty M] in
include u in
theorem point (h : Large E U P) : ∃ i, P i := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨i,hi⟩ := u.1.2 a ha
  exact ⟨i,h i hi⟩

include H u in
theorem negative (d : CutOn E I P) (h : ¬ Large E U P) : Large E U (fun i => ¬ P i) := by
  obtain ⟨a,ha⟩ := d
  by_contra hn
  let F := fun b => ∃ c, E c U ∧ ∀ i, E i c → E i a → E i b
  obtain ⟨p,hp⟩ := power H I
  obtain ⟨B,hB⟩ := cut H p F
    (Core.bex (some 0) (Core.univ ((Core.mem v0 v1).imp
      ((Core.mem v0 (some (some (some 1)))).imp (Core.mem v0 v2)))))
    (Scott.params U a) (by
      intro b
      let _ := interpret E
      simp only [satisfies, Core.satisfies, Core.bex, existClause, univClause,
        Formula.realize_inf, Formula.realize_imp, memReal, Option.elim]
      rfl)
  simp_rw [hp] at hB
  have sub : Core.boolSubset E U B := fun b hb =>
    (hB b).mpr ⟨u.1.1.1 b hb,b,hb,fun _ hi _ => hi⟩
  have good : properPowerFilter E I B := by
    refine ⟨⟨fun b hb => ((hB b).mp hb).1,sub I u.1.1.2.1,?_,?_⟩,?_⟩
    · intro b c hb hc le
      obtain ⟨_,z,hz,hz'⟩ := (hB b).mp hb
      exact (hB c).mpr ⟨hc,z,hz,fun i hi ia => le i (hz' i hi ia)⟩
    · intro b c hb hc
      obtain ⟨sb,x,hx,l⟩ := (hB b).mp hb
      obtain ⟨_,y,hy,r⟩ := (hB c).mp hc
      obtain ⟨z,hz,e⟩ := u.1.1.2.2.2 x y hx hy
      obtain ⟨t,ht⟩ := cut H b (fun i => E i c) (Core.mem v0 (some (0 : Fin 1)))
        (fun _ => c) (fun _ => Iff.rfl)
      exact ⟨t,(hB t).mpr ⟨fun i hi => sb i ((ht i).mp hi).1,z,hz,fun i hi ia =>
        (ht i).mpr ⟨l i ((e i).mp hi).1 ia,r i ((e i).mp hi).2 ia⟩⟩,ht⟩
    · intro b hb
      obtain ⟨_,c,hc,l⟩ := (hB b).mp hb
      by_contra he
      exact hn ⟨c,hc,fun i hi pi => he ⟨i,l i hi ((ha i).mpr ⟨u.1.1.1 c hc i hi,pi⟩)⟩⟩
  have ab := (hB a).mpr ⟨fun i hi => ((ha i).mp hi).1,I,u.1.1.2.1,fun _ _ hi => hi⟩
  rw [u.2 B good sub] at ab
  exact h ⟨a,ab,fun i hi => ((ha i).mp hi).2⟩

variable {k : ℕ}
local notation "up3" x:max => some (some (some x))
open HierarchyProof

private def fiber (p : Rel k) : Rel (k+1) :=
  Core.univ ((Core.mem v0 v1).iff (Core.mem v0 (up3 0) ⊓
    HierarchyProof.app p (fun j => up3 j.succ) v2 v0))

private theorem fiberReal (p : Rel k) (v : Fin k → M) (b i y : M) :
    instanceRel E (fiber p) (Fin.cons b v) i y ↔
      ∀ x, E x y ↔ E x b ∧ instanceRel E p v i x := by
  let _ := interpret E
  simp only [instanceRel, Core.satisfies, fiber, univClause, Formula.realize_iff,
    Formula.realize_inf, memReal, HierarchyProof.appReal, Function.comp_def, Option.elim,
    Fin.cons_zero, Fin.cons_succ]

variable (ac : Core.satisfies E Core.choiceAx default)
include H ac in
theorem chooseGraph (p : Rel k) (v : Fin k → M)
    (total : ∀ i, E i I → ∃ y, instanceRel E p v i y) :
    ∃ f, graphOn E f I ∧ ∀ i, E i I → ∀ y, graphValue E f i y → instanceRel E p v i y := by
  -- Collection uses Replacement on the least witness ranks.
  obtain ⟨b,hb⟩ := collectionScheme E H p v I total
  have uniq (i : M) (_ : E i I) : ∃! y, instanceRel E (fiber p) (Fin.cons b v) i y := by
    obtain ⟨y,hy⟩ := cut H b (instanceRel E p v i)
      (HierarchyProof.app p (fun j => some j.succ) (some 0) v0)
      (Fin.cons i v) (by
        intro x
        let _ := interpret E
        unfold satisfies Core.satisfies
        rw [HierarchyProof.appReal]
        simp only [Function.comp_def, Option.elim, Fin.cons_zero, Fin.cons_succ])
    exact ⟨y,(fiberReal p v b i y).mpr hy,fun z hz =>
      extSet H fun x => ((fiberReal p v b i z).mp hz x).trans (hy x).symm⟩
  obtain ⟨A,hA,e⟩ := (exactGraph E H (fiber p) (Fin.cons b v) I uniq).exists
  have spec (i y : M) (h : graphValue E A i y) :=
    (fiberReal p v b i y).mp ((e i y).mp h).2
  obtain ⟨f,hf,w⟩ := (choiceSemantics E).mp ac I A ⟨hA,by
    intro i hi y hy
    obtain ⟨x,hx⟩ := hb i hi
    exact ⟨x,(spec i y hy x).mpr hx⟩⟩
  refine ⟨f,hf,?_⟩
  intro i hi x hx
  obtain ⟨y,hy⟩ := (hA.1.2 i hi).exists
  obtain ⟨z,hz,hz'⟩ := w i hi y hy
  rw [(hf.1.2 i hi).unique hx hz']
  exact ((spec i y hy z).mp hz).2

variable {α : Type} [Finite α]
noncomputable def coord (e : α ≃ Fin k) (p : Form (Option α)) : Rel k :=
  Formula.iExs α (Formula.iInf (fun j : α =>
    Core.eval (.inl (some (some (e j)))) (.inl v1) (.inr j)) ⊓
    Formula.relabel (fun j => j.elim (.inl v0) Sum.inr) p)

theorem coordReal (e : α ≃ Fin k) (p : Form (Option α)) (f v : α → M)
    (i y : M) (hi : E i I) (hf : ∀ j, graphOn E (f j) I)
    (hv : ∀ j, graphValue E (f j) i (v j)) :
    instanceRel E (coord e p) (f ∘ e.symm) i y ↔ truth E p (fun j => j.elim y v) := by
  let _ := interpret E
  unfold instanceRel Core.satisfies coord truth
  simp only [Formula.realize_iExs, Formula.realize_inf, Formula.realize_iInf, realEval,
    Formula.realize_relabel, Function.comp_def, Sum.elim_inl, Sum.elim_inr, Option.elim,
    Equiv.symm_apply_apply]
  have he : (fun j : Option α => Sum.elim (fun j : Option (Option (Fin k)) =>
      j.elim y (fun t => t.elim i (f ∘ e.symm))) v (j.elim (.inl v0) Sum.inr)) =
      (fun j => j.elim y v) := by funext j; cases j <;> rfl
  constructor
  · rintro ⟨z,hz,h⟩
    have ez : z = v := funext fun j => ((hf j).1.2 i hi).unique (hz j) (hv j)
    subst z
    exact (congrArg (Formula.Realize p) he).mp h
  · intro h
    exact ⟨v,hv,(congrArg (Formula.Realize p) he).mpr h⟩

include H in
theorem separate (p : Form α) (f : α → M) (v : M → α → M)
    (hf : ∀ j, graphOn E (f j) I)
    (hv : ∀ i, E i I → ∀ j, graphValue E (f j) i (v i j)) :
    CutOn E I (fun i => truth E p (v i)) := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let q := coord e (Formula.relabel some p)
  obtain ⟨a,ha⟩ := (exactSubset E H (Core.exist q) (f ∘ e.symm) I).exists
  refine ⟨a,fun i => (ha i).trans (and_congr_right fun hi => ?_)⟩
  let _ := interpret E
  unfold satisfies Core.satisfies
  rw [existClause]
  have e' (y : M) : instanceRel E q (f ∘ e.symm) i y ↔ truth E p (v i) := by
    rw [coordReal e _ _ (v i) i y hi hf (hv i hi)]
    unfold truth
    rw [Formula.realize_relabel]
    rfl
  exact ⟨fun ⟨y,h⟩ => (e' y).mp h,fun h => ⟨Classical.arbitrary M,(e' _).mpr h⟩⟩

include H ac in
theorem counter (p : Form (Option α)) (f : α → M) (v : M → α → M)
    (hf : ∀ j, graphOn E (f j) I)
    (hv : ∀ i, E i I → ∀ j, graphValue E (f j) i (v i j)) :
    ∃ g, graphOn E g I ∧ ∀ i, E i I → ∀ y, graphValue E g i y →
      truth E p (fun j => j.elim y (v i)) → ∀ z, truth E p (fun j => j.elim z (v i)) := by
  obtain ⟨k,⟨e⟩⟩ := Finite.exists_equiv_fin α
  let q := p.imp (Formula.relabel some (Core.univ p))
  have real (i : M) (hi : E i I) (y : M) :
      instanceRel E (coord e q) (f ∘ e.symm) i y ↔
      (truth E p (fun j => j.elim y (v i)) → ∀ z, truth E p (fun j => j.elim z (v i))) := by
    rw [coordReal e _ _ (v i) i y hi hf (hv i hi)]
    let _ := interpret E
    unfold truth q
    rw [Formula.realize_imp, Formula.realize_relabel, univClause]
    rfl
  have total (i : M) (hi : E i I) : ∃ y, instanceRel E (coord e q) (f ∘ e.symm) i y := by
    simp_rw [real i hi]
    by_cases h : ∀ z, truth E p (fun j => j.elim z (v i))
    · exact ⟨Classical.arbitrary M,fun _ => h⟩
    obtain ⟨z,hz⟩ := not_forall.mp h
    exact ⟨z,fun hz' => (hz hz').elim⟩
  obtain ⟨g,hg,h⟩ := chooseGraph H ac _ _ total
  exact ⟨g,hg,fun i hi y hy => (real i hi y).mp (h i hi y hy)⟩


variable {n : ℕ}
def holds {N : Type w} (T : N → N → Prop) (p : L.BoundedFormula α n)
    (s : α → N) (b : Fin n → N) : Prop :=
  let _ := interpret T
  p.Realize s b

omit [Nonempty M] [Finite α] in
theorem asForm (p : L.BoundedFormula α n) (v : α → M) (b : Fin n → M) :
    truth E p.toFormula (Sum.elim v b) ↔ holds E p v b := by
  let _ := interpret E
  unfold truth holds
  rw [BoundedFormula.realize_toFormula]
  rfl

private def slot : α ⊕ Fin (n+1) → Option (α ⊕ Fin n) :=
  Sum.elim (some ∘ Sum.inl) (Fin.lastCases none (fun j => some (.inr j)))

omit [Nonempty M] [Finite α] in
theorem bodyReal (p : L.BoundedFormula α (n+1)) (v : α → M) (b : Fin n → M) (y : M) :
    truth E (Formula.relabel slot p.toFormula)
      (fun j => j.elim y (Sum.elim v b)) ↔ holds E p v (Fin.snoc b y) := by
  rw [← asForm]
  let _ := interpret E
  unfold truth
  rw [Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  cases j with
  | inl => rfl
  | inr j =>
    cases j using Fin.lastCases <;> simp [slot]

abbrev D (S : M → M → Prop) := {a : M // ∃ f, S f a}
abbrev edge {S : M → M → Prop} (T : M → M → Prop) (a b : D S) := T a.val b.val
variable {R S T : M → M → Prop} (l : Scott.laws E I U R S T)

structure Rep {β : Type} (E : M → M → Prop) (I : M) (S : M → M → Prop)
    (s : β → D S) (f : β → M) (v : M → β → M) : Prop where
  sc : ∀ j, S (f j) (s j).val
  val : ∀ i, E i I → ∀ j, graphValue E (f j) i (v i j)

variable {s : α → D S} {f : α → M} {v : M → α → M}
  {b : Fin n → D S} {g : Fin n → M} {z : M → Fin n → M}

omit [Finite α] [Nonempty M] in
include l in
theorem graphs (a : Rep E I S s f v) (j : α) : graphOn E (f j) I :=
  ((l.1 _ _).mp (a.sc j)).1

omit [Finite α] [Nonempty M] in
theorem combine (a : Rep E I S s f v) (c : Rep E I S b g z) :
    Rep E I S (Sum.elim s b) (Sum.elim f g) (fun i => Sum.elim (v i) (z i)) :=
  ⟨Sum.rec (fun j => a.sc j) (fun j => c.sc j),
    fun i hi => Sum.rec (fun j => a.val i hi j) (fun j => c.val i hi j)⟩

include H l in
theorem sepBound (p : L.BoundedFormula α n) (a : Rep E I S s f v) (c : Rep E I S b g z) :
    CutOn E I (fun i => holds E p (v i) (z i)) := by
  obtain ⟨t,ht⟩ := separate H p.toFormula _ _ (graphs l (combine a c)) (combine a c).val
  exact ⟨t,fun i => (ht i).trans (and_congr_right' (asForm p _ _))⟩

omit [Finite α] [Nonempty M] in
theorem extend (c : Rep E I S b g z) {A : D S} {h : M} {y : M → M}
    (hs : S h A.val) (hy : ∀ i, E i I → graphValue E h i (y i)) :
    Rep E I S (Fin.snoc b A) (Fin.snoc g h) (fun i => Fin.snoc (z i) (y i)) := by
  constructor
  · intro j
    cases j using Fin.lastCases <;> simp [hs,c.sc]
  · intro i hi j
    cases j using Fin.lastCases <;> simp [hy i hi,c.val i hi]

theorem values {h : M} (hg : graphOn E h I) :
    ∃ y : M → M, ∀ i, E i I → graphValue E h i (y i) := by
  have ex (i : M) : ∃ x, E i I → graphValue E h i x := by
    by_cases hi : E i I
    · obtain ⟨x,hx⟩ := (hg.1.2 i hi).exists
      exact ⟨x,fun _ => hx⟩
    exact ⟨Classical.arbitrary M,fun h => (hi h).elim⟩
  exact Classical.axiomOfChoice ex


omit [Nonempty M] in
theorem testCongr (h : ∀ i, E i I → (P i ↔ Q i)) :
    Scott.test E I U P ↔ Scott.test E I U Q :=
  exists_congr fun _ => and_congr_right' (forall_congr' fun i =>
    iff_congr Iff.rfl (and_congr_right (h i)))

include H u l in
theorem atoms (a : Rep E I S s f v) (x y : α) :
    (s x = s y ↔ Large E U (fun i => v i x = v i y)) ∧
    (edge T (s x) (s y) ↔ Large E U (fun i => E (v i x) (v i y))) := by
  obtain ⟨eqv,memv⟩ := l.2.2.2.2.1 _ _ _ _ (a.sc x) (a.sc y)
  have unique (i : M) (hi : E i I) (j : α) {t : M} (ht : graphValue E (f j) i t) :=
    ((graphs l a j).1.2 i hi).unique ht (a.val i hi j)
  constructor
  · rw [← Subtype.val_inj,eqv]
    refine Iff.trans ?_ (testIff u (separate H (Core.eq x y) f v (graphs l a) a.val))
    apply testCongr
    intro i hi
    constructor
    · rintro ⟨t,hx,hy⟩
      exact (unique i hi x hx).symm.trans (unique i hi y hy)
    · intro e
      exact ⟨v i x,a.val i hi x,e.symm ▸ a.val i hi y⟩
  · unfold edge
    rw [memv]
    refine Iff.trans ?_ (testIff u (separate H (Core.mem x y) f v (graphs l a) a.val))
    apply testCongr
    intro i hi
    constructor
    · rintro ⟨t,r,hx,hy,h⟩
      rwa [unique i hi x hx,unique i hi y hy] at h
    · exact fun h => ⟨_,_,a.val i hi x,a.val i hi y,h⟩

private def index (t : L.Term α) : α :=
  match t with
  | .var j => j
  | .func r _ => nomatch r

omit [Nonempty M] [Finite α] in
private theorem termIndex {N : Type w} [L.Structure N] (t : L.Term α) (d : α → N) :
    t.realize d = d (index t) := by
  cases t with
  | var => rfl
  | func r => exact nomatch r

include H u in
theorem implication (d : CutOn E I P) :
    (Large E U P → Large E U Q) ↔ Large E U (fun i => P i → Q i) := by
  constructor
  · intro h
    by_cases hp : Large E U P
    · exact mono u (h hp) fun _ _ q _ => q
    exact mono u (negative H u d hp) fun _ _ np p => (np p).elim
  · exact fun h hp => mono u (meet u h hp) fun _ _ e => e.1 e.2


include H u ac l in
theorem transfer (p : L.BoundedFormula α n) (a : Rep E I S s f v) (c : Rep E I S b g z) :
    holds (edge T) p s b ↔ Large E U (fun i => holds E p (v i) (z i)) := by
  let _ := interpret E
  let _ := interpret (edge (S := S) T)
  induction p with
  | falsum =>
    exact ⟨fun h => False.elim h, fun h => (point u h).choose_spec⟩
  | equal t r =>
    change t.realize (Sum.elim s b) = r.realize (Sum.elim s b) ↔
      Large E U (fun i => t.realize (Sum.elim (v i) (z i)) = r.realize (Sum.elim (v i) (z i)))
    simp only [termIndex]
    exact (atoms H u l (combine a c) (index t) (index r)).1
  | rel r ts =>
    let j := Fin.cast r.down.symm 0
    let k := Fin.cast r.down.symm 1
    change edge T ((ts j).realize (Sum.elim s b)) ((ts k).realize (Sum.elim s b)) ↔
      Large E U (fun i => E ((ts j).realize (Sum.elim (v i) (z i)))
        ((ts k).realize (Sum.elim (v i) (z i))))
    simp only [termIndex]
    exact (atoms H u l (combine a c) (index (ts j)) (index (ts k))).2
  | imp p q ih iq =>
    exact (imp_congr (ih c) (iq c)).trans (implication H u (sepBound H l p a c))
  | @all n p ih =>
    change (∀ A : D S, holds (edge T) p s (Fin.snoc b A)) ↔
      Large E U (fun i => ∀ y, holds E p (v i) (Fin.snoc (z i) y))
    constructor
    · intro h
      obtain ⟨k,hk,w⟩ := counter H ac (Formula.relabel slot p.toFormula) _ _
        (graphs l (combine a c)) (combine a c).val
      obtain ⟨A,hA⟩ := (l.2.1 k hk).exists
      let B : D S := ⟨A,k,hA⟩
      obtain ⟨y,hy⟩ := values hk
      apply mono u ((ih (extend c (A := B) hA hy)).mp (h B))
      intro i hi ht t
      exact (bodyReal p _ _ t).mp (w i hi _ (hy i hi) ((bodyReal p _ _ _).mpr ht) t)
    · intro h A
      obtain ⟨k,hk⟩ := A.property
      obtain ⟨y,hy⟩ := values (((l.1 _ _).mp hk).1)
      exact (ih (extend c (A := A) hk hy)).mpr (mono u h fun i _ hi => hi (y i))


include H u ac l in
theorem formula (p : Form α) (a : Rep E I S s f v) :
    truth (edge T) p s ↔ Scott.test E I U (fun i => truth E p (v i)) := by
  rw [testIff u (separate H p f v (graphs l a) a.val)]
  have c : Rep E I S (default : Fin 0 → D S) default (fun _ => default) :=
    ⟨fun j => j.elim0,fun _ _ j => j.elim0⟩
  exact transfer H u ac l p a c

end Los

theorem classLos : Specs.JointFoundations.FND02.classLos_type.{w} := by
  intro M _ E Z I U u R S T l
  have H : modelsZF E := fun σ h => Z σ ((memZFC σ).mpr (.inr h))
  have ac := Z _ ((memZFC _).mpr (.inl rfl))
  constructor
  · intro n p f s v hs hv
    exact Los.formula H u ac l p (s := s) (f := f) (v := v) ⟨hs,hv⟩
  · intro a b h
    let _ : Nonempty (Los.D S) := ⟨a⟩
    apply (extensionalitySemantics (Los.edge (S := S) T)).mp _ a b h
    have emp : Los.Rep E I S (default : Empty → Los.D S) default (fun _ => default) :=
      ⟨fun j => (nomatch j),fun _ _ j => nomatch j⟩
    apply (Los.formula H u ac l Core.extensionalityAx emp).mpr
    exact ⟨I,u.1.1.2.1,fun _ => ⟨fun hi => ⟨hi,H _ ((memZF _).mpr (.inl rfl))⟩,And.left⟩⟩

end JointFoundations.FND02

