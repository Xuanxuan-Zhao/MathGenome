import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C04_02
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.HenkinDecisions
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND05.C04_01

open FirstOrder FirstOrder.Language JointFoundations.FND03
namespace PC2D1.FND05.C04_02
open EffectiveSyntax HenkinDecisions Computable C04_01
universe u v w
variable {L : Language.{u,v}} {S : Signature L} {T : L.Theory} {d : ℕ → Bool}
set_option maxHeartbeats 800000

-- Realize the positive diagram by compactness. Decisions on negations force the reverse implication.
private theorem together (h : Completion S T d) :
    ∃ (M : Model T) (ρ : ℕ → M), ∀ p, d (form S p) = true ↔ p.Realize ρ := by
  classical
  let U : L[[ℕ]].Theory := {s | d (form S (Formula.equivSentence.symm s)) = true}
  have hu : U.IsSatisfiable := by
    apply Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr
    intro t ht
    obtain ⟨M,ρ,hm⟩ := h.2.2.1 (t.toList.map Formula.equivSentence.symm)
    let := constantsOn.structure ρ
    have : M ⊨ (t : L[[ℕ]].Theory) := by
      apply (Theory.model_iff _).mpr
      intro s hs
      exact (Formula.realize_equivSentence_symm M s ρ).mp
        ((hm _ (List.mem_map.mpr ⟨s,Finset.mem_toList.mpr hs,rfl⟩)).mp (ht hs))
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hu
  let := (L.lhomWithConstants ℕ).reduct N
  let ρ := fun i : ℕ => (L.con i : N)
  have pos (p : NamedFormula L) (hp : d (form S p) = true) : p.Realize ρ := by
    apply (Formula.realize_equivSentence N p).mp
    apply (Theory.model_iff _).mp N.is_model
    change d (form S (Formula.equivSentence.symm (Formula.equivSentence p))) = true
    simpa using hp
  have : N ⊨ T := by
    apply (Theory.model_iff _).mpr
    intro s hs
    obtain ⟨M,σ,hm⟩ := h.2.2.1 [asNamed s]
    have hn := (Theory.model_iff _).mp M.is_model s hs
    have e := pos (asNamed s) ((hm _ (by simp)).mpr (by
      rw [asNamed,Formula.realize_relabel,Unique.eq_default (σ ∘ _)]
      exact hn))
    rw [asNamed,Formula.realize_relabel,Unique.eq_default (ρ ∘ _)] at e
    exact e
  refine ⟨Theory.ModelType.of T N,ρ,fun p => ⟨pos p,fun hp => ?_⟩⟩
  by_contra hn
  obtain ⟨M,σ,hm⟩ := h.2.2.1 [p,p.not]
  exact Formula.realize_not.mp (pos p.not ((hm _ (by simp)).mpr
    (Formula.realize_not.mpr (fun e => hn ((hm p (by simp)).mpr e))))) hp

variable {M : Type w} [L.Structure M] [Nonempty M]

private theorem namedWitness (h : Completion S T d) (ρ : ℕ → M)
    (hr : ∀ p, d (form S p) = true ↔ p.Realize ρ)
    (p : L.BoundedFormula ℕ 1) (a : M) (ha : p.Realize ρ (fun _ => a)) :
    ∃ i, p.Realize ρ (fun _ => ρ i) := by
  have he : Formula.Realize p.ex ρ := by
    rw [Formula.Realize,BoundedFormula.realize_ex]
    refine ⟨a,?_⟩
    rwa [show (Fin.snoc default a : Fin 1 → M) = fun _ => a by
      funext i; cases i using Fin.lastCases with
      | last => rw [Fin.snoc_last]
      | cast j => exact Fin.elim0 j]
  obtain ⟨i,hi⟩ := h.2.2.2 p ((hr _).mpr he)
  exact ⟨i,(opening ρ i p).mp ((hr _).mp hi)⟩

-- The witness property gives closure under functions and the Tarski–Vaught test.
private theorem build (h : Completion S T d) (ρ : ℕ → M)
    (hr : ∀ p, d (form S p) = true ↔ p.Realize ρ)
    {D : Type} (g : D → ℕ) (inj : Function.Injective (ρ ∘ g))
    (onto : ∀ i, ∃ x, ρ (g x) = ρ i) :
    ∃ A : L.Structure D, letI := A; ∃ e : D ↪ₑ[L] M, ⇑e = ρ ∘ g := by
  let f := ρ ∘ g
  have closed {n} (r : L.Functions n) (x : Fin n → D) :
      ∃ y, f y = Structure.funMap r (f ∘ x) := by
    let p : L.BoundedFormula ℕ 1 := .equal (.var (.inr 0))
      (.func r fun i => .var (.inl (g (x i))))
    obtain ⟨i,hi⟩ := namedWitness h ρ hr p (Structure.funMap r (f ∘ x)) rfl
    obtain ⟨y,hy⟩ := onto i
    exact ⟨y,hy.trans hi⟩
  let A : L.Structure D :=
    { funMap := fun r x => (closed r x).choose
      RelMap := fun r x => Structure.RelMap r (f ∘ x) }
  let e : D ↪[L] M :=
    { toFun := f
      inj' := inj
      map_fun' := fun r x => (closed r x).choose_spec
      map_rel' := fun _ _ => Iff.rfl }
  suffices tv : ∀ (n : ℕ) (φ : L.BoundedFormula Empty (n+1)) (x : Fin n → D) (a : M),
      φ.Realize default (Fin.snoc (f ∘ x) a : _ → M) →
        ∃ b : D, φ.Realize default (Fin.snoc (f ∘ x) (f b) : _ → M) from
    ⟨A,e.toElementaryEmbedding tv,rfl⟩
  intro n φ x a ha
  let k : Empty ⊕ Fin (n+1) → ℕ ⊕ Fin 1 :=
    Sum.elim Empty.elim (Fin.snoc (fun i => Sum.inl (g (x i))) (Sum.inr 0))
  let p : L.BoundedFormula ℕ 1 := BoundedFormula.relabel k φ.toFormula
  have eq (b : M) : p.Realize ρ (fun _ => b) ↔
      φ.Realize default (Fin.snoc (f ∘ x) b : _ → M) := by
    unfold p
    rw [BoundedFormula.realize_relabel]
    let v := Sum.elim ρ ((fun _ : Fin 1 => b) ∘ Fin.castAdd 0) ∘ k
    have hv : v ∘ Sum.inr = (Fin.snoc (f ∘ x) b : _ → M) := by
      funext i
      cases i using Fin.lastCases <;> simp [v,k,f]
    have ht := φ.realize_toFormula v
    rw [hv,Unique.eq_default (v ∘ Sum.inl)] at ht
    exact (iff_of_eq (congrArg (BoundedFormula.Realize φ.toFormula v) (Subsingleton.elim _ _))).trans ht
  obtain ⟨i,hi⟩ := namedWitness h ρ hr p a ((eq _).mpr ha)
  obtain ⟨b,hb⟩ := onto i
  exact ⟨b, (eq _).mp (by change p.Realize ρ (fun _ => ρ (g b)); rwa [hb])⟩

private theorem minimum (P : ℕ × ℕ → Bool) (hp : Computable P)
    (hex : ∀ a, ∃ n, P (a,n) = true) :
    ∃ r : ℕ → ℕ, Computable r ∧ ∀ a, P (a,r a) = true ∧ ∀ n, P (a,n) = true → r a ≤ n := by
  obtain ⟨f,hf,e⟩ := ((ordinary P).mpr hp).find (fun _ => hex)
  exact ⟨f (), (ordinary _).mp (hf.eq (fun i a => by cases i; rfl)),e ()⟩

private theorem enumerate (p : ℕ → Bool) (hp : Computable p)
    (hu : ∀ a, ∃ n, a ≤ n ∧ p n = true) :
    ∃ g : ℕ → ℕ, Computable g ∧ StrictMono g ∧ ∀ n, p n = true ↔ ∃ i, g i = n := by
  obtain ⟨r,hr,e⟩ := minimum (fun z => decide (z.1 ≤ z.2) && p z.2)
    (Primrec.and.to_comp.comp Primrec.nat_le.decide.to_comp (hp.comp snd))
    (by simpa using hu)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at e
  let g := fun n : ℕ => Nat.rec (motive := fun _ => ℕ) (r 0) (fun _ m => r (m+1)) n
  have mono : StrictMono g := strictMono_nat_of_lt_succ fun i => (e (g i+1)).1.1
  refine ⟨g,Computable.nat_rec (h := fun _ z => r (z.2+1)) Computable.id (.const (r 0))
    (hr.comp (succ.comp (snd.comp snd))).to₂,mono,fun n => ⟨fun hn => ?_,?_⟩⟩
  · suffices aux : ∀ i, n ≤ g i → ∃ j, g j = n from aux n (mono.id_le n)
    intro i
    induction i with
    | zero => exact fun le => ⟨0,le_antisymm ((e 0).2 n ⟨Nat.zero_le _,hn⟩) le⟩
    | succ i ih =>
      intro le
      rcases le_or_gt n (g i) with hi | hi
      · exact ih hi
      exact ⟨i+1,le_antisymm ((e (g i+1)).2 n ⟨hi,hn⟩) le⟩
  · rintro ⟨i,rfl⟩
    cases i with
    | zero => exact (e 0).1.2
    | succ i => exact (e (g i+1)).1.2

omit [Nonempty M] in
private theorem indexing (ρ : ℕ → M) (E : ℕ × ℕ → Bool) (he : Computable E)
    (eq : ∀ x y, E (x,y) = true ↔ ρ x = ρ y) :
    ∃ (b : ℕ → Bool) (g : ℕ → ℕ), Computable b ∧ Computable g ∧
      ((∀ i : ℕ, b i = true) ∨ ∃ n, ∀ i, b i = true ↔ i < n) ∧
      Function.Injective (fun i : {i // b i = true} => ρ (g i.val)) ∧
      ∀ i, ∃ j : {i // b i = true}, ρ (g j.val) = ρ i := by
  classical
  obtain ⟨r,hr,er⟩ := minimum E he (fun a => ⟨a,(eq _ _).mpr rfl⟩)
  simp only [eq] at er
  have same {i j} (h : ρ i = ρ j) : r i = r j :=
    le_antisymm ((er i).2 _ (h.trans (er j).1)) ((er j).2 _ (h.symm.trans (er i).1))
  -- If the fixed points are bounded, extend them by an infinite tail for total search.
  -- The cut c removes that tail after enumeration.
  obtain ⟨c,hc,down,keep,unb⟩ : ∃ c : ℕ → Bool, Computable c ∧
      (∀ i j, i ≤ j → c j = true → c i = true) ∧
      (∀ i, r i = i → c i = true) ∧ ∀ a, ∃ i, a ≤ i ∧ (r i = i ∨ c i = false) := by
    by_cases h : ∀ a, ∃ i, a ≤ i ∧ r i = i
    · exact ⟨fun _ => true,.const _,fun _ _ _ _ => rfl,fun _ _ => rfl,by simpa⟩
    push Not at h
    obtain ⟨n,hn⟩ := h
    refine ⟨fun i => decide (i < n),Primrec.nat_lt.decide.to_comp.comp .id (.const _),
      ?_,?_,fun a => ⟨max a n,le_max_left _ _,.inr (by simp)⟩⟩
    · simp only [decide_eq_true_eq]; exact fun _ _ => lt_of_le_of_lt
    · exact fun i hi => decide_eq_true (lt_of_not_ge fun h => hn i h hi)
  obtain ⟨g,hg,mono,eg⟩ := enumerate (fun i => (r i == i) || !(c i))
    (Primrec.or.to_comp.comp (Primrec.beq.to_comp.comp hr .id) (Primrec.not.to_comp.comp hc))
    (by simpa using unb)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at eg
  let b := c ∘ g
  have fixed (i : {i // b i = true}) : r (g i.val) = g i.val :=
    ((eg _).mpr ⟨_,rfl⟩).resolve_right (by rw [show c (g i.val) = true from i.property]; decide)
  refine ⟨b,g,hc.comp hg,hg,?_,fun i j h => Subtype.ext (mono.injective
    ((fixed i).symm.trans ((same h).trans (fixed j)))),fun i => ?_⟩
  · by_cases h : ∀ i, b i = true
    · exact .inl h
    · have ex : ∃ i, b i ≠ true := not_forall.mp h
      exact .inr ⟨Nat.find ex, fun i => ⟨fun hi => lt_of_not_ge fun le =>
        Nat.find_spec ex (down _ _ (mono.monotone le) hi),
        fun hi => Classical.byContradiction fun hh => Nat.find_min ex hi hh⟩⟩
  · have fx := same (er i).1.symm
    obtain ⟨j,hj⟩ := (eg _).mp (.inl fx)
    exact ⟨⟨j,show c (g j) = true by rw [hj]; exact keep _ fx⟩,
      (congrArg ρ hj).trans (er i).1.symm⟩

private theorem renameCode {α β : Type} (S : Signature L) (u : α → ℕ) (v : β → ℕ)
    (k : ℕ → ℕ) (f : α → β) (h : ∀ i, k (u i) = v (f i)) (p : L.Formula α) :
    edit (free ∘ k) bound (fc S u p) = fc S v (p.relabel f) := by
  unfold Formula.relabel
  apply edit_fc
  rintro n (i|i) <;> simp [vc,BoundedFormula.relabelAux,h]

private theorem renameComp {k : ℕ → ℕ} (hk : Computable k) :
    Computable (edit (free ∘ k) bound) :=
  (edit_comp (A := Unit) (f := fun _ => free ∘ k) (g := fun _ => bound)
    (free_comp.comp (hk.comp snd)).to₂ (bound_comp.comp snd).to₂).comp (.const ()) .id

private theorem diagramComp (S : Signature L) (B : Presentation.Model L)
    (hb : Computable B.test) {g : ℕ → ℕ} (hg : Computable g) (hd : Computable d)
    (truth : letI := B.interp; ∀ p : L.Formula B.domain,
      d (form S (p.relabel (g ∘ Subtype.val))) = true ↔ p.Realize id) :
    Computable (Oracle.bit (Presentation.elementary S B)) := by
  let := B.interp
  obtain ⟨i,hi⟩ := B.inhabited
  let ret : ℕ → B.domain := fun j => if h : B.test j = true then ⟨j,h⟩ else ⟨i,hi⟩
  let r := Subtype.val ∘ ret
  have cr : Computable r := (Computable.cond hb Computable.id (.const i)).of_eq fun j => by
    simp only [r,Function.comp_apply,ret,Bool.cond_eq_ite]
    split <;> rfl
  obtain ⟨_,valid,_,_,cv,_,_,ev,_⟩ := tests S
  -- A valid formula uses only domain names iff retracting its names preserves the code.
  have check (c) : valid c = true ∧ edit (free ∘ r) bound c = c ↔
      ∃ p : L.Formula B.domain, fc S Subtype.val p = c := by
    rw [ev]
    constructor
    · rintro ⟨⟨p,rfl⟩,he⟩
      exact ⟨p.relabel ret,(renameCode S id Subtype.val r ret (fun _ => rfl) p).symm.trans he⟩
    · rintro ⟨p,rfl⟩
      refine ⟨⟨p.relabel Subtype.val,?_⟩,?_⟩
      · unfold form
        rw [← renameCode S Subtype.val id id Subtype.val (fun _ => rfl) p]
        exact edit_same S _ _
      · have e := renameCode S Subtype.val Subtype.val r id
          (fun j : B.domain => by simp [r,ret,j.property]) p
        exact e.trans ((renameCode S Subtype.val Subtype.val id id
          (fun _ => rfl) p).symm.trans (edit_same S _ _))
  refine (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp cv (Primrec.beq.to_comp.comp (renameComp cr) .id))
    (hd.comp (renameComp hg))).of_eq fun c => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,Oracle.bit,decide_eq_true_eq]
  constructor
  · rintro ⟨hc,hp⟩
    obtain ⟨p,rfl⟩ := (check c).mp hc
    rw [renameCode S Subtype.val id g (g ∘ Subtype.val) (fun _ => rfl)] at hp
    exact ⟨p,rfl,by simp,(truth p).mp hp⟩
  · rintro ⟨p,rfl,_,hp⟩
    refine ⟨(check _).mpr ⟨p,rfl⟩,?_⟩
    change d (edit (free ∘ g) bound (fc S Subtype.val p)) = true
    rw [renameCode S Subtype.val id g (g ∘ Subtype.val) (fun _ => rfl)]
    exact (truth p).mpr hp

theorem effectiveCompleteness : effectiveCompletenessSpec.{u,v} := by
  intro L S T hc ht
  obtain ⟨d,h⟩ := (decisions S T hc ht).2
  obtain ⟨M,ρ,hr⟩ := together h
  let E := fun z : ℕ × ℕ => d (node 5 (free z.1) (free z.2))
  have he : Computable E := h.1.comp (node_pr.to_comp.comp
    ((Computable.const 5).pair ((free_comp.comp fst).pair (free_comp.comp snd))))
  have eq (x y) : E (x,y) = true ↔ ρ x = ρ y :=
    (hr ((Term.var x).equal (.var y))).trans Formula.realize_equal
  obtain ⟨b,g,hb,hg,shape,inj,onto⟩ := indexing ρ E he eq
  obtain ⟨A,e,ee⟩ := build h ρ hr (fun i : {i // b i = true} => g i.val) inj onto
  obtain ⟨j,_⟩ := onto 0
  let B : Presentation.Model L := ⟨b,⟨j.val,j.property⟩,A⟩
  refine ⟨B,shape,hb,(e.theory_model_iff T).mpr M.is_model,diagramComp S B hb hg h.1 ?_⟩
  intro p
  rw [hr,Formula.realize_relabel]
  have ht' := e.map_formula p id
  rw [ee] at ht'
  exact ht'

end PC2D1.FND05.C04_02
