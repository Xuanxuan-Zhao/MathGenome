import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Infinitary
namespace PC2D1.FND06.Infinitary
open PermutationSpace
universe u v w
namespace Realization
abbrev Model := @PC2D1.FND06.Infinitary.Model.{u,v,w}
abbrev Term := @PC2D1.FND06.Infinitary.Term.{v}
abbrev Formula := @PC2D1.FND06.Infinitary.Formula.{u,v}
abbrev Sat := @PC2D1.FND06.Infinitary.Sat.{u,v,w}
end Realization

variable {R : Type u} {F : Type v} {a : R → ℕ} {b : F → ℕ}
  {D : Type w} {n : ℕ}


private theorem atTuple {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {h : X → (Fin n → ℕ) → Y} {t : X → Fin n → ℕ}
    (hh : Measurable h) (ht : ∀ i, Measurable fun x => t x i) :
    Measurable fun x => h x (t x) := by
  have e : Measurable (fun p : X × (Fin n → ℕ) => h p.1 p.2) :=
    measurable_from_prod_countable_left fun i => hh.eval
  exact e.comp (measurable_id.prodMk (measurable_pi_iff.mpr ht))

theorem measurable_eval (a : R → ℕ) (x : Fin n → ℕ) (t : Term b n) :
    Measurable fun M : Model a b ℕ => eval M x t := by
  induction t with
  | var => simp only [eval]; exact measurable_const
  | app f ts ih =>
    simp only [eval]
    exact atTuple (h := fun M : Model a b ℕ => M.2 f)
      (t := fun M i => eval M x (ts i)) measurable_snd.eval ih

theorem truthBorel (a : R → ℕ) (b : F → ℕ) [Countable R] [Countable F]
    {n} (p : Formula a b n) (x : Fin n → ℕ) :
    MeasurableSet {M : Model a b ℕ | Sat M p x} := by
  rw [measurableSet_setOfPred]
  induction p with
  | top => simp only [Sat]; exact measurable_const
  | eq s t =>
    simp only [Sat]
    exact measurableSet_setOfPred.mp (measurableSet_eq_fun
      (measurable_eval a x s) (measurable_eval a x t))
  | rel r ts =>
    simp only [Sat]
    exact (atTuple (h := fun M : Model a b ℕ => M.1 r)
      (t := fun M i => eval M x (ts i)) measurable_fst.eval
      (fun i => measurable_eval a x (ts i))).eq_const true
  | neg p ih => simp only [Sat]; exact (ih x).not
  | conj ps ih => simp only [Sat]; exact Measurable.forall fun i => ih i x
  | all k p ih => simp only [Sat]; exact Measurable.forall fun y => ih (Fin.append y x)
  | one p ih =>
    simp only [Sat, ExistsUnique]
    exact Measurable.exists fun y => (ih (Fin.cons y x)).and
      (Measurable.forall fun z => (ih (Fin.cons z x)).imp measurable_const)

theorem graph_test (M : Model a b D) (f : F) (y : D) (t : Fin (b f) → D) :
    graph M (.inr f) (Fin.cons y t) = true ↔ M.2 f t = y := by
  simp [graph]
  rfl

theorem graph_injective : Function.Injective (graph (a := a) (b := b) (D := D)) := by
  intro M N h
  apply Prod.ext
  · funext r t
    exact congrFun (congrFun h (.inl r)) t
  · funext f t
    apply (graph_test M f _ t).mp
    rw [h]
    exact (graph_test N f _ t).mpr rfl

theorem coding (a : R → ℕ) (b : F → ℕ) [Countable R] [Countable F] :
    MeasurableEmbedding (graph (a := a) (b := b) (D := ℕ)) := by
  refine Measurable.measurableEmbedding ?_ graph_injective
  refine measurable_pi_iff.mpr ?_
  rintro (r|f)
  · exact measurable_fst.eval
  · refine measurable_pi_iff.mpr fun t => ?_
    classical
    let d : ℕ → Bool := fun y => @decide (y = t (0 : Fin (b f + 1))) (Classical.propDecidable _)
    have hd : Measurable d := measurable_of_countable d
    exact hd.comp (show Measurable (fun M : Model a b ℕ =>
      M.2 f (fun i => t i.succ)) from measurable_snd.eval.eval)

theorem law_iff (S : Str (graphArity a b)) (f : F) :
    Sat (relational S) (graphLaw a b f) Fin.elim0 ↔
      ∀ t : Fin (b f) → ℕ, ∃! y : ℕ, S (.inr f) (Fin.cons y t) = true := by
  simp only [graphLaw, Sat, eval, relational, Fin.append_elim0]
  rfl

theorem laws (a : R → ℕ) (b : F → ℕ) (S : Str (graphArity a b)) :
    S ∈ Set.range graph ↔ ∀ f, Sat (relational S) (graphLaw a b f) Fin.elim0 := by
  simp only [law_iff]
  constructor
  · rintro ⟨M, rfl⟩ f t
    exact ⟨M.2 f t, (graph_test M f _ t).mpr rfl,
      fun y hy => ((graph_test M f y t).mp hy).symm⟩
  · intro h
    let M : Model a b ℕ := (fun r => S (.inl r), fun f t => (h f t).choose)
    refine ⟨M, ?_⟩
    funext r
    cases r with
    | inl => rfl
    | inr f =>
      change (graph M (.inr f) : (Fin (b f + 1) → ℕ) → Bool) = _
      funext t
      rw [← Fin.cons_self_tail t]
      apply Bool.eq_iff_iff.mpr
      erw [graph_test M f (t (0 : Fin (b f + 1))) (Fin.tail t)]
      constructor
      · intro e
        rw [← e]
        exact (h f _).choose_spec.left
      · intro hy
        exact ((h f _).choose_spec.right _ hy).symm

private theorem compCons (g : SInf) (y : ℕ) (t : Fin n → ℕ) :
    g ∘ (Fin.cons y t : Fin (n+1) → ℕ) = Fin.cons (g y) (g ∘ t) := by
  funext i
  cases i using Fin.cases <;> simp

theorem isomorphism (a : R → ℕ) (b : F → ℕ) (g : SInf) (M N : Model a b ℕ) :
    Iso g M N ↔ IsIso g (graph M) (graph N) := by
  constructor
  · rintro ⟨hr,hf⟩ (r|f)
    · exact hr r
    · intro t
      apply Bool.eq_iff_iff.mpr
      simp only [graph, decide_eq_true_eq]
      erw [← hf f (fun i => t i.succ)]
      exact (g.injective.eq_iff).symm
  · intro h
    refine ⟨fun r => h (.inl r), fun f t => ?_⟩
    symm
    apply (graph_test N f _ _).mp
    erw [← compCons g (M.2 f t) t, ← h]
    exact (graph_test M f _ _).mpr rfl

theorem invariant (a : R → ℕ) (b : F → ℕ)
    (g : SInf) (S T : Str (graphArity a b)) (h : IsIso g S T)
    (hs : S ∈ Set.range graph) : T ∈ Set.range graph := by
  obtain ⟨M, rfl⟩ := hs
  let N : Model a b ℕ := (fun r t => M.1 r (g.symm ∘ t),
    fun f t => g (M.2 f (g.symm ∘ t)))
  have e : Iso g M N := by
    constructor <;> intro r t <;> simp [N, Function.comp_def]
  have he := (isomorphism a b g M N).mp e
  refine ⟨N, ?_⟩
  funext r t
  have ht := (he r (g.symm ∘ t)).symm.trans (h r (g.symm ∘ t))
  simpa [Function.comp_def] using ht

private theorem lift_eval (M : Model a b D) (x : Fin n → D) (t : Term noFunc n) :
    eval M x (liftVar t) = eval (relational (graph M)) x t := by
  cases t with
  | var => rfl
  | app f => exact f.elim

theorem translation (a : R → ℕ) (b : F → ℕ) {D : Type w} (M : Model a b D)
    {n} (p : Formula (graphArity a b) noFunc n) (x : Fin n → D) :
    Sat M (back a b p) x ↔ Sat (relational (graph M)) p x := by
  induction p with
  | top => simp [back, Sat]
  | eq => simp only [back, Sat, lift_eval]
  | rel r ts =>
    cases r with
    | inl r =>
      simp only [back, backAtom, Sat, lift_eval]
      rfl
    | inr f =>
      simp only [back, backAtom, Sat, eval, lift_eval, relational, graph, decide_eq_true_eq]
  | neg p ih => simp only [back, Sat, ih]
  | conj ps ih => simp only [back, Sat, ih]
  | all k p ih => simp only [back, Sat, ih]
  | one p ih =>
    simp only [back, Sat]
    exact existsUnique_congr fun y => ih (Fin.cons y x)

end PC2D1.FND06.Infinitary
