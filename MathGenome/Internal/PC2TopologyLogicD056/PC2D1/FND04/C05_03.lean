import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.C05_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C05_02

namespace PC2D1.FND04.ChosenCCC.Data
open CategoryTheory PC2D1.FND04.Evidence
open PC2D1.FND04.Binding (Ptr Raw Var)
universe u v w
variable {Atom : Type u} {C : Type w} [Category.{v} C]
  (S : Data C) (ρ : Atom → C) {Γ Δ : Ctx Atom} {A B : Ty Atom}

/-- Test a proposed substitution arrow on the declared variables only. -/
theorem term_graft (s : Tm Γ A) (t : Tm Δ A)
    (f : Var Unit → Reading.P Atom) (k : S.context ρ Δ ⟶ S.context ρ Γ)
    (e : t.expr.raw.pointers = s.expr.raw.pointers.graft f)
    (images : ∀ x D (m : (x,D) ∈ Γ.entries), ∃ r : Tm Δ D,
      f ((),x) = r.expr.raw.pointers ∧ k ≫ S.lookup ρ x D _ m = S.term ρ r) :
    S.term ρ t = k ≫ S.term ρ s := by
  let b := fun _ : Nat => S.unitVal ρ (S.context ρ Δ)
  have ok : S.Fits ρ [] f k (𝟙 (S.context ρ Δ)) b := by
    intro x D m
    obtain ⟨r, er, ek⟩ := images x D m
    simp only [Binding.lookup]
    intro Y g d
    rw [er, Category.comp_id, S.evalTerm, ek]
  have a := S.evalTerm ρ t (𝟙 _) b
  rw [e, Category.id_comp] at a
  exact eq_of_heq (Sigma.mk.inj (a.symm.trans (S.evalGraft ρ s ok))).2

theorem term_alpha {s t : Tm Γ A} (e : s.Alpha t) : S.term ρ s = S.term ρ t := by
  refine Eq.trans (S.term_graft ρ t s Ptr.free (𝟙 _) ?_ ?_) (Category.id_comp _)
  · rw [Ptr.graft_free]
    exact e
  · intro x D m
    exact ⟨.var x m, rfl, Category.id_comp _⟩

theorem term_weaken {x : Nat} {h : Γ.Fresh x} {s : Tm Γ B}
    {t : Tm (Γ.extend x A h) B} (e : t.expr.Alpha s.expr) :
    S.term ρ t = S.p (S.context ρ Γ) (S.ty ρ A) ≫ S.term ρ s := by
  apply S.term_graft ρ s t Ptr.free
  · rw [Ptr.graft_free]
    exact e
  · intro y D m
    exact ⟨.var y (List.mem_cons_of_mem _ m), rfl,
      (S.earlier ρ _ x y A D (Reading.different h m) m).symm⟩

theorem term_instantiate {x : Nat} {h : Γ.Fresh x} {u : Tm (Γ.extend x A h) B}
    {a : Tm Γ A} {t : Tm Γ B} (e : Instantiates u a t) :
    S.term ρ t = S.pair (𝟙 (S.context ρ Γ)) (S.term ρ a) ≫ S.term ρ u := by
  apply S.term_graft ρ u t (fun v => if v.2 = x then a.expr.raw.pointers else .free v) _ e
  intro y D m
  rcases List.mem_cons.mp m with eq|m
  · cases eq
    refine ⟨a, ite_eq_left rfl, ?_⟩
    simp only [Ctx.extend, S.newest, context, contextList]
    exact S.pair_q _ _
  · have ne := Reading.different h m
    refine ⟨.var y m, ite_eq_right ne, ?_⟩
    simp only [Ctx.extend, context, contextList, S.earlier ρ _ _ _ _ _ ne m,
      ← Category.assoc, term]
    erw [S.pair_p, Category.id_comp]

theorem eval_curry_at {X D E : C} (k : S.prod X D ⟶ E) (a : X ⟶ D) :
    S.pair (S.curry k) a ≫ S.ev D E = S.pair (𝟙 X) a ≫ k := by
  have e := congrArg (fun z => S.pair (𝟙 X) a ≫ z) (S.uncurry_curry k)
  simpa only [← Category.assoc, S.comp_pair, S.pair_p, S.pair_q, Category.id_comp] using e

theorem term_beta {s t : Tm Γ A} (e : Beta s t) : S.term ρ s = S.term ρ t := by
  induction e with
  | fstPair s t => exact S.pair_p (S.term ρ s) (S.term ρ t)
  | sndPair s t => exact S.pair_q (S.term ρ s) (S.term ρ t)
  | @applyLam Γ A B x h u a t eq =>
    exact (S.eval_curry_at (X := S.context ρ Γ) (D := S.ty ρ A) (E := S.ty ρ B)
      (S.term ρ u) (S.term ρ a)).trans (S.term_instantiate ρ eq).symm
  | alpha l _ r ih => exact (S.term_alpha ρ l).trans (ih.trans (S.term_alpha ρ r))
  | pairLeft _ _ ih | pairRight _ _ ih | fst _ ih | snd _ ih | lam _ ih
  | appLeft _ _ ih | appRight _ _ ih => simp only [term, ih] <;> rfl

theorem soundness : Soundness.{u,v,w} := by
  intro Atom C inst S ρ Γ A s t e
  induction e with
  | alpha eq => exact S.term_alpha ρ eq
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j
  | beta eq => exact S.term_beta ρ eq
  | @prodEta Γ A B p =>
    exact S.pair_eta (A := S.ty ρ A) (B := S.ty ρ B) (S.term ρ p)
  | @arrEta Γ A B f x h g same _ =>
    simp only [term, Ctx.extend, S.newest]
    erw [S.term_weaken ρ (s := f) (t := g) same]
    exact S.curry_uncurry (A := S.ty ρ A) (B := S.ty ρ B) (S.term ρ f)
  | unit t => exact S.unique (S.term ρ t)
  | pair _ _ i j | app _ _ i j => simp only [term, i, j] <;> rfl
  | fst _ i | snd _ i | lam _ i => simp only [term, i] <;> rfl

end PC2D1.FND04.ChosenCCC.Data
