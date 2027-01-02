import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.Reflection
import Batteries.Tactic.OpenPrivate

open FirstOrder.Language JointFoundations.FND02 JointFoundations.FND02.Core Core.Omega
open private two unionSet from MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND02.Graphs
universe u
namespace PC2D1.FND06.Reflection

variable {M : Type u} [Nonempty M] {E : M → M → Prop} {n : ℕ}

private theorem collect (H : modelsZF E) (x : M) (v : Fin n → M) :
    ∃ A, E x A ∧ ∀ i, E (v i) A := by
  induction n with
  | zero =>
    obtain ⟨A,h⟩ := two H x x
    exact ⟨A,(h x).mpr (.inl rfl),fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨B,hx,hB⟩ := ih (fun i => v i.succ)
    obtain ⟨C,hC⟩ := two H B (v 0)
    obtain ⟨D,hD⟩ := two H B C
    obtain ⟨A,hA⟩ := unionSet H D
    have inc : incl E B A := fun z hz => (hA z).mpr ⟨B,(hD B).mpr (.inl rfl),hz⟩
    refine ⟨A,inc x hx,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => exact (hA _).mpr ⟨C,(hD C).mpr (.inr rfl),(hC _).mpr (.inr rfl)⟩
    | succ j => exact inc _ (hB j)

private def stageSlots : Option (Option (Fin 0)) → Option (Fin (n+2))
  | none => none
  | some none => some (Fin.succ 0)
  | some (some i) => Fin.elim0 i

private def slots : Fin (n+1) → Option (Fin (n+2)) :=
  Fin.cases (some 0) (fun i => some i.succ.succ)

/-- Bind the stage set, using the height in slot one. -/
def atHeight (V : ClassRec.Rel 0) (p : TupleForm (n+1)) : TupleForm (n+2) :=
  Core.exist (Formula.relabel stageSlots V ⊓
    (Core.mem (some 0) none ⊓ Core.translate (Core.mem none (some none)) slots p))

private theorem evaluate (V : ClassRec.Rel 0) (p : TupleForm (n+1))
    (v : Fin n → M) (η y : M) :
    Core.truth E (atHeight V p) (Fin.cons y (Fin.cons η v)) ↔
      ∃ t, instanceRel E V Fin.elim0 η t ∧ E y t ∧
        Core.truth E (Core.translate (Core.mem none (some none)) slots p)
          (fun i => i.elim t (Fin.cons y (Fin.cons η v))) := by
  let _ := Core.interpret E
  unfold Core.truth atHeight
  refine (existClause _ _).trans (exists_congr fun t => ?_)
  rw [Formula.realize_inf,Formula.realize_inf,Formula.realize_relabel]
  refine and_congr ?_ Iff.rfl
  unfold instanceRel Core.satisfies
  apply iff_of_eq
  congr 1
  funext i
  cases i with
  | none => rfl
  | some j =>
    cases j with
    | none => simp [stageSlots]
    | some i => exact Fin.elim0 i

private theorem liftUnique {R V : ClassRec.Rel 0}
    (h : hierarchy E (instanceRel E R Fin.elim0) (instanceRel E V Fin.elim0))
    (p : TupleForm (n+1)) (v : Fin n → M) (x η t : M)
    (ht : instanceRel E V Fin.elim0 η t) (loc : localSingles E p v x t) :
    singles E (atHeight V p) (Fin.cons η v) x := by
  obtain ⟨hx,w,hw,unique⟩ := loc
  have test (y : M) (hy : E y t) :
      Core.truth E (Core.translate (Core.mem none (some none)) slots p)
        (fun i => i.elim t (Fin.cons y (Fin.cons η v))) ↔ y = x := by
    refine Iff.trans ?_ (unique ⟨y,hy⟩)
    symm
    apply interpretation
    · intro i
      cases i using Fin.cases with
      | zero => simp [slots]
      | succ j => simp [slots,hw]
    · intro a
      rfl
  intro y
  rw [evaluate]
  constructor
  · rintro ⟨s,hs,hy,hp⟩
    have e := (h.2.2.1 η (h.2.1 η t ht)).unique hs ht
    subst s
    exact (test y hy).mp hp
  · rintro rfl
    exact ⟨t,ht,hx,(test _ hx).mpr rfl⟩

private theorem build {R V : ClassRec.Rel 0} (H : modelsZF E)
    (h : hierarchy E (instanceRel E R Fin.elim0) (instanceRel E V Fin.elim0))
    (f : ∀ (Φ : List (Σ n, TupleForm n)) (γ : M), Core.ordinalAt E γ → ∀ A : M,
    ∃ η t, Core.ordinalAt E η ∧ E γ η ∧ instanceRel E V Fin.elim0 η t ∧
      ¬ voidSet E t ∧ incl E A t ∧
      ∀ n (p : TupleForm n), Sigma.mk n p ∈ Φ → ∀ s : Fin n → {z // E z t},
        Core.truth E p (fun i => (s i).val) ↔ Core.inside E {z | E z t} p s) :
    scheme E R V := by
  have down {k : ℕ} (p : TupleForm (k+1)) (v : Fin k → M) (x : M)
      (d : singles E p v x) :
      ∃ η t, Core.ordinalAt E η ∧ instanceRel E V Fin.elim0 η t ∧ localSingles E p v x t := by
    obtain ⟨A,hx,hv⟩ := collect H x v
    obtain ⟨γ,b,hb,_⟩ := h.2.2.2.2 A
    obtain ⟨η,t,ord,_,ht,_,inc,agree⟩ :=
      f [⟨_,p⟩] γ ((JointFoundations.FND02.Reflection.ordIff E γ).mpr (h.2.1 _ _ hb)) A
    let w : Fin k → {z // E z t} := fun i => ⟨v i,inc _ (hv i)⟩
    refine ⟨η,t,ord,ht,inc _ hx,w,fun _ => rfl,fun y => ?_⟩
    refine (agree _ p (by simp) (Fin.cons y w)).symm.trans ?_
    have eq : (fun i => ((Fin.cons y w : Fin (k+1) → {z // E z t}) i).val) = (Fin.cons y.val v : Fin (k+1) → M) := by
      funext i
      cases i using Fin.cases <;> simp [w]
    rw [eq]
    exact d _
  refine ⟨h,f,fun p => ⟨atHeight V p,fun v x => ⟨down p v x,liftUnique h p v x⟩⟩,?_⟩
  intro r x
  constructor
  · rintro ⟨k,p,v,a,d⟩
    obtain ⟨η,t,o,g,l⟩ := down p v x d
    exact ⟨k,p,v,η,t,a,o,g,l⟩
  · rintro ⟨k,p,v,η,t,a,o,g,l⟩
    refine ⟨k+1,atHeight V p,Fin.cons η v,?_,liftUnique h p v x η t g l⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using (Or.inl o : Core.ordinalAt E η ∨ η = r)
    | succ j => simpa using a j

theorem reflection : Expected.reflection.{u} := by
  obtain ⟨R,V,F⟩ := finiteReflection.{u}.2
  have main : ∀ {M : Type u} [Nonempty M] (E : M → M → Prop), modelsZF E → scheme E R V := by
    intro M _ E H
    obtain ⟨h,f⟩ := F E H Fin.elim0
    refine build H h ?_
    intro Φ γ o A
    obtain ⟨η,t,_,lt,g,ne,inc,agree,_⟩ := f Φ γ o A
    exact ⟨η,t,(JointFoundations.FND02.Reflection.ordIff E η).mpr (h.2.1 _ _ g),
      lt,g,ne,inc,agree⟩
  refine ⟨finiteReflection,R,V,?_⟩
  intro M _ E
  refine ⟨main E,?_⟩
  intro W _ hW
  exact main _ hW.2.2

end PC2D1.FND06.Reflection
