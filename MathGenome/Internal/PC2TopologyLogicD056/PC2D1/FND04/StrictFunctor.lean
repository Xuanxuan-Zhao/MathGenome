import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.StrictFunctor
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.C05_03
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND04.SynCCC

namespace PC2D1.FND04.StrictFunctor
open CategoryTheory Evidence Evidence.Equations SynCCC ChosenCCC
universe u v w
noncomputable section
variable {Atom : Type u} {C : Type w} [Category.{v} C]
  (T : Data C) (ρ : Atom → C) {X A B : Ty Atom}

def insert (D : C) : D ⟶ T.prod T.one D := T.pair (T.bang D) (𝟙 D)

theorem insert_q (D : C) : insert T D ≫ T.q T.one D = 𝟙 D :=
  T.pair_q _ _

theorem q_insert (D : C) : T.q T.one D ≫ insert T D = 𝟙 _ := by
  unfold insert
  rw [T.comp_pair, T.unique (_ ≫ T.bang D), Category.comp_id,
    ← T.unique (T.p T.one D)]
  simpa only [Category.id_comp] using T.pair_eta (𝟙 (T.prod T.one D))

def onArrow (f : SynCCC.Hom A B) : T.ty ρ A ⟶ T.ty ρ B :=
  Quotient.liftOn f (fun t => insert T (T.ty ρ A) ≫ T.term ρ t)
    (fun _ _ e => congrArg (fun h => insert T (T.ty ρ A) ≫ h) (Data.soundness T ρ e))

theorem variable_id (A : Ty Atom) :
    insert T (T.ty ρ A) ≫ T.term ρ (z A) = 𝟙 _ := by
  have e : T.term ρ (z A) = T.q T.one (T.ty ρ A) := T.newest ρ [] 0 A
  rw [e, insert_q]

def replace (s : Tm (input X) A) : Assignment (input X) (input A) := by
  intro x D m
  obtain rfl : D = A := congrArg Prod.snd (List.mem_singleton.mp m)
  exact s

theorem replace_tuple (s : Tm (input X) A) :
    single (cls s) = tuple (replace s) := by
  funext x D m
  have e : (x,D) = (0,A) := List.mem_singleton.mp m
  cases e
  rfl

theorem replace_den (s : Tm (input X) A) :
    T.assignment ρ (replace s) = T.term ρ s ≫ insert T (T.ty ρ A) := by
  change T.pair (T.bang _) (T.term ρ s) = _
  rw [insert, T.comp_pair, Category.comp_id, T.unique (_ ≫ T.bang _)]

theorem map_comp (S : Action Atom) (f : SynCCC.Hom X A) (g : SynCCC.Hom A B) :
    onArrow T ρ (comp S f g) = onArrow T ρ f ≫ onArrow T ρ g := by
  refine Quotient.inductionOn₂ f g fun s t => ?_
  obtain ⟨r, hr⟩ := Reading.substitute (replace s) t
  change onArrow T ρ (S.sub (single (cls s)) (cls t)) = _
  rw [replace_tuple, S.compute _ hr]
  change insert T _ ≫ T.term ρ r =
    (insert T _ ≫ T.term ρ s) ≫ insert T _ ≫ T.term ρ t
  erw [Data.substitution T ρ _ _ _ hr, replace_den, Category.assoc, Category.assoc]
  rfl

theorem map_p (A B : Ty Atom) :
    onArrow T ρ (p A B) = T.p (T.ty ρ A) (T.ty ρ B) := by
  change insert T (T.ty ρ (.prod A B)) ≫ T.term ρ (z (.prod A B)) ≫
    T.p (T.ty ρ A) (T.ty ρ B) = _
  erw [← Category.assoc, variable_id, Category.id_comp]

theorem map_q (A B : Ty Atom) :
    onArrow T ρ (q A B) = T.q (T.ty ρ A) (T.ty ρ B) := by
  change insert T (T.ty ρ (.prod A B)) ≫ T.term ρ (z (.prod A B)) ≫
    T.q (T.ty ρ A) (T.ty ρ B) = _
  erw [← Category.assoc, variable_id, Category.id_comp]

theorem map_ev (A B : Ty Atom) :
    onArrow T ρ (ev A B) = T.ev (T.ty ρ A) (T.ty ρ B) := by
  let D := Ty.prod (.arr A B) A
  change insert T (T.ty ρ D) ≫ T.pair (T.term ρ (.fst (z D))) (T.term ρ (.snd (z D))) ≫
    T.ev (T.ty ρ A) (T.ty ρ B) = _
  erw [← Category.assoc, T.comp_pair]
  change T.pair (onArrow T ρ (p (.arr A B) A)) (onArrow T ρ (q (.arr A B) A)) ≫
    T.ev (T.ty ρ A) (T.ty ρ B) = _
  have eta : T.pair (T.p (T.ty ρ (.arr A B)) (T.ty ρ A))
      (T.q (T.ty ρ (.arr A B)) (T.ty ρ A)) = 𝟙 _ := by
    simpa only [Category.id_comp] using
      T.pair_eta (𝟙 (T.prod (T.ty ρ (.arr A B)) (T.ty ρ A)))
  erw [map_p, map_q, eta, Category.id_comp]

def interpret (S : Action Atom) (L : Laws S) :
    letI := category S L
    Ty Atom ⥤ C := by
  letI := category S L
  exact {
    obj := T.ty ρ
    map := fun f => onArrow T ρ f
    map_id := variable_id T ρ
    map_comp := map_comp T ρ S
  }

theorem extension : Expected.extension.{u,v,w} := by
  intro Atom C inst S L T ρ
  let := category S L
  refine ⟨interpret T ρ S L, ?_, fun _ => rfl, ?_⟩
  · refine ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_⟩
    · intro A B
      exact (map_p T ρ A B).trans (Category.id_comp _).symm
    · intro A B
      exact (map_q T ρ A B).trans (Category.id_comp _).symm
    · intro A B
      exact (map_ev T ρ A B).trans (Category.id_comp _).symm
  · intro A B t
    exact (Category.comp_id _).trans (Category.id_comp _).symm
end
end PC2D1.FND04.StrictFunctor
