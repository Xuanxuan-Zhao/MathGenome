import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND03.Amalgam
import Mathlib.ModelTheory.Ultraproducts

open FirstOrder FirstOrder.Language Filter
universe u v u' v' w z t
namespace JointFoundations.FND03

private theorem diagramFilter {L : Language.{u,v}} {B : Type w} [L.Structure B]
    {C : Type z} [L.Structure C] [Nonempty C] (h : ElementarilyEquivalent L B C) :
    ∃ U : Ultrafilter (B → C), ∀ p : L.Formula B,
      (∀ᶠ x in (U : Filter (B → C)), p.Realize x) ↔ p.Realize id := by
  classical
  let F : Filter (B → C) :=
    { sets := {s | ∃ p : L.Formula B, p.Realize id ∧ ∀ x : B → C, p.Realize x → x ∈ s}
      univ_sets := ⟨⊤, Formula.realize_top.mpr trivial, fun _ _ => trivial⟩
      sets_of_superset := by
        rintro s t ⟨p,hp,hs⟩ hst
        exact ⟨p,hp,fun x hx => hst (hs x hx)⟩
      inter_sets := by
        rintro s t ⟨p,hp,hs⟩ ⟨q,hq,ht⟩
        exact ⟨p ⊓ q, Formula.realize_inf.mpr ⟨hp,hq⟩, fun x hx =>
          ⟨hs x (Formula.realize_inf.mp hx).1, ht x (Formula.realize_inf.mp hx).2⟩⟩ }
  have : F.NeBot := by
    constructor
    intro he
    have hem : (∅ : Set (B → C)) ∈ F := by rw [he]; trivial
    obtain ⟨p,hp,hs⟩ := hem
    have hb : B ⊨ p.exClosure := Formula.realize_exClosure_of_realize_equivSentence
      ((Formula.realize_equivSentence B p).mpr hp)
    obtain ⟨x,hx⟩ := Formula.exists_realize_equivSentence_iff_realize_exClosure.mpr
      ((elementarilyEquivalent_iff.mp h _).mp hb)
    exact hs x (by simpa using (Formula.realize_equivSentence_symm C _ x).mpr hx)
  obtain ⟨U,hU⟩ := Ultrafilter.exists_le F
  have pos (p : L.Formula B) (hp : p.Realize id) :
      ∀ᶠ x in (U : Filter (B → C)), p.Realize x :=
    hU (show {x : B → C | p.Realize x} ∈ F from ⟨p,hp,fun _ hx => hx⟩)
  refine ⟨U,fun p => ⟨fun hp => ?_, pos p⟩⟩
  by_contra hn
  obtain ⟨x,hx,hnx⟩ := (hp.and (pos p.not (Formula.realize_not.mpr hn))).exists
  exact Formula.realize_not.mp hnx hx

variable {L : Language.{u,v}} {K : Language.{u',v'}} (ρ : L →ᴸ K)
    (B : Type w) [L.Structure B] [Nonempty B]
    (C : Type z) [K.Structure C] [L.Structure C] [ρ.IsExpansionOn C] [Nonempty C]

omit [Nonempty B] in
private theorem realizeDiagram (U : Ultrafilter (B → C))
    (h : ∀ p : L.Formula B, (∀ᶠ x in (U : Filter (B → C)), p.Realize x) ↔ p.Realize id) :
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      ∃ (f : B ↪ₑ[L] D) (g : C ↪ₑ[K] D), ∀ b c,
        (∀ᶠ x in (U : Filter (B → C)), x b = c) → f b = g c := by
  let D := (U : Filter (B → C)).Product (fun _ => C)
  let : K.Structure D := Ultraproduct.«structure»
  let : L.Structure D := ρ.reduct D
  let F : B → D := fun b => (fun x : B → C => x b)
  let G : C → D := fun c => (fun _ : B → C => c)
  refine ⟨D, inferInstance, inferInstance, ⟨F, ?_⟩, ⟨G, ?_⟩, ?_⟩
  · intro n p y
    rw [← ρ.realize_onFormula p]
    refine (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => C)
      (ρ.onFormula p) (fun i x => x (y i))).trans ?_
    simpa only [LHom.realize_onFormula, Formula.realize_relabel, id_eq,
      Function.comp_def] using h (p.relabel y)
  · intro n p y
    exact (Ultraproduct.realize_formula_cast (u := U) (M := fun _ => C)
      p (fun i _ => y i)).trans eventually_const
  · intro b c he
    exact Quotient.sound he

theorem jointEmbedding (h : ElementarilyEquivalent L B C) :
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      Nonempty (B ↪ₑ[L] D) ∧ Nonempty (C ↪ₑ[K] D) := by
  obtain ⟨U,hU⟩ := diagramFilter h
  obtain ⟨D,s,n,f,g,_⟩ := realizeDiagram ρ B C U hU
  exact ⟨D,s,n,⟨f⟩,⟨g⟩⟩

theorem amalgamOver (A : Type t) [L.Structure A] [Nonempty A]
    (i : A ↪ₑ[L] B) (j : A ↪ₑ[L] C) :
    ∃ (D : Type (max w z)) (_ : K.Structure D) (_ : Nonempty D),
      letI := ρ.reduct D
      ∃ (f : B ↪ₑ[L] D) (g : C ↪ₑ[K] D), ∀ a, f (i a) = g (j a) := by
  let : (constantsOn A).Structure B := constantsOn.structure (i : A → B)
  let : (constantsOn A).Structure C := constantsOn.structure (j : A → C)
  have h : ElementarilyEquivalent L[[A]] B C := by
    apply elementarilyEquivalent_iff.mpr
    intro σ
    let p := Formula.equivSentence.symm σ
    exact (Formula.realize_equivSentence_symm B σ i).symm.trans
      ((i.map_formula p id).trans ((j.map_formula p id).symm.trans
        (Formula.realize_equivSentence_symm C σ j)))
  obtain ⟨U,hU⟩ := diagramFilter h
  have hL (p : L.Formula B) :
      (∀ᶠ x in (U : Filter (B → C)), p.Realize x) ↔ p.Realize id := by
    simpa only [LHom.realize_onFormula] using hU ((L.lhomWithConstants A).onFormula p)
  obtain ⟨D,s,n,f,g,he⟩ := realizeDiagram ρ B C U hL
  refine ⟨D,s,n,f,g,fun a => he _ _ ?_⟩
  let q : L[[A]].Formula B := (Term.var (i a)).equal (L.con a).term
  have hq : q.Realize id := Formula.realize_equal.mpr rfl
  exact ((hU q).mpr hq).mono fun x hx => Formula.realize_equal.mp hx

end JointFoundations.FND03
