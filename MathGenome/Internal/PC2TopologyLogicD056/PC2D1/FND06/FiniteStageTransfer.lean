import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND06.FiniteStageTransfer
import MathGenome.Internal.PC2TopologyLogicD056.PC2D1.FND06.Relativize
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Tactic.FinCases

open JointFoundations.FND02 FirstOrder.Language Filter
universe u
namespace PC2D1.FND06.FiniteStageTransfer
open SetTheory

private theorem membershipStructure {X : Type u} (J : L.Structure X) :
    Core.interpret (fun x y => J.RelMap symbol ![x,y]) = J := by
  apply Structure.ext
  · funext n f
    exact nomatch f
  · funext n r a
    obtain ⟨rfl⟩ := r
    change J.RelMap symbol ![a 0,a 1] = J.RelMap symbol a
    apply congrArg (J.RelMap symbol)
    funext i
    fin_cases i <;> rfl

private abbrev Index := Finset (↥Core.ZFC)

private noncomputable def fragment (i : Index) : Finset L.Sentence := by
  classical
  exact i.image Subtype.val

private theorem fragment_sub (i : Index) : (fragment i : L.Theory) ⊆ Core.ZFC := by
  classical
  intro σ h
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
  exact t.property

private def domain {V : Type u} [Nonempty V] {n : ℕ}
    (E : V → V → Prop) (a : Fin n → V) (d : Form (Option (Fin n))) :=
  Core.classSet E ⟨n,d,a⟩

private def relativized {n : ℕ} (d : Form (Option (Fin n))) (σ : L.Sentence) :
    Form (Empty ⊕ Fin n) :=
  Core.translate (Formula.relabel (Option.map Sum.inr) d) Sum.inl σ

private theorem relative_iff {V : Type u} [Nonempty V] {n : ℕ}
    (E : V → V → Prop) (a : Fin n → V) (d : Form (Option (Fin n))) (σ : L.Sentence) :
    Core.inside E (domain E a d) σ default ↔
      Core.satisfies E (relativized d σ) (Sum.elim Empty.elim a) := by
  have h := (Relativize.parameters E ⟨n,d,a⟩ σ default).symm
  rw [Subsingleton.elim (Subtype.val ∘ (default : Empty → Core.classSet E ⟨n,d,a⟩))
    (Empty.elim : Empty → V)] at h
  exact h

theorem transfer : Expected.transfer.{u} := by
  classical
  intro n d₁ d₂ c good
  by_contra fail
  have bad (i : Index) :
      ∃ (V : Type u) (_ : Nonempty V) (E : V → V → Prop) (a : Fin n → V),
        models E Core.ZFC ∧ transitiveModel E (domain E a d₁) (fragment i) ∧
        transitiveModel E (domain E a d₂) (fragment i) ∧ ¬ Core.satisfies E c a := by
    by_contra h
    apply fail
    refine ⟨fragment i, fragment_sub i, ?_⟩
    intro V ne E z a h₁ h₂
    by_contra hc
    exact h ⟨V,ne,E,a,z,h₁,h₂,hc⟩
  choose V ne E a H using bad
  letI : ∀ i, Nonempty (V i) := ne
  letI : ∀ i, L.Structure (V i) := fun i => Core.interpret (E i)
  let f := Ultrafilter.of (atTop : Filter Index)
  let X := (f : Filter Index).Product V
  let q : (∀ i, V i) → X := fun x => (x : (f : Filter Index).Product V)
  let J : L.Structure X := inferInstance
  let R := fun x y : X => J.RelMap symbol ![x,y]
  let b : Fin n → X := fun j => q fun i => a i j
  have los {β : Type} (p : Form β) (v : β → X) (w : ∀ i, β → V i)
      (hv : ∀ j, v j = q (fun i => w i j)) :
      Core.satisfies R p v ↔ ∀ᶠ i in f, Core.satisfies (E i) p (w i) := by
    rw [funext hv]
    unfold Core.satisfies
    change @Formula.Realize L X (Core.interpret R) β p _ ↔ _
    rw [show Core.interpret R = J from membershipStructure J]
    exact Ultraproduct.realize_formula_cast (u := f) p (fun j i => w i j)
  have z : models R Core.ZFC := by
    intro σ hs
    apply (los σ default (fun _ => default) (fun j => nomatch j)).mpr
    exact Eventually.of_forall fun i => (H i).1 σ hs
  have stage (d : Form (Option (Fin n)))
      (hd : ∀ i, transitiveModel (E i) (domain (E i) (a i) d) (fragment i)) :
      transitiveModel R (domain R b d) Core.ZFC := by
    have member (x : ∀ i, V i) :
        q x ∈ domain R b d ↔ ∀ᶠ i in f, x i ∈ domain (E i) (a i) d :=
      los d (fun j => j.elim (q x) b) (fun i j => j.elim (x i) (a i))
        (by intro j; cases j <;> rfl)
    refine ⟨?_,?_,?_⟩
    · choose x hx using fun i => (hd i).1
      exact ⟨q x,(member x).mpr (Eventually.of_forall hx)⟩
    · intro x y
      obtain ⟨s,rfl⟩ := Quotient.exists_rep (s := (f : Filter Index).productSetoid V) x
      obtain ⟨t,rfl⟩ := Quotient.exists_rep (s := (f : Filter Index).productSetoid V) y
      intro hst ht
      have edge : R (q s) (q t) ↔ ∀ᶠ i in f, E i (s i) (t i) :=
        los (Core.mem false true) (fun j => if j then q t else q s)
          (fun i j => if j then t i else s i) (by intro j; cases j <;> rfl)
      apply (member s).mpr
      exact ((edge.mp hst).and ((member t).mp ht)).mono fun i hi =>
        (hd i).2.1 _ _ hi.1 hi.2
    · intro σ hσ
      have large : ∀ᶠ i : Index in (f : Filter Index), (⟨σ,hσ⟩ : ↥Core.ZFC) ∈ i :=
        ((eventually_ge_atTop ({⟨σ,hσ⟩} : Index)).filter_mono (Ultrafilter.of_le _)).mono
          fun _ hi => hi (Finset.mem_singleton_self _)
      apply (relative_iff R b d σ).mpr
      apply (los (relativized d σ) (Sum.elim Empty.elim b)
        (fun i => Sum.elim Empty.elim (a i)) (by
          rintro (j|j)
          · exact nomatch j
          · rfl)).mpr
      exact large.mono fun i hi => (relative_iff (E i) (a i) d σ).mp
        ((hd i).2.2 σ (Finset.mem_image_of_mem Subtype.val hi))
  have hc := good R z b (stage d₁ fun i => (H i).2.1) (stage d₂ fun i => (H i).2.2.1)
  obtain ⟨i,hi⟩ := ((los c b a (fun _ => rfl)).mp hc).exists
  exact (H i).2.2.2 hi

end PC2D1.FND06.FiniteStageTransfer
