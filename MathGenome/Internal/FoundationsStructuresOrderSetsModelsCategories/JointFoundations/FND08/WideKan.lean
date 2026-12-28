import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.WideKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.FixedVertices

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet Opposite
open scoped Simplicial
open Specs.JointFoundations.FND08
namespace JointFoundations.FND08
universe u
namespace WideKan
noncomputable section
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
variable {X T : SSet.{u}} {a b : X _⦋0⦌}

def ev (a b : X _⦋0⦌) : WideMap a b ⊗ Δ[1] ⟶ X where
  app i := TypeCat.ofHom fun p =>
    p.1.val.app i (stdSimplex.objEquiv.symm (𝟙 i.unop), p.2)
  naturality i j h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨s,t⟩
    exact (congrArg (fun g => g (stdSimplex.objEquiv.symm (𝟙 i.unop), t))
      (s.val.naturality h))

lemma ev_simplex {i : SimplexCategory} (s : (WideMap a b).obj (op i)) :
    yonedaEquiv.symm s ▷ Δ[1] ≫ ev a b = s.val := by
  ext j p
  rcases p with ⟨r,t⟩
  change s.val.app j (stdSimplex.objEquiv.symm (𝟙 j.unop ≫ stdSimplex.objEquiv r), t) = s.val.app j (r,t)
  rw [Category.id_comp, Equiv.symm_apply_apply]

lemma ev_zero (a b : X _⦋0⦌) : ι₀ ≫ ev a b = SSet.const a := by
  ext i s
  exact congrArg (fun f => f.app i (stdSimplex.objEquiv.symm (𝟙 i.unop))) s.property.1

lemma ev_one (a b : X _⦋0⦌) : ι₁ ≫ ev a b = SSet.const b := by
  ext i s
  exact congrArg (fun f => f.app i (stdSimplex.objEquiv.symm (𝟙 i.unop))) s.property.2

def rows (a b : X _⦋0⦌) (v : Δ[0] ⟶ Δ[1]) :=
  if stdSimplex.obj₀Equiv (yonedaEquiv v) = 0 then a else b

lemma fixed (f : T ⟶ WideMap a b) : FixedRows (f ▷ Δ[1] ≫ ev a b) (rows a b) := by
  intro v
  have e : v = SSet.const (stdSimplex.obj₀Equiv.symm
      (stdSimplex.obj₀Equiv (yonedaEquiv v))) := by
    simp only [Equiv.symm_apply_apply, ← yonedaEquiv_symm_zero]
  unfold rows
  conv => lhs; rw [e]
  generalize stdSimplex.obj₀Equiv (yonedaEquiv v) = i
  fin_cases i
  · change fst T Δ[0] ≫ ι₀ ≫ f ▷ Δ[1] ≫ ev a b = SSet.const a
    rw [ι₀_comp_assoc, ev_zero, comp_const, comp_const]
  · change fst T Δ[0] ≫ ι₁ ≫ f ▷ Δ[1] ≫ ev a b = SSet.const b
    rw [ι₁_comp_assoc, ev_one, comp_const, comp_const]

lemma ev_injective (f g : T ⟶ WideMap a b)
    (h : f ▷ Δ[1] ≫ ev a b = g ▷ Δ[1] ≫ ev a b) : f = g := by
  ext ⟨i⟩ s
  apply Subtype.ext
  have e := congrArg (fun p => (SSet.yonedaEquiv (X := T) (n := i)).symm s ▷ Δ[1] ≫ p) h
  rw [← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight,
    yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, ev_simplex, ev_simplex] at e
  exact e

lemma endpoints {z : T ⊗ Δ[1] ⟶ X} (h : FixedRows z (rows a b)) :
    ι₀ ≫ z = SSet.const a ∧ ι₁ ≫ z = SSet.const b := by
  have e (i : Fin 2) := h (SSet.const (stdSimplex.obj₀Equiv.symm i))
  simp only [rows, yonedaEquiv_const, Equiv.apply_symm_apply] at e
  constructor
  · have w := e 0
    rw [ite_eq_left rfl] at w
    exact congrArg (fun p => CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫ p) w
  · have w := e 1
    rw [ite_eq_right (by decide)] at w
    exact congrArg (fun p => CartesianMonoidalCategory.lift (𝟙 T) (stdSimplex.isTerminalObj₀.from T) ≫ p) w

lemma fill [Quasicategory X] (n : ℕ) (k : Fin (n+2))
    (f : (Λ[n+1,k] : SSet) ⟶ WideMap a b) :
    ∃ g : Δ[n+1] ⟶ WideMap a b, Λ[n+1,k].ι ≫ g = f := by
  let A : SSet.{u} := (⊥ : (Δ[1] : SSet.{u}).Subcomplex)
  let j : A ⟶ Δ[1] := (⊥ : (Δ[1] : SSet.{u}).Subcomplex).ι
  obtain ⟨z,hz,_,hr⟩ := fixedVertices j (rows a b) n k (f ▷ Δ[1] ≫ ev a b)
    (SSet.const a) (by ext i p; exact False.elim p.2.property) (fixed f)
    (by intro v; exact False.elim (yonedaEquiv v).property)
  let s : (WideMap a b) _⦋n+1⦌ := ⟨z,endpoints hr⟩
  refine ⟨yonedaEquiv.symm s, ev_injective _ _ ?_⟩
  rw [comp_whiskerRight, Category.assoc, ev_simplex]
  exact hz

end
end WideKan

theorem wideKan : wideKanType.{u} := by
  intro X _ a b
  apply KanComplex.iff.mpr
  intro n i f hf
  obtain ⟨z,hz⟩ := WideKan.fill n i hf.desc
  refine ⟨z,fun j hj => ?_⟩
  rw [← horn.ι_ι_assoc i j hj,hz,hf.ι_desc]

end JointFoundations.FND08
