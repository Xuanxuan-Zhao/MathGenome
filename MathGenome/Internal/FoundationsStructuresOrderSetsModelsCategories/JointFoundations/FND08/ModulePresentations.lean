import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.ModulePresentations
import Mathlib.Algebra.Module.Presentation.Tautological
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory Limits Cardinal Module.Relations
open Specs.JointFoundations.FND08.ModulePresentations
attribute [local instance] Cardinal.fact_isRegular_aleph0
noncomputable section
namespace JointFoundations.FND08.ModulePresentations
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem cocomplete : Specs.JointFoundations.FND08.ModulePresentations.cocomplete.{u} := by
  intro A _
  infer_instance

theorem creates : Specs.JointFoundations.FND08.ModulePresentations.creates.{u} := by
  intro A _ J _ _ F
  exact ⟨createsColimitOfReflectsIsomorphismsOfPreserves⟩

variable {A : Type u} [Ring A] {M N : ModuleCat.{u} A}

theorem smallModels : Specs.JointFoundations.FND08.ModulePresentations.smallModels.{u} := by
  intro A _
  let Q : (Σ n : ℕ, Submodule A (Fin n → A)) → ModuleCat A :=
    fun p => ModuleCat.of A ((Fin p.1 → A) ⧸ p.2)
  apply ObjectProperty.EssentiallySmall.of_le (Q := (ObjectProperty.ofObj Q).isoClosure)
  intro M h
  change Module.FinitePresentation A M at h
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' A M
  exact ⟨_, ObjectProperty.ofObj_apply Q ⟨n, f.ker⟩,
    ⟨(f.quotKerEquivOfSurjective hf).symm.toModuleIso⟩⟩

private lemma gen_ext {D : Module.Relations.{u,u} A} {s : D.Solution M}
    (hs : s.IsPresentation) {f g : M ⟶ N}
    (h : ∀ x, f (s.var x) = g (s.var x)) : f = g :=
  ModuleCat.hom_ext (hs.postcomp_injective (Solution.ext (funext h)))

private lemma finite_set (X : Type u) [Finite X] : IsCardinalPresentable X aleph0.{u} :=
  (Types.isCardinalPresentable_iff _).2 ((hasCardinalLT_aleph0_iff X).2 inferInstance)

theorem presentable : Specs.JointFoundations.FND08.ModulePresentations.presentable.{u} := by
  intro A _ M h
  obtain ⟨P, hG, hR⟩ := (Module.finitePresentation_iff_exists_presentation.{u,u}).1 h
  have := finite_set P.G
  have := finite_set P.R
  apply IsCardinalPresentable.mk
  intro J _ _ F c hc
  have := isFiltered_of_isCardinalFiltered J aleph0.{u}
  have ht := isColimitOfPreserves (forget (ModuleCat A)) hc
  constructor
  · intro g
    obtain ⟨i, v, hv⟩ := IsCardinalPresentable.exists_hom_of_isColimit ℵ₀ ht
      (TypeCat.ofHom (fun x : P.G => g (P.var x)))
    let w : P.G → F.obj i := fun x => v x
    have hw : (c.ι.app i).hom ∘ w = g.hom ∘ P.var := funext fun x => ConcreteCategory.congr_hom hv x
    let e : P.R → F.obj i := fun r => Finsupp.linearCombination A w (P.relation r)
    have he : ∀ r, c.ι.app i (e r) = 0 := by
      intro r
      change ((c.ι.app i).hom.comp (Finsupp.linearCombination A w)) (P.relation r) = 0
      rw [← Finsupp.linearCombination_linear_comp, hw, Finsupp.linearCombination_linear_comp A (v := P.var) g.hom]
      exact (congrArg g.hom (P.linearCombination_var_relation r)).trans (map_zero g.hom)
    obtain ⟨j, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' ℵ₀ ht (i := i)
      (TypeCat.ofHom e) (TypeCat.ofHom (fun _ : P.R => (0 : F.obj i))) (by
        ext r
        exact (he r).trans (map_zero (c.ι.app i).hom).symm)
    let s : P.toRelations.Solution (F.obj j) :=
      { var := (F.map a).hom ∘ w
        linearCombination_var_relation := fun r => by
          rw [Finsupp.linearCombination_linear_comp, LinearMap.comp_apply]
          exact (ConcreteCategory.congr_hom ha r).trans (map_zero (F.map a).hom) }
    refine ⟨j, ModuleCat.ofHom (P.desc s), gen_ext P.toIsPresentation ?_⟩
    intro x
    change c.ι.app j (P.desc s (P.var x)) = _
    rw [P.desc_var]
    change (F.map a ≫ c.ι.app j) (w x) = _
    rw [c.w]
    exact congrFun hw x
  · intro i f g hfg
    obtain ⟨j, a, ha⟩ := IsCardinalPresentable.exists_eq_of_isColimit' ℵ₀ ht (i := i)
      (TypeCat.ofHom (f.hom ∘ P.var)) (TypeCat.ofHom (g.hom ∘ P.var)) (by
        ext x
        exact ConcreteCategory.congr_hom hfg (P.var x))
    exact ⟨j, a, gen_ext P.toIsPresentation fun x => ConcreteCategory.congr_hom ha x⟩

variable (D : Module.Relations.{u,u} A)

private theorem filtered : IsFiltered (Stage D) := by
  classical
  have : Nonempty (Stage D) := ⟨⟨(∅, ∅), by simp⟩⟩
  have : IsDirectedOrder (Stage D) := by
    constructor
    intro i j
    refine ⟨⟨(i.val.1 ∪ j.val.1, i.val.2 ∪ j.val.2), ?_⟩,
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact (i.property r h).trans Finset.subset_union_left
    · exact (j.property r h).trans Finset.subset_union_right
  infer_instance

private lemma restrict_eq (i : Stage D) (v : D.G → N) (r : (part D i).R) :
    Finsupp.linearCombination A (fun x : (part D i).G => v x.val) ((part D i).relation r) =
      Finsupp.linearCombination A v (D.relation r.val) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  exact Finsupp.sum_subtypeDomain_index (p := (· ∈ i.val.1))
    (h := fun x a => a • v x) (fun _ hx => i.property _ r.property hx)

private abbrev obj (i : Stage D) := ModuleCat.of A (part D i).Quotient
private abbrev sol (i : Stage D) : (part D i).Solution (obj D i) :=
  Solution.ofQuotient _
private abbrev pres (i : Stage D) : (sol D i).IsPresentation :=
  Solution.ofQuotient_isPresentation _

private def transSol {i j : Stage D} (a : i ⟶ j) : (part D i).Solution (obj D j) where
  var := (sol D j).var ∘ inc a
  linearCombination_var_relation := by
    classical
    intro r
    let v : D.G → obj D j := fun x => if hx : x ∈ j.val.1 then (sol D j).var ⟨x,hx⟩ else 0
    have hj : (fun x : (part D j).G => v x.val) = (sol D j).var :=
      funext fun x => dite_eq_left x.property
    have hi : (sol D j).var ∘ inc a = fun x : (part D i).G => v x.val :=
      funext fun x => (congrFun hj (inc a x)).symm
    let t : (part D j).R := ⟨r.val, (leOfHom a).2 r.property⟩
    rw [hi, restrict_eq D i v r]
    exact (restrict_eq D j v t).symm.trans (by rw [hj]; exact (sol D j).linearCombination_var_relation t)

private def transition {i j : Stage D} (a : i ⟶ j) : obj D i ⟶ obj D j :=
  ModuleCat.ofHom ((pres D i).desc (transSol D a))

private lemma transition_var {i j : Stage D} (a : i ⟶ j) (x : (part D i).G) :
    transition D a ((sol D i).var x) = (sol D j).var (inc a x) :=
  (pres D i).desc_var (transSol D a) x

private def diagram : Stage D ⥤ ModuleCat A where
  obj := obj D
  map := transition D
  map_id i := by
    apply gen_ext (pres D i)
    intro x
    exact transition_var D (𝟙 i) x
  map_comp {i j k} a b := by
    apply gen_ext (pres D i)
    intro x
    change transition D (a ≫ b) _ = transition D b (transition D a _)
    rw [transition_var, transition_var, transition_var]
    rfl

private def oneGen (x : D.G) : Stage D := ⟨({x}, ∅), by simp⟩

private def values (c : Cocone (diagram D)) (x : D.G) : c.pt :=
  c.ι.app (oneGen D x) ((sol D (oneGen D x)).var ⟨x, Finset.mem_singleton_self _⟩)

private lemma values_eq (c : Cocone (diagram D)) (i : Stage D) (x : (part D i).G) :
    values D c x.val = c.ι.app i ((sol D i).var x) := by
  let a : oneGen D x.val ⟶ i := homOfLE
    ⟨Finset.singleton_subset_iff.mpr x.property, Finset.empty_subset _⟩
  unfold values
  rw [← c.w a]
  change c.ι.app i (transition D a _) = _
  rw [transition_var]
  rfl

private def assembled (c : Cocone (diagram D)) : D.Solution c.pt where
  var := values D c
  linearCombination_var_relation := by
    intro r
    let i : Stage D := ⟨((D.relation r).support, {r}), by simp⟩
    let t : (part D i).R := ⟨r, Finset.mem_singleton_self _⟩
    have h : (fun x : (part D i).G => values D c x.val) =
        ((sol D i).postcomp (c.ι.app i).hom).var := funext (values_eq D c i)
    exact (restrict_eq D i (values D c) t).symm.trans (by
      rw [h]
      exact ((sol D i).postcomp (c.ι.app i).hom).linearCombination_var_relation t)

variable (P : Module.Presentation.{u,u} A M)

private def restricted (i : Stage P.toRelations) : (part P.toRelations i).Solution M where
  var x := P.var x.val
  linearCombination_var_relation r :=
    (restrict_eq P.toRelations i P.var r).trans (P.linearCombination_var_relation _)

private def leg (i : Stage P.toRelations) : obj P.toRelations i ⟶ M :=
  ModuleCat.ofHom ((pres P.toRelations i).desc (restricted P i))

private lemma leg_var (i : Stage P.toRelations) (x : (part P.toRelations i).G) :
    leg P i ((sol P.toRelations i).var x) = P.var x.val :=
  (pres P.toRelations i).desc_var (restricted P i) x

private def presentation (P : Module.Presentation.{u,u} A M) :
    ColimitPresentation (Stage P.toRelations) M where
  diag := diagram P.toRelations
  ι :=
    { app := leg P
      naturality := by
        intro i j a
        apply gen_ext (pres P.toRelations i)
        intro x
        change leg P j (transition P.toRelations a _) = leg P i _
        rw [transition_var, leg_var, leg_var]
        rfl }
  isColimit :=
    { desc := fun c => ModuleCat.ofHom (P.desc (assembled P.toRelations c))
      fac := by
        intro c i
        apply gen_ext (pres P.toRelations i)
        intro x
        change P.desc (assembled P.toRelations c) (leg P i _) = _
        rw [leg_var, P.desc_var]
        exact values_eq P.toRelations c i x
      uniq := by
        intro c f hf
        apply gen_ext P.toIsPresentation
        intro x
        let i := oneGen P.toRelations x
        let y : (part P.toRelations i).G := ⟨x, Finset.mem_singleton_self _⟩
        change f (P.var x) = P.desc (assembled P.toRelations c) (P.var x)
        rw [P.desc_var]
        exact (congrArg (fun z => f z) (leg_var P i y).symm).trans
          (ConcreteCategory.congr_hom (hf i) ((sol P.toRelations i).var y)) }

theorem finiteDiagram : Specs.JointFoundations.FND08.ModulePresentations.finiteDiagram.{u} := by
  intro A _ M P
  exact ⟨filtered _, presentation P, sol _, pres _, fun _ _ => transition_var _, leg_var P⟩

theorem locally : Specs.JointFoundations.FND08.ModulePresentations.locally.{u} := by
  intro A _
  have := smallModels A
  have hg : (fp A).IsCardinalFilteredGenerator aleph0.{u} := by
    refine ⟨fun M h => presentable A M h, ?_⟩
    intro M
    obtain ⟨hf, c, s, hs, -, -⟩ := finiteDiagram A M (Module.Presentation.tautological A M)
    refine ⟨_, inferInstance, (isCardinalFiltered_aleph0_iff _).2 hf, ⟨c, ?_⟩⟩
    intro i
    let B := Module.Presentation.ofIsPresentation (hs i)
    have : Finite B.G := inferInstanceAs (Finite ↥i.val.1)
    have : Finite B.R := inferInstanceAs (Finite ↥i.val.2)
    exact B.finitePresentation
  have := hg.hasCardinalFilteredGenerator
  exact { toHasColimitsOfSize := cocomplete A }

end JointFoundations.FND08.ModulePresentations
