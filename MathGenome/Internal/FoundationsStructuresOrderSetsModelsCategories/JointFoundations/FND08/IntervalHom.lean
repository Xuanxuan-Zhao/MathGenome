import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SimplicialOperators
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.SingularKan
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.KanContract
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.Specs.JointFoundations.FND08.IntervalHom
import MathGenome.Internal.FoundationsStructuresOrderSetsModelsCategories.JointFoundations.FND08.IntervalOrder
import Mathlib.Topology.Homotopy.TopCat.ToSSet

noncomputable section
open CategoryTheory MonoidalCategory
open scoped Simplicial
namespace JointFoundations.FND08.IntervalHom
open Specs.JointFoundations.FND08.IntervalHom
open Specs.JointFoundations.FND08 (IntervalOrders Singular SimplicialHomotopyEquivalence)
open Specs.JointFoundations.FND08.SOp Specs.JointFoundations.FND08.Operators
open Intervals
universe w
set_option backward.isDefEq.respectTransparency false

def point (d : SimplexCategoryᵒᵖ) : Dom.{w} d :=
  Classical.arbitrary _

lemma same {T : Type w} [TopologicalSpace T] [DiscreteTopology T]
    {d} (a : C(Dom.{w} d,T)) (x y : Dom.{w} d) : a x = a y := by
  exact ((IsLocallyConstant.iff_continuous _).mpr a.continuous).apply_eq_of_preconnectedSpace x y

def constant {T : Type w} [TopologicalSpace T] (d) (a : T) :
    (Singular.obj (TopCat.of T)).obj d :=
  ULift.up (TopCat.ofHom (ContinuousMap.const (Dom.{w} d) a))

theorem discreteIso : Specs.JointFoundations.FND08.IntervalHom.discreteIso.{w} := by
  intro T _ _
  let e (d) : (Singular.obj (TopCat.of T)).obj d ≃ T :=
    { toFun := fun a => value a (point d)
      invFun := constant d
      left_inv := by
        intro a
        apply congrArg (fun f : C(Dom.{w} d,T) => ULift.up.{0} (TopCat.ofHom f))
          (show ContinuousMap.const _ (value a (point d)) = value a from
            ContinuousMap.ext fun t => same (value a) _ t)
      right_inv := fun _ => rfl }
  refine ⟨NatIso.ofComponents (fun d => (e d).toIso) ?_, fun d a t => same (value a) _ t⟩
  intro d b θ
  apply ConcreteCategory.hom_ext
  intro a
  exact same (value a) (SimplexCategory.toTop.map θ.unop (point b)) (point d)

abbrev Ops (I : Type w) [Finite I] := (cubes 1).Op (fun _ : I => ()) ()
variable {I : Type w} [Finite I]
lemma orderSame {d} (a : (Ops I).obj d) (x y : Dom.{w} d) :
    intervalOrder (value (T := LittleCubes 1 I) a x) = intervalOrder (value (T := LittleCubes 1 I) a y) := by
  let : TopologicalSpace (IntervalOrders I) := ⊥
  have : DiscreteTopology (IntervalOrders I) := discreteTopology_bot _
  exact same ((ContinuousMap.mk intervalOrder cont).comp (value (T := LittleCubes 1 I) a)) x y

def orderMap : Comparison.{w} where
  color := id
  map {d I _ _ _} a := intervalOrder (value (T := LittleCubes 1 I) a (point d))
  natural := by
    intro d e θ I _ x z a
    exact orderSame (I := I) a (point d) (SimplexCategory.toTop.map θ.unop (point e))
  map_reindex := by intros; rfl
  map_unit := by intro d z; exact morphism.map_unit z
  map_subst := by
    intro d J _ I _ y z x g f
    exact morphism.map_subst (I := I) (y := y) (x := x) (z := z)
      (value (T := LittleCubes 1 J) g (point d))
      (fun j => value (T := LittleCubes 1 (I j)) (f j) (point d))

theorem localKan : Specs.JointFoundations.FND08.IntervalHom.localKan.{w} := by
  intro n _
  refine ⟨⟨_, SOp.realizes _⟩, fun I _ => singularKan (TopCat.of (LittleCubes n I)), ?_⟩
  exact SOp.kan (cubes n) (fun {I} _ _ _ => singularKan (TopCat.of (LittleCubes n I)))

structure Split {X Y : SSet.{w}} (p : X ⟶ Y) where
  s : Y ⟶ X
  right : s ≫ p = 𝟙 Y
  H : SSet.Homotopy (p ≫ s) (𝟙 X)

lemma Split.equiv {X Y : SSet.{w}} {p : X ⟶ Y} (D : Split p) :
    SimplicialHomotopyEquivalence p :=
  ⟨D.s, .rel _ _ ⟨D.H⟩, by rw [D.right]; exact .refl _⟩

def opSplit (I : Type w) [Finite I] : Split (opMap orderMap I) := by
  let : TopologicalSpace (IntervalOrders I) := ⊥
  have : DiscreteTopology (IntervalOrders I) := discreteTopology_bot _
  let s := fun o : IntervalOrders I => (realize o).choose
  have hs (o) : intervalOrder (s o) = o := (realize o).choose_spec
  have cs : Continuous s := continuous_of_discreteTopology
  let g : target.Op (fun _ : I => ()) () ⟶ Ops I :=
    { app := fun d => ↾fun o => constant d (s o)
      naturality := by intros; rfl }
  refine ⟨g, ?_, ?_⟩
  · apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ (fun o => hs o)
  let T := TopCat.of (LittleCubes 1 I)
  let r : T ⟶ T := TopCat.ofHom ⟨fun a => s (intervalOrder a), cs.comp cont⟩
  let K : TopCat.Homotopy r (𝟙 T) :=
    { toFun := fun p => slide p.1 (s (intervalOrder p.2)) p.2 (hs _)
      continuous_toFun := slide_cont (cs.comp cont) continuous_id (fun a => hs (intervalOrder a))
      map_zero_left := fun a => slide_start _ a (hs _)
      map_one_left := fun a => slide_end _ a (hs _) }
  have E : opMap orderMap I ≫ g = Singular.map r := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    let b := value (T := LittleCubes 1 I) a
    exact congrArg (fun f : C(Dom.{w} d,LittleCubes 1 I) => ULift.up.{0} (TopCat.ofHom f))
      (show ContinuousMap.const _ (s (intervalOrder (b (point d)))) = r.hom.comp b from
        ContinuousMap.ext fun t => congrArg s (orderSame (I := I) a (point d) t))
  rw [E]
  exact TopCat.Homotopy.toSSet K

variable (X Y : Obj (cubes.{w} 1))
variable (F : Comparison.{w}) (D : ∀ (I : Type w) [Finite I], Split (opMap F I))

def totalSection : hom target.{w} X Y ⟶ hom (cubes.{w} 1) X Y where
  app d := ↾fun a => ⟨a.1, fun j => (D (Block.{w} a.1 j)).s.app d (a.2 j)⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact ConcreteCategory.congr_hom ((D (Block.{w} a.1 j)).s.naturality θ) (a.2 j)

def totalSlide : hom (cubes.{w} 1) X Y ⊗ Δ[1] ⟶ hom (cubes.{w} 1) X Y where
  app d := ↾fun a => ⟨a.1.1, fun j =>
    (D (Block.{w} a.1.1 j)).H.h.app d (a.1.2 j, a.2)⟩
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact ConcreteCategory.congr_hom ((D (Block.{w} a.1.1 j)).H.h.naturality θ)
      ((a.1.2 j, a.2) : (Ops (Block.{w} a.1.1 j) ⊗ Δ[1]).obj d)

def totalSplit : Split (totalMap F X Y) where
  s := totalSection X Y F D
  right := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext j
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (D (Block.{w} a.1 j)).right d) (a.2 j)
  H := {
    h := totalSlide X Y F D
    h₀ := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (D (Block.{w} a.1 j)).H.h₀ d) (a.2 j)
    h₁ := by
      apply NatTrans.ext
      funext d
      apply ConcreteCategory.hom_ext
      intro a
      refine Sigma.ext rfl (heq_of_eq ?_)
      funext j
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (D (Block.{w} a.1 j)).H.h₁ d) (a.2 j)
    rel := by apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, ⟨⟩⟩, _⟩
  }

open SSet

/-- Transport an extension from the section to the given boundary.
For positive dimension its image is already determined by a single face. -/
lemma Split.lifts {K : SSet.{w}} [KanComplex K] {T : Type w}
    {p : K ⟶ (Functor.const _).obj T} (D : Split p) : IsTrivialKanFibration p := by
  intro n
  constructor
  intro a b sq
  cases n with
  | zero =>
    exact ⟨⟨⟨b ≫ D.s, boundary.hom_ext₀, by rw [Category.assoc, D.right, Category.comp_id]⟩⟩⟩
  | succ n =>
    have e := KanContract.transport (BoundaryInclusion (n+1)) (a ▷ Δ[1] ≫ D.H.h)
    rw [ι₀_comp_assoc, ι₁_comp_assoc, D.H.h₀, D.H.h₁, Category.comp_id] at e
    obtain ⟨c,hc⟩ := e.mp ⟨b ≫ D.s, by rw [← Category.assoc, ← sq.w, Category.assoc]⟩
    refine ⟨⟨⟨c,hc,?_⟩⟩⟩
    have eq : stdSimplex.δ (0 : Fin (n+2)) ≫ (c ≫ p) = stdSimplex.δ 0 ≫ b := by
      rw [← boundary.ι_ι, Category.assoc, Category.assoc]
      change boundary.ι 0 ≫ BoundaryInclusion (n+1) ≫ c ≫ p =
        boundary.ι 0 ≫ BoundaryInclusion (n+1) ≫ b
      rw [← Category.assoc (BoundaryInclusion _), hc, sq.w]
    apply SSet.yonedaEquiv.injective
    have h := congrArg SSet.yonedaEquiv eq
    rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
    exact h

theorem induced_map_eq : (SOp.induced F).map X Y = totalMap F X Y := rfl

theorem comparison : Specs.JointFoundations.FND08.IntervalHom.comparison.{w} := by
  refine ⟨orderMap, fun I _ d a t => orderSame (I := I) a (point d) t,
    fun I _ => (opSplit I).equiv, ?_⟩
  intro A B
  have : KanComplex (hom (cubes.{w} 1) A B) := (localKan 1 le_rfl).2.2 A B
  refine ⟨(totalSplit A B orderMap opSplit).equiv, ?_⟩
  exact Split.lifts (T := Σ f : A.1 ⟶ B.1, Over Specs.JointFoundations.FND08.assValue.{w}
    f A.2 B.2) (p := totalMap orderMap A B) (totalSplit A B orderMap opSplit)

end JointFoundations.FND08.IntervalHom
