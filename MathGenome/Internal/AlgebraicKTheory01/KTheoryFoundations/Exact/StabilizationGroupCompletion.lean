import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Exact.StabilizationGroupCompletion
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Exact.StabilizationCompletionHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.LoopHomologyWhitehead
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.StrictMonoidalBarComparison
import Mathlib.CategoryTheory.Monoidal.Transport
import Batteries.Tactic.OpenPrivate

/-! The homotopy group completion of the direct-sum core. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Convexity MonoidalCategory Opposite P202Specs.Topology
open scoped Simplicial Topology unitInterval

universe u

set_option backward.isDefEq.respectTransparency false

namespace KTheoryFoundations.StabilizationGroupCompletion

open TopologyModelSpec ReducedBarSpec StabilizationGroupCompletionSpec
open ReducedBarRealizationComparisonSpec (classifyingModel classifyingModelMap)
open Topology.ReducedBarRealizationComparison (classifyingPowerComparison classifyingProductComparison)
open scoped KTheoryFoundations.Stabilization

open private classifyingModelIso classifyingModelMap_comp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBarRealizationComparison
open private realizedNerveMap_vertex from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

private theorem classifyingModelMap_vertex {C D : Type u} [SmallCategory C] [SmallCategory D]
    (F : C ⥤ D) (x : C) :
    classifyingModelMap F (classifyingVertex x) = classifyingVertex (F.obj x) :=
  realizedNerveMap_vertex F x

private theorem classifyingModel_joined_arrow {C : Type u} [SmallCategory C] {x y : C}
    (f : x ⟶ y) :
    Joined (X := classifyingModel C) (classifyingVertex x) (classifyingVertex y) :=
  (show Joined (classifyingVertex x) (classifyingVertex y) from ⟨Topology.classifyingEdge f⟩).map
    (classifyingModelIso C).inv.hom.continuous

private theorem exists_joined_classifyingVertex (C : Type u) [SmallCategory C]
    (a : classifyingModel C) :
    ∃ x : C, Joined (X := classifyingModel C) (classifyingVertex x) a := by
  obtain ⟨n, s, t, ht⟩ := Topology.exists_simplexMap_eq (nerve C) a
  let i : ⦋0⦌ ⟶ n := SimplexCategory.const _ _ 0
  let t₀ : simplex.obj ⦋0⦌ := default
  have he : simplexMap s (simplex.map i t₀) = classifyingVertex (s.obj 0) := by
    have h := ConcreteCategory.congr_hom (Topology.simplexOperators i s) t₀
    have hs : (nerve C).map i.op s = nerveEquiv.symm (s.obj 0) :=
      nerveEquiv.injective rfl
    rw [hs] at h
    exact h
  let j := (simplexMap s ≫ (classifyingModelIso C).inv)
  have H : Joined (j (simplex.map i t₀)) (j t) :=
    (PathConnectedSpace.joined (simplex.map i t₀) t).map j.hom.continuous
  change Joined ((classifyingModelIso C).inv (simplexMap s (simplex.map i t₀)))
    ((classifyingModelIso C).inv (simplexMap s t)) at H
  rw [he, ht] at H
  exact ⟨s.obj 0, H⟩

section Grouplike

open MonoidalString

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

private abbrev categoryRow (n : ℕ) := (monoidalCategorySpace C).space.obj (op ⦋n⦌)

private abbrev liftVertex (x : C) : categoryRow C 1 :=
  classifyingVertex ((firstRowLift C).obj x)

private theorem liftVertex_unit :
    liftVertex C (𝟙_ C) = monoidalUnit (monoidalCategorySpace C) := by
  let B := monoidalCategorySpace C
  let q : B.space.obj (op ⦋0⦌) := classifyingVertex (MonoidalString.unit C ⦋0⦌)
  change classifyingVertex ((firstRowLift C).obj (𝟙_ C)) =
    B.space.map (SimplexCategory.σ (0 : Fin 1)).op B.zero
  rw [B.eq_zero q |>.symm]
  change classifyingVertex ((firstRowLift C).obj (𝟙_ C)) =
    classifyingModelMap (restrict (SimplexCategory.σ (0 : Fin 1))) q
  rw [show q = classifyingVertex (MonoidalString.unit C ⦋0⦌) from rfl,
    classifyingModelMap_vertex]
  have h : (firstRowLift C).obj (𝟙_ C) = MonoidalString.unit C ⦋1⦌ := by
    classical
    simp [firstRowLift, firstRowObject]
  exact congrArg classifyingVertex h

private theorem exists_joined_liftVertex (a : categoryRow C 1) :
    ∃ x : C, Joined (liftVertex C x) a := by
  obtain ⟨X, hX⟩ := exists_joined_classifyingVertex (MonoidalString C ⦋1⦌) a
  let x := (evalOne C).obj X
  let e : (firstRowLift C).obj x ≅ X :=
    (firstRowEquivalence C).functor.preimageIso (firstRowObjectIso C x)
  exact ⟨x, (classifyingModel_joined_arrow e.hom).trans hX⟩

private theorem restrictVertex_joined {n : ℕ} (a : ⦋1⦌ ⟶ ⦋n⦌)
    (T : MonoidalString C ⦋n⦌) (x : C)
    (e : T.obj (a.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)) ≅ x) :
    Joined ((monoidalCategorySpace C).space.map a.op (classifyingVertex T)) (liftVertex C x) := by
  let R := (restrict (C := C) a).obj T
  change Joined (classifyingModelMap (restrict (C := C) a) (classifyingVertex T)) (liftVertex C x)
  rw [classifyingModelMap_vertex]
  let i : R ≅ (firstRowLift C).obj x := (firstRowEquivalence C).functor.preimageIso
    (e ≪≫ (firstRowObjectIso C x).symm)
  exact classifyingModel_joined_arrow i.hom

private theorem exists_joined_triangle (x y : C) (h : Joined (X := classifyingModel C)
    (classifyingVertex (x ⊗ y)) (classifyingVertex (𝟙_ C))) :
    ∃ p : categoryRow C 2,
      Joined ((monoidalCategorySpace C).space.map (SimplexCategory.δ 2).op p) (liftVertex C x) ∧
      Joined ((monoidalCategorySpace C).space.map (SimplexCategory.δ 0).op p) (liftVertex C y) ∧
      Joined ((monoidalCategorySpace C).space.map (SimplexCategory.δ 1).op p)
        (monoidalUnit (monoidalCategorySpace C)) := by
  let v : Fin 2 → C := ![x, y]
  let T := stringOfEdges 2 v
  let a : (0 : Fin 3) ≤ 1 := by decide
  let b : (1 : Fin 3) ≤ 2 := by decide
  have ha : T.obj a ≅ x := oneEdgeIso 2 v 0
  have hb : T.obj b ≅ y := oneEdgeIso 2 v 1
  have hc : T.obj (a.trans b) ≅ x ⊗ y :=
    letI := T.join_iso a b
    (asIso (T.join a b)).symm ≪≫ tensorIso ha hb
  refine ⟨classifyingVertex T,
    restrictVertex_joined C (SimplexCategory.δ 2) T x ha,
    restrictVertex_joined C (SimplexCategory.δ 0) T y hb, ?_⟩
  have hh : Joined (liftVertex C (x ⊗ y)) (liftVertex C (𝟙_ C)) := by
    have H := h.map (classifyingModelMap (firstRowLift C)).hom.continuous
    change Joined (classifyingModelMap (firstRowLift C) (classifyingVertex (x ⊗ y)))
      (classifyingModelMap (firstRowLift C) (classifyingVertex (𝟙_ C))) at H
    rw [classifyingModelMap_vertex, classifyingModelMap_vertex] at H
    exact H
  rw [← liftVertex_unit C]
  exact (restrictVertex_joined C (SimplexCategory.δ 1) T (x ⊗ y) hc).trans hh

/-- A two-sided inverse on classifying-space components provides the two
triangles required for the group-like reduced bar condition. -/
theorem monoidalCategoryBar_isGrouplike_of_vertices
    (h : ∀ x : C, ∃ y : C,
      Joined (X := classifyingModel C) (classifyingVertex (x ⊗ y)) (classifyingVertex (𝟙_ C)) ∧
      Joined (X := classifyingModel C) (classifyingVertex (y ⊗ x)) (classifyingVertex (𝟙_ C))) :
    BarDeloopingSpec.IsGrouplike (monoidalCategoryBar C) := by
  intro a
  obtain ⟨x, hx⟩ := exists_joined_liftVertex C a
  obtain ⟨y, hxy, hyx⟩ := h x
  obtain ⟨p, hp₀, hp₁, hp₂⟩ := exists_joined_triangle C x y hxy
  obtain ⟨q, hq₀, hq₁, hq₂⟩ := exists_joined_triangle C y x hyx
  exact ⟨liftVertex C y, p, q, hp₀.trans hx, hp₁, hp₂, hq₀, hq₁.trans hx, hq₂⟩

end Grouplike

section Fractions

open Specs.C07
open scoped KTheoryFoundations.Stabilization

variable (E : Type u) [SmallCategory E] [Preadditive E] [HasFiniteBiproducts E]

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- Interchanging numerator and denominator gives a component inverse.
A common-addition arrow out of the zero pair reaches their sum. -/
theorem fractionBar_isGrouplike :
    BarDeloopingSpec.IsGrouplike (monoidalCategoryBar (Fractions E)) := by
  apply monoidalCategoryBar_isGrouplike_of_vertices
  intro x
  let L := x.obj false
  let P := x.obj true
  let y : Fractions E := pair P L
  let f : (𝟙_ (Fractions E)) ⟶ x ⊗ y :=
    Slots.arrow ⟨L ⊞ P, fun b ↦ match b with
      | false => rightUnit (L ⊞ P)
      | true => rightUnit (L ⊞ P) ≪≫ biprod.braiding L P⟩
  let g : (𝟙_ (Fractions E)) ⟶ y ⊗ x :=
    Slots.arrow ⟨L ⊞ P, fun b ↦ match b with
      | false => rightUnit (L ⊞ P) ≪≫ biprod.braiding L P
      | true => rightUnit (L ⊞ P)⟩
  exact ⟨y, (classifyingModel_joined_arrow f).symm, (classifyingModel_joined_arrow g).symm⟩

end Fractions

open Specs.C07 in
/-- The loop of the bar of the inclusion is an integral homology equivalence.
Its pointed CW models allow the homology Whitehead theorem for loop maps. -/
theorem stabilizationGroupCompletion :
    StabilizationGroupCompletionSpec.stabilizationGroupCompletion.{u} := by
  intro E _ _ _
  let M : MonoidalCategory (Core E) := Stabilization.coreMonoidal
  let N : MonoidalCategory (Fractions E) := Stabilization.sumMonoidal
  let F : (inclusion (E := E)).CoreMonoidal := Stabilization.inclusionMonoidal
  refine ⟨M, N, rfl, rfl, F, HEq.rfl, fun _ _ ↦ HEq.rfl, ?_⟩
  let := F.toMonoidal
  let B := monoidalCategoryBar (Core E)
  let D := monoidalCategoryBar (Fractions E)
  let f := monoidalCategorySpaceMap (inclusion (E := E))
  have hg := fractionBar_isGrouplike E
  have hd := Topology.ReducedBarRealizationComparison.monoidalClassifyingUnit_hasHomotopyInverse
    (Fractions E) hg
  obtain ⟨G, S, R, hS, hSegal⟩ := Exact.StabilizationGammaModel.coreGammaComparison E M rfl
  have hLoc : StabilizationCompletionHomologySpec.HomologyLocalizationAt S :=
    GroupCompletionHomology.groupCompletionHomology S
  have hh := Exact.StabilizationCompletionHomology.inclusionLoopMap_homology_isIso
    E M N rfl rfl F HEq.rfl (fun _ _ ↦ HEq.rfl) G S R hS hSegal hLoc hd
  have hweak : IsWeakEquivalence (completionMap f).map := by
    obtain ⟨A, tA, cA, a, _, ⟨eA⟩⟩ := Topology.ReducedBarRealizationComparison.barLoopCW B
    obtain ⟨W, tW, cW, w, _, ⟨eW⟩⟩ := Topology.ReducedBarRealizationComparison.barLoopCW D
    let : TopologicalSpace A := tA
    let : P202.Cellular.CWStructure A := cA
    let : TopologicalSpace W := tW
    let : P202.Cellular.CWStructure W := cW
    exact LoopHomologyWhitehead.loopMap_weakEquivalence_of_homologyIso
      (basedRealizeMap f) eA eW hh
  exact Topology.ReducedBarRealizationComparison.compareMonoidalClassifyingSpaces
    (inclusion (E := E)) hg hweak

section StrictWords

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

@[reassoc] private theorem appendIso_right (w : List C) :
    (appendIso C w []).hom ≫ eqToHom (congrArg (wordValue C) (List.append_nil w)) =
      (ρ_ (wordValue C w)).hom := by
  induction w with
  | nil => exact (Category.comp_id _).trans unitors_equal
  | cons x w ih =>
    simp only [appendIso, Iso.trans_hom, whiskerLeftIso_hom, wordValue,
      rightUnitor_tensor_hom, Category.assoc]
    rw [← ih]
    simp only [whiskerLeft_comp, whiskerLeft_eqToHom]

@[reassoc] private theorem appendIso_assoc (v w z : List C) :
    ((appendIso C v w).hom ▷ wordValue C z) ≫ (appendIso C (v ++ w) z).hom ≫
      eqToHom (congrArg (wordValue C) (List.append_assoc v w z)) =
    (α_ (wordValue C v) (wordValue C w) (wordValue C z)).hom ≫
      (wordValue C v ◁ (appendIso C w z).hom) ≫ (appendIso C v (w ++ z)).hom := by
  induction v with
  | nil =>
    simp only [List.nil_append, eqToHom_refl, Category.comp_id, appendIso, wordValue]
    rw [leftUnitor_naturality, leftUnitor_tensor_hom]
    simp
  | cons x v ih =>
    have e : eqToHom (congrArg (wordValue C) (List.append_assoc (x :: v) w z)) =
        x ◁ eqToHom (congrArg (wordValue C) (List.append_assoc v w z)) :=
      (whiskerLeft_eqToHom x _).symm
    rw [e]
    simp only [List.cons_append, appendIso, Iso.trans_hom, whiskerLeftIso_hom, wordValue,
      comp_whiskerRight, Category.assoc]
    rw [associator_naturality_middle_assoc x (appendIso C v w).hom (wordValue C z)]
    simp only [← whiskerLeft_comp]
    rw [ih]
    simp only [whiskerLeft_comp]
    rw [pentagon_assoc, ← associator_naturality_right_assoc]

abbrev concatWords (v w : Words C) : Words C := (show List C from v) ++ (show List C from w)

def wordTensor {v v' w w' : Words C} (f : v ⟶ v') (g : w ⟶ w') :
    concatWords C v w ⟶ concatWords C v' w' :=
  (appendWords C).map (X := (v, w)) (Y := (v', w')) (f, g)

@[reassoc] private theorem wordTensor_eval {v v' w w' : Words C} (f : v ⟶ v') (g : w ⟶ w') :
    (appendIso C v w).hom ≫ (wordTensor C f g).hom =
      (f.hom ⊗ₘ g.hom) ≫ (appendIso C v' w').hom := by
  change (appendIso C v w).hom ≫ (appendIso C v w).inv ≫ _ = _
  simp only [Iso.hom_inv_id_assoc]

/-- The two parenthesizations of concatenating word morphisms agree
after transport along list associativity. -/
theorem wordTensor_assoc {v v' w w' z z' : Words C}
    (f : v ⟶ v') (g : w ⟶ w') (h : z ⟶ z') :
    wordTensor C (wordTensor C f g) h ≫
      eqToHom (show concatWords C (concatWords C v' w') z' = concatWords C v' (concatWords C w' z') from
        List.append_assoc _ _ _) =
    eqToHom (show concatWords C (concatWords C v w) z = concatWords C v (concatWords C w z) from
      List.append_assoc _ _ _) ≫ wordTensor C f (wordTensor C g h) := by
  apply InducedCategory.hom_ext
  change (evaluateWords C).map (_ ≫ _) = (evaluateWords C).map (_ ≫ _)
  simp only [Functor.map_comp, eqToHom_map]
  change (wordTensor C (wordTensor C f g) h).hom ≫
      eqToHom (congrArg (wordValue C) (List.append_assoc v' w' z')) =
    eqToHom (congrArg (wordValue C) (List.append_assoc v w z)) ≫
      (wordTensor C f (wordTensor C g h)).hom
  apply (cancel_epi (((appendIso C v w).hom ▷ wordValue C z) ≫
    (appendIso C (concatWords C v w) z).hom)).mp
  simp only [Category.assoc, wordTensor_eval_assoc,
    whiskerRight_comp_tensorHom_assoc, wordTensor_eval]
  rw [← tensorHom_comp_whiskerRight_assoc, appendIso_assoc C v' w' z',
    appendIso_assoc_assoc C v w z, associator_naturality_assoc]
  simp only [wordTensor_eval, whiskerLeft_comp_tensorHom_assoc,
    tensorHom_comp_whiskerLeft_assoc]

/-- The empty word acts on the left by the identity functor. -/
theorem wordTensor_left {v w : Words C} (f : v ⟶ w) :
    wordTensor C (𝟙 (show Words C from [])) f = f := by
  apply InducedCategory.hom_ext
  apply (cancel_epi (appendIso C [] v).hom).mp
  rw [wordTensor_eval]
  change (𝟙 (𝟙_ C) ⊗ₘ f.hom) ≫ (λ_ (wordValue C w)).hom =
    (λ_ (wordValue C v)).hom ≫ f.hom
  rw [id_tensorHom, leftUnitor_naturality]

/-- The empty word acts on the right by the identity after transport
along the right unit law for lists. -/
theorem wordTensor_right {v w : Words C} (f : v ⟶ w) :
    wordTensor C f (𝟙 (show Words C from [])) ≫
      eqToHom (show concatWords C w [] = w from List.append_nil _) =
    eqToHom (show concatWords C v [] = v from List.append_nil _) ≫ f := by
  apply InducedCategory.hom_ext
  change (evaluateWords C).map (_ ≫ _) = (evaluateWords C).map (_ ≫ _)
  simp only [Functor.map_comp, eqToHom_map]
  change (wordTensor C f (𝟙 (show Words C from []))).hom ≫
      eqToHom (congrArg (wordValue C) (List.append_nil w)) =
    eqToHom (congrArg (wordValue C) (List.append_nil v)) ≫ f.hom
  apply (cancel_epi (appendIso C v []).hom).mp
  simp only [wordTensor_eval_assoc, appendIso_right_assoc, appendIso_right]
  change (f.hom ⊗ₘ 𝟙 (𝟙_ C)) ≫ (ρ_ (wordValue C w)).hom =
    (ρ_ (wordValue C v)).hom ≫ f.hom
  rw [tensorHom_id, rightUnitor_naturality]

/-- A word morphism together with its endpoints, so equality retains the
transport required by the strict list laws. -/
private structure WordArrow where
  source : Words C
  target : Words C
  hom : source ⟶ target

private def wordArrowOf {x y : Words C} (f : x ⟶ y) : WordArrow C := ⟨x, y, f⟩

private theorem WordArrow.ext {p q : WordArrow C}
    (hs : p.source = q.source) (ht : p.target = q.target)
    (h : p.hom ≫ eqToHom ht = eqToHom hs ≫ q.hom) : p = q := by
  obtain ⟨s, t, f⟩ := p
  obtain ⟨s', t', g⟩ := q
  dsimp at hs ht
  subst s'
  subst t'
  simpa using h

private instance : Monoid (WordArrow C) where
  one := wordArrowOf C (𝟙 (show Words C from []))
  mul p q := wordArrowOf C (wordTensor C p.hom q.hom)
  one_mul p := by
    obtain ⟨s, t, f⟩ := p
    exact congrArg (wordArrowOf C) (wordTensor_left C f)
  mul_one p := by
    apply WordArrow.ext C (List.append_nil _) (List.append_nil _)
    exact wordTensor_right C p.hom
  mul_assoc p q r := by
    apply WordArrow.ext C (List.append_assoc _ _ _) (List.append_assoc _ _ _)
    exact wordTensor_assoc C p.hom q.hom r.hom

private theorem wordBlock_arrow {n : ℕ} {v w : Fin n → Words C} (f : v ⟶ w) :
    wordArrowOf C ((wordBlock C n).map f) = (List.ofFn (fun i ↦ wordArrowOf C (f i))).prod := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons]
    let z (x : Fin (n + 1) → Words C) : Fin n → Words C := fun i ↦ x i.succ
    let g : z v ⟶ z w := fun i ↦ f i.succ
    rw [← ih g]
    rfl

private theorem ofFn_interval {A : Type u} (x : ℕ → A) (a n : ℕ) :
    List.ofFn (fun i : Fin n ↦ x (a + i.val)) = (List.range' a n).map x := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, List.range'_succ, List.map_cons]
    congr 1
    simpa only [Fin.val_succ, Nat.add_assoc, Nat.add_comm 1] using ih (a + 1)

private abbrev wordArrowExtension {n : ℕ} {v w : Fin n → Words C} (f : v ⟶ w) : ℕ → WordArrow C :=
  entries (fun i ↦ wordArrowOf C (f i))

private theorem wordOperator_arrow {m n : SimplexCategory} (f : m ⟶ n)
    {v w : Fin n.len → Words C} (h : v ⟶ w) (i : Fin m.len) :
    wordArrowOf C ((wordOperator C f).map h i) =
      block (wordArrowExtension C h) (vertexIndex f i) (vertexIndex f (i.val + 1) - vertexIndex f i) := by
  have hL : vertexIndex f i.val = (f.toOrderHom i.castSucc).val :=
    dite_eq_left (Nat.le_of_lt i.isLt)
  have hR : vertexIndex f (i.val + 1) = (f.toOrderHom i.succ).val :=
    dite_eq_left i.isLt
  rw [hL, hR]
  let l := f.toOrderHom i.castSucc
  let r := f.toOrderHom i.succ
  change wordArrowOf C ((wordBlock C (r.val - l.val)).map
    (fun j : Fin (r.val - l.val) ↦ h ⟨l.val + j.val, by
      have := j.isLt
      have := r.isLt
      omega⟩)) = _
  rw [wordBlock_arrow, block, ← ofFn_interval]
  congr 1
  apply congrArg List.ofFn
  funext j
  have hj : l.val + j.val < n.len := by have := j.isLt; have := r.isLt; omega
  change wordArrowOf C (h ⟨l.val + j.val, hj⟩) =
    (if hj' : l.val + j.val < n.len then wordArrowOf C (h ⟨l.val + j.val, hj'⟩) else 1)
  rw [dite_eq_left hj]

private theorem wordFunctors_ext {S : Type u} [SmallCategory S] {m : ℕ}
    {F G : S ⥤ (Fin m → Words C)}
    (h : ∀ {v w : S} (f : v ⟶ w) (i : Fin m),
      wordArrowOf C (F.map f i) = wordArrowOf C (G.map f i)) :
    F = G := by
  let e (v : S) (i : Fin m) : F.obj v i = G.obj v i :=
    congrArg WordArrow.source (h (𝟙 v) i)
  refine CategoryTheory.Functor.ext (F := F) (G := G) (fun v ↦ funext (e v)) ?_
  intro v w f
  funext i
  have E := h f i
  have hh : HEq (F.map f i) (G.map f i) := by
    injection E
  change F.map f i = ((eqToHom (funext (e v)) : F.obj v ⟶ G.obj v) i) ≫
    G.map f i ≫ ((eqToHom (funext (e w)).symm : G.obj w ⟶ F.obj w) i)
  rw [CategoryTheory.Functor.eqToHom_proj, CategoryTheory.Functor.eqToHom_proj]
  exact (conj_eqToHom_iff_heq _ _ (e v i) (e w i)).2 hh

/-- The genuine word block operators satisfy the simplicial identities. -/
theorem wordBarLaws : WordBarLaws C where
  id n := by
    apply wordFunctors_ext C
    intro v w f i
    rw [wordOperator_arrow, vertexIndex_id _ (Nat.le_of_lt i.isLt),
      vertexIndex_id _ i.isLt, show i.val.succ - i.val = 1 by omega, block_one]
    exact dite_eq_left i.isLt
  comp {k m n} a b := by
    apply wordFunctors_ext C
    intro v w f i
    change wordArrowOf C ((wordOperator C (a ≫ b)).map f i) =
      wordArrowOf C ((wordOperator C a).map ((wordOperator C b).map f) i)
    rw [wordOperator_arrow, wordOperator_arrow, vertexIndex_comp a b (Nat.le_of_lt i.isLt),
      vertexIndex_comp a b i.isLt]
    let lo := vertexIndex a i.val
    let hi := vertexIndex a (i.val + 1)
    have hlo : lo ≤ hi := vertexIndex_mono a (Nat.le_succ _)
    have hhi : lo + (hi - lo) = hi := Nat.add_sub_of_le hlo
    have h := block_reindex (wordArrowExtension C f)
      (wordArrowExtension C ((wordOperator C b).map f)) (vertexIndex b)
      (vertexIndex_mono b) lo (hi - lo) (fun j _ hj ↦ by
        have hjm : j < m.len := (hj.trans_eq hhi).trans_le (vertexIndex_le a (i.val + 1))
        simp only [dite_eq_left hjm]
        exact wordOperator_arrow C b f ⟨j, hjm⟩)
    rw [hhi] at h
    exact h.symm


section WordMap

open CategoryTheory.Functor.LaxMonoidal

variable {D : Type u} [SmallCategory D] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

@[reassoc]
private theorem wordMapIso_append (v w : List C) :
    (appendIso D (v.map F.obj) (w.map F.obj)).hom ≫
      eqToHom (congrArg (wordValue D) (List.map_append (f := F.obj) (l₁ := v) (l₂ := w)).symm) ≫
      (wordMapIso F (v ++ w)).hom =
    ((wordMapIso F v).hom ⊗ₘ (wordMapIso F w).hom) ≫
      μ F (wordValue C v) (wordValue C w) ≫ F.map (appendIso C v w).hom := by
  induction v with
  | nil =>
    simp only [List.nil_append, eqToHom_refl, Category.id_comp, wordMapIso,
      appendIso, wordValue]
    change (λ_ _).hom ≫ (wordMapIso F w).hom =
      (ε F ⊗ₘ (wordMapIso F w).hom) ≫ μ F (𝟙_ C) (wordValue C w) ≫
        F.map (λ_ (wordValue C w)).hom
    rw [ε_tensorHom_comp_μ_assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id,
      ← leftUnitor_naturality]
  | cons x v ih =>
    have e : eqToHom (congrArg (wordValue D) (List.map_append (f := F.obj) (l₁ := x :: v) (l₂ := w)).symm) =
        F.obj x ◁ eqToHom (congrArg (wordValue D) (List.map_append (f := F.obj) (l₁ := v) (l₂ := w)).symm) :=
      (whiskerLeft_eqToHom (F.obj x) _).symm
    rw [e]
    let W (xs : List C) := wordValue D (xs.map F.obj)
    let V := wordValue C
    let p := eqToHom (congrArg (wordValue D)
      (List.map_append (f := F.obj) (l₁ := v) (l₂ := w)).symm)
    change
      ((α_ (F.obj x) (W v) (W w)).hom ≫
        F.obj x ◁ (appendIso D (v.map F.obj) (w.map F.obj)).hom) ≫
      F.obj x ◁ p ≫ (F.obj x ◁ (wordMapIso F (v ++ w)).hom ≫ μ F x (V (v ++ w))) =
      (((F.obj x ◁ (wordMapIso F v).hom) ≫ μ F x (V v)) ⊗ₘ (wordMapIso F w).hom) ≫
        μ F (x ⊗ V v) (V w) ≫
        F.map ((α_ x (V v) (V w)).hom ≫ x ◁ (appendIso C v w).hom)
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc]
    simp only [Category.assoc]
    rw [ih]
    simp only [whiskerLeft_comp, Category.assoc, F.map_comp]
    rw [← tensorHom_comp_whiskerRight_assoc, associativity_assoc]
    have h := associator_naturality (𝟙 (F.obj x)) (wordMapIso F v).hom (wordMapIso F w).hom
    simp only [id_tensorHom] at h
    rw [reassoc_of% h, μ_natural_right F x (appendIso C v w).hom]

private theorem mapWords_eval {v w : Words C} (f : v ⟶ w) :
    ((mapWords F).map f).hom ≫ (wordMapIso F w).hom =
      (wordMapIso F v).hom ≫ F.map f.hom := by
  change ((wordMapIso F v).hom ≫ F.map f.hom ≫ (wordMapIso F w).inv) ≫ _ = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem mapWords_concat (v w : Words C) :
    (mapWords F).obj (concatWords C v w) = concatWords D ((mapWords F).obj v) ((mapWords F).obj w) :=
  List.map_append

/-- A strong monoidal functor induces a strictly multiplicative map of
word morphisms, transporting endpoints along list-map distributivity. -/
theorem mapWords_tensor {v v' w w' : Words C} (f : v ⟶ v') (g : w ⟶ w') :
    (mapWords F).map (wordTensor C f g) ≫ eqToHom (mapWords_concat C F v' w') =
      eqToHom (mapWords_concat C F v w) ≫ wordTensor D ((mapWords F).map f) ((mapWords F).map g) := by
  apply InducedCategory.hom_ext
  change (evaluateWords D).map (_ ≫ _) = (evaluateWords D).map (_ ≫ _)
  simp only [Functor.map_comp, eqToHom_map]
  let ve := (wordMapIso F (concatWords C v w))
  let we := (wordMapIso F (concatWords C v' w'))
  let P := congrArg (wordValue D) ((List.map_append (f := F.obj) (l₁ := v) (l₂ := w)))
  let Q := congrArg (wordValue D) ((List.map_append (f := F.obj) (l₁ := v') (l₂ := w')))
  change (ve.hom ≫ F.map (wordTensor C f g).hom ≫ we.inv) ≫ eqToHom Q =
    eqToHom P ≫ (wordTensor D ((mapWords F).map f) ((mapWords F).map g)).hom
  apply (cancel_epi ((appendIso D (List.map F.obj v) (List.map F.obj w)).hom ≫ eqToHom P.symm)).mp
  apply (cancel_mono (eqToHom Q.symm ≫ we.hom)).mp
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.inv_hom_id, Category.comp_id, wordTensor_eval_assoc]
  have hTarget : (appendIso D ((mapWords F).obj v') ((mapWords F).obj w')).hom ≫
      eqToHom Q.symm ≫ we.hom =
      ((wordMapIso F v').hom ⊗ₘ (wordMapIso F w').hom) ≫
        μ F (wordValue C v') (wordValue C w') ≫ F.map (appendIso C v' w').hom :=
    wordMapIso_append C F v' w'
  rw [wordMapIso_append_assoc C F v w, hTarget]
  rw [← F.map_comp, wordTensor_eval, F.map_comp]
  rw [tensorHom_comp_tensorHom_assoc, mapWords_eval C F f, mapWords_eval C F g,
    ← tensorHom_comp_tensorHom_assoc, μ_natural_assoc]

private def mapWordArrow : WordArrow C →* WordArrow D where
  toFun p := wordArrowOf D ((mapWords F).map p.hom)
  map_one' := by
    change wordArrowOf D ((mapWords F).map (𝟙 (show Words C from []))) = _
    exact congrArg (wordArrowOf D) ((mapWords F).map_id [])
  map_mul' p q :=
    WordArrow.ext D (mapWords_concat C F _ _) (mapWords_concat C F _ _)
      (mapWords_tensor C F p.hom q.hom)

private theorem map_wordArrowExtension {n : ℕ} {v w : Fin n → Words C} (h : v ⟶ w) (j : ℕ) :
    mapWordArrow C F (wordArrowExtension C h j) =
      wordArrowExtension D ((Functor.pi (fun _ : Fin n ↦ mapWords F)).map h) j := by
  by_cases hj : j < n
  · simp only [dite_eq_left hj]
    rfl
  · simp only [dite_eq_right hj, map_one]

private theorem wordOperator_mapWords {m n : SimplexCategory} (f : m ⟶ n) :
    wordOperator C f ⋙ Functor.pi (fun _ : Fin m.len ↦ mapWords F) =
      Functor.pi (fun _ : Fin n.len ↦ mapWords F) ⋙ wordOperator D f := by
  apply wordFunctors_ext D
  intro v w h i
  let Fₙ := Functor.pi (fun _ : Fin n.len ↦ mapWords F)
  change mapWordArrow C F (wordArrowOf C ((wordOperator C f).map h i)) =
    wordArrowOf D ((wordOperator D f).map (Fₙ.map h) i)
  rw [wordOperator_arrow, wordOperator_arrow, block_map]
  exact block_congr _ _ (fun j _ _ ↦ map_wordArrowExtension C F h j)

/-- Applying the strong monoidal functor to every word defines a map
of the strict category-level reduced bar diagrams. -/
def wordBarCategoriesMap :
    wordBarCategories C (wordBarLaws C) ⟶ wordBarCategories D (wordBarLaws D) where
  app n := (Functor.pi (fun _ : Fin n.unop.len ↦ mapWords F)).toCatHom
  naturality _ _ f := congrArg Functor.toCatHom (wordOperator_mapWords C F f.unop)

/-- The corresponding map of the nerves in both simplicial directions. -/
def wordBarMap : (wordBar C (wordBarLaws C)).rows ⟶ (wordBar D (wordBarLaws D)).rows :=
  Functor.whiskerRight (wordBarCategoriesMap C F) nerveFunctor

end WordMap

end StrictWords

section WordRealizationComparison

open private classifyingMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private def classifyingProdIso (C D : Type u) [SmallCategory C] [SmallCategory D] :
    classifyingModel (C × D) ≅ kProd (classifyingModel C) (classifyingModel D) :=
  (classifyingProductComparison C D).choose

private theorem classifyingProdIso_apply {C D : Type u} [SmallCategory C] [SmallCategory D]
    (x : classifyingModel (C × D)) :
    (classifyingProdIso C D).hom x = (classifyingModelMap (CategoryTheory.Prod.fst C D) x,
      classifyingModelMap (CategoryTheory.Prod.snd C D) x) :=
  (classifyingProductComparison C D).choose_spec x

private theorem classifyingModelMap_id (C : Type u) [SmallCategory C] (x : classifyingModel C) :
    classifyingModelMap (𝟭 C) x = x := by
  exact ConcreteCategory.congr_hom ((classifyingSpace ⋙ kifyFunctor).map_id (Cat.of C)) x

private theorem classifyingModelMap_const {C : Type u} [SmallCategory C]
    (d : C) (x : classifyingModel C) :
    classifyingModelMap ((Functor.const C).obj d) x = classifyingVertex d :=
  DFunLike.congr_fun (classifyingMap_const d (D := C)) x

private theorem classifyingModelMap_pair {S C D : Type u} [SmallCategory S] [SmallCategory C]
    [SmallCategory D] (F : S ⥤ C) (G : S ⥤ D) (x : classifyingModel S) :
    (classifyingProdIso C D).hom (classifyingModelMap (F.prod' G) x) =
      (classifyingModelMap F x, classifyingModelMap G x) := by
  rw [classifyingProdIso_apply]
  apply Prod.ext
  · exact DFunLike.congr_fun (classifyingModelMap_comp (F.prod' G) (CategoryTheory.Prod.fst C D)).symm x
  · exact DFunLike.congr_fun (classifyingModelMap_comp (F.prod' G) (CategoryTheory.Prod.snd C D)).symm x

section WordMonoid

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

private abbrev wordClassifyingModel := classifyingModel (Words C)

private abbrev emptyWord : Words C := []

private def wordMul : kProd (wordClassifyingModel C) (wordClassifyingModel C) ⟶ wordClassifyingModel C :=
  (classifyingProdIso (Words C) (Words C)).inv ≫ classifyingModelMap (appendWords C)

private theorem wordMul_of_functors {S : Type u} [SmallCategory S] (F G : S ⥤ Words C)
    (x : classifyingModel S) :
    wordMul C (classifyingModelMap F x, classifyingModelMap G x) =
      classifyingModelMap (F.prod' G ⋙ appendWords C) x := by
  rw [← classifyingModelMap_pair F G x]
  change classifyingModelMap (appendWords C)
    ((classifyingProdIso (Words C) (Words C)).inv
      ((classifyingProdIso (Words C) (Words C)).hom (classifyingModelMap (F.prod' G) x))) = _
  rw [Iso.hom_inv_id_apply]
  exact DFunLike.congr_fun (classifyingModelMap_comp (F.prod' G) (appendWords C)).symm x

private theorem appendWords_leftUnit :
    (((Functor.const (Words C)).obj (emptyWord C)).prod' (𝟭 (Words C))) ⋙ appendWords C =
      𝟭 (Words C) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  change wordTensor C (𝟙 (emptyWord C)) f =
    eqToHom (show concatWords C [] x = x from rfl) ≫ f ≫
      eqToHom (show y = concatWords C [] y from rfl)
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using wordTensor_left C f

private theorem appendWords_rightUnit :
    ((𝟭 (Words C)).prod' ((Functor.const (Words C)).obj (emptyWord C))) ⋙ appendWords C =
      𝟭 (Words C) := by
  refine CategoryTheory.Functor.ext (fun x ↦ List.append_nil (show List C from x)) ?_
  intro x y f
  change wordTensor C f (𝟙 (emptyWord C)) =
    eqToHom (show concatWords C x [] = x from List.append_nil _) ≫ f ≫
      eqToHom (show y = concatWords C y [] from (List.append_nil _).symm)
  apply (cancel_mono (eqToHom (show concatWords C y [] = y from List.append_nil _))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using wordTensor_right C f

private abbrev WordTriple := (Words C × Words C) × Words C
private abbrev firstTwoWords : WordTriple C ⥤ (Words C × Words C) := CategoryTheory.Prod.fst _ _
private abbrev firstWord : WordTriple C ⥤ Words C := firstTwoWords C ⋙ CategoryTheory.Prod.fst _ _
private abbrev secondWord : WordTriple C ⥤ Words C := firstTwoWords C ⋙ CategoryTheory.Prod.snd _ _
private abbrev thirdWord : WordTriple C ⥤ Words C := CategoryTheory.Prod.snd _ _
private abbrev append12 : WordTriple C ⥤ Words C := (firstWord C).prod' (secondWord C) ⋙ appendWords C
private abbrev append23 : WordTriple C ⥤ Words C := (secondWord C).prod' (thirdWord C) ⋙ appendWords C

private theorem appendWords_assoc :
    (append12 C).prod' (thirdWord C) ⋙ appendWords C = (firstWord C).prod' (append23 C) ⋙ appendWords C := by
  let e (x : WordTriple C) :
      concatWords C (concatWords C x.1.1 x.1.2) x.2 =
        concatWords C x.1.1 (concatWords C x.1.2 x.2) :=
    List.append_assoc _ _ _
  refine CategoryTheory.Functor.ext (fun x ↦ e x) ?_
  intro x y f
  change wordTensor C (wordTensor C f.1.1 f.1.2) f.2 =
    eqToHom (e x) ≫ wordTensor C f.1.1 (wordTensor C f.1.2 f.2) ≫ eqToHom (e y).symm
  apply (cancel_mono (eqToHom (e y))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
    wordTensor_assoc C f.1.1 f.1.2 f.2

private theorem wordMul_leftUnit (x : wordClassifyingModel C) :
    wordMul C (classifyingVertex (emptyWord C), x) = x := by
  have h := wordMul_of_functors C ((Functor.const (Words C)).obj (emptyWord C)) (𝟭 (Words C)) x
  rw [classifyingModelMap_const, classifyingModelMap_id, appendWords_leftUnit, classifyingModelMap_id] at h
  exact h

private theorem wordMul_rightUnit (x : wordClassifyingModel C) :
    wordMul C (x, classifyingVertex (emptyWord C)) = x := by
  have h := wordMul_of_functors C (𝟭 (Words C)) ((Functor.const (Words C)).obj (emptyWord C)) x
  rw [classifyingModelMap_const, classifyingModelMap_id, appendWords_rightUnit, classifyingModelMap_id] at h
  exact h

private theorem wordMul_assoc (x y z : wordClassifyingModel C) :
    wordMul C (wordMul C (x, y), z) = wordMul C (x, wordMul C (y, z)) := by
  let e := classifyingProdIso (Words C) (Words C)
  let d := classifyingProdIso (Words C × Words C) (Words C)
  let w := d.inv (e.inv (x, y), z)
  have h := (classifyingProdIso_apply w).symm.trans (d.inv_hom_id_apply _)
  have h₁ : classifyingModelMap (firstTwoWords C) w = e.inv (x, y) := congrArg Prod.fst h
  have h₃ : classifyingModelMap (thirdWord C) w = z := congrArg Prod.snd h
  have h' := (classifyingProdIso_apply (e.inv (x, y))).symm.trans (e.inv_hom_id_apply _)
  have hx : classifyingModelMap (firstWord C) w = x := by
    rw [show classifyingModelMap (firstWord C) w = classifyingModelMap (CategoryTheory.Prod.fst _ _)
        (classifyingModelMap (firstTwoWords C) w) from
      DFunLike.congr_fun (classifyingModelMap_comp (firstTwoWords C) (CategoryTheory.Prod.fst _ _)) w,
      h₁]
    exact congrArg Prod.fst h'
  have hy : classifyingModelMap (secondWord C) w = y := by
    rw [show classifyingModelMap (secondWord C) w = classifyingModelMap (CategoryTheory.Prod.snd _ _)
        (classifyingModelMap (firstTwoWords C) w) from
      DFunLike.congr_fun (classifyingModelMap_comp (firstTwoWords C) (CategoryTheory.Prod.snd _ _)) w,
      h₁]
    exact congrArg Prod.snd h'
  rw [← hx, ← hy, ← h₃, wordMul_of_functors, wordMul_of_functors, wordMul_of_functors,
    wordMul_of_functors, appendWords_assoc]

/-- Word concatenation realizes to a strict topological monoid
with the compactly generated topology. -/
def wordTopologicalMonoid : TopologicalMonoid.{u} where
  space := wordClassifyingModel C
  monoid :=
    { one := classifyingVertex (emptyWord C)
      mul := fun x y ↦ wordMul C (x, y)
      one_mul := wordMul_leftUnit C
      mul_one := wordMul_rightUnit C
      mul_assoc := wordMul_assoc C }
  compactlyGenerated := kification_cg (classifyingSpace.obj (Cat.of (Words C)))
  continuous_mul := (wordMul C).hom.continuous

theorem wordTopologicalMonoid_product :
    IsWordMonoid C (wordTopologicalMonoid C) (Iso.refl _) := by
  refine ⟨rfl, fun x ↦ ?_⟩
  change wordMul C (classifyingModelMap (CategoryTheory.Prod.fst _ _) x,
    classifyingModelMap (CategoryTheory.Prod.snd _ _) x) = classifyingModelMap (appendWords C) x
  rw [← classifyingProdIso_apply]
  exact congrArg (classifyingModelMap (appendWords C) : _ → _) (Iso.hom_inv_id_apply _ x)

end WordMonoid


section WordsRealization

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

local instance : Monoid (wordClassifyingModel C) := (wordTopologicalMonoid C).monoid

private theorem wordBlock_classifying (n : ℕ) (x : classifyingModel (Fin n → Words C)) :
    classifyingModelMap (wordBlock C n) x =
      (List.ofFn fun i ↦ classifyingModelMap (Pi.eval (fun _ : Fin n ↦ Words C) i) x).prod := by
  induction n with
  | zero =>
    let J := (Functor.const (Fin 0 → Words C)).obj (emptyWord C)
    let A := (Functor.const (Words C)).obj (emptyWord C)
    let B := (Functor.const (Fin 0 → Words C)).obj (emptyWord C)
    have hA := DFunLike.congr_fun (classifyingModelMap_comp B A) x
    change classifyingModelMap J x = classifyingModelMap A (classifyingModelMap B x) at hA
    change classifyingModelMap J x = classifyingVertex (emptyWord C)
    exact hA.trans (classifyingModelMap_const (emptyWord C) _)
  | succ n ih =>
    let L := Functor.pi' (fun i : Fin n ↦ Pi.eval (fun _ : Fin (n + 1) ↦ Words C) i.succ)
    let H := Pi.eval (fun _ : Fin (n + 1) ↦ Words C) 0
    rw [List.ofFn_succ, List.prod_cons]
    change classifyingModelMap (H.prod' (L ⋙ wordBlock C n) ⋙ appendWords C) x =
      wordMul C (classifyingModelMap H x, _)
    rw [← wordMul_of_functors C]
    apply congrArg (fun a : wordClassifyingModel C ↦ wordMul C (classifyingModelMap H x, a))
    have h := DFunLike.congr_fun (classifyingModelMap_comp L (wordBlock C n)) x
    refine h.trans ((ih (classifyingModelMap L x)).trans ?_)
    congr 1
    apply congrArg List.ofFn
    funext i
    exact (DFunLike.congr_fun (classifyingModelMap_comp L (Pi.eval (fun _ : Fin n ↦ Words C) i)) x).symm

private def wordRowIso (n : SimplexCategoryᵒᵖ) :
    (realizedRows (wordBar C (wordBarLaws C))).space.obj n ≅
      (reducedBar (wordTopologicalMonoid C)).space.obj n :=
  (classifyingPowerComparison (Words C) n.unop.len).choose ≪≫
    TopCat.isoOfHomeo (reducedBarPower (wordTopologicalMonoid C) n.unop.len).symm

private theorem wordRowIso_coordinate (n : SimplexCategoryᵒᵖ)
    (x : (realizedRows (wordBar C (wordBarLaws C))).space.obj n) (i : Fin n.unop.len) :
    ((wordRowIso C n).hom x).2.1 i = classifyingModelMap (Pi.eval (fun _ : Fin n.unop.len ↦ Words C) i) x :=
  (classifyingPowerComparison (Words C) n.unop.len).choose_spec x i

private theorem wordOperator_classifying {m n : SimplexCategory} (f : m ⟶ n)
    (x : classifyingModel (Fin n.len → Words C)) (i : Fin m.len) :
    classifyingModelMap (wordOperator C f ⋙ Pi.eval (fun _ : Fin m.len ↦ Words C) i) x =
      block (entries (fun j ↦ classifyingModelMap (Pi.eval (fun _ : Fin n.len ↦ Words C) j) x))
        (vertexIndex f i) (vertexIndex f (i.val + 1) - vertexIndex f i) := by
  have hL : vertexIndex f i.val = (f.toOrderHom i.castSucc).val :=
    dite_eq_left (Nat.le_of_lt i.isLt)
  have hR : vertexIndex f (i.val + 1) = (f.toOrderHom i.succ).val :=
    dite_eq_left i.isLt
  rw [hL, hR]
  let l := f.toOrderHom i.castSucc
  let r := f.toOrderHom i.succ
  let k := r.val - l.val
  let atIndex (j : Fin k) : Fin n.len :=
    ⟨l.val + j.val, by have := j.isLt; have := r.isLt; dsimp [k] at *; omega⟩
  let L := Functor.pi' (fun j : Fin k ↦ Pi.eval (fun _ : Fin n.len ↦ Words C) (atIndex j))
  have h := DFunLike.congr_fun (classifyingModelMap_comp L (wordBlock C k)) x
  change classifyingModelMap (L ⋙ wordBlock C k) x = _
  refine h.trans ((wordBlock_classifying C k (classifyingModelMap L x)).trans ?_)
  rw [block, ← ofFn_interval]
  congr 1
  apply congrArg List.ofFn
  funext j
  have hj := (atIndex j).isLt
  change _ = (if hj' : l.val + j.val < n.len then
    classifyingModelMap (Pi.eval (fun _ : Fin n.len ↦ Words C) ⟨l.val + j.val, hj'⟩) x else 1)
  rw [dite_eq_left hj]
  exact (DFunLike.congr_fun (classifyingModelMap_comp L (Pi.eval (fun _ : Fin k ↦ Words C) j)) x).symm

/-- The realized rows of the word-category bar form the strict reduced
topological bar, with the product comparison in each degree. -/
def wordTopologicalBarIso :
    (realizedRows (wordBar C (wordBarLaws C))).space ≅
      (reducedBar (wordTopologicalMonoid C)).space :=
  NatIso.ofComponents (wordRowIso C) (by
    intro m n f
    ext x : 1
    change (wordRowIso C n).hom (classifyingModelMap (wordOperator C f.unop) x) =
      barOperator (wordTopologicalMonoid C) (trivialModules (wordTopologicalMonoid C)) f.unop
        ((wordRowIso C m).hom x)
    apply Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    apply Prod.ext _ (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    funext i
    have he : (((wordRowIso C m).hom x).2.1 : Fin m.unop.len → wordClassifyingModel C) =
        fun j ↦ classifyingModelMap (Pi.eval (fun _ : Fin m.unop.len ↦ Words C) j) x :=
      funext (wordRowIso_coordinate C m x)
    let : Monoid (wordTopologicalMonoid C).space := (wordTopologicalMonoid C).monoid
    change ((wordRowIso C n).hom (classifyingModelMap (wordOperator C f.unop) x)).2.1 i =
      block (entries ((wordRowIso C m).hom x).2.1) (vertexIndex f.unop i)
        (vertexIndex f.unop (i.val + 1) - vertexIndex f.unop i)
    rw [wordRowIso_coordinate, he]
    exact (DFunLike.congr_fun (classifyingModelMap_comp (wordOperator C f.unop)
      (Pi.eval (fun _ : Fin n.unop.len ↦ Words C) i)) x).symm.trans (wordOperator_classifying C f.unop x i))

theorem wordTopologicalBarIso_coordinate (n : SimplexCategoryᵒᵖ)
    (x : (realizedRows (wordBar C (wordBarLaws C))).space.obj n) (i : Fin n.unop.len) :
    (((wordTopologicalBarIso C).hom.app n) x).2.1 i =
      classifyingModelMap (Pi.eval (fun _ : Fin n.unop.len ↦ Words C) i) x :=
  wordRowIso_coordinate C n x i

/-- The strict comparison carries the edge unit to the strict edge unit
of the realized word monoid. -/
theorem wordTopologicalBarIso_unit :
    let W := realizedRows (wordBar C (wordBarLaws C))
    let : CompactlyGeneratedSpace (W.space.obj (op ⦋1⦌)) :=
      kification_cg (realization.obj ((wordBar C (wordBarLaws C)).rows.obj (op ⦋1⦌)))
    ((completionMap (wordTopologicalBarIso C).hom).map.comp (completionUnit W)) =
      (strictCompletionUnit (wordTopologicalMonoid C)).comp
        (classifyingModelMap (Pi.eval (fun _ : Fin 1 ↦ Words C) 0)).hom := by
  intro W
  let M := wordTopologicalMonoid C
  let t := (wordTopologicalBarIso C).hom
  let : CompactlyGeneratedSpace (W.space.obj (op ⦋1⦌)) :=
    kification_cg (realization.obj ((wordBar C (wordBarLaws C)).rows.obj (op ⦋1⦌)))
  let : CompactlyGeneratedSpace ((reducedBar M).space.obj (op ⦋1⦌)) :=
    kification_cg (TopCat.of (PUnit.{u + 1} × (Fin 1 → M.space) × PUnit.{u + 1}))
  ext x : 1
  have hx : t.app (op ⦋1⦌) x =
      oneSimplex M (classifyingModelMap (Pi.eval (fun _ : Fin 1 ↦ Words C) 0) x) := by
    apply Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    apply Prod.ext _ (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact wordTopologicalBarIso_coordinate C (op ⦋1⦌) x 0
  exact (Topology.groupCompletionUnit_natural t x).trans
    (congrArg (completionUnit (reducedBar M)) hx)

end WordsRealization


section WordTopologicalMap

variable {C D : Type u} [SmallCategory C] [SmallCategory D] [MonoidalCategory C]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

private theorem appendWords_map :
    appendWords C ⋙ mapWords F = (mapWords F).prod (mapWords F) ⋙ appendWords D := by
  refine CategoryTheory.Functor.ext (fun x ↦ mapWords_concat C F x.1 x.2) ?_
  intro x y f
  change (mapWords F).map (wordTensor C f.1 f.2) =
    eqToHom (mapWords_concat C F x.1 x.2) ≫
      wordTensor D ((mapWords F).map f.1) ((mapWords F).map f.2) ≫
        eqToHom (mapWords_concat C F y.1 y.2).symm
  apply (cancel_mono (eqToHom (mapWords_concat C F y.1 y.2))).mp
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using
    mapWords_tensor C F f.1 f.2

local instance (A : Type u) [SmallCategory A] [MonoidalCategory A] :
    Monoid (wordTopologicalMonoid A).space := (wordTopologicalMonoid A).monoid

/-- The word functor realizes to a continuous homomorphism of the
strict topological monoids. -/
def wordTopologicalMap : (wordTopologicalMonoid C).space →* (wordTopologicalMonoid D).space where
  toFun := classifyingModelMap (mapWords F)
  map_one' := classifyingModelMap_vertex (mapWords F) []
  map_mul' x y := by
    let e := classifyingProdIso (Words C) (Words C)
    let w := e.inv (x, y)
    have hw := (classifyingProdIso_apply w).symm.trans (e.inv_hom_id_apply _)
    let P := CategoryTheory.Prod.fst (Words C) (Words C)
    let Q := CategoryTheory.Prod.snd (Words C) (Words C)
    have h₁ : classifyingModelMap P w = x := congrArg Prod.fst hw
    have h₂ : classifyingModelMap Q w = y := congrArg Prod.snd hw
    let G := mapWords F
    change classifyingModelMap G (classifyingModelMap (appendWords C) w) =
      wordMul D (classifyingModelMap G x, classifyingModelMap G y)
    rw [← h₁, ← h₂]
    have hP : classifyingModelMap G (classifyingModelMap P w) = classifyingModelMap (P ⋙ G) w :=
      (DFunLike.congr_fun (classifyingModelMap_comp P G) w).symm
    have hQ : classifyingModelMap G (classifyingModelMap Q w) = classifyingModelMap (Q ⋙ G) w :=
      (DFunLike.congr_fun (classifyingModelMap_comp Q G) w).symm
    change _ = wordMul D (classifyingModelMap G (classifyingModelMap P w),
      classifyingModelMap G (classifyingModelMap Q w))
    rw [hP, hQ, wordMul_of_functors D]
    exact (DFunLike.congr_fun (classifyingModelMap_comp (appendWords C) G) w).symm.trans
      (congrArg (fun H : Words C × Words C ⥤ Words D ↦ classifyingModelMap H w) (appendWords_map F))

theorem wordTopologicalMap_continuous : Continuous (wordTopologicalMap F) :=
  (classifyingModelMap (mapWords F)).hom.continuous

theorem wordTopologicalBarIso_naturality :
    realizedRowsMap (wordBarMap C F) ≫ (wordTopologicalBarIso D).hom =
      (wordTopologicalBarIso C).hom ≫
        reducedBarMap (wordTopologicalMap F) (wordTopologicalMap_continuous F) := by
  ext n x : 2
  let G := Functor.pi (fun _ : Fin n.unop.len ↦ mapWords F)
  change (wordRowIso D n).hom (classifyingModelMap G x) =
    (PUnit.unit, (fun j ↦ wordTopologicalMap F (((wordRowIso C n).hom x).2.1 j)), PUnit.unit)
  apply Prod.ext (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  apply Prod.ext _ (Subsingleton.elim (α := PUnit.{u + 1}) _ _)
  funext i
  change ((wordRowIso D n).hom (classifyingModelMap G x)).2.1 i =
    wordTopologicalMap F (((wordRowIso C n).hom x).2.1 i)
  rw [wordRowIso_coordinate, wordRowIso_coordinate]
  exact (DFunLike.congr_fun (classifyingModelMap_comp G
    (Pi.eval (fun _ : Fin n.unop.len ↦ Words D) i)) x).symm.trans
      (DFunLike.congr_fun (classifyingModelMap_comp
        (Pi.eval (fun _ : Fin n.unop.len ↦ Words C) i) (mapWords F)) x)

end WordTopologicalMap

end WordRealizationComparison

section StrictTensor

open CategoryTheory.Functor.LaxMonoidal
open StrictMonoidalBarComparisonSpec (IsStrictTensor IsStrictTensorMap BlockBarLaws blockOperator blockBar)

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

local instance wordObjectMonoid : Monoid (Words C) where
  one := []
  mul := concatWords C
  one_mul _ := rfl
  mul_one _ := List.append_nil _
  mul_assoc _ _ _ := List.append_assoc _ _ _

@[instance_reducible] private def wordMonoidalStruct : MonoidalCategoryStruct (Words C) where
  tensorObj := concatWords C
  tensorHom := wordTensor C
  tensorUnit := []
  whiskerLeft v _ _ f := wordTensor C (𝟙 v) f
  whiskerRight f w := wordTensor C f (𝟙 w)
  associator v w z := eqToIso (show (v * w) * z = v * (w * z) from mul_assoc _ _ _)
  leftUnitor w := eqToIso (show 1 * w = w from one_mul _)
  rightUnitor w := eqToIso (show w * 1 = w from mul_one _)

private def wordInducingData :
    letI := wordMonoidalStruct C
    Monoidal.InducingFunctorData (evaluateWords C) := by
  letI := wordMonoidalStruct C
  refine ⟨appendIso C, ?_, ?_, ?_, Iso.refl _, ?_, ?_, ?_⟩
  · intro x y z f
    change (appendIso C x y).inv ≫ (𝟙 (wordValue C x) ⊗ₘ f.hom) ≫
      (appendIso C x z).hom = _
    rw [id_tensorHom]
    rfl
  · intro x y f z
    change (appendIso C x z).inv ≫ (f.hom ⊗ₘ 𝟙 (wordValue C z)) ≫
      (appendIso C y z).hom = _
    rw [tensorHom_id]
    rfl
  · intros
    rfl
  · intro v w z
    rw [show (α_ v w z).hom = eqToHom (C := Words C) (List.append_assoc v w z) from rfl, eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom,
      tensorHom_id, id_tensorHom, Category.assoc]
    change _ = (appendIso C (concatWords C v w) z).inv ≫
      ((appendIso C v w).inv ▷ wordValue C z) ≫
      (α_ (wordValue C v) (wordValue C w) (wordValue C z)).hom ≫
      (wordValue C v ◁ (appendIso C w z).hom) ≫
      (appendIso C v (concatWords C w z)).hom
    apply (cancel_epi (((appendIso C v w).hom ▷ wordValue C z) ≫
      (appendIso C (concatWords C v w) z).hom)).mp
    simpa only [Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc]
      using appendIso_assoc C v w z
  · intro w
    change (𝟙 (wordValue C w)) =
      ((λ_ (wordValue C w)).inv ≫ (𝟙 (𝟙_ C) ⊗ₘ 𝟙 (wordValue C w))) ≫
        (λ_ (wordValue C w)).hom
    simp
  · intro w
    rw [show (ρ_ w).hom = eqToHom (C := Words C) (List.append_nil w) from rfl, eqToHom_map]
    simp only [Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Iso.refl_hom, Iso.refl_inv, Category.assoc]
    change _ = (appendIso C w []).inv ≫
      (𝟙 (wordValue C w) ⊗ₘ 𝟙 (wordValue C [])) ≫ (ρ_ (wordValue C w)).hom
    erw [id_tensorHom_id, Category.id_comp]
    apply (cancel_epi (appendIso C w []).hom).mp
    simpa only [Iso.hom_inv_id_assoc] using appendIso_right C w

local instance wordMonoidalCategory : MonoidalCategory (Words C) :=
  letI := wordMonoidalStruct C
  Monoidal.induced (evaluateWords C) (wordInducingData C)

private theorem wordIsStrictTensor : IsStrictTensor (Words C) where
  unit_obj := rfl
  tensor_obj _ _ := rfl
  associator _ _ _ := rfl
  leftUnitor _ := rfl
  rightUnitor _ := rfl

local instance evaluateWordsMonoidal : (evaluateWords C).Monoidal :=
  letI := wordMonoidalStruct C
  Monoidal.fromInducedMonoidal (evaluateWords C) (wordInducingData C)

private theorem strictWordBlock (n : ℕ) :
    StrictMonoidalBarComparisonSpec.block (Words C) n = wordBlock C n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [StrictMonoidalBarComparisonSpec.block, wordBlock, ih]
    rfl

private theorem strictWordOperator {m n : SimplexCategory} (a : m ⟶ n) :
    blockOperator (Words C) a = wordOperator C a := by
  simp only [blockOperator, wordOperator, strictWordBlock]

private theorem strictWordBarLaws : BlockBarLaws (Words C) where
  id n := (strictWordOperator C _).trans ((wordBarLaws C).id n)
  comp a b := by
    simp only [strictWordOperator]
    exact (wordBarLaws C).comp a b

variable {D : Type u} [SmallCategory D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

private def mapWordsCoreMonoidal : (mapWords F).CoreMonoidal where
  εIso := eqToIso rfl
  μIso v w := eqToIso (mapWords_concat C F v w).symm
  μIso_hom_natural_left {x y} f w := by
    have h := mapWords_tensor C F f (𝟙 w)
    rw [(mapWords F).map_id w] at h
    change wordTensor D ((mapWords F).map f) (𝟙 ((mapWords F).obj w)) ≫
        eqToHom (mapWords_concat C F y w).symm =
      eqToHom (mapWords_concat C F x w).symm ≫ (mapWords F).map (wordTensor C f (𝟙 w))
    rw [← cancel_epi (eqToHom (mapWords_concat C F x w)),
      ← cancel_mono (eqToHom (mapWords_concat C F y w))]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h.symm
  μIso_hom_natural_right {x y} w f := by
    have h := mapWords_tensor C F (𝟙 w) f
    rw [(mapWords F).map_id w] at h
    change wordTensor D (𝟙 ((mapWords F).obj w)) ((mapWords F).map f) ≫
        eqToHom (mapWords_concat C F w y).symm =
      eqToHom (mapWords_concat C F w x).symm ≫ (mapWords F).map (wordTensor C (𝟙 w) f)
    rw [← cancel_epi (eqToHom (mapWords_concat C F w x)),
      ← cancel_mono (eqToHom (mapWords_concat C F w y))]
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
      Category.id_comp, Category.comp_id] using h.symm
  associativity x y z := by
    change (eqToHom (mapWords_concat C F x y).symm ▷ (mapWords F).obj z) ≫
        eqToHom (mapWords_concat C F (concatWords C x y) z).symm ≫
        (mapWords F).map (eqToHom (C := Words C) (List.append_assoc x y z)) =
      eqToHom (C := Words D) (List.append_assoc ((mapWords F).obj x) ((mapWords F).obj y) ((mapWords F).obj z)) ≫
        ((mapWords F).obj x ◁ eqToHom (mapWords_concat C F y z).symm) ≫
        eqToHom (mapWords_concat C F x (concatWords C y z)).symm
    simp only [eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_map,
      eqToHom_trans]
  left_unitality x := by
    change 𝟙 _ = (eqToHom rfl ▷ (mapWords F).obj x) ≫
      (eqToHom (mapWords_concat C F [] x).symm ≫ (mapWords F).map (eqToHom rfl))
    simp only [eqToHom_whiskerRight, eqToHom_map, eqToHom_trans]
    rfl
  right_unitality x := by
    change eqToHom (C := Words D) (List.append_nil ((mapWords F).obj x)) =
      ((mapWords F).obj x ◁ eqToHom rfl) ≫
        (eqToHom (mapWords_concat C F x []).symm ≫ (mapWords F).map (eqToHom (C := Words C) (List.append_nil x)))
    simp only [whiskerLeft_eqToHom, eqToHom_map, eqToHom_trans]

local instance mapWordsMonoidal : (mapWords F).Monoidal :=
  (mapWordsCoreMonoidal C F).toMonoidal

private theorem mapWordsIsStrict : IsStrictTensorMap (mapWords F) where
  unit_obj := rfl
  tensor_obj x y := (mapWords_concat C F x y).symm
  unit_hom := rfl
  tensor_hom _ _ := rfl

private def evaluateMapWordsIso : mapWords F ⋙ evaluateWords D ≅ evaluateWords C ⋙ F :=
  NatIso.ofComponents (wordMapIso F) (fun f ↦ mapWords_eval C F f)

local instance evaluateMapWordsIsoMonoidal : NatTrans.IsMonoidal (evaluateMapWordsIso C F).hom where
  unit := by
    change (𝟙 (𝟙_ D) ≫ (evaluateWords D).map (eqToHom (show ([] : Words D) =
        (mapWords F).obj [] from rfl))) ≫ (wordMapIso F []).hom =
      ε F ≫ F.map (𝟙 (𝟙_ C))
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    change 𝟙 (𝟙_ D) ≫ (wordMapIso F []).hom = ε F
    rw [Category.id_comp]
    rfl
  tensor x y := by
    change ((appendIso D ((mapWords F).obj x) ((mapWords F).obj y)).hom ≫
        (evaluateWords D).map (eqToHom (mapWords_concat C F x y).symm)) ≫
        (wordMapIso F (concatWords C x y)).hom =
      (((wordMapIso F x).hom ⊗ₘ (wordMapIso F y).hom) ≫
        μ F (wordValue C x) (wordValue C y) ≫ F.map (appendIso C x y).hom)
    rw [Category.assoc, eqToHom_map]
    exact wordMapIso_append C F x y

end StrictTensor

section WordBarComparison

open private realizedNerveEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]

private theorem wordCoherentUnit
    (s : (wordBar C (wordBarLaws C)).rows ⟶ (monoidalCategoryBar C).rows)
    (k : (Fin 1 → Words C) ⥤ MonoidalString C ⦋1⦌)
    (hk : s.app (op ⦋1⦌) = nerveMap k)
    (e : k ⋙ MonoidalString.eval 1 ≅ Functor.pi (fun _ : Fin 1 ↦ evaluateWords C)) :
    let W := realizedRows (wordBar C (wordBarLaws C))
    let : CompactlyGeneratedSpace (W.space.obj (op ⦋1⦌)) := kification_cg _
    ((completionMap (realizedRowsMap s)).map.comp (completionUnit W)).Homotopic
      ((monoidalClassifyingUnit C).comp
        (classifyingModelMap ((Pi.eval (fun _ : Fin 1 ↦ Words C) 0) ⋙ evaluateWords C)).hom) := by
  intro W
  let : CompactlyGeneratedSpace (W.space.obj (op ⦋1⦌)) :=
    kification_cg (realization.obj ((wordBar C (wordBarLaws C)).rows.obj (op ⦋1⦌)))
  let : CompactlyGeneratedSpace ((realizedRows (monoidalCategoryBar C)).space.obj (op ⦋1⦌)) :=
    kification_cg (realization.obj ((monoidalCategoryBar C).rows.obj (op ⦋1⦌)))
  let J := (Pi.eval (fun _ : Fin 1 ↦ Words C) 0) ⋙ evaluateWords C
  let L := MonoidalString.firstRowLift C
  let E₁ := MonoidalString.evalOne C
  let : E₁.IsEquivalence := (MonoidalString.firstRowEquivalence C).isEquivalence_functor
  let e₁ : k ⋙ E₁ ≅ J := Functor.isoWhiskerRight e (Pi.eval (fun _ : Fin 1 ↦ C) 0)
  let a : k ≅ J ⋙ L :=
    CategoryTheory.Functor.fullyFaithfulCancelRight E₁
      (e₁ ≪≫ (Functor.isoWhiskerLeft J (MonoidalString.firstRowLiftIso C)).symm ≪≫
        (Functor.associator J L E₁).symm)
  have ha := Topology.ReducedBarRealizationComparison.classifyingModelHomotopy a.hom
  rw [classifyingModelMap_comp] at ha
  have h := (ContinuousMap.Homotopic.refl (monoidalCategoryUnit C)).comp ha
  have hunit : (completionMap (realizedRowsMap s)).map.comp (completionUnit W) =
      (monoidalCategoryUnit C).comp (classifyingModelMap k).hom := by
    ext x : 1
    have hn := Topology.groupCompletionUnit_natural (realizedRowsMap s) x
    change (completionMap (realizedRowsMap s)).map (completionUnit W x) =
      monoidalCategoryUnit C ((kifyFunctor.map (realization.map (s.app (op ⦋1⦌)))) x) at hn
    rw [hk] at hn
    exact hn
  change ((completionMap (realizedRowsMap s)).map.comp (completionUnit W)).Homotopic
    ((monoidalCategoryUnit C).comp
      ((classifyingModelMap L).hom.comp (classifyingModelMap J).hom))
  rw [hunit]
  exact h

local instance wordEvaluationIsEquivalence : (evaluateWords C).IsEquivalence where
  essSurj := ⟨fun x ↦ ⟨[x], ⟨ρ_ x⟩⟩⟩

private theorem wordBarComparisons
    (s : (wordBar C (wordBarLaws C)).rows ⟶ (monoidalCategoryBar C).rows)
    (hs : ∀ n : ℕ, ∃ k : (Fin n → Words C) ⥤ MonoidalString C ⦋n⦌,
      s.app (op ⦋n⦌) = nerveMap k ∧
      Nonempty (k ⋙ MonoidalString.eval n ≅ Functor.pi (fun _ : Fin n ↦ evaluateWords C))) :
    WordBarComparisons C (wordBarLaws C) (wordTopologicalMonoid C) (Iso.refl _)
      (wordTopologicalBarIso C) s := by
  obtain ⟨j, hj, hpoint⟩ :=
    Topology.ReducedBarRealizationComparison.diagonalBarComparison (wordBar C (wordBarLaws C))
  obtain ⟨k, hk, ⟨e⟩⟩ := hs 1
  refine ⟨⟨j, hpoint, hj⟩, fun n x i ↦ wordTopologicalBarIso_coordinate C (op ⦋n⦌) x i,
    hs, ?_, ?_, wordCoherentUnit C s k hk e⟩
  · rintro ⟨⟨n⟩⟩
    obtain ⟨k, hk, ⟨e⟩⟩ := hs n
    let : (k ⋙ MonoidalString.eval n).IsEquivalence := Functor.isEquivalence_of_iso e.symm
    let : k.IsEquivalence := Functor.isEquivalence_of_comp_right k (MonoidalString.eval n)
    rw [hk]
    exact realizedNerveEquivalence k
  · rw [wordTopologicalBarIso_unit C]
    exact ContinuousMap.Homotopic.refl _

end WordBarComparison

section StrictCoherentComparison

open StrictMonoidalBarComparisonSpec (blockOperator blockBar)

attribute [local instance] wordObjectMonoid wordMonoidalCategory evaluateWordsMonoidal
  mapWordsMonoidal evaluateMapWordsIsoMonoidal

variable (C : Type u) [SmallCategory C] [MonoidalCategory C]
  {D : Type u} [SmallCategory D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]

private def strictWordBarMap :
    blockBar (Words C) (strictWordBarLaws C) ⟶ blockBar (Words D) (strictWordBarLaws D) where
  app n := (wordBarCategoriesMap C F).app n
  naturality m n a := by
    change (blockOperator (Words C) a.unop).toCatHom ≫ _ =
      _ ≫ (blockOperator (Words D) a.unop).toCatHom
    rw [strictWordOperator, strictWordOperator]
    exact (wordBarCategoriesMap C F).naturality a

private def wordCoherentRows (C : Type u) [SmallCategory C] [MonoidalCategory C]
    (s : blockBar (Words C) (strictWordBarLaws C) ⟶ monoidalBarCategories C) :
    wordBarCategories C (wordBarLaws C) ⟶ monoidalBarCategories C where
  app n := s.app n
  naturality m n a := by
    have h := s.naturality a
    change (blockOperator (Words C) a.unop).toCatHom ≫ _ = _ at h
    rw [strictWordOperator] at h
    exact h

private theorem strictBarComparison_of_injective (hF : Function.Injective F.obj) :
    StrictBarComparison F := by
  have hg : Function.Injective (mapWords F).obj := List.map_injective_iff.mpr hF
  obtain ⟨s, r, hs, hr, _, _, hnat⟩ :=
    StrictMonoidalBarComparison.strictBarToCoherent (Words C) (Words D) C D
      (wordIsStrictTensor C) (wordIsStrictTensor D) (strictWordBarLaws C) (strictWordBarLaws D)
      (mapWords F) (evaluateWords C) (evaluateWords D) F (evaluateMapWordsIso C F)
      (mapWordsIsStrict C F) hg (strictWordBarMap C F) (fun _ ↦ rfl)
  let s' := Functor.whiskerRight (wordCoherentRows C s) nerveFunctor
  let r' := Functor.whiskerRight (wordCoherentRows D r) nerveFunctor
  refine ⟨wordBarLaws C, wordBarLaws D, wordTopologicalMonoid C, wordTopologicalMonoid D,
    Iso.refl _, Iso.refl _, wordTopologicalMonoid_product C, wordTopologicalMonoid_product D,
    wordTopologicalMap F, wordTopologicalMap_continuous F, wordBarMap C F,
    wordTopologicalBarIso C, wordTopologicalBarIso D, s', r', fun _ ↦ rfl, fun _ ↦ rfl,
    wordBarComparisons C s' (fun n ↦ ⟨(s.app (op ⦋n⦌)).toFunctor, rfl, hs n⟩),
    wordBarComparisons D r' (fun n ↦ ⟨(r.app (op ⦋n⦌)).toFunctor, rfl, hr n⟩),
    wordTopologicalBarIso_naturality F, ?_⟩
  apply NatTrans.ext
  funext n
  change nerveFunctor.map ((wordBarCategoriesMap C F).app n) ≫ nerveFunctor.map (r.app n) =
    nerveFunctor.map (s.app n) ≫ nerveFunctor.map ((monoidalBarCategoriesMap F).app n)
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg (fun h : blockBar (Words C) (strictWordBarLaws C) ⟶ monoidalBarCategories D ↦
    nerveFunctor.map (h.app n)) hnat

end StrictCoherentComparison

open Specs.C07 in
/-- The classifying spaces of the word categories model the two direct-sum
bars and the bar map of the stabilization inclusion. -/
theorem stabilizationStrictBarComparison :
    StabilizationGroupCompletionSpec.stabilizationStrictBarComparison.{u} := by
  intro E _ _ _
  let M : MonoidalCategory (Core E) := Stabilization.coreMonoidal
  let N : MonoidalCategory (Fractions E) := Stabilization.sumMonoidal
  let F : (inclusion (E := E)).CoreMonoidal := Stabilization.inclusionMonoidal
  refine ⟨M, N, rfl, rfl, F, HEq.rfl, fun _ _ ↦ HEq.rfl, ?_⟩
  let := F.toMonoidal
  apply strictBarComparison_of_injective
  intro X Y h
  cases X
  cases Y
  congr
  exact congrArg (fun Z : Fractions E ↦ Z.obj true) h

end KTheoryFoundations.StabilizationGroupCompletion
