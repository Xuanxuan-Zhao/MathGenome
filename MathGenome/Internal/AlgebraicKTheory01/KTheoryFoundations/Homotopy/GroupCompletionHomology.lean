import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.HomologicalBarFiber
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.ReducedBar
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarRightTranslation
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.PontryaginHomologyProducts
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.BarTranslationHomology
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.BarStageComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CountableSegalDiagrams
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.FilteredBarHomology
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Data.Nat.Pairing
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Types.Filtered
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.CupProduct

/-! The Γ-space bar uses the shared coherent Segal presentation. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial Classical MonoidalCategory unitInterval Topology

universe u

namespace KTheoryFoundations.GroupCompletionHomology

open GroupCompletionHomologySpec
open ReducedBarSpec

/-- The surjection which changes from 0 to 1 across the (i)-th edge. -/
def circleCut {n : ℕ} (i : Fin n) : CircleEdge ⦋n⦌ := by
  let f : Fin (n + 1) →o Fin 2 :=
    ⟨fun j ↦ if j ≤ i.castSucc then 0 else 1, by
      intro a b hab
      by_cases h : b ≤ i.castSucc
      · simp [h, hab.trans h]
      · simp only [h, ite_false]
        split <;> decide⟩
  refine ⟨SimplexCategory.Hom.mk f, ?_⟩
  change Function.Surjective f
  intro j
  fin_cases j
  · refine ⟨i.castSucc, ?_⟩
    change (if i.castSucc ≤ i.castSucc then (0 : Fin 2) else 1) = 0
    exact ite_eq_left le_rfl
  · refine ⟨i.succ, ?_⟩
    change (if i.succ ≤ i.castSucc then (0 : Fin 2) else 1) = 1
    exact ite_eq_right (not_le.mpr Fin.castSucc_lt_succ)

private theorem circleCut_apply {n : ℕ} (i : Fin n) (j : Fin (n + 1)) :
    (circleCut i).val.toOrderHom j = if j ≤ i.castSucc then 0 else 1 := rfl

private theorem circleCut_injective (n : ℕ) :
    Function.Injective (circleCut (n := n)) := by
  intro i j h
  have hi := congrArg (fun a : CircleEdge ⦋n⦌ ↦ a.val.toOrderHom i.castSucc) h
  have hj := congrArg (fun a : CircleEdge ⦋n⦌ ↦ a.val.toOrderHom j.castSucc) h
  simp only [circleCut_apply, le_refl, ite_true] at hi hj
  have hij : i.castSucc ≤ j.castSucc := by
    by_contra! h'
    simp [not_le.mpr h'] at hi
  have hji : j.castSucc ≤ i.castSucc := by
    by_contra! h'
    simp [not_le.mpr h'] at hj
  exact Fin.castSucc_injective _ (le_antisymm hij hji)

private theorem circleCut_surjective (n : ℕ) :
    Function.Surjective (circleCut (n := n)) := by
  intro a
  let P : Fin (n + 1) → Prop := fun j ↦ a.val.toOrderHom j = 1
  have hex : ∃ j, P j := a.property 1
  let k := Fin.find P hex
  have hk : a.val.toOrderHom k = 1 := Fin.find_spec hex
  have hzero : a.val.toOrderHom 0 = 0 := by
    obtain ⟨j, hj⟩ := a.property 0
    exact le_antisymm (hj ▸ a.val.toOrderHom.monotone (Fin.zero_le j)) (Fin.zero_le _)
  have hkpos : 0 < k := by
    apply Fin.pos_iff_ne_zero.mpr
    intro h
    rw [h, hzero] at hk
    exact (by decide : (0 : Fin 2) ≠ 1) hk
  let i : Fin n := ⟨k.val - 1, by omega⟩
  have hik : i.val + 1 = k.val := by dsimp [i]; omega
  refine ⟨i, Subtype.ext ?_⟩
  ext j : 3
  rw [circleCut_apply]
  split
  · rename_i h
    have hjk : j < k := by
      change j.val < k.val
      change j.val ≤ i.val at h
      omega
    have hj := Fin.find_min hex hjk
    have hcases : a.val.toOrderHom j = 0 ∨ a.val.toOrderHom j = 1 := by
      generalize a.val.toOrderHom j = t
      fin_cases t <;> simp
    exact (hcases.resolve_right hj).symm
  · rename_i h
    have hkj : k ≤ j := by
      change k.val ≤ j.val
      change ¬j.val ≤ i.val at h
      omega
    have h' := a.val.toOrderHom.monotone hkj
    rw [hk] at h'
    exact (le_antisymm (Fin.le_last _) h').symm

/-- The non-basepoints in simplicial degree (n) are the (n)
consecutive cuts. -/
def circleCutEquiv (n : ℕ) : Fin n ≃ CircleEdge ⦋n⦌ :=
  Equiv.ofBijective circleCut ⟨circleCut_injective n, circleCut_surjective n⟩

open private circleRestriction from MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.GroupCompletionHomology

private theorem cut_comp_edge_self {n : ℕ} (i : Fin n) :
    SimplexCategory.mkOfSucc i ≫ (circleCut i).val = 𝟙 ⦋1⦌ := by
  apply SimplexCategory.Hom.ext_one_left
  · change (circleCut i).val.toOrderHom i.castSucc = 0
    simp [circleCut_apply]
  · change (circleCut i).val.toOrderHom i.succ = 1
    simp [circleCut_apply, not_le.mpr Fin.castSucc_lt_succ]

private theorem cut_comp_edge_not_surj {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    ¬Function.Surjective (SimplexCategory.mkOfSucc i ≫ (circleCut j).val).toOrderHom := by
  have heq :
      (SimplexCategory.mkOfSucc i ≫ (circleCut j).val).toOrderHom 0 =
        (SimplexCategory.mkOfSucc i ≫ (circleCut j).val).toOrderHom 1 := by
    change (circleCut j).val.toOrderHom i.castSucc =
      (circleCut j).val.toOrderHom i.succ
    rw [circleCut_apply, circleCut_apply]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have h₀ : ¬i.castSucc ≤ j.castSucc := by simpa using not_le.mpr hlt
      have h₁ : ¬i.succ ≤ j.castSucc :=
        fun h₁ ↦ h₀ ((Fin.castSucc_le_succ i).trans h₁)
      simp [h₀, h₁]
    · have h₀ : i.castSucc ≤ j.castSucc := by simpa using hgt.le
      have h₁ : i.succ ≤ j.castSucc := by
        change i.val + 1 ≤ j.val
        omega
      simp [h₀, h₁]
  intro hs
  let f := (SimplexCategory.mkOfSucc i ≫ (circleCut j).val).toOrderHom
  have hconst (k : Fin 2) : f k = f 0 := by
    fin_cases k
    · rfl
    · exact heq.symm
  obtain ⟨k₀, hk₀⟩ := hs 0
  obtain ⟨k₁, hk₁⟩ := hs 1
  exact (by decide : (0 : Fin 2) ≠ 1)
    (hk₀.symm.trans ((hconst k₀).trans ((hconst k₁).symm.trans hk₁)))

/-- Restriction to an edge of the simplicial circle is the Γ-coordinate
projection for the associated cut. -/
theorem circle_map_mkOfSucc {n : ℕ} (i : Fin n) :
    circle.map (SimplexCategory.mkOfSucc i).op =
      selectPoint (A := circleLevel ⦋n⦌) (some (circleCut i)) (by simp [circleLevel]) := by
  apply ObjectProperty.hom_ext
  apply Pointed.Hom.ext
  funext a
  change circleRestriction (SimplexCategory.mkOfSucc i) a =
    if a = some (circleCut i) then some circleGenerator else none
  cases a with
  | none => simp [circleRestriction]
  | some a =>
    obtain ⟨j, rfl⟩ := circleCut_surjective n a
    by_cases h : j = i
    · subst j
      have hp : Function.Surjective
          (SimplexCategory.mkOfSucc i ≫ (circleCut i).val).toOrderHom := by
        rw [cut_comp_edge_self]
        exact Function.surjective_id
      calc
        _ = some ⟨_, hp⟩ := by
          simp only [circleRestriction, dite_eq_left hp]
        _ = some circleGenerator :=
          congrArg some (Subtype.ext (cut_comp_edge_self i))
        _ = _ := (ite_eq_left (h := Classical.propDecidable _) rfl).symm
    · have hji : circleCut j ≠ circleCut i := fun e ↦ h (circleCut_injective n e)
      have hsome : some (circleCut j) ≠ some (circleCut i) :=
        fun e ↦ hji (Option.some.inj e)
      simp only [circleRestriction, dite_eq_right (cut_comp_edge_not_surj h)]
      exact (ite_eq_right (h := Classical.propDecidable _) hsome).symm

/-- Specialness of the Γ-space supplies the Segal hypothesis of the
homological bar-fiber comparison. -/
theorem bar_isSegal (M : CommutativeMonoidalSpace.{u}) : IsSegal (bar M) := by
  intro n
  let e : (circleLevel ⦋n⦌).obj ≃ Option (Fin n) :=
    (circleCutEquiv n).symm.optionCongr
  have h := M.special (circleLevel ⦋n⦌) n e rfl
  have hmap : segalMap (bar M) n = gammaSegalMap M.diagram e rfl := by
    ext k a
    funext i
    change (M.diagram.map (circle.map (SimplexCategory.mkOfSucc i).op)).app k a =
      (M.diagram.map (selectPoint (A := circleLevel ⦋n⦌) (e.symm (some i)) _)).app k a
    rw [circle_map_mkOfSucc]
    rfl
  rwa [hmap]

/-- The regular left module over the Γ-space bar has the required Segal chart. -/
theorem regularModule_isSegal (M : CommutativeMonoidalSpace.{u}) :
    (regularCoherentLeftModule (bar M)).IsSegal :=
  KTheoryFoundations.Topology.regularCoherentLeftModule_segal _ (bar_isSegal M)

/-- The regular stages linked by the supplied coherent right-translation spans. -/
abbrev regularTranslationSpans (X : ReducedSimplicialBar.{u})
    (labels : ℕ → CoherentBarRightTranslationSpec.monoidSpace X) :
    CoherentBarModuleTelescopeSpec.SpanSequence X where
  stages _ := regularCoherentLeftModule X
  bridges n := CoherentBarRightTranslationSpec.simplicialTranslation X (labels n)
  incoming n := CoherentBarRightTranslationSpec.simplicialInput X (labels n)
  outgoing n := CoherentBarRightTranslationSpec.simplicialOutput X (labels n)

theorem regularTranslationSpans_incomingWeakEquivalence (X : ReducedSimplicialBar.{u})
    (hX : IsSegal X) (labels : ℕ → CoherentBarRightTranslationSpec.monoidSpace X)
    (n : ℕ) (i : SimplexCategoryᵒᵖ) :
    TopologyModelSpec.IsWeakEquivalence
      (SSet.toTop.map (((regularTranslationSpans X labels).incoming n).map.app i)).hom :=
  CoherentBarRightTranslation.simplicialInput_weakEquivalence X hX (labels n) i

section RegularContraction

set_option backward.isDefEq.respectTransparency false

/-- The diagonal of the bar of the regular left action. -/
abbrev regularBarDiagonal (X : ReducedSimplicialBar.{u}) : SSet.{u} :=
  TopologyModelSpec.bisimplicialDiagonal.obj
    (Functor.uncurry.obj (regularCoherentLeftModule X).rows)

private def moveToLast {n : SimplexCategory} (t : n ⟶ ⦋1⦌) :
    ⦋n.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := Fin.lastCases (Fin.last (n.len + 1))
        (fun j ↦ if t.toOrderHom j = 0 then j.castSucc else Fin.last (n.len + 1))
      monotone' := by
        intro i j hij
        cases j using Fin.lastCases with
        | last =>
          simpa only [Fin.lastCases_last] using
            Fin.le_last (Fin.lastCases (Fin.last (n.len + 1))
              (fun k ↦ if t.toOrderHom k = 0 then k.castSucc else Fin.last (n.len + 1)) i)
        | cast j =>
          cases i using Fin.lastCases with
          | last => simp at hij
          | cast i =>
            simp only [Fin.lastCases_castSucc]
            by_cases hj : t.toOrderHom j = 0
            · have hi : t.toOrderHom i = 0 :=
                le_antisymm (hj ▸ t.toOrderHom.monotone
                  (Fin.castSucc_le_castSucc_iff.mp hij)) (Fin.zero_le _)
              rw [ite_eq_left hi, ite_eq_left hj]
              exact hij
            · rw [ite_eq_right hj]
              exact @Fin.le_last (n.len + 1) _ }

private theorem moveToLast_natural {m n : SimplexCategory} (f : m ⟶ n) (t : n ⟶ ⦋1⦌) :
    appendLastMap f ≫ moveToLast t = moveToLast (f ≫ t) ≫ appendLastMap f := by
  ext i : 3
  cases i using Fin.lastCases with
  | last =>
    change (moveToLast t).toOrderHom ((appendLastMap f).toOrderHom (Fin.last _)) =
      (appendLastMap f).toOrderHom ((moveToLast (f ≫ t)).toOrderHom (Fin.last _))
    simp only [appendLastMap_last, moveToLast, SimplexCategory.Hom.toOrderHom_mk,
      OrderHom.coe_mk, Fin.lastCases_last]
  | cast i =>
    change (moveToLast t).toOrderHom ((appendLastMap f).toOrderHom i.castSucc) =
      (appendLastMap f).toOrderHom ((moveToLast (f ≫ t)).toOrderHom i.castSucc)
    rw [appendLastMap_castSucc]
    simp only [moveToLast, SimplexCategory.Hom.toOrderHom_mk, OrderHom.coe_mk,
      Fin.lastCases_castSucc]
    change (if t.toOrderHom (f.toOrderHom i) = 0 then (f.toOrderHom i).castSucc else Fin.last _) =
      (appendLastMap f).toOrderHom
        (if t.toOrderHom (f.toOrderHom i) = 0 then i.castSucc else Fin.last _)
    split <;> simp [*]

/-- A simplicial cylinder which moves the initial vertices, one at a time,
to the final vertex of the regular module. -/
def regularBarCylinder (X : ReducedSimplicialBar.{u}) :
    regularBarDiagonal X ⊗ Δ[1] ⟶ regularBarDiagonal X where
  app n := ↾fun p ↦
    (X.rows.map (moveToLast (SSet.stdSimplex.objEquiv p.2)).op).app n p.1
  naturality := by
    intro m n f
    ext p
    let t := SSet.stdSimplex.objEquiv p.2
    change (X.rows.map (moveToLast (f.unop ≫ t)).op).app n
        ((X.rows.obj (op ⦋n.unop.len + 1⦌)).map f
          ((X.rows.map (appendLastMap f.unop).op).app m p.1)) =
      (X.rows.obj (op ⦋n.unop.len + 1⦌)).map f
        ((X.rows.map (appendLastMap f.unop).op).app m
          ((X.rows.map (moveToLast t).op).app m p.1))
    rw [NatTrans.naturality_apply (X.rows.map (moveToLast (f.unop ≫ t)).op) f]
    have h :
        X.rows.map (appendLastMap f.unop).op ≫
            X.rows.map (moveToLast (f.unop ≫ t)).op =
          X.rows.map (moveToLast t).op ≫ X.rows.map (appendLastMap f.unop).op := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (fun α ↦ X.rows.map α.op) (moveToLast_natural f.unop t).symm
    exact congrArg (fun a ↦ (X.rows.obj (op ⦋n.unop.len + 1⦌)).map f (a.app m p.1)) h

private abbrev collapseToPoint (n : SimplexCategory) :
    ⦋n.len + 1⦌ ⟶ ⦋0⦌ :=
  SimplexCategory.const _ _ 0

/-- The unit edge, regarded as a vertex in the regular bar. -/
def regularBarVertex (X : ReducedSimplicialBar.{u}) : (regularBarDiagonal X) _⦋0⦌ :=
  (X.rows.map (collapseToPoint ⦋0⦌).op).app _ (X.zeroUnique _).default

private theorem moveToLast_zero {n : SimplexCategory} (t : n ⟶ ⦋1⦌)
    (h : ∀ j, t.toOrderHom j = 0) : moveToLast t = 𝟙 _ := by
  ext i : 3
  cases i using Fin.lastCases <;>
    simp [moveToLast, h]

private theorem moveToLast_one {n : SimplexCategory} (t : n ⟶ ⦋1⦌)
    (h : ∀ j, t.toOrderHom j = 1) :
    moveToLast t =
      collapseToPoint n ≫ SimplexCategory.const ⦋0⦌ _ (Fin.last (n.len + 1)) := by
  ext i : 3
  cases i using Fin.lastCases <;>
    simp [moveToLast, h, SimplexCategory.const]

private theorem regularBarCylinder_zero (X : ReducedSimplicialBar.{u}) :
    SSet.ι₀ ≫ regularBarCylinder X = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let t := SSet.stdSimplex.objEquiv (SSet.ι₀.app (op ⦋n⦌) x).2
  change (X.rows.map (moveToLast t).op).app (op ⦋n⦌) x = x
  have ht (j : Fin (n + 1)) : t.toOrderHom j = 0 :=
    SSet.ι₀_app_snd_apply x j
  rw [moveToLast_zero t ht]
  change (X.rows.map (𝟙 _)).app _ _ = _
  simp

private theorem regularBarVertex_const (X : ReducedSimplicialBar.{u})
    (n : SimplexCategoryᵒᵖ) (x : (regularBarDiagonal X).obj n) :
    (SSet.const (regularBarVertex X) : regularBarDiagonal X ⟶ regularBarDiagonal X).app n x =
      (X.rows.map (collapseToPoint n.unop).op).app n (X.zeroUnique n).default := by
  let f : n.unop ⟶ ⦋0⦌ := SimplexCategory.const _ _ 0
  change (X.rows.obj (op ⦋n.unop.len + 1⦌)).map f.op
      ((X.rows.map (appendLastMap f).op).app (op ⦋0⦌)
        ((X.rows.map (collapseToPoint ⦋0⦌).op).app (op ⦋0⦌) (X.zeroUnique _).default)) = _
  have h : X.rows.map (collapseToPoint ⦋0⦌).op ≫ X.rows.map (appendLastMap f).op =
      X.rows.map (collapseToPoint n.unop).op := by
    rw [← Functor.map_comp]
    have he : appendLastMap f ≫ collapseToPoint ⦋0⦌ = collapseToPoint n.unop := by
      ext i : 3
      exact Subsingleton.elim (α := Fin 1) _ _
    exact congrArg (fun α ↦ X.rows.map α.op) he
  have h' : (X.rows.map (appendLastMap f).op).app (op ⦋0⦌)
      ((X.rows.map (collapseToPoint ⦋0⦌).op).app (op ⦋0⦌) (X.zeroUnique _).default) =
      (X.rows.map (collapseToPoint n.unop).op).app (op ⦋0⦌) (X.zeroUnique _).default :=
    congrArg (fun a ↦ a.app (op ⦋0⦌) (X.zeroUnique _).default) h
  rw [h']
  rw [← NatTrans.naturality_apply (X.rows.map (collapseToPoint n.unop).op) f.op]
  exact congrArg (fun r ↦ (X.rows.map (collapseToPoint n.unop).op).app n r)
    ((X.zeroUnique n).uniq _)

private theorem regularBarCylinder_one (X : ReducedSimplicialBar.{u}) :
    SSet.ι₁ ≫ regularBarCylinder X = SSet.const (regularBarVertex X) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  let t := SSet.stdSimplex.objEquiv (SSet.ι₁.app (op ⦋n⦌) x).2
  change (X.rows.map (moveToLast t).op).app (op ⦋n⦌) x =
    (SSet.const (regularBarVertex X) : regularBarDiagonal X ⟶ regularBarDiagonal X).app _ x
  have ht (j : Fin (n + 1)) : t.toOrderHom j = 1 :=
    SSet.ι₁_app_snd_apply x j
  rw [moveToLast_one t ht, op_comp, Functor.map_comp, regularBarVertex_const]
  exact congrArg (fun r ↦ (X.rows.map (collapseToPoint ⦋n⦌).op).app (op ⦋n⦌) r)
    ((X.zeroUnique (op ⦋n⦌)).uniq _)

/-- The diagonal of the regular bar contracts to its unit vertex. -/
def regularBarContraction (X : ReducedSimplicialBar.{u}) :
    SSet.Homotopy (𝟙 (regularBarDiagonal X)) (SSet.const (regularBarVertex X)) where
  h := regularBarCylinder X
  h₀ := regularBarCylinder_zero X
  h₁ := regularBarCylinder_one X
  rel := by
    ext n x
    exact x.1.2.elim

open private realizationMap_const from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

/-- The realized diagonal of the regular bar is contractible. -/
theorem regularBarDiagonal_contractible (X : ReducedSimplicialBar.{u}) :
    ContractibleSpace (SSet.toTop.obj (regularBarDiagonal X)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  have h := KTheoryFoundations.Topology.simplicialCylinderHomotopy
    (regularBarCylinder X) (regularBarCylinder_zero X) (regularBarCylinder_one X)
  refine ⟨TopologyModelSpec.vertex (regularBarVertex X), ?_⟩
  rw [CategoryTheory.Functor.map_id] at h
  have he :
      (SSet.toTop.map (SSet.const (X := regularBarDiagonal X) (regularBarVertex X))).hom =
        ContinuousMap.const _ (TopologyModelSpec.vertex (regularBarVertex X)) := by
    ext x
    exact realizationMap_const (regularBarVertex X) x
  rwa [he] at h

open private diagonalRows moduleDiagonalIso from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentBarModuleTelescope

/-- The regular left action has contractible bar realization in the same
model as the homological fiber comparison. -/
theorem regularBar_contractible (X : ReducedSimplicialBar.{u}) :
    ContractibleSpace (HomologicalBarFiberSpec.leftBarRealization (regularCoherentLeftModule X)) := by
  have : ContractibleSpace (TopologyModelSpec.realization.obj
      (diagonalRows.obj (regularCoherentLeftModule X).rows)) := regularBarDiagonal_contractible X
  exact (TopCat.homeoOfIso (moduleDiagonalIso (regularCoherentLeftModule X).rows)).contractibleSpace

end RegularContraction

private def edgeUnit (X : ReducedSimplicialBar.{u}) :
    PontryaginHomologySpec.monoidSpace X ⟶ PontryaginHomologySpec.completedSpace X :=
  letI : CompactlyGeneratedSpace (PontryaginHomologySpec.monoidSpace X) :=
    kification_cg (SSet.toTop.obj (X.rows.obj (op ⦋1⦌)))
  @TopCat.ofHom _ _ (PontryaginHomologySpec.monoidSpace X).str
    (PontryaginHomologySpec.completedSpace X).str (completionUnit (realizedRows X))

section CompletionProduct

set_option backward.isDefEq.respectTransparency false

open Convexity
open P202Specs.AlexanderWhitney (productMap)

private abbrev simplexVertex (n : ℕ) (j : Fin (n + 1)) : simplex.obj ⦋n⦌ :=
  ULift.up (StdSimplex.single j)

private def simplexEdge {n : ℕ} (α : ⦋1⦌ ⟶ ⦋n⦌) :
    Path (simplexVertex.{u} n (α.toOrderHom 0)) (simplexVertex.{u} n (α.toOrderHom 1)) where
  toFun t := simplex.map α (ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t)))
  continuous_toFun := (simplex.map α).hom.continuous.comp
    (continuous_uliftUp.comp (TopCat.stdSimplexHomeomorphI.{u}.symm.continuous.comp
      continuous_uliftUp))
  source' := by
    change ULift.up (StdSimplex.map α (TopCat.stdSimplexHomeomorphI.{u}.symm (0 : TopCat.I))) = _
    rw [TopCat.stdSimplexHomeomorphI_symm_zero, StdSimplex.map_single]
    rfl
  target' := by
    change ULift.up (StdSimplex.map α (TopCat.stdSimplexHomeomorphI.{u}.symm (1 : TopCat.I))) = _
    rw [TopCat.stdSimplexHomeomorphI_symm_one, StdSimplex.map_single]
    rfl

private abbrev longEdge : Path (simplexVertex.{u} 2 0) (simplexVertex 2 2) :=
  simplexEdge (SimplexCategory.δ (1 : Fin 3))

private abbrev firstEdge : Path (simplexVertex.{u} 2 0) (simplexVertex 2 1) :=
  simplexEdge (SimplexCategory.mkOfSucc (0 : Fin 2))

private abbrev secondEdge : Path (simplexVertex.{u} 2 1) (simplexVertex 2 2) :=
  simplexEdge (SimplexCategory.mkOfSucc (1 : Fin 2))

private def trianglePathHomotopy :
    longEdge.{u}.Homotopy (firstEdge.{u}.trans secondEdge) :=
  have : ContractibleSpace (simplex.obj ⦋2⦌) :=
    P202.CupProduct.DiagonalModels.model_contractible 2
  (SimplyConnectedSpace.paths_homotopic _ _).some

private theorem barTriangleVertex (X : ReducedSpace.{u}) (x : X.space.obj (op ⦋2⦌))
    (j : Fin 3) : characteristic X.space ⦋2⦌ (x, simplexVertex 2 j) = basepoint X := by
  let α : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const _ _ j
  have h : simplex.map α (simplexVertex 0 0) = simplexVertex 2 j := by
    change ULift.up (StdSimplex.map α (StdSimplex.single 0)) = _
    rw [StdSimplex.map_single]
    rfl
  rw [← h, ← characteristic_relation X.space α x]
  exact congrArg (fun y ↦ characteristic X.space ⦋0⦌ (y, simplexVertex 0 0)) (X.eq_zero _)

private theorem barTriangleEdge (X : ReducedSpace.{u}) (x : X.space.obj (op ⦋2⦌))
    (α : ⦋1⦌ ⟶ ⦋2⦌) (t : I) :
    characteristic X.space ⦋2⦌ (x, simplexEdge α t) = edge X (X.space.map α.op x) t :=
  (characteristic_relation X.space α x _).symm

private def barTriangleFamily (X : ReducedSpace.{u}) (s : I) (x : X.space.obj (op ⦋2⦌)) :
    groupCompletion X where
  toFun t := characteristic X.space ⦋2⦌ (x, trianglePathHomotopy.{u} (s, t))
  continuous_toFun := by
    let S : CompHaus.{u} := CompHaus.of (ULift.{u} I)
    let g : C(S, TopCat.of (X.space.obj (op ⦋2⦌) × simplex.obj ⦋2⦌)) :=
      ⟨fun t ↦ (x, trianglePathHomotopy.{u} (s, t.down)),
        continuous_const.prodMk
          (trianglePathHomotopy.{u}.continuous.comp (continuous_const.prodMk continuous_uliftDown))⟩
    exact (characteristic X.space ⦋2⦌).hom.continuous.comp
      ((continuous_test g).comp continuous_uliftUp)
  source' := by
    rw [Path.Homotopy.source]
    exact barTriangleVertex X x 0
  target' := by
    rw [Path.Homotopy.target]
    exact barTriangleVertex X x 2

private theorem barTriangleFamily_continuous (X : ReducedSpace.{u})
    [CompactlyGeneratedSpace (X.space.obj (op ⦋2⦌))] :
    Continuous (fun p : I × X.space.obj (op ⦋2⦌) ↦ barTriangleFamily X p.1 p.2) := by
  let A := X.space.obj (op ⦋2⦌)
  let curried (x : A) : C(I, groupCompletion X) :=
    ⟨fun s ↦ barTriangleFamily X s x, Path.continuous_uncurry_iff.mp (by
      let S : CompHaus.{u} := CompHaus.of (ULift.{u} (I × I))
      let g : C(S, TopCat.of (A × simplex.obj ⦋2⦌)) :=
        ⟨fun st ↦ (x, trianglePathHomotopy.{u} st.down),
          continuous_const.prodMk (trianglePathHomotopy.{u}.continuous.comp continuous_uliftDown)⟩
      exact (characteristic X.space ⦋2⦌).hom.continuous.comp
        ((continuous_test g).comp continuous_uliftUp))⟩
  have hc : Continuous curried := by
    apply continuous_from_uCompactlyGeneratedSpace
    intro S k
    apply ContinuousMap.continuous_of_continuous_uncurry
    apply Path.continuous_uncurry_iff.mp
    let K : CompHaus.{u} := CompHaus.of ((S × I) × I)
    let g : C(K, TopCat.of (A × simplex.obj ⦋2⦌)) :=
      ⟨fun p ↦ (k p.1.1, trianglePathHomotopy.{u} (p.1.2, p.2)),
        (k.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
          (trianglePathHomotopy.{u}.continuous.comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
    exact (characteristic X.space ⦋2⦌).hom.continuous.comp (continuous_test g)
  exact (ContinuousMap.continuous_uncurry_of_continuous ⟨curried, hc⟩).comp
    (continuous_snd.prodMk continuous_fst)

/-- The edge map takes the middle face of a bar triangle to the product
of the consecutive edge loops, through a homotopy continuous in the triangle. -/
theorem completionMultiplication (M : ReducedSimplicialBar.{u}) :
    (PontryaginHomologySpec.productOutput M ≫ edgeUnit M).hom.Homotopic
      (PontryaginHomologySpec.productInput M ≫ productMap (edgeUnit M) (edgeUnit M) ≫ PontryaginHomologySpec.loopProduct M).hom := by
  let X := realizedRows M
  let : CompactlyGeneratedSpace (X.space.obj (op ⦋2⦌)) :=
    kification_cg (SSet.toTop.obj (M.rows.obj (op ⦋2⦌)))
  refine ⟨⟨⟨fun p ↦ barTriangleFamily X p.1 p.2, barTriangleFamily_continuous X⟩, ?_, ?_⟩⟩
  · intro x
    ext t
    change characteristic X.space ⦋2⦌ (x, trianglePathHomotopy.{u} (0, t)) =
      edge X (X.space.map (SimplexCategory.δ (1 : Fin 3)).op x) t
    rw [show trianglePathHomotopy.{u} (0, t) = longEdge t from
      congrArg (fun p : Path (simplexVertex 2 0) (simplexVertex 2 2) ↦ p t)
        (Path.Homotopy.eval_zero trianglePathHomotopy.{u})]
    exact barTriangleEdge X x _ t
  · intro x
    ext t
    change characteristic X.space ⦋2⦌ (x, trianglePathHomotopy.{u} (1, t)) =
      ((edgeUnit M (X.space.map (SimplexCategory.mkOfSucc (0 : Fin 2)).op x)).trans
        (edgeUnit M (X.space.map (SimplexCategory.mkOfSucc (1 : Fin 2)).op x))) t
    rw [show trianglePathHomotopy.{u} (1, t) = (firstEdge.trans secondEdge) t from
      congrArg (fun p : Path (simplexVertex 2 0) (simplexVertex 2 2) ↦ p t)
        (Path.Homotopy.eval_one trianglePathHomotopy.{u}), Path.trans_apply, Path.trans_apply]
    split
    · exact barTriangleEdge X x _ _
    · exact barTriangleEdge X x _ _

end CompletionProduct

section ContractibleFiber

open TopologyModelSpec (HomotopyFiber fiberPath)

variable {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]

private def intervalInterpolate (s a b : I) : I :=
  ⟨(1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (b : ℝ), by
    constructor
    · exact add_nonneg
        (mul_nonneg (sub_nonneg.mpr s.property.2) a.property.1)
        (mul_nonneg s.property.1 b.property.1)
    · have ha := mul_le_mul_of_nonneg_left a.property.2 (sub_nonneg.mpr s.property.2)
      have hb := mul_le_mul_of_nonneg_left b.property.2 s.property.1
      linarith⟩

@[simp] private theorem intervalInterpolate_zero (a b : I) : intervalInterpolate 0 a b = a := by
  apply Subtype.ext
  simp [intervalInterpolate]

@[simp] private theorem intervalInterpolate_one (a b : I) : intervalInterpolate 1 a b = b := by
  apply Subtype.ext
  simp [intervalInterpolate]

@[simp] private theorem intervalInterpolate_self (s a : I) : intervalInterpolate s a a = a := by
  apply Subtype.ext
  change (1 - (s : ℝ)) * (a : ℝ) + (s : ℝ) * (a : ℝ) = (a : ℝ)
  ring

@[simp] private theorem intervalInterpolate_zero_one (s : I) : intervalInterpolate s 0 1 = s := by
  apply Subtype.ext
  simp [intervalInterpolate]

private theorem continuous_intervalInterpolate {A : Type*} [TopologicalSpace A]
    {s a b : A → I} (hs : Continuous s) (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun x ↦ intervalInterpolate (s x) (a x) (b x)) :=
  (((continuous_const.sub (continuous_subtype_val.comp hs)).mul
    (continuous_subtype_val.comp ha)).add
      ((continuous_subtype_val.comp hs).mul (continuous_subtype_val.comp hb))).subtype_mk _

/-- The path obtained by following the remaining part of a contraction,
projected to the base of the homotopy fiber. -/
private def contractionTail (f : C(E, B)) {e : E}
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) (s : I) (x : E) :
    Path (f (h (s, x))) (f x) where
  toFun t := f (h (intervalInterpolate s t 1, x))
  continuous_toFun := f.continuous.comp (h.continuous.comp
    ((continuous_intervalInterpolate continuous_const continuous_id continuous_const).prodMk
      continuous_const))
  source' := by simp
  target' := by simp

private theorem contractionTail_continuous {A : Type*} [TopologicalSpace A]
    (f : C(E, B)) {e : E} (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E))
    {s : A → I} {x : A → E} (hs : Continuous s) (hx : Continuous x) :
    Continuous (fun p : A × I ↦ contractionTail f h (s p.1) (x p.1) p.2) :=
  f.continuous.comp (h.continuous.comp
    ((continuous_intervalInterpolate (hs.comp continuous_fst) continuous_snd continuous_const).prodMk
      (hx.comp continuous_fst)))

private theorem fiberPath_continuous {f : C(E, B)} {b : B} :
    Continuous (fun p : HomotopyFiber f b × I ↦ fiberPath p.1 p.2) := by
  change Continuous (fun p : HomotopyFiber f b × I ↦ p.1.val.2 p.2)
  exact (continuous_eval (F := C(I, B))).comp
    (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk continuous_snd)

private def fiberFromPaths {A : Type*} [TopologicalSpace A] {f : C(E, B)} {b : B}
    (x : C(A, E)) (p : ∀ a, Path (f (x a)) b)
    (hp : Continuous (fun q : A × I ↦ p q.1 q.2)) : C(A, HomotopyFiber f b) :=
  ⟨fun a ↦ ⟨(x a, (p a).toContinuousMap), (p a).source, (p a).target⟩,
    (x.continuous.prodMk (ContinuousMap.continuous_of_continuous_uncurry
      (fun a ↦ (p a).toContinuousMap) hp)).subtype_mk _⟩

private theorem fiber_ext {f : C(E, B)} {b : B} {p q : HomotopyFiber f b}
    (hx : p.val.1 = q.val.1) (hp : ∀ t : I, p.val.2 t = q.val.2 t) : p = q :=
  Subtype.ext (Prod.ext hx (ContinuousMap.ext hp))

private def contractionPath (f : C(E, B)) {e : E} {b : B} (hb : f e = b)
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) (x : E) :
    Path b (f x) :=
  (contractionTail f h 0 x).cast (hb.symm.trans (congrArg f (h.apply_zero x)).symm) rfl

/-- Comparison from the path fiber to the loop space using a contraction
from a point lying over the specified basepoint. -/
def fiberToLoops (f : C(E, B)) {e : E} {b : B} (hb : f e = b)
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) :
    C(HomotopyFiber f b, Path b b) where
  toFun p := (contractionPath f hb h p.val.1).trans (fiberPath p)
  continuous_toFun := Path.continuous_uncurry_iff.mp
    (Path.trans_continuous_family
      (fun p : HomotopyFiber f b ↦ contractionPath f hb h p.val.1)
      (contractionTail_continuous f h continuous_const (continuous_fst.comp continuous_subtype_val))
      fiberPath fiberPath_continuous)

private def delayCoordinate (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1)

private theorem continuous_delayCoordinate : Continuous delayCoordinate :=
  continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)

@[simp] private theorem delayCoordinate_zero : delayCoordinate 0 = 0 := by
  apply Set.projIcc_of_le_left
  norm_num

@[simp] private theorem delayCoordinate_one : delayCoordinate 1 = 1 := by
  apply Set.projIcc_of_right_le
  norm_num

/-- Removing the initial constant half of a path by reparametrization. -/
private def removePathDelay {x y : B} (s : I) (p : Path x y) : Path x y where
  toFun t := p (intervalInterpolate s (delayCoordinate t) t)
  continuous_toFun := p.continuous.comp
    (continuous_intervalInterpolate continuous_const continuous_delayCoordinate continuous_id)
  source' := by simp
  target' := by simp

private theorem removePathDelay_continuous {A : Type*} [TopologicalSpace A] {x y : A → B}
    (p : ∀ a, Path (x a) (y a)) (hp : Continuous (fun q : A × I ↦ p q.1 q.2))
    {s : A → I} (hs : Continuous s) :
    Continuous (fun q : A × I ↦ removePathDelay (s q.1) (p q.1) q.2) :=
  hp.comp (continuous_fst.prodMk
    (continuous_intervalInterpolate (hs.comp continuous_fst)
      (continuous_delayCoordinate.comp continuous_snd) continuous_snd))

@[simp] private theorem removePathDelay_zero {x y : B} (p : Path x y) :
    removePathDelay 0 p = (Path.refl x).trans p := by
  ext t
  change p (intervalInterpolate 0 (delayCoordinate t) t) = _
  rw [intervalInterpolate_zero]
  change p (delayCoordinate t) =
    (if (t : ℝ) ≤ 1 / 2 then (Path.refl x).extend (2 * t) else p.extend (2 * t - 1))
  by_cases ht : (t : ℝ) ≤ 1 / 2
  · have ht' : 2 * (t : ℝ) - 1 ≤ 0 := by linarith
    rw [ite_eq_left ht, show delayCoordinate t = 0 from Set.projIcc_of_le_left zero_le_one ht']
    simp
  · rw [ite_eq_right ht]
    rfl

@[simp] private theorem removePathDelay_one {x y : B} (p : Path x y) :
    removePathDelay 1 p = p := by
  ext t
  change p (intervalInterpolate 1 (delayCoordinate t) t) = p t
  simp

private def moveFiberHomotopy (f : C(E, B)) {e : E} {b : B}
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) :
    C(I × HomotopyFiber f b, HomotopyFiber f b) :=
  let x : C(I × HomotopyFiber f b, E) := h.toContinuousMap.comp
    ⟨fun p ↦ (p.1, p.2.val.1),
      continuous_fst.prodMk ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)⟩
  fiberFromPaths x (fun p ↦ (contractionTail f h p.1 p.2.val.1).trans (fiberPath p.2))
    (Path.trans_continuous_family
      (fun p : I × HomotopyFiber f b ↦ contractionTail f h p.1 p.2.val.1)
      (contractionTail_continuous f h continuous_fst
        ((continuous_fst.comp continuous_subtype_val).comp continuous_snd))
      (fun p : I × HomotopyFiber f b ↦ fiberPath p.2) (fiberPath_continuous.comp
        (continuous_snd.prodMap continuous_id)))

private def removeFiberDelay (f : C(E, B)) (b : B) :
    C(I × HomotopyFiber f b, HomotopyFiber f b) :=
  fiberFromPaths ⟨fun p ↦ p.2.val.1, (continuous_fst.comp continuous_subtype_val).comp continuous_snd⟩
    (fun p ↦ removePathDelay p.1 (fiberPath p.2))
    (removePathDelay_continuous (fun p : I × HomotopyFiber f b ↦ fiberPath p.2) (fiberPath_continuous.comp
      (continuous_snd.prodMap continuous_id)) continuous_fst)

private abbrev loopsToFiberAt (f : C(E, B)) {e : E} {b : B} (hb : f e = b) :
    C(Path b b, HomotopyFiber f b) :=
  (TopologyModelSpec.loopsToFiber (⟨f, hb⟩ : TopologyModelSpec.BasedMap e b)).map

private theorem fiberToLoops_leftInv (f : C(E, B)) {e : E} {b : B} (hb : f e = b)
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) :
    ((loopsToFiberAt f hb).comp (fiberToLoops f hb h)).Homotopic (ContinuousMap.id _) := by
  let d : C(HomotopyFiber f b, HomotopyFiber f b) :=
    (removeFiberDelay f b).comp ⟨fun a ↦ (0, a), continuous_const.prodMk continuous_id⟩
  refine ⟨(show ((loopsToFiberAt f hb).comp (fiberToLoops f hb h)).Homotopy d from
    ⟨moveFiberHomotopy f h, ?_, ?_⟩).trans (show d.Homotopy (ContinuousMap.id _) from
    ⟨removeFiberDelay f b, fun _ ↦ rfl, ?_⟩)⟩
  · intro p
    refine fiber_ext ?_ (fun _ ↦ rfl)
    exact h.apply_zero p.val.1
  · intro p
    refine fiber_ext (h.apply_one p.val.1) ?_
    intro t
    have he : (contractionTail f h 1 p.val.1).cast (by simp) rfl = Path.refl (f p.val.1) := by
      ext q
      change f (h (intervalInterpolate 1 q 1, p.val.1)) = f p.val.1
      simp
    change ((contractionTail f h 1 p.val.1).trans (fiberPath p)) t =
      removePathDelay 0 (fiberPath p) t
    rw [removePathDelay_zero]
    exact congrArg (fun c : Path (f p.val.1) (f p.val.1) ↦ (c.trans (fiberPath p)) t) he
  · intro p
    refine fiber_ext (show _ = _ from rfl) ?_
    intro t
    change removePathDelay 1 (fiberPath p) t = fiberPath p t
    rw [removePathDelay_one]

private theorem fiberToLoops_rightInv (f : C(E, B)) {e : E} {b : B} (hb : f e = b)
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) :
    ((fiberToLoops f hb h).comp (loopsToFiberAt f hb)).Homotopic (ContinuousMap.id _) := by
  have : ContractibleSpace E := (contractible_iff_id_nullhomotopic _).mpr ⟨e, ⟨h.symm⟩⟩
  let c : Path e e :=
    ⟨⟨fun t ↦ h (t, e), h.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      h.apply_zero e, h.apply_one e⟩
  obtain ⟨k⟩ := SimplyConnectedSpace.paths_homotopic c (Path.refl e)
  let p (t : I) : Path b b := ((k.eval t).map f.continuous).cast hb.symm hb.symm
  have hp : Continuous (fun q : (I × Path b b) × I ↦ p q.1.1 q.2) :=
    f.continuous.comp (k.continuous.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
  let d : C(Path b b, Path b b) :=
    ⟨fun q ↦ removePathDelay 0 q, Path.continuous_uncurry_iff.mp
      (removePathDelay_continuous id continuous_eval continuous_const)⟩
  refine ⟨(show ((fiberToLoops f hb h).comp (loopsToFiberAt f hb)).Homotopy d from
    ⟨⟨fun a ↦ (p a.1).trans a.2, Path.continuous_uncurry_iff.mp
      (Path.trans_continuous_family
        (fun a : I × Path b b ↦ p a.1) hp Prod.snd
        (continuous_eval.comp (continuous_snd.prodMap continuous_id)))⟩, ?_, ?_⟩).trans
    (show d.Homotopy (ContinuousMap.id _) from
      ⟨⟨fun a ↦ removePathDelay a.1 a.2, Path.continuous_uncurry_iff.mp
        (removePathDelay_continuous Prod.snd
          (continuous_eval.comp (continuous_snd.prodMap continuous_id)) continuous_fst)⟩,
        fun _ ↦ rfl, removePathDelay_one⟩)⟩
  · intro a
    have h₀ : p 0 = (contractionPath f hb h e).cast rfl hb.symm := by
      dsimp only [p]
      rw [Path.Homotopy.eval_zero]
      ext t
      change f (h (t, e)) = f (h (intervalInterpolate 0 t 1, e))
      simp
    change (p 0).trans a = (contractionPath f hb h e).trans (a.cast hb rfl)
    rw [h₀]
    rfl
  · intro a
    have h₁ : p 1 = Path.refl b := by
      dsimp only [p]
      rw [Path.Homotopy.eval_one]
      ext t
      exact hb
    change (p 1).trans a = removePathDelay 0 a
    rw [h₁, removePathDelay_zero]

/-- The path fiber of a map with contractible total space is homotopy
equivalent to the based loop space. Its forward map uses the given
contraction, so its action on a stage can be computed. -/
def contractibleFiberEquiv (f : C(E, B)) {e : E} {b : B} (hb : f e = b)
    (h : (ContinuousMap.const E e).Homotopy (ContinuousMap.id E)) :
    ContinuousMap.HomotopyEquiv (HomotopyFiber f b) (Path b b) where
  toFun := fiberToLoops f hb h
  invFun := loopsToFiberAt f hb
  left_inv := fiberToLoops_leftInv f hb h
  right_inv := fiberToLoops_rightInv f hb h

end ContractibleFiber

section PontryaginNaturality

set_option backward.isDefEq.respectTransparency false

open P202Specs.AlexanderWhitney (productMap)
open scoped DirectSum

private theorem pointClass_naturality {X Y : TopCat.{u}} (f : X ⟶ Y) (x : X) :
    Hmap f 0 (pointClass X x) = pointClass Y (f x) :=
  PontryaginHomology.pointClass_naturality f x

private theorem homologyMap_eq_of_homotopic {X Y : TopCat.{u}} {f g : X ⟶ Y}
    (h : f.hom.Homotopic g.hom) (n : ℕ) : Hmap f n = Hmap g n :=
  (P202.PrismHomotopy.homology ℤ ℤ h.some n).1

private def denominators (X : ReducedSimplicialBar.{u})
    [DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace X))] :
    Submonoid (⨁ n : ℕ, H (PontryaginHomologySpec.monoidSpace X) n) :=
  Submonoid.closure (Set.range fun x : PontryaginHomologySpec.monoidSpace X ↦
    DirectSum.of (H (PontryaginHomologySpec.monoidSpace X)) 0
      (pointClass (PontryaginHomologySpec.monoidSpace X) x))

/-- With the Pontryagin operations specified by the two geometric products,
the bar-edge map preserves each homogeneous product. -/
theorem completionHomology_mul (M : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace M))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin M r) (hs : PontryaginHomologySpec.IsLoopPontryagin M s)
    {p q : ℕ} (a : H (PontryaginHomologySpec.monoidSpace M) p) (b : H (PontryaginHomologySpec.monoidSpace M) q) :
    Hmap (edgeUnit M) (p + q) (GradedMonoid.GMul.mul (A := H (PontryaginHomologySpec.monoidSpace M)) a b) =
      GradedMonoid.GMul.mul (A := H (PontryaginHomologySpec.completedSpace M))
        (Hmap (edgeUnit M) p a) (Hmap (edgeUnit M) q b) := by
  obtain ⟨c, hc, hm⟩ := hr.2 p q a b
  rw [hm c hc, hs.2]
  have he := homologyMap_eq_of_homotopic (completionMultiplication M) (p + q)
  change (TopologyModelSpec.integralHomology ((p + q : ℕ) : ℤ)).map
    (PontryaginHomologySpec.productOutput M ≫ edgeUnit M) =
    (TopologyModelSpec.integralHomology ((p + q : ℕ) : ℤ)).map
      (PontryaginHomologySpec.productInput M ≫ productMap (edgeUnit M) (edgeUnit M) ≫ PontryaginHomologySpec.loopProduct M) at he
  simp only [Functor.map_comp] at he
  have ht := congrArg (fun f ↦ f c) he
  change Hmap (edgeUnit M) (p + q) (Hmap (PontryaginHomologySpec.productOutput M) (p + q) c) =
    Hmap (PontryaginHomologySpec.loopProduct M) (p + q)
      (Hmap (productMap (edgeUnit M) (edgeUnit M)) (p + q)
        (Hmap (PontryaginHomologySpec.productInput M) (p + q) c)) at ht
  have hcross : Hmap (productMap (edgeUnit M) (edgeUnit M)) (p + q) (cross p q a b) =
      cross p q (Hmap (edgeUnit M) p a) (Hmap (edgeUnit M) q b) :=
    PontryaginHomology.cross_naturality (edgeUnit M) (edgeUnit M) p q a b
  rw [hc, hcross] at ht
  exact ht

private theorem completionHomology_one (M : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace M))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin M r) (hs : PontryaginHomologySpec.IsLoopPontryagin M s) :
    Hmap (edgeUnit M) 0 (GradedMonoid.GOne.one (A := H (PontryaginHomologySpec.monoidSpace M))) =
      GradedMonoid.GOne.one (A := H (PontryaginHomologySpec.completedSpace M)) := by
  rw [hr.1, hs.1, pointClass_naturality]
  apply congrArg (pointClass (PontryaginHomologySpec.completedSpace M))
  let X := realizedRows M
  let : CompactlyGeneratedSpace (X.space.obj (op ⦋1⦌)) :=
    kification_cg (SSet.toTop.obj (M.rows.obj (op ⦋1⦌)))
  exact KTheoryFoundations.Topology.groupCompletionUnit_basepoint X

/-- The actual homology maps of the bar-edge unit assemble to a ring map
when the graded ring structures are given by the two Pontryagin products. -/
def completionHomologyRingMap (M : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace M))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin M r) (hs : PontryaginHomologySpec.IsLoopPontryagin M s) :
    (⨁ n : ℕ, H (PontryaginHomologySpec.monoidSpace M) n) →+* (⨁ n : ℕ, H (PontryaginHomologySpec.completedSpace M) n) :=
  DirectSum.toSemiring (fun n ↦
    (DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) n).comp (Hmap (edgeUnit M) n).hom.toAddMonoidHom)
    (by
      change DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) 0 (Hmap (edgeUnit M) 0 _) = 1
      rw [completionHomology_one M hr hs]
      rfl)
    (by
      intro p q a b
      change DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) (p + q) (Hmap (edgeUnit M) (p + q) _) =
        DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) p (Hmap (edgeUnit M) p a) *
          DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) q (Hmap (edgeUnit M) q b)
      rw [completionHomology_mul M hr hs, DirectSum.of_mul_of])

@[simp] theorem completionHomologyRingMap_of (M : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace M))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin M r) (hs : PontryaginHomologySpec.IsLoopPontryagin M s)
    (n : ℕ) (a : H (PontryaginHomologySpec.monoidSpace M) n) :
    completionHomologyRingMap M hr hs (DirectSum.of (H (PontryaginHomologySpec.monoidSpace M)) n a) =
      DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) n (Hmap (edgeUnit M) n a) := by
  simp [completionHomologyRingMap, DirectSum.toAddMonoid_of]

/-- The reversed loop represents the inverse of a degree-zero loop class. -/
theorem loopPointClass_isUnit (M : ReducedSimplicialBar.{u})
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hs : PontryaginHomologySpec.IsLoopPontryagin M s) (p : PontryaginHomologySpec.completedSpace M) :
    IsUnit (DirectSum.of (H (PontryaginHomologySpec.completedSpace M)) 0 (pointClass (PontryaginHomologySpec.completedSpace M) p)) := by
  obtain ⟨h, h'⟩ := PontryaginHomology.loopClassInverse M s hs p
  exact isUnit_iff_exists.mpr ⟨_, h, h'⟩

/-- The actual completion homomorphism takes all component denominators
to units. -/
theorem completionHomologyRingMap_units (M : ReducedSimplicialBar.{u})
    [r : DirectSum.GRing (H (PontryaginHomologySpec.monoidSpace M))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace M))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin M r) (hs : PontryaginHomologySpec.IsLoopPontryagin M s)
    (d : denominators M) : IsUnit (completionHomologyRingMap M hr hs d) := by
  rcases d with ⟨d, hd⟩
  change IsUnit (completionHomologyRingMap M hr hs d)
  induction hd using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, rfl⟩ := h
    rw [completionHomologyRingMap_of, pointClass_naturality]
    exact loopPointClass_isUnit M hs (edgeUnit M x)
  | one => rw [map_one]; exact isUnit_one
  | mul _ _ _ _ h₁ h₂ => rw [map_mul]; exact h₁.mul h₂

end PontryaginNaturality

section Algebra

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits

variable {R S : Type u} [Ring R] [Ring S] {D : Submonoid R}

/-- The algebraic diagram of right multiplications by a sequence of denominators. -/
def denominatorDiagram (d : ℕ → D) : ℕ ⥤ AddCommGrpCat.{u} :=
  Functor.ofSequence (X := fun _ ↦ AddCommGrpCat.of R)
    (fun n ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulRight (d n : R)))

private theorem denominatorDiagram_step (d : ℕ → D) (n : ℕ) :
    (denominatorDiagram d).map (homOfLE (Nat.le_add_right n 1)) =
      AddCommGrpCat.ofHom (AddMonoidHom.mulRight (d n : R)) :=
  Functor.ofSequence_map_homOfLE_succ _ n

private theorem denominatorDiagram_map_add (d : ℕ → D) (n k : ℕ)
    (g : n ⟶ n + k) (a : R) :
    (denominatorDiagram d).map g a = a * ((block d n k : D) : R) := by
  induction k with
  | zero =>
    have hg : g = 𝟙 _ := Subsingleton.elim _ _
    subst g
    simp
  | succ k ih =>
    let l : n ⟶ n + k := homOfLE (Nat.le_add_right n k)
    let m : n + k ⟶ n + k + 1 := homOfLE (Nat.le_add_right _ 1)
    have hg : g = l ≫ m := Subsingleton.elim _ _
    rw [hg, Functor.map_comp]
    change (denominatorDiagram d).map m ((denominatorDiagram d).map l a) = _
    rw [ih l, denominatorDiagram_step d (n + k), block_add, block_one]
    change (a * ((block d n k : D) : R)) * (d (n + k) : R) =
      a * (((block d n k : D) : R) * (d (n + k) : R))
    exact mul_assoc a ((block d n k : D) : R) (d (n + k) : R)

/-- The transition along any interval multiplies by its ordered block. -/
theorem denominatorDiagram_map (d : ℕ → D) {n m : ℕ}
    (g : n ⟶ m) (a : R) :
    (denominatorDiagram d).map g a = a * ((block d n (m - n) : D) : R) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom g)
  rw [Nat.add_sub_cancel_left]
  exact denominatorDiagram_map_add d n k g a

private theorem denominatorDiagram_fromZero (d : ℕ → D) (n : ℕ)
    (g : (0 : ℕ) ⟶ n) (a : R) :
    (denominatorDiagram d).map g a = a * ((block d 0 n : D) : R) := by
  rw [denominatorDiagram_map, Nat.sub_zero]

/-- An algebraic recognition criterion for the colimit of an integral
homology telescope. The colimit structure here is only that of abelian
groups. The ring map is fixed by its degreewise map at stage zero. -/
theorem centralLocalization_of_telescope (f : R →+* S) (d : ℕ → D)
    (c : Cocone (denominatorDiagram d)) (hc : IsColimit c)
    (e : c.pt ≅ AddCommGrpCat.of S)
    (hzero : ∀ a : R, e.hom (c.ι.app 0 a) = f a)
    (hcentral : ∀ (d : D) (a : R), (d : R) * a = a * d)
    (hunits : ∀ d : D, IsUnit (f d))
    (hstage : ∀ (n : ℕ) (a : R),
      e.hom (c.ι.app n a) = f a * e.hom (c.ι.app n (1 : R))) :
    IsCentralLocalization D f := by
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u}
    (forget AddCommGrpCat.{u})
  have ht := isColimitOfPreserves (forget (AddCommGrpCat.{u})) hc
  refine ⟨hcentral, hunits, ?_, ?_⟩
  · intro b
    obtain ⟨n, a, ha⟩ := Types.jointly_surjective_of_isColimit ht (e.inv b)
    change R at a
    change c.ι.app n a = e.inv b at ha
    have hrep : e.hom (c.ι.app n a) = b := by
      rw [ha]
      exact congrArg (fun f : AddCommGrpCat.of S ⟶ AddCommGrpCat.of S ↦ f b) e.inv_hom_id
    let g : (0 : ℕ) ⟶ n := homOfLE (Nat.zero_le n)
    let dₙ := block d 0 n
    have hleg : c.ι.app n (dₙ : R) = c.ι.app 0 (1 : R) := by
      have h := CategoryTheory.congr_fun (c.w g) (1 : R)
      change c.ι.app n ((denominatorDiagram d).map g (1 : R)) = c.ι.app 0 (1 : R) at h
      simpa only [denominatorDiagram_fromZero, one_mul] using h
    have hleft : f (dₙ : R) * e.hom (c.ι.app n (1 : R)) = 1 := by
      rw [← hstage, hleg, hzero, map_one]
    obtain ⟨v, hv⟩ := hunits dₙ
    have hright : e.hom (c.ι.app n (1 : R)) * f (dₙ : R) = 1 := by
      rw [← hv] at hleft ⊢
      have hv' : e.hom (c.ι.app n (1 : R)) = (↑v⁻¹ : S) := by
        rw [← one_mul (e.hom _), ← v.inv_mul, mul_assoc, hleft, mul_one]
      rw [hv', v.inv_mul]
    exact ⟨a, dₙ, by rw [← hrep, hstage, mul_assoc, hright, mul_one]⟩
  · intro a b hab
    have h : ((forget (AddCommGrpCat.{u})).mapCocone c).ι.app 0 a = ((forget (AddCommGrpCat.{u})).mapCocone c).ι.app 0 b := by
      have he := (ConcreteCategory.bijective_of_isIso e.hom).1
      exact he ((hzero a).trans (hab.trans (hzero b).symm))
    obtain ⟨n, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht a b).mp h
    change (denominatorDiagram d).map g a = (denominatorDiagram d).map g b at hg
    rw [denominatorDiagram_fromZero, denominatorDiagram_fromZero] at hg
    exact ⟨block d 0 n, (hcentral _ _).trans (hg.trans (hcentral _ _).symm)⟩

/-- When each chosen generator appears arbitrarily far in a sequence, each
denominator divides an ordered product starting at any stage. -/
theorem denominator_divides_block (A : Set R)
    (d : ℕ → Submonoid.closure A)
    (hcomm : ∀ (x y : Submonoid.closure A), x * y = y * x)
    (hvisits : ∀ x ∈ A, ∀ k, ∃ j ≥ k, (d j : R) = x)
    (x : Submonoid.closure A) (k : ℕ) :
    ∃ n : ℕ, ∃ y : Submonoid.closure A, block d k n = x * y := by
  rcases x with ⟨x, hx⟩
  induction hx using Submonoid.closure_induction generalizing k with
  | mem x hx =>
    obtain ⟨j, hj, he⟩ := hvisits x hx k
    have he' : d j = ⟨x, Submonoid.subset_closure hx⟩ := Subtype.ext he
    refine ⟨j - k + 1, block d k (j - k), ?_⟩
    rw [block_add, block_one, Nat.add_sub_of_le hj, he', hcomm]
  | one =>
    refine ⟨0, 1, ?_⟩
    change block d k 0 = (1 : Submonoid.closure A) * 1
    simp
  | mul x y hx hy ihx ihy =>
    obtain ⟨a, p, hp⟩ := ihx k
    obtain ⟨b, q, hq⟩ := ihy (k + a)
    refine ⟨a + b, p * q, ?_⟩
    rw [block_add, hp, hq]
    change ((⟨x, hx⟩ : Submonoid.closure A) * p) * ((⟨y, hy⟩ : Submonoid.closure A) * q) =
      ((⟨x, hx⟩ : Submonoid.closure A) * (⟨y, hy⟩ : Submonoid.closure A)) * (p * q)
    calc
      _ = (⟨x, hx⟩ : Submonoid.closure A) * (p * ⟨y, hy⟩) * q := by
        rw [mul_assoc, ← mul_assoc p, ← mul_assoc]
      _ = _ := by rw [hcomm p ⟨y, hy⟩]; simp only [mul_assoc]

private def denominatorActionCocone (d : ℕ → D) (c : Cocone (denominatorDiagram d))
    (z : R) (hcomm : ∀ n, (d n : R) * z = z * d n) : Cocone (denominatorDiagram d) where
  pt := c.pt
  ι := NatTrans.ofSequence
    (fun n ↦ AddCommGrpCat.ofHom (AddMonoidHom.mulRight z) ≫ c.ι.app n) (by
      intro n
      dsimp
      have h := c.w (homOfLE (Nat.le_add_right n 1))
      rw [denominatorDiagram_step] at h
      rw [denominatorDiagram_step]
      apply ConcreteCategory.hom_ext
      intro a
      change R at a
      change c.ι.app (n + 1) ((a * (d n : R)) * z) = c.ι.app n (a * z)
      have hp : (a * (d n : R)) * z = (a * z) * (d n : R) := by
        rw [mul_assoc, hcomm, ← mul_assoc]
      rw [hp]
      exact congrArg (fun g : AddCommGrpCat.of R ⟶ c.pt ↦ g (a * z)) h)

/-- Right multiplication by an element commuting with the transitions
descends to the colimit of the sequence. -/
def denominatorAction (d : ℕ → D) {c : Cocone (denominatorDiagram d)} (hc : IsColimit c)
    (z : R) (hcomm : ∀ n, (d n : R) * z = z * d n) : c.pt ⟶ c.pt :=
  hc.desc (denominatorActionCocone d c z hcomm)

@[simp] theorem denominatorAction_apply (d : ℕ → D) {c : Cocone (denominatorDiagram d)}
    (hc : IsColimit c) (z : R) (hcomm : ∀ n, (d n : R) * z = z * d n)
    (n : ℕ) (a : R) : denominatorAction d hc z hcomm (c.ι.app n a) = c.ι.app n (a * z) :=
  congrArg (fun g : AddCommGrpCat.of R ⟶ c.pt ↦ g a)
    (hc.fac (denominatorActionCocone d c z hcomm) n)

/-- A central denominator which divides a block after every stage acts by
an automorphism of the algebraic telescope. -/
theorem denominatorAction_bijective (d : ℕ → D) {c : Cocone (denominatorDiagram d)}
    (hc : IsColimit c) (z : D) (hcentral : ∀ a : R, a * (z : R) = (z : R) * a)
    (hdiv : ∀ n, ∃ k y, block d n k = z * y) :
    Function.Bijective (denominatorAction d hc (z : R) (fun n ↦ hcentral (d n))) := by
  let endo := denominatorAction d hc (z : R) (fun n ↦ hcentral (d n))
  have := preservesSmallestFilteredColimits_of_preservesFilteredColimits.{u, u}
    (forget AddCommGrpCat.{u})
  have ht := isColimitOfPreserves (forget AddCommGrpCat.{u}) hc
  change Function.Bijective endo
  constructor
  · apply (injective_iff_map_eq_zero endo.hom).mpr
    intro b hb
    obtain ⟨n, a, rfl⟩ := Types.jointly_surjective_of_isColimit ht b
    change R at a
    have hzero : ((forget AddCommGrpCat.{u}).mapCocone c).ι.app n (a * (z : R)) =
        ((forget AddCommGrpCat.{u}).mapCocone c).ι.app n 0 := by
      change c.ι.app n (a * (z : R)) = c.ι.app n 0
      change endo (c.ι.app n a) = 0 at hb
      simpa only [endo, denominatorAction_apply, map_zero] using hb
    obtain ⟨m, g, he⟩ := (Types.FilteredColimit.isColimit_eq_iff' ht (a * (z : R)) 0).mp hzero
    change (denominatorDiagram d).map g (a * (z : R)) = (denominatorDiagram d).map g 0 at he
    rw [map_zero] at he
    obtain ⟨k, y, hy⟩ := hdiv m
    let j : m ⟶ m + k := homOfLE (Nat.le_add_right m k)
    have hz : (denominatorDiagram d).map j ((denominatorDiagram d).map g a) = 0 := by
      have h := denominatorDiagram_map_add d m k j ((denominatorDiagram d).map g a)
      rw [h, hy, denominatorDiagram_map]
      change (a * ((block d n (m - n) : D) : R)) * ((z : R) * (y : R)) = 0
      rw [← mul_assoc, mul_assoc a, hcentral ((block d n (m - n) : D) : R), ← mul_assoc]
      rw [denominatorDiagram_map] at he
      rw [he, zero_mul]
    change c.ι.app n a = 0
    have h := congrArg (fun g : AddCommGrpCat.of R ⟶ c.pt ↦ g a) (c.w (g ≫ j))
    change ((denominatorDiagram d).map (g ≫ j) ≫ c.ι.app (m + k)) a = c.ι.app n a at h
    rw [Functor.map_comp] at h
    change c.ι.app (m + k) ((denominatorDiagram d).map j ((denominatorDiagram d).map g a)) =
      c.ι.app n a at h
    rw [hz, map_zero] at h
    exact h.symm
  · intro b
    obtain ⟨n, a, rfl⟩ := Types.jointly_surjective_of_isColimit ht b
    change R at a
    obtain ⟨k, y, hy⟩ := hdiv n
    let g : n ⟶ n + k := homOfLE (Nat.le_add_right n k)
    refine ⟨c.ι.app (n + k) (a * (y : R)), ?_⟩
    change denominatorAction d hc (z : R) (fun n ↦ hcentral (d n))
        (c.ι.app (n + k) (a * (y : R))) = c.ι.app n a
    rw [denominatorAction_apply, mul_assoc, hcentral]
    have h := congrArg (fun g : AddCommGrpCat.of R ⟶ c.pt ↦ g a) (c.w g)
    change c.ι.app (n + k) ((denominatorDiagram d).map g a) = c.ι.app n a at h
    rw [denominatorDiagram_map_add d n k g, hy] at h
    exact h

end Algebra


section GradedColimits

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum

private abbrev Ab := AddCommGrpCat.{u}

private abbrev intToAb := forget₂ (ModuleCat.{u} ℤ) Ab.{u}

private def sumHom {A B : ℕ → Ab.{u}} (f : ∀ k, A k ⟶ B k) :
    AddCommGrpCat.of (⨁ k : ℕ, A k) ⟶ AddCommGrpCat.of (⨁ k : ℕ, B k) :=
  AddCommGrpCat.ofHom (DirectSum.map fun k ↦ (f k).hom)

@[simp] private theorem sumHom_of {A B : ℕ → Ab.{u}} (f : ∀ k, A k ⟶ B k) (k : ℕ)
    (a : A k) : sumHom f (DirectSum.of (fun i ↦ A i) k a) =
      DirectSum.of (fun i ↦ B i) k (f k a) :=
  DirectSum.map_of _ _ _

private theorem sumHom_id (A : ℕ → Ab.{u}) :
    sumHom (fun k ↦ 𝟙 (A k)) = 𝟙 (AddCommGrpCat.of (⨁ k : ℕ, A k)) := by
  apply AddCommGrpCat.hom_ext
  exact DirectSum.map_id

private theorem sumHom_comp {A B C : ℕ → Ab.{u}} (f : ∀ k, A k ⟶ B k)
    (g : ∀ k, B k ⟶ C k) :
    sumHom (fun k ↦ f k ≫ g k) = sumHom f ≫ sumHom g := by
  apply AddCommGrpCat.hom_ext
  exact DirectSum.map_comp _ _

private theorem sum_hom_ext {A : ℕ → Ab.{u}} {B : Ab.{u}}
    {f g : AddCommGrpCat.of (⨁ k : ℕ, A k) ⟶ B}
    (h : ∀ k (a : A k), f (DirectSum.of (fun i ↦ A i) k a) =
      g (DirectSum.of (fun i ↦ A i) k a)) : f = g := by
  apply AddCommGrpCat.hom_ext
  apply DirectSum.addHom_ext
  intro k a
  exact h k a

variable {J : Type*} [Category* J]

private abbrev sumDiagram (F : ℕ → J ⥤ Ab.{u}) : J ⥤ Ab.{u} where
  obj j := AddCommGrpCat.of (⨁ k : ℕ, (F k).obj j)
  map f := sumHom (fun k ↦ (F k).map f)
  map_id j := by
    change sumHom (fun k ↦ (F k).map (𝟙 j)) = _
    rw [show (fun k ↦ (F k).map (𝟙 j)) = (fun k ↦ 𝟙 ((F k).obj j)) from
      funext (fun k ↦ (F k).map_id j)]
    exact sumHom_id _
  map_comp f g := by simp only [Functor.map_comp]; exact sumHom_comp _ _

private abbrev sumCocone {F : ℕ → J ⥤ Ab.{u}} (c : ∀ k, Cocone (F k)) :
    Cocone (sumDiagram F) where
  pt := AddCommGrpCat.of (⨁ k : ℕ, (c k).pt)
  ι.app j := sumHom (fun k ↦ (c k).ι.app j)
  ι.naturality i j f := by
    change sumHom (fun k ↦ (F k).map f) ≫ sumHom (fun k ↦ (c k).ι.app j) =
      sumHom (fun k ↦ (c k).ι.app i) ≫ 𝟙 _
    rw [Category.comp_id, ← sumHom_comp]
    simp only [Cocone.w]

private abbrev sumInclusion (A : ℕ → Ab.{u}) (k : ℕ) :
    A k ⟶ AddCommGrpCat.of (⨁ k : ℕ, A k) :=
  AddCommGrpCat.ofHom (DirectSum.of (fun i ↦ A i) k)

private abbrev coconeComponent {F : ℕ → J ⥤ Ab.{u}} (c : Cocone (sumDiagram F)) (k : ℕ) :
    Cocone (F k) where
  pt := c.pt
  ι.app j := sumInclusion (fun l ↦ (F l).obj j) k ≫ c.ι.app j
  ι.naturality i j f := by
    change (F k).map f ≫ sumInclusion (fun l ↦ (F l).obj j) k ≫ c.ι.app j =
      (sumInclusion (fun l ↦ (F l).obj i) k ≫ c.ι.app i) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← c.w f, ← Category.assoc]
    congr 1
    apply ConcreteCategory.hom_ext
    intro a
    exact (sumHom_of (fun l ↦ (F l).map f) k a).symm

private def sumCoconeIsColimit {F : ℕ → J ⥤ Ab.{u}} (c : ∀ k, Cocone (F k))
    (h : ∀ k, IsColimit (c k)) : IsColimit (sumCocone c) where
  desc d := AddCommGrpCat.ofHom
    (DirectSum.toAddMonoid fun k ↦ ((h k).desc (coconeComponent d k)).hom)
  fac d j := by
    apply sum_hom_ext
    intro k a
    change DirectSum.toAddMonoid (fun k ↦ ((h k).desc (coconeComponent d k)).hom)
        (sumHom (fun k ↦ (c k).ι.app j) (DirectSum.of (fun i ↦ (F i).obj j) k a)) =
      d.ι.app j (DirectSum.of (fun i ↦ (F i).obj j) k a)
    erw [sumHom_of (A := fun k ↦ (F k).obj j) (B := fun k ↦ (c k).pt)]
    exact (DirectSum.toAddMonoid_of (β := fun k ↦ (c k).pt) _ k _).trans
      (CategoryTheory.congr_fun ((h k).fac (coconeComponent d k) j) a)
  uniq d m hm := by
    apply sum_hom_ext
    intro k a
    change m (DirectSum.of (fun i ↦ (c i).pt) k a) =
      DirectSum.toAddMonoid (fun k ↦ ((h k).desc (coconeComponent d k)).hom)
        (DirectSum.of (fun i ↦ (c i).pt) k a)
    refine Eq.trans ?_ (DirectSum.toAddMonoid_of (β := fun k ↦ (c k).pt) _ k a).symm
    have he : sumInclusion (fun i ↦ (c i).pt) k ≫ m =
        (h k).desc (coconeComponent d k) := by
      refine (h k).uniq (coconeComponent d k) (sumInclusion (fun i ↦ (c i).pt) k ≫ m) ?_
      intro j
      apply ConcreteCategory.hom_ext
      intro b
      have hb := CategoryTheory.congr_fun (hm j) (DirectSum.of (fun i ↦ (F i).obj j) k b)
      change m (sumHom (fun k ↦ (c k).ι.app j) (DirectSum.of (fun i ↦ (F i).obj j) k b)) =
        d.ι.app j (DirectSum.of (fun i ↦ (F i).obj j) k b) at hb
      erw [sumHom_of (A := fun k ↦ (F k).obj j) (B := fun k ↦ (c k).pt)] at hb
      exact hb
    exact CategoryTheory.congr_fun he a

private abbrev totalHomology (X : TopCat.{u}) := ⨁ k : ℕ, H X k

private def totalHomologyMap {X Y : TopCat.{u}} (f : X ⟶ Y) :
    AddCommGrpCat.of (totalHomology X) ⟶ AddCommGrpCat.of (totalHomology Y) :=
  sumHom fun k ↦ intToAb.map (Hmap f k)

@[simp] private theorem totalHomologyMap_of {X Y : TopCat.{u}} (f : X ⟶ Y)
    (k : ℕ) (a : H X k) : totalHomologyMap f (DirectSum.of (H X) k a) =
      DirectSum.of (H Y) k (Hmap f k a) :=
  sumHom_of (fun k ↦ intToAb.map (Hmap f k)) k a

private theorem totalHomologyMap_comp {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    totalHomologyMap (f ≫ g) = totalHomologyMap f ≫ totalHomologyMap g := by
  simp only [totalHomologyMap, Hmap, PontryaginHomologySpec.Hmap, Functor.map_comp, sumHom_comp]

private theorem sumHom_totalHomologyMap_of {A B C : TopCat.{u}} (f : A ⟶ B)
    (g : ∀ k : ℕ, (TopologyModelSpec.integralHomology (k : ℤ)).obj B ⟶
      (TopologyModelSpec.integralHomology (k : ℤ)).obj C)
    (k : ℕ) (a : H A k) :
    sumHom (fun k ↦ intToAb.map (g k)) (totalHomologyMap f (DirectSum.of (H A) k a)) =
      DirectSum.of (H C) k (g k (Hmap f k a)) :=
  (congrArg (sumHom (fun k ↦ intToAb.map (g k))) (totalHomologyMap_of f k a)).trans
    (sumHom_of (fun k ↦ intToAb.map (g k)) k (Hmap f k a))

end GradedColimits

section CountableTelescope

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum
open CoherentBarModuleTelescopeSpec (LeftModule SpanSequence CylinderCocone HomologyComparison
  zeroSpace zeroMap firstBase firstFiber firstFiberMap fiberVertex)
open TopologyModelSpec (integralHomology)
open private interiorRealizationEquiv realizationChart realizationChart_zero realizationChart_map
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private abbrev firstRow (X : ReducedSimplicialBar.{u}) := PontryaginHomologySpec.monoidSpace X

private abbrev firstVertices (X : ReducedSimplicialBar.{u}) := (X.rows.obj (op ⦋1⦌)) _⦋0⦌

private def realizedVertex {X : ReducedSimplicialBar.{u}} (v : firstVertices X) :
    firstRow X := TopologyModelSpec.vertex v

private theorem pointClass_of_vertex (X : ReducedSimplicialBar.{u}) (x : firstRow X) :
    ∃ v : firstVertices X, pointClass (firstRow X) (realizedVertex v) =
      pointClass (firstRow X) x := by
  let A := X.rows.obj (op ⦋1⦌)
  change TopologyModelSpec.realization.obj A at x
  obtain ⟨⟨n, a, t, _⟩, rfl⟩ := (interiorRealizationEquiv A).surjective x
  let α : ⦋0⦌ ⟶ ⦋n⦌ := SimplexCategory.const _ _ 0
  let t₀ : StdSimplex ℝ (Fin (n + 1)) := (StdSimplex.single (0 : Fin 1)).map α
  let q : Path t₀ t := (PathConnectedSpace.joined t₀ t).some
  refine ⟨A.map α.op a.val, PontryaginHomology.pointClass_path ?_⟩
  refine ⟨⟨fun s ↦ realizationChart a.val (q s), ?_⟩, ?_, ?_⟩
  · let S : CompHaus.{u} := CompHaus.of (ULift.{u} I)
    let g : C(S, TopologyModelSpec.realization.obj A) :=
      (realizationChart a.val).comp (q.toContinuousMap.comp ⟨ULift.down, continuous_uliftDown⟩)
    exact (continuous_test g).comp continuous_uliftUp
  · change realizationChart a.val (q 0) = TopologyModelSpec.vertex (A.map α.op a.val)
    rw [q.source]
    exact (realizationChart_map α a.val (StdSimplex.single (0 : Fin 1))).symm.trans
      (realizationChart_zero _ _)
  · change realizationChart a.val (q 1) = realizationChart a.val t
    rw [q.target]

private theorem repeatingLabels (X : ReducedSimplicialBar.{u}) [Countable (firstVertices X)] :
    ∃ labels : ℕ → firstRow X, ∀ (x : firstRow X) (k : ℕ), ∃ j ≥ k,
      pointClass (firstRow X) (labels j) = pointClass (firstRow X) x := by
  letI : Unique ((X.rows.obj (op ⦋0⦌)) _⦋0⦌) := X.zeroUnique _
  letI : Nonempty (firstVertices X) :=
    ⟨(X.rows.map (SimplexCategory.σ (0 : Fin 1)).op).app _ default⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (firstVertices X)
  refine ⟨fun j ↦ realizedVertex (f (Nat.unpair j).1), ?_⟩
  intro x k
  obtain ⟨v, hv⟩ := pointClass_of_vertex X x
  obtain ⟨i, rfl⟩ := hf v
  exact ⟨Nat.pair i k, Nat.right_le_pair i k, by simpa only [Nat.unpair_pair] using hv⟩

private abbrev totalSource (X : ReducedSimplicialBar.{u}) := totalHomology (firstRow X)

private def componentClass (X : ReducedSimplicialBar.{u}) (x : firstRow X) :
    totalSource X :=
  DirectSum.of (H (firstRow X)) 0 (pointClass (firstRow X) x)

private def componentDenominator (X : ReducedSimplicialBar.{u})
    [DirectSum.GRing (H (firstRow X))] (x : firstRow X) : denominators X :=
  ⟨componentClass X x, Submonoid.subset_closure ⟨x, rfl⟩⟩

private theorem denominators_central (X : ReducedSimplicialBar.{u})
    [DirectSum.GRing (H (firstRow X))]
    (h : ∀ (x : firstRow X) (a : totalSource X), componentClass X x * a = a * componentClass X x)
    (d : denominators X) (a : totalSource X) : (d : totalSource X) * a = a * d := by
  rcases d with ⟨d, hd⟩
  change d * a = a * d
  induction hd using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    exact h m a
  | one => rw [one_mul, mul_one]
  | mul x y hx hy ihx ihy =>
    rw [mul_assoc, ihy, ← mul_assoc, ihx, mul_assoc]

private abbrev regular (X : ReducedSimplicialBar.{u}) := regularCoherentLeftModule X

private abbrev sequenceDenoms {X : ReducedSimplicialBar.{u}} [DirectSum.GRing (H (firstRow X))]
    (labels : ℕ → firstRow X) (n : ℕ) := componentDenominator X (labels n)

private theorem zeroTransition_mul {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    [r : DirectSum.GRing (H (firstRow X))] (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (labels : ℕ → firstRow X) (C : CylinderCocone (regularTranslationSpans X labels))
    (k : ℕ) (Z : HomologyComparison C (k : ℤ) zeroSpace (fun f ↦ zeroMap f))
    (n : ℕ) (a : H (firstRow X) k) :
    DirectSum.of (H (firstRow X)) k (Z.transition n a) =
      DirectSum.of (H (firstRow X)) k a * componentClass X (labels n) := by
  haveI := Z.incomingIso n
  let b := inv (Hmap (zeroMap ((regularTranslationSpans X labels).incoming n)) k) a
  have hb : Hmap (zeroMap ((regularTranslationSpans X labels).incoming n)) k b = a :=
    CategoryTheory.congr_fun (IsIso.inv_hom_id (Hmap (zeroMap
      ((regularTranslationSpans X labels).incoming n)) k)) a
  have ht := CategoryTheory.congr_fun (Z.transition_eq n) b
  change Z.transition n (Hmap (zeroMap ((regularTranslationSpans X labels).incoming n)) k b) =
    Hmap (zeroMap ((regularTranslationSpans X labels).outgoing n)) k b at ht
  rw [hb] at ht
  rw [ht]
  have h := BarTranslationHomology.rightTranslation X hX r hr (labels n) k b
  change DirectSum.of (H (firstRow X)) k
      (Hmap (zeroMap ((regularTranslationSpans X labels).outgoing n)) k b) =
    DirectSum.of (H (firstRow X)) k
      (Hmap (zeroMap ((regularTranslationSpans X labels).incoming n)) k b) *
      componentClass X (labels n) at h
  rwa [hb] at h

private abbrev zeroComparisonCocone {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    {C : CylinderCocone S} {k : ℤ}
    (Z : HomologyComparison C k zeroSpace (fun f ↦ zeroMap f)) :=
  Cocone.mk _ Z.legs

/-- The additive colimit of right multiplications is the total homology
of the zero row of the geometric telescope. -/
private def denominatorCocone {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    [r : DirectSum.GRing (H (firstRow X))] (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (labels : ℕ → firstRow X) (C : CylinderCocone (regularTranslationSpans X labels))
    (Z : ∀ k : ℕ, HomologyComparison C (k : ℤ) zeroSpace (fun f ↦ zeroMap f)) :
    Cocone (denominatorDiagram (sequenceDenoms labels)) where
  pt := AddCommGrpCat.of (totalHomology (zeroSpace C.module))
  ι := NatTrans.ofSequence (fun n ↦ totalHomologyMap (zeroMap (C.stage n))) fun n ↦ by
    change (denominatorDiagram (sequenceDenoms labels)).map (homOfLE (n.le_add_right 1)) ≫
      totalHomologyMap (zeroMap (C.stage (n + 1))) = totalHomologyMap (zeroMap (C.stage n)) ≫ 𝟙 _
    rw [Category.comp_id, denominatorDiagram_step]
    apply sum_hom_ext (A := fun k ↦ intToAb.obj ((integralHomology (k : ℤ)).obj (firstRow X)))
    intro k a
    change totalHomologyMap (zeroMap (C.stage (n + 1)))
        (DirectSum.of (H (firstRow X)) k a * componentClass X (labels n)) =
      totalHomologyMap (zeroMap (C.stage n)) (DirectSum.of (H (firstRow X)) k a)
    erw [← zeroTransition_mul hX hr labels C k (Z k) n a, totalHomologyMap_of, totalHomologyMap_of]
    have hw := (zeroComparisonCocone (Z k)).w (homOfLE (Nat.le_add_right n 1))
    change (Functor.ofSequence (Z k).transition).map (homOfLE (Nat.le_add_right n 1)) ≫
      (Z k).legs.app (n + 1) = (Z k).legs.app n at hw
    rw [Functor.ofSequence_map_homOfLE_succ, (Z k).legs_eq, (Z k).legs_eq] at hw
    exact congrArg (DirectSum.of (H (zeroSpace C.module)) k)
      (CategoryTheory.congr_fun hw a)

private def denominatorCoconeIsColimit {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    [r : DirectSum.GRing (H (firstRow X))] (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (labels : ℕ → firstRow X) (C : CylinderCocone (regularTranslationSpans X labels))
    (Z : ∀ k : ℕ, HomologyComparison C (k : ℤ) zeroSpace (fun f ↦ zeroMap f)) :
    IsColimit (denominatorCocone hX hr labels C Z) := by
  let q k := intToAb.mapCocone (zeroComparisonCocone (Z k))
  let t : denominatorDiagram (sequenceDenoms labels) ⟶ sumDiagram
      (fun k ↦ Functor.ofSequence (Z k).transition ⋙ intToAb) :=
    NatTrans.ofSequence (fun _ ↦ 𝟙 _) fun n ↦ by
      rw [Category.id_comp, Category.comp_id, denominatorDiagram_step]
      apply sum_hom_ext (A := fun k ↦ intToAb.obj ((integralHomology (k : ℤ)).obj (firstRow X)))
      intro k a
      change DirectSum.of (H (firstRow X)) k a * componentClass X (labels n) =
        sumHom (fun k ↦ intToAb.map ((Functor.ofSequence (Z k).transition).map
          (homOfLE (Nat.le_add_right n 1)))) (DirectSum.of (H (firstRow X)) k a)
      erw [sumHom_of, Functor.ofSequence_map_homOfLE_succ]
      exact (zeroTransition_mul hX hr labels C k (Z k) n a).symm
  letI (n : ℕ) : IsIso (t.app n) := by
    change IsIso (𝟙 (AddCommGrpCat.of (⨁ k : ℕ, H (firstRow X) k)))
    infer_instance
  haveI : IsIso t := NatIso.isIso_of_isIso_app t
  have hsum := sumCoconeIsColimit q (fun k ↦ isColimitOfPreserves intToAb (Z k).isColimit)
  apply IsColimit.ofIsoColimit ((IsColimit.precomposeHomEquiv (asIso t) _).symm hsum)
  refine Cocone.ext (Iso.refl _) fun n ↦ ?_
  simp only [Cocone.precompose_obj_ι, NatTrans.comp_app, Category.comp_id, Iso.refl_hom]
  change (𝟙 _) ≫ sumHom (fun k ↦ intToAb.map ((Z k).legs.app n)) =
    totalHomologyMap (zeroMap (C.stage n))
  rw [Category.id_comp]
  simp only [totalHomologyMap, Hmap, PontryaginHomologySpec.Hmap, (Z _).legs_eq]


private theorem sequentialColimitMap_isIso {A : Type*} [Category* A]
    {U V : ℕ ⥤ A} {c : Cocone U} {d : Cocone V}
    (hc : IsColimit c) (hd : IsColimit d) (a : ∀ n, U.obj n ⟶ V.obj n)
    (ha : ∀ n, IsIso (a n))
    (step : ∀ n, U.map (homOfLE (n.le_add_right 1)) ≫ a (n + 1) =
      a n ≫ V.map (homOfLE (n.le_add_right 1)))
    (f : c.pt ⟶ d.pt) (hf : ∀ n, c.ι.app n ≫ f = a n ≫ d.ι.app n) :
    IsIso f := by
  let t := NatTrans.ofSequence a step
  letI (n : ℕ) : IsIso (t.app n) := ha n
  letI : IsIso t := NatIso.isIso_of_isIso_app t
  let e := IsColimit.coconePointsIsoOfNatIso hc hd (asIso t)
  have h : f = e.hom := hc.hom_ext fun n ↦
    (hf n).trans (IsColimit.comp_coconePointsIsoOfNatIso_hom hc hd (asIso t) n).symm
  rw [h]
  infer_instance

private abbrev ZeroHomology {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    (C : CylinderCocone S) (k : ℤ) :=
  HomologyComparison C k zeroSpace (fun f ↦ zeroMap f)

private abbrev FiberHomology {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    (C : CylinderCocone S) (k : ℤ) (b : firstBase X) :=
  HomologyComparison C k (fun P ↦ firstFiber P b) (fun f ↦ firstFiberMap f b)

private abbrev vertexHomology {X : ReducedSimplicialBar.{u}} (P : LeftModule X)
    (b : firstBase X) (i : Fin 2) (k : ℤ) :=
  (integralHomology k).map (fiberVertex P b i)

private abbrev FiberComparisonSquares {X : ReducedSimplicialBar.{u}} {S : SpanSequence X}
    {C : CylinderCocone S} {k : ℤ} {b : firstBase X}
    (Z : ZeroHomology C k) (F : FiberHomology C k b) :=
  (∀ i : Fin 2, ∀ n, F.transition n ≫ vertexHomology (S.stages (n + 1)) b i k =
    vertexHomology (S.stages n) b i k ≫ Z.transition n) ∧
  (∀ i : Fin 2, ∀ n, F.legs.app n ≫ vertexHomology C.module b i k =
    vertexHomology (S.stages n) b i k ≫ Z.legs.app n)

private theorem telescopeInput_isIso {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    {labels : ℕ → firstRow X} {C : CylinderCocone (regularTranslationSpans X labels)}
    {k : ℤ} {b : firstBase X} {Z : ZeroHomology C k} {F : FiberHomology C k b}
    (h : FiberComparisonSquares Z F) :
    IsIso (vertexHomology C.module b 1 k) := by
  apply sequentialColimitMap_isIso F.isColimit Z.isColimit
    (fun _ ↦ vertexHomology (regular X) b 1 k)
    (fun _ ↦ BarTranslationHomology.regularInputIso X hX b k)
  · intro n
    rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
    exact h.1 1 n
  · exact h.2 1

private def telescopeTranslation {X : ReducedSimplicialBar.{u}}
    {labels : ℕ → firstRow X} {C : CylinderCocone (regularTranslationSpans X labels)}
    (hX : IsSegal X) {k : ℤ} {b : firstBase X} {Z : ZeroHomology C k}
    {F : FiberHomology C k b} (h : FiberComparisonSquares Z F) :
    (integralHomology k).obj (zeroSpace C.module) ⟶
      (integralHomology k).obj (zeroSpace C.module) :=
  letI := telescopeInput_isIso hX h
  inv (vertexHomology C.module b 1 k) ≫ vertexHomology C.module b 0 k

private theorem telescopeTranslation_stage {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    [r : DirectSum.GRing (H (firstRow X))] (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    {labels : ℕ → firstRow X} {C : CylinderCocone (regularTranslationSpans X labels)}
    {k : ℕ} {b : firstBase X} {Z : ZeroHomology C (k : ℤ)} {F : FiberHomology C (k : ℤ) b}
    (h : FiberComparisonSquares Z F) (n : ℕ) (a : H (firstRow X) k) :
    ∃ a' : H (firstRow X) k,
      telescopeTranslation hX h (Hmap (zeroMap (C.stage n)) k a) =
        Hmap (zeroMap (C.stage n)) k a' ∧
      DirectSum.of (H (firstRow X)) k a' = componentClass X b * DirectSum.of (H (firstRow X)) k a := by
  haveI := BarTranslationHomology.regularInputIso X hX b (k : ℤ)
  haveI := telescopeInput_isIso hX h
  let v := inv (vertexHomology (regular X) b 1 (k : ℤ)) a
  have hv : vertexHomology (regular X) b 1 (k : ℤ) v = a :=
    CategoryTheory.congr_fun (IsIso.inv_hom_id (vertexHomology (regular X) b 1 (k : ℤ))) a
  refine ⟨vertexHomology (regular X) b 0 (k : ℤ) v, ?_, ?_⟩
  · have hl : Hmap (zeroMap (C.stage n)) k = Z.legs.app n := (Z.legs_eq n).symm
    change telescopeTranslation hX h ((Hmap (zeroMap (C.stage n)) k) a) =
      (Hmap (zeroMap (C.stage n)) k) (vertexHomology (regular X) b 0 (k : ℤ) v)
    rw [hl, ← hv]
    have hu := congrArg (fun f ↦ f ≫ telescopeTranslation hX h) (h.2 1 n)
    have hu' : vertexHomology (regular X) b 1 (k : ℤ) ≫ Z.legs.app n ≫ telescopeTranslation hX h =
        vertexHomology (regular X) b 0 (k : ℤ) ≫ Z.legs.app n := by
      calc
        _ = (F.legs.app n ≫ vertexHomology C.module b 1 (k : ℤ)) ≫
            telescopeTranslation hX h := by
          rw [← Category.assoc]
          exact hu.symm
        _ = F.legs.app n ≫ vertexHomology C.module b 0 (k : ℤ) := by
          simp [telescopeTranslation]
        _ = _ := h.2 0 n
    exact CategoryTheory.congr_fun hu' v
  · have he := BarTranslationHomology.regularOutput X hX r hr b k v
    change DirectSum.of (H (firstRow X)) k (vertexHomology (regular X) b 0 (k : ℤ) v) =
      componentClass X b * DirectSum.of (H (firstRow X)) k
        (vertexHomology (regular X) b 1 (k : ℤ) v) at he
    rwa [hv] at he

set_option maxHeartbeats 1000000 in
private theorem telescopeTranslations {X : ReducedSimplicialBar.{u}} (hX : IsSegal X)
    [r : DirectSum.GRing (H (firstRow X))] (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (labels : ℕ → firstRow X)
    (visits : ∀ (x : firstRow X) (k : ℕ), ∃ j ≥ k,
      pointClass (firstRow X) (labels j) = pointClass (firstRow X) x)
    (central : ∀ (d : denominators X) (a : totalSource X), (d : totalSource X) * a = a * d)
    (C : CylinderCocone (regularTranslationSpans X labels))
    (Z : ∀ k : ℕ, ZeroHomology C (k : ℤ))
    (F : ∀ (k : ℕ) (b : firstBase X), FiberHomology C (k : ℤ) b)
    (h : ∀ k b, FiberComparisonSquares (Z k) (F k b)) :
    HomologicalBarFiberSpec.TranslationsInduceHomologyIsos C.module := by
  let d := sequenceDenoms labels
  let c := denominatorCocone hX hr labels C Z
  let hc := denominatorCoconeIsColimit hX hr labels C Z
  intro b i
  change IsIso ((integralHomology i).map (fiberVertex C.module b 0))
  by_cases hi : i < 0
  · exact (P202.SingularChains.ordinary_negative_homology ℤ ℤ _ i hi).isIso
      (P202.SingularChains.ordinary_negative_homology ℤ ℤ _ i hi) _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hi)
  let T (k : ℕ) := telescopeTranslation hX (h k b)
  let z := componentDenominator X b
  let t : c.pt ⟶ c.pt := sumHom (fun k ↦ intToAb.map (T k))
  have hcomm : ∀ (x y : denominators X), x * y = y * x :=
    fun x y ↦ Subtype.ext (central x y)
  have hvisit : ∀ x ∈ Set.range (componentClass X), ∀ n, ∃ j ≥ n, (d j : totalSource X) = x := by
    rintro x ⟨x, rfl⟩ n
    obtain ⟨j, hj, hp⟩ := visits x n
    exact ⟨j, hj, congrArg (DirectSum.of (H (firstRow X)) 0) hp⟩
  have ht : t = denominatorAction d hc z (fun n ↦ (central z (d n)).symm) := by
    apply hc.hom_ext
    intro n
    apply sum_hom_ext (A := fun k ↦ intToAb.obj ((integralHomology (k : ℤ)).obj (firstRow X)))
    intro k a
    change t (totalHomologyMap (zeroMap (C.stage n)) (DirectSum.of (H (firstRow X)) k a)) =
      denominatorAction d hc z (fun n ↦ (central z (d n)).symm)
        (c.ι.app n (DirectSum.of (H (firstRow X)) k a))
    rw [denominatorAction_apply, ← central z]
    obtain ⟨a', ha', he⟩ := telescopeTranslation_stage hX hr (h k b) n a
    change _ = totalHomologyMap (zeroMap (C.stage n)) (componentClass X b * _)
    rw [← he]
    change sumHom (fun k ↦ intToAb.map (T k))
        (totalHomologyMap (zeroMap (C.stage n)) (DirectSum.of (H (firstRow X)) k a)) =
      totalHomologyMap (zeroMap (C.stage n)) (DirectSum.of (H (firstRow X)) k a')
    exact (sumHom_totalHomologyMap_of (zeroMap (C.stage n)) T k a).trans
      ((congrArg (DirectSum.of (H (zeroSpace C.module)) k) ha').trans
        (totalHomologyMap_of (zeroMap (C.stage n)) k a').symm)
  have hb : Function.Bijective t := ht ▸ denominatorAction_bijective d hc z
    (fun a ↦ (central z a).symm)
    (denominator_divides_block _ d hcomm hvisit z)
  have hk : Function.Bijective (T k) :=
    ⟨(DirectSum.map_injective _).mp hb.1 k, (DirectSum.map_surjective _).mp hb.2 k⟩
  haveI : IsIso (T k) := (ConcreteCategory.isIso_iff_bijective (T k)).2 hk
  haveI := telescopeInput_isIso hX (h k b)
  have he : vertexHomology C.module b 0 (k : ℤ) = vertexHomology C.module b 1 (k : ℤ) ≫ T k := by
    simp [T, telescopeTranslation]
  change IsIso (vertexHomology C.module b 0 (k : ℤ))
  rw [he]
  infer_instance

open BarStageComparisonSpec (stageUnit projection_stageUnit stageInclusion edgeThenLoop
  reversedLoopsInFiber projectedLoop zeroRowInclusion)

private def contractionFrom {Y : TopCat.{u}} (h : CoherentBarModuleTelescopeSpec.Contractible Y)
    (e : Y) : (ContinuousMap.const Y e).Homotopy (ContinuousMap.id Y) := by
  let x := h.choose
  let K := h.choose_spec.some
  let p := (K.evalAt e).symm
  exact (show (ContinuousMap.const Y e).Homotopy (ContinuousMap.const Y x) from
    ⟨⟨fun q ↦ p q.1, p.continuous.comp continuous_fst⟩, fun _ ↦ p.source, fun _ ↦ p.target⟩).trans K

private def reverseLoopsIso (X : ReducedSimplicialBar.{u}) :
    PontryaginHomologySpec.completedSpace X ≅ PontryaginHomologySpec.completedSpace X :=
  TopCat.isoOfHomeo
    ⟨⟨Path.symm, Path.symm, Path.symm_symm, Path.symm_symm⟩,
      Path.continuous_symm, Path.continuous_symm⟩

private def loopInclusion {X : ReducedSimplicialBar.{u}} {L : LeftModule X}
    {e : BarStageComparisonSpec.TotalSpace L}
    (he : BarStageComparisonSpec.projection L e = basepoint (realizedRows X)) :
    PontryaginHomologySpec.completedSpace X ⟶ HomologicalBarFiberSpec.barFiber L :=
  TopCat.ofHom (reversedLoopsInFiber he)

private theorem loopInclusion_isIso {X : ReducedSimplicialBar.{u}} {L : LeftModule X}
    {e : BarStageComparisonSpec.TotalSpace L}
    (he : BarStageComparisonSpec.projection L e = basepoint (realizedRows X))
    (h : (ContinuousMap.const _ e).Homotopy (ContinuousMap.id _)) (k : ℕ) :
    IsIso (Hmap (loopInclusion he) k) := by
  let E := contractibleFiberEquiv (BarStageComparisonSpec.projection L) he h
  let g : PontryaginHomologySpec.completedSpace X ⟶ HomologicalBarFiberSpec.barFiber L :=
    TopCat.ofHom E.invFun
  let f : HomologicalBarFiberSpec.barFiber L ⟶ PontryaginHomologySpec.completedSpace X :=
    TopCat.ofHom E.toFun
  haveI : IsIso (Hmap g k) :=
    (P202.PrismHomotopy.homologyIso ℤ ℤ g f E.right_inv.some E.left_inv.some (k : ℤ)).1
  change IsIso ((integralHomology (k : ℤ)).map ((reverseLoopsIso X).hom ≫ g))
  rw [Functor.map_comp]
  infer_instance

private theorem stageInclusion_hom {X : ReducedSimplicialBar.{u}} {L : LeftModule X}
    (f : BarStageComparisonSpec.StageMap L) :
    (zeroMap f ≫ HomologicalBarFiberSpec.fiberComparison L).hom = stageInclusion f := by
  ext x : 1
  exact Subtype.ext (Prod.ext rfl rfl)

private abbrev stageToLoops {X : ReducedSimplicialBar.{u}} {L : LeftModule X}
    {e : BarStageComparisonSpec.TotalSpace L}
    (he : BarStageComparisonSpec.projection L e = basepoint (realizedRows X))
    (k : ℕ) [IsIso (Hmap (loopInclusion he) k)] :=
  Hmap (HomologicalBarFiberSpec.fiberComparison L) k ≫ inv (Hmap (loopInclusion he) k)

private theorem stageToLoops_of_homotopic {X : ReducedSimplicialBar.{u}} {L : LeftModule X}
    {e : BarStageComparisonSpec.TotalSpace L}
    (he : BarStageComparisonSpec.projection L e = basepoint (realizedRows X))
    (f : BarStageComparisonSpec.StageMap L) (g : firstRow X ⟶ PontryaginHomologySpec.completedSpace X)
    (h : (stageInclusion f).Homotopic ((reversedLoopsInFiber he).comp g.hom))
    (k : ℕ) [IsIso (Hmap (loopInclusion he) k)] (a : H (firstRow X) k) :
    stageToLoops he k (Hmap (zeroMap f) k a) = Hmap g k a := by
  have heq : Hmap (zeroMap f ≫ HomologicalBarFiberSpec.fiberComparison L) k =
      Hmap (g ≫ loopInclusion he) k :=
    homologyMap_eq_of_homotopic (by
      rw [stageInclusion_hom f]
      exact h) k
  change (integralHomology (k : ℤ)).map _ = (integralHomology (k : ℤ)).map _ at heq
  rw [Functor.map_comp, Functor.map_comp] at heq
  have eq := congrArg (fun m ↦ m ≫ inv (Hmap (loopInclusion he) k)) heq
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id] at eq
  exact CategoryTheory.congr_fun eq a

private def sumIso {A B : ℕ → Ab.{u}} (e : ∀ k, A k ≅ B k) :
    AddCommGrpCat.of (⨁ k : ℕ, A k) ≅ AddCommGrpCat.of (⨁ k : ℕ, B k) where
  hom := sumHom (fun k ↦ (e k).hom)
  inv := sumHom (fun k ↦ (e k).inv)
  hom_inv_id := by rw [← sumHom_comp]; simp only [Iso.hom_inv_id, sumHom_id]
  inv_hom_id := by rw [← sumHom_comp]; simp only [Iso.inv_hom_id, sumHom_id]

private def edgeTimesLoop (X : ReducedSimplicialBar.{u})
    (ℓ : PontryaginHomologySpec.completedSpace X) :
    firstRow X ⟶ PontryaginHomologySpec.completedSpace X :=
  @TopCat.ofHom _ _ (firstRow X).str (PontryaginHomologySpec.completedSpace X).str (edgeThenLoop X ℓ)

private theorem multiplyLoopClass (X : ReducedSimplicialBar.{u})
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace X))]
    (hs : PontryaginHomologySpec.IsLoopPontryagin X s)
    (ℓ : PontryaginHomologySpec.completedSpace X) (k : ℕ) (a : H (firstRow X) k) :
    DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k
        (Hmap (edgeTimesLoop X ℓ) k a) =
      DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k (Hmap (edgeUnit X) k a) *
        DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) 0
          (pointClass (PontryaginHomologySpec.completedSpace X) ℓ) := by
  rw [DirectSum.of_mul_of, hs.2, PontryaginHomology.crossPointRight]
  have e : edgeTimesLoop X ℓ =
      edgeUnit X ≫ PontryaginHomologySpec.sliceRight ℓ ≫ PontryaginHomologySpec.loopProduct X := rfl
  rw [e]
  change DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k
      ((integralHomology (k : ℤ)).map
        (edgeUnit X ≫ PontryaginHomologySpec.sliceRight ℓ ≫ PontryaginHomologySpec.loopProduct X) a) = _
  rw [Functor.map_comp, Functor.map_comp]
  rfl

set_option maxHeartbeats 1200000 in
private theorem countableLocalization (X : ReducedSimplicialBar.{u}) (hX : IsSegal X)
    [Countable (firstVertices X)]
    [r : DirectSum.GRing (H (firstRow X))]
    [s : DirectSum.GRing (H (PontryaginHomologySpec.completedSpace X))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (hs : PontryaginHomologySpec.IsLoopPontryagin X s)
    (central : ∀ (d : denominators X) (a : totalSource X), (d : totalSource X) * a = a * d) :
    IsCentralLocalization (denominators X) (completionHomologyRingMap X hr hs) := by
  obtain ⟨labels, visits⟩ := repeatingLabels X
  let S := regularTranslationSpans X labels
  obtain ⟨C, _, hSegal, hContraction, hHomology⟩ := CoherentBarModuleTelescope.telescope X S hX
    (fun _ ↦ KTheoryFoundations.Topology.regularCoherentLeftModule_segal X hX)
    (regularTranslationSpans_incomingWeakEquivalence X hX labels)
  let Z (k : ℕ) := (hHomology (k : ℤ)).choose
  let F (k : ℕ) (b : firstBase X) := ((hHomology (k : ℤ)).choose_spec b).choose
  have square (k : ℕ) (b : firstBase X) : FiberComparisonSquares (Z k) (F k b) :=
    ((hHomology (k : ℤ)).choose_spec b).choose_spec
  have hTranslations := telescopeTranslations hX hr labels visits central C Z F square
  let e := stageUnit (C.stage 0)
  let he := projection_stageUnit (C.stage 0)
  have hRegular (n : ℕ) : CoherentBarModuleTelescopeSpec.Contractible
      (CoherentBarModuleTelescopeSpec.realizedModule (S.stages n)) := by
    letI := regularBar_contractible X
    obtain ⟨p, hp⟩ := id_nullhomotopic (HomologicalBarFiberSpec.leftBarRealization (regular X))
    exact ⟨p, hp.symm⟩
  let contraction := contractionFrom (hContraction hRegular) e
  letI (k : ℕ) : IsIso (Hmap (loopInclusion he) k) :=
    loopInclusion_isIso he contraction k
  letI (k : ℕ) : IsIso (Hmap (HomologicalBarFiberSpec.fiberComparison C.module) k) :=
    HomologicalBarFiber.homologicalBarFiber X C.module hX hSegal hTranslations (k : ℤ)
  let d := sequenceDenoms labels
  let c := denominatorCocone hX hr labels C Z
  let hc := denominatorCoconeIsColimit hX hr labels C Z
  let comparison : c.pt ≅ AddCommGrpCat.of (totalHomology (PontryaginHomologySpec.completedSpace X)) :=
    sumIso (fun k ↦ intToAb.mapIso (asIso (stageToLoops he k)))
  let f := completionHomologyRingMap X hr hs
  apply centralLocalization_of_telescope f d c hc comparison ?_ central
    (completionHomologyRingMap_units X hr hs) ?_
  · intro a
    refine DirectSum.induction_on a (by simp only [map_zero]) (fun k a ↦ ?_)
      (fun x y hx hy ↦ by simpa only [map_add, hx, hy])
    have h := BarStageComparison.stageComparisonAtUnit (C.stage 0)
    have eq := stageToLoops_of_homotopic he (C.stage 0) (edgeUnit X) h k a
    change sumHom (fun k ↦ intToAb.map (stageToLoops he k))
        (totalHomologyMap (zeroMap (C.stage 0)) (DirectSum.of (H (firstRow X)) k a)) =
      f (DirectSum.of (H (firstRow X)) k a)
    exact (sumHom_totalHomologyMap_of (zeroMap (C.stage 0)) (fun k ↦ stageToLoops he k) k a).trans
      ((congrArg (DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k) eq).trans
        (completionHomologyRingMap_of X hr hs k a).symm)
  · intro n
    let α : Path (stageUnit (C.stage n)) e := (contraction.evalAt (stageUnit (C.stage n))).symm
    let ℓ := projectedLoop (C.stage n) he α
    let v := DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) 0
      (pointClass (PontryaginHomologySpec.completedSpace X) ℓ)
    have hn (a : totalSource X) : comparison.hom (c.ι.app n a) = f a * v := by
      refine DirectSum.induction_on a (by simp only [map_zero, zero_mul]) (fun k a ↦ ?_)
        (fun x y hx hy ↦ by simpa only [map_add, hx, hy, add_mul])
      have h := BarStageComparison.stageComparison (C.stage n) he α
      have eq := stageToLoops_of_homotopic he (C.stage n) (edgeTimesLoop X ℓ) h k a
      change sumHom (fun k ↦ intToAb.map (stageToLoops he k))
          (totalHomologyMap (zeroMap (C.stage n)) (DirectSum.of (H (firstRow X)) k a)) =
        f (DirectSum.of (H (firstRow X)) k a) * v
      calc
        _ = DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k
            (stageToLoops he k (Hmap (zeroMap (C.stage n)) k a)) :=
          sumHom_totalHomologyMap_of (zeroMap (C.stage n)) (fun k ↦ stageToLoops he k) k a
        _ = DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k
            (Hmap (edgeTimesLoop X ℓ) k a) :=
          congrArg (DirectSum.of (H (PontryaginHomologySpec.completedSpace X)) k) eq
        _ = f (DirectSum.of (H (firstRow X)) k a) * v :=
          (multiplyLoopClass X hs ℓ k a).trans
            (congrArg (fun t ↦ t * v) (completionHomologyRingMap_of X hr hs k a).symm)
    intro a
    erw [hn a, hn (1 : totalSource X), map_one, one_mul]

end CountableTelescope


section CountableSubbars

set_option backward.isDefEq.respectTransparency false

open CountableSegalDiagramsSpec (Subdiagram productChart)
open FilteredBarHomologySpec (ReducedBars)
open TopologyModelSpec (IsWeakEquivalence)

private def PointedSkeleton := InducedCategory FinitePointed circleLevel

private instance : SmallCategory PointedSkeleton :=
  inferInstanceAs (SmallCategory (InducedCategory FinitePointed circleLevel))

private abbrev level (n : ℕ) : PointedSkeleton := ⦋n⦌

private instance : Countable PointedSkeleton :=
  Function.Injective.countable (f := fun n : PointedSkeleton ↦ (show SimplexCategory from n).len) (by
    intro m n h
    change ((m : SimplexCategory).len = (n : SimplexCategory).len) at h
    exact SimplexCategory.ext h)

private instance (i j : PointedSkeleton) : Countable (i ⟶ j) := by
  letI : Finite (circleLevel i).obj := (circleLevel i).property
  letI : Finite (circleLevel j).obj := (circleLevel j).property
  apply Function.Injective.countable
    (f := fun f : i ⟶ j ↦ (f.hom.hom : (circleLevel i).obj ⟶ (circleLevel j).obj).toFun)
  intro f g h
  apply InducedCategory.hom_ext
  exact ObjectProperty.hom_ext _ (Pointed.Hom.ext h)

private def circleSkeleton : SimplexCategoryᵒᵖ ⥤ PointedSkeleton where
  obj n := n.unop
  map f := InducedCategory.homMk (circle.map f)
  map_id n := InducedCategory.hom_ext (circle.map_id n)
  map_comp f g := InducedCategory.hom_ext (circle.map_comp f g)

private def restrictedDiagram (M : CommutativeMonoidalSpace.{u}) :
    PointedSkeleton ⥤ SSet.{u} :=
  inducedFunctor circleLevel ⋙ M.diagram

private def chartEdge (n : ℕ) (i : Fin n) : level n ⟶ level 1 :=
  circleSkeleton.map (SimplexCategory.mkOfSucc i).op

private theorem isSegal_iff_charts (X : ReducedSimplicialBar.{u})
    (F : PointedSkeleton ⥤ SSet.{u}) (hF : X.rows = circleSkeleton ⋙ F) :
    IsSegal X ↔ ∀ n, IsWeakEquivalence (SSet.toTop.map (productChart F (chartEdge n))).hom := by
  obtain ⟨rows, reduced⟩ := X
  change rows = circleSkeleton ⋙ F at hF
  subst rows
  rfl

private def transposePair : circleLevel ⦋2⦌ ⟶ circleLevel ⦋2⦌ :=
  let e := (circleCutEquiv 2).optionCongr
  ObjectProperty.homMk
    ⟨fun a ↦ e (Option.map Fin.rev (e.symm a)), rfl⟩

private theorem transposePair_some (i : Fin 2) :
    transposePair.hom.toFun (some (circleCut i)) = some (circleCut i.rev) := by
  change (circleCutEquiv 2).optionCongr (Option.map Fin.rev
    ((circleCutEquiv 2).optionCongr.symm ((circleCutEquiv 2).optionCongr (some i)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem transposePair_edge (i : Fin 2) :
    transposePair ≫ circle.map (SimplexCategory.mkOfSucc i).op =
      circle.map (SimplexCategory.mkOfSucc i.rev).op := by
  rw [circle_map_mkOfSucc, circle_map_mkOfSucc]
  apply ObjectProperty.hom_ext
  apply Pointed.Hom.ext
  funext a
  cases a with
  | none =>
    have hn : transposePair.hom.toFun none = none := rfl
    simp only [ObjectProperty.FullSubcategory.comp_hom, Pointed.Hom.comp_toFun',
      Function.comp_apply, hn]
    unfold selectPoint
    simp
  | some a =>
    obtain ⟨j, rfl⟩ := circleCut_surjective 2 a
    simp only [ObjectProperty.FullSubcategory.comp_hom, Pointed.Hom.comp_toFun', Function.comp_apply,
      transposePair_some]
    unfold selectPoint
    simp only [ObjectProperty.homMk_hom]

    have h : (some (circleCut j.rev) = some (circleCut i)) ↔
        (some (circleCut j) = some (circleCut i.rev)) := by
      simp only [Option.some.injEq, (circleCut_injective 2).eq_iff]
      constructor
      · intro h
        simpa only [Fin.rev_rev] using congrArg Fin.rev h
      · intro h
        simpa only [Fin.rev_rev] using congrArg Fin.rev h
    by_cases hj : (some (circleCut j) = some (circleCut i.rev))
    · rw [if_pos (h.mpr hj), if_pos hj]
    · rw [if_neg (mt h.mp hj), if_neg hj]

private theorem fold_on_cut (i : Fin 2) :
    circleRestriction (SimplexCategory.δ (1 : Fin 3)) (some (circleCut i)) =
      some circleGenerator := by
  have h : SimplexCategory.δ (1 : Fin 3) ≫ (circleCut i).val = 𝟙 ⦋1⦌ := by
    apply SimplexCategory.Hom.ext
    apply OrderHom.ext
    funext j
    fin_cases j
    · have he : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 0 = 0 := by decide
      change (circleCut i).val.toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom 0) = (0 : Fin 2)
      rw [he]
      simp [circleCut_apply]
    · have he : (SimplexCategory.δ (1 : Fin 3)).toOrderHom 1 = 2 := by decide
      change (circleCut i).val.toOrderHom ((SimplexCategory.δ (1 : Fin 3)).toOrderHom 1) = (1 : Fin 2)
      rw [he]
      have hi : ¬ (2 : Fin 3) ≤ i.castSucc := by
        change ¬ 2 ≤ i.val
        omega
      rw [circleCut_apply, if_neg hi]
  simp only [circleRestriction, h]
  rfl

private theorem transposePair_fold :
    transposePair ≫ circle.map (SimplexCategory.δ (1 : Fin 3)).op =
      circle.map (SimplexCategory.δ (1 : Fin 3)).op := by
  apply ObjectProperty.hom_ext
  apply Pointed.Hom.ext
  funext a
  cases a with
  | none => rfl
  | some a =>
    obtain ⟨j, rfl⟩ := circleCut_surjective 2 a
    change circleRestriction (SimplexCategory.δ (1 : Fin 3))
        (transposePair.hom.toFun (some (circleCut j))) =
      circleRestriction (SimplexCategory.δ (1 : Fin 3)) (some (circleCut j))
    rw [transposePair_some, fold_on_cut, fold_on_cut]

private abbrev BinarySymmetry (X : ReducedSimplicialBar.{u}) :=
  ∃ t : PontryaginHomologySpec.row X 2 ⟶ PontryaginHomologySpec.row X 2,
    t ≫ PontryaginHomologySpec.productInput X = PontryaginHomologySpec.productInput X ≫
      P202.ShuffleBoundary.swapMap (firstRow X) (firstRow X) ∧
    t ≫ PontryaginHomologySpec.productOutput X = PontryaginHomologySpec.productOutput X

private theorem binarySymmetry (X : ReducedSimplicialBar.{u}) (F : PointedSkeleton ⥤ SSet.{u})
    (hF : X.rows = circleSkeleton ⋙ F) : BinarySymmetry X := by
  obtain ⟨rows, reduced⟩ := X
  change rows = circleSkeleton ⋙ F at hF
  subst rows
  let G := F ⋙ SSet.toTop ⋙ kifyFunctor
  let flip : level 2 ⟶ level 2 := InducedCategory.homMk transposePair
  refine ⟨G.map flip, ?_, ?_⟩
  · have hs (i : Fin 2) : G.map flip ≫ G.map (chartEdge 2 i) = G.map (chartEdge 2 i.rev) := by
      rw [← Functor.map_comp]
      exact congrArg G.map (InducedCategory.hom_ext (transposePair_edge i))
    apply ConcreteCategory.hom_ext
    intro x
    exact Prod.ext (CategoryTheory.congr_fun (hs 0) x) (CategoryTheory.congr_fun (hs 1) x)
  · change G.map flip ≫ G.map (circleSkeleton.map (SimplexCategory.δ (1 : Fin 3)).op) =
      G.map (circleSkeleton.map (SimplexCategory.δ (1 : Fin 3)).op)
    rw [← Functor.map_comp]
    exact congrArg G.map (InducedCategory.hom_ext transposePair_fold)

private def zeroVertex (M : CommutativeMonoidalSpace.{u}) :
    ((restrictedDiagram M).obj (level 0)) _⦋0⦌ := (M.reduced _).default

private def subbar (M : CommutativeMonoidalSpace.{u}) (A : Subdiagram (restrictedDiagram M))
    (h : zeroVertex M ∈ (A.obj (level 0)).obj _) : ReducedSimplicialBar.{u} where
  rows := circleSkeleton ⋙ A.toFunctor
  zeroUnique k := by
    let e : op ⦋0⦌ ⟶ k := (SimplexCategory.const k.unop ⦋0⦌ 0).op
    let w := ((restrictedDiagram M).obj (level 0)).map e (zeroVertex M)
    have hw : w ∈ (A.obj (level 0)).obj k := (A.obj (level 0)).map e h
    exact ⟨⟨⟨w, hw⟩⟩, fun x ↦ Subtype.ext ((M.reduced k).uniq x.val |>.trans
      ((M.reduced k).uniq w).symm)⟩

private def subbarDiagram (M : CommutativeMonoidalSpace.{u})
    (P : Set (Subdiagram (restrictedDiagram M)))
    (h : ∀ A : P, zeroVertex M ∈ (A.val.obj (level 0)).obj _) :
    P ⥤ ReducedBars.{u} where
  obj A := subbar M A.val (h A)
  map f := InducedCategory.homMk (Functor.whiskerLeft circleSkeleton (Subdiagram.transition (leOfHom f)))
  map_id _ := rfl
  map_comp _ _ := rfl

private def subbarCocone (M : CommutativeMonoidalSpace.{u})
    (P : Set (Subdiagram (restrictedDiagram M)))
    (h : ∀ A : P, zeroVertex M ∈ (A.val.obj (level 0)).obj _) :
    Cocone (subbarDiagram M P h) where
  pt := bar M
  ι.app A := InducedCategory.homMk (Functor.whiskerLeft circleSkeleton A.val.inclusion)
  ι.naturality _ _ _ := rfl

private def subbarCoconeIsColimit (M : CommutativeMonoidalSpace.{u})
    (P : Set (Subdiagram (restrictedDiagram M)))
    (h : ∀ A : P, zeroVertex M ∈ (A.val.obj (level 0)).obj _)
    (hc : IsColimit (Subdiagram.cocone P)) :
    IsColimit (FilteredBarHomologySpec.rows.mapCocone (subbarCocone M P h)) :=
  isColimitOfPreserves ((Functor.whiskeringLeft _ _ _).obj circleSkeleton) hc

end CountableSubbars


section BarNaturality

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum
open FilteredBarHomologySpec (ReducedBars)
open P202Specs.AlexanderWhitney (productMap)
open TopologyModelSpec (integralHomology loopBasepoint)

private abbrev loopsSpace (X : ReducedSimplicialBar.{u}) :=
  PontryaginHomologySpec.completedSpace X

private abbrev firstRowMap {X Y : ReducedBars.{u}} (f : X ⟶ Y) : firstRow X ⟶ firstRow Y :=
  FilteredBarHomologySpec.firstRow.map f

private abbrev loopsMap {X Y : ReducedBars.{u}} (f : X ⟶ Y) : loopsSpace X ⟶ loopsSpace Y :=
  FilteredBarHomologySpec.completion.map f

private theorem homology_comp_apply {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (n : ℕ) (a : H A n) : Hmap (f ≫ g) n a = Hmap g n (Hmap f n a) :=
  CategoryTheory.congr_fun ((integralHomology (n : ℤ)).map_comp f g) a

private theorem productInput_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    (realizedRowsMap f.hom).app (op ⦋2⦌) ≫ PontryaginHomologySpec.productInput Y =
      PontryaginHomologySpec.productInput X ≫ productMap (firstRowMap f) (firstRowMap f) := by
  apply ConcreteCategory.hom_ext
  intro x
  have he (i : Fin 2) := CategoryTheory.congr_fun
    ((realizedRowsMap f.hom).naturality (SimplexCategory.mkOfSucc i).op).symm x
  exact Prod.ext (he 0) (he 1)

private theorem productOutput_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    (realizedRowsMap f.hom).app (op ⦋2⦌) ≫ PontryaginHomologySpec.productOutput Y =
      PontryaginHomologySpec.productOutput X ≫ firstRowMap f :=
  ((realizedRowsMap f.hom).naturality (SimplexCategory.δ (1 : Fin 3)).op).symm

private theorem monoidalUnit_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    firstRowMap f (monoidalUnit (realizedRows X)) = monoidalUnit (realizedRows Y) := by
  let t := realizedRowsMap f.hom
  have h := CategoryTheory.congr_fun (t.naturality (SimplexCategory.σ (0 : Fin 1)).op)
    (realizedRows X).zero
  exact h.trans (congrArg ((realizedRows Y).space.map (SimplexCategory.σ (0 : Fin 1)).op)
    ((realizedRows Y).eq_zero (t.app _ (realizedRows X).zero)))

private theorem loopProduct_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    PontryaginHomologySpec.loopProduct X ≫ loopsMap f =
      productMap (loopsMap f) (loopsMap f) ≫ PontryaginHomologySpec.loopProduct Y := by
  apply ConcreteCategory.hom_ext
  intro p
  change (show TopologyModelSpec.Loops (basepoint (realizedRows Y)) from _) = _
  ext t
  change realizeMap (realizedRowsMap f.hom) ((p.1.trans p.2) t) =
    (((loopsMap f) p.1).trans ((loopsMap f) p.2)) t
  rw [Path.trans_apply, Path.trans_apply]
  split <;> rfl

private theorem edgeUnit_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    edgeUnit X ≫ loopsMap f = firstRowMap f ≫ edgeUnit Y := by
  letI : CompactlyGeneratedSpace (firstRow X) := kification_cg _
  letI : CompactlyGeneratedSpace (firstRow Y) := kification_cg _
  apply ConcreteCategory.hom_ext
  intro x
  exact KTheoryFoundations.Topology.groupCompletionUnit_natural (realizedRowsMap f.hom) x

private def homologyRingMap {A B : TopCat.{u}} [DirectSum.GRing (H A)] [DirectSum.GRing (H B)]
    (f : A ⟶ B)
    (hunit : Hmap f 0 (GradedMonoid.GOne.one (A := H A)) = GradedMonoid.GOne.one (A := H B))
    (hmul : ∀ p q (a : H A p) (b : H A q),
      Hmap f (p + q) (GradedMonoid.GMul.mul (A := H A) a b) =
        GradedMonoid.GMul.mul (A := H B) (Hmap f p a) (Hmap f q b)) :
    totalHomology A →+* totalHomology B :=
  DirectSum.toSemiring
    (fun n ↦ (DirectSum.of (H B) n).comp (Hmap f n).hom.toAddMonoidHom)
    (by
      change DirectSum.of (H B) 0 (Hmap f 0 _) = _
      rw [hunit]
      rfl)
    (by
      intro p q a b
      change DirectSum.of (H B) (p + q) (Hmap f (p + q) _) =
        DirectSum.of (H B) p (Hmap f p a) * DirectSum.of (H B) q (Hmap f q b)
      rw [DirectSum.of_mul_of, hmul])

private theorem homologyRingMap_agrees {A B : TopCat.{u}}
    [DirectSum.GRing (H A)] [DirectSum.GRing (H B)]
    (f : A ⟶ B) (hunit hmul) (a : totalHomology A) :
    homologyRingMap f hunit hmul a = totalHomologyMap f a := by
  refine DirectSum.induction_on a (by simp only [map_zero]) (fun n a ↦ ?_)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  rw [totalHomologyMap_of]
  simp [homologyRingMap, DirectSum.toAddMonoid_of]

private def sourceMap {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [r : DirectSum.GRing (H (firstRow X))] [s : DirectSum.GRing (H (firstRow Y))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin X r) (hs : PontryaginHomologySpec.IsSourcePontryagin Y s) :
    totalSource X →+* totalSource Y :=
  homologyRingMap (firstRowMap f) (by
    rw [hr.1, hs.1, pointClass_naturality]
    exact congrArg (pointClass (firstRow Y)) (monoidalUnit_natural f)) (by
    intro p q a b
    obtain ⟨c, hc, hm⟩ := hr.2 p q a b
    let d := (realizedRowsMap f.hom).app (op ⦋2⦌)
    have he : Hmap (PontryaginHomologySpec.productInput Y) (p + q) (Hmap d (p + q) c) =
        cross p q (Hmap (firstRowMap f) p a) (Hmap (firstRowMap f) q b) := by
      rw [← homology_comp_apply, productInput_natural f, homology_comp_apply, hc]
      exact PontryaginHomology.cross_naturality _ _ p q a b
    obtain ⟨_, _, h⟩ := hs.2 p q (Hmap (firstRowMap f) p a) (Hmap (firstRowMap f) q b)
    rw [hm c hc]
    exact ((homology_comp_apply (PontryaginHomologySpec.productOutput X) (firstRowMap f)
      (p + q) c).symm.trans (congrArg (fun g ↦ Hmap g (p + q) c) (productOutput_natural f).symm)).trans
      ((homology_comp_apply d (PontryaginHomologySpec.productOutput Y) (p + q) c).trans
        (h _ he).symm))

private theorem loopUnit_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y) :
    loopsMap f (loopBasepoint (basepoint (realizedRows X))) =
      loopBasepoint (basepoint (realizedRows Y)) :=
  (completionMap (X := realizedRows X) (Y := realizedRows Y) (realizedRowsMap f.hom)).point

set_option maxHeartbeats 500000 in
private def targetMap {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [r : DirectSum.GRing (H (loopsSpace X))] [s : DirectSum.GRing (H (loopsSpace Y))]
    (hr : PontryaginHomologySpec.IsLoopPontryagin X r) (hs : PontryaginHomologySpec.IsLoopPontryagin Y s) :
    totalHomology (loopsSpace X) →+* totalHomology (loopsSpace Y) :=
  homologyRingMap (loopsMap f) (by
    rw [hr.1, hs.1, pointClass_naturality]
    exact congrArg (pointClass (loopsSpace Y)) (loopUnit_natural f)) (by
    intro p q a b
    rw [hr.2]
    let x := cross p q a b
    let μX := PontryaginHomologySpec.loopProduct X
    let μY := PontryaginHomologySpec.loopProduct Y
    let prod := productMap (loopsMap f) (loopsMap f)
    calc
      _ = Hmap (μX ≫ loopsMap f) (p + q) x := (homology_comp_apply μX (loopsMap f) (p + q) x).symm
      _ = Hmap (prod ≫ μY) (p + q) x :=
        congrArg (fun g ↦ Hmap g (p + q) x) (loopProduct_natural f)
      _ = Hmap μY (p + q) (Hmap prod (p + q) x) := homology_comp_apply prod μY (p + q) x
      _ = Hmap μY (p + q) (cross p q (Hmap (loopsMap f) p a) (Hmap (loopsMap f) q b)) :=
        congrArg (Hmap μY (p + q)) (PontryaginHomology.cross_naturality (loopsMap f) (loopsMap f) p q a b)
      _ = _ := (hs.2 p q (Hmap (loopsMap f) p a) (Hmap (loopsMap f) q b)).symm)

private theorem sourceMap_agrees {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [r : DirectSum.GRing (H (firstRow X))] [s : DirectSum.GRing (H (firstRow Y))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (hs : PontryaginHomologySpec.IsSourcePontryagin Y s) (a : totalSource X) :
    sourceMap f hr hs a = totalHomologyMap (firstRowMap f) a :=
  homologyRingMap_agrees (firstRowMap f) _ _ a

private theorem targetMap_agrees {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [r : DirectSum.GRing (H (loopsSpace X))] [s : DirectSum.GRing (H (loopsSpace Y))]
    (hr : PontryaginHomologySpec.IsLoopPontryagin X r)
    (hs : PontryaginHomologySpec.IsLoopPontryagin Y s) (a : totalHomology (loopsSpace X)) :
    targetMap f hr hs a = totalHomologyMap (loopsMap f) a :=
  homologyRingMap_agrees (loopsMap f) _ _ a

private theorem completionMap_natural {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [rx : DirectSum.GRing (H (firstRow X))] [sx : DirectSum.GRing (H (loopsSpace X))]
    [ry : DirectSum.GRing (H (firstRow Y))] [sy : DirectSum.GRing (H (loopsSpace Y))]
    (hrx : PontryaginHomologySpec.IsSourcePontryagin X rx)
    (hsx : PontryaginHomologySpec.IsLoopPontryagin X sx)
    (hry : PontryaginHomologySpec.IsSourcePontryagin Y ry)
    (hsy : PontryaginHomologySpec.IsLoopPontryagin Y sy)
    (a : totalSource X) :
    targetMap f hsx hsy (completionHomologyRingMap X hrx hsx a) =
      completionHomologyRingMap Y hry hsy (sourceMap f hrx hry a) := by
  refine DirectSum.induction_on a (by simp only [map_zero]) (fun n a ↦ ?_)
    (fun a b ha hb ↦ by simp only [map_add, ha, hb])
  rw [completionHomologyRingMap_of]
  unfold sourceMap targetMap
  rw [homologyRingMap_agrees, homologyRingMap_agrees, totalHomologyMap_of, totalHomologyMap_of,
    completionHomologyRingMap_of, ← homology_comp_apply, edgeUnit_natural f, homology_comp_apply]

private def mapDenominator {X Y : ReducedBars.{u}} (f : X ⟶ Y)
    [r : DirectSum.GRing (H (firstRow X))] [s : DirectSum.GRing (H (firstRow Y))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin X r)
    (hs : PontryaginHomologySpec.IsSourcePontryagin Y s)
    (d : denominators X) : denominators Y := by
  refine ⟨sourceMap f hr hs d, ?_⟩
  rcases d with ⟨x, hx⟩
  change sourceMap f hr hs x ∈ denominators Y
  induction hx using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨m, rfl⟩ := hx
    apply Submonoid.subset_closure
    refine ⟨firstRowMap f m, ?_⟩
    unfold sourceMap
    rw [homologyRingMap_agrees, totalHomologyMap_of, pointClass_naturality]
  | one => rw [map_one]; exact Submonoid.one_mem _
  | mul x y hx hy ihx ihy => rw [map_mul]; exact Submonoid.mul_mem _ ihx ihy

end BarNaturality


section FilteredLocalization

set_option backward.isDefEq.respectTransparency false

open scoped DirectSum
open FilteredBarHomologySpec (ReducedBars)
open TopologyModelSpec (integralHomology)

private abbrev homologyCocone {J : Type u} [SmallCategory J] {D : J ⥤ ReducedBars.{u}}
    (F : ReducedBars.{u} ⥤ TopCat.{u}) (c : Cocone D) :=
  sumCocone (fun k : ℕ ↦ intToAb.mapCocone ((F ⋙ integralHomology (k : ℤ)).mapCocone c))

set_option maxHeartbeats 1200000 in
private theorem filteredLocalization {J : Type u} [SmallCategory J] [IsFiltered J]
    {D : J ⥤ ReducedBars.{u}} (c : Cocone D)
    (hc : IsColimit (FilteredBarHomologySpec.rows.mapCocone c))
    (hmono : ∀ j n, Mono (((c.ι.app j).hom).app n))
    (hCountable : ∀ j, Countable (firstVertices (D.obj j)))
    (hSegal : ∀ j, IsSegal (D.obj j)) (hSymmetry : ∀ j, BinarySymmetry (D.obj j))
    [r : DirectSum.GRing (H (firstRow c.pt))]
    [s : DirectSum.GRing (H (loopsSpace c.pt))]
    (hr : PontryaginHomologySpec.IsSourcePontryagin c.pt r)
    (hs : PontryaginHomologySpec.IsLoopPontryagin c.pt s)
    (hcentral : ∀ (d : denominators c.pt) (a : totalSource c.pt),
      (d : totalSource c.pt) * a = a * d) :
    IsCentralLocalization (denominators c.pt) (completionHomologyRingMap c.pt hr hs) := by
  let first := FilteredBarHomologySpec.firstRow
  let loops := FilteredBarHomologySpec.completion
  let h k := FilteredBarHomology.filteredBarHomology c hc hmono k
  let cR := homologyCocone first c
  let cS := homologyCocone loops c
  have colimR : IsColimit cR :=
    sumCoconeIsColimit _ (fun k ↦ isColimitOfPreserves intToAb ((h k).1.some))
  have colimS : IsColimit cS :=
    sumCoconeIsColimit _ (fun k ↦ isColimitOfPreserves intToAb ((h k).2.some))
  let G := forget AddCommGrpCat.{u}
  have hR := isColimitOfPreserves G colimR
  have hS := isColimitOfPreserves G colimS
  letI (j : J) : DirectSum.GRing (H (firstRow (D.obj j))) :=
    (PontryaginHomology.sourcePontryagin (D.obj j) (hSegal j)).choose
  letI (j : J) : DirectSum.GRing (H (loopsSpace (D.obj j))) :=
    (PontryaginHomology.loopPontryagin (D.obj j)).choose
  have hrj (j : J) : PontryaginHomologySpec.IsSourcePontryagin (D.obj j) inferInstance :=
    (PontryaginHomology.sourcePontryagin (D.obj j) (hSegal j)).choose_spec
  have hsj (j : J) : PontryaginHomologySpec.IsLoopPontryagin (D.obj j) inferInstance :=
    (PontryaginHomology.loopPontryagin (D.obj j)).choose_spec
  let f := completionHomologyRingMap c.pt hr hs
  let fj (j : J) := completionHomologyRingMap (D.obj j) (hrj j) (hsj j)
  have hl (j : J) : IsCentralLocalization (denominators (D.obj j)) (fj j) := by
    letI := hCountable j
    exact countableLocalization (D.obj j) (hSegal j) (hrj j) (hsj j)
      (denominators_central (D.obj j)
        (PontryaginHomology.componentClassCentral (D.obj j) _ (hrj j) (hSegal j) (hSymmetry j)))
  let leg (j : J) : D.obj j ⟶ c.pt := c.ι.app j
  let incR (j : J) := sourceMap (leg j) (hrj j) hr
  let incS (j : J) := targetMap (leg j) (hsj j) hs
  have hcR (j : J) (a : totalSource (D.obj j)) : cR.ι.app j a = incR j a :=
    (sourceMap_agrees (leg j) (hrj j) hr a).symm
  have hcS (j : J) (a : totalHomology (loopsSpace (D.obj j))) : cS.ι.app j a = incS j a :=
    (targetMap_agrees (leg j) (hsj j) hs a).symm
  have hnat (j : J) (a : totalSource (D.obj j)) : incS j (fj j a) = f (incR j a) :=
    completionMap_natural (leg j) (hrj j) (hsj j) hr hs a
  refine ⟨hcentral, completionHomologyRingMap_units c.pt hr hs, ?_, ?_⟩
  · intro b
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hS b
    change totalHomology (loopsSpace (D.obj j)) at x
    change cS.ι.app j x = b at hx
    rw [hcS] at hx
    obtain ⟨a, d, hd⟩ := (hl j).fractions x
    refine ⟨incR j a, mapDenominator (leg j) (hrj j) hr d, ?_⟩
    change b * f (incR j d) = f (incR j a)
    rw [← hx, ← hnat, ← map_mul, hd, hnat]
  · intro a b hab
    obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit hR (a - b)
    change totalSource (D.obj j) at x
    change cR.ι.app j x = a - b at hx
    rw [hcR] at hx
    have hz : incS j (fj j x) = 0 := by
      rw [hnat, hx, map_sub, hab, sub_self]
    have hz₀ : (G.mapCocone cS).ι.app j (fj j x) = (G.mapCocone cS).ι.app j 0 := by
      change cS.ι.app j (fj j x) = cS.ι.app j 0
      rw [hcS, hz, map_zero]
    obtain ⟨i, g, hg⟩ := (Types.FilteredColimit.isColimit_eq_iff' hS (fj j x) 0).mp hz₀
    let rMap := sourceMap (D.map g) (hrj j) (hrj i)
    let sMap := targetMap (D.map g) (hsj j) (hsj i)
    have hg' : sMap (fj j x) = 0 := by
      change totalHomologyMap (loopsMap (D.map g)) (fj j x) =
        totalHomologyMap (loopsMap (D.map g)) 0 at hg
      rw [map_zero] at hg
      exact (targetMap_agrees (D.map g) (hsj j) (hsj i) (fj j x)).trans hg
    have hzero : fj i (rMap x) = fj i 0 := by
      rw [map_zero, ← completionMap_natural (D.map g) (hrj j) (hsj j) (hrj i) (hsj i) x]
      exact hg'
    obtain ⟨d, hd⟩ := (hl i).eq_clearing hzero
    have hd' : (d : totalSource (D.obj i)) * rMap x = 0 := by
      simpa only [mul_zero] using hd
    have hx' : incR i (rMap x) = a - b := by
      have hw := CategoryTheory.congr_fun (cR.w g) x
      change cR.ι.app i (totalHomologyMap (firstRowMap (D.map g)) x) = cR.ι.app j x at hw
      rw [hcR, hcR] at hw
      exact (congrArg (incR i) (sourceMap_agrees (D.map g) (hrj j) (hrj i) x)).trans
        (hw.trans hx)
    refine ⟨mapDenominator (leg i) (hrj i) hr d, sub_eq_zero.mp ?_⟩
    change incR i d * a - incR i d * b = 0
    rw [← mul_sub, ← hx', ← map_mul, hd', map_zero]

set_option maxHeartbeats 1200000 in
/-- The edge map to the loop space of the reduced bar localizes integral
Pontryagin homology at the classes of the path components. -/
theorem groupCompletionHomology : GroupCompletionHomologySpec.groupCompletionHomology.{u} := by
  intro M
  let X := bar M
  have hX : IsSegal X := bar_isSegal M
  obtain ⟨r, hr⟩ := PontryaginHomology.sourcePontryagin X hX
  obtain ⟨s, hs⟩ := PontryaginHomology.loopPontryagin X
  letI := r
  letI := s
  refine ⟨r, s, hr, hs, completionHomologyRingMap X hr hs,
    completionHomologyRingMap_of X hr hs, ?_⟩
  have central : ∀ (d : denominators X) (a : totalSource X), (d : totalSource X) * a = a * d :=
    denominators_central X (PontryaginHomology.componentClassCentral X r hr hX
      (binarySymmetry X (restrictedDiagram M) rfl))
  have hChart := (isSegal_iff_charts X (restrictedDiagram M) rfl).mp hX
  obtain ⟨P, hP, ⟨colim⟩, h⟩ := CountableSegalDiagrams.countableSegalDiagrams
    (restrictedDiagram M) level (level 1) chartEdge (zeroVertex M) hChart
  let keep (A : P) := (h A).2.2
  let c := subbarCocone M P keep
  have hc := subbarCoconeIsColimit M P keep colim
  have hmono (A : P) (n : SimplexCategoryᵒᵖ) : Mono ((c.ι.app A).hom.app n) := by
    change Mono ((A.val.obj (circleSkeleton.obj n)).ι)
    infer_instance
  letI : DirectSum.GRing (H (firstRow c.pt)) := r
  letI : DirectSum.GRing (H (loopsSpace c.pt)) := s
  exact filteredLocalization c hc hmono
    (fun A ↦ (h A).1 (level 1) (op ⦋0⦌))
    (fun A ↦ (isSegal_iff_charts _ A.val.toFunctor rfl).2 (h A).2.1)
    (fun A ↦ binarySymmetry _ A.val.toFunctor rfl) hr hs central

end FilteredLocalization

end KTheoryFoundations.GroupCompletionHomology
