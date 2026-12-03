import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.BarStageComparison
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import Batteries.Tactic.OpenPrivate

/-! The characteristic edge of a regular module and its homotopy in the actual path fiber. -/

noncomputable section

open CategoryTheory Opposite Convexity
open scoped Simplicial Topology unitInterval

universe u

namespace KTheoryFoundations.BarStageComparison

open ReducedBarSpec TopologyModelSpec BarStageComparisonSpec
open DerivedBarSegalComparisonSpec (kRealization)
open private compactlyGenerated_prod_of_compact
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization

set_option backward.isDefEq.respectTransparency false

private abbrev regular (X : ReducedSimplicialBar.{u}) := regularCoherentLeftModule X

private abbrev face₀ := SimplexCategory.δ (1 : Fin 2)
private abbrev face₁ := SimplexCategory.δ (0 : Fin 2)
private abbrev repeatLast := SimplexCategory.σ (1 : Fin 2)
private abbrev unitDegeneracy := SimplexCategory.σ (0 : Fin 1)

private theorem initial_face : appendLastMap face₀ ≫ repeatLast = 𝟙 ⦋1⦌ := by
  ext i : 3
  fin_cases i <;> rfl

private theorem final_face : appendLastMap face₁ ≫ repeatLast = unitDegeneracy ≫ face₁ := by
  ext i : 3
  fin_cases i <;> rfl

private theorem augmentation_face : includeBeforeLast ⦋1⦌ ≫ repeatLast = 𝟙 ⦋1⦌ := by
  ext i : 3
  fin_cases i <;> rfl

private def edgeCoordinate (t : I) : simplex.{u}.obj ⦋1⦌ :=
  ULift.up (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up t))

private theorem continuous_edgeCoordinate : Continuous (edgeCoordinate.{u}) :=
  continuous_uliftUp.comp (TopCat.stdSimplexHomeomorphI.symm.continuous.comp continuous_uliftUp)

private def regularLabel (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    (regular X).realizedRows.obj (op ⦋1⦌) :=
  kRealization.map (X.rows.map repeatLast.op) x

private theorem regular_source (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    (regular X).realizedRows.map face₀.op (regularLabel X x) = x := by
  change kRealization.map (X.rows.map (appendLastMap face₀).op)
    (kRealization.map (X.rows.map repeatLast.op) x) = x
  rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, initial_face,
    op_id]
  change (X.rows ⋙ kRealization).map (𝟙 (op ⦋1⦌)) x = x
  exact CategoryTheory.congr_fun (CategoryTheory.Functor.map_id (X.rows ⋙ kRealization) (op ⦋1⦌)) x

private theorem regular_target (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    (regular X).realizedRows.map face₁.op (regularLabel X x) =
      monoidalUnit (realizedRows X) := by
  change kRealization.map (X.rows.map (appendLastMap face₁).op)
    (kRealization.map (X.rows.map repeatLast.op) x) = _
  rw [← TopCat.comp_app, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, ← op_comp, final_face,
    op_comp, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, TopCat.comp_app]
  exact congrArg (kRealization.map (X.rows.map unitDegeneracy.op))
    ((realizedRows X).eq_zero _)

private theorem regular_augmentation (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    (regular X).realizedAugmentation.app (op ⦋1⦌) (regularLabel X x) = x := by
  change kRealization.map (X.rows.map (includeBeforeLast ⦋1⦌).op)
    (kRealization.map (X.rows.map repeatLast.op) x) = x
  have h := congrArg (fun a : ⦋1⦌ ⟶ ⦋1⦌ ↦ (X.rows ⋙ kRealization).map a.op)
    augmentation_face
  erw [CategoryTheory.Functor.map_comp, op_id] at h
  exact CategoryTheory.congr_fun (h.trans (CategoryTheory.Functor.map_id (X.rows ⋙ kRealization) _)) x

private def regularEdge (X : ReducedSimplicialBar.{u}) (p : FirstRow X × I) :
    TotalSpace (regular X) :=
  characteristic (regular X).realizedRows ⦋1⦌ (regularLabel X p.1, edgeCoordinate p.2)

private theorem regularEdge_continuous (X : ReducedSimplicialBar.{u}) :
    Continuous (regularEdge X) := by
  let A := FirstRow X
  let D := TopCat.of (A × I)
  letI : CompactlyGeneratedSpace A := kification_cg _
  letI : CompactlyGeneratedSpace (A × ULift.{u} I) := compactlyGenerated_prod_of_compact
  let e : (A × ULift.{u} I) ≃ₜ D := (Homeomorph.refl A).prodCongr Homeomorph.ulift
  letI : CompactlyGeneratedSpace D :=
    uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced
  have hc : Continuous[D.str, (kProd ((regular X).realizedRows.obj (op ⦋1⦌))
      (simplex.obj ⦋1⦌)).str] (fun p : D ↦ (regularLabel X p.1, edgeCoordinate p.2)) :=
    (Topology.compactlyGeneratedProductContinuity D _ _ _).mpr
      ⟨(kRealization.map (X.rows.map repeatLast.op)).hom.continuous.comp continuous_fst,
        continuous_edgeCoordinate.comp continuous_snd⟩
  exact (characteristic (regular X).realizedRows ⦋1⦌).hom.continuous.comp hc

private theorem regularEdge_zero (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    regularEdge X (x, 0) = zeroChart (regular X) x := by
  have h := characteristic_relation (regular X).realizedRows face₀ (regularLabel X x)
    (ULift.up (StdSimplex.single 0))
  have ht : simplex.map face₀ (ULift.up (StdSimplex.single 0)) = edgeCoordinate.{u} 0 := by
    unfold edgeCoordinate
    erw [TopCat.stdSimplexHomeomorphI_symm_zero.{u}]
    change ULift.up (StdSimplex.map face₀ (StdSimplex.single 0)) = _
    rw [StdSimplex.map_single]
    rfl
  rw [regular_source, ht] at h
  exact h.symm

private theorem regularEdge_one (X : ReducedSimplicialBar.{u}) (x : FirstRow X) :
    regularEdge X (x, 1) = zeroChart (regular X) (monoidalUnit (realizedRows X)) := by
  have h := characteristic_relation (regular X).realizedRows face₁ (regularLabel X x)
    (ULift.up (StdSimplex.single 0))
  have ht : simplex.map face₁ (ULift.up (StdSimplex.single 0)) = edgeCoordinate.{u} 1 := by
    unfold edgeCoordinate
    erw [TopCat.stdSimplexHomeomorphI_symm_one.{u}]
    change ULift.up (StdSimplex.map face₁ (StdSimplex.single 0)) = _
    rw [StdSimplex.map_single]
    rfl
  rw [regular_target, ht] at h
  exact h.symm

section Stage

variable {X : ReducedSimplicialBar.{u}} {L : BarModuleDiagram X .left}

private def stagePath (f : StageMap L) (x : FirstRow X) :
    Path (zeroChart L (stageRowMap f x)) (stageUnit f) where
  toFun t := realizeMap f.realizedMap (regularEdge X (x, t))
  continuous_toFun := (realizeMap f.realizedMap).hom.continuous.comp
    ((regularEdge_continuous X).comp (continuous_const.prodMk continuous_id))
  source' := by
    rw [regularEdge_zero]
    exact realizeMap_characteristic f.realizedMap ⦋0⦌ x _
  target' := by
    rw [regularEdge_one]
    exact realizeMap_characteristic f.realizedMap ⦋0⦌ (monoidalUnit (realizedRows X)) _

private theorem stagePath_continuous (f : StageMap L) :
    Continuous (fun p : FirstRow X × I ↦ stagePath f p.1 p.2) :=
  (realizeMap f.realizedMap).hom.continuous.comp (regularEdge_continuous X)

private theorem stagePath_projection (f : StageMap L) (x : FirstRow X) (t : I) :
    projection L (stagePath f x t) = edge (realizedRows X) x t := by
  change realizeMap L.realizedAugmentation
    (realizeMap f.realizedMap (characteristic (regular X).realizedRows ⦋1⦌
      (regularLabel X x, edgeCoordinate t))) = _
  rw [realizeMap_characteristic, realizeMap_characteristic]
  have h := f.realizedMap_app_over (op ⦋1⦌)
  change f.realizedMap.app (op ⦋1⦌) ≫ L.realizedAugmentation.app (op ⦋1⦌) =
    (regular X).realizedAugmentation.app (op ⦋1⦌) ≫
      kRealization.map (𝟙 (X.rows.obj (op ⦋1⦌))) at h
  have h' := h.trans ((congrArg
    (fun k : FirstRow X ⟶ FirstRow X ↦ (regular X).realizedAugmentation.app (op ⦋1⦌) ≫ k)
    (CategoryTheory.Functor.map_id kRealization (X.rows.obj (op ⦋1⦌)))).trans (Category.comp_id _))
  have hh := (CategoryTheory.congr_fun h' (regularLabel X x)).trans (regular_augmentation X x)
  change characteristic (realizedRows X).space ⦋1⦌
    (((L.realizedAugmentation.app (op ⦋1⦌)) (f.realizedMap.app (op ⦋1⦌) (regularLabel X x))),
      edgeCoordinate t) = _
  exact congrArg (fun y : FirstRow X ↦ characteristic (realizedRows X).space ⦋1⦌
    (y, edgeCoordinate t)) hh

private theorem fiber_ext {a b : Fiber L} (h : a.val.1 = b.val.1)
    (hpath : ∀ t : I, a.val.2 t = b.val.2 t) : a = b :=
  Subtype.ext (Prod.ext h (ContinuousMap.ext hpath))

/-- Read the traversed portion of the path backwards from time `s`. -/
private def prefixTime (s t : I) : I :=
  ⟨(s : ℝ) * (unitInterval.symm t : ℝ), unitInterval.mul_mem s.property (unitInterval.symm t).property⟩

@[simp] private theorem prefixTime_left (s : I) : prefixTime s 0 = s :=
  Subtype.ext (by simp [prefixTime])

@[simp] private theorem prefixTime_right (s : I) : prefixTime s 1 = 0 :=
  Subtype.ext (by simp [prefixTime])

@[simp] private theorem prefixTime_zero (t : I) : prefixTime 0 t = 0 :=
  Subtype.ext (by simp [prefixTime])

@[simp] private theorem prefixTime_one (t : I) : prefixTime 1 t = unitInterval.symm t :=
  Subtype.ext (by simp [prefixTime])

private theorem continuous_prefixTime {A : Type*} [TopologicalSpace A] {s t : A → I}
    (hs : Continuous s) (ht : Continuous t) : Continuous (fun a ↦ prefixTime (s a) (t a)) :=
  ((continuous_subtype_val.comp hs).mul
    (continuous_subtype_val.comp (unitInterval.continuous_symm.comp ht))).subtype_mk _

private theorem stagePath_projectedLoop (f : StageMap L) {e : TotalSpace L}
    (he : projection L e = baseVertex X) (α : Path (stageUnit f) e) (x : FirstRow X) :
    letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
    (((stagePath f x).trans α).map (projection L).continuous).cast
        (projection_zeroChart L (stageRowMap f x)).symm he.symm =
      (completionUnit (realizedRows X) x).trans (projectedLoop f he α) := by
  dsimp only
  rw [Path.map_trans, Path.cast_trans _ _ _ (projection_stageUnit f).symm]
  congr 1
  ext t
  exact stagePath_projection f x t

set_option maxHeartbeats 500000 in
/-- Move the regular edge into the module bar, append the fixed path, and lift the
traversed prefixes to the actual homotopy fiber. -/
theorem stageComparison : BarStageComparisonSpec.stageComparison.{u} := by
  intro X L f e he α
  let q (x : FirstRow X) := (stagePath f x).trans α
  have hq : Continuous (fun p : FirstRow X × I ↦ q p.1 p.2) :=
    Path.trans_continuous_family (stagePath f) (stagePath_continuous f) (fun _ ↦ α)
      (α.continuous.comp continuous_snd)
  let c (a : I × FirstRow X) : C(I, BaseSpace X) :=
    ⟨fun t ↦ projection L (q a.2 (prefixTime a.1 t)),
      (projection L).continuous.comp ((q a.2).continuous.comp
        (continuous_prefixTime continuous_const continuous_id))⟩
  have hc : Continuous c := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hm : Continuous (fun a : (I × FirstRow X) × I ↦
        (a.1.2, prefixTime a.1.1 a.2)) :=
      (continuous_snd.comp continuous_fst).prodMk
        (continuous_prefixTime (continuous_fst.comp continuous_fst) continuous_snd)
    change Continuous (fun a : (I × FirstRow X) × I ↦
      projection L (q a.1.2 (prefixTime a.1.1 a.2)))
    exact (projection L).continuous.comp (hq.comp hm)
  let lift (a : I × FirstRow X) : Fiber L :=
    ⟨(q a.2 a.1, c a),
      by change projection L (q a.2 (prefixTime a.1 0)) = _; rw [prefixTime_left],
      by change projection L (q a.2 (prefixTime a.1 1)) = _
         rw [prefixTime_right, Path.source]
         exact projection_zeroChart L _⟩
  have hl : Continuous lift := ((hq.comp continuous_swap).prodMk hc).subtype_mk _
  refine ⟨⟨⟨lift, hl⟩, ?_, ?_⟩⟩
  · intro x
    apply fiber_ext (h := (q x).source)
    intro t
    change projection L (q x (prefixTime 0 t)) = baseVertex X
    rw [prefixTime_zero, Path.source]
    exact projection_zeroChart L _
  · intro x
    apply fiber_ext (h := (q x).target)
    intro t
    change projection L (q x (prefixTime 1 t)) =
      (edgeThenLoop X (projectedLoop f he α) x) (unitInterval.symm t)
    rw [prefixTime_one]
    exact congrArg (fun γ : Loops (baseVertex X) ↦ γ (unitInterval.symm t))
      (stagePath_projectedLoop f he α x)

private def edgeSpeed (t : I) : I :=
  Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))

private theorem continuous_edgeSpeed : Continuous edgeSpeed :=
  continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)

@[simp] private theorem edgeSpeed_zero : edgeSpeed 0 = 0 := by
  apply Set.projIcc_of_le_left
  norm_num

@[simp] private theorem edgeSpeed_one : edgeSpeed 1 = 1 := by
  apply Set.projIcc_of_right_le
  norm_num

private theorem edgeSpeed_apply {B : Type*} [TopologicalSpace B] {a b : B} (γ : Path a b)
    (t : I) : γ (edgeSpeed t) = (γ.trans (Path.refl b)) t := by
  rw [Path.trans_apply]
  split_ifs with h
  · change γ (Set.projIcc 0 1 zero_le_one (2 * (t : ℝ))) = _
    rw [Set.projIcc_of_mem]
  · rw [show edgeSpeed t = 1 from Set.projIcc_of_right_le zero_le_one (by linarith)]
    rw [γ.target]
    rfl

private theorem edgeThenRefl_homotopic (X : ReducedSimplicialBar.{u}) :
    letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
    (completionUnit (realizedRows X)).Homotopic (edgeThenLoop X (Path.refl (baseVertex X))) := by
  letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
  let idPath : Path (0 : I) 1 := ⟨ContinuousMap.id I, rfl, rfl⟩
  let h := Path.Homotopy.reparam idPath edgeSpeed continuous_edgeSpeed edgeSpeed_zero edgeSpeed_one
  let F (a : I × FirstRow X) : Loops (baseVertex X) :=
    ⟨⟨fun t ↦ completionUnit (realizedRows X) a.2 (h.eval a.1 t),
      (completionUnit (realizedRows X) a.2).continuous.comp (h.eval a.1).continuous⟩,
      by
        change completionUnit (realizedRows X) a.2 (h.eval a.1 0) = _
        rw [(h.eval a.1).source]
        exact (completionUnit (realizedRows X) a.2).source,
      by
        change completionUnit (realizedRows X) a.2 (h.eval a.1 1) = _
        rw [(h.eval a.1).target]
        exact (completionUnit (realizedRows X) a.2).target⟩
  have hF : Continuous F := by
    apply Path.continuous_uncurry_iff.mp
    exact continuous_eval.comp
      (((completionUnit (realizedRows X)).continuous.comp
        (continuous_snd.comp continuous_fst)).prodMk
          (h.continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨⟨⟨F, hF⟩, ?_, ?_⟩⟩
  · intro x
    ext t
    change completionUnit (realizedRows X) x (h.eval 0 t) = _
    rw [Path.Homotopy.eval_zero]
    rfl
  · intro x
    ext t
    change completionUnit (realizedRows X) x (h.eval 1 t) = _
    rw [Path.Homotopy.eval_one]
    exact edgeSpeed_apply (completionUnit (realizedRows X) x) t

/-- The constant path at the stage unit leaves just the reversed forward bar edge,
after removing the constant interval in a family of reparametrizations. -/
theorem stageComparisonAtUnit : BarStageComparisonSpec.stageComparisonAtUnit.{u} := by
  intro X L f
  letI : CompactlyGeneratedSpace (FirstRow X) := kification_cg _
  have h := stageComparison f (projection_stageUnit f) (Path.refl (stageUnit f))
  have heq : projectedLoop f (projection_stageUnit f) (Path.refl (stageUnit f)) =
      Path.refl (baseVertex X) := by
    ext t
    exact projection_stageUnit f
  rw [heq] at h
  exact h.trans ((ContinuousMap.Homotopic.refl (reversedLoopsInFiber (projection_stageUnit f))).comp
    (edgeThenRefl_homotopic X).symm)

end Stage

end KTheoryFoundations.BarStageComparison
