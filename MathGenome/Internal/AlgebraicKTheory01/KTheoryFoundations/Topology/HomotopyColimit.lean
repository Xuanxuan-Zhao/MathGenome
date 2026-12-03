import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.BisimplicialRealization
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.HomotopyColimit
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.UnionProd
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.Topology.Homotopy.Contractible
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.Whitehead
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-! Common homotopy-colimit models and their stage and fiber maps. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval

universe u v w

namespace KTheoryFoundations.Topology

abbrev replacementDegree := @HomotopyColimitSpec.replacementDegree.{u,v,w}
abbrev replacementOperator := @HomotopyColimitSpec.replacementOperator.{u,v,w}
abbrev simplicialReplacement := @HomotopyColimitSpec.simplicialReplacement.{u,v,w}
abbrev replacementFunctor := @HomotopyColimitSpec.replacementFunctor.{u,v,w}
abbrev realizeSimplicialSpaceFunctor := HomotopyColimitSpec.realizeSimplicialSpace
abbrev realizationInclusion := HomotopyColimitSpec.realizationInclusion
abbrev homotopyColimit := @HomotopyColimitSpec.homotopyColimit.{u,v,w}
abbrev homotopyColimitInclusion := @HomotopyColimitSpec.homotopyColimitInclusion.{u,v,w}
abbrev homotopyColimitFiberMap := @HomotopyColimitSpec.homotopyColimitFiberMap.{u,v,w}
abbrev simplicialHomotopyColimitComparison := HomotopyColimitSpec.simplicialHomotopyColimitComparison
abbrev IsLeftFibration := @HomotopyColimitSpec.IsLeftFibration
abbrev CoherentSpaceDiagram := HomotopyColimitSpec.CoherentSpaceDiagram
abbrev groupoidCompletion := HomotopyColimitSpec.groupoidCompletion
abbrev coherentHomotopyColimit := HomotopyColimitSpec.coherentHomotopyColimit
abbrev coherentStage := @HomotopyColimitSpec.coherentStage
abbrev coherentStageMap := @HomotopyColimitSpec.coherentStageMap
abbrev coherentHomotopyColimitInclusion := @HomotopyColimitSpec.coherentHomotopyColimitInclusion
abbrev coherentHomotopyColimitFiberMap := @HomotopyColimitSpec.coherentHomotopyColimitFiberMap
abbrev discreteSimplicialSpace := HomotopyColimitSpec.discreteSimplicialSpace

theorem homotopyColimitInclusion_naturality :
    HomotopyColimitSpec.homotopyColimitInclusionNaturality.{u,v,w} :=
  HomotopyColimitSpec.homotopyColimitInclusion_naturality.{u,v,w}

theorem coherentInclusion_naturality :
    HomotopyColimitSpec.coherentInclusionNaturality.{u} :=
  HomotopyColimitSpec.coherentInclusion_naturality

section CoherentStrictification

set_option backward.isDefEq.respectTransparency false

abbrev coherentStrictReplacement := @HomotopyColimitSpec.coherentStrictReplacement.{u}
abbrev coherentStrictAugmentation := @HomotopyColimitSpec.coherentStrictAugmentation.{u}
abbrev coherentStrictStageMap := @HomotopyColimitSpec.coherentStrictStageMap.{u}
abbrev coherentStrictTotalMap := @HomotopyColimitSpec.coherentStrictTotalMap.{u}

theorem coherentStrictStage_projection : HomotopyColimitSpec.coherentStrictStageProjection.{u} := by
  intro D _ X d
  exact pullback.lift_snd _ _ _

theorem coherentStrictSlice_leftFibration : HomotopyColimitSpec.coherentStrictSliceLeftFibration.{u} := by
  intro D _ X d n i hi
  have := X.property n i hi
  infer_instance

theorem coherentStrictStage_pullback : HomotopyColimitSpec.coherentStrictStagePullback.{u} := by
  intro D _ X d
  let b := nerveMap (Over.forget d)
  let v : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  let w : (Δ[0] : SSet.{u}) ⟶ nerve (Over d) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d)))
  let p := X.obj.hom
  have hv : w ≫ b = v := by
    change SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d))) ≫ b = v
    rw [SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (nerveMap_app_mk₀ (Over.forget d) (Over.mk (𝟙 d)))
  have h : coherentStrictStageMap X d ≫ pullback.snd b p = pullback.fst p v :=
    coherentStrictStage_projection X d
  have hs : IsPullback (coherentStrictStageMap X d ≫ pullback.snd b p)
      (pullback.snd p v) p (w ≫ b) := by
    rw [h, hv]
    exact IsPullback.of_hasPullback p v
  exact hs.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback b p).flip

theorem coherentStrictStage_mono : HomotopyColimitSpec.coherentStrictStageMono.{u} := by
  intro D _ X d
  exact (coherentStrictStage_pullback X d).mono_fst_of_mono (SSet.stdSimplex.isTerminalObj₀.mono_from _)

theorem coherentStrictTotal_onStages : HomotopyColimitSpec.coherentStrictTotalOnStages.{u} := by
  intro D _ X d
  have hs : homotopyColimitInclusion.{u,u,u} (coherentStrictReplacement X ⋙ realization) d ≫
      coherentStrictTotalMap X = realization.map ((coherentStrictAugmentation X).app d) := by
    change (HomotopyColimitSpec.stageEntry _ d ≫ realizationInclusion _ ⦋0⦌) ≫
      HomotopyColimitSpec.coherentStrictTotalMap X = _
    unfold HomotopyColimitSpec.coherentStrictTotalMap
    rw [Category.assoc]
    let F := coherentStrictReplacement X ⋙ realization
    let R := HomotopyColimitSpec.realizationIntegrand (simplicialReplacement.{u,u,u} F)
    change HomotopyColimitSpec.stageEntry.{u,u,u} F d ≫ coend.ι R ⦋0⦌ ≫ coend.desc (F := R) _ _ = _
    rw [coend.ι_desc]
    rfl
  rw [hs, ← Functor.map_comp, coherentStrictStage_projection X d]
  rfl

abbrev coherentStrictReplacementMap := @HomotopyColimitSpec.coherentStrictReplacementMap.{u}

theorem coherentStrictStage_naturality : HomotopyColimitSpec.coherentStrictStageNaturality.{u} := by
  intro D _ X Y f d
  let b := nerveMap (Over.forget d)
  let v : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  let w : (Δ[0] : SSet.{u}) ⟶ nerve (Over d) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₀ (Over.mk (𝟙 d)))
  let i := coherentStrictStageMap X d
  let j := coherentStrictStageMap Y d
  let g := coherentStageMap f (ComposableArrows.mk₀ d)
  let m := (coherentStrictReplacementMap f).app d
  have gfst : g ≫ pullback.fst Y.obj.hom v = pullback.fst X.obj.hom v ≫ f.hom.left :=
    pullback.lift_fst _ _ _
  have gsnd : g ≫ pullback.snd Y.obj.hom v = pullback.snd X.obj.hom v :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have ifst : i ≫ pullback.fst b X.obj.hom = pullback.snd X.obj.hom v ≫ w :=
    pullback.lift_fst _ _ _
  have jfst : j ≫ pullback.fst b Y.obj.hom = pullback.snd Y.obj.hom v ≫ w :=
    pullback.lift_fst _ _ _
  have isnd : i ≫ pullback.snd b X.obj.hom = pullback.fst X.obj.hom v :=
    coherentStrictStage_projection X d
  have jsnd : j ≫ pullback.snd b Y.obj.hom = pullback.fst Y.obj.hom v :=
    coherentStrictStage_projection Y d
  have mfst : m ≫ pullback.fst b Y.obj.hom = pullback.fst b X.obj.hom := pullback.lift_fst _ _ _
  have msnd : m ≫ pullback.snd b Y.obj.hom = pullback.snd b X.obj.hom ≫ f.hom.left :=
    pullback.lift_snd _ _ _
  change g ≫ j = i ≫ m
  apply pullback.hom_ext
  · change (g ≫ j) ≫ pullback.fst b Y.obj.hom = (i ≫ m) ≫ pullback.fst b Y.obj.hom
    simp only [Category.assoc, jfst, mfst, ifst, (reassoc_of% gsnd)]
  · change (g ≫ j) ≫ pullback.snd b Y.obj.hom = (i ≫ m) ≫ pullback.snd b Y.obj.hom
    simp only [Category.assoc, jsnd, gfst, msnd, (reassoc_of% isnd)]

theorem coherentStrictTotal_naturality : HomotopyColimitSpec.coherentStrictTotalNaturality.{u} := by
  intro D _ X Y f
  let F := coherentStrictReplacement X ⋙ realization
  let G := coherentStrictReplacement Y ⋙ realization
  let a := Functor.whiskerRight (coherentStrictReplacementMap f) realization
  let R := HomotopyColimitSpec.realizationIntegrand (simplicialReplacement.{u,u,u} F)
  let Q := HomotopyColimitSpec.realizationIntegrand (simplicialReplacement.{u,u,u} G)
  let β : R ⟶ Q := HomotopyColimitSpec.realizationIntegrandMap (HomotopyColimitSpec.replacementMap a)
  change coend.map β ≫ HomotopyColimitSpec.coherentStrictTotalMap Y =
    HomotopyColimitSpec.coherentStrictTotalMap X ≫ realization.map f.hom.left
  unfold HomotopyColimitSpec.coherentStrictTotalMap
  apply coend.hom_ext
  intro n
  rw [coend.ι_map_assoc, coend.ι_desc, coend.ι_desc_assoc]
  ext ⟨⟨c, x⟩, t⟩ : 1
  let g := (coherentStrictReplacementMap f).app c.left
  let aX := (coherentStrictAugmentation X).app c.left
  let aY := (coherentStrictAugmentation Y).app c.left
  have h : g ≫ aY = aX ≫ f.hom.left := pullback.lift_snd _ _ _
  change realization.map aY (realization.map g x) = realization.map f.hom.left (realization.map aX x)
  exact ConcreteCategory.congr_hom ((realization.map_comp _ _).symm.trans
    ((congrArg realization.map h).trans (realization.map_comp _ _))) x

theorem coherentStrictComparison_onStageFibers :
    HomotopyColimitSpec.coherentStrictComparisonOnStageFibers.{u} := by
  intro hs ht D _ X Y f d
  dsimp only
  intro y z
  apply Prod.ext
  · exact ConcreteCategory.congr_hom (coherentStrictTotal_onStages X d) z.val.1
  · apply ContinuousMap.ext
    intro t
    exact ConcreteCategory.congr_hom (coherentStrictTotal_onStages Y d) (z.val.2 t)

end CoherentStrictification

section LeftFibrationCylinder

open MonoidalCategory MonoidalClosed MorphismProperty
open HomotopyColimitSpec (IsLeftFibration)

private abbrev leftFibrationProperty : MorphismProperty SSet.{u} :=
  fun _ _ p ↦ IsLeftFibration p

private theorem leftHornInclusion_llp {n : ℕ} (k : Fin (n + 1)) (hk : k < Fin.last n) :
    leftFibrationProperty.{u}.llp (SSet.horn n k).ι :=
  fun _ _ _ hf ↦ hf n k hk

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Apply the regular pairing filtration when every distinguished face
misses the last index. Every attaching horn then lifts against a left
fibration. -/
private theorem leftLifting_of_pairingCore {X : SSet.{u}} {A : X.Subcomplex}
    (P : A.PairingCore) [P.IsRegular] (hl : ∀ s, P.index s < Fin.last _) :
    leftFibrationProperty.{u}.llp A.ι := by
  let Q := P.pairing
  let R := Q.rankFunction
  let CC := R.relativeCellComplex
  apply transfiniteCompositionsOfShape_le (leftFibrationProperty.{u}.llp) ℕ _ _
  refine ⟨CC.toTransfiniteCompositionOfShape, ?_⟩
  intro j hj
  have h : ofHoms (R.basicCell j) ≤ leftFibrationProperty.{u}.llp := by
    rintro _ _ _ ⟨c⟩
    apply leftHornInclusion_llp
    have hn (s : P.pairing.II) :
        ∀ (d : ℕ) (hd : s.val.dim = d),
          (P.pairing.isUniquelyCodimOneFace s).index hd ≠ Fin.last (d + 1) := by
      obtain ⟨t, rfl⟩ := P.equivII.surjective s
      rintro _ rfl
      simpa using Fin.ne_last_of_lt (hl t)
    exact Fin.lt_last_iff_ne_last.mpr (hn c.s _ rfl)
  have h' : (coproducts.{u} (ofHoms (R.basicCell j))).pushouts ≤ leftFibrationProperty.{u}.llp :=
    pushouts_le_iff.mpr (coproducts_le_iff.mpr h)
  exact h' _ (CC.attachCells j hj).pushouts_coproducts

private theorem leftLifting_hornBoundaryProduct {n m : ℕ}
    (k : Fin (m + 2)) (hk : k < Fin.last (m + 1)) :
    leftFibrationProperty.{u}.llp (SSet.Subcomplex.unionProd.{u} (SSet.horn (m + 1) k)
      (SSet.boundary n)).ι := by
  obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hk)
  apply leftLifting_of_pairingCore (SSet.prodStdSimplex.pairingCore j n)
  intro s
  exact Fin.castSucc_lt_last _

set_option backward.isDefEq.respectTransparency false in
private theorem leftLifting_monoHornProduct {A B : SSet.{u}} {i : A ⟶ B} [Mono i]
    {m : ℕ} (k : Fin (m + 2)) (hk : k < Fin.last (m + 1))
    (sq : (curriedTensor SSet).PushoutObjObj i (SSet.horn (m + 1) k).ι) :
    leftFibrationProperty.{u}.llp sq.ι := by
  intro E T p hp
  have e : Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι := Arrow.isoMk (Iso.refl _) (β_ _ _)
  apply (HasLiftingProperty.iff_of_arrow_iso_left e p).mpr
  let pb := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (SSet.horn (m + 1) k).ι p
  apply (internalHomAdjunction₂.hasLiftingProperty_iff sq.flipTensor pb).mpr
  suffices h : (monomorphisms SSet.{u}).rlp pb.π from h i inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  let po := SSet.Subcomplex.unionProd.pushoutObjObj.{u} (SSet.horn (m + 1) k) (SSet.boundary n)
  apply (internalHomAdjunction₂.hasLiftingProperty_iff po pb).mp
  rw [show po.ι = (SSet.Subcomplex.unionProd (SSet.horn (m + 1) k) (SSet.boundary n)).ι from rfl]
  exact leftLifting_hornBoundaryProduct k hk p hp

theorem leftFibration_liftsRelativeCylinder :
    HomotopyColimitSpec.leftFibrationLiftsRelativeCylinder.{u} := by
  intro X A E T p hp
  exact leftLifting_monoHornProduct (0 : Fin 2) (by decide)
    (SSet.Subcomplex.unionProd.pushoutObjObj A (SSet.horn 1 0)) p hp

private def terminalNaturalTransformation {D : Type u} [Category.{u} D] {d : D}
    (hd : IsTerminal d) : 𝟭 D ⟶ (Functor.const D).obj d where
  app := hd.from
  naturality _ _ _ := hd.hom_ext _ _

private def terminalCylinder {D : Type u} [Category.{u} D] {d : D} (hd : IsTerminal d) :
    nerve D ⊗ Δ[1] ⟶ nerve D where
  app _ := ↾fun z ↦ ((SSet.stdSimplex.objEquiv z.2).toOrderHom.monotone.functor.prod' z.1) ⋙
    Functor.uncurry.obj (ComposableArrows.mk₁ (terminalNaturalTransformation hd))
  naturality _ _ _ := rfl

set_option backward.isDefEq.respectTransparency false in
private theorem terminalCylinder_zero {D : Type u} [Category.{u} D] {d : D} (hd : IsTerminal d) :
    SSet.ι₀ ≫ terminalCylinder hd = 𝟙 (nerve D) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro c
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  let C := ComposableArrows.mk₁ (terminalNaturalTransformation hd)
  change (C.map (𝟙 (0 : Fin 2))).app (c.obj i) ≫ c.map f = c.map f
  rw [C.map_id]
  exact Category.id_comp _

private def terminalString {D : Type u} [Category.{u} D] (d : D) (n : SimplexCategoryᵒᵖ) :
    (nerve D).obj n :=
  (Functor.const (Fin (n.unop.len + 1))).obj d

set_option backward.isDefEq.respectTransparency false in
private theorem terminalCylinder_one {D : Type u} [Category.{u} D] {d : D} (hd : IsTerminal d) :
    SSet.ι₁ ≫ terminalCylinder hd = SSet.const (ComposableArrows.mk₀ d) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro c
  change (terminalCylinder hd).app n (SSet.ι₁.app n c) = terminalString d n
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro _ j _
  exact hd.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
private theorem terminalCylinder_fixed {D : Type u} [Category.{u} D] {d : D} (hd : IsTerminal d)
    (n : SimplexCategoryᵒᵖ) (s : (Δ[1] : SSet.{u}).obj n) :
    (terminalCylinder hd).app n (terminalString d n, s) = terminalString d n := by
  let C := ComposableArrows.mk₁ (terminalNaturalTransformation hd)
  have hc (i : Fin 2) : (C.obj i).obj d = d := by fin_cases i <;> rfl
  let b := (terminalCylinder hd).app n (terminalString d n, s)
  have h (i : Fin (n.unop.len + 1)) : b.obj i = d :=
    hc ((SSet.stdSimplex.objEquiv s).toOrderHom i)
  change b = terminalString d n
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  exact (cancel_mono (eqToHom (h j))).mp (hd.hom_ext _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem hornOneZero_iff {n : SimplexCategoryᵒᵖ} (s : (Δ[1] : SSet.{u}).obj n) :
    s ∈ (SSet.horn 1 0).obj n ↔ s = SSet.stdSimplex.const 1 0 n := by
  rw [SSet.mem_horn_iff_notMem_range]
  constructor
  · rintro ⟨j, hj, hj'⟩
    have h1 : j = 1 := by fin_cases j <;> simp_all
    subst j
    apply SSet.stdSimplex.ext
    intro i
    let y : Fin 2 := (SSet.stdSimplex.objEquiv s).toOrderHom i
    have hy : y ≠ 1 := fun h ↦ hj' ⟨i, h⟩
    change y = 0
    have hne : y.val ≠ 1 := fun h ↦ hy (Fin.ext h)
    have hlt : y.val < 2 := y.isLt
    apply Fin.ext
    change y.val = 0
    omega
  · rintro rfl
    refine ⟨1, by decide, ?_⟩
    rintro ⟨x, hx⟩
    exact (by decide : (0 : Fin 2) ≠ 1) hx

set_option backward.isDefEq.respectTransparency false in
private theorem terminalFiber_simplicialDeformation {D : Type u} [Category.{u} D]
    {d : D} (hd : IsTerminal d) {E : SSet.{u}} (p : E ⟶ nerve D) (hp : IsLeftFibration p) :
    let v : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
    let i := pullback.fst p v
    ∃ (r : E ⟶ pullback p v) (H : E ⊗ Δ[1] ⟶ E),
      i ≫ r = 𝟙 _ ∧ SSet.ι₀ ≫ H = 𝟙 E ∧ SSet.ι₁ ≫ H = r ≫ i := by
  dsimp only
  let v : (Δ[0] : SSet.{u}) ⟶ nerve D := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)
  let i := pullback.fst p v
  let A := SSet.Subcomplex.range i
  let K := A.unionProd (SSet.horn 1 0)
  let F := CartesianMonoidalCategory.fst E (Δ[1] : SSet.{u})
  let P := (p ▷ Δ[1]) ≫ terminalCylinder hd
  have v_apply (n : SimplexCategoryᵒᵖ) (t : (Δ[0] : SSet.{u}).obj n) :
      v.app n t = terminalString d n := rfl
  have := leftFibration_liftsRelativeCylinder E A p hp
  have sq : CommSq (K.ι ≫ F) K.ι p P := by
    constructor
    ext n : 1
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨x, s⟩, h⟩
    change p.app n x = (terminalCylinder hd).app n (p.app n x, s)
    have ht := (SSet.Subcomplex.mem_unionProd_iff A (SSet.horn 1 0) (x, s)).mp h
    rcases ht with ht | ht
    · have hs := (hornOneZero_iff s).mp ht
      subst s
      exact (ConcreteCategory.congr_hom ((NatTrans.congr_app (terminalCylinder_zero hd) n)) (p.app n x)).symm
    · obtain ⟨y, rfl⟩ := ht
      have hy := ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := p) (g := v)) n) y
      change p.app n (i.app n y) = v.app n ((pullback.snd p v).app n y) at hy
      rw [hy, v_apply, terminalCylinder_fixed]
  let H := sq.lift
  let t := SSet.stdSimplex.isTerminalObj₀.from E
  have hr : (SSet.ι₁ ≫ H) ≫ p = t ≫ v := by
    rw [Category.assoc, sq.fac_right]
    change SSet.ι₁ ≫ (p ▷ Δ[1]) ≫ terminalCylinder hd = _
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, terminalCylinder_one, SSet.comp_const]
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro x
    exact (v_apply n (t.app n x)).symm
  let r := pullback.lift (SSet.ι₁ ≫ H) t hr
  have liftRel {Y : SSet.{u}} (j : Y ⟶ E ⊗ Δ[1])
      (hj : SSet.Subcomplex.range j ≤ K) : j ≫ H = j ≫ F := by
    let j' := SSet.Subcomplex.lift j hj
    have hl : j' ≫ K.ι = j := rfl
    rw [← hl, Category.assoc, sq.fac_left, ← Category.assoc]
  have h0 : SSet.ι₀ ≫ H = 𝟙 E := by
    rw [liftRel SSet.ι₀, SSet.ι₀_fst]
    intro n s hs
    obtain ⟨x, rfl⟩ := hs
    exact (SSet.Subcomplex.mem_unionProd_iff A (SSet.horn 1 0) _).mpr
      (.inl ((hornOneZero_iff _).mpr rfl))
  have h1 : (i ≫ SSet.ι₁) ≫ H = i := by
    rw [liftRel (i ≫ SSet.ι₁), Category.assoc, SSet.ι₁_fst, Category.comp_id]
    intro n s hs
    obtain ⟨x, rfl⟩ := hs
    exact (SSet.Subcomplex.mem_unionProd_iff A (SSet.horn 1 0) _).mpr
      (.inr ⟨x, rfl⟩)
  refine ⟨r, H, ?_, h0, (pullback.lift_fst _ _ _).symm⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, h1, Category.id_comp]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
set_option backward.isDefEq.respectTransparency false in
theorem coherentStrictStage_simplicialDeformation :
    HomotopyColimitSpec.coherentStrictStageSimplicialDeformation.{u} := by
  intro D _ X d
  let d₀ : Over d := Over.mk (𝟙 d)
  have ht : IsTerminal d₀ := Over.mkIdTerminal
  let b := pullback.fst (nerveMap (Over.forget d)) X.obj.hom
  let h := coherentStrictStage_pullback X d
  obtain ⟨r, H, hr, h0, h1⟩ := terminalFiber_simplicialDeformation ht b
    (coherentStrictSlice_leftFibration X d)
  let v : (Δ[0] : SSet.{u}) ⟶ nerve (Over d) := SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d₀)
  let e : coherentStage X (ComposableArrows.mk₀ d) ≅ pullback b v := h.isoPullback
  let i := coherentStrictStageMap X d
  refine ⟨r ≫ e.inv, H, ?_, h0, ?_⟩
  · change i ≫ r ≫ e.inv = _
    have he : e.hom ≫ pullback.fst b v = i := h.isoPullback_hom_fst
    calc
      i ≫ r ≫ e.inv = e.hom ≫ (pullback.fst b v ≫ r) ≫ e.inv := by rw [← he, Category.assoc, Category.assoc]
      _ = _ := by rw [hr, Category.id_comp, e.hom_inv_id]
  · change SSet.ι₁ ≫ H = (r ≫ e.inv) ≫ i
    rw [h1, Category.assoc]
    exact congrArg (fun f ↦ r ≫ f) h.isoPullback_inv_fst.symm

end LeftFibrationCylinder

section SimplicialComparison

open HomotopyColimitSpec (realizationIntegrand replacementMap
  simplicialComparisonComponent stageEntry
  simplexFirstVertex firstVertexSimplex realizationIntegrandMap)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialComparison_naturality : HomotopyColimitSpec.simplicialComparisonNaturality.{u} := by
  intro X Y α
  let R := realizationIntegrand (HomotopyColimitSpec.simplicialReplacement.{u,0,0} X)
  let T := realizationIntegrand (HomotopyColimitSpec.simplicialReplacement.{u,0,0} Y)
  let β : R ⟶ T := realizationIntegrandMap (replacementMap.{u,0,0} α)
  change coend.desc (F := R) (simplicialComparisonComponent X) _ ≫
      realizeSimplicialSpaceFunctor.map α =
    coend.map β ≫ coend.desc (F := T) (simplicialComparisonComponent Y) _
  apply coend.hom_ext
  intro n
  rw [coend.ι_desc_assoc, coend.ι_map_assoc, coend.ι_desc]
  ext ⟨⟨c, x⟩, t⟩ : 1
  exact congrArg
    (fun f : TopCat.of (X.obj (op c.left.unop) × SimplexCategory.toTop.{u}.obj c.left.unop) ⟶
      realizeSimplicialSpaceFunctor.obj Y ↦ f (x, SimplexCategory.toTop.map (firstVertexSimplex c) t))
    (HomotopyColimitSpec.realizationInclusion_naturality α c.left.unop)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialComparison_onStages : HomotopyColimitSpec.simplicialComparisonOnStages.{u} := by
  intro X n x
  let R := realizationIntegrand (HomotopyColimitSpec.simplicialReplacement.{u,0,0} X)
  let p := stageEntry.{u,0,0} X (op n) x
  change (coend.ι R ⦋0⦌ ≫ coend.desc (F := R) (simplicialComparisonComponent X) _) p =
    realizationInclusion X n (x, simplexFirstVertex n)
  rw [coend.ι_desc]
  change realizationInclusion X n (x, SimplexCategory.toTop.map
    (firstVertexSimplex (ComposableArrows.mk₀ (op n))) (simplexFirstVertex ⦋0⦌)) = _
  congr 2
  apply ULift.ext
  change (Convexity.StdSimplex.map (R := ℝ) (firstVertexSimplex (ComposableArrows.mk₀ (op n)))
    (Convexity.StdSimplex.single 0)) = Convexity.StdSimplex.single 0
  rw [Convexity.StdSimplex.map_single]
  rfl

abbrev realizedStageInclusion := HomotopyColimitSpec.realizedStageInclusion
abbrev realizedStageFiberMap := @HomotopyColimitSpec.realizedStageFiberMap
abbrev comparisonOnFiber := @HomotopyColimitSpec.comparisonOnFiber

set_option backward.isDefEq.respectTransparency false in
theorem simplicialComparison_onStageFibers :
    HomotopyColimitSpec.simplicialComparisonOnStageFibers.{u} := by
  intro h X Y α n y p
  change ((simplicialHomotopyColimitComparison X)
        (homotopyColimitInclusion.{u,0,0} X (op n) p.val.1),
      (simplicialHomotopyColimitComparison Y).hom.comp
        ((homotopyColimitInclusion.{u,0,0} Y (op n)).hom.comp p.val.2)) =
    (realizedStageInclusion X n p.val.1, (realizedStageInclusion Y n).hom.comp p.val.2)
  apply Prod.ext
  · exact simplicialComparison_onStages X n p.val.1
  · apply ContinuousMap.ext
    intro t
    exact simplicialComparison_onStages Y n (p.val.2 t)

end SimplicialComparison

section Discrete

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (discreteSimplexEntry realizationIntegrand)

private def discreteRealizationCocone (X : SSet.{u}) : Cocone (simplexDiagram X) where
  pt := realizeSimplicialSpaceFunctor.obj (discreteSimplicialSpace X)
  ι :=
    { app := fun j ↦ discreteSimplexEntry j.unop.val ≫
        realizationInclusion (discreteSimplicialSpace X) j.unop.obj.unop
      naturality := by
        intro j k f
        ext t : 1
        let g := f.unop.hom.unop
        let R := realizationIntegrand (discreteSimplicialSpace X)
        let p : (R.obj k.unop.obj).obj j.unop.obj.unop := (k.unop.val, t)
        have h := congrArg (fun l : (R.obj k.unop.obj).obj j.unop.obj.unop ⟶ coend R ↦ l p)
          (coend.condition R g)
        change realizationInclusion (discreteSimplicialSpace X) j.unop.obj.unop
            (X.map g.op k.unop.val, t) =
          realizationInclusion (discreteSimplicialSpace X) k.unop.obj.unop
            (k.unop.val, SimplexCategory.toTop.map g t) at h
        change realizationInclusion (discreteSimplicialSpace X) k.unop.obj.unop
            (k.unop.val, SimplexCategory.toTop.map g t) =
          realizationInclusion (discreteSimplicialSpace X) j.unop.obj.unop (j.unop.val, t)
        exact h.symm.trans (congrArg (fun a ↦
          realizationInclusion (discreteSimplicialSpace X) j.unop.obj.unop (a, t)) f.unop.map_val) }

private def discreteRealizationCoconeDesc {X : SSet.{u}} (s : Cocone (simplexDiagram X))
    (n : SimplexCategory) :
    ((realizationIntegrand (discreteSimplicialSpace X)).obj (op n)).obj n ⟶ s.pt :=
  TopCat.ofHom ⟨fun p ↦ s.ι.app (op (X.elementsMk (op n) p.1)) p.2,
    by
      let _ : DiscreteTopology ((discreteSimplicialSpace X).obj (op n)) :=
        inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (X.obj (op n))))
      exact continuous_prod_of_discrete_left.mpr fun a ↦
        (s.ι.app (op (X.elementsMk (op n) a))).hom.continuous⟩

private theorem discreteRealizationCoconeDesc_condition {X : SSet.{u}}
    (s : Cocone (simplexDiagram X)) {m n : SimplexCategory} (g : m ⟶ n) :
    ((realizationIntegrand (discreteSimplicialSpace X)).map g.op).app m ≫
        discreteRealizationCoconeDesc s m =
      ((realizationIntegrand (discreteSimplicialSpace X)).obj (op n)).map g ≫
        discreteRealizationCoconeDesc s n := by
  ext ⟨a, t⟩ : 1
  exact (congrArg (fun k : SimplexCategory.toTop.obj m ⟶ s.pt ↦ k t)
    (s.w (Quiver.Hom.op (⟨g.op, rfl⟩ : X.elementsMk (op n) a ⟶
      X.elementsMk (op m) (X.map g.op a))))).symm

private def discreteRealizationCoconeIsColimit (X : SSet.{u}) :
    IsColimit (discreteRealizationCocone X) where
  desc s := coend.desc (discreteRealizationCoconeDesc s)
    (fun _ _ g ↦ discreteRealizationCoconeDesc_condition s g)
  fac s j := by
    let R := realizationIntegrand (discreteSimplicialSpace X)
    change discreteSimplexEntry j.unop.val ≫ coend.ι R j.unop.obj.unop ≫
      coend.desc (F := R) (discreteRealizationCoconeDesc s) _ = s.ι.app j
    rw [coend.ι_desc]
    rfl
  uniq s f h := by
    let R := realizationIntegrand (discreteSimplicialSpace X)
    change f = coend.desc (F := R) (discreteRealizationCoconeDesc s) _
    apply coend.hom_ext
    intro n
    rw [coend.ι_desc]
    ext ⟨a, t⟩ : 1
    exact congrArg (fun k : SimplexCategory.toTop.obj n ⟶ s.pt ↦ k t)
      (h (op (X.elementsMk (op n) a)))

private def discreteRealizationIso (X : SSet.{u}) :
    realizeSimplicialSpaceFunctor.obj (discreteSimplicialSpace X) ≅ realization.obj X :=
  (discreteRealizationCoconeIsColimit X).coconePointUniqueUpToIso (realizationCoconeIsColimit X)

/-- Ordinary realization of the degreewise discrete simplicial space agrees
with the common geometric realization of simplicial sets. -/
theorem discreteRealizationComparison : HomotopyColimitSpec.discreteRealizationComparison.{u} := by
  intro X
  refine ⟨discreteRealizationIso X, ?_⟩
  intro n a
  exact (discreteRealizationCoconeIsColimit X).fac (realizationCocone X) (op (X.elementsMk (op n) a))

private theorem discreteRealizationIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    realizeSimplicialSpaceFunctor.map (Functor.whiskerRight f TopCat.discrete) ≫
      (discreteRealizationIso Y).hom = (discreteRealizationIso X).hom ≫ realization.map f := by
  apply (discreteRealizationCoconeIsColimit X).hom_ext
  intro j
  let n := j.unop.obj.unop
  let a := j.unop.val
  change (discreteSimplexEntry a ≫ realizationInclusion (discreteSimplicialSpace X) n) ≫ _ = _
  have hX := (discreteRealizationCoconeIsColimit X).fac (realizationCocone X) j
  have hY := (discreteRealizationCoconeIsColimit Y).fac (realizationCocone Y)
    (op (Y.elementsMk (op n) (f.app (op n) a)))
  change discreteSimplexEntry a ≫ realizationInclusion _ n ≫
    (discreteRealizationIso X).hom = simplexMap a at hX
  change discreteSimplexEntry (f.app (op n) a) ≫ realizationInclusion _ n ≫
    (discreteRealizationIso Y).hom = simplexMap (f.app (op n) a) at hY
  let β := Functor.whiskerRight f TopCat.discrete
  have hentry : discreteSimplexEntry a ≫
      HomotopyColimitSpec.productMap (β.app (op n)) (𝟙 (SimplexCategory.toTop.obj n)) =
      discreteSimplexEntry (f.app (op n) a) := rfl
  change (discreteSimplexEntry a ≫ realizationInclusion (discreteSimplicialSpace X) n) ≫
      realizeSimplicialSpaceFunctor.map β ≫ (discreteRealizationIso Y).hom =
    (discreteSimplexEntry a ≫ realizationInclusion (discreteSimplicialSpace X) n) ≫
      (discreteRealizationIso X).hom ≫ realization.map f
  simp only [Category.assoc, reassoc_of% (HomotopyColimitSpec.realizationInclusion_naturality β n)]
  rw [← Category.assoc (discreteSimplexEntry a), hentry, hY]
  exact (simplexMapNaturality f a).symm.trans ((reassoc_of% hX) (realization.map f)).symm

end Discrete

section DiscreteDiagrams

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (discretizeDiagram elementsCompletion initialArrow discreteSimplexEntry)

variable {J : Type v} [Category.{w} J]

private def elementsString (F : J ⥤ Type (max u v w)) {n : SimplexCategoryᵒᵖ}
    (c : (nerve J).obj n) (x : F.obj c.left) : (nerve F.Elements).obj n where
  obj i := F.elementsMk (c.obj i) (F.map (c.map (homOfLE (Fin.zero_le i))) x)
  map f := Functor.Elements.homMk (c.map f) (by
    change F.map (c.map f) (F.map (c.map (homOfLE (Fin.zero_le _))) x) =
      F.map (c.map (homOfLE (Fin.zero_le _))) x
    rw [← types_comp_apply, ← F.map_comp, ← c.map_comp]
    rfl)
  map_id i := Functor.Elements.hom_ext (c.map_id i)
  map_comp f g := Functor.Elements.hom_ext (c.map_comp f g)

private theorem elementsString_zero (F : J ⥤ Type (max u v w)) {n : SimplexCategoryᵒᵖ}
    (c : (nerve J).obj n) (x : F.obj c.left) :
    (elementsString.{u,v,w} F c x).left.val = x := by
  change F.map (c.map (𝟙 _)) x = x
  rw [c.map_id, F.map_id]
  rfl

private theorem elementsString_reconstruct (F : J ⥤ Type (max u v w)) {n : SimplexCategoryᵒᵖ}
    (d : (nerve F.Elements).obj n) :
    elementsString.{u,v,w} F (d ⋙ Functor.Elements.π F) d.left.val = d := by
  let π := Functor.Elements.π F
  let c := d ⋙ π
  let e := elementsString.{u,v,w} F c d.left.val
  have h (i : Fin (n.unop.len + 1)) : e.obj i = d.obj i := by
    have hval := (d.map (homOfLE (Fin.zero_le i))).map_val
    change F.elementsMk (d.obj i).obj (F.map (d.map _).hom d.left.val) = d.obj i
    exact congrArg (F.elementsMk (d.obj i).obj) hval
  change e = d
  refine CategoryTheory.Functor.ext h ?_
  intro i j f
  apply Functor.Elements.hom_ext
  change (d.map f).hom = π.map (eqToHom (h i) ≫ d.map f ≫ eqToHom (h j).symm)
  rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
  simp [π]

private def elementsStringEquiv (F : J ⥤ Type (max u v w)) (n : SimplexCategoryᵒᵖ) :
    (Σ c : (nerve J).obj n, F.obj c.left) ≃ (nerve F.Elements).obj n where
  toFun p := elementsString.{u,v,w} F p.1 p.2
  invFun d := ⟨d ⋙ Functor.Elements.π F, d.left.val⟩
  left_inv p := Sigma.ext rfl (heq_of_eq (elementsString_zero.{u,v,w} F p.1 p.2))
  right_inv := elementsString_reconstruct.{u,v,w} F

private def discreteReplacementIso (F : J ⥤ Type (max u v w)) :
    simplicialReplacement.{u,v,w} (F ⋙ TopCat.discrete) ≅ discreteSimplicialSpace (nerve F.Elements) :=
  NatIso.ofComponents (fun n ↦ by
    haveI (c : (nerve J).obj n) : DiscreteTopology ((F ⋙ TopCat.discrete).obj c.left) :=
      inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (F.obj c.left)))
    letI : DiscreteTopology (replacementDegree.{u,v,w} (F ⋙ TopCat.discrete) n) :=
      inferInstanceAs (DiscreteTopology (Σ c : (nerve J).obj n, (F ⋙ TopCat.discrete).obj c.left))
    letI : DiscreteTopology (TopCat.discrete.obj ((nerve F.Elements).obj n)) := inferInstance
    exact TopCat.isoOfHomeo (X := replacementDegree.{u,v,w} (F ⋙ TopCat.discrete) n)
      (Y := TopCat.discrete.obj ((nerve F.Elements).obj n))
      (Homeomorph.ofDiscrete (elementsStringEquiv.{u,v,w} F n))) (by
    intro n m f
    ext p : 1
    change elementsStringEquiv.{u,v,w} F m
        ⟨(nerve J).map f p.1, F.map (initialArrow f p.1) p.2⟩ =
      (nerve F.Elements).map f (elementsStringEquiv.{u,v,w} F n p)
    apply (elementsStringEquiv.{u,v,w} F m).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Sigma.ext rfl
    apply heq_of_eq
    rfl)

private theorem discreteReplacementIso_naturality {F G : J ⥤ Type (max u v w)} (α : F ⟶ G) :
    HomotopyColimitSpec.replacementMap.{u,v,w} (Functor.whiskerRight α TopCat.discrete) ≫
        (discreteReplacementIso.{u,v,w} G).hom =
      (discreteReplacementIso.{u,v,w} F).hom ≫
        Functor.whiskerRight (nerveMap α.mapElements) TopCat.discrete := by
  ext n p : 2
  change elementsStringEquiv.{u,v,w} G n ⟨p.1, α.app p.1.left p.2⟩ =
    (nerveMap α.mapElements).app n (elementsStringEquiv.{u,v,w} F n p)
  apply (elementsStringEquiv.{u,v,w} G n).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Sigma.ext rfl (heq_of_eq ((congrArg (α.app p.1.left)
    (elementsString_zero.{u,v,w} F p.1 p.2)).symm))

private def discreteDiagramIso (F : J ⥤ Type (max u v w)) :
    homotopyColimit.{u,v,w}.obj (F ⋙ TopCat.discrete) ≅ elementsCompletion.{u,v,w}.obj F :=
  realizeSimplicialSpaceFunctor.mapIso (discreteReplacementIso.{u,v,w} F) ≪≫
    discreteRealizationIso (nerve F.Elements)

/-- The strict topological model and the nerve of the category of elements
agree on discrete diagrams, including the stage maps. -/
theorem discreteDiagramComparison : HomotopyColimitSpec.discreteDiagramComparison.{u,v,w} := by
  intro J _
  refine ⟨NatIso.ofComponents (discreteDiagramIso.{u,v,w}) (fun {F G} α ↦ ?_), ?_⟩
  · change realizeSimplicialSpaceFunctor.map (HomotopyColimitSpec.replacementMap.{u,v,w}
        (Functor.whiskerRight α TopCat.discrete)) ≫
      realizeSimplicialSpaceFunctor.map (discreteReplacementIso.{u,v,w} G).hom ≫
        (discreteRealizationIso _).hom =
      (realizeSimplicialSpaceFunctor.map (discreteReplacementIso.{u,v,w} F).hom ≫
        (discreteRealizationIso _).hom) ≫ realization.map (nerveMap α.mapElements)
    rw [← Category.assoc, ← Functor.map_comp, discreteReplacementIso_naturality, Functor.map_comp,
      Category.assoc, discreteRealizationIso_naturality, Category.assoc]
  · intro F j x
    change (discreteDiagramIso.{u,v,w} F).hom
        (homotopyColimitInclusion.{u,v,w} (F ⋙ TopCat.discrete) j x) = _
    let R := simplicialReplacement.{u,v,w} (F ⋙ TopCat.discrete)
    let S := discreteSimplicialSpace (nerve F.Elements)
    let f : R ⟶ S := (discreteReplacementIso.{u,v,w} F).hom
    let a := ComposableArrows.mk₀ (F.elementsMk j x)
    let t : SimplexCategory.toTop.{max u v w}.obj ⦋0⦌ := ⟨default⟩
    have hs : f.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ j, x⟩ = a :=
      ComposableArrows.ext₀ (congrArg (F.elementsMk j) (elementsString_zero.{u,v,w} F _ _))
    change (discreteRealizationIso _).hom
        ((realizationInclusion R ⦋0⦌ ≫ realizeSimplicialSpaceFunctor.map f)
          (⟨ComposableArrows.mk₀ j, x⟩, t)) = _
    rw [HomotopyColimitSpec.realizationInclusion_naturality]
    change (discreteRealizationIso (nerve F.Elements)).hom
        (realizationInclusion S ⦋0⦌ (f.app (op ⦋0⦌) ⟨ComposableArrows.mk₀ j, x⟩, t)) = _
    rw [hs]
    have h := (discreteRealizationCoconeIsColimit (nerve F.Elements)).fac
      (realizationCocone (nerve F.Elements)) (op ((nerve F.Elements).elementsMk (op ⦋0⦌) a))
    change discreteSimplexEntry a ≫ realizationInclusion S ⦋0⦌ ≫
      (discreteRealizationIso (nerve F.Elements)).hom = simplexMap a at h
    exact congrArg (fun k : SimplexCategory.toTop.obj ⦋0⦌ ⟶ realization.obj (nerve F.Elements) ↦ k t) h

end DiscreteDiagrams

section DiscreteLeftFibration

set_option backward.isDefEq.respectTransparency false

variable {J : Type u} [Category.{u} J] (F : J ⥤ Type u)

private theorem elementsString_eq_of_left {n : SimplexCategoryᵒᵖ}
    (c d : (nerve F.Elements).obj n)
    (h : c ⋙ Functor.Elements.π F = d ⋙ Functor.Elements.π F)
    (h₀ : c.left = d.left) : c = d := by
  apply (elementsStringEquiv.{u,u,u} F n).symm.injective
  exact Sigma.ext h (by change HEq c.left.val d.left.val; rw [h₀])

private theorem hornContainsFirstVertex {n : ℕ} {i : Fin (n + 1)} (hi : i < Fin.last n) :
    SSet.stdSimplex.const.{u} n 0 (op ⦋0⦌) ∈ (SSet.horn n i).obj (op ⦋0⦌) := by
  rw [SSet.mem_horn_iff_notMem_range]
  refine ⟨Fin.last n, ne_of_gt hi, ?_⟩
  rintro ⟨a, ha⟩
  change (0 : Fin (n + 1)) = Fin.last n at ha
  have hle := Fin.zero_le i
  rw [← ha] at hi
  exact (not_lt_of_ge hle) hi

private theorem hornVertex_eq_of_pos_eq {n : ℕ} {i : Fin (n + 1)}
    (a b : (SSet.horn.{u} n i).toSSet.obj (op ⦋0⦌)) (h : a.val 0 = b.val 0) : a = b :=
  Subtype.ext (SSet.stdSimplex.obj₀Equiv.injective h)

private theorem hornOne_vertex_zero {i : Fin 2} (hi : i < Fin.last 1)
    (z : (SSet.horn.{u} 1 i).toSSet.obj (op ⦋0⦌)) : z.val 0 = 0 := by
  have hi' : i = 0 := Fin.ext (by simpa [Fin.lt_def] using hi)
  subst i
  obtain ⟨j, hj, hz⟩ := (SSet.mem_horn_iff_notMem_range z.val 0).mp z.property
  have hj' : j = (1 : Fin 2) := by fin_cases j <;> simp_all
  have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hcases (z.val 0) with h | h
  · exact h
  · exact (hz ⟨0, h.trans hj'.symm⟩).elim

private theorem hornElementsMaps_ext {n : ℕ} {i : Fin (n + 1)} (hi : i < Fin.last n)
    (a b : (SSet.horn.{u} n i).toSSet ⟶ nerve F.Elements)
    (hproj : a ≫ nerveMap (Functor.Elements.π F) = b ≫ nerveMap (Functor.Elements.π F))
    (hfirst : a.app (op ⦋0⦌) ⟨SSet.stdSimplex.const n 0 _, hornContainsFirstVertex hi⟩ =
      b.app (op ⦋0⦌) ⟨SSet.stdSimplex.const n 0 _, hornContainsFirstVertex hi⟩) :
    a = b := by
  let H := (SSet.horn.{u} n i).toSSet
  have hbase {k : SimplexCategoryᵒᵖ} (z : H.obj k) :
      a.app k z ⋙ Functor.Elements.π F = b.app k z ⋙ Functor.Elements.π F :=
    congrArg (fun f : H ⟶ nerve J ↦ f.app k z) hproj
  let P (j : Fin (n + 1)) := ∀ z : H.obj (op ⦋0⦌), z.val 0 = j → a.app _ z = b.app _ z
  have hzero : P 0 := by
    intro z hz
    have hz' : z = ⟨SSet.stdSimplex.const n 0 _, hornContainsFirstVertex hi⟩ :=
      hornVertex_eq_of_pos_eq _ _ hz
    rw [hz']
    exact hfirst
  have hstep (j k : Fin (n + 1)) (hjk : j ≤ k) (hcard : ({i, j, k} : Finset _).card ≤ n)
      (hj : P j) : P k := by
    let z := SSet.horn.edge.{u} n i j k hjk hcard
    let left := H.map (SimplexCategory.δ (1 : Fin 2)).op z
    let right := H.map (SimplexCategory.δ (0 : Fin 2)).op z
    have eq₀ := hj left rfl
    have ha₀ := congrArg (fun f : H.obj (op ⦋1⦌) ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦
      (f z).left) (a.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    have hb₀ := congrArg (fun f : H.obj (op ⦋1⦌) ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦
      (f z).left) (b.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    have he : a.app (op ⦋1⦌) z = b.app (op ⦋1⦌) z :=
      elementsString_eq_of_left F _ _ (hbase z)
        (ha₀.symm.trans ((congrArg (fun c : (nerve F.Elements).obj (op ⦋0⦌) ↦ c.left) eq₀).trans hb₀))
    have ha₁ := congrArg (fun f : H.obj (op ⦋1⦌) ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦
      f z) (a.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    have hb₁ := congrArg (fun f : H.obj (op ⦋1⦌) ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦
      f z) (b.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    intro v hv
    have hv' : v = right := hornVertex_eq_of_pos_eq _ _ hv
    change a.app _ v = b.app _ v
    rw [hv']
    exact ha₁.trans ((congrArg ((nerve F.Elements).map (SimplexCategory.δ (0 : Fin 2)).op) he).trans hb₁.symm)
  have hvertices (z : H.obj (op ⦋0⦌)) : a.app (op ⦋0⦌) z = b.app (op ⦋0⦌) z := by
    generalize hpos : z.val 0 = j
    revert hpos z
    -- The card bound gives every required edge from degree three onwards.
    -- In degree two, the edges from zero can be replaced by two consecutive edges.
    rcases n with (_ | _ | _ | n)
    · have h : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
      exact (lt_irrefl _ (h ▸ hi)).elim
    · intro z hz
      exact hzero z (hornOne_vertex_zero hi z)
    · suffices hall : ∀ k, P k by exact hall j
      intro k
      fin_cases i
      · fin_cases k
        · exact hzero
        · exact hstep 0 1 (by decide) (by decide) hzero
        · exact hstep 0 2 (by decide) (by decide) hzero
      · fin_cases k
        · exact hzero
        · exact hstep 0 1 (by decide) (by decide) hzero
        · exact hstep 1 2 (by decide) (by decide)
            (hstep 0 1 (by decide) (by decide) hzero)
      · exact (lt_irrefl _ hi).elim
    · exact hstep 0 j (Fin.zero_le _) (Finset.card_le_three.trans (by omega)) hzero
  ext k : 2
  apply DFunLike.ext
  intro z
  apply elementsString_eq_of_left F _ _ (hbase z)
  let f := (⦋0⦌).const k.unop 0
  have ha := congrArg (fun g : H.obj k ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦ (g z).left)
    (a.naturality f.op)
  have hb := congrArg (fun g : H.obj k ⟶ (nerve F.Elements).obj (op ⦋0⦌) ↦ (g z).left)
    (b.naturality f.op)
  exact ha.symm.trans ((congrArg (fun c : (nerve F.Elements).obj (op ⦋0⦌) ↦ c.left)
    (hvertices (H.map f.op z))).trans hb)

theorem discreteElementsLeftFibration : HomotopyColimitSpec.discreteElementsLeftFibration.{u} := by
  intro J _ F n i hi
  constructor
  intro a b sq
  let P := nerveMap (Functor.Elements.π F)
  let H := (SSet.horn.{u} n i).toSSet
  let v : H.obj (op ⦋0⦌) := ⟨SSet.stdSimplex.const n 0 _, hornContainsFirstVertex hi⟩
  let c := SSet.yonedaEquiv b
  have hb : SSet.yonedaEquiv.symm c = b := SSet.yonedaEquiv.symm_apply_apply b
  let e := (a.app (op ⦋0⦌) v).left
  have hs : e.obj = c.left := by
    have h := congrArg (fun f : H ⟶ nerve J ↦ (f.app (op ⦋0⦌) v).left) sq.w
    rw [← hb] at h
    exact h
  let x := F.map (eqToHom hs) e.val
  let d := elementsString.{u,u,u} F c x
  let l := SSet.yonedaEquiv.symm d
  have hl : l ≫ P = b := by
    rw [← hb, SSet.yonedaEquiv_symm_comp]
    rfl
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := hl }⟩⟩
  apply hornElementsMaps_ext F hi
  · rw [Category.assoc, hl]
    exact sq.w.symm
  · change (nerve F.Elements).map ((⦋0⦌).const ⦋n⦌ 0).op d = a.app (op ⦋0⦌) v
    apply ComposableArrows.ext₀
    change d.left = e
    apply Eq.symm
    refine Functor.Elements.ext _ _ hs ?_
    exact (elementsString_zero.{u,u,u} F c x).symm

end DiscreteLeftFibration

section DiscreteCoherentStages

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (coherentElements coherentDiscreteStageEntry)

variable {D : Type u} [Category.{u} D]

private def vertexInBase (d : D) : Δ[0] ⟶ nerve D :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₀ d)

private theorem vertexInBase_app (d : D) (n : SimplexCategoryᵒᵖ)
    (q : (Δ[0] : SSet.{u}).obj n) :
    (vertexInBase d).app n q = (Functor.const (Fin (n.unop.len + 1))).obj d := by
  change (nerve D).map (SSet.stdSimplex.objEquiv q).op (ComposableArrows.mk₀ d) = _
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private def discreteStageLift (h : HomotopyColimitSpec.discreteElementsLeftFibration.{u})
    (F : D ⥤ Type u) (d : D) :
    (Functor.const SimplexCategoryᵒᵖ).obj (F.obj d) ⟶
      coherentStage (coherentElements h F) (ComposableArrows.mk₀ d) :=
  pullback.lift (coherentDiscreteStageEntry F d) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    ext n : 2
    apply DFunLike.ext
    intro x
    change ((Functor.const (Fin (n.unop.len + 1))).obj (F.elementsMk d x)) ⋙
        Functor.Elements.π F =
      (vertexInBase d).app n ((SSet.stdSimplex.isTerminalObj₀.from _).app n x)
    rw [vertexInBase_app]
    rfl)

private theorem discreteStageLift_isIso (h : HomotopyColimitSpec.discreteElementsLeftFibration.{u})
    (F : D ⥤ Type u) (d : D) : IsIso (discreteStageLift h F d) := by
  let p := nerveMap (Functor.Elements.π F)
  let q := vertexInBase d
  let f : _ ⟶ pullback p q := discreteStageLift h F d
  have hf₁ : f ≫ pullback.fst p q = coherentDiscreteStageEntry F d := pullback.lift_fst _ _ _
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  let a := (pullback.fst p q).app n
  let b := (pullback.snd p q).app n
  have hp : IsPullback a b (p.app n) (q.app n) :=
    (IsPullback.of_hasPullback p q).map ((evaluation _ _).obj n)
  have first (x : F.obj d) : a (f.app n x) =
      (Functor.const (Fin (n.unop.len + 1))).obj (F.elementsMk d x) :=
    congrArg (fun g : _ ⟶ nerve F.Elements ↦ g.app n x) hf₁
  constructor
  · intro x y hxy
    change f.app n x = f.app n y at hxy
    have e := congrArg a hxy
    rw [first, first] at e
    have hh := congrArg (fun c : (nerve F.Elements).obj n ↦ c.left) e
    change F.elementsMk d x = F.elementsMk d y at hh
    injection hh
  · intro y
    let e := a y
    have he : e ⋙ Functor.Elements.π F = (Functor.const (Fin (n.unop.len + 1))).obj d := by
      have t := ConcreteCategory.congr_hom hp.w y
      change e ⋙ Functor.Elements.π F = q.app n (b y) at t
      exact t.trans (vertexInBase_app d n (b y))
    have hobj : e.left.obj = d := congrArg (fun c : (nerve D).obj n ↦ c.left) he
    let x := F.map (eqToHom hobj) e.left.val
    refine ⟨x, Types.ext_of_isPullback hp ?_ ?_⟩
    · change a (f.app n x) = e
      rw [first]
      exact elementsString_eq_of_left F _ _ he.symm
        (Functor.Elements.ext _ _ hobj rfl).symm
    · apply SSet.stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      apply OrderHom.ext
      funext i
      exact Subsingleton.elim (α := Fin 1) _ _

theorem coherentDiscreteStageComparison :
    HomotopyColimitSpec.coherentDiscreteStageComparison.{u} := by
  intro h D _ F d
  have : IsIso (discreteStageLift h F d) := discreteStageLift_isIso h F d
  exact ⟨asIso (discreteStageLift h F d), pullback.lift_fst _ _ _⟩

private def discreteConstantSpace (A : Type u) : SimplicialObject TopCat.{u} :=
  discreteSimplicialSpace ((Functor.const SimplexCategoryᵒᵖ).obj A)

private def constantRealizationProjection (T : TopCat.{u}) :
    realizeSimplicialSpaceFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj T) ⟶ T :=
  coend.desc (F := HomotopyColimitSpec.realizationIntegrand ((Functor.const SimplexCategoryᵒᵖ).obj T))
    (fun n ↦ TopCat.ofHom
      (X := TopCat.of (T × SimplexCategory.toTop.{u}.obj n))
      (Y := T) ContinuousMap.fst) (fun _ _ _ ↦ rfl)

private def constantRealizationIso (T : TopCat.{u}) :
    T ≅ realizeSimplicialSpaceFunctor.obj ((Functor.const SimplexCategoryᵒᵖ).obj T) where
  hom := realizedStageInclusion ((Functor.const SimplexCategoryᵒᵖ).obj T) ⦋0⦌
  inv := constantRealizationProjection T
  hom_inv_id := by
    let Z := (Functor.const SimplexCategoryᵒᵖ).obj T
    let i : T ⟶ TopCat.of (Z.obj (op ⦋0⦌) × SimplexCategory.toTop.{u}.obj ⦋0⦌) :=
      TopCat.ofHom (X := T)
        (Y := TopCat.of (Z.obj (op ⦋0⦌) × SimplexCategory.toTop.{u}.obj ⦋0⦌))
        ((ContinuousMap.id (T)).prodMk
          (ContinuousMap.const (T) (HomotopyColimitSpec.simplexFirstVertex ⦋0⦌)))
    change (i ≫ coend.ι (HomotopyColimitSpec.realizationIntegrand Z) ⦋0⦌) ≫
      constantRealizationProjection T = 𝟙 _
    unfold constantRealizationProjection
    rw [Category.assoc, coend.ι_desc]
    rfl
  inv_hom_id := by
    apply coend.hom_ext
    intro n
    change (coend.ι _ n) ≫ constantRealizationProjection T ≫
      realizedStageInclusion ((Functor.const SimplexCategoryᵒᵖ).obj T) ⦋0⦌ =
        realizationInclusion ((Functor.const SimplexCategoryᵒᵖ).obj T) n ≫ 𝟙 _
    unfold constantRealizationProjection
    rw [coend.ι_desc_assoc, Category.comp_id]
    ext ⟨x, t⟩ : 1
    let k := n.const ⦋0⦌ 0
    let Z := (Functor.const SimplexCategoryᵒᵖ).obj T
    have hh := ConcreteCategory.congr_hom
      (coend.condition (HomotopyColimitSpec.realizationIntegrand Z) k) (x, t)
    change realizationInclusion Z n (x, t) =
      realizationInclusion Z ⦋0⦌ (x, SimplexCategory.toTop.map k t) at hh
    exact (congrArg (fun t₀ : SimplexCategory.toTop.{u}.obj ⦋0⦌ ↦
      realizationInclusion Z ⦋0⦌ (x, t₀)) (Subsingleton.elim _ _)).trans hh.symm

private def discreteConstantIso (A : Type u) :
    TopCat.discrete.obj A ≅ realizeSimplicialSpaceFunctor.obj (discreteConstantSpace A) :=
  constantRealizationIso (TopCat.discrete.obj A)

private def discreteConstantRealizationIso (A : Type u) :
    TopCat.discrete.obj A ≅ realization.obj ((Functor.const SimplexCategoryᵒᵖ).obj A) :=
  discreteConstantIso A ≪≫ discreteRealizationIso _

private theorem discreteConstantRealizationIso_hom (A : Type u) (x : A) :
    (discreteConstantRealizationIso A).hom x =
      vertex (X := (Functor.const SimplexCategoryᵒᵖ).obj A) x := by
  let Z : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let t := HomotopyColimitSpec.simplexFirstVertex.{u} ⦋0⦌
  have h := (discreteRealizationCoconeIsColimit Z).fac (realizationCocone Z)
    (op (Z.elementsMk (op ⦋0⦌) x))
  change (HomotopyColimitSpec.discreteSimplexEntry (X := Z) x) ≫ realizationInclusion
    (discreteSimplicialSpace Z) ⦋0⦌ ≫ (discreteRealizationIso Z).hom = simplexMap (X := Z) x at h
  apply (ConcreteCategory.congr_hom h t).trans
  let a : |(Δ[0] : SSet.{u})| := SSet.toTopSimplex.inv.app ⦋0⦌ t
  exact congrArg (fun z : |(Δ[0] : SSet.{u})| ↦ realization.map ((SSet.yonedaEquiv (X := Z) (n := ⦋0⦌)).symm x) z) (Subsingleton.elim (α := |(Δ[0] : SSet.{u})|) a default)

theorem coherentDiscreteComparison_onStages :
    HomotopyColimitSpec.coherentDiscreteComparisonOnStages.{u} := by
  intro h D _ F
  have hcmp : HomotopyColimitSpec.discreteDiagramComparison.{u,u,u} := @discreteDiagramComparison.{u,u,u}
  unfold HomotopyColimitSpec.discreteDiagramComparison at hcmp
  obtain ⟨e, he⟩ := @hcmp D _
  choose s hs using (fun d : D ↦ coherentDiscreteStageComparison h F d)
  refine ⟨e.app F, fun d ↦ discreteConstantRealizationIso _ ≪≫ realization.mapIso (s d), ?_⟩
  intro d
  ext x : 1
  let U := coherentElements h F
  let v : (nerve D).obj (op ⦋0⦌) := ComposableArrows.mk₀ d
  let Z : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj (F.obj d)
  let p := pullback.fst U.obj.hom (SSet.yonedaEquiv.symm v)
  change realization.map p
      (realization.map (s d).hom ((discreteConstantRealizationIso (F.obj d)).hom x)) =
    e.hom.app F (homotopyColimitInclusion.{u,u,u} (F ⋙ TopCat.discrete) d x)
  rw [he, discreteConstantRealizationIso_hom, vertexNaturality, vertexNaturality]
  have hh := congrArg (fun k : Z ⟶ nerve F.Elements ↦ k.app (op ⦋0⦌) x) (hs d)
  exact congrArg (vertex (X := nerve F.Elements)) hh

end DiscreteCoherentStages

section InitialObject

set_option backward.isDefEq.respectTransparency false

open Convexity
open scoped unitInterval

variable {D : Type u} [Category.{v} D] {d : D}

private def addInitial {n : SimplexCategory} (hd : IsInitial d)
    (c : (nerve D).obj (op n)) : (nerve D).obj (op ⦋n.len + 1⦌) where
  obj := Fin.cases d c.obj
  map {i j} f := by
    cases i using Fin.cases
    · exact hd.to _
    · rename_i i
      cases j using Fin.cases
      · exact (not_lt_of_ge (leOfHom f) (Fin.succ_pos i)).elim
      · exact c.map (homOfLE (Fin.succ_le_succ_iff.mp (leOfHom f)))
  map_id i := by
    cases i using Fin.cases
    · exact hd.hom_ext _ _
    · exact c.map_id _
  map_comp {i j k} f g := by
    cases i using Fin.cases
    · exact hd.hom_ext _ _
    · rename_i i
      cases j using Fin.cases
      · exact (not_lt_of_ge (leOfHom f) (Fin.succ_pos i)).elim
      · rename_i j
        cases k using Fin.cases
        · exact (not_lt_of_ge (leOfHom g) (Fin.succ_pos j)).elim
        · exact c.map_comp _ _

private def addZero {m n : SimplexCategory} (f : m ⟶ n) : ⦋m.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  SimplexCategory.Hom.mk
    ⟨Fin.cases 0 (Fin.succ ∘ f.toOrderHom), by
      intro i j h
      cases i using Fin.cases
      · exact Fin.zero_le _
      · rename_i i
        cases j using Fin.cases
        · exact (not_lt_of_ge h (Fin.succ_pos i)).elim
        · exact Fin.succ_le_succ_iff.mpr
            (f.toOrderHom.monotone (Fin.succ_le_succ_iff.mp h))⟩

private theorem addInitial_map {m n : SimplexCategory} (hd : IsInitial d) (f : m ⟶ n)
    (c : (nerve D).obj (op n)) :
    (nerve D).map (addZero f).op (addInitial hd c) =
      addInitial hd ((nerve D).map f.op c) := by
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) ?_
  · cases i using Fin.cases <;> rfl
  · intro i j g
    cases i using Fin.cases
    · exact hd.hom_ext _ _
    · rename_i i
      cases j using Fin.cases
      · exact (not_lt_of_ge (leOfHom g) (Fin.succ_pos i)).elim
      · simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl

private theorem addInitial_skipZero {n : SimplexCategory} (hd : IsInitial d)
    (c : (nerve D).obj (op n)) :
    (nerve D).map (SimplexCategory.δ (0 : Fin (n.len + 2))).op (addInitial hd c) = c := by
  refine CategoryTheory.Functor.ext (fun i ↦ rfl) ?_
  intro i j f
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem addInitial_firstVertex {n : SimplexCategory} (hd : IsInitial d)
    (c : (nerve D).obj (op n)) :
    (nerve D).map ((⦋0⦌).const ⦋n.len + 1⦌ 0).op (addInitial hd c) =
      ComposableArrows.mk₀ d :=
  ComposableArrows.ext₀ rfl

private def simplexContraction {k : ℕ} (t : unitInterval) (p : StdSimplex ℝ (Fin (k + 1))) :
    StdSimplex ℝ (Fin (k + 1)) :=
  convexCombPair (R := ℝ) (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _)
    (by simp) p (StdSimplex.single 0)

private theorem simplexContraction_zero {k : ℕ} (p : StdSimplex ℝ (Fin (k + 1))) :
    simplexContraction 0 p = p := by
  simp [simplexContraction]

private theorem simplexContraction_one {k : ℕ} (p : StdSimplex ℝ (Fin (k + 1))) :
    simplexContraction 1 p = StdSimplex.single 0 := by
  simp [simplexContraction]

private theorem simplexContraction_continuous (k : ℕ) :
    Continuous (fun p : unitInterval × StdSimplex ℝ (Fin (k + 1)) ↦
      simplexContraction p.1 p.2) := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  simp only [Function.comp_def, simplexContraction, unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)).add
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)

private def coneCoordinates {n : SimplexCategory} (t : unitInterval)
    (p : SimplexCategory.toTop.{u}.obj n) : SimplexCategory.toTop.{u}.obj ⦋n.len + 1⦌ :=
  ULift.up (simplexContraction t (StdSimplex.map Fin.succ p.down))

private theorem coneCoordinates_continuous (n : SimplexCategory) :
    Continuous (fun p : SimplexCategory.toTop.{u}.obj n × unitInterval ↦
      coneCoordinates p.2 p.1) := by
  let A := StdSimplex ℝ (Fin (n.len + 1))
  let B := StdSimplex ℝ (Fin (n.len + 2))
  let f : ULift.{u} A × unitInterval → unitInterval × B :=
    fun p ↦ (p.2, StdSimplex.map Fin.succ p.1.down)
  have hf : Continuous f :=
    continuous_snd.prodMk ((StdSimplex.continuous_map ℝ Fin.succ).comp
      (continuous_uliftDown.comp continuous_fst))
  change Continuous (fun p : ULift.{u} A × unitInterval ↦
    ULift.up (simplexContraction (f p).1 (f p).2) : _ → ULift.{u} B)
  exact continuous_uliftUp.comp ((simplexContraction_continuous (n.len + 1)).comp hf)

private theorem coneCoordinates_zero {n : SimplexCategory} (p : SimplexCategory.toTop.{u}.obj n) :
    coneCoordinates 0 p = SimplexCategory.toTop.map (SimplexCategory.δ (0 : Fin (n.len + 2))) p := by
  exact congrArg ULift.up (simplexContraction_zero (StdSimplex.map Fin.succ p.down))

private theorem coneCoordinates_one {n : SimplexCategory} (p : SimplexCategory.toTop.{u}.obj n)
    (q : SimplexCategory.toTop.{u}.obj ⦋0⦌) :
    coneCoordinates 1 p = SimplexCategory.toTop.map ((⦋0⦌).const ⦋n.len + 1⦌ 0) q := by
  have hq : q = ⟨StdSimplex.single 0⟩ := Subsingleton.elim _ _
  subst q
  apply ULift.ext
  change simplexContraction 1 (StdSimplex.map Fin.succ p.down) =
    (StdSimplex.single (R := ℝ) 0).map ((⦋0⦌).const ⦋n.len + 1⦌ 0).toOrderHom
  rw [simplexContraction_one, StdSimplex.map_single]
  rfl

private theorem coneCoordinates_map {m n : SimplexCategory} (f : m ⟶ n)
    (t : unitInterval) (p : SimplexCategory.toTop.{u}.obj m) :
    SimplexCategory.toTop.map (addZero f) (coneCoordinates t p) =
      coneCoordinates t (SimplexCategory.toTop.map f p) := by
  apply ULift.ext
  change (convexCombPair (R := ℝ) (unitInterval.symm t) t _ _ _
    (p.down.map Fin.succ) (StdSimplex.single 0)).map (addZero f).toOrderHom = _
  rw [(StdSimplex.isAffineMap_map ℝ (addZero f).toOrderHom).map_convexCombPair,
    StdSimplex.map_map, StdSimplex.map_single]
  change convexCombPair (R := ℝ) (unitInterval.symm t) t _ _ _
    (p.down.map ((addZero f).toOrderHom ∘ Fin.succ)) (StdSimplex.single 0) =
    convexCombPair (R := ℝ) (unitInterval.symm t) t _ _ _
      ((p.down.map f.toOrderHom).map Fin.succ) (StdSimplex.single 0)
  rw [StdSimplex.map_map]
  rfl

private def initialContractionOnSimplex (hd : IsInitial d) {n : SimplexCategory}
    (c : (nerve D).obj (op n)) :
    SimplexCategory.toTop.obj n ⟶ TopCat.of C(unitInterval, realization.obj (nerve D)) :=
  TopCat.ofHom (ContinuousMap.curry
    ⟨fun p ↦ simplexMap (addInitial hd c) (coneCoordinates.{max u v} p.2 p.1),
      (simplexMap (addInitial hd c)).hom.continuous.comp (coneCoordinates_continuous.{max u v} n)⟩)

private def initialContractionCocone (hd : IsInitial d) : Cocone (simplexDiagram (nerve D)) where
  pt := TopCat.of C(unitInterval, realization.obj (nerve D))
  ι :=
    { app j := initialContractionOnSimplex hd j.unop.val
      naturality j k f := by
        ext p : 1
        apply ContinuousMap.ext
        intro t
        let g := f.unop.hom.unop
        let c := k.unop.val
        change simplexMap (addInitial hd c)
            (coneCoordinates.{max u v} t (SimplexCategory.toTop.map g p)) =
          simplexMap (addInitial hd j.unop.val) (coneCoordinates.{max u v} t p)
        rw [← coneCoordinates_map]
        have h := congrArg (fun k : SimplexCategory.toTop.obj ⦋(unop j.unop.obj).len + 1⦌ ⟶
            realization.obj (nerve D) ↦ k (coneCoordinates.{max u v} t p))
          (simplexOperators (addZero g) (addInitial hd c))
        change simplexMap (addInitial hd c)
            (SimplexCategory.toTop.map (addZero g) (coneCoordinates.{max u v} t p)) =
          simplexMap ((nerve D).map (addZero g).op (addInitial hd c))
            (coneCoordinates.{max u v} t p) at h
        have hval : (nerve D).map g.op c = j.unop.val := f.unop.map_val
        rw [addInitial_map, hval] at h
        exact h }

private def initialContractionMap (hd : IsInitial d) :
    realization.obj (nerve D) ⟶ TopCat.of C(unitInterval, realization.obj (nerve D)) :=
  (realizationCoconeIsColimit (nerve D)).desc (initialContractionCocone hd)

private theorem initialContractionMap_apply (hd : IsInitial d) {n : SimplexCategory}
    (c : (nerve D).obj (op n)) (p : SimplexCategory.toTop.obj n) (t : unitInterval) :
    initialContractionMap hd (simplexMap c p) t =
      simplexMap (addInitial hd c) (coneCoordinates.{max u v} t p) :=
  congrArg (fun f : SimplexCategory.toTop.obj n ⟶
      TopCat.of C(unitInterval, realization.obj (nerve D)) ↦ f p t)
    ((realizationCoconeIsColimit (nerve D)).fac (initialContractionCocone hd)
      (op ((nerve D).elementsMk (op n) c)))

private theorem everyRealizationPoint {S : SSet.{u}} (x : realization.obj S) :
    ∃ (n : SimplexCategory) (a : S.obj (op n)) (p : SimplexCategory.toTop.obj n),
      simplexMap a p = x := by
  have h := isColimitOfPreserves (forget TopCat) (realizationCoconeIsColimit S)
  obtain ⟨j, p, hp⟩ := Types.jointly_surjective_of_isColimit h x
  exact ⟨j.unop.obj.unop, j.unop.val, p, hp⟩

private theorem classifyingSpace_contractible_of_initial (hd : IsInitial d) :
    ContractibleSpace (realization.obj (nerve D)) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  refine ⟨classifyingVertex d, ⟨{
    toContinuousMap := (initialContractionMap hd).hom.uncurry.comp ContinuousMap.prodSwap
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    obtain ⟨n, a, p, rfl⟩ := everyRealizationPoint x
    change initialContractionMap hd (simplexMap a p) 0 = simplexMap a p
    rw [initialContractionMap_apply, coneCoordinates_zero]
    have h := simplexOperators (SimplexCategory.δ (0 : Fin (n.len + 2))) (addInitial hd a)
    rw [addInitial_skipZero] at h
    exact congrArg (fun f : SimplexCategory.toTop.obj n ⟶ realization.obj (nerve D) ↦ f p) h
  · intro x
    obtain ⟨n, a, p, rfl⟩ := everyRealizationPoint x
    change initialContractionMap hd (simplexMap a p) 1 = classifyingVertex d
    let q : SimplexCategory.toTop.{max u v}.obj ⦋0⦌ := ⟨StdSimplex.single 0⟩
    rw [initialContractionMap_apply, coneCoordinates_one p q]
    have h := simplexOperators ((⦋0⦌).const ⦋n.len + 1⦌ 0) (addInitial hd a)
    rw [addInitial_firstVertex] at h
    let a₀ : (nerve D).obj (op ⦋0⦌) := ComposableArrows.mk₀ d
    refine (congrArg (fun f : SimplexCategory.toTop.obj ⦋0⦌ ⟶ realization.obj (nerve D) ↦ f q) h).trans ?_
    change realization.map (SSet.yonedaEquiv.symm a₀) (SSet.toTopSimplex.inv.app ⦋0⦌ q) =
      realization.map (SSet.yonedaEquiv.symm a₀) (default : |(Δ[0] : SSet.{max u v})|)
    exact congrArg (fun p : |(Δ[0] : SSet.{max u v})| ↦ realization.map (SSet.yonedaEquiv.symm a₀) p)
      (Subsingleton.elim (α := |(Δ[0] : SSet.{max u v})|) _ _)

private theorem topologicalSimplex_contractible (n : SimplexCategory) :
    ContractibleSpace (StdSimplex ℝ (Fin (n.len + 1))) := by
  apply (contractible_iff_id_nullhomotopic _).mpr
  exact ⟨StdSimplex.single 0, ⟨{
    toContinuousMap := ⟨fun p ↦ simplexContraction p.1 p.2, simplexContraction_continuous n.len⟩
    map_zero_left := simplexContraction_zero
    map_one_left := simplexContraction_one }⟩⟩

private def representableElementsInitial (n : SimplexCategory) :
    IsInitial ((SSet.stdSimplex.{u}.obj n).elementsMk (op n) (SSet.stdSimplex.objEquiv.symm (𝟙 n))) := by
  let F := SSet.stdSimplex.{u}.obj n
  refine IsInitial.ofUniqueHom (fun a ↦ Functor.Elements.homMk
    (SSet.stdSimplex.objEquiv a.val).op ?_) ?_
  · change F.map (SSet.stdSimplex.objEquiv _).op (SSet.stdSimplex.objEquiv.symm (𝟙 n)) = _
    rw [SSet.stdSimplex.map_objEquiv_symm]
    change SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a.val ≫ 𝟙 n) = a.val
    rw [Category.comp_id, Equiv.symm_apply_apply]
  · intro a f
    apply Functor.Elements.hom_ext
    have h := f.map_val
    change F.map f.hom (SSet.stdSimplex.objEquiv.symm (𝟙 n)) = a.val at h
    rw [SSet.stdSimplex.map_objEquiv_symm, Category.comp_id] at h
    exact Quiver.Hom.unop_inj (SSet.stdSimplex.objEquiv.symm.injective (h.trans
      (SSet.stdSimplex.objEquiv.symm_apply_apply a.val).symm))

private theorem homotopyEquiv_of_contractible {A B : TopCat.{u}} [ContractibleSpace A]
    [ContractibleSpace B] (f : C(A, B)) :
    ∃ e : ContinuousMap.HomotopyEquiv A B, e.toFun = f := by
  obtain ⟨a, ha⟩ := id_nullhomotopic A
  obtain ⟨b, hb⟩ := id_nullhomotopic B
  refine ⟨{ toFun := f
            invFun := ContinuousMap.const B a
            left_inv := ha.symm
            right_inv := ?_ }, rfl⟩
  have h := hb.comp (ContinuousMap.Homotopic.refl (ContinuousMap.const B (f a)))
  exact h.trans hb.symm

/-- Both weights in the comparison on a representable are contractible. -/
theorem simplicialComparison_onRepresentables :
    HomotopyColimitSpec.simplicialComparisonOnRepresentables.{u} := by
  intro n
  let F := SSet.stdSimplex.{u}.obj n
  let X := discreteSimplicialSpace F
  have hA : ContractibleSpace (realization.obj (nerve F.Elements)) :=
    classifyingSpace_contractible_of_initial (representableElementsInitial n)
  let : ContractibleSpace (homotopyColimit.{u,0,0}.obj X) :=
    (TopCat.homeoOfIso (discreteDiagramIso.{u,0,0} F)).contractibleSpace_iff.mpr hA
  have hB : ContractibleSpace (realization.obj F) :=
    (SimplexCategory.toTopHomeo n).contractibleSpace_iff.mpr (topologicalSimplex_contractible n)
  let : ContractibleSpace (realizeSimplicialSpaceFunctor.obj X) :=
    (TopCat.homeoOfIso (discreteRealizationIso F)).contractibleSpace_iff.mpr hB
  exact homotopyEquiv_of_contractible (simplicialHomotopyColimitComparison X).hom

end InitialObject

section TerminalContraction

set_option backward.isDefEq.respectTransparency false

open Convexity

private def reverseFin (n : ℕ) : Fin n ⥤ (Fin n)ᵒᵖ where
  obj := fun i ↦ op i.rev
  map f := (homOfLE (Fin.rev_le_rev.mpr (leOfHom f))).op

private def reverseNerveString {D : Type u} [Category.{v} D] {n : SimplexCategory}
    (c : (nerve D).obj (op n)) : (nerve Dᵒᵖ).obj (op n) :=
  reverseFin (n.len + 1) ⋙ c.op

private theorem reverseNerveString_map {D : Type u} [Category.{v} D] {m n : SimplexCategory}
    (g : m ⟶ n) (c : (nerve D).obj (op n)) :
    reverseNerveString ((nerve D).map g.op c) =
      (nerve Dᵒᵖ).map (SimplexCategory.rev.map g).op (reverseNerveString c) := by
  let a := (SimplexCategory.toCat.map g).toFunctor
  let b := (SimplexCategory.toCat.map (SimplexCategory.rev.map g)).toFunctor
  change (reverseFin (m.len + 1) ⋙ a.op) ⋙ c.op = (b ⋙ reverseFin (n.len + 1)) ⋙ c.op
  apply congrArg (fun f ↦ f ⋙ c.op)
  refine CategoryTheory.Functor.ext (fun i ↦ ?_) ?_
  · change op (g.toOrderHom i.rev) = op ((g.toOrderHom i.rev).rev.rev)
    rw [Fin.rev_rev]
  · intro i j f
    apply Quiver.Hom.unop_inj
    exact Subsingleton.elim (α := g.toOrderHom j.rev ⟶ g.toOrderHom i.rev) _ _

private def reverseSimplexCoordinates (n : SimplexCategory) :
    SimplexCategory.toTop.{u}.obj n ⟶ SimplexCategory.toTop.{u}.obj n :=
  TopCat.ofHom ⟨fun p ↦ ULift.up (p.down.map Fin.rev),
    continuous_uliftUp.comp ((StdSimplex.continuous_map ℝ Fin.rev).comp continuous_uliftDown)⟩

private theorem reverseCoordinates_naturality {m n : SimplexCategory} (f : m ⟶ n)
    (p : SimplexCategory.toTop.{u}.obj m) :
    reverseSimplexCoordinates n (SimplexCategory.toTop.map f p) =
      SimplexCategory.toTop.map (SimplexCategory.rev.map f) (reverseSimplexCoordinates m p) := by
  apply ULift.ext
  change (p.down.map f.toOrderHom).map Fin.rev =
    (p.down.map Fin.rev).map (SimplexCategory.rev.map f).toOrderHom
  simp only [StdSimplex.map_map]
  congr 1
  funext i
  simp

private def reverseNerveCocone (D : Type u) [Category.{v} D] : Cocone (simplexDiagram (nerve D)) where
  pt := realization.obj (nerve Dᵒᵖ)
  ι := {
    app j := reverseSimplexCoordinates j.unop.obj.unop ≫ simplexMap (reverseNerveString j.unop.val)
    naturality j k f := by
      ext t : 1
      let g := f.unop.hom.unop
      let c := k.unop.val
      have hv : (nerve D).map g.op c = j.unop.val := f.unop.map_val
      have h := simplexOperators (SimplexCategory.rev.map g) (reverseNerveString c)
      have hh := ConcreteCategory.congr_hom h (reverseSimplexCoordinates _ t)
      change simplexMap (reverseNerveString c)
          (reverseSimplexCoordinates _ (SimplexCategory.toTop.map g t)) =
        simplexMap (reverseNerveString j.unop.val) (reverseSimplexCoordinates _ t)
      rw [reverseCoordinates_naturality]
      rw [← reverseNerveString_map, hv] at hh
      exact hh }

private def reverseClassifyingMap (D : Type u) [Category.{v} D] :
    realization.obj (nerve D) ⟶ realization.obj (nerve Dᵒᵖ) :=
  (realizationCoconeIsColimit (nerve D)).desc (reverseNerveCocone D)

private theorem reverseClassifyingMap_apply {D : Type u} [Category.{v} D] {n : SimplexCategory}
    (c : (nerve D).obj (op n)) (t : SimplexCategory.toTop.obj n) :
    reverseClassifyingMap D (simplexMap c t) =
      simplexMap (reverseNerveString c) (reverseSimplexCoordinates n t) :=
  ConcreteCategory.congr_hom ((realizationCoconeIsColimit (nerve D)).fac
    (reverseNerveCocone D) (op ((nerve D).elementsMk (op n) c))) t

private theorem reverseClassifyingMap_retract (D : Type u) [Category.{v} D] :
    reverseClassifyingMap D ≫ reverseClassifyingMap Dᵒᵖ ≫
      realization.map (nerveMap (unopUnop D)) = 𝟙 _ := by
  ext x : 1
  obtain ⟨n, c, t, rfl⟩ := everyRealizationPoint x
  change realization.map (nerveMap (unopUnop D))
      (reverseClassifyingMap Dᵒᵖ (reverseClassifyingMap D (simplexMap c t))) = simplexMap c t
  rw [reverseClassifyingMap_apply, reverseClassifyingMap_apply]
  have h := ConcreteCategory.congr_hom
    (simplexMapNaturality (nerveMap (unopUnop D)) (reverseNerveString (reverseNerveString c)))
    (reverseSimplexCoordinates n (reverseSimplexCoordinates n t))
  refine h.trans ?_
  have ht : reverseSimplexCoordinates n (reverseSimplexCoordinates n t) = t := by
    apply ULift.ext
    change (t.down.map Fin.rev).map Fin.rev = t.down
    simp only [StdSimplex.map_map, Fin.rev_rev]
    exact StdSimplex.map_id _
  have hc : (nerveMap (unopUnop D)).app (op n) (reverseNerveString (reverseNerveString c)) = c := by
    let r := reverseFin (n.len + 1)
    have hId : r ⋙ r.op ⋙ unopUnop (Fin (n.len + 1)) = 𝟭 _ := by
      refine CategoryTheory.Functor.ext (fun i ↦ Fin.rev_rev i) (fun i j _ ↦
        Subsingleton.elim (α := i.rev.rev ⟶ j.rev.rev) _ _)
    change (r ⋙ r.op ⋙ unopUnop (Fin (n.len + 1))) ⋙ c = c
    rw [hId, CategoryTheory.Functor.id_comp]
  exact congrArg₂ (fun (a : (nerve D).obj (op n)) (p : SimplexCategory.toTop.obj n) ↦ simplexMap a p)
    hc ht

private theorem classifyingSpace_contractible_of_terminal {D : Type u} [Category.{v} D]
    {d : D} (hd : IsTerminal d) : ContractibleSpace (realization.obj (nerve D)) := by
  let A : TopCat.{max u v} := realization.obj (nerve D)
  let B : TopCat.{max u v} := realization.obj (nerve Dᵒᵖ)
  let f : A ⟶ B := reverseClassifyingMap D
  let g : B ⟶ A := reverseClassifyingMap Dᵒᵖ ≫ realization.map (nerveMap (unopUnop D))
  have hgf : g.hom.comp f.hom = ContinuousMap.id A :=
    congrArg TopCat.Hom.hom (reverseClassifyingMap_retract D)
  let : ContractibleSpace B := classifyingSpace_contractible_of_initial hd.op
  obtain ⟨p, hp⟩ := id_nullhomotopic B
  apply (contractible_iff_id_nullhomotopic A).mpr
  refine ⟨g p, ?_⟩
  have h := (ContinuousMap.Homotopic.refl g.hom).comp (hp.comp (ContinuousMap.Homotopic.refl f.hom))
  change (g.hom.comp f.hom).Homotopic (ContinuousMap.const A (g p)) at h
  simpa only [hgf] using h

end TerminalContraction

section SimplicialSetReplacement

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (replacementSetSummand replacementSetOperator replacementSetMap
  initialArrow realizeDegrees stageEntry)

variable {J : Type v} [Category.{w} J]

abbrev simplicialSetReplacement := @HomotopyColimitSpec.simplicialSetReplacement.{u,v,w}
abbrev replacementSetFunctor := @HomotopyColimitSpec.replacementSetFunctor.{u,v,w}

private def realizedReplacementDegreeIso (X : J ⥤ SSet.{max u v w}) (n : SimplexCategoryᵒᵖ) :
    replacementDegree.{u,v,w} (X ⋙ realization) n ≅
      realization.obj ((simplicialSetReplacement.{u,v,w} X).obj n) :=
  (TopCat.sigmaIsoSigma.{max v w,u} (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left))).symm ≪≫
    (PreservesCoproduct.iso realization (replacementSetSummand.{u,v,w} X n)).symm

private theorem realizedReplacementDegreeIso_ι (X : J ⥤ SSet.{max u v w}) {n : SimplexCategoryᵒᵖ}
    (c : (nerve J).obj n) :
    TopCat.sigmaι.{max v w,u} (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left)) c ≫
      (realizedReplacementDegreeIso.{u,v,w} X n).hom =
    realization.map (Sigma.ι (replacementSetSummand.{u,v,w} X n) c) := by
  simp only [realizedReplacementDegreeIso, Iso.trans_hom, Iso.symm_hom,
    ← TopCat.sigmaIsoSigma_hom_ι, Category.assoc, Iso.hom_inv_id_assoc,
    PreservesCoproduct.inv_hom, ι_comp_sigmaComparison]

private def realizedReplacementSimplicialIso (X : J ⥤ SSet.{max u v w}) :
    simplicialReplacement.{u,v,w} (X ⋙ realization) ≅
      (realizeDegrees.{max u v w}).obj (simplicialSetReplacement.{u,v,w} X) :=
  NatIso.ofComponents (realizedReplacementDegreeIso.{u,v,w} X) (by
    intro n m f
    apply (TopCat.sigmaCofanIsColimit.{max v w,u}
      (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left))).hom_ext
    rintro ⟨c⟩
    let i := TopCat.sigmaι.{max v w,u} (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left)) c
    let j := TopCat.sigmaι.{max v w,u} (fun c : (nerve J).obj m ↦ realization.obj (X.obj c.left))
      ((nerve J).map f c)
    have he : i ≫ replacementOperator.{u,v,w} (X ⋙ realization) f =
      realization.map (X.map (initialArrow f c)) ≫ j := rfl
    change i ≫ replacementOperator.{u,v,w} (X ⋙ realization) f ≫
      (realizedReplacementDegreeIso.{u,v,w} X m).hom =
      i ≫ (realizedReplacementDegreeIso.{u,v,w} X n).hom ≫
        realization.map (replacementSetOperator.{u,v,w} X f)
    rw [← Category.assoc i, he, Category.assoc, realizedReplacementDegreeIso_ι,
      ← Category.assoc i, realizedReplacementDegreeIso_ι, ← realization.map_comp,
      ← realization.map_comp]
    congr 1
    simp only [replacementSetOperator, Sigma.ι_comp_desc])

private theorem realizedReplacementSimplicialIso_naturality
    {X Y : J ⥤ SSet.{max u v w}} (α : X ⟶ Y) :
    HomotopyColimitSpec.replacementMap.{u,v,w} (Functor.whiskerRight α realization) ≫
        (realizedReplacementSimplicialIso.{u,v,w} Y).hom =
      (realizedReplacementSimplicialIso.{u,v,w} X).hom ≫
        Functor.whiskerRight (replacementSetMap.{u,v,w} α) realization := by
  ext n : 1
  apply (TopCat.sigmaCofanIsColimit.{max v w,u}
    (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left))).hom_ext
  rintro ⟨c⟩
  let i := TopCat.sigmaι.{max v w,u} (fun c : (nerve J).obj n ↦ realization.obj (X.obj c.left)) c
  let j := TopCat.sigmaι.{max v w,u} (fun c : (nerve J).obj n ↦ realization.obj (Y.obj c.left)) c
  let β := HomotopyColimitSpec.replacementMap.{u,v,w} (Functor.whiskerRight α realization)
  have he : i ≫ β.app n = realization.map (α.app c.left) ≫ j := rfl
  change i ≫ β.app n ≫ (realizedReplacementDegreeIso.{u,v,w} Y n).hom =
    i ≫ (realizedReplacementDegreeIso.{u,v,w} X n).hom ≫
      realization.map ((replacementSetMap.{u,v,w} α).app n)
  rw [← Category.assoc i, he, Category.assoc, realizedReplacementDegreeIso_ι,
    ← Category.assoc i, realizedReplacementDegreeIso_ι, ← realization.map_comp,
    ← realization.map_comp]
  congr 1
  simp only [replacementSetMap, Sigma.ι_comp_desc]

private def realizedReplacementIso (X : J ⥤ SSet.{max u v w}) :
    homotopyColimit.{u,v,w}.obj (X ⋙ realization) ≅
      realizeSimplicialSpaceFunctor.obj ((realizeDegrees.{max u v w}).obj (simplicialSetReplacement.{u,v,w} X)) :=
  realizeSimplicialSpaceFunctor.mapIso (realizedReplacementSimplicialIso.{u,v,w} X)

private def realizedReplacementNaturalIso :
    ((Functor.whiskeringRight J _ _).obj realization) ⋙ homotopyColimit.{u,v,w} ≅
      replacementSetFunctor.{u,v,w} ⋙ realizeDegrees.{max u v w} ⋙ realizeSimplicialSpaceFunctor :=
  NatIso.ofComponents (realizedReplacementIso.{u,v,w}) (by
    intro X Y α
    change realizeSimplicialSpaceFunctor.map (HomotopyColimitSpec.replacementMap.{u,v,w}
          (Functor.whiskerRight α realization)) ≫
        realizeSimplicialSpaceFunctor.map (realizedReplacementSimplicialIso.{u,v,w} Y).hom =
        realizeSimplicialSpaceFunctor.map (realizedReplacementSimplicialIso.{u,v,w} X).hom ≫
          realizeSimplicialSpaceFunctor.map (Functor.whiskerRight (replacementSetMap.{u,v,w} α) realization)
    rw [← realizeSimplicialSpaceFunctor.map_comp, ← realizeSimplicialSpaceFunctor.map_comp,
      realizedReplacementSimplicialIso_naturality])

/-- Vertical realization of the bisimplicial replacement, followed by
horizontal realization, gives the strict homotopy colimit. -/
theorem realizedReplacementComparison :
    HomotopyColimitSpec.realizedReplacementComparison.{u,v,w} := by
  intro J _
  refine ⟨realizedReplacementNaturalIso.{u,v,w}, ?_⟩
  intro X j x
  let R := simplicialReplacement.{u,v,w} (X ⋙ realization)
  let T := (realizeDegrees.{max u v w}).obj (simplicialSetReplacement.{u,v,w} X)
  let f : R ⟶ T := (realizedReplacementSimplicialIso.{u,v,w} X).hom
  let p := stageEntry.{u,v,w} (X ⋙ realization) j x
  change (realizationInclusion R ⦋0⦌ ≫ realizeSimplicialSpaceFunctor.map f) p = _
  rw [HomotopyColimitSpec.realizationInclusion_naturality]
  have h := ConcreteCategory.congr_hom
    (realizedReplacementDegreeIso_ι.{u,v,w} X (n := op ⦋0⦌) (ComposableArrows.mk₀ j)) x
  change f.app (op ⦋0⦌) p.1 =
    realization.map (Sigma.ι (replacementSetSummand.{u,v,w} X (op ⦋0⦌))
      (ComposableArrows.mk₀ j)) x at h
  exact congrArg (fun a : T.obj (op ⦋0⦌) ↦ realizationInclusion T ⦋0⦌ (a, p.2)) h

end SimplicialSetReplacement

section FirstVertex

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (firstVertexSetComparison replacementSetSummand realizeDegrees
  firstVertexSimplex realizationIntegrand simplicialComparisonComponent)

theorem simplicialComparison_factorsThroughFirstVertex :
    HomotopyColimitSpec.simplicialComparisonFactorsThroughFirstVertex.{u} := by
  refine ⟨realizedReplacementNaturalIso.{u,0,0}, ?_⟩
  intro B
  let X := realizeDegrees.{u}.obj B
  let R := realizationIntegrand (simplicialReplacement.{u,0,0} X)
  let f := (realizedReplacementSimplicialIso.{u,0,0} B).hom ≫
    realizeDegrees.map (firstVertexSetComparison.app B)
  change coend.desc (F := R) (simplicialComparisonComponent X) _ =
    realizeSimplicialSpaceFunctor.map (realizedReplacementSimplicialIso.{u,0,0} B).hom ≫
      realizeSimplicialSpaceFunctor.map (realizeDegrees.map (firstVertexSetComparison.app B))
  rw [← realizeSimplicialSpaceFunctor.map_comp]
  apply coend.hom_ext
  intro n
  change coend.ι R n ≫ coend.desc (F := R) _ _ =
    realizationInclusion (simplicialReplacement.{u,0,0} X) n ≫ realizeSimplicialSpaceFunctor.map f
  rw [coend.ι_desc, HomotopyColimitSpec.realizationInclusion_naturality]
  ext ⟨⟨c, x⟩, t⟩ : 1
  have h₁ := ConcreteCategory.congr_hom (realizedReplacementDegreeIso_ι.{u,0,0} B c) x
  change ((realizedReplacementSimplicialIso.{u,0,0} B).hom.app (op n)) ⟨c, x⟩ =
    realization.map (Sigma.ι (replacementSetSummand.{u,0,0} B (op n)) c) x at h₁
  have h₂ := Sigma.ι_comp_desc (f := replacementSetSummand.{u,0,0} B (op n))
    (fun d ↦ B.map (firstVertexSimplex d).op) c
  have h₃ : f.app (op n) ⟨c, x⟩ = X.map (firstVertexSimplex c).op x := by
    change realization.map ((firstVertexSetComparison.app B).app (op n))
        (((realizedReplacementSimplicialIso.{u,0,0} B).hom.app (op n)) ⟨c, x⟩) =
      X.map (firstVertexSimplex c).op x
    rw [h₁]
    exact congrArg (fun k : X.obj c.left ⟶ X.obj (op n) ↦ k x)
      ((realization.map_comp _ _).symm.trans (congrArg realization.map h₂))
  change realizationInclusion X c.left.unop
      (x, SimplexCategory.toTop.map (firstVertexSimplex c) t) =
    realizationInclusion X n (f.app (op n) ⟨c, x⟩, t)
  rw [h₃]
  exact (ConcreteCategory.congr_hom
    (coend.condition (realizationIntegrand X) (firstVertexSimplex c)) (x, t)).symm

end FirstVertex

private theorem everyCoendRealizationPoint (X : SimplicialObject TopCat.{u})
    (x : realizeSimplicialSpaceFunctor.obj X) :
    ∃ (n : SimplexCategory) (p : X.obj (op n) × SimplexCategory.toTop.{u}.obj n),
      realizationInclusion X n p = x := by
  let F := HomotopyColimitSpec.realizationIntegrand X
  let M := multispanIndexCoend F
  let c := Multicoequalizer.multicofork M
  have hc : IsColimit c := colimit.isColimit _
  obtain ⟨j, p, hp⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget TopCat) hc) x
  cases j with
  | right n => exact ⟨n, p, hp⟩
  | left g =>
    refine ⟨g.left, M.fst g p, ?_⟩
    have hh := ConcreteCategory.congr_hom (c.w (WalkingMultispan.Hom.fst g)) p
    exact hh.trans hp

section SimplexResolution

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (simplexResolution simplexResolutionSummand simplexResolutionForget
  simplexFirstVertex)

private abbrev labeledTopologicalSimplex (A : Type u) (n : A → SimplexCategory) : TopCat.{u} :=
  TopCat.of (Σ a : A, SimplexCategory.toTop.{u}.obj (n a))

private def labeledSimplexProjection (A : Type u) (n : A → SimplexCategory) :
    labeledTopologicalSimplex A n ⟶ TopCat.discrete.obj A :=
  TopCat.ofHom (X := labeledTopologicalSimplex A n) (Y := TopCat.discrete.obj A)
    ⟨fun p ↦ p.1, continuous_sigma fun _ ↦ continuous_const⟩

private def labeledSimplexContraction (A : Type u) (n : A → SimplexCategory) :
    C(labeledTopologicalSimplex A n × unitInterval, labeledTopologicalSimplex A n) := by
  let P (a : A) : Type u := SimplexCategory.toTop.{u}.obj (n a)
  letI (a : A) : TopologicalSpace (P a) := (SimplexCategory.toTop.{u}.obj (n a)).str
  let h := Homeomorph.sigmaProdDistrib (X := P) (Y := unitInterval)
  let k : (Σ a, P a × unitInterval) → labeledTopologicalSimplex A n :=
    fun p ↦ ⟨p.1, ULift.up (simplexContraction p.2.2 p.2.1.down)⟩
  have hk : Continuous k := continuous_sigma fun a ↦
    continuous_sigmaMk.comp (continuous_uliftUp.comp
      ((simplexContraction_continuous (n a).len).comp
        (continuous_snd.prodMk (continuous_uliftDown.comp continuous_fst))))
  exact ⟨k ∘ h, hk.comp h.continuous⟩

private def labeledSimplexHomotopyEquiv (A : Type u) (n : A → SimplexCategory) :
    ContinuousMap.HomotopyEquiv (labeledTopologicalSimplex A n) (TopCat.discrete.obj A) where
  toFun := (labeledSimplexProjection A n).hom
  invFun := ⟨fun a ↦ ⟨a, simplexFirstVertex (n a)⟩, continuous_of_discreteTopology⟩
  left_inv := by
    apply Nonempty.intro
    apply ContinuousMap.Homotopy.symm
    refine { toContinuousMap := (labeledSimplexContraction A n).comp ContinuousMap.prodSwap
             map_zero_left := ?_
             map_one_left := ?_ }
    · rintro ⟨a, p⟩
      exact congrArg (fun s ↦ (⟨a, ULift.up s⟩ : labeledTopologicalSimplex A n))
        (simplexContraction_zero p.down)
    · rintro ⟨a, p⟩
      exact congrArg (fun s ↦ (⟨a, ULift.up s⟩ : labeledTopologicalSimplex A n))
        (simplexContraction_one p.down)
  right_inv := .refl _

private abbrev resolutionLabel (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :=
  fun c : (nerve X.Elements).obj n ↦ c.right.obj.unop

private def simplexResolutionDegreeCofan (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    Cofan (fun c ↦ realization.obj (simplexResolutionSummand X n c)) :=
  (Cocone.precompose (Discrete.natIso (fun ⟨c⟩ ↦
    SSet.toTopSimplex.{u}.app (resolutionLabel X n c))).hom).obj
      (TopCat.sigmaCofan.{u,u} (fun c ↦ SimplexCategory.toTop.{u}.obj (resolutionLabel X n c)))

private def simplexResolutionDegreeCofanIsColimit (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    IsColimit (simplexResolutionDegreeCofan X n) :=
  (IsColimit.precomposeHomEquiv _ _).symm (TopCat.sigmaCofanIsColimit _)

private def simplexResolutionDegreeIso (X : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    realization.obj ((simplexResolution X).obj n) ≅
      labeledTopologicalSimplex ((nerve X.Elements).obj n) (resolutionLabel X n) :=
  IsColimit.coconePointUniqueUpToIso
    (isColimitOfHasCoproductOfPreservesColimit realization (simplexResolutionSummand X n))
    (simplexResolutionDegreeCofanIsColimit X n)

private theorem constSimplexMap_apply (A : Type u) (n : SimplexCategory) (a : A)
    (p : SimplexCategory.toTop.{u}.obj n) :
    (simplexMap (X := (Functor.const SimplexCategoryᵒᵖ).obj A) (n := n) a) p =
      (vertex (X := (Functor.const SimplexCategoryᵒᵖ).obj A)) a := by
  let Z : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  let k := n.const ⦋0⦌ 0
  let q := SimplexCategory.toTop.map k p
  have h := ConcreteCategory.congr_hom (simplexOperators (X := Z) k a) p
  change simplexMap (X := Z) (n := ⦋0⦌) a q = simplexMap (X := Z) (n := n) a p at h
  exact h.symm.trans (congrArg (realization.map ((SSet.yonedaEquiv (X := Z) (n := ⦋0⦌)).symm a))
    (Subsingleton.elim (α := |(Δ[0] : SSet.{u})|) (SSet.toTopSimplex.inv.app ⦋0⦌ q) default))

theorem simplexResolutionForget_onRealizedDegrees :
    HomotopyColimitSpec.simplexResolutionForgetOnRealizedDegrees.{u} := by
  intro X n
  let A := (nerve X.Elements).obj n
  let k := resolutionLabel X n
  let a := simplexResolutionDegreeIso X n
  let b := discreteConstantRealizationIso A
  refine ⟨(TopCat.homeoOfIso a).toHomotopyEquiv.trans
    ((labeledSimplexHomotopyEquiv A k).trans (TopCat.homeoOfIso b).toHomotopyEquiv), ?_⟩
  suffices eq : a.hom ≫ labeledSimplexProjection A k ≫ b.hom =
      realization.map ((simplexResolutionForget X).app n) from congrArg TopCat.Hom.hom eq
  let s := simplexResolutionSummand X n
  let hc := isColimitOfHasCoproductOfPreservesColimit realization s
  apply hc.hom_ext
  rintro ⟨c⟩
  change realization.map (Sigma.ι s c) ≫ a.hom ≫ labeledSimplexProjection A k ≫ b.hom =
    realization.map (Sigma.ι s c) ≫ realization.map ((simplexResolutionForget X).app n)
  have h := hc.fac (simplexResolutionDegreeCofan X n) ⟨c⟩
  change realization.map (Sigma.ι s c) ≫ a.hom =
    (simplexResolutionDegreeCofan X n).ι.app ⟨c⟩ at h
  rw [(reassoc_of% h), ← Functor.map_comp]
  ext q : 1
  obtain ⟨m, d, t, rfl⟩ := everyRealizationPoint q
  change b.hom c = (realization.map (Sigma.ι s c ≫ (simplexResolutionForget X).app n))
    (simplexMap d t)
  rw [discreteConstantRealizationIso_hom]
  let T : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj A
  have he : ((Sigma.ι s c ≫ (simplexResolutionForget X).app n).app (op m)) d = (c : T.obj (op m)) := by
    simp only [simplexResolutionForget, Sigma.ι_comp_desc]
    rfl
  have e := ConcreteCategory.congr_hom
    (simplexMapNaturality (Sigma.ι s c ≫ (simplexResolutionForget X).app n) d) t
  rw [he] at e
  exact (constSimplexMap_apply A m c t).symm.trans e.symm

open HomotopyColimitSpec (simplexResolutionIndex simplexResolutionIndexFiber simplexResolutionIndexValue
  lastArrow simplexResolutionOperator)

theorem simplexResolutionFiberTerminal : HomotopyColimitSpec.simplexResolutionFiberTerminal.{u} := by
  intro X k x
  let a : simplexResolutionIndex X k :=
    CostructuredArrow.mk (S := Functor.Elements.π X) (Y := X.elementsMk k x) (𝟙 k)
  have ha : simplexResolutionIndexValue a = x := by
    change X.map (𝟙 k) x = x
    simp
  let t : simplexResolutionIndexFiber X x := ⟨a, ha⟩
  let f (y : simplexResolutionIndexFiber X x) : y ⟶ t :=
    ObjectProperty.homMk (CostructuredArrow.homMk
      (Functor.Elements.homMk y.obj.hom y.property) (Category.comp_id _))
  refine ⟨t, ⟨IsTerminal.ofUniqueHom f ?_⟩⟩
  intro y g
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  apply Functor.Elements.hom_ext
  have h := CostructuredArrow.w g.hom
  change g.hom.left.hom ≫ 𝟙 k = y.obj.hom at h
  change g.hom.left.hom = y.obj.hom
  exact (Category.comp_id _).symm.trans h

theorem simplexResolutionFiberContractible :
    HomotopyColimitSpec.simplexResolutionFiberContractible.{u} := by
  intro X k x
  obtain ⟨_, ⟨h⟩⟩ := simplexResolutionFiberTerminal X k x
  exact classifyingSpace_contractible_of_terminal h

private def commaString {C : Type*} {D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) (q : D) {n : SimplexCategoryᵒᵖ} (c : (nerve C).obj n)
    (a : P.obj c.right ⟶ q) :
    (nerve (CostructuredArrow P q)).obj n where
  obj i := CostructuredArrow.mk (P.map (c.map (homOfLE (Fin.le_last i))) ≫ a)
  map f := CostructuredArrow.homMk (c.map f) (by
    dsimp
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
    rfl)
  map_id _ := CostructuredArrow.hom_ext _ _ (c.map_id _)
  map_comp _ _ := CostructuredArrow.hom_ext _ _ (c.map_comp _ _)

private theorem commaString_reconstruct {C : Type*} {D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) (q : D) {n : SimplexCategoryᵒᵖ}
    (b : (nerve (CostructuredArrow P q)).obj n) :
    commaString P q (b ⋙ CostructuredArrow.proj P q) b.right.hom = b := by
  have h (i : Fin (n.unop.len + 1)) :
      (commaString P q (b ⋙ CostructuredArrow.proj P q) b.right.hom).obj i = b.obj i := by
    change CostructuredArrow.mk (P.map (b.map (homOfLE (Fin.le_last i))).left ≫ b.right.hom) = b.obj i
    have hw : P.map (b.map (homOfLE (Fin.le_last i))).left ≫ b.right.hom = (b.obj i).hom :=
      CostructuredArrow.w (b.map (homOfLE (Fin.le_last i)))
    rw [hw]
    cases b.obj i with
    | mk l r f => cases r; rfl
  refine CategoryTheory.Functor.ext h (fun i j f ↦ ?_)
  apply CostructuredArrow.hom_ext
  change (b.map f).left = (eqToHom (h i) ≫ b.map f ≫ eqToHom (h j).symm).left
  simp

private def commaStringEquiv {C : Type*} {D : Type*} [Category* C] [Category* D]
    (P : C ⥤ D) (q : D) (n : SimplexCategoryᵒᵖ) :
    (nerve (CostructuredArrow P q)).obj n ≃ (Σ c : (nerve C).obj n, P.obj c.right ⟶ q) where
  toFun b := ⟨b ⋙ CostructuredArrow.proj P q, b.right.hom⟩
  invFun a := commaString P q a.1 a.2
  left_inv b := commaString_reconstruct P q b
  right_inv a := by
    change (⟨commaString P q a.1 a.2 ⋙ CostructuredArrow.proj P q,
      (commaString P q a.1 a.2).right.hom⟩ :
        Σ c : (nerve C).obj n, P.obj c.right ⟶ q) = a
    refine Sigma.ext (by rfl) (heq_of_eq ?_)
    change P.map (a.1.map (𝟙 _)) ≫ a.2 = a.2
    rw [a.1.map_id, P.map_id, Category.id_comp]

private def simplexResolutionSliceMap (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    nerve (simplexResolutionIndex X k) ⟶ (simplexResolution X).flip.obj k where
  app n := ↾fun c ↦
    (Sigma.ι (simplexResolutionSummand X n)
        (c ⋙ CostructuredArrow.proj (Functor.Elements.π X) k)).app k
      (SSet.stdSimplex.objEquiv.symm c.right.hom.unop)
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro c
    let P := Functor.Elements.π X
    let b := c ⋙ CostructuredArrow.proj P k
    let g := (lastArrow f c).left
    let z := SSet.stdSimplex.objEquiv.symm c.right.hom.unop
    have h : P.map g ≫ c.right.hom = ((nerve (simplexResolutionIndex X k)).map f c).right.hom :=
      CostructuredArrow.w (lastArrow f c)
    have e := Sigma.ι_comp_desc (f := simplexResolutionSummand X n)
      (fun a ↦ SSet.stdSimplex.map (lastArrow f a).hom.unop ≫
        Sigma.ι (simplexResolutionSummand X m) ((nerve X.Elements).map f a)) b
    have he := congrArg (fun u : simplexResolutionSummand X n b ⟶ _ ↦ u.app k z) e
    have hz : SSet.stdSimplex.objEquiv.symm ((P.map g ≫ c.right.hom).unop) =
        (SSet.stdSimplex.map (P.map g).unop).app k z :=
      SSet.stdSimplex.objEquiv_symm_comp _ _
    change (Sigma.ι (simplexResolutionSummand X m) ((nerve X.Elements).map f b)).app k
        (SSet.stdSimplex.objEquiv.symm (((nerve (simplexResolutionIndex X k)).map f c).right.hom.unop)) =
      (simplexResolutionOperator X f).app k ((Sigma.ι (simplexResolutionSummand X n) b).app k z)
    rw [← h]
    exact (congrArg (fun y : (simplexResolutionSummand X m ((nerve X.Elements).map f b)).obj k ↦
      (Sigma.ι (simplexResolutionSummand X m) ((nerve X.Elements).map f b)).app k y) hz).trans
      he.symm

private theorem simplexResolutionSliceMap_isIso (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    IsIso (simplexResolutionSliceMap X k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj k
  let s := simplexResolutionSummand X n
  let p := PreservesCoproduct.iso E s ≪≫
    Types.coproductIso.{u,u} (fun b ↦ (s b).obj k)
  rw [isIso_iff_bijective]
  refine (p.toEquiv.bijective.of_comp_iff' _).mp ?_
  let e := (commaStringEquiv (Functor.Elements.π X) k n).trans
    (Equiv.sigmaCongrRight (fun c : (nerve X.Elements).obj n ↦
      ((opEquiv c.right.obj k).trans (SSet.stdSimplex.objEquiv (n := c.right.obj.unop) (m := k)).symm)))
  convert e.bijective using 1
  funext c
  let b := c ⋙ CostructuredArrow.proj (Functor.Elements.π X) k
  change p.hom ((E.map (Sigma.ι s b)) (SSet.stdSimplex.objEquiv.symm c.right.hom.unop)) = _
  have h := map_ι_comp_inv_sigmaComparison E s b
  simp only [← PreservesCoproduct.inv_hom, IsIso.Iso.inv_inv] at h
  exact ConcreteCategory.congr_hom
    ((reassoc_of% h) _ |>.trans (Types.coproductIso_ι_comp_hom _ b)) _

theorem simplexResolutionSliceComparison : HomotopyColimitSpec.simplexResolutionSliceComparison.{u} := by
  intro X k
  have : IsIso (simplexResolutionSliceMap X k) := simplexResolutionSliceMap_isIso X k
  exact ⟨asIso (simplexResolutionSliceMap X k), fun _ _ ↦ rfl⟩

theorem simplexResolutionSliceAugmentation :
    HomotopyColimitSpec.simplexResolutionSliceAugmentation.{u} := by
  intro X k n c
  let b := c ⋙ CostructuredArrow.proj (Functor.Elements.π X) k
  let z := SSet.stdSimplex.objEquiv.symm c.right.hom.unop
  change ((Sigma.ι (simplexResolutionSummand X n) b ≫
    (HomotopyColimitSpec.simplexResolutionAugmentation X).app n).app k) z =
    simplexResolutionIndexValue c.right
  simp only [HomotopyColimitSpec.simplexResolutionAugmentation, Sigma.ι_comp_desc]
  rfl

private theorem simplexResolutionValue_morphism {X : SSet.{u}} {k : SimplexCategoryᵒᵖ}
    {a b : simplexResolutionIndex X k} (f : a ⟶ b) :
    simplexResolutionIndexValue a = simplexResolutionIndexValue b := by
  change X.map a.hom a.left.val = X.map b.hom b.left.val
  have h : f.left.hom ≫ b.hom = a.hom := CostructuredArrow.w f
  rw [← h, X.map_comp, types_comp_apply]
  exact congrArg (fun y : X.obj b.left.obj ↦ X.map b.hom y) f.left.map_val

private abbrev resolutionFiberNerve (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :=
  nerve (simplexResolutionIndexFiber X x)

private abbrev resolutionFiberInclusion (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) (x : X.obj k) :
    simplexResolutionIndexFiber X x ⥤ simplexResolutionIndex X k :=
  ObjectProperty.ι _

private def resolutionLiftString (X : SSet.{u}) (k n : SimplexCategoryᵒᵖ)
    (c : (nerve (simplexResolutionIndex X k)).obj n) (x : X.obj k)
    (hx : simplexResolutionIndexValue c.right = x) : (resolutionFiberNerve X k x).obj n where
  obj i := ⟨c.obj i, (simplexResolutionValue_morphism (c.map (homOfLE (Fin.le_last i)))).trans hx⟩
  map f := ObjectProperty.homMk (c.map f)
  map_id _ := ObjectProperty.hom_ext _ (c.map_id _)
  map_comp _ _ := ObjectProperty.hom_ext _ (c.map_comp _ _)

private theorem resolutionLiftString_recover (X : SSet.{u}) (k n : SimplexCategoryᵒᵖ)
    (x : X.obj k) (c : (resolutionFiberNerve X k x).obj n) :
    resolutionLiftString X k n (c ⋙ resolutionFiberInclusion X k x) x c.right.property = c := by
  have h (i : Fin (n.unop.len + 1)) :
      (resolutionLiftString X k n (c ⋙ resolutionFiberInclusion X k x) x c.right.property).obj i =
        c.obj i := rfl
  refine CategoryTheory.Functor.ext h (fun i j f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  apply ObjectProperty.hom_ext
  rfl

private def resolutionFiberStringEquiv (X : SSet.{u}) (k n : SimplexCategoryᵒᵖ) :
    (Σ x, (resolutionFiberNerve X k x).obj n) ≃ (nerve (simplexResolutionIndex X k)).obj n where
  toFun a := a.2 ⋙ resolutionFiberInclusion X k a.1
  invFun c := ⟨simplexResolutionIndexValue c.right, resolutionLiftString X k n c _ rfl⟩
  left_inv := by
    rintro ⟨x, c⟩
    let d : (nerve (simplexResolutionIndex X k)).obj n := c ⋙ resolutionFiberInclusion X k x
    have h (y : X.obj k) (hy : simplexResolutionIndexValue d.right = y) :
        (⟨simplexResolutionIndexValue d.right, resolutionLiftString X k n d _ rfl⟩ :
          Σ x, (resolutionFiberNerve X k x).obj n) =
          ⟨y, resolutionLiftString X k n d y hy⟩ := by
      subst y
      rfl
    exact (h x c.right.property).trans (congrArg (Sigma.mk x) (resolutionLiftString_recover X k n x c))
  right_inv _ := rfl

private def resolutionFiberNerveMap (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    (∐ resolutionFiberNerve X k) ⟶ nerve (simplexResolutionIndex X k) :=
  Sigma.desc fun x ↦ nerveMap (resolutionFiberInclusion X k x)

private theorem resolutionFiberNerveMap_isIso (X : SSet.{u}) (k : SimplexCategoryᵒᵖ) :
    IsIso (resolutionFiberNerveMap X k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj n
  let s := resolutionFiberNerve X k
  let p := PreservesCoproduct.iso E s ≪≫ Types.coproductIso.{u,u} (fun x ↦ (s x).obj n)
  rw [isIso_iff_bijective]
  refine (Function.Bijective.of_comp_iff _ p.toEquiv.symm.bijective).mp ?_
  convert (resolutionFiberStringEquiv X k n).bijective using 1
  funext a
  rcases a with ⟨x, c⟩
  have h := map_ι_comp_inv_sigmaComparison E s x
  simp only [← PreservesCoproduct.inv_hom, IsIso.Iso.inv_inv] at h
  have hp : p.hom ((Sigma.ι s x).app n c) = ⟨x, c⟩ := ConcreteCategory.congr_hom
    ((reassoc_of% h) _ |>.trans (Types.coproductIso_ι_comp_hom _ x)) c
  have hi := p.toEquiv.symm_apply_eq.mpr hp.symm
  change (resolutionFiberNerveMap X k).app n (p.inv ⟨x, c⟩) = c ⋙ resolutionFiberInclusion X k x
  refine (congrArg (fun a ↦ (resolutionFiberNerveMap X k).app n a) hi).trans ?_
  exact congrArg (fun f : s x ⟶ nerve (simplexResolutionIndex X k) ↦ f.app n c)
    (Sigma.ι_comp_desc (fun x ↦ nerveMap (resolutionFiberInclusion X k x)) x)

private abbrev labeledTopologicalSum {A : Type u} (Y : A → TopCat.{u}) : TopCat.{u} :=
  TopCat.of (Σ a : A, Y a)

private def labeledProjection {A : Type u} (Y : A → TopCat.{u}) :
    labeledTopologicalSum Y ⟶ TopCat.discrete.obj A :=
  TopCat.ofHom (X := labeledTopologicalSum Y) (Y := TopCat.discrete.obj A)
    ⟨fun p ↦ p.1, continuous_sigma fun _ ↦ continuous_const⟩

private def labeledContractibleHomotopyEquiv {A : Type u} (Y : A → TopCat.{u})
    (hY : ∀ a, ContractibleSpace (Y a)) :
    ContinuousMap.HomotopyEquiv (labeledTopologicalSum Y) (TopCat.discrete.obj A) := by
  let h (a : A) : (ContinuousMap.id (Y a)).Nullhomotopic := @id_nullhomotopic _ _ (hY a)
  let point (a : A) : Y a := Classical.choose (h a)
  let H (a : A) : (ContinuousMap.id (Y a)).Homotopy (ContinuousMap.const (Y a) (point a)) :=
    Classical.choice (Classical.choose_spec (h a))
  let s : C(TopCat.discrete.obj A, labeledTopologicalSum Y) :=
    ⟨fun a ↦ ⟨a, point a⟩, continuous_of_discreteTopology⟩
  let e := Homeomorph.sigmaProdDistrib (X := fun a ↦ (Y a : Type u)) (Y := unitInterval)
  let k : (Σ a, Y a × unitInterval) → labeledTopologicalSum Y := fun p ↦ ⟨p.1, H p.1 (p.2.swap)⟩
  have hk : Continuous k := continuous_sigma fun a ↦
    continuous_sigmaMk.comp ((H a).continuous.comp continuous_swap)
  let K : C(unitInterval × labeledTopologicalSum Y, labeledTopologicalSum Y) :=
    ⟨k ∘ e ∘ Prod.swap, hk.comp (e.continuous.comp continuous_swap)⟩
  refine ⟨(labeledProjection Y).hom, s, ⟨?_⟩, ?_⟩
  swap
  · have hright : (labeledProjection Y).hom.comp s = ContinuousMap.id _ := by ext; rfl
    rw [hright]
  apply ContinuousMap.Homotopy.symm
  refine ⟨K, ?_, ?_⟩
  · rintro ⟨a, p⟩
    exact congrArg (Sigma.mk a) ((H a).map_zero_left p)
  · rintro ⟨a, p⟩
    exact congrArg (Sigma.mk a) ((H a).map_one_left p)

theorem simplexResolutionAugmentation_onRealizedDegrees :
    HomotopyColimitSpec.simplexResolutionAugmentationOnRealizedDegrees.{u} := by
  intro X k
  let D := SimplexCategoryᵒᵖ
  let A := X.obj k
  let s := resolutionFiberNerve X k
  let Y (x : A) := realization.obj (s x)
  let hc := isColimitOfHasCoproductOfPreservesColimit realization s
  let a : realization.obj (∐ s) ≅ labeledTopologicalSum Y :=
    IsColimit.coconePointUniqueUpToIso hc (TopCat.sigmaCofanIsColimit Y)
  have : IsIso (resolutionFiberNerveMap X k) := resolutionFiberNerveMap_isIso X k
  have : IsIso (simplexResolutionSliceMap X k) := simplexResolutionSliceMap_isIso X k
  let i := realization.mapIso (asIso (resolutionFiberNerveMap X k) ≪≫ asIso (simplexResolutionSliceMap X k))
  let b := discreteConstantRealizationIso A
  refine ⟨(TopCat.homeoOfIso (i.symm ≪≫ a)).toHomotopyEquiv.trans
    ((labeledContractibleHomotopyEquiv Y (simplexResolutionFiberContractible X k)).trans
      (TopCat.homeoOfIso b).toHomotopyEquiv), ?_⟩
  let g := ((flipFunctor D D (Type u)).map (HomotopyColimitSpec.simplexResolutionAugmentation X)).app k
  suffices H : i.inv ≫ a.hom ≫ labeledProjection Y ≫ b.hom = realization.map g by
    apply ContinuousMap.ext
    intro q
    exact ConcreteCategory.congr_hom H q
  rw [← cancel_epi i.hom, Iso.hom_inv_id_assoc]
  apply hc.hom_ext
  rintro ⟨x⟩
  change realization.map (Sigma.ι s x) ≫ a.hom ≫ labeledProjection Y ≫ b.hom =
    realization.map (Sigma.ι s x) ≫ i.hom ≫ realization.map g
  have ha := hc.fac (TopCat.sigmaCofan Y) ⟨x⟩
  change realization.map (Sigma.ι s x) ≫ a.hom = (TopCat.sigmaCofan Y).ι.app ⟨x⟩ at ha
  rw [(reassoc_of% ha)]
  change (TopCat.sigmaCofan Y).ι.app ⟨x⟩ ≫ labeledProjection Y ≫ b.hom =
    realization.map (Sigma.ι s x) ≫
      realization.map (resolutionFiberNerveMap X k ≫ simplexResolutionSliceMap X k) ≫ realization.map g
  rw [← realization.map_comp, ← realization.map_comp]
  let f := Sigma.ι s x ≫ (resolutionFiberNerveMap X k ≫ simplexResolutionSliceMap X k) ≫ g
  ext q : 1
  obtain ⟨n, c, t, rfl⟩ := everyRealizationPoint q
  change b.hom x = realization.map f (simplexMap c t)
  have he : f.app (op n) c = (x : A) := by
    change ((Sigma.ι s x ≫ resolutionFiberNerveMap X k ≫
      simplexResolutionSliceMap X k ≫ g).app (op n)) c = x
    rw [resolutionFiberNerveMap, Sigma.ι_comp_desc_assoc]
    exact (simplexResolutionSliceAugmentation X k (op n) (c ⋙ resolutionFiberInclusion X k x)).trans
      c.right.property
  have hn := ConcreteCategory.congr_hom (simplexMapNaturality f c) t
  rw [he] at hn
  rw [discreteConstantRealizationIso_hom]
  exact (constSimplexMap_apply A n x t).symm.trans hn.symm

open Convexity

open HomotopyColimitSpec (resolutionEntry resolutionChart resolutionCrossArrow realizeDegrees
  firstVertexSimplex firstVertexSimplex_naturality initialArrow realizationIntegrand)

private def simplexCategoryFirstVertex (X : SSet.{u}) : nerve X.Elements ⟶ X where
  app n := ↾fun c ↦ X.map (firstVertexSimplex (c ⋙ Functor.Elements.π X)).op c.left.val
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro c
    let c' : (nerve X.Elements).obj m := (nerve X.Elements).map f c
    let b := c ⋙ Functor.Elements.π X
    let b' := c' ⋙ Functor.Elements.π X
    let a := (initialArrow f c).hom
    have h : firstVertexSimplex b' ≫ a.unop = f.unop ≫ firstVertexSimplex b :=
      firstVertexSimplex_naturality f.unop b
    change X.map (firstVertexSimplex b').op c'.left.val =
      X.map f (X.map (firstVertexSimplex b).op c.left.val)
    have ha : X.map a c.left.val = c'.left.val := (initialArrow f c).map_val
    let g := (firstVertexSimplex b').op
    let k := (firstVertexSimplex b).op
    calc
      X.map g c'.left.val = X.map g (X.map a c.left.val) :=
        congrArg (fun v : X.obj c'.left.obj ↦ X.map g v) ha.symm
      _ = X.map (a ≫ g) c.left.val := (ConcreteCategory.congr_hom (X.map_comp a g) c.left.val).symm
      _ = X.map (k ≫ f) c.left.val :=
        congrArg (fun l : m.unop ⟶ c.left.obj.unop ↦ X.map l.op c.left.val) h
      _ = X.map f (X.map k c.left.val) := ConcreteCategory.congr_hom (X.map_comp k f) c.left.val

private theorem simplexCategoryFirstVertex_apply (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj n) :
    realization.map (simplexCategoryFirstVertex X) (simplexMap c p) =
      simplexMap c.left.val (SimplexCategory.toTop.map
        (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p) := by
  let f := firstVertexSimplex (c ⋙ Functor.Elements.π X)
  have h := ConcreteCategory.congr_hom (simplexMapNaturality (simplexCategoryFirstVertex X) c) p
  exact h.trans (ConcreteCategory.congr_hom (simplexOperators (X := X) f c.left.val) p).symm

private def realizedConstantToDiscrete (F : SSet.{u}) :
    realizeDegrees.obj (F ⋙ Functor.const SimplexCategoryᵒᵖ) ≅ discreteSimplicialSpace F :=
  NatIso.ofComponents (fun n ↦ (discreteConstantRealizationIso (F.obj n)).symm) (by
    intro n m f
    change (realizeDegrees.obj (F ⋙ Functor.const SimplexCategoryᵒᵖ)).map f ≫
        (discreteConstantRealizationIso (F.obj m)).inv =
      (discreteConstantRealizationIso (F.obj n)).inv ≫ (discreteSimplicialSpace F).map f
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    ext a : 1
    change realization.map _ ((discreteConstantRealizationIso (F.obj n)).hom a) =
      (discreteConstantRealizationIso (F.obj m)).hom (F.map f a)
    rw [discreteConstantRealizationIso_hom, discreteConstantRealizationIso_hom, vertexNaturality]
    rfl)

private def simplexResolutionForgetRealized (X : SSet.{u}) :
    realizeSimplicialSpaceFunctor.obj (realizeDegrees.obj (simplexResolution X)) ⟶
      realization.obj (nerve X.Elements) :=
  realizeSimplicialSpaceFunctor.map (realizeDegrees.map (simplexResolutionForget X)) ≫
    realizeSimplicialSpaceFunctor.map (realizedConstantToDiscrete (nerve X.Elements)).hom ≫
    (discreteRealizationIso (nerve X.Elements)).hom

private theorem simplexResolutionForgetRealized_apply (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj n)
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) :
    simplexResolutionForgetRealized X (resolutionChart X c p q) = simplexMap c p := by
  let F := nerve X.Elements
  let g := realizeDegrees.map (simplexResolutionForget X)
  let d := (realizedConstantToDiscrete F).hom
  let v := SSet.toTopSimplex.inv.app c.right.obj.unop q
  have hlabel : g.app (op n) (resolutionEntry X c q) =
      (discreteConstantRealizationIso (F.obj (op n))).hom c := by
    let Z := (Functor.const SimplexCategoryᵒᵖ).obj (F.obj (op n))
    let k := Sigma.ι (simplexResolutionSummand X (op n)) c ≫ (simplexResolutionForget X).app (op n)
    have h := ConcreteCategory.congr_hom (realization.map_comp
      (Sigma.ι (simplexResolutionSummand X (op n)) c) ((simplexResolutionForget X).app (op n))) v
    change realization.map k v = g.app (op n) (resolutionEntry X c q) at h
    rw [← h, discreteConstantRealizationIso_hom]
    obtain ⟨m, a, t, h₀⟩ := everyRealizationPoint v
    rw [← h₀]
    have hk : k.app (op m) a = (c : Z.obj (op m)) := by
      simp only [k, simplexResolutionForget, Sigma.ι_comp_desc]
      rfl
    have hh := ConcreteCategory.congr_hom (simplexMapNaturality k a) t
    rw [hk] at hh
    exact hh.trans (constSimplexMap_apply (F.obj (op n)) m c t)
  have hd : d.app (op n) (g.app (op n) (resolutionEntry X c q)) = c := by
    rw [hlabel]
    exact ConcreteCategory.congr_hom (Iso.hom_inv_id (discreteConstantRealizationIso (F.obj (op n)))) c
  let R := realizeDegrees.obj (simplexResolution X)
  have he := HomotopyColimitSpec.realizationInclusion_naturality (g ≫ d) n
  have he' := ConcreteCategory.congr_hom he (resolutionEntry X c q, p)
  have hf := (discreteRealizationCoconeIsColimit F).fac (realizationCocone F)
    (op (F.elementsMk (op n) c))
  have hf' : (discreteRealizationIso F).hom (realizationInclusion (discreteSimplicialSpace F) n (c, p)) =
      simplexMap c p := ConcreteCategory.congr_hom hf p
  change (discreteRealizationIso F).hom
      (realizeSimplicialSpaceFunctor.map d (realizeSimplicialSpaceFunctor.map g (realizationInclusion R n
        (resolutionEntry X c q, p)))) = _
  rw [← hf']
  apply congrArg ((discreteRealizationIso F).hom : _ → _)
  have he₀ := ConcreteCategory.congr_hom (realizeSimplicialSpaceFunctor.map_comp g d)
    (realizationInclusion R n (resolutionEntry X c q, p))
  refine he₀.symm.trans (he'.trans ?_)
  exact congrArg (fun x ↦ realizationInclusion (discreteSimplicialSpace F) n (x, p)) hd

private def realizeDegreesConstantIso (X : SSet.{u}) :
    realizeDegrees.obj ((Functor.const SimplexCategoryᵒᵖ).obj X) ≅
      (Functor.const SimplexCategoryᵒᵖ).obj (realization.obj X) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro n m f
    change realization.map (𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
    rw [realization.map_id])

private def simplexResolutionAugmentationRealized (X : SSet.{u}) :
    realizeSimplicialSpaceFunctor.obj (realizeDegrees.obj (simplexResolution X)) ⟶ realization.obj X :=
  realizeSimplicialSpaceFunctor.map
    (realizeDegrees.map (HomotopyColimitSpec.simplexResolutionAugmentation X) ≫
      (realizeDegreesConstantIso X).hom) ≫ constantRealizationProjection (realization.obj X)

private theorem simplexResolutionAugmentationRealized_apply (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj n)
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) :
    simplexResolutionAugmentationRealized X (resolutionChart X c p q) = simplexMap c.right.val q := by
  let g := realizeDegrees.map (HomotopyColimitSpec.simplexResolutionAugmentation X) ≫
    (realizeDegreesConstantIso X).hom
  let Z := (Functor.const SimplexCategoryᵒᵖ).obj (realization.obj X)
  have h := HomotopyColimitSpec.realizationInclusion_naturality g n
  have h' := (reassoc_of% h) (constantRealizationProjection (realization.obj X))
  change _ = HomotopyColimitSpec.productMap (g.app (op n)) (𝟙 _) ≫
    coend.ι (realizationIntegrand Z) n ≫ constantRealizationProjection (realization.obj X) at h'
  unfold constantRealizationProjection at h'
  rw [coend.ι_desc] at h'
  have he := ConcreteCategory.congr_hom h' (resolutionEntry X c q, p)
  refine he.trans ?_
  let a := Sigma.ι (simplexResolutionSummand X (op n)) c
  let b := (HomotopyColimitSpec.simplexResolutionAugmentation X).app (op n)
  let v := SSet.toTopSimplex.inv.app c.right.obj.unop q
  have hb : a ≫ b = SSet.yonedaEquiv.symm c.right.val := Sigma.ι_comp_desc _ _
  change realization.map b (realization.map a v) = simplexMap c.right.val q
  exact (ConcreteCategory.congr_hom (realization.map_comp a b) v).symm.trans
    (congrArg (fun f ↦ realization.map f v) hb)

private def simplexInterpolation {n : SimplexCategory} (t : unitInterval)
    (p q : SimplexCategory.toTop.{u}.obj n) : SimplexCategory.toTop.{u}.obj n :=
  ULift.up (convexCombPair (R := ℝ) (X := StdSimplex ℝ (Fin (n.len + 1)))
    (unitInterval.symm t) t (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.down q.down)

private theorem simplexInterpolation_continuous (n : SimplexCategory) :
    Continuous (fun z : unitInterval × (SimplexCategory.toTop.{u}.obj n ×
      SimplexCategory.toTop.{u}.obj n) ↦ simplexInterpolation z.1 z.2.1 z.2.2) := by
  apply continuous_uliftUp.comp
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff.mpr
  apply continuous_pi
  intro i
  simp only [Function.comp_def, unitInterval.coe_symm_eq,
    StdSimplex.weights_convexCombPair, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_uliftDown.comp continuous_snd.fst))).add
    ((continuous_subtype_val.comp continuous_fst).mul
      ((StdSimplex.continuous_weights_apply ℝ i).comp (continuous_uliftDown.comp continuous_snd.snd)))

private theorem simplexInterpolation_map {m n : SimplexCategory} (f : m ⟶ n)
    (t : unitInterval) (p q : SimplexCategory.toTop.{u}.obj m) :
    SimplexCategory.toTop.map f (simplexInterpolation t p q) =
      simplexInterpolation t (SimplexCategory.toTop.map f p) (SimplexCategory.toTop.map f q) := by
  apply ULift.ext
  change (convexCombPair (R := ℝ) (X := StdSimplex ℝ (Fin (m.len + 1)))
    (unitInterval.symm t) t _ _ _ p.down q.down).map f.toOrderHom = _
  exact (StdSimplex.isAffineMap_map ℝ f.toOrderHom).map_convexCombPair _ _ _ _ _

private def resolutionInterpolationPoint (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj n)
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) (t : unitInterval) :
    realization.obj X :=
  simplexMap c.left.val (simplexInterpolation t
    (SimplexCategory.toTop.map (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p)
    (SimplexCategory.toTop.map (resolutionCrossArrow c).hom.unop q))

private theorem resolutionInterpolationPoint_naturality (X : SSet.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) (t : unitInterval) :
    resolutionInterpolationPoint X ((nerve X.Elements).map f.op c) p
        (SimplexCategory.toTop.map (lastArrow f.op c).hom.unop q) t =
      resolutionInterpolationPoint X c (SimplexCategory.toTop.map f p) q t := by
  let d : (nerve X.Elements).obj (op m) := (nerve X.Elements).map f.op c
  let a := initialArrow f.op c
  let g := a.hom.unop
  let b := c ⋙ Functor.Elements.π X
  let e := d ⋙ Functor.Elements.π X
  have hp : firstVertexSimplex e ≫ g = f ≫ firstVertexSimplex b :=
    firstVertexSimplex_naturality f b
  have hq : (lastArrow f.op c).hom.unop ≫ (resolutionCrossArrow d).hom.unop ≫ g =
      (resolutionCrossArrow c).hom.unop := by
    let i := f.toOrderHom 0
    let j := f.toOrderHom (Fin.last m.len)
    let l := homOfLE (Fin.zero_le i)
    let b := homOfLE (f.toOrderHom.monotone (Fin.zero_le (Fin.last m.len)))
    let r := homOfLE (Fin.le_last j)
    have h : (c.map l ≫ c.map b) ≫ c.map r = resolutionCrossArrow c := by
      rw [← c.map_comp, ← c.map_comp]
      rfl
    exact congrArg (fun k : c.left ⟶ c.right ↦ k.hom.unop) h
  change simplexMap d.left.val (simplexInterpolation t
    (SimplexCategory.toTop.map (firstVertexSimplex e) p)
    (SimplexCategory.toTop.map (resolutionCrossArrow d).hom.unop
      (SimplexCategory.toTop.map (lastArrow f.op c).hom.unop q))) = _
  generalize hr : simplexInterpolation t (SimplexCategory.toTop.map (firstVertexSimplex e) p)
      (SimplexCategory.toTop.map (resolutionCrossArrow d).hom.unop
        (SimplexCategory.toTop.map (lastArrow f.op c).hom.unop q)) = r
  have h := ConcreteCategory.congr_hom (simplexOperators (X := X) g c.left.val) r
  change simplexMap c.left.val (SimplexCategory.toTop.map g r) =
    simplexMap (X.map g.op c.left.val) r at h
  rw [show X.map g.op c.left.val = d.left.val from a.map_val] at h
  change simplexMap d.left.val r = _
  rw [← h, ← hr, simplexInterpolation_map]
  change simplexMap c.left.val (simplexInterpolation t
      ((SimplexCategory.toTop.map (firstVertexSimplex e) ≫ SimplexCategory.toTop.map g) p)
      ((SimplexCategory.toTop.map (lastArrow f.op c).hom.unop ≫
        SimplexCategory.toTop.map (resolutionCrossArrow d).hom.unop ≫ SimplexCategory.toTop.map g) q)) = _
  rw [← SimplexCategory.toTop.map_comp (firstVertexSimplex e) g, hp,
    ← SimplexCategory.toTop.map_comp, ← SimplexCategory.toTop.map_comp, hq,
    SimplexCategory.toTop.map_comp]
  rfl

set_option maxHeartbeats 600000 in
private def resolutionInterpolationPiece (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) :
    SimplexCategory.toTop.{u}.obj c.right.obj.unop ⟶
      TopCat.of C(SimplexCategory.toTop.{u}.obj n, C(unitInterval, realization.obj X)) := by
  let A := SimplexCategory.toTop.{u}.obj c.right.obj.unop
  let B := SimplexCategory.toTop.{u}.obj n
  let T := SimplexCategory.toTop.{u}.obj c.left.obj.unop
  let a : C(B, T) := (SimplexCategory.toTop.map (firstVertexSimplex (c ⋙ Functor.Elements.π X))).hom
  let b : C(A, T) := (SimplexCategory.toTop.map (resolutionCrossArrow c).hom.unop).hom
  let v : C((A × B) × unitInterval, unitInterval × (T × T)) :=
    ⟨fun z ↦ (z.2, a z.1.2, b z.1.1), continuous_snd.prodMk
      ((a.continuous.comp continuous_fst.snd).prodMk (b.continuous.comp continuous_fst.fst))⟩
  let w : C(unitInterval × (T × T), T) :=
    ⟨fun z ↦ simplexInterpolation z.1 z.2.1 z.2.2,
      simplexInterpolation_continuous.{u} c.left.obj.unop⟩
  let h : C((A × B) × unitInterval, realization.obj X) :=
    ((simplexMap c.left.val).hom.comp w).comp v
  let h₁ := ContinuousMap.curry (X := (A × B : Type u)) (Y := unitInterval)
    (Z := (realization.obj X : Type u)) h
  let h₂ := ContinuousMap.curry (X := (A : Type u)) (Y := (B : Type u))
    (Z := C(unitInterval, realization.obj X)) h₁
  exact TopCat.ofHom (X := A) (Y := TopCat.of C(B, C(unitInterval, realization.obj X))) h₂

private def resolutionInterpolationCofan (X : SSet.{u}) (n : SimplexCategory) :
    Cofan (fun c ↦ realization.obj (simplexResolutionSummand X (op n) c)) :=
  Cofan.mk (TopCat.of C(SimplexCategory.toTop.{u}.obj n, C(unitInterval, realization.obj X)))
    (fun c ↦ SSet.toTopSimplex.hom.app c.right.obj.unop ≫ resolutionInterpolationPiece X c)

private def resolutionInterpolationDegree (X : SSet.{u}) (n : SimplexCategory) :
    TopCat.of ((realizeDegrees.obj (simplexResolution X)).obj (op n) × SimplexCategory.toTop.{u}.obj n) ⟶
      TopCat.of C(unitInterval, realization.obj X) := by
  let T := StdSimplex ℝ (Fin (n.len + 1))
  haveI : LocallyCompactSpace T :=
    (StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin (n.len + 1))).locallyCompactSpace
  haveI : LocallyCompactSpace (SimplexCategory.toTop.{u}.obj n) :=
    (Homeomorph.ulift (X := T)).locallyCompactSpace_iff.mpr inferInstance
  exact TopCat.ofHom ((isColimitOfHasCoproductOfPreservesColimit realization
    (simplexResolutionSummand X (op n))).desc (resolutionInterpolationCofan X n)).hom.uncurry

private theorem resolutionInterpolationDegree_apply (X : SSet.{u}) {n : SimplexCategory}
    (c : (nerve X.Elements).obj (op n)) (p : SimplexCategory.toTop.{u}.obj n)
    (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) (t : unitInterval) :
    resolutionInterpolationDegree X n (resolutionEntry X c q, p) t =
      resolutionInterpolationPoint X c p q t := by
  have h := (isColimitOfHasCoproductOfPreservesColimit realization
    (simplexResolutionSummand X (op n))).fac (resolutionInterpolationCofan X n) ⟨c⟩
  have h' := congrArg (fun k : realization.obj (simplexResolutionSummand X (op n) c) ⟶
      TopCat.of C(SimplexCategory.toTop.{u}.obj n, C(unitInterval, realization.obj X)) ↦
      k (SSet.toTopSimplex.inv.app c.right.obj.unop q) p t) h
  have he := ConcreteCategory.congr_hom (SSet.toTopSimplex.inv_hom_id_app c.right.obj.unop) q
  change resolutionInterpolationDegree X n (resolutionEntry X c q, p) t =
    resolutionInterpolationPiece X c (SSet.toTopSimplex.hom.app _ (SSet.toTopSimplex.inv.app _ q)) p t at h'
  change SSet.toTopSimplex.hom.app _ (SSet.toTopSimplex.inv.app _ q) = q at he
  rw [he] at h'
  exact h'

private theorem everyResolutionEntry (X : SSet.{u}) (n : SimplexCategory)
    (z : (realizeDegrees.obj (simplexResolution X)).obj (op n)) :
    ∃ (c : (nerve X.Elements).obj (op n)) (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop),
      resolutionEntry X c q = z := by
  let s := simplexResolutionSummand X (op n)
  have h := isColimitOfPreserves (forget TopCat)
    (isColimitOfHasCoproductOfPreservesColimit realization s)
  obtain ⟨⟨c⟩, x, hx⟩ := Types.jointly_surjective_of_isColimit h z
  refine ⟨c, SSet.toTopSimplex.hom.app c.right.obj.unop x, ?_⟩
  exact (ConcreteCategory.congr_hom (((reassoc_of% SSet.toTopSimplex.hom_inv_id_app)
    c.right.obj.unop (realization.map (Sigma.ι s c)))) x).trans hx

private theorem resolutionEntry_map (X : SSet.{u}) {m n : SimplexCategory} (f : m ⟶ n)
    (c : (nerve X.Elements).obj (op n)) (q : SimplexCategory.toTop.{u}.obj c.right.obj.unop) :
    (realizeDegrees.obj (simplexResolution X)).map f.op (resolutionEntry X c q) =
      resolutionEntry X ((nerve X.Elements).map f.op c)
        (SimplexCategory.toTop.map (lastArrow f.op c).hom.unop q) := by
  let s := simplexResolutionSummand X (op n)
  let r := simplexResolutionSummand X (op m)
  let d : (nerve X.Elements).obj (op m) := (nerve X.Elements).map f.op c
  let g := (lastArrow f.op c).hom.unop
  let v := (simplexResolution X).map f.op
  have hs : Sigma.ι s c ≫ v = SSet.stdSimplex.map g ≫ Sigma.ι r d :=
    Sigma.ι_comp_desc _ _
  have h : SSet.toTopSimplex.inv.app _ ≫ realization.map (Sigma.ι s c) ≫ realization.map v =
      SimplexCategory.toTop.map g ≫ SSet.toTopSimplex.inv.app _ ≫ realization.map (Sigma.ι r d) := by
    have hn : SSet.toTopSimplex.inv.app c.right.obj.unop ≫ realization.map (SSet.stdSimplex.map g) =
        SimplexCategory.toTop.map g ≫ SSet.toTopSimplex.inv.app d.right.obj.unop :=
      (SSet.toTopSimplex.inv.naturality g).symm
    rw [← realization.map_comp, hs, realization.map_comp, ← Category.assoc, hn, Category.assoc]
  exact ConcreteCategory.congr_hom h q

private theorem resolutionInterpolationCondition (X : SSet.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) :
    ((realizationIntegrand (realizeDegrees.obj (simplexResolution X))).map f.op).app m ≫
        resolutionInterpolationDegree X m =
      ((realizationIntegrand (realizeDegrees.obj (simplexResolution X))).obj (op n)).map f ≫
        resolutionInterpolationDegree X n := by
  ext ⟨z, p⟩ : 1
  apply ContinuousMap.ext
  intro t
  obtain ⟨c, q, rfl⟩ := everyResolutionEntry X n z
  change resolutionInterpolationDegree X m
      ((realizeDegrees.obj (simplexResolution X)).map f.op (resolutionEntry X c q), p) t =
    resolutionInterpolationDegree X n (resolutionEntry X c q, SimplexCategory.toTop.map f p) t
  rw [resolutionEntry_map, resolutionInterpolationDegree_apply, resolutionInterpolationDegree_apply]
  exact resolutionInterpolationPoint_naturality X f c p q t

private def resolutionInterpolationMap (X : SSet.{u}) :
    realizeSimplicialSpaceFunctor.obj (realizeDegrees.obj (simplexResolution X)) ⟶
      TopCat.of C(unitInterval, realization.obj X) :=
  coend.desc (F := realizationIntegrand (realizeDegrees.obj (simplexResolution X)))
    (resolutionInterpolationDegree X) (fun _ _ g ↦ resolutionInterpolationCondition X g)

theorem simplexResolutionInterpolation : HomotopyColimitSpec.simplexResolutionInterpolation.{u} := by
  intro X
  refine ⟨(resolutionInterpolationMap X).hom.uncurry.comp ContinuousMap.prodSwap, ?_⟩
  intro n c p q
  have happ (t : unitInterval) : resolutionInterpolationMap X (resolutionChart X c p q) t =
      resolutionInterpolationPoint X c p q t := by
    have h := coend.ι_desc (F := realizationIntegrand (realizeDegrees.obj (simplexResolution X)))
      (resolutionInterpolationDegree X) (fun _ _ g ↦ resolutionInterpolationCondition X g) n
    exact (congrArg (fun f : _ ⟶ TopCat.of C(unitInterval, realization.obj X) ↦
      f (resolutionEntry X c q, p) t) h).trans (resolutionInterpolationDegree_apply X c p q t)
  have h₀ : simplexInterpolation 0 (SimplexCategory.toTop.map
        (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p)
      (SimplexCategory.toTop.map (resolutionCrossArrow c).hom.unop q) =
        SimplexCategory.toTop.map (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p := by
    apply ULift.ext
    simp [simplexInterpolation]
  have h₁ : simplexInterpolation 1 (SimplexCategory.toTop.map
        (firstVertexSimplex (c ⋙ Functor.Elements.π X)) p)
      (SimplexCategory.toTop.map (resolutionCrossArrow c).hom.unop q) =
        SimplexCategory.toTop.map (resolutionCrossArrow c).hom.unop q := by
    apply ULift.ext
    simp [simplexInterpolation]
  constructor
  · exact (happ 0).trans (congrArg (simplexMap c.left.val) h₀)
  · have he := ConcreteCategory.congr_hom
      (simplexOperators (X := X) (resolutionCrossArrow c).hom.unop c.left.val) q
    exact (happ 1).trans ((congrArg (simplexMap c.left.val) h₁).trans
      (he.trans (congrArg (fun v ↦ simplexMap v q) (resolutionCrossArrow c).map_val)))

private theorem simplexResolutionProjectionHomotopy (X : SSet.{u}) :
    Nonempty (((simplexResolutionForgetRealized X) ≫
      realization.map (simplexCategoryFirstVertex X)).hom.Homotopy
      (simplexResolutionAugmentationRealized X).hom) := by
  obtain ⟨H, h⟩ := simplexResolutionInterpolation X
  refine ⟨⟨H, ?_, ?_⟩⟩
  · intro x
    obtain ⟨n, ⟨z, p⟩, rfl⟩ := everyCoendRealizationPoint (realizeDegrees.obj (simplexResolution X)) x
    obtain ⟨c, q, rfl⟩ := everyResolutionEntry X n z
    change H (0, resolutionChart X c p q) =
      realization.map (simplexCategoryFirstVertex X)
        (simplexResolutionForgetRealized X (resolutionChart X c p q))
    rw [simplexResolutionForgetRealized_apply, simplexCategoryFirstVertex_apply]
    exact (h n c p q).1
  · intro x
    obtain ⟨n, ⟨z, p⟩, rfl⟩ := everyCoendRealizationPoint (realizeDegrees.obj (simplexResolution X)) x
    obtain ⟨c, q, rfl⟩ := everyResolutionEntry X n z
    change H (1, resolutionChart X c p q) = simplexResolutionAugmentationRealized X (resolutionChart X c p q)
    rw [simplexResolutionAugmentationRealized_apply]
    exact (h n c p q).2

open HomotopyColimitSpec (replacementSetSummand replacementSetOperator firstVertexSetComparison)

private def replacementSliceMap {J : Type v} [Category.{w} J]
    (B : J ⥤ SSet.{max u v w}) (k : SimplexCategoryᵒᵖ) :
    nerve (B.flip.obj k).Elements ⟶ (simplicialSetReplacement.{u,v,w} B).flip.obj k where
  app n := ↾fun c ↦ (Sigma.ι (replacementSetSummand.{u,v,w} B n)
    (c ⋙ Functor.Elements.π (B.flip.obj k))).app k c.left.val
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro c
    let F := B.flip.obj k
    let b := c ⋙ Functor.Elements.π F
    let d := (nerve F.Elements).map f c
    let a := initialArrow f c
    let s := replacementSetSummand.{u,v,w} B n
    let t := replacementSetSummand.{u,v,w} B m
    let i := Sigma.ι t (d ⋙ Functor.Elements.π F)
    have h := Sigma.ι_comp_desc (f := s)
      (fun e ↦ B.map (initialArrow f e) ≫ Sigma.ι t ((nerve J).map f e)) b
    have he := congrArg (fun z : s b ⟶ ∐ t ↦ z.app k c.left.val) h
    change i.app k d.left.val =
      ((Sigma.ι s b ≫ replacementSetOperator.{u,v,w} B f).app k) c.left.val
    refine (congrArg (fun x : F.obj d.left.obj ↦ i.app k x) a.map_val.symm).trans ?_
    exact he.symm

private theorem replacementSliceMap_isIso {J : Type v} [Category.{w} J]
    (B : J ⥤ SSet.{max u v w}) (k : SimplexCategoryᵒᵖ) :
    IsIso (replacementSliceMap.{u,v,w} B k) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  let F := B.flip.obj k
  let E := (evaluation SimplexCategoryᵒᵖ (Type (max u v w))).obj k
  let s := replacementSetSummand.{u,v,w} B n
  let p := PreservesCoproduct.iso E s ≪≫ Types.coproductIso.{max v w,max u v w} (fun c ↦ (s c).obj k)
  rw [isIso_iff_bijective]
  refine (p.toEquiv.bijective.of_comp_iff' _).mp ?_
  let e : (nerve F.Elements).obj n ≃ (Σ c, (s c).obj k) :=
    (elementsStringEquiv.{u,v,w} F n).symm
  convert e.bijective using 1
  funext c
  let b := c ⋙ Functor.Elements.π F
  change p.hom ((E.map (Sigma.ι s b)) c.left.val) = ⟨b, c.left.val⟩
  have h := map_ι_comp_inv_sigmaComparison E s b
  simp only [← PreservesCoproduct.inv_hom, IsIso.Iso.inv_inv] at h
  exact ConcreteCategory.congr_hom
    ((reassoc_of% h) _ |>.trans (Types.coproductIso_ι_comp_hom.{max v w,max u v w} _ b)) c.left.val

theorem firstVertexSetComparison_onSlices :
    HomotopyColimitSpec.firstVertexSetComparisonOnSlices.{u} := by
  intro B k
  have : IsIso (replacementSliceMap B k) := replacementSliceMap_isIso B k
  let e := asIso (replacementSliceMap B k)
  refine ⟨e, fun _ _ ↦ rfl, ?_⟩
  intro n c
  let F := B.flip.obj k
  let b := c ⋙ Functor.Elements.π F
  let s := replacementSetSummand.{u,0,0} B n
  change ((Sigma.ι s b ≫ (firstVertexSetComparison.app B).app n).app k) c.left.val =
    F.map (firstVertexSimplex b).op c.left.val
  simp only [firstVertexSetComparison, Sigma.ι_comp_desc]
  rfl

private theorem firstVertexSetComparison_slice_factors (B : SimplicialObject SSet.{u})
    (k : SimplexCategoryᵒᵖ) :
    replacementSliceMap B k ≫
      ((flipFunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)).map (firstVertexSetComparison.app B)).app k =
      simplexCategoryFirstVertex (B.flip.obj k) := by
  ext n : 1
  apply ConcreteCategory.hom_ext
  intro c
  let F := B.flip.obj k
  let b := c ⋙ Functor.Elements.π F
  let s := replacementSetSummand.{u,0,0} B n
  change ((Sigma.ι s b ≫ (firstVertexSetComparison.app B).app n).app k) c.left.val =
    F.map (firstVertexSimplex b).op c.left.val
  simp only [firstVertexSetComparison, Sigma.ι_comp_desc]
  rfl

end SimplexResolution

section WeakEquivalenceComparison

open HomotopyColimitSpec (realizeDegrees firstVertexSetComparison)

open P202Specs.Topology (CubeMap MovingCubeHomotopy PointedMap cubeClass cubeMap higherInduced componentMap
  IsWeakHomotopyEquivalence)
open P202.Topology (higherBasepointTransport higherInducedFormula higherInduced_comp cubeClass_surjective
  movingCubeLift)

private theorem higherInduced_bijective_along_path {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (g : C(A, B)) (n : ℕ) {a a' : A} (p : Path a a')
    (hg : Function.Bijective (higherInduced n (⟨g, rfl⟩ : PointedMap A B a (g a)))) :
    Function.Bijective (higherInduced n (⟨g, rfl⟩ : PointedMap A B a' (g a'))) := by
  let f : PointedMap A B a (g a) := ⟨g, rfl⟩
  let f' : PointedMap A B a' (g a') := ⟨g, rfl⟩
  obtain ⟨e, he⟩ := higherBasepointTransport n A a a' p
  obtain ⟨e', he'⟩ := higherBasepointTransport n B (g a) (g a') (p.map g.continuous)
  have h : (⇑e' ∘ ⇑(higherInduced n f)) = (⇑(higherInduced n f') ∘ ⇑e) := by
    funext z
    obtain ⟨q, rfl⟩ := cubeClass_surjective z
    obtain ⟨q', ⟨H⟩⟩ := movingCubeLift n A a a' p q
    have K : MovingCubeHomotopy (p.map g.continuous) (cubeMap f q) (cubeMap f' q') :=
      { toFun := fun z ↦ g (H.toHomotopy z)
        continuous_toFun := g.continuous.comp H.toHomotopy.continuous
        map_zero_left := fun t ↦ congrArg g (H.toHomotopy.apply_zero t)
        map_one_left := fun t ↦ congrArg g (H.toHomotopy.apply_one t)
        boundary := fun t z hz ↦ congrArg g (H.boundary t z hz) }
    change e' (higherInduced n f (cubeClass q)) = higherInduced n f' (e (cubeClass q))
    rw [he q q' ⟨H⟩, higherInducedFormula, higherInducedFormula]
    exact he' _ _ ⟨K⟩
  apply (Function.Bijective.of_comp_iff _ e.bijective).mp
  rw [← h]
  exact e'.bijective.comp hg

private theorem weakHomotopyEquivalence_of_precomp {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    (f : C(A, B)) (g : C(B, C)) (hf : IsWeakHomotopyEquivalence f)
    (hgf : IsWeakHomotopyEquivalence (g.comp f)) : IsWeakHomotopyEquivalence g := by
  refine ⟨(Function.Bijective.of_comp_iff _ hf.1).mp
    (by simpa only [P202.Topology.componentMap_comp] using hgf.1), ?_⟩
  intro n b
  obtain ⟨a', ha'⟩ := hf.1.surjective (ZerothHomotopy.mk b)
  obtain ⟨a, rfl⟩ := ZerothHomotopy.mk_surjective a'
  have hab : Joined (f a) b := Quotient.exact ha'
  apply higherInduced_bijective_along_path g n hab.somePath
  let fa : PointedMap A B a (f a) := ⟨f, rfl⟩
  let ga : PointedMap B C (f a) (g (f a)) := ⟨g, rfl⟩
  apply (Function.Bijective.of_comp_iff (higherInduced n ga) (hf.2 n a)).mp
  have hb := hgf.2 n a
  change Function.Bijective (higherInduced n (ga.comp fa)) at hb
  simpa only [higherInduced_comp, MonoidHom.coe_comp] using hb

private theorem simplexCategoryFirstVertex_weakEquivalence_of_projections (X : SSet.{u})
    (hF : IsWeakEquivalence (simplexResolutionForgetRealized X).hom)
    (hA : IsWeakEquivalence (simplexResolutionAugmentationRealized X).hom) :
    IsWeakEquivalence (realization.map (simplexCategoryFirstVertex X)).hom := by
  apply (whiteheadCompatibility _).mpr
  apply weakHomotopyEquivalence_of_precomp (simplexResolutionForgetRealized X).hom
  · exact (whiteheadCompatibility _).mp hF
  · obtain ⟨H⟩ := simplexResolutionProjectionHomotopy X
    exact P202.Topology.weakHomotopyEquivalence_of_homotopic ⟨H.symm⟩ ((whiteheadCompatibility _).mp hA)

private theorem homotopyEquivalence_isWeakEquivalence {A B : Type*}
    [TopologicalSpace A] [TopologicalSpace B] (e : ContinuousMap.HomotopyEquiv A B) :
    IsWeakEquivalence e.toFun := by
  let f := e.toFun
  let g := e.invFun
  have hl : IsWeakHomotopyEquivalence (g.comp f) :=
    P202.Topology.weakHomotopyEquivalence_of_homotopic e.left_inv.symm
      (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl A))
  have hr : IsWeakHomotopyEquivalence (f.comp g) :=
    P202.Topology.weakHomotopyEquivalence_of_homotopic e.right_inv.symm
      (P202.Topology.homeomorph_weakHomotopyEquivalence (Homeomorph.refl B))
  apply (whiteheadCompatibility _).mpr
  constructor
  · have h₁ : Function.Bijective (componentMap g ∘ componentMap f) := by simpa using hl.1
    have h₂ : Function.Bijective (componentMap f ∘ componentMap g) := by simpa using hr.1
    exact h₁.of_comp_left h₂.injective.of_comp
  · intro n a
    let fa : PointedMap A B a (f a) := ⟨f, rfl⟩
    let ga : PointedMap B A (f a) (g (f a)) := ⟨g, rfl⟩
    let fb : PointedMap A B (g (f a)) (f (g (f a))) := ⟨f, rfl⟩
    have h₁ : Function.Bijective ((higherInduced n ga).comp (higherInduced n fa)) := by
      rw [← higherInduced_comp]
      exact hl.2 n a
    have h₂ : Function.Bijective ((higherInduced n fb).comp (higherInduced n ga)) := by
      rw [← higherInduced_comp]
      exact hr.2 n (f a)
    change Function.Bijective (⇑(higherInduced n ga) ∘ ⇑(higherInduced n fa)) at h₁
    change Function.Bijective (⇑(higherInduced n fb) ∘ ⇑(higherInduced n ga)) at h₂
    change Function.Bijective (higherInduced n fa)
    exact h₁.of_comp_left h₂.injective.of_comp

/-- The realized coherent stage maps to its strict replacement by a homotopy equivalence. -/
theorem coherentStrictStage_weakEquivalence : HomotopyColimitSpec.coherentStrictStageWeakEquivalence.{u} := by
  intro D _ X d
  obtain ⟨r, H, hir, h₀, h₁⟩ := coherentStrictStage_simplicialDeformation X d
  let i := coherentStrictStageMap X d
  have hleft : realization.map i ≫ realization.map r = 𝟙 _ := by
    rw [← realization.map_comp, hir, realization.map_id]
  have hright := (simplicialCylinderHomotopy H h₀ h₁).symm
  rw [realization.map_comp, realization.map_id] at hright
  refine homotopyEquivalence_isWeakEquivalence
    ⟨(realization.map i).hom, (realization.map r).hom, ?_, hright⟩
  change (realization.map i ≫ realization.map r).hom.Homotopic _
  rw [hleft]
  exact ContinuousMap.Homotopic.refl _

private theorem isoHom_isWeakEquivalence {A B : TopCat.{u}} (e : A ≅ B) :
    IsWeakEquivalence e.hom.hom :=
  (whiteheadCompatibility _).mpr (P202.Topology.homeomorph_weakHomotopyEquivalence (TopCat.homeoOfIso e))

private theorem weakEquivalence_comp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsWeakEquivalence f.hom) (hg : IsWeakEquivalence g.hom) :
    IsWeakEquivalence (f ≫ g).hom :=
  (whiteheadCompatibility _).mpr (P202.Topology.weakHomotopyEquivalence_comp _ _
    ((whiteheadCompatibility _).mp hf) ((whiteheadCompatibility _).mp hg))

private theorem weakEquivalence_of_precomp {A B C : TopCat.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (hf : IsWeakEquivalence f.hom) (hfg : IsWeakEquivalence (f ≫ g).hom) :
    IsWeakEquivalence g.hom :=
  (whiteheadCompatibility _).mpr (weakHomotopyEquivalence_of_precomp _ _
    ((whiteheadCompatibility _).mp hf) ((whiteheadCompatibility _).mp hfg))

private abbrev iteratedRealization : SimplicialObject SSet.{u} ⥤ TopCat.{u} :=
  realizeDegrees ⋙ realizeSimplicialSpaceFunctor

private abbrev flipBisimplicial : SimplicialObject SSet.{u} ⥤ SimplicialObject SSet.{u} :=
  flipFunctor SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)

open HomotopyColimitSpec (iteratedRealizationChart realizationIntegrand)

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedRealizationChart_horizontal (B : SimplicialObject SSet.{u})
    {m m' n : SimplexCategory} (f : m' ⟶ m) (a : (B.obj (op m)).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj m') (q : SimplexCategory.toTop.{u}.obj n) :
    iteratedRealizationChart B ((B.map f.op).app (op n) a) p q =
      iteratedRealizationChart B a (SimplexCategory.toTop.map f p) q := by
  have h := ConcreteCategory.congr_hom (simplexMapNaturality (B.map f.op) a) q
  have he := ConcreteCategory.congr_hom (coend.condition (realizationIntegrand (realizeDegrees.obj B)) f)
    (simplexMap a q, p)
  change realizationInclusion (realizeDegrees.obj B) m'
      (realization.map (B.map f.op) (simplexMap a q), p) =
    iteratedRealizationChart B a (SimplexCategory.toTop.map f p) q at he
  exact (congrArg (fun x ↦ realizationInclusion (realizeDegrees.obj B) m' (x, p)) h.symm).trans he

private theorem iteratedRealizationChart_vertical (B : SimplicialObject SSet.{u})
    {m n n' : SimplexCategory} (f : n' ⟶ n) (a : (B.obj (op m)).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj m) (q : SimplexCategory.toTop.{u}.obj n') :
    iteratedRealizationChart B ((B.obj (op m)).map f.op a) p q =
      iteratedRealizationChart B a p (SimplexCategory.toTop.map f q) :=
  congrArg (fun x ↦ realizationInclusion (realizeDegrees.obj B) m (x, p))
    (ConcreteCategory.congr_hom (simplexOperators f a) q).symm

set_option backward.isDefEq.respectTransparency false in
private theorem iteratedRealizationChart_map {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)
    {m n : SimplexCategory} (a : (A.obj (op m)).obj (op n))
    (p : SimplexCategory.toTop.{u}.obj m) (q : SimplexCategory.toTop.{u}.obj n) :
    iteratedRealization.map f (iteratedRealizationChart A a p q) =
      iteratedRealizationChart B ((f.app (op m)).app (op n) a) p q := by
  have h := ConcreteCategory.congr_hom
    (HomotopyColimitSpec.realizationInclusion_naturality (realizeDegrees.map f) m) (simplexMap a q, p)
  exact h.trans (congrArg (fun x ↦ realizationInclusion (realizeDegrees.obj B) m (x, p))
    (ConcreteCategory.congr_hom (simplexMapNaturality (f.app (op m)) a) q))

private theorem everyIteratedRealizationChart (B : SimplicialObject SSet.{u})
    (x : iteratedRealization.obj B) :
    ∃ (m n : SimplexCategory) (a : (B.obj (op m)).obj (op n))
      (p : SimplexCategory.toTop.{u}.obj m) (q : SimplexCategory.toTop.{u}.obj n),
      iteratedRealizationChart B a p q = x := by
  obtain ⟨m, ⟨z, p⟩, rfl⟩ := everyCoendRealizationPoint (realizeDegrees.obj B) x
  obtain ⟨n, a, q, rfl⟩ := everyRealizationPoint z
  exact ⟨m, n, a, p, q, rfl⟩

private def interchangeOnSimplex (B : SimplicialObject SSet.{u}) {m n : SimplexCategory}
    (a : (B.obj (op m)).obj (op n)) :
    SimplexCategory.toTop.{u}.obj n ⟶ TopCat.of C(SimplexCategory.toTop.{u}.obj m,
      iteratedRealization.obj B.flip) := by
  let P := SimplexCategory.toTop.{u}.obj m
  let Q := SimplexCategory.toTop.{u}.obj n
  let T := iteratedRealization.obj B.flip
  let f : C(Q × P, T) :=
    ⟨fun z ↦ iteratedRealizationChart B.flip a z.1 z.2,
      (realizationInclusion (realizeDegrees.obj B.flip) n).hom.continuous.comp
        (((simplexMap (X := B.flip.obj (op n)) a).hom.continuous.comp continuous_snd).prodMk continuous_fst)⟩
  exact TopCat.ofHom (X := Q) (Y := TopCat.of C(P, T)) f.curry

set_option backward.isDefEq.respectTransparency false in
private def interchangeCocone (B : SimplicialObject SSet.{u}) (m : SimplexCategory) :
    Cocone (simplexDiagram (B.obj (op m))) where
  pt := TopCat.of C(SimplexCategory.toTop.{u}.obj m, iteratedRealization.obj B.flip)
  ι :=
    { app j := interchangeOnSimplex B j.unop.val
      naturality j k f := by
        ext q : 1
        apply ContinuousMap.ext
        intro p
        let g := f.unop.hom.unop
        let a := k.unop.val
        let b := j.unop.val
        have h := iteratedRealizationChart_horizontal B.flip g a q p
        have hb : ((B.flip).map g.op).app (op m) a = b := f.unop.map_val
        change iteratedRealizationChart B.flip a (SimplexCategory.toTop.map g q) p =
          iteratedRealizationChart B.flip b q p
        exact h.symm.trans (congrArg (fun z ↦ iteratedRealizationChart B.flip z q p) hb) }

private def interchangeDegree (B : SimplicialObject SSet.{u}) (m : SimplexCategory) :
    TopCat.of ((realizeDegrees.obj B).obj (op m) × SimplexCategory.toTop.{u}.obj m) ⟶
      iteratedRealization.obj B.flip := by
  let T := Convexity.StdSimplex ℝ (Fin (m.len + 1))
  haveI : LocallyCompactSpace T :=
    (Convexity.StdSimplex.isClosedEmbedding_toFun_comp_weights ℝ (Fin (m.len + 1))).locallyCompactSpace
  haveI : LocallyCompactSpace (SimplexCategory.toTop.{u}.obj m) :=
    (Homeomorph.ulift (X := T)).locallyCompactSpace_iff.mpr inferInstance
  exact TopCat.ofHom ((realizationCoconeIsColimit (B.obj (op m))).desc (interchangeCocone B m)).hom.uncurry

private theorem interchangeDegree_apply (B : SimplicialObject SSet.{u}) {m n : SimplexCategory}
    (a : (B.obj (op m)).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
    (q : SimplexCategory.toTop.{u}.obj n) :
    interchangeDegree B m (simplexMap a q, p) = iteratedRealizationChart B.flip a q p :=
  congrArg (fun f : SimplexCategory.toTop.{u}.obj n ⟶
    TopCat.of C(SimplexCategory.toTop.{u}.obj m, iteratedRealization.obj B.flip) ↦ f q p)
    ((realizationCoconeIsColimit (B.obj (op m))).fac (interchangeCocone B m)
      (op ((B.obj (op m)).elementsMk (op n) a)))

set_option backward.isDefEq.respectTransparency false in
private theorem interchangeDegree_condition (B : SimplicialObject SSet.{u}) {m n : SimplexCategory}
    (f : m ⟶ n) :
    ((realizationIntegrand (realizeDegrees.obj B)).map f.op).app m ≫ interchangeDegree B m =
      ((realizationIntegrand (realizeDegrees.obj B)).obj (op n)).map f ≫ interchangeDegree B n := by
  ext ⟨z, p⟩ : 1
  obtain ⟨k, a, q, rfl⟩ := everyRealizationPoint z
  have ha := ConcreteCategory.congr_hom (simplexMapNaturality (B.map f.op) a) q
  change realization.map (B.map f.op) (simplexMap a q) = simplexMap ((B.map f.op).app (op k) a) q at ha
  change interchangeDegree B m (realization.map (B.map f.op) (simplexMap a q), p) =
    interchangeDegree B n (simplexMap a q, SimplexCategory.toTop.map f p)
  rw [ha, interchangeDegree_apply, interchangeDegree_apply]
  exact iteratedRealizationChart_vertical B.flip f a q p

private def interchangeMap (B : SimplicialObject SSet.{u}) :
    iteratedRealization.obj B ⟶ iteratedRealization.obj B.flip :=
  coend.desc (F := realizationIntegrand (realizeDegrees.obj B))
    (interchangeDegree B) (fun _ _ f ↦ interchangeDegree_condition B f)

private theorem interchangeMap_apply (B : SimplicialObject SSet.{u}) {m n : SimplexCategory}
    (a : (B.obj (op m)).obj (op n)) (p : SimplexCategory.toTop.{u}.obj m)
    (q : SimplexCategory.toTop.{u}.obj n) :
    interchangeMap B (iteratedRealizationChart B a p q) =
      iteratedRealizationChart B.flip a q p := by
  have h := coend.ι_desc (F := realizationIntegrand (realizeDegrees.obj B)) (interchangeDegree B)
    (fun _ _ f ↦ interchangeDegree_condition B f) m
  exact (ConcreteCategory.congr_hom h (simplexMap a q, p)).trans (interchangeDegree_apply B a p q)

private def iteratedRealizationInterchangeIso :
    flipBisimplicial.{u} ⋙ iteratedRealization ≅ iteratedRealization :=
  NatIso.ofComponents (fun B ↦
    { hom := interchangeMap B.flip
      inv := interchangeMap B
      hom_inv_id := by
        ext x : 1
        obtain ⟨m, n, a, p, q, rfl⟩ := everyIteratedRealizationChart B.flip x
        change interchangeMap B (interchangeMap B.flip (iteratedRealizationChart B.flip a p q)) = _
        rw [interchangeMap_apply]
        change interchangeMap B (iteratedRealizationChart B a q p) = iteratedRealizationChart B.flip a p q
        exact interchangeMap_apply B a q p
      inv_hom_id := by
        ext x : 1
        obtain ⟨m, n, a, p, q, rfl⟩ := everyIteratedRealizationChart B x
        change interchangeMap B.flip (interchangeMap B (iteratedRealizationChart B a p q)) = _
        rw [interchangeMap_apply, interchangeMap_apply]
        rfl }) (by
    intro A B f
    ext x : 1
    obtain ⟨m, n, a, p, q, rfl⟩ := everyIteratedRealizationChart A.flip x
    let f' : A.flip ⟶ B.flip := flipBisimplicial.map f
    change interchangeMap B.flip (iteratedRealization.map f' (iteratedRealizationChart A.flip a p q)) =
      iteratedRealization.map f (interchangeMap A.flip (iteratedRealizationChart A.flip a p q))
    rw [iteratedRealizationChart_map f' a p q, interchangeMap_apply, interchangeMap_apply]
    exact (iteratedRealizationChart_map f a q p).symm)

theorem iteratedRealization_interchange : HomotopyColimitSpec.iteratedRealizationInterchange.{u} :=
  ⟨iteratedRealizationInterchangeIso, fun B _ _ a p q ↦ interchangeMap_apply B a p q⟩

private def IteratedRealizationPreservesWeakEquivalencesByDegree : Prop :=
  ∀ {A B : SimplicialObject SSet.{u}} (f : A ⟶ B),
    (∀ n, IsWeakEquivalence (realization.map (f.app n)).hom) →
      IsWeakEquivalence (iteratedRealization.map f).hom

private abbrev bisimplicialRealizationIntegrand (X : SimplicialObject TopCat.{u}) :=
  Functor.curry.obj (X.prod SimplexCategory.toTop ⋙ TopologyBisimplicialSpec.topologicalProduct)

set_option backward.isDefEq.respectTransparency false in
private def realizationIntegrandIso (X : SimplicialObject TopCat.{u}) :
    realizationIntegrand X ≅ bisimplicialRealizationIntegrand X :=
  NatIso.ofComponents (fun n ↦ NatIso.ofComponents (fun m ↦ Iso.refl _) (by
    intro m m' g
    ext ⟨x, t⟩ : 1
    change (x, SimplexCategory.toTop.map g t) = (X.map (𝟙 n) x, SimplexCategory.toTop.map g t)
    rw [X.map_id]
    rfl)) (by
    intro n n' g
    ext m ⟨x, t⟩ : 2
    change (X.map g x, t) = (X.map g x, SimplexCategory.toTop.map (𝟙 m) t)
    rw [SimplexCategory.toTop.map_id]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison of the coends is induced by identity maps on the products with simplices. -/
private def simplicialSpaceRealizationIso :
    realizeSimplicialSpaceFunctor.{u} ≅ TopologyBisimplicialSpec.simplicialSpaceRealization.{u} :=
  NatIso.ofComponents (fun X ↦ (coendFunctor _ _).mapIso (realizationIntegrandIso X)) (by
    intro X Y f
    change coend.map (HomotopyColimitSpec.realizationIntegrandMap f) ≫
          coend.map (realizationIntegrandIso Y).hom =
      coend.map (realizationIntegrandIso X).hom ≫ coend.map (Functor.curry.map
        (Functor.whiskerRight (NatTrans.prod f (𝟙 _)) TopologyBisimplicialSpec.topologicalProduct))
    rw [coend.map_comp, coend.map_comp]
    congr 1)

private theorem simplicialSpaceRealizationIso_onCharts (X : SimplicialObject TopCat.{u})
    (n : SimplexCategory) : realizationInclusion X n ≫ simplicialSpaceRealizationIso.hom.app X =
      coend.ι (bisimplicialRealizationIntegrand X) n := by
  change coend.ι (realizationIntegrand X) n ≫ coend.map (realizationIntegrandIso X).hom = _
  rw [coend.ι_map]
  exact Category.id_comp _

private def rowsOfUncurryingIso :
    𝟭 (SimplicialObject SSet.{u}) ≅ Functor.uncurry ⋙ TopologyBisimplicialSpec.rows :=
  Functor.currying.unitIso

private def iteratedRealizationModelIso :
    iteratedRealization.{u} ≅ Functor.uncurry ⋙ TopologyBisimplicialSpec.iteratedRealization.{u} :=
  let e := rowsOfUncurryingIso.{u}
  NatIso.ofComponents (fun X ↦
    iteratedRealization.mapIso (e.app X) ≪≫
      simplicialSpaceRealizationIso.app (realizeDegrees.obj ((Functor.uncurry ⋙
        TopologyBisimplicialSpec.rows).obj X))) (by
    intro X Y f
    change iteratedRealization.map f ≫ iteratedRealization.map (e.hom.app Y) ≫ _ =
      (iteratedRealization.map (e.hom.app X) ≫ _) ≫ _
    have he := e.hom.naturality f
    change f ≫ e.hom.app Y = e.hom.app X ≫ (Functor.uncurry ⋙ TopologyBisimplicialSpec.rows).map f at he
    rw [← Category.assoc, ← iteratedRealization.map_comp, he,
      iteratedRealization.map_comp, Category.assoc, Category.assoc]
    exact congrArg (iteratedRealization.map (e.hom.app X) ≫ ·)
      (simplicialSpaceRealizationIso.hom.naturality
        (realizeDegrees.map ((Functor.uncurry ⋙ TopologyBisimplicialSpec.rows).map f))))

set_option backward.isDefEq.respectTransparency false in
theorem iteratedRealization_modelComparison : HomotopyColimitSpec.iteratedRealizationModelComparison.{u} := by
  refine ⟨iteratedRealizationModelIso, ?_⟩
  intro B m n a p q
  let B' := TopologyBisimplicialSpec.rows.obj (Functor.uncurry.obj B)
  let e : B ⟶ B' := rowsOfUncurryingIso.hom.app B
  let X := realizeDegrees.obj (TopologyBisimplicialSpec.rows.obj (Functor.uncurry.obj B))
  change simplicialSpaceRealizationIso.hom.app X
    (iteratedRealization.map e (iteratedRealizationChart B a p q)) = _
  refine (congrArg (fun z : iteratedRealization.obj B' ↦ simplicialSpaceRealizationIso.hom.app X z)
    (iteratedRealizationChart_map e a p q)).trans ?_
  exact ConcreteCategory.congr_hom (simplicialSpaceRealizationIso_onCharts X m)
    (simplexMap ((e.app (op m)).app (op n) a) q, p)

private theorem iteratedRealization_preserves_degreewise_weakEquivalences :
    IteratedRealizationPreservesWeakEquivalencesByDegree.{u} := by
  intro A B f hf
  let f' : Functor.uncurry.obj A ⟶ Functor.uncurry.obj B := Functor.uncurry.map f
  obtain ⟨e, _⟩ := diagonalIteratedComparison.{u}
  have hdiag := bisimplicialWeakEquivalence f' (Or.inl (fun n ↦ by
    let a := (rowsOfUncurryingIso.app A).app n
    let b := (rowsOfUncurryingIso.app B).app n
    have h := NatTrans.congr_app (rowsOfUncurryingIso.hom.naturality f) n
    change f.app n ≫ b.hom = a.hom ≫ (TopologyBisimplicialSpec.rows.map f').app n at h
    change IsWeakEquivalence (realization.map ((TopologyBisimplicialSpec.rows.map f').app n)).hom
    apply weakEquivalence_of_precomp (realization.map a.hom) _
      (isoHom_isWeakEquivalence (realization.mapIso a))
    rw [← realization.map_comp, ← h, realization.map_comp]
    exact weakEquivalence_comp _ _ (hf n) (isoHom_isWeakEquivalence (realization.mapIso b))))
  have hiter : IsWeakEquivalence (TopologyBisimplicialSpec.iteratedRealization.map f').hom := by
    apply weakEquivalence_of_precomp (e.hom.app _) _ (isoHom_isWeakEquivalence (e.app _))
    rw [← e.hom.naturality f']
    exact weakEquivalence_comp _ _ hdiag (isoHom_isWeakEquivalence (e.app _))
  let c := iteratedRealizationModelIso.{u}
  have hfactor : c.hom.app A ≫ TopologyBisimplicialSpec.iteratedRealization.map f' ≫
      c.inv.app B = iteratedRealization.map f := by
    have h := c.hom.naturality f
    change iteratedRealization.map f ≫ c.hom.app B =
      c.hom.app A ≫ TopologyBisimplicialSpec.iteratedRealization.map f' at h
    rw [← Category.assoc, ← h, Category.assoc, c.hom_inv_id_app, Category.comp_id]
  exact hfactor ▸ weakEquivalence_comp _ _ (isoHom_isWeakEquivalence (c.app A))
    (weakEquivalence_comp _ _ hiter (isoHom_isWeakEquivalence (c.app B).symm))

private theorem iteratedRealization_weakEquivalence_of_flipped
    (h : IteratedRealizationPreservesWeakEquivalencesByDegree.{u})
    (e : flipBisimplicial.{u} ⋙ iteratedRealization ≅ iteratedRealization)
    {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)
    (hf : ∀ n, IsWeakEquivalence (realization.map ((flipBisimplicial.map f).app n)).hom) :
    IsWeakEquivalence (iteratedRealization.map f).hom := by
  apply weakEquivalence_of_precomp (e.hom.app A) _ (isoHom_isWeakEquivalence (e.app A))
  rw [← e.hom.naturality f]
  exact weakEquivalence_comp _ _ (h (flipBisimplicial.map f) hf) (isoHom_isWeakEquivalence (e.app B))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem simplicialComparison_of_iteratedRealization
    (h : IteratedRealizationPreservesWeakEquivalencesByDegree.{u}) :
    HomotopyColimitSpec.simplicialComparisonForRealizedSimplicialSets.{u} := by
  let e := iteratedRealizationInterchangeIso.{u}
  have firstVertexWeak (X : SSet.{u}) : IsWeakEquivalence (realization.map (simplexCategoryFirstVertex X)).hom := by
    apply simplexCategoryFirstVertex_weakEquivalence_of_projections
    · apply weakEquivalence_comp
      · apply h
        intro n
        obtain ⟨w, hw⟩ := simplexResolutionForget_onRealizedDegrees X n
        rw [← hw]
        exact homotopyEquivalence_isWeakEquivalence w
      · exact isoHom_isWeakEquivalence (realizeSimplicialSpaceFunctor.mapIso
          (realizedConstantToDiscrete (nerve X.Elements)) ≪≫ discreteRealizationIso (nerve X.Elements))
    · unfold simplexResolutionAugmentationRealized
      rw [realizeSimplicialSpaceFunctor.map_comp, Category.assoc]
      apply weakEquivalence_comp
      · apply iteratedRealization_weakEquivalence_of_flipped h e
        intro k
        obtain ⟨w, hw⟩ := simplexResolutionAugmentation_onRealizedDegrees X k
        rw [← hw]
        exact homotopyEquivalence_isWeakEquivalence w
      · exact isoHom_isWeakEquivalence (realizeSimplicialSpaceFunctor.mapIso (realizeDegreesConstantIso X) ≪≫
          (constantRealizationIso (realization.obj X)).symm)
  intro B
  obtain ⟨r, hr⟩ := simplicialComparison_factorsThroughFirstVertex.{u}
  rw [hr B]
  apply weakEquivalence_comp _ _ (isoHom_isWeakEquivalence (r.app B))
  apply iteratedRealization_weakEquivalence_of_flipped h e
  intro k
  have : IsIso (replacementSliceMap B k) := replacementSliceMap_isIso B k
  apply weakEquivalence_of_precomp (realization.map (replacementSliceMap B k)) _
    (isoHom_isWeakEquivalence (realization.mapIso (asIso (replacementSliceMap B k))))
  rw [← realization.map_comp, firstVertexSetComparison_slice_factors]
  exact firstVertexWeak (B.flip.obj k)

/-- The canonical map from the homotopy colimit of realized rows to their ordinary realization
is a weak equivalence. -/
theorem simplicialComparison_weakEquivalence :
    HomotopyColimitSpec.simplicialComparisonForRealizedSimplicialSets.{u} :=
  simplicialComparison_of_iteratedRealization iteratedRealization_preserves_degreewise_weakEquivalences

end WeakEquivalenceComparison

section CoherentTotalComparison

set_option backward.isDefEq.respectTransparency false

variable {D : Type u} [Category.{u} D]

open HomotopyColimitSpec (initialArrow realizationIntegrand realizeDegrees replacementSetSummand
  replacementSetOperator)

private def coherentReplacementAugmentation (X : CoherentSpaceDiagram (nerve D)) :
    simplicialSetReplacement.{u,u,u} (coherentStrictReplacement X) ⟶
      (Functor.const SimplexCategoryᵒᵖ).obj X.obj.left where
  app n := Sigma.desc fun c ↦ (coherentStrictAugmentation X).app c.left
  naturality n m g := by
    apply Sigma.hom_ext
    intro c
    let F := coherentStrictReplacement X
    let a := coherentStrictAugmentation X
    change Sigma.ι (replacementSetSummand.{u,u,u} F n) c ≫ replacementSetOperator.{u,u,u} F g ≫
        Sigma.desc (fun b ↦ a.app b.left) = Sigma.ι _ c ≫ Sigma.desc (fun b ↦ a.app b.left) ≫ 𝟙 _
    simpa only [replacementSetOperator, Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.comp_id]
      using (a.naturality (initialArrow g c)).trans (Category.comp_id _)

private theorem coherentReplacementAugmentation_ι (X : CoherentSpaceDiagram (nerve D))
    {n : SimplexCategoryᵒᵖ} (c : (nerve D).obj n) :
    Sigma.ι (replacementSetSummand.{u,u,u} (coherentStrictReplacement X) n) c ≫
        (coherentReplacementAugmentation X).app n = (coherentStrictAugmentation X).app c.left :=
  Sigma.ι_comp_desc _ _

private theorem coherentStrictTotalMap_factor (X : CoherentSpaceDiagram (nerve D)) :
    coherentStrictTotalMap X =
      (realizedReplacementIso.{u,u,u} (coherentStrictReplacement X)).hom ≫
        iteratedRealization.map (coherentReplacementAugmentation X) ≫
        ((realizeSimplicialSpaceFunctor.mapIso (realizeDegreesConstantIso X.obj.left)) ≪≫
          (constantRealizationIso (realization.obj X.obj.left)).symm).hom := by
  let F := coherentStrictReplacement X
  let R := simplicialReplacement.{u,u,u} (F ⋙ realization)
  let T := (Functor.const SimplexCategoryᵒᵖ).obj (realization.obj X.obj.left)
  let j := (realizedReplacementSimplicialIso.{u,u,u} F).hom
  let g := realizeDegrees.map (coherentReplacementAugmentation X)
  let q := (realizeDegreesConstantIso X.obj.left).hom
  change coend.desc (F := realizationIntegrand R) _ _ = realizeSimplicialSpaceFunctor.map j ≫
    realizeSimplicialSpaceFunctor.map g ≫ realizeSimplicialSpaceFunctor.map q ≫
      constantRealizationProjection (realization.obj X.obj.left)
  rw [← Category.assoc, ← Category.assoc, ← realizeSimplicialSpaceFunctor.map_comp,
    ← realizeSimplicialSpaceFunctor.map_comp]
  apply coend.hom_ext
  intro n
  change coend.ι (realizationIntegrand R) n ≫ coend.desc (F := realizationIntegrand R) _ _ =
    realizationInclusion R n ≫ realizeSimplicialSpaceFunctor.map ((j ≫ g) ≫ q) ≫
      constantRealizationProjection (realization.obj X.obj.left)
  rw [coend.ι_desc, ← Category.assoc, HomotopyColimitSpec.realizationInclusion_naturality, Category.assoc]
  change _ = _ ≫ coend.ι (realizationIntegrand T) n ≫
    coend.desc (F := realizationIntegrand T) _ _
  rw [coend.ι_desc]
  ext ⟨⟨c, x⟩, t⟩ : 1
  change realization.map ((coherentStrictAugmentation X).app c.left) x =
    realization.map ((coherentReplacementAugmentation X).app (op n)) (j.app (op n) ⟨c, x⟩)
  have h := ConcreteCategory.congr_hom (realizedReplacementDegreeIso_ι.{u,u,u} F c) x
  change j.app (op n) ⟨c, x⟩ = realization.map (Sigma.ι (replacementSetSummand.{u,u,u} F (op n)) c) x at h
  rw [h]
  let i := Sigma.ι (replacementSetSummand.{u,u,u} F (op n)) c
  let a := (coherentReplacementAugmentation X).app (op n)
  exact ((congrArg (fun f : F.obj c.left ⟶ X.obj.left ↦ realization.map f x)
    (coherentReplacementAugmentation_ι X c).symm).trans
      (ConcreteCategory.congr_hom (realization.map_comp i a) x))

/-- A disjoint union of covariant representables, indexed by the labels of a slice. -/
private def representableSum {A : Type u} (base : A → D) : D ⥤ Type u where
  obj d := Σ a : A, base a ⟶ d
  map g := ↾fun x ↦ ⟨x.1, x.2 ≫ g⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, f⟩
    exact congrArg (Sigma.mk a) (Category.comp_id f)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, h⟩
    exact congrArg (Sigma.mk a) (Category.assoc h f g).symm

private def representableSumLabel {A : Type u} (base : A → D) :
    (representableSum base).Elements ⥤ Discrete A where
  obj x := Discrete.mk x.val.1
  map f := Discrete.eqToHom (congrArg Sigma.fst f.map_val)
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def representableSumSection {A : Type u} (base : A → D) :
    Discrete A ⥤ (representableSum base).Elements :=
  Discrete.functor fun a ↦ (representableSum base).elementsMk (base a) ⟨a, 𝟙 _⟩

private def representableSumContraction {A : Type u} (base : A → D) :
    representableSumLabel base ⋙ representableSumSection base ⟶ 𝟭 _ where
  app x := Functor.Elements.homMk x.val.2 (by
    change (⟨x.val.1, 𝟙 _ ≫ x.val.2⟩ : (representableSum base).obj x.obj) = x.val
    rw [Category.id_comp]
    cases x.val
    rfl)
  naturality := by
    rintro @⟨d, ⟨a, h⟩⟩ @⟨e, ⟨b, j⟩⟩ f
    have hf : (⟨a, h ≫ f.hom⟩ : (representableSum base).obj e) = ⟨b, j⟩ := f.map_val
    have hab := congrArg Sigma.fst hf
    change a = b at hab
    subst b
    have hj : h ≫ f.hom = j := by injection hf
    apply Functor.Elements.hom_ext
    let P := representableSumLabel base
    let Q := representableSumSection base
    change (Q.map (P.map f)).hom ≫ j = h ≫ f.hom
    have hh : P.map f = 𝟙 (Discrete.mk a) := Subsingleton.elim _ _
    rw [hh]
    exact (congrArg (fun g : Q.obj (Discrete.mk a) ⟶ Q.obj (Discrete.mk a) ↦ g.hom ≫ j)
      (Q.map_id (Discrete.mk a))).trans ((Category.id_comp j).trans hj.symm)

private def nerveLabelMap {A C : Type u} [Category.{u} C] (P : C ⥤ Discrete A) :
    nerve C ⟶ (Functor.const SimplexCategoryᵒᵖ).obj A where
  app n := ↾fun c ↦ (P.obj c.left).as
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro c
    exact Discrete.eq_of_hom (P.map (initialArrow f c)) |>.symm

private def nerveLabelSection {A C : Type u} [Category.{u} C] (Q : Discrete A ⥤ C) :
    (Functor.const SimplexCategoryᵒᵖ).obj A ⟶ nerve C where
  app n := ↾fun a ↦ (Functor.const (Fin (n.unop.len + 1))).obj (Q.obj (Discrete.mk a))
  naturality _ _ _ := rfl

private theorem nerveLabelMap_weakEquivalence {A C : Type u} [Category.{u} C]
    (P : C ⥤ Discrete A) (Q : Discrete A ⥤ C)
    (h : ∀ a, (P.obj (Q.obj (Discrete.mk a))).as = a) (η : P ⋙ Q ⟶ 𝟭 C) :
    IsWeakEquivalence (realization.map (nerveLabelMap P)).hom := by
  let a := nerveLabelMap P
  let s := nerveLabelSection Q
  have hleft : a ≫ s = nerveMap (P ⋙ Q) := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro c
    change (Functor.const _).obj (Q.obj (P.obj c.left)) = c ⋙ (P ⋙ Q)
    have hc : (Functor.const _).obj (P.obj c.left) = c ⋙ P := by
      refine CategoryTheory.Functor.ext (fun i ↦
        Discrete.ext (Discrete.eq_of_hom (P.map (c.map (homOfLE (Fin.zero_le i)))))) ?_
      intros
      exact Subsingleton.elim _ _
    have hq : (Functor.const (Fin (n.unop.len + 1))).obj (Q.obj (P.obj c.left)) =
        (Functor.const (Fin (n.unop.len + 1))).obj (P.obj c.left) ⋙ Q := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
      intros
      simp
    exact hq.trans (congrArg (· ⋙ Q) hc)
  have hright : s ≫ a = 𝟙 _ := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro x
    exact h x
  have ht := classifyingNatTrans η
  change (realization.map (nerveMap (P ⋙ Q))).hom.Homotopic
    (realization.map (nerveMap (𝟭 C))).hom at ht
  have hId : nerveMap (𝟭 C) = 𝟙 (nerve C) := nerveFunctor.map_id (Cat.of C)
  rw [← hleft, hId, realization.map_comp, realization.map_id] at ht
  refine homotopyEquivalence_isWeakEquivalence ⟨(realization.map a).hom, (realization.map s).hom, ht, ?_⟩
  change (realization.map s ≫ realization.map a).hom.Homotopic _
  rw [← realization.map_comp, hright, realization.map_id]
  exact ContinuousMap.Homotopic.refl _

private theorem strictStageEvaluatedPullback (X : CoherentSpaceDiagram (nerve D))
    (k : SimplexCategoryᵒᵖ) (d : D) : IsPullback
      ((pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k)
      ((coherentStrictAugmentation X).app d |>.app k)
      ((nerveMap (Over.forget d)).app k) (X.obj.hom.app k) :=
  (IsPullback.of_hasPullback (nerveMap (Over.forget d)) X.obj.hom).map ((evaluation _ _).obj k)

private abbrev sliceFinalObject (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ)
    (x : X.obj.left.obj k) : D := (X.obj.hom.app k x).right

private theorem strictStageChart_exists (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ)
    (d : D) (x : X.obj.left.obj k) (a : sliceFinalObject X k x ⟶ d) :
    ∃ z : ((coherentStrictReplacement X).obj d).obj k,
      (pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k z =
        commaString (𝟭 D) d (X.obj.hom.app k x) a ∧
      ((coherentStrictAugmentation X).app d).app k z = x :=
  Types.exists_of_isPullback (strictStageEvaluatedPullback X k d) _ x rfl

private def strictStageChart (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ)
    (d : D) (x : X.obj.left.obj k) (a : sliceFinalObject X k x ⟶ d) :
    ((coherentStrictReplacement X).obj d).obj k :=
  Classical.choose (strictStageChart_exists X k d x a)

private theorem strictStageChart_fst (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ)
    (d : D) (x : X.obj.left.obj k) (a : sliceFinalObject X k x ⟶ d) :
    (pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k (strictStageChart X k d x a) =
      commaString (𝟭 D) d (X.obj.hom.app k x) a :=
  (Classical.choose_spec (strictStageChart_exists X k d x a)).1

private theorem strictStageChart_snd (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ)
    (d : D) (x : X.obj.left.obj k) (a : sliceFinalObject X k x ⟶ d) :
    ((coherentStrictAugmentation X).app d).app k (strictStageChart X k d x a) = x :=
  (Classical.choose_spec (strictStageChart_exists X k d x a)).2

private def strictStageSliceEquiv (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ) (d : D) :
    (representableSum (sliceFinalObject X k)).obj d ≃ ((coherentStrictReplacement X).obj d).obj k :=
  Equiv.ofBijective (fun p ↦ strictStageChart X k d p.1 p.2) (by
    constructor
    · rintro ⟨x, a⟩ ⟨y, b⟩ h
      change strictStageChart X k d x a = strictStageChart X k d y b at h
      have hlabel := congrArg (fun z ↦ ((coherentStrictAugmentation X).app d).app k z) h
      rw [strictStageChart_snd, strictStageChart_snd] at hlabel
      subst y
      have hf := congrArg (fun z ↦ (pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k z) h
      rw [strictStageChart_fst, strictStageChart_fst] at hf
      let e := commaStringEquiv (𝟭 D) d k
      have he : (⟨X.obj.hom.app k x, a⟩ : Σ c : (nerve D).obj k, (𝟭 D).obj c.right ⟶ d) =
          ⟨X.obj.hom.app k x, b⟩ := by
        apply e.symm.injective
        exact hf
      have hab : a = b := by injection he
      exact congrArg (Sigma.mk x) hab
    · intro z
      let c := (pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k z
      let x := ((coherentStrictAugmentation X).app d).app k z
      have h : c ⋙ Over.forget d = X.obj.hom.app k x :=
        ConcreteCategory.congr_hom (strictStageEvaluatedPullback X k d).w z
      have hc : ∃ a : (X.obj.hom.app k x).right ⟶ d,
          commaString (𝟭 D) d (X.obj.hom.app k x) a = c := by
        rw [← h]
        exact ⟨c.right.hom, commaString_reconstruct (𝟭 D) d c⟩
      obtain ⟨a, ha⟩ := hc
      exact ⟨⟨x, a⟩, Types.ext_of_isPullback (strictStageEvaluatedPullback X k d)
        ((strictStageChart_fst X k d x a).trans ha) (strictStageChart_snd X k d x a)⟩)

private theorem commaString_mapOver {d e : D} (g : d ⟶ e) {k : SimplexCategoryᵒᵖ}
    (c : (nerve D).obj k) (a : c.right ⟶ d) :
    (commaString (𝟭 D) d c a ⋙ Over.map g : (nerve (Over e)).obj k) =
      commaString (𝟭 D) e c (a ≫ g) := by
  let i := commaStringEquiv (𝟭 D) e k
  apply i.injective
  change i _ = i (i.symm ⟨c, a ≫ g⟩)
  rw [Equiv.apply_symm_apply]
  refine Sigma.ext (by rfl) ?_
  apply heq_of_eq
  change (c.map (𝟙 _) ≫ a) ≫ g = a ≫ g
  rw [c.map_id, Category.id_comp]

/-- A stage in a fixed simplex degree has one representable for each simplex of
the total space, based at the last object of its image in the index nerve. -/
private def strictStageSliceIso (X : CoherentSpaceDiagram (nerve D)) (k : SimplexCategoryᵒᵖ) :
    representableSum (sliceFinalObject X k) ≅ (coherentStrictReplacement X).flip.obj k :=
  NatIso.ofComponents (fun d ↦ (strictStageSliceEquiv X k d).toIso) (by
    intro d e g
    apply ConcreteCategory.hom_ext
    rintro ⟨x, a⟩
    let F := coherentStrictReplacement X
    let z := strictStageChart X k d x a
    change strictStageChart X k e x (a ≫ g) = (F.map g).app k z
    apply Types.ext_of_isPullback (strictStageEvaluatedPullback X k e)
    · have hf : F.map g ≫ pullback.fst (nerveMap (Over.forget e)) X.obj.hom =
          pullback.fst (nerveMap (Over.forget d)) X.obj.hom ≫ nerveMap (Over.map g) :=
        pullback.lift_fst _ _ _
      have h := congrArg (fun f : F.obj d ⟶ nerve (Over e) ↦ f.app k z) hf
      change (pullback.fst (nerveMap (Over.forget e)) X.obj.hom).app k ((F.map g).app k z) =
        (pullback.fst (nerveMap (Over.forget d)) X.obj.hom).app k z ⋙ Over.map g at h
      rw [h, strictStageChart_fst, strictStageChart_fst, commaString_mapOver]
    · have hs : F.map g ≫ (coherentStrictAugmentation X).app e =
          (coherentStrictAugmentation X).app d :=
        ((coherentStrictAugmentation X).naturality g).trans (Category.comp_id _)
      have h := congrArg (fun f : F.obj d ⟶ X.obj.left ↦ f.app k z) hs
      change ((coherentStrictAugmentation X).app e).app k ((F.map g).app k z) =
        ((coherentStrictAugmentation X).app d).app k z at h
      exact (strictStageChart_snd X k e x (a ≫ g)).trans
        ((strictStageChart_snd X k d x a).symm.trans h.symm))

private theorem coherentReplacementAugmentation_onSlices (X : CoherentSpaceDiagram (nerve D))
    (k : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (realization.map ((flipBisimplicial.map (coherentReplacementAugmentation X)).app k)).hom := by
  let F := coherentStrictReplacement X
  let base := sliceFinalObject X k
  let e := strictStageSliceIso X k
  let i := nerveFunctor.mapIso (Functor.elementsFunctor.mapIso e)
  have : IsIso (replacementSliceMap.{u,u,u} F k) := replacementSliceMap_isIso.{u,u,u} F k
  let j := i ≪≫ asIso (replacementSliceMap.{u,u,u} F k)
  let a := (flipBisimplicial.map (coherentReplacementAugmentation X)).app k
  have h : j.hom ≫ a = nerveLabelMap (representableSumLabel base) := by
    ext n : 1
    apply ConcreteCategory.hom_ext
    intro c
    let b : (nerve (F.flip.obj k).Elements).obj n := c ⋙ e.hom.mapElements
    let r : (nerve D).obj n := b ⋙ Functor.Elements.π (F.flip.obj k)
    change ((Sigma.ι (replacementSetSummand.{u,u,u} F n) r ≫
        (coherentReplacementAugmentation X).app n).app k) b.left.val = c.left.val.1
    rw [coherentReplacementAugmentation_ι]
    exact strictStageChart_snd X k c.left.obj c.left.val.1 c.left.val.2
  apply weakEquivalence_of_precomp (realization.map j.hom) _ (isoHom_isWeakEquivalence (realization.mapIso j))
  rw [← realization.map_comp, h]
  exact nerveLabelMap_weakEquivalence (representableSumLabel base) (representableSumSection base)
    (fun _ ↦ rfl) (representableSumContraction base)

/-- The strict replacement of a coherent diagram on a nerve gives the same homotopy colimit. -/
theorem coherentStrictTotal_weakEquivalence : HomotopyColimitSpec.coherentStrictTotalWeakEquivalence.{u} := by
  intro D _ X
  change IsWeakEquivalence (coherentStrictTotalMap X).hom
  rw [coherentStrictTotalMap_factor]
  apply weakEquivalence_comp _ _ (isoHom_isWeakEquivalence (realizedReplacementIso.{u,u,u} _))
  apply weakEquivalence_comp _ _
  · exact iteratedRealization_weakEquivalence_of_flipped iteratedRealization_preserves_degreewise_weakEquivalences
      iteratedRealizationInterchangeIso _ (coherentReplacementAugmentation_onSlices X)
  · exact isoHom_isWeakEquivalence
      (realizeSimplicialSpaceFunctor.mapIso (realizeDegreesConstantIso X.obj.left) ≪≫
        (constantRealizationIso (realization.obj X.obj.left)).symm)

end CoherentTotalComparison

section Latching

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec
  (DegeneracyIndex degeneracyIndexDegree degeneracyCocone horizontalDegeneracies)

private def degeneracyIndexMk {m n : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (hf : Epi f) (hlt : m < n) : DegeneracyIndex n :=
  ⟨Over.mk f.op, hf, hlt⟩

private abbrev degeneracyAt (B : SimplicialObject SSet.{u}) (n : ℕ)
    (k : SimplexCategoryᵒᵖ) : DegeneracyIndex n ⥤ Type u :=
  (degeneracyIndexDegree n ⋙ B) ⋙ (evaluation _ _).obj k

/-- Reduce a representative of the latching colimit by writing its label as
a degeneracy of a nondegenerate simplex in the same vertical degree. -/
private theorem degeneracyClass_normal (B : SimplicialObject SSet.{u})
    {n : ℕ} (k : SimplexCategoryᵒᵖ) (a : DegeneracyIndex n)
    (x : (degeneracyAt B n k).obj a) :
    ∃ (m : ℕ) (f : ⦋n⦌ ⟶ ⦋m⦌) (hf : Epi f) (hlt : m < n)
      (y : SSet.nonDegenerate (B.flip.obj k) m),
      (B.map a.obj.hom).app k x = (B.map f.op).app k y.val ∧
        (degeneracyAt B n k).ιColimitType a x =
        (degeneracyAt B n k).ιColimitType (degeneracyIndexMk f hf hlt) y.val := by
  let X : SSet.{u} := B.flip.obj k
  let l := a.obj.left.unop.len
  obtain ⟨m, g, hg, y, hy⟩ := X.exists_nonDegenerate (n := l) x
  let f := a.obj.hom.unop ≫ g
  have : Epi a.obj.hom.unop := a.property.1
  have hf : Epi f := inferInstanceAs (Epi (a.obj.hom.unop ≫ g))
  have hlt : m < n := (SimplexCategory.len_le_of_epi g).trans_lt a.property.2
  let b := degeneracyIndexMk f hf hlt
  let φ : b ⟶ a := ObjectProperty.homMk (Over.homMk g.op rfl)
  change x = (degeneracyAt B n k).map φ y.val at hy
  refine ⟨m, f, hf, hlt, y, ?_, ?_⟩
  · change (B.map a.obj.hom).app k x = (B.map (g.op ≫ a.obj.hom)).app k y.val
    rw [B.map_comp]
    exact congrArg ((B.map a.obj.hom).app k) hy
  · rw [hy]
    exact (degeneracyAt B n k).ιColimitType_map φ y.val

private theorem degeneracyAt_isColimit (B : SimplicialObject SSet.{u})
    (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    Nonempty (IsColimit (((evaluation _ _).obj k).mapCocone (degeneracyCocone B n))) := by
  let c := ((evaluation _ _).obj k).mapCocone (degeneracyCocone B n)
  let F := degeneracyAt B n k
  change Nonempty (IsColimit c)
  apply (Types.isColimit_iff_coconeTypesIsColimit c).mpr
  let ct := F.coconeTypesEquiv.symm c
  change ct.IsColimit
  constructor
  constructor
  · intro p q he
    obtain ⟨a, x, rfl⟩ := F.ιColimitType_jointly_surjective p
    obtain ⟨b, y, rfl⟩ := F.ιColimitType_jointly_surjective q
    have he' : (B.map a.obj.hom).app k x = (B.map b.obj.hom).app k y :=
      congrArg (fun z : ct.pt ↦ z.val) he
    obtain ⟨m, f, hf, hm, x', hx, hnormx⟩ := degeneracyClass_normal B k a x
    obtain ⟨l, g, hg, hl, y', hy, hnormy⟩ := degeneracyClass_normal B k b y
    let X : SSet.{u} := B.flip.obj k
    let z : X _⦋n⦌ := (B.map a.obj.hom).app k x
    have h₁ : z = X.map f.op x' := hx
    have h₂ : z = X.map g.op y' := he'.trans hy
    have hdim := X.unique_nonDegenerate_dim z f x' h₁ g y' h₂
    subst l
    have hsimplex := X.unique_nonDegenerate_simplex z f x' h₁ g y' h₂
    have hmap := X.unique_nonDegenerate_map z f x' h₁ g y' h₂
    subst g
    subst y'
    exact hnormx.trans hnormy.symm
  · apply ct.descColimitType_surjective_iff.mpr
    intro z
    let X : SSet.{u} := B.flip.obj k
    have hz : (z.val : X _⦋n⦌) ∈ X.degenerate n := z.property
    obtain ⟨m, hm, f, hf, x, hx⟩ := (X.mem_degenerate_iff z.val).mp hz
    refine ⟨degeneracyIndexMk f hf hm, x, ?_⟩
    exact Subtype.ext hx

/-- The latching object is the vertical subcomplex formed by the horizontal
degeneracies, including the empty latching object in degree zero. -/
theorem horizontalDegeneracyColimit : HomotopyColimitSpec.horizontalDegeneracyColimit.{u} := by
  intro B n
  exact ⟨evaluationJointlyReflectsColimits _ fun k ↦ (degeneracyAt_isColimit B n k).some⟩

theorem realizedHorizontalDegeneracyColimit :
    HomotopyColimitSpec.realizedHorizontalDegeneracyColimit.{u} := by
  intro B n
  obtain ⟨h⟩ := horizontalDegeneracyColimit B n
  exact ⟨⟨isColimitOfPreserves realization h⟩, inferInstance⟩

end Latching

section PathComponents

set_option backward.isDefEq.respectTransparency false

open HomotopyColimitSpec (realizationIntegrand simplexFirstVertex initialArrow)

private theorem realizationPoints_joined (X : SimplicialObject TopCat.{u})
    (n : SimplexCategory) (x : X.obj (op n)) (s t : SimplexCategory.toTop.{u}.obj n) :
    Joined (realizationInclusion X n (x, s)) (realizationInclusion X n (x, t)) :=
  (PathConnectedSpace.joined s t).map
    ((realizationInclusion X n).hom.continuous.comp (continuous_const.prodMk continuous_id))

private def simplexVertex (n : SimplexCategory) (i : Fin (n.len + 1)) :
    SimplexCategory.toTop.{u}.obj n :=
  ULift.up (Convexity.StdSimplex.single i)

private theorem realization_at_vertex (X : SimplicialObject TopCat.{u})
    (n : SimplexCategory) (x : X.obj (op n)) (i : Fin (n.len + 1)) :
    realizationInclusion X n (x, simplexVertex n i) =
      realizationInclusion X ⦋0⦌
        (X.map ((⦋0⦌).const n i).op x, simplexFirstVertex ⦋0⦌) := by
  let f := (⦋0⦌).const n i
  have h := ConcreteCategory.congr_hom (coend.condition (realizationIntegrand X) f)
    (x, simplexFirstVertex ⦋0⦌)
  change realizationInclusion X ⦋0⦌ (X.map f.op x, simplexFirstVertex ⦋0⦌) =
    realizationInclusion X n (x, SimplexCategory.toTop.map f (simplexFirstVertex ⦋0⦌)) at h
  have ht : SimplexCategory.toTop.map f (simplexFirstVertex ⦋0⦌) = simplexVertex n i := by
    apply ULift.ext
    exact Convexity.StdSimplex.map_single _ _
  rw [ht] at h
  exact h.symm

private theorem replacement_at_vertex (X : SimplicialObject TopCat.{u}) (n : SimplexCategory)
    (c : (nerve SimplexCategoryᵒᵖ).obj (op n)) (x : X.obj c.left) (i : Fin (n.len + 1)) :
    realizationInclusion (simplicialReplacement.{u,0,0} X) n (⟨c, x⟩, simplexVertex n i) =
      homotopyColimitInclusion.{u,0,0} X (c.obj i) (X.map (c.map (homOfLE (Fin.zero_le i))) x) := by
  rw [realization_at_vertex]
  have h : (nerve SimplexCategoryᵒᵖ).map ((⦋0⦌).const n i).op c =
      ComposableArrows.mk₀ (c.obj i) := ComposableArrows.ext₀ rfl
  change realizationInclusion (simplicialReplacement.{u,0,0} X) ⦋0⦌
      (⟨(nerve SimplexCategoryᵒᵖ).map ((⦋0⦌).const n i).op c,
        X.map (c.map (homOfLE (Fin.zero_le i))) x⟩, simplexFirstVertex ⦋0⦌) = _
  let y := X.map (c.map (homOfLE (Fin.zero_le i))) x
  have hs : (⟨(nerve SimplexCategoryᵒᵖ).map ((⦋0⦌).const n i).op c, y⟩ :
      (simplicialReplacement.{u,0,0} X).obj (op ⦋0⦌)) = ⟨ComposableArrows.mk₀ (c.obj i), y⟩ :=
    Sigma.ext h HEq.rfl
  have ht : simplexFirstVertex.{u} ⦋0⦌ = ⟨default⟩ := Subsingleton.elim _ _
  exact congrArg (realizationInclusion (simplicialReplacement.{u,0,0} X) ⦋0⦌) (Prod.ext hs ht)

private theorem hocolimStageClass_morphism (X : SimplicialObject TopCat.{u})
    {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (x : X.obj n) :
    ZerothHomotopy.mk (homotopyColimitInclusion.{u,0,0} X n x) =
      ZerothHomotopy.mk (homotopyColimitInclusion.{u,0,0} X m (X.map f x)) := by
  let R := simplicialReplacement.{u,0,0} X
  let c := ComposableArrows.mk₁ f
  have h := realizationPoints_joined R ⦋1⦌ (⟨c, x⟩ : R.obj (op ⦋1⦌))
    (simplexVertex ⦋1⦌ 0) (simplexVertex ⦋1⦌ 1)
  rw [replacement_at_vertex, replacement_at_vertex] at h
  have h0 : c.map (homOfLE (Fin.zero_le (0 : Fin 2))) = 𝟙 n := c.map_id _
  rw [h0] at h
  change Joined (homotopyColimitInclusion.{u,0,0} X n (X.map (𝟙 n) x))
    (homotopyColimitInclusion.{u,0,0} X m (X.map f x)) at h
  rw [X.map_id] at h
  exact Quotient.sound h

private theorem hocolimStageClass_representative (X : SimplicialObject TopCat.{u})
    (x : homotopyColimit.{u,0,0}.obj X) :
    ∃ (n : SimplexCategory) (y : X.obj (op n)),
      ZerothHomotopy.mk (homotopyColimitInclusion.{u,0,0} X (op n) y) = ZerothHomotopy.mk x := by
  let R := simplicialReplacement.{u,0,0} X
  obtain ⟨k, ⟨⟨c, y⟩, t⟩, h⟩ := everyCoendRealizationPoint R x
  refine ⟨c.left.unop, y, ?_⟩
  have hj := realizationPoints_joined R k (⟨c, y⟩ : R.obj (op k)) (simplexVertex k 0) t
  rw [replacement_at_vertex] at hj
  have h0 : c.map (homOfLE (Fin.zero_le (0 : Fin (k.len + 1)))) = 𝟙 c.left := c.map_id _
  rw [h0] at hj
  change Joined (homotopyColimitInclusion.{u,0,0} X c.left (X.map (𝟙 c.left) y))
    (realizationInclusion R k (⟨c, y⟩, t)) at hj
  rw [X.map_id] at hj
  exact (Quotient.sound hj).trans (congrArg ZerothHomotopy.mk h)

private def discreteComponents (T : TopCat.{u}) : TopCat.{u} :=
  TopCat.discrete.obj (ZerothHomotopy T)

private instance (T : TopCat.{u}) : DiscreteTopology (discreteComponents T) :=
  inferInstanceAs (DiscreteTopology (TopCat.discrete.obj (ZerothHomotopy T)))

private theorem continuous_discreteComponentMap {S : SSet.{u}} {T : TopCat.{u}}
    (f : realization.obj S ⟶ T) :
    @Continuous _ _ (realization.obj S).str (discreteComponents T).str (fun x ↦
      ZerothHomotopy.mk (f x)) := by
  let : TopologicalSpace (ZerothHomotopy T) := (discreteComponents T).str
  refine (TopCat.continuous_iff_of_isColimit (X := discreteComponents T) (realizationCocone S)
    (realizationCoconeIsColimit S) _).mpr ?_
  intro j
  let q : (simplexDiagram S).obj j :=
    simplexFirstVertex j.unop.obj.unop
  let : PathConnectedSpace ((simplexDiagram S).obj j) :=
    inferInstanceAs (PathConnectedSpace (SimplexCategory.toTop.{u}.obj j.unop.obj.unop))
  have hp (p : (simplexDiagram S).obj j) :
      ZerothHomotopy.mk (f ((realizationCocone S).ι.app j p)) =
        ZerothHomotopy.mk (f ((realizationCocone S).ι.app j q)) :=
    Quotient.sound ((PathConnectedSpace.joined p q).map
      (f.hom.continuous.comp ((realizationCocone S).ι.app j).hom.continuous))
  convert (continuous_const (y := (ZerothHomotopy.mk (f ((realizationCocone S).ι.app j q)) :
    discreteComponents T))) using 1
  funext p
  exact hp p

private def classFromRealizationComponent (B : SimplicialObject SSet.{u}) (n : SimplexCategory) :
    TopCat.of ((B ⋙ realization).obj (op n) × SimplexCategory.toTop.{u}.obj n) ⟶
      discreteComponents (homotopyColimit.{u,0,0}.obj (B ⋙ realization)) :=
by
  let T := homotopyColimit.{u,0,0}.obj (B ⋙ realization)
  let S := (B ⋙ realization).obj (op n)
  let Q := SimplexCategory.toTop.{u}.obj n
  let D := discreteComponents T
  let f : S ⟶ T := homotopyColimitInclusion.{u,0,0} (B ⋙ realization) (op n)
  let g : S → D := fun x ↦ ZerothHomotopy.mk (f x)
  have hg : @Continuous S D S.str D.str g := continuous_discreteComponentMap f
  exact TopCat.ofHom (X := TopCat.of (S × Q)) (Y := D)
    ⟨g ∘ Prod.fst, hg.comp continuous_fst⟩

private def classFromRealization (B : SimplicialObject SSet.{u}) :
    realizeSimplicialSpaceFunctor.obj (B ⋙ realization) ⟶
      discreteComponents (homotopyColimit.{u,0,0}.obj (B ⋙ realization)) :=
  let X := B ⋙ realization
  coend.desc (F := realizationIntegrand X) (classFromRealizationComponent B)
    (by
      intro m n f
      ext ⟨x, t⟩ : 1
      exact (hocolimStageClass_morphism X f.op x).symm)

private theorem classFromRealization_onStage (B : SimplicialObject SSet.{u}) (n : SimplexCategory)
    (x : realization.obj (B.obj (op n))) (t : SimplexCategory.toTop.{u}.obj n) :
    classFromRealization B (realizationInclusion (B ⋙ realization) n (x, t)) =
      ZerothHomotopy.mk (homotopyColimitInclusion.{u,0,0} (B ⋙ realization) (op n) x) := by
  change (coend.ι (realizationIntegrand (B ⋙ realization)) n ≫ classFromRealization B) (x, t) = _
  unfold classFromRealization
  rw [coend.ι_desc]
  rfl

private theorem discrete_eq_of_joined {D : TopCat.{u}} [DiscreteTopology D]
    {x y : D} (h : Joined x y) : x = y := by
  let p := h.somePath
  have eq : p 0 = p 1 := PreconnectedSpace.constant
    (inferInstance : PreconnectedSpace unitInterval) p.continuous
  exact p.source.symm.trans (eq.trans p.target)

private theorem classFromRealization_onImage (B : SimplicialObject SSet.{u})
    (x : homotopyColimit.{u,0,0}.obj (B ⋙ realization)) :
    classFromRealization B (simplicialHomotopyColimitComparison (B ⋙ realization) x) =
      ZerothHomotopy.mk x := by
  let X := B ⋙ realization
  obtain ⟨n, y, hy⟩ := hocolimStageClass_representative X x
  have path : Joined (homotopyColimitInclusion.{u,0,0} X (op n) y) x := Quotient.exact hy
  have eq : classFromRealization B (simplicialHomotopyColimitComparison X
        (homotopyColimitInclusion.{u,0,0} X (op n) y)) =
      classFromRealization B (simplicialHomotopyColimitComparison X x) :=
    discrete_eq_of_joined ((path.map (simplicialHomotopyColimitComparison X).hom.continuous).map
      (classFromRealization B).hom.continuous)
  rw [simplicialComparison_onStages, classFromRealization_onStage] at eq
  exact eq.symm.trans hy


/-- The strict-to-ordinary comparison preserves and reflects path components
of every degreewise-realized simplicial object. -/
theorem simplicialComparison_onPathComponents :
    HomotopyColimitSpec.simplicialComparisonOnPathComponents.{u} := by
  intro B
  let X := B ⋙ realization
  let c := simplicialHomotopyColimitComparison X
  constructor
  · intro s t
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective s
    obtain ⟨y, rfl⟩ := ZerothHomotopy.mk_surjective t
    intro h
    have hp : Joined (c x) (c y) := Quotient.exact h
    have hEq := discrete_eq_of_joined (hp.map (classFromRealization B).hom.continuous)
    rw [classFromRealization_onImage, classFromRealization_onImage] at hEq
    exact hEq
  · intro z
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective z
    obtain ⟨n, ⟨y, t⟩, h⟩ := everyCoendRealizationPoint X x
    refine ⟨ZerothHomotopy.mk (homotopyColimitInclusion.{u,0,0} X (op n) y), ?_⟩
    change ZerothHomotopy.mk (c (homotopyColimitInclusion.{u,0,0} X (op n) y)) =
      ZerothHomotopy.mk x
    rw [simplicialComparison_onStages]
    exact (Quotient.sound (realizationPoints_joined X n y (simplexFirstVertex n) t)).trans
      (congrArg ZerothHomotopy.mk h)

end PathComponents

end KTheoryFoundations.Topology
