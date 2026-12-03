import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationTransfer
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialReplacementCollars
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialReplacementSkeleta
import MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CartesianDiagramFibers
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial unitInterval

universe u v w

namespace KTheoryFoundations.Topology

open CoherentDiagramRestriction (IsHomotopyCartesian
  hasRelativeDiskLifting_of_weakEquivalence isWeakEquivalence_of_relativeDiskLifting
  isWeakEquivalence_fiberMap isHomotopyCartesian_of_weakEquivalences
  isHomotopyCartesian_horiz_comp isHomotopyCartesian_of_horiz_comp_right
  isHomotopyCartesian_of_horiz_comp_left)
open KTheoryFoundations.Homotopy (StrictFiber strictFiberInclusion IsQuasifibration restrictProjection)
open private fiberPathCoordinate fiberFamily squareFiberMap isWeakEquivalence_comp cartesian_congr
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

section OrdinaryRealization

open CartesianDiagramFibersSpec
open HomotopyColimitSpec (simplicialComparisonNaturality comparisonOnFiber)

private def fiberHomeomorphOfEq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y z : Y} (h : y = z) : HomotopyFiber f y ≃ₜ HomotopyFiber f z := by
  cases h
  exact Homeomorph.refl _

private theorem fiberHomeomorphOfEq_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} {y z : Y} (h : y = z) (p : HomotopyFiber f y) :
    (fiberHomeomorphOfEq h p).val = p.val := by
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The strict comparison implies its ordinary-realization specialization via
the natural weak equivalence of the two actual realizations. -/
theorem realizedFiberComparison_of_strict
    (H : strictFiberComparison.{u,0,0}) : realizedFiberComparison.{u} := by
  intro X Y α β h n y
  let z := homotopyColimitInclusion.{u,0,0} (Y ⋙ realization) (op n) y
  let A := homotopyColimitFiberMap.{u,0,0} β (op n) y
  let B := comparisonOnFiber simplicialComparison_naturality β z
  have hA : IsWeakEquivalence A := H β h (op n) y
  have hB : IsWeakEquivalence B := by
    apply isWeakEquivalence_fiberMap
    · exact simplicialComparison_weakEquivalence X
    · exact simplicialComparison_weakEquivalence Y
  have e : simplicialHomotopyColimitComparison (Y ⋙ realization) z =
      realizedStageInclusion (Y ⋙ realization) n y :=
    simplicialComparison_onStages (Y ⋙ realization) n y
  let E : HomotopyFiber (realizeSimplicialSpaceFunctor.map β).hom
      (simplicialHomotopyColimitComparison (Y ⋙ realization) z) ≃ₜ
      HomotopyFiber (realizeSimplicialSpaceFunctor.map β).hom
        (realizedStageInclusion (Y ⋙ realization) n y) :=
    fiberHomeomorphOfEq e
  have hE : IsWeakEquivalence (toContinuousMap E) :=
    (whiteheadCompatibility (toContinuousMap E)).2 (P202.Topology.homeomorph_weakHomotopyEquivalence E)
  have hcomp : (toContinuousMap E).comp (B.comp A) = realizedStageFiberMap β n y := by
    ext p : 1
    apply Subtype.ext
    change (fiberHomeomorphOfEq e (B (A p))).val = _
    rw [fiberHomeomorphOfEq_val]
    exact simplicialComparison_onStageFibers simplicialComparison_naturality β n y p
  change IsWeakEquivalence (realizedStageFiberMap β n y)
  rw [← hcomp]
  exact isWeakEquivalence_comp _ _ (isWeakEquivalence_comp _ _ hA hB) hE

end OrdinaryRealization

section CoherentNerveComparison

open CartesianDiagramFibersSpec

set_option backward.isDefEq.respectTransparency false in
/-- For coherent diagrams on a nerve, the strict replacement comparison
transfers a strict fiber theorem whenever the strict replacement squares are
homotopy cartesian. -/
theorem coherentNerveFiberComparison_of_strict
    (H : strictFiberComparison.{u,u,u}) {D : Type u} [Category.{u} D]
    {X Y : CoherentSpaceDiagram (nerve D)} (α : X ⟶ Y)
    (h : HasCartesianTransitions.{u,u,u}
      (Functor.whiskerRight (coherentStrictReplacementMap α) realization))
    (d : D) (y : realization.obj (coherentStage Y (ComposableArrows.mk₀ d))) :
    IsWeakEquivalence (coherentHomotopyColimitFiberMap α (ComposableArrows.mk₀ d) y) := by
  let v := ComposableArrows.mk₀ d
  let sX := realization.map (coherentStrictStageMap X d)
  let sY := realization.map (coherentStrictStageMap Y d)
  let a := Functor.whiskerRight (coherentStrictReplacementMap α) realization
  let hS := congrArg TopCat.Hom.hom ((realization.map_comp _ _).symm.trans
    ((congrArg realization.map (coherentStrictStage_naturality α d)).trans
      (realization.map_comp _ _)))
  let A := fiberMap sX.hom sY.hom hS y
  let B := homotopyColimitFiberMap.{u,u,u} a d (sY y)
  let w := homotopyColimitInclusion.{u,u,u} (coherentStrictReplacement Y ⋙ realization) d (sY y)
  let C := fiberMap (coherentStrictTotalMap X).hom (coherentStrictTotalMap Y).hom
    (congrArg TopCat.Hom.hom (coherentStrictTotal_naturality α)) w
  have hA : IsWeakEquivalence A := isWeakEquivalence_fiberMap _ _ _ _
    (coherentStrictStage_weakEquivalence X d) (coherentStrictStage_weakEquivalence Y d)
  have hB : IsWeakEquivalence B := H a h d (sY y)
  have hC : IsWeakEquivalence C := isWeakEquivalence_fiberMap _ _ _ _
    (coherentStrictTotal_weakEquivalence X) (coherentStrictTotal_weakEquivalence Y)
  have e : coherentStrictTotalMap Y w = coherentHomotopyColimitInclusion Y v y :=
    ConcreteCategory.congr_hom (coherentStrictTotal_onStages Y d) y
  let E : HomotopyFiber ((coherentHomotopyColimit (nerve D)).map α).hom
      (coherentStrictTotalMap Y w) ≃ₜ
      HomotopyFiber ((coherentHomotopyColimit (nerve D)).map α).hom
        (coherentHomotopyColimitInclusion Y v y) := fiberHomeomorphOfEq e
  have hE : IsWeakEquivalence (toContinuousMap E) :=
    (whiteheadCompatibility (toContinuousMap E)).2 (P202.Topology.homeomorph_weakHomotopyEquivalence E)
  have hcomp : (toContinuousMap E).comp (C.comp (B.comp A)) =
      coherentHomotopyColimitFiberMap α v y := by
    ext p : 1
    apply Subtype.ext
    change (fiberHomeomorphOfEq e (C (B (A p)))).val = _
    rw [fiberHomeomorphOfEq_val]
    exact coherentStrictComparison_onStageFibers coherentStrictStage_naturality
      coherentStrictTotal_naturality α d y p
  rw [← hcomp]
  exact isWeakEquivalence_comp _ _
    (isWeakEquivalence_comp _ _ (isWeakEquivalence_comp _ _ hA hB) hC) hE

end CoherentNerveComparison

section HomotopiesOfStrictDiagrams

open HomotopyColimitSpec (initialArrow realizationIntegrand)

variable {J : Type v} [Category.{w} J]
variable {F G : J ⥤ TopCat.{max u v w}}

private def homotopyChart (H : ∀ j, C(I × F.obj j, G.obj j)) (n : SimplexCategory) :
    TopCat.of ((simplicialReplacement.{u,v,w} F).obj (op n) × SimplexCategory.toTop.obj n) ⟶
      TopCat.of C(I, homotopyColimit.{u,v,w}.obj G) :=
  TopCat.ofHom (ContinuousMap.curry
    ⟨fun z ↦ realizationInclusion (simplicialReplacement.{u,v,w} G) n
        (⟨z.1.1.1, H z.1.1.1.left (z.2, z.1.1.2)⟩, z.1.2),
      by
        let T := SimplexCategory.toTop.{max u v w}.obj n
        let A : (nerve J).obj (op n) → Type (max u v w) := fun c ↦ F.obj c.left
        let e : ((Σ c, A c) × T) × I ≃ₜ Σ c, (A c × T) × I :=
          (Homeomorph.sigmaProdDistrib.prodCongr (Homeomorph.refl I)).trans
            Homeomorph.sigmaProdDistrib
        let h : (Σ c, (A c × T) × I) → homotopyColimit.{u,v,w}.obj G :=
          fun z ↦ realizationInclusion (simplicialReplacement.{u,v,w} G) n
            (⟨z.1, H z.1.left (z.2.2, z.2.1.1)⟩, z.2.1.2)
        have hc : Continuous h := by
          apply continuous_sigma
          intro c
          exact (realizationInclusion (simplicialReplacement.{u,v,w} G) n).hom.continuous.comp
            (((continuous_sigmaMk («σ» := fun c : (nerve J).obj (op n) ↦ G.obj c.left) (i := c)).comp ((H c.left).continuous.comp
              (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))).prodMk
                (continuous_snd.comp continuous_fst))
        exact hc.comp e.continuous⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A homotopy of strict natural transformations, natural throughout the
homotopy, induces a homotopy on the actual simplicial replacements. -/
theorem homotopyColimit_homotopic (a b : F ⟶ G)
    (H : ∀ j, C(I × F.obj j, G.obj j))
    (hn : ∀ {i j : J} (f : i ⟶ j) (t : I) (x : F.obj i),
      H j (t, F.map f x) = G.map f (H i (t, x)))
    (h₀ : ∀ i x, H i (0, x) = a.app i x)
    (h₁ : ∀ i x, H i (1, x) = b.app i x) :
    (homotopyColimit.{u,v,w}.map a).hom.Homotopic (homotopyColimit.{u,v,w}.map b).hom := by
  let R := realizationIntegrand (simplicialReplacement.{u,v,w} F)
  let t := homotopyChart.{u,v,w} H
  let K := coend.desc (F := R) t (by
    intro m n f
    ext ⟨⟨c, x⟩, s⟩ k : 2
    let U := simplicialReplacement.{u,v,w} G
    symm
    change realizationInclusion U n (⟨c, H c.left (k, x)⟩, SimplexCategory.toTop.map f s) =
      realizationInclusion U m
        (⟨(nerve J).map f.op c, H ((nerve J).map f.op c).left (k, F.map (initialArrow f.op c) x)⟩, s)
    rw [hn]
    exact (ConcreteCategory.congr_hom (coend.condition (realizationIntegrand U) f)
      (⟨c, H c.left (k, x)⟩, s)).symm)
  let L : C(I × homotopyColimit.{u,v,w}.obj F, homotopyColimit.{u,v,w}.obj G) :=
    K.hom.uncurry.comp ⟨fun z ↦ (z.2, z.1), continuous_snd.prodMk continuous_fst⟩
  have hl (e : I) (β : F ⟶ G) (he : ∀ i x, H i (e, x) = β.app i x) :
      L.comp ⟨fun x ↦ (e, x), continuous_const.prodMk continuous_id⟩ =
        (homotopyColimit.{u,v,w}.map β).hom := by
    let evalAt := TopCat.ofHom (X := TopCat.of C(I, homotopyColimit.{u,v,w}.obj G))
      (Y := homotopyColimit.{u,v,w}.obj G)
      ⟨fun p ↦ p e, continuous_eval_const e⟩
    suffices K ≫ evalAt = homotopyColimit.{u,v,w}.map β from congrArg TopCat.Hom.hom this
    apply coend.hom_ext
    intro n
    rw [← Category.assoc, coend.ι_desc]
    change _ = realizationInclusion (simplicialReplacement.{u,v,w} F) n ≫
      realizeSimplicialSpaceFunctor.map (HomotopyColimitSpec.replacementMap.{u,v,w} β)
    rw [HomotopyColimitSpec.realizationInclusion_naturality]
    ext ⟨⟨c, x⟩, s⟩ : 1
    change realizationInclusion (simplicialReplacement.{u,v,w} G) n
        (⟨c, H c.left (e, x)⟩, s) =
      realizationInclusion (simplicialReplacement.{u,v,w} G) n (⟨c, β.app c.left x⟩, s)
    rw [he]
  exact ⟨{ toContinuousMap := L
           map_zero_left := fun x ↦ DFunLike.congr_fun (hl 0 a h₀) x
           map_one_left := fun x ↦ DFunLike.congr_fun (hl 1 b h₁) x }⟩

end HomotopiesOfStrictDiagrams

section MappingPathReplacement

open CartesianDiagramFibersSpec
open private homotopyEquivalence_isWeakEquivalence
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

variable {J : Type v} [Category.{w} J]
variable {F G : J ⥤ TopCat.{max u v w}} (α : F ⟶ G)

/-- Pairs of a source point and a path starting at its image. -/
def MappingPathSpace {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :=
  {p : A × C(I, B) // p.2 0 = f p.1}

instance {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) :
    TopologicalSpace (MappingPathSpace f) :=
  inferInstanceAs (TopologicalSpace {p : A × C(I, B) // p.2 0 = f p.1})

set_option backward.isDefEq.respectTransparency false in
/-- The natural mapping-path replacement of a diagram map. -/
def mappingPathDiagram : J ⥤ TopCat.{max u v w} where
  obj j := TopCat.of (MappingPathSpace (α.app j).hom)
  map {i j} f := TopCat.ofHom
    ⟨fun p ↦ ⟨(F.map f p.val.1, (G.map f).hom.comp p.val.2),
      (congrArg (G.map f) p.property).trans
        (ConcreteCategory.congr_hom (α.naturality f).symm p.val.1)⟩,
      (((F.map f).hom.continuous.comp continuous_fst).prodMk
        ((ContinuousMap.continuous_postcomp (G.map f).hom).comp continuous_snd)).comp
          continuous_subtype_val |>.subtype_mk _⟩
  map_id j := by
    ext p : 1
    apply Subtype.ext
    refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
    · change F.map (𝟙 j) p.val.1 = p.val.1
      exact ConcreteCategory.congr_hom (F.map_id j) p.val.1
    · change G.map (𝟙 j) (p.val.2 t) = p.val.2 t
      exact ConcreteCategory.congr_hom (G.map_id j) (p.val.2 t)
  map_comp f g := by
    ext p : 1
    apply Subtype.ext
    refine Prod.ext ?_ (ContinuousMap.ext fun t ↦ ?_)
    · change F.map (f ≫ g) p.val.1 = F.map g (F.map f p.val.1)
      rw [Functor.map_comp]
      rfl
    · change G.map (f ≫ g) (p.val.2 t) = G.map g (G.map f (p.val.2 t))
      rw [Functor.map_comp]
      rfl

/-- The replacement maps to the original base by the terminal endpoint. -/
def mappingPathDiagramProjection : mappingPathDiagram.{u,v,w} α ⟶ G where
  app _ := TopCat.ofHom
    ⟨fun p ↦ p.val.2 1, continuous_eval_const 1 |>.comp (continuous_snd.comp continuous_subtype_val)⟩
  naturality _ _ _ := rfl

/-- Insertion by the constant path. -/
def mappingPathDiagramInclusion : F ⟶ mappingPathDiagram.{u,v,w} α where
  app j := TopCat.ofHom
    ⟨fun x ↦ ⟨(x, ContinuousMap.const I (α.app j x)), rfl⟩,
      (continuous_id.prodMk (ContinuousMap.continuous_const'.comp (α.app j).hom.continuous)).subtype_mk _⟩
  naturality _ _ f := by
    ext x : 1
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun _ ↦ ?_)
    exact ConcreteCategory.congr_hom (α.naturality f) x

/-- Retraction onto the original first coordinate. -/
def mappingPathDiagramRetraction : mappingPathDiagram.{u,v,w} α ⟶ F where
  app _ := TopCat.ofHom ⟨fun p ↦ p.val.1, continuous_fst.comp continuous_subtype_val⟩
  naturality _ _ _ := rfl

theorem mappingPathDiagram_factor :
    mappingPathDiagramInclusion.{u,v,w} α ≫ mappingPathDiagramProjection.{u,v,w} α = α :=
  rfl

private def scalePath (t : I) : C(I, I) :=
  ⟨fun s ↦ t * s, continuous_const.mul continuous_id⟩

private def mappingPathStageHomotopy (j : J) :
    C(I × (mappingPathDiagram.{u,v,w} α).obj j, (mappingPathDiagram.{u,v,w} α).obj j) :=
  ⟨fun z ↦ ⟨(z.2.val.1, z.2.val.2.comp (scalePath z.1)), by
    change z.2.val.2 (z.1 * 0) = α.app j z.2.val.1
    rw [mul_zero]
    exact z.2.property⟩, by
    apply Continuous.subtype_mk
    refine (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk ?_
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp
        (continuous_snd.comp continuous_fst))).prodMk
        ((continuous_fst.comp continuous_fst).mul continuous_snd))⟩

private theorem mappingPathStageHomotopy_zero (j : J) (p : (mappingPathDiagram.{u,v,w} α).obj j) :
    mappingPathStageHomotopy.{u,v,w} α j (0, p) =
      (mappingPathDiagramInclusion.{u,v,w} α).app j ((mappingPathDiagramRetraction.{u,v,w} α).app j p) := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_)
  change p.val.2 (0 * s) = α.app j p.val.1
  rw [zero_mul]
  exact p.property

private theorem mappingPathStageHomotopy_one (j : J) (p : (mappingPathDiagram.{u,v,w} α).obj j) :
    mappingPathStageHomotopy.{u,v,w} α j (1, p) = p := by
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_)
  change p.val.2 (1 * s) = p.val.2 s
  rw [one_mul]

private theorem mappingPathDiagram_deformation :
    ((homotopyColimit.{u,v,w}.map (mappingPathDiagramRetraction.{u,v,w} α ≫
      mappingPathDiagramInclusion.{u,v,w} α)).hom).Homotopic
        (homotopyColimit.{u,v,w}.map (𝟙 (mappingPathDiagram.{u,v,w} α))).hom := by
  refine homotopyColimit_homotopic.{u,v,w} _ _ (mappingPathStageHomotopy.{u,v,w} α) ?_
    (mappingPathStageHomotopy_zero.{u,v,w} α) (mappingPathStageHomotopy_one.{u,v,w} α)
  intro i j f t x
  apply Subtype.ext
  refine Prod.ext rfl (ContinuousMap.ext fun s ↦ ?_)
  rfl

theorem mappingPathStageInclusion_weakEquivalence (j : J) :
    IsWeakEquivalence ((mappingPathDiagramInclusion.{u,v,w} α).app j).hom := by
  let r := (mappingPathDiagramRetraction.{u,v,w} α).app j
  let i := (mappingPathDiagramInclusion.{u,v,w} α).app j
  refine homotopyEquivalence_isWeakEquivalence ⟨i.hom, r.hom, ?_, ?_⟩
  · exact ⟨ContinuousMap.Homotopy.refl _⟩
  · exact ⟨{ toContinuousMap := mappingPathStageHomotopy.{u,v,w} α j
             map_zero_left := mappingPathStageHomotopy_zero.{u,v,w} α j
             map_one_left := mappingPathStageHomotopy_one.{u,v,w} α j }⟩

/-- The strict homotopy colimit of the replacement is related to the
original total space by the canonical homotopy equivalence. -/
theorem mappingPathDiagramInclusion_weakEquivalence :
    IsWeakEquivalence (homotopyColimit.{u,v,w}.map (mappingPathDiagramInclusion.{u,v,w} α)).hom := by
  let r := mappingPathDiagramRetraction.{u,v,w} α
  let i := mappingPathDiagramInclusion.{u,v,w} α
  let colim := homotopyColimit.{u,v,w} (J := J)
  have h : i ≫ r = 𝟙 F := rfl
  refine homotopyEquivalence_isWeakEquivalence ⟨(colim.map i).hom, (colim.map r).hom, ?_, ?_⟩
  · change (colim.map i ≫ colim.map r).hom.Homotopic _
    rw [← colim.map_comp, h, colim.map_id]
    exact ContinuousMap.Homotopic.refl _
  · have he := mappingPathDiagram_deformation.{u,v,w} α
    change (colim.map (r ≫ i)).hom.Homotopic (colim.map (𝟙 _)).hom at he
    rw [colim.map_id, colim.map_comp] at he
    exact he

end MappingPathReplacement

section MappingPathFibration

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B))

/-- Endpoint projection of the mapping path space. -/
def mappingPathEndpoint : C(MappingPathSpace f, B) :=
  ⟨fun p ↦ p.val.2 1, (continuous_eval_const 1).comp (continuous_snd.comp continuous_subtype_val)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint map is a Hurewicz fibration. Reparametrize so the appended
part has zero length at time zero, preserving the prescribed lift exactly. -/
theorem mappingPathEndpoint_hasHomotopyLifting :
    HasHomotopyLifting (mappingPathEndpoint f) := by
  intro T _ b H hb
  let P : ℝ → I := Set.projIcc 0 1 zero_le_one
  have hP : Continuous P := continuous_projIcc
  let d (z : (I × T) × I) : ℝ := (1 + (z.1.1 : ℝ)) * z.2
  have dContinuous : Continuous d := by unfold d; fun_prop
  let pathAt : C(I × T, C(I, B)) := (⟨fun z ↦
    if d z ≤ 1 then (b z.1.2).val.2 (P (d z)) else H (P (d z - 1), z.1.2), by
      apply continuous_if_le dContinuous continuous_const
      · exact (continuous_eval.comp
          ((continuous_snd.comp (continuous_subtype_val.comp
            (b.continuous.comp (continuous_snd.comp continuous_fst)))).prodMk
              (hP.comp dContinuous))).continuousOn
      · exact (H.continuous.comp
          ((hP.comp (dContinuous.sub continuous_const)).prodMk
            (continuous_snd.comp continuous_fst))).continuousOn
      · intro z hz
        simp only [hz, sub_self]
        change (b z.1.2).val.2 (P 1) = H (P 0, z.1.2)
        rw [show P 1 = 1 from Set.projIcc_of_mem _ (by norm_num),
          show P 0 = 0 from Set.projIcc_of_mem _ (by norm_num)]
        exact hb z.1.2⟩ : C((I × T) × I, B)).curry
  have hp₀ (t : I) (x : T) : pathAt (t, x) 0 = f (b x).val.1 := by
    change (if d ((t, x), 0) ≤ 1 then (b x).val.2 (P (d ((t, x), 0))) else
      H (P (d ((t, x), 0) - 1), x)) = f (b x).val.1
    have e : d ((t, x), 0) = 0 := by simp [d]
    rw [e, ite_eq_left zero_le_one, show P 0 = 0 from Set.projIcc_of_mem _ (by norm_num)]
    exact (b x).property
  let L : C(I × T, MappingPathSpace f) :=
    ⟨fun z ↦ ⟨((b z.2).val.1, pathAt z), hp₀ z.1 z.2⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp (b.continuous.comp continuous_snd))).prodMk
        pathAt.continuous).subtype_mk _⟩
  refine ⟨L, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    refine Prod.ext rfl (ContinuousMap.ext fun t ↦ ?_)
    change (if d ((0, x), t) ≤ 1 then (b x).val.2 (P (d ((0, x), t))) else
      H (P (d ((0, x), t) - 1), x)) = (b x).val.2 t
    have e : d ((0, x), t) = (t : ℝ) := by simp [d]
    rw [e, ite_eq_left t.property.2, show P t = t from Set.projIcc_of_mem _ t.property]
  · intro t x
    change (if d ((t, x), 1) ≤ 1 then (b x).val.2 (P (d ((t, x), 1))) else
      H (P (d ((t, x), 1) - 1), x)) = H (t, x)
    have e : d ((t, x), 1) = 1 + (t : ℝ) := by simp [d]
    rw [e]
    by_cases ht : t = 0
    · subst t
      simp only [show ((0 : I) : ℝ) = 0 from rfl, add_zero, le_refl, ite_true]
      rw [show P 1 = 1 from Set.projIcc_of_mem _ (by norm_num)]
      exact hb x
    · have ht' : ¬ 1 + (t : ℝ) ≤ 1 := by
        have : (0 : ℝ) < t := lt_of_le_of_ne t.property.1
          (fun h ↦ ht (Subtype.ext h.symm))
        linarith
      rw [ite_eq_right ht', add_sub_cancel_left, show P t = t from Set.projIcc_of_mem _ t.property]

end MappingPathFibration

section StrictReduction

open CartesianDiagramFibersSpec
open private isoHom_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

private theorem comparison_identity_weakEquivalence (T : TopCat.{u}) :
    IsWeakEquivalence (𝟙 T : T ⟶ T).hom :=
  isoHom_isWeakEquivalence (Iso.refl T)

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to prove the strict comparison for maps whose components
are Hurewicz fibrations. The mapping-path replacement preserves the
cartesian hypothesis and the original comparison maps. -/
theorem strictFiberComparison_of_fibrations
    (H : ∀ {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}}
      (α : F ⟶ G), (∀ j, HasHomotopyLifting (α.app j).hom) →
      HasCartesianTransitions.{u,v,w} α →
      ∀ j (y : G.obj j), IsWeakEquivalence (homotopyColimitFiberMap.{u,v,w} α j y)) :
    strictFiberComparison.{u,v,w} := by
  intro J _ F G α h j y
  let E := mappingPathDiagram.{u,v,w} α
  let i := mappingPathDiagramInclusion.{u,v,w} α
  let p := mappingPathDiagramProjection.{u,v,w} α
  let T := homotopyColimit.{u,v,w} (J := J)
  have factor : i ≫ p = α := mappingPathDiagram_factor.{u,v,w} α
  have factorStages (k : J) : i.app k ≫ p.app k = α.app k := NatTrans.congr_app factor k
  let s (k : J) : CommSq (i.app k) (α.app k) (p.app k) (𝟙 (G.obj k)) :=
    ⟨(factorStages k).trans (Category.comp_id _).symm⟩
  have hs (k : J) : IsHomotopyCartesian (s k) :=
    isHomotopyCartesian_of_weakEquivalences _ (mappingPathStageInclusion_weakEquivalence.{u,v,w} α k)
      (comparison_identity_weakEquivalence _)
  have hp : HasCartesianTransitions.{u,v,w} p := by
    intro k l f z
    let a : CommSq (F.map f) (α.app k) (α.app l) (G.map f) := ⟨α.naturality f⟩
    let b : CommSq (E.map f) (p.app k) (p.app l) (G.map f) := ⟨p.naturality f⟩
    have ha : IsHomotopyCartesian a := h f
    have h₀ := isHomotopyCartesian_horiz_comp a (s l) ha (hs l)
    have h₁ : IsHomotopyCartesian ((s k).horiz_comp b) :=
      (cartesian_congr (a.horiz_comp (s l)) ((s k).horiz_comp b)
        (i.naturality f) ((Category.comp_id _).trans (Category.id_comp _).symm)).1 h₀
    exact isHomotopyCartesian_of_horiz_comp_left (s k) b h₁ (hs k)
      (comparison_identity_weakEquivalence (G.obj k)).1.surjective z
  have hL (k : J) : HasHomotopyLifting (p.app k).hom :=
    mappingPathEndpoint_hasHomotopyLifting.{max u v w} (α.app k).hom
  let fF := homotopyColimitInclusion.{u,v,w} F j
  let fE := homotopyColimitInclusion.{u,v,w} E j
  let fG := homotopyColimitInclusion.{u,v,w} G j
  let A : CommSq fF (α.app j) (T.map α) fG :=
    ⟨homotopyColimitInclusion_naturality.{u,v,w} α j⟩
  let B : CommSq fE (p.app j) (T.map p) fG :=
    ⟨homotopyColimitInclusion_naturality.{u,v,w} p j⟩
  let C : CommSq (T.map i) (T.map α) (T.map p) (𝟙 (T.obj G)) :=
    ⟨by rw [← T.map_comp, factor, Category.comp_id]⟩
  have hC : IsHomotopyCartesian C :=
    isHomotopyCartesian_of_weakEquivalences _
      (mappingPathDiagramInclusion_weakEquivalence.{u,v,w} α)
      (comparison_identity_weakEquivalence _)
  have hB : IsHomotopyCartesian B := H p hL hp j
  have h₀ := isHomotopyCartesian_horiz_comp (s j) B (hs j) hB
  have h₁ : IsHomotopyCartesian (A.horiz_comp C) :=
    (cartesian_congr ((s j).horiz_comp B) (A.horiz_comp C)
      (homotopyColimitInclusion_naturality.{u,v,w} i j).symm
      ((Category.id_comp _).trans (Category.comp_id _).symm)).1 h₀
  exact isHomotopyCartesian_of_horiz_comp_right A C h₁ hC y

end StrictReduction

section CoherentComparison

open CartesianDiagramFibersSpec (strictFiberComparison coherentFiberComparison)
open CoherentDiagramRestrictionSpec (realizedRestrictions realizedRestrictionMap vertexIndex
  vertexStageIso coherentSimplexTotalMap)
open CoherentDiagramRestriction (realizedRestrictions_cartesian coherentSimplexVertex_naturality
  coherentSimplexTotal_naturality coherentSimplexTotal_onVertices coherentSimplexTotal_weakEquivalence)
open private isoHom_isWeakEquivalence from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit

set_option backward.isDefEq.respectTransparency false in
private theorem coherentFiberComparison_of_strict
    (H : strictFiberComparison.{u,u,u}) : coherentFiberComparison.{u} := by
  intro S X Y α h i y
  let β := realizedRestrictionMap α
  let j := vertexIndex i
  let T := homotopyColimit.{u,u,u} (J := CoherentDiagramRestrictionSpec.SimplexIndex S)
  let a : CommSq (vertexStageIso X i).hom (realization.map (coherentStageMap α i))
      (β.app j) (vertexStageIso Y i).hom := ⟨(coherentSimplexVertex_naturality α i).symm⟩
  let b : CommSq (homotopyColimitInclusion.{u,u,u} (realizedRestrictions X) j)
      (β.app j) (T.map β) (homotopyColimitInclusion.{u,u,u} (realizedRestrictions Y) j) :=
    ⟨homotopyColimitInclusion_naturality.{u,u,u} β j⟩
  let c : CommSq (coherentSimplexTotalMap X) (T.map β) ((coherentHomotopyColimit S).map α)
      (coherentSimplexTotalMap Y) := ⟨(coherentSimplexTotal_naturality α).symm⟩
  let s : CommSq (coherentHomotopyColimitInclusion X i) (realization.map (coherentStageMap α i))
      ((coherentHomotopyColimit S).map α) (coherentHomotopyColimitInclusion Y i) :=
    ⟨coherentInclusion_naturality α i⟩
  have ha : IsHomotopyCartesian a := isHomotopyCartesian_of_weakEquivalences a
    (isoHom_isWeakEquivalence (vertexStageIso X i)) (isoHom_isWeakEquivalence (vertexStageIso Y i))
  have hb : IsHomotopyCartesian b := H β (realizedRestrictions_cartesian α h) j
  have hc : IsHomotopyCartesian c := isHomotopyCartesian_of_weakEquivalences c
    (coherentSimplexTotal_weakEquivalence X) (coherentSimplexTotal_weakEquivalence Y)
  have hs := isHomotopyCartesian_horiz_comp a (b.horiz_comp c) ha
    (isHomotopyCartesian_horiz_comp b c hb hc)
  exact (cartesian_congr _ s (coherentSimplexTotal_onVertices X i)
    (coherentSimplexTotal_onVertices Y i)).mp hs y

end CoherentComparison

section QuasifibrationCompactSupport

open P202.Cellular

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]

set_option backward.isDefEq.respectTransparency false in
/-- A family of quasifibration restrictions which contains every compact
subset of the base gives a quasifibration. A compact test family of paths
lies in one of the subspaces after uncurrying. -/
theorem isQuasifibration_of_compactSupport (p : C(A, B)) {L : Type*} (U : L → Set B)
    (hU : ∀ K : Set B, IsCompact K → ∃ l, K ⊆ U l)
    (hq : ∀ l, IsQuasifibration (restrictProjection p (U l))) :
    IsQuasifibration p := by
  intro y
  apply isWeakEquivalence_of_relativeDiskLifting
  intro n a b hb
  let E : C(Disk n × I, B) := ((fiberPathCoordinate p y).comp b).uncurry
  obtain ⟨l, hl⟩ := hU (Set.range E) (isCompact_range E.continuous)
  have hE (z : Disk n) (t : I) : (b z).val.2 t ∈ U l := hl ⟨(z, t), rfl⟩
  have yl : y ∈ U l := by
    let d₀ : Disk n := ⟨0, by simp⟩
    rw [← (b d₀).property.2]
    exact hE d₀ 1
  let q := restrictProjection p (U l)
  let z : U l := ⟨y, yl⟩
  have haU (x : Sphere n) : (a x).val ∈ p ⁻¹' U l := by
    change p (a x).val ∈ U l
    rw [(a x).property]
    exact yl
  let al : C(Sphere n, StrictFiber q z) :=
    ⟨fun x ↦ ⟨⟨(a x).val, haU x⟩, Subtype.ext (a x).property⟩,
      ((continuous_subtype_val.comp a.continuous).subtype_mk haU).subtype_mk _⟩
  have hbU (w : Disk n) : (b w).val.1 ∈ p ⁻¹' U l := by
    change p (b w).val.1 ∈ U l
    rw [← (b w).property.1]
    exact hE w 0
  let qCoord : C(Disk n, p ⁻¹' U l) :=
    ⟨fun w ↦ ⟨(b w).val.1, hbU w⟩,
      ((fiberProjection p y).continuous.comp b.continuous).subtype_mk hbU⟩
  let qPath : C(Disk n, C(I, U l)) :=
    (⟨fun w ↦ ⟨E w, hl ⟨w, rfl⟩⟩, E.continuous.subtype_mk _⟩ : C(Disk n × I, U l)).curry
  let bl : C(Disk n, HomotopyFiber q z) :=
    fiberFamily qCoord qPath (fun w ↦ Subtype.ext (b w).property.1)
      (fun w ↦ Subtype.ext (b w).property.2)
  have hbl (s : Sphere n) :
      strictFiberInclusion q z (al s) = bl (boundaryInclusion n s) := by
    have he := congrArg Subtype.val (hb s)
    apply Subtype.ext
    refine Prod.ext (Subtype.ext (congrArg Prod.fst he)) (ContinuousMap.ext fun t ↦ ?_)
    exact Subtype.ext (DFunLike.congr_fun (congrArg Prod.snd he) t)
  obtain ⟨c, hc, H⟩ := hasRelativeDiskLifting_of_weakEquivalence _ (hq l z) n al bl hbl
  let iA : C(p ⁻¹' U l, A) := ⟨Subtype.val, continuous_subtype_val⟩
  let iB : C(U l, B) := ⟨Subtype.val, continuous_subtype_val⟩
  let j := fiberMap (f := q) (g := p) iA iB rfl z
  let ci : C(StrictFiber q z, StrictFiber p y) :=
    ⟨fun w ↦ ⟨w.val.val, congrArg Subtype.val w.property⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let d := ci.comp c
  have hd (s : Sphere n) : d (boundaryInclusion n s) = a s := by
    change ci (c (boundaryInclusion n s)) = a s
    rw [hc]
    rfl
  have e₁ : j.comp bl = b := by
    ext w : 1
    rfl
  have e₂ : j.comp ((strictFiberInclusion q z).comp c) = (strictFiberInclusion p y).comp d := by
    ext w : 1
    rfl
  refine ⟨d, hd, ?_⟩
  rw [← e₁, ← e₂]
  exact H.comp_continuousMap j

end QuasifibrationCompactSupport

section SkeletalQuasifibrations

open Set
open CartesianDiagramFibersSpec (HasCartesianTransitions)
open ReplacementSkeletaSpec (Projection ForgetsCoordinates RespectsProjection stage stageMap
  Barycentric Boundary Positive chart nerveSkeleton Total boundaryProductMap)
open ReplacementCollarsSpec (PairedCharts CollarRetraction collarCoordinates oldStage)
open private homotopyEquivalence_isWeakEquivalence weakHomotopyEquivalence_of_precomp
  from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.HomotopyColimit
open private strictFiberRestrictHomeomorph from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.QuasifibrationExcision
open private retract_of_old from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Homotopy.SimplicialReplacementCollars
open private exists_support_face from MathGenome.Internal.AlgebraicKTheory01.KTheoryFoundations.Topology.Realization

private theorem homeomorph_isWeakEquivalence {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (e : A ≃ₜ B) : IsWeakEquivalence (toContinuousMap e) :=
  (whiteheadCompatibility _).2 (P202.Topology.homeomorph_weakHomotopyEquivalence e)

set_option backward.isDefEq.respectTransparency false in
private theorem isQuasifibration_of_homeomorphisms {A B E D : Type u}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace D]
    (p : C(A, B)) (q : C(E, D)) (a : E ≃ₜ A) (b : D ≃ₜ B)
    (h : ∀ x, p (a x) = b (q x)) (hq : IsQuasifibration q) : IsQuasifibration p := by
  have he (x : A) : q (a.symm x) = b.symm (p x) := by
    apply b.injective
    rw [← h, a.apply_symm_apply, b.apply_symm_apply]
  let s : CommSq (TopCat.ofHom (toContinuousMap a.symm)) (TopCat.ofHom p) (TopCat.ofHom q)
      (TopCat.ofHom (toContinuousMap b.symm)) := ⟨by ext x : 1; exact he x⟩
  refine isQuasifibration_of_weakEquivalenceSquare s (homeomorph_isWeakEquivalence a.symm)
    (homeomorph_isWeakEquivalence b.symm) (fun y ↦ ?_) hq
  let e : StrictFiber p y ≃ₜ StrictFiber q (b.symm y) := a.symm.subtype fun x ↦ by
    rw [he, b.symm.injective.eq_iff]
  exact homeomorph_isWeakEquivalence e

private def strictFiberProdHomeomorph {A B : Type u} {D : Type v}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace D]
    (p : C(A, B)) (y : B) (t : D) :
    StrictFiber p y ≃ₜ StrictFiber (p.prodMap (ContinuousMap.id D)) (y,t) where
  toFun x := ⟨(x.val,t), Prod.ext x.property rfl⟩
  invFun x := ⟨x.val.1, congrArg Prod.fst x.property⟩
  left_inv _ := rfl
  right_inv x := Subtype.ext (Prod.ext rfl (congrArg Prod.snd x.property).symm)
  continuous_toFun := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).subtype_mk _

private def strictFiberHomeomorphOfEq {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) {y z : B} (h : y = z) : StrictFiber p y ≃ₜ StrictFiber p z := by
  cases h
  exact Homeomorph.refl _

private theorem strictFiberHomeomorphOfEq_val {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (p : C(A, B)) {y z : B} (h : y = z) (x : StrictFiber p y) :
    (strictFiberHomeomorphOfEq p h x).val = x.val := by
  cases h
  rfl

private def sigmaUliftHomeomorph {L : Type v} {X Y : L → Type*}
    [∀ l, TopologicalSpace (X l)] [∀ l, TopologicalSpace (Y l)]
    (e : ∀ l, X l ≃ₜ Y l) : (Σ l : ULift.{u} L, X l.down) ≃ₜ (Σ l : L, Y l) where
  toFun z := ⟨z.1.down, e z.1.down z.2⟩
  invFun z := ⟨ULift.up z.1, (e z.1).symm z.2⟩
  left_inv := fun ⟨⟨l⟩, x⟩ ↦ congrArg (Sigma.mk (ULift.up l)) ((e l).symm_apply_apply x)
  right_inv := fun ⟨l, x⟩ ↦ congrArg (Sigma.mk l) ((e l).apply_symm_apply x)
  continuous_toFun := continuous_sigma fun l ↦ continuous_sigmaMk.comp (e l.down).continuous
  continuous_invFun := continuous_sigma fun l ↦
    (continuous_sigmaMk (i := ULift.up l)).comp (e l).symm.continuous

variable {J : Type v} [Category.{w} J] {F G : J ⥤ TopCat.{max u v w}}
variable (α : F ⟶ G) {πF : Projection.{u,v,w} F} {πG : Projection.{u,v,w} G}
variable (hF : ForgetsCoordinates.{u,v,w} πF) (hG : ForgetsCoordinates.{u,v,w} πG)
variable (hπ : RespectsProjection.{u,v,w} α πF πG)
variable (hL : ∀ j, HasHomotopyLifting (α.app j).hom)

include hF hG hL in
set_option backward.isDefEq.respectTransparency false in
private theorem stageZero_isQuasifibration : IsQuasifibration (stageMap α hπ 0).hom := by
  obtain ⟨eF, heF⟩ := ReplacementSkeleta.stageZero.{u,v,w} F hF
  obtain ⟨eG, heG⟩ := ReplacementSkeleta.stageZero.{u,v,w} G hG
  let p := sigmaProjection (fun j : ULift.{max u v w} J ↦ (α.app j.down).hom)
  let a : (Σ j : ULift.{max u v w} J, F.obj j.down) ≃ₜ _ :=
    sigmaUliftHomeomorph (fun j : J ↦ Homeomorph.refl (F.obj j : Type _))
  let b : (Σ j : ULift.{max u v w} J, G.obj j.down) ≃ₜ _ :=
    sigmaUliftHomeomorph (fun j : J ↦ Homeomorph.refl (G.obj j : Type _))
  apply isQuasifibration_of_homeomorphisms _ p (a.trans eF) (b.trans eG) _
    (isQuasifibration_of_hasHomotopyLifting p (hasHomotopyLifting_sigma _ (fun j ↦ hL j.down)))
  rintro ⟨⟨j⟩,x⟩
  apply Subtype.ext
  change homotopyColimit.{u,v,w}.map α (eF ⟨j,x⟩).val = (eG ⟨j,α.app j x⟩).val
  rw [heF, heG]
  exact ConcreteCategory.congr_hom (homotopyColimitInclusion_naturality.{u,v,w} α j) x

include hL in
set_option backward.isDefEq.respectTransparency false in
private theorem pairedCharts_isQuasifibration {n : ℕ} {W : Set (stage.{u,v,w} πG (n+1))}
    {D : Set (Barycentric ⦋n+1⦌)} (e : PairedCharts.{u,v,w} α hπ n W D) :
    IsQuasifibration (restrictProjection (stageMap α hπ (n+1)).hom W) := by
  let L := (nerve J).nonDegenerate (n+1)
  let D' := ULift.{max u v w} D
  let p := sigmaProjection fun c : ULift.{max u v w} L ↦
    (α.app c.down.val.left).hom.prodMap (ContinuousMap.id D')
  let a : (Σ c : ULift.{max u v w} L, F.obj c.down.val.left × D') ≃ₜ _ :=
    sigmaUliftHomeomorph fun c : L ↦ (Homeomorph.refl (F.obj c.val.left : Type _)).prodCongr
      (Homeomorph.ulift : D' ≃ₜ D)
  let b : (Σ c : ULift.{max u v w} L, G.obj c.down.val.left × D') ≃ₜ _ :=
    sigmaUliftHomeomorph fun c : L ↦ (Homeomorph.refl (G.obj c.val.left : Type _)).prodCongr
      (Homeomorph.ulift : D' ≃ₜ D)
  apply isQuasifibration_of_homeomorphisms _ p (a.trans e.source) (b.trans e.target) _
    (isQuasifibration_of_hasHomotopyLifting p
      (hasHomotopyLifting_sigma _ (fun c ↦ hasHomotopyLifting_prod_id _ (hL c.down.val.left))))
  rintro ⟨⟨c⟩,x,⟨t⟩⟩
  exact Subtype.ext (e.commutes c x t)

include hL in
set_option backward.isDefEq.respectTransparency false in
private theorem transitionStrictFiber_isWeakEquivalence (hα : HasCartesianTransitions.{u,v,w} α)
    {i j j' : J} (f : i ⟶ j) (e : j = j') (y : G.obj i)
    (m : C(StrictFiber (α.app i).hom y,
      StrictFiber (α.app j').hom (cast (congrArg (fun k ↦ (G.obj k : Type _)) e) (G.map f y))))
    (hm : ∀ x, (m x).val = cast (congrArg (fun k ↦ (F.obj k : Type _)) e) (F.map f x.val)) :
    IsWeakEquivalence m := by
  subst j'
  let s : CommSq (F.map f) (α.app i) (α.app j) (G.map f) := ⟨α.naturality f⟩
  have he : m = strictSquareFiberMap s y := ContinuousMap.ext fun x ↦ Subtype.ext (hm x)
  rw [he]
  apply (squareFiberMap_weakEquivalence_iff s y
    (isQuasifibration_of_hasHomotopyLifting _ (hL i))
    (isQuasifibration_of_hasHomotopyLifting _ (hL j))).mp
  exact hα f y

private theorem collarRetraction_isWeakEquivalence
    {F : J ⥤ TopCat.{max u v w}} {π : Projection.{u,v,w} F}
    {n : ℕ} {U : Set (stage.{u,v,w} π (n+1))}
    {radial : C(collarCoordinates n, Boundary ⦋n+1⦌)}
    (r : CollarRetraction.{u,v,w} F π n U radial) : IsWeakEquivalence r.retract := by
  refine homotopyEquivalence_isWeakEquivalence ⟨r.retract, r.sectionMap, ?_, ?_⟩
  · exact ⟨({ toContinuousMap := r.deform
              map_zero_left := r.deform_zero
              map_one_left := r.deform_one } :
          (ContinuousMap.id U).Homotopy (r.sectionMap.comp r.retract)).symm⟩
  · have h : r.retract.comp r.sectionMap = ContinuousMap.id _ := ContinuousMap.ext r.retract_section
    rw [h]

section CollarFibers

variable (n : ℕ) {U : Set (stage.{u,v,w} πG (n+1))}
variable {radial : C(collarCoordinates n, Boundary ⦋n+1⦌)}
variable (rF : CollarRetraction.{u,v,w} F πF n ((stageMap α hπ (n+1)) ⁻¹' U) radial)
variable (rG : CollarRetraction.{u,v,w} G πG n U radial)
variable (hr : ∀ z : (stageMap α hπ (n+1)) ⁻¹' U,
  stageMap α hπ n (rF.retract z) = rG.retract ⟨stageMap α hπ (n+1) z.val,z.property⟩)

include hr in
set_option backward.isDefEq.respectTransparency false in
private theorem collarSquare : CommSq (TopCat.ofHom rF.retract)
    (TopCat.ofHom (restrictProjection (stageMap α hπ (n+1)).hom U)) (stageMap α hπ n)
    (TopCat.ofHom rG.retract) := ⟨by ext z : 1; exact hr z⟩

set_option backward.isDefEq.respectTransparency false in
private theorem oldCollarFiber_isWeakEquivalence (y : U) (hy : y.val ∈ oldStage πG n) :
    IsWeakEquivalence (strictSquareFiberMap (collarSquare α hπ n rF rG hr) y) := by
  let p := stageMap α hπ n
  let q := restrictProjection (stageMap α hπ (n+1)).hom U
  let y₀ : stage.{u,v,w} πG n := ⟨y.val.val,hy⟩
  have hy₀ : y = rG.sectionMap y₀ := Subtype.ext (Subtype.ext (rG.section_val y₀).symm)
  have hsec (x : stage.{u,v,w} πF n) : q (rF.sectionMap x) = rG.sectionMap (p x) := by
    apply Subtype.ext
    apply Subtype.ext
    change homotopyColimit.{u,v,w}.map α (rF.sectionMap x).val.val = (rG.sectionMap (p x)).val.val
    rw [rF.section_val, rG.section_val]
    rfl
  have hry : rG.sectionMap (rG.retract y) = y := by rw [hy₀, rG.retract_section]
  let f := strictSquareFiberMap (collarSquare α hπ n rF rG hr) y
  let g : C(StrictFiber p.hom (rG.retract y), StrictFiber q y) :=
    ⟨fun x ↦ ⟨rF.sectionMap x.val,
        (hsec x.val).trans ((congrArg rG.sectionMap x.property).trans hry)⟩,
      (rF.sectionMap.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let e : StrictFiber q y ≃ₜ StrictFiber p.hom (rG.retract y) :=
    { toFun := f
      invFun := g
      left_inv := fun x ↦ by
        have hx := congrArg (fun z : ↥U ↦ z.val.val) x.property
        change homotopyColimit.{u,v,w}.map α x.val.val.val = y.val.val at hx
        have hx₀ : πF x.val.val.val ∈ nerveSkeleton J n := by
          rw [← hπ, hx]
          exact hy
        let x₀ : stage.{u,v,w} πF n := ⟨x.val.val.val,hx₀⟩
        apply Subtype.ext
        change rF.sectionMap (rF.retract x.val) = x.val
        rw [retract_of_old n rF x.val x₀ rfl]
        exact Subtype.ext (Subtype.ext (rF.section_val x₀))
      right_inv := fun x ↦ Subtype.ext (rF.retract_section x.val)
      continuous_toFun := f.continuous
      continuous_invFun := g.continuous }
  exact homeomorph_isWeakEquivalence e


include hF hG hL in
set_option backward.isDefEq.respectTransparency false in
private theorem newCollarFiber_isWeakEquivalence (hα : HasCartesianTransitions.{u,v,w} α)
    (y : U) (c : (nerve J).nonDegenerate (n+1)) (z : G.obj c.val.left)
    (t : collarCoordinates n) (ht : Positive t.val)
    (hy : y.val.val = chart.{u,v,w} G c.val (z,t.val)) :
    IsWeakEquivalence (strictSquareFiberMap (collarSquare α hπ n rF rG hr) y) := by
  let p := stageMap α hπ n
  let q := (stageMap α hπ (n+1)).hom
  obtain ⟨e, he⟩ := ReplacementSkeleta.strictFiberCharts.{u,v,w} α hF hG hπ
    (n+1) (n+1) c t.val ht z y.val hy
  let eIn := e.trans (strictFiberRestrictHomeomorph q U y).symm
  obtain ⟨⟨m⟩, a, ha, s, hs, hρ⟩ := exists_support_face (n := ⦋n+1⦌) (radial t).val
  let _ : Mono a := ha
  have hBoundary : ¬ Positive (s.map a) := by
    rw [hρ]
    exact (radial t).property
  obtain ⟨k, b, hb, d, hd⟩ := (nerve J).exists_nonDegenerate ((nerve J).map a.op c.val)
  let _ : Epi b := hb
  obtain ⟨eq, y₀, hy₀, eOut, transport, _, hTransport, hChart⟩ :=
    ReplacementSkeleta.boundaryStrictFiberTransport.{u,v,w} α hF hG hπ n c a s hs hBoundary b d hd z
  have hy₀' : y₀ = rG.retract y := by
    apply Subtype.ext
    rw [hy₀, hρ]
    exact (rG.retract_chart y c z t hy).symm
  let eBase := strictFiberHomeomorphOfEq p.hom hy₀'
  let eBoundary := strictFiberProdHomeomorph (α.app c.val.left).hom z (⟨s.map a,hBoundary⟩ : Boundary ⦋n+1⦌)
  let g := transport.comp (toContinuousMap eBoundary)
  have hg : IsWeakEquivalence g :=
    transitionStrictFiber_isWeakEquivalence α hL hα (HomotopyColimitSpec.initialArrow a.op c.val) eq z g
      (fun x ↦ hTransport (eBoundary x))
  let f := strictSquareFiberMap (collarSquare α hπ n rF rG hr) y
  have hcomp : f.comp (toContinuousMap eIn) =
      (toContinuousMap eBase).comp ((toContinuousMap eOut).comp g) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (rF.retract (eIn x).val).val = (eBase (eOut (transport (eBoundary x)))).val.val
    rw [strictFiberHomeomorphOfEq_val, hChart]
    change (rF.retract (eIn x).val).val = chart.{u,v,w} F c.val (x.val,s.map a)
    rw [hρ]
    exact rF.retract_chart (eIn x).val c x.val t (he x)
  have hWeak : IsWeakEquivalence (f.comp (toContinuousMap eIn)) := by
    rw [hcomp]
    exact isWeakEquivalence_comp _ _
      (isWeakEquivalence_comp _ _ hg (homeomorph_isWeakEquivalence eOut))
      (homeomorph_isWeakEquivalence eBase)
  exact (whiteheadCompatibility _).2 (weakHomotopyEquivalence_of_precomp _ _
    ((whiteheadCompatibility _).1 (homeomorph_isWeakEquivalence eIn))
    ((whiteheadCompatibility _).1 hWeak))

end CollarFibers

include hF hG hL in
set_option backward.isDefEq.respectTransparency false in
private theorem stageMap_isQuasifibration (hα : HasCartesianTransitions.{u,v,w} α) (n : ℕ) :
    IsQuasifibration (stageMap α hπ n).hom := by
  induction n with
  | zero => exact stageZero_isQuasifibration α hF hG hπ hL
  | succ n ih =>
    obtain ⟨U,V,_,eV,eUV,rF,rG,hU,hV,hCov,_,hUeq,_,_,hr⟩ :=
      ReplacementCollars.skeletalCollars.{u,v,w} α hF hG hπ n
    refine KTheoryFoundations.Homotopy.isQuasifibration_of_openCover _ U V hU hV hCov ?_
      (pairedCharts_isQuasifibration α hπ hL eV) (pairedCharts_isQuasifibration α hπ hL eUV)
    refine isQuasifibration_of_weakEquivalenceSquare (collarSquare α hπ n rF rG hr)
      (collarRetraction_isWeakEquivalence rF) (collarRetraction_isWeakEquivalence rG) (fun y ↦ ?_) ih
    have hy : y.val ∈ oldStage πG n ∪ ReplacementCollarsSpec.collarInterior πG n :=
      (congrArg (fun W : Set (stage.{u,v,w} πG (n+1)) ↦ y.val ∈ W) hUeq).mp y.property
    rcases hy with hOld | ⟨c,z,t,hz⟩
    · exact oldCollarFiber_isWeakEquivalence α hπ n rF rG hr y hOld
    · exact newCollarFiber_isWeakEquivalence α hF hG hπ hL n rF rG hr hα y c z
        ⟨t.val,t.property.1⟩ t.property.2 hz

include hL in
set_option backward.isDefEq.respectTransparency false in
private theorem homotopyColimitMap_isQuasifibration (hα : HasCartesianTransitions.{u,v,w} α) :
    IsQuasifibration (homotopyColimit.{u,v,w}.map α).hom := by
  let p := (homotopyColimit.{u,v,w}.map α).hom
  let πF := ReplacementSkeleta.nerveProjection.{u,v,w} F
  let πG := ReplacementSkeleta.nerveProjection.{u,v,w} G
  have hF : ForgetsCoordinates.{u,v,w} πF := ReplacementSkeleta.nerveProjection_forgets F
  have hG : ForgetsCoordinates.{u,v,w} πG := ReplacementSkeleta.nerveProjection_forgets G
  have hπ : RespectsProjection.{u,v,w} α πF πG := ReplacementSkeleta.projectionNaturality α hF hG
  let U (n : ℕ) : Set (Total.{u,v,w} G) := πG ⁻¹' nerveSkeleton J n
  apply isQuasifibration_of_compactSupport p U
  · intro K hK
    obtain ⟨n, hn⟩ := ReplacementSkeleta.compactSupport.{u,v,w} G πG K hK
    refine ⟨n, fun x hx ↦ ?_⟩
    obtain ⟨z, rfl⟩ := hn hx
    exact z.property
  · intro n
    have hset : (πF ⁻¹' nerveSkeleton J n) = p ⁻¹' U n := by
      ext x
      change πF x ∈ nerveSkeleton J n ↔ πG (p x) ∈ nerveSkeleton J n
      rw [show πG (p x) = πF x from hπ x]
    let a : stage.{u,v,w} πF n ≃ₜ p ⁻¹' U n := Homeomorph.setCongr hset
    exact isQuasifibration_of_homeomorphisms (restrictProjection p (U n)) (stageMap α hπ n).hom
      a (Homeomorph.refl _) (fun x ↦ Subtype.ext rfl) (stageMap_isQuasifibration α hF hG hπ hL hα n)

end SkeletalQuasifibrations

set_option backward.isDefEq.respectTransparency false in
/-- A cartesian strict transformation induces a weak equivalence from the stage
path fiber to the actual path fiber of the map on homotopy colimits. -/
theorem strictFiberComparison : CartesianDiagramFibersSpec.strictFiberComparison.{u,v,w} := by
  apply strictFiberComparison_of_fibrations
  intro J _ F G α hL hα j y
  let s : CommSq (homotopyColimitInclusion.{u,v,w} F j) (α.app j) (homotopyColimit.{u,v,w}.map α)
      (homotopyColimitInclusion.{u,v,w} G j) := ⟨homotopyColimitInclusion_naturality.{u,v,w} α j⟩
  change IsWeakEquivalence (QuasifibrationTransferSpec.pathSquareFiberMap s y)
  apply (squareFiberMap_weakEquivalence_iff s y
    (isQuasifibration_of_hasHomotopyLifting _ (hL j))
    (homotopyColimitMap_isQuasifibration α hL hα)).mpr
  obtain ⟨e, he⟩ := ReplacementSkeleta.strictFiberZero.{u,v,w} α j y
  have h : strictSquareFiberMap s y = toContinuousMap e :=
    ContinuousMap.ext fun x ↦ Subtype.ext (he x).symm
  rw [h]
  exact homeomorph_isWeakEquivalence e

/-- The fiber comparison for coherent diagrams over an arbitrary simplicial set. -/
theorem coherentFiberComparison : CartesianDiagramFibersSpec.coherentFiberComparison.{u} :=
  coherentFiberComparison_of_strict strictFiberComparison.{u,u,u}

/-- The fiber comparison for the ordinary realization of bisimplicial sets. -/
theorem realizedFiberComparison : CartesianDiagramFibersSpec.realizedFiberComparison.{u} :=
  realizedFiberComparison_of_strict strictFiberComparison.{u,0,0}

end KTheoryFoundations.Topology
