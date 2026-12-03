import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Topology.Models
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains

/-! Realization as the simplex quotient and its application to the common K-theory models. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Convexity
open scoped Simplicial unitInterval Topology

universe u v w
namespace KTheoryFoundations.Topology

abbrev realization := TopologyModelSpec.realization
abbrev simplexMap := @TopologyModelSpec.simplexMap
abbrev simplexDiagram := TopologyModelSpec.simplexDiagram
abbrev realizationQuotient := TopologyModelSpec.realizationQuotient
abbrev classifyingSpace := TopologyModelSpec.classifyingSpace
abbrev vertex := @TopologyModelSpec.vertex
abbrev edgePathMap := @TopologyModelSpec.edgePathMap
abbrev classifyingVertex := @TopologyModelSpec.classifyingVertex
abbrev BisimplicialSet := TopologyModelSpec.BisimplicialSet
abbrev bisimplicialDiagonal := TopologyModelSpec.bisimplicialDiagonal
abbrev bisimplicialRealization := TopologyModelSpec.bisimplicialRealization
abbrev kification := TopologyModelSpec.kification
abbrev compactlyGeneratedProduct := TopologyModelSpec.compactlyGeneratedProduct
abbrev compactlyGeneratedMappingSpace := TopologyModelSpec.compactlyGeneratedMappingSpace
abbrev BasedMap := @TopologyModelSpec.BasedMap
abbrev BasedHomotopyEquiv := @TopologyModelSpec.BasedHomotopyEquiv
abbrev Loops := @TopologyModelSpec.Loops
abbrev loopBasepoint := @TopologyModelSpec.loopBasepoint
abbrev loopMap := @TopologyModelSpec.loopMap
abbrev HomotopyFiber := @TopologyModelSpec.HomotopyFiber
abbrev fiberPath := @TopologyModelSpec.fiberPath
abbrev fiberEquiv := @TopologyModelSpec.fiberEquiv
abbrev fiberProjection := @TopologyModelSpec.fiberProjection
abbrev fiberBasepoint := @TopologyModelSpec.fiberBasepoint
abbrev loopsToFiber := @TopologyModelSpec.loopsToFiber
abbrev fiberMap := @TopologyModelSpec.fiberMap
abbrev PiZero := @TopologyModelSpec.PiZero
abbrev piZeroMap := @TopologyModelSpec.piZeroMap
abbrev PiSucc := @TopologyModelSpec.PiSucc
abbrev piSuccMap := @TopologyModelSpec.piSuccMap
abbrev piOneIso := @TopologyModelSpec.piOneIso
abbrev IsWeakEquivalence := @TopologyModelSpec.IsWeakEquivalence
abbrev SpacePair := TopologyModelSpec.SpacePair
abbrev integralChains := TopologyModelSpec.integralChains
abbrev integralHomology := TopologyModelSpec.integralHomology
abbrev relativeIntegralChains := TopologyModelSpec.relativeIntegralChains
abbrev relativeIntegralHomology := TopologyModelSpec.relativeIntegralHomology
abbrev normalizedIntegralChains := TopologyModelSpec.normalizedIntegralChains
abbrev normalizedIntegralHomology := TopologyModelSpec.normalizedIntegralHomology
abbrev normalizedSingularChains := TopologyModelSpec.normalizedSingularChains
abbrev relativeNormalizedIntegralChains := TopologyModelSpec.relativeNormalizedIntegralChains
abbrev relativeNormalizedIntegralHomology := TopologyModelSpec.relativeNormalizedIntegralHomology

private def simplexDiagramIso (X : SSet.{u}) :
    simplexDiagram X ≅ Presheaf.functorToRepresentables X ⋙ realization :=
  Functor.isoWhiskerLeft _ SSet.toTopSimplex.symm ≪≫ (Functor.associator _ _ _).symm

def realizationCocone (X : SSet.{u}) : Cocone (simplexDiagram X) :=
  (Cocone.precompose (simplexDiagramIso X).hom).obj
    (realization.mapCocone (Presheaf.coconeOfRepresentable X))

def realizationCoconeIsColimit (X : SSet.{u}) :
    IsColimit (realizationCocone X) :=
  (IsColimit.precomposeHomEquiv (simplexDiagramIso X) _).symm
    (isColimitOfPreserves realization (Presheaf.colimitOfRepresentable X))

def realizationQuotientIsColimit (X : SSet.{u}) :
    IsColimit (realizationQuotient X) :=
  TopCat.isColimitCoconeOfForget _ (Types.TypeMax.colimitCoconeIsColimit _)

/-- The comparison with the quotient is the unique map sending a labelled
topological simplex to its characteristic map in the realization. -/
def realizationQuotientIso (X : SSet.{u}) :
    (realizationQuotient X).pt ≅ realization.obj X :=
  (realizationQuotientIsColimit X).coconePointUniqueUpToIso (realizationCoconeIsColimit X)

@[reassoc (attr := simp)]
theorem realizationQuotientIso_ι (X : SSet.{u}) (j : X.Elementsᵒᵖ) :
    (realizationQuotient X).ι.app j ≫ (realizationQuotientIso X).hom = simplexMap j.unop.2 :=
  (realizationQuotientIsColimit X).fac (realizationCocone X) j

theorem quotientComparison : TopologyModelSpec.quotientComparison.{u} :=
  fun X ↦ ⟨realizationQuotientIso X, realizationQuotientIso_ι X⟩

theorem simplexOperators : TopologyModelSpec.simplexOperators.{u} := by
  intro X m n α a
  unfold TopologyModelSpec.simplexMap
  rw [← Category.assoc, SSet.toTopSimplex.inv.naturality, Category.assoc]
  simp only [Functor.comp_map, ← Functor.map_comp, SSet.yonedaEquiv_symm_naturality_left]

theorem simplexMapNaturality : TopologyModelSpec.simplexMapNaturality.{u} := by
  intro X Y f n a
  unfold TopologyModelSpec.simplexMap
  rw [Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]

theorem vertexNaturality : TopologyModelSpec.vertexNaturality.{u} := by
  intro X Y f a
  change realization.map f (realization.map (SSet.yonedaEquiv.symm a) default) = _
  rw [← TopCat.comp_app, ← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  rfl

private theorem intervalInvAtZero :
    SSet.stdSimplex.toTopObjIsoI.{u}.inv (ULift.up 0) =
      realization.map (SSet.stdSimplex.δ 1) default := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  change _ = (SimplexCategory.toTopHomeo ⦋1⦌)
    (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 1)) default)
  rw [SimplexCategory.toTopHomeo_naturality_apply]
  change (SimplexCategory.toTopHomeo ⦋1⦌)
    ((SimplexCategory.toTopHomeo ⦋1⦌).symm (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up 0))) = _
  rw [Homeomorph.apply_symm_apply]
  change StdSimplex.homeomorphI.symm (0 : I) = _
  rw [StdSimplex.homeomorphI_symm_zero,
    Subsingleton.elim (SimplexCategory.toTopHomeo ⦋0⦌ default) (StdSimplex.single 0),
    StdSimplex.map_single]
  rfl

private theorem intervalInvAtOne :
    SSet.stdSimplex.toTopObjIsoI.{u}.inv (ULift.up 1) =
      realization.map (SSet.stdSimplex.δ 0) default := by
  apply (SimplexCategory.toTopHomeo ⦋1⦌).injective
  change _ = (SimplexCategory.toTopHomeo ⦋1⦌)
    (SSet.toTop.map (SSet.stdSimplex.map (SimplexCategory.δ 0)) default)
  rw [SimplexCategory.toTopHomeo_naturality_apply]
  change (SimplexCategory.toTopHomeo ⦋1⦌)
    ((SimplexCategory.toTopHomeo ⦋1⦌).symm (TopCat.stdSimplexHomeomorphI.{u}.symm (ULift.up 1))) = _
  rw [Homeomorph.apply_symm_apply]
  change StdSimplex.homeomorphI.symm (1 : I) = _
  rw [StdSimplex.homeomorphI_symm_one,
    Subsingleton.elim (SimplexCategory.toTopHomeo ⦋0⦌ default) (StdSimplex.single 0),
    StdSimplex.map_single]
  rfl

theorem edgeEndpoints : TopologyModelSpec.edgeEndpoints.{u} := by
  intro X a b e
  constructor
  · change realization.map (SSet.yonedaEquiv.symm e.edge)
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 0)) = _
    rw [intervalInvAtZero, ← TopCat.comp_app, ← Functor.map_comp,
      SSet.Edge.δ_one_yonedaEquiv_symm]
    rfl
  · change realization.map (SSet.yonedaEquiv.symm e.edge)
      (SSet.stdSimplex.toTopObjIsoI.inv (ULift.up 1)) = _
    rw [intervalInvAtOne, ← TopCat.comp_app, ← Functor.map_comp,
      SSet.Edge.δ_zero_yonedaEquiv_symm]
    rfl

/-- The path in the geometric realization oriented from source to target. -/
def edgePath {X : SSet.{u}} {a b : X _⦋0⦌} (e : X.Edge a b) :
    Path (vertex a) (vertex b) where
  toContinuousMap := (edgePathMap e).hom.comp ⟨ULift.up, Homeomorph.ulift.symm.continuous⟩
  source' := (edgeEndpoints e).1
  target' := (edgeEndpoints e).2

def classifyingEdge {D : Type u} [Category.{v} D] {d e : D} (f : d ⟶ e) :
    Path (classifyingVertex d) (classifyingVertex e) :=
  edgePath (CategoryTheory.nerve.edgeMk f)

theorem classifyingEdgeFormula : TopologyModelSpec.classifyingEdgeFormula.{u,v} :=
  fun f ↦ ⟨classifyingEdge f, fun _ ↦ rfl⟩

/-- The classifying-space map of the functor with its source vertex and its image. -/
def basedClassifyingMap {C D : Type u} [Category.{v} C] [Category.{v} D] (F : C ⥤ D)
    (c : C) : BasedMap (classifyingVertex c) (classifyingVertex (F.obj c)) where
  map := (classifyingSpace.map F.toCatHom).hom
  point := by
    change realization.map (CategoryTheory.nerveMap F) (vertex (CategoryTheory.nerveEquiv.symm c)) =
      vertex (CategoryTheory.nerveEquiv.symm (F.obj c))
    refine (vertexNaturality (CategoryTheory.nerveMap F) (CategoryTheory.nerveEquiv.symm c)).trans ?_
    exact congrArg (fun a : (CategoryTheory.nerve D) _⦋0⦌ ↦ vertex a)
      (CategoryTheory.nerveMap_app_mk₀ F c)

theorem whiteheadCompatibility : TopologyModelSpec.whiteheadCompatibility.{u,v} := by
  intro X Y _ _ f
  apply and_congr Iff.rfl
  apply forall_congr' fun n ↦ forall_congr' fun x ↦ ?_
  let g := P202Specs.Topology.rawHigherMap n
    (⟨f, rfl⟩ : BasedMap x (f x))
  change Function.Bijective (g : _ → _) ↔
    Function.Bijective ((MulOpposite.op ∘ g) ∘ MulOpposite.unop)
  exact (MulOpposite.op_bijective.of_comp_iff' g).symm.trans
    (Function.Bijective.of_comp_iff _ MulOpposite.unop_bijective).symm

instance realizationCompactlyGenerated (X : SSet.{u}) :
    CompactlyGeneratedSpace (realization.obj X) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y _ f hf
  apply (TopCat.continuous_iff_of_isColimit (realizationCocone X)
    (realizationCoconeIsColimit X) f).2
  intro j
  let n := j.unop.1.unop
  let : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let S : CompHaus.{u} := CompHaus.of (ULift.{u} (StdSimplex ℝ (Fin (n.len + 1))))
  exact hf S ((realizationCocone X).ι.app j).hom

theorem compactlyGeneratedRealization : TopologyModelSpec.compactlyGeneratedRealization.{u} :=
  fun X ↦ realizationCompactlyGenerated X

private theorem continuous_toKificationOfCompact (X : TopCat.{u}) (S : CompHaus.{u})
    (g : C(S, X)) : Continuous[S.toTop.str, (kification X).str] g := by
  let eval : (Σ i : (T : CompHaus.{u}) × C(T, X), i.1) → X := fun ⟨⟨_, f⟩, x⟩ ↦ f x
  change Continuous[_, TopologicalSpace.coinduced eval inferInstance]
    (eval ∘ Sigma.mk ⟨S, g⟩)
  have h : Continuous[_, TopologicalSpace.coinduced eval inferInstance] eval :=
    continuous_coinduced_rng
  exact @Continuous.comp _ _ _ _ _ (TopologicalSpace.coinduced eval inferInstance) _ _
    h continuous_sigmaMk

instance kificationCompactlyGenerated (X : TopCat.{u}) :
    CompactlyGeneratedSpace (kification X) := by
  apply uCompactlyGeneratedSpace_of_continuous_maps
  intro Y _ f hf
  change Continuous[TopologicalSpace.compactlyGenerated.{u} X, _] (f : X → Y)
  refine @continuous_from_compactlyGenerated.{u} X Y X.str _ f (fun S g ↦ ?_)
  exact hf S ⟨g, continuous_toKificationOfCompact X S g⟩

theorem compactlyGeneratedKification : TopologyModelSpec.compactlyGeneratedKification.{u} :=
  fun X ↦ kificationCompactlyGenerated X

private theorem continuous_fromKification (X : TopCat.{u}) :
    Continuous[(kification X).str, X.str] (id : X → X) :=
  (@continuous_from_compactlyGenerated.{u} X X X.str X.str id) fun _ g ↦ g.continuous

theorem kificationContinuity : TopologyModelSpec.kificationContinuity.{u} := by
  intro X Y _ f
  constructor
  · intro hf
    exact @Continuous.comp _ _ _ X.str (kification Y).str Y.str _ _
      (continuous_fromKification Y) hf
  · intro hf
    apply @continuous_from_uCompactlyGeneratedSpace.{u} X Y X.str (kification Y).str _ f
    intro S g
    exact continuous_toKificationOfCompact Y S ⟨f ∘ g, hf.comp g.continuous⟩

theorem compactlyGeneratedProductContinuity :
    TopologyModelSpec.compactlyGeneratedProductContinuity.{u} := by
  intro Z X Y _ f
  rw [kificationContinuity Z (TopCat.of (X × Y)) f]
  exact ⟨fun hf ↦ ⟨continuous_fst.comp hf, continuous_snd.comp hf⟩,
    fun ⟨h₁, h₂⟩ ↦ h₁.prodMk h₂⟩

/-- Test evaluation on a compact Hausdorff parameter space. Precomposition
with the first component reduces to evaluation on that compact space. -/
theorem compactlyGeneratedEvaluation : TopologyModelSpec.compactlyGeneratedEvaluation.{u} := by
  intro X Y
  let M := TopCat.of C(X, Y)
  let P := TopCat.of (X × kification M)
  refine @continuous_from_compactlyGenerated.{u} P Y P.str Y.str
    (fun p ↦ (show C(X, Y) from p.2) p.1) ?_
  intro K g
  let x : C(K, X) := ⟨fun k ↦ (g k).1, continuous_fst.comp g.continuous⟩
  have hc : Continuous[K.toTop.str, (kification M).str] (fun k ↦ (g k).2) :=
    continuous_snd.comp g.continuous
  have hf : Continuous[K.toTop.str, M.str] (fun k : K ↦ (g k).2) :=
    @Continuous.comp _ _ _ K.toTop.str (kification M).str M.str _ _
      (continuous_fromKification M) hc
  have h := (ContinuousMap.continuous_precomp x (Z := Y)).comp hf
  exact continuous_eval.comp (h.prodMk continuous_id)

open P202Specs.SingularChains in
private def integralHomologyNonnegativeIso (n : ℕ) :
    integralHomology.{u} (n : ℤ) ≅ chainFunctor ℤ ℤ ⋙ HomologicalComplex.homologyFunctor _ _ n :=
  NatIso.ofComponents
    (fun X ↦ (complex ℤ ℤ X).extendHomologyIso (degreeEmbedding 0)
      (j := n) (j' := (n : ℤ)) (by simp [degreeEmbedding])) <| by
    intro X Y f
    exact HomologicalComplex.extendHomologyIso_hom_naturality (chainMap ℤ ℤ f)
      (degreeEmbedding 0) (j := n) (j' := (n : ℤ)) (by simp [degreeEmbedding])

private def normalizationInclusion :
    TopCat.toSSet.{u} ⋙ normalizedIntegralChains ⟶ P202Specs.SingularChains.chainFunctor ℤ ℤ :=
  Functor.whiskerLeft
    (TopCat.toSSet ⋙ (SimplicialObject.whiskering _ _).obj
      (P202Specs.SingularChains.finsuppFunctor ℤ ℤ))
    (AlgebraicTopology.inclusionOfMooreComplex _)

private instance normalizationInclusionQuasiIso (X : TopCat.{u}) :
    QuasiIso (normalizationInclusion.app X) :=
  AlgebraicTopology.DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex.quasiIso_hom

/-- Normalization of the actual integral singular complex preserves homology
naturally, including degree zero. -/
def normalizedSingularHomologyIso (n : ℕ) :
    integralHomology.{u} (n : ℤ) ≅ TopCat.toSSet ⋙ normalizedIntegralHomology n := by
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} ℤ) (ComplexShape.down ℕ) n
  let e : TopCat.toSSet ⋙ normalizedIntegralHomology n ≅
      P202Specs.SingularChains.chainFunctor ℤ ℤ ⋙ H :=
    NatIso.ofComponents
      (fun X ↦ isoOfQuasiIsoAt (normalizationInclusion.app X) n)
      (fun f ↦ (Functor.whiskerRight normalizationInclusion H).naturality f)
  exact integralHomologyNonnegativeIso n ≪≫ e.symm

theorem normalizedSingularComparison : TopologyModelSpec.normalizedSingularComparison.{u} :=
  fun n ↦ ⟨normalizedSingularHomologyIso n⟩

section RelativeNormalization

open P202Specs.RelativeSingularChains P202Specs.SingularChains

private def normalizedSingularInclusion : normalizedSingularChains.{u} ⟶ integralChains :=
  Functor.whiskerRight normalizationInclusion ((degreeEmbedding 0).extendFunctor _)

private instance normalizedSingularInclusionMono (X : TopCat.{u}) :
    Mono (normalizedSingularInclusion.app X) := by
  have : Mono (normalizationInclusion.app X) :=
    inferInstanceAs (Mono (AlgebraicTopology.inclusionOfMooreComplexMap (simplicialChains ℤ ℤ X)))
  exact P202.RelativeSingularChains.extend_mono (normalizationInclusion.app X) (degreeEmbedding 0)

private instance normalizedSingularInclusionQuasiIso (X : TopCat.{u}) :
    QuasiIso (normalizedSingularInclusion.app X) :=
  inferInstanceAs (QuasiIso (HomologicalComplex.extendMap (normalizationInclusion.app X)
    (degreeEmbedding 0)))

private instance normalizedSubspaceMono (P : SpacePair.{u}) :
    Mono (inclusion normalizedSingularChains P) := by
  have : Mono (inclusion integralChains P) := P202.RelativeSingularChains.ordinary_inclusion_mono ℤ ℤ P
  exact mono_of_mono_fac (normalizedSingularInclusion.naturality P.inclusion)

private def normalizePair (P : SpacePair.{u}) :
    relativeComplex normalizedSingularChains P ⟶ relativeComplex integralChains P :=
  cokernel.map _ _ (normalizedSingularInclusion.app P.sub)
    (normalizedSingularInclusion.app P.space) (normalizedSingularInclusion.naturality P.inclusion)

@[reassoc]
private theorem normalizePair_π (P : SpacePair.{u}) :
    projection normalizedSingularChains P ≫ normalizePair P =
      normalizedSingularInclusion.app P.space ≫ projection integralChains P :=
  cokernel.π_desc _ _ _

private def relativeNormalization :
    relativeNormalizedIntegralChains.{u} ⟶ relativeIntegralChains where
  app := normalizePair
  naturality P Q f := by
    change relativeMap normalizedSingularChains f ≫ normalizePair Q =
      normalizePair P ≫ relativeMap integralChains f
    apply (cancel_epi (projection normalizedSingularChains P)).mp
    rw [projection_map_assoc, normalizePair_π, normalizePair_π_assoc, projection_map,
      ← Category.assoc, normalizedSingularInclusion.naturality, Category.assoc]

private instance relativeNormalizationQuasiIso (P : SpacePair.{u}) :
    QuasiIso (relativeNormalization.app P) := by
  let φ : sequence normalizedSingularChains P ⟶ sequence integralChains P :=
    ShortComplex.Hom.mk (normalizedSingularInclusion.app P.sub) (normalizedSingularInclusion.app P.space)
      (relativeNormalization.app P) (normalizedSingularInclusion.naturality P.inclusion).symm
      (normalizePair_π P).symm
  have : Mono (inclusion integralChains P) := P202.RelativeSingularChains.ordinary_inclusion_mono ℤ ℤ P
  have hNorm : (sequence normalizedSingularChains P).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
      (P202.RelativeSingularChains.sequence_shortExact normalizedSingularChains P)
  have hOrd : (sequence integralChains P).ShortExact :=
    (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
      (P202.RelativeSingularChains.sequence_shortExact integralChains P)
  exact HomologicalComplex.HomologySequence.quasiIso_τ₃ φ hNorm hOrd
    (normalizedSingularInclusionQuasiIso P.sub) (normalizedSingularInclusionQuasiIso P.space)

/-- The map of relative complexes induced by inclusion of normalized
chains induces a natural isomorphism on integral relative homology. -/
def normalizedRelativeHomologyIso (n : ℤ) :
    relativeNormalizedIntegralHomology.{u} n ≅ relativeIntegralHomology n :=
  NatIso.ofComponents (fun P ↦ isoOfQuasiIsoAt (relativeNormalization.app P) n)
    (fun f ↦ (Functor.whiskerRight relativeNormalization
      (HomologicalComplex.homologyFunctor _ _ n)).naturality f)

theorem normalizedRelativeComparison : TopologyModelSpec.normalizedRelativeComparison.{u} :=
  fun n ↦ ⟨normalizedRelativeHomologyIso n⟩

end RelativeNormalization
end KTheoryFoundations.Topology
