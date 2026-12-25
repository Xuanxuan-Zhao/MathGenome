import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_TensorProbeNormalization
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathLayers
import Mathlib.LinearAlgebra.Dimension.Free

noncomputable section

open CategoryTheory
open P202Specs.ChainLES (DegreewiseShortExact)
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.FilteredPage
open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)
open AdvancedHomologicalAlgebra.FiniteFiltrationConvergence
open scoped TensorProduct

universe u

namespace JointGeometry.PathSerre

open JointGeometry.PathSerre.Specs JointGeometry.PathSerre.TensorSpecs
open SkeletalSpecs (baseFiltration)
open TensorRowSpecs
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂ HasHomotopyGroups)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

set_option maxHeartbeats 150000

section ClosedRepresentatives

variable {K : CochainComplex (ModuleCat.{u} F₂) ℤ} {F : Filtration K}
variable (D : F03Specs.PageData F) (C : PageCohomology.Data F D)

set_option backward.isDefEq.respectTransparency false in
/-- Passage from a closed cochain to the first page takes its class in the
graded cochain complex. -/
private theorem closedToPageFirst (p k : ℤ) :
    closedToPage F D 1 p k ≫ (C.firstIso p k).hom =
      closedCycles F p k ≫ (F.step p).homologyπ k ≫
        HomologicalComplex.homologyMap (F.projection p) k := by
  unfold closedToPage
  rw [Category.assoc, C.firstIso_formula]
  dsimp only [PageCohomology.firstClass]
  rw [HomologicalComplex.homologyπ_naturality, ← Category.assoc, ← Category.assoc]
  congr 1
  apply (cancel_mono ((F.graded p).iCycles k)).mp
  simp only [Category.assoc, HomologicalComplex.liftCycles_i, HomologicalComplex.cyclesMap_i]
  simp only [closedCycles, gradedRepresentative, ← Category.assoc, Subobject.ofLE_comp_ofLE,
    HomologicalComplex.liftCycles_i]

end ClosedRepresentatives

private theorem closedScalarFirstLayer {B : BasedCW.{u}}
    (A : F03Specs.PageData (baseFiltration B)) (C₀ : PageCohomology.Data (baseFiltration B) A)
    (p : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂)) :
    (firstPageLayerIso (𝟙 B.space) C₀ p p).hom (closedToPage (baseFiltration B) A 1 p p c) =
      HomologicalComplex.homologyMap ((baseFiltration B).projection p ≫
        ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p
        (((baseFiltration B).step p).homologyπ p (closedCycles (baseFiltration B) p p c)) := by
  have h := closedToPageFirst A C₀ p p
  have h₀ := ConcreteCategory.congr_hom h c
  simp only [ModuleCat.comp_apply] at h₀
  rw [HomologicalComplex.homologyMap_comp]
  let m := (HomologicalComplex.homologyFunctor _ _ (p : ℤ)).map
    ((skeletalLayerComparison (𝟙 B.space)).iso p).hom
  exact congrArg (fun v => m v) h₀

section Coordinates

variable {B : BasedCW.{u}}
variable {A : F03Specs.PageData (baseFiltration B)}
variable {D : F03Specs.PageData (EndpointFiltration B)}
variable (C₀ : PageCohomology.Data (baseFiltration B) A)
variable (C : PageCohomology.Data (EndpointFiltration B) D)

private abbrev BaseCellBasis (B : BasedCW.{u}) :=
  ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p)

private abbrev FiberLayerCoordinates (B : BasedCW.{u}) :=
  ∀ p q : ℕ, HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ) ≃ₗ[F₂]
    (Cell B p → FiberCoefficient B q)

private def scalarCoordinates (bs : BaseCellBasis B) : ScalarCoordinates A :=
  fun p => (firstPageLayerIso (𝟙 B.space) C₀ p p).toLinearEquiv.trans
    (baseCellCoordinates B p (bs p))

private def fiberCoordinates (ep : FiberLayerCoordinates B) (q : ℕ) : FiberCoordinates D q :=
  fun p => (firstPageLayerIso (endpoint B) C p ((p + q : ℕ) : ℤ)).toLinearEquiv.trans (ep p q)

private def cellularIncidence (bs : BaseCellBasis B)
    (hb : ∀ p : ℕ, DegreewiseShortExact (tripleChains (𝟙 B.space) p)) : Incidence B :=
  fun p i => (bs p).repr (layerBoundary (𝟙 B.space) p (hb p) (bs (p + 1) i))

private theorem scalarIncidence_of_cells (bs : BaseCellBasis B)
    (hb : ∀ p : ℕ, DegreewiseShortExact (tripleChains (𝟙 B.space) p)) :
    ScalarIncidence A (scalarCoordinates C₀ bs) (cellularIncidence bs hb) :=
  fun p x i => baseFirstDifferential B A C₀ p (hb p) bs x i

private theorem fiberIncidence_of_cells (ep : FiberLayerCoordinates B) (w : Incidence B)
    (he : ∀ p : ℕ, DegreewiseShortExact (tripleCochains (endpoint B) p))
    (hd : ∀ (p q : ℕ) (x : HCR F₂ (layer (endpoint B) p) ((p + q : ℕ) : ℤ))
      (i : Cell B (p + 1)),
      ep (p + 1) q (layerCoboundary (endpoint B) p q (he p) x) i =
        (w p i).sum (fun j s => s • ep p q x j))
    (q : ℕ) : FiberIncidence D q (fiberCoordinates C ep q) w := by
  intro p x i
  let x₁ := (firstPageLayerIso (endpoint B) C p ((p + q : ℕ) : ℤ)).hom x
  let y : object D 1 (p + 1 : ℕ) (((p + 1) + q : ℕ) : ℤ) :=
    reindex (object D 1) (by norm_cast) (by push_cast; omega)
      (D.differential 1 (by omega) p ((p + q : ℕ) : ℤ) x)
  change ep (p + 1) q
    ((firstPageLayerIso (endpoint B) C (p + 1) (((p + 1) + q : ℕ) : ℤ)).hom y) i = _
  have h := firstDifferential_skeletal (endpoint B) p ((p + q : ℕ) : ℤ)
    (((p + 1) + q : ℕ) : ℤ) (by push_cast; omega) D C x
  change (firstPageLayerIso (endpoint B) C (p + 1) (((p + 1) + q : ℕ) : ℤ)).hom y =
    layerCoboundary (endpoint B) p q (he p) x₁ at h
  exact (congrArg (fun z => ep (p + 1) q z i) h).trans (hd p q x₁ i)

/-- On the scalar first page the coefficient at a cell is evaluation on its
characteristic disk, after restricting the given cocycle to that layer. -/
private theorem scalarCoordinate_disk (bs : BaseCellBasis B) (p : ℕ) (i : Cell B p)
    (c : (closed (baseFiltration B) p p : ModuleCat F₂))
    (g : HR F₂ (disk p) p)
    (hb : bs p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) g) :
    scalarCoordinates C₀ bs p (closedToPage (baseFiltration B) A 1 p p c) i =
      layerEval (layer (𝟙 B.space) p) p
        (HomologicalComplex.homologyMap ((baseFiltration B).projection p ≫
          ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p
          (((baseFiltration B).step p).homologyπ p (closedCycles (baseFiltration B) p p c)))
        ((relativeHomologyFunctor F₂ p).map (characteristic B p i) g) := by
  change baseCellCoordinates B p (bs p)
    ((firstPageLayerIso (𝟙 B.space) C₀ p p).hom (closedToPage (baseFiltration B) A 1 p p c)) i = _
  rw [baseCellCoordinates_apply, hb, closedScalarFirstLayer A C₀ p c]

private theorem probe_of_coordinate (ep : FiberLayerCoordinates B)
    (p q : ℕ) (i : Cell B p) (g : HR F₂ (disk p) p)
    (l : diskProduct B p ⟶ layer (endpoint B) p)
    (t : object D 1 p ((p + q : ℕ) : ℤ))
    (a : F₂) (b : FiberCoefficient B q) (v : H F₂ (fiber B) q)
    (hprobe : ∀ x, fiberEval B q (ep p q x i) v =
      layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x (cellProbe B p q g l v))
    (hcoord : fiberCoordinates C ep q p t i = a • b) :
    layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ)
      ((firstPageLayerIso (endpoint B) C p ((p + q : ℕ) : ℤ)).hom t)
      (cellProbe B p q g l v) = a * fiberEval B q b v := by
  let x := (firstPageLayerIso (endpoint B) C p ((p + q : ℕ) : ℤ)).hom t
  let ev : FiberCoefficient B q →ₗ[F₂] F₂ :=
    (LinearMap.applyₗ (R := F₂) v).comp (fiberEval B q)
  exact (hprobe x).symm.trans ((congrArg ev hcoord).trans (ev.map_smul a b))

end Coordinates


section WitnessPackaging

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}

private def CycleProbeNormalization (D : F03Specs.PageData F) (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F) (E : AdditiveSecondPage D)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (p q : ℕ) (a : (G.step p).cycles (p : ℤ)) (b : HC F₂ (fiber B) q) : Prop :=
  let totalDegree := ((p + q : ℕ) : ℤ)
  let S := PageCohomology.shortComplex F D 1 (by omega)
    ((p : ℤ) - 1) (totalDegree - 1)
  let baseClass := (HomologicalComplex.homologyMap (G.inclusion p) p)
    ((G.step p).homologyπ p a)
  let baseLayer := (HomologicalComplex.homologyMap (G.projection p ≫ (L₀.iso p).hom) p)
    ((G.step p).homologyπ p a)
  ∃ z : S.cycles,
    (C.nextIso 1 (by omega) ((p : ℤ) - 1) (totalDegree - 1)).inv (S.homologyπ z) =
      reindex (object D 2) (by omega) (by omega) (E p q (baseClass ⊗ₜ[F₂] b)) ∧
    ∀ (i : Cell B p) (w : H F₂ (fiber B) q),
      let x := reindex (object D 1) (by omega) (by omega) (S.iCycles z)
      let x₁ := ((C.firstIso p totalDegree) ≪≫
        (HomologicalComplex.homologyFunctor _ _ totalDegree).mapIso (L.iso p)).hom x
      layerEval (layer (endpoint B) p) totalDegree x₁
          (cellProbe B p q (g p) (l p i) w) =
        layerEval (layer (𝟙 B.space) p) p baseLayer
          ((relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) *
            fiberEval B q b w

private theorem packageNormalizedPage {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F) (E : AdditiveSecondPage D)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (hG : IsSkeletal (𝟙 B.space) G) (hg : ∀ p, g p ≠ 0)
    (hl : ∀ p i, IsDiskLift B p i (l p i))
    (h : ∀ p q a b, CycleProbeNormalization D C L E G L₀ g l p q a b) :
    AdditiveSecondPageNormalized D C L E :=
  ⟨G, L₀, g, l, hG, hg, hl, h⟩

end WitnessPackaging

section Assembly

attribute [-instance] ZMod.instField CategoryTheory.Abelian.toPreadditive

variable {B : BasedCW.{u}}
variable {A : F03Specs.PageData (baseFiltration B)}
variable {D : F03Specs.PageData (EndpointFiltration B)}
variable (C₀ : PageCohomology.Data (baseFiltration B) A)
variable (C : PageCohomology.Data (EndpointFiltration B) D)

private def DiskLoopFormula (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (p q : ℕ) (b : FiberCoefficient B q)
    (x : ((baseFiltration B).step p).cycles (p : ℤ)) (t : object D 1 p ((p + q : ℕ) : ℤ)) : Prop :=
  ∀ (i : Cell B p) (v : H F₂ (fiber B) q),
    layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ)
      ((firstPageLayerIso (endpoint B) C p ((p + q : ℕ) : ℤ)).hom t)
      (cellProbe B p q (g p) (l p i) v) =
    layerEval (layer (𝟙 B.space) p) p
      (HomologicalComplex.homologyMap ((baseFiltration B).projection p ≫
        ((skeletalLayerComparison (𝟙 B.space)).iso p).hom) p
        (((baseFiltration B).step p).homologyπ p x))
      ((relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) * fiberEval B q b v

private theorem diskLoopFormula_of_coordinates
    (bs : BaseCellBasis B) (ep : FiberLayerCoordinates B)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (hb : ∀ p i, bs p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p))
    (hprobe : ∀ p q x i v, fiberEval B q (ep p q x i) v =
      layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
        (cellProbe B p q (g p) (l p i) v))
    (p q : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂))
    (b : FiberCoefficient B q) (t : object D 1 p ((p + q : ℕ) : ℤ))
    (hcoords : fiberCoordinates C ep q p t =
      fun i => scalarCoordinates C₀ bs p (closedToPage (baseFiltration B) A 1 p p c) i • b) :
    DiskLoopFormula C g l p q b (closedCycles (baseFiltration B) p p c) t := by
  intro i v
  let a : F₂ := scalarCoordinates C₀ bs p (closedToPage (baseFiltration B) A 1 p p c) i
  have h := probe_of_coordinate C ep p q i (g p) (l p i) t a b v
    (fun x => hprobe p q x i v)
    (congrArg (fun f : Cell B p → FiberCoefficient B q => f i) hcoords)
  exact h.trans (congrArg (fun k : F₂ => k * fiberEval B q b v)
    (scalarCoordinate_disk C₀ bs p i c (g p) (hb p i)))

private def NormalizedCycle (E : AdditiveSecondPage D)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (p q : ℕ) (x : ((baseFiltration B).step p).cycles (p : ℤ)) (b : FiberCoefficient B q) : Prop :=
  CycleProbeNormalization D C (skeletalLayerComparison (endpoint B)) E (baseFiltration B)
    (skeletalLayerComparison (𝟙 B.space)) g l p q x b

set_option maxHeartbeats 1200000 in
private theorem normalizedCycle_of_closed (E : AdditiveSecondPage D)
    (bs : BaseCellBasis B) (ep : FiberLayerCoordinates B)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (hb : ∀ p i, bs p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p))
    (hprobe : ∀ p q x i v, fiberEval B q (ep p q x i) v =
      layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
        (cellProbe B p q (g p) (l p i) v))
    (p q : ℕ) (c : (closed (baseFiltration B) p p : ModuleCat F₂)) (b : FiberCoefficient B q)
    (hE : Representative A D q C (scalarCoordinates C₀ bs)
      (fiberCoordinates C ep q) p (E p q) c b) :
    NormalizedCycle C E g l p q (closedCycles (baseFiltration B) p p c) b := by
  unfold NormalizedCycle CycleProbeNormalization
  unfold Representative HasRepresentative at hE
  obtain ⟨z, hz, hcoords⟩ := hE
  refine ⟨z, hz, ?_⟩
  exact diskLoopFormula_of_coordinates C₀ C bs ep g l hb hprobe p q c b _ hcoords

private theorem normalize_from_row (E : AdditiveSecondPage D)
    (bs : BaseCellBasis B) (ep : FiberLayerCoordinates B)
    (g : ∀ p : ℕ, HR F₂ (disk p) p)
    (l : ∀ (p : ℕ) (_i : Cell B p), diskProduct B p ⟶ layer (endpoint B) p)
    (hg : ∀ p, g p ≠ 0)
    (hb : ∀ p i, bs p i = (relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p))
    (hl : ∀ p i, IsDiskLift B p i (l p i))
    (hprobe : ∀ p q x i v, fiberEval B q (ep p q x i) v =
      layerEval (layer (endpoint B) p) ((p + q : ℕ) : ℤ) x
        (cellProbe B p q (g p) (l p i) v))
    (hE : ∀ p q c b, Representative A D q C (scalarCoordinates C₀ bs)
      (fiberCoordinates C ep q) p (E p q) c b) :
    AdditiveSecondPageNormalized D C (skeletalLayerComparison (endpoint B)) E := by
  let F := baseFiltration B
  have hcycle (p q : ℕ) (x : (F.step p).cycles (p : ℤ)) (b : FiberCoefficient B q) :
      NormalizedCycle C E g l p q x b := by
    have hs := (ModuleCat.epi_iff_surjective (closedCycles F p p)).mp inferInstance
    exact (hs.forall (p := fun y => NormalizedCycle C E g l p q y b)).mpr
      (fun c => normalizedCycle_of_closed C₀ C E bs ep g l hb hprobe p q c b (hE p q c b)) x
  exact packageNormalizedPage C (skeletalLayerComparison (endpoint B)) E F
    (skeletalLayerComparison (𝟙 B.space)) g l
    (JointGeometry.PathSerre.skeletalFiltration_isSkeletal (𝟙 B.space)) hg hl hcycle

end Assembly

private theorem normalizeSecondPageWithBaseData (row : RowComparison.{u, 0})
    {B : BasedCW.{u}} (A : F03Specs.PageData (baseFiltration B))
    (C₀ : PageCohomology.Data (baseFiltration B) A)
    (n : ℕ) (hn : 1 ≤ n) (hB : HasHomotopyGroups (n + 1) B)
    (hfinite : ∀ q : ℕ, FiniteDimensional F₂ (FiberCoefficient B q))
    (D : F03Specs.PageData (EndpointFiltration B)) (C : PageCohomology.Data (EndpointFiltration B) D) :
    ∃ E : AdditiveSecondPage D,
      AdditiveSecondPageNormalized D C (skeletalLayerComparison (endpoint B)) E := by
  classical
  obtain ⟨g, bs, l, ep, hg, hbs, hl, _, hprobe, hdelta⟩ := JointGeometry.PathLayers.layers n hn B hB
  choose hb he hd using hdelta
  let a := scalarCoordinates C₀ bs
  let e := fiberCoordinates C ep
  let w := cellularIncidence bs hb
  have hrow (q : ℕ) : ∀ p : ℕ, ∃ E, ∀ c b, Representative A D q C a (e q) p E c b := by
    let := hfinite q
    have β := Module.finBasis F₂ (FiberCoefficient B q)
    exact (row B A C₀ D C q β a (e q) w (scalarIncidence_of_cells C₀ bs hb)
      (fiberIncidence_of_cells C ep w he hd q)).2
  have hpage (p q : ℕ) := hrow q p
  choose E hE using hpage
  exact ⟨E, normalize_from_row C₀ C E bs ep g l hg hbs hl hprobe hE⟩

/-- The common cellular row determines the additive comparison, with the
class and all geometric probe evaluations realized by one quotient cycle. -/
theorem probeNormalizedSecondPage : TensorProbeSpecs.ProbeNormalizedSecondPage.{u} := by
  intro row n hn B hB hfinite D C
  let A := FilteredPage.pageData (baseFiltration B)
  exact normalizeSecondPageWithBaseData row A (PageCohomology.data (baseFiltration B) A)
    n hn hB hfinite D C

end JointGeometry.PathSerre
