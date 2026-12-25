import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Cohomology.UniversalCoefficients

/-! Canonical singular cochains and layer coordinates for the skeletal pages. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra
open FilteredPage
open scoped unitInterval

universe u

namespace JointGeometry.PathSerre.SkeletalSpecs

open JointGeometry.PathSerre.Specs
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.FilteredPages.Specs (object)

variable {B : BasedCW.{u}} {X : TopCat.{u}}

theorem cochainRestriction_factor (f : X ⟶ B.space) {p q : ℤ} (h : p ≤ q) :
    cochainRestriction f q ≫
        (cochains F₂).map (stageInclusion f (Int.toNat_le_toNat h)).op =
      cochainRestriction f p := by
  rw [← Functor.map_comp, ← op_comp]
  rfl

/-- Relative cochains of the stages as subobjects of the total cochains. -/
def skeletalFiltration (f : X ⟶ B.space) : Filtration (Cochains X) where
  piece p k := kernelSubobject ((cochainRestriction f p).f k)
  decreasing p k := by
    have h := HomologicalComplex.congr_hom (cochainRestriction_factor f
      (show p ≤ p + 1 by omega)) k
    rw [← h]
    exact kernelSubobject_comp_le _ _
  preserved p i j := by
    let ρ := cochainRestriction f p
    let a := (kernelSubobject (ρ.f i)).arrow
    have h : (a ≫ (Cochains X).d i j) ≫ ρ.f j = 0 := by
      rw [Category.assoc, ← ρ.comm, ← Category.assoc, kernelSubobject_arrow_comp, zero_comp]
    exact ⟨factorThruKernelSubobject _ _ h, factorThruKernelSubobject_comp_arrow _ _ h⟩

theorem skeletalFiltration_isSkeletal (f : X ⟶ B.space) :
    IsSkeletal f (skeletalFiltration f) := fun _ _ => rfl

open FiniteFiltrationConvergence

private abbrev totalPair (f : X ⟶ B.space) (p : ℤ) : Pair.{u} :=
  ⟨X, stageSet f p.toNat⟩

private abbrev pairSeq (f : X ⟶ B.space) (p : ℤ) :=
  P202Specs.CohomologyPairs.cochainSequence F₂ F₂ (totalPair f p)

private theorem pairSeq_restriction (f : X ⟶ B.space) (p : ℤ) :
    (pairSeq f p).g = cochainRestriction f p := rfl

private noncomputable def stepIsoComponent (f : X ⟶ B.space) (p k : ℤ) :
    ((skeletalFiltration f).step p).X k ≅ (pairSeq f p).X₁.X k := by
  let S := (pairSeq f p).map (HomologicalComplex.eval _ _ k)
  have h : S.ShortExact := P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p) k
  letI := h.mono_f
  let i : S.X₁ ≅ kernel S.g :=
    IsLimit.conePointUniqueUpToIso h.exact.fIsKernel (limit.isLimit (parallelPair S.g 0))
  exact kernelSubobjectIso ((cochainRestriction f p).f k) ≪≫ i.symm

private theorem stepIsoComponent_comm (f : X ⟶ B.space) (p k : ℤ) :
    (stepIsoComponent f p k).hom ≫ (pairSeq f p).f.f k =
      ((skeletalFiltration f).inclusion p).f k := by
  let S := (pairSeq f p).map (HomologicalComplex.eval _ _ k)
  have h : S.ShortExact := P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p) k
  let := h.mono_f
  let e := IsLimit.conePointUniqueUpToIso h.exact.fIsKernel
    (limit.isLimit (parallelPair S.g 0))
  have he : e.inv ≫ S.f = kernel.ι S.g :=
    IsLimit.conePointUniqueUpToIso_inv_comp h.exact.fIsKernel
      (limit.isLimit (parallelPair S.g 0)) WalkingParallelPair.zero
  change ((kernelSubobjectIso S.g).hom ≫ e.inv) ≫ S.f = (kernelSubobject S.g).arrow
  rw [Category.assoc, he, kernelSubobject_arrow]

private def stepIso (f : X ⟶ B.space) (p : ℤ) :
    (skeletalFiltration f).step p ≅ (pairSeq f p).X₁ :=
  HomologicalComplex.Hom.isoOfComponents (stepIsoComponent f p) fun i j hij => by
    have h := P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p) j
    let : Mono ((pairSeq f p).f.f j) := h.mono_f
    apply (cancel_mono ((pairSeq f p).f.f j)).mp
    calc
      _ = (stepIsoComponent f p i).hom ≫
          ((pairSeq f p).f.f i ≫ (Cochains X).d i j) := by
        rw [Category.assoc, ← (pairSeq f p).f.comm]
        rfl
      _ = ((skeletalFiltration f).inclusion p).f i ≫ (Cochains X).d i j := by
        erw [← Category.assoc, stepIsoComponent_comm]
        rfl
      _ = ((skeletalFiltration f).step p).d i j ≫ ((skeletalFiltration f).inclusion p).f j :=
        ((skeletalFiltration f).inclusion p).comm i j
      _ = _ := by
        erw [Category.assoc, stepIsoComponent_comm]
        rfl

private theorem stepIso_comm (f : X ⟶ B.space) (p : ℤ) :
    (stepIso f p).hom ≫ (pairSeq f p).f = (skeletalFiltration f).inclusion p := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact stepIsoComponent_comm f p k

open P202Specs.RelativeFundamentalClass (boundaryPair)
open P202Specs.RelativeFundamentalClass.Triple
open P202Specs.CohomologyPairs (dualFunctor dualComplexFunctor cochainSequenceMap)
open P202Specs.ChainLES (DegreewiseShortExact connecting)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem dualDegreewiseShortExact
    (S : ShortComplex (ChainComplex (ModuleCat.{u} F₂) ℤ))
    (hS : DegreewiseShortExact S) :
    DegreewiseShortExact (S.op.map (dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ))) := by
  intro k
  let T := S.map (HomologicalComplex.eval _ _ k)
  have ht : T.ShortExact := hS k
  have hi := ht.moduleCat_injective_f
  obtain ⟨r, hr⟩ := T.f.hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact P202.CohomologyPairs.dual_shortExact F₂ F₂ T ht
    ⟨ModuleCat.ofHom r, ModuleCat.hom_ext hr⟩

/-- Degreewise exactness of the cochain triple defining the first differential. -/
theorem skeletalTriple_shortExact (f : X ⟶ B.space) (p : ℕ) :
    DegreewiseShortExact (tripleCochains f p) := by
  let : TopologicalSpace (stageSet f (p + 2)) := (stage f (p + 2)).str
  let h := Set.preimage_mono (f := @Subtype.val X (stageSet f (p + 2)))
    (Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p)))
  let := P202.RelativeSingularChains.ordinary_inclusion_mono F₂ F₂
    (boundaryPair (stageSet f (p + 2)) (Subtype.val ⁻¹' stageSet f (p + 1)))
  exact dualDegreewiseShortExact _ (P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact
    (M := stageSet f (p + 2)) (chains F₂) h)

private abbrev skeletalRelative (f : X ⟶ B.space) (p : ℤ) :=
  (relativeCochains F₂).obj (op (totalPair f p))

private def stageComparisonFirst (f : X ⟶ B.space) (p : ℕ) :
    skeletalRelative f ((p : ℤ) + 1) ⟶ skeletalRelative f p :=
  (relativeCochains F₂).map
    (tripleProjection (Set.preimage_mono (f := f)
      (skeletonBelow_mono B (Nat.le_succ p)))).op

private def stageComparisonSecond (f : X ⟶ B.space) (p : ℕ) :
    skeletalRelative f p ⟶ (relativeCochains F₂).obj (op (layer f p)) :=
  (relativeCochains F₂).map (tripleInclusion (stageSet f p) (stageSet f (p+1))).op

private abbrev stageComparisonSeq (f : X ⟶ B.space) (p : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ) :=
  ShortComplex.mk (stageComparisonFirst f p) (stageComparisonSecond f p) (by
    let h := Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p))
    exact ((tripleSequence (chains F₂) h).op.map
      (dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ))).zero)

private theorem stageComparisonSeq_exact (f : X ⟶ B.space) (p : ℕ) :
    (stageComparisonSeq f p).ShortExact := by
  let h := Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p))
  let := P202.RelativeSingularChains.ordinary_inclusion_mono F₂ F₂ (totalPair f (p + 1))
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  exact dualDegreewiseShortExact _ (P202.RelativeFundamentalClass.Triple.triple_degreewiseShortExact
    (chains F₂) h)


set_option maxHeartbeats 1200000 in
private theorem stageComparisonSeq_f_comm (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).transition p ≫ (stepIso f p).hom =
      (stepIso f ((p : ℤ) + 1)).hom ≫ (stageComparisonSeq f p).f := by
  let i := (pairSeq f p).f
  have h : (pairSeq f p).ShortExact := HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.CohomologyPairs.short_exact F₂ F₂ (totalPair f p))
  let : Mono i := h.mono_f
  apply (cancel_mono i).mp
  have hnat := (cochainSequenceMap F₂ F₂ (tripleProjection
      (Set.preimage_mono (f := f) (skeletonBelow_mono B (Nat.le_succ p))))).comm₁₂
  change (stageComparisonSeq f p).f ≫ i = (pairSeq f ((p : ℤ)+1)).f ≫
    (cochains F₂).map (𝟙 X).op at hnat
  erw [op_id, (cochains F₂).map_id, Category.comp_id] at hnat
  change ((_ ≫ (stepIso f p).hom) ≫ (pairSeq f p).f) = _
  calc
    _ = (skeletalFiltration f).transition p ≫ (skeletalFiltration f).inclusion p := by
      erw [Category.assoc, stepIso_comm]
      rfl
    _ = (skeletalFiltration f).inclusion ((p : ℤ) + 1) := by
      apply HomologicalComplex.Hom.ext
      funext k
      exact Subobject.ofLE_arrow _
    _ = _ := by erw [Category.assoc, hnat, stepIso_comm]

private theorem stageComparisonSeq_g_comm (f : X ⟶ B.space) (p : ℕ) :
    (stageComparisonSeq f p).g ≫
        (P202Specs.CohomologyPairs.cochainSequence F₂ F₂ (layer f p)).f =
      (pairSeq f p).f ≫ cochainRestriction f ((p+1 : ℕ) : ℤ) :=
  (cochainSequenceMap F₂ F₂ (tripleInclusion (stageSet f p) (stageSet f (p+1)))).comm₁₂

private abbrev stepLayerSequence (f : X ⟶ B.space) (p : ℕ) :
    ShortComplex (CochainComplex (ModuleCat.{u} F₂) ℤ) :=
  ShortComplex.mk ((skeletalFiltration f).transition p)
    ((stepIso f p).hom ≫ (stageComparisonSeq f p).g) (by
      erw [← Category.assoc, stageComparisonSeq_f_comm, Category.assoc, ShortComplex.zero, comp_zero])

private theorem stepLayerSequence_exact (f : X ⟶ B.space) (p : ℕ) :
    (stepLayerSequence f p).ShortExact :=
  (ShortComplex.shortExact_iff_of_iso (ShortComplex.isoMk
    (S₁ := stepLayerSequence f p) (S₂ := stageComparisonSeq f p)
    (stepIso f ((p : ℤ)+1)) (stepIso f p) (Iso.refl _)
    (stageComparisonSeq_f_comm f p).symm
    (by
      erw [Iso.refl_hom, Category.comp_id]
      rfl))).mpr (stageComparisonSeq_exact f p)

private def layerDesc (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).graded p ⟶ (relativeCochains F₂).obj (op (layer f p)) :=
  (skeletalFiltration f).quotientDesc p (stepLayerSequence f p).g (stepLayerSequence f p).zero

private theorem layerDesc_isIso (f : X ⟶ B.space) (p : ℕ) : IsIso (layerDesc f p) := by
  have hcomp (k : ℤ) : IsIso ((layerDesc f p).f k) := by
    have h := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
      (stepLayerSequence_exact f p) k
    let : Mono ((HomologicalComplex.eval _ _ k).map (stepLayerSequence f p).f) := h.mono_f
    let : Epi ((HomologicalComplex.eval _ _ k).map (stepLayerSequence f p).g) := h.epi_g
    let e := IsColimit.coconePointUniqueUpToIso (colimit.isColimit
      (parallelPair (((skeletalFiltration f).transition p).f k) 0)) h.gIsCokernel
    have he : cokernel.π (((skeletalFiltration f).transition p).f k) ≫ e.hom =
        (stepLayerSequence f p).g.f k :=
      IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one
    have hm : (layerDesc f p).f k = e.hom := by
      apply (cancel_epi (cokernel.π _)).mp
      exact (cokernel.π_desc _ _ _).trans he.symm
    rw [hm]
    exact e.isIso_hom
  exact HomologicalComplex.Hom.isIso_of_components _

private theorem layerDesc_projection (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).projection p ≫ layerDesc f p = (stepLayerSequence f p).g := by
  apply HomologicalComplex.Hom.ext
  funext k
  exact cokernel.π_desc _ _ _

private abbrev layerAbs (f : X ⟶ B.space) (p : ℕ) :
    (relativeCochains F₂).obj (op (layer f p)) ⟶ Cochains (stage f (p+1)) :=
  (P202Specs.CohomologyPairs.cochainSequence F₂ F₂ (layer f p)).f

private theorem layerDesc_restriction (f : X ⟶ B.space) (p : ℕ) :
    (skeletalFiltration f).projection p ≫ layerDesc f p ≫ layerAbs f p =
      (skeletalFiltration f).inclusion p ≫ cochainRestriction f ((p+1 : ℕ) : ℤ) := by
  let F := skeletalFiltration f
  let d := layerDesc f p
  let j := layerAbs f p
  let e := (stepIso f p).hom
  let g := stageComparisonSecond f p
  let a := (pairSeq f p).f
  let r := cochainRestriction f ((p+1 : ℕ) : ℤ)
  have h₁ : F.projection p ≫ d = e ≫ g := layerDesc_projection f p
  have h₂ : g ≫ j = a ≫ r := stageComparisonSeq_g_comm f p
  have h₃ : e ≫ a = F.inclusion p := stepIso_comm f p
  change F.projection p ≫ d ≫ j = F.inclusion p ≫ r
  calc
    _ = (F.projection p ≫ d) ≫ j := (Category.assoc _ _ _).symm
    _ = (e ≫ g) ≫ j := congrArg (fun m => m ≫ j) h₁
    _ = e ≫ (g ≫ j) := Category.assoc _ _ _
    _ = e ≫ (a ≫ r) := congrArg (fun m => e ≫ m) h₂
    _ = (e ≫ a) ≫ r := (Category.assoc _ _ _).symm
    _ = F.inclusion p ≫ r := congrArg (fun m => m ≫ r) h₃

/-- Restriction and quotient identify each graded cochain complex with the
ordinary relative cochains of that skeletal layer. -/
def skeletalLayerComparison (f : X ⟶ B.space) : LayerComparison f (skeletalFiltration f) where
  iso p := @asIso _ _ _ _ (layerDesc f p) (layerDesc_isIso f p)
  restriction p := layerDesc_restriction f p



def firstPageLayerIso (f : X ⟶ B.space)
    {D : F03Specs.PageData (skeletalFiltration f)}
    (C : PageCohomology.Data (skeletalFiltration f) D) (p : ℕ) (k : ℤ) :
    object D 1 p k ≅ HCR F₂ (layer f p) k :=
  C.firstIso p k ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso
    ((skeletalLayerComparison f).iso p)


open AdvancedHomologicalAlgebra.MultiplicativePages (reindex)

/-- The ordinary base filtration is the skeletal filtration of the identity map. -/
abbrev baseFiltration (B : BasedCW.{u}) := skeletalFiltration (𝟙 B.space)

/-- Evaluation on each basis class gives the scalar cellular coordinates. -/
def baseCellCoordinates (B : BasedCW.{u}) (p : ℕ)
    (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p)) :
    HCR F₂ (layer (𝟙 B.space) p) p ≃ₗ[F₂] (Cell B p → F₂) :=
  (LinearEquiv.ofBijective (layerEval (layer (𝟙 B.space) p) p)
    (P202.UniversalCoefficients.evaluation_bijective F₂
      (relativeChains F₂ (layer (𝟙 B.space) p)) p)).trans
    (b.constr (M' := F₂) F₂).symm

namespace Expected
set_option linter.unusedVariables false

def skeletalFiltration_type :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space), Filtration (Cochains X)

def skeletalLayerComparison_type :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space),
    LayerComparison f (skeletalFiltration f)

def firstPageLayerIso_type :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space)
    {D : F03Specs.PageData (skeletalFiltration f)}
    (C : PageCohomology.Data (skeletalFiltration f) D) (p : ℕ) (k : ℤ),
    object D 1 p k ≅ HCR F₂ (layer f p) k

def baseCellCoordinates_type :=
  ∀ (B : BasedCW.{u}) (p : ℕ)
    (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p)),
    HCR F₂ (layer (𝟙 B.space) p) p ≃ₗ[F₂] (Cell B p → F₂)

def skeletalFiltration_isSkeletal : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space),
    IsSkeletal f (skeletalFiltration f)

def skeletalTriple_shortExact : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p : ℕ),
    DegreewiseShortExact (tripleCochains f p)

def baseCellCoordinates_apply : Prop :=
  ∀ (B : BasedCW.{u}) (p : ℕ)
    (b : Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
    (x : HCR F₂ (layer (𝟙 B.space) p) p) (i : Cell B p),
    baseCellCoordinates B p b x i = layerEval (layer (𝟙 B.space) p) p x (b i)

def baseLayer_cohomology_isZero : Prop :=
  ∀ (B : BasedCW.{u}) (p : ℕ) (k : ℤ), k ≠ p →
    IsZero (HCR F₂ (layer (𝟙 B.space) p) k)

/-- The scalar comparison is fixed by its value on closed representatives. -/
def baseSecondPage : Prop :=
  ∀ (B : BasedCW.{u}) (D : F03Specs.PageData (baseFiltration B)) (p : ℕ),
    ∃ e : object D 2 p p ≅ HC F₂ B.space p,
      closedToPage (baseFiltration B) D 2 p p ≫ e.hom =
        closedClass (baseFiltration B) p p ≫ (cohomologyPiece (baseFiltration B) p p).arrow

/-- Evaluation on the chosen base cell basis converts the actual first differential
to the transpose of cellular incidence. The characteristic-disk bases from
PathLayers can be used directly here. -/
def baseFirstDifferential : Prop :=
  ∀ (B : BasedCW.{u}) (D : F03Specs.PageData (baseFiltration B))
    (C : PageCohomology.Data (baseFiltration B) D)
    (p : ℕ) (hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p))
    (b : ∀ r : ℕ, Module.Basis (Cell B r) F₂ (HR F₂ (layer (𝟙 B.space) r) r))
    (x : object D 1 p p) (i : Cell B (p+1)),
      let a := (b p).repr (layerBoundary (𝟙 B.space) p hb (b (p+1) i))
      let y := reindex (object D 1) (by norm_cast) (by norm_cast)
        (D.differential 1 (by omega) p p x)
      baseCellCoordinates B (p+1) (b (p+1))
        ((firstPageLayerIso (𝟙 B.space) C (p+1) (p+1 : ℕ)).hom y) i =
      a.sum (fun j c => c • baseCellCoordinates B p (b p)
        ((firstPageLayerIso (𝟙 B.space) C p p).hom x) j)

def cohomologyPiece_skeletal : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}} (f : X ⟶ B.space) (p k : ℤ),
    cohomologyPiece (skeletalFiltration f) p k =
      kernelSubobject (restrictTotal f k p.toNat)

def firstQuadrant_skeletal_conditional : Prop :=
  ∀ {B : BasedCW.{u}}
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D)
    (L : LayerComparison (endpoint B) (skeletalFiltration (endpoint B))),
    FirstQuadrant D

def abutment_conditional : Prop :=
  ∀ {B : BasedCW.{u}}
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (convergence : JointGeometry.PathLayers.Specs.Expected.convergence.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
    Abutment D

def firstDifferential_skeletal : Prop :=
  ∀ {B : BasedCW.{u}} {X : TopCat.{u}}
    (f : X ⟶ B.space) (p : ℕ) (k m : ℤ) (hm : k+1 = m)
    (D : F03Specs.PageData (skeletalFiltration f))
    (C : PageCohomology.Data (skeletalFiltration f) D)
    (x : object D 1 p k),
    ((C.firstIso (p+1 : ℕ) m) ≪≫
      (HomologicalComplex.homologyFunctor _ _ m).mapIso
        ((skeletalLayerComparison f).iso (p+1))).hom
      (reindex (object D 1) (by norm_cast) hm (D.differential 1 (by omega) p k x)) =
    connecting (SkeletalSpecs.skeletalTriple_shortExact f p) k m (by simp [← hm])
      (((C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso
        ((skeletalLayerComparison f).iso p)).hom x |>
          (relativeCohomologyFunctor F₂ k).map (tripleLowerMap f p).op)

def firstDifferential_cellular_conditional : Prop :=
  ∀ {B : BasedCW.{u}}
    (layers : JointGeometry.PathLayers.Specs.Expected.layers.{u})
    (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
    ∃ (b : ∀ p : ℕ, Module.Basis (Cell B p) F₂ (HR F₂ (layer (𝟙 B.space) p) p))
      (e : ∀ p q : ℕ, object D 1 p ((p+q : ℕ) : ℤ) ≃ₗ[F₂] (Cell B p → HC F₂ (fiber B) q)),
      ∀ p : ℕ, ∃ hb : DegreewiseShortExact (tripleChains (𝟙 B.space) p),
        ∀ (q : ℕ) (x : object D 1 p ((p+q : ℕ) : ℤ)) (i : Cell B (p+1)),
          let a := (b p).repr (layerBoundary (𝟙 B.space) p hb (b (p+1) i))
          e (p+1) q (reindex (object D 1) (by norm_cast) (by push_cast; omega)
            (D.differential 1 (by omega) p ((p+q : ℕ) : ℤ) x)) i =
            a.sum (fun j c => c • e p q x j)

def firstQuadrant_skeletal : Prop :=
  ∀ {B : BasedCW.{u}} (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
    FirstQuadrant D

def abutment_skeletal : Prop :=
  ∀ {B : BasedCW.{u}} (n : ℕ) (hn : 1 ≤ n)
    (hB : JointGeometry.EMSpaces.Specs.HasHomotopyGroups (n+1) B)
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D),
    Abutment D

end Expected
end JointGeometry.PathSerre.SkeletalSpecs
