import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductDiagonal
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_FilteredPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_SkeletalPages
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_CellularBaseCup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_PathSerre_MultiplicativeAssembly

import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_CellularBaseCup
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ExternalProduct
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_ProductProbeCoordinates
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_PathSerre_TensorPage
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open AdvancedHomologicalAlgebra AdvancedHomologicalAlgebra.FilteredPage
open AdvancedHomologicalAlgebra.MultiplicativePages (carrier reindex degreeCast)
open JointGeometry.FilteredPages.Specs (FilteredPairing PagePairing object classOf)
open scoped unitInterval

universe u v

namespace JointGeometry.PathSerre

open JointGeometry.PathSerre.Specs (Cochains pathCochains InducesCup SuccessiveProducts)
open SkeletalSpecs (skeletalFiltration)
open JointGeometry.Spectra.Specs (BasedCW)
open JointGeometry.EMSpaces.Specs (F₂)
open JointGeometry.Homology.Specs (cochains cohomologyFunctor cup cohomologyCross HC H kronecker homologyFunctor)
open JointGeometry.PathLayers.Specs (endpoint pathSpace stage stageSet stageToTotal)
open ExternalProductSpecs (total productStageSpace productStageInclusion productRestriction
  productFiltration ExteriorPairing InducesExteriorCup)
open ProductDiagonalSpecs (diagonal endpointProductStage)
open P202Specs.AlexanderWhitney (firstProjection secondProjection)
open P202Specs.CupProduct (hPullback)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem mem_carrier_kernel {R : Type u} [CommRing R]
    {M N : ModuleCat.{v} R} (f : M ⟶ N) (x : M) :
    x ∈ carrier (kernelSubobject f) ↔ f x = 0 := by
  change (∃ y : (kernelSubobject f : ModuleCat R), (kernelSubobject f).arrow y = x) ↔ _
  constructor
  · rintro ⟨y, rfl⟩
    exact ConcreteCategory.congr_hom (kernelSubobject_arrow_comp f) y
  · intro hx
    let g : ModuleCat.of R f.hom.ker ⟶ M := ModuleCat.ofHom f.hom.ker.subtype
    have hg : g ≫ f = 0 := by
      ext a
      exact a.property
    exact ⟨factorThruKernelSubobject f g hg ⟨x, hx⟩,
      ConcreteCategory.congr_hom (factorThruKernelSubobject_comp_arrow f g hg)
        (⟨x, hx⟩ : f.hom.ker)⟩

private theorem degreeCast_map {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (g : K ⟶ L)
    {i j : ℤ} (h : i = j) (x : K.X i) :
    g.f j (degreeCast h x) = degreeCast h (g.f i x) := by
  subst j
  rfl

/-- Pull exterior cochains back along a map from the path space preserving
the skeletal stages. -/
def pullExteriorPairing {B : BasedCW.{u}} (P : ExteriorPairing B)
    (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p)) :
    FilteredPairing (skeletalFiltration (endpoint B)) (skeletalFiltration (endpoint B))
      (skeletalFiltration (endpoint B)) where
  mul n m := (P.mul n m).compr₂ (((cochains F₂).map f.op).f (n+m)).hom
  filtered p n s m x y hx hy := by
    let t := (p+s).toNat
    let fp : stage (endpoint B) t ⟶ productStageSpace B t :=
      TopCat.ofHom ⟨fun z => ⟨f z.val, hf t z.property⟩,
        (f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
    have h := P.filtered p n s m x y hx hy
    change P.mul n m x y ∈ carrier (kernelSubobject ((productRestriction B (p+s)).f (n+m))) at h
    change ((cochains F₂).map f.op).f (n+m) (P.mul n m x y) ∈
      carrier (kernelSubobject ((Specs.cochainRestriction (endpoint B) (p+s)).f (n+m)))
    rw [mem_carrier_kernel] at h ⊢
    have hcomp : ((cochains F₂).map f.op) ≫ Specs.cochainRestriction (endpoint B) (p+s) =
        productRestriction B (p+s) ≫ (cochains F₂).map fp.op := by
      rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp]
      rfl
    have hvalue := ConcreteCategory.congr_hom
      (HomologicalComplex.congr_hom hcomp (n+m)) (P.mul n m x y)
    simp only [HomologicalComplex.comp_f, ConcreteCategory.comp_apply] at hvalue
    rw [hvalue, h, map_zero]
  leibniz n m x y := by
    let g := (cochains F₂).map f.op
    change (pathCochains B).d (n+m) (n+m+1) (g.f (n+m) (P.mul n m x y)) = _
    rw [← ConcreteCategory.comp_apply, g.comm, ConcreteCategory.comp_apply,
      P.leibniz, map_add, map_smul]
    let a := P.mul (n+1) m ((pathCochains B).d n (n+1) x) y
    let b := P.mul n (m+1) x ((pathCochains B).d m (m+1) y)
    have ha : (n+1)+m = n+m+1 := by omega
    have hb : n+(m+1) = n+m+1 := by omega
    change g.f (n+m+1) (degreeCast ha a) +
        MultiplicativePages.sign n • g.f (n+m+1) (degreeCast hb b) =
      degreeCast ha (g.f ((n+1)+m) a) +
        MultiplicativePages.sign n • degreeCast hb (g.f (n+(m+1)) b)
    rw [degreeCast_map g ha, degreeCast_map g hb]

private theorem map_heq {R : Type u} [CommRing R]
    {K L : CochainComplex (ModuleCat.{v} R) ℤ} (g : K ⟶ L)
    {i j : ℤ} (h : i = j) {x : K.X i} {y : K.X j} (e : HEq x y) :
    HEq (g.f i x) (g.f j y) := by
  subst j
  cases e
  rfl

private theorem diagonalExteriorCup {X : TopCat.{u}} (a b : ℕ)
    (x : JointGeometry.Homology.Specs.HC F₂ X a)
    (y : JointGeometry.Homology.Specs.HC F₂ X b) :
    hPullback F₂ (TopCat.ofHom (diagonal X)) (a+b) (cohomologyCross F₂ X X a b x y) =
      cup F₂ X a b x y := by
  let Δ : X ⟶ P202Specs.AlexanderWhitney.productSpace X X := TopCat.ofHom (diagonal X)
  have hcomp (f : P202Specs.AlexanderWhitney.productSpace X X ⟶ X)
      (hf : Δ ≫ f = 𝟙 X) (n : ℕ) (z : JointGeometry.Homology.Specs.HC F₂ X n) :
      hPullback F₂ Δ n (hPullback F₂ f n z) = z := by
    change ((cohomologyFunctor F₂ n).map Δ.op) (((cohomologyFunctor F₂ n).map f.op) z) = z
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hf, op_id]
    rw [(cohomologyFunctor F₂ (n : ℤ)).map_id]
    rfl
  exact (P202.CupProduct.represented_product_natural F₂ (P202.CupProduct.hCup F₂)
    (P202.CupProduct.hCup_represents F₂) Δ a b _ _).trans
    (congrArg₂ (fun x y => cup F₂ X a b x y)
      (hcomp (firstProjection X X) rfl a x) (hcomp (secondProjection X X) rfl b y))

/-- Homotopy to the diagonal identifies the pullback product on total
cohomology with the ordinary cup product. -/
theorem pullExteriorPairing_inducesCup {B : BasedCW.{u}} (P : ExteriorPairing B)
    (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    (H : TopCat.Homotopy f (TopCat.ofHom (diagonal (pathSpace B))))
    (hP : InducesExteriorCup P) : InducesCup (pullExteriorPairing P f hf) := by
  intro a b x y
  obtain ⟨z, hz, hc⟩ := hP a b x y
  let g := (cochains F₂).map f.op
  refine ⟨HomologicalComplex.cyclesMap g ((a+b : ℕ) : ℤ) z, ?_, ?_⟩
  · rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]
    exact map_heq g (by norm_cast) hz
  · rw [← P202.CupProduct.hPullback_homologyπ F₂ f (a+b) z, hc]
    have he := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1 H
      (((a+b : ℕ) : ℤ))
    change (cohomologyFunctor F₂ _).map f.op =
      (cohomologyFunctor F₂ _).map (TopCat.ofHom (diagonal (pathSpace B))).op at he
    change ((cohomologyFunctor F₂ _).map f.op) _ = _
    rw [he]
    exact diagonalExteriorCup a b _ _

section Successive

open MultiplicativePages (almostReindex nextCyclesMap nextCyclesMap_i
  nextCyclesMap_homologyπ reindex_nextRepresentative reindex_heq reindex_toPage)

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
  {F : Filtration K} {D : F03Specs.PageData F} {P : FilteredPairing F F F}
  (M : PagePairing P D D D)

private theorem nextRepresentative_product (r : ℤ) (hr : 0 ≤ r) (p k s l : ℤ)
    (x : (almost F (r+1) p k : ModuleCat R))
    (y : (almost F (r+1) s l : ModuleCat R))
    (z : (almost F (r+1) (p+s) (k+l) : ModuleCat R))
    (hz : (almost F (r+1) (p+s) (k+l)).arrow z =
      P.mul k l ((almost F (r+1) p k).arrow x) ((almost F (r+1) s l).arrow y)) :
    M.mul r hr p k s l (PageCohomology.nextRepresentative F D r p k x)
      (PageCohomology.nextRepresentative F D r s l y) =
      PageCohomology.nextRepresentative F D r (p+s) (k+l) z := by
  let ι (p k : ℤ) := Subobject.ofLE _ _ (PageCohomology.almost_succ_le F r p k)
  have hι (p k : ℤ) (w : (almost F (r+1) p k : ModuleCat R)) :
      (almost F r p k).arrow (ι p k w) = (almost F (r+1) p k).arrow w :=
    ConcreteCategory.congr_hom (Subobject.ofLE_arrow (PageCohomology.almost_succ_le F r p k)) w
  obtain ⟨w, hw, hm⟩ := M.representative r hr p k s l (ι p k x) (ι s l y)
  have hwz : w = ι (p+s) (k+l) z := by
    apply (ModuleCat.mono_iff_injective (almost F r (p+s) (k+l)).arrow).1 inferInstance
    rw [hw, hι, hι, hι, hz]
  subst w
  exact hm

private theorem nextIso_inv_class (C : PageCohomology.Data F D) (r : ℤ) (hr : 0 ≤ r)
    (p k : ℤ) (x : (almost F (r+1) (p+r) (k+1) : ModuleCat R)) :
    (C.nextIso r hr p k).inv
      ((PageCohomology.shortComplex F D r hr p k).homologyπ (nextCyclesMap F D C r hr p k x)) =
      classOf D (r+1) (p+r) (k+1) x := by
  rw [nextCyclesMap_homologyπ, ← ConcreteCategory.comp_apply, Iso.hom_inv_id]
  rfl

/-- The cochain pairing gives the same product when one takes cohomology of
a quotient page or uses the quotient product one page later. -/
theorem pagePairing_successive_formula (C : PageCohomology.Data F D)
    (r : ℤ) (hr : 0 ≤ r) (p k s l : ℤ)
    (x : (PageCohomology.shortComplex F D r hr p k).cycles)
    (y : (PageCohomology.shortComplex F D r hr s l).cycles) :
    let S := PageCohomology.shortComplex F D r hr (p+s+r) (k+l+1)
    let T := PageCohomology.shortComplex F D r hr p k
    let U := PageCohomology.shortComplex F D r hr s l
    ∃ z : S.cycles,
      HEq (S.iCycles z) (M.mul r hr (p+r) (k+1) (s+r) (l+1) (T.iCycles x) (U.iCycles y)) ∧
      (C.nextIso r hr (p+s+r) (k+l+1)).inv (S.homologyπ z) =
        reindex (object D (r+1)) (by omega) (by omega)
          (M.mul (r+1) (by omega) (p+r) (k+1) (s+r) (l+1)
            ((C.nextIso r hr p k).inv (T.homologyπ x))
            ((C.nextIso r hr s l).inv (U.homologyπ y))) := by
  obtain ⟨a, rfl⟩ := (ModuleCat.epi_iff_surjective (nextCyclesMap F D C r hr p k)).1
    inferInstance x
  obtain ⟨b, rfl⟩ := (ModuleCat.epi_iff_surjective (nextCyclesMap F D C r hr s l)).1
    inferInstance y
  obtain ⟨z, hz, hm⟩ := M.representative (r+1) (by omega) (p+r) (k+1) (s+r) (l+1) a b
  have hp : (p+r)+(s+r) = (p+s+r)+r := by omega
  have hk : (k+1)+(l+1) = (k+l+1)+1 := by omega
  refine ⟨nextCyclesMap F D C r hr (p+s+r) (k+l+1) (almostReindex F (r+1) hp hk z),
    ?_, ?_⟩
  · simp only [nextCyclesMap_i]
    rw [nextRepresentative_product M r hr _ _ _ _ a b z hz]
    exact (heq_of_eq (reindex_nextRepresentative F D r hp hk z).symm).trans
      (reindex_heq (object D r) hp hk _)
  · simp only [nextIso_inv_class, hm]
    exact (reindex_toPage F D (r+1) hp hk z).symm

end Successive

theorem pagePairing_successive {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    {P : FilteredPairing F F F} (M : PagePairing P D D D) :
    SuccessiveProducts D C P M :=
  ⟨fun r hr => pagePairing_successive_formula M C r (by omega)⟩


section FirstPage

open JointGeometry.Homology.Specs (relativeCochains)
open JointGeometry.PathLayers.Specs (layer)
open JointGeometry.PathSerre.Specs (LayerComparison cochainRestriction)
open ExternalProductSpecs (RepresentsOn)
open P202Specs.CohomologyPairs (cochainSequence)

/-- An almost 1-cycle gives the relative cocycle prescribed by the first-page
isomorphism, and its underlying cochain is the restriction of the ambient one. -/
theorem firstPage_representsOn {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space}
    {F : Filtration (Cochains X)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison f F) (p : ℕ) (k : ℤ)
    (x : (almost F 1 p k : ModuleCat F₂)) :
    RepresentsOn (layer f p) (stageToTotal f (p+1)) k ((almost F 1 p k).arrow x)
      (((C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso p)).hom
        (classOf D 1 p k x)) := by
  let j : (almost F 1 p k : ModuleCat F₂) ⟶ (F.step p).X k :=
    Subobject.ofLE _ _ inf_le_left
  let a := (F.graded p).liftCycles (gradedRepresentative F p k (almost F 1 p k) inf_le_left)
    (k+1) (by simp) (PageCohomology.firstRepresentative_cycle F p k)
  let e := (L.iso p).hom
  let i : (relativeCochains F₂).obj (op (layer f p)) ⟶ Cochains (stage f (p+1)) :=
    (cochainSequence F₂ F₂ (layer f p)).f
  let ρ : Cochains X ⟶ Cochains (stage f (p+1)) :=
    (cochains F₂).map (stageToTotal f (p+1)).op
  let z := HomologicalComplex.cyclesMap e k (a x)
  refine ⟨z, ?_, ?_⟩
  · have h : (HomologicalComplex.cyclesMap e k ≫
        ((relativeCochains F₂).obj (op (layer f p))).iCycles k) ≫ i.f k =
          (F.graded p).iCycles k ≫ e.f k ≫ i.f k := by
      rw [HomologicalComplex.cyclesMap_i, Category.assoc]
    have ha : a ≫ (F.graded p).iCycles k = j ≫ (F.projection p).f k :=
      HomologicalComplex.liftCycles_i _ _ _ _ _
    have hL : (F.projection p).f k ≫ e.f k ≫ i.f k =
        (F.inclusion p).f k ≫ ρ.f k :=
      HomologicalComplex.congr_hom (L.restriction p) k
    have hj : j ≫ (F.inclusion p).f k = (almost F 1 p k).arrow :=
      Subobject.ofLE_arrow inf_le_left
    have hform : a ≫ (HomologicalComplex.cyclesMap e k ≫
        ((relativeCochains F₂).obj (op (layer f p))).iCycles k) ≫ i.f k =
        (almost F 1 p k).arrow ≫ ρ.f k := by
      rw [h, ← Category.assoc a, ha, Category.assoc, hL, ← Category.assoc, hj]
    change i.f k (((relativeCochains F₂).obj (op (layer f p))).iCycles k z) = ρ.f k ((almost F 1 p k).arrow x)
    exact ConcreteCategory.congr_hom hform x
  · have he := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality e k) (a x)
    have hc := ConcreteCategory.congr_hom (C.firstIso_formula p k) x
    change (C.firstIso p k).hom (classOf D 1 p k x) = (F.graded p).homologyπ k (a x) at hc
    change _ = (HomologicalComplex.homologyMap e k)
      ((C.firstIso p k).hom (classOf D 1 p k x))
    rw [hc]
    exact he.symm

end FirstPage


section RelativePullback

open JointGeometry.Homology.Specs (Pair HCR relativeCochains relativeCohomologyFunctor)
open JointGeometry.PathLayers.Specs (layer)
open ExternalProductSpecs (RepresentsOn productLayer)
open P202Specs.CohomologyPairs (cochainSequence cochainSequenceMap)
open P202Specs.RelativeFundamentalClass.CollarLocalization (subspacePairMap)

/-- Pullback on relative cohomology preserves the restriction description
of a representative when the map of pairs is over the ambient map. -/
private theorem representsOn_pullback {X Y : TopCat.{u}} {Q S : Pair.{u}}
    {i : Q.space ⟶ X} {j : S.space ⟶ Y} {f : X ⟶ Y} (g : Q ⟶ S)
    (h : g.map ≫ j = i ≫ f) {k : ℤ} {x : (Cochains Y).X k} {c : HCR F₂ S k}
    (hx : RepresentsOn S j k x c) :
    RepresentsOn Q i k (((cochains F₂).map f.op).f k x)
      (((relativeCohomologyFunctor F₂ k).map g.op) c) := by
  obtain ⟨z, hz, hc⟩ := hx
  let RQ := (relativeCochains F₂).obj (op Q)
  let RS := (relativeCochains F₂).obj (op S)
  let G : RS ⟶ RQ := (relativeCochains F₂).map g.op
  let iq : RQ ⟶ Cochains Q.space := (cochainSequence F₂ F₂ Q).f
  let js : RS ⟶ Cochains S.space := (cochainSequence F₂ F₂ S).f
  refine ⟨HomologicalComplex.cyclesMap G k z, ?_, ?_⟩
  · have hconj : G ≫ iq = js ≫ (cochains F₂).map g.map.op :=
      (cochainSequenceMap F₂ F₂ g).comm₁₂
    have habs : (cochains F₂).map j.op ≫ (cochains F₂).map g.map.op =
        (cochains F₂).map f.op ≫ (cochains F₂).map i.op := by
      rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, ← op_comp, h]
    have hv : (HomologicalComplex.cyclesMap G k ≫ RQ.iCycles k) ≫ iq.f k =
        RS.iCycles k ≫ js.f k ≫ ((cochains F₂).map g.map.op).f k := by
      rw [HomologicalComplex.cyclesMap_i, Category.assoc]
      exact congrArg (fun t => RS.iCycles k ≫ t) (HomologicalComplex.congr_hom hconj k)
    change iq.f k (RQ.iCycles k (HomologicalComplex.cyclesMap G k z)) = _
    have he := ConcreteCategory.congr_hom hv z
    simp only [ConcreteCategory.comp_apply] at he
    rw [he, show js.f k (RS.iCycles k z) = _ from hz]
    exact ConcreteCategory.congr_hom (HomologicalComplex.congr_hom habs k) x
  · exact (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality G k) z).symm.trans
      (congrArg (fun x => ((relativeCohomologyFunctor F₂ k).map g.op) x) hc)

/-- A cochain's restriction determines its relative cohomology class whenever
the restriction is a relative cocycle. -/
theorem representsOn_unique {X : TopCat.{u}} {Q : Pair.{u}}
    {i : Q.space ⟶ X} {k : ℤ} {x : (Cochains X).X k} {a b : HCR F₂ Q k}
    (ha : RepresentsOn Q i k x a) (hb : RepresentsOn Q i k x b) : a = b := by
  obtain ⟨z, hz, hc⟩ := ha
  obtain ⟨w, hw, hd⟩ := hb
  let C := (relativeCochains F₂).obj (op Q)
  let iq : C ⟶ Cochains Q.space := (cochainSequence F₂ F₂ Q).f
  let : Mono (iq.f k) := (P202.CohomologyPairs.short_exact F₂ F₂ Q k).mono_f
  have e : z = w := (ModuleCat.mono_iff_injective (C.iCycles k)).1 inferInstance
    ((ModuleCat.mono_iff_injective (iq.f k)).1 inferInstance (hz.trans hw.symm))
  rw [← hc, ← hd, e]

/-- The stage-preserving map restricts to the required map of layer pairs. -/
def exteriorLayerMap {B : BasedCW.{u}} (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    (p : ℕ) : layer (endpoint B) p ⟶ productLayer B p :=
  subspacePairMap f.hom (hf p) (hf (p+1))

theorem exteriorLayerMap_representsOn {B : BasedCW.{u}} (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    {p : ℕ} {k : ℤ} {x : (Cochains (total B)).X k} {γ : HCR F₂ (productLayer B p) k}
    (hγ : RepresentsOn (productLayer B p) (productStageInclusion B (p+1)) k x γ) :
    RepresentsOn (layer (endpoint B) p) (stageToTotal (endpoint B) (p+1)) k
      (((cochains F₂).map f.op).f k x)
      (((relativeCohomologyFunctor F₂ k).map (exteriorLayerMap f hf p).op) γ) :=
  representsOn_pullback (X := pathSpace B) (Y := total B)
    (Q := layer (endpoint B) p) (S := productLayer B p)
    (i := stageToTotal (endpoint B) (p+1)) (j := productStageInclusion B (p+1))
    (f := f) (k := k) (x := x) (exteriorLayerMap f hf p) rfl hγ

end RelativePullback


section PageAlgebra

open MultiplicativePages (almostReindex nextCyclesMap nextCyclesMap_i
  nextCyclesMap_homologyπ reindex_nextRepresentative reindex_heq reindex_toPage)

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
  {F : Filtration K} {D : F03Specs.PageData F} {P : FilteredPairing F F F}
  (M : PagePairing P D D D)

private theorem classOf_surjective (r p k : ℤ) : Function.Surjective (classOf D r p k) :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

private theorem nextPage_eq_of_nextRepresentative_eq (C : PageCohomology.Data F D) (r : ℤ) (hr : 0 ≤ r) (p k : ℤ)
    (x y : (almost F (r+1) p k : ModuleCat R))
    (h : PageCohomology.nextRepresentative F D r p k x =
      PageCohomology.nextRepresentative F D r p k y) :
    classOf D (r+1) p k x = classOf D (r+1) p k y := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s+r := ⟨p-r, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, k = l+1 := ⟨k-1, by omega⟩
  have he : nextCyclesMap F D C r hr s l x = nextCyclesMap F D C r hr s l y := by
    apply (ModuleCat.mono_iff_injective
      (PageCohomology.shortComplex F D r hr s l).iCycles).1 inferInstance
    rw [nextCyclesMap_i, nextCyclesMap_i]
    exact h
  rw [← nextIso_inv_class C r hr s l x, ← nextIso_inv_class C r hr s l y, he]

/-- Commutativity passes to the next page by comparing the almost-cycle
representatives of both products on the current page. -/
theorem pagePairing_comm_next (C : PageCohomology.Data F D) (r : ℤ) (hr : 0 ≤ r)
    (hcomm : ∀ p k s l (x : object D r p k) (y : object D r s l),
      HEq (M.mul r hr p k s l x y) (M.mul r hr s l p k y x))
    (p k s l : ℤ) (x : object D (r+1) p k) (y : object D (r+1) s l) :
    HEq (M.mul (r+1) (by omega) p k s l x y) (M.mul (r+1) (by omega) s l p k y x) := by
  obtain ⟨a, rfl⟩ := classOf_surjective (D := D) (r+1) p k x
  obtain ⟨b, rfl⟩ := classOf_surjective (D := D) (r+1) s l y
  obtain ⟨x, hx, ex⟩ := M.representative (r+1) (by omega) p k s l a b
  obtain ⟨y, hy, ey⟩ := M.representative (r+1) (by omega) s l p k b a
  rw [ex, ey]
  have hp : p+s = s+p := add_comm _ _
  have hk : k+l = l+k := add_comm _ _
  refine (reindex_heq (object D (r+1)) hp hk _).symm.trans (heq_of_eq ?_)
  rw [reindex_toPage]
  apply nextPage_eq_of_nextRepresentative_eq C r hr
  rw [← reindex_nextRepresentative,
    ← nextRepresentative_product M r hr p k s l a b x hx,
    ← nextRepresentative_product M r hr s l p k b a y hy]
  exact eq_of_heq ((reindex_heq (object D r) hp hk _).trans (hcomm p k s l _ _))

/-- Associativity passes to the next page by comparing the two bracketings
of the representative product on the current page. -/
theorem pagePairing_assoc_next (C : PageCohomology.Data F D) (r : ℤ) (hr : 0 ≤ r)
    (hassoc : ∀ p k s l t j (x : object D r p k) (y : object D r s l) (z : object D r t j),
      HEq (M.mul r hr (p+s) (k+l) t j (M.mul r hr p k s l x y) z)
        (M.mul r hr p k (s+t) (l+j) x (M.mul r hr s l t j y z)))
    (p k s l t j : ℤ) (x : object D (r+1) p k) (y : object D (r+1) s l)
    (z : object D (r+1) t j) :
    HEq (M.mul (r+1) (by omega) (p+s) (k+l) t j (M.mul (r+1) (by omega) p k s l x y) z)
      (M.mul (r+1) (by omega) p k (s+t) (l+j) x (M.mul (r+1) (by omega) s l t j y z)) := by
  obtain ⟨a, rfl⟩ := classOf_surjective (D := D) (r+1) p k x
  obtain ⟨b, rfl⟩ := classOf_surjective (D := D) (r+1) s l y
  obtain ⟨c, rfl⟩ := classOf_surjective (D := D) (r+1) t j z
  obtain ⟨ab, hab, eab⟩ := M.representative (r+1) (by omega) p k s l a b
  obtain ⟨bc, hbc, ebc⟩ := M.representative (r+1) (by omega) s l t j b c
  obtain ⟨x, hx, ex⟩ := M.representative (r+1) (by omega) (p+s) (k+l) t j ab c
  obtain ⟨y, hy, ey⟩ := M.representative (r+1) (by omega) p k (s+t) (l+j) a bc
  rw [eab, ebc, ex, ey]
  have hp : (p+s)+t = p+(s+t) := add_assoc _ _ _
  have hk : (k+l)+j = k+(l+j) := add_assoc _ _ _
  refine (reindex_heq (object D (r+1)) hp hk _).symm.trans (heq_of_eq ?_)
  rw [reindex_toPage]
  apply nextPage_eq_of_nextRepresentative_eq C r hr
  rw [← reindex_nextRepresentative,
    ← nextRepresentative_product M r hr (p+s) (k+l) t j ab c x hx,
    ← nextRepresentative_product M r hr p k (s+t) (l+j) a bc y hy,
    ← nextRepresentative_product M r hr p k s l a b ab hab,
    ← nextRepresentative_product M r hr s l t j b c bc hbc]
  exact eq_of_heq ((reindex_heq (object D r) hp hk _).trans (hassoc p k s l t j _ _ _))

end PageAlgebra


section FirstPageProduct

open JointGeometry.Homology.Specs (HCR relativeCohomologyFunctor)
open JointGeometry.PathLayers.Specs (layer)
open ExternalProductSpecs (RepresentsOn productLayer)
open SkeletalSpecs (skeletalLayerComparison)
open MultiplicativePages (almostReindex almostReindex_arrow reindex_toPage)

/-- The product on the first quotient page in its canonical relative layer. -/
def firstPageProductInLayer {B : BasedCW.{u}} (P : ExteriorPairing B)
    (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D)
    (p s : ℕ) (k l m : ℤ) (hm : k+l = m)
    (x : (almost (skeletalFiltration (endpoint B)) 1 p k : ModuleCat F₂))
    (y : (almost (skeletalFiltration (endpoint B)) 1 s l : ModuleCat F₂)) :
    HCR F₂ (layer (endpoint B) (p+s)) m :=
    let Q := pullExteriorPairing P f hf
    let M := JointGeometry.FilteredPages.pagePairing Q D D D
    (((C.firstIso ((p+s : ℕ) : ℤ) m) ≪≫
        (HomologicalComplex.homologyFunctor _ _ m).mapIso
          ((skeletalLayerComparison (endpoint B)).iso (p+s))).hom)
      (reindex (object D 1) (by norm_cast : (p : ℤ)+s = ((p+s : ℕ) : ℤ)) hm
        (M.mul 1 (by omega) p k s l (classOf D 1 p k x) (classOf D 1 s l y)))

/-- Under the first-page layer identification, the quotient product is
pullback of the relative exterior product along the induced map of pairs. -/
theorem firstPage_product_layer {B : BasedCW.{u}} (P : ExteriorPairing B)
    (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D)
    (p s : ℕ) (k l m : ℤ) (hm : k+l = m)
    (x : (almost (skeletalFiltration (endpoint B)) 1 p k : ModuleCat F₂))
    (y : (almost (skeletalFiltration (endpoint B)) 1 s l : ModuleCat F₂))
    (γ : HCR F₂ (productLayer B (p+s)) m)
    (hγ : RepresentsOn (productLayer B (p+s)) (productStageInclusion B (p+s+1)) m
      (hm ▸ P.mul k l ((almost (skeletalFiltration (endpoint B)) 1 p k).arrow x)
        ((almost (skeletalFiltration (endpoint B)) 1 s l).arrow y)) γ) :
    firstPageProductInLayer P f hf C p s k l m hm x y =
      ((relativeCohomologyFunctor F₂ m).map (exteriorLayerMap f hf (p+s)).op) γ := by
  subst m
  unfold firstPageProductInLayer
  let Q := pullExteriorPairing P f hf
  let M := JointGeometry.FilteredPages.pagePairing Q D D D
  let layerIso := (C.firstIso ((p+s : ℕ) : ℤ) (k+l)) ≪≫
    (HomologicalComplex.homologyFunctor _ _ (k+l)).mapIso
      ((skeletalLayerComparison (endpoint B)).iso (p+s))
  change layerIso.hom (reindex (object D 1) (by norm_cast : (p : ℤ)+s = ((p+s : ℕ) : ℤ)) rfl
    (M.mul 1 (by omega) p k s l (classOf D 1 p k x) (classOf D 1 s l y))) = _
  obtain ⟨z, hz, hm⟩ := M.representative 1 (by omega) p k s l x y
  rw [hm, reindex_toPage]
  let F := skeletalFiltration (endpoint B)
  let z' := almostReindex F 1 (by norm_cast : (p : ℤ)+s = ((p+s : ℕ) : ℤ)) rfl z
  have h := firstPage_representsOn C (skeletalLayerComparison (endpoint B)) (p+s) (k+l) z'
  have hz' : (almost F 1 ((p+s : ℕ) : ℤ) (k+l)).arrow z' =
      ((cochains F₂).map f.op).f (k+l)
        (P.mul k l ((almost F 1 p k).arrow x) ((almost F 1 s l).arrow y)) := by
    dsimp only [z']
    rw [almostReindex_arrow]
    exact hz
  rw [hz'] at h
  exact representsOn_unique h (exteriorLayerMap_representsOn f hf hγ)

end FirstPageProduct


/-- Algebra identities on the second page imply the corresponding identities
on every later page through the canonical quotient comparison. -/
theorem pageAlgebra_of_second {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    {P : FilteredPairing F F F} (M : PagePairing P D D D)
    (hassoc : ∀ p k s l t j (x : object D 2 p k) (y : object D 2 s l) (z : object D 2 t j),
      HEq (M.mul 2 (by omega) (p+s) (k+l) t j (M.mul 2 (by omega) p k s l x y) z)
        (M.mul 2 (by omega) p k (s+t) (l+j) x (M.mul 2 (by omega) s l t j y z)))
    (hcomm : ∀ p k s l (x : object D 2 p k) (y : object D 2 s l),
      HEq (M.mul 2 (by omega) p k s l x y) (M.mul 2 (by omega) s l p k y x)) :
    JointGeometry.PathSerre.Specs.PageAlgebra D P M := by
  let A (r : ℤ) (hr : 0 ≤ r) :=
    (∀ p k s l t j (x : object D r p k) (y : object D r s l) (z : object D r t j),
      HEq (M.mul r hr (p+s) (k+l) t j (M.mul r hr p k s l x y) z)
        (M.mul r hr p k (s+t) (l+j) x (M.mul r hr s l t j y z))) ∧
    (∀ p k s l (x : object D r p k) (y : object D r s l),
      HEq (M.mul r hr p k s l x y) (M.mul r hr s l p k y x))
  have h (a : ℕ) : A (2 + (a : ℤ)) (by omega) := by
    induction a with
    | zero => exact ⟨hassoc, hcomm⟩
    | succ a ih =>
      have hs : (2 : ℤ) + (a+1 : ℕ) = (2 + (a : ℤ))+1 := by omega
      suffices hh : ∀ r (hr : 0 ≤ r), r = (2 + (a : ℤ))+1 → A r hr by
        exact hh _ _ hs
      intro r hr e
      subst r
      exact ⟨pagePairing_assoc_next M C _ _ ih.1, pagePairing_comm_next M C _ _ ih.2⟩
  intro r hr
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, r = 2 + (a : ℤ) := ⟨(r-2).toNat, by omega⟩
  exact h a



/-- A specified representative of the current product cycle represents the
next-page product under the canonical cohomology identification. -/
theorem pagePairing_next_eq_of_cycle
    {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
    {F : Filtration K} {D : F03Specs.PageData F} {P : FilteredPairing F F F}
    (M : PagePairing P D D D) (C : PageCohomology.Data F D)
    (r : ℤ) (hr : 0 ≤ r) (p k s l : ℤ)
    (x : (PageCohomology.shortComplex F D r hr p k).cycles)
    (y : (PageCohomology.shortComplex F D r hr s l).cycles)
    (z : (PageCohomology.shortComplex F D r hr (p+s+r) (k+l+1)).cycles)
    (hz : HEq ((PageCohomology.shortComplex F D r hr (p+s+r) (k+l+1)).iCycles z)
      (M.mul r hr (p+r) (k+1) (s+r) (l+1)
        ((PageCohomology.shortComplex F D r hr p k).iCycles x)
        ((PageCohomology.shortComplex F D r hr s l).iCycles y))) :
    (C.nextIso r hr (p+s+r) (k+l+1)).inv
        ((PageCohomology.shortComplex F D r hr (p+s+r) (k+l+1)).homologyπ z) =
      reindex (object D (r+1)) (by omega) (by omega)
        (M.mul (r+1) (by omega) (p+r) (k+1) (s+r) (l+1)
          ((C.nextIso r hr p k).inv ((PageCohomology.shortComplex F D r hr p k).homologyπ x))
          ((C.nextIso r hr s l).inv ((PageCohomology.shortComplex F D r hr s l).homologyπ y))) := by
  obtain ⟨w, hw, he⟩ := pagePairing_successive_formula M C r hr p k s l x y
  have hzw : z = w := (ModuleCat.mono_iff_injective
    (PageCohomology.shortComplex F D r hr (p+s+r) (k+l+1)).iCycles).mp inferInstance
      (eq_of_heq (hz.trans hw.symm))
  simpa only [hzw] using he


/-- Evaluation of the fiber cup is evaluation of the exterior cup on the
pushforward along the fiber diagonal. This applies to every homology probe. -/
theorem diagonal_cup_evaluation (X : TopCat.{u}) (p q : ℕ)
    (x : HC F₂ X p) (y : HC F₂ X q) (z : H F₂ X ((p+q : ℕ) : ℤ)) :
    kronecker F₂ X ((p+q : ℕ) : ℤ) (cup F₂ X p q x y) z =
      kronecker F₂ (P202Specs.AlexanderWhitney.productSpace X X) ((p+q : ℕ) : ℤ)
        (cohomologyCross F₂ X X p q x y)
        ((homologyFunctor F₂ ((p+q : ℕ) : ℤ)).map (TopCat.ofHom (diagonal X)) z) := by
  have h := JointGeometry.CohomologyRing.evaluationNaturality.1
    (TopCat.ofHom (diagonal X)) ((p+q : ℕ) : ℤ) (cohomologyCross F₂ X X p q x y) z
  exact (congrArg (fun a => kronecker F₂ X ((p+q : ℕ) : ℤ) a z)
    (diagonalExteriorCup p q x y)).symm.trans h

section FirstPageEvaluation

open JointGeometry.Homology.Specs (HR HCR relativeCohomologyFunctor relativeKronecker)
open JointGeometry.PathLayers.Specs (layer)
open ExternalProductSpecs (InducesLayerProduct productLayer rectangleCross)
open SkeletalSpecs (skeletalLayerComparison)
open MultiplicativePages (mem_almost_iff)
open scoped TensorProduct

/-- The pullback product of the first page is determined by the external
layer class on the product stage. Its evaluations on matching rectangles
are the prescribed products of evaluations. The other bidegrees give zero. -/
theorem firstPage_product_rectangle_evaluations {B : BasedCW.{u}} (P : ExteriorPairing B)
    (hP : InducesLayerProduct P)
    (f : pathSpace B ⟶ total B)
    (hf : ∀ p, Set.MapsTo f (stageSet (endpoint B) p) (endpointProductStage B p))
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D)
    (p s a b : ℕ)
    (x : (almost (skeletalFiltration (endpoint B)) 1 p a : ModuleCat F₂))
    (y : (almost (skeletalFiltration (endpoint B)) 1 s b : ModuleCat F₂)) :
    let layerIso (p : ℕ) (k : ℤ) := (C.firstIso p k) ≪≫
      (HomologicalComplex.homologyFunctor _ _ k).mapIso
        ((skeletalLayerComparison (endpoint B)).iso p)
    ∃ γ : HCR F₂ (productLayer B (p+s)) ((a+b : ℕ) : ℤ),
      firstPageProductInLayer P f hf C p s a b ((a+b : ℕ) : ℤ) (by norm_cast) x y =
        ((relativeCohomologyFunctor F₂ ((a+b : ℕ) : ℤ)).map (exteriorLayerMap f hf (p+s)).op) γ ∧
      (∀ (v : HR F₂ (layer (endpoint B) p) a) (w : HR F₂ (layer (endpoint B) s) b),
        relativeKronecker F₂ _ _ γ (rectangleCross B p s a b v w) =
          relativeKronecker F₂ _ _ ((layerIso p a).hom (classOf D 1 p a x)) v *
          relativeKronecker F₂ _ _ ((layerIso s b).hom (classOf D 1 s b y)) w) ∧
      ∀ (i j c d : ℕ) (hij : i+j = p+s) (hcd : c+d = a+b), (i ≠ p ∨ c ≠ a) →
        ∀ (v : HR F₂ (layer (endpoint B) i) c) (w : HR F₂ (layer (endpoint B) j) d),
          relativeKronecker F₂ (productLayer B (i+j)) ((c+d : ℕ) : ℤ)
            (hij.symm ▸ hcd.symm ▸ γ) (rectangleCross B i j c d v w) = 0 := by
  let F := skeletalFiltration (endpoint B)
  let L := skeletalLayerComparison (endpoint B)
  have hx := (mem_almost_iff F 1 p a _).mp (show (almost F 1 p a).arrow x ∈
    carrier (almost F 1 p a) from ⟨x, rfl⟩)
  have hy := (mem_almost_iff F 1 s b _).mp (show (almost F 1 s b).arrow y ∈
    carrier (almost F 1 s b) from ⟨y, rfl⟩)
  obtain ⟨γ, hγ, hmatch, hother⟩ := hP p s a b _ _ hx.1 hy.1 _ _
    (firstPage_representsOn C L p a x) (firstPage_representsOn C L s b y)
  refine ⟨γ, ?_, hmatch, hother⟩
  have hn : (a : ℤ)+(b : ℤ) = ((a+b : ℕ) : ℤ) := by norm_cast
  exact firstPage_product_layer (B := B) P f hf (D := D) C p s
    (a : ℤ) (b : ℤ) ((a+b : ℕ) : ℤ) hn x y γ hγ

end FirstPageEvaluation

section SecondPageAlgebra

open AdvancedHomologicalAlgebra.MultiplicativePages (reindex_heq)
open JointGeometry.PathSerre.Specs (SecondPage FirstQuadrant PageAlgebra)
open JointGeometry.PathLayers.Specs (fiber)
open scoped TensorProduct

variable {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
  {D : F03Specs.PageData F} {P : FilteredPairing F F F} {M : PagePairing P D D D}
  (E : SecondPage D P M)

private theorem cup_assoc_heq (X : TopCat.{u}) (p s t : ℕ)
    (x : HC F₂ X p) (y : HC F₂ X s) (z : HC F₂ X t) :
    HEq (cup F₂ X (p+s) t (cup F₂ X p s x y) z)
      (cup F₂ X p (s+t) x (cup F₂ X s t y z)) :=
  (Sigma.mk.inj ((P202.CupProduct.represented_product_laws F₂ X (cup F₂ X)
    (P202.CupProduct.hOne F₂ X) (P202.CupProduct.hCup_represents F₂ X)
    ⟨P202.CupProduct.unitCycle F₂ X, P202.CupProduct.cocycleValue_unitCycle F₂ X, rfl⟩).2.2
      p s t x y z)).2

private theorem secondPage_tmul_heq {p q s t : ℕ}
    (hp : p = s) (hq : q = t) {a : HC F₂ B.space p} {b : HC F₂ (fiber B) q}
    {c : HC F₂ B.space s} {d : HC F₂ (fiber B) t} (hac : HEq a c) (hbd : HEq b d) :
    HEq (E.iso p q (a ⊗ₜ[F₂] b)) (E.iso s t (c ⊗ₜ[F₂] d)) := by
  subst s
  subst t
  cases hac
  cases hbd
  rfl

private theorem secondPage_mul_heq {p k s l p' k' s' l' : ℤ}
    (hp : p = p') (hk : k = k') (hs : s = s') (hl : l = l')
    {x : object D 2 p k} {y : object D 2 s l} {x' : object D 2 p' k'}
    {y' : object D 2 s' l'} (hx : HEq x x') (hy : HEq y y') :
    HEq (M.mul 2 (by omega) p k s l x y) (M.mul 2 (by omega) p' k' s' l' x' y') := by
  subst p'
  subst k'
  subst s'
  subst l'
  cases hx
  cases hy
  rfl

private theorem secondPage_pure_product (p q s t : ℕ)
    (a : HC F₂ B.space p) (b : HC F₂ (fiber B) q)
    (c : HC F₂ B.space s) (d : HC F₂ (fiber B) t) :
    HEq (M.mul 2 (by omega) p ((p+q : ℕ) : ℤ) s ((s+t : ℕ) : ℤ)
      (E.iso p q (a ⊗ₜ[F₂] b)) (E.iso s t (c ⊗ₜ[F₂] d)))
      (E.iso (p+s) (q+t) (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d)) :=
  (reindex_heq (object D 2) _ _ _).symm.trans (heq_of_eq (E.product p q s t a b c d))

include E in
private theorem secondPage_comm_in_quadrant (p q s t : ℕ)
    (x : object D 2 p ((p+q : ℕ) : ℤ)) (y : object D 2 s ((s+t : ℕ) : ℤ)) :
    HEq (M.mul 2 (by omega) p ((p+q : ℕ) : ℤ) s ((s+t : ℕ) : ℤ) x y)
      (M.mul 2 (by omega) s ((s+t : ℕ) : ℤ) p ((p+q : ℕ) : ℤ) y x) := by
  obtain ⟨x, rfl⟩ := (E.iso p q).surjective x
  obtain ⟨y, rfl⟩ := (E.iso s t).surjective y
  let A := object D 2
  have hp : (p : ℤ)+s = (s : ℤ)+p := add_comm _ _
  have hk : ((p+q : ℕ) : ℤ)+((s+t : ℕ) : ℤ) = ((s+t : ℕ) : ℤ)+((p+q : ℕ) : ℤ) :=
    add_comm _ _
  refine (reindex_heq A hp hk _).symm.trans (heq_of_eq ?_)
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul c d =>
      exact eq_of_heq ((reindex_heq A hp hk _).trans
        ((secondPage_pure_product E p q s t a b c d).trans
          ((secondPage_tmul_heq E (Nat.add_comm p s) (Nat.add_comm q t)
            (Sigma.mk.inj (JointGeometry.CohomologyRing.cupComm B.space p s a c)).2
            (Sigma.mk.inj (JointGeometry.CohomologyRing.cupComm (fiber B) q t b d)).2).trans
              (secondPage_pure_product E s t p q c d a b).symm)))

private theorem secondPage_pure_assoc (p q s t i j : ℕ)
    (a : HC F₂ B.space p) (b : HC F₂ (fiber B) q)
    (c : HC F₂ B.space s) (d : HC F₂ (fiber B) t)
    (e : HC F₂ B.space i) (f : HC F₂ (fiber B) j) :
    let x := E.iso p q (a ⊗ₜ[F₂] b)
    let y := E.iso s t (c ⊗ₜ[F₂] d)
    let z := E.iso i j (e ⊗ₜ[F₂] f)
    let n := ((p+q : ℕ) : ℤ)
    let m := ((s+t : ℕ) : ℤ)
    let l := ((i+j : ℕ) : ℤ)
    HEq (M.mul 2 (by omega) ((p : ℤ)+s) (n+m) i l (M.mul 2 (by omega) p n s m x y) z)
      (M.mul 2 (by omega) p n ((s : ℤ)+i) (m+l) x (M.mul 2 (by omega) s m i l y z)) := by
  have hl := secondPage_mul_heq (M := M)
    (by norm_cast : (p : ℤ)+s = ((p+s : ℕ) : ℤ))
    (by push_cast; omega : ((p+q : ℕ) : ℤ)+((s+t : ℕ) : ℤ) = (((p+s)+(q+t) : ℕ) : ℤ))
    (rfl : (i : ℤ) = (i : ℤ)) (rfl : ((i+j : ℕ) : ℤ) = ((i+j : ℕ) : ℤ))
    (secondPage_pure_product E p q s t a b c d) (HEq.rfl (a := E.iso i j (e ⊗ₜ[F₂] f)))
  have hr := secondPage_mul_heq (M := M)
    (rfl : (p : ℤ) = (p : ℤ)) (rfl : ((p+q : ℕ) : ℤ) = ((p+q : ℕ) : ℤ))
    (by norm_cast : (s : ℤ)+i = ((s+i : ℕ) : ℤ))
    (by push_cast; omega : ((s+t : ℕ) : ℤ)+((i+j : ℕ) : ℤ) = (((s+i)+(t+j) : ℕ) : ℤ))
    (HEq.rfl (a := E.iso p q (a ⊗ₜ[F₂] b))) (secondPage_pure_product E s t i j c d e f)
  exact hl.trans ((secondPage_pure_product E (p+s) (q+t) i j
    (cup F₂ B.space p s a c) (cup F₂ (fiber B) q t b d) e f).trans
    ((secondPage_tmul_heq E (Nat.add_assoc p s i) (Nat.add_assoc q t j)
      (cup_assoc_heq B.space p s i a c e) (cup_assoc_heq (fiber B) q t j b d f)).trans
      ((secondPage_pure_product E p q (s+i) (t+j) a b
        (cup F₂ B.space s i c e) (cup F₂ (fiber B) t j d f)).symm.trans hr.symm)))

include E in
private theorem secondPage_assoc_in_quadrant (p q s t i j : ℕ)
    (x : object D 2 p ((p+q : ℕ) : ℤ)) (y : object D 2 s ((s+t : ℕ) : ℤ))
    (z : object D 2 i ((i+j : ℕ) : ℤ)) :
    let n := ((p+q : ℕ) : ℤ)
    let m := ((s+t : ℕ) : ℤ)
    let l := ((i+j : ℕ) : ℤ)
    HEq (M.mul 2 (by omega) ((p : ℤ)+s) (n+m) i l (M.mul 2 (by omega) p n s m x y) z)
      (M.mul 2 (by omega) p n ((s : ℤ)+i) (m+l) x (M.mul 2 (by omega) s m i l y z)) := by
  obtain ⟨x, rfl⟩ := (E.iso p q).surjective x
  obtain ⟨y, rfl⟩ := (E.iso s t).surjective y
  obtain ⟨z, rfl⟩ := (E.iso i j).surjective z
  let A := object D 2
  let n := ((p+q : ℕ) : ℤ)
  let m := ((s+t : ℕ) : ℤ)
  let l := ((i+j : ℕ) : ℤ)
  have hp : ((p : ℤ)+s)+i = (p : ℤ)+(s+i) := add_assoc _ _ _
  have hk : (n+m)+l = n+(m+l) := add_assoc _ _ _
  refine (reindex_heq A hp hk _).symm.trans (heq_of_eq ?_)
  induction x using TensorProduct.inductionOn with
  | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | tmul a b =>
    induction y using TensorProduct.inductionOn with
    | add y y' hy hy' => simp only [map_add, LinearMap.add_apply, hy, hy']
    | tmul c d =>
      induction z using TensorProduct.inductionOn with
      | add z z' hz hz' => simp only [map_add, hz, hz']
      | tmul e f =>
        exact eq_of_heq ((reindex_heq A hp hk _).trans (secondPage_pure_assoc E p q s t i j a b c d e f))

private theorem quadrantIndex {p k : ℤ} (h : ¬ (p < 0 ∨ k < p)) :
    ∃ a b : ℕ, p = (a : ℤ) ∧ k = ((a+b : ℕ) : ℤ) :=
  ⟨p.toNat, (k-p).toNat, by omega, by omega⟩

private theorem pageTwoZeroHeq (p k s l : ℤ) (hp : p = s) (hk : k = l) :
    HEq (0 : object D 2 p k) (0 : object D 2 s l) := by
  subst s
  subst l
  rfl

include E in
/-- The tensor product identity forces the algebra laws on page two and
therefore on all later pages. -/
theorem secondPage_pageAlgebra (C : PageCohomology.Data F D)
    (hQ : FirstQuadrant D) : PageAlgebra D P M := by
  have zero_outside (p k : ℤ) (h : p < 0 ∨ k < p) (x : object D 2 p k) : x = 0 :=
    (ModuleCat.isZero_iff_subsingleton.mp (hQ 2 p k (by omega) h)).elim _ _
  apply pageAlgebra_of_second C M
  · intro p k s l t j x y z
    by_cases hp : p < 0 ∨ k < p
    · rw [zero_outside p k hp x]
      simpa only [map_zero, LinearMap.zero_apply] using
        (pageTwoZeroHeq (D := D) ((p+s)+t) ((k+l)+j) (p+(s+t)) (k+(l+j))
          (add_assoc p s t) (add_assoc k l j))
    by_cases hs : s < 0 ∨ l < s
    · rw [zero_outside s l hs y]
      simpa only [map_zero, LinearMap.zero_apply] using
        (pageTwoZeroHeq (D := D) ((p+s)+t) ((k+l)+j) (p+(s+t)) (k+(l+j))
          (add_assoc p s t) (add_assoc k l j))
    by_cases ht : t < 0 ∨ j < t
    · rw [zero_outside t j ht z]
      simpa only [map_zero, LinearMap.zero_apply] using
        (pageTwoZeroHeq (D := D) ((p+s)+t) ((k+l)+j) (p+(s+t)) (k+(l+j))
          (add_assoc p s t) (add_assoc k l j))
    obtain ⟨p, q, rfl, rfl⟩ := quadrantIndex hp
    obtain ⟨s, t, rfl, rfl⟩ := quadrantIndex hs
    obtain ⟨i, j, rfl, rfl⟩ := quadrantIndex ht
    exact secondPage_assoc_in_quadrant E p q s t i j x y z
  · intro p k s l x y
    by_cases hp : p < 0 ∨ k < p
    · rw [zero_outside p k hp x]
      simpa only [map_zero, LinearMap.zero_apply] using
        (pageTwoZeroHeq (D := D) (p+s) (k+l) (s+p) (l+k) (add_comm p s) (add_comm k l))
    by_cases hs : s < 0 ∨ l < s
    · rw [zero_outside s l hs y]
      simpa only [map_zero, LinearMap.zero_apply] using
        (pageTwoZeroHeq (D := D) (p+s) (k+l) (s+p) (l+k) (add_comm p s) (add_comm k l))
    obtain ⟨p, q, rfl, rfl⟩ := quadrantIndex hp
    obtain ⟨s, t, rfl, rfl⟩ := quadrantIndex hs
    exact secondPage_comm_in_quadrant E p q s t x y

end SecondPageAlgebra

section CanonicalLayerComparison

open JointGeometry.PathSerre.Specs (LayerComparison IsSkeletal)
open JointGeometry.Homology.Specs (relativeCochains)
open JointGeometry.PathLayers.Specs (layer)
open P202Specs.CohomologyPairs (cochainSequence)

/-- The kernel description determines the skeletal filtration as a
filtration on the original cochain complex. -/
theorem filtration_eq_of_isSkeletal {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space}
    {F G : Filtration (Cochains X)} (hF : IsSkeletal f F) (hG : IsSkeletal f G) : F = G := by
  have h : F.piece = G.piece := funext fun p => funext fun k => (hF p k).trans (hG p k).symm
  cases F
  cases G
  cases h
  rfl

/-- The restriction equation determines the canonical relative layer
comparison. -/
theorem layerComparison_eq {B : BasedCW.{u}} {X : TopCat.{u}} {f : X ⟶ B.space}
    {F : Filtration (Cochains X)} (L L' : LayerComparison f F) : L = L' := by
  have h : L.iso = L'.iso := by
    funext p
    apply Iso.ext
    apply HomologicalComplex.hom_ext
    intro k
    let i : (relativeCochains F₂).obj (op (layer f p)) ⟶ Cochains (layer f p).space :=
      (cochainSequence F₂ F₂ (layer f p)).f
    let : Mono (i.f k) := (P202.CohomologyPairs.short_exact F₂ F₂ (layer f p) k).mono_f
    let : Epi ((F.projection p).f k) := inferInstanceAs (Epi (cokernel.π _))
    apply (cancel_mono (i.f k)).1
    apply (cancel_epi ((F.projection p).f k)).1
    exact HomologicalComplex.congr_hom ((L.restriction p).trans (L'.restriction p).symm) k
  cases L
  cases L'
  cases h
  rfl

end CanonicalLayerComparison
section FiberEvaluation

open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open ProductProbeSpecs
open Top03Specs.HomologyCrossProduct (absoluteToRelative unionPair homologyCrossProduct)
open scoped TensorProduct DirectSum

private def loopPairEquiv (P : Pair.{u}) (hP : P.subspace = ∅) (n : ℕ) :
    H F₂ P.space n ≃ₗ[F₂] HR F₂ P n := by
  letI : IsEmpty P.sub := ⟨fun x => by simpa [hP] using x.property⟩
  letI := P202.Homology.emptySubspace_projection_isIso F₂ F₂ P
  exact (asIso (absoluteToRelative F₂ P n)).toLinearEquiv

private theorem loopPairEquiv_apply (P : Pair.{u}) (hP : P.subspace = ∅)
    (n : ℕ) (z : H F₂ P.space n) :
    loopPairEquiv P hP n z = absoluteToRelative F₂ P n z := rfl

private theorem loopPairEquiv_symm_apply (P : Pair.{u}) (hP : P.subspace = ∅)
    (n : ℕ) (z : H F₂ P.space n) :
    (loopPairEquiv P hP n).symm (absoluteToRelative F₂ P n z) = z :=
  (loopPairEquiv P hP n).symm_apply_apply z

private theorem loopPair_empty (B : BasedCW.{u}) :
    (unionPair (LoopPair B) (LoopPair B)).subspace = ∅ := by
  ext x
  change (x.1 ∈ (∅ : Set (fiber B)) ∨ x.2 ∈ (∅ : Set (fiber B))) ↔ x ∈ (∅ : Set _)
  exact ⟨fun h => h.elim (fun h => h) (fun h => h), False.elim⟩

private def fiberExteriorEval (B : BasedCW.{u}) (q t : ℕ)
    (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t) :
    HR F₂ (unionPair (LoopPair B) (LoopPair B)) (↑(q+t) : ℤ) →ₗ[F₂] F₂ :=
  (kronecker F₂ _ (↑(q+t) : ℤ) (cohomologyCross F₂ (fiber B) (fiber B) q t b d)).comp
    (loopPairEquiv _ (loopPair_empty B) (q+t)).symm.toLinearMap

private theorem fiberExteriorEval_absolute (B : BasedCW.{u}) (q t : ℕ)
    (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t)
    (z : H F₂ (unionPair (LoopPair B) (LoopPair B)).space (↑(q+t) : ℤ)) :
    fiberExteriorEval B q t b d (absoluteToRelative F₂ _ (q+t) z) =
      kronecker F₂ _ (↑(q+t) : ℤ) (cohomologyCross F₂ (fiber B) (fiber B) q t b d) z :=
  congrArg (kronecker F₂ _ (↑(q+t) : ℤ) (cohomologyCross F₂ (fiber B) (fiber B) q t b d))
    (loopPairEquiv_symm_apply _ (loopPair_empty B) (q+t) z)

private theorem fiberExteriorEval_diagonal (B : BasedCW.{u}) (q t : ℕ)
    (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t) (z : H F₂ (fiber B) (↑(q+t) : ℤ)) :
    fiberExteriorEval B q t b d (fiberDiagonalClass B (q+t) z) =
      fiberEval B (q+t) (cup F₂ (fiber B) q t b d) z :=
  (fiberExteriorEval_absolute B q t b d _).trans
    (diagonal_cup_evaluation (fiber B) q t b d z).symm

private theorem absoluteToRelative_transport (P : Pair.{u}) {m n : ℕ} (h : m = n)
    (z : H F₂ P.space m) :
    (h ▸ absoluteToRelative F₂ P m z : HR F₂ P n) = absoluteToRelative F₂ P n (h ▸ z) := by
  subst n
  rfl

set_option maxHeartbeats 700000 in
private theorem fiberExteriorEval_cross (B : BasedCW.{u}) (q t r v : ℕ)
    (h : r+v = q+t) (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t)
    (x : H F₂ (fiber B) r) (y : H F₂ (fiber B) v) :
    fiberExteriorEval B q t b d (h ▸
      homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r v
        (absoluteToRelative F₂ (LoopPair B) r x ⊗ₜ[F₂]
          absoluteToRelative F₂ (LoopPair B) v y)) =
      if hm : r = q ∧ v = t then
        fiberEval B q b (hm.1 ▸ x) * fiberEval B t d (hm.2 ▸ y)
      else 0 := by
  split
  · obtain ⟨rfl,rfl⟩ := ‹r = q ∧ v = t›
    have hc := LinearMap.congr_fun
      (Top03.Products.homologyCrossProduct_absolute F₂ (LoopPair B) (LoopPair B) r v)
      (x ⊗ₜ[F₂] y)
    change absoluteToRelative F₂ (unionPair (LoopPair B) (LoopPair B)) (r+v)
      (homologyCross F₂ (fiber B) (fiber B) r v (x ⊗ₜ[F₂] y)) =
      homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r v
        (absoluteToRelative F₂ (LoopPair B) r x ⊗ₜ[F₂] absoluteToRelative F₂ (LoopPair B) v y) at hc
    change fiberExteriorEval B r v b d
      (homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r v
        (absoluteToRelative F₂ (LoopPair B) r x ⊗ₜ[F₂] absoluteToRelative F₂ (LoopPair B) v y)) = _
    exact (congrArg (fiberExteriorEval B r v b d) hc.symm).trans
      ((fiberExteriorEval_absolute B r v b d _).trans
        (JointGeometry.CohomologyRing.crossEvaluation (fiber B) (fiber B) r v b d x y))
  · have hc := LinearMap.congr_fun
      (Top03.Products.homologyCrossProduct_absolute F₂ (LoopPair B) (LoopPair B) r v)
      (x ⊗ₜ[F₂] y)
    change absoluteToRelative F₂ (unionPair (LoopPair B) (LoopPair B)) (r+v)
      (homologyCross F₂ (fiber B) (fiber B) r v (x ⊗ₜ[F₂] y)) =
      homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r v
        (absoluteToRelative F₂ (LoopPair B) r x ⊗ₜ[F₂] absoluteToRelative F₂ (LoopPair B) v y) at hc
    refine (congrArg (fun z : HR F₂ (unionPair (LoopPair B) (LoopPair B)) (↑(r+v) : ℤ) =>
      fiberExteriorEval B q t b d (h ▸ z)) hc.symm).trans ?_
    refine (congrArg (fiberExteriorEval B q t b d)
      (absoluteToRelative_transport (unionPair (LoopPair B) (LoopPair B)) h
        (homologyCross F₂ (fiber B) (fiber B) r v (x ⊗ₜ[F₂] y)))).trans ?_
    refine (fiberExteriorEval_absolute B q t b d _).trans ?_
    let i : P202Specs.AlexanderWhitney.Diagonal (q+t) := ⟨(r,v),h⟩
    have hi : i ≠ ⟨(q,t),rfl⟩ := fun he =>
      ‹¬ (r = q ∧ v = t)› ⟨congrArg (fun j => j.val.1) he, congrArg (fun j => j.val.2) he⟩
    exact P202.DeRhamRing.externalCup_evaluation_offDiagonal F₂ q t
      (X := fiber B) (Y := fiber B) (P202.EilenbergZilber.externalProductData F₂)
      (JointGeometry.CohomologyRing.naturalRing.ring _) b d i hi x y

end FiberEvaluation

section NormalizedCycles

open JointGeometry.PathLayers.Specs
open JointGeometry.Homology.Specs
open JointGeometry.PathSerre.Specs
open SkeletalSpecs (baseFiltration skeletalLayerComparison)
open CellularBaseCupSpecs (ClosedBase totalClass layerClass cellValue)
open FiniteFiltrationConvergence
open scoped TensorProduct

private theorem closedTotalClass_eq (B : BasedCW.{u}) (p : ℕ) (x : ClosedBase B p) :
    totalClass B p x =
      (HomologicalComplex.homologyMap ((baseFiltration B).inclusion p) p)
        (((baseFiltration B).step p).homologyπ p (closedCycles (baseFiltration B) p p x)) := by
  have h : closedClass (baseFiltration B) p p ≫ (cohomologyPiece (baseFiltration B) p p).arrow =
      closedCycles (baseFiltration B) p p ≫ ((baseFiltration B).step p).homologyπ p ≫
        HomologicalComplex.homologyMap ((baseFiltration B).inclusion p) p := by
    unfold closedClass
    rw [Category.assoc, Category.assoc, imageSubobject_arrow_comp]
  exact CategoryTheory.congr_fun h x

private abbrev firstLayerIsoOf {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data F D) (p : ℕ) (k : ℤ) :=
  (C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso (L.iso p)

private abbrev firstLayerIso {B : BasedCW.{u}}
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data (skeletalFiltration (endpoint B)) D) (p : ℕ) (k : ℤ) :=
  (C.firstIso p k) ≪≫ (HomologicalComplex.homologyFunctor _ _ k).mapIso
    ((skeletalLayerComparison (endpoint B)).iso p)

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{v} R) ℤ}
  {F : Filtration K}

private abbrev cyclesAt (D : F03Specs.PageData F) (p k : ℤ) :=
  (PageCohomology.shortComplex F D 1 (by omega) (p-1) (k-1)).cycles

private def firstOfCycle {D : F03Specs.PageData F} (p k : ℤ)
    (z : cyclesAt D p k) : object D 1 p k :=
  reindex (object D 1) (by omega) (by omega)
    ((PageCohomology.shortComplex F D 1 (by omega) (p-1) (k-1)).iCycles z)

private def secondOfCycle {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (p k : ℤ)
    (z : cyclesAt D p k) : object D 2 p k :=
  reindex (object D 2) (by omega) (by omega)
    ((C.nextIso 1 (by omega) (p-1) (k-1)).inv
      ((PageCohomology.shortComplex F D 1 (by omega) (p-1) (k-1)).homologyπ z))

private def RepresentsSecondClass {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (p k : ℤ)
    (z : cyclesAt D p k) (x : object D 2 p k) : Prop :=
  (C.nextIso 1 (by omega) (p-1) (k-1)).inv
      ((PageCohomology.shortComplex F D 1 (by omega) (p-1) (k-1)).homologyπ z) =
      reindex (object D 2) (by omega) (by omega) x

private theorem secondOfCycle_eq_of_inverse {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (p k : ℤ) (z : cyclesAt D p k) (x : object D 2 p k)
    (h : RepresentsSecondClass C p k z x) :
    secondOfCycle C p k z = x := by
  unfold RepresentsSecondClass at h
  unfold secondOfCycle
  rw [h]
  have roundtrip {p k p' k' : ℤ} (hp : p = p') (hk : k = k') (x : object D 2 p k) :
      reindex (object D 2) hp.symm hk.symm (reindex (object D 2) hp hk x) = x := by
    subst p' k'
    rfl
  exact roundtrip (by omega : p = (p-1)+1) (by omega : k = (k-1)+1) x

private abbrev firstShort (D : F03Specs.PageData F) (p k : ℤ) :=
  PageCohomology.shortComplex F D 1 (by omega) p k

private theorem cycle_transport {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) {p k p' k' : ℤ} (hp : p = p') (hk : k = k')
    (z : (firstShort D p k).cycles) :
    let z' : (firstShort D p' k').cycles := hp ▸ hk ▸ z
    HEq ((firstShort D p k).iCycles z) ((firstShort D p' k').iCycles z') ∧
    HEq ((C.nextIso 1 (by omega) p k).inv ((firstShort D p k).homologyπ z))
      ((C.nextIso 1 (by omega) p' k').inv ((firstShort D p' k').homologyπ z')) := by
  subst p' k'
  exact ⟨HEq.rfl, HEq.rfl⟩

private theorem secondOfCycle_mul {D : F03Specs.PageData F} {P : FilteredPairing F F F}
    (M : PagePairing P D D D) (C : PageCohomology.Data F D)
    (p k s l n m : ℤ) (hn : p+s=n) (hm : k+l=m)
    (x : cyclesAt D p k) (y : cyclesAt D s l) (z : cyclesAt D n m)
    (hz : firstOfCycle n m z = reindex (object D 1) hn hm
      (M.mul 1 (by omega) p k s l (firstOfCycle p k x) (firstOfCycle s l y))) :
    secondOfCycle C n m z = reindex (object D 2) hn hm
      (M.mul 2 (by omega) p k s l (secondOfCycle C p k x) (secondOfCycle C s l y)) := by
  have hmul (r : ℤ) (hr : 0 ≤ r) {p₁ k₁ s₁ l₁ p₂ k₂ s₂ l₂ : ℤ}
      (hp : p₁ = p₂) (hk : k₁ = k₂) (hs : s₁ = s₂) (hl : l₁ = l₂)
      (a : object D r p₁ k₁) (b : object D r s₁ l₁) :
      HEq (M.mul r hr p₁ k₁ s₁ l₁ a b)
        (M.mul r hr p₂ k₂ s₂ l₂ (reindex (object D r) hp hk a)
          (reindex (object D r) hs hl b)) := by
    subst p₂ k₂ s₂ l₂
    rfl
  have hnp : n-1 = (p-1)+(s-1)+1 := by omega
  have hmk : m-1 = (k-1)+(l-1)+1 := by omega
  let z' : (firstShort D ((p-1)+(s-1)+1) ((k-1)+(l-1)+1)).cycles := hnp ▸ hmk ▸ z
  have ht := cycle_transport C hnp hmk z
  have hzTransport : HEq
      ((firstShort D ((p-1)+(s-1)+1) ((k-1)+(l-1)+1)).iCycles z') (firstOfCycle n m z) :=
    ht.1.symm.trans (MultiplicativePages.reindex_heq (object D 1)
      (by omega : (n-1)+1 = n) (by omega : (m-1)+1 = m)
      ((firstShort D (n-1) (m-1)).iCycles z)).symm
  have hxmul (r : ℤ) (hr : 0 ≤ r)
      (a : object D r ((p-1)+1) ((k-1)+1)) (b : object D r ((s-1)+1) ((l-1)+1)) :
      HEq (M.mul r hr ((p-1)+1) ((k-1)+1) ((s-1)+1) ((l-1)+1) a b)
        (M.mul r hr p k s l (reindex (object D r) (by omega) (by omega) a)
          (reindex (object D r) (by omega) (by omega) b)) :=
    hmul r hr (by omega) (by omega) (by omega) (by omega) a b
  have hnext := pagePairing_next_eq_of_cycle M C 1 (by omega)
    (p-1) (k-1) (s-1) (l-1) x y z'
    (hzTransport.trans ((heq_of_eq hz).trans
      ((MultiplicativePages.reindex_heq (object D 1) hn hm _).trans
        (hxmul 1 (by omega) _ _).symm)))
  let a := (C.nextIso 1 (by omega) (p-1) (k-1)).inv ((firstShort D (p-1) (k-1)).homologyπ x)
  let b := (C.nextIso 1 (by omega) (s-1) (l-1)).inv ((firstShort D (s-1) (l-1)).homologyπ y)
  have hOutput := MultiplicativePages.reindex_heq (object D 2)
    (by omega : (p-1+1)+(s-1+1) = ((p-1)+(s-1)+1)+1)
    (by omega : (k-1+1)+(l-1+1) = ((k-1)+(l-1)+1)+1)
    (M.mul 2 (by omega) (p-1+1) (k-1+1) (s-1+1) (l-1+1) a b)
  have hInput := hxmul 2 (by omega) a b
  have hFinish := MultiplicativePages.reindex_heq (object D 2) hn hm
    (M.mul 2 (by omega) p k s l (secondOfCycle C p k x) (secondOfCycle C s l y))
  have hStart := (MultiplicativePages.reindex_heq (object D 2)
    (by omega : (n-1)+1 = n) (by omega : (m-1)+1 = m)
    ((C.nextIso 1 (by omega) (n-1) (m-1)).inv
      ((firstShort D (n-1) (m-1)).homologyπ z))).trans ht.2
  exact eq_of_heq (hStart.trans ((heq_of_eq hnext).trans
    (hOutput.trans (hInput.trans hFinish.symm))))

private theorem secondOfCycle_mul_of_representatives {D : F03Specs.PageData F}
    {P : FilteredPairing F F F} (M : PagePairing P D D D) (C : PageCohomology.Data F D)
    (p k s l n m : ℤ) (hn : p+s=n) (hm : k+l=m)
    (x : cyclesAt D p k) (y : cyclesAt D s l) (z : cyclesAt D n m)
    (a : object D 2 p k) (b : object D 2 s l) (c : object D 2 n m)
    (hx : secondOfCycle C p k x = a) (hy : secondOfCycle C s l y = b)
    (hz : secondOfCycle C n m z = c)
    (h : firstOfCycle n m z = reindex (object D 1) hn hm
      (M.mul 1 (by omega) p k s l (firstOfCycle p k x) (firstOfCycle s l y))) :
    reindex (object D 2) hn hm (M.mul 2 (by omega) p k s l a b) = c := by
  subst a b c
  exact (secondOfCycle_mul M C p k s l n m hn hm x y z h).symm

private theorem secondOfCycle_mul_of_exists {D : F03Specs.PageData F}
    {P : FilteredPairing F F F} (M : PagePairing P D D D) (C : PageCohomology.Data F D)
    (p k s l n m : ℤ) (hn : p+s=n) (hm : k+l=m)
    (a : object D 2 p k) (b : object D 2 s l) (c : object D 2 n m)
    {A : cyclesAt D p k → Prop} {B : cyclesAt D s l → Prop} {W : cyclesAt D n m → Prop}
    (ha : ∃ x, secondOfCycle C p k x = a ∧ A x)
    (hb : ∃ y, secondOfCycle C s l y = b ∧ B y)
    (hc : ∃ z, secondOfCycle C n m z = c ∧ W z)
    (h : ∀ x y z, A x → B y → W z →
      firstOfCycle n m z = reindex (object D 1) hn hm
        (M.mul 1 (by omega) p k s l (firstOfCycle p k x) (firstOfCycle s l y))) :
    reindex (object D 2) hn hm (M.mul 2 (by omega) p k s l a b) = c := by
  obtain ⟨x,hx,hA⟩ := ha
  obtain ⟨y,hy,hB⟩ := hb
  obtain ⟨z,hz,hW⟩ := hc
  exact secondOfCycle_mul_of_representatives M C p k s l n m hn hm x y z a b c hx hy hz
    (h x y z hA hB hW)

end NormalizedCycles

section RectangleEvaluation

open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open ProductProbeSpecs
open ExternalProductSpecs (productLayer rectangleCross)
open RelativeShuffleSpecs (ProductCell)
open CellularBaseCupSpecs (rectangleValue)
open Top03Specs.HomologyCrossProduct (absoluteToRelative homologyCrossProduct)
open scoped TensorProduct DirectSum

private theorem eval_rectangle_transport {B : BasedCW.{u}} {n m k l : ℕ}
    (hn : n = m) (hk : k = l) (γ : HCR F₂ (productLayer B m) (l : ℤ))
    (z : HR F₂ (productLayer B n) (k : ℤ)) :
    relativeKronecker F₂ _ _ γ
        (cast (congrArg (fun j : ℕ => ↥(HR F₂ (productLayer B j) (l : ℤ))) hn) (hk ▸ z)) =
      relativeKronecker F₂ (productLayer B n) (k : ℤ) (hn.symm ▸ hk.symm ▸ γ) z := by
  subst m l
  rfl

private theorem linearMap_apply_degree {V : ℕ → Type u} [∀ n, AddCommMonoid (V n)]
    [∀ n, Module F₂ (V n)] {U : Type v} [AddCommMonoid U] [Module F₂ U]
    {m n : ℕ} (h : m = n) (f : U →ₗ[F₂] V m) (x : U) :
    (h ▸ f : U →ₗ[F₂] V n) x = h ▸ f x := by
  subst n
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem endpointRectangle_tmul (B : BasedCW.{u}) (g : DiskGenerators B) (l : DiskLifts B)
    (i j r v n Q : ℕ) (ci : Cell B i) (cj : Cell B j) (hf : i+j=n) (hr : r+v=Q)
    (x : H F₂ (fiber B) r) (y : H F₂ (fiber B) v) :
    endpointRectangle B g l n Q ⟨⟨⟨i,ci⟩,⟨j,cj⟩⟩,hf⟩
      (DirectSum.lof F₂ _ _ ⟨(r,v),hr⟩
        (absoluteToRelative F₂ (LoopPair B) r x ⊗ₜ[F₂]
          absoluteToRelative F₂ (LoopPair B) v y)) =
      cast (congrArg (fun j : ℕ => ↥(HR F₂ (productLayer B j) (↑(n+Q) : ℤ))) hf)
        ((show (i+r)+(j+v) = n+Q by omega) ▸ rectangleCross B i j (i+r) (j+v)
          (cellProbe B i r (g i) (l i ci) x) (cellProbe B j v (g j) (l j cj) y)) := by
  subst n Q
  dsimp only [endpointRectangle, id]
  refine (DirectSum.toModule_lof F₂ _ _).trans ?_
  refine (linearMap_apply_degree (V := fun n => ↥(HR F₂ (productLayer B (i+j)) (n : ℤ)))
    (Nat.add_add_add_comm i r j v) _ _).trans ?_
  simp only [LinearMap.comp_apply, cast_eq]
  rfl

private theorem fiberCross_tmul (B : BasedCW.{u}) (r v Q : ℕ) (h : r+v=Q)
    (x : HR F₂ (LoopPair B) r) (y : HR F₂ (LoopPair B) v) :
    fiberCross B Q (DirectSum.lof F₂ _ _
      (⟨(r,v),h⟩ : P202Specs.AlexanderWhitney.Diagonal Q) (x ⊗ₜ[F₂] y)) =
      h ▸ homologyCrossProduct F₂ (LoopPair B) (LoopPair B) r v (x ⊗ₜ[F₂] y) := by
  subst Q
  unfold fiberCross
  rw [DirectSum.toModule_lof]
  rfl

set_option maxHeartbeats 1100000 in
set_option backward.isDefEq.respectTransparency false in
private theorem rectangle_endpoint_eval (B : BasedCW.{u}) (g : DiskGenerators B) (l : DiskLifts B)
    (p s q t : ℕ) (a : Cell B p → F₂) (c : Cell B s → F₂)
    (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t)
    (γ : HCR F₂ (productLayer B (p+s)) (↑((p+s)+(q+t)) : ℤ))
    (hmatch : ∀ (i : Cell B p) (j : Cell B s) (x : H F₂ (fiber B) q) (y : H F₂ (fiber B) t),
      relativeKronecker F₂ _ _ γ
        ((show (p+q)+(s+t) = (p+s)+(q+t) by omega) ▸
          rectangleCross B p s (p+q) (s+t)
            (cellProbe B p q (g p) (l p i) x) (cellProbe B s t (g s) (l s j) y)) =
        (a i * fiberEval B q b x) * (c j * fiberEval B t d y))
    (hother : ∀ (i j k m : ℕ) (hf : i+j = p+s) (hk : k+m = (p+s)+(q+t)),
        (i ≠ p ∨ k ≠ p+q) →
        ∀ (x : HR F₂ (layer (endpoint B) i) k) (y : HR F₂ (layer (endpoint B) j) m),
          relativeKronecker F₂ (productLayer B (i+j)) (↑(k+m) : ℤ)
            (hf.symm ▸ hk.symm ▸ γ) (rectangleCross B i j k m x y) = 0)
    (cell : ProductCell B (p+s)) (w : LoopTensorSum B (q+t)) :
    relativeKronecker F₂ _ _ γ (endpointRectangle B g l (p+s) (q+t) cell w) =
      rectangleValue B p s a c cell * fiberExteriorEval B q t b d (fiberCross B (q+t) w) := by
  classical
  let lhs := (relativeKronecker F₂ _ _ γ).comp (endpointRectangle B g l (p+s) (q+t) cell)
  let rhs := (rectangleValue B p s a c cell) •
    (fiberExteriorEval B q t b d).comp (fiberCross B (q+t))
  suffices lhs = rhs by
    exact LinearMap.congr_fun this w
  apply DirectSum.linearMap_ext
  rintro ⟨⟨r,v⟩,hr⟩
  apply TensorProduct.ext'
  intro x y
  obtain ⟨x,rfl⟩ := (loopPairEquiv (LoopPair B) rfl r).surjective x
  obtain ⟨y,rfl⟩ := (loopPairEquiv (LoopPair B) rfl v).surjective y
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, loopPairEquiv_apply, lhs, rhs]
  obtain ⟨⟨⟨i,ci⟩,⟨j,cj⟩⟩,hf⟩ := cell
  change i+j=p+s at hf
  change r+v=q+t at hr
  have hdeg : (i+r)+(j+v) = (p+s)+(q+t) := by omega
  change H F₂ (fiber B) r at x
  change H F₂ (fiber B) v at y
  rw [endpointRectangle_tmul B g l i j r v (p+s) (q+t) ci cj hf hr x y,
    fiberCross_tmul, fiberExteriorEval_cross]
  by_cases hi : i = p
  · subst i
    have hj : j = s := by omega
    subst j
    by_cases hq : r = q
    · subst r
      have ht : v = t := by omega
      subst v
      rw [dite_eq_left ⟨rfl,rfl⟩]
      simp only [rectangleValue, dite_true, cast_eq]
      rw [hmatch]
      ring
    · rw [dite_eq_right (fun hh => hq hh.1), mul_zero, eval_rectangle_transport hf hdeg]
      exact hother p s (p+r) (s+v) hf hdeg (Or.inr (by omega)) _ _
  · rw [eval_rectangle_transport hf hdeg]
    exact (hother i j (i+r) (j+v) hf hdeg (Or.inl hi) _ _).trans (by
      simp [rectangleValue, hi])

end RectangleEvaluation
section Assembly

open JointGeometry.Homology.Specs
open JointGeometry.PathLayers.Specs
open JointGeometry.PathSerre.Specs
open JointGeometry.EMSpaces.Specs (HasHomotopyGroups)
open SkeletalSpecs (baseFiltration skeletalLayerComparison)
open CellularBaseCupSpecs (ClosedBase totalClass layerClass cellValue rectangleValue)
open ProductProbeSpecs (BaseStagePreserving pathLayerMap fiberCross fiberDiagonalClass endpointRectangle)
open ExternalProductSpecs (productLayer)
open scoped TensorProduct

private theorem firstPage_product_evaluations_at_degree {B : BasedCW.{u}} (P : ExteriorPairing B)
    (hP : ExternalProductSpecs.InducesLayerProduct P)
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (p s a b m : ℕ) (hm : a+b=m)
    (x : (almost (skeletalFiltration (endpoint B)) 1 p a : ModuleCat F₂))
    (y : (almost (skeletalFiltration (endpoint B)) 1 s b : ModuleCat F₂)) :
    ∃ γ : HCR F₂ (productLayer B (p+s)) (m : ℤ),
      firstPageProductInLayer P f hf C p s a b (m : ℤ)
        ((by norm_cast : (a : ℤ)+b = (↑(a+b) : ℤ)).trans (congrArg Nat.cast hm)) x y =
        (relativeCohomologyFunctor F₂ (m : ℤ)).map (pathLayerMap B f hf (p+s)).op γ ∧
      (∀ (v : HR F₂ (layer (endpoint B) p) a) (w : HR F₂ (layer (endpoint B) s) b),
        relativeKronecker F₂ _ _ γ
          (hm ▸ ExternalProductSpecs.rectangleCross B p s a b v w) =
          relativeKronecker F₂ _ _ ((firstLayerIso C p a).hom (classOf D 1 p a x)) v *
          relativeKronecker F₂ _ _ ((firstLayerIso C s b).hom (classOf D 1 s b y)) w) ∧
      ∀ (i j k l : ℕ) (hf : i+j = p+s) (hk : k+l = m), (i ≠ p ∨ k ≠ a) →
        ∀ (v : HR F₂ (layer (endpoint B) i) k) (w : HR F₂ (layer (endpoint B) j) l),
          relativeKronecker F₂ (productLayer B (i+j)) (↑(k+l) : ℤ)
            (hf.symm ▸ hk.symm ▸ γ) (ExternalProductSpecs.rectangleCross B i j k l v w) = 0 := by
  subst m
  exact firstPage_product_rectangle_evaluations P hP f hf C p s a b x y

/-- Values of a cycle under the disk and fiber probes of a closed representative. -/
private def ClosedCycleProbes {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (firstIso : ∀ (p : ℕ) (k : ℤ), object D 1 p k ≅ HCR F₂ (layer (endpoint B) p) k)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (p q : ℕ) (a : ClosedBase B p) (b : HC F₂ (fiber B) q)
    (z : cyclesAt D p (↑(p+q) : ℤ)) : Prop :=
  ∀ i w, layerEval _ _ ((firstIso p (↑(p+q) : ℤ)).hom (firstOfCycle _ _ z))
    (cellProbe B p q (g p) (l p i) w) = cellValue B g p a i * fiberEval B q b w

private def ClosedRepresentativeNormalizationBy {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (E : TensorSpecs.AdditiveSecondPage D)
    (firstIso : ∀ (p : ℕ) (k : ℤ), object D 1 p k ≅ HCR F₂ (layer (endpoint B) p) k)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B) : Prop :=
  ∀ (p q : ℕ) (a : ClosedBase B p) (b : HC F₂ (fiber B) q),
    ∃ z : cyclesAt D p (↑(p+q) : ℤ),
      secondOfCycle C p (↑(p+q) : ℤ) z = E p q (totalClass B p a ⊗ₜ[F₂] b) ∧
      ClosedCycleProbes firstIso g l p q a b z

private abbrev ClosedRepresentativeNormalization {B : BasedCW.{u}}
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B) : Prop :=
  ClosedRepresentativeNormalizationBy C E (firstLayerIso C) g l

private abbrev ClosedRepresentativeNormalizationOf {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B) : Prop :=
  ClosedRepresentativeNormalizationBy C E (firstLayerIsoOf L C) g l

private def NormalizedProbeValues {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (g : ProductProbeSpecs.DiskGenerators B)
    (l : ProductProbeSpecs.DiskLifts B) (G : Filtration (Cochains B.space))
    (L₀ : LayerComparison (𝟙 B.space) G) (p q : ℕ) (a : (G.step p).cycles (p : ℤ))
    (b : HC F₂ (fiber B) q) (z : cyclesAt D p (↑(p+q) : ℤ)) : Prop :=
  let k : ℤ := ↑(p+q)
  let baseLayer := (HomologicalComplex.homologyMap (G.projection p ≫ (L₀.iso p).hom) p)
    ((G.step p).homologyπ p a)
  ∀ (i : Cell B p) (w : H F₂ (fiber B) q),
    layerEval (layer (endpoint B) p) k ((firstLayerIsoOf L C p k).hom (firstOfCycle p k z))
      (cellProbe B p q (g p) (l p i) w) =
      layerEval (layer (𝟙 B.space) p) p baseLayer
        ((relativeHomologyFunctor F₂ p).map (characteristic B p i) (g p)) * fiberEval B q b w

private def StepNormalization {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (represents : ∀ p k : ℤ, cyclesAt D p k → object D 2 p k → Prop) : Prop :=
  ∀ (p q : ℕ) (a : (G.step p).cycles (p : ℤ)) (b : HC F₂ (fiber B) q),
    ∃ z : cyclesAt D p ((p+q : ℕ) : ℤ),
      represents p ((p+q : ℕ) : ℤ) z
        (E p q ((HomologicalComplex.homologyMap (G.inclusion p) p
          ((G.step p).homologyπ p a)) ⊗ₜ[F₂] b)) ∧
      NormalizedProbeValues L C g l G L₀ p q a b z

private abbrev RawNormalization {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G) : Prop :=
  StepNormalization L g l G L₀ C E (RepresentsSecondClass C)

private theorem rawNormalization_canonical {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (hG : IsSkeletal (𝟙 B.space) G) (h : RawNormalization L C E g l G L₀) :
    RawNormalization L C E g l (baseFiltration B) (skeletalLayerComparison (𝟙 B.space)) := by
  have hG' : G = baseFiltration B := filtration_eq_of_isSkeletal hG
    (skeletalFiltration_isSkeletal (B := B) (𝟙 B.space))
  subst G
  have hL' : L₀ = skeletalLayerComparison (𝟙 B.space) := layerComparison_eq _ _
  subst L₀
  exact h

private abbrev StepRepresentativeNormalization {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B) : Prop :=
  StepNormalization L g l (baseFiltration B) (skeletalLayerComparison (𝟙 B.space)) C E
    (fun p k z x => secondOfCycle C p k z = x)

private theorem StepNormalization.mono {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    {C : PageCohomology.Data _ D} {E : TensorSpecs.AdditiveSecondPage D}
    {g : ProductProbeSpecs.DiskGenerators B} {l : ProductProbeSpecs.DiskLifts B}
    {G : Filtration (Cochains B.space)} {L₀ : LayerComparison (𝟙 B.space) G}
    {src dst : ∀ p k : ℤ, cyclesAt D p k → object D 2 p k → Prop}
    (f : ∀ p k z x, src p k z x → dst p k z x)
    (h : StepNormalization L g l G L₀ C E src) :
    StepNormalization L g l G L₀ C E dst :=
  fun p q a b => (h p q a b).imp fun z hz => ⟨f _ _ z _ hz.1, hz.2⟩

private theorem stepNormalization_of_raw {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hNorm : RawNormalization L C E g l (baseFiltration B) (skeletalLayerComparison (𝟙 B.space))) :
    StepRepresentativeNormalization L C E g l :=
  StepNormalization.mono L (secondOfCycle_eq_of_inverse C) hNorm

private theorem closedNormalization_of_step {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hNorm : StepRepresentativeNormalization L C E g l) :
    ClosedRepresentativeNormalizationOf L C E g l := by
  intro p q a b
  obtain ⟨z,hz,hval⟩ := hNorm p q
    (FiniteFiltrationConvergence.closedCycles (baseFiltration B) p p a) b
  exact ⟨z, by rwa [closedTotalClass_eq], hval⟩

private def FrozenStepNormalization {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G) : Prop :=
    ∀ (p q : ℕ) (a : (G.step p).cycles (p : ℤ)) (b : HC F₂ (fiber B) q),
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

private theorem rawNormalization_of_frozen {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (G : Filtration (Cochains B.space)) (L₀ : LayerComparison (𝟙 B.space) G)
    (h : FrozenStepNormalization L C E g l G L₀) :
    RawNormalization L C E g l G L₀ := by
  intro p q a b
  exact h p q a b

set_option maxHeartbeats 440000 in
private theorem exists_closed_normalization {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (L : LayerComparison (endpoint B) F)
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (hE : TensorSpecs.AdditiveSecondPageNormalized D C L E) :
    ∃ (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B),
      (∀ p, g p ≠ 0) ∧ (∀ p i, IsDiskLift B p i (l p i)) ∧
        ClosedRepresentativeNormalizationOf L C E g l := by
  obtain ⟨G,L₀,g,l,hG,hg,hl,hNorm⟩ := hE
  have hFrozen : FrozenStepNormalization L C E g l G L₀ := hNorm
  have hRaw := rawNormalization_of_frozen L C E g l G L₀ hFrozen
  have hCanonical := rawNormalization_canonical L C E g l G L₀ hG hRaw
  exact ⟨g,l,hg,hl,closedNormalization_of_step L C E g l
    (stepNormalization_of_raw L C E g l hCanonical)⟩

private theorem closedNormalization_skeletal {B : BasedCW.{u}}
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (h : ClosedRepresentativeNormalizationOf (skeletalLayerComparison (endpoint B)) C E g l) :
    ClosedRepresentativeNormalization C E g l := h

private def pullbackPagePairing {B : BasedCW.{u}}
    (D : F03Specs.PageData (skeletalFiltration (endpoint B)))
    (P : ExteriorPairing B) (f : pathSpace B ⟶ total B)
    (hf : ProductProbeSpecs.PathStagePreserving B f) :
    PagePairing (pullExteriorPairing P f hf) D D D :=
  JointGeometry.FilteredPages.pagePairing (pullExteriorPairing P f hf) D D D

private def LiftProbeFormula (B : BasedCW.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) (hδ : BaseStagePreserving B δ)
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (basis : ∀ n, ProductProbeSpecs.ProductBasis B n) : Prop :=
  ∀ (n q : ℕ) (i : Cell B n) (z : H F₂ (fiber B) q) (w : ProductProbeSpecs.LoopTensorSum B q),
    fiberCross B q w = fiberDiagonalClass B q z →
    let α := (basis n).repr ((relativeHomologyFunctor F₂ n).map
      (characteristic B n i ≫ ProductProbeSpecs.baseLayerMap B δ hδ n) (g n))
    (relativeHomologyFunctor F₂ ((n+q : ℕ) : ℤ)).map
      (pathLayerMap B f hf n) (cellProbe B n q (g n) (l n i) z) =
      α.sum (fun c a => a • endpointRectangle B g l n q c w)

set_option maxHeartbeats 420000 in
private theorem firstPage_product_of_normalized_cycles
    {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hg : ∀ n, g n ≠ 0) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (hFiber : ProductProbeSpecs.Expected.fiberCrossBijective.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) (hδstage : BaseStagePreserving B δ)
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    (basis : ∀ n, ProductProbeSpecs.ProductBasis B n)
    (hProbe : LiftProbeFormula B δ hδstage f hf g l basis)
    (P : ExteriorPairing B) (hExtLayer : ExternalProductSpecs.InducesLayerProduct P)
    (p q s t : ℕ) (a₀ : ClosedBase B p) (c₀ : ClosedBase B s) (e₀ : ClosedBase B (p+s))
    (b : HC F₂ (fiber B) q) (d : HC F₂ (fiber B) t)
    (x : cyclesAt D p ((p+q : ℕ) : ℤ)) (y : cyclesAt D s ((s+t : ℕ) : ℤ))
    (z : cyclesAt D (p+s : ℕ) (((p+s)+(q+t) : ℕ) : ℤ))
    (hxval : ClosedCycleProbes (firstLayerIso C) g l p q a₀ b x)
    (hyval : ClosedCycleProbes (firstLayerIso C) g l s t c₀ d y)
    (hzval : ClosedCycleProbes (firstLayerIso C) g l (p+s) (q+t) e₀
      (cup F₂ (fiber B) q t b d) z)
    (hcell : ∀ i : Cell B (p+s),
      let α := (basis (p+s)).repr ((relativeHomologyFunctor F₂ (↑(p+s) : ℤ)).map
        (characteristic B (p+s) i ≫ ProductProbeSpecs.baseLayerMap B δ hδstage (p+s)) (g (p+s)))
      cellValue B g (p+s) e₀ i =
        α.sum (fun j w => w * rectangleValue B p s (cellValue B g p a₀) (cellValue B g s c₀) j)) :
    firstOfCycle (p+s : ℕ) (↑((p+s)+(q+t)) : ℤ) z =
      reindex (object D 1) (by norm_cast : (p : ℤ)+s = (↑(p+s) : ℤ))
        (by push_cast; omega : (↑(p+q) : ℤ) + (↑(s+t) : ℤ) = (↑((p+s)+(q+t)) : ℤ))
        ((pullbackPagePairing D P f hf).mul 1 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
          (firstOfCycle _ _ x) (firstOfCycle _ _ y)) := by
  unfold ClosedCycleProbes at hxval hyval hzval
  obtain ⟨x',hx'⟩ := classOf_surjective (D := D) 1 p (↑(p+q) : ℤ) (firstOfCycle _ _ x)
  obtain ⟨y',hy'⟩ := classOf_surjective (D := D) 1 s (↑(s+t) : ℤ) (firstOfCycle _ _ y)
  rw [← hx', ← hy']
  apply (firstLayerIso C (p+s) (↑((p+s)+(q+t)) : ℤ)).toLinearEquiv.injective
  apply layerEval_ext_of_diskLifts B (p+s) (q+t) (g _) (hg _) (l _) (hl _)
  let hdeg : (p+q)+(s+t) = (p+s)+(q+t) := by omega
  obtain ⟨γ,hγ,hmatch,hother⟩ :=
    firstPage_product_evaluations_at_degree P hExtLayer f hf C p s (p+q) (s+t)
      ((p+s)+(q+t)) hdeg x' y'
  intro i w
  obtain ⟨w',hw'⟩ := (hFiber B (q+t)).2 (fiberDiagonalClass B (q+t) w)
  change layerEval (layer (endpoint B) (p+s)) (↑((p+s)+(q+t)) : ℤ)
    ((firstLayerIso C (p+s) (↑((p+s)+(q+t)) : ℤ)).hom (firstOfCycle _ _ z))
      (cellProbe B _ _ (g _) (l _ i) w) =
    relativeKronecker F₂ _ _ (firstPageProductInLayer P f hf C p s _ _ _
      (by push_cast; omega) x' y') (cellProbe B _ _ (g _) (l _ i) w)
  rw [hzval i w, hcell i, hγ, JointGeometry.CohomologyRing.evaluationNaturality.2]
  rw [hProbe (p+s) (q+t) i w w' hw']
  simp only [Finsupp.sum, map_sum, map_smul, smul_eq_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro cell _
  have hm (j : Cell B p) (k : Cell B s) (u : H F₂ (fiber B) q) (v : H F₂ (fiber B) t) :=
    hmatch (cellProbe B p q (g p) (l p j) u) (cellProbe B s t (g s) (l s k) v)
  simp only [hx', hy'] at hm
  rw [rectangle_endpoint_eval B g l p s q t (cellValue B g p a₀) (cellValue B g s c₀)
      b d γ (fun j k u v => (hm j k u v).trans (congrArg₂ (· * ·) (hxval j u) (hyval k v)))
      hother cell w', hw', fiberExteriorEval_diagonal]
  ring

/-- Pass multiplication on normalized cycles to the tensor coordinates. The
filtered complex and its first-page coordinate isomorphisms are parameters. -/
private theorem secondPage_product_from_probes {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    {P : FilteredPairing F F F}
    (C : PageCohomology.Data F D) (E : TensorSpecs.AdditiveSecondPage D)
    (firstIso : ∀ (p : ℕ) (k : ℤ), object D 1 p k ≅ HCR F₂ (layer (endpoint B) p) k)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (norm : ClosedRepresentativeNormalizationBy C E firstIso g l)
    (M : PagePairing P D D D)
    (p q s t : ℕ) (a : ClosedBase B p) (b : HC F₂ (fiber B) q)
    (c : ClosedBase B s) (d : HC F₂ (fiber B) t) (e : ClosedBase B (p+s))
    (hp : (p : ℤ) + s = (↑(p+s) : ℤ))
    (hk : (↑(p+q) : ℤ) + (↑(s+t) : ℤ) = (↑((p+s)+(q+t)) : ℤ))
    (h : ∀ (x : cyclesAt D p (↑(p+q) : ℤ)) (y : cyclesAt D s (↑(s+t) : ℤ))
        (z : cyclesAt D (p+s : ℕ) (↑((p+s)+(q+t)) : ℤ)),
      ClosedCycleProbes firstIso g l p q a b x →
      ClosedCycleProbes firstIso g l s t c d y →
      ClosedCycleProbes firstIso g l (p+s) (q+t) e (cup F₂ (fiber B) q t b d) z →
      firstOfCycle (p+s : ℕ) (↑((p+s)+(q+t)) : ℤ) z =
        reindex (object D 1) hp hk
          (M.mul 1 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
            (firstOfCycle _ _ x) (firstOfCycle _ _ y))) :
    reindex (object D 2) hp hk
      (M.mul 2 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
        (E p q (totalClass B p a ⊗ₜ[F₂] b)) (E s t (totalClass B s c ⊗ₜ[F₂] d))) =
      E (p+s) (q+t) (totalClass B (p+s) e ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) :=
  secondOfCycle_mul_of_exists M C p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
    (↑(p+s) : ℤ) (↑((p+s)+(q+t)) : ℤ) hp hk
    (E p q (totalClass B p a ⊗ₜ[F₂] b)) (E s t (totalClass B s c ⊗ₜ[F₂] d))
    (E (p+s) (q+t) (totalClass B (p+s) e ⊗ₜ[F₂] cup F₂ (fiber B) q t b d))
    (norm p q a b) (norm s t c d) (norm (p+s) (q+t) e (cup F₂ (fiber B) q t b d)) h

set_option maxHeartbeats 420000 in
private theorem secondPage_product_represented
    {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hg : ∀ n, g n ≠ 0) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (norm : ClosedRepresentativeNormalization C E g l)
    (hFiber : ProductProbeSpecs.Expected.fiberCrossBijective.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) (hδstage : BaseStagePreserving B δ)
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    (basis : ∀ n, ProductProbeSpecs.ProductBasis B n)
    (hProbe : LiftProbeFormula B δ hδstage f hf g l basis)
    (P : ExteriorPairing B) (hExtLayer : ExternalProductSpecs.InducesLayerProduct P)
    (p q s t : ℕ) (a₀ : ClosedBase B p) (b : HC F₂ (fiber B) q)
    (c₀ : ClosedBase B s) (d : HC F₂ (fiber B) t) (e₀ : ClosedBase B (p+s))
    (hcell : ∀ i : Cell B (p+s),
      let α := (basis (p+s)).repr ((relativeHomologyFunctor F₂ (↑(p+s) : ℤ)).map
        (characteristic B (p+s) i ≫ ProductProbeSpecs.baseLayerMap B δ hδstage (p+s)) (g (p+s)))
      cellValue B g (p+s) e₀ i =
        α.sum (fun j w => w * rectangleValue B p s (cellValue B g p a₀) (cellValue B g s c₀) j)) :
    let M := pullbackPagePairing D P f hf
    reindex (object D 2) (by norm_cast : (p : ℤ)+s = (↑(p+s) : ℤ))
      (by push_cast; omega : (↑(p+q) : ℤ) + (↑(s+t) : ℤ) = (↑((p+s)+(q+t)) : ℤ))
      (M.mul 2 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
        (E p q (totalClass B p a₀ ⊗ₜ[F₂] b)) (E s t (totalClass B s c₀ ⊗ₜ[F₂] d))) =
      E (p+s) (q+t) (totalClass B (p+s) e₀ ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) := by
  refine secondPage_product_from_probes (B := B) (D := D)
    (F := skeletalFiltration (endpoint B)) (P := pullExteriorPairing P f hf)
    C E (firstLayerIso C) g l norm
    (pullbackPagePairing D P f hf) p q s t a₀ b c₀ d e₀
    (by norm_cast) (by push_cast; omega) ?_
  intro x y z hxval hyval hzval
  exact firstPage_product_of_normalized_cycles
    C g l hg hl hFiber δ hδstage f hf basis hProbe P hExtLayer
    p q s t a₀ c₀ e₀ b d x y z hxval hyval hzval hcell

set_option maxHeartbeats 420000 in
private theorem secondPage_tensor_product_closed
    {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hg : ∀ n, g n ≠ 0) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (norm : ClosedRepresentativeNormalization C E g l)
    (hBase : CellularBaseCupSpecs.Expected.cellularBaseCup.{u})
    (hFiber : ProductProbeSpecs.Expected.fiberCrossBijective.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) (hδstage : BaseStagePreserving B δ)
    (hδhom : ContinuousMap.Homotopic δ (diagonal B.space))
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    (basis : ∀ n, ProductProbeSpecs.ProductBasis B n)
    (hbasis : ∀ n c, basis n c = ProductProbeSpecs.baseRectangleClass B g n c)
    (hProbe : LiftProbeFormula B δ hδstage f hf g l basis)
    (P : ExteriorPairing B) (hExtLayer : ExternalProductSpecs.InducesLayerProduct P) :
    let M := pullbackPagePairing D P f hf
    ∀ (p q s t : ℕ) (a₀ : ClosedBase B p) (b : HC F₂ (fiber B) q)
      (c₀ : ClosedBase B s) (d : HC F₂ (fiber B) t),
      reindex (object D 2) (by norm_cast : (p : ℤ)+s = (↑(p+s) : ℤ))
        (by push_cast; omega : (↑(p+q) : ℤ) + (↑(s+t) : ℤ) = (↑((p+s)+(q+t)) : ℤ))
        (M.mul 2 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
          (E p q (totalClass B p a₀ ⊗ₜ[F₂] b)) (E s t (totalClass B s c₀ ⊗ₜ[F₂] d))) =
        E (p+s) (q+t) (cup F₂ B.space p s (totalClass B p a₀) (totalClass B s c₀) ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) := by
  dsimp only
  intro p q s t a₀ b c₀ d
  let M := pullbackPagePairing D P f hf
  obtain ⟨e₀,he₀,hcell⟩ := hBase B δ hδstage hδhom g hg p s (basis (p+s)) (hbasis _) a₀ c₀
  have h₂ := secondPage_product_represented C E g l hg hl norm hFiber δ hδstage
    f hf basis hProbe P hExtLayer p q s t a₀ b c₀ d e₀ hcell
  exact h₂.trans (congrArg (fun w : HC F₂ B.space (p+s) =>
    E (p+s) (q+t) (w ⊗ₜ[F₂] cup F₂ (fiber B) q t b d)) he₀)

set_option maxHeartbeats 420000 in
private theorem secondPage_tensor_product
    {B : BasedCW.{u}} [SimplyConnectedSpace B.toBasedSpace]
    {D : F03Specs.PageData (skeletalFiltration (endpoint B))}
    (C : PageCohomology.Data _ D) (E : TensorSpecs.AdditiveSecondPage D)
    (g : ProductProbeSpecs.DiskGenerators B) (l : ProductProbeSpecs.DiskLifts B)
    (hg : ∀ n, g n ≠ 0) (hl : ∀ n c, IsDiskLift B n c (l n c))
    (norm : ClosedRepresentativeNormalization C E g l)
    (hClosed : CellularBaseCupSpecs.Expected.baseClosedSurjective.{u})
    (hBase : CellularBaseCupSpecs.Expected.cellularBaseCup.{u})
    (hFiber : ProductProbeSpecs.Expected.fiberCrossBijective.{u})
    (δ : C(B.toBasedSpace, B.toBasedSpace × B.toBasedSpace)) (hδstage : BaseStagePreserving B δ)
    (hδhom : ContinuousMap.Homotopic δ (diagonal B.space))
    (f : pathSpace B ⟶ total B) (hf : ProductProbeSpecs.PathStagePreserving B f)
    (basis : ∀ n, ProductProbeSpecs.ProductBasis B n)
    (hbasis : ∀ n c, basis n c = ProductProbeSpecs.baseRectangleClass B g n c)
    (hProbe : LiftProbeFormula B δ hδstage f hf g l basis)
    (P : ExteriorPairing B) (hExtLayer : ExternalProductSpecs.InducesLayerProduct P) :
    let M := pullbackPagePairing D P f hf
    ∀ (p q s t : ℕ) (a : HC F₂ B.space p) (b : HC F₂ (fiber B) q)
      (c : HC F₂ B.space s) (d : HC F₂ (fiber B) t),
      reindex (object D 2) (by norm_cast : (p : ℤ)+s = (↑(p+s) : ℤ))
        (by push_cast; omega : (↑(p+q) : ℤ) + (↑(s+t) : ℤ) = (↑((p+s)+(q+t)) : ℤ))
        (M.mul 2 (by omega) p (↑(p+q) : ℤ) s (↑(s+t) : ℤ)
          (E p q (a ⊗ₜ[F₂] b)) (E s t (c ⊗ₜ[F₂] d))) =
        E (p+s) (q+t) (cup F₂ B.space p s a c ⊗ₜ[F₂] cup F₂ (fiber B) q t b d) := by
  dsimp only
  intro p q s t a b c d
  obtain ⟨a₀,rfl⟩ := hClosed B p a
  obtain ⟨c₀,rfl⟩ := hClosed B s c
  exact secondPage_tensor_product_closed C E g l hg hl norm hBase hFiber δ hδstage hδhom
    f hf basis hbasis hProbe P hExtLayer p q s t a₀ b c₀ d

set_option maxHeartbeats 430000 in
/-- The frozen geometric and additive comparisons assemble into the
multiplicative comparison for the same endpoint filtration. -/
theorem multiplicativeAssembly_conditional
    (hClosed : CellularBaseCupSpecs.Expected.baseClosedSurjective.{u})
    (hBase : CellularBaseCupSpecs.Expected.cellularBaseCup.{u})
    (hExt : ExternalProductSpecs.Expected.filteredExternalProduct.{u})
    (hBasis : ProductProbeSpecs.Expected.baseProductBasis.{u})
    (hFiber : ProductProbeSpecs.Expected.fiberCrossBijective.{u})
    (hProbes : ProductProbeSpecs.Expected.productProbeCoordinates.{u})
    (hTensor : TensorSpecs.Expected.additiveSecondPage.{u}) :
    MultiplicativeAssemblySpecs.Expected.multiplicativeAssembly.{u} := by
  classical
  intro n hn B hB hfin D C
  let F := skeletalFiltration (endpoint B)
  let L := skeletalLayerComparison (endpoint B)
  letI : SimplyConnectedSpace B.toBasedSpace := JointGeometry.PathLayers.transport n hn B hB
  obtain ⟨E,hE⟩ := hTensor n hn B hB hfin D C
  obtain ⟨g,l,hg,hl,norm⟩ := exists_closed_normalization L C E hE
  choose basis hbasis using hBasis B g hg
  obtain ⟨A,hA₀,hA₁⟩ := cellularDiagonal B
  obtain ⟨δ,hδ,K,_,hf,hK₀,hProbe⟩ := hProbes B A hA₀ hA₁ g hg l hl basis hbasis
  let f : pathSpace B ⟶ total B :=
    TopCat.ofHom (K.comp ⟨fun x => (1,x), continuous_const.prodMk continuous_id⟩)
  let T : TopCat.Homotopy (TopCat.ofHom (diagonal (pathSpace B))) f :=
    { toFun := K
      continuous_toFun := K.continuous
      map_zero_left := hK₀
      map_one_left := fun _ => rfl }
  let hδstage : BaseStagePreserving B δ := fun p x hx => (hδ x).symm ▸ hA₁ p hx
  have hδhom : ContinuousMap.Homotopic δ (diagonal B.space) := by
    refine ⟨(show ContinuousMap.Homotopy (diagonal B.space) δ from
      { toFun := fun z => (A z).point
        continuous_toFun := (weakProductToProduct B).comp A.continuous
        map_zero_left := hA₀
        map_one_left := fun x => (hδ x).symm }).symm⟩
  obtain ⟨P,hP,hExtLayer⟩ := hExt B
  let Q := pullExteriorPairing P f hf
  let M := JointGeometry.FilteredPages.pagePairing Q D D D
  have product := secondPage_tensor_product C E g l hg hl
    (closedNormalization_skeletal C E g l norm) hClosed hBase hFiber
    δ hδstage hδhom f hf basis hbasis hProbe P hExtLayer
  let E' : SecondPage D Q M := ⟨E, product⟩
  exact ⟨Q,M,⟨E', TensorSpecs.normalized_secondPage hE⟩, pagePairing_successive C M,
    pullExteriorPairing_inducesCup P f hf T.symm hP,
    secondPage_pageAlgebra E' C (firstQuadrant_skeletal (B := B) n hn hB D C)⟩

end Assembly

end JointGeometry.PathSerre

universe v8_closure_8bc2ca2427f9a933_u0
theorem _root_.«JointGeometry».«PathSerre».«multiplicativeAssembly» : _root_.«JointGeometry».«PathSerre».«MultiplicativeAssemblySpecs».«Expected».«multiplicativeAssembly».{v8_closure_8bc2ca2427f9a933_u0} :=
  @_root_.«JointGeometry».«PathSerre».«multiplicativeAssembly_conditional».{v8_closure_8bc2ca2427f9a933_u0} (@_root_.«JointGeometry».«PathSerre».«baseClosedSurjective».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«cellularBaseCup».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«filteredExternalProduct».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«baseProductBasis».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«fiberCrossBijective».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«productProbeCoordinates».{v8_closure_8bc2ca2427f9a933_u0}) (@_root_.«JointGeometry».«PathSerre».«additiveSecondPage».{v8_closure_8bc2ca2427f9a933_u0})
