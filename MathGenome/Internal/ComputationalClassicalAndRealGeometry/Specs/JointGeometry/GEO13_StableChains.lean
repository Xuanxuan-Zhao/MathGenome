import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Spectra
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Homology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.RelativeSingularChains
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Homology.GrothendieckAbelian
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped unitInterval

universe u v

namespace JointGeometry.StableChains.Specs

open JointGeometry.Spectra.Specs
open P202.PrismHomotopy

variable (R : Type v) [CommRing R]

abbrev Chains := ChainComplex (ModuleCat.{max u v} R) ℤ

/-- Stage (n) has the homological regrading (C_{k+n}) in degree (k).
The sign puts the positive cylinder prism itself on the transition. -/
abbrev regrade (n : ℕ) (C : Chains.{u,v} R) : Chains.{u,v} R where
  X i := C.X (i + n)
  d i j := ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • C.d (i + n) (j + n)
  shape i j h := by
    rw [C.shape _ _ (by change ¬ (j + n + 1 = i + n); change ¬ (j + 1 = i) at h; omega),
      smul_zero]
  d_comp_d' i j k _ _ := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, C.d_comp_d, smul_zero, smul_zero]

def regradeMap (n : ℕ) {C D : Chains.{u,v} R} (f : C ⟶ D) :
    regrade R n C ⟶ regrade R n D where
  f i := f.f (i + n)
  comm' i j h := by
    change _ ≫ (_ • _) = (_ • _) ≫ _
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, f.comm]

private def constant (X Y : BasedSpace.{u}) : X.space ⟶ Y.space :=
  TopCat.ofHom (BasedMap.const X Y).hom

/-- The null endpoints of the structure cylinder define a degree-one prism. -/
def structureCylinder (E : Spectrum.{u}) (n : ℕ) :
    TopCat.Homotopy (constant (E.stage n) (E.stage (n+1)))
      (constant (E.stage n) (E.stage (n+1))) where
  toFun p := E.structureMap n (suspMk (E.stage n) p.1 p.2)
  continuous_toFun := (E.structureMap n).hom.continuous.comp (continuous_suspMk _)
  map_zero_left x := by
    change E.structureMap n (suspMk _ 0 x) = _
    rw [suspMk_eq_point (Or.inl rfl)]
    exact (E.structureMap n).point_eq
  map_one_left x := by
    change E.structureMap n (suspMk _ 1 x) = _
    rw [suspMk_eq_point (Or.inr (Or.inl rfl))]
    exact (E.structureMap n).point_eq

abbrev stageChains (E : Spectrum.{u}) (n : ℕ) :=
  (Homology.Specs.reducedChains R).obj (E.stage n).space

def stageTransition (E : Spectrum.{u}) (n : ℕ) :
    regrade R n (stageChains R E n) ⟶ regrade R (n+1) (stageChains R E (n+1)) where
  f i := (reducedPrism R R (structureCylinder E n)).hom (i + n) (i + (n+1 : ℕ))
  comm' i j hij := by
    have hij' : j + 1 = i := hij
    let P := reducedPrism R R (structureCylinder E n)
    have h := P.comm (i + n)
    rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel (i+n) (j+n) from
          show j + n + 1 = i + n by omega),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel (i+(n+1 : ℕ)) (i+n) from
          show i + n + 1 = i + (n+1 : ℕ) by omega)] at h
    have hz : P.hom (i+n) (i+(n+1 : ℕ)) ≫
        (stageChains R E (n+1)).d (i+(n+1 : ℕ)) (i+n) =
        -((stageChains R E n).d (i+n) (j+n) ≫ P.hom (j+n) (i+n)) := by
      apply eq_neg_of_add_eq_zero_right
      exact add_right_cancel (h.symm.trans (zero_add _).symm)
    have hs : j + ((n+1 : ℕ) : ℤ) = i + (n : ℤ) := by omega
    change P.hom (i+n) (i+(n+1 : ℕ)) ≫
      (((Int.negOnePow ((n+1 : ℕ) : ℤ) : ℤˣ) : ℤ) • (stageChains R E (n+1)).d _ _) =
      (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (stageChains R E n).d _ _) ≫ P.hom _ _
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, hs, hz, Int.natCast_succ, Int.negOnePow_succ]
    simp

/-- The sequential chain diagram before taking homology. -/
def chainsDiagram (E : Spectrum.{u}) : ℕ ⥤ Chains.{u,v} R :=
  Functor.ofSequence (stageTransition R E)

open P202Specs.SingularChains
open scoped Simplicial
open Opposite MonoidalCategory Functor.LaxMonoidal

private abbrev levelMap {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    (E.stage n).space ⟶ (F.stage n).space :=
  TopCat.ofHom (f.level n).hom

private lemma simplicialCylinder_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) :
    (TopCat.toSSet.map (levelMap f n) ▷ _) ≫ (structureCylinder F n).toSSet.h =
      (structureCylinder E n).toSSet.h ≫ TopCat.toSSet.map (levelMap f (n+1)) := by
  have hh : (levelMap f n ▷ TopCat.I) ≫ (structureCylinder F n).h =
      (structureCylinder E n).h ≫ levelMap f (n+1) := by
    ext p
    exact (f.commute n (TopCat.I.homeomorph p.2) p.1).symm
  dsimp [TopCat.Homotopy.toSSet]
  rw [← whisker_exchange_assoc, μ_natural_left_assoc, ← TopCat.toSSet.map_comp,
    hh, TopCat.toSSet.map_comp]
  simp only [Category.assoc]

private lemma simplexCylinder_natural {E F : Spectrum.{u}} (f : E ⟶ F)
    (n i : ℕ) (j : Fin (i+1)) :
    (TopCat.toSSet.map (levelMap f n)).app (op ⦋i⦌) ≫
      (structureCylinder F n).toSSet.toSimplicialObjectHomotopy.h j =
    (structureCylinder E n).toSSet.toSimplicialObjectHomotopy.h j ≫
      (TopCat.toSSet.map (levelMap f (n+1))).app (op ⦋i+1⦌) := by
  ext x
  change ((SSet.yonedaEquiv.symm ((TopCat.toSSet.map (levelMap f n)).app _ x) ▷ _ ≫
      (structureCylinder F n).toSSet.h).app _ _) =
    (((SSet.yonedaEquiv.symm x ▷ _ ≫ (structureCylinder E n).toSSet.h) ≫
      TopCat.toSSet.map (levelMap f (n+1))).app _ _)
  rw [← SSet.yonedaEquiv_symm_comp, comp_whiskerRight, Category.assoc,
    simplicialCylinder_natural, Category.assoc]

private lemma cylinderPrism_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n i j : ℕ) :
    (chainMap R R (levelMap f n)).f i ≫ (chainPrism R R (structureCylinder F n)).hom i j =
    (chainPrism R R (structureCylinder E n)).hom i j ≫
      (chainMap R R (levelMap f (n+1))).f j := by
  by_cases hij : i+1 = j
  · subst j
    simp only [chainPrism, Homotopy.symm_hom,
      CategoryTheory.SimplicialObject.Homotopy.toChainHomotopy,
      CategoryTheory.SimplicialObject.Homotopy.ToChainHomotopy.hom_eq,
      neg_neg, Preadditive.comp_sum, Preadditive.sum_comp,
      Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    simpa [chainMap, chainFunctor, CategoryTheory.SimplicialObject.Homotopy.whiskerRight] using
      congrArg ((finsuppFunctor R R).map) (simplexCylinder_natural f n i k)
  · rw [(chainPrism R R (structureCylinder F n)).zero i j (by simpa using hij),
      (chainPrism R R (structureCylinder E n)).zero i j (by simpa using hij)]
    simp

private lemma stagePrism_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n : ℕ) (i j : ℤ) :
    ((Homology.Specs.reducedChains R).map (levelMap f n)).f i ≫
      (reducedPrism R R (structureCylinder F n)).hom i j =
    (reducedPrism R R (structureCylinder E n)).hom i j ≫
      ((Homology.Specs.reducedChains R).map (levelMap f (n+1))).f j := by
  apply extendPrism_natural
  intro a b
  cases a <;> cases b <;>
    simp [augmentedPrism]
  exact cylinderPrism_natural R f n _ _

def chainsDiagramMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    chainsDiagram R E ⟶ chainsDiagram R F :=
  NatTrans.ofSequence
    (fun n => regradeMap R n ((Homology.Specs.reducedChains R).map (levelMap f n))) (by
      intro n
      simp only [chainsDiagram, Functor.ofSequence_map_homOfLE_succ]
      apply HomologicalComplex.Hom.ext
      funext i
      exact (stagePrism_natural R f n (i+n) (i+(n+1 : ℕ))).symm)

/-- The ordinary homology of a sequential spectrum is the direct limit in
each integer degree of the regraded stage homology groups. -/
def homology (E : Spectrum.{u}) (k : ℤ) : ModuleCat.{max u v} R :=
  colimit (chainsDiagram R E ⋙ HomologicalComplex.homologyFunctor _ _ k)

def integralHomology (E : Spectrum.{u}) (k : ℤ) : ModuleCat.{u} ℤ := homology ℤ E k

def modTwoHomology (E : Spectrum.{u}) (k : ℤ) : ModuleCat.{u} (ZMod 2) :=
  homology (ZMod 2) E k

/-- The same spectrum assembly taken at the level of chain complexes.
This model supplies the short exact sequence and its connecting map. -/
def assembledChains (E : Spectrum.{u}) : Chains.{u,v} R :=
  colimit (chainsDiagram R E)

def assembledMap {E F : Spectrum.{u}} (f : E ⟶ F) :
    assembledChains R E ⟶ assembledChains R F :=
  colimMap (chainsDiagramMap R f)

open P202Specs.RelativeSingularChains P202Specs.ChainLES

/-- For an embedded stage the reduced singular chain map is monic:
factor the embedding through the subspace carrying its image. -/
lemma reducedChains_map_mono {X Y : TopCat.{u}} (f : X ⟶ Y)
    (hf : Topology.IsEmbedding f) : Mono ((Homology.Specs.reducedChains R).map f) := by
  let P : Pair.{u} := ⟨Y, Set.range f⟩
  let e : X ≅ P.sub := TopCat.isoOfHomeo hf.toHomeomorph
  have h : f = e.hom ≫ P.inclusion := by
    ext x
    exact (hf.toHomeomorph_apply_coe x).symm
  rw [h, Functor.map_comp]
  change Mono ((Homology.Specs.reducedChains R).map e.hom ≫
    inclusion (P202Specs.SingularChains.reducedFunctor R R) P)
  infer_instance

private instance : HasExactColimitsOfShape ℕ (ModuleCat.{max u v} R) := by
  letI : AB5OfSize.{0,0} AddCommGrpCat.{max u v} :=
    AB5OfSize_shrink.{0,0,max u v,max u v} AddCommGrpCat.{max u v}
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (ModuleCat.{max u v} R) AddCommGrpCat.{max u v})

lemma assembledMap_mono {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) :
    Mono (assembledMap R f) := by
  have h : ∀ n, Mono ((chainsDiagramMap R f).app n) := by
    intro n
    apply HomologicalComplex.mono_of_mono_f
    intro i
    have := reducedChains_map_mono R (levelMap f n) (hf n)
    change Mono (((Homology.Specs.reducedChains R).map (levelMap f n)).f (i+n))
    infer_instance
  let : ∀ n, Mono ((chainsDiagramMap R f).app n) := h
  have : Mono (chainsDiagramMap R f) := NatTrans.mono_of_mono_app _
  change Mono ((colim : (ℕ ⥤ Chains.{u,v} R) ⥤ Chains.{u,v} R).map (chainsDiagramMap R f))
  infer_instance

/-- Successive relative layers use the quotient by the embedded subcomplex.
It is the colimit of the degree-shifted singular relative chain complexes,
since colimits preserve the defining cokernels. -/
def relativeChains {E F : Spectrum.{u}} (f : E ⟶ F) : Chains.{u,v} R :=
  cokernel (assembledMap R f)

def relativeHomology {E F : Spectrum.{u}} (f : E ⟶ F) (k : ℤ) :
    ModuleCat.{max u v} R :=
  (relativeChains R f).homology k

def relativeProjection {E F : Spectrum.{u}} (f : E ⟶ F) (k : ℤ) :
    (assembledChains R F).homology k ⟶ relativeHomology R f k :=
  homologyMap (cokernel.π (assembledMap R f)) k

private lemma relativeSequence_shortExact {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) :
    (ShortComplex.cokernelSequence (assembledMap R f)).ShortExact := by
  have := assembledMap_mono R f hf
  refine { exact := ShortComplex.cokernelSequence_exact _, mono_f := ?_, epi_g := ?_ }
  · change Mono (assembledMap R f)
    infer_instance
  · change Epi (cokernel.π (assembledMap R f))
    infer_instance

/-- Positive homological boundary of the exact sequence of assembled chains. -/
def relativeConnecting {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) (k : ℤ) :
    relativeHomology R f k ⟶ (assembledChains R E).homology (k-1) :=
  connecting ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (relativeSequence_shortExact R f hf)) k (k-1) (by change k - 1 + 1 = k; omega)

/-- A CW spectrum with its CW structures relative to the basepoints. Each
structure map carries the suspension of the degree-(k+n) skeleton at
stage (n) into the degree-(k+n+1) skeleton at stage (n+1). -/
structure FilteredCW where
  spectrum : Spectrum.{u}
  hausdorff (n : ℕ) : T2Space (spectrum.stage n)
  cells (n : ℕ) : Topology.RelCWComplex (Set.univ : Set (spectrum.stage n))
    { (spectrum.stage n).point }
  cellular (k : ℤ) (n : ℕ) (t : I) (x : spectrum.stage n) :
    letI := hausdorff n
    letI := hausdorff (n+1)
    letI := cells n
    letI := cells (n+1)
    x ∈ (Topology.RelCWComplex.skeletonLT (Set.univ : Set (spectrum.stage n))
      ((k + n + 1).toNat : ℕ∞)).carrier →
    spectrum.structureMap n (suspMk (spectrum.stage n) t x) ∈
      (Topology.RelCWComplex.skeletonLT (Set.univ : Set (spectrum.stage (n+1)))
        ((k + (n+1 : ℕ) + 1).toNat : ℕ∞)).carrier

def FilteredCW.skel (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) : Set (E.spectrum.stage n) :=
  letI := E.hausdorff n
  letI := E.cells n
  (Topology.RelCWComplex.skeletonLT (Set.univ : Set (E.spectrum.stage n))
    ((k + n + 1).toNat : ℕ∞)).carrier

lemma FilteredCW.skel_mono (E : FilteredCW.{u}) (n : ℕ) : Monotone (fun k => E.skel k n) := by
  intro i j h
  let := E.hausdorff n
  let := E.cells n
  have hle : ((i + n + 1).toNat : ℕ∞) ≤ ((j + n + 1).toNat : ℕ∞) := by
    exact_mod_cast Int.toNat_le_toNat (show i + n + 1 ≤ j + n + 1 by omega)
  exact Topology.RelCWComplex.skeletonLT_mono
    (C := (Set.univ : Set (E.spectrum.stage n))) hle

lemma FilteredCW.point_mem (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    (E.spectrum.stage n).point ∈ E.skel k n := by
  let := E.hausdorff n
  let := E.cells n
  have h := Topology.RelCWComplex.skeletonLT_mono (C := (Set.univ : Set (E.spectrum.stage n)))
    (show 0 ≤ ((k + n + 1).toNat : ℕ∞) from bot_le)
  simp only [Topology.RelCWComplex.skeletonLT_zero_eq_base] at h
  exact h (Set.mem_singleton _)

def FilteredCW.skeletalStage (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) : BasedSpace.{u} :=
  based (E.skel k n) ⟨_, E.point_mem k n⟩

def FilteredCW.skeleton (E : FilteredCW.{u}) (k : ℤ) : Spectrum.{u} where
  stage := E.skeletalStage k
  structureMap n := suspDesc
    ⟨fun p => ⟨E.spectrum.structureMap n (suspMk _ p.1 p.2.val),
        E.cellular k n p.1 p.2.val p.2.property⟩,
      ((E.spectrum.structureMap n).hom.continuous.comp ((continuous_suspMk _).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))).subtype_mk _⟩ (by
      rintro ⟨t, x⟩ h
      apply Subtype.ext
      change E.spectrum.structureMap n (suspMk _ t x.val) = (E.spectrum.stage (n+1)).point
      rw [suspMk_eq_point (h.imp_right (fun h => h.imp_right (congrArg Subtype.val)))]
      exact (E.spectrum.structureMap n).point_eq)

def FilteredCW.skelInclusion (E : FilteredCW.{u}) {i j : ℤ} (h : i ≤ j) :
    E.skeleton i ⟶ E.skeleton j where
  level n := ⟨⟨fun x => ⟨x.val, E.skel_mono n h x.property⟩,
    continuous_subtype_val.subtype_mk _⟩, rfl⟩
  commute _ _ _ := Subtype.ext rfl

lemma FilteredCW.skelInclusion_embedding (E : FilteredCW.{u}) {i j : ℤ} (h : i ≤ j) (n : ℕ) :
    Topology.IsEmbedding ((E.skelInclusion h).level n).hom := by
  apply Topology.IsEmbedding.of_comp (g := Subtype.val)
  · exact continuous_subtype_val.subtype_mk _
  · exact continuous_subtype_val
  · exact Topology.IsEmbedding.subtypeVal

def FilteredCW.layer (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) :=
  relativeHomology R (E.skelInclusion (show k-1 ≤ k by omega)) k

def FilteredCW.boundary (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) :
    E.layer R k ⟶ E.layer R (k-1) :=
  relativeConnecting R (E.skelInclusion (show k-1 ≤ k by omega))
    (E.skelInclusion_embedding _) k ≫
  relativeProjection R (E.skelInclusion (show k-1-1 ≤ k-1 by omega)) (k-1)

namespace Expected

set_option linter.checkUnivs false

private def declarationType {α : Sort w} (_ : α) : Sort w := α

def stageTransition_type := declarationType (@Specs.stageTransition)
def chainsDiagram_type := declarationType (@Specs.chainsDiagram)
def chainsDiagramMap_type := declarationType (@Specs.chainsDiagramMap)
def homology_type := declarationType (@Specs.homology)
def integralHomology_type := declarationType (@Specs.integralHomology)
def modTwoHomology_type := declarationType (@Specs.modTwoHomology)
def assembledChains_type := declarationType (@Specs.assembledChains)
def assembledMap_type := declarationType (@Specs.assembledMap)
def relativeChains_type := declarationType (@Specs.relativeChains)
def relativeHomology_type := declarationType (@Specs.relativeHomology)
def relativeProjection_type := declarationType (@Specs.relativeProjection)
def relativeConnecting_type := declarationType (@Specs.relativeConnecting)
def FilteredCW_type := declarationType (@Specs.FilteredCW)
def FilteredCW_skeleton_type := declarationType (@Specs.FilteredCW.skeleton)
def FilteredCW_skelInclusion_type := declarationType (@Specs.FilteredCW.skelInclusion)
def FilteredCW_layer_type := declarationType (@Specs.FilteredCW.layer)
def FilteredCW_boundary_type := declarationType (@Specs.FilteredCW.boundary)

def stageTransition_value := @Specs.stageTransition
def chainsDiagram_value := @Specs.chainsDiagram
def chainsDiagramMap_value := @Specs.chainsDiagramMap
def homology_value := @Specs.homology
def integralHomology_value := @Specs.integralHomology
def modTwoHomology_value := @Specs.modTwoHomology
def assembledChains_value := @Specs.assembledChains
def assembledMap_value := @Specs.assembledMap
def relativeChains_value := @Specs.relativeChains
def relativeHomology_value := @Specs.relativeHomology
def relativeProjection_value := @Specs.relativeProjection
def relativeConnecting_value := @Specs.relativeConnecting
def FilteredCW_value := @Specs.FilteredCW
def FilteredCW_skeleton_value := @Specs.FilteredCW.skeleton
def FilteredCW_skelInclusion_value := @Specs.FilteredCW.skelInclusion
def FilteredCW_layer_value := @Specs.FilteredCW.layer
def FilteredCW_boundary_value := @Specs.FilteredCW.boundary

end Expected

end JointGeometry.StableChains.Specs
