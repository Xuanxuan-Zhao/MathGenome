import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_StableChains

/-! Ordinary and cellular homology of sequential spectra. -/

noncomputable section

namespace JointGeometry.StableChains

abbrev stageTransition := @Specs.stageTransition
abbrev chainsDiagram := @Specs.chainsDiagram
abbrev chainsDiagramMap := @Specs.chainsDiagramMap
abbrev homology := @Specs.homology
abbrev integralHomology := @Specs.integralHomology
abbrev modTwoHomology := @Specs.modTwoHomology
abbrev assembledChains := @Specs.assembledChains
abbrev assembledMap := @Specs.assembledMap
abbrev relativeChains := @Specs.relativeChains
abbrev relativeHomology := @Specs.relativeHomology
abbrev relativeProjection := @Specs.relativeProjection
abbrev relativeConnecting := @Specs.relativeConnecting
abbrev FilteredCW := @Specs.FilteredCW
abbrev FilteredCW.skeleton := @Specs.FilteredCW.skeleton
abbrev FilteredCW.skelInclusion := @Specs.FilteredCW.skelInclusion
abbrev FilteredCW.layer := @Specs.FilteredCW.layer
abbrev FilteredCW.boundary := @Specs.FilteredCW.boundary

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs (Spectrum)

universe u v

variable (R : Type v) [CommRing R]

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private abbrev Modules := ModuleCat.{max u v} R

private instance : HasExactColimitsOfShape ℕ (Modules.{u,v} R) := by
  let : AB5OfSize.{0,0} AddCommGrpCat.{max u v} :=
    AB5OfSize_shrink.{0,0,max u v,max u v} AddCommGrpCat.{max u v}
  exact HasExactColimitsOfShape.domain_of_functor ℕ
    (forget₂ (Modules.{u,v} R) AddCommGrpCat.{max u v})

private abbrev ev (i : ℤ) := HomologicalComplex.eval (Modules.{u,v} R) (ComplexShape.down ℤ) i

/-- The three consecutive terms at a fixed homological degree, as a short
complex in the category of sequential diagrams of modules. -/
private def stageWindow (D : ℕ ⥤ Specs.Chains.{u,v} R) (i : ℤ) :
    ShortComplex (ℕ ⥤ Modules.{u,v} R) :=
  ShortComplex.mk
    (X₁ := D ⋙ ev R ((ComplexShape.down ℤ).prev i))
    (X₂ := D ⋙ ev R i)
    (X₃ := D ⋙ ev R ((ComplexShape.down ℤ).next i))
    { app n := (D.obj n).d _ _
      naturality _ _ f := (D.map f).comm _ _ }
    { app n := (D.obj n).d _ _
      naturality _ _ f := (D.map f).comm _ _ }
    (by apply NatTrans.ext; funext n; exact (D.obj n).d_comp_d _ _ _)

private def evaluateWindow (D : ℕ ⥤ Specs.Chains.{u,v} R) (i : ℤ) :
    (stageWindow R D i).homology ≅ D ⋙ HomologicalComplex.homologyFunctor _ _ i :=
  NatIso.ofComponents (fun n =>
    ((stageWindow R D i).mapHomologyIso ((evaluation ℕ (Modules.{u,v} R)).obj n)).symm)
    (by
      intro n m f
      have h := ((evaluation ℕ (Modules.{u,v} R)).map f).app_homology (stageWindow R D i)
      change ((evaluation ℕ (Modules.{u,v} R)).map f).app (stageWindow R D i).homology ≫
        ((stageWindow R D i).mapHomologyIso ((evaluation ℕ (Modules.{u,v} R)).obj m)).inv =
        ((stageWindow R D i).mapHomologyIso ((evaluation ℕ (Modules.{u,v} R)).obj n)).inv ≫
          homologyMap (D.map f) i
      rw [h]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      rfl)

private def diffNatTrans (D : ℕ ⥤ Specs.Chains.{u,v} R) (i j : ℤ) :
    D ⋙ ev R i ⟶ D ⋙ ev R j where
  app n := (D.obj n).d i j
  naturality _ _ f := (D.map f).comm _ _

private lemma colimitDifferential (D : ℕ ⥤ Specs.Chains.{u,v} R) (i j : ℤ) :
    (preservesColimitIso (ev R i) D).hom ≫ colimMap (diffNatTrans R D i j) =
    (colimit D).d i j ≫ (preservesColimitIso (ev R j) D).hom := by
  apply (isColimitOfPreserves (ev R i) (colimit.isColimit D)).hom_ext
  intro n
  change (ev R i).map (colimit.ι D n) ≫ _ = _
  rw [ι_preservesColimitIso_hom_assoc, ι_colimMap]
  have h := (colimit.ι D n).comm_assoc i j (preservesColimitIso (ev R j) D).hom
  change _ = (colimit.ι D n).f i ≫ _
  rw [h]
  change (D.obj n).d i j ≫ colimit.ι (D ⋙ ev R j) n =
    (D.obj n).d i j ≫ (ev R j).map (colimit.ι D n) ≫ (preservesColimitIso (ev R j) D).hom
  rw [ι_preservesColimitIso_hom]

private def colimitWindow (D : ℕ ⥤ Specs.Chains.{u,v} R) (i : ℤ) :
    (colimit D).sc i ≅ (stageWindow R D i).map colim :=
  ShortComplex.isoMk
    (preservesColimitIso (ev R _) D) (preservesColimitIso (ev R i) D)
    (preservesColimitIso (ev R _) D)
    (colimitDifferential R D _ _) (colimitDifferential R D _ _)

/-- Filtered colimits of modules commute with homology. This identifies the
chain model used for the relative sequence with the direct-limit definition. -/
def assembledHomologyIso (E : Spectrum.{u}) (i : ℤ) :
    (assembledChains R E).homology i ≅ homology R E i :=
  ShortComplex.homologyMapIso (colimitWindow R (chainsDiagram R E) i) ≪≫
    (stageWindow R (chainsDiagram R E) i).mapHomologyIso colim ≪≫
    colim.mapIso (evaluateWindow R (chainsDiagram R E) i)

private def signIso (n : ℕ) (X : Modules.{u,v} R) : X ≅ X where
  hom := ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 X
  inv := ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 X
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← mul_smul, ← Units.val_mul, Int.units_mul_self]
    simp
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Category.id_comp, ← mul_smul, ← Units.val_mul, Int.units_mul_self]
    simp

/-- Removing the shift signs on the two adjacent differentials leaves the
same cycles modulo boundaries in degree (i+n). -/
def stageHomologyIso (E : Spectrum.{u}) (n : ℕ) (i : ℤ) :
    ((chainsDiagram R E).obj n).homology i ≅
      Homology.Specs.reducedH R (E.stage n).space (i + n) := by
  let C := Specs.stageChains R E n
  let a := i + 1
  let b := i - 1
  have ha : (ComplexShape.down ℤ).prev (i + n) = a + n :=
    (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel (a+n) (i+n) from
      show (i+n) + 1 = a+n by dsimp [a]; omega)
  have hb : (ComplexShape.down ℤ).next (i + n) = b + n :=
    (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel (i+n) (b+n) from
      show (b+n) + 1 = i+n by dsimp [b]; omega)
  have hp : (ComplexShape.down ℤ).prev i = a :=
    (ComplexShape.down ℤ).prev_eq' (show (ComplexShape.down ℤ).Rel a i from rfl)
  have hn : (ComplexShape.down ℤ).next i = b :=
    (ComplexShape.down ℤ).next_eq' (show (ComplexShape.down ℤ).Rel i b from
      show b + 1 = i by dsimp [b]; omega)
  refine (((chainsDiagram R E).obj n).homologyIsoSc' a i b hp hn) ≪≫
    ShortComplex.homologyMapIso ?_ ≪≫ (C.homologyIsoSc' (a+n) (i+n) (b+n) ha hb).symm
  refine ShortComplex.isoMk (signIso R n (C.X (a+n))) (Iso.refl (C.X (i+n)))
    (signIso R n (C.X (b+n))) ?_ ?_
  · change (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (C.X (a+n))) ≫ C.d (a+n) (i+n) =
      (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • C.d (a+n) (i+n)) ≫ 𝟙 (C.X (i+n))
    rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id]
  · change 𝟙 (C.X (i+n)) ≫ C.d (i+n) (b+n) =
      (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • C.d (i+n) (b+n)) ≫
        (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (C.X (b+n)))
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
      ← mul_smul, ← Units.val_mul, Int.units_mul_self, Category.id_comp]
    simp

/-- The transition on ordinary reduced singular homology, written in the
unshifted chain model. The middle arrow takes a suspended cylinder prism
and applies the spectrum structure map. -/
def reducedHomologyDiagram (E : Spectrum.{u}) (i : ℤ) :
    ℕ ⥤ Modules.{u,v} R :=
  Functor.ofSequence
    (X := fun n => Homology.Specs.reducedH R (E.stage n).space (i+n))
    (fun n => (stageHomologyIso R E n i).inv ≫
      homologyMap (stageTransition R E n) i ≫ (stageHomologyIso R E (n+1) i).hom)

def reducedHomologyDiagramIso (E : Spectrum.{u}) (i : ℤ) :
    chainsDiagram R E ⋙ HomologicalComplex.homologyFunctor _ _ i ≅ reducedHomologyDiagram R E i := by
  let φ : chainsDiagram R E ⋙ HomologicalComplex.homologyFunctor _ _ i ⟶
      reducedHomologyDiagram R E i :=
    NatTrans.ofSequence (fun n => (stageHomologyIso R E n i).hom) (by
      intro n
      simp [Specs.chainsDiagram, reducedHomologyDiagram, chainsDiagram])
  have : ∀ n, IsIso (φ.app n) := fun n => (stageHomologyIso R E n i).isIso_hom
  have := NatIso.isIso_of_isIso_app φ
  exact asIso φ

/-- The defining colimit can be stated with the singular homology of the
stage spaces as its objects. -/
def reducedHomologyColimitIso (E : Spectrum.{u}) (i : ℤ) :
    homology R E i ≅ colimit (reducedHomologyDiagram R E i) :=
  colim.mapIso (reducedHomologyDiagramIso R E i)

/-- The relative chain group is assembled from the stagewise quotients
because colimit preserves the cokernel of the map of diagrams. -/
def relativeChainsAssemblyIso {E F : Spectrum.{u}} (f : E ⟶ F) :
    colimit (cokernel (chainsDiagramMap R f)) ≅ relativeChains R f :=
  PreservesCokernel.iso colim (chainsDiagramMap R f)

/-- Projection from the absolute group is killed by the connecting map of
the same relative pair. -/
lemma relativeProjection_connecting {E F : Spectrum.{u}} (f : E ⟶ F)
    (hf : ∀ n, Topology.IsEmbedding (f.level n).hom) (k : ℤ) :
    relativeProjection R f k ≫ relativeConnecting R f hf k = 0 := by
  unfold relativeProjection relativeConnecting Specs.relativeProjection Specs.relativeConnecting
    P202Specs.ChainLES.connecting
  exact ShortComplex.ShortExact.comp_δ
    (S := ShortComplex.cokernelSequence (assembledMap R f)) _ k (k-1) (by
      change k - 1 + 1 = k
      omega)

theorem FilteredCW.boundary_squared (E : FilteredCW.{u}) (k : ℤ) :
    FilteredCW.boundary R E k ≫ FilteredCW.boundary R E (k-1) = 0 := by
  unfold FilteredCW.boundary Specs.FilteredCW.boundary
  rw [Category.assoc, ← Category.assoc (relativeProjection R _ _) _ _,
    relativeProjection_connecting, zero_comp, comp_zero]

end JointGeometry.StableChains
