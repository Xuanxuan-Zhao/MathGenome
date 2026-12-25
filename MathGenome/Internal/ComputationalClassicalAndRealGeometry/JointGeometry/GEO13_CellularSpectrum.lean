import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_AttachingBoundary
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_SphereWedges
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_StableInvariance
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import Batteries.Tactic.OpenPrivate

/-! Stable ordinary homology and its computation from the cellular filtration. -/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs (Spectrum shift)
open JointGeometry.StableChains.Specs (Chains FilteredCW assembledChains assembledMap
  chainsDiagram chainsDiagramMap homology relativeConnecting relativeProjection)
open P202.Homology.CellularDegrees.PositiveComparison

universe u v

namespace JointGeometry.CellularSpectrum

open JointGeometry.CellularSpectrum.Specs

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem stableInvariance : Specs.Expected.stableInvariance.{u,v} :=
  StableInvariance.stableInvariance

theorem sphereWedgeHomology : Specs.Expected.sphereWedgeHomology.{u,v} :=
  SphereWedges.sphereWedgeHomology

/-- The individual shifted sphere has no homology outside its cell degree. -/
theorem sphereHomologyVanishing (R : Type v) [CommRing R] (k q : ℤ) (h : q ≠ k) :
    IsZero (homology R (shift k StableExact.Specs.sphereSpectrum.{u}) q) :=
  SphereWedges.sphereHomologyVanishing R k q h

theorem stageCellularAssembly : Specs.Expected.stageCellularAssembly.{u,v} :=
  AttachingBoundary.stageCellularAssembly

theorem coefficientChange : Specs.Expected.coefficientChange.{u} :=
  CoefficientChange.coefficientChange

open private CoefficientChange.stagePresentation CoefficientChange.layerVanishing
  homologyColimitIso isIso_colimMap_of_eventually_isIso colimit_isZero_of_eventually_isZero
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_CoefficientChange
open private regrade_quasiIsoAt from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_StableInvariance
open private skeletalRelativeShortExact differential_pred
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CellularSpectrum_AttachingBoundary

theorem stagePresentation : Specs.Expected.stagePresentation.{u} :=
  CoefficientChange.stagePresentation

theorem layerVanishing : Specs.Expected.layerVanishing.{u,v} :=
  CoefficientChange.layerVanishing

theorem stageDegreeFormula : Specs.Expected.stageDegreeFormula.{u,v} := by
  intro R _ E n A
  let := A.cw
  exact P202.Homology.CellularDegrees.geometricBoundaryFormula (E.spectrum.stage n) R R

open private stageWindow evaluateWindow colimitWindow ev
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains

@[reassoc] private lemma ι_homologyColimitIso (R : Type v) [CommRing R]
    (D : ℕ ⥤ Chains.{u,v} R) (q : ℤ) (n : ℕ) :
    colimit.ι (D ⋙ homologyFunctor _ _ q) n ≫ (homologyColimitIso R D q).hom =
      homologyMap (colimit.ι D n) q := by
  let S := stageWindow R D q
  let evalN := (evaluation ℕ (ModuleCat.{max u v} R)).obj n
  let τ : evalN ⟶ colim :=
    { app := fun F => colimit.ι F n
      naturality := fun _ _ f => (ι_colimMap f n).symm }
  let W := colimitWindow R D q
  have e : S.mapNatTrans τ =
      (shortComplexFunctor _ _ q).map (colimit.ι D n) ≫ W.hom := by
    apply ShortComplex.hom_ext
    · exact (ι_preservesColimitIso_hom (ev R ((ComplexShape.down ℤ).prev q)) D n).symm
    · exact (ι_preservesColimitIso_hom (ev R q) D n).symm
    · exact (ι_preservesColimitIso_hom (ev R ((ComplexShape.down ℤ).next q)) D n).symm
  change _ ≫ (colim.mapIso (evaluateWindow R D q)).inv ≫
    (S.mapHomologyIso colim).inv ≫ (ShortComplex.homologyMapIso W).inv = _
  rw [show (colim.mapIso (evaluateWindow R D q)).inv =
    colimMap (evaluateWindow R D q).inv from rfl, ι_colimMap_assoc]
  change (S.mapHomologyIso evalN).hom ≫
    (τ.app S.homology ≫ (S.mapHomologyIso colim).inv ≫ (ShortComplex.homologyMapIso W).inv) = _
  rw [τ.app_homology, e, ShortComplex.homologyMap_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  change homologyMap (colimit.ι D n) q ≫ (ShortComplex.homologyMapIso W).hom ≫
    (ShortComplex.homologyMapIso W).inv = _
  calc
    _ = homologyMap (colimit.ι D n) q ≫ 𝟙 _ :=
      congrArg (homologyMap (colimit.ι D n) q ≫ ·) (ShortComplex.homologyMapIso W).hom_inv_id
    _ = _ := Category.comp_id _

private lemma stageRelativeToAssembly_eq (R : Type v) [CommRing R] {E F : Spectrum.{u}}
    (f : E ⟶ F) (n : ℕ) :
    (PreservesCokernel.iso ((evaluation ℕ (Chains.{u,v} R)).obj n)
      (chainsDiagramMap R f)).hom ≫ stageRelativeToAssembly R f n =
    colimit.ι (cokernel (chainsDiagramMap R f)) n ≫
      (JointGeometry.StableChains.relativeChainsAssemblyIso R f).hom := by
  let g := chainsDiagramMap R f
  let evn := (evaluation ℕ (Chains.{u,v} R)).obj n
  apply (cancel_epi (evn.map (cokernel.π g))).mp
  rw [PreservesCokernel.π_iso_hom_assoc]
  change cokernel.π (g.app n) ≫ stageRelativeToAssembly R f n =
    (cokernel.π g).app n ≫ colimit.ι (cokernel g) n ≫
      (PreservesCokernel.iso colim g).hom
  rw [← ι_colimMap_assoc]
  change _ = colimit.ι _ n ≫ colim.map (cokernel.π g) ≫ (PreservesCokernel.iso colim g).hom
  rw [PreservesCokernel.π_iso_hom]
  exact cokernel.π_desc _ _ _

theorem layerAssembly : Specs.Expected.layerAssembly.{u,v} := by
  intro R _ E k
  dsimp only
  let f := E.skelInclusion (show k - 1 ≤ k by omega)
  let g := chainsDiagramMap R f
  let ec := JointGeometry.StableChains.relativeChainsAssemblyIso R f
  refine ⟨homologyColimitIso R (cokernel g) k ≪≫ homologyMapIso ec k, fun n => ⟨?_, ?_⟩⟩
  · exact homologyMapIso
      (PreservesCokernel.iso ((evaluation ℕ (Chains.{u,v} R)).obj n) g) k
  · change colimit.ι (cokernel g ⋙ homologyFunctor _ _ k) n ≫
      (homologyColimitIso R (cokernel g) k).hom ≫ homologyMap ec.hom k =
      homologyMap (PreservesCokernel.iso ((evaluation ℕ (Chains.{u,v} R)).obj n) g).hom k ≫
        homologyMap (stageRelativeToAssembly R f n) k
    rw [← Category.assoc, ι_homologyColimitIso, ← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun p => homologyMap p k) (stageRelativeToAssembly_eq R f n).symm

private lemma reducedSkeletalMap_isIso (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (q k : ℤ) (hk : q + 1 ≤ k) (n : ℕ) (hn : 0 < q + n) :
    IsIso ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (q+n)).map
      (TopCat.ofHom ((skeletonToSpectrum E k).level n).hom)) := by
  obtain ⟨A⟩ := stagePresentation E n
  let := A.cw
  let X := E.spectrum.stage n
  let d := (k+n).toNat
  have hd : (d : ℤ) - n = k := by dsimp [d]; omega
  have he := A.skeletal d
  rw [hd] at he
  let e : (E.skeletalStage k n).space ≅ P202Specs.CellularChains.skeletalSpace X (d + 1) :=
    TopCat.isoOfHomeo (Homeomorph.setCongr he.symm)
  let g := P202Specs.CellularComparison.skeletonToSpace X (d+1)
  let f : (E.skeletalStage k n).space ⟶ X.space := TopCat.ofHom ((skeletonToSpectrum E k).level n).hom
  have hf : f = e.hom ≫ g := by ext z; rfl
  let l := (q + n - 1).toNat
  have hl : ((l+1 : ℕ) : ℤ) = q + n := by dsimp [l]; omega
  have hm : l + 1 + 2 ≤ d + 1 := by dsimp [d,l]; omega
  have hg : IsIso ((JointGeometry.Homology.Specs.homologyFunctor R (q+n)).map g) := by
    rw [← hl]
    exact P202.Homology.CellularComparison.skeletalStabilization X R R (l+1) (d+1) hm
  have hfo : IsIso ((JointGeometry.Homology.Specs.homologyFunctor R (q+n)).map f) := by
    rw [hf, Functor.map_comp]
    infer_instance
  have hsource : IsIso (homologyMap (reducedToOrdinary R R (E.skeletalStage k n).space) (q+n)) := by
    rw [← hl]
    exact reducedToOrdinary_homology_isIso R R _ l
  have htarget : IsIso (homologyMap (reducedToOrdinary R R X.space) (q+n)) := by
    rw [← hl]
    exact reducedToOrdinary_homology_isIso R R _ l
  have eq := reducedToOrdinary_homology_natural R R f (q+n)
  have : IsIso ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (q+n)).map f ≫
      homologyMap (reducedToOrdinary R R X.space) (q+n)) := eq.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (q+n)).map f)
    (homologyMap (reducedToOrdinary R R X.space) (q+n))

theorem skeletalStabilization : Specs.Expected.skeletalStabilization.{u,v} := by
  intro R _ E q k hk
  unfold inducedHomology
  apply isIso_colimMap_of_eventually_isIso _ (1-q).toNat
  intro n hn
  let f := TopCat.ofHom ((skeletonToSpectrum E k).level n).hom
  have hr := reducedSkeletalMap_isIso R E q k hk n (by omega)
  have hf : QuasiIsoAt ((JointGeometry.Homology.Specs.reducedChains R).map f) (q+n) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).mpr hr
  exact (quasiIsoAt_iff_isIso_homologyMap _ _).mp (regrade_quasiIsoAt R n _ q hf)

private lemma isZero_skeletalAbove (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k q : ℤ) (h : k < q) :
    IsZero ((assembledChains R (E.skeleton k)).homology q) := by
  apply (homologyColimitIso R (chainsDiagram R (E.skeleton k)) q).isZero_iff.mp
  apply colimit_isZero_of_eventually_isZero _ (max (1-q).toNat (-k).toNat)
  intro n hn
  have hn1 := (le_max_left (1-q).toNat (-k).toNat).trans hn
  have hn2 := (le_max_right (1-q).toNat (-k).toNat).trans hn
  obtain ⟨A⟩ := stagePresentation E n
  let := A.cw
  let X := E.spectrum.stage n
  let d := (k+n).toNat
  have hd : (d : ℤ) - n = k := by dsimp [d]; omega
  have he := A.skeletal d
  rw [hd] at he
  let e : (E.skeletalStage k n).space ≅ P202Specs.CellularChains.skeletalSpace X (d+1) :=
    TopCat.isoOfHomeo (Homeomorph.setCongr he.symm)
  apply (JointGeometry.StableChains.stageHomologyIso R (E.skeleton k) n q).isZero_iff.mpr
  apply ((JointGeometry.Homology.Specs.reducedHomologyFunctor R (q+n)).mapIso e).isZero_iff.mpr
  let m := (q+n-1).toNat
  have hm : ((m+1 : ℕ) : ℤ) = q+n := by dsimp [m]; omega
  rw [← hm]
  let Y := P202Specs.CellularChains.skeletalSpace X (d+1)
  have hcompare := reducedToOrdinary_homology_isIso R R Y m
  apply (asIso (homologyMap (reducedToOrdinary R R Y) ((m+1 : ℕ) : ℤ))).isZero_iff.mpr
  exact P202.Homology.CellularComparison.skeletalVanishing X R R (d+1) (m+1) (by
    dsimp [d,m]; omega)

private lemma homologyColimitIso_natural (R : Type v) [CommRing R]
    {D D' : ℕ ⥤ Chains.{u,v} R} (α : D ⟶ D') (q : ℤ) :
    colimMap (Functor.whiskerRight α (homologyFunctor _ _ q)) ≫ (homologyColimitIso R D' q).hom =
      (homologyColimitIso R D q).hom ≫ homologyMap (colimMap α) q := by
  apply colimit.hom_ext
  intro n
  rw [ι_colimMap_assoc, ι_homologyColimitIso_assoc]
  change homologyMap (α.app n) q ≫ (colimit.ι (D' ⋙ homologyFunctor _ _ q) n ≫ _) =
    homologyMap (colimit.ι D n) q ≫ homologyMap (colimMap α) q
  rw [ι_homologyColimitIso, ← homologyMap_comp, ← homologyMap_comp, ι_colimMap]

open private cokernel_isColimit_congr from
  MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison

/-- Compute cellular homology using the skeletal inclusions in the three relevant degrees. -/
private def cellularFiniteComparison (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (a : ℤ) : (cellularComplex R E).homology (a-1) ≅
      (assembledChains R (E.skeleton a)).homology (a-1) := by
  let C := cellularComplex R E
  let q := a-1
  let b := q-1
  have ha : (ComplexShape.down ℤ).prev q = a :=
    (ComplexShape.down ℤ).prev_eq' (by change q+1=a; dsimp [q]; omega)
  have hb : (ComplexShape.down ℤ).next q = b :=
    (ComplexShape.down ℤ).next_eq' (by change b+1=q; dsimp [b]; omega)
  let fa := E.skelInclusion (show a - 1 ≤ a by omega)
  let fq := E.skelInclusion (show q - 1 ≤ q by omega)
  let fb := E.skelInclusion (show b - 1 ≤ b by omega)
  let Sa := skeletalRelativeShortExact R E a
  let Sq := skeletalRelativeShortExact R E q
  let Sb := skeletalRelativeShortExact R E b
  let pq := relativeProjection R fq q
  let pb := relativeProjection R fb b
  let δq := relativeConnecting R fq (E.skelInclusion_embedding _) q
  let δa := relativeConnecting R fa (E.skelInclusion_embedding _) a
  have hsq := Sq.homology_exact₃ q b (by change b+1=q; dsimp [b]; omega)
  have hpq : Mono pq :=
    (Sq.homology_exact₂ q).mono_g ((isZero_skeletalAbove R E b q (by dsimp [b]; omega)).eq_zero_of_src _)
  have hpb : Mono pb :=
    (Sb.homology_exact₂ b).mono_g ((isZero_skeletalAbove R E (b-1) b (by omega)).eq_zero_of_src _)
  let T := C.sc' a q b
  have hg : T.g = δq ≫ pb := differential_pred R E q
  have hp : pq ≫ T.g = 0 := by
    rw [hg, ← Category.assoc]
    change (relativeProjection R fq q ≫ relativeConnecting R fq (E.skelInclusion_embedding _) q) ≫ pb = 0
    rw [JointGeometry.StableChains.relativeProjection_connecting, zero_comp]
  have hex : (ShortComplex.mk pq T.g hp).Exact := by
    apply (ShortComplex.moduleCat_exact_iff _).mpr
    intro y hy
    change T.g y = 0 at hy
    rw [hg] at hy
    have hδ : δq y = 0 := (ModuleCat.mono_iff_injective pb).mp hpb (by
      change pb (δq y) = 0 at hy
      simpa only [map_zero] using hy)
    exact (ShortComplex.moduleCat_exact_iff _).mp hsq y hδ
  let IK := hex.fIsKernel
  have he : δa ≫ pq = T.f := (differential_pred R E a).symm
  let up := homologyMap (assembledMap R fa) q
  have hδup : δa ≫ up = 0 := Sa.δ_comp a q (by change q+1=a; dsimp [q]; omega)
  have hδex : (ShortComplex.mk δa up hδup).Exact :=
    Sa.homology_exact₁ a q (by change q+1=a; dsimp [q]; omega)
  have hup : Epi up :=
    (Sa.homology_exact₂ q).epi_f ((layerVanishing R E a q
      (by dsimp [q]; omega)).eq_zero_of_tgt _)
  have hLift : IK.lift (KernelFork.ofι T.f T.zero) = δa := by
    apply (cancel_mono pq).mp
    exact (IK.fac (KernelFork.ofι T.f T.zero) WalkingParallelPair.zero).trans he.symm
  let data : T.LeftHomologyData :=
    { K := (assembledChains R (E.skeleton q)).homology q
      H := (assembledChains R (E.skeleton a)).homology q
      i := pq
      π := up
      wi := hp
      hi := IK
      wπ := hLift.symm ▸ hδup
      hπ := cokernel_isColimit_congr R hLift _ _ hδup hδex.gIsCokernel }
  exact C.homologyIsoSc' a q b ha hb ≪≫ data.homologyIso

theorem cellularComparison : Specs.Expected.cellularComparison.{u,v} := by
  intro R _ E _ q
  let f := skeletonToSpectrum E (q+1)
  let α := chainsDiagramMap R f
  have hf : IsIso (colimMap (Functor.whiskerRight α (homologyFunctor _ _ q))) :=
    skeletalStabilization R E q (q+1) le_rfl
  have hmap : IsIso (homologyMap (assembledMap R f) q) := by
    have eq := homologyColimitIso_natural R α q
    have : IsIso ((homologyColimitIso R (chainsDiagram R (E.skeleton (q+1))) q).hom ≫
        homologyMap (assembledMap R f) q) := eq ▸ inferInstance
    exact IsIso.of_isIso_comp_left (homologyColimitIso R (chainsDiagram R (E.skeleton (q+1))) q).hom _
  have hdegree : q+1-1=q := by omega
  let ec := cellularFiniteComparison R E (q+1)
  let h := fun i => (cellularComplex R E).homology i
  let hs := fun i => (assembledChains R (E.skeleton (q+1))).homology i
  let fin : h q ≅ hs q := eqToIso (congrArg h hdegree.symm) ≪≫ ec ≪≫
    eqToIso (congrArg hs hdegree)
  exact ⟨fin ≪≫ asIso (homologyMap (assembledMap R f) q) ≪≫
    (homologyColimitIso R (chainsDiagram R E.spectrum) q).symm⟩

end JointGeometry.CellularSpectrum
