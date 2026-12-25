import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_CellularSpectrum_AttachingBoundary
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularDegrees
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.ChainLongExactSequence
import Batteries.Tactic.OpenPrivate

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open JointGeometry.Spectra.Specs

universe u v

namespace JointGeometry.CellularSpectrum.AttachingBoundary

open JointGeometry.CellularSpectrum.Specs
open JointGeometry.StableChains.Specs (Chains chainsDiagramMap assembledMap
  relativeChains FilteredCW chainsDiagram)
open P202.Homology.CellularDegrees.PositiveComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

open JointGeometry.StableChains.Specs (regrade regradeMap)
open private signIso from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_StableChains

private def regradeWindowIso (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (a q b : ℤ) :
    (regrade R n K).sc' a q b ≅ K.sc' (a+n) (q+n) (b+n) :=
ShortComplex.isoMk (signIso R n (K.X (a+n))) (Iso.refl _) (signIso R n (K.X (b+n)))
      (by
        change (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (a+n))) ≫ K.d (a+n) (q+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (a+n) (q+n)) ≫ 𝟙 (K.X (q+n))
        rw [Preadditive.zsmul_comp, Category.id_comp, Category.comp_id])
      (by
        change 𝟙 _ ≫ K.d (q+n) (b+n) =
          (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • K.d (q+n) (b+n)) ≫
            (((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • 𝟙 (K.X (b+n)))
        rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.comp_id,
          ← mul_smul, ← Units.val_mul, Int.units_mul_self, Category.id_comp]
        simp)

/-- The homology window of a regraded complex, with the identity in its middle term. -/
private def regradeSCIso (R : Type v) [CommRing R] (n : ℕ) (K : Chains.{u,v} R) (q : ℤ) :
    (regrade R n K).sc q ≅ K.sc (q+n) := by
  have h₁ : (ComplexShape.down ℤ).prev q = q+1 := (ComplexShape.down ℤ).prev_eq' rfl
  have h₂ : (ComplexShape.down ℤ).next q = q-1 :=
    (ComplexShape.down ℤ).next_eq' (by change q-1+1=q; omega)
  have h₃ : (ComplexShape.down ℤ).prev (q+n) = q+1+n :=
    (ComplexShape.down ℤ).prev_eq' (by change q+n+1=q+1+n; omega)
  have h₄ : (ComplexShape.down ℤ).next (q+n) = q-1+n :=
    (ComplexShape.down ℤ).next_eq' (by change q-1+n+1=q+n; omega)
  exact (regrade R n K).isoSc' _ _ _ h₁ h₂ ≪≫ regradeWindowIso R n K _ _ _ ≪≫
    (K.isoSc' _ _ _ h₃ h₄).symm

private abbrev regradeHIso (R : Type v) [CommRing R] (n : ℕ) (K : Chains.{u,v} R) (q : ℤ) :=
  ShortComplex.homologyMapIso (regradeSCIso R n K q)

private lemma regradeSCIso_middle (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (q : ℤ) :
    (regradeSCIso R n K q).hom.τ₂ = 𝟙 (K.X (q+n)) := by
  change (𝟙 (K.X (q+n)) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp

private lemma regradeHIso_natural (R : Type v) [CommRing R] (n : ℕ)
    {K L : Chains.{u,v} R} (f : K ⟶ L) (q : ℤ) :
    homologyMap (regradeMap R n f) q ≫ (regradeHIso R n L q).hom =
      (regradeHIso R n K q).hom ≫ homologyMap f (q+n) := by
  apply (cancel_epi ((regrade R n K).homologyπ q)).mp
  let F := shortComplexFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) q
  let G := shortComplexFunctor (ModuleCat.{max u v} R) (ComplexShape.down ℤ) (q+n)
  change (F.obj (regrade R n K)).homologyπ ≫
      ShortComplex.homologyMap (F.map (regradeMap R n f)) ≫
      ShortComplex.homologyMap (regradeSCIso R n L q).hom =
    (F.obj (regrade R n K)).homologyπ ≫ ShortComplex.homologyMap (regradeSCIso R n K q).hom ≫
      ShortComplex.homologyMap (G.map f)
  simp only [ShortComplex.homologyπ_naturality_assoc, ShortComplex.homologyπ_naturality]
  simp only [← Category.assoc]
  apply congrArg (fun m => m ≫ (L.sc (q+n)).homologyπ)
  apply (cancel_mono ((G.obj L).iCycles)).mp
  have hF := ShortComplex.cyclesMap_i (F.map (regradeMap R n f))
  have hG := ShortComplex.cyclesMap_i (G.map f)
  have hK := ShortComplex.cyclesMap_i (regradeSCIso R n K q).hom
  have hL := ShortComplex.cyclesMap_i (regradeSCIso R n L q).hom
  change ((ShortComplex.cyclesMap (F.map (regradeMap R n f))) ≫
      ShortComplex.cyclesMap (regradeSCIso R n L q).hom) ≫ (G.obj L).iCycles =
    (ShortComplex.cyclesMap (regradeSCIso R n K q).hom ≫
      ShortComplex.cyclesMap (G.map f)) ≫ (G.obj L).iCycles
  rw [Category.assoc, Category.assoc, hG, ← Category.assoc _ (G.obj K).iCycles,
    hK, hL, ← Category.assoc _ (F.obj (regrade R n L)).iCycles, hF,
    regradeSCIso_middle, regradeSCIso_middle]
  change ((F.obj (regrade R n K)).iCycles ≫ f.f (q+n)) ≫ 𝟙 _ =
    ((F.obj (regrade R n K)).iCycles ≫ 𝟙 _) ≫ f.f (q+n)
  simp

private def regradeFunctor (R : Type v) [CommRing R] (n : ℕ) : Chains.{u,v} R ⥤ Chains.{u,v} R where
  obj := regrade R n
  map := regradeMap R n

private instance (R : Type v) [CommRing R] (n : ℕ) :
    (regradeFunctor.{u,v} R n).Additive where
  map_add := rfl

private lemma regradeHIso_cycle (R : Type v) [CommRing R] (n : ℕ)
    (K : Chains.{u,v} R) (q : ℤ) (z : K.X (q+n))
    (hr : (regrade R n K).d q (q-1) z = 0)
    (h : K.d (q+n) (q-1+n) z = 0) :
    (regradeHIso R n K q).hom
      ((regrade R n K).homologyπ q ((regrade R n K).cyclesMk z (q-1)
        ((ComplexShape.down ℤ).next_eq' (by change q-1+1=q; omega)) hr)) =
    K.homologyπ (q+n) (K.cyclesMk z (q-1+n)
      ((ComplexShape.down ℤ).next_eq' (by change q-1+n+1=q+n; omega)) h) := by
  let L := regrade R n K
  let s := regradeSCIso R n K q
  let x := L.cyclesMk z (q-1) ((ComplexShape.down ℤ).next_eq'
    (by change q-1+1=q; omega)) hr
  let y := K.cyclesMk z (q-1+n) ((ComplexShape.down ℤ).next_eq'
    (by change q-1+n+1=q+n; omega)) h
  have hx : L.iCycles q x = z :=
    i_cyclesMk L z (q-1) _ hr
  have hy : K.iCycles (q+n) y = z :=
    i_cyclesMk K z (q-1+n) _ h
  have hc : ShortComplex.cyclesMap s.hom x = y := by
    apply (ModuleCat.mono_iff_injective (K.iCycles (q+n))).mp inferInstance
    have e := ShortComplex.cyclesMap_i s.hom
    change ShortComplex.cyclesMap s.hom ≫ K.iCycles (q+n) =
      L.iCycles q ≫ s.hom.τ₂ at e
    have e' : ShortComplex.cyclesMap s.hom ≫ K.iCycles (q+n) = L.iCycles q := by
      rw [e]
      change L.iCycles q ≫ (regradeSCIso R n K q).hom.τ₂ = _
      rw [regradeSCIso_middle]
      exact Category.comp_id _
    exact (congrArg (fun (f : L.cycles q ⟶ K.X (q+n)) => f x) e').trans (hx.trans hy.symm)
  have e := ShortComplex.homologyπ_naturality s.hom
  change (regradeHIso R n K q).hom (L.homologyπ q x) = K.homologyπ (q+n) y
  exact (congrArg (fun f => f x) e).trans (congrArg (K.homologyπ (q+n)) hc)

private theorem regradeConnecting (R : Type v) [CommRing R] (n : ℕ)
    (S : ShortComplex (Chains.{u,v} R)) (hS : S.ShortExact) (q : ℤ) :
    let T := S.map (regradeFunctor R n)
    let hT : T.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
      (fun i => (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS (i+n))
    hT.δ q (q-1) (by change q-1+1=q; omega) ≫ (regradeHIso R n S.X₁ (q-1)).hom =
      ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) •
        ((regradeHIso R n S.X₃ q).hom ≫ hS.δ (q+n) (q-1+n)
          (by change q-1+n+1=q+n; omega)) := by
  dsimp only
  let T := S.map (regradeFunctor R n)
  let hT : T.ShortExact := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
    (fun i => (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS (i+n))
  let c : ℤ := ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ)
  have hcs : c * c = 1 := by
    dsimp [c]
    rw [← Units.val_mul, Int.units_mul_self]
    rfl
  have hc {M : Type (max u v)} [AddCommGroup M] (x : M) (h : c • x = 0) : x = 0 := by
    have e := congrArg (c • ·) h
    simpa only [smul_smul, hcs, one_smul, smul_zero] using e
  have hi : (ComplexShape.down ℤ).Rel q (q-1) := by change q-1+1=q; omega
  have hri : (ComplexShape.down ℤ).Rel (q+n) (q-1+n) := by change q-1+n+1=q+n; omega
  have hj : (ComplexShape.down ℤ).Rel (q-1) (q-1-1) := by change q-1-1+1=q-1; omega
  have hrj : (ComplexShape.down ℤ).Rel (q-1+n) (q-1-1+n) := by
    change q-1-1+n+1=q-1+n; omega
  change hT.δ q (q-1) hi ≫ _ = c • (_ ≫ hS.δ (q+n) (q-1+n) hri)
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (T.X₃.homologyπ q)).mp inferInstance a
  let x := T.X₃.iCycles q z
  have hz : T.X₃.d q (q-1) x = 0 :=
    congrArg (fun f => f z) (T.X₃.iCycles_d q (q-1))
  have xx : T.X₃.cyclesMk x (q-1) ((ComplexShape.down ℤ).next_eq' hi) hz = z :=
    (ModuleCat.mono_iff_injective (T.X₃.iCycles q)).mp inferInstance
      (i_cyclesMk T.X₃ x (q-1) _ hz)
  rw [← xx]
  have hz' : S.X₃.d (q+n) (q-1+n) x = 0 := by
    apply hc
    exact hz
  let hSd := (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hS
  obtain ⟨y, hy, w, ⟨hw, hwc⟩, _⟩ :=
    (P202.ChainLES.module_lift S hSd).1 (q+n) (q-1+n) hri x hz'
  change ↑(S.X₁.X (q-1+n)) at w
  change S.f.f (q-1+n) w = S.X₂.d (q+n) (q-1+n) y at hw
  have hwc₀ : S.X₁.d (q-1+n) (q-1-1+n) w = 0 := hwc _
  have hwr : T.f.f (q-1) (c • w) = T.X₂.d q (q-1) y := by
    change S.f.f (q-1+n) (c • w) = c • S.X₂.d (q+n) (q-1+n) y
    rw [map_zsmul, hw]
  have hwc' : T.X₁.d (q-1) (q-1-1) (c • w) = 0 := by
    change c • S.X₁.d (q-1+n) (q-1-1+n) (c • w) = 0
    rw [map_zsmul, hwc₀, smul_zero, smul_zero]
  have hzπ := regradeHIso_cycle R n S.X₃ q x hz hz'
  have hwπ := regradeHIso_cycle R n S.X₁ (q-1) (c • w) hwc'
    (by rw [map_zsmul, hwc₀, smul_zero])
  change (regradeHIso R n S.X₁ (q-1)).hom
      (hT.δ q (q-1) hi (T.X₃.homologyπ q
        (T.X₃.cyclesMk x (q-1) ((ComplexShape.down ℤ).next_eq' hi) hz))) =
    c • hS.δ (q+n) (q-1+n) hri
      ((regradeHIso R n S.X₃ q).hom (T.X₃.homologyπ q
        (T.X₃.cyclesMk x (q-1) ((ComplexShape.down ℤ).next_eq' hi) hz)))
  have hTL := hT.δ_apply _ _ hi _ hz y hy _ hwr (q-1-1)
    ((ComplexShape.down ℤ).next_eq' hj)
  have hSL := hS.δ_apply _ _ hri _ hz' y hy w hw (q-1-1+n)
    ((ComplexShape.down ℤ).next_eq' hrj)
  change hT.δ q (q-1) hi (T.X₃.homologyπ q
      (T.X₃.cyclesMk x (q-1) ((ComplexShape.down ℤ).next_eq' hi) hz)) =
    T.X₁.homologyπ (q-1) (T.X₁.cyclesMk (c • w) (q-1-1)
      ((ComplexShape.down ℤ).next_eq' hj) hwc') at hTL
  change hS.δ (q+n) (q-1+n) hri (S.X₃.homologyπ (q+n)
      (S.X₃.cyclesMk x (q-1+n) ((ComplexShape.down ℤ).next_eq' hri) hz')) =
    S.X₁.homologyπ (q-1+n) (S.X₁.cyclesMk w (q-1-1+n)
      ((ComplexShape.down ℤ).next_eq' hrj) hwc₀) at hSL
  have hleft := (congrArg (regradeHIso R n S.X₁ (q-1)).hom hTL).trans hwπ
  have hright :=
    (congrArg (fun z => c • hS.δ (q+n) (q-1+n) hri z) hzπ).trans
      (congrArg (c • ·) hSL)
  refine hleft.trans (Eq.trans ?_ hright.symm)
  let z₁ : S.X₁.cycles (q-1+n) := S.X₁.cyclesMk (c • w) (q-1-1+n)
    ((ComplexShape.down ℤ).next_eq' hrj) (by
      exact (map_zsmul (S.X₁.d (q-1+n) (q-1-1+n)).hom c w).trans
        ((congrArg (c • ·) hwc₀).trans (smul_zero _)))
  let z₂ : S.X₁.cycles (q-1+n) := S.X₁.cyclesMk w (q-1-1+n) ((ComplexShape.down ℤ).next_eq' hrj) hwc₀
  change S.X₁.homologyπ (q-1+n) z₁ = c • S.X₁.homologyπ (q-1+n) z₂
  have he : z₁ = c • z₂ := by
    apply (ModuleCat.mono_iff_injective (S.X₁.iCycles (q-1+n))).mp inferInstance
    exact (i_cyclesMk S.X₁ (c • w) _ _ _).trans
      (((map_zsmul (S.X₁.iCycles (q-1+n)).hom c z₂).trans
        (congrArg (c • ·) (i_cyclesMk S.X₁ w _ _ hwc₀))).symm)
  exact (congrArg (S.X₁.homologyπ (q-1+n)) he).trans (map_zsmul _ _ _)


private def regradeCokernelIso (R : Type v) [CommRing R] (n : ℕ)
    {K L : Chains.{u,v} R} (f : K ⟶ L) [Mono f] :
    cokernel (regradeMap R n f) ≅ regrade R n (cokernel f) := by
  have hz : regradeMap R n f ≫ regradeMap R n (cokernel.π f) = 0 := by
    apply HomologicalComplex.Hom.ext
    funext i
    exact congrArg (fun (g : K ⟶ cokernel f) => g.f (i+n)) (cokernel.condition f)
  let S := ShortComplex.mk (regradeMap R n f) (regradeMap R n (cokernel.π f)) hz
  have hp : (ShortComplex.cokernelSequence f).ShortExact :=
    { exact := ShortComplex.cokernelSequence_exact f
      mono_f := by change Mono f; infer_instance }
  have hs : S.ShortExact := by
    apply (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mpr
    intro i
    exact ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp hp) (i+n)
  exact (colimit.isColimit _).coconePointUniqueUpToIso hs.gIsCokernel

open P202Specs.RelativeSingularChains (Pair)
open P202Specs.CellularChains (skeletalPair lowerHomeomorph)
open P202.Cellular (CWStructure)
open JointGeometry.Homology.Specs (reducedChains)

open P202Specs.RelativeSingularChains (projection ordinaryDegreeIso reducedDegreeIso) in
open JointGeometry.Homology.Specs (chains) in
/-- Ordinary and reduced relative chains give the same quotient map after
removing the augmentation. -/
private theorem relativeComparison_projection (R : Type v) [CommRing R] (P : Pair.{u}) :
    projection (reducedChains R) P ≫ (P202.GoodPairQuotient.relativeComparison R P).hom =
      reducedToOrdinary R R P.space ≫ projection (chains R) P := by
  apply HomologicalComplex.Hom.ext
  funext i
  cases i with
  | negSucc i =>
    exact ((P202.RelativeSingularChains.ordinary_negative R R P _ (by omega)).1).eq_of_tgt _ _
  | ofNat j =>
    let e := P202.GoodPairQuotient.relativeComparison R P
    let er := reducedDegreeIso R R P j
    let eo := ordinaryDegreeIso R R P j
    apply (cancel_mono eo.hom).mp
    change (projection (reducedChains R) P).f (j : ℤ) ≫ e.hom.f (j : ℤ) ≫ eo.hom =
      ((reducedToOrdinary R R P.space).f (j : ℤ) ≫
        (projection (chains R) P).f (j : ℤ)) ≫ eo.hom
    have he : e.hom.f (j : ℤ) ≫ eo.hom = er.hom :=
      P202.GoodPairQuotient.relativeComparison_coordinates R P j
    rw [he, Category.assoc, P202.RelativeSingularChains.ordinary_degree,
      P202.RelativeSingularChains.reduced_degree, reducedToOrdinary_f]
    simp

private def stagedPair (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n) : Pair.{u} :=
  letI := A.cw
  skeletalPair (E.spectrum.stage n) (k+n).toNat

private def stageTopIso (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n)
    (hk : 0 ≤ k+n) : (E.skeletalStage k n).space ≅ (stagedPair E k n A).space := by
  let d := (k+n).toNat
  have h : (d : ℤ) - n = k := by dsimp [d]; omega
  have hU := A.skeletal d
  rw [h] at hU
  exact TopCat.isoOfHomeo (Homeomorph.setCongr hU.symm)

private def stageBottomIso (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n)
    (hk : 0 < k+n) : (E.skeletalStage (k-1) n).space ≅ (stagedPair E k n A).sub := by
  let := A.cw
  let d := (k+n).toNat
  have h : (k-1+n).toNat+1 = d := by dsimp [d]; omega
  let e := stageTopIso E (k-1) n A (by omega)
  let e' : (stagedPair E (k-1) n A).space ≃ₜ
      P202Specs.CellularChains.skeletalSpace (E.spectrum.stage n) d :=
    Homeomorph.setCongr (congrArg (P202.Cellular.skeletonLT (E.spectrum.stage n)) h)
  exact e ≪≫ TopCat.isoOfHomeo
    (e'.trans (lowerHomeomorph (E.spectrum.stage n) d).symm)

private abbrev skeletalStep (E : FilteredCW.{u}) (k : ℤ) :=
  E.skelInclusion (show k-1 ≤ k by omega)

private abbrev stageChainStep (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :=
  (chainsDiagramMap R (skeletalStep E k)).app n

private abbrev ordinaryStageSequence (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n) :=
  ShortComplex.cokernelSequence ((JointGeometry.Homology.Specs.chains R).map
    (stagedPair E k n A).inclusion)

private abbrev stageSequence (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :=
  ShortComplex.cokernelSequence (stageChainStep R E k n)

@[reassoc]
private lemma regradeCokernelIso_projection (R : Type v) [CommRing R] (n : ℕ)
    {K L : Chains.{u,v} R} (f : K ⟶ L) [Mono f] :
    cokernel.π (regradeMap R n f) ≫ (regradeCokernelIso R n f).hom =
      regradeMap R n (cokernel.π f) := by
  unfold regradeCokernelIso
  exact IsColimit.comp_coconePointUniqueUpToIso_hom _ _ WalkingParallelPair.one

private theorem stageSequence_exact (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) : (stageSequence R E k n).ShortExact where
  exact := ShortComplex.cokernelSequence_exact _
  mono_f := by
    let g := TopCat.ofHom (((skeletalStep E k).level n).hom)
    have : Mono ((reducedChains R).map g) :=
      JointGeometry.StableChains.Specs.reducedChains_map_mono R g (E.skelInclusion_embedding (show k-1 ≤ k by omega) n)
    change Mono (regradeMap R n ((reducedChains R).map g))
    apply HomologicalComplex.mono_of_mono_f
    intro i
    change Mono (((reducedChains R).map g).f (i+n))
    infer_instance
  epi_g := by change Epi (cokernel.π _); infer_instance

private def stageSequenceAssembly (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    stageSequence R E k n ⟶ ShortComplex.cokernelSequence (assembledMap R (skeletalStep E k)) :=
  ShortComplex.Hom.mk
    (colimit.ι (chainsDiagram R (E.skeleton (k-1))) n)
    (colimit.ι (chainsDiagram R (E.skeleton k)) n)
    (stageRelativeToAssembly R (skeletalStep E k) n)
    (ι_colimMap _ _)
    (cokernel.π_desc _ _ _).symm

private def stageRelativeIso (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k + n) :
    letI := A.cw
    cokernel ((chainsDiagramMap R (E.skelInclusion (show k - 1 ≤ k by omega))).app n) ≅
      regrade R n (JointGeometry.Homology.Specs.relativeChains R
        (skeletalPair (E.spectrum.stage n) (k+n).toNat)) := by
  let := A.cw
  let X := E.spectrum.stage n
  let d := (k+n).toNat
  let P := skeletalPair X d
  let e₁ := stageBottomIso E k n A hk
  let e₂ := stageTopIso E k n A hk.le
  let f : (E.skeletalStage (k-1) n).space ⟶ (E.skeletalStage k n).space :=
    TopCat.ofHom ((E.skelInclusion (show k-1 ≤ k by omega)).level n).hom
  have hcomm : f ≫ e₂.hom = e₁.hom ≫ P.inclusion := by ext z; rfl
  have hchain : (reducedChains R).map f ≫ ((reducedChains R).mapIso e₂).hom =
      ((reducedChains R).mapIso e₁).hom ≫ (reducedChains R).map P.inclusion := by
    change _ ≫ (reducedChains R).map e₂.hom = (reducedChains R).map e₁.hom ≫ _
    rw [← Functor.map_comp, ← Functor.map_comp, hcomm]
  let e := cokernel.mapIso ((reducedChains R).map f) ((reducedChains R).map P.inclusion)
    ((reducedChains R).mapIso e₁) ((reducedChains R).mapIso e₂) hchain
  let er := P202.GoodPairQuotient.relativeComparison R P
  have : Mono ((reducedChains R).map f) :=
    JointGeometry.StableChains.Specs.reducedChains_map_mono R f
      (E.skelInclusion_embedding (show k-1 ≤ k by omega) n)
  exact regradeCokernelIso R n ((reducedChains R).map f) ≪≫
    (regradeFunctor R n).mapIso (e ≪≫ er)

open P202Specs.RelativeSingularChains (projection)
open JointGeometry.Homology.Specs (chains)

private def absoluteStageComparison (R : Type v) [CommRing R] {X Y : TopCat.{u}}
    (e : X ⟶ Y) : (reducedChains R).obj X ⟶ (chains R).obj Y :=
  (reducedChains R).map e ≫ reducedToOrdinary R R Y

set_option maxHeartbeats 1200000 in
private def stageSequenceCompare (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k+n) :
    stageSequence R E k n ⟶ (ordinaryStageSequence R E k n A).map (regradeFunctor R n) := by
  let P := stagedPair E k n A
  let e₁ := stageBottomIso E k n A hk
  let e₂ := stageTopIso E k n A hk.le
  let g := TopCat.ofHom (((skeletalStep E k).level n).hom)
  have : Mono ((reducedChains R).map g) :=
    JointGeometry.StableChains.Specs.reducedChains_map_mono R g
      (E.skelInclusion_embedding (show k-1 ≤ k by omega) n)
  let L := regradeFunctor R n
  have h : g ≫ e₂.hom = e₁.hom ≫ P.inclusion := by ext x; rfl
  refine ShortComplex.Hom.mk (L.map (absoluteStageComparison R e₁.hom))
    (L.map (absoluteStageComparison R e₂.hom)) (stageRelativeIso R E k n A hk).hom ?_ ?_
  · change L.map (absoluteStageComparison R e₁.hom) ≫ L.map ((chains R).map P.inclusion) =
      L.map ((reducedChains R).map g) ≫ L.map (absoluteStageComparison R e₂.hom)
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg L.map
    unfold absoluteStageComparison
    rw [Category.assoc, ← reducedToOrdinary_natural, ← Category.assoc, ← Category.assoc,
      ← Functor.map_comp, ← Functor.map_comp, h]
  · change L.map (absoluteStageComparison R e₂.hom) ≫ L.map (projection (chains R) P) =
      cokernel.π (regradeMap R n ((reducedChains R).map g)) ≫ (stageRelativeIso R E k n A hk).hom
    change L.map (absoluteStageComparison R e₂.hom) ≫ L.map (projection (chains R) P) =
      cokernel.π (regradeMap R n ((reducedChains R).map g)) ≫
        (regradeCokernelIso R n ((reducedChains R).map g)).hom ≫ L.map (_ ≫ _)
    rw [regradeCokernelIso_projection_assoc]
    change L.map (absoluteStageComparison R e₂.hom) ≫ L.map (projection (chains R) P) =
      L.map (cokernel.π ((reducedChains R).map g)) ≫ L.map (_ ≫ _)
    rw [← Functor.map_comp, ← Functor.map_comp]
    apply congrArg L.map
    rw [← Category.assoc]
    change _ = (cokernel.π ((reducedChains R).map g) ≫ cokernel.desc _ _ _) ≫ _
    rw [cokernel.π_desc]
    change absoluteStageComparison R e₂.hom ≫ projection (chains R) P =
      ((reducedChains R).map e₂.hom ≫ projection (reducedChains R) P) ≫
        (P202.GoodPairQuotient.relativeComparison R P).hom
    rw [Category.assoc, relativeComparison_projection R P]
    exact Category.assoc _ _ _

private theorem ordinaryStageSequence_exact (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) (A : StageCW E n) :
    (ordinaryStageSequence R E k n A).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (P202.RelativeSingularChains.ordinary_short_exact R R (stagedPair E k n A))

private theorem regradeShortExact (R : Type v) [CommRing R] (n : ℕ)
    (S : ShortComplex (Chains.{u,v} R)) (hS : S.ShortExact) :
    (S.map (regradeFunctor R n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).2
    (fun i => (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1 hS (i+n))

open P202.Cellular in
private theorem stageCellularDirectSum (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (n : ℕ) (A : StageCW E n) (d : ℕ) :
    letI := A.cw
    Nonempty (stageCellularGroup R A d ≃ₗ[R] (Cell (E.spectrum.stage n) d →₀ R)) := by
  let := A.cw
  exact P202.Homology.cellularCellGroups (E.spectrum.stage n) R R d

private theorem skeletalRelativeShortExact (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) :
    (ShortComplex.cokernelSequence (assembledMap R
      (E.skelInclusion (show k-1 ≤ k by omega)))).ShortExact := by
  apply (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mpr
  exact (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (by
      have hm := JointGeometry.StableChains.Specs.assembledMap_mono R
        (E.skelInclusion (show k-1 ≤ k by omega)) (E.skelInclusion_embedding _)
      exact { exact := ShortComplex.cokernelSequence_exact _
              mono_f := hm
              epi_g := by change Epi (cokernel.π _); infer_instance })

private abbrev stageδ (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :=
  (stageSequence_exact R E k n).δ k (k-1) (by change k-1+1=k; omega)

@[reassoc]
private theorem stageBoundaryToAssembly (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    stageLayerToAssembly R E k n ≫ E.boundary R k =
      stageδ R E k n ≫ homologyMap (stageSequence R E (k-1) n).g (k-1) ≫
        stageLayerToAssembly R E (k-1) n := by
  let s := stageSequenceAssembly R E k n
  let t := stageSequenceAssembly R E (k-1) n
  let hS := stageSequence_exact R E k n
  let hT := skeletalRelativeShortExact R E k
  have hδ := HomologicalComplex.HomologySequence.δ_naturality s hS hT k (k-1)
    (by change k-1+1=k; omega)
  have hπ := (P202.ChainLES.naturality t
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (stageSequence_exact R E (k-1) n))
    ((HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
      (skeletalRelativeShortExact R E (k-1)))).2.1 (k-1)
  change homologyMap s.τ₃ k ≫ hT.δ k (k-1) _ ≫
      homologyMap (ShortComplex.cokernelSequence (assembledMap R (skeletalStep E (k-1)))).g (k-1) =
    stageδ R E k n ≫ homologyMap (stageSequence R E (k-1) n).g (k-1) ≫ homologyMap t.τ₃ (k-1)
  rw [← Category.assoc, ← hδ, Category.assoc]
  change _ ≫ (homologyMap t.τ₂ (k-1) ≫ _) = _
  rw [← hπ]

private def stageOrdinaryHomologyIso (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k+n) :
    stageLayer R E k n ≅ (ordinaryStageSequence R E k n A).X₃.homology (k+n) :=
  homologyMapIso (stageRelativeIso R E k n A hk) k ≪≫
    regradeHIso R n (ordinaryStageSequence R E k n A).X₃ k

private abbrev stageLowerComparison (E : FilteredCW.{u}) (k : ℤ) (n : ℕ)
    (A : StageCW E n) (hk : 0 < k+n) :
    (stagedPair E k n A).sub ⟶ (stagedPair E (k-1) n A).space :=
  (stageBottomIso E k n A hk).inv ≫ (stageTopIso E (k-1) n A (by omega)).hom

private theorem stageLowerComparison_eq (E : FilteredCW.{u}) (k : ℤ) (n : ℕ)
    (A : StageCW E n) (hk : 0 < k+n) :
    letI := A.cw
    stageLowerComparison E k n A hk =
      P202Specs.CellularChains.lowerMap (E.spectrum.stage n) (k+n).toNat ≫
        eqToHom (congrArg (P202Specs.CellularChains.skeletalSpace (E.spectrum.stage n))
          (show (k+n).toNat = (k-1+n).toNat+1 by omega)) := by
  let := A.cw
  let X := E.spectrum.stage n
  have hval (i j : ℕ) (h : i = j) (x : P202Specs.CellularChains.skeletalSpace X i) :
      ((eqToHom (congrArg (P202Specs.CellularChains.skeletalSpace X) h)) x).val = x.val := by
    subst j
    rfl
  apply TopCat.hom_ext
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  have h : (k+n).toNat = (k-1+n).toNat+1 := by omega
  have hv := hval _ _ h (P202Specs.CellularChains.lowerMap X (k+n).toNat x)
  exact hv.symm

set_option maxHeartbeats 1200000 in
/-- After orienting by the ordinary stage groups, the differential followed
by the stage inclusion has precisely the sign of the regraded chains. -/
private theorem stageSignedBoundary (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k-1+n) :
    let L := ordinaryStageSequence R E (k-1) n A
    let χ := stageOrdinaryHomologyIso R E k n A (by omega)
    let χ' := stageOrdinaryHomologyIso R E (k-1) n A hk
    let δ := (ordinaryStageSequence_exact R E k n A).δ (k+n) (k-1+n)
      (by change k-1+n+1=k+n; omega)
    let b := homologyMap ((chains R).map (stageLowerComparison E k n A (by omega))) (k-1+n)
    stageδ R E k n ≫ homologyMap (stageSequence R E (k-1) n).g (k-1) ≫ χ'.hom =
      ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (χ.hom ≫ δ ≫ b ≫ homologyMap L.g (k-1+n)) := by
  dsimp only
  have hk' : 0 < k+n := by omega
  let U := ordinaryStageSequence R E k n A
  let L := ordinaryStageSequence R E (k-1) n A
  let F := regradeFunctor R n
  let ψ := stageSequenceCompare R E k n A hk'
  let ψ' := stageSequenceCompare R E (k-1) n A hk
  let χ := stageOrdinaryHomologyIso R E k n A hk'
  let χ' := stageOrdinaryHomologyIso R E (k-1) n A hk
  let l₁ := homologyMap ψ.τ₁ (k-1) ≫ (regradeHIso R n U.X₁ (k-1)).hom
  let l₂ := homologyMap ψ'.τ₂ (k-1) ≫ (regradeHIso R n L.X₂ (k-1)).hom
  let δ := (ordinaryStageSequence_exact R E k n A).δ (k+n) (k-1+n)
    (by change k-1+n+1=k+n; omega)
  let b := (chains R).map (stageLowerComparison E k n A hk')
  let c : ℤ := ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ)
  have h₁ : stageδ R E k n ≫ l₁ = c • (χ.hom ≫ δ) := by
    have h := HomologicalComplex.HomologySequence.δ_naturality ψ
      (stageSequence_exact R E k n)
      (regradeShortExact R n U (ordinaryStageSequence_exact R E k n A))
      k (k-1) (by change k-1+1=k; omega)
    change stageδ R E k n ≫ homologyMap ψ.τ₁ (k-1) = _ at h
    dsimp only [l₁, χ, stageOrdinaryHomologyIso, Iso.trans_hom, homologyMapIso_hom]
    rw [← Category.assoc, h, Category.assoc, regradeConnecting, Preadditive.comp_zsmul,
      Category.assoc]
    rfl
  have h₂ : l₁ ≫ homologyMap b (k-1+n) = l₂ := by
    have he : ψ.τ₁ ≫ F.map b = ψ'.τ₂ := by
      change F.map (absoluteStageComparison R (stageBottomIso E k n A hk').hom) ≫
        F.map b = F.map (absoluteStageComparison R (stageTopIso E (k-1) n A hk.le).hom)
      rw [← Functor.map_comp]
      apply congrArg F.map
      dsimp only [b, absoluteStageComparison, stageLowerComparison]
      rw [Category.assoc, ← reducedToOrdinary_natural, ← Category.assoc, ← Functor.map_comp,
        Iso.hom_inv_id_assoc]
    dsimp only [l₁, l₂]
    rw [Category.assoc, ← regradeHIso_natural, ← Category.assoc, ← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (k-1) ≫ (regradeHIso R n L.X₂ (k-1)).hom) he
  have h₃ : homologyMap (stageSequence R E (k-1) n).g (k-1) ≫ χ'.hom =
      l₂ ≫ homologyMap L.g (k-1+n) := by
    have h := ψ'.comm₂₃.symm
    change (stageSequence R E (k-1) n).g ≫ ψ'.τ₃ = ψ'.τ₂ ≫ F.map L.g at h
    dsimp only [l₂, χ', stageOrdinaryHomologyIso, Iso.trans_hom, homologyMapIso_hom]
    change _ ≫ homologyMap ψ'.τ₃ (k-1) ≫ _ = _
    rw [← Category.assoc, ← homologyMap_comp, h, homologyMap_comp, Category.assoc]
    exact (congrArg (homologyMap ψ'.τ₂ (k-1) ≫ ·)
      (regradeHIso_natural R n L.g (k-1))).trans (Category.assoc _ _ _).symm
  change _ ≫ _ ≫ χ'.hom = c • (χ.hom ≫ δ ≫ homologyMap b _ ≫ homologyMap L.g _)
  rw [h₃, ← h₂, Category.assoc, ← Category.assoc (stageδ R E k n), h₁]
  simp only [Category.assoc, Preadditive.zsmul_comp]

private abbrev ordinarySkeletalSequence (R : Type v) [CommRing R] (X : Type u)
    [TopologicalSpace X] [CWStructure X] (d : ℕ) :=
  P202Specs.RelativeSingularChains.sequence (chains R) (skeletalPair X d)

private lemma ordinarySkeletalBoundary_transport (R : Type v) [CommRing R] (X : Type u)
    [TopologicalSpace X] [CWStructure X] (d e m : ℕ) (hde : d = m+1) (hem : e = m)
    (p q : ℤ) (hp : p = ((m+1 : ℕ) : ℤ)) (hq : q = (m : ℤ)) :
    let U := ordinarySkeletalSequence R X d
    let L := ordinarySkeletalSequence R X e
    let hU := HomologicalComplex.shortExact_of_degreewise_shortExact U
      (P202.RelativeSingularChains.ordinary_short_exact R R (skeletalPair X d))
    let lower := P202Specs.CellularChains.lowerMap X d ≫
      eqToHom (congrArg (P202Specs.CellularChains.skeletalSpace X)
        (show d = e+1 by omega))
    let T (i : ℕ) (j : ℤ) := (ordinarySkeletalSequence R X i).X₃.homology j
    let δ := hU.δ p q (by change q+1=p; omega)
    δ ≫ homologyMap ((chains R).map lower) q ≫ homologyMap L.g q =
      eqToHom (congrArg₂ T hde hp) ≫ P202Specs.CellularChains.differential X R R m ≫
      eqToHom (congrArg₂ T hem.symm hq.symm) := by
  subst p
  subst q
  subst d
  subst e
  dsimp only
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  unfold P202Specs.CellularChains.differential
  rw [P202Specs.CellularChains.pairConnecting_eq R R _ _
    (P202.RelativeSingularChains.ordinary_short_exact R R (skeletalPair X (m+1)))]
  rfl

private lemma differential_pred (R : Type v) [CommRing R] (E : FilteredCW.{u}) (q : ℤ) :
    (cellularComplex R E).d q (q-1) = E.boundary R q := by
  simp [cellularComplex]

/-- Align the absolute homology degree and the dimension of the skeletal pair. -/
private def stageDegreeIso (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (n : ℕ) (A : StageCW E n) (k : ℤ) (d : ℕ) (h : k+n=(d : ℤ)) :
    (ordinaryStageSequence R E k n A).X₃.homology (k+n) ≅ stageCellularGroup R A d := by
  let := A.cw
  exact eqToIso (congrArg₂
    (fun i (j : ℤ) => (ordinarySkeletalSequence R (E.spectrum.stage n) i).X₃.homology j)
    (show (k+n).toNat = d by omega) h)

private def stageCellularGroupIsoAt (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (n : ℕ) (A : StageCW E n) (k : ℤ) (d : ℕ) (hd : 0 < d) (h : k+n=(d : ℤ)) :
    stageCellularGroup R A d ≅ stageLayer R E k n :=
  (stageDegreeIso R E n A k d h).symm ≪≫
    (stageOrdinaryHomologyIso R E k n A (by omega)).symm

private lemma stageCellularGroupIsoAt_hom (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (n : ℕ) (A : StageCW E n) (k : ℤ) (d : ℕ) (hd : 0 < d) (h : k+n=(d : ℤ)) :
    (stageCellularGroupIsoAt R E n A k d hd h).hom =
      (stageDegreeIso R E n A k d h).inv ≫ (stageOrdinaryHomologyIso R E k n A (by omega)).inv :=
  rfl

private def stageOrdinaryBoundary (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k-1+n) :
    (ordinaryStageSequence R E k n A).X₃.homology (k+n) ⟶
      (ordinaryStageSequence R E (k-1) n A).X₃.homology (k-1+n) :=
  (ordinaryStageSequence_exact R E k n A).δ (k+n) (k-1+n)
      (by change k-1+n+1=k+n; omega) ≫
    homologyMap ((chains R).map (stageLowerComparison E k n A (by omega))) (k-1+n) ≫
    homologyMap (ordinaryStageSequence R E (k-1) n A).g (k-1+n)

private lemma stageOrdinaryBoundary_eq (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (d : ℕ) (hd : 0 < d)
    (hp : k+n = ((d+1 : ℕ) : ℤ)) (hq : k-1+n = (d : ℤ)) :
    stageOrdinaryBoundary R E k n A (by omega) =
      (stageDegreeIso R E n A k (d+1) hp).hom ≫ stageCellularBoundary R A d ≫
        (stageDegreeIso R E n A (k-1) d hq).inv := by
  let := A.cw
  unfold stageOrdinaryBoundary
  rw [stageLowerComparison_eq]
  exact ordinarySkeletalBoundary_transport R (E.spectrum.stage n) _ _ d
    (by omega) (by omega) _ _ hp hq

private abbrev stageBoundary (R : Type v) [CommRing R] (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    stageLayer R E k n ⟶ stageLayer R E (k-1) n :=
  stageδ R E k n ≫ homologyMap (stageSequence R E (k-1) n).g (k-1)

private lemma stageBoundary_comm (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (hk : 0 < k-1+n) :
    stageBoundary R E k n ≫ (stageOrdinaryHomologyIso R E (k-1) n A hk).hom =
      ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) •
        ((stageOrdinaryHomologyIso R E k n A (by omega)).hom ≫
          stageOrdinaryBoundary R E k n A hk) :=
  (Category.assoc (stageδ R E k n) (homologyMap (stageSequence R E (k-1) n).g (k-1))
    (stageOrdinaryHomologyIso R E (k-1) n A hk).hom).trans
    (stageSignedBoundary R E k n A hk)

private lemma conjugateSignedBoundary {C : Type*} [Category C] [Preadditive C]
    {X Y X' Y' U V : C} (e : X ≅ X') (f : Y ≅ Y')
    (s : X' ≅ U) (t : Y' ≅ V)
    (a : U ⟶ X) (a' : V ⟶ Y) (ha : a = s.inv ≫ e.inv) (ha' : a' = t.inv ≫ f.inv)
    (b : X ⟶ Y) (b' : X' ⟶ Y') (d : U ⟶ V) (c : ℤ)
    (h : b ≫ f.hom = c • (e.hom ≫ b'))
    (h' : b' = s.hom ≫ d ≫ t.inv) :
    a ≫ b = c • (d ≫ a') := by
  apply (cancel_mono f.hom).mp
  simp only [ha, ha', Category.assoc, h, h', Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

private lemma stageBoundary_inCellularGroups (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k : ℤ) (n : ℕ) (A : StageCW E n) (d : ℕ) (hd : 0 < d)
    (hp : k+n = ((d+1 : ℕ) : ℤ)) (hq : k-1+n = (d : ℤ)) :
    (stageCellularGroupIsoAt R E n A k (d+1) (Nat.succ_pos d) hp).hom ≫ stageBoundary R E k n =
      ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (stageCellularBoundary R A d ≫
        (stageCellularGroupIsoAt R E n A (k-1) d hd hq).hom) := by
  exact conjugateSignedBoundary
    (stageOrdinaryHomologyIso R E k n A (by omega))
    (stageOrdinaryHomologyIso R E (k-1) n A (by omega))
    (stageDegreeIso R E n A k (d+1) hp)
    (stageDegreeIso R E n A (k-1) d hq)
    (stageCellularGroupIsoAt R E n A k (d+1) (Nat.succ_pos d) hp).hom
    (stageCellularGroupIsoAt R E n A (k-1) d hd hq).hom
    (stageCellularGroupIsoAt_hom R E n A k (d+1) (Nat.succ_pos d) hp)
    (stageCellularGroupIsoAt_hom R E n A (k-1) d hd hq)
    (stageBoundary R E k n) (stageOrdinaryBoundary R E k n A (by omega))
    (stageCellularBoundary R A d) _ (stageBoundary_comm R E k n A (by omega))
    (stageOrdinaryBoundary_eq R E k n A d hd hp hq)

private lemma stageBoundaryToAssembly' (R : Type v) [CommRing R]
    (E : FilteredCW.{u}) (k : ℤ) (n : ℕ) :
    stageLayerToAssembly R E k n ≫ (cellularComplex R E).d k (k-1) =
      stageBoundary R E k n ≫ stageLayerToAssembly R E (k-1) n := by
  rw [differential_pred]
  exact (stageBoundaryToAssembly R E k n).trans (Category.assoc
    (stageδ R E k n) (homologyMap (stageSequence R E (k-1) n).g (k-1))
    (stageLayerToAssembly R E (k-1) n)).symm

private lemma composeSignedBoundary {C : Type*} [Category C] [Preadditive C]
    {X Y X' Y' U V : C} (e : U ⟶ X) (f : V ⟶ Y)
    (a : X ⟶ X') (i : Y ⟶ Y') (b : X ⟶ Y) (D : X' ⟶ Y')
    (g : U ⟶ V) (c : ℤ) (ha : a ≫ D = b ≫ i) (hb : e ≫ b = c • (g ≫ f)) :
    e ≫ a ≫ D = c • (g ≫ f ≫ i) := by
  rw [ha, ← Category.assoc e, hb, Preadditive.zsmul_comp, Category.assoc]

private lemma stageCellularBoundaryToAssembly (R : Type v) [CommRing R] (E : FilteredCW.{u})
    (k l : ℤ) (hkl : k-1 = l) (n : ℕ) (A : StageCW E n) (d : ℕ) (hd : 0 < d)
    (hp : k+n = ((d+1 : ℕ) : ℤ)) (hq : l+n = (d : ℤ)) :
    (stageCellularGroupIsoAt R E n A k (d+1) (Nat.succ_pos d) hp).hom ≫
      stageLayerToAssembly R E k n ≫ (cellularComplex R E).d k l =
      ((Int.negOnePow (n : ℤ) : ℤˣ) : ℤ) • (stageCellularBoundary R A d ≫
        (stageCellularGroupIsoAt R E n A l d hd hq).hom ≫ stageLayerToAssembly R E l n) := by
  subst l
  exact composeSignedBoundary
    (stageCellularGroupIsoAt R E n A k (d+1) (Nat.succ_pos d) hp).hom
    (stageCellularGroupIsoAt R E n A (k-1) d hd hq).hom
    (stageLayerToAssembly R E k n) (stageLayerToAssembly R E (k-1) n)
    (stageBoundary R E k n) ((cellularComplex R E).d k (k-1))
    (stageCellularBoundary R A d) _
    (stageBoundaryToAssembly' R E k n)
    (stageBoundary_inCellularGroups R E k n A d hd hp hq)

/-- The actual cellular boundary at every positive stage dimension gives the
assembled boundary after the regrading sign is applied. -/
theorem stageCellularAssembly : Specs.Expected.stageCellularAssembly.{u,v} := by
  intro R _ E n A
  let φ (d : ℕ) (hd : 0 < d) :=
    stageCellularGroupIsoAt R E n A ((d : ℤ)-n) d hd (by omega)
  refine ⟨φ, stageCellularDirectSum R E n A, ?_⟩
  intro d hd
  exact stageCellularBoundaryToAssembly R E _ _ (by omega) n A d hd (by omega) (by omega)

end JointGeometry.CellularSpectrum.AttachingBoundary
