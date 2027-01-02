import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.CupSquares
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Products
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.SpaceBridge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
import Batteries.Tactic.OpenPrivate

noncomputable section
open CategoryTheory HomologicalComplex Opposite
open JointGeometry.HigherDiagonals.Specs (F₂ Operation Coherent IsAlexanderWhitney)
open JointGeometry.Homology.Specs JointGeometry.Squares.Specs JointGeometry.Cartan.Specs
open JointGeometry.Spectra.Specs
open JointGeometry.SpaceCofibers.Specs (pullback PairConnecting reducedPairSequence)
open JointGeometry.SpaceCofibers.Specs.Foundations
open JointGeometry.SpaceCofibers.Specs.ConeGeometry
open P202Specs.ChainLES P202Specs.CohomologyPairs
open P202Specs.RelativeSingularChains P202Specs.SingularChains
open scoped unitInterval TensorProduct
universe w
namespace IndexGeometry.TOP05.CupSquares
open OrdinarySpec CupSquaresSpec
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open private pointPairProjection_iso comparison_projection
  absComparison_square relativeToAbsolute_square
  comparison_boundary comparison_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_Cartan
open private JointGeometry.SpaceCofibers.pairExact
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_ConnectingComparison
open JointGeometry.Cartan
open JointGeometry.SpaceCofibers (pairExact)

theorem consistency {D : ∀ i, Operation.{w} i} {A : AbsoluteFamily.{w}}
    {R : RelativeFamily.{w}} {U : ReducedFamily.{w}} (l : Laws D A R U) :
    Consistent A R U := by
  have hp (P : JointGeometry.Homology.Specs.Pair.{w}) (k : ℤ) :
      (relativeIso P k).hom ≫ reducedPairProjection F₂ P k =
        homologyMap (relativeToAbsolute F₂ F₂ P) k ≫ aug P.space k :=
    comparison_projection P (pairExact F₂ P) k
  refine ⟨?_,hp,absComparison_square l,relativeToAbsolute_square l,?_⟩
  · intro X k
    have := pointPairProjection_iso X k
    unfold project
    infer_instance
  · intro X n j x
    unfold project
    rw [hp, hp, ModuleCat.comp_apply, ModuleCat.comp_apply]
    exact (absComparison_square l X.space n j (homologyMap (relativeToAbsolute F₂ F₂ (pointPair X)) (n : ℤ) x)).trans
      (congrArg (fun a => aug X.space (n+j : ℕ) a) (relativeToAbsolute_square l (pointPair X) n j x))

private theorem liftClass {B : Type} [CommRing B]
    (S : ShortComplex (CochainComplex (ModuleCat.{w} B) ℤ))
    (h : DegreewiseShortExact S) (i : ℤ) (z : S.X₃.cycles i)
    (x : S.X₁.cycles (i+1)) (c : S.X₂.X i)
    (hc : S.g.f i c = S.X₃.iCycles i z)
    (hx : S.f.f (i+1) (S.X₁.iCycles (i+1) x) = S.X₂.d i (i+1) c) :
    connecting h i (i+1) (by simp) (S.X₃.homologyπ i z) =
      S.X₁.homologyπ (i+1) x := by
  have hz := congrArg (fun f => f z) (S.X₃.iCycles_d i (i+1))
  have hd := congrArg (fun f => f x) (S.X₁.iCycles_d (i+1) ((ComplexShape.up ℤ).next (i+1)))
  have e := P202.ChainLES.lift_formula S h i (i+1) (by simp) _ hz c hc _ hx hd
  unfold cycleClass at e
  have mk (K : CochainComplex (ModuleCat.{w} B) ℤ) (k : ℤ) (a : K.cycles k)
      (r : (ComplexShape.up ℤ).next k = k+1)
      (d : K.d k (k+1) (K.iCycles k a) = 0) :
      (K.cyclesMk (K.iCycles k a) (k+1) r d : K.cycles k) = a := by
    apply (ModuleCat.mono_iff_injective (K.iCycles k)).mp inferInstance
    exact K.i_cyclesMk _ _ _ _
  have hh : (ComplexShape.up ℤ).next (i+1) = i+1+1 := by simp
  simp only [hh] at e
  erw [mk S.X₃ i z, mk S.X₁ (i+1) x] at e
  exact e

variable (M : ScalarSpec.Comparison.{0,w} F₂)

private theorem dualMap {K K' : Ch.{w}} {L L' : ScalarSpec.Native.{0,w} F₂}
    (e : ScalarSpec.Model F₂ K L) (e' : ScalarSpec.Model F₂ K' L')
    (f : K ⟶ K') (g : L ⟶ L') (h : ScalarSpec.Natural F₂ e e' f g)
    (i : ℤ) (a : (Chains.homCochains K' F₂).X i) :
    e.cochain i (((contra F₂).map f.op).f i a) =
      ((dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ)).map g.op).f i (e'.cochain i a) := by
  let b : K'.X i →ₗ[ℤ] F₂ := a
  change (show L.X i →ₗ[F₂] F₂ from e.cochain i (b.comp (f.f i).hom)) =
    (show L'.X i →ₗ[F₂] F₂ from e'.cochain i a).comp (g.f i).hom
  ext y
  obtain ⟨z,rfl⟩ := (e.chain i).surjective y
  change K.X i ⊗[ℤ] F₂ at z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]
  | tmul x r =>
    rw [e.pure, LinearMap.comp_apply]
    change _ = (show L'.X i →ₗ[F₂] F₂ from e'.cochain i a) (g.f i (e.chain i (x ⊗ₜ[ℤ] r)))
    rw [← (h i).1]
    exact (e'.pure i a (f.f i x) r).symm

private abbrev pairSeq (P : JointGeometry.Homology.Specs.Pair.{w}) := (sequence sing P).op.map (contra F₂)

private theorem scalarBoundary (P : JointGeometry.Homology.Specs.Pair.{w}) (h : DegreewiseShortExact (pairSeq P))
    (t : DegreewiseShortExact (cochainSequence F₂ F₂ P)) (i : ℤ)
    (a : Chains.singularCohomology P.sub F₂ i) :
    (M.rel P).coh (i+1) (connecting h i (i+1) (by simp) a) =
      PairConnecting F₂ P t i ((M.abs P.sub).coh i a) := by
  let S := pairSeq P
  let T := cochainSequence F₂ F₂ P
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective (S.X₃.homologyπ i)).mp inferInstance a
  obtain ⟨c,hc,y,⟨hy,hd⟩,_⟩ := P202.ChainLES.lifts_exist S h i (i+1) (by simp)
    (S.X₃.iCycles i z) (congrArg (fun f => f z) (S.X₃.iCycles_d i (i+1)))
  let x : S.X₁.cycles (i+1) := S.X₁.cyclesMk y _ rfl (hd _)
  have ex : S.X₁.iCycles (i+1) x = y := S.X₁.i_cyclesMk _ _ _ _
  have hx : S.f.f (i+1) (S.X₁.iCycles (i+1) x) = S.X₂.d i (i+1) c := by
    rw [ex]; exact hy
  obtain ⟨z',hz',ez⟩ := (M.abs P.sub).cocycles i z
  obtain ⟨x',hx',ey⟩ := (M.rel P).cocycles (i+1) x
  erw [liftClass S h i z x c hc hx, ey, ez]
  symm
  apply liftClass T t i z' x' ((M.abs P.space).cochain i c)
  · erw [hz']
    exact (dualMap _ _ _ _ (M.space P.inclusion) i c).symm.trans
      (congrArg ((M.abs P.sub).cochain i) hc)
  · erw [hx']
    exact (dualMap _ _ _ _ (M.quotient P) (i+1) (S.X₁.iCycles (i+1) x)).symm.trans
      ((congrArg ((M.abs P.space).cochain (i+1)) hx).trans ((M.abs P.space).coboundary _ _ c))

open CategoryTheory.Limits
open JointGeometry.SpaceCofibers.ConeGeometry (coneBaseHomeomorph)
variable (X : BasedSpace.{w})

private def backwards : BasedMap (reducedCone X) (mappingCone (BasedMap.id X)) where
  hom := by
    let b := coneCylinder (BasedMap.id X)
    let v : C(I × X, mappingCone (BasedMap.id X)) :=
      ⟨fun z => b (unitInterval.symm z.1,z.2), b.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)⟩
    have hv (z : I × X) (hz : z.1 = 0 ∨ z.2 = X.point) :
        v z = (mappingCone (BasedMap.id X)).point := by
      change coneCylinder _ (unitInterval.symm z.1,z.2) = _
      rcases hz with h|h
      · rw [h,unitInterval.symm_zero,coneCylinder_one]
      · rw [h,coneCylinder_point]
    exact ⟨Quotient.lift v (by
      intro z w h
      rcases h with rfl|⟨h,k⟩
      · rfl
      · exact (hv z h).trans (hv w k).symm), continuous_quot_lift _ v.continuous⟩
  point_eq := coneCylinder_point _ _

private def flipPair : pointPair (suspension X) ⟶ pointPair (suspension X) :=
  ⟨TopCat.ofHom (Cofiber.reflect X).hom, by rintro _ rfl; exact (Cofiber.reflect X).point_eq⟩

private abbrev baseInv [T1Space X] : (conePair X).sub ⟶ X.space :=
  (TopCat.isoOfHomeo (coneBaseHomeomorph X)).inv

private abbrev fromBase [T1Space X] :=
  sing.map (baseInv X) ≫ projection sing (pointPair X)

private theorem coneDiagram [T1Space X]
    (p : BasedMap (mappingCone (BasedMap.id X)) (suspension X))
    (q : (coneSeq (BasedMap.id X)).X₃ ⟶ red (suspension X))
    (hp : CofiberSpec.Boundary (BasedMap.id X) p)
    (hq : (coneSeq (BasedMap.id X)).g ≫ q = push p) :
    ∃ φ : sequence sing (conePair X) ⟶ coneSeq (BasedMap.id X),
      φ.τ₁ = fromBase X ∧ φ.τ₃ ≫ q =
        relativeMap sing (coneToSuspensionPair X ≫ flipPair X) := by
  let P := conePair X
  let f := BasedMap.id X
  let C := mappingCone f
  let i := coneInclusion f
  let u := TopCat.ofHom (backwards X).hom
  let b := sing.map u ≫ projection sing (pointPair C)
  have hu : P.inclusion ≫ u = baseInv X ≫ TopCat.ofHom i.hom := by
    ext z
    obtain ⟨x,rfl⟩ := (coneBaseHomeomorph X).surjective z
    change coneCylinder f (unitInterval.symm 1,x) = i ((coneBaseHomeomorph X).symm
      (coneBaseHomeomorph X x))
    rw [Homeomorph.symm_apply_apply,unitInterval.symm_one,coneCylinder_zero]
    rfl
  have sq : inclusion sing P ≫ b = fromBase X ≫ push i := by
    unfold b fromBase push P202Specs.RelativeSingularChains.inclusion
    rw [Category.assoc,projection_map,← Category.assoc,← sing.map_comp,hu,sing.map_comp,
      Category.assoc]
    rfl
  let d := cokernel.map _ _ _ _ sq
  have hd : projection sing P ≫ d = b ≫ (coneSeq f).g := cokernel.π_desc _ _ _
  refine ⟨ShortComplex.Hom.mk (fromBase X) b d sq.symm hd.symm,rfl,?_⟩
  change d ≫ q = _
  apply (cancel_epi (projection sing P)).mp
  rw [← Category.assoc,hd,Category.assoc,hq,projection_map]
  unfold b push
  rw [Category.assoc,projection_map,← Category.assoc,← sing.map_comp]
  have eq : u ≫ TopCat.ofHom p.hom = (coneToSuspensionPair X ≫ flipPair X).map := by
    ext z
    refine Quotient.inductionOn z ?_
    rintro ⟨t,x⟩
    exact hp.2 (unitInterval.symm t) x
  rw [eq]
  rfl

private abbrev pullH {K L : Ch.{w}} (f : K ⟶ L) (k : ℤ) :=
  homologyMap ((contra F₂).map f.op) k

private theorem pull_comp {K L N : Ch.{w}} (f : K ⟶ L) (g : L ⟶ N) (k : ℤ)
    (x : (Chains.homCochains N F₂).homology k) :
    pullH (f ≫ g) k x = pullH f k (pullH g k x) := by
  unfold pullH
  rw [op_comp, CategoryTheory.Functor.map_comp, homologyMap_comp]
  rfl

private theorem boundaryEquation [T1Space X]
    (q : (coneSeq (BasedMap.id X)).X₃ ⟶ red (suspension X))
    (φ : sequence sing (conePair X) ⟶ coneSeq (BasedMap.id X))
    (ha : φ.τ₁ = fromBase X)
    (hb : φ.τ₃ ≫ q = relativeMap sing (coneToSuspensionPair X ≫ flipPair X))
    (h : DegreewiseShortExact ((coneSeq (BasedMap.id X)).op.map (contra F₂)))
    (t : DegreewiseShortExact (pairSeq (conePair X))) (k : ℤ)
    (x : Chains.reducedCohomology X F₂ k)
    (y : Chains.reducedCohomology (suspension X) F₂ (k+1))
    (hy : connecting h k (k+1) (by simp) x = pullH q (k+1) y) :
    connecting t k (k+1) (by simp) (pullH (fromBase X) k x) =
      pullH (relativeMap sing (coneToSuspensionPair X ≫ flipPair X)) (k+1) y := by
  let ψ := (contra F₂).mapShortComplex.map (ShortComplex.opMap φ)
  have e := (P202.ChainLES.naturality ψ h t).2.2 k (k+1) (by simp)
  have ee : pullH φ.τ₃ (k+1) (connecting h k (k+1) (by simp) x) =
      connecting t k (k+1) (by simp) (pullH φ.τ₁ k x) :=
    congrArg (fun g => g x) e
  rw [ha,hy,← pull_comp,hb] at ee
  exact ee.symm

private abbrev viaRel (P : JointGeometry.Homology.Specs.Pair.{w}) (k : ℤ)
    (a : Chains.relativeCohomology P F₂ k) :=
  (relativeIso P k).hom ((M.rel P).coh k a)

private theorem nativeBoundary (P : JointGeometry.Homology.Specs.Pair.{w})
    (h : DegreewiseShortExact (pairSeq P)) (k : ℤ)
    (z : Chains.singularCohomology P.sub F₂ k) :
    connecting (pairExact F₂ P) k (k+1) (by simp) (aug P.sub k ((M.abs P.sub).coh k z)) =
      viaRel M P (k+1) (connecting h k (k+1) (by simp) z) := by
  unfold viaRel
  rw [scalarBoundary M P h (P202.CohomologyPairs.short_exact F₂ F₂ P)]
  exact congrArg (fun f : HC F₂ P.sub k ⟶ reducedHCR F₂ P (k+1) =>
    f ((M.abs P.sub).coh k z)) (comparison_boundary P (pairExact F₂ P) k).symm

private theorem viaRel_map {P Q : JointGeometry.Homology.Specs.Pair.{w}} (f : P ⟶ Q)
    (k : ℤ) (x : Chains.relativeCohomology Q F₂ k) :
    viaRel M P k (pullH (relativeMap sing f) k x) =
      reducedPairCohomologyMap F₂ f k (viaRel M Q k x) := by
  unfold viaRel
  exact (congrArg ((relativeIso P k).hom) ((M.pair f k).2.2 x)).trans
    (congrArg (fun g : HCR F₂ Q k ⟶ reducedHCR F₂ P k => g ((M.rel Q).coh k x))
      (comparison_natural f k).symm)

private theorem aug_map {V W : TopCat.{w}} (f : V ⟶ W) (k : ℤ) :
    aug W k ≫ (reducedCohomologyFunctor F₂ k).map f.op =
      (cohomologyFunctor F₂ k).map f.op ≫ aug V k := by
  let F := dualComplexFunctor F₂ F₂ (ComplexShape.down ℤ) ⋙
    HomologicalComplex.homologyFunctor _ _ k
  let a := P202.AlexanderDuality.forgetAugmentation F₂
  change F.map (a W).op ≫ F.map ((reducedFunctor F₂ F₂).map f).op =
    F.map ((ordinaryFunctor F₂ F₂).map f).op ≫ F.map (a V).op
  rw [← F.map_comp,← F.map_comp,← op_comp,← op_comp,
    P202.AlexanderDuality.forgetAugmentation_naturality]

private theorem atBase [T1Space X] (k : ℤ) (x : Chains.reducedCohomology X F₂ k) :
    (reducedCohomologyFunctor F₂ k).map (coneBaseMap X).op
      (aug (conePair X).sub k ((M.abs (conePair X).sub).coh k (pullH (fromBase X) k x))) =
    localRed M X k x := by
  let P := pointPair X
  let z := pullH (projection sing P) k x
  let a := (M.abs X.space).coh k z
  have h : (M.abs (conePair X).sub).coh k (pullH (fromBase X) k x) =
      (cohomologyFunctor F₂ k).map (baseInv X).op a := by
    unfold fromBase
    rw [pull_comp]
    exact (M.space (baseInv X) k).2.2 z
  have hq : a = homologyMap (relativeToAbsolute F₂ F₂ P) k ((M.rel P).coh k x) :=
    (M.quotient P k).2.2 x
  have he : (cohomologyFunctor F₂ k).map (baseInv X).op ≫
      (cohomologyFunctor F₂ k).map (coneBaseMap X).op = 𝟙 _ := by
    let e : X.space ≅ (conePair X).sub := TopCat.isoOfHomeo (coneBaseHomeomorph X)
    exact ((cohomologyFunctor F₂ k).mapIso e.op).inv_hom_id
  rw [h]
  refine (congrArg (fun g : HC F₂ (conePair X).sub k ⟶ reducedHC F₂ X.space k =>
    g ((cohomologyFunctor F₂ k).map (baseInv X).op a)) (aug_map (coneBaseMap X) k)).trans ?_
  change aug X.space k (((cohomologyFunctor F₂ k).map (baseInv X).op ≫
      (cohomologyFunctor F₂ k).map (coneBaseMap X).op) a) = _
  rw [he, ModuleCat.id_apply,hq]
  exact congrArg (fun g : HCR F₂ P k ⟶ reducedHC F₂ P.space k => g ((M.rel P).coh k x))
    (comparison_projection P (pairExact F₂ P) k).symm

open private reducedPairProjection_natural
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private theorem atSuspension (k : ℤ) (y : Chains.reducedCohomology (suspension X) F₂ k)
    (c : reducedHC F₂ (suspension X).space k ≅ reducedHCR F₂ (conePair X) k)
    (hc : reducedPairProjection F₂ (pointPair (suspension X)) k ≫ c.hom =
      (reducedRelativeCohomologyFunctor F₂ k).map (coneToSuspensionPair X).op) :
    viaRel M (conePair X) k (pullH (relativeMap sing (coneToSuspensionPair X ≫ flipPair X)) k y) =
      c.hom (pullback F₂ k (Cofiber.reflect X) (localRed M (suspension X) k y)) := by
  rw [viaRel_map]
  let P := pointPair (suspension X)
  let F := reducedRelativeCohomologyFunctor F₂ k
  have e : F.map (coneToSuspensionPair X ≫ flipPair X).op =
      reducedPairProjection F₂ P k ≫ pullback F₂ k (Cofiber.reflect X) ≫ c.hom := by
    rw [op_comp,F.map_comp,← hc,← Category.assoc,← Category.assoc]
    exact congrArg (fun g => g ≫ c.hom) (reducedPairProjection_natural F₂ (flipPair X) k).symm
  exact congrArg (fun g => g (viaRel M P k y)) e

theorem coneComparison {U : ReducedFamily.{w}} (hu : Suspension U) :
    ConeComparison M U := by
  obtain ⟨e,_,cal,comm⟩ := hu
  intro Y hY
  obtain ⟨C⟩ := hY
  obtain ⟨D,⟨hD,_⟩,_⟩ := cwComparison Y C
  let W := BasedCW.mk Y C.val.hausdorff D hD
  letI : T2Space Y := C.val.hausdorff
  let f := BasedMap.id Y
  obtain ⟨p,q,hp,hq,H⟩ := Ordinary.cones.{w,0} f ⟨C⟩ ⟨C⟩
  obtain ⟨_,hqiso⟩ := (H F₂).2
  obtain ⟨_,h,hi⟩ := Ordinary.suspensionIso Y ⟨C⟩ F₂
  refine ⟨p,q,h,Cofiber.reflect Y,e W,hp,hq,fun _ _ => rfl,?_,comm W⟩
  intro k
  refine ⟨(hi k).2, (quasiIsoAt_iff_isIso_homologyMap _ _).mp (hqiso.quasiIsoAt _),?_⟩
  intro x y hy
  let P := conePair Y
  obtain ⟨φ,ha,hb⟩ := coneDiagram Y p q hp hq
  obtain ⟨t,_⟩ := (Ordinary.pairs P F₂).2
  have eq := boundaryEquation Y q φ ha hb h t k x y hy
  obtain ⟨c,hc,he⟩ := cal W k (pairExact F₂ P)
  let z := pullH (fromBase Y) k x
  let a := aug P.sub k ((M.abs P.sub).coh k z)
  apply (ModuleCat.mono_iff_injective c.hom).mp inferInstance
  rw [← atBase M Y k x]
  exact (congrArg (fun g : reducedHC F₂ P.sub k ⟶ reducedHCR F₂ P (k+1) => g a) he).trans
    ((nativeBoundary M P t k z).trans ((congrArg (viaRel M P (k+1)) eq).trans
      (atSuspension M Y (k+1) y c hc)))

theorem squares : CupSquaresSpec.squares.{w} := by
  obtain ⟨D,A,R,U,hD,haw,l⟩ := JointGeometry.Squares.squares.{w}
  obtain ⟨N,hc,hx,_⟩ := ProductsCoefficients.scalarComparison.{0,w} OrdinaryProducts.comparison F₂
  have hs := JointGeometry.Cartan.suspensionCompatibility D A R U hD haw l
  exact ⟨D,A,R,U,N,hD,haw,l,JointGeometry.Cartan.externalCartan D A R U hD haw l,
    JointGeometry.Cartan.internalCartan D A R U hD haw l,hs,
    JointGeometry.Cartan.connectingCompatibility D A R U hD haw l,consistency l,hc,hx,
    coneComparison N hs⟩

end IndexGeometry.TOP05.CupSquares
