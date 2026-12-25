import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression_FiberEdge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_CohomologyRing
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.HomologyCrossProduct
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages
open scoped TensorProduct

universe u

namespace JointGeometry.Transgression.FiberEdge

open JointGeometry.Transgression.Specs
open EMSpaces.Specs (F₂ HasHomotopyGroups)
open Homology.Specs
open Spectra.Specs (BasedCW)
open PathLayers.Specs (stage stageSet stageToTotal endpoint fiber skeletonBelow)
open PathSerre.Specs (Cochains pathCochains IsSkeletal LayerComparison cochainRestriction)
open FilteredPages.Specs (classOf)
open P202Specs.CohomologyPairs (cochainSequence)

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private abbrev skeletalPair (B : BasedCW.{u}) (p : ℕ) : Pair.{u} :=
  ⟨B.space, stageSet (𝟙 B.space) p⟩

private theorem point_mem_skeleton (B : BasedCW.{u}) (p : ℕ) (hp : 0 < p) :
    B.point ∈ (skeletalPair B p).subspace := by
  letI := B.hausdorff
  letI := B.cells
  rcases B.pointCell with ⟨j, hj⟩
  change B.point ∈ Topology.CWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) p
  exact Topology.CWComplex.mem_skeletonLT_iff.mpr ⟨0, by exact_mod_cast hp, j, hj⟩

private theorem homologyMap_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    homologyMap f k (K.homologyπ k x) = L.homologyπ k (cyclesMap f k x) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f k) x

private theorem iCycles_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    L.iCycles k (cyclesMap f k x) = f.f k (K.iCycles k x) :=
  ConcreteCategory.congr_hom (cyclesMap_i f k) x

private theorem cochainRestriction_zero {B : BasedCW.{u}} {X : TopCat.{u}}
    (f : X ⟶ B.space) (k : ℤ) (a : (Cochains X).X k) :
    (cochainRestriction f 0).f k a = 0 := by
  let Y := stage f 0
  letI : IsEmpty Y := ⟨fun y => by
    letI := B.hausdorff
    letI := B.cells
    have hy : f y.1 ∈
        Topology.CWComplex.skeletonLT (Set.univ : Set B.toBasedSpace) 0 := y.2
    obtain ⟨m, hm, _, _⟩ := Topology.CWComplex.mem_skeletonLT_iff.mp hy
    exact not_lt_zero hm⟩
  have hY := P202.SingularDegreeZero.emptyOrdinaryX F₂ F₂ Y k
  let D := P202Specs.CohomologyPairs.dualFunctor F₂ F₂
  have hz : IsZero ((Cochains Y).X k) := D.map_isZero (IsZero.op hY)
  exact ConcreteCategory.congr_hom (hz.eq_of_tgt ((cochainRestriction f 0).f k) 0) a

/-- Compare the first-page representative with its relative cocycle. -/
theorem firstLayer_representative {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (L : PathSerre.Specs.LayerComparison (PathLayers.Specs.endpoint B) F)
    (p : ℕ) (k : ℤ) (a : (pathCochains B).X k)
    (v : FilteredPages.Specs.object D 1 p k)
    (hv : RepresentsOnPage D 1 p k a v) :
    let Q := PathLayers.Specs.layer (PathLayers.Specs.endpoint B) p
    let S := cochainSequence F₂ F₂ Q
    ∃ z : S.X₁.cycles k,
      S.X₁.homologyπ k z =
        ((C.firstIso p k) ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)).hom v ∧
      S.f.f k (S.X₁.iCycles k z) =
        (PathSerre.Specs.cochainRestriction (PathLayers.Specs.endpoint B) ((p+1 : ℕ) : ℤ)).f k a := by
  obtain ⟨w, hw, rfl⟩ := hv
  let Q := PathLayers.Specs.layer (PathLayers.Specs.endpoint B) p
  let S := cochainSequence F₂ F₂ Q
  let G := F.graded p
  let t := FilteredPage.gradedRepresentative F p k (FilteredPage.almost F 1 p k) inf_le_left
  let u := G.liftCycles t (k+1) (by simp) (PageCohomology.firstRepresentative_cycle F p k) w
  let z := cyclesMap (L.iso p).hom k u
  refine ⟨z, ?_, ?_⟩
  · change S.X₁.homologyπ k z =
      homologyMap (L.iso p).hom k ((C.firstIso p k).hom (classOf D 1 p k w))
    have hfirst := ConcreteCategory.congr_hom (C.firstIso_formula p k) w
    change (C.firstIso p k).hom (classOf D 1 p k w) = G.homologyπ k u at hfirst
    exact (homologyMap_apply_cycle (L.iso p).hom k u).symm.trans
      (congrArg (homologyMap (L.iso p).hom k) hfirst.symm)
  · have hu : G.iCycles k u = t w :=
      ConcreteCategory.congr_hom (G.liftCycles_i t (k+1) (by simp) _) w
    change S.f.f k (((relativeCochains F₂).obj (op Q)).iCycles k (cyclesMap (L.iso p).hom k u)) = _
    rw [iCycles_apply_cycle, hu]
    let f := Subobject.ofLE (FilteredPage.almost F 1 p k) (F.piece p k) inf_le_left
    have hq := ConcreteCategory.congr_hom (congrArg (fun h => h.f k) (L.restriction p)) (f w)
    change S.f.f k ((L.iso p).hom.f k ((F.projection p).f k (f w))) =
      (PathSerre.Specs.cochainRestriction (PathLayers.Specs.endpoint B) ((p+1 : ℕ) : ℤ)).f k
        ((F.piece p k).arrow (f w)) at hq
    have hw' : (F.piece p k).arrow (f w) = a :=
      (ConcreteCategory.congr_hom (Subobject.ofLE_arrow inf_le_left) w).trans hw
    exact hq.trans (congrArg _ hw')


section DegreeZero

open P202Specs.SingularChains (Simplex simplexEquiv)
open P202Specs.CupProduct (cocycleValue oneCochain)
open PathLayers.Specs (fiber)

private theorem cohomologyUnit_eq (X : TopCat.{u}) :
    cohomologyUnit X = (PathSerre.Specs.Cochains X).homologyπ 0 (P202.CupProduct.unitCycle F₂ X) := by
  obtain ⟨z, hv, hc⟩ := (CohomologyRing.Specs.naturalRing.ring X).unit_represents
  have hz : z = P202.CupProduct.unitCycle F₂ X :=
    P202.CupProduct.cocycleValue_injective F₂ X 0
      (hv.trans (P202.CupProduct.cocycleValue_unitCycle F₂ X).symm)
  exact hc.trans (congrArg ((PathSerre.Specs.Cochains X).homologyπ 0) hz)

theorem cohomologyUnit_ne_zero (X : TopCat.{u}) [Nonempty X] : cohomologyUnit X ≠ 0 := by
  intro hz
  rw [cohomologyUnit_eq, P202.CupProduct.homologyπ_eq_zero_iff_zero] at hz
  let s : Simplex X 0 := (simplexEquiv X 0).symm (ContinuousMap.const _ (Classical.arbitrary X))
  have he : oneCochain F₂ X = 0 := by
    rw [← P202.CupProduct.cocycleValue_unitCycle, hz]
    exact map_zero (P202.CupProduct.cocycleValueLinear F₂ X 0)
  have hh := LinearMap.congr_fun he (Finsupp.single s 1)
  change P202Specs.SingularChains.augmentationLinear F₂ F₂ X (Finsupp.single s 1) = 0 at hh
  rw [P202.SingularChains.augmentationLinear_single] at hh
  exact one_ne_zero hh

theorem cohomology_finrank_zero_degree (X : TopCat.{u}) [PathConnectedSpace X] :
    Module.finrank F₂ (HC F₂ X 0) = 1 := by
  obtain ⟨h₀⟩ := P202.SingularDegreeZero.degreeZero F₂ F₂ X
  let e : H F₂ X 0 ≃ₗ[F₂] F₂ :=
    h₀.trans (Finsupp.uniqueLinearEquiv F₂ F₂ (Classical.arbitrary (ZerothHomotopy X)))
  let ev := kronecker F₂ X 0
  have hev := (P202.UniversalCoefficients.field_duality F₂).1 X 0
  let d : (H F₂ X 0 →ₗ[F₂] F₂) ≃ₗ[F₂] (F₂ →ₗ[F₂] F₂) :=
    LinearEquiv.arrowCongr e (LinearEquiv.refl F₂ F₂)
  let f : HC F₂ X 0 ≃ₗ[F₂] (F₂ →ₗ[F₂] F₂) := (LinearEquiv.ofBijective ev hev).trans d
  refine f.finrank_eq.trans ?_
  exact (Subspace.dual_finrank_eq (K := F₂) (V := F₂)).trans (Module.finrank_self F₂)

theorem exists_smul_cohomologyUnit (X : TopCat.{u}) [PathConnectedSpace X]
    (a : HC F₂ X 0) : ∃ t : F₂, t • cohomologyUnit X = a :=
  (finrank_eq_one_iff_of_nonzero' (cohomologyUnit X) (cohomologyUnit_ne_zero X)).mp
    (cohomology_finrank_zero_degree X) a

end DegreeZero

theorem exists_step_cycle (B : BasedCW.{u}) {G : Filtration (Cochains B.space)}
    (hG : IsSkeletal (𝟙 B.space) G) (p : ℕ) (k : ℤ) (b : (Cochains B.space).cycles k)
    (hb : (cochainRestriction (𝟙 B.space) p).f k ((Cochains B.space).iCycles k b) = 0) :
    ∃ z : (G.step p).cycles k, cyclesMap (G.inclusion p) k z = b := by
  let K := Cochains B.space
  let J := G.step p
  let f := G.inclusion p
  have he : K.iCycles k b ∈ carrier (G.piece p k) := by
    rw [hG, mem_carrier_kernel]
    exact hb
  obtain ⟨v, hv⟩ := (mem_carrier_iff _ _).mp he
  have hd : J.d k (k+1) v = 0 := by
    apply (ModuleCat.mono_iff_injective (G.piece p (k+1)).arrow).mp inferInstance
    have hc := ConcreteCategory.congr_hom (f.comm k (k+1)).symm v
    change (G.piece p (k+1)).arrow (J.d k (k+1) v) =
      K.d k (k+1) ((G.piece p k).arrow v) at hc
    rw [hc, hv, map_zero]
    exact ConcreteCategory.congr_hom (K.iCycles_d k (k+1)) b
  let z := J.cyclesMk v (k+1) (by simp) hd
  refine ⟨z, ?_⟩
  apply (ModuleCat.mono_iff_injective (K.iCycles k)).mp inferInstance
  rw [iCycles_apply_cycle]
  exact (congrArg (f.f k) (J.i_cyclesMk v _ _ hd)).trans hv

section SourceEdge

open PathLayers.Specs (layer endpoint fiber Cell disk diskProduct characteristic cellProbe layerEval fiberEval)
open PathSerre.Specs (Cochains LayerComparison SecondPage SecondPageNormalized FirstQuadrant)
open FilteredPages.Specs (FilteredPairing PagePairing object)
open scoped TensorProduct

theorem sourceTensor_surjective {B : BasedCW.{u}} [PathConnectedSpace B.space] (d : ℕ) :
    Function.Surjective (fun x : HC F₂ (fiber B) d => cohomologyUnit B.space ⊗ₜ[F₂] x) := by
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul a x =>
      obtain ⟨c, rfl⟩ := exists_smul_cohomologyUnit B.space a
      exact ⟨c • x, (TensorProduct.tmul_smul _ _ _).trans (TensorProduct.smul_tmul' _ _ _).symm⟩
  | add t s ht hs =>
      obtain ⟨x, rfl⟩ := ht
      obtain ⟨y, rfl⟩ := hs
      exact ⟨x+y, TensorProduct.tmul_add _ _ _⟩

/-- In filtration zero there are no incoming first-page boundaries, so the
page-two edge has a unique first-page cycle representative. -/
def sourcePageIso {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D) (hq : FirstQuadrant D) (k : ℤ) :
    object D 2 ((-1 : ℤ)+1) ((k-1)+1) ≅
      (PageCohomology.shortComplex F D 1 (by omega) (-1) (k-1)).cycles := by
  let S := PageCohomology.shortComplex F D 1 (by omega) (-1) (k-1)
  have hz : IsZero S.X₁ := hq 1 (-1) (k-1) le_rfl (Or.inl (by omega))
  exact C.nextIso 1 (by omega) (-1) (k-1) ≪≫ (S.asIsoHomologyπ (hz.eq_of_src _ _)).symm

end SourceEdge
open scoped unitInterval in
private abbrev clampTime : ℝ → I := Set.projIcc 0 1 zero_le_one

section LoopTransport

open scoped unitInterval
open PathLayers.Specs (fiber)

private def appendLoop {B : BasedCW.{u}} (s : Path B.point B.point) :
    fiber B ⟶ fiber B :=
  TopCat.ofHom ⟨fun z => z.trans s, continuous_id.path_trans continuous_const⟩

/-- Appending a nullhomotopic loop is homotopic to the identity on the
compact-open loop space, through maps of loop spaces. -/
theorem appendLoop_homotopic_ident {B : BasedCW.{u}} (s : Path B.point B.point)
    (hs : s.Homotopic (Path.refl B.point)) :
    (appendLoop s).hom.Homotopic (ContinuousMap.id (fiber B)) := by
  obtain ⟨h⟩ := hs
  let u (p : I × fiber B) : Path B.point B.point := p.2.trans (h.eval p.1)
  have hu : Continuous u := by
    have hh : Continuous (fun t : I => h.eval t) := Path.continuous_uncurry_iff.mp h.continuous
    exact (continuous_snd : Continuous (fun p : I × Path B.point B.point => p.2)).path_trans
      (hh.comp continuous_fst)
  have H₁ : (appendLoop s).hom.Homotopy (appendLoop (Path.refl B.point)).hom :=
    ⟨⟨u, hu⟩, fun z => congrArg z.trans h.eval_zero, fun z => congrArg z.trans h.eval_one⟩
  let v (p : I × fiber B) : Path B.point B.point := (Path.Homotopy.transRefl p.2).eval p.1
  let u₁ : I → I := fun t => ⟨Path.Homotopy.transReflReparamAux t,
    Path.Homotopy.transReflReparamAux_mem_I t⟩
  have hc : Continuous u₁ := Path.Homotopy.continuous_transReflReparamAux.subtype_mk _
  let t (p : (I × fiber B) × I) : I :=
    clampTime ((p.1.1 : ℝ) * (p.2 : ℝ) +
      (unitInterval.symm p.1.1 : ℝ) * (u₁ p.2 : ℝ))
  have ht : Continuous t := continuous_projIcc.comp
    (((continuous_subtype_val.comp continuous_fst.fst).mul (continuous_subtype_val.comp continuous_snd)).add
      (((continuous_subtype_val.comp unitInterval.continuous_symm).comp continuous_fst.fst).mul
        ((continuous_subtype_val.comp hc).comp continuous_snd)))
  have hv : Continuous v := by
    apply Path.continuous_uncurry_iff.mp
    have h := (continuous_fst.snd :
      Continuous (fun p : (I × Path B.point B.point) × I => p.1.2)).eval ht
    refine h.congr ?_
    intro p
    change p.1.2 (t p) = v p.1 p.2
    symm
    unfold v t Path.Homotopy.transRefl Path.Homotopy.eval Path.Homotopy.symm Path.Homotopy.reparam
    change p.1.2 _ = p.1.2 _
    congr 1
    apply Subtype.ext
    have hm : (p.1.1 : ℝ) * (p.2 : ℝ) +
        (unitInterval.symm p.1.1 : ℝ) * (u₁ p.2 : ℝ) ∈ I :=
      convex_Icc _ _ p.2.2 (u₁ p.2).2
        p.1.1.2.1 (unitInterval.symm p.1.1).2.1 (by simp)
    have he := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hm)
    simpa [u₁] using he.symm
  have H₂ : (appendLoop (Path.refl B.point)).hom.Homotopy (ContinuousMap.id (fiber B)) :=
    ⟨⟨v, hv⟩, fun z => (Path.Homotopy.transRefl z).eval_zero, fun z => (Path.Homotopy.transRefl z).eval_one⟩
  exact ⟨H₁.trans H₂⟩

end LoopTransport


section VertexRestriction

open PathLayers.Specs (layer endpoint fiber stage stageToTotal)
open PathSerre.Specs (LayerComparison cochainRestriction Cochains)
open FilteredPages.Specs (object)

/-- The loop at the chosen vertex lies in the inverse image of the
zero-skeleton. -/
def loopToFirstStage (B : BasedCW.{u}) : fiber B ⟶ stage (endpoint B) 1 :=
  TopCat.ofHom ⟨fun x =>
    ⟨(loopToSubspace B x).val, by
      have h : endpoint B (loopToSubspace B x).val = B.point := (loopToSubspace B x).property
      change endpoint B (loopToSubspace B x).val ∈ (skeletalPair B 1).subspace
      rw [h]
      exact point_mem_skeleton B 1 (by omega)⟩,
    (continuous_subtype_val.comp (loopToSubspace B).hom.continuous).subtype_mk _⟩

/-- The first-page class of a corrected cochain restricts to the specified
fiber class under the absolute comparison of the zero layer. -/
theorem firstPage_restricts_to_fiber {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    (d : ℕ) (a : (pathCochains B).X (d : ℤ)) (u : object D 1 0 d)
    (ha : RepresentsOnPage D 1 0 d a u)
    (z : (Cochains (pathPair B).sub).cycles (d : ℤ))
    (hz : ((cochains F₂).map (pathPair B).inclusion.op).f d a = (Cochains (pathPair B).sub).iCycles d z) :
    (cohomologyFunctor F₂ d).map (loopToFirstStage B).op
      (pairToAbsolute (layer (endpoint B) 0) d
        (((C.firstIso 0 d) ≪≫ (homologyFunctor _ _ (d : ℤ)).mapIso (L.iso 0)).hom u)) =
    (cohomologyFunctor F₂ d).map (loopToSubspace B).op
      ((Cochains (pathPair B).sub).homologyπ d z) := by
  let Q := layer (endpoint B) 0
  let S := cochainSequence F₂ F₂ Q
  let g := (cochains F₂).map (loopToFirstStage B).op
  let j := (cochains F₂).map (loopToSubspace B).op
  let i := (cochains F₂).map (pathPair B).inclusion.op
  obtain ⟨v, hv, hres⟩ := firstLayer_representative C L 0 d a u ha
  change S.X₁.homologyπ d v =
    ((C.firstIso 0 d) ≪≫ (homologyFunctor _ _ (d : ℤ)).mapIso (L.iso 0)).hom u at hv
  rw [← hv]
  change homologyMap g d (homologyMap S.f d (S.X₁.homologyπ d v)) =
    homologyMap j d ((Cochains (pathPair B).sub).homologyπ d z)
  calc
    _ = homologyMap (S.f ≫ g) d (S.X₁.homologyπ d v) :=
      (ConcreteCategory.congr_hom (homologyMap_comp S.f g (d : ℤ)) (S.X₁.homologyπ d v)).symm
    _ = _ := ?_
  have he : loopToFirstStage B ≫ stageToTotal (endpoint B) 1 =
      loopToSubspace B ≫ (pathPair B).inclusion := rfl
  have hcoch : cochainRestriction (endpoint B) 1 ≫ g = i ≫ j := by
    change (cochains F₂).map (stageToTotal (endpoint B) 1).op ≫
      (cochains F₂).map (loopToFirstStage B).op =
        (cochains F₂).map (pathPair B).inclusion.op ≫ (cochains F₂).map (loopToSubspace B).op
    rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp, he]
  have hc : cyclesMap (S.f ≫ g) (d : ℤ) v = cyclesMap j (d : ℤ) z := by
    apply (ModuleCat.mono_iff_injective ((Cochains (fiber B)).iCycles (d : ℤ))).mp inferInstance
    rw [iCycles_apply_cycle, iCycles_apply_cycle]
    change g.f d (S.f.f d (S.X₁.iCycles d v)) = j.f d ((Cochains (pathPair B).sub).iCycles d z)
    change S.f.f d (S.X₁.iCycles d v) = (cochainRestriction (endpoint B) 1).f d a at hres
    rw [hres, ← hz]
    exact ConcreteCategory.congr_hom (congrArg (fun h => h.f (d : ℤ)) hcoch) a
  exact (homologyMap_apply_cycle (S.f ≫ g) d v).trans
    ((congrArg ((Cochains (fiber B)).homologyπ d) hc).trans (homologyMap_apply_cycle j d z).symm)

end VertexRestriction


section BasepointCell

open scoped unitInterval
open PathLayers.Specs (Cell disk diskProduct fiber layer endpoint characteristic IsDiskLift)

private def zeroDiskPoint : (disk 0 : Pair.{u}).space := ⟨⟨0, by simp⟩⟩

private theorem zeroDisk_subsingleton : Subsingleton (disk 0 : Pair.{u}).space := by
  refine ⟨fun x y => ULift.ext ?_⟩
  apply Subtype.ext
  exact Subsingleton.elim _ _

theorem exists_basepoint_characteristic (B : BasedCW.{u}) :
    ∃ i : Cell B 0, ∀ z : (disk 0).space,
      ((characteristic B 0 i).map z).val = B.point := by
  letI := B.hausdorff
  letI := B.cells
  obtain ⟨i, hi⟩ := B.pointCell
  obtain ⟨x, hx, he⟩ := hi
  refine ⟨i, fun z => ?_⟩
  change Topology.CWComplex.map (C := Set.univ) 0 i z.down.val = B.point
  rw [Subsingleton.elim z.down.val x]
  exact he

/-- At the chosen vertex, the normalized disk lift appends a fixed loop
before the literal inclusion into the first stage. -/
theorem vertex_disk_lift_restricts {B : BasedCW.{u}} (i : Cell B 0)
    (hi : ∀ z : (disk 0).space, ((characteristic B 0 i).map z).val = B.point)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : IsDiskLift B 0 i l) :
    ∃ s : Path B.point B.point, ∀ z : (disk 0).space × fiber B,
      l.map z = loopToFirstStage B (z.2.trans s) := by
  obtain ⟨s, hs⟩ := hl
  let b := zeroDiskPoint.{u}
  let t := (s b).cast rfl (hi b).symm
  refine ⟨t, fun ⟨v, x⟩ => ?_⟩
  haveI := zeroDisk_subsingleton.{u}
  rw [Subsingleton.elim v b]
  apply Subtype.ext
  apply Subtype.ext
  ext a
  exact hs b x a

end BasepointCell


section VertexEvaluation

open PathLayers.Specs (Cell disk diskProduct emptyPair layer characteristic cellProbe layerEval fiberEval)
open Top03Specs.HomologyCrossProduct (unionPair absoluteToRelative homologyCrossProduct)
open P202Specs.AlexanderWhitney (productSpace firstProjection secondProjection)

private theorem unit_pullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (cohomologyFunctor F₂ 0).map f.op (cohomologyUnit Y) = cohomologyUnit X := by
  rw [cohomologyUnit_eq Y, cohomologyUnit_eq X]
  exact P202.CupProduct.unitClass_pullback F₂ f

private theorem evaluation_projection (Q : Pair.{u}) (k : ℕ)
    (b : HCR F₂ Q k) (w : H F₂ Q.space k) :
    layerEval Q k b (absoluteToRelative F₂ Q k w) =
      kronecker F₂ Q.space k (pairToAbsolute Q k b) w := by
  have h := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
    (P202Specs.RelativeSingularChains.projection (chains F₂) Q) LinearMap.id (k : ℤ) b w
  rw [P202.UniversalCoefficientsCohomology.dualMap_id] at h
  exact h.symm

private theorem evaluation_pairMap (Q R : Pair.{u}) (f : Q ⟶ R) (k : ℕ)
    (b : HCR F₂ R k) (w : H F₂ Q.space k) :
    layerEval R k b ((relativeHomologyFunctor F₂ k).map f (absoluteToRelative F₂ Q k w)) =
      kronecker F₂ Q.space k ((cohomologyFunctor F₂ k).map f.map.op (pairToAbsolute R k b)) w := by
  have h := P202Specs.RelativeSingularChains.projection_map (chains F₂) f
  have hh := congrArg (fun a => homologyMap a (k : ℤ)) h
  rw [homologyMap_comp, homologyMap_comp] at hh
  have hw := ConcreteCategory.congr_hom hh w
  change (relativeHomologyFunctor F₂ k).map f (absoluteToRelative F₂ Q k w) =
    absoluteToRelative F₂ R k ((homologyFunctor F₂ k).map f.map w) at hw
  rw [hw, evaluation_projection]
  exact (CohomologyRing.evaluationNaturality.1 f.map k _ w).symm

private theorem disk_zero_empty : (disk 0 : Pair.{u}).subspace = ∅ := by
  ext x
  have hx : x.down.val = 0 := Subsingleton.elim _ _
  change x.down.val ∈ Metric.sphere 0 1 ↔ False
  rw [hx, Metric.mem_sphere, dist_self]
  norm_num

private theorem unit_evaluation_one (X : TopCat.{u}) [PathConnectedSpace X]
    (w : H F₂ X 0) (hw : w ≠ 0) :
    kronecker F₂ X 0 (cohomologyUnit X) w = 1 := by
  have hne : kronecker F₂ X 0 (cohomologyUnit X) w ≠ 0 := by
    intro hz
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero F₂ hw
    obtain ⟨b, hb⟩ := ((P202.UniversalCoefficients.field_duality F₂).1 X 0).surjective f
    obtain ⟨t, ht⟩ := exists_smul_cohomologyUnit X b
    apply hf
    change kronecker F₂ X 0 b = f at hb
    rw [← hb, ← ht, map_smul, LinearMap.smul_apply, hz, smul_zero]
  generalize he : kronecker F₂ X 0 (cohomologyUnit X) w = v at hne ⊢
  fin_cases v <;> simp_all

private theorem disk_generator_lift (g : HR F₂ (disk 0 : Pair.{u}) 0) (hg : g ≠ 0) :
    ∃ w : H F₂ (disk 0 : Pair.{u}).space 0,
      absoluteToRelative F₂ (disk 0) 0 w = g ∧
      kronecker F₂ (disk 0 : Pair.{u}).space 0 (cohomologyUnit _) w = 1 := by
  have he : (disk 0 : Pair.{u}) = P202Specs.GoodPairQuotient.emptyPair (disk 0 : Pair.{u}).space := by
    cases h : (disk 0 : Pair.{u})
    rename_i X A
    have hh := disk_zero_empty.{u}
    rw [h] at hh
    change A = ∅ at hh
    subst A
    rfl
  have hi : IsIso (absoluteToRelative F₂ (disk 0 : Pair.{u}) 0) := by
    rw [he]
    exact inferInstanceAs (IsIso (homologyMap
      (P202.GoodPairQuotient.emptyRelativeIso F₂ (disk 0 : Pair.{u}).space).inv (0 : ℤ)))
  letI := hi
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective _).mp
    (inferInstance : Epi (absoluteToRelative F₂ (disk 0 : Pair.{u}) 0)) g
  have wn : w ≠ 0 := fun hz => hg (by rw [← hw, hz, map_zero])
  letI := zeroDisk_subsingleton.{u}
  letI : Nonempty (disk 0 : Pair.{u}).space := ⟨zeroDiskPoint⟩
  letI : PathConnectedSpace (disk 0 : Pair.{u}).space :=
    ⟨inferInstance, fun x y => ⟨(Path.refl x).cast rfl (Subsingleton.elim y x)⟩⟩
  exact ⟨w, hw, unit_evaluation_one _ w wn⟩

private theorem cup_unit_left (X : TopCat.{u}) (d : ℕ) (b : HC F₂ X d) :
    HEq (cup F₂ X 0 d (cohomologyUnit X) b) b := by
  let R := CohomologyRing.Specs.naturalRing.ring X
  letI := R.gradedRing
  have h := one_mul (GradedMonoid.mk (A := P202Specs.CupProduct.H F₂ X) d b)
  change (⟨0+d, GradedMonoid.GMul.mul (cohomologyUnit X) b⟩ :
    GradedMonoid (P202Specs.CupProduct.H F₂ X)) = ⟨d, b⟩ at h
  rw [R.product_eq] at h
  exact (Sigma.mk.inj h).2

private theorem cross_zero_degree (X Y : TopCat.{u}) (d : ℕ)
    (g : H F₂ X 0) (hg : kronecker F₂ X 0 (cohomologyUnit X) g = 1)
    (b : HC F₂ Y d) (w : H F₂ Y d) :
    kronecker F₂ (productSpace X Y) d ((cohomologyFunctor F₂ d).map
      (secondProjection X Y).op b)
      (reindex (fun _ k => H F₂ (productSpace X Y) k) (rfl : (0 : ℤ) = 0) (by rw [Nat.zero_add])
        (homologyCross F₂ X Y 0 d (g ⊗ₜ[F₂] w))) =
    kronecker F₂ Y d b w := by
  have h := CohomologyRing.crossEvaluation X Y 0 d (cohomologyUnit X) b g w
  change kronecker F₂ (productSpace X Y) ((0+d : ℕ) : ℤ)
    (cohomologyCross F₂ X Y 0 d (cohomologyUnit X) b)
    (homologyCross F₂ X Y 0 d (g ⊗ₜ[F₂] w)) =
      kronecker F₂ X 0 (cohomologyUnit X) g * kronecker F₂ Y d b w at h
  rw [hg, one_mul] at h
  have he : HEq (cohomologyCross F₂ X Y 0 d (cohomologyUnit X) b)
      ((cohomologyFunctor F₂ d).map (secondProjection X Y).op b) := by
    unfold cohomologyCross
    rw [show P202Specs.CupProduct.hPullback F₂ (firstProjection X Y) 0
        (cohomologyUnit X) = cohomologyUnit (productSpace X Y) from unit_pullback _]
    exact cup_unit_left _ d _
  let k : ℤ := ((0+d : ℕ) : ℤ)
  have move {i j : ℤ} (e : i = j) (c : HC F₂ (productSpace X Y) i)
      (c' : HC F₂ (productSpace X Y) j) (v : H F₂ (productSpace X Y) i)
      (ec : HEq c c') :
      kronecker F₂ (productSpace X Y) i c v =
        kronecker F₂ (productSpace X Y) j c'
          (reindex (fun _ k => H F₂ (productSpace X Y) k) (rfl : (0 : ℤ) = 0) e v) := by
    subst j
    cases ec
    rfl
  exact (move (show k = d by simp [k]) _ _ _ he).symm.trans h


private theorem loop_nullhomotopic (n : ℕ) (hn : 1 ≤ n) (B : BasedCW.{u})
    (hB : HasHomotopyGroups (n+1) B) (s : Path B.point B.point) :
    s.Homotopic (Path.refl B.point) := by
  letI : Subsingleton (HomotopyGroup.Pi 1 B.toBasedSpace B.point) := hB.1 0 (by omega)
  letI : Subsingleton (FundamentalGroup B.toBasedSpace B.point) :=
    HomotopyGroup.pi1EquivFundamentalGroup.surjective.subsingleton
  have h : (End.of (FundamentalGroupoid.fromPath ⟦s⟧) : FundamentalGroup B.toBasedSpace B.point) =
    End.of (FundamentalGroupoid.fromPath ⟦Path.refl B.point⟧) := Subsingleton.elim _ _
  exact Quotient.eq.mp
    (congrArg (fun g : FundamentalGroup B.toBasedSpace B.point => FundamentalGroupoid.toPath g.asHom) h)

private theorem vertex_pullback {B : BasedCW.{u}} (i : Cell B 0)
    (hi : ∀ z : (disk 0).space, ((characteristic B 0 i).map z).val = B.point)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : PathLayers.Specs.IsDiskLift B 0 i l)
    (hn : ∀ s : Path B.point B.point, s.Homotopic (Path.refl B.point))
    (k : ℤ) (b : HC F₂ (layer (endpoint B) 0).space k) :
    (cohomologyFunctor F₂ k).map l.map.op b =
      (cohomologyFunctor F₂ k).map (secondProjection (disk 0).space (fiber B)).op
        ((cohomologyFunctor F₂ k).map (loopToFirstStage B).op b) := by
  obtain ⟨s, hs⟩ := vertex_disk_lift_restricts i hi l hl
  let pr := secondProjection (disk 0).space (fiber B)
  let j := loopToFirstStage B
  have he : l.map = pr ≫ appendLoop s ≫ j := by
    apply TopCat.ext
    exact hs
  obtain ⟨hom⟩ := appendLoop_homotopic_ident s (hn s)
  let T := cohomologyFunctor F₂ k
  have hm := (P202.CohomologyPairs.homotopy_invariant F₂ F₂).1
    (show TopCat.Homotopy (appendLoop s) (𝟙 (fiber B)) from hom) k
  change T.map (appendLoop s).op = T.map (𝟙 (fiber B)).op at hm
  calc
    _ = T.map pr.op (T.map (appendLoop s).op (T.map j.op b)) := by
      rw [he, op_comp, op_comp, Functor.map_comp, Functor.map_comp]
      rfl
    _ = _ := by rw [hm, op_id, T.map_id, ModuleCat.id_apply]

private def restrictVertex (B : BasedCW.{u}) (k : ℤ)
    (b : HCR F₂ (layer (endpoint B) 0) k) : HC F₂ (fiber B) k :=
  (cohomologyFunctor F₂ k).map (loopToFirstStage B).op (pairToAbsolute (layer (endpoint B) 0) k b)

private theorem vertex_probe {B : BasedCW.{u}} (i : Cell B 0)
    (hi : ∀ z : (disk 0).space, ((characteristic B 0 i).map z).val = B.point)
    (l : diskProduct B 0 ⟶ layer (endpoint B) 0) (hl : PathLayers.Specs.IsDiskLift B 0 i l)
    (hn : ∀ s : Path B.point B.point, s.Homotopic (Path.refl B.point))
    (g : HR F₂ (disk 0) 0) (hg : g ≠ 0) (d : ℕ)
    (b : HCR F₂ (layer (endpoint B) 0) ((0+d : ℕ) : ℤ)) (w : H F₂ (fiber B) d) :
    layerEval (layer (endpoint B) 0) ((0+d : ℕ) : ℤ) b (cellProbe B 0 d g l w) =
      fiberEval B d
        (reindex (fun _ k => HCR F₂ (layer (endpoint B) 0) k) (rfl : (0 : ℤ) = 0)
          (by rw [Nat.zero_add]) b |> restrictVertex B d) w := by
  obtain ⟨v, hv, he⟩ := disk_generator_lift g hg
  let X := (disk 0 : Pair.{u}).space
  let Y := fiber B
  let k := ((0+d : ℕ) : ℤ)
  let u := homologyCross F₂ X Y 0 d (v ⊗ₜ[F₂] w)
  have hm := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_absolute F₂ (disk 0) (emptyPair Y) 0 d)
    (v ⊗ₜ[F₂] w)
  change absoluteToRelative F₂ (diskProduct B 0) (0+d) u =
    homologyCrossProduct F₂ (disk 0) (emptyPair Y) 0 d
      (_ ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair Y) d w) at hm
  rw [hv] at hm
  change layerEval (layer (endpoint B) 0) k b
    ((relativeHomologyFunctor F₂ k).map l
      (homologyCrossProduct F₂ (disk 0) (emptyPair Y) 0 d
        (g ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair Y) d w))) = _
  rw [← hm, evaluation_pairMap, vertex_pullback i hi l hl hn]
  have move {j j' : ℤ} (e : j = j')
      (a : HCR F₂ (layer (endpoint B) 0) j) (t : H F₂ (productSpace X Y) j) :
      kronecker F₂ (productSpace X Y) j ((cohomologyFunctor F₂ j).map
        (secondProjection X Y).op (restrictVertex B j a)) t =
      kronecker F₂ (productSpace X Y) j' ((cohomologyFunctor F₂ j').map
        (secondProjection X Y).op (restrictVertex B j'
          (reindex (fun _ k => HCR F₂ (layer (endpoint B) 0) k) (rfl : (0 : ℤ) = 0) e a)))
        (reindex (fun _ k => H F₂ (productSpace X Y) k) (rfl : (0 : ℤ) = 0) e t) := by
    subst j'
    rfl
  exact (move (show k = d by simp [k]) b u).trans
    (cross_zero_degree X Y d v he _ w)

private theorem base_vertex_unit {B : BasedCW.{u}} {G : Filtration (Cochains B.space)}
    (L₀ : LayerComparison (𝟙 B.space) G) (i : Cell B 0)
    (a : (G.step 0).cycles 0)
    (ha : homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 a) = cohomologyUnit B.space)
    (g : HR F₂ (disk 0) 0) (hg : g ≠ 0) :
    layerEval (layer (𝟙 B.space) 0) 0
      (homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 a))
      ((relativeHomologyFunctor F₂ 0).map (characteristic B 0 i) g) = 1 := by
  obtain ⟨v, hv, he⟩ := disk_generator_lift g hg
  let Q := layer (𝟙 B.space) 0
  let f := characteristic B 0 i
  let t := stageToTotal (𝟙 B.space) 1
  let T := cohomologyFunctor F₂ 0
  let b := homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 a)
  have h := congrArg (fun m => homologyMap m (0 : ℤ)) (L₀.restriction 0)
  simp only [homologyMap_comp] at h
  have hh := ConcreteCategory.congr_hom h ((G.step 0).homologyπ 0 a)
  have hb : pairToAbsolute Q 0 b = T.map t.op
      (homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 a)) := by
    dsimp only [b]
    rw [homologyMap_comp]
    exact hh
  rw [ha, unit_pullback] at hb
  change layerEval Q 0 b ((relativeHomologyFunctor F₂ 0).map f g) = 1
  rw [← hv]
  refine (evaluation_pairMap (disk 0) Q f 0 b v).trans ?_
  change kronecker F₂ (disk 0).space 0
    ((cohomologyFunctor F₂ 0).map f.map.op (pairToAbsolute Q 0 b)) v = 1
  have hu : T.map f.map.op (pairToAbsolute Q 0 b) = cohomologyUnit (disk 0).space :=
    (congrArg (fun c : HC F₂ Q.space 0 => T.map f.map.op c) hb).trans (unit_pullback f.map)
  exact (congrArg (fun c => kronecker F₂ (disk 0).space 0 c v) hu).trans he

end VertexEvaluation


section PageComparison

open PathLayers.Specs (Cell disk layer characteristic cellProbe layerEval fiberEval)
open PathSerre.Specs (SecondPage SecondPageNormalized FirstQuadrant)
open FilteredPages.Specs (FilteredPairing PagePairing object)

private theorem next_representatives {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (p k : ℤ) {p' k' : ℤ} (ep : p+1 = p') (ek : k+1 = k')
    (a : (pathCochains B).X k') (ha : a ∈ carrier (FilteredPage.almost F 2 p' k')) :
    let S := PageCohomology.shortComplex F D 1 (by omega) p k
    ∃ z : S.cycles,
      RepresentsOnPage D 1 p' k' a (reindex (object D 1) ep ek (S.iCycles z)) ∧
      RepresentsOnPage D 2 p' k' a (reindex (object D 2) ep ek
        ((C.nextIso 1 (by omega) p k).inv (S.homologyπ z))) := by
  subst p'
  subst k'
  obtain ⟨v, hv⟩ := (mem_carrier_iff _ _).mp ha
  let S := PageCohomology.shortComplex F D 1 (by omega) p k
  let w := nextCyclesMap F D C 1 (by omega) p k v
  let le := PageCohomology.almost_succ_le F 1 (p+1) (k+1)
  have h₁ : RepresentsOnPage D 1 (p+1) (k+1) a (S.iCycles w) :=
    ⟨Subobject.ofLE _ _ le v,
      (ConcreteCategory.congr_hom (Subobject.ofLE_arrow le) v).trans hv,
      (nextCyclesMap_i F D C 1 (by omega) p k v).symm⟩
  have hπ := nextCyclesMap_homologyπ F D C 1 (by omega) p k v
  change S.homologyπ w = (C.nextIso 1 (by omega) p k).hom (classOf D 2 (p+1) (k+1) v) at hπ
  have h₂ : RepresentsOnPage D 2 (p+1) (k+1) a
      ((C.nextIso 1 (by omega) p k).inv (S.homologyπ w)) :=
    ⟨v, hv, (ConcreteCategory.congr_hom (C.nextIso 1 (by omega) p k).hom_inv_id _).symm.trans
      (congrArg (C.nextIso 1 (by omega) p k).inv hπ.symm)⟩
  exact ⟨w, h₁, h₂⟩

private theorem restrict_reindexed_firstPage {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    {p k j j' : ℤ} (hp : p = 0) (e : k = j) (e' : k = j') (ee : j = j')
    (z : object D 1 p k) :
    restrictVertex B j' (reindex (fun _ t => HCR F₂ (layer (endpoint B) 0) t)
      (rfl : (0 : ℤ) = 0) ee
      ((C.firstIso 0 j ≪≫ (homologyFunctor _ _ j).mapIso (L.iso 0)).hom
        (reindex (object D 1) hp e z))) =
    restrictVertex B j'
      ((C.firstIso 0 j' ≪≫ (homologyFunctor _ _ j').mapIso (L.iso 0)).hom
        (reindex (object D 1) hp e' z)) := by
  subst p
  subst j
  subst j'
  rfl

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
private theorem normalized_unit_cycle (n : ℕ) (hn : 1 ≤ n)
    {B : BasedCW.{u}} (hB : HasHomotopyGroups (n+1) B)
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    {C : PageCohomology.Data F D} {L : LayerComparison (endpoint B) F}
    {P : FilteredPairing F F F} {M : PagePairing P D D D} {E : SecondPage D P M}
    (hE : SecondPageNormalized D C L P M E) (d : ℕ) (b : HC F₂ (fiber B) d) :
    let k : ℤ := ((0+d : ℕ) : ℤ)
    let S := PageCohomology.shortComplex F D 1 (by omega) (-1) (k-1)
    ∃ y : S.cycles,
      (C.nextIso 1 (by omega) (-1) (k-1)).inv (S.homologyπ y) =
        reindex (object D 2) (by omega : (0 : ℤ) = -1+1) (by omega : k = k-1+1)
          (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] b)) ∧
      restrictVertex B d ((C.firstIso 0 d ≪≫
        (homologyFunctor _ _ (d : ℤ)).mapIso (L.iso 0)).hom
        (reindex (object D 1) (by omega : (-1 : ℤ)+1 = 0)
          (by dsimp [k]; omega : k-1+1 = (d : ℤ)) (S.iCycles y))) = b := by
  let k : ℤ := ((0+d : ℕ) : ℤ)
  let ek : k = (d : ℤ) := by simp [k]
  let ep : (-1 : ℤ)+1 = 0 := by omega
  let ej : k-1+1 = k := by omega
  let S := PageCohomology.shortComplex F D 1 (by omega) (-1) (k-1)
  let e := C.nextIso 1 (by omega) (-1) (k-1)
  obtain ⟨G, L₀, g, l, hG, hg, hl, norm⟩ := hE
  let c := P202.CupProduct.unitCycle F₂ B.space
  obtain ⟨c₀, hc₀⟩ := exists_step_cycle B hG 0 0 c
    (cochainRestriction_zero (𝟙 B.space) 0 _)
  have hc : homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 c₀) = cohomologyUnit B.space := by
    exact (homologyMap_apply_cycle (G.inclusion 0) 0 c₀).trans
      ((congrArg ((Cochains B.space).homologyπ 0) hc₀).trans (cohomologyUnit_eq B.space).symm)
  obtain ⟨y', hy', heval⟩ := norm 0 d c₀ b
  change e.inv (S.homologyπ y') =
    reindex (object D 2) ep.symm ej.symm
      (E.iso 0 d (homologyMap (G.inclusion 0) 0 ((G.step 0).homologyπ 0 c₀) ⊗ₜ[F₂] b)) at hy'
  let J (j : ℤ) := C.firstIso 0 j ≪≫ (homologyFunctor _ _ j).mapIso (L.iso 0)
  change ∃ y : S.cycles, e.inv (S.homologyπ y) =
    reindex (object D 2) ep.symm ej.symm (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] b)) ∧
    restrictVertex B d ((J d).hom
      (reindex (object D 1) ep (ej.trans ek) (S.iCycles y))) = b
  refine Exists.intro (α := (S.cycles : Type u)) y' ?_
  constructor
  · exact hy'.trans (congrArg (fun c : HC F₂ B.space 0 =>
      reindex (object D 2) ep.symm ej.symm (E.iso 0 d (c ⊗ₜ[F₂] b))) hc)
  obtain ⟨i, hi⟩ := exists_basepoint_characteristic B
  let a₁ := (J k).hom (reindex (object D 1) ep ej (S.iCycles y'))
  let b₁ := restrictVertex B d ((J d).hom
    (reindex (object D 1) ep (ej.trans ek) (S.iCycles y')))
  change b₁ = b
  apply ((CohomologyRing.evaluationDuality F₂).1 (fiber B) d).injective
  apply LinearMap.ext
  intro w
  change fiberEval B d b₁ w = fiberEval B d b w
  have hh := heval i w
  change layerEval (layer (endpoint B) 0) k a₁ (cellProbe B 0 d (g 0) (l 0 i) w) =
    layerEval (layer (𝟙 B.space) 0) 0
      (homologyMap (G.projection 0 ≫ (L₀.iso 0).hom) 0 ((G.step 0).homologyπ 0 c₀))
      ((relativeHomologyFunctor F₂ 0).map (characteristic B 0 i) (g 0)) * fiberEval B d b w at hh
  have hbase := base_vertex_unit L₀ i c₀ hc (g 0) (hg 0)
  have hh' := hh.trans ((congrArg (fun t : F₂ => t * fiberEval B d b w) hbase).trans (one_mul _))
  let b₂ := restrictVertex B d
    (reindex (fun _ j => HCR F₂ (layer (endpoint B) 0) j) (rfl : (0 : ℤ) = 0) ek a₁)
  have hp : layerEval (layer (endpoint B) 0) k a₁ (cellProbe B 0 d (g 0) (l 0 i) w) =
      fiberEval B d b₂ w :=
    vertex_probe i hi (l 0 i) (hl 0 i) (loop_nullhomotopic n hn B hB) (g 0) (hg 0) d a₁ w
  have heq : b₂ = b₁ := restrict_reindexed_firstPage C L ep ej (ej.trans ek) ek (S.iCycles y')
  calc
    _ = fiberEval B d b₂ w := congrArg (fun c => fiberEval B d c w) heq.symm
    _ = _ := hp.symm.trans hh'

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 2000000 in
/-- The normalized fiber column represents literal restriction of the
filtered cochain to the loop fiber. -/
theorem fiberEdge : Specs.fiberEdge.{u} := by
  intro n hn B hB F D C L P M E hF hQ hE d hd a hda x z hz hx
  letI : PathConnectedSpace B.space := hB.2.2.1 (by omega)
  have hm : a ∈ carrier (F.piece 0 (d : ℤ)) := by
    rw [hF, mem_carrier_kernel]
    exact cochainRestriction_zero (endpoint B) d a
  have hmono : Antitone (fun p => F.piece p ((d : ℤ)+1)) :=
    antitone_int_of_succ_le (fun p => F.decreasing p ((d : ℤ)+1))
  have halmost : a ∈ carrier (FilteredPage.almost F 2 0 (d : ℤ)) := by
    apply (mem_almost_iff F 2 0 (d : ℤ) a).mpr
    refine ⟨hm, ?_⟩
    have hle : F.piece ((d : ℤ)+1) ((d : ℤ)+1) ≤ F.piece (0+2) ((d : ℤ)+1) :=
      hmono (by omega)
    obtain ⟨v, hv⟩ := (mem_carrier_iff _ _).mp hda
    exact (mem_carrier_iff _ _).mpr ⟨Subobject.ofLE _ _ hle v,
      (ConcreteCategory.congr_hom (Subobject.ofLE_arrow hle) v).trans hv⟩
  let k : ℤ := ((0+d : ℕ) : ℤ)
  let ek : k = (d : ℤ) := by simp [k]
  let ep : (-1 : ℤ)+1 = 0 := by omega
  let ej : k-1+1 = k := by omega
  let S := PageCohomology.shortComplex F D 1 (by omega) (-1) (k-1)
  obtain ⟨y, hy₁, hy₂⟩ := next_representatives C (-1) (k-1) ep (ej.trans ek) a halmost
  let e := C.nextIso 1 (by omega) (-1) (k-1)
  let t := e.inv (S.homologyπ y)
  obtain ⟨b, hb⟩ := ((E.iso 0 d).surjective.comp (sourceTensor_surjective d))
    (reindex (object D 2) ep ej t)
  change E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] b) = reindex (object D 2) ep ej t at hb
  obtain ⟨y', hy', hres'⟩ := normalized_unit_cycle n hn hB hE d b
  change e.inv (S.homologyπ y') = reindex (object D 2) ep.symm ej.symm
    (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] b)) at hy'
  have inverse {p₁ p₂ k₁ k₂ : ℤ} (h₁ : p₁ = p₂) (h₂ : k₁ = k₂) (z : object D 2 p₁ k₁) :
      reindex (object D 2) h₁.symm h₂.symm (reindex (object D 2) h₁ h₂ z) = z := by
    subst p₂
    subst k₂
    rfl
  have hy'' : e.inv (S.homologyπ y') = t :=
    hy'.trans ((congrArg (reindex (object D 2) ep.symm ej.symm) hb).trans (inverse ep ej t))
  have hπ : IsIso S.homologyπ := by
    have hzero : IsZero S.X₁ := hQ 1 (-1) (k-1) le_rfl (Or.inl (by omega))
    exact (S.asIsoHomologyπ (hzero.eq_of_src _ _)).isIso_hom
  letI := hπ
  have hyy : y' = y := (ModuleCat.mono_iff_injective S.homologyπ).mp inferInstance
    ((ModuleCat.mono_iff_injective e.inv).mp inferInstance hy'')
  let J (j : ℤ) := C.firstIso 0 j ≪≫ (homologyFunctor _ _ j).mapIso (L.iso 0)
  have hres : restrictVertex B d ((J d).hom
      (reindex (object D 1) ep (ej.trans ek) (S.iCycles y))) = x :=
    (firstPage_restricts_to_fiber C L d a _ hy₁ z hz).trans hx
  have hbx : b = x := hres'.symm.trans
    ((congrArg (fun v : S.cycles => restrictVertex B d
      ((J d).hom (reindex (object D 1) ep (ej.trans ek) (S.iCycles v)))) hyy).trans hres)
  have compose {p₁ p₂ p₃ k₁ k₂ k₃ : ℤ}
      (h₁ : p₁ = p₂) (h₂ : p₂ = p₃) (h₃ : k₁ = k₂) (h₄ : k₂ = k₃) (v : object D 2 p₁ k₁) :
      reindex (object D 2) h₂ h₄ (reindex (object D 2) h₁ h₃ v) =
        reindex (object D 2) (h₁.trans h₂) (h₃.trans h₄) v := by
    subst p₂
    subst p₃
    subst k₂
    subst k₃
    rfl
  change RepresentsOnPage D 2 0 d a
    (reindex (object D 2) rfl ek (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] x)))
  have heq := (congrArg (fun c : HC F₂ (fiber B) d => reindex (object D 2) rfl ek
    (E.iso 0 d (cohomologyUnit B.space ⊗ₜ[F₂] c))) hbx.symm).trans
    ((congrArg (reindex (object D 2) rfl ek) hb).trans (compose ep rfl ej ek t))
  with_reducible exact Eq.mp (congrArg (RepresentsOnPage D 2 0 d a) heq.symm) hy₂

end PageComparison

end JointGeometry.Transgression.FiberEdge
