import MathGenome.Internal.ComputationalClassicalAndRealGeometry.Specs.JointGeometry.GEO13_Transgression_BaseEdge
import MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.AlgebraicTopologyDeepening.Top03.Products.RelativeHomologyKunneth
import MathGenome.Internal.AlgebraCore.P103.Ch12.FiniteLengthTorVanishing
import MathGenome.Internal.AdvancedHomologicalAlgebra.AdvancedHomologicalAlgebra.MultiplicativePages
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.CellularComparison

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open AdvancedHomologicalAlgebra
open AdvancedHomologicalAlgebra.MultiplicativePages
open P202Specs.ChainLES (DegreewiseShortExact connecting)

universe u

namespace JointGeometry.Transgression.BaseEdge

open JointGeometry.Transgression.Specs
open EMSpaces.Specs (F₂)
open Homology.Specs
open Squares.Specs (AbsoluteFamily RelativeFamily ReducedFamily Laws)

open Spectra.Specs (BasedCW)
open PathSerre.Specs (pathCochains)
open FilteredPages.Specs (classOf)
open P202Specs.CohomologyPairs (cochainSequence)

set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

private abbrev pairExact (P : Pair.{u}) := P202.CohomologyPairs.short_exact F₂ F₂ P

private theorem represents_of_mem_almost {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    (D : F03Specs.PageData F) (r p k : ℤ) (x : (pathCochains B).X k)
    (h : x ∈ carrier (FilteredPage.almost F r p k)) :
    ∃ y, RepresentsOnPage D r p k x y := by
  obtain ⟨z, hz⟩ := (mem_carrier_iff _ _).mp h
  exact ⟨classOf D r p k z, z, hz, rfl⟩

private theorem represents_unique {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {r p k : ℤ} {x : (pathCochains B).X k}
    {y y' : FilteredPages.Specs.object D r p k}
    (hy : RepresentsOnPage D r p k x y) (hy' : RepresentsOnPage D r p k x y') : y = y' := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨z', hz', rfl⟩ := hy'
  congr 1
  exact (ModuleCat.mono_iff_injective (FilteredPage.almost F r p k).arrow).mp
    inferInstance (hz.trans hz'.symm)


private theorem homologyMap_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    homologyMap f k (K.homologyπ k x) = L.homologyπ k (cyclesMap f k x) :=
  ConcreteCategory.congr_hom (homologyπ_naturality f k) x

private theorem iCycles_apply_cycle
    {K L : CochainComplex (ModuleCat.{u} F₂) ℤ} (f : K ⟶ L) (k : ℤ) (x : K.cycles k) :
    L.iCycles k (cyclesMap f k x) = f.f k (K.iCycles k x) :=
  ConcreteCategory.congr_hom (cyclesMap_i f k) x

section SkeletalPullback

open PathSerre.Specs (Cochains IsSkeletal cochainRestriction SecondPage)
open PathLayers.Specs (stage stageSet stageToTotal endpoint fiber pathSpace skeletonBelow)
open scoped TensorProduct

private theorem endpoint_pullback_mem {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    (hF : IsSkeletal (endpoint B) F) (m : ℕ) (k : ℤ) (b : (Cochains B.space).X k)
    (hb : (cochainRestriction (𝟙 B.space) m).f k b = 0) :
    ((cochains F₂).map (endpoint B).op).f k b ∈ carrier (F.piece m k) := by
  let p : stage (endpoint B) m ⟶ stage (𝟙 B.space) m :=
    TopCat.ofHom ⟨fun γ => ⟨endpoint B γ.1, γ.2⟩,
      ((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hp : stageToTotal (endpoint B) m ≫ endpoint B =
      p ≫ stageToTotal (𝟙 B.space) m := rfl
  let C := cochains F₂
  have hc : C.map (endpoint B).op ≫ cochainRestriction (endpoint B) m =
      cochainRestriction (𝟙 B.space) m ≫ C.map p.op := by
    change C.map (endpoint B).op ≫ C.map (stageToTotal (endpoint B) m).op =
      C.map (stageToTotal (𝟙 B.space) m).op ≫ C.map p.op
    rw [← C.map_comp, ← C.map_comp, ← op_comp, ← op_comp, hp]
  rw [hF, mem_carrier_kernel]
  have he := ConcreteCategory.congr_hom (congrArg (fun h => h.f k) hc) b
  change (cochainRestriction (endpoint B) m).f k (((cochains F₂).map (endpoint B).op).f k b) =
    (C.map p.op).f k ((cochainRestriction (𝟙 B.space) m).f k b) at he
  exact he.trans (by rw [hb, map_zero])


end SkeletalPullback

/-- Compare a page-two representative with its prescribed first-page cycle. -/
theorem representsOnPage_two_of_first {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (p k : ℤ) (a : (pathCochains B).X (k+1))
    (z : (PageCohomology.shortComplex F D 1 (by omega) p k).cycles)
    (h : a ∈ carrier (FilteredPage.almost F 2 (p+1) (k+1)))
    (hz : RepresentsOnPage D 1 (p+1) (k+1) a
      ((PageCohomology.shortComplex F D 1 (by omega) p k).iCycles z)) :
    RepresentsOnPage D 2 (p+1) (k+1) a
      ((C.nextIso 1 (by omega) p k).inv
        ((PageCohomology.shortComplex F D 1 (by omega) p k).homologyπ z)) := by
  obtain ⟨v, hv⟩ := (mem_carrier_iff _ _).mp h
  let S := PageCohomology.shortComplex F D 1 (by omega) p k
  let w := nextCyclesMap F D C 1 (by omega) p k v
  have hw : RepresentsOnPage D 1 (p+1) (k+1) a (S.iCycles w) := by
    let le := PageCohomology.almost_succ_le F 1 (p+1) (k+1)
    refine ⟨Subobject.ofLE _ _ le v, ?_, ?_⟩
    · exact (ConcreteCategory.congr_hom (Subobject.ofLE_arrow le) v).trans hv
    · exact (nextCyclesMap_i F D C 1 (by omega) p k v).symm
  have hwz : w = z :=
    (ModuleCat.mono_iff_injective S.iCycles).mp inferInstance (represents_unique hw hz)
  refine ⟨v, hv, ?_⟩
  have hπ := nextCyclesMap_homologyπ F D C 1 (by omega) p k v
  change S.homologyπ w = (C.nextIso 1 (by omega) p k).hom (classOf D 2 (p+1) (k+1) v) at hπ
  rw [hwz] at hπ
  exact (ConcreteCategory.congr_hom (C.nextIso 1 (by omega) p k).hom_inv_id _).symm.trans
    (congrArg (C.nextIso 1 (by omega) p k).inv hπ.symm)


/-- The first-page representative restricts to the actual relative cocycle
in the skeletal layer under the frozen geometric comparison. -/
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

private theorem unit_ne_zero (X : TopCat.{u}) [Nonempty X] : cohomologyUnit X ≠ 0 := by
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

theorem fiber_pathConnected (B : BasedCW.{u}) (n : ℕ) (hn : 1 ≤ n)
    (hB : EMSpaces.Specs.HasHomotopyGroups (n+1) B) :
    PathConnectedSpace (fiber B) := by
  letI : Subsingleton (HomotopyGroup.Pi 1 B.toBasedSpace B.point) := hB.1 0 (by omega)
  letI : Subsingleton (FundamentalGroup B.toBasedSpace B.point) :=
    HomotopyGroup.pi1EquivFundamentalGroup.surjective.subsingleton
  change PathConnectedSpace (Path B.point B.point)
  refine ⟨⟨Path.refl _⟩, fun p q => ?_⟩
  have heg : (End.of (FundamentalGroupoid.fromPath ⟦p⟧) : FundamentalGroup B.toBasedSpace B.point) =
      End.of (FundamentalGroupoid.fromPath ⟦q⟧) := Subsingleton.elim _ _
  have he : (⟦p⟧ : Path.Homotopic.Quotient B.point B.point) = ⟦q⟧ :=
    congrArg (fun g : FundamentalGroup B.toBasedSpace B.point => FundamentalGroupoid.toPath g.asHom) heg
  obtain ⟨h⟩ := Quotient.eq.mp he
  refine ⟨⟨⟨fun t => h.eval t, ?_⟩, ?_, ?_⟩⟩
  · exact Path.continuous_uncurry_iff.mp h.continuous
  · exact h.eval_zero
  · exact h.eval_one

end DegreeZero

section LayerEdges

open PathLayers.Specs (layer endpoint stage stageToTotal fiber)
open PathSerre.Specs (Cochains IsSkeletal LayerComparison cochainRestriction)
open P202Specs.CohomologyPairs (cochainSequenceMap)

/-- The endpoint map on inverse images of successive base skeleta. -/
def endpointLayer (B : BasedCW.{u}) (p : ℕ) :
    layer (endpoint B) p ⟶ layer (𝟙 B.space) p :=
  ⟨TopCat.ofHom ⟨fun γ => ⟨endpoint B γ.1, γ.2⟩,
      ((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _⟩,
    fun _ h => h⟩

theorem endpointLayer_disk {B : BasedCW.{u}} {p : ℕ} {i : PathLayers.Specs.Cell B p}
    (l : PathLayers.Specs.diskProduct B p ⟶ layer (endpoint B) p)
    (hl : PathLayers.Specs.IsDiskLift B p i l) :
    ∀ x : (PathLayers.Specs.disk p).space × fiber B,
    (l ≫ endpointLayer B p).map x = (PathLayers.Specs.characteristic B p i).map x.1 := by
  obtain ⟨s, hs⟩ := hl
  intro x
  apply Subtype.ext
  change (l.map x).val.val 1 = _
  exact (hs x.1 x.2 1).trans (Path.target _)

/-- Lift a closed cochain that vanishes on the preceding skeleton to the
corresponding step complex. -/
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

/-- On the first page, a filtered pullback from the base restricts to the
relative pullback on the corresponding skeletal layer. -/
theorem firstLayer_endpoint_pullback {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {G : Filtration (Cochains B.space)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F) (L₀ : LayerComparison (𝟙 B.space) G)
    (p : ℕ) (k : ℤ) (b : (G.step p).cycles k) (x : FilteredPages.Specs.object D 1 p k)
    (hx : RepresentsOnPage D 1 p k
      ((((G.inclusion p) ≫ (cochains F₂).map (endpoint B).op).f k)
        ((G.step p).iCycles k b)) x) :
    ((C.firstIso p k) ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)).hom x =
      (relativeCohomologyFunctor F₂ k).map (endpointLayer B p).op
        (homologyMap (G.projection p ≫ (L₀.iso p).hom) k ((G.step p).homologyπ k b)) := by
  let P := layer (endpoint B) p
  let Q := layer (𝟙 B.space) p
  let e := endpointLayer B p
  let S := cochainSequence F₂ F₂ P
  let J := cochainSequence F₂ F₂ Q
  let f := (G.projection p) ≫ (L₀.iso p).hom
  let g := (relativeCochains F₂).map e.op
  let a := (((G.inclusion p) ≫ (cochains F₂).map (endpoint B).op).f k)
    ((G.step p).iCycles k b)
  obtain ⟨v, hv, hres⟩ := firstLayer_representative C L p k a x hx
  let w := cyclesMap (f ≫ g) k b
  have hw : v = w := by
    apply (ModuleCat.mono_iff_injective (S.X₁.iCycles k)).mp inferInstance
    haveI : Mono (S.f.f k) := (pairExact P k).mono_f
    apply (ModuleCat.mono_iff_injective (S.f.f k)).mp inferInstance
    refine hres.trans ?_
    change _ = S.f.f k (((relativeCochains F₂).obj (op P)).iCycles k (cyclesMap (f ≫ g) k b))
    rw [iCycles_apply_cycle]
    have hg := (cochainSequenceMap F₂ F₂ e).comm₁₂
    change g ≫ S.f = J.f ≫ (cochains F₂).map e.map.op at hg
    have he : stageToTotal (endpoint B) (p+1) ≫ endpoint B =
        e.map ≫ stageToTotal (𝟙 B.space) (p+1) := rfl
    let H := cochains F₂
    have he' : H.map (endpoint B).op ≫ cochainRestriction (endpoint B) ((p+1 : ℕ) : ℤ) =
        cochainRestriction (𝟙 B.space) ((p+1 : ℕ) : ℤ) ≫ H.map e.map.op := by
      change H.map (endpoint B).op ≫ H.map (stageToTotal (endpoint B) (p+1)).op =
        H.map (stageToTotal (𝟙 B.space) (p+1)).op ≫ H.map e.map.op
      rw [← H.map_comp, ← H.map_comp, ← op_comp, ← op_comp, he]
    have hcomp : (G.inclusion p ≫ H.map (endpoint B).op) ≫
        cochainRestriction (endpoint B) ((p+1 : ℕ) : ℤ) = (f ≫ g) ≫ S.f := by
      calc
        _ = G.inclusion p ≫ cochainRestriction (𝟙 B.space) ((p+1 : ℕ) : ℤ) ≫
            H.map e.map.op := by rw [Category.assoc, he']
        _ = (f ≫ J.f) ≫ H.map e.map.op :=
          (Category.assoc _ _ _).symm.trans
            (congrArg (fun m => m ≫ H.map e.map.op) (L₀.restriction p).symm)
        _ = (f ≫ g) ≫ S.f := by simp only [Category.assoc, hg]; rfl
    exact ConcreteCategory.congr_hom (congrArg (fun m => m.f k) hcomp)
      ((G.step p).iCycles k b)
  have hclass : S.X₁.homologyπ k w = homologyMap g k
      (homologyMap f k ((G.step p).homologyπ k b)) := by
    change ((relativeCochains F₂).obj (op P)).homologyπ k (cyclesMap (f ≫ g) k b) = _
    rw [← homologyMap_apply_cycle, homologyMap_comp, ConcreteCategory.comp_apply]
  exact hv.symm.trans ((congrArg (S.X₁.homologyπ k) hw).trans hclass)

end LayerEdges


section PathLifting

open scoped unitInterval
open PathLayers.Specs (endpoint pathSpace)

private abbrev clampTime : ℝ → I := Set.projIcc 0 1 zero_le_one

@[simp] private theorem clampTime_coe (t : I) : clampTime (t : ℝ) = t :=
  Set.projIcc_of_mem _ t.property

private theorem clampTime_zero : clampTime 0 = 0 := clampTime_coe 0
private theorem clampTime_one : clampTime 1 = 1 := clampTime_coe 1

/-- Lift an endpoint homotopy by adding the part already traversed to the
input path. At time zero the lift is exactly the original path. -/
def endpointHomotopyLift (B : BasedCW.{u}) {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀ : ∀ y, H (0, y) = endpoint B (f y)) : C(I × Y, pathSpace B) := by
  classical
  let s (p : (I × Y) × I) : ℝ := (p.2 : ℝ) * (1 + (p.1.1 : ℝ))
  let v (p : (I × Y) × I) : B.toBasedSpace :=
    if s p ≤ 1 then (f p.1.2).1 (clampTime (s p)) else H (clampTime (s p - 1), p.1.2)
  have hs : Continuous s := continuous_subtype_val.comp continuous_snd |>.mul
    (continuous_const.add (continuous_subtype_val.comp continuous_fst.fst))
  have hclip : Continuous clampTime := continuous_projIcc
  have hv : Continuous v := by
    refine Continuous.if_le ?_ ?_ hs continuous_const ?_
    · exact ((continuous_subtype_val.comp f.continuous).comp continuous_fst.snd).eval
        (hclip.comp hs)
    · exact H.continuous.comp ((hclip.comp (hs.sub continuous_const)).prodMk continuous_fst.snd)
    · intro p hp
      change s p = 1 at hp
      rw [hp, sub_self, clampTime_zero, clampTime_one, h₀]
      rfl
  let g (p : I × Y) : pathSpace B :=
    ⟨⟨fun t => v (p,t), hv.comp (continuous_const.prodMk continuous_id)⟩, by
      have ht : s (p, 0) = 0 := by simp [s]
      change v (p, 0) = B.point
      simp only [v, ht, zero_le_one, ite_true, clampTime_zero]
      exact (f p.2).2⟩
  exact ⟨g, (ContinuousMap.continuous_of_continuous_uncurry _ hv).subtype_mk _⟩

@[simp] theorem endpointHomotopyLift_zero (B : BasedCW.{u}) {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace)) (h₀) (y : Y) :
    endpointHomotopyLift B f H h₀ (0,y) = f y := by
  classical
  apply Subtype.ext
  ext t
  change (if (t : ℝ) * (1 + (0 : ℝ)) ≤ 1 then
    (f y).1 (clampTime ((t : ℝ) * (1 + (0 : ℝ)))) else
    H (clampTime ((t : ℝ) * (1 + (0 : ℝ)) - 1), y)) = (f y).1 t
  simp [t.property.2]

theorem endpointHomotopyLift_endpoint (B : BasedCW.{u}) {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace)) (h₀) (t : I) (y : Y) :
    endpoint B (endpointHomotopyLift B f H h₀ (t,y)) = H (t,y) := by
  classical
  change (if (1 : ℝ) * (1 + (t : ℝ)) ≤ 1 then
    (f y).1 (clampTime (1 * (1 + (t : ℝ)))) else
    H (clampTime (1 * (1 + (t : ℝ)) - 1), y)) = H (t,y)
  by_cases ht : t = 0
  · subst t
    have hh : H (0,y) = (f y).1 1 := h₀ y
    simpa [clampTime_one] using hh.symm
  · have hpos : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1
      (fun h => ht (Subtype.ext h.symm))
    rw [one_mul, ite_eq_right (by linarith), add_sub_cancel_left, clampTime_coe]

end PathLifting


section ReversedTransport

open scoped unitInterval
open PathLayers.Specs (endpoint pathSpace)

private def reverseEndpoint {B : BasedCW.{u}} {Y : Type u} [TopologicalSpace Y]
    (H : C(I × Y, B.toBasedSpace)) : C(I × Y, B.toBasedSpace) :=
  H.comp ⟨fun t => (unitInterval.symm t.1, t.2),
    (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩

private theorem endpointHomotopyLift_apply (B : BasedCW.{u}) {Y : Type u}
    [TopologicalSpace Y] (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀) (x : I × Y) (t : I) :
    (endpointHomotopyLift B f H h₀ x).val t =
      if (t : ℝ) * (1 + (x.1 : ℝ)) ≤ 1 then
        (f x.2).val (clampTime ((t : ℝ) * (1 + (x.1 : ℝ))))
      else H (clampTime ((t : ℝ) * (1 + (x.1 : ℝ)) - 1), x.2) := by
  classical
  rfl

/-- During a round trip the endpoint stays at the initial value. The
homotopy varies the length of the segment traversed in both directions. -/
private def roundTripPath (B : BasedCW.{u}) {Y : Type u} [TopologicalSpace Y]
    (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀ : ∀ y, H (0, y) = endpoint B (f y)) : C(I × Y, pathSpace B) := by
  let g := endpointHomotopyLift B f H h₀
  let K : C(I × (I × Y), B.toBasedSpace) :=
    H.comp ⟨fun t => (clampTime ((t.2.1 : ℝ) - (t.1 : ℝ)), t.2.2),
      (continuous_projIcc.comp
        ((continuous_subtype_val.comp continuous_snd.fst).sub
          (continuous_subtype_val.comp continuous_fst))).prodMk continuous_snd.snd⟩
  have hk (x : I × Y) : K (0, x) = endpoint B (g x) := by
    rw [endpointHomotopyLift_endpoint]
    change H (clampTime ((x.1 : ℝ) - 0), x.2) = H x
    rw [sub_zero, clampTime_coe]
  exact (endpointHomotopyLift B g K hk).comp
    ⟨fun x => (x.1, x), continuous_fst.prodMk continuous_id⟩

@[simp] private theorem roundTripPath_zero (B : BasedCW.{u}) {Y : Type u}
    [TopologicalSpace Y] (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀) (y : Y) : roundTripPath B f H h₀ (0,y) = f y := by
  simp [roundTripPath]

private theorem roundTripPath_endpoint (B : BasedCW.{u}) {Y : Type u}
    [TopologicalSpace Y] (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀) (t : I) (y : Y) : endpoint B (roundTripPath B f H h₀ (t,y)) = endpoint B (f y) := by
  unfold roundTripPath
  rw [ContinuousMap.comp_apply, endpointHomotopyLift_endpoint]
  change H (clampTime ((t : ℝ) - (t : ℝ)), y) = _
  rw [sub_self, clampTime_zero, h₀]

private theorem roundTripPath_one (B : BasedCW.{u}) {Y : Type u}
    [TopologicalSpace Y] (f : C(Y, pathSpace B)) (H : C(I × Y, B.toBasedSpace))
    (h₀) (y : Y) :
    roundTripPath B f H h₀ (1,y) =
      endpointHomotopyLift B
        ((endpointHomotopyLift B f H h₀).comp
          ⟨fun z => (1,z), continuous_const.prodMk continuous_id⟩)
        (reverseEndpoint H) (fun z => by
          change H (unitInterval.symm 0,z) = endpoint B (endpointHomotopyLift B f H h₀ (1,z))
          rw [unitInterval.symm_zero, endpointHomotopyLift_endpoint]) (1,y) := by
  classical
  apply Subtype.ext
  ext t
  unfold roundTripPath
  simp only [ContinuousMap.comp_apply]
  -- The two appended segments agree up to the unit interval reflection.
  let v := (t : ℝ) * (1 + ((1 : I) : ℝ))
  change (if v ≤ 1 then (endpointHomotopyLift B f H h₀ (1,y)).val (clampTime v)
      else H (clampTime (1 - (clampTime (v - 1) : ℝ)), y)) =
    (if v ≤ 1 then (endpointHomotopyLift B f H h₀ (1,y)).val (clampTime v)
      else H (unitInterval.symm (clampTime (v - 1)), y))
  rw [show clampTime (1 - (clampTime (v - 1) : ℝ)) =
      unitInterval.symm (clampTime (v - 1)) from
    Set.projIcc_of_mem _ (unitInterval.symm (clampTime (v - 1))).property]

end ReversedTransport

section EndpointPullback

open PathLayers.Specs (endpoint pathSpace)
open P202Specs.Excision
open P202Specs.RelativeSingularChains (PairMap)

/-- The ordinary topological pullback of the endpoint projection. -/
def endpointPullback (B : BasedCW.{u}) {Y : TopCat.{u}} (f : Y ⟶ B.space) : TopCat.{u} :=
  TopCat.of {z : Y × pathSpace B // f z.1 = endpoint B z.2}

def pullbackProjection {B : BasedCW.{u}} {Y : TopCat.{u}} (f : Y ⟶ B.space) :
    endpointPullback B f ⟶ Y :=
  TopCat.ofHom ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩

def pullbackPair {B : BasedCW.{u}} (P : Pair.{u}) (f : P.space ⟶ B.space) : Pair.{u} :=
  ⟨endpointPullback B f, (pullbackProjection f) ⁻¹' P.subspace⟩

def pullbackMap {B : BasedCW.{u}} {Y Z : TopCat.{u}} {f : Y ⟶ B.space} {g : Z ⟶ B.space}
    (e : Y ⟶ Z) (he : e ≫ g = f) : endpointPullback B f ⟶ endpointPullback B g :=
  TopCat.ofHom
    ⟨fun z => ⟨(e z.1.1, z.1.2), (ConcreteCategory.congr_hom he z.1.1).trans z.2⟩,
      ((e.hom.continuous.comp continuous_fst).prodMk continuous_snd).comp
        continuous_subtype_val |>.subtype_mk _⟩

def pullbackPairMap {B : BasedCW.{u}} {P Q : Pair.{u}}
    {f : P.space ⟶ B.space} {g : Q.space ⟶ B.space}
    (e : P ⟶ Q) (he : e.map ≫ g = f) : pullbackPair P f ⟶ pullbackPair Q g :=
  ⟨pullbackMap e.map he, fun _ hx => e.mapsTo hx⟩

/-- The excision condition is preserved by a continuous pullback projection. -/
def pullbackExcision {B : BasedCW.{u}} (D : Data.{u}) (f : D.pair.space ⟶ B.space) : Data.{u} where
  pair := pullbackPair D.pair f
  removed := (pullbackProjection f) ⁻¹' D.removed
  subset := Set.preimage_mono D.subset
  closure_subset := ((pullbackProjection f).hom.continuous.closure_preimage_subset D.removed).trans
    ((Set.preimage_mono D.closure_subset).trans
      (preimage_interior_subset_interior_preimage (pullbackProjection f).hom.continuous))

/-- Pullback commutes with restricting to the complement of the removed set. -/
def pullbackExcisionIso {B : BasedCW.{u}} (D : Data.{u}) (f : D.pair.space ⟶ B.space) :
    pullbackPair D.excised (D.inclusion.map ≫ f) ≅ (pullbackExcision D f).excised where
  hom := ⟨TopCat.ofHom ⟨fun z => ⟨⟨(z.1.1.1, z.1.2), z.2⟩, z.1.1.2⟩,
    ((continuous_subtype_val.comp continuous_fst |>.prodMk continuous_snd).comp
      continuous_subtype_val |>.subtype_mk _).subtype_mk _⟩, fun _ h => h⟩
  inv := ⟨TopCat.ofHom ⟨fun z => ⟨(⟨z.1.1.1, z.2⟩, z.1.1.2), z.1.2⟩,
    by
      apply Continuous.subtype_mk
      apply Continuous.prodMk
      · exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
      · exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩, fun _ h => h⟩
  hom_inv_id := PairMap.ext _ _ (TopCat.ext (fun _ => rfl))
  inv_hom_id := PairMap.ext _ _ (TopCat.ext (fun _ => rfl))

/-- The lift of a deformation preserves all intermediate inverse images
whenever the base deformation preserves the corresponding subspace. -/
theorem pullback_enlargement_isIso {B : BasedCW.{u}} (P : Pair.{u})
    (f : P.space ⟶ B.space) (N : Set P.space)
    (h : P202.Cellular.StrongDeformationRetracts P.subspace N) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (pullbackPairMap (P := P) (Q := ⟨P.space, N⟩) (f := f) (g := f) ⟨𝟙 _, h.1⟩ (Category.id_comp _))) := by
  let Q : Pair.{u} := ⟨P.space, N⟩
  let A := pullbackPair P f
  let W := pullbackPair Q f
  let i : A ⟶ W := pullbackPairMap ⟨𝟙 _, h.1⟩ (Category.id_comp _)
  rcases h with ⟨hi, H, H₀, H₁, Hfix⟩
  let y : C(W.sub, Q.sub) := ⟨fun z => ⟨z.1.1.1, z.2⟩,
    (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _⟩
  let path : C(W.sub, pathSpace B) := ⟨fun z => z.1.1.2,
    continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)⟩
  let d : C(unitInterval × W.sub, Q.sub) :=
    H.comp ⟨fun z => (y z.2, z.1), (y.continuous.comp continuous_snd).prodMk continuous_fst⟩
  let e : C(unitInterval × W.sub, B.toBasedSpace) := f.hom.comp
    ⟨fun z => (d z).1, continuous_subtype_val.comp d.continuous⟩
  have he₀ (z : W.sub) : e (0,z) = endpoint B (path z) := by
    change f (H (y z, 0)).1 = _
    rw [H₀]
    exact z.1.2
  let l := endpointHomotopyLift B path e he₀
  have hl (t : unitInterval) (z : W.sub) :
      f (d (t,z)).1 = endpoint B (l (t,z)) :=
    (endpointHomotopyLift_endpoint B path e he₀ t z).symm
  let T : C(unitInterval × W.sub, W.sub) :=
    ⟨fun z => ⟨⟨((d z).1, l z), hl z.1 z.2⟩, (d z).2⟩,
      ((continuous_subtype_val.comp d.continuous).prodMk l.continuous).subtype_mk _ |>.subtype_mk _⟩
  have T₀ (z : W.sub) : T (0,z) = z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (H₀ (y z))
    · exact endpointHomotopyLift_zero B path e he₀ z
  let r : W.sub ⟶ A.sub := TopCat.ofHom
    ⟨fun z => ⟨(T (1,z)).1, H₁ (y z)⟩,
      ((continuous_subtype_val.comp T.continuous).comp
        (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have ha : TopCat.Homotopy (𝟙 W.sub) (r ≫ i.restrict) :=
    ⟨T, T₀, fun _ => rfl⟩
  have hb : TopCat.Homotopy (𝟙 A.sub) (i.restrict ≫ r) := by
    refine ⟨⟨fun z => ⟨(T (z.1, i.restrict z.2)).1, ?_⟩, ?_⟩, ?_, fun _ => rfl⟩
    · have hz := congrArg Subtype.val (Hfix (y (i.restrict z.2)) z.1 z.2.2)
      change (H (y (i.restrict z.2), z.1)).1 ∈ P.subspace
      exact (congrArg (fun a : P.space => a ∈ P.subspace) hz).mpr z.2.2
    · exact ((continuous_subtype_val.comp T.continuous).comp
        (continuous_fst.prodMk (i.restrict.hom.continuous.comp continuous_snd))).subtype_mk _
    · intro z
      apply Subtype.ext
      change (T (0, i.restrict z)).val = z.val
      exact congrArg (fun a : W.sub => a.val) (T₀ (i.restrict z))
  apply P202.Homology.CellLocalization.relativeMap_isIso_of_absolute F₂ F₂ i
  · intro j
    exact (P202.PrismHomotopy.homologyIso F₂ F₂ i.restrict r hb.symm ha.symm j).1
  · intro j
    change IsIso ((homologyFunctor F₂ j).map (𝟙 A.space))
    infer_instance

end EndpointPullback


section TransportOfPairs

open scoped unitInterval
open PathLayers.Specs (endpoint pathSpace)
open P202Specs.PrismHomotopy (PairHomotopy)

private def pullbackPaths {B : BasedCW.{u}} {Y : TopCat.{u}} (f : Y ⟶ B.space) :
    C(endpointPullback B f, pathSpace B) :=
  ⟨fun z => z.1.2, continuous_snd.comp continuous_subtype_val⟩

private def pullbackHomotopy {B : BasedCW.{u}} {Y : TopCat.{u}} {f : Y ⟶ B.space}
    (H : C(I × Y, B.toBasedSpace)) : C(I × endpointPullback B f, B.toBasedSpace) :=
  H.comp ⟨fun z => (z.1,z.2.1.1),
    continuous_fst.prodMk ((continuous_fst.comp continuous_subtype_val).comp continuous_snd)⟩

private def transportPair {B : BasedCW.{u}} (P : Pair.{u}) {f g : P.space ⟶ B.space}
    (H : C(I × P.space, B.toBasedSpace))
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    pullbackPair P f ⟶ pullbackPair P g := by
  let U := endpointHomotopyLift B (pullbackPaths f) (pullbackHomotopy H)
    (fun z => (h₀ z.1.1).trans z.2)
  refine ⟨TopCat.ofHom ⟨fun z => ⟨(z.1.1, U (1,z)), ?_⟩, ?_⟩, fun _ h => h⟩
  · rw [endpointHomotopyLift_endpoint]
    exact (h₁ z.1.1).symm
  · exact ((continuous_fst.comp continuous_subtype_val).prodMk
      (U.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _

private theorem transportPair_apply {B : BasedCW.{u}} (P : Pair.{u})
    {f g : P.space ⟶ B.space} (H : C(I × P.space, B.toBasedSpace))
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x)
    (z : endpointPullback B f) :
    ((transportPair P H h₀ h₁).map z).1.2 =
      endpointHomotopyLift B (pullbackPaths f) (pullbackHomotopy H)
        (fun z => (h₀ z.1.1).trans z.2) (1,z) := rfl

private def transportPairRoundTrip {B : BasedCW.{u}} (P : Pair.{u})
    {f g : P.space ⟶ B.space} (H : C(I × P.space, B.toBasedSpace))
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) :
    PairHomotopy (𝟙 (pullbackPair P f))
      (transportPair P H h₀ h₁ ≫ transportPair P (reverseEndpoint H)
        (fun x => by simpa [reverseEndpoint] using h₁ x)
        (fun x => by simpa [reverseEndpoint] using h₀ x)) := by
  let U := roundTripPath B (pullbackPaths f) (pullbackHomotopy H)
    (fun z => (h₀ z.1.1).trans z.2)
  refine ⟨⟨⟨fun z => ⟨(z.2.1.1, U z), ?_⟩, ?_⟩, ?_, ?_⟩, ?_⟩
  · change f z.2.1.1 = endpoint B (U (z.1,z.2))
    exact z.2.2.trans (roundTripPath_endpoint B (pullbackPaths f) (pullbackHomotopy H)
      (fun z => (h₀ z.1.1).trans z.2) z.1 z.2).symm
  · exact (((continuous_fst.comp continuous_subtype_val).comp continuous_snd).prodMk
      U.continuous).subtype_mk _
  · intro z
    apply Subtype.ext
    exact Prod.ext rfl (roundTripPath_zero B _ _ _ z)
  · intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    exact roundTripPath_one B _ _ _ z
  · intro _ x
    exact x.2

private theorem reverseEndpoint_reverse {B : BasedCW.{u}} {Y : Type u} [TopologicalSpace Y]
    (H : C(I × Y, B.toBasedSpace)) : reverseEndpoint (reverseEndpoint H) = H := by
  ext z
  change H (unitInterval.symm (unitInterval.symm z.1), z.2) = H z
  rw [unitInterval.symm_symm]

/-- Transport over a homotopy of base maps gives an isomorphism on relative
homology. Both round trips preserve the original coordinate in the pair. -/
theorem transportPair_isIso {B : BasedCW.{u}} (P : Pair.{u})
    {f g : P.space ⟶ B.space} (H : C(I × P.space, B.toBasedSpace))
    (h₀ : ∀ x, H (0,x) = f x) (h₁ : ∀ x, H (1,x) = g x) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (transportPair P H h₀ h₁)) := by
  let i := transportPair P H h₀ h₁
  have hr₀ : ∀ x, reverseEndpoint H (0,x) = g x := by simpa [reverseEndpoint] using h₁
  have hr₁ : ∀ x, reverseEndpoint H (1,x) = f x := by simpa [reverseEndpoint] using h₀
  let j := transportPair P (reverseEndpoint H) hr₀ hr₁
  have H₁ : PairHomotopy (𝟙 _) (i ≫ j) := transportPairRoundTrip P H h₀ h₁
  have H₂ : PairHomotopy (𝟙 _) (j ≫ i) := by
    have h := transportPairRoundTrip P (reverseEndpoint H) hr₀ hr₁
    have e : ∀ (K : C(I × P.space, B.toBasedSpace)) (e : K = H)
      (a : ∀ x, K (0,x) = f x) (b : ∀ x, K (1,x) = g x),
      transportPair P K a b = i := by
        intro K e a b
        subst K
        rfl
    simpa only [e _ (reverseEndpoint_reverse H)] using h
  let R := relativeHomologyFunctor F₂ k
  refine ⟨⟨R.map j, ?_, ?_⟩⟩
  · rw [← R.map_comp, ← (P202.PrismHomotopy.relativeHomology F₂ F₂ H₁ k).1, R.map_id]
  · rw [← R.map_comp, ← (P202.PrismHomotopy.relativeHomology F₂ F₂ H₂ k).1, R.map_id]

end TransportOfPairs

section CharacteristicDiskTransport

open scoped unitInterval
open PathLayers.Specs (endpoint pathSpace fiber Cell disk diskProduct characteristic IsDiskLift
  emptyPair layer stageToTotal)
open Top03Specs.HomologyCrossProduct (unionPair)
open P202Specs.RelativeSingularChains (PairMap)

private def constantEndpoint (B : BasedCW.{u}) (X : TopCat.{u}) : X ⟶ B.space :=
  TopCat.ofHom (ContinuousMap.const _ B.point)

/-- The endpoint pullback of a constant map is the product with the actual
compact-open loop space. -/
private def constantPullbackIso (B : BasedCW.{u}) (P : Pair.{u}) :
    unionPair P (emptyPair (fiber B)) ≅ pullbackPair P (constantEndpoint B P.space) where
  hom := ⟨TopCat.ofHom ⟨fun z => ⟨(z.1, ⟨z.2.toContinuousMap, z.2.source⟩), z.2.target.symm⟩,
    (continuous_fst.prodMk
      ((continuous_induced_dom (f := fun x : Path B.point B.point => x.toContinuousMap)).comp
        continuous_snd |>.subtype_mk _)).subtype_mk _⟩, fun z hz => by
    rcases hz with h | h
    · exact h
    · exact False.elim h⟩
  inv := ⟨TopCat.ofHom ⟨fun z => (z.1.1,
      ⟨z.1.2.1, z.1.2.2, z.2.symm⟩),
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_induced_rng.mpr
        ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val))⟩,
    fun _ h => Or.inl h⟩
  hom_inv_id := PairMap.ext _ _ (TopCat.ext fun z => Prod.ext rfl (Path.ext rfl))
  inv_hom_id := PairMap.ext _ _ (TopCat.ext fun z => by
    apply Subtype.ext
    exact Prod.ext rfl (Subtype.ext rfl))

private abbrev diskEndpoint (B : BasedCW.{u}) (p : ℕ) (i : Cell B p) :
    (disk p).space ⟶ B.space :=
  (characteristic B p i).map ≫ stageToTotal (𝟙 B.space) (p+1)

private theorem diskLiftSection {B : BasedCW.{u}} {p : ℕ} {i : Cell B p}
    {l : diskProduct B p ⟶ layer (endpoint B) p} (hl : IsDiskLift B p i l) :
    ∃ (s : ∀ x : (disk p).space, Path B.point (diskEndpoint B p i x)),
      Continuous (fun z : I × (disk p).space => s z.2 z.1) ∧
      ∀ (x : (disk p).space) (z : fiber B) (t : I),
        (l.map (x,z)).val.val t = (z.trans (s x)) t := by
  obtain ⟨s, hs⟩ := hl
  refine ⟨s, ?_, hs⟩
  let m : I → I := fun t => ⟨((t : ℝ)+1)/2, by
    constructor <;> linarith [t.property.1, t.property.2]⟩
  have hm : Continuous m := ((continuous_subtype_val.add continuous_const).div_const _).subtype_mk _
  let γ : (disk p).space → C(I, B.toBasedSpace) := fun x =>
    (l.map (x, Path.refl B.point)).val.val
  have hγ : Continuous γ :=
    (continuous_subtype_val.comp continuous_subtype_val).comp
      (l.map.hom.continuous.comp (continuous_id.prodMk continuous_const))
  have hc : Continuous (fun z : I × (disk p).space => γ z.2 (m z.1)) :=
    (hγ.comp continuous_snd).eval (hm.comp continuous_fst)
  convert hc using 1
  ext z
  rw [show γ z.2 (m z.1) = ((Path.refl B.point).trans (s z.2)) (m z.1) from
    hs z.2 (Path.refl B.point) (m z.1)]
  have ha : (1 : ℝ)/2 ≤ (m z.1 : ℝ) := by
    change 1/2 ≤ ((z.1 : ℝ)+1)/2
    linarith [z.1.property.1]
  have h := (Path.refl B.point).extend_trans_of_half_le (s z.2) ha
  rw [Path.extend_extends'] at h
  have he : 2 * (m z.1 : ℝ) - 1 = (z.1 : ℝ) := by dsimp [m]; ring
  rw [he, Path.extend_extends'] at h
  exact h.symm

/-- Each supplied disk lift induces exactly the transport comparison on
the pullback over its characteristic disk. -/
theorem diskLift_factors {B : BasedCW.{u}} {p : ℕ} {i : Cell B p}
    {l : diskProduct B p ⟶ layer (endpoint B) p} (hl : IsDiskLift B p i l) :
    ∃ e : diskProduct B p ⟶ pullbackPair (disk p) (diskEndpoint B p i),
      (∀ k : ℤ, IsIso ((relativeHomologyFunctor F₂ k).map e)) ∧
      ∀ x : (diskProduct B p).space, (e.map x).val = (x.1, (l.map x).val) := by
  obtain ⟨s, hs, hls⟩ := diskLiftSection hl
  let K : C(I × (disk p).space, B.toBasedSpace) := ⟨fun z => s z.2 z.1, hs⟩
  have h₀ : ∀ x, K (0,x) = constantEndpoint B (disk p).space x := fun x => (s x).source
  have h₁ : ∀ x, K (1,x) = diskEndpoint B p i x := fun x => (s x).target
  let a := constantPullbackIso B (disk p)
  let e := a.hom ≫ transportPair (disk p) K h₀ h₁
  refine ⟨e, ?_, ?_⟩
  · intro k
    haveI := transportPair_isIso (disk p) K h₀ h₁ k
    rw [Functor.map_comp]
    infer_instance
  · intro x
    refine Prod.ext ?_ ?_
    · rfl
    apply Subtype.ext
    ext t
    change ((transportPair (disk p) K h₀ h₁).map (a.hom.map x)).val.2.val t =
      (l.map (x.1,x.2)).val.val t
    rw [transportPair_apply, endpointHomotopyLift_apply, hls]
    let u : ℝ := (t : ℝ) * (1 + ((1 : I) : ℝ))
    have hu : u = 2 * (t : ℝ) := by dsimp [u]; norm_num; ring
    let z : Path B.point B.point := x.2
    change (if u ≤ 1 then z (clampTime u) else s x.1 (clampTime (u - 1))) =
      (z.trans (s x.1)) t
    rw [hu]
    change (if 2 * (t : ℝ) ≤ 1 then z.extend (2 * (t : ℝ))
        else (s x.1).extend (2 * (t : ℝ) - 1)) =
      (if (t : ℝ) ≤ 1/2 then z.extend (2 * (t : ℝ))
        else (s x.1).extend (2 * (t : ℝ) - 1))
    have ht : 2 * (t : ℝ) ≤ 1 ↔ (t : ℝ) ≤ 1/2 := by constructor <;> intro h <;> linarith
    simp only [ht]

end CharacteristicDiskTransport

section CollarLocalization

open P202Specs.Excision
open P202Specs.RelativeSingularChains (PairMap)
open P202.Homology.CellLocalization

private theorem pullbackPairMap_isIso {B : BasedCW.{u}} {P Q : Pair.{u}}
    {f : P.space ⟶ B.space} {g : Q.space ⟶ B.space} (e : P ⟶ Q) [IsIso e]
    (he : e.map ≫ g = f) :
    IsIso (pullbackPairMap e he) := by
  let e' := inv e
  have h' : e'.map ≫ f = g := by
    rw [← he, ← Category.assoc]
    have hv := congrArg PairMap.map (IsIso.inv_hom_id e)
    change e'.map ≫ e.map = 𝟙 _ at hv
    rw [hv, Category.id_comp]
  refine ⟨⟨pullbackPairMap e' h', ?_, ?_⟩⟩
  · apply PairMap.ext
    apply TopCat.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · have hv := congrArg PairMap.map (IsIso.hom_inv_id e)
      exact ConcreteCategory.congr_hom hv z.1.1
    · rfl
  · apply PairMap.ext
    apply TopCat.ext
    intro z
    apply Subtype.ext
    apply Prod.ext
    · have hv := congrArg PairMap.map (IsIso.inv_hom_id e)
      exact ConcreteCategory.congr_hom hv z.1.1
    · rfl

private def pullbackExcisionMap {B : BasedCW.{u}} {D E : Data.{u}}
    (m : Map D E) {f : D.pair.space ⟶ B.space} {g : E.pair.space ⟶ B.space}
    (h : m.pairMap.map ≫ g = f) : Map (pullbackExcision D f) (pullbackExcision E g) where
  pairMap := pullbackPairMap m.pairMap h
  outside := fun _ hx => m.outside hx

private theorem pullback_excision_map_isIso {B : BasedCW.{u}} {D E : Data.{u}}
    (m : Map D E) [IsIso m.excised] {f : D.pair.space ⟶ B.space} {g : E.pair.space ⟶ B.space}
    (h : m.pairMap.map ≫ g = f) (k : ℕ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (pullbackPairMap m.pairMap h)) := by
  let R := relativeHomologyFunctor F₂ (k : ℤ)
  let a := pullbackExcisionIso D f
  let b := pullbackExcisionIso E g
  let M := pullbackExcisionMap m h
  have hs : m.excised.map ≫ (E.inclusion.map ≫ g) = D.inclusion.map ≫ f := by
    rw [← Category.assoc, ← h, ← Category.assoc]
    exact congrArg (fun e => e ≫ g) (congrArg PairMap.map m.square.symm)
  let p := pullbackPairMap m.excised hs
  haveI : IsIso p := pullbackPairMap_isIso m.excised hs
  have hp : a.hom ≫ M.excised = p ≫ b.hom := PairMap.ext _ _ rfl
  haveI : IsIso (R.map M.excised) := by
    haveI : IsIso (R.map a.hom ≫ R.map M.excised) := by
      rw [← R.map_comp, hp, R.map_comp]
      infer_instance
    exact IsIso.of_isIso_comp_left (R.map a.hom) _
  haveI : IsIso (R.map (pullbackExcision D f).inclusion) :=
    P202.Homology.Coefficients.excision F₂ F₂ (pullbackExcision D f) k
  haveI : IsIso (R.map (pullbackExcision E g).inclusion) :=
    P202.Homology.Coefficients.excision F₂ F₂ (pullbackExcision E g) k
  haveI : IsIso (R.map (pullbackExcision D f).inclusion ≫ R.map M.pairMap) := by
    rw [← R.map_comp, M.square, R.map_comp]
    infer_instance
  change IsIso (R.map M.pairMap)
  exact IsIso.of_isIso_comp_left (R.map (pullbackExcision D f).inclusion) _

/-- Excision localizes the endpoint pullback of the skeletal pair to the
endpoint pullbacks of the characteristic disks. -/
theorem pullback_characteristicDiskSumMap_isIso {B : BasedCW.{u}}
    (X : Type u) [TopologicalSpace X] [P202.Cellular.CWStructure X] (p k : ℕ)
    (f : (P202Specs.CellularChains.skeletalPair X p).space ⟶ B.space) :
    let c := P202.Homology.CellLocalization.characteristicDiskSumMap X p
    IsIso ((relativeHomologyFunctor F₂ k).map
      (pullbackPairMap (f := c.map ≫ f) (g := f) c rfl)) := by
  let c := P202.Homology.CellLocalization.characteristicDiskSumMap X p
  let D := diskCollarExcision X p
  let E := skeletalCollarExcision X p
  let M := collarExcisionMap X p
  let R := relativeHomologyFunctor F₂ (k : ℤ)
  let a : P202.Homology.CellLocalization.characteristicDiskSumPair X p ⟶ D.pair :=
    ⟨𝟙 _, diskSumBoundary_subset_collar X p⟩
  let b : P202Specs.CellularChains.skeletalPair X p ⟶ E.pair :=
    ⟨𝟙 _, collarNeighborhood_contains X p⟩
  let i := pullbackPairMap (Q := D.pair) (f := c.map ≫ f) (g := c.map ≫ f) a (Category.id_comp _)
  let j := pullbackPairMap (Q := E.pair) (f := f) (g := f) b (Category.id_comp _)
  let m := pullbackPairMap (P := D.pair) (Q := E.pair) (f := c.map ≫ f) (g := f) M.pairMap rfl
  let q := pullbackPairMap (f := c.map ≫ f) (g := f) c rfl
  haveI : IsIso (R.map i) := pullback_enlargement_isIso _ _ _ (diskSumCollar_deformation X p) k
  haveI : IsIso (R.map j) := pullback_enlargement_isIso _ _ _ (collarNeighborhood_deformation X p) k
  haveI : IsIso M.excised := by
    change IsIso (collarExcisionMap X p).excised
    rw [← complementPairIso_hom]
    infer_instance
  haveI : IsIso (R.map m) := pullback_excision_map_isIso M rfl k
  have h : q ≫ j = i ≫ m := PairMap.ext _ _ rfl
  haveI : IsIso (R.map q ≫ R.map j) := by
    rw [← R.map_comp, h, R.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (R.map j)

end CollarLocalization


section LowestProductDegree

open scoped TensorProduct DirectSum
open P202Specs.AlexanderWhitney (Diagonal)
open P202Specs.TopologicalKunneth (TailDiagonal)
open Top03Specs.HomologyCrossProduct (unionPair homologyCrossProduct absoluteToRelative)
open Top03Specs.RelativeHomologyKunneth (OpenPair TensorSum TorSum TorSummand)
open Top03.Products.Expected (productPairMap)
open P202Specs.RelativeSingularChains (PairMap)

private theorem openPair_cross_surjective (P Q : OpenPair.{u}) (p : ℕ)
    (hv : ∀ j : ℕ, j < p → IsZero (HR F₂ P.val j)) :
    Function.Surjective (homologyCrossProduct F₂ P.val Q.val p 0) := by
  classical
  obtain ⟨M, T, ⟨S⟩, _⟩ := Top03.Products.relativeHomologyKunneth F₂
  letI (i : TailDiagonal p) : Subsingleton (TorSummand F₂ M P.val Q.val i.val) := by
    have hj : i.val.1 < p := by have := i.property; omega
    haveI : Subsingleton ((P103.Specs.Ch11.TorBalance.commRightFunctor F₂).obj
        (Top03Specs.RelativeHomologyKunneth.H F₂ P.val i.val.1)) := ModuleCat.subsingleton_of_isZero
          ((P103.Specs.Ch11.TorBalance.commRightFunctor F₂).map_isZero (hv i.val.1 hj))
    exact P103.Ch12.FiniteLengthTorVanishing.tor_subsingleton_zero _
      (M P.val i.val.1) _
  haveI : Subsingleton (TorSum F₂ M T P.val Q.val p) := by
    delta TorSum
    infer_instance
  let i : Diagonal p := ⟨(p,0), Nat.add_zero p⟩
  let j : (HR F₂ P.val p ⊗[F₂] HR F₂ Q.val 0) →ₗ[F₂] TensorSum F₂ P.val Q.val p :=
    DirectSum.lof F₂ (Diagonal p)
      (fun a => Top03Specs.RelativeHomologyKunneth.TensorSummand F₂ P.val Q.val a.val) i
  have hj : Function.Surjective (j :
      (HR F₂ P.val p ⊗[F₂] HR F₂ Q.val 0) →ₗ[F₂] TensorSum F₂ P.val Q.val p) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of k x =>
      by_cases hk : k = i
      · subst k
        exact ⟨x, rfl⟩
      · have he : k.val.1 < p := by
          have hk' : k.val.1 + k.val.2 = p := k.property
          by_contra! hn
          apply hk
          apply Subtype.ext
          apply Prod.ext <;> (dsimp [i]; omega)
        haveI := ModuleCat.subsingleton_of_isZero (hv k.val.1 he)
        haveI : Subsingleton (Top03Specs.RelativeHomologyKunneth.TensorSummand F₂ P.val Q.val k.val) :=
          inferInstanceAs (Subsingleton (HR F₂ P.val k.val.1 ⊗[F₂] HR F₂ Q.val k.val.2))
        obtain rfl : x = 0 := Subsingleton.elim _ _
        exact ⟨0, by rw [map_zero, map_zero]⟩
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a+b, map_add _ _ _⟩
  intro y
  obtain ⟨x, hx⟩ := (S.exact P Q p y).mp (Subsingleton.elim _ _)
  obtain ⟨w, rfl⟩ := hj x
  use w
  exact (LinearMap.congr_fun (S.α_product P Q p 0) w).symm.trans hx


open scoped unitInterval
open PathLayers.Specs (disk emptyPair)
open P202.Homology.CellLocalization (outerDiskDeformation outerDiskDeformation_zero
  outerDiskDeformation_one outerDiskDeformation_fixed)

private abbrev refDisk (p : ℕ) : Pair.{u} := P202Specs.CellularChains.referenceDiskPair p

private def diskCollar (p : ℕ) : Pair.{u} :=
  ⟨(refDisk p).space, {x | 1 / 2 < ‖x.down.val‖}⟩

private theorem diskCollar_open (p : ℕ) : IsOpen (diskCollar p).subspace :=
  isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown).norm

private def diskCollarInclusion (p : ℕ) : refDisk p ⟶ diskCollar p :=
  ⟨𝟙 _, fun x hx => by
    change 1 / 2 < ‖x.down.val‖
    change ‖x.down.val‖ = 1 at hx
    norm_num [hx]⟩

private theorem norm_eq_one_iff_boundary (p : ℕ) (x : (refDisk p : Pair.{u}).space) :
    ‖x.down.val‖ = 1 ↔ x ∈ (refDisk p).subspace := Iff.rfl

private theorem diskCollarProduct_deformation (p : ℕ) (Y : TopCat.{u}) :
    P202.Cellular.StrongDeformationRetracts (unionPair (refDisk p) (emptyPair Y)).subspace
      (unionPair (diskCollar p) (emptyPair Y)).subspace := by
  let N := (unionPair (diskCollar p) (emptyPair Y)).subspace
  let A := (unionPair (refDisk p) (emptyPair Y)).subspace
  let o : C(N, P202.Topology.Collar.OuterDisk p) :=
    ⟨fun x => ⟨x.1.1.down, x.2.elim id False.elim⟩,
      (continuous_uliftDown.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _⟩
  let h : C(N × I, P202.Topology.Collar.OuterDisk p) :=
    (outerDiskDeformation p).comp ⟨fun z => (o z.1,z.2),
      (o.continuous.comp continuous_fst).prodMk continuous_snd⟩
  let H : C(N × I, N) :=
    ⟨fun z => ⟨(⟨(h z).val⟩, z.1.1.2), Or.inl (h z).2⟩,
      ((continuous_uliftUp.comp (continuous_subtype_val.comp h.continuous)).prodMk
        (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))).subtype_mk _⟩
  refine ⟨fun x hx => Or.inl ((diskCollarInclusion p).mapsTo (hx.elim id False.elim)), H, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun y : P202.Topology.Collar.OuterDisk p => ULift.up y.val)
        (outerDiskDeformation_zero p (o x))) rfl
  · intro x
    exact Or.inl ((norm_eq_one_iff_boundary p (H (x,1)).val.1).mp (outerDiskDeformation_one p (o x)))
  · intro x t hx
    apply Subtype.ext
    exact Prod.ext
      (congrArg (fun y : P202.Topology.Collar.OuterDisk p => ULift.up y.val)
        (outerDiskDeformation_fixed p (o x) t
          ((norm_eq_one_iff_boundary p x.val.1).mpr (hx.elim id False.elim)))) rfl

private theorem diskCollarProduct_isIso (p : ℕ) (Y : TopCat.{u}) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map
      (productPairMap (diskCollarInclusion p) (𝟙 (emptyPair Y))).unionMap) := by
  let h := diskCollarProduct_deformation p Y
  have e : (productPairMap (diskCollarInclusion p) (𝟙 (emptyPair Y))).unionMap =
      ⟨𝟙 _, h.1⟩ := PairMap.ext _ _ (TopCat.ext fun _ => rfl)
  rw [e]
  exact P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ _ _ h k

private theorem disk_lowHomology (p j : ℕ) (hj : j < p) :
    IsZero (HR F₂ (refDisk p : Pair.{u}) j) := by
  exact (P202.Homology.DiskBridge.referenceDiskHomology F₂ F₂ p j).2 (by omega)


private theorem diskCollarInclusion_isIso (p : ℕ) (k : ℤ) :
    IsIso ((relativeHomologyFunctor F₂ k).map (diskCollarInclusion p : refDisk.{u} p ⟶ _)) := by
  let h : P202.Cellular.StrongDeformationRetracts (refDisk p : Pair.{u}).subspace
      (diskCollar p).subspace := by
    let N := (diskCollar p : Pair.{u}).subspace
    let o : C(N, P202.Topology.Collar.OuterDisk p) :=
      ⟨fun x => ⟨x.1.down, x.2⟩,
        (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _⟩
    let h : C(N × I, P202.Topology.Collar.OuterDisk p) :=
      (outerDiskDeformation p).comp ⟨fun z => (o z.1,z.2),
        (o.continuous.comp continuous_fst).prodMk continuous_snd⟩
    let H : C(N × I, N) :=
      ⟨fun z => ⟨⟨(h z).val⟩, (h z).2⟩,
        (continuous_uliftUp.comp (continuous_subtype_val.comp h.continuous)).subtype_mk _⟩
    refine ⟨(diskCollarInclusion p).mapsTo, H, ?_, ?_, ?_⟩
    · intro x
      apply Subtype.ext
      exact congrArg (fun y : P202.Topology.Collar.OuterDisk p => ULift.up y.val)
        (outerDiskDeformation_zero p (o x))
    · intro x
      exact (norm_eq_one_iff_boundary p _).mp (outerDiskDeformation_one p (o x))
    · intro x t hx
      apply Subtype.ext
      exact congrArg (fun y : P202.Topology.Collar.OuterDisk p => ULift.up y.val)
        (outerDiskDeformation_fixed p (o x) t ((norm_eq_one_iff_boundary p x.val).mpr hx))
  exact P202.Homology.CellLocalization.enlargement_isIso F₂ F₂ _ _ h k

private theorem referenceDisk_cross_surjective (p : ℕ) (Y : TopCat.{u}) :
    Function.Surjective (homologyCrossProduct F₂ (refDisk p) (emptyPair Y) p 0) := by
  let Q := emptyPair Y
  let a := diskCollarInclusion.{u} p
  let P : OpenPair.{u} := ⟨diskCollar p, diskCollar_open p⟩
  let Q' : OpenPair.{u} := ⟨Q, isOpen_empty⟩
  let k := (productPairMap a (𝟙 Q)).unionMap
  let R := relativeHomologyFunctor F₂ p
  haveI : IsIso (R.map k) := diskCollarProduct_isIso p Y p
  haveI : IsIso (R.map a) := diskCollarInclusion_isIso p p
  let e := (asIso (R.map a)).toLinearEquiv
  have hlow (j : ℕ) (hj : j < p) : IsZero (HR F₂ P.val j) := by
    haveI := diskCollarInclusion_isIso.{u} p j
    exact (asIso ((relativeHomologyFunctor F₂ j).map a)).isZero_iff.mp (disk_lowHomology p j hj)
  let e' : (HR F₂ (refDisk p) p ⊗[F₂] HR F₂ Q 0) ≃ₗ[F₂]
      (HR F₂ P.val p ⊗[F₂] HR F₂ Q 0) := TensorProduct.congr e (LinearEquiv.refl F₂ _)
  intro y
  obtain ⟨v, hv⟩ := openPair_cross_surjective P Q' p hlow (R.map k y)
  refine ⟨e'.symm v, (asIso (R.map k)).toLinearEquiv.injective ?_⟩
  have hw := LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_natural F₂ a (𝟙 Q) p 0) (e'.symm v)
  change R.map k (homologyCrossProduct F₂ (refDisk p) Q p 0 (e'.symm v)) =
    homologyCrossProduct F₂ P.val Q p 0
      (TensorProduct.map (R.map a).hom
        ((relativeHomologyFunctor F₂ 0).map (𝟙 Q)).hom (e'.symm v)) at hw
  rw [(relativeHomologyFunctor F₂ 0).map_id] at hw
  exact hw.trans ((congrArg (homologyCrossProduct F₂ P.val Q p 0) (e'.apply_symm_apply v)).trans hv)



open private diskChart diskChart_closedBall diskChart_sphere
  from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def diskChartPairIso (p : ℕ) : refDisk.{u} p ≅ disk p := by
  let h := diskChart p
  let d : (refDisk.{u} p).space ≃ₜ (disk p : Pair.{u}).space :=
    Homeomorph.ulift.trans
      (((h.image (Metric.closedBall 0 1)).trans
        (Homeomorph.setCongr (diskChart_closedBall p))).trans Homeomorph.ulift.symm)
  have hsub (x : (refDisk.{u} p).space) : d x ∈ (disk p).subspace ↔ x ∈ (refDisk p).subspace := by
    change h x.down.val ∈ Metric.sphere 0 1 ↔ ‖x.down.val‖ = 1
    rw [← diskChart_sphere p, h.injective.mem_set_image, Metric.mem_sphere, dist_zero_right]
  refine ⟨⟨TopCat.ofHom ⟨d, d.continuous⟩, fun x hx => (hsub x).mpr hx⟩,
    ⟨TopCat.ofHom ⟨d.symm, d.symm.continuous⟩, fun x hx => (hsub (d.symm x)).mp ?_⟩,
    PairMap.ext _ _ (TopCat.ext d.left_inv), PairMap.ext _ _ (TopCat.ext d.right_inv)⟩
  simpa only [Homeomorph.apply_symm_apply] using hx

private def productPairIso {P P' Q Q' : Pair.{u}} (e : P ≅ P') (d : Q ≅ Q') :
    unionPair P Q ≅ unionPair P' Q' where
  hom := (productPairMap e.hom d.hom).unionMap
  inv := (productPairMap e.inv d.inv).unionMap
  hom_inv_id := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact Prod.ext
      (ConcreteCategory.congr_hom (congrArg PairMap.map e.hom_inv_id) x.1)
      (ConcreteCategory.congr_hom (congrArg PairMap.map d.hom_inv_id) x.2)
  inv_hom_id := by
    apply PairMap.ext
    apply TopCat.ext
    intro x
    exact Prod.ext
      (ConcreteCategory.congr_hom (congrArg PairMap.map e.inv_hom_id) x.1)
      (ConcreteCategory.congr_hom (congrArg PairMap.map d.inv_hom_id) x.2)

private theorem disk_cross_surjective (p : ℕ) (Y : TopCat.{u}) :
    Function.Surjective (homologyCrossProduct F₂ (disk p) (emptyPair Y) p 0) := by
  let e := diskChartPairIso.{u} p
  let Q := emptyPair Y
  let R := relativeHomologyFunctor F₂ p
  let f := productPairIso e (Iso.refl Q)
  intro x
  obtain ⟨v, hv⟩ := referenceDisk_cross_surjective p Y ((R.mapIso f).inv x)
  refine ⟨TensorProduct.map (R.map e.hom).hom
      ((relativeHomologyFunctor F₂ 0).map (𝟙 Q)).hom v, ?_⟩
  exact (LinearMap.congr_fun
    (Top03.Products.homologyCrossProduct_natural F₂ e.hom (𝟙 Q) p 0) v).symm.trans
      ((congrArg (R.map f.hom) hv).trans ((R.mapIso f).inv_hom_id_apply x))



open PathLayers.Specs (diskProduct fiber layer endpoint characteristic Cell cellProbe fiberEval IsDiskLift)

private theorem disk_span (p : ℕ) (g : HR F₂ (disk p : Pair.{u}) p) (hg : g ≠ 0) :
    ∀ a : HR F₂ (disk p : Pair.{u}) p, ∃ c : F₂, c • g = a := by
  obtain ⟨e⟩ := (P202.Homology.DiskBridge.referenceDiskHomology F₂ F₂ p p).1 rfl
  have hr : Module.finrank F₂ (HR F₂ (disk p : Pair.{u}) p) = 1 :=
    (((relativeHomologyFunctor F₂ p).mapIso (diskChartPairIso p)).toLinearEquiv.symm.trans
      e).finrank_eq.trans (Module.finrank_self F₂)
  exact (finrank_eq_one_iff_of_nonzero' g hg).mp hr

private theorem fiber_unit_generator (B : BasedCW.{u}) [PathConnectedSpace (fiber B)] :
    ∃ w₀ : H F₂ (fiber B) 0, fiberEval B 0 (cohomologyUnit (fiber B)) w₀ = 1 ∧
      ∀ w : H F₂ (fiber B) 0, (fiberEval B 0 (cohomologyUnit (fiber B)) w) • w₀ = w := by
  let X := fiber B
  obtain ⟨h₀⟩ := P202.SingularDegreeZero.degreeZero F₂ F₂ X
  let e : H F₂ X 0 ≃ₗ[F₂] F₂ :=
    h₀.trans (Finsupp.uniqueLinearEquiv F₂ F₂ (Classical.arbitrary (ZerothHomotopy X)))
  let k := fiberEval B 0 (cohomologyUnit X)
  have hk : k ≠ 0 := by
    intro h
    apply unit_ne_zero X
    apply ((P202.UniversalCoefficients.field_duality F₂).1 X 0).1
    change k = kronecker F₂ X 0 0
    rw [h, map_zero]
  obtain ⟨w, hw⟩ : ∃ w, k w ≠ 0 := by
    by_contra! h
    exact hk (LinearMap.ext fun w => h w)
  let w₀ := (k w)⁻¹ • w
  have hw₀ : k w₀ = 1 := by
    change k ((k w)⁻¹ • w) = 1
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
  refine ⟨w₀, hw₀, ?_⟩
  have hne : w₀ ≠ 0 := fun h => one_ne_zero (hw₀.symm.trans (h ▸ k.map_zero))
  have hd : Module.finrank F₂ (H F₂ X 0) = 1 :=
    e.finrank_eq.trans (Module.finrank_self F₂)
  intro v
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' w₀ hne).mp hd v
  change (k (a • w₀)) • w₀ = _
  rw [map_smul, hw₀, smul_eq_mul, mul_one]

private def diskProductProjection (B : BasedCW.{u}) (p : ℕ) :
    diskProduct B p ⟶ disk p :=
  ⟨TopCat.ofHom ⟨Prod.fst, continuous_fst⟩, fun _ h => h.elim id False.elim⟩

private def diskProductSection (B : BasedCW.{u}) (p : ℕ) : disk p ⟶ diskProduct B p :=
  ⟨TopCat.ofHom ⟨fun x => (x, Path.refl B.point), continuous_id.prodMk continuous_const⟩,
    fun _ h => Or.inl h⟩

private def diskFiberCross (B : BasedCW.{u}) (p : ℕ)
    (a : HR F₂ (disk p) p) (w : H F₂ (fiber B) 0) : HR F₂ (diskProduct B p) p :=
  homologyCrossProduct F₂ (disk p) (emptyPair (fiber B)) p 0
    (a ⊗ₜ[F₂] absoluteToRelative F₂ (emptyPair (fiber B)) 0 w)

private theorem diskProduct_spanned (B : BasedCW.{u}) [PathConnectedSpace (fiber B)]
    (p : ℕ) (g : HR F₂ (disk p) p) (hg : g ≠ 0) :
    ∃ w₀ : H F₂ (fiber B) 0, fiberEval B 0 (cohomologyUnit (fiber B)) w₀ = 1 ∧
      (∀ w : H F₂ (fiber B) 0, (fiberEval B 0 (cohomologyUnit (fiber B)) w) • w₀ = w) ∧
      ∀ y : HR F₂ (diskProduct B p) p, ∃ c : F₂, c • diskFiberCross B p g w₀ = y := by
  obtain ⟨w₀, h1, hw⟩ := fiber_unit_generator B
  refine ⟨w₀, h1, hw, ?_⟩
  let Q := emptyPair (fiber B)
  letI : IsEmpty Q.sub := ⟨fun x => x.2⟩
  haveI : IsIso (P202Specs.RelativeSingularChains.projection
      (P202Specs.SingularChains.ordinaryFunctor F₂ F₂) Q) :=
    P202.Homology.emptySubspace_projection_isIso F₂ F₂ Q
  haveI : IsIso (absoluteToRelative F₂ Q 0) :=
    (HomologicalComplex.homologyFunctor _ _ 0).map_isIso _
  let e := (asIso (absoluteToRelative F₂ Q 0)).toLinearEquiv
  intro y
  obtain ⟨v, rfl⟩ := disk_cross_surjective p (fiber B) y
  induction v using TensorProduct.inductionOn with
  | tmul a z =>
    obtain ⟨c, rfl⟩ := disk_span p g hg a
    let w := e.symm z
    have hz : z = e ((fiberEval B 0 (cohomologyUnit (fiber B)) w) • w₀) :=
      (e.apply_symm_apply z).symm.trans (congrArg e (hw w).symm)
    refine ⟨c * fiberEval B 0 (cohomologyUnit (fiber B)) w, ?_⟩
    rw [hz, map_smul]
    rw [TensorProduct.smul_tmul_smul, map_smul]
    rfl
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a+b, by rw [add_smul, ha, hb, map_add]⟩

/-- The fiber-zero probe projects with coefficient given by evaluation on
the unit. Surjectivity and the section determine the coefficient over F₂. -/
private theorem diskFiberCross_projection (B : BasedCW.{u}) [PathConnectedSpace (fiber B)]
    (p : ℕ) (g : HR F₂ (disk p) p) (hg : g ≠ 0) (w : H F₂ (fiber B) 0) :
    (relativeHomologyFunctor F₂ p).map (diskProductProjection B p) (diskFiberCross B p g w) =
      (fiberEval B 0 (cohomologyUnit (fiber B)) w) • g := by
  obtain ⟨w₀, h1, hw, hy⟩ := diskProduct_spanned B p g hg
  let R := relativeHomologyFunctor F₂ p
  let π := diskProductProjection B p
  let s := diskProductSection B p
  have his : s ≫ π = 𝟙 _ := PairMap.ext _ _ (TopCat.ext fun _ => rfl)
  have hp : R.map π (R.map s g) = g := by
    rw [← ModuleCat.comp_apply, ← R.map_comp, his, R.map_id]
    rfl
  obtain ⟨c, hc⟩ := hy (R.map s g)
  have hcg := congrArg (R.map π) hc
  rw [hp, map_smul] at hcg
  have hc0 : c ≠ 0 := fun e => hg (hcg.symm.trans (by rw [e, zero_smul]))
  have hc1 : c = 1 := (by decide : ∀ d : F₂, d ≠ 0 → d = 1) c hc0
  rw [hc1, one_smul] at hcg
  let t := fiberEval B 0 (cohomologyUnit (fiber B)) w
  have htw : t • w₀ = w := hw w
  change R.map π (diskFiberCross B p g w) = t • g
  rw [← htw]
  rw [diskFiberCross, map_smul, TensorProduct.tmul_smul, map_smul, map_smul]
  exact congrArg (t • ·) hcg


end LowestProductDegree

section GlobalDiskComparison

open scoped unitInterval TensorProduct
open PathLayers.Specs (disk diskProduct emptyPair fiber endpoint pathSpace stageToTotal skeletonBelow
  stageSet layer characteristic Cell IsDiskLift cellProbe layerEval fiberEval)
open Top03Specs.HomologyCrossProduct (unionPair)
open P202Specs.RelativeSingularChains (PairMap)
open P202.Homology.CellSums (sumPair sumPairInclusion sumRelativeHomologyIso
  sumRelativeHomologyIso_single)
open P202.Homology.DiskSumBridge (liftedCharacteristicMap liftedDiskSumPair diskSumPairIso)
open P202Specs.CellularChains (skeletalPair)
open private skeletonLT_eq from MathGenome.Internal.ComputationalClassicalAndRealGeometry.JointGeometry.GEO13_SpaceCofibers_Foundations

private def sumProductIso (J : Type u) (P Q : Pair.{u}) :
    sumPair J (unionPair P Q) ≅ unionPair (sumPair J P) Q := by
  let e : (sumPair J (unionPair P Q)).space ≃ₜ (unionPair (sumPair J P) Q).space :=
    Homeomorph.sigmaProdDistrib (X := fun _ : J => P.space) (Y := Q.space) |>.symm
  refine ⟨⟨TopCat.ofHom ⟨e, e.continuous⟩, fun _ h => h⟩,
    ⟨TopCat.ofHom ⟨e.symm, e.symm.continuous⟩, fun _ h => h⟩,
    PairMap.ext _ _ (TopCat.ext e.left_inv), PairMap.ext _ _ (TopCat.ext e.right_inv)⟩

private def skeletalBasePairIso (B : BasedCW.{u}) (p : ℕ) :
    letI := SpaceCofibers.cwStructure B
    skeletalPair B.toBasedSpace p ≅ layer (𝟙 B.space) p := by
  letI := SpaceCofibers.cwStructure B
  have hs (n : ℕ) : P202.Cellular.skeletonLT B.toBasedSpace n = stageSet (𝟙 B.space) n :=
    skeletonLT_eq B n
  let e := Homeomorph.setCongr (hs (p+1))
  refine ⟨⟨TopCat.ofHom ⟨e, e.continuous⟩, fun x hx => ?_⟩,
    ⟨TopCat.ofHom ⟨e.symm, e.symm.continuous⟩, fun x hx => ?_⟩,
    PairMap.ext _ _ (TopCat.ext e.left_inv), PairMap.ext _ _ (TopCat.ext e.right_inv)⟩
  · change x.val ∈ stageSet (𝟙 B.space) p
    exact hs p ▸ hx
  · change x.val ∈ P202.Cellular.skeletonLT B.toBasedSpace p
    exact (hs p).symm ▸ hx

private def pullbackSkeletalLayerIso (B : BasedCW.{u}) (p : ℕ) :
    pullbackPair (layer (𝟙 B.space) p) (stageToTotal (𝟙 B.space) (p+1)) ≅
      layer (endpoint B) p := by
  let P := layer (𝟙 B.space) p
  let Q := layer (endpoint B) p
  let f := stageToTotal (𝟙 B.space) (p+1)
  let a : (pullbackPair P f).space ⟶ Q.space :=
    TopCat.ofHom ⟨fun z => ⟨z.1.2, show endpoint B z.1.2 ∈ skeletonBelow B (p+1) from
      z.2 ▸ z.1.1.2⟩, (continuous_snd.comp continuous_subtype_val).subtype_mk _⟩
  let b : Q.space ⟶ (pullbackPair P f).space :=
    TopCat.ofHom ⟨fun z => ⟨(⟨endpoint B z.val, z.2⟩, z.val), rfl⟩,
      (((endpoint B).hom.continuous.comp continuous_subtype_val).subtype_mk _ |>.prodMk
        continuous_subtype_val).subtype_mk _⟩
  refine ⟨⟨a, fun z hz => ?_⟩, ⟨b, fun _ h => h⟩, ?_, ?_⟩
  · change endpoint B z.1.2 ∈ skeletonBelow B p
    exact z.2 ▸ hz
  · apply PairMap.ext
    apply TopCat.ext
    intro z
    apply Subtype.ext
    exact Prod.ext (Subtype.ext z.2.symm) rfl
  · exact PairMap.ext _ _ (TopCat.ext fun x => Subtype.ext rfl)

private def characteristicProductSumMap (B : BasedCW.{u}) (p : ℕ)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p)) :
    sumPair (Cell B p) (unionPair (refDisk p) (emptyPair (fiber B))) ⟶ layer (endpoint B) p :=
  let d := productPairIso (diskChartPairIso.{u} p) (Iso.refl (emptyPair (fiber B)))
  ⟨TopCat.ofHom ⟨fun z => (l z.1).map (d.hom.map z.2),
    continuous_sigma fun i => (l i).map.hom.continuous.comp d.hom.map.hom.continuous⟩,
    fun z h => (l z.1).mapsTo (d.hom.mapsTo h)⟩

set_option maxHeartbeats 800000 in
private theorem characteristicProductSumMap_isIso (B : BasedCW.{u}) (p : ℕ)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (hl : ∀ i, IsDiskLift B p i (l i)) :
    IsIso ((relativeHomologyFunctor F₂ p).map (characteristicProductSumMap B p l)) := by
  classical
  letI := SpaceCofibers.cwStructure B
  let X := B.toBasedSpace
  let T := liftedDiskSumPair (Cell B p) p
  let S := skeletalPair X p
  let A := layer (𝟙 B.space) p
  let f₀ := stageToTotal (𝟙 B.space) (p+1)
  let c := P202.Homology.CellLocalization.characteristicDiskSumMap X p
  let d := diskSumPairIso (Cell B p) p
  let a := skeletalBasePairIso B p
  let f : S.space ⟶ B.space := a.hom.map ≫ f₀
  let g : T.space ⟶ B.space := d.hom.map ≫ c.map ≫ f
  let e := diskChartPairIso.{u} p
  choose s hs hls using fun i => diskLiftSection (hl i)
  let K : C(I × T.space, B.toBasedSpace) := by
    let k : C((Σ _ : Cell B p, (refDisk p : Pair.{u}).space × I), B.toBasedSpace) :=
      ⟨fun z => s z.1 (e.hom.map z.2.1) z.2.2,
        continuous_sigma fun i => (hs i).comp
          (continuous_snd.prodMk (e.hom.map.hom.continuous.comp continuous_fst))⟩
    let sh := Homeomorph.sigmaProdDistrib
      (X := fun _ : Cell B p => (refDisk p : Pair.{u}).space) (Y := I)
    exact k.comp ⟨fun z => sh (z.2,z.1), sh.continuous.comp continuous_swap⟩
  have h₀ : ∀ x, K (0,x) = constantEndpoint B T.space x := fun x => (s x.1 (e.hom.map x.2)).source
  have h₁ : ∀ x, K (1,x) = g x := fun x => (s x.1 (e.hom.map x.2)).target
  let U := sumProductIso (Cell B p) (refDisk p) (emptyPair (fiber B))
  let V := constantPullbackIso B T
  let W := transportPair T K h₀ h₁
  let d' := pullbackPairMap (f := g) (g := c.map ≫ f) d.hom rfl
  let c' := pullbackPairMap (f := c.map ≫ f) (g := f) c rfl
  let a' := pullbackPairMap (f := f) (g := f₀) a.hom rfl
  let b := pullbackSkeletalLayerIso B p
  let R := relativeHomologyFunctor F₂ p
  haveI : IsIso (R.map W) := transportPair_isIso T K h₀ h₁ p
  haveI : IsIso d' := pullbackPairMap_isIso d.hom _
  haveI : IsIso (R.map c') := pullback_characteristicDiskSumMap_isIso X p p f
  haveI : IsIso a' := pullbackPairMap_isIso a.hom _
  have h : U.hom ≫ V.hom ≫ W ≫ d' ≫ c' ≫ a' ≫ b.hom =
      characteristicProductSumMap B p l := by
    apply PairMap.ext
    apply TopCat.ext
    intro z
    apply Subtype.ext
    apply Subtype.ext
    ext t
    change ((W.map (V.hom.map (U.hom.map z))).val.2).val t =
      ((l z.1).map (e.hom.map z.2.1, z.2.2)).val.val t
    rw [transportPair_apply, endpointHomotopyLift_apply, hls]
    let q : Path B.point B.point := z.2.2
    let r := s z.1 (e.hom.map z.2.1)
    have ht : (t : ℝ) * (1 + ((1 : I) : ℝ)) = 2 * (t : ℝ) := by norm_num; ring
    rw [ht]
    change (if 2 * (t : ℝ) ≤ 1 then q.extend (2 * (t : ℝ)) else r.extend (2 * (t : ℝ)-1)) =
      (if (t : ℝ) ≤ 1/2 then q.extend (2 * (t : ℝ)) else r.extend (2 * (t : ℝ)-1))
    have hhalf : 2 * (t : ℝ) ≤ 1 ↔ (t : ℝ) ≤ 1/2 := by constructor <;> intro h <;> linarith
    simp only [hhalf]
  rw [← h]
  simp only [Functor.map_comp]
  infer_instance

end GlobalDiskComparison

section Normalization

open PathLayers.Specs (layer endpoint fiber Cell disk diskProduct characteristic cellProbe layerEval fiberEval)
open PathSerre.Specs (Cochains LayerComparison SecondPage SecondPageNormalized)
open FilteredPages.Specs (FilteredPairing PagePairing object)
open scoped TensorProduct

private theorem representsOnPage_transport {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} {r p k p' k' : ℤ}
    (hp : p = p') (hk : k = k') {a : (pathCochains B).X k} {x : object D r p k}
    (h : RepresentsOnPage D r p k a x) :
    RepresentsOnPage D r p' k' ((eqToHom (congrArg (pathCochains B).X hk)) a)
      (reindex (object D r) hp hk x) := by
  subst p'
  subst k'
  simpa [reindex] using h

/-- Matching the normalized evaluations identifies a cochain class on the
second page whenever the given probes distinguish classes on the layer. -/
theorem representsOnPage_two_of_probes {B : BasedCW.{u}} {F : Filtration (pathCochains B)}
    {D : F03Specs.PageData F} (C : PageCohomology.Data F D)
    (L : LayerComparison (endpoint B) F)
    (p q : ℕ) (g : HR F₂ (disk p) p)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (sep : ∀ h h' : HCR F₂ (layer (endpoint B) p) ((p+q : ℕ) : ℤ),
      (∀ (i : Cell B p) (w : H F₂ (fiber B) q),
        layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) h (cellProbe B p q g (l i) w) =
        layerEval (layer (endpoint B) p) ((p+q : ℕ) : ℤ) h' (cellProbe B p q g (l i) w)) → h = h')
    (a : (pathCochains B).X ((p+q : ℕ) : ℤ))
    (ha : a ∈ carrier (FilteredPage.almost F 2 p ((p+q : ℕ) : ℤ)))
    (x : object D 1 p ((p+q : ℕ) : ℤ))
    (hx : RepresentsOnPage D 1 p ((p+q : ℕ) : ℤ) a x)
    (z : (PageCohomology.shortComplex F D 1 (by omega)
      ((p : ℤ)-1) (((p+q : ℕ) : ℤ)-1)).cycles)
    (hm : ∀ (i : Cell B p) (w : H F₂ (fiber B) q),
      let k := ((p+q : ℕ) : ℤ)
      let J := C.firstIso p k ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)
      let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) (k-1)
      layerEval (layer (endpoint B) p) k (J.hom x) (cellProbe B p q g (l i) w) =
        layerEval (layer (endpoint B) p) k (J.hom
          (reindex (object D 1) (by omega) (by omega) (S.iCycles z))) (cellProbe B p q g (l i) w)) :
    let k := ((p+q : ℕ) : ℤ)
    let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) (k-1)
    RepresentsOnPage D 2 p k a
      (reindex (object D 2) (by omega) (by omega)
        ((C.nextIso 1 (by omega) ((p : ℤ)-1) (k-1)).inv (S.homologyπ z))) := by
  let k := ((p+q : ℕ) : ℤ)
  let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) (k-1)
  let J := C.firstIso p k ≪≫ (homologyFunctor _ _ k).mapIso (L.iso p)
  let ep : (p : ℤ)-1+1 = (p : ℤ) := by omega
  let ek : k-1+1 = k := by omega
  have he : J.hom x = J.hom (reindex (object D 1) ep ek (S.iCycles z)) :=
    sep _ _ hm
  have hxe : x = reindex (object D 1) ep ek (S.iCycles z) :=
    (ModuleCat.mono_iff_injective J.hom).mp inferInstance he
  let a' : (pathCochains B).X (k-1+1) := (eqToHom (congrArg (pathCochains B).X ek.symm)) a
  have hmem {p₁ p₂ k₁ k₂ : ℤ} (h₁ : p₁ = p₂) (h₂ : k₁ = k₂)
      (a : (pathCochains B).X k₂) (ha : a ∈ carrier (FilteredPage.almost F 2 p₂ k₂)) :
      (eqToHom (congrArg (pathCochains B).X h₂.symm)) a ∈ carrier (FilteredPage.almost F 2 p₁ k₁) := by
    subst p₂
    subst k₂
    exact ha
  have ha' : a' ∈ carrier (FilteredPage.almost F 2 ((p : ℤ)-1+1) (k-1+1)) :=
    hmem ep ek a ha
  have hx' : RepresentsOnPage D 1 ((p : ℤ)-1+1) (k-1+1) a' (S.iCycles z) := by
    have h := representsOnPage_transport ep.symm ek.symm hx
    rw [hxe] at h
    have ht {p₁ p₂ k₁ k₂ : ℤ} (hp : p₁ = p₂) (hk : k₁ = k₂) (x : object D 1 p₁ k₁) :
        reindex (object D 1) hp.symm hk.symm (reindex (object D 1) hp hk x) = x := by
      subst p₂; subst k₂; simp [reindex]
    rw [ht] at h
    exact h
  have h := representsOnPage_two_of_first C ((p : ℤ)-1) (k-1) a' z ha' hx'
  have h' := representsOnPage_transport ep ek h
  have ht {k₁ k₂ : ℤ} (h : k₁ = k₂) (a : (pathCochains B).X k₂) :
      eqToHom (congrArg (pathCochains B).X h)
        ((eqToHom (congrArg (pathCochains B).X h.symm)) a) = a := by subst k₂; rfl
  change RepresentsOnPage D 2 p k
    ((eqToHom (congrArg (pathCochains B).X ek)) ((eqToHom (congrArg (pathCochains B).X ek.symm)) a)) _ at h'
  rw [ht ek a] at h'
  exact h'

end Normalization

section TargetEdge

open PathLayers.Specs (layer endpoint fiber Cell disk diskProduct characteristic cellProbe layerEval fiberEval)
open PathSerre.Specs (Cochains LayerComparison SecondPage IsSkeletal cochainRestriction)
open FilteredPages.Specs (FilteredPairing PagePairing object)
open scoped TensorProduct

/-- The endpoint pullback gives the normalized base-edge representative once
the degree-zero fiber probe identity and detection on the layer are available. -/
theorem represents_normalized_base_edge {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {G : Filtration (Cochains B.space)}
    {D : F03Specs.PageData F} {P : FilteredPairing F F F} {M : PagePairing P D D D}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    (L₀ : LayerComparison (𝟙 B.space) G) (E : SecondPage D P M)
    (hF : IsSkeletal (endpoint B) F) (hG : IsSkeletal (𝟙 B.space) G)
    (p : ℕ) (g : HR F₂ (disk p) p)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (detect : ∀ h h' : HCR F₂ (layer (endpoint B) p) p,
      (∀ (i : Cell B p) (w : H F₂ (fiber B) 0),
        layerEval (layer (endpoint B) p) p h (cellProbe B p 0 g (l i) w) =
        layerEval (layer (endpoint B) p) p h' (cellProbe B p 0 g (l i) w)) → h = h')
    (probe : ∀ (i : Cell B p) (w : H F₂ (fiber B) 0),
      (relativeHomologyFunctor F₂ p).map (endpointLayer B p) (cellProbe B p 0 g (l i) w) =
        (fiberEval B 0 (cohomologyUnit (fiber B)) w) •
          (relativeHomologyFunctor F₂ p).map (characteristic B p i) g)
    (normalize : ∀ a : (G.step p).cycles (p : ℤ),
      let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)
      let baseClass := homologyMap (G.inclusion p) p ((G.step p).homologyπ p a)
      let baseLayer := homologyMap (G.projection p ≫ (L₀.iso p).hom) p ((G.step p).homologyπ p a)
      ∃ z : S.cycles,
        (C.nextIso 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)).inv (S.homologyπ z) =
          reindex (object D 2) (by omega) (by omega)
            (E.iso p 0 (baseClass ⊗ₜ[F₂] cohomologyUnit (fiber B))) ∧
        ∀ (i : Cell B p) (w : H F₂ (fiber B) 0),
          let J := (C.firstIso p p) ≪≫ (homologyFunctor _ _ (p : ℤ)).mapIso (L.iso p)
          layerEval (layer (endpoint B) p) p
            (J.hom (reindex (object D 1) (by omega) (by omega) (S.iCycles z)))
            (cellProbe B p 0 g (l i) w) =
          layerEval (layer (𝟙 B.space) p) p baseLayer
            ((relativeHomologyFunctor F₂ p).map (characteristic B p i) g) *
              fiberEval B 0 (cohomologyUnit (fiber B)) w)
    (b : (Cochains B.space).cycles (p : ℤ))
    (hb : (cochainRestriction (𝟙 B.space) p).f p ((Cochains B.space).iCycles p b) = 0) :
    RepresentsOnPage D 2 p p
      (((cochains F₂).map (endpoint B).op).f p ((Cochains B.space).iCycles p b))
      (E.iso p 0 (((Cochains B.space).homologyπ p b) ⊗ₜ[F₂] cohomologyUnit (fiber B))) := by
  let e := (cochains F₂).map (endpoint B).op
  let a := e.f p ((Cochains B.space).iCycles p b)
  have ha : a ∈ carrier (F.piece p p) := endpoint_pullback_mem hF p p _ hb
  have haz : (pathCochains B).d p ((p : ℤ)+1) a = 0 := by
    have h := ConcreteCategory.congr_hom (e.comm (p : ℤ) (p+1)).symm ((Cochains B.space).iCycles p b)
    change _ = (pathCochains B).d p ((p : ℤ)+1) a at h
    rw [← h]
    change e.f ((p : ℤ)+1) ((Cochains B.space).d p ((p : ℤ)+1)
      ((Cochains B.space).iCycles p b)) = 0
    have hd := ConcreteCategory.congr_hom ((Cochains B.space).iCycles_d (p : ℤ) ((p : ℤ)+1)) b
    change (Cochains B.space).d p ((p : ℤ)+1) ((Cochains B.space).iCycles p b) = 0 at hd
    rw [hd, map_zero]
  have ham (r : ℤ) : a ∈ carrier (FilteredPage.almost F r p p) :=
    (mem_almost_iff F r p p a).mpr ⟨ha, by rw [haz]; exact Submodule.zero_mem _⟩
  obtain ⟨x, hx⟩ := represents_of_mem_almost D 1 p p a (ham 1)
  obtain ⟨b', hbb⟩ := exists_step_cycle B hG p p b hb
  have hab : a = ((G.inclusion p ≫ e).f p) ((G.step p).iCycles p b') := by
    change a = e.f p ((G.inclusion p).f p ((G.step p).iCycles p b'))
    rw [← iCycles_apply_cycle, hbb]
  have hL := firstLayer_endpoint_pullback C L L₀ p p b' x (hab ▸ hx)
  obtain ⟨z, hz, htest⟩ := normalize b'
  have hnorm (i : Cell B p) (w : H F₂ (fiber B) 0) :
      let J := C.firstIso p p ≪≫ (homologyFunctor _ _ (p : ℤ)).mapIso (L.iso p)
      let S := PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)
      layerEval (layer (endpoint B) p) p (J.hom x) (cellProbe B p 0 g (l i) w) =
        layerEval (layer (endpoint B) p) p
          (J.hom (reindex (object D 1) (by omega) (by omega) (S.iCycles z)))
          (cellProbe B p 0 g (l i) w) := by
    dsimp only
    rw [hL, htest]
    let y := homologyMap (G.projection p ≫ (L₀.iso p).hom) p ((G.step p).homologyπ p b')
    have hn := P202.UniversalCoefficientsCohomology.evaluation_natural F₂ F₂ F₂
      ((relativeChainFunctor F₂).map (endpointLayer B p)) LinearMap.id (p : ℤ) y
      (cellProbe B p 0 g (l i) w)
    rw [P202.UniversalCoefficientsCohomology.dualMap_id] at hn
    change layerEval (layer (endpoint B) p) p
      ((relativeCohomologyFunctor F₂ p).map (endpointLayer B p).op y)
      (cellProbe B p 0 g (l i) w) =
      layerEval (layer (𝟙 B.space) p) p y
        ((relativeHomologyFunctor F₂ p).map (endpointLayer B p) (cellProbe B p 0 g (l i) w)) at hn
    rw [hn, probe, map_smul, smul_eq_mul, mul_comm]
  have h := representsOnPage_two_of_probes C L p 0 g l detect a (ham 2) x hx z hnorm
  dsimp only at h
  change RepresentsOnPage D 2 p p a
    (reindex (object D 2) (by omega : (p : ℤ)-1+1 = p) (by omega : (p : ℤ)-1+1 = p)
      ((C.nextIso 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)).inv
        ((PageCohomology.shortComplex F D 1 (by omega) ((p : ℤ)-1) ((p : ℤ)-1)).homologyπ z))) at h
  rw [hz] at h
  have hc := homologyMap_apply_cycle (G.inclusion p) p b'
  rw [hbb] at hc
  rw [hc] at h
  have hcancel {i j k l : ℤ} (e₁ : i = j) (e₂ : k = l) (x : object D 2 i k) :
      reindex (object D 2) e₁.symm e₂.symm (reindex (object D 2) e₁ e₂ x) = x := by
    subst j; subst l; simp [reindex]
  let v := E.iso p 0 (((Cochains B.space).homologyπ p b) ⊗ₜ[F₂] cohomologyUnit (fiber B))
  have h₀ : (p : ℤ) = (p : ℤ)-1+1 := by omega
  change RepresentsOnPage D 2 p p a
    (reindex (object D 2) h₀.symm h₀.symm (reindex (object D 2) h₀ h₀ v)) at h
  have hv := congrArg (RepresentsOnPage D 2 p p a) (hcancel h₀ h₀ v)
  exact hv.mp h


/-- Apply the page normalization after the degree-zero geometric pairing
has been identified on the actual probes. -/
theorem baseEdge_of_probe_comparison {B : BasedCW.{u}}
    {F : Filtration (pathCochains B)} {D : F03Specs.PageData F}
    (C : PageCohomology.Data F D) (L : LayerComparison (endpoint B) F)
    {P : FilteredPairing F F F} {M : PagePairing P D D D} (E : SecondPage D P M)
    (hF : IsSkeletal (endpoint B) F) (hnorm : PathSerre.Specs.SecondPageNormalized D C L P M E)
    (p : ℕ)
    (detect : ∀ (g : HR F₂ (disk p) p), g ≠ 0 →
      ∀ (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p)),
      (∀ i, PathLayers.Specs.IsDiskLift B p i (l i)) →
      ∀ h h' : HCR F₂ (layer (endpoint B) p) p,
        (∀ i (w : H F₂ (fiber B) 0),
          layerEval (layer (endpoint B) p) p h (cellProbe B p 0 g (l i) w) =
          layerEval (layer (endpoint B) p) p h' (cellProbe B p 0 g (l i) w)) → h = h')
    (probe : ∀ (g : HR F₂ (disk p) p), g ≠ 0 →
      ∀ (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p)),
      (∀ i, PathLayers.Specs.IsDiskLift B p i (l i)) → ∀ (i : Cell B p) (w : H F₂ (fiber B) 0),
        (relativeHomologyFunctor F₂ p).map (endpointLayer B p) (cellProbe B p 0 g (l i) w) =
          (fiberEval B 0 (cohomologyUnit (fiber B)) w) •
            (relativeHomologyFunctor F₂ p).map (characteristic B p i) g)
    (b : (Cochains B.space).cycles (p : ℤ))
    (hb : (cochainRestriction (𝟙 B.space) p).f p ((Cochains B.space).iCycles p b) = 0) :
    RepresentsOnPage D 2 p p
      (((cochains F₂).map (endpoint B).op).f p ((Cochains B.space).iCycles p b))
      (E.iso p 0 (((Cochains B.space).homologyπ p b) ⊗ₜ[F₂] cohomologyUnit (fiber B))) := by
  obtain ⟨G, L₀, g, l, hG, hg, hl, hN⟩ := hnorm
  exact represents_normalized_base_edge C L L₀ E hF hG p (g p) (l p)
    (detect (g p) (hg p) (l p) (hl p)) (probe (g p) (hg p) (l p) (hl p))
    (fun a => hN p 0 a (cohomologyUnit (fiber B))) b hb

end TargetEdge


section ProbesDetect

open scoped TensorProduct
open PathLayers.Specs (disk diskProduct emptyPair fiber endpoint layer characteristic Cell IsDiskLift
  cellProbe layerEval fiberEval)
open Top03Specs.HomologyCrossProduct (unionPair)
open P202Specs.RelativeSingularChains (PairMap)
open P202.Homology.CellSums (sumPair sumPairInclusion sumRelativeHomologyIso
  sumRelativeHomologyIso_single)

private theorem probe_projects (B : BasedCW.{u}) [PathConnectedSpace (fiber B)]
    (p : ℕ) (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (hl : ∀ i, IsDiskLift B p i (l i)) (i : Cell B p) (w : H F₂ (fiber B) 0) :
    (relativeHomologyFunctor F₂ p).map (endpointLayer B p) (cellProbe B p 0 g (l i) w) =
      (fiberEval B 0 (cohomologyUnit (fiber B)) w) •
        (relativeHomologyFunctor F₂ p).map (characteristic B p i) g := by
  let R := relativeHomologyFunctor F₂ p
  change R.map (endpointLayer B p) (R.map (l i) (diskFiberCross B p g w)) = _
  have h : l i ≫ endpointLayer B p = diskProductProjection B p ≫ characteristic B p i :=
    PairMap.ext _ _ (TopCat.ext (endpointLayer_disk (l i) (hl i)))
  rw [← ModuleCat.comp_apply, ← R.map_comp, h, R.map_comp, ModuleCat.comp_apply,
    diskFiberCross_projection B p g hg, map_smul]

set_option maxHeartbeats 600000 in
private theorem probes_detect (B : BasedCW.{u}) [PathConnectedSpace (fiber B)]
    (p : ℕ) (g : HR F₂ (disk p) p) (hg : g ≠ 0)
    (l : Cell B p → (diskProduct B p ⟶ layer (endpoint B) p))
    (hl : ∀ i, IsDiskLift B p i (l i))
    (a b : HCR F₂ (layer (endpoint B) p) p)
    (h : ∀ i (w : H F₂ (fiber B) 0),
      layerEval (layer (endpoint B) p) p a (cellProbe B p 0 g (l i) w) =
      layerEval (layer (endpoint B) p) p b (cellProbe B p 0 g (l i) w)) : a = b := by
  let R := relativeHomologyFunctor F₂ p
  let T := unionPair (refDisk p) (emptyPair (fiber B))
  let Q := layer (endpoint B) p
  let d := productPairIso (diskChartPairIso.{u} p) (Iso.refl (emptyPair (fiber B)))
  let f := characteristicProductSumMap B p l
  haveI : IsIso (R.map f) := characteristicProductSumMap_isIso B p l hl
  let S := (sumRelativeHomologyIso F₂ F₂ (Cell B p) T p) ≪≫ asIso (R.map f)
  apply ((P202.UniversalCoefficients.field_duality F₂).2 Q p).1
  apply LinearMap.ext
  intro z
  obtain ⟨v, rfl⟩ := S.toLinearEquiv.surjective z
  obtain ⟨w₀, _, _, hspan⟩ := diskProduct_spanned B p g hg
  refine Finsupp.induction v ?_ ?_
  · simp
  · intro i x v _ _ hv
    change layerEval Q p a (S.hom (Finsupp.single i x + v)) =
      layerEval Q p b (S.hom (Finsupp.single i x + v))
    change layerEval Q p a (S.hom v) = layerEval Q p b (S.hom v) at hv
    rw [map_add, map_add, map_add, hv]
    congr 1
    change layerEval Q p a (R.map f ((sumRelativeHomologyIso F₂ F₂ (Cell B p) T p).hom
      (Finsupp.single i x))) = layerEval Q p b
      (R.map f ((sumRelativeHomologyIso F₂ F₂ (Cell B p) T p).hom (Finsupp.single i x)))
    rw [sumRelativeHomologyIso_single]
    have he : sumPairInclusion (Cell B p) T i ≫ f = d.hom ≫ l i :=
      PairMap.ext _ _ (TopCat.ext fun _ => rfl)
    rw [← ModuleCat.comp_apply, ← R.map_comp, he, R.map_comp, ModuleCat.comp_apply]
    obtain ⟨c, hc⟩ := hspan (R.map d.hom x)
    rw [← hc]
    simp only [map_smul]
    exact congrArg (fun y : F₂ => c • y) (h i w₀)

end ProbesDetect

theorem baseEdge : Specs.Expected.baseEdge.{u} := by
  intro n hn B hB _ F D C L P M E hF _ hN p _ b hb
  letI := fiber_pathConnected B n hn hB
  exact baseEdge_of_probe_comparison C L E hF hN p
    (fun g hg l hl => probes_detect B p g hg l hl)
    (fun g hg l hl i w => probe_projects B p g hg l hl i w) b hb

end JointGeometry.Transgression.BaseEdge
