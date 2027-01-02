import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SmoothBoundaryOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.DualCells
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Result1_4
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.RelativeFundamentalClass
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.LefschetzAbsoluteCohomology

noncomputable section
namespace IndexGeometry.TOP08.SmoothBoundaryOrientation
open DualCells FlagComparison Structures
open P202Specs.SingularChains
open scoped Classical
variable {X : Type} [TopologicalSpace X] {n : ℕ}

theorem zero_boundary (M : Geometry.Space) (h : M.dim = 0) : M.model.boundary M = ∅ := by
  rw [Assembly.boundary_eq]
  by_contra hn
  have := Triangulations.BoundaryPresentation.positive M.presentation hn
  omega

theorem connecting {A : Set X} (c : PDSpec.cycles (X := TopCat.of X) A (n+1))
    (hc : relCycle A c.val) :
    ∃ b : PDSpec.cycles (X := TopCat.of A) ∅ n,
      includeChain A n b.val = integralD X n c.val ∧
      PDSpec.inducedBoundary (X := TopCat.of X) A (PDSpec.cls c) (PDSpec.cls b) := by
  obtain ⟨w,hw⟩ := include_lift (show supported A (integralD X n c.val) from hc)
  have hw' : w ∈ PDSpec.cycles (X := TopCat.of A) ∅ n := by
    cases n with
    | zero => exact Submodule.mem_top
    | succ n =>
      have hz : integralD A n w = 0 := by
        have inj : Function.Injective (includeChain A n) :=
          P202.RelativeSingularChains.inclusion_injective ℤ ℤ (subPair A) n
        apply inj
        rw [include_boundary,hw,integralD_squared,map_zero]
      change LocalSpec.Singular.π (TopCat.of A) ∅ n (integralD A n w) = 0
      rw [hz,map_zero]
  exact ⟨⟨w,hw'⟩,hw,c,⟨w,hw'⟩,rfl,rfl,hw.symm⟩

open P202Specs.Topology
abbrev pushL {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] (a : C(Y,Z)) (m : ℕ) :
    ZChain Y m →ₗ[ℤ] ZChain Z m := ((chainMap ℤ ℤ (TopCat.ofHom a)).f m).hom
abbrev inc (U : Set X) : C(U,X) := ⟨Subtype.val, continuous_subtype_val⟩
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open CategoryTheory HomologicalComplex P202Specs.RelativeSingularChains
open P202Specs.CellularChains P202.LefschetzAbsoluteCohomology
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

section Representatives
variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z]
abbrev raw (Y : Type) [TopologicalSpace Y] (n : ℕ) :
    ZChain Y n →ₗ[ℤ] (ordinaryComplex ℤ ℤ (TopCat.of Y)).X (n : ℤ) :=
  (ordinaryNonnegativeIso ℤ ℤ (TopCat.of Y) n).inv.hom

lemma raw_boundary (x : ZChain Y (n+1)) :
    (ordinaryComplex ℤ ℤ (TopCat.of Y)).d ((n+1 : ℕ) : ℤ) n (raw Y _ x) =
      raw Y n (integralD Y n x) := by
  have e := P202.SingularChains.ordinary_boundary ℤ ℤ (TopCat.of Y) n
  rw [← Category.assoc,← Iso.eq_comp_inv] at e
  exact congrArg (fun f => f.hom x) e

lemma raw_map (f : C(Y,Z)) (x : ZChain Y n) :
    ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f)).f (n : ℤ) (raw Y n x) =
      raw Z n (pushL f n x) := by
  have e : ((ordinaryFunctor ℤ ℤ).map (TopCat.ofHom f)).f (n : ℤ) ≫
      (ordinaryNonnegativeIso ℤ ℤ (TopCat.of Z) n).hom =
      (ordinaryNonnegativeIso ℤ ℤ (TopCat.of Y) n).hom ≫
      (chainMap ℤ ℤ (TopCat.ofHom f)).f n := by
    change (extendMap (chainMap ℤ ℤ (TopCat.ofHom f)) (degreeEmbedding 0)).f _ ≫ _ = _
    rw [extendMap_f _ _ (show (degreeEmbedding 0).f n = (n : ℤ) by
      change (0 : ℤ) + n = n; omega)]
    simp [ordinaryNonnegativeIso]
  rw [← Iso.eq_comp_inv,Category.assoc,← Iso.inv_comp_eq] at e
  exact congrArg (fun g => g.hom x) e

abbrev K (T : Set Y) := ordinary ℤ ℤ (subPair T)
abbrev π (T : Set Y) := projection (ordinaryFunctor ℤ ℤ) (subPair T)
def quotient (T : Set Y) (n : ℕ) : ZChain Y n →ₗ[ℤ] (K T).X (n : ℤ) :=
  ((π T).f (n : ℤ)).hom.comp (raw Y n)

lemma quotient_zero (T : Set Y) (x : ZChain Y n) :
    quotient T n x = 0 ↔ supported T x := by
  have E := P202.RelativeSingularChains.ordinary_degree ℤ ℤ (subPair T) n
  rw [← Iso.inv_comp_eq,← Category.assoc] at E
  have h : (ordinaryDegreeIso ℤ ℤ (subPair T) n).hom (quotient T n x) =
      (FlagCap.projK T).f n x := congrArg (fun f => f.hom x) E
  rw [← FlagCap.proj_zero,← h]
  exact ((ordinaryDegreeIso ℤ ℤ (subPair T) n).toLinearEquiv.map_eq_zero_iff).symm

lemma quotient_cycle (T : Set Y) (x : ZChain Y n) (hc : relCycle T x) :
    (K T).d (n : ℤ) ((n : ℤ)-1) (quotient T n x) = 0 := by
  cases n with
  | zero =>
    let := ModuleCat.isZero_iff_subsingleton.mp
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ (subPair T) ((0:ℕ) - (1:ℤ)) (by decide)).1
    exact Subsingleton.elim _ _
  | succ n =>
    rw [show ((n.succ : ℕ) : ℤ)-1 = (n : ℤ) by omega]
    have e := congrArg (fun f => f.hom (raw Y (n+1) x)) ((π T).comm ((n+1 : ℕ) : ℤ) n)
    change _ = (π T).f (n : ℤ)
      ((ordinaryComplex ℤ ℤ (TopCat.of Y)).d ((n+1 : ℕ) : ℤ) n (raw Y _ x)) at e
    rw [raw_boundary] at e
    exact e.trans ((quotient_zero T _).mpr hc)

def cyc (T : Set Y) (x : ZChain Y n) (hc : relCycle T x) :=
  (K T).cyclesMk (quotient T n x) ((n : ℤ)-1) (by simp) (quotient_cycle T x hc)

lemma cyc_eq (T : Set Y) (x : ZChain Y n) (hc : relCycle T x) :
    (K T).iCycles (n : ℤ) (cyc T x hc) = quotient T n x :=
  (K T).i_cyclesMk _ _ _ _

def cls (T : Set Y) (x : ZChain Y n) (hc : relCycle T x) :=
  (K T).homologyπ (n : ℤ) (cyc T x hc)

end Representatives
section Classes
variable {Y : Type} [TopologicalSpace Y] (T : Set Y)

lemma quotient_surj (v : (K T).X (n : ℤ)) : ∃ x, quotient T n x = v := by
  obtain ⟨y,rfl⟩ := P202.CapProducts.projection_surjective ℤ (subPair T) (n : ℤ) v
  let i := ordinaryNonnegativeIso ℤ ℤ (TopCat.of Y) n
  exact ⟨i.hom y,congrArg ((π T).f (n : ℤ)) (i.toLinearEquiv.symm_apply_apply y)⟩

lemma quotient_boundary (x : ZChain Y (n+1)) :
    (K T).d ((n+1 : ℕ) : ℤ) n (quotient T _ x) = quotient T n (integralD Y n x) := by
  have e := congrArg (fun f => f.hom (raw Y (n+1) x)) ((π T).comm ((n+1 : ℕ) : ℤ) n)
  change _ = (π T).f (n : ℤ)
    ((ordinaryComplex ℤ ℤ (TopCat.of Y)).d ((n+1 : ℕ) : ℤ) n (raw Y _ x)) at e
  rw [raw_boundary] at e
  exact e

lemma cls_surj (v : relativeHomology ℤ ℤ (subPair T) (n : ℤ)) :
    ∃ x : ZChain Y n, ∃ hx : relCycle T x, cls T x hx = v := by
  obtain ⟨z,rfl⟩ := (ModuleCat.epi_iff_surjective ((K T).homologyπ (n : ℤ))).mp inferInstance v
  obtain ⟨x,hx⟩ := quotient_surj T ((K T).iCycles (n : ℤ) z)
  have hc : relCycle T x := by
    cases n with
    | zero => trivial
    | succ n =>
      change supported T (integralD Y n x)
      rw [← quotient_zero,← quotient_boundary,hx]
      exact congrArg (fun f => f.hom z) ((K T).iCycles_d ((n+1 : ℕ) : ℤ) n)
  refine ⟨x,hc,congrArg ((K T).homologyπ (n : ℤ)) ?_⟩
  apply (ModuleCat.mono_iff_injective ((K T).iCycles (n : ℤ))).mp inferInstance
  exact (cyc_eq _ _ _).trans hx

lemma cls_multiple (x y : ZChain Y n) (hx : relCycle T x) (hy : relCycle T y) (m : ℤ) :
    relZero T (x - m • y) ↔ cls T x hx = m • cls T y hy := by
  let z := cyc T x hx - m • cyc T y hy
  have e : (K T).iCycles (n : ℤ) z = quotient T n (x - m • y) := by
    change ((K T).iCycles (n : ℤ)).hom (_ - m • _) = _
    rw [map_sub,map_zsmul,map_sub,map_zsmul]
    exact congrArg₂ (· - ·) (cyc_eq _ _ _) (congrArg (m • ·) (cyc_eq _ _ _))
  have h : (K T).homologyπ (n : ℤ) z = cls T x hx - m • cls T y hy := by
    change ((K T).homologyπ (n : ℤ)).hom (_ - m • _) = _
    rw [map_sub,map_zsmul]
    rfl
  rw [← sub_eq_zero,← h,P202.CapProducts.chain_class_zero_iff,e]
  constructor
  · rintro ⟨w,hw⟩
    change supported T (_ - integralD Y n w) at hw
    rw [← quotient_zero,map_sub,sub_eq_zero] at hw
    exact ⟨quotient T (n+1) w,(quotient_boundary T w).trans hw.symm⟩
  · rintro ⟨v,hv⟩
    obtain ⟨w,rfl⟩ := quotient_surj T (n := n+1) v
    refine ⟨w,?_⟩
    change supported T (_ - integralD Y n w)
    rw [← quotient_zero,map_sub,sub_eq_zero,← quotient_boundary]
    exact hv.symm

end Classes
lemma connecting_class {Y : Type} [TopologicalSpace Y] (T : Set Y) (x : ZChain Y (n+1))
    (hx : relCycle T x) (y : ZChain T n) (hy : includeChain T n y = integralD Y n x) :
    ∃ z : (ordinaryComplex ℤ ℤ (TopCat.of T)).cycles (n : ℤ),
      (ordinaryComplex ℤ ℤ (TopCat.of T)).iCycles (n : ℤ) z = raw T n y ∧
      pairConnecting ℤ ℤ (subPair T) n (cls _ x hx) =
        (ordinaryComplex ℤ ℤ (TopCat.of T)).homologyπ (n : ℤ) z := by
  let P := subPair T
  let S := sequence (ordinaryFunctor ℤ ℤ) P
  have h := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ P
  have he : S.f.f (n : ℤ) (raw T n y) = S.X₂.d ((n+1 : ℕ) : ℤ) n (raw Y _ x) :=
    (raw_map (inc T) y).trans ((congrArg (raw Y n) hy).trans (raw_boundary x).symm)
  have hs := HomologicalComplex.shortExact_of_degreewise_shortExact S h
  have hz := hs.d_eq_zero_of_f_eq_d_apply ((n+1 : ℕ) : ℤ) (n : ℤ)
    (raw Y _ x) (raw T n y) he ((n : ℤ)-1)
  let z := S.X₁.cyclesMk (raw T n y) ((n : ℤ)-1) (by simp) hz
  have ez : S.X₁.iCycles (n : ℤ) z = raw T n y := S.X₁.i_cyclesMk _ _ _ _
  refine ⟨z,ez,?_⟩
  rw [pairConnecting_eq ℤ ℤ _ n h]
  exact connecting_rep ℤ S h _ _ (by simp) (cyc T x hx) (raw Y _ x)
    (cyc_eq T x hx).symm z (by rw [ez]; exact he)

open P202Specs.LocalOrientation P202Specs.RelativeFundamentalClass
open P202.RelativeFundamentalClass.CollarLocalization
open P202.RelativeFundamentalClass.BoundaryGenerator

lemma generator_zsmul {V : Type} [AddCommGroup V] [h : Module ℤ V] (v : V) :
    IsGenerator ℤ v ↔ Function.Bijective (fun m : ℤ => m • v) := by
  unfold IsGenerator
  exact iff_of_eq (congrArg Function.Bijective (funext fun m => int_smul_eq_zsmul h m v))

lemma generator_iff (T : Set X) (z : ZChain X n) (hz : relCycle T z) :
    IsGenerator ℤ (cls T z hz) ↔
    ∀ y : ZChain X n, relCycle T y → ∃! m : ℤ, relZero T (y - m • z) := by
  rw [generator_zsmul]
  constructor
  · intro h y hy
    obtain ⟨m,hm⟩ := h.2 (cls T y hy)
    exact ⟨m,(cls_multiple T y z hy hz m).mpr hm.symm, fun k hk =>
      h.1 (((cls_multiple T y z hy hz k).mp hk).symm.trans hm.symm)⟩
  · intro h
    constructor
    · intro a b he
      obtain ⟨y,hy,ey⟩ := cls_surj T (n := n) (a • cls T z hz)
      exact (h y hy).unique ((cls_multiple T y z hy hz a).mpr ey)
        ((cls_multiple T y z hy hz b).mpr (ey.trans he))
    · intro v
      obtain ⟨y,hy,rfl⟩ := cls_surj T (n := n) v
      obtain ⟨m,hm,_⟩ := h y hy
      exact ⟨m,((cls_multiple T y z hy hz m).mp hm).symm⟩

lemma cycle_mono {A B : Set X} (h : A ⊆ B) {z : ZChain X n} (hz : relCycle A z) :
    relCycle B z := by
  cases n with
  | zero => trivial
  | succ n => exact sup_mono h (show supported A (integralD X n z) from hz)

lemma localized {A : Set X} {z : ZChain X n} (hz : fundamental A z) (x : Interior A) :
    IsGenerator ℤ (((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (interiorPointMap A x))
      (cls A z hz.1)) := by
  have hx : A ⊆ {x.val}ᶜ := fun y hy he => x.property (he ▸ hy)
  have hc := cycle_mono hx hz.1
  suffices ((relativeHomologyFunctor ℤ ℤ (n : ℤ)).map (interiorPointMap A x))
      (cls A z hz.1) = cls _ z hc by
    rw [this]
    exact (generator_iff _ z hc).mpr (hz.2 x.val x.property)
  let f := interiorPointMap A x
  change homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ)
    ((K A).homologyπ _ _) = (K {x.val}ᶜ).homologyπ _ _
  erw [homologyMap_rep]
  apply congrArg ((K {x.val}ᶜ).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K {x.val}ᶜ).iCycles (n : ℤ))).mp inferInstance
  erw [cyclesMap_rep,cyc_eq,cyc_eq]
  have h := projection_map (ordinaryFunctor ℤ ℤ) f
  have hid : (ordinaryFunctor ℤ ℤ).map f.map = 𝟙 _ := (ordinaryFunctor ℤ ℤ).map_id _
  rw [hid,Category.id_comp] at h
  exact congrArg (fun m => (m.f (n : ℤ)).hom (raw X n z)) h

theorem boundary_fundamental [T2Space X] {A : Set X} (c : Collar A)
    (D : Manifold n A) {z : ZChain X (n+1)} (hz : fundamental A z)
    (b : ZChain A n) (hb : relCycle ∅ b) (he : includeChain A n b = integralD X n z) :
    fundamental ∅ b := by
  refine ⟨hb,?_⟩
  intro y _
  have hy := cycle_mono (Set.empty_subset ({y}ᶜ : Set A)) hb
  apply (generator_iff _ _ hy).mp
  obtain ⟨f,hf,rfl⟩ := manifold_centered_lifted_openEmbedding n D y
  have h := P202.RelativeSingularChains.ordinary_short_exact ℤ ℤ (subPair A)
  have g := connectingLocalValues_isGenerator ℤ c f hf h n (cls _ z hz.1)
    (localized hz ⟨midpoint c f, midpoint_not_boundary c f⟩)
  obtain ⟨u,hu,eu⟩ := connecting_class A z hz.1 b he
  rw [pairConnecting_eq ℤ ℤ _ n h] at eu
  unfold connectingLocalValues at g
  erw [absoluteLocalValues_eq_projection,boundaryHomSucc_eq_connecting,eu,homologyMap_rep] at g
  revert g
  apply Eq.mp
  apply congrArg (IsGenerator ℤ (V := (K {f 0}ᶜ).homology (n : ℤ)))
  symm
  apply congrArg ((K {f 0}ᶜ).homologyπ (n : ℤ))
  apply (ModuleCat.mono_iff_injective ((K {f 0}ᶜ).iCycles (n : ℤ))).mp inferInstance
  erw [cyc_eq,cyclesMap_rep,hu]
  rfl

open SmoothManifolds.ModelData

lemma pull_pl {Y E F : Type} [TopologicalSpace Y] [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [AddCommGroup F] [Module ℝ F]
    {D : Set Y} {a : Y → E} {b : Y → F} (e : X ≃ₜ Y) (h : PLOn D a b) :
    PLOn (e ⁻¹' D) (a ∘ e) (b ∘ e) := by
  unfold PLOn
  dsimp only
  rw [Set.image_comp,Set.image_preimage_eq _ e.surjective]
  obtain ⟨T,hi,he,hl,hc,ha⟩ := h
  refine ⟨T,hi,he,hl,hc,?_⟩
  intro s hs
  obtain ⟨L,hL⟩ := ha s hs
  exact ⟨L,fun x hx => hL (e x) hx⟩

theorem transport_pl [T2Space X] [SecondCountableTopology X] {V : Type}
    {J : Structures.Complex V} (h : Triangulation J X)
    (hf : J.faces.Finite) (hs : SphericalLinks J n) :
    ∃ D : Manifold n X, PLAtlas D.atlas ∧ PLTriangulation (patches D.atlas) J h := by
  obtain ⟨_,D,hD,hp⟩ := Links.closedPL J hf n hs
  let t := fun c : ModelChart n .euclidean ↥(realization J) =>
    h.symm.transOpenPartialHomeomorph c
  have cov : TopologicalAtlas (t '' D.atlas) := by
    intro x
    obtain ⟨c,hc,hx⟩ := D.covers (h.symm x)
    exact ⟨t c,⟨c,hc,rfl⟩,hx⟩
  refine ⟨⟨inferInstance,inferInstance,t '' D.atlas,cov⟩,⟨cov,?_⟩,?_⟩
  · rintro _ ⟨c,hc,rfl⟩ _ ⟨d,hd,rfl⟩
    exact pull_pl h.symm (hD.2 c hc d hd)
  · rintro _ ⟨_,⟨c,hc,rfl⟩,rfl⟩
    obtain ⟨ha,hb⟩ := hp _ ⟨c,hc,rfl⟩
    refine ⟨?_,pull_pl h.symm hb⟩
    change PLOn (h ⁻¹' (h.symm ⁻¹' c.source)) Subtype.val (fun x => (c (h.symm (h x))).val)
    rw [← Set.preimage_comp,Homeomorph.symm_comp_self,Set.preimage_id]
    simp only [Homeomorph.symm_apply_apply]
    exact ha

open LocalSpec P202Specs.AlexanderWhitney
variable {p q : ℕ}
lemma support_iff (T : Set X) (x : ZChain X n) :
    supported T x ↔ Singular.π (TopCat.of X) T n x = 0 := (FlagCap.proj_zero T x).symm
variable (L : LocalSpec.System.{0,0} X)

lemma caps (e : p+q=n) (a : Co L p) (z : ZChain X n) :
    PDSpec.cap (X := TopCat.of X) L e a z = cap L e a z := by
  unfold PDSpec.cap cap
  simp only [Finsupp.llift_apply,Finsupp.lift_apply,Finsupp.sum]
  apply Finset.sum_congr rfl
  intro s _
  let x := (SimplexCategory.toTop₀.map (intervalInclusion 0 p n (by omega))).hom (base p)
  let y := (SimplexCategory.toTop₀.map (intervalInclusion p q n e.le)).hom (base q)
  have ht (u : L.F (eval s x)) : DualCells.move L s (base n) y
      ((DualCells.move L s (base n) x).symm u) = DualCells.move L s x y u := by
    obtain ⟨v,rfl⟩ := (DualCells.move L s (base n) x).surjective u
    rw [AddEquiv.symm_apply_apply]
    exact (DFunLike.congr_fun (FlagComparison.move_comp L s (ContinuousMap.id _) (base n) x y) v).symm
  exact congrArg (fun v => z s • incl L (back e s) v) (ht (a (front e s)))

lemma cycles_iff (B : Set X) (i : ℕ) (c : Cn L i) :
    PDSpec.cycle (X := TopCat.of X) L B i c ↔ cycle L B c := by
  cases i <;> rfl

lemma cobounds_iff (A : Set X) (i : ℕ) (a : Co L i) :
    PDSpec.cobounds (X := TopCat.of X) L A i a ↔ exactCo L A a := by
  cases i <;> rfl

lemma duality_bridge (A B : Set X) (z : ZChain X n) (hd : duality L A B z) :
    PDSpec.capDuality (X := TopCat.of X) L A B z := by
  constructor
  · intro p q e
    constructor
    · intro a ha
      rw [caps,cycles_iff,cobounds_iff]
      exact (hd.1 p q e).1 a ha
    · intro y hy
      obtain ⟨a,ha,he⟩ := (hd.1 p q e).2 y ((cycles_iff L B q y).mp hy)
      exact ⟨a,ha,by rw [caps];exact he⟩
  · intro k hk
    exact ⟨fun a ha => (cobounds_iff L A k a).mpr (hd.2.1 k hk a ha),
      fun c hc => hd.2.2 k hk c ((cycles_iff L B k c).mp hc)⟩
theorem representative_cycle {T : Set X} (c : PDSpec.cycles (X := TopCat.of X) T n) :
    relCycle T c.val := by
  cases n with
  | zero => trivial
  | succ n =>
    exact (support_iff T (integralD X n c.val)).mpr c.property

theorem representative_difference {T : Set X} (c z : PDSpec.cycles (X := TopCat.of X) T n)
    (he : PDSpec.cls c = PDSpec.cls z) : relZero T (c.val-z.val) := by
  have h : c-z ∈ PDSpec.nullCycles T n := (Submodule.Quotient.eq _).mp he
  change Singular.π (TopCat.of X) T n (c.val-z.val) ∈
    LinearMap.range (Singular.diff (TopCat.of X) T n) at h
  obtain ⟨y,hy⟩ := h
  obtain ⟨a,ha⟩ := P202.RelativeSingularChains.quotient_coordinates ℤ ℤ ⟨TopCat.of X,T⟩ (n+1)
  obtain ⟨v,hv⟩ := P202.RelativeSingularChains.outsideProjection_surjective
    ℤ ℤ ⟨TopCat.of X,T⟩ (n+1) (a y)
  have ey : Singular.π (TopCat.of X) T (n+1) v = y := a.injective ((ha v).trans hv)
  refine ⟨v,?_⟩
  change supported T (c.val-z.val-integralD X n v)
  rw [support_iff,map_sub,sub_eq_zero,← hy,← ey]
  exact congrArg (fun g => ModuleCat.Hom.hom g v) ((P202Specs.RelativeSingularChains.projection
    (P202Specs.SingularChains.chainFunctor ℤ ℤ) ⟨TopCat.of X,T⟩).comm (n+1) n)

/-- Singular duality for a PL presentation in the class-based interface,
for every representative of the chosen orientation. -/
theorem pl_both (M : PLManifold) [CompactSpace M] {V : Type} (K : Structures.Complex V)
    (hf : K.faces.Finite) (h : Triangulation K M) (hp : PLTriangulation (patches M.data.atlas) K h)
    (z : PDSpec.cycles (X := TopCat.of M) (bd M) M.dim) (hz : fundamental (bd M) z.val) :
    PDSpec.bothCaps.{0,0} (X := TopCat.of M) (bd M) (PDSpec.cls z) := by
  obtain ⟨_,_,_,_,_,_,_,_,H⟩ := (DualCells.capDualities.{0} M K hf h hp).2 z.val hz
  intro c hc L
  obtain ⟨_,_,ha,hb,_⟩ := H L
  have he := representative_difference z c hc.symm
  have cy := representative_cycle c
  exact ⟨duality_bridge _ _ _ _ (transfer_duality (Or.inl Set.Subset.rfl) cy he ha),
    duality_bridge _ _ _ _ (transfer_duality (Or.inr Set.Subset.rfl) cy he hb)⟩

theorem closed_duality [CompactSpace X] (D : Manifold n X) (hp : PLAtlas D.atlas)
    {V : Type} {J : Structures.Complex V} (hf : J.faces.Finite) (h : Triangulation J X)
    (ht : PLTriangulation (patches D.atlas) J h) :
    ∀ z : PDSpec.cycles (X := TopCat.of X) ∅ n, fundamental ∅ z.val →
      PDSpec.orientedSpace.{0,0} (TopCat.of X) n (PDSpec.cls z) := by
  let M : PLManifold := ⟨⟨n,.euclidean,X,D⟩,hp⟩
  have he : bd M = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro x ⟨c,_,_,hx⟩
    apply hx
    change _ ∈ interior (Set.univ : Set (Euclidean n))
    rw [interior_univ]
    trivial
  have : CompactSpace M := inferInstanceAs (CompactSpace X)
  have H := pl_both M J hf h ht
  rw [he] at H
  exact H

theorem positive (M : Geometry.Space) [CompactSpace M] (dim : M.dim = n+1) :
    let A := TOP05.CollarSpec.Boundary M
    ∀ z : PDSpec.cycles (X := TopCat.of M) A (n+1), fundamental A z.val →
      PDSpec.boundaryOrientation.{0,0} (X := TopCat.of M) A (n+1) (PDSpec.cls z) := by
  intro A z hz
  obtain ⟨b,he,hi⟩ := connecting z hz.1
  refine ⟨PDSpec.cls b,hi,?_⟩
  obtain ⟨B,hB,a,ha⟩ := Triangulations.BoundaryPresentation.face_exists M dim
  have : CompactSpace B := hB.1
  have ca : Continuous a.incl := a.embed.2.continuous.subtype_mk _
  have ia : Function.Injective a.incl :=
    fun _ _ h => a.embed.2.injective (congrArg Subtype.val h)
  let e : B ≃ₜ A := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective a.incl ⟨ia,ha⟩) ca
  have : CompactSpace A := e.compactSpace
  obtain ⟨V,J,h,hreg,hs⟩ := Triangulations.closed B hB
  have d : B.dim = n := Nat.succ.inj (a.dim.symm.trans dim)
  rw [d] at hs
  obtain ⟨D,hD,ht⟩ := transport_pl (h.trans e) hreg.1 hs
  obtain ⟨c⟩ := TOP05.Collars.collars M
  let C : Collar A := ⟨c.neighborhood,c.isOpen_neighborhood,c.toHomeomorph,c.zero_section⟩
  exact closed_duality D hD hreg.1 (h.trans e) ht b
    (boundary_fundamental C D hz b.val (representative_cycle b) he)

theorem smooth : SmoothBoundaryOrientationSpec.smooth := by
  intro M cm P
  let := P.cw
  rw [P.carrier]
  suffices ∀ k : ℕ, M.dim = k →
      ∀ z : PDSpec.cycles (X := TopCat.of M) (M.model.boundary M) k,
        fundamental (M.model.boundary M) z.val →
        PDSpec.boundaryOrientation.{0,0} (X := TopCat.of M) (M.model.boundary M) k (PDSpec.cls z) from
    this M.dim rfl
  rintro (_ | n) hd
  · intro z _
    exact zero_boundary M hd
  · rw [Assembly.boundary_eq]
    exact positive M hd

end IndexGeometry.TOP08.SmoothBoundaryOrientation
