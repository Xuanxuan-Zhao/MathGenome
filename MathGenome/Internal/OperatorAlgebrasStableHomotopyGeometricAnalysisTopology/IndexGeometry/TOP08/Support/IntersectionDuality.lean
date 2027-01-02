import Mathlib.Topology.Homotopy.Lifting
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.IntersectionDuality
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.IntersectionFundamental
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch06.InteriorHomotopyEquivalence
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.PoincareDuality
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace IndexGeometry.TOP08.IntersectionDuality
open IntersectionSpec IntersectionFundamental IndexGeometry.TOP08.Geometry JointTopology.Homotopy.HCover.Spec
open CategoryTheory HomologicalComplex P202Specs.SingularChains P202Specs.RelativeSingularChains
open P202Specs.LocalOrientation P202Specs.CompactSupport P202.CompactSupport
open P202Specs.CohomologyPairs P202.CapProducts JointTopology.DiskSpec
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {M : Space} [ConnectedSpace M] {b : M}

lemma cap_surj {X : Type} [TopologicalSpace X] [T2Space X] (U : Set X) (ho : IsOpen U)
    {n : ℕ} (A : Manifold n U) (s : Orientation ℤ A) (p : ℕ)
    (z : homology ℤ ℤ (TopCat.of U) ((n:ℤ)-p)) :
    ∃ (K : Support U) (a : supportedCohomology ℤ X p (ambientSupport X U K)),
      (relativeSystem ℤ (supportedPair X (ambientSupport X U K))).homologyOp p n a
        ((relativeHomologyFunctor ℤ ℤ n).map (openPairInclusion X U K)
          (fundamentalClass ℤ U A s K)) = openHomology ℤ X U _ z := by
  have h := (P202.PoincareDuality.duality ℤ (dualityData ℤ) n U A s p).2
  change Function.Surjective (dualityInt ℤ U A s p) at h
  rw [dualityInt_nat] at h
  obtain ⟨v,rfl⟩ := h z
  obtain ⟨K,u,rfl⟩ := representatives ℤ U p v
  have := openExcision ℤ X U ho K p
  obtain ⟨a,rfl⟩ := (ModuleCat.epi_iff_surjective (openPullback ℤ X U K p)).mp inferInstance u
  rw [duality_ofSupport]
  exact ⟨K,a,(homologyCap_natural ℤ (openPairInclusion X U K) p n a
    (fundamentalClass ℤ U A s K)).symm⟩

open GEO12.Support.AtlasComparison in
lemma inside {x : M} (hx : x ∈ SmoothManifolds.manifoldInterior M.presentation) :
    x ∈ M.model.interior M := by
  change extChartAt M.model x x ∈ interior (Set.range M.model)
  rw [modelRange,extValue]
  by_contra hn
  rw [← SmoothManifolds.compl_intrinsicBoundary] at hx
  exact hx ((SmoothManifolds.intrinsicBoundary_iff_chart M.presentation (GEO12.Atlas.chart M x)
    (M.compatible (chart_mem_atlas _ x)) x (mem_chart_source _ x)).mpr
    ((SmoothManifolds.mem_modelFace_iff_not_mem_interior _).mpr hn))

lemma open_surj (b : M) (i : ℤ) : Function.Surjective (openHomology ℤ (Total b) (interiorLift b) i) := by
  obtain ⟨e⟩ := SmoothManifolds.InteriorHomotopies.interior_inclusion_homotopy_equivalence M.presentation
  let cov := covering b
  let H : C(unitInterval × Total b,M) := ⟨fun z => e.homotopy (z.1,down z.2),
    e.smooth_homotopy.1.comp (continuous_fst.prodMk (cov.continuous.comp continuous_snd))⟩
  have h0 : ∀ x, H (0,x) = down (ContinuousMap.id _ x) := fun x => e.homotopy_zero _
  let L := cov.liftHomotopy H (ContinuousMap.id _) h0
  have end_mem (x : Total b) : L (1,x) ∈ interiorLift b := by
    have h : down (L (1,x)) = e.homotopy (1,down x) :=
      congrFun (cov.liftHomotopy_lifts H _ h0) (1,x)
    change down (L (1,x)) ∈ M.model.interior M
    rw [h.trans (e.homotopy_one (down x))]
    exact inside (e.inverse _).property
  let r : TopCat.of (Total b) ⟶ TopCat.of (interiorLift b) :=
    TopCat.ofHom ⟨fun x => ⟨L (1,x),end_mem x⟩,
      (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  let j : TopCat.of (interiorLift b) ⟶ TopCat.of (Total b) :=
    TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩
  let F := (ordinaryFunctor ℤ ℤ) ⋙ homologyFunctor _ _ i
  let T : TopCat.Homotopy (𝟙 (TopCat.of (Total b))) (r ≫ j) :=
    ⟨L,cov.liftHomotopy_zero H _ h0,fun _ => rfl⟩
  have eq : F.map (r ≫ j) = F.map (𝟙 _) :=
    (P202.PrismHomotopy.ordinaryPrism ℤ ℤ T).homologyMap_eq i
  rw [F.map_comp,F.map_id] at eq
  intro z
  exact ⟨F.map r z,congrArg (fun f => f z) eq⟩

variable {X : Type} [TopologicalSpace X] {p q n : ℕ}
lemma cap_aw (h : p+q=n) (φ : Cn X p →ₗ[ℤ] ℤ) (c : Cn X n) :
    capAt ℤ (TopCat.of X) p n q h φ c =
    (TensorProduct.lid ℤ _) (TensorProduct.map φ LinearMap.id
      (LocalSpec.Singular.awPart (TopCat.of X) h c)) := by
  let f := (TensorProduct.lid ℤ (Cn X q)).toLinearMap.comp
    ((TensorProduct.map φ LinearMap.id).comp (LocalSpec.Singular.awPart (TopCat.of X) h))
  suffices capAt ℤ (TopCat.of X) p n q h φ = f from DFunLike.congr_fun this c
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Cn X n)).ext
  intro σ
  simp only [Finsupp.coe_basisSingleOne,capAt_single,one_mul,f,LinearMap.comp_apply,
    LocalSpec.Singular.awPart,LinearMap.proj_apply,P202.CupProduct.chainDiagonal_single,
    one_smul,TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_coe,TensorProduct.lid_tmul]

abbrev value (P : P202Specs.RelativeSingularChains.Pair) (p : ℕ)
    (a : (relativeCochains ℤ ℤ P).cycles (p:ℤ)) :=
  relativeValue ℤ P p ((relativeCochains ℤ ℤ P).iCycles (p:ℤ) a)

lemma cocycle (P : P202Specs.RelativeSingularChains.Pair) (p : ℕ)
    (a : (relativeCochains ℤ ℤ P).cycles (p:ℤ)) (w : Chains ℤ P.space (p+1)) :
    value P p a (boundary ℤ ℤ P.space p w) = 0 := by
  have e := relativeValue_d ℤ P p ((relativeCochains ℤ ℤ P).iCycles (p:ℤ) a)
  rw [cochain_cycle_closed,map_zero] at e
  exact DFunLike.congr_fun e.symm w

lemma support (K : Set X) (p : ℕ) (a : (relativeCochains ℤ ℤ (supportedPair X K)).cycles (p:ℤ))
    (σ : Simplex (TopCat.of X) p) (hs : Set.range (simplexEquiv (TopCat.of X) p σ) ⊆ Kᶜ) :
    value (supportedPair X K) p a (Finsupp.single σ 1) = 0 := by
  let P := supportedPair X K
  let s := simplexEquiv (TopCat.of X) p σ
  let t : C(_,P.sub) := ⟨fun x => ⟨s x,hs (Set.mem_range_self x)⟩,s.continuous.subtype_mk _⟩
  let τ := (simplexEquiv P.sub p).symm t
  have eq : P202Specs.CupProduct.pullback ℤ P.inclusion p (value P p a) = 0 :=
    relativeValue_vanishing ℤ P p _
  have e := DFunLike.congr_fun eq (Finsupp.single τ 1)
  change value P p a (((chainMap ℤ ℤ P.inclusion).f p).hom (Finsupp.single τ 1)) = 0 at e
  rw [P202.SingularChains.chainMap_single] at e
  convert e using 3
  apply (simplexEquiv P.space p).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  simp only [τ,Equiv.apply_symm_apply]
  rfl

abbrev C (X : Type) [TopologicalSpace X] := ordinaryComplex ℤ ℤ (TopCat.of X)
abbrev invN (X : Type) [TopologicalSpace X] (n : ℕ) :=
  (ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) n).inv

lemma cycleZ (y : Cn X q) (hy : cycle y) (i : ℤ) (hi : i = q) :
    ∃ z : (C X).cycles i, P202Specs.CapProducts.castOrdinary ℤ hi ((C X).iCycles i z) =
      invN X q y := by
  subst i
  have hz : (C X).d q ((q:ℤ)-1) (invN X q y) = 0 := by
    cases q with
    | zero =>
      have := ModuleCat.subsingleton_of_isZero
        (P202.SingularChains.ordinary_negative_chains ℤ ℤ (TopCat.of X) (-1) (by decide))
      exact @Subsingleton.elim _ this _ _
    | succ q =>
      rw [show ((q+1:ℕ):ℤ)-1 = q by omega,ordinary_boundary_inv]
      change invN X q (((complex ℤ ℤ (TopCat.of X)).d (q+1) q).hom y) = 0
      rw [hy q,map_zero]
  exact ⟨chainCycle _ _ _ hz,chainCycle_i _ _ _ hz⟩

lemma homologousZ {i : ℤ} (hi : i = q) (z w : (C X).cycles i)
    (e : (C X).homologyπ i z = (C X).homologyπ i w) (y d : Cn X q)
    (hz : P202Specs.CapProducts.castOrdinary ℤ hi ((C X).iCycles i z) = invN X q y)
    (hw : P202Specs.CapProducts.castOrdinary ℤ hi ((C X).iCycles i w) = invN X q d) :
    homologous y d := by
  subst i
  change (C X).iCycles q z = invN X q y at hz
  change (C X).iCycles q w = invN X q d at hw
  obtain ⟨u,hu⟩ := (chain_class_zero_iff (C X) q (z-w)).mp (by rw [map_sub,e,sub_self])
  rw [map_sub,hz,hw,← map_sub] at hu
  let f := ordinaryNonnegativeIso ℤ ℤ (TopCat.of X) (q+1)
  refine ⟨f.hom u,?_⟩
  apply (ModuleCat.mono_iff_injective (invN X q)).mp inferInstance
  rw [← ordinary_boundary_inv]
  simpa [f] using hu

lemma cap_cycle (P : P202Specs.RelativeSingularChains.Pair) (p n : ℕ)
    (a : (relativeCochains ℤ ℤ P).cycles (p:ℤ))
    (c : Chains ℤ P.space n) (u : relativeHomology ℤ ℤ P n) (hc : Represents ℤ P c u) :
    ∃ w : (ordinaryComplex ℤ ℤ P.space).cycles ((n:ℤ)-p),
      (ordinaryComplex ℤ ℤ P.space).homologyπ _ w =
        (relativeSystem ℤ P).homologyOp p n ((relativeCochains ℤ ℤ P).homologyπ _ a) u ∧
      (ordinaryComplex ℤ ℤ P.space).iCycles _ w =
        cap ℤ P.space p n (value P p a) ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv c) := by
  obtain ⟨hc,rfl⟩ := hc
  let z := chainCycle _ _ _ hc
  have ez : (ordinary ℤ ℤ P).iCycles n z = rel ℤ P c := chainCycle_i _ _ _ hc
  have e := P202.CompactSupportMV.classOf_eq_homologyπ ℤ _ _ _ hc z ez.symm
  refine ⟨(relativeSystem ℤ P).cycleOp p n a z,?_,?_⟩
  · rw [← CapSystem.homologyOp_rep,← e]
    rfl
  · rw [CapSystem.cycleOp_i,ez]
    exact relativeChainCap_lift ℤ P p n _ _

open private representative from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Orientation

lemma ambient_fund (o : GEO12.Orientation M)
    (A : Manifold M.dim (interiorLift b)) (s : Orientation ℤ A)
    (hs : ∀ (x : interiorLift b) (c : Cn (Total b) M.dim),
      localFund o c x.val ↔ Represents ℤ (localPair (Total b) x.val) c
        ((relativeHomologyFunctor ℤ ℤ M.dim).map (openLocalInclusion _ x) (s.val x)))
    (K : Support (interiorLift b)) :
    let L := ambientSupport (Total b) (interiorLift b) K
    ∃ c : Cn (Total b) M.dim, Represents ℤ (supportedPair (Total b) L) c
      ((relativeHomologyFunctor ℤ ℤ M.dim).map (openPairInclusion _ _ K)
        (fundamentalClass ℤ _ A s K)) ∧ ∀ x ∈ L, localFund o c x := by
  intro L
  let F := relativeHomologyFunctor ℤ ℤ M.dim
  let i := openPairInclusion (Total b) (interiorLift b) K
  let g := fundamentalClass ℤ _ A s K
  obtain ⟨u,⟨c,hc,hl⟩,uniq⟩ := compactClass M b o L L.isCompact (by
    rintro _ ⟨x,_,rfl⟩
    exact x.property)
  suffices e : F.map i g = u by
    refine ⟨c,?_,hl⟩
    rwa [e]
  obtain ⟨d,hd⟩ := representative (F.map i g)
  apply uniq
  refine ⟨d,hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hy : x.val ∈ L := ⟨x,hx,rfl⟩
  apply (hs x d).mpr
  have sq : i ≫ pointMap hy = pointMap (show x ∈ (K : Set _) from hx) ≫
      openLocalInclusion (interiorLift b) x := by apply PairMap.ext; rfl
  have e : restrictPoint ℤ hy M.dim (F.map i g) =
      F.map (openLocalInclusion _ x) (s.val x) := by
    change F.map (pointMap hy) (F.map i g) = _
    rw [← ModuleCat.comp_apply,← F.map_comp,sq,F.map_comp,ModuleCat.comp_apply]
    exact congrArg (fun t => F.map (openLocalInclusion _ x) t)
      (fundamentalClass_values ℤ _ A s K x hx)
  rw [← e]
  exact restrict_rep hy hd

lemma cap_cast (h : p + q = n) (hi : (n:ℤ)-p = q) (φ : Cn X p →ₗ[ℤ] ℤ)
    (c : Cn X n) :
    P202Specs.CapProducts.castOrdinary ℤ hi
      (cap ℤ (TopCat.of X) p n φ (invN X n c)) =
      invN X q ((TensorProduct.lid ℤ _) (TensorProduct.map φ LinearMap.id
        (LocalSpec.Singular.awPart (TopCat.of X) h c))) := by
  unfold invN
  rw [cap_nonnegative ℤ (TopCat.of X) p n q h,Iso.inv_hom_id_apply,cap_aw]
  rfl

lemma from_cap (K : Set X) (h : p+q=n) (hi : (n:ℤ)-p=q) (y : Cn X q)
    (z : (C X).cycles ((n:ℤ)-p))
    (hz : P202Specs.CapProducts.castOrdinary ℤ hi ((C X).iCycles _ z) = invN X q y)
    (a : (relativeCochains ℤ ℤ (supportedPair X K)).cycles (p:ℤ))
    (u : SupportedGroup ℤ X K n) (c : Cn X n) (hc : Represents ℤ (supportedPair X K) c u)
    (ha : (relativeSystem ℤ (supportedPair X K)).homologyOp p n
      ((relativeCochains ℤ ℤ (supportedPair X K)).homologyπ _ a) u = (C X).homologyπ _ z) :
    homologous y ((TensorProduct.lid ℤ _)
      (TensorProduct.map (value (supportedPair X K) p a) LinearMap.id
        (LocalSpec.Singular.awPart (TopCat.of X) h c))) := by
  let P := supportedPair X K
  obtain ⟨w,ew,hw⟩ := cap_cycle P p n a c u hc
  have hw' := congrArg (P202Specs.CapProducts.castOrdinary (X := TopCat.of X) ℤ hi) hw
  exact homologousZ hi z w (ew.trans ha).symm y _ hz
    (hw'.trans (cap_cast (X := X) h hi (value P p a) c))

lemma realize (K : Set X) (h : p+q=n) (hi : (n:ℤ)-p=q) (y : Cn X q)
    (z : (C X).cycles ((n:ℤ)-p))
    (hz : P202Specs.CapProducts.castOrdinary ℤ hi ((C X).iCycles _ z) = invN X q y)
    (a : relativeCohomology ℤ ℤ (supportedPair X K) p)
    (u : SupportedGroup ℤ X K n) (c : Cn X n) (hc : Represents ℤ (supportedPair X K) c u)
    (ha : (relativeSystem ℤ (supportedPair X K)).homologyOp p n a u = (C X).homologyπ _ z) :
    ∃ φ : Cn X p →ₗ[ℤ] ℤ,
      (∀ w, φ (boundary ℤ ℤ (TopCat.of X) p w) = 0) ∧
      (∀ σ, Set.range (simplexEquiv (TopCat.of X) p σ) ⊆ Kᶜ →
        φ (Finsupp.single σ 1) = 0) ∧
      homologous y ((TensorProduct.lid ℤ _)
        (TensorProduct.map φ LinearMap.id (LocalSpec.Singular.awPart (TopCat.of X) h c))) := by
  let P := supportedPair X K
  obtain ⟨d,ed⟩ := (ModuleCat.epi_iff_surjective
    ((relativeCochains ℤ ℤ P).homologyπ (p:ℤ))).mp inferInstance a
  have hd := congrArg (fun t => (relativeSystem ℤ P).homologyOp p n t u) ed
  exact ⟨value P p d,cocycle P p d,support K p d,from_cap K h hi y z hz d u c hc (hd.trans ha)⟩

lemma finish_dual (o : GEO12.Orientation M) (h : p+q=M.dim) (y : Cn (Total b) q)
    (hi : (M.dim:ℤ)-p=q) (z : (C (Total b)).cycles ((M.dim:ℤ)-p))
    (hz : P202Specs.CapProducts.castOrdinary ℤ hi ((C (Total b)).iCycles _ z) = invN (Total b) q y)
    (L : Support (Total b)) (hl : (L : Set _) ⊆ interiorLift b)
    (a : supportedCohomology ℤ (Total b) p L)
    (u : SupportedGroup ℤ (Total b) L M.dim)
    (hc : ∃ c : Cn (Total b) M.dim, Represents ℤ (supportedPair (Total b) L) c u ∧
      ∀ x ∈ L, localFund o c x)
    (ha : (relativeSystem ℤ (supportedPair (Total b) L)).homologyOp p M.dim a u =
      (C (Total b)).homologyπ _ z) : ∃ φ, Dual o h y φ := by
  obtain ⟨c,hc,hf⟩ := hc
  obtain ⟨φ,hφ,hs,he⟩ := realize (X := Total b) L h hi y z hz a u c hc ha
  exact ⟨φ,L,L.isCompact,hl,hφ,hs,c,⟨u,hc⟩,hf,he⟩

theorem dualExists : IntersectionDualitySpec.dualExists := by
  intro M _ b o p q h y hy
  have : T2Space (Total b) := SmoothManifolds.CoveringTopology.hausdorff_of_covering (covering b)
  have hi : (M.dim:ℤ)-p = q := by omega
  obtain ⟨z,hz⟩ := cycleZ y hy _ hi
  obtain ⟨t,ht⟩ := open_surj b ((M.dim:ℤ)-p) ((C (Total b)).homologyπ _ z)
  obtain ⟨A,s,hs⟩ := interiorOrientation M b o
  obtain ⟨K,a,ha⟩ := cap_surj (interiorLift b) (opened b) A s p t
  let L := ambientSupport (Total b) (interiorLift b) K
  have hL : (L : Set _) ⊆ interiorLift b := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  exact finish_dual o h y hi z hz L hL a _ (ambient_fund o A s hs K) (ha.trans ht)

end IndexGeometry.TOP08.IntersectionDuality
