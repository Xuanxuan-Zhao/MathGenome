import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.FixedFiberCap
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FiberBaseSlope
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.FiberFrameSign
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleTriangulation
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.TransverseThomProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.ShuffleChains
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Topology.PrismHomotopy
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Products.RelativeCupProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CompactOrientation
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.CapProducts

noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical Simplicial
namespace IndexGeometry.TOP08.FixedFiberCap
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec LocalSpec
open P202Specs.CupProduct P202Specs.RelativeSingularChains
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : TopCat.{0}} {k n d : ℕ}

theorem integerCap_eq (a : Cochain ℤ X k) :
    integerCap k n a = P202.CapProducts.capAt ℤ X k (k+n) n rfl a := by
  apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ X (k+n))).ext
  intro s
  simp [integerCap, Finsupp.llift_apply, Finsupp.lift_apply]

theorem push_boundary (f : X ⟶ Y) (c : Chains ℤ X (n+1)) :
    push f n (boundary ℤ ℤ X n c) = boundary ℤ ℤ Y n (push f (n+1) c) :=
  congrArg (fun m => m c) ((chainMap ℤ ℤ f).comm (n+1) n).symm

theorem pull_closed (f : X ⟶ Y) {a : Cochain ℤ Y k}
    (ha : P202Specs.CupProduct.delta ℤ Y k a = 0) :
    P202Specs.CupProduct.delta ℤ X k (a.comp (push f k)) = 0 := by
  apply LinearMap.ext
  intro c
  change a (push f k (boundary ℤ ℤ X k c)) = 0
  rw [push_boundary]
  exact LinearMap.congr_fun ha (push f (k+1) c)

theorem cap_boundary {a : Cochain ℤ X k}
    (ha : P202Specs.CupProduct.delta ℤ X k a = 0) (c : Chains ℤ X (k+n+1)) :
    boundary ℤ ℤ X n (integerCap k (n+1) a c) =
      (-1 : ℤ)^k • integerCap k n a (boundary ℤ ℤ X (k+n) c) := by
  rw [integerCap_eq, integerCap_eq]
  have h := P202.CapProducts.cap_boundary ℤ X k (k+n) n rfl a c
  rw [ha, map_zero, LinearMap.zero_apply, sub_zero] at h
  exact h

theorem cap_kills (D : Set Y) (g : X ⟶ Y) {a : Cochain ℤ Y k}
    (ha : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (c : Chains ℤ X (k+n)) (hc : Singular.π X (g ⁻¹' D) (k+n) c = 0) :
    integerCap k n (a.comp (push g k)) c = 0 := by
  let P : Pair := ⟨X,g ⁻¹' D⟩
  rw [integerCap_eq]
  apply P202.CapProducts.capAt_annihilates_subspace ℤ P
  · change (a.comp (push g k)).comp (push P.inclusion k) = 0
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ P.sub k)).ext
    intro s
    have single {U V : TopCat.{0}} (f : U ⟶ V) (t : Simplex U k) :
        push f k (Finsupp.single t 1) = Finsupp.single ((TopCat.toSSet.map f).app (Opposite.op ⦋k⦌) t) 1 :=
      P202.SingularChains.chainMap_single ℤ ℤ f k t 1
    change a (push g k (push P.inclusion k (Finsupp.single s 1))) = 0
    erw [single, single]
    apply ha
    intro t
    exact (simplexEquiv P.sub k s t).property
  · exact (ShortComplex.moduleCat_exact_iff _).mp
      (P202.RelativeSingularChains.sequence_shortExact (chainFunctor ℤ ℤ) P (k+n)).exact c hc

theorem projected_cycle (D : Set Y) (E : Set Z) (g : X ⟶ Y) (π : X ⟶ Z)
    {a : Cochain ℤ Y k} (ha : P202Specs.CupProduct.delta ℤ Y k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (h : d = k+n) (z : cycles (X := X) (g ⁻¹' D) d) :
    push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∈ cycles E n := by
  subst d
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    change Singular.π Z E n (boundary ℤ ℤ Z n
      (push π _ (integerCap k (n+1) (a.comp (push g k)) z.val))) = 0
    erw [← push_boundary, cap_boundary (pull_closed g ha),
      cap_kills D g hv (boundary ℤ ℤ X (k+n) z.val) z.property, smul_zero, map_zero]


open SmoothManifolds.ModelData
open scoped Manifold

def fullAtlas (M : IndexGeometry.GEO12.Manifold) (hb : bd M = ∅) :
    TopologicalManifold M.dim .euclidean M where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := Set.univ
  covers x := by
    let e := extChartAt M.model x
    have hi : e x ∈ interior e.target := M.model.isInteriorPoint_iff.mp
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr
        (show x ∉ bd M by rw [hb]; simp))
    let t := e.symm.restr (interior e.target)
    have ht : IsOpen t.source := by
      change IsOpen (e.target ∩ interior e.target)
      rw [Set.inter_eq_self_of_subset_right interior_subset]
      exact isOpen_interior
    have hs : IsOpen t.target := by
      exact (continuousOn_extChartAt (I := M.model) x).isOpen_inter_preimage (isOpen_extChartAt_source (I := M.model) x) isOpen_interior
    let c : OpenPartialHomeomorph M (Euclidean M.dim) := ⟨⟨t.symm,
      (continuousOn_extChartAt x).mono Set.inter_subset_left,
      (continuousOn_extChartAt_symm x).mono Set.inter_subset_left⟩, hs, ht⟩
    exact ⟨c.transHomeomorph (Homeomorph.Set.univ _).symm, Set.mem_univ _, by
      exact ⟨mem_extChartAt_source x, hi⟩⟩


open HomologicalComplex

abbrev OC (D : Set X) := ordinary ℤ ℤ ⟨X,D⟩
abbrev coord (D : Set X) (j : ℕ) := ordinaryDegreeIso ℤ ℤ ⟨X,D⟩ j

theorem diff_coord (D : Set X) (j : ℕ) (w : (OC D).X ((j+1 : ℕ) : ℤ)) :
    (coord D j).hom ((OC D).d ((j+1 : ℕ) : ℤ) (j : ℤ) w) =
      Singular.diff X D j ((coord D (j+1)).hom w) := by
  have h := congrArg (fun f => f ((coord D (j+1)).hom w))
    (P202.RelativeSingularChains.ordinary_boundary ℤ ℤ ⟨X,D⟩ j)
  simp only [ModuleCat.comp_apply, coord, Iso.hom_inv_id_apply] at h
  exact h

def liftCycle {D : Set X} (c : cycles D n) : (OC D).cycles (n : ℤ) := by
  let w := (coord D n).inv (Singular.π X D n c.val)
  refine (OC D).cyclesMk w ((n : ℤ) - 1)
    ((ComplexShape.down ℤ).next_eq' (by simp [ComplexShape.down_Rel])) ?_
  change (OC D).d (n : ℤ) ((n : ℤ)-1) w = 0
  cases n with
  | zero =>
    exact (ModuleCat.subsingleton_of_isZero
      (P202.RelativeSingularChains.ordinary_negative ℤ ℤ ⟨X,D⟩ _ (by simp)).1).elim _ _
  | succ j =>
    rw [show ((j+1 : ℕ) : ℤ)-1 = (j : ℤ) by omega]
    apply (coord D j).toLinearEquiv.injective
    change (coord D j).hom _ = (coord D j).hom 0
    rw [diff_coord, map_zero]
    dsimp only [w]
    rw [Iso.inv_hom_id_apply]
    have e : Singular.diff X D j (Singular.π X D (j+1) c.val) = Singular.π X D j (boundary ℤ ℤ X j c.val) := (congrArg (fun f => f c.val)
      ((projection (chainFunctor ℤ ℤ) ⟨X,D⟩).comm (j+1) j))
    exact e.trans c.property

theorem lift_coord {D : Set X} (c : cycles D n) :
    (coord D n).hom ((OC D).iCycles (n : ℤ) (liftCycle c)) = Singular.π X D n c.val := by
  unfold liftCycle
  erw [i_cyclesMk (OC D), Iso.inv_hom_id_apply]

theorem class_compare {D : Set X} (c b : cycles D n) :
    (OC D).homologyπ (n : ℤ) (liftCycle c) = (OC D).homologyπ (n : ℤ) (liftCycle b) ↔
    cls c = cls b := by
  let K := OC D
  rw [← sub_eq_zero, ← map_sub]
  refine Iff.trans ?_ (Submodule.Quotient.eq (nullCycles D n) (x := c) (y := b)).symm
  have h := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ
    (K.sc (n : ℤ)) (liftCycle c - liftCycle b)
  change _ ↔ ∃ v : K.X ((ComplexShape.down ℤ).prev (n : ℤ)),
    K.d _ (n : ℤ) v = K.iCycles _ (liftCycle c - liftCycle b) at h
  rw [(ComplexShape.down ℤ).prev_eq' (by simp :
    (ComplexShape.down ℤ).Rel ((n+1 : ℕ) : ℤ) (n : ℤ))] at h
  refine h.trans ?_
  change _ ↔ ∃ w, Singular.diff X D n w = Singular.π X D n (c.val - b.val)
  have test (v : K.X ((n+1 : ℕ) : ℤ)) :
      K.d ((n+1 : ℕ) : ℤ) (n : ℤ) v = K.iCycles _ (liftCycle c - liftCycle b) ↔
      Singular.diff X D n ((coord D (n+1)).hom v) = Singular.π X D n (c.val - b.val) := by
    rw [← ((ModuleCat.mono_iff_injective (coord D n).hom).mp inferInstance).eq_iff]
    unfold K
    rw [diff_coord, map_sub, map_sub, lift_coord, lift_coord, map_sub]
  exact ⟨fun ⟨v,hv⟩ => ⟨_,(test v).mp hv⟩, fun ⟨w,hw⟩ =>
    ⟨(coord D (n+1)).inv w, (test _).mpr (by rw [Iso.inv_hom_id_apply]; exact hw)⟩⟩


theorem lift_projection {D : Set X} (c : cycles D n) :
    (OC D).iCycles (n : ℤ) (liftCycle c) =
    (projection (ordinaryFunctor ℤ ℤ) ⟨X,D⟩).f (n : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ X n).inv c.val) := by
  apply (ModuleCat.mono_iff_injective (coord D n).hom).mp inferInstance
  rw [lift_coord]
  have h := congrArg (fun f => f ((ordinaryNonnegativeIso ℤ ℤ X n).inv c.val))
    (P202.RelativeSingularChains.ordinary_degree ℤ ℤ ⟨X,D⟩ n)
  simp only [ModuleCat.comp_apply] at h
  erw [Iso.inv_hom_id_apply (ordinaryNonnegativeIso ℤ ℤ X n)] at h
  exact h.symm

theorem class_restrict {D E : Set X} (f : (⟨X,D⟩ : Pair) ⟶ (⟨X,E⟩ : Pair))
    (hf : f.map = 𝟙 X) (c : cycles D n) (b : cycles E n) (hb : b.val = c.val) :
    homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ)
      ((OC D).homologyπ (n : ℤ) (liftCycle c)) = (OC E).homologyπ (n : ℤ) (liftCycle b) := by
  let t := relativeMap (ordinaryFunctor ℤ ℤ) f
  have hcyc : cyclesMap t (n : ℤ) (liftCycle c) = liftCycle b := by
    apply (ModuleCat.mono_iff_injective ((OC E).iCycles (n : ℤ))).mp inferInstance
    have h := congrArg (fun m => m (liftCycle c)) (cyclesMap_i t (n : ℤ))
    simp only [ModuleCat.comp_apply] at h
    refine h.trans ?_
    change t.f _ ((OC D).iCycles (n : ℤ) (liftCycle c)) = _
    rw [lift_projection,lift_projection,hb]
    have e := projection_map (ordinaryFunctor ℤ ℤ) f
    rw [hf, CategoryTheory.Functor.map_id, Category.id_comp] at e
    exact congrArg (fun m => m.f (n : ℤ) ((ordinaryNonnegativeIso ℤ ℤ X n).inv c.val)) e
  have h := congrArg (fun m => m (liftCycle c)) (homologyπ_naturality t (n : ℤ))
  simp only [ModuleCat.comp_apply, hcyc] at h
  exact h

open P202Specs.LocalOrientation

theorem detect [CompactSpace X] (atlas : P202Specs.LocalOrientation.Manifold n X)
    (c b : cycles (X := X) (Set.univᶜ) n)
    (h : ∀ x : X, ∃ u v : cycles (X := X) ({x}ᶜ) n,
      u.val = c.val ∧ v.val = b.val ∧ cls u = cls v) : cls c = cls b := by
  apply (class_compare c b).mp
  apply P202.CompactOrientation.localDetection ℤ n X atlas Set.univ isCompact_univ
  funext x
  obtain ⟨u,v,hu,hv,he⟩ := h x.val
  exact (class_restrict (pointMap x.property) rfl c u hu).trans
    (((class_compare u v).mpr he).trans (class_restrict (pointMap x.property) rfl b v hv).symm)


theorem detect_class [CompactSpace X] (atlas : P202Specs.LocalOrientation.Manifold n X)
    {D : Set X} (hd : D = ∅) (c : cycles D n) (w : H D n)
    (h : ∀ x : X, ∃ (b : cycles D n) (u v : cycles (X := X) ({x}ᶜ) n),
      cls b = w ∧ u.val = c.val ∧ v.val = b.val ∧ cls u = cls v) : cls c = w := by
  have hd' : D = Set.univᶜ := by simp [hd]
  clear hd
  subst D
  obtain ⟨b,rfl⟩ := (nullCycles (X := X) Set.univᶜ n).mkQ_surjective w
  apply (class_compare c b).mp
  apply P202.CompactOrientation.localDetection ℤ n X atlas Set.univ isCompact_univ
  funext x
  obtain ⟨b',u,v,hb,hu,hv,he⟩ := h x.val
  have e := (class_compare b' b).mpr hb
  change restrictPoint ℤ x.property n _ = restrictPoint ℤ x.property n _
  rw [← e]
  exact (class_restrict (pointMap x.property) rfl c u hu).trans
    (((class_compare u v).mpr he).trans (class_restrict (pointMap x.property) rfl b' v hv).symm)

variable {A : Oriented X}

/-- The pointwise computation uses the simplex from the fundamental class test.
Its domain may be larger than a single embedded coordinate neighborhood. -/
def AtPoint (R : Representative n A) (y : Chains ℤ (space R.M) n) (x : R.M) : Prop :=
  ∀ (b : IndexGeometry.GEO12.Frame R.M x) (P : V R.b.ambient →ₗ[ℝ] V n)
    (r : ℝ) (s : Simplex (space R.M) n) (m : ℤ),
    0 < r → (m : ℝ) = R.o.sign x b →
    (∀ i, P (derivative R.M R.b.emb x (b i)) = Pi.single (Fin.cast R.dim i) 1) →
    x ∈ Set.range (simplexEquiv (space R.M) n s) →
    (∀ t i, P (R.b.emb (simplexEquiv (space R.M) n s t) - R.b.emb x) i =
      r * center n t i) →
    ∀ e : cycles (X := space R.M) ({x}ᶜ) n, e.val = Finsupp.single s m →
      ∃ u : cycles (X := space R.M) ({x}ᶜ) n, u.val = y ∧ cls u = cls e

theorem fundamental_of_points (R : Representative n A) (hb : bd R.M = ∅)
    (c : cycles (X := space R.M) (bd R.M) n) (hc : ∀ x, AtPoint R c.val x) :
    cls c = R.z := by
  let : CompactSpace (space R.M) := R.compact
  have atlas : P202Specs.LocalOrientation.Manifold n (space R.M) := by
    exact Eq.mp (congrArg (fun j => P202Specs.LocalOrientation.Manifold j (space R.M)) R.dim) (fullAtlas R.M hb)
  apply detect_class atlas hb
  intro x
  obtain ⟨b,P,r,s,w,m,hr,hm,hP,hx,hs,hw,a,e,ha,he,hae⟩ :=
    R.fundamental x (by rw [hb]; simp)
  obtain ⟨u,hu,hue⟩ := hc x b P r s m hr hm hP hx hs e he
  exact ⟨w,u,a,hw,hu,ha,hue.trans hae.symm⟩

theorem cap_of_points (R : Representative n A) (hb : bd R.M = ∅)
    (h : R.b.ambient = k+n)
    (g : TopCat.of (Domain R) ⟶ TotalCat A R.b.extra)
    (π : TopCat.of (Domain R) ⟶ space R.M)
    {a : Cochain ℤ (TotalCat A R.b.extra) k} (ha : ThomCocycle A R.b.extra k a)
    (z : cycles (X := TopCat.of (Domain R)) (g ⁻¹' away A R.b.extra) R.b.ambient)
    (hc : ∀ x, AtPoint R (push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val))) x) :
    ∃ b : cycles (X := space R.M) (bd R.M) n,
      b.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∧ cls b = R.z :=
  ⟨⟨_,projected_cycle _ _ g π ha.1 ha.2.1 h z⟩,rfl,fundamental_of_points R hb _ hc⟩


theorem cap_empty (R : Representative n A) [IsEmpty R.M] (hb : bd R.M = ∅)
    (h : R.b.ambient = k+n)
    (g : TopCat.of (Domain R) ⟶ TotalCat A R.b.extra)
    (π : TopCat.of (Domain R) ⟶ space R.M)
    {a : Cochain ℤ (TotalCat A R.b.extra) k} (ha : ThomCocycle A R.b.extra k a)
    (z : cycles (X := TopCat.of (Domain R)) (g ⁻¹' away A R.b.extra) R.b.ambient) :
    ∃ b : cycles (X := space R.M) (bd R.M) n,
      b.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∧ cls b = R.z :=
  cap_of_points R hb h g π ha z (fun x => isEmptyElim x)


open P202Specs.RelativeCupProduct
open CategoryTheory.Limits

/-- A homology injection reflects boundaries, on actual chain representatives. -/
theorem reflect_boundary {K L : ChainComplex (ModuleCat.{0} ℤ) ℤ}
    (f : K ⟶ L) (i : ℤ) [Mono (homologyMap f i)] (x : K.X i)
    (hx : K.d i (i-1) x = 0) (y : L.X (i+1)) (hy : L.d (i+1) i y = f.f i x) :
    ∃ w, K.d (i+1) i w = x := by
  let z := K.cyclesMk x (i-1) ((ComplexShape.down ℤ).next_eq' (by simp)) hx
  have hz : K.iCycles i z = x := K.i_cyclesMk _ _ _ _
  have crit (C : ChainComplex (ModuleCat.{0} ℤ) ℤ) (u : C.cycles i) :
      C.homologyπ i u = 0 ↔ ∃ w, C.d (i+1) i w = C.iCycles i u := by
    have h := P202.CupProduct.shortComplex_homologyπ_eq_zero_iff ℤ (C.sc i) u
    change _ ↔ ∃ w : C.X ((ComplexShape.down ℤ).prev i), C.d _ i w = C.iCycles i u at h
    rw [(ComplexShape.down ℤ).prev_eq' (by simp : (ComplexShape.down ℤ).Rel (i+1) i)] at h
    exact h
  rw [← hz, ← crit]
  apply (ModuleCat.mono_iff_injective (homologyMap f i)).mp inferInstance
  rw [map_zero]
  refine (congrArg (fun m => m z) (homologyπ_naturality f i)).trans ?_
  apply (crit L _).mpr
  refine ⟨y,hy.trans ?_⟩
  rw [← hz]
  exact (congrArg (fun m => m z) (cyclesMap_i f i)).symm

abbrev sumπ (P : TwoSubspaces.{0}) (j : ℕ) :=
  (ordinaryNonnegativeIso ℤ ℤ P.space j).inv ≫ (sumProjection ℤ P).f (j : ℤ)

theorem sum_kernel (P : TwoSubspaces.{0}) (j : ℕ) (c : Chains ℤ P.space j) :
    sumπ P j c = 0 ↔ c ∈ sumChains ℤ P j := by
  rw [← P202.RelativeCupProduct.sumInclusion_post_range]
  have h := (ShortComplex.cokernelSequence_exact (sumInclusion ℤ P)).map
    (HomologicalComplex.eval (ModuleCat ℤ) _ (j : ℤ))
  constructor
  · intro hc
    obtain ⟨v,hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp h
      ((ordinaryNonnegativeIso ℤ ℤ P.space j).inv c) hc
    change (sumInclusion ℤ P).f _ v = _ at hv
    refine ⟨v,?_⟩
    change (ordinaryNonnegativeIso ℤ ℤ P.space j).hom ((sumInclusion ℤ P).f _ v) = c
    rw [hv, Iso.inv_hom_id_apply]
  · rintro ⟨v,rfl⟩
    simp only [sumπ, ModuleCat.comp_apply]
    erw [Iso.hom_inv_id_apply (ordinaryNonnegativeIso ℤ ℤ P.space j)]
    exact congrArg (fun m => m.f (j : ℤ) v) (cokernel.condition (sumInclusion ℤ P))

theorem sum_boundary (P : TwoSubspaces.{0}) (j : ℕ) (c : Chains ℤ P.space (j+1)) :
    (sumQuotient ℤ P).d ((j+1 : ℕ) : ℤ) (j : ℤ) (sumπ P (j+1) c) =
      sumπ P j (boundary ℤ ℤ P.space j c) := by
  have e : (ordinaryComplex ℤ ℤ P.space).d ((j+1 : ℕ) : ℤ) (j : ℤ)
      ((ordinaryNonnegativeIso ℤ ℤ P.space (j+1)).inv c) =
      (ordinaryNonnegativeIso ℤ ℤ P.space j).inv (boundary ℤ ℤ P.space j c) := by
    apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℤ ℤ P.space j).hom).mp inferInstance
    rw [Iso.inv_hom_id_apply]
    exact congrArg (fun f => f c) (P202.SingularChains.ordinary_boundary ℤ ℤ P.space j)
  refine (congrArg (fun f => f ((ordinaryNonnegativeIso ℤ ℤ P.space (j+1)).inv c))
    ((sumProjection ℤ P).comm ((j+1 : ℕ) : ℤ) (j : ℤ))).trans ?_
  exact congrArg (fun z => (sumProjection ℤ P).f (j : ℤ) z) e


def splitCycle (P : TwoSubspaces.{0}) (j : ℕ) (c : Chains ℤ P.space j) : Prop :=
  (sumQuotient ℤ P).d (j : ℤ) ((j : ℤ)-1) (sumπ P j c) = 0

theorem splitCycle_zero (P : TwoSubspaces.{0}) (c : Chains ℤ P.space 0) :
    splitCycle P 0 c :=
  (ModuleCat.subsingleton_of_isZero (P202.RelativeCupProduct.sumQuotient_negative ℤ P
    ((0 : ℤ)-1) (by decide))).elim _ _

theorem splitCycle_succ (P : TwoSubspaces.{0}) (c : Chains ℤ P.space (n+1)) :
    splitCycle P (n+1) c ↔ boundary ℤ ℤ P.space n c ∈ sumChains ℤ P n := by
  unfold splitCycle
  rw [show ((n+1 : ℕ) : ℤ)-1 = n by omega, sum_boundary, sum_kernel]

/-- For two open subspaces, a relative boundary whose boundary already
splits between them can be filled modulo their separate chain groups. -/
theorem split_filling (P : TwoSubspaces.{0}) (hp : P.IsOpen)
    (c b : cycles (X := P.space) (P.left ∪ P.right) n)
    (hc : splitCycle P n c.val) (hb : splitCycle P n b.val) (he : cls c = cls b) :
    ∃ t : Chains ℤ P.space (n+1),
      (c.val - b.val) - chainBoundary ℤ P.space n t ∈ sumChains ℤ P n := by
  let f := sumToUnion ℤ P
  have : QuasiIso f := P202.RelativeCupProduct.sumToUnion_quasiIso ℤ P hp
  have hx : splitCycle P n (c.val-b.val) := by
    unfold splitCycle at *
    rw [map_sub,map_sub,hc,hb,sub_self]
  obtain ⟨w,hw⟩ := (Submodule.Quotient.eq _).mp he
  change Singular.diff P.space (P.left ∪ P.right) n w =
    Singular.π P.space (P.left ∪ P.right) n (c.val-b.val) at hw
  let y := (coord (X := P.space) (P.left ∪ P.right) (n+1)).inv w
  have hy : (ordinary ℤ ℤ P.unionPair).d ((n+1 : ℕ) : ℤ) (n : ℤ) y =
      f.f (n : ℤ) (sumπ P n (c.val-b.val)) := by
    have e : sumProjection ℤ P ≫ f = projection (ordinaryFunctor ℤ ℤ) P.unionPair :=
      cokernel.π_desc _ _ _
    have ht : f.f (n : ℤ) (sumπ P n (c.val-b.val)) =
        (OC (X := P.space) (P.left ∪ P.right)).iCycles (n : ℤ) (liftCycle (c-b)) := by
      rw [lift_projection]
      exact congrArg (fun m => m.f (n : ℤ)
        ((ordinaryNonnegativeIso ℤ ℤ P.space n).inv (c.val-b.val))) e
    rw [ht]
    apply (ModuleCat.mono_iff_injective (coord (X := P.space) (P.left ∪ P.right) n).hom).mp inferInstance
    erw [diff_coord (X := P.space) (P.left ∪ P.right), lift_coord]
    dsimp only [y]
    rw [Iso.inv_hom_id_apply]
    exact hw
  obtain ⟨u,hu⟩ := reflect_boundary f n _ hx y hy
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective
    ((sumProjection ℤ P).f ((n+1 : ℕ) : ℤ))).mp inferInstance u
  refine ⟨(ordinaryNonnegativeIso ℤ ℤ P.space (n+1)).hom a,?_⟩
  unfold chainBoundary
  erw [← sum_kernel, map_sub, ← sum_boundary]
  have h : sumπ P (n+1) ((ordinaryNonnegativeIso ℤ ℤ P.space (n+1)).hom a) = u := by
    rw [sumπ, ModuleCat.comp_apply, Iso.hom_inv_id_apply]
    exact ha
  rw [h]
  exact sub_eq_zero.mpr hu.symm


theorem proj_incl (D : Set X) (c : Chains ℤ X n)
    (hc : c ∈ (push (PDSpec.inclusion D) n).range) :
    Singular.π X D n c = 0 := by
  obtain ⟨v,rfl⟩ := hc
  exact congrArg (fun m => m.f n v)
    (cokernel.condition (P202Specs.RelativeSingularChains.inclusion (chainFunctor ℤ ℤ) ⟨X,D⟩))

theorem project_right (E : Set Z) (π : X ⟶ Z) {a : Cochain ℤ X k}
    (c : Chains ℤ X (k+n))
    (hc : c ∈ (push (PDSpec.inclusion (π ⁻¹' E)) (k+n)).range) :
    Singular.π Z E n (push π n (integerCap k n a c)) = 0 := by
  let Q : Pair := ⟨X,π ⁻¹' E⟩
  rw [integerCap_eq]
  obtain ⟨w,hw⟩ := P202.CapProducts.capAt_preserves_subspace ℤ Q k (k+n) n rfl a c hc
  apply proj_incl
  let f : Q ⟶ (⟨Z,E⟩ : Pair) := ⟨π,fun _ hx => hx⟩
  refine ⟨push f.restrict n w,?_⟩
  have comp {U V W : TopCat.{0}} (i : U ⟶ V) (j : V ⟶ W) (z : Chains ℤ U n) :
      push j n (push i n z) = push (i ≫ j) n z :=
    congrArg (fun m => m.f n z) (P202.SingularChains.chainMap_comp ℤ ℤ i j).symm
  change push Q.inclusion n w = _ at hw
  erw [← hw, comp, comp]
  rfl

def capPair (D : Set Y) (E : Set Z) (g : X ⟶ Y) (π : X ⟶ Z) :
    TwoSubspaces.{0} := ⟨X, g ⁻¹' D, π ⁻¹' E⟩

theorem project_sum (D : Set Y) (E : Set Z) (g : X ⟶ Y) (π : X ⟶ Z)
    {a : Cochain ℤ Y k} (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (c : Chains ℤ X (k+n)) (hc : c ∈ sumChains ℤ (capPair D E g π) (k+n)) :
    Singular.π Z E n (push π n (integerCap k n (a.comp (push g k)) c)) = 0 := by
  obtain ⟨u,hu,v,hv',he⟩ := Submodule.mem_sup.mp hc
  subst c
  rw [map_add, map_add, map_add]
  have e := cap_kills (n := n) D g hv u (proj_incl _ _ hu)
  erw [e, map_zero, zero_add]
  exact project_right E π v hv'


theorem split_cap_compare (D : Set Y) (E : Set Z) (g : X ⟶ Y) (π : X ⟶ Z)
    (hp : (capPair D E g π).IsOpen)
    {a : Cochain ℤ Y k} (ha : P202Specs.CupProduct.delta ℤ Y k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0) (hk : Even k)
    (c b : cycles (X := X) ((g ⁻¹' D) ∪ (π ⁻¹' E)) (k+n))
    (hc : splitCycle (capPair D E g π) (k+n) c.val)
    (hb : splitCycle (capPair D E g π) (k+n) b.val)
    (he : cls c = cls b) (u v : cycles E n)
    (hu : u.val = push π n (integerCap k n (a.comp (push g k)) c.val))
    (hw : v.val = push π n (integerCap k n (a.comp (push g k)) b.val)) :
    cls u = cls v := by
  obtain ⟨t,ht⟩ := split_filling _ hp c b hc hb he
  have h := project_sum (n := n) D E g π hv _ ht
  let w := push π (n+1) (integerCap k (n+1) (a.comp (push g k)) t)
  have hdiff : boundary ℤ ℤ Z n w =
      push π n (integerCap k n (a.comp (push g k)) (boundary ℤ ℤ X (k+n) t)) := by
    unfold w
    erw [← push_boundary,cap_boundary (pull_closed g ha),hk.neg_one_pow,one_smul]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨Singular.π Z E (n+1) w,?_⟩
  have hq : Singular.diff Z E n (Singular.π Z E (n+1) w) =
      Singular.π Z E n (boundary ℤ ℤ Z n w) :=
    congrArg (fun f => f w) ((projection (chainFunctor ℤ ℤ) ⟨Z,E⟩).comm (n+1) n)
  change Singular.diff Z E n _ = Singular.π Z E n (u.val-v.val)
  rw [hq,hdiff,hu,hw]
  simp only [map_sub] at h ⊢
  exact (sub_eq_zero.mp h).symm



section Maps
variable {D : Set X} {E : Set Y}

def send (f : X ⟶ Y) (hf : Set.MapsTo f D E) (c : cycles D n) : cycles E n := by
  refine ⟨push f n c.val,?_⟩
  cases n with
  | zero => exact Submodule.mem_top
  | succ n =>
    let m : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨f,hf⟩
    change Singular.π Y E n (boundary ℤ ℤ Y n (push f (n+1) c.val)) = 0
    rw [← push_boundary]
    have hc : Singular.π X D n (boundary ℤ ℤ X n c.val) = 0 := c.property
    refine (congrArg (fun t => t.f n (boundary ℤ ℤ X n c.val))
      (projection_map (chainFunctor ℤ ℤ) m).symm).trans ?_
    change Singular.push f hf n (Singular.π X D n (boundary ℤ ℤ X n c.val)) = 0
    rw [hc,map_zero]

theorem class_push (f : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair))
    (c : cycles D n) (b : cycles E n) (hb : b.val = push f.map n c.val) :
    homologyMap (relativeMap (ordinaryFunctor ℤ ℤ) f) (n : ℤ)
      ((OC D).homologyπ (n : ℤ) (liftCycle c)) = (OC E).homologyπ (n : ℤ) (liftCycle b) := by
  let t := relativeMap (ordinaryFunctor ℤ ℤ) f
  have hcyc : cyclesMap t (n : ℤ) (liftCycle c) = liftCycle b := by
    apply (ModuleCat.mono_iff_injective ((OC E).iCycles (n : ℤ))).mp inferInstance
    refine (congrArg (fun m => m (liftCycle c)) (cyclesMap_i t (n : ℤ))).trans ?_
    change t.f _ ((OC D).iCycles (n : ℤ) (liftCycle c)) = _
    rw [lift_projection,lift_projection,hb]
    let u := (ordinaryNonnegativeIso ℤ ℤ X n).inv c.val
    refine (congrArg (fun m => m.f (n : ℤ) u) (projection_map (ordinaryFunctor ℤ ℤ) f)).trans ?_
    apply congrArg (fun y => (projection (ordinaryFunctor ℤ ℤ) ⟨Y,E⟩).f (n : ℤ) y)
    apply (ModuleCat.mono_iff_injective (ordinaryNonnegativeIso ℤ ℤ Y n).hom).mp inferInstance
    change (ordinaryNonnegativeIso ℤ ℤ Y n).hom (((ordinaryFunctor ℤ ℤ).map f.map).f (n : ℤ) u) = _
    unfold u
    erw [P202.CapProducts.ordinary_chainMap_hom, Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
    rfl
  have h := congrArg (fun m => m (liftCycle c)) (homologyπ_naturality t (n : ℤ))
  simp only [ModuleCat.comp_apply, hcyc] at h
  exact h

open Topology

theorem reflect_open (f : X ⟶ Y) (hf : IsOpenEmbedding f)
    (h : Set.MapsTo f D E) (hr : ∀ x, f x ∈ E → x ∈ D)
    (ho : IsOpen E) (cover : (Set.range f)ᶜ ⊆ E)
    (c b : cycles D n) (p q : cycles E n) (hp : p.val = push f n c.val)
    (hq : q.val = push f n b.val) (he : cls p = cls q) : cls c = cls b := by
  let data : P202Specs.Excision.Data :=
    ⟨⟨Y,E⟩, (Set.range f)ᶜ, cover, by
      change closure (Set.range f)ᶜ ⊆ interior E
      rw [hf.isOpen_range.isClosed_compl.closure_eq,ho.interior_eq]
      exact cover⟩
  let e : X ≃ₜ data.excised.space :=
    hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (compl_compl (Set.range f)).symm)
  let i : (⟨X,D⟩ : Pair) ≅ data.excised :=
    { hom := ⟨TopCat.ofHom ⟨e,e.continuous⟩,fun _ hx => h hx⟩
      inv := ⟨TopCat.ofHom ⟨e.symm,e.symm.continuous⟩,by
        intro y hy
        apply hr
        change (e (e.symm y)).val ∈ E
        rw [e.apply_symm_apply]
        exact hy⟩
      hom_inv_id := PairMap.ext _ _ (by ext x; exact e.symm_apply_apply x)
      inv_hom_id := PairMap.ext _ _ (by ext y; exact e.apply_symm_apply y) }
  let F := relativeHomologyFunctor ℤ ℤ (n : ℤ)
  have : IsIso (F.map data.inclusion) := P202.LocalOrientation.excision_integer ℤ data n
  have hi : IsIso (F.map (i.hom ≫ data.inclusion)) := by
    rw [F.map_comp]
    exact IsIso.comp_isIso' (F.mapIso i).isIso_hom this
  apply (class_compare _ _).mp
  apply (ModuleCat.mono_iff_injective (F.map (i.hom ≫ data.inclusion))).mp inferInstance
  exact (class_push (i.hom ≫ data.inclusion) c p hp).trans
    (((class_compare _ _).mpr he).trans (class_push (i.hom ≫ data.inclusion) b q hq).symm)

end Maps


open Topology

abbrev DCat (R : Representative n A) := TopCat.of (Domain R)
def zeroAt (R : Representative n A) (x : R.M) : DCat R :=
  ((stabilized A R.b.extra).pullback R.f).point x 0

def omitted (R : Representative n A) : Set (SCat R.b.ambient) :=
  (Set.range (fun x => OnePoint.some (R.b.emb x)))ᶜ

theorem tube_at_zero (R : Representative n A) (r : ℝ) (x : R.M) :
    tube R r (zeroAt R x) = R.b.emb x := by
  change R.b.emb x + (1 + r * ‖((R.b.iso x).symm 0).val‖)⁻¹ •
    ((R.b.iso x).symm 0).val = R.b.emb x
  simp

theorem off_zero (R : Representative n A)
    (g : DCat R ⟶ TotalCat A R.b.extra)
    (hg : ∀ y, g y = Thom.pullbackTotal (stabilized A R.b.extra) R.f y) :
    g ⁻¹' away A R.b.extra = (Set.range (zeroAt R))ᶜ := by
  ext y
  constructor
  · rintro h ⟨x,rfl⟩
    exact h ⟨R.f x,(hg (zeroAt R x)).symm⟩
  · intro h
    rintro ⟨x,hx⟩
    rw [hg] at hx
    obtain ⟨a,⟨⟨w,p⟩,v⟩⟩ := y
    subst a
    have e : x = R.f w := congrArg (stabilized A R.b.extra).proj hx
    subst x
    have ev : v = 0 := (congrArg (fun p => (stabilized A R.b.extra).vector p = 0) hx).mp rfl
    subst v
    exact h ⟨w,rfl⟩

theorem tube_pair (R : Representative n A) (r : ℝ) (hr : IsOpenEmbedding (tube R r))
    (g : DCat R ⟶ TotalCat A R.b.extra) (π : DCat R ⟶ space R.M)
    (i : DCat R ⟶ SCat R.b.ambient)
    (hg : ∀ y, g y = Thom.pullbackTotal (stabilized A R.b.extra) R.f y)
    (hπ : ∀ y, π y = ((stabilized A R.b.extra).pullback R.f).proj y)
    (hi : ∀ y, i y = OnePoint.some (tube R r y)) (x : R.M) :
    IsOpenEmbedding i ∧ (capPair (Z := space R.M) (away A R.b.extra) ({x}ᶜ) g π).IsOpen ∧
    i ⁻¹' ({OnePoint.some (R.b.emb x)}ᶜ) =
      (g ⁻¹' away A R.b.extra) ∪ (π ⁻¹' ({x}ᶜ)) ∧
    (Set.range i)ᶜ ⊆ ({OnePoint.some (R.b.emb x)}ᶜ) := by
  have emb : IsOpenEmbedding i := by
    rw [show (⇑i) = OnePoint.some ∘ tube R r from funext hi]
    exact OnePoint.isOpenEmbedding_coe.comp hr
  have at0 : ∀ y, i (zeroAt R y) = OnePoint.some (R.b.emb y) :=
    fun y => (hi (zeroAt R y)).trans (congrArg OnePoint.some (tube_at_zero R r y))
  have pr : ∀ y, π (zeroAt R y) = y := fun y => hπ (zeroAt R y)
  have eq : i ⁻¹' omitted R = g ⁻¹' away A R.b.extra := by
    rw [off_zero R g hg]
    ext y
    constructor
    · rintro h ⟨w,rfl⟩
      exact h ⟨w,(at0 _).symm⟩
    · rintro h ⟨w,hw⟩
      exact h ⟨w,emb.injective ((at0 _).trans hw)⟩
  let : CompactSpace R.M := R.compact
  have ho : IsOpen (omitted R) :=
    (isCompact_range (OnePoint.continuous_coe.comp R.b.regular.2.1.continuous)).isClosed.isOpen_compl
  refine ⟨emb,⟨(congrArg IsOpen eq).mp (ho.preimage i.hom.continuous), isClosed_singleton.isOpen_compl.preimage
    π.hom.continuous⟩,?_,?_⟩
  · rw [off_zero R g hg]
    ext y
    change i y ≠ OnePoint.some (R.b.emb x) ↔ y ∉ Set.range (zeroAt R) ∨ π y ≠ x
    rw [← at0, emb.injective.ne_iff]
    constructor
    · intro h
      by_cases h' : y ∈ Set.range (zeroAt R)
      · obtain ⟨w,rfl⟩ := h'
        exact Or.inr (by rw [pr]; exact fun e => h (congrArg _ e))
      exact Or.inl h'
    · rintro (h|h) rfl
      · exact h ⟨_,rfl⟩
      · exact h (pr _)
  · intro y hy e
    exact hy ⟨zeroAt R x,(at0 x).trans (Eq.symm e)⟩


def enlarge {D E : Set X} (h : D ⊆ E) (c : cycles D n) : cycles E n :=
  send (𝟙 X) (show Set.MapsTo (𝟙 X) D E from h) c

theorem enlarge_val {D E : Set X} (h : D ⊆ E) (c : cycles D n) :
    (enlarge h c).val = c.val :=
  congrArg (fun m => m.f n c.val) (P202.SingularChains.chainMap_id ℤ ℤ X)

theorem enlarge_eq {D E : Set X} (h : D ⊆ E) {c b : cycles D n} (e : cls c = cls b) :
    cls (enlarge h c) = cls (enlarge h b) := by
  let m : (⟨X,D⟩ : Pair) ⟶ (⟨X,E⟩ : Pair) := ⟨𝟙 X,h⟩
  apply (class_compare _ _).mp
  rw [← class_restrict m rfl c _ (enlarge_val _ _), ← class_restrict m rfl b _ (enlarge_val _ _),
    (class_compare c b).mpr e]

theorem split_left (P : TwoSubspaces.{0}) (z : cycles (X := P.space) P.left n) :
    splitCycle P n z.val := by
  cases n with
  | zero => exact splitCycle_zero P _
  | succ j =>
    apply (splitCycle_succ _ _).mpr
    apply Submodule.mem_sup_left
    exact (ShortComplex.moduleCat_exact_iff _).mp
      (P202.RelativeSingularChains.sequence_shortExact (chainFunctor ℤ ℤ) P.leftPair j).exact
      (boundary ℤ ℤ P.space j z.val) z.property

theorem split_cap_cast (D : Set Y) (E : Set Z) (g : X ⟶ Y) (π : X ⟶ Z)
    (hp : (capPair D E g π).IsOpen)
    {a : Cochain ℤ Y k} (ha : P202Specs.CupProduct.delta ℤ Y k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0) (hk : Even k)
    (h : d = k+n)
    (z : cycles (X := X) (g ⁻¹' D) d)
    (b : cycles (X := X) ((g ⁻¹' D) ∪ (π ⁻¹' E)) d)
    (hb : splitCycle (capPair D E g π) d b.val)
    (he : cls (enlarge Set.subset_union_left z) = cls b)
    (v : cycles E n)
    (hw : v.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ b.val))) :
    ∃ u : cycles E n, u.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∧
      cls u = cls v := by
  subst d
  refine ⟨⟨_,projected_cycle D E g π ha hv rfl z⟩,rfl,?_⟩
  refine split_cap_compare D E g π hp ha hv hk _ b ?_ hb he _ v ?_ hw
  · rw [enlarge_val]
    exact split_left (capPair D E g π) z
  · rw [enlarge_val]


def frameDet (R : Representative n A) (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x) : ℝ :=
  let c := ((blockFrame A R.b.extra (R.f x)).map (R.b.iso x).symm).reindex finSumFinEquiv
  let cols := Fin.append (fun i => derivative R.M R.b.emb x (b i)) (fun j => (c j).val)
  let mat : Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ :=
    fun i j => cols (Fin.cast (R.b.size x) j) i
  mat.det

theorem sign_cancel (R : Representative n A) (x : R.M)
    (b : IndexGeometry.GEO12.Frame R.M x) (m : ℤ) (hm : (m : ℝ) = R.o.sign x b)
    (k : ℕ) (hk : Even k) :
    (m : ℝ) = (-1 : ℝ)^(k*n) * polarity (frameDet R x b) * chartSign A (R.f x) := by
  have hs : chartSign A (R.f x) * chartSign A (R.f x) = 1 := by
    unfold chartSign
    dsimp only
    split <;> norm_num
  have ht : R.o.sign x b * chartSign A (R.f x) = polarity (frameDet R x b) :=
    R.b.tangentFirst x b
  rw [hm, pow_mul, hk.neg_one_pow, one_pow, one_mul, ← ht, mul_assoc, hs, mul_one]

abbrev localPairSet (R : Representative n A) (g : DCat R ⟶ TotalCat A R.b.extra)
    (π : DCat R ⟶ space R.M) (x : R.M) :=
  capPair (Z := space R.M) (away A R.b.extra) ({x}ᶜ) g π

def TestChain (R : Representative n A) (h : R.b.ambient = k+n)
    (g : DCat R ⟶ TotalCat A R.b.extra) (π : DCat R ⟶ space R.M)
    (i : DCat R ⟶ SCat R.b.ambient)
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
    (a : Cochain ℤ (TotalCat A R.b.extra) k) (x : R.M)
    (e : cycles (X := space R.M) ({x}ᶜ) n) : Prop :=
  ∃ (w : cycles (X := DCat R)
         ((g ⁻¹' away A R.b.extra) ∪ (π ⁻¹' ({x}ᶜ))) R.b.ambient)
    (p q : cycles (X := SCat R.b.ambient) ({OnePoint.some (R.b.emb x)}ᶜ) R.b.ambient)
    (v : cycles (X := space R.M) ({x}ᶜ) n),
    splitCycle (localPairSet R g π x) R.b.ambient w.val ∧
    p.val = c.val ∧ q.val = push i R.b.ambient w.val ∧ cls p = cls q ∧
    v.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ w.val)) ∧ cls v = cls e

theorem point_of_test (R : Representative n A) (r : ℝ) (hr : IsOpenEmbedding (tube R r))
    (hk : Even k) (h : R.b.ambient = k+n)
    (g : DCat R ⟶ TotalCat A R.b.extra) (π : DCat R ⟶ space R.M)
    (i : DCat R ⟶ SCat R.b.ambient)
    (hg : ∀ y, g y = Thom.pullbackTotal (stabilized A R.b.extra) R.f y)
    (hπ : ∀ y, π y = ((stabilized A R.b.extra).pullback R.f).proj y)
    (hi : ∀ y, i y = OnePoint.some (tube R r y))
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
    {a : Cochain ℤ (TotalCat A R.b.extra) k} (ha : ThomCocycle A R.b.extra k a)
    (z : cycles (X := DCat R) (g ⁻¹' away A R.b.extra) R.b.ambient)
    (u v : cycles (X := SCat R.b.ambient) (omitted R) R.b.ambient)
    (hu : u.val = push (𝟙 (SCat R.b.ambient)) R.b.ambient c.val)
    (hv : v.val = push i R.b.ambient z.val) (huv : cls u = cls v)
    (x : R.M) (e : cycles (X := space R.M) ({x}ᶜ) n)
    (ht : TestChain R h g π i c a x e) :
    ∃ b : cycles (X := space R.M) ({x}ᶜ) n,
      b.val = push π n (integerCap k n (a.comp (push g k)) (h ▸ z.val)) ∧ cls b = cls e := by
  obtain ⟨w,p,q,t,hw,hp,hq,hpq,ht,hE⟩ := ht
  obtain ⟨ei,op,eq,cov⟩ := tube_pair R r hr g π i hg hπ hi x
  have sub : omitted R ⊆ ({OnePoint.some (R.b.emb x)}ᶜ) :=
    fun _ hy h' => hy ⟨x, Eq.symm h'⟩
  have ep : enlarge sub u = p := by
    apply Subtype.ext
    rw [enlarge_val,hu,hp]
    exact congrArg (fun m => m.f R.b.ambient c.val)
      (P202.SingularChains.chainMap_id ℤ ℤ (SCat R.b.ambient))
  have ev := enlarge_eq sub huv
  rw [ep] at ev
  have ew : cls (enlarge Set.subset_union_left z) = cls w := by
    apply reflect_open i ei _ _ isClosed_singleton.isOpen_compl cov _ _ (enlarge sub v) q _ hq
      (ev.symm.trans hpq)
    · exact eq.symm.subset
    · exact fun _ hy => eq.subset hy
    · rw [enlarge_val,hv,enlarge_val]
  obtain ⟨b,hb,hbt⟩ := split_cap_cast (Z := space R.M) _ _ g π op ha.1 ha.2.1 hk h z w hw ew t ht
  exact ⟨b,hb,hbt.trans hE⟩

def LocalModels : Prop :=
  ∀ {X : TopCat.{0}} [CWStructure X], Finite (Σ l, Cell X l) →
    ∀ {A : Oriented X} {n k : ℕ} (R : Representative n A), bd R.M = ∅ →
    ∀ r, 0 < r → Topology.IsOpenEmbedding (tube R r) →
    Even k → (∀ x, A.bundle.rank x + R.b.extra = k) →
    ∀ (h : R.b.ambient = k+n)
      (g : TopCat.of (Domain R) ⟶ TotalCat A R.b.extra)
      (π : TopCat.of (Domain R) ⟶ space R.M)
      (i : TopCat.of (Domain R) ⟶ SCat R.b.ambient),
    (∀ y, g y = Thom.pullbackTotal (stabilized A R.b.extra) R.f y) →
    (∀ y, π y = ((stabilized A R.b.extra).pullback R.f).proj y) →
    (∀ y, i y = OnePoint.some (tube R r y)) →
    ∀ (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
      (a : P202Specs.CupProduct.Cochain ℤ (TotalCat A R.b.extra) k),
    PositiveSphere c → ThomCocycle A R.b.extra k a →
    ∀ (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x)
      (P : V R.b.ambient →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space R.M) n) (m : ℤ),
    0 < ρ →
    (m : ℝ) = (-1 : ℝ)^(k*n) * polarity (frameDet R x b) * chartSign A (R.f x) →
    (∀ i, P (derivative R.M R.b.emb x (b i)) = Pi.single (Fin.cast R.dim i) 1) →
    x ∈ Set.range (simplexEquiv (space R.M) n s) →
    (∀ t i, P (R.b.emb (simplexEquiv (space R.M) n s t) - R.b.emb x) i =
      ρ * center n t i) →
    ∀ e : cycles (X := space R.M) ({x}ᶜ) n, e.val = Finsupp.single s m →
      TestChain R h g π i c a x e

theorem local_cap_of_models (models : LocalModels) : FixedFiberCapSpec.localCapType := by
  intro X _ fin A n k R hb r pos hr hk rank h g π i hg hπ hi c a hc ha z u v hu hv he
  apply cap_of_points R hb h g π ha z
  intro x b P ρ s m hρ hm hP hx hs e hE
  apply point_of_test R r hr hk h g π i hg hπ hi c ha z u v hu hv he x e
  exact models fin R hb r pos hr hk rank h g π i hg hπ hi c a hc ha x b P ρ s m hρ
    (sign_cancel R x b m hm k hk) hP hx hs e hE


section Translation
open P202Specs.PrismHomotopy

def translate (v : V d) (p : Time × FixedCollapseSpec.Sphere d) : FixedCollapseSpec.Sphere d :=
  OnePoint.map (fun y => y + p.1.val • v) p.2

theorem translate_continuous (v : V d) : Continuous (translate v) := by
  let shear : Time × V d ≃ₜ Time × V d :=
    { toFun := fun p => (p.1,p.2 - p.1.val • v)
      invFun := fun p => (p.1,p.2 + p.1.val • v)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let e : Time × V d → Time × FixedCollapseSpec.Sphere d := Prod.map id OnePoint.some ∘ shear
  have he : IsOpenEmbedding e :=
    (IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe).comp shear.isOpenEmbedding
  apply continuous_def.mpr
  intro U hU
  obtain ⟨hc,ho⟩ := OnePoint.isOpen_def.mp hU
  have mem (B : Set (V d)) (t : Time) (x : V d) :
      (t,OnePoint.some x) ∈ e '' (Set.univ ×ˢ B) ↔ x + t.val • v ∈ B := by
    constructor
    · rintro ⟨⟨s,y⟩,⟨_,hy⟩,eq⟩
      change (s,OnePoint.some (y - s.val • v)) = (t,OnePoint.some x) at eq
      have h := congrArg Prod.fst eq
      change s = t at h
      subst t
      have h' : y - s.val • v = x := OnePoint.coe_injective (congrArg Prod.snd eq)
      rwa [← h',sub_add_cancel]
    · intro hx
      refine ⟨(t,x + t.val • v),⟨Set.mem_univ _,hx⟩,?_⟩
      change (t,OnePoint.some (x + t.val • v - t.val • v)) = _
      rw [add_sub_cancel_right]
  have inf (B : Set (V d)) (t : Time) : (t,∞) ∉ e '' (Set.univ ×ˢ B) := by
    rintro ⟨p,_,hp⟩
    exact OnePoint.coe_ne_infty _ (congrArg Prod.snd hp)
  by_cases h : ∞ ∈ U
  · have eq : (translate v ⁻¹' U)ᶜ = e '' (Set.univ ×ˢ (OnePoint.some ⁻¹' U)ᶜ) := by
      ext ⟨t,x⟩
      cases x using OnePoint.rec with
      | infty => exact iff_of_false (fun hn => hn h) (inf _ _)
      | coe x => exact (mem (OnePoint.some ⁻¹' U)ᶜ t x).symm
    exact isClosed_compl_iff.mp (eq.symm ▸ ((isCompact_univ.prod (hc h)).image he.continuous).isClosed)
  · have eq : translate v ⁻¹' U = e '' (Set.univ ×ˢ (OnePoint.some ⁻¹' U)) := by
      ext ⟨t,x⟩
      cases x using OnePoint.rec with
      | infty => exact iff_of_false h (inf _ _)
      | coe x => exact (mem (OnePoint.some ⁻¹' U) t x).symm
    rw [eq]
    exact he.isOpenMap _ (isOpen_univ.prod ho)

def shift (v : V d) : SCat d ⟶ SCat d :=
  TopCat.ofHom ⟨fun y => translate v (1,y),
    (translate_continuous v).comp (continuous_const.prodMk continuous_id)⟩

theorem shift_some (v y : V d) : shift v (OnePoint.some y) = OnePoint.some (y+v) := by
  change OnePoint.some (y + (1 : ℝ) • v) = _
  rw [one_smul]

theorem shift_homology (v : V d) (c : cycles (X := SCat d) {∞} d) :
    cls (send (X := SCat d) (Y := SCat d) (shift v) (D := {∞}) (E := {∞}) (by rintro _ rfl; rfl) c) = cls c := by
  let P : Pair := ⟨SCat d,{∞}⟩
  let f : P ⟶ P := ⟨shift v,by rintro _ rfl; rfl⟩
  let H : TopCat.Homotopy (𝟙 (SCat d)) (shift v) :=
    ⟨⟨_,translate_continuous v⟩,by
      intro y
      change translate v (0,y) = y
      cases y using OnePoint.rec with
      | infty => rfl
      | coe y =>
        change OnePoint.some (y + (0 : ℝ) • v) = _
        rw [zero_smul,add_zero], fun _ => rfl⟩
  let J : PairHomotopy (𝟙 P) f := ⟨H,by rintro t ⟨_,rfl⟩; rfl⟩
  have e := (P202.PrismHomotopy.relativeHomology ℤ ℤ J d).1
  rw [CategoryTheory.Functor.map_id] at e
  apply (class_compare _ _).mp
  refine (class_push (X := SCat d) (Y := SCat d) (D := {∞}) (E := {∞}) f c _ rfl).symm.trans ?_
  exact congrArg (fun m => m ((OC (X := SCat d) {∞}).homologyπ (d : ℤ) (liftCycle c))) e.symm


theorem send_eq {D : Set X} {E : Set Y} (f : X ⟶ Y) (h : Set.MapsTo f D E)
    {c b : cycles D n} (e : cls c = cls b) : cls (send f h c) = cls (send f h b) := by
  let m : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨f,h⟩
  apply (class_compare _ _).mp
  rw [← class_push m c _ rfl, ← class_push m b _ rfl,(class_compare c b).mpr e]

theorem sphere_at {c : cycles (X := SCat d) {∞} d} (hc : PositiveSphere c) (v : V d) :
    ∃ (p q : cycles (X := SCat d) ({OnePoint.some v}ᶜ) d)
      (s : Simplex (SCat d) d),
      (∀ t, simplexEquiv (SCat d) d s t = OnePoint.some (center d t + v)) ∧
      p.val = c.val ∧ q.val = Finsupp.single s 1 ∧ cls p = cls q := by
  obtain ⟨u,b,s,hs,hu,hb,he⟩ := hc
  have h : Set.MapsTo (shift v) ({OnePoint.some (0 : V d)}ᶜ) ({OnePoint.some v}ᶜ) := by
    intro y hy
    change shift v y ≠ OnePoint.some v
    cases y using OnePoint.rec with
    | infty => exact OnePoint.infty_ne_coe _
    | coe y =>
      rw [shift_some,ne_eq,OnePoint.coe_eq_coe]
      intro e
      exact hy (congrArg OnePoint.some (add_right_cancel (e.trans (zero_add v).symm)))
  have l : ({∞} : Set (SCat d)) ⊆ {OnePoint.some v}ᶜ := by
    rintro _ rfl
    exact OnePoint.infty_ne_coe _
  refine ⟨enlarge l c,send (shift v) h b,(TopCat.toSSet.map (shift v)).app (Opposite.op ⦋d⦌) s,
    ?_,enlarge_val l c,?_,?_⟩
  · intro t
    rw [P202.SingularChains.simplexEquiv_postcomp]
    change shift v (simplexEquiv _ _ s t) = _
    rw [hs,shift_some]
  · change push (shift v) d b.val = _
    rw [hb]
    exact P202.SingularChains.chainMap_single ℤ ℤ _ _ _ _
  · refine (enlarge_eq l (shift_homology v c)).symm.trans ?_
    refine Eq.trans ?_ (send_eq (shift v) h he)
    apply congrArg cls
    apply Subtype.ext
    rw [enlarge_val]
    exact congrArg (push (shift v) d) hu.symm

end Translation



section Shuffle
open P202Specs.ShuffleModel P202Specs.AlexanderWhitney
open scoped TensorProduct

def ordered (k n : ℕ) : LatticePath k n :=
  ⟨(⟨fun i => ⟨min i.val k, by omega⟩, fun _ _ h => min_le_min_right k (Fin.le_def.mp h)⟩,
    ⟨fun i => ⟨i.val-k, by omega⟩, fun _ _ h => Nat.sub_le_sub_right (Fin.le_def.mp h) k⟩),
    fun i => by dsimp; omega⟩

theorem ordered_sign (k n : ℕ) : (ordered k n).sign = 1 := by
  have eq : (ordered k n).permutation = 1 := by
    ext i
    change ((ordered k n).stepLabel i).val = i.val
    simp only [LatticePath.stepLabel,LatticePath.horizontal,LatticePath.vertical,ordered,
      OrderHom.coe_mk,Fin.val_succ,Fin.val_castSucc]
    split <;> dsimp <;> omega
  simp [LatticePath.sign,eq]

theorem misses_last (s : LatticePath k n) (hs : s ≠ ordered k n)
    (j : Fin (k+1)) :
    s.horizontal ⟨0+j.val,by omega⟩ ≠ Fin.last k := by
  intro h
  apply hs
  let l : Fin (k+n+1) := ⟨0+j.val,by omega⟩
  have hl : (s.horizontal l).val = k := congrArg Fin.val h
  have hv := s.rank l
  have hl' : l.val ≤ k := by dsimp [l]; omega
  have eq (i : Fin (k+n+1)) : (s.horizontal i).val = min i.val k ∧
      (s.vertical i).val = i.val-k := by
    have hi := s.rank i
    rcases le_total i l with a | a
    · have hv' : (s.vertical i).val ≤ (s.vertical l).val := s.vertical.monotone a
      omega
    · have hh' : (s.horizontal l).val ≤ (s.horizontal i).val := s.horizontal.monotone a
      omega
  exact Subtype.ext (Prod.ext (DFunLike.ext _ _ fun i => Fin.ext (eq i).1)
    (DFunLike.ext _ _ fun i => Fin.ext (eq i).2))

abbrev Δ (k : ℕ) := TopCat.of (P202Specs.ShuffleModel.StdSimplex k)
def taut (k : ℕ) : Simplex (Δ k) k := (simplexEquiv _ _).symm (ContinuousMap.id _)

def cellSimplex (F : productSpace (Δ k) (Δ n) ⟶ X) (s : LatticePath k n) :
    Simplex X (k+n) :=
  (TopCat.toSSet.map F).app (Opposite.op ⦋k+n⦌) (shuffleSimplex s (taut k) (taut n))

theorem cell_interval (F : productSpace (Δ k) (Δ n) ⟶ X) (s : LatticePath k n)
    (i p : ℕ) (h : i+p ≤ k+n) (t : P202Specs.ShuffleModel.StdSimplex p) :
    simplexEquiv X p (interval (cellSimplex F s) i p h) t =
    F (t.map (fun j => s.horizontal ⟨i+j.val,by omega⟩),
       t.map (fun j => s.vertical ⟨i+j.val,by omega⟩)) := by
  let f := fun j : Fin (p+1) => (⟨i+j.val,by omega⟩ : Fin (k+n+1))
  change simplexEquiv X (k+n) (cellSimplex F s) (t.map f) = _
  unfold cellSimplex
  rw [P202.SingularChains.simplexEquiv_postcomp]
  simp [shuffleSimplex,taut,parametrization,Convexity.StdSimplex.map_map,f]

theorem front_ordered (F : productSpace (Δ k) (Δ n) ⟶ X)
    (t : P202Specs.ShuffleModel.StdSimplex k) :
    simplexEquiv X k (interval (cellSimplex F (ordered k n)) 0 k (by omega)) t =
      F (t,Convexity.StdSimplex.single 0) := by
  rw [cell_interval]
  have e : (fun j : Fin (k+1) => (ordered k n).horizontal ⟨0+j.val,by omega⟩) = _root_.id := by
    funext j
    apply Fin.ext
    change min (0+j.val) k = j.val
    omega
  have e' : (fun j : Fin (k+1) => (ordered k n).vertical ⟨0+j.val,by omega⟩) =
      fun _ => 0 := by
    funext j
    apply Fin.ext
    change 0+j.val-k = 0
    omega
  rw [e,e',Convexity.StdSimplex.map_id,Convexity.StdSimplex.map_const]

theorem back_ordered (F : productSpace (Δ k) (Δ n) ⟶ X)
    (t : P202Specs.ShuffleModel.StdSimplex n) :
    simplexEquiv X n (interval (cellSimplex F (ordered k n)) k n le_rfl) t =
      F (Convexity.StdSimplex.single (Fin.last k),t) := by
  rw [cell_interval]
  have e : (fun j : Fin (n+1) => (ordered k n).horizontal ⟨k+j.val,by omega⟩) =
      fun _ => Fin.last k := by
    funext j
    apply Fin.ext
    change min (k+j.val) k = k
    omega
  have e' : (fun j : Fin (n+1) => (ordered k n).vertical ⟨k+j.val,by omega⟩) = _root_.id := by
    funext j
    apply Fin.ext
    change k+j.val-k = j.val
    omega
  rw [e,e',Convexity.StdSimplex.map_id,Convexity.StdSimplex.map_const]


def boxChain (F : productSpace (Δ k) (Δ n) ⟶ X) : Chains ℤ X (k+n) :=
  push F (k+n) (shuffleComponent ℤ (Δ k) (Δ n) k n
    (Finsupp.single (taut k) 1 ⊗ₜ[ℤ] Finsupp.single (taut n) 1))

theorem box_formula (F : productSpace (Δ k) (Δ n) ⟶ X) :
    boxChain F = ∑ s : LatticePath k n, s.sign • Finsupp.single (cellSimplex F s) 1 := by
  unfold boxChain
  rw [P202.ShuffleChains.component_formula, one_mul, one_smul, map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_zsmul]
  exact congrArg (fun y => s.sign • y) (P202.SingularChains.chainMap_single ℤ ℤ F _ _ 1)

theorem simple_cap (a : Cochain ℤ X k) (s : Simplex X (k+n)) :
    integerCap k n a (Finsupp.single s 1) =
      Finsupp.single (interval s k n le_rfl) (a (Finsupp.single (interval s 0 k (by omega)) 1)) := by
  simp [integerCap, Finsupp.llift_apply, Finsupp.lift_apply]

/-- The cap on the normal-first product sees only the path with all normal steps first. -/
theorem box_cap (F : productSpace (Δ k) (Δ n) ⟶ X) (D : Set X)
    (a : Cochain ℤ X k) (ha : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (hF : ∀ t : P202Specs.ShuffleModel.StdSimplex k, t.weights (Fin.last k) = 0 →
      ∀ u, F (t,u) ∈ D) :
    integerCap k n a (boxChain F) =
      Finsupp.single (interval (cellSimplex F (ordered k n)) k n le_rfl)
        (a (Finsupp.single (interval (cellSimplex F (ordered k n)) 0 k (by omega)) 1)) := by
  rw [box_formula,map_sum,Finset.sum_eq_single (ordered k n)]
  · rw [ordered_sign,one_smul,simple_cap]
  · intro s _ hs
    have hz : inside D (interval (cellSimplex F s) 0 k (by omega)) := by
      intro t
      rw [cell_interval]
      apply hF
      exact Finsupp.mapDomain_of_notMem_range t.weights (Fin.last k)
        (fun ⟨j,hj⟩ => misses_last s hs j hj)
    rw [map_zsmul,simple_cap,ha _ hz,Finsupp.single_zero,smul_zero]
  · simp

theorem box_project (F : productSpace (Δ k) (Δ n) ⟶ X) (D : Set X)
    (g : X ⟶ Y) (π : X ⟶ Z) (a : Cochain ℤ Y k)
    (ha : ∀ s, inside D s → (a.comp (push g k)) (Finsupp.single s 1) = 0)
    (hF : ∀ t : P202Specs.ShuffleModel.StdSimplex k, t.weights (Fin.last k) = 0 →
      ∀ u, F (t,u) ∈ D)
    (s : Simplex Z n) (hs : ∀ t u, π (F (t,u)) = simplexEquiv _ _ s u)
    (v : Simplex Y k)
    (hv : ∀ t, g (F (t,Convexity.StdSimplex.single 0)) = simplexEquiv _ _ v t) :
    push π n (integerCap k n (a.comp (push g k)) (boxChain F)) =
      Finsupp.single s (a (Finsupp.single v 1)) := by
  rw [box_cap F D _ ha hF]
  let z := cellSimplex F (ordered k n)
  have hf : (TopCat.toSSet.map g).app (Opposite.op ⦋k⦌) (interval z 0 k (by omega)) = v := by
    apply (simplexEquiv _ _).injective
    ext t
    rw [P202.SingularChains.simplexEquiv_postcomp]
    change g (simplexEquiv _ _ (interval z 0 k _) t) = _
    rw [front_ordered,hv]
  have hb : (TopCat.toSSet.map π).app (Opposite.op ⦋n⦌) (interval z k n le_rfl) = s := by
    apply (simplexEquiv _ _).injective
    ext t
    rw [P202.SingularChains.simplexEquiv_postcomp]
    change π (simplexEquiv _ _ (interval z k n _) t) = _
    rw [back_ordered,hs]
  unfold push
  erw [LinearMap.comp_apply,P202.SingularChains.chainMap_single,
    P202.SingularChains.chainMap_single,hf,hb]


open P202Specs.TransverseThomProduct

def rim (k : ℕ) : Set (Δ k) := {t | ∃ j, t.weights j = 0}

theorem taut_relative (k : ℕ) :
    IsRelativeCycle ℤ (Δ k) (rim k) k (Finsupp.single (taut k) 1) := by
  cases k with
  | zero => trivial
  | succ k =>
    change boundary ℤ ℤ (Δ (k+1)) k (Finsupp.single (taut (k+1)) 1) ∈
      (push (PDSpec.inclusion (rim (k+1))) k).range
    rw [P202.SingularChains.boundary_single]
    apply Submodule.sum_mem
    intro j _
    apply Submodule.smul_mem
    let s := face j (taut (k+1))
    have hs : inside (rim (k+1)) s := by
      intro t
      refine ⟨j,?_⟩
      unfold s
      rw [P202.SingularChains.simplexEquiv_face]
      change (simplexEquiv _ _ (taut _) (faceInclusion j t)).weights j = 0
      simp only [taut,Equiv.apply_symm_apply,ContinuousMap.id_apply,
        P202.SingularChains.faceInclusion_weights]
      exact Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨i,h⟩ => Fin.succAbove_ne j i h)
    let v := (simplexEquiv (TopCat.of (rim (k+1))) k).symm
      ⟨fun t => ⟨simplexEquiv _ _ s t,hs t⟩,(simplexEquiv _ _ s).continuous.subtype_mk _⟩
    refine ⟨Finsupp.single v 1,?_⟩
    unfold push
    erw [P202.SingularChains.chainMap_single]
    congr 1

theorem range_push {D : Set X} {E : Set Y} (f : X ⟶ Y) (h : Set.MapsTo f D E)
    (c : Chains ℤ X n) (hc : c ∈ (push (PDSpec.inclusion D) n).range) :
    push f n c ∈ (push (PDSpec.inclusion E) n).range := by
  let m : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨f,h⟩
  obtain ⟨u,rfl⟩ := hc
  refine ⟨push m.restrict n u,?_⟩
  exact (congrArg (fun t => t.f n u)
    (P202.SingularChains.chainMap_comp ℤ ℤ m.restrict (PDSpec.inclusion E)).symm).trans
      (congrArg (fun t => t.f n u)
        (P202.SingularChains.chainMap_comp ℤ ℤ (PDSpec.inclusion D) f))

theorem split_push {P Q : TwoSubspaces.{0}} (f : P.Map Q)
    (c : Chains ℤ P.space n) (hc : IsSumRelativeCycle ℤ P n c) :
    splitCycle Q n (push f.map n c) := by
  cases n with
  | zero => exact splitCycle_zero _ _
  | succ j =>
    apply (splitCycle_succ _ _).mpr
    rw [← push_boundary]
    change boundary ℤ ℤ P.space j c ∈ sumChains ℤ P j at hc
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp hc
    erw [← e,map_add]
    exact Submodule.add_mem_sup (range_push _ f.left _ hu) (range_push _ f.right _ hv)

theorem box_split (P : TwoSubspaces.{0}) (F : productSpace (Δ k) (Δ n) ⟶ P.space)
    (hl : ∀ t ∈ rim k, ∀ u, F (t,u) ∈ P.left)
    (hr : ∀ u ∈ rim n, ∀ t, F (t,u) ∈ P.right) :
    splitCycle P (k+n) (boxChain F) :=
  split_push (P := productSubspaces (Δ k) (Δ n) (rim k) (rim n))
    ⟨F,fun p h => hl p.1 h p.2,fun p h => hr p.2 h p.1⟩ _
    (P202.TransverseThomProduct.shuffleComponent_sumRelativeCycle ℤ _ _ _ _ _ _
      (taut_relative k) (taut_relative n))

theorem split_to_union (P : TwoSubspaces.{0}) (c : Chains ℤ P.space n)
    (hc : splitCycle P n c) : c ∈ cycles (X := P.space) (P.left ∪ P.right) n := by
  cases n with
  | zero => exact Submodule.mem_top
  | succ j =>
    apply proj_incl
    obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp ((splitCycle_succ P c).mp hc)
    erw [← e]
    have mono (A B : Set P.space) (h : A ⊆ B) (z : Chains ℤ P.space j)
        (hz : z ∈ (push (PDSpec.inclusion A) j).range) :
        z ∈ (push (PDSpec.inclusion B) j).range := by
      have h' := range_push (𝟙 P.space) (D := A) (E := B) h z hz
      rwa [show push (𝟙 P.space) j z = z from
        congrArg (fun t => t.f j z) (P202.SingularChains.chainMap_id ℤ ℤ P.space)] at h'
    exact Submodule.add_mem _ (mono _ _ Set.subset_union_left _ hu)
      (mono _ _ Set.subset_union_right _ hv)


theorem pull_vanish (g : X ⟶ Y) (D : Set Y) {a : Cochain ℤ Y k}
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0) :
    ∀ s, inside (X := X) (g ⁻¹' D) s →
      (a.comp (push g k)) (Finsupp.single s 1) = 0 := by
  intro s hs
  unfold push
  erw [LinearMap.comp_apply,P202.SingularChains.chainMap_single]
  apply hv
  intro t
  rw [P202.SingularChains.simplexEquiv_postcomp]
  exact hs t

theorem signed_box (P : TwoSubspaces.{0}) (F : productSpace (Δ k) (Δ n) ⟶ P.space)
    (hl : ∀ t ∈ rim k, ∀ u, F (t,u) ∈ P.left)
    (hr : ∀ u ∈ rim n, ∀ t, F (t,u) ∈ P.right)
    (h : d = k+n) (z : ℤ) :
    ∃ w : cycles (X := P.space) (P.left ∪ P.right) d, splitCycle P d w.val ∧
      (show Chains ℤ P.space (k+n) from h ▸ w.val) = z • boxChain F := by
  subst d
  have hw : splitCycle P (k+n) (z • boxChain F) := by
    have hF := box_split P F hl hr
    unfold splitCycle at *
    rw [map_zsmul,map_zsmul,hF]
    exact zsmul_zero _
  exact ⟨⟨_,split_to_union P _ hw⟩,hw,rfl⟩

theorem box_test (R : Representative n A) (h : R.b.ambient = k+n)
    (g : DCat R ⟶ TotalCat A R.b.extra) (π : DCat R ⟶ space R.M)
    (i : DCat R ⟶ SCat R.b.ambient)
    (c : cycles (X := SCat R.b.ambient) {∞} R.b.ambient)
    (hc : PositiveSphere c)
    (a : Cochain ℤ (TotalCat A R.b.extra) k) (ha : ThomCocycle A R.b.extra k a)
    (x : R.M) (e : cycles (X := space R.M) ({x}ᶜ) n)
    (F : productSpace (Δ k) (Δ n) ⟶ DCat R)
    (hl : ∀ t ∈ rim k, ∀ u, g (F (t,u)) ∈ away A R.b.extra)
    (hr : ∀ u ∈ rim n, ∀ t, π (F (t,u)) ≠ x)
    (s : Simplex (space R.M) n) (hs : ∀ t u, π (F (t,u)) = simplexEquiv _ _ s u)
    (v : Simplex (TotalCat A R.b.extra) k)
    (hv : ∀ t, g (F (t,Convexity.StdSimplex.single 0)) = simplexEquiv _ _ v t)
    (z m : ℤ) (hm : m = z * a (Finsupp.single v 1))
    (base : ∃ t : cycles (X := space R.M) ({x}ᶜ) n,
      t.val = Finsupp.single s m ∧ cls t = cls e)
    (ambient : ∀ (w : Chains ℤ (DCat R) R.b.ambient),
      (show Chains ℤ (DCat R) (k+n) from h ▸ w) = z • boxChain F →
      ∀ (q : cycles (X := SCat R.b.ambient) ({OnePoint.some (R.b.emb x)}ᶜ) R.b.ambient)
        (σ : Simplex (SCat R.b.ambient) R.b.ambient),
        (∀ t, simplexEquiv _ _ σ t = OnePoint.some (center _ t + R.b.emb x)) →
        q.val = Finsupp.single σ 1 →
        ∃ p : cycles (X := SCat R.b.ambient) ({OnePoint.some (R.b.emb x)}ᶜ) R.b.ambient,
          p.val = push i _ w ∧ cls q = cls p) :
    TestChain R h g π i c a x e := by
  obtain ⟨w,hw,hval⟩ := signed_box (localPairSet R g π x) F hl hr h z
  obtain ⟨p,q,σ,hσ,hp,hq,he⟩ := sphere_at hc (R.b.emb x)
  obtain ⟨p',hp',he'⟩ := ambient w.val hval q σ hσ hq
  obtain ⟨t,ht,hte⟩ := base
  refine ⟨w,p,p',t,hw,hp,hp',he.trans he',?_,hte⟩
  have eq := box_project F _ g π a (pull_vanish g _ ha.2.1)
    (fun y hy => hl y ⟨_,hy⟩) s hs v hv
  rw [ht]
  refine Eq.trans ?_ (congrArg (fun y : Chains ℤ (DCat R) (k+n) =>
    push π n (integerCap k n (a.comp (push g k)) y)) hval.symm)
  erw [map_zsmul,map_zsmul,eq,hm]
  exact (Finsupp.smul_single' z s _).symm


def tautCycle (k : ℕ) : cycles (X := Δ k) (rim k) k := by
  refine ⟨Finsupp.single (taut k) 1,?_⟩
  cases k with
  | zero => exact Submodule.mem_top
  | succ k => exact proj_incl (rim (k+1)) _ (taut_relative (k+1))

def simplexMap (s : Simplex X k) : Δ k ⟶ X :=
  TopCat.ofHom (simplexEquiv _ _ s)

theorem push_taut (s : Simplex X k) :
    push (simplexMap s) k (tautCycle k).val = Finsupp.single s 1 := by
  change push (simplexMap s) k (Finsupp.single (taut k) 1) = _
  unfold push
  erw [P202.SingularChains.chainMap_single]
  apply congrArg (fun v => Finsupp.single v (1 : ℤ))
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  simp [taut,simplexMap]

theorem homotopy_class {D : Set X} {E : Set Y} {f g : X ⟶ Y}
    (hf : Set.MapsTo f D E) (hg : Set.MapsTo g D E)
    (H : TopCat.Homotopy f g) (h : ∀ t, ∀ x ∈ D, H (t,x) ∈ E)
    (c : cycles D n) : cls (send f hf c) = cls (send g hg c) := by
  let u : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨f,hf⟩
  let v : (⟨X,D⟩ : Pair) ⟶ (⟨Y,E⟩ : Pair) := ⟨g,hg⟩
  let J : P202Specs.PrismHomotopy.PairHomotopy u v := ⟨H,fun t x => h t x.val x.property⟩
  have he := (P202.PrismHomotopy.relativeHomology ℤ ℤ J n).1
  apply (class_compare _ _).mp
  rw [← class_push u c _ rfl, ← class_push v c _ rfl]
  exact congrArg (fun m => m ((OC D).homologyπ (n : ℤ) (liftCycle c))) he

theorem eval_class (D : Set X) {a : Cochain ℤ X k}
    (ha : P202Specs.CupProduct.delta ℤ X k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (c b : cycles D k) (he : cls c = cls b) : a c.val = a b.val := by
  obtain ⟨w,hw⟩ := (Submodule.Quotient.eq _).mp he
  obtain ⟨v,hv'⟩ := (ModuleCat.epi_iff_surjective
    ((projection (chainFunctor ℤ ℤ) ⟨X,D⟩).f (k+1))).mp inferInstance w
  change Singular.π X D (k+1) v = w at hv'
  change Singular.diff X D k w = Singular.π X D k (c.val-b.val) at hw
  have eq : Singular.π X D k (boundary ℤ ℤ X k v) = Singular.π X D k (c.val-b.val) := by
    rw [← hw,← hv']
    exact congrArg (fun f => f v) ((projection (chainFunctor ℤ ℤ) ⟨X,D⟩).comm (k+1) k).symm
  have hz : Singular.π X D k ((c.val-b.val) - chainBoundary ℤ X k v) = 0 := by
    rw [map_sub]
    exact sub_eq_zero.mpr eq.symm
  obtain ⟨u,hu⟩ := (ShortComplex.moduleCat_exact_iff _).mp
    (P202.RelativeSingularChains.sequence_shortExact (chainFunctor ℤ ℤ) ⟨X,D⟩ k).exact _ hz
  have van : a.comp (push (PDSpec.inclusion D) k) = 0 := by
    apply (Finsupp.basisSingleOne : Module.Basis _ ℤ (Chains ℤ (TopCat.of D) k)).ext
    intro s
    exact pull_vanish (PDSpec.inclusion D) D hv s (fun t => (simplexEquiv _ _ s t).property)
  have z : a ((c.val-b.val) - chainBoundary ℤ X k v) = 0 := by
    erw [← hu]
    exact LinearMap.congr_fun van u
  have hc : a (chainBoundary ℤ X k v) = 0 := LinearMap.congr_fun ha v
  rw [map_sub,map_sub,hc,sub_zero] at z
  exact sub_eq_zero.mp z

theorem eval_homotopic (D : Set X) {a : Cochain ℤ X k}
    (ha : P202Specs.CupProduct.delta ℤ X k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (s t : Simplex X k) (H : TopCat.Homotopy (simplexMap s) (simplexMap t))
    (h : ∀ r, ∀ x ∈ rim k, H (r,x) ∈ D) :
    a (Finsupp.single s 1) = a (Finsupp.single t 1) := by
  have hs : Set.MapsTo (simplexMap s) (rim k) D :=
    fun x hx => H.map_zero_left x ▸ h 0 x hx
  have ht : Set.MapsTo (simplexMap t) (rim k) D :=
    fun x hx => H.map_one_left x ▸ h 1 x hx
  rw [← push_taut s,← push_taut t]
  exact eval_class D ha hv _ _ (homotopy_class hs ht H h (tautCycle k))


theorem center_weights {t : P202Specs.ShuffleModel.StdSimplex n} (ht : center n t = 0)
    (i : Fin (n+1)) : t.weights i = 1 / ((n : ℝ)+1) := by
  have e (j : Fin n) : t.weights j.succ = 1 / ((n : ℝ)+1) :=
    sub_eq_zero.mp (congrFun ht j)
  refine Fin.cases ?_ e i
  have tot := t.total_of_fintype
  rw [Fin.sum_univ_succ] at tot
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at tot
  have hp : 0 < (n : ℝ) + 1 := by positivity
  field_simp at tot ⊢
  linarith

theorem rim_ne_zero {t : P202Specs.ShuffleModel.StdSimplex n} (ht : t ∈ rim n) :
    center n t ≠ 0 := by
  obtain ⟨i,hi⟩ := ht
  intro e
  rw [center_weights e] at hi
  exact (by positivity : (0 : ℝ) < 1 / ((n : ℝ)+1)).ne' hi

def dilate (o : P202Specs.ShuffleModel.StdSimplex n) (r : Time)
    (t : P202Specs.ShuffleModel.StdSimplex n) :=
  Convexity.convexCombPair (R := ℝ) (unitInterval.symm r) r
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) o t

theorem dilate_cont (o : P202Specs.ShuffleModel.StdSimplex n) :
    Continuous (fun p : Time × P202Specs.ShuffleModel.StdSimplex n => dilate o p.1 p.2) := by
  rw [(Convexity.StdSimplex.isEmbedding_toFun_comp_weights _ _).continuous_iff]
  unfold Function.comp dilate
  apply continuous_pi
  intro i
  simp only [unitInterval.coe_symm_eq, Convexity.StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have hc := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous
  exact (continuous_const.sub continuous_fst.subtype_val |>.mul continuous_const).add
    (continuous_fst.subtype_val.mul ((continuous_apply i).comp (hc.comp continuous_snd)))

theorem dilate_center {o : P202Specs.ShuffleModel.StdSimplex n} (ho : center n o = 0)
    (r : Time) (t : P202Specs.ShuffleModel.StdSimplex n) :
    center n (dilate o r t) = r.val • center n t := by
  funext i
  simp only [center,dilate,unitInterval.coe_symm_eq,Convexity.StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,center_weights ho]
  ring


set_option maxHeartbeats 150000 in
lemma positive_time (V : Set Time) (hv : IsOpen V) (h0 : (0 : Time) ∈ V) :
    ∃ r ∈ V, 0 < r.val := by
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hv 0 h0
  let r : Time := ⟨min (ε/2) 1,⟨by positivity,min_le_right _ _⟩⟩
  have hp : 0 < r.val := by dsimp [r]; positivity
  refine ⟨r,he ?_,hp⟩
  change dist r.val (0 : ℝ) < ε
  rw [Real.dist_eq,sub_zero,abs_of_pos hp]
  exact lt_of_le_of_lt (min_le_left (ε/2) 1) (by linarith)

set_option maxHeartbeats 150000 in
lemma small_parameter {B : Type} [TopologicalSpace B] [CompactSpace B]
    (G : Time × B → B) (hg : Continuous G) (U : Set B) (hu : IsOpen U)
    (h0 : ∀ t, G (0,t) ∈ U) : ∃ r : Time, 0 < r.val ∧ ∀ t, G (r,t) ∈ U := by
  have sub : ({0} : Set Time) ×ˢ (Set.univ : Set B) ⊆ G ⁻¹' U := by
    rintro ⟨r,t⟩ ⟨hr,_⟩
    change r = 0 at hr
    subst r
    exact h0 t
  obtain ⟨V,W,hv,_,hz,hw,h⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ
    (hu.preimage hg) sub
  obtain ⟨r,hr,hp⟩ := positive_time V hv (hz (Set.mem_singleton 0))
  exact ⟨r,hp,fun t => h (show (r,t) ∈ V ×ˢ W from ⟨hr,hw (Set.mem_univ _)⟩)⟩

set_option maxHeartbeats 150000 in
theorem small_scale (o : P202Specs.ShuffleModel.StdSimplex n)
    (U : Set (P202Specs.ShuffleModel.StdSimplex n)) (hu : IsOpen U) (ho : o ∈ U) :
    ∃ r : Time, 0 < r.val ∧ ∀ t, dilate o r t ∈ U := by
  refine small_parameter _ (dilate_cont o) U hu ?_
  intro t
  change dilate o 0 t ∈ U
  have hz : dilate o 0 t = o := by
    apply Convexity.StdSimplex.ext
    simp [dilate]
  rw [hz]
  exact ho


def scalePath (r u : Time) : Time :=
  ⟨r.val + (1-r.val)*u.val, by
    constructor
    · exact add_nonneg r.property.1 (mul_nonneg (sub_nonneg.mpr r.property.2) u.property.1)
    · nlinarith [r.property.2,u.property.2]⟩


theorem single_class {s t : Simplex X n} (x : X) (m : ℤ)
    (e : cycles (X := X) ({x}ᶜ) n) (he : e.val = Finsupp.single s m)
    (H : TopCat.Homotopy (simplexMap t) (simplexMap s))
    (ha : ∀ u, ∀ y ∈ rim n, H (u,y) ∈ ({x}ᶜ : Set X)) :
    ∃ e' : cycles (X := X) ({x}ᶜ) n, e'.val = Finsupp.single t m ∧ cls e' = cls e := by
  have hm : Set.MapsTo (simplexMap t) (rim n) ({x}ᶜ) :=
    fun y hy => H.map_zero_left y ▸ ha 0 y hy
  have hm' : Set.MapsTo (simplexMap s) (rim n) ({x}ᶜ) :=
    fun y hy => H.map_one_left y ▸ ha 1 y hy
  have push_eq (v : Simplex X n) (hv : Set.MapsTo (simplexMap v) (rim n) ({x}ᶜ)) :
      (send (simplexMap v) hv (m • tautCycle n)).val = Finsupp.single v m := by
    change push (simplexMap v) n (m • (tautCycle n).val) = _
    erw [map_zsmul,push_taut,Finsupp.smul_single_one]
  refine ⟨send (simplexMap t) hm (m • tautCycle n),push_eq t hm,?_⟩
  refine (homotopy_class hm hm' H ha (m • tautCycle n)).trans ?_
  exact congrArg cls (Subtype.ext ((push_eq s hm').trans he.symm))

set_option maxHeartbeats 140000 in
theorem dilate_hom (s s' : Simplex X n) (o : P202Specs.ShuffleModel.StdSimplex n)
    (r : Time) (hs' : ∀ t, simplexEquiv X n s' t = simplexEquiv X n s (dilate o r t)) :
    ∃ H : TopCat.Homotopy (simplexMap s') (simplexMap s),
      ∀ u y, H (u,y) = simplexEquiv X n s (dilate o (scalePath r u) y) := by
  let f := simplexEquiv X n s
  have pathCont : Continuous (scalePath r) := by unfold scalePath; fun_prop
  let a : Time × P202Specs.ShuffleModel.StdSimplex n → Time × P202Specs.ShuffleModel.StdSimplex n := fun p => (scalePath r p.1,p.2)
  have ca : Continuous a := (pathCont.comp continuous_fst).prodMk continuous_snd
  have cb := (dilate_cont o).comp ca
  have hc := f.continuous.comp cb
  refine ⟨⟨⟨_,hc⟩,?_,?_⟩,fun _ _ => rfl⟩
  · intro t
    change f (dilate o (scalePath r 0) t) = simplexEquiv X n s' t
    rw [hs',show scalePath r 0 = r by apply Subtype.ext; simp [scalePath]]
  · intro t
    change f (dilate o (scalePath r 1) t) = f t
    rw [show scalePath r 1 = 1 by apply Subtype.ext; simp [scalePath]]
    apply congrArg f
    apply Convexity.StdSimplex.ext
    simp [dilate]

set_option maxHeartbeats 160000 in
theorem shrink_base (s : Simplex X n) (x : X) (o : P202Specs.ShuffleModel.StdSimplex n)
    (ho : center n o = 0) (hx : simplexEquiv X n s o = x)
    (hx' : ∀ t, simplexEquiv X n s t = x → center n t = 0)
    (U : Set X) (hu : IsOpen U) (hU : x ∈ U)
    (m : ℤ) (e : cycles (X := X) ({x}ᶜ) n) (he : e.val = Finsupp.single s m) :
    ∃ (r : Time) (s' : Simplex X n) (e' : cycles (X := X) ({x}ᶜ) n),
      0 < r.val ∧ (∀ t, simplexEquiv X n s' t = simplexEquiv X n s (dilate o r t)) ∧
      (∀ t, simplexEquiv X n s' t ∈ U) ∧
      (∀ t ∈ rim n, simplexEquiv X n s' t ≠ x) ∧
      e'.val = Finsupp.single s' m ∧ cls e' = cls e := by
  let f := simplexEquiv X n s
  obtain ⟨r,hr,hsmall⟩ := small_scale o (f ⁻¹' U) (hu.preimage f.continuous)
    (by change simplexEquiv X n s o ∈ U; rw [hx]; exact hU)
  let a : P202Specs.ShuffleModel.StdSimplex n → Time × P202Specs.ShuffleModel.StdSimplex n := fun t => (r,t)
  have ca : Continuous a := continuous_const.prodMk continuous_id
  have hd := (dilate_cont o).comp ca
  let s' := (simplexEquiv X n).symm (f.comp ⟨dilate o r,hd⟩)
  have hs' (t) : simplexEquiv X n s' t = f (dilate o r t) := by simp [s']
  have avoid (b : Time) (hb : 0 < b.val) (t) (ht : t ∈ rim n) :
      f (dilate o b t) ≠ x := by
    intro h
    have h' := hx' (dilate o b t) h
    rw [dilate_center ho,smul_eq_zero] at h'
    exact rim_ne_zero ht (h'.resolve_left hb.ne')
  obtain ⟨H,hH⟩ := dilate_hom s s' o r hs'
  obtain ⟨e',he',heq⟩ := single_class x m e he H (by
    intro u t ht
    rw [hH]
    exact avoid (scalePath r u) (add_pos_of_pos_of_nonneg hr
      (mul_nonneg (sub_nonneg.mpr r.property.2) u.property.1)) t ht)
  refine ⟨r,s',e',hr,hs',?_,?_,he',heq⟩
  · intro t
    rw [hs']
    exact hsmall t
  · intro t ht
    rw [hs']
    exact avoid r hr t ht

end Shuffle
end IndexGeometry.TOP08.FixedFiberCap




noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical Simplicial
namespace IndexGeometry.TOP08.FixedFiberCap
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec LocalSpec
open P202Specs.CupProduct P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : TopCat.{0}} {k n d : ℕ} {A : Oriented X}

section Frame
open JointTopology
variable {B : Type} [TopologicalSpace B]

structure LocalFrame (P : PlaneBundle ℝ B) (x : B) (l : V k ≃ₗ[ℝ] P.Fiber x) where
  U : Set B
  isOpen : IsOpen U
  mem : x ∈ U
  lin : ∀ y : U, V k ≃ₗ[ℝ] P.Fiber y.val
  init : lin ⟨x,mem⟩ = l
  cont : Continuous (fun p : U × V k => P.point p.1.val (lin p.1 p.2))

lemma point_level (P : PlaneBundle ℝ B) (j : ℕ) (x : Level P.rank j) (v : (P.part j).E x) :
    P.point x.val ((Transport.atLevel P j x).symm v) = ⟨j,⟨x,v⟩⟩ := by
  obtain ⟨x,h⟩ := x
  subst j
  rfl

theorem make_frame (P : PlaneBundle ℝ B) (x : B) (l : V k ≃ₗ[ℝ] P.Fiber x) :
    Nonempty (LocalFrame P x l) := by
  let j := P.rank x
  let D := P.part j
  let a : Level P.rank j := ⟨x,rfl⟩
  let e := PlaneBundle.chart D a
  have ha : a ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  let U := Subtype.val '' e.baseSet
  have hu : IsOpen U := by
    have h : IsOpen (P.rank ⁻¹' ({j} : Set ℕ)) :=
      (isOpen_discrete ({j} : Set ℕ)).preimage P.rank.continuous
    exact h.isOpenMap_subtype_val _ e.open_baseSet
  have hx : x ∈ U := ⟨a,ha,rfl⟩
  have lev (y : U) : P.rank y.val = j := by
    obtain ⟨y,b,hb,rfl⟩ := y
    exact b.property
  let b : U → Level P.rank j := fun y => ⟨y.val,lev y⟩
  have hb (y : U) : b y ∈ e.baseSet := by
    obtain ⟨v,hv,he⟩ := y.property
    exact (show v = b y from Subtype.ext he) ▸ hv
  let l₀ := (l.trans (Transport.atLevel P j a)).trans
    (e.continuousLinearEquivAt ℝ a ha).toLinearEquiv
  let L (y : U) := ((e.continuousLinearEquivAt ℝ (b y) (hb y)).symm.toLinearEquiv).trans
    (Transport.atLevel P j (b y)).symm
  refine ⟨⟨U,hu,hx,fun y => l₀.trans (L y),?_,?_⟩⟩
  · apply LinearEquiv.ext
    intro v
    let T := Transport.atLevel P j a
    let w := e.continuousLinearEquivAt ℝ a ha
    change T.symm (w.symm (w (T (l v)))) = l v
    rw [w.symm_apply_apply,T.symm_apply_apply]
  · have cb : Continuous b := continuous_subtype_val.subtype_mk _
    have cl : Continuous l₀ := l₀.toLinearMap.continuous_of_finiteDimensional
    have ct : Continuous (fun p : U × V k => (b p.1,l₀ p.2)) :=
      (cb.comp continuous_fst).prodMk (cl.comp continuous_snd)
    have cs := e.continuousOn_symm.comp_continuous ct
      (fun p => ⟨hb p.1,Set.mem_univ _⟩)
    have cj := (Topology.IsEmbedding.sigmaMk («σ» := fun i => (P.part i).Total) (i := j)).continuous
    refine (cj.comp cs).congr ?_
    intro p
    exact (point_level P j (b p.1) ((e.continuousLinearEquivAt ℝ (b p.1) (hb p.1)).symm (l₀ p.2))).symm

end Frame


abbrev Sim (k : ℕ) := P202Specs.ShuffleModel.StdSimplex k

theorem center_continuous (k : ℕ) : Continuous (center k) := by
  have h := (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (k+1))).continuous
  exact continuous_pi fun i => ((continuous_apply i.succ).comp h).sub continuous_const

section Slices
variable (G : productSpace (Δ k) (Δ n) ⟶ Y)

def slice (u : Sim n) : Simplex Y k :=
  (simplexEquiv Y k).symm ⟨fun t => G (t,u),
    G.hom.continuous.comp (continuous_id.prodMk continuous_const)⟩

theorem slice_apply (u : Sim n) (t : Sim k) : simplexEquiv Y k (slice G u) t = G (t,u) := by
  simp [slice]

theorem slice_eval (D : Set Y) {a : Cochain ℤ Y k}
    (ha : P202Specs.CupProduct.delta ℤ Y k a = 0)
    (hv : ∀ s, inside D s → a (Finsupp.single s 1) = 0)
    (hG : ∀ t ∈ rim k, ∀ u, G (t,u) ∈ D) (u w : Sim n) :
    a (Finsupp.single (slice G u) 1) = a (Finsupp.single (slice G w) 1) := by
  let path := PathConnectedSpace.somePath u w
  let f : Time × Sim k → Sim k × Sim n := fun p => (p.2,path p.1)
  have cf : Continuous f := continuous_snd.prodMk (path.continuous.comp continuous_fst)
  have cg := G.hom.continuous.comp cf
  let H : TopCat.Homotopy (simplexMap (slice G u)) (simplexMap (slice G w)) :=
    ⟨⟨_,cg⟩,fun t => by
      change G (t,path 0) = simplexEquiv Y k (slice G u) t
      rw [path.source,slice_apply],fun t => by
      change G (t,path 1) = simplexEquiv Y k (slice G w) t
      rw [path.target,slice_apply]⟩
  exact eval_homotopic D ha hv _ _ H (fun r t ht => hG t ht (path r))
end Slices

abbrev pull (R : Representative n A) := (stabilized A R.b.extra).pullback R.f

def normalCoords (R : Representative n A) (x : R.M)
    (hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k) :
    V k ≃ₗ[ℝ] (pull R).Fiber x :=
  ((blockFrame A R.b.extra (R.f x)).reindex
      (finSumFinEquiv.trans (finCongr hk))).equivFun.symm

section Charts
variable (R : Representative n A) (x : R.M)
  (hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k)
  (L : LocalFrame (pull R) x (normalCoords R x hk))
  (s : Simplex (space R.M) n) (hs : ∀ u, simplexEquiv _ _ s u ∈ L.U)

def boxMap : productSpace (Δ k) (Δ n) ⟶ DCat R :=
  let b : Sim n → L.U := fun u => ⟨simplexEquiv _ _ s u,hs u⟩
  have cb : Continuous b := (simplexEquiv _ _ s).continuous.subtype_mk _
  let f : Sim k × Sim n → L.U × V k := fun p => (b p.2,center k p.1)
  have cf : Continuous f := (cb.comp continuous_snd).prodMk ((center_continuous k).comp continuous_fst)
  TopCat.ofHom ⟨_,L.cont.comp cf⟩

theorem boxMap_proj (π : DCat R ⟶ space R.M) (hp : ∀ p, π p = (pull R).proj p)
    (t : Sim k) (u : Sim n) :
    π (boxMap R x hk L s hs (t,u)) = simplexEquiv _ _ s u :=
  hp (boxMap R x hk L s hs (t,u))

theorem boxMap_away (g : DCat R ⟶ TotalCat A R.b.extra)
    (hg : ∀ p, g p = Thom.pullbackTotal (stabilized A R.b.extra) R.f p)
    (t : Sim k) (ht : t ∈ rim k) (u : Sim n) :
    g (boxMap R x hk L s hs (t,u)) ∈ away A R.b.extra := by
  change boxMap R x hk L s hs (t,u) ∈ g ⁻¹' away A R.b.extra
  rw [off_zero R g hg]
  rintro ⟨y,hy⟩
  have hz := congrArg (fun p => (pull R).vector p = 0) hy
  have he : L.lin ⟨simplexEquiv _ _ s u,hs u⟩ (center k t) = 0 := hz.mp rfl
  exact rim_ne_zero ht ((map_eq_zero_iff _ (L.lin _).injective).mp he)


theorem boxMap_center (g : DCat R ⟶ TotalCat A R.b.extra)
    (hg : ∀ p, g p = Thom.pullbackTotal (stabilized A R.b.extra) R.f p)
    (t : Sim k) (o : Sim n) (ho : simplexEquiv _ _ s o = x) :
    g (boxMap R x hk L s hs (t,o)) =
      (stabilized A R.b.extra).point (R.f x) (normalCoords R x hk (center k t)) := by
  have eq : (⟨simplexEquiv _ _ s o,hs o⟩ : L.U) = ⟨x,L.mem⟩ := Subtype.ext ho
  let p : L.U → DCat R := fun y => (pull R).point y.val (L.lin y (center k t))
  change g (p ⟨simplexEquiv _ _ s o,hs o⟩) = _
  rw [eq,hg]
  unfold p
  rw [L.init]
  rfl

theorem boxMap_eval (g : DCat R ⟶ TotalCat A R.b.extra)
    (hg : ∀ p, g p = Thom.pullbackTotal (stabilized A R.b.extra) R.f p)
    (a : Cochain ℤ (TotalCat A R.b.extra) k) (ha : ThomCocycle A R.b.extra k a)
    (o : Sim n) (ho : simplexEquiv _ _ s o = x) :
    (a (Finsupp.single (slice (boxMap R x hk L s hs ≫ g) (Convexity.StdSimplex.single 0)) 1) : ℝ) =
      chartSign A (R.f x) := by
  obtain ⟨h,v,hv,he⟩ := ha.2.2 (R.f x)
  let b := (blockFrame A R.b.extra (R.f x)).reindex (finSumFinEquiv.trans (finCongr h))
  let G := boxMap R x hk L s hs ≫ g
  have e : slice G o = v := by
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro t
    rw [slice_apply,hv]
    refine (boxMap_center R x hk L s hs g hg t o ho).trans ?_
    exact congrArg ((stabilized A R.b.extra).point (R.f x)) (b.equivFun_symm_apply _)
  have heq := slice_eval G _ ha.1 ha.2.1 (boxMap_away R x hk L s hs g hg)
    (Convexity.StdSimplex.single 0) o
  rw [e] at heq
  exact (congrArg Int.cast heq).trans he
end Charts




def signZ (v : ℝ) : ℤ := if 0 < v then 1 else -1

theorem signZ_cast (v : ℝ) : (signZ v : ℝ) = polarity v := by
  unfold signZ polarity
  split <;> norm_num

theorem dilate_fix (o : Sim n) (ho : center n o = 0) (r : Time) : dilate o r o = o := by
  have he : center n (dilate o r o) = 0 := by rw [dilate_center ho,ho,smul_zero]
  apply Convexity.StdSimplex.ext
  ext j
  rw [center_weights he,center_weights ho]

/-- Signed local comparison of a box against the translated standard simplex. -/
def BoxDegree (h : d = k+n) (v : V d)
    (G : productSpace (Δ k) (Δ n) ⟶ SCat d) (z : ℤ) : Prop :=
  ∀ (q : cycles (X := SCat d) ({OnePoint.some v}ᶜ) d)
    (σ : Simplex (SCat d) d),
    (∀ t, simplexEquiv _ _ σ t = OnePoint.some (center d t + v)) →
    q.val = Finsupp.single σ 1 →
    ∃ p : cycles (X := SCat d) ({OnePoint.some v}ᶜ) d,
      (show Chains ℤ (SCat d) (k+n) from h ▸ p.val) = z • boxChain G ∧ cls q = cls p

theorem signed_push (F : productSpace (Δ k) (Δ n) ⟶ X) (i : X ⟶ Y) (z : ℤ)
    (h : d = k+n) (w : Chains ℤ X d) (p : Chains ℤ Y d)
    (hw : (show Chains ℤ X (k+n) from h ▸ w) = z • boxChain F)
    (hp : (show Chains ℤ Y (k+n) from h ▸ p) = z • boxChain (F ≫ i)) :
    p = push i d w := by
  subst d
  dsimp only at hw hp
  rw [hw,hp,map_zsmul]
  unfold boxChain
  apply congrArg (fun t : Chains ℤ Y (k+n) => z • t)
  have eq (c : Chains ℤ (productSpace (Δ k) (Δ n)) (k+n)) :
      push (F ≫ i) (k+n) c = push i (k+n) (push F (k+n) c) :=
    congrArg (fun f => f.f (k+n) c) (P202.SingularChains.chainMap_comp ℤ ℤ F i)
  exact eq _


def AmbientDegree : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n k : ℕ} (R : Representative n A), bd R.M = ∅ →
    ∀ r, 0 < r → Topology.IsOpenEmbedding (tube R r) →
    Even k → ∀ (h : R.b.ambient = k+n)
      (i : DCat R ⟶ SCat R.b.ambient), (∀ y, i y = OnePoint.some (tube R r y)) →
    ∀ (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x)
      (P : V R.b.ambient →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space R.M) n) (o : Sim n),
    0 < ρ →
    (∀ j, P (derivative R.M R.b.emb x (b j)) = Pi.single (Fin.cast R.dim j) 1) →
    center n o = 0 → simplexEquiv _ _ s o = x →
    (∀ t j, P (R.b.emb (simplexEquiv _ _ s t) - R.b.emb x) j = ρ * center n t j) →
    ∀ (hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k)
      (L : LocalFrame (pull R) x (normalCoords R x hk))
      (hs : ∀ u, simplexEquiv _ _ s u ∈ L.U),
    BoxDegree h (R.b.emb x) (boxMap R x hk L s hs ≫ i) (signZ (frameDet R x b))

theorem models_of_degree (deg : AmbientDegree) : LocalModels := by
  intro X _ fin A n k R hb r pos hr hk rank h g π i hg hπ hi c a hc ha
    x b P ρ s m hρ hm hP hx hs e he
  obtain ⟨o,ho⟩ := hx
  have key (t : Sim n) (ht : simplexEquiv _ _ s t = x) : center n t = 0 := by
    funext j
    have H := hs t j
    rw [ht,sub_self,map_zero] at H
    exact (mul_eq_zero.mp H.symm).resolve_left hρ.ne'
  have hz := key o ho
  obtain ⟨hsize,_⟩ := ha.2.2 (R.f x)
  obtain ⟨L⟩ := make_frame (pull R) x (normalCoords R x hsize)
  obtain ⟨u,s',e',hu,hf,hU,hne,he',hee⟩ :=
    shrink_base s x o hz ho key L.U L.isOpen L.mem m e he
  have ho' : simplexEquiv _ _ s' o = x := by rw [hf,dilate_fix _ hz,ho]
  have hs' (t : Sim n) (j : Fin n) :
      P (R.b.emb (simplexEquiv _ _ s' t) - R.b.emb x) j = (ρ * u.val) * center n t j := by
    rw [hf,hs,dilate_center hz,mul_assoc]
    rfl
  let F := boxMap R x hsize L s' hU
  let v := slice (F ≫ g) (Convexity.StdSimplex.single 0)
  let z := signZ (frameDet R x b)
  have hv : (a (Finsupp.single v 1) : ℝ) = chartSign A (R.f x) :=
    boxMap_eval R x hsize L s' hU g hg a ha o ho'
  have hsign : m = z * a (Finsupp.single v 1) := by
    apply Int.cast_injective (α := ℝ)
    unfold z
    rw [Int.cast_mul,signZ_cast,hv,hm,pow_mul,hk.neg_one_pow,one_pow,one_mul]
  have proj := boxMap_proj R x hsize L s' hU π hπ
  refine box_test R h g π i c hc a ha x e F (boxMap_away R x hsize L s' hU g hg)
    ?_ s' proj v (fun t => (slice_apply (F ≫ g) (Convexity.StdSimplex.single 0) t).symm) z m hsign ⟨e',he',hee⟩ ?_
  · intro y hy t
    change π (boxMap R x hsize L s' hU (t,y)) ≠ _
    rw [proj]
    exact hne y hy
  · intro w hw q σ hσ hq
    obtain ⟨p,hp,hep⟩ := deg R hb r pos hr hk h i hi x b P (ρ*u.val) s' o (mul_pos hρ hu)
      hP hz ho' hs' hsize L hU q σ hσ hq
    exact ⟨p,signed_push F i z h w p.val hw hp,hep⟩

theorem local_cap_of_degree (deg : AmbientDegree) : FixedFiberCapSpec.localCapType :=
  local_cap_of_models (models_of_degree deg)


end IndexGeometry.TOP08.FixedFiberCap


noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical Simplicial
namespace IndexGeometry.TOP08.FixedFiberCap
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec LocalSpec
open P202Specs.CupProduct P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : TopCat.{0}} {k n d : ℕ} {A : Oriented X}

namespace Degree
open Matrix
theorem single_zero {D : Set X} (s : Simplex X n) (h : inside D s) :
    Singular.π X D n (Finsupp.single s 1) = 0 := by
  let t := (simplexEquiv (TopCat.of D) n).symm
    ⟨fun y => ⟨simplexEquiv X n s y,h y⟩,(simplexEquiv X n s).continuous.subtype_mk _⟩
  apply proj_incl
  refine ⟨Finsupp.single t 1,?_⟩
  unfold push
  erw [P202.SingularChains.chainMap_single]
  congr 1

def vertices (f : Fin (k+1) → Fin (n+1)) : Simplex (Δ n) k :=
  (simplexEquiv _ _).symm ⟨_,Convexity.StdSimplex.continuous_map ℝ f⟩

theorem vertices_face (f : Fin (k+2) → Fin (n+1)) (j : Fin (k+2)) :
    face j (vertices f) = vertices (f ∘ j.succAbove) := by
  apply (simplexEquiv _ _).injective
  apply ContinuousMap.ext
  intro t
  rw [P202.SingularChains.simplexEquiv_face]
  simp only [vertices,Equiv.apply_symm_apply,ContinuousMap.comp_apply,ContinuousMap.coe_mk]
  apply Convexity.StdSimplex.ext
  simp only [Convexity.StdSimplex.weights_map,P202.SingularChains.faceInclusion_weights,
    Finsupp.mapDomain_comp]

def repeatZero (n : ℕ) (i : Fin (n+3)) : Fin (n+2) :=
  ⟨if i.val = 1 then 1 else if i.val = 2 then 0 else i.val-1, by split_ifs <;> omega⟩

def swapFirst (n : ℕ) := Equiv.swap (0 : Fin (n+2)) (0 : Fin (n+1)).succ

theorem first_face (n : ℕ) :
    repeatZero n ∘ (0 : Fin (n+3)).succAbove = swapFirst n := by
  funext j
  apply Fin.ext
  simp only [Function.comp_apply,Fin.succAbove_zero,repeatZero,swapFirst,Equiv.swap_apply_def,
    Fin.val_succ]
  split_ifs <;> simp_all only [Fin.ext_iff,Fin.val_zero,Fin.val_succ] <;> try omega
  all_goals contradiction

abbrev two (n : ℕ) : Fin (n+3) := ⟨2,by omega⟩

theorem third_face (n : ℕ) : repeatZero n ∘ (two n).succAbove = _root_.id := by
  funext j
  apply Fin.ext
  by_cases h : j.castSucc < two n
  · rw [Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ h]
    change j.val < 2 at h
    simp only [repeatZero,Fin.val_castSucc,id_eq]
    split_ifs <;> omega
  · rw [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h)]
    change ¬j.val < 2 at h
    simp only [repeatZero,Fin.val_succ,id_eq]
    split_ifs <;> omega

theorem missing (j : Fin (n+3)) (h0 : j ≠ 0) (h2 : j ≠ two n) :
    ∃ i, i ∉ Set.range (repeatZero n ∘ j.succAbove) := by
  refine ⟨repeatZero n j,?_⟩
  rintro ⟨l,e⟩
  have hn := Fin.succAbove_ne j l
  have h := congrArg Fin.val (show repeatZero n (j.succAbove l) = repeatZero n j from e)
  simp only [repeatZero] at h
  have hn' : (j.succAbove l).val ≠ j.val := fun e => hn (Fin.ext e)
  have hz : j.val ≠ 0 := fun e => h0 (Fin.ext e)
  have ht : j.val ≠ 2 := fun e => h2 (Fin.ext e)
  split_ifs at h <;> omega

def swapMap (n : ℕ) : Δ (n+1) ⟶ Δ (n+1) :=
  TopCat.ofHom ⟨_, Convexity.StdSimplex.continuous_map ℝ (swapFirst n)⟩

lemma swap_weights (t : Sim (n+1)) (j : Fin (n+2)) :
    (swapMap n t).weights (swapFirst n j) = t.weights j :=
  Finsupp.mapDomain_apply_of_injective (swapFirst n).injective t.weights j

lemma swap_rim (n : ℕ) : Set.MapsTo (swapMap n) (rim (n+1)) (rim (n+1)) := by
  rintro t ⟨j,hj⟩
  exact ⟨_,(swap_weights t j).trans hj⟩

theorem swap_chain (n : ℕ) :
    (send (swapMap n) (swap_rim n) (tautCycle (n+1))).val =
      Finsupp.single (vertices (swapFirst n)) 1 := by
  change push (swapMap n) _ (Finsupp.single _ 1) = _
  unfold push
  erw [P202.SingularChains.chainMap_single]
  apply congrArg (fun s => Finsupp.single s (1 : ℤ))
  apply (simplexEquiv _ _).injective
  rw [P202.SingularChains.simplexEquiv_postcomp]
  simp [taut,vertices,swapMap]


theorem swap_class (n : ℕ) : cls (send (swapMap n) (swap_rim n) (tautCycle (n+1))) =
    -cls (tautCycle (n+1)) := by
  let X := Δ (n+1)
  let B := rim (n+1)
  let s := vertices (repeatZero n)
  let c : Chains ℤ X (n+2) := Finsupp.single s 1
  rw [← map_neg]
  apply (Submodule.Quotient.eq _).mpr
  refine ⟨Singular.π X B _ c,?_⟩
  let π := Singular.π X B (n+1)
  have e : Singular.diff X B (n+1) (Singular.π X B _ c) =
      π (boundary ℤ ℤ X (n+1) c) := congrArg (fun t => t c)
      ((projection (chainFunctor ℤ ℤ) ⟨X,B⟩).comm (n+2) (n+1))
  change Singular.diff X B (n+1) _ =
    π ((send (swapMap n) (swap_rim n) (tautCycle (n+1))).val - -(tautCycle (n+1)).val)
  rw [e,swap_chain,sub_neg_eq_add,map_add]
  unfold c s
  rw [P202.SingularChains.boundary_single,map_sum]
  let f (j : Fin (n+3)) := π ((-1 : ℤ)^j.val • Finsupp.single (face j (vertices (repeatZero n))) 1)
  have h02 : (0 : Fin (n+3)) ≠ two n := by intro h; exact (by decide : (0:ℕ) ≠ 2) (congrArg Fin.val h)
  have red : ∑ j, f j = ∑ j ∈ ({0,two n} : Finset _), f j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    obtain ⟨i,hi⟩ := missing j hj.1 hj.2
    have hs : inside B (face j (vertices (repeatZero n))) := by
      intro t
      rw [vertices_face]
      refine ⟨i,?_⟩
      simp only [vertices,Equiv.apply_symm_apply,ContinuousMap.coe_mk]
      exact Finsupp.mapDomain_of_notMem_range _ _ hi
    unfold f
    rw [map_zsmul, single_zero _ hs]
    exact zsmul_zero _
  rw [red,Finset.sum_pair h02]
  have hid : vertices (_root_.id : Fin (n+2) → Fin (n+2)) = taut (n+1) := by
    apply (simplexEquiv _ _).injective
    apply ContinuousMap.ext
    intro t
    simp [vertices,taut]
  unfold f
  rw [vertices_face,vertices_face,first_face,third_face,hid]
  norm_num [two,tautCycle]


abbrev Eu (d : ℕ) := TopCat.of (V d)
abbrev punct (d : ℕ) : Set (Eu d) := ({(0 : V d)}ᶜ)
abbrev Cmap (d : ℕ) := Eu d ⟶ Eu d

def central (d : ℕ) : Δ d ⟶ Eu d := TopCat.ofHom ⟨_,center_continuous d⟩

theorem central_rim (d : ℕ) : Set.MapsTo (central d) (rim d) (punct d) :=
  fun _ ht => rim_ne_zero ht

def gen (d : ℕ) : cycles (X := Eu d) (punct d) d :=
  send (central d) (central_rim d) (tautCycle d)

def Acts (f : Cmap d) (z : ℤ) : Prop :=
  ∃ h : Set.MapsTo f (punct d) (punct d),
    cls (send f h (gen d)) = z • cls (gen d)

theorem acts_id (d : ℕ) : Acts (𝟙 (Eu d)) 1 := by
  refine ⟨fun _ h => h,?_⟩
  rw [one_smul]
  apply congrArg cls
  exact Subtype.ext (congrArg (fun m => m.f d (gen d).val)
    (P202.SingularChains.chainMap_id ℤ ℤ (Eu d)))

theorem send_comp {D : Set X} {E : Set Y} {B : Set Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : Set.MapsTo f D E) (hg : Set.MapsTo g E B) (c : cycles D n) :
    send (f ≫ g) (show Set.MapsTo (f ≫ g) D B from hg.comp hf) c =
      send g hg (send f hf c) :=
  Subtype.ext (congrArg (fun m => m.f n c.val) (P202.SingularChains.chainMap_comp ℤ ℤ f g))

theorem send_scalar {D : Set X} {E : Set Y} (f : X ⟶ Y) (hf : Set.MapsTo f D E)
    (z : ℤ) (c : cycles D n) : send f hf (z • c) = z • send f hf c :=
  Subtype.ext (map_zsmul (push f n) z c.val)

theorem acts_mul {f g : Cmap d} {u v : ℤ} (hf : Acts f u) (hg : Acts g v) :
    Acts (g ≫ f) (u*v) := by
  obtain ⟨pf,ef⟩ := hf
  obtain ⟨pg,eg⟩ := hg
  refine ⟨pf.comp pg,?_⟩
  rw [send_comp g f pg pf]
  rw [← map_zsmul] at eg
  rw [send_eq f pf eg,send_scalar]
  refine (map_zsmul (nullCycles (X := Eu d) (punct d) d).mkQ v _).trans ?_
  change v • cls (send f pf (gen d)) = _
  rw [ef,smul_smul,mul_comm v u]

theorem homotopy_acts {f g : Cmap d} {z : ℤ} (hf : Acts f z)
    (H : Time × V d → V d) (hc : Continuous H)
    (h0 : ∀ x, H (0,x) = f x) (h1 : ∀ x, H (1,x) = g x)
    (hp : ∀ t x, H (t,x) = 0 → x = 0) : Acts g z := by
  obtain ⟨pf,ef⟩ := hf
  have pg : Set.MapsTo g (punct d) (punct d) :=
    fun x hx h => hx (hp 1 x ((h1 x).trans h))
  let h : TopCat.Homotopy f g := ⟨⟨H,hc⟩,h0,h1⟩
  exact ⟨pg,(homotopy_class pf pg h (fun t x hx hz => hx (hp t x hz)) _).symm.trans ef⟩


def flipPair (n : ℕ) : Cmap (n+1) :=
  TopCat.ofHom ⟨fun x : V (n+1) => Function.update x 0 (-(∑ j, x j)),by fun_prop⟩

lemma flipPair_eq (n : ℕ) : central (n+1) ≫ flipPair n = swapMap n ≫ central (n+1) := by
  apply ConcreteCategory.hom_ext
  intro t
  change Function.update (center (n+1) t) 0 (-(∑ j, center (n+1) t j)) =
    center (n+1) (swapMap n t)
  funext i
  by_cases hi : i = 0
  · subst i
    rw [Function.update_self]
    have hw := swap_weights t 0
    rw [show swapFirst n 0 = (0 : Fin (n+1)).succ from Equiv.swap_apply_left _ _] at hw
    have h := t.total_of_fintype
    rw [Fin.sum_univ_succ] at h
    simp only [center,hw,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show ∑ j : Fin (n+1), t.weights j.succ = 1-t.weights 0 by linarith]
    have hp : 0 < ((n+1 : ℕ) : ℝ) + 1 := by positivity
    field_simp
    ring
  · rw [Function.update_of_ne hi]
    have he := swap_weights t i.succ
    rw [show swapFirst n i.succ = i.succ from
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (mt (fun e => Fin.succ_injective _ e) hi)] at he
    exact congrArg (fun x => x - 1 / (((n+1 : ℕ) : ℝ)+1)) he.symm

theorem flipPair_acts (n : ℕ) : Acts (flipPair n) (-1) := by
  have p : Set.MapsTo (flipPair n) (punct (n+1)) (punct (n+1)) := by
    intro x hx h
    change Function.update x 0 (-(∑ j, x j)) = (0 : V (n+1)) at h
    have oth (j : Fin (n+1)) (hj : j ≠ 0) : x j = 0 := by
      simpa [Function.update_of_ne hj] using congrFun h j
    apply hx
    funext j
    by_cases hj : j = 0
    · subst j
      have hh := congrFun h 0
      rwa [Function.update_self, Finset.sum_eq_single 0 (fun i _ hi => oth i hi)
        (by simp), Pi.zero_apply,neg_eq_zero] at hh
    exact oth j hj
  refine ⟨p,?_⟩
  have hs := send_eq (central (n+1)) (central_rim _) (swap_class n)
  have h1 : send (flipPair n) p (gen (n+1)) =
      send (central (n+1)) (central_rim _) (send (swapMap n) (swap_rim _) (tautCycle _)) := by
    unfold gen
    rw [← send_comp,← send_comp]
    apply Subtype.ext
    change push (central (n+1) ≫ flipPair n) _ (tautCycle _).val = push (swapMap n ≫ central (n+1)) _ (tautCycle _).val
    rw [flipPair_eq]
  rw [h1,hs,neg_one_smul]
  exact (congrArg cls (show send (central (n+1)) (central_rim _) (-tautCycle _) =
    -gen (n+1) from Subtype.ext (map_neg (push (central (n+1)) _) _))).trans
      (map_neg (nullCycles (X := Eu (n+1)) (punct _) _).mkQ _)


/-- Only one output coordinate varies. On the corresponding axis both
endpoint maps have coefficients of the same strict sign. -/
theorem row_hom {f g : Cmap d} {z : ℤ} (hf : Acts f z) (i : Fin d)
    (other : ∀ x j, j ≠ i → f x j = x j ∧ g x j = x j)
    (a b : ℝ) (hab : (0 < a ∧ 0 < b) ∨ (a < 0 ∧ b < 0))
    (axis : ∀ x : V d, (∀ j, j ≠ i → x j = 0) → f x i = a*x i ∧ g x i = b*x i) :
    Acts g z := by
  let H : Time × V d → V d := fun p => (1-p.1.val) • f p.2 + p.1.val • g p.2
  have hc : Continuous H :=
    ((continuous_const.sub continuous_fst.subtype_val).smul
      (f.hom.continuous.comp continuous_snd)).add
      (continuous_fst.subtype_val.smul (g.hom.continuous.comp continuous_snd))
  apply homotopy_acts hf H hc (by simp [H]) (by simp [H])
  intro t x h
  have ho (j) (hj : j ≠ i) : x j = 0 := by
    have e := congrFun h j
    change (1-t.val)*f x j + t.val*g x j = 0 at e
    rw [(other x j hj).1,(other x j hj).2] at e
    linarith
  funext j
  by_cases hj : j = i
  · subst j
    have e := congrFun h i
    change (1-t.val)*f x i + t.val*g x i = 0 at e
    rw [(axis x ho).1,(axis x ho).2,← mul_assoc,← mul_assoc,← add_mul] at e
    have hn : (1-t.val)*a + t.val*b ≠ 0 := by
      rcases hab with ⟨ha,hb⟩|⟨ha,hb⟩
      · apply ne_of_gt
        rcases t.property.1.eq_or_lt with h|h
        · rw [← h]; simpa
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2) ha.le)
          (mul_pos h hb)
      · apply ne_of_lt
        rcases t.property.1.eq_or_lt with h|h
        · rw [← h]; simpa
        exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr t.property.2) ha.le) (mul_neg_of_pos_of_neg h hb)
    exact (mul_eq_zero.mp e).resolve_left hn
  exact ho j hj

def reflAt (i : Fin d) : Cmap d :=
  TopCat.ofHom ⟨fun x : V d => Function.update x i (-x i),by fun_prop⟩

theorem refl_first (n : ℕ) : Acts (reflAt (0 : Fin (n+1))) (-1) := by
  apply row_hom (flipPair_acts n) 0 _ (-1) (-1) (by norm_num)
  · intro x h
    change Function.update x 0 _ 0 = _ ∧ Function.update x 0 _ 0 = _
    simp [flipPair,reflAt,Finset.sum_eq_single 0 (fun j _ hj => h j hj) (by simp) (s := Finset.univ)]
  · intro x j hj
    exact ⟨Function.update_of_ne hj _ _,Function.update_of_ne hj _ _⟩

def bridge (i j : Fin d) : Cmap d :=
  TopCat.ofHom ⟨fun x : V d => Function.update x i (x i - 2*(x i + x j)),by fun_prop⟩

theorem bridge_iff (i j : Fin d) (h : i ≠ j) :
    Acts (bridge i j) (-1) ↔ Acts (reflAt i) (-1) := by
  have h1 (x : V d) (hx : ∀ l, l ≠ i → x l = 0) :
      bridge i j x i = -1*x i ∧ reflAt i x i = -1*x i := by
    simp [bridge,reflAt,hx _ h.symm]
    ring
  exact ⟨fun e => row_hom e i (fun _ _ hl =>
    ⟨Function.update_of_ne hl _ _,Function.update_of_ne hl _ _⟩) _ _ (by norm_num) h1,
    fun e => row_hom e i (fun _ _ hl =>
    ⟨Function.update_of_ne hl _ _,Function.update_of_ne hl _ _⟩) (-1) (-1)
    (by norm_num) (fun x hx => (h1 x hx).symm)⟩


theorem bridge_move (i j : Fin d) (h : i ≠ j) (ha : Acts (bridge i j) (-1)) :
    Acts (bridge j i) (-1) := by
  let H : Time × V d → V d := fun p =>
    Function.update (Function.update p.2 i (p.2 i - (1-p.1.val)*(2*(p.2 i+p.2 j))))
      j (p.2 j - p.1.val*(2*(p.2 i+p.2 j)))
  apply homotopy_acts ha H (by unfold H; fun_prop)
  · intro x
    funext l
    by_cases hl : l = j
    · subst l; simp [H,bridge,h.symm]
    simp [H,bridge,hl]
  · intro x
    simp [H,bridge,add_comm]
  intro t x hx
  have a := congrFun hx i
  have b := congrFun hx j
  simp [H,h] at a b
  have r : x i + x j = 0 := by linarith
  rw [r] at a b
  funext l
  by_cases hi : l = i
  · subst l; simpa using a
  by_cases hj : l = j
  · subst l; simpa using b
  simpa [H,hi,hj] using congrFun hx l

theorem refl_all (i : Fin d) : Acts (reflAt i) (-1) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    by_cases h : i = 0
    · subst i; exact refl_first m
    exact (bridge_iff i 0 h).mp
      (bridge_move 0 i (Ne.symm h) ((bridge_iff 0 i (Ne.symm h)).mpr (refl_first m)))



theorem sign_mul {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    signZ (a*b) = signZ a * signZ b := by
  rcases ha.lt_or_gt with h|h <;> rcases hb.lt_or_gt with g|g
  · simp [signZ,h.not_gt,g.not_gt,mul_pos_of_neg_of_neg h g]
  · simp [signZ,h.not_gt,g,(mul_neg_of_neg_of_pos h g).not_gt]
  · simp [signZ,h,g.not_gt,(mul_neg_of_pos_of_neg h g).not_gt]
  simp [signZ,h,g,mul_pos h g]

def mat (M : Matrix (Fin d) (Fin d) ℝ) : Cmap d :=
  TopCat.ofHom ⟨M.mulVecLin, M.mulVecLin.continuous_of_finiteDimensional⟩

theorem mat_apply (M : Matrix (Fin d) (Fin d) ℝ) (x : V d) :
    mat M x = M *ᵥ x := rfl

def scale (i : Fin d) (a : ℝ) : Cmap d :=
  TopCat.ofHom ⟨fun x : V d => Function.update x i (a*x i),by fun_prop⟩

theorem scale_acts (i : Fin d) (a : ℝ) (ha : a ≠ 0) : Acts (scale i a) (signZ a) := by
  rcases ha.lt_or_gt with h|h
  · rw [signZ,if_neg h.not_gt]
    apply row_hom (refl_all i) i _ (-1) a (Or.inr ⟨by norm_num,h⟩)
    · intros; simp [reflAt,scale]
    exact fun _ _ hj => ⟨Function.update_of_ne hj _ _,Function.update_of_ne hj _ _⟩
  rw [signZ,if_pos h]
  apply row_hom (acts_id d) i _ 1 a (Or.inl ⟨one_pos,h⟩)
  · intros; simp [scale]
  exact fun _ _ hj => ⟨rfl,Function.update_of_ne hj _ _⟩

theorem diag_acts (D : Fin d → ℝ) (hd : (diagonal D).det ≠ 0) :
    Acts (mat (diagonal D)) (signZ (diagonal D).det) := by
  rw [det_diagonal] at hd ⊢
  have hn := Finset.prod_ne_zero_iff.mp hd
  suffices ∀ s : Finset (Fin d), Acts (mat (diagonal fun j => if j ∈ s then D j else 1))
      (signZ (∏ j ∈ s, D j)) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have e : mat (1 : Matrix (Fin d) (Fin d) ℝ) = 𝟙 (Eu d) := by
      ext x : 1
      rw [mat_apply,one_mulVec]; rfl
    simpa [signZ,diagonal_one,e] using acts_id d
  | @insert i s hi ih =>
    have h := hn i (Finset.mem_univ _)
    rw [Finset.prod_insert hi,sign_mul h (Finset.prod_ne_zero_iff.mpr
      (fun j _ => hn j (Finset.mem_univ _)))]
    convert acts_mul (scale_acts i _ h) ih using 1
    ext x : 1
    funext l
    by_cases hl : l = i
    · subst l; simp [scale,mat,Matrix.mulVecLin_apply,mulVec_diagonal,hi]
    simp [scale,mat,Matrix.mulVecLin_apply,mulVec_diagonal,hl]

theorem transvection_acts (t : TransvectionStruct (Fin d) ℝ) :
    Acts (mat t.toMatrix) (signZ t.toMatrix.det) := by
  simp only [TransvectionStruct.det,signZ,one_pos,if_true]
  apply row_hom (acts_id d) t.i _ 1 1 (Or.inl ⟨one_pos,one_pos⟩)
  · intro x hx
    simp [mat,Matrix.mulVecLin_apply,TransvectionStruct.toMatrix,transvection,add_mulVec,single_mulVec_eq,
      hx _ t.hij.symm]
  intro x j hj
  simp [mat,Matrix.mulVecLin_apply,TransvectionStruct.toMatrix,transvection,add_mulVec,single_mulVec_eq,
    Pi.single_eq_of_ne hj]

theorem matrix_rule (M : Matrix (Fin d) (Fin d) ℝ) (h : M.det ≠ 0) :
    Acts (mat M) (signZ M.det) := by
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun N => Acts (mat N) (signZ N.det)) M h diag_acts transvection_acts ?_
  intro A B ha hb ea eb
  rw [det_mul,sign_mul ha hb,show mat (A*B) = mat B ≫ mat A by
    ext x : 1
    exact (mulVec_mulVec x A B).symm]
  exact acts_mul ea eb

end Degree
end IndexGeometry.TOP08.FixedFiberCap



noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical Simplicial
namespace IndexGeometry.TOP08.FixedFiberCap
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec LocalSpec
open P202Specs.CupProduct P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : TopCat.{0}} {k n d : ℕ} {A : Oriented X}

namespace Degree

open Matrix P202Specs.TransverseThomProduct
open P202Specs.RelativeCupProduct P202Specs.ShuffleModel

def translate (v : V d) : Eu d ⟶ SCat d :=
  TopCat.ofHom ⟨fun x : V d => OnePoint.some (x+v),
    OnePoint.continuous_coe.comp (continuous_id.add continuous_const)⟩

theorem translate_punct (v : V d) :
    Set.MapsTo (translate v) (punct d) ({OnePoint.some v}ᶜ) := by
  intro x hx h
  change OnePoint.some (x+v) = OnePoint.some v at h
  exact hx (add_right_cancel ((OnePoint.coe_eq_coe.mp h).trans (zero_add v).symm))

theorem translate_val (v : V d) (σ : Simplex (SCat d) d)
    (hs : ∀ t, simplexEquiv _ _ σ t = OnePoint.some (center d t + v)) :
    (send (translate v) (translate_punct v) (gen d)).val = Finsupp.single σ 1 := by
  unfold gen
  rw [← send_comp]
  have e : central d ≫ translate v = simplexMap σ := by
    ext t : 1
    exact (hs t).symm
  change push (central d ≫ translate v) _ _ = _
  rw [e,push_taut]

theorem linear_class (v : V d) (M : Matrix (Fin d) (Fin d) ℝ) (hm : M.det ≠ 0)
    (σ : Simplex (SCat d) d)
    (hs : ∀ t, simplexEquiv _ _ σ t = OnePoint.some (M *ᵥ center d t + v)) :
    ∃ c : cycles (X := SCat d) ({OnePoint.some v}ᶜ) d, c.val = Finsupp.single σ 1 ∧
    cls c = signZ M.det • cls (send (translate v) (translate_punct v) (gen d)) := by
  obtain ⟨p,h⟩ := matrix_rule M hm
  refine ⟨send (translate v) (translate_punct v) (send (mat M) p (gen d)),?_,?_⟩
  · unfold gen
    rw [← send_comp,← send_comp]
    have e : (central d ≫ mat M) ≫ translate v = simplexMap σ := by
      ext t : 1
      exact (hs t).symm
    change push ((central d ≫ mat M) ≫ translate v) _ _ = _
    rw [e,push_taut]
  rw [← map_zsmul] at h
  rw [send_eq _ (translate_punct v) h,send_scalar]
  exact map_zsmul (nullCycles (X := SCat d) ({OnePoint.some v}ᶜ) d).mkQ _ _

abbrev boxPair (k n : ℕ) := productSubspaces (Δ k) (Δ n) (rim k) (rim n)
abbrev walls (k n : ℕ) := (boxPair k n).left ∪ (boxPair k n).right

theorem box_cycle (k n : ℕ) (z : ℤ) :
    ∃ c : cycles (X := productSpace (Δ k) (Δ n)) (walls k n) (k+n),
      c.val = z • boxChain (𝟙 (productSpace (Δ k) (Δ n))) := by
  obtain ⟨c,_,hc⟩ := signed_box (boxPair k n) (𝟙 _) (fun _ h _ => h)
    (fun _ h _ => h) rfl z
  exact ⟨c,hc⟩

theorem box_homotopy {h : d = k+n} {v : V d} {z : ℤ}
    {F G : productSpace (Δ k) (Δ n) ⟶ SCat d}
    (H : TopCat.Homotopy F G)
    (hw : ∀ t, ∀ x ∈ walls k n, H (t,x) ≠ OnePoint.some v)
    (hf : BoxDegree h v F z) : BoxDegree h v G z := by
  subst d
  intro q σ hs hq
  obtain ⟨p,hp,e⟩ := hf q σ hs hq
  obtain ⟨c,hc⟩ := box_cycle k n z
  have f : Set.MapsTo F (walls k n) ({OnePoint.some v}ᶜ) := by
    intro x hx
    simpa using hw 0 x hx
  have g : Set.MapsTo G (walls k n) ({OnePoint.some v}ᶜ) := by
    intro x hx
    simpa using hw 1 x hx
  have eq (L : productSpace (Δ k) (Δ n) ⟶ SCat (k+n))
      (l : Set.MapsTo L (walls k n) ({OnePoint.some v}ᶜ)) :
      (send L l c).val = z • boxChain L := by
    exact (signed_push (𝟙 _) L z rfl c.val _ hc (by simp)).symm
  refine ⟨send G g c,eq G g,e.trans ?_⟩
  rw [show p = send F f c from Subtype.ext (hp.trans (eq F f).symm)]
  exact homotopy_class f g H hw c


theorem ordered_degree {h : d = k+n} (v : V d)
    (F : productSpace (Δ k) (Δ n) ⟶ SCat d)
    (hf : Set.MapsTo F (walls k n) ({OnePoint.some v}ᶜ))
    (M : Matrix (Fin d) (Fin d) ℝ) (hm : M.det ≠ 0)
    (hs : ∀ t, simplexEquiv _ _ (cellSimplex F (ordered k n)) t =
      OnePoint.some (M *ᵥ center d (h.symm ▸ t) + v))
    (ha : ∀ s, s ≠ ordered k n → inside (X := SCat d) ({OnePoint.some v}ᶜ) (cellSimplex F s)) :
    BoxDegree h v F (signZ M.det) := by
  subst d
  intro q σ hσ hq
  obtain ⟨c,hc,ec⟩ := linear_class v M hm _ hs
  obtain ⟨b,hb⟩ := box_cycle k n (signZ M.det)
  have ep : (send F hf b).val = signZ M.det • boxChain F :=
    (signed_push (𝟙 _) F _ rfl b.val _ hb (by simp)).symm
  refine ⟨send F hf b,ep,?_⟩
  have eq : q = send (translate v) (translate_punct v) (gen _) :=
    Subtype.ext (hq.trans (translate_val _ _ hσ).symm)
  have ez : signZ M.det * signZ M.det = 1 := by unfold signZ; split <;> norm_num
  calc
    cls q = cls (signZ M.det • c) := by
      rw [eq,show cls (signZ M.det • c) = signZ M.det • cls c from
        map_zsmul (nullCycles (X := SCat _) ({OnePoint.some v}ᶜ) _).mkQ _ _,ec,
        smul_smul,ez,one_smul]
    _ = cls (send F hf b) := by
      apply (Submodule.Quotient.eq _).mpr
      refine ⟨0,?_⟩
      change Singular.diff _ _ _ 0 = Singular.π _ _ _
        (signZ M.det • c.val - (send F hf b).val)
      rw [map_zero,hc,ep,map_sub,map_zsmul,map_zsmul,box_formula,map_sum,
        Finset.sum_eq_single (ordered k n)]
      · rw [ordered_sign,one_smul,sub_self]
      · intro i _ hi
        rw [map_zsmul,single_zero _ (ha _ hi)]
        exact zsmul_zero _
      simp

open P202.ShuffleTriangulation

theorem ordered_unique (s : LatticePath k n) (x y : Sim (k+n))
    (hx : ∀ i, 0 < x.weights i)
    (he : parametrization (ordered k n) x = parametrization s y) :
    s = ordered k n := by
  have e := same_barycentric_coordinates _ _ _ _ he
  subst y
  by_contra hn
  let l : Fin (k+n+1) := ⟨0+(Fin.last k).val,by simp⟩
  have ht := positive_weight_vertex_eq _ _ x he l (hx l)
  have a := congrArg (fun u => u.1 (Fin.last k)) ht
  have ho : (ordered k n).horizontal l = Fin.last k := by
    apply Fin.ext
    simp [ordered,LatticePath.horizontal,l]
  have hm : s.horizontal l ≠ Fin.last k := misses_last s hn (Fin.last k)
  simp [vertex,weights,Convexity.StdSimplex.weights_single,ho,Ne.symm hm] at a

theorem cell_apply (F : productSpace (Δ k) (Δ n) ⟶ X)
    (s : LatticePath k n) (t : Sim (k+n)) :
    simplexEquiv _ _ (cellSimplex F s) t = F (parametrization s t) := by
  unfold cellSimplex
  rw [P202.SingularChains.simplexEquiv_postcomp]
  simp [shuffleSimplex,taut,parametrization]

theorem other_cells (F : productSpace (Δ k) (Δ n) ⟶ SCat d)
    (v : V d) (x : Sim (k+n)) (hx : ∀ i, 0 < x.weights i)
    (hf : ∀ p, F p = OnePoint.some v → parametrization (ordered k n) x = p)
    (s : LatticePath k n) (hs : s ≠ ordered k n) :
    inside (X := SCat d) ({OnePoint.some v}ᶜ) (cellSimplex F s) := by
  intro t
  rw [cell_apply]
  exact fun e => hs (ordered_unique s x t hx (hf _ e))


open P202Specs.ShuffleTriangulation

def coords (k n : ℕ) (p : Sim k × Sim n) : V (k+n) :=
  standardProductCoordinates k n (weights p.1,weights p.2)

theorem affine_coord (s : LatticePath k n) (t : Sim (k+n)) (i : Fin (k+n)) :
    coords k n (parametrization s t) i =
      ∑ j, t.weights j * standardProductCoordinates k n (vertex s j) i := by
  unfold coords
  rw [ambient_barycentric]
  by_cases hi : i.val < k <;>
    simp [standardProductCoordinates,hi,Prod.fst_sum,Prod.snd_sum,Finset.sum_apply,weights]

theorem affine_diff (s : LatticePath k n) (t o : Sim (k+n)) (ho : center (k+n) o = 0) :
    coords k n (parametrization s t) - coords k n (parametrization s o) =
    standardOrientationMatrix s *ᵥ center (k+n) t := by
  funext i
  rw [Pi.sub_apply,affine_coord,affine_coord,← Finset.sum_sub_distrib]
  let u := fun j => standardProductCoordinates k n (vertex s j) i
  have hz : ∑ j, (t.weights j - o.weights j) * u 0 = 0 := by
    rw [← Finset.sum_mul,Finset.sum_sub_distrib,t.total_of_fintype,o.total_of_fintype]
    simp
  change (∑ j, (t.weights j * u j - o.weights j * u j)) = ∑ j : Fin (k+n), ((u j.succ - u 0) * center (k+n) t j)
  rw [← sub_zero (∑ j, (t.weights j * u j - o.weights j * u j)),← hz,
    ← Finset.sum_sub_distrib,Fin.sum_univ_succ]
  have eq : t.weights 0 * u 0 - o.weights 0 * u 0 - (t.weights 0 - o.weights 0) * u 0 = 0 := by ring
  rw [eq,zero_add]
  apply Finset.sum_congr rfl
  intro j _
  change _ = (u j.succ - u 0) * (t.weights j.succ - 1/(((k+n : ℕ) : ℝ)+1))
  rw [center_weights ho]
  ring



def mid (d : ℕ) : Sim d where
  weights := Finsupp.equivFunOnFinite.symm (fun _ => 1 / ((d : ℝ)+1))
  nonneg := by
    intro i
    change (0 : ℝ) ≤ 1 / ((d : ℝ)+1)
    positivity
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ _ : Fin (d+1), (1 : ℝ) / ((d : ℝ)+1)) = 1
    simp [Finset.sum_const,nsmul_eq_mul]
    field_simp

theorem mid_center (d : ℕ) : center d (mid d) = 0 := by
  funext i
  exact sub_self _

theorem mid_pos (d : ℕ) (i : Fin (d+1)) : 0 < (mid d).weights i := by
  rw [center_weights (mid_center d)]
  positivity

theorem sim_ext {x y : Sim d} (e : ∀ i : Fin d, x.weights i.succ = y.weights i.succ) :
    x = y := by
  apply Convexity.StdSimplex.ext
  apply Finsupp.ext
  intro i
  refine Fin.cases ?_ e i
  have a := x.total_of_fintype
  have b := y.total_of_fintype
  rw [Fin.sum_univ_succ] at a b
  simp_rw [e] at a
  exact add_right_cancel (a.trans b.symm)

theorem coords_inj (k n : ℕ) : Function.Injective (coords k n) := by
  intro p q e
  apply Prod.ext <;> apply sim_ext <;> intro i
  · simpa [Fin.succ,coords,standardProductCoordinates,weights] using congrFun e (Fin.castAdd n i)
  simpa [Fin.succ,coords,standardProductCoordinates,weights,Nat.not_lt.mpr (Nat.le_add_right k i.val)]
    using congrFun e (Fin.natAdd k i)

theorem coords_cont (k n : ℕ) : Continuous (coords k n) := by
  apply continuous_pi
  intro i
  unfold coords standardProductCoordinates
  by_cases h : i.val < k
  · simp only [dite_eq_left h]
    exact (continuous_apply _).comp
      ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.comp continuous_fst)
  simp only [dite_eq_right h]
  exact (continuous_apply _).comp
    ((Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous.comp continuous_snd)


theorem mid_map_pos {f : Fin (d+1) → Fin (n+1)} (i : Fin (n+1))
    (j : Fin (d+1)) (e : f j = i) : 0 < ((mid d).map f).weights i := by
  rw [Convexity.StdSimplex.weights_map,Finsupp.mapDomain_fintype,Finsupp.finsetSum_apply]
  apply Finset.sum_pos' _ ⟨j,Finset.mem_univ _,?_⟩
  · intro l _
    rw [Finsupp.single_apply]
    split
    · exact (mid d).weights_nonneg l
    exact le_rfl
  simp [e,mid_pos]

def target (k n : ℕ) := parametrization (ordered k n) (mid (k+n))

theorem target_pos (k n : ℕ) : (∀ j, 0 < (target k n).1.weights j) ∧
    (∀ j, 0 < (target k n).2.weights j) := by
  constructor
  · intro i
    apply mid_map_pos i ⟨i.val,by omega⟩
    apply Fin.ext
    change min i.val k = i.val
    omega
  intro i
  apply mid_map_pos i ⟨k+i.val,by omega⟩
  apply Fin.ext
  change k+i.val-k = i.val
  omega

theorem dilate_pos (y : Sim d) (hy : ∀ j, 0 < y.weights j) (t : Time) :
    dilate (mid d) t y ∉ rim d := by
  rintro ⟨i,h⟩
  simp only [dilate,unitInterval.coe_symm_eq, Convexity.StdSimplex.weights_convexCombPair,
    Finsupp.coe_add,Finsupp.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  rcases t.property.1.eq_or_lt with g|g
  · rw [← g] at h
    simp at h
    exact (mid_pos d i).ne' h
  exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr t.property.2)
    (mid_pos d i).le) (mul_pos g (hy i))).ne' h

def moving (k n : ℕ) (t : Time) : Sim k × Sim n :=
  (dilate (mid k) t (target k n).1,dilate (mid n) t (target k n).2)

set_option maxHeartbeats 100000 in
theorem moving_cont (k n : ℕ) : Continuous (moving k n) := by
  have hc {m : ℕ} (u : Sim m) : Continuous (fun t : Time => dilate (mid m) t u) := by
    have h : Continuous (fun t : Time => (t,u)) := continuous_id.prodMk continuous_const
    have hh := (dilate_cont (mid m)).comp h
    exact hh
  unfold moving
  exact (hc (target k n).1).prodMk (hc (target k n).2)

theorem moving_avoids (k n : ℕ) (t : Time) : moving k n t ∉ walls k n := by
  rintro (l|r)
  · exact dilate_pos _ (target_pos k n).1 t l
  exact dilate_pos _ (target_pos k n).2 t r



variable (M : Matrix (Fin (k+n)) (Fin (k+n)) ℝ) (v : V (k+n))

def linBox (a : Sim k × Sim n) : productSpace (Δ k) (Δ n) ⟶ SCat (k+n) :=
  TopCat.ofHom ⟨fun p : Sim k × Sim n =>
    OnePoint.some (M *ᵥ (coords k n p - coords k n a) + v),
    OnePoint.continuous_coe.comp ((M.mulVecLin.continuous_of_finiteDimensional.comp
      ((coords_cont k n).sub continuous_const)).add continuous_const)⟩

theorem linBox_eq (hm : M.det ≠ 0) (a p : Sim k × Sim n)
    (h : linBox M v a p = OnePoint.some v) : a = p := by
  change OnePoint.some (M *ᵥ (coords k n p - coords k n a) + v) = OnePoint.some v at h
  have he := add_right_cancel ((OnePoint.coe_eq_coe.mp h).trans (zero_add v).symm)
  have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det M).mpr (isUnit_iff_ne_zero.mpr hm))
  exact coords_inj k n (sub_eq_zero.mp (hi (he.trans (mulVec_zero M).symm))).symm

theorem linBox_target (hm : M.det ≠ 0) :
    BoxDegree rfl v (linBox M v (target k n)) (signZ M.det) := by
  let B := standardOrientationMatrix (ordered k n)
  have e : (M * B).det = M.det := by
    rw [det_mul,show B.det = 1 by simp [B,standard_orientation,ordered_sign],mul_one]
  rw [← e]
  apply ordered_degree v _ _ _ (show (M*B).det ≠ 0 by rw [e]; exact hm) _ (other_cells _ v _
    (mid_pos (k+n)) (linBox_eq M v hm (target k n)))
  swap
  · intro t
    rw [cell_apply]
    change OnePoint.some (M *ᵥ (coords k n _ - coords k n (parametrization (ordered k n)
      (mid (k+n)))) + v) = OnePoint.some ((M * B) *ᵥ center (k+n) t + v)
    rw [affine_diff _ t _ (mid_center _),mulVec_mulVec]
  intro p hp h
  have r := linBox_eq M v hm (target k n) p h
  have a := moving_avoids k n 1
  have b : moving k n 1 = target k n := by
    apply Prod.ext <;> apply Convexity.StdSimplex.ext <;> simp [moving,dilate]
  exact a ((b.trans r).symm ▸ hp)


theorem linear_degree (hm : M.det ≠ 0) :
    BoxDegree rfl v (linBox M v (mid k,mid n)) (signZ M.det) := by
  let f := fun p : Time × (Sim k × Sim n) =>
    OnePoint.some (M *ᵥ (coords k n p.2 - coords k n (moving k n p.1)) + v)
  have hc : Continuous f := by
    have c := ((coords_cont k n).comp (continuous_snd (X := Time))).sub
      (((coords_cont k n).comp (moving_cont k n)).comp continuous_fst)
    exact OnePoint.continuous_coe.comp
      ((M.mulVecLin.continuous_of_finiteDimensional.comp c).add continuous_const)
  have h0 : moving k n 0 = (mid k,mid n) := by
    apply Prod.ext <;> apply Convexity.StdSimplex.ext <;> simp [moving,dilate]
  have h1 : moving k n 1 = target k n := by
    apply Prod.ext <;> apply Convexity.StdSimplex.ext <;> simp [moving,dilate]
  let H : TopCat.Homotopy (linBox M v (mid k,mid n)) (linBox M v (target k n)) :=
    ⟨⟨f,hc⟩,fun p => congrArg (fun a => linBox M v a p) h0,
      fun p => congrArg (fun a => linBox M v a p) h1⟩
  apply box_homotopy H.symm _ (linBox_target M v hm)
  intro t p hp h
  have r := linBox_eq M v hm (moving k n (unitInterval.symm t)) p h
  exact moving_avoids _ _ _ (r.symm ▸ hp)

end Degree
end IndexGeometry.TOP08.FixedFiberCap


noncomputable section
open IndexGeometry.TOP05 IndexGeometry.TOP05.BordismSpec
open P202Specs.Topology P202Specs.SingularChains P202.Cellular CategoryTheory
open scoped OnePoint Classical Simplicial
namespace IndexGeometry.TOP08.FixedFiberCap
open NormalSpec NormalMapSpec PDSpec FixedCollapseSpec LocalSpec
open P202Specs.CupProduct P202Specs.RelativeSingularChains P202Specs.AlexanderWhitney
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y Z : TopCat.{0}} {k n d : ℕ} {A : Oriented X}

namespace Degree

open Matrix P202Specs.TransverseThomProduct
open P202Specs.RelativeCupProduct P202Specs.ShuffleModel

def shrink (t : Time) (p : Sim k × Sim n) : Sim k × Sim n :=
  (dilate (mid k) t p.1,dilate (mid n) t p.2)

theorem shrink_one (p : Sim k × Sim n) : shrink 1 p = p := by
  apply Prod.ext <;> apply Convexity.StdSimplex.ext <;> simp [shrink,dilate]

theorem shrink_ne (p : Sim k × Sim n) (hp : p ∈ walls k n) (t : Time) (ht : t.val ≠ 0) :
    shrink t p ≠ (mid k, mid n) := by
  intro e
  rcases hp with l|r
  · have h : dilate (mid k) t p.1 = mid k := congrArg Prod.fst e
    have g := dilate_center (mid_center k) t p.1
    rw [h,mid_center,eq_comm,smul_eq_zero] at g
    exact rim_ne_zero l (g.resolve_left ht)
  have h : dilate (mid n) t p.2 = mid n := congrArg Prod.snd e
  have g := dilate_center (mid_center n) t p.2
  rw [h,mid_center,eq_comm,smul_eq_zero] at g
  exact rim_ne_zero r (g.resolve_left ht)

def delta (h : d = k+n) (p : Sim k × Sim n) : V d :=
  fun i => (coords k n p - coords k n (mid k,mid n)) (Fin.cast h i)

theorem scaled_degree (h : d = k+n) (v : V d) (G : productSpace (Δ k) (Δ n) ⟶ SCat d)
    (hg : ∀ p, G p = OnePoint.some v → p = (mid k,mid n))
    (H : Time × (Sim k × Sim n) → V d) (hc : Continuous H)
    (hs : ∀ t p, G (shrink t p) = OnePoint.some (t.val • H (t,p) + v))
    (M : Matrix (Fin d) (Fin d) ℝ) (hm : M.det ≠ 0)
    (h0 : ∀ p, H (0,p) = M *ᵥ delta h p) :
    BoxDegree h v G (signZ M.det) := by
  subst d
  let J : TopCat.Homotopy (linBox M v (mid k,mid n)) G :=
    ⟨⟨fun p => OnePoint.some (H p + v),OnePoint.continuous_coe.comp
      (hc.add continuous_const)⟩,
      fun p => congrArg (fun w => OnePoint.some (w + v)) (h0 p),
      fun p => by simpa [shrink_one] using (hs 1 p).symm⟩
  apply box_homotopy J _ (linear_degree M v hm)
  intro t p hp he
  by_cases ht : t.val = 0
  · have ht' : t = 0 := Subtype.ext ht
    subst t
    have he' : linBox M v (mid k,mid n) p = OnePoint.some v := (J.apply_zero p).symm.trans he
    have e := linBox_eq M v hm (mid k,mid n) p he'
    exact shrink_ne p hp 1 (by simp) ((shrink_one p).trans e.symm)
  change OnePoint.some (H (t,p) + v) = OnePoint.some v at he
  have e := add_right_cancel ((OnePoint.coe_eq_coe.mp he).trans (zero_add v).symm)
  apply shrink_ne p hp t ht
  apply hg
  rw [hs,e,smul_zero,zero_add]


theorem mid_unique {t : Sim d} (ht : center d t = 0) : t = mid d := by
  apply sim_ext
  intro i
  rw [center_weights ht,center_weights (mid_center d)]

theorem shrink_zero (p : Sim k × Sim n) : shrink 0 p = (mid k,mid n) := by
  apply Prod.ext <;> apply Convexity.StdSimplex.ext <;> simp [shrink,dilate]

section Tube
variable (R : Representative n A) (x : R.M)
  (hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k)
  (L : LocalFrame (pull R) x (normalCoords R x hk))
  (s : Simplex (space R.M) n) (hs : ∀ u, simplexEquiv _ _ s u ∈ L.U)

def normalField (p : L.U × V k) : V R.b.ambient :=
  ((R.b.iso p.1.val).symm (L.lin p.1 p.2)).val

theorem normalField_cont : Continuous (normalField R x hk L) := by
  have h := R.b.inverse.comp L.cont
  exact h

def movingNormal (p : Time × (Sim k × Sim n)) : V R.b.ambient :=
  normalField R x hk L (⟨simplexEquiv _ _ s (dilate (mid n) p.1 p.2.2),hs _⟩,center k p.2.1)

theorem movingNormal_cont : Continuous (movingNormal R x hk L s hs) := by
  have hb : Continuous (fun p : Time × (Sim k × Sim n) => (p.1,p.2.2)) :=
    continuous_fst.prodMk continuous_snd.snd
  have ha := (simplexEquiv _ _ s).continuous.comp ((dilate_cont (mid n)).comp hb)
  have hu : Continuous (fun p : Time × (Sim k × Sim n) =>
      (⟨simplexEquiv _ _ s (dilate (mid n) p.1 p.2.2),hs _⟩ : L.U)) :=
    ha.subtype_mk _
  exact (normalField_cont R x hk L).comp
    (hu.prodMk ((center_continuous k).comp continuous_snd.fst))

def normalAt (a : V k) : V R.b.ambient :=
  ((R.b.iso x).symm (normalCoords R x hk a)).val

theorem movingNormal_zero (h : simplexEquiv _ _ s (mid n) = x) (p : Sim k × Sim n) :
    movingNormal R x hk L s hs (0,p) = normalAt R x hk (center k p.1) := by
  have eq : (⟨simplexEquiv _ _ s (dilate (mid n) 0 p.2),hs _⟩ : L.U) =
      ⟨x,L.mem⟩ := Subtype.ext ((congrArg (simplexEquiv _ _ s) (congrArg Prod.snd
        (shrink_zero p))).trans h)
  unfold movingNormal
  dsimp only
  rw [eq]
  simp only [normalField,L.init,normalAt]

theorem tube_shrink (r : ℝ) (t : Time) (p : Sim k × Sim n) :
    tube R r (boxMap R x hk L s hs (shrink t p)) =
      R.b.emb (simplexEquiv _ _ s (dilate (mid n) t p.2)) +
      (1+r*‖t.val • movingNormal R x hk L s hs (t,p)‖)⁻¹ •
        (t.val • movingNormal R x hk L s hs (t,p)) := by
  let y : L.U := ⟨simplexEquiv _ _ s (dilate (mid n) t p.2),hs _⟩
  let w := ((R.b.iso y.val).symm (L.lin y (center k (dilate (mid k) t p.1)))).val
  have e : w = t.val • movingNormal R x hk L s hs (t,p) := by
    unfold w
    rw [dilate_center (mid_center k),map_smul,map_smul]
    rfl
  change R.b.emb y.val + (1+r*‖w‖)⁻¹ • w = _
  rw [e]


theorem tube_degree (r : ℝ) (hr : 0 < r) (he : Topology.IsOpenEmbedding (tube R r))
    (h : R.b.ambient = k+n) (i : DCat R ⟶ SCat R.b.ambient)
    (hi : ∀ y, i y = OnePoint.some (tube R r y))
    (hx : simplexEquiv _ _ s (mid n) = x)
    (hu : ∀ u, simplexEquiv _ _ s u = x → center n u = 0)
    (D : Time × Sim n → V R.b.ambient) (hc : Continuous D)
    (hd : ∀ t u, R.b.emb (simplexEquiv _ _ s (dilate (mid n) t u)) =
      t.val • D (t,u) + R.b.emb x)
    (M : Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ) (hm : M.det ≠ 0)
    (h0 : ∀ p : Sim k × Sim n,
      D (0,p.2) + normalAt R x hk (center k p.1) = M *ᵥ delta h p) :
    BoxDegree h (R.b.emb x) (boxMap R x hk L s hs ≫ i) (signZ M.det) := by
  let W := movingNormal R x hk L s hs
  let H : Time × (Sim k × Sim n) → V R.b.ambient := fun p =>
    D (p.1,p.2.2) + (1+r*‖p.1.val • W p‖)⁻¹ • W p
  have cW : Continuous W := movingNormal_cont R x hk L s hs
  have cH : Continuous H := by
    have c : Continuous (fun p : Time × (Sim k × Sim n) => 1+r*‖p.1.val • W p‖) :=
      continuous_const.add (continuous_const.mul (continuous_fst.subtype_val.smul cW).norm)
    have cp (p : Time × (Sim k × Sim n)) : 1+r*‖p.1.val • W p‖ ≠ 0 := by positivity
    exact (hc.comp (continuous_fst.prodMk continuous_snd.snd)).add ((c.inv₀ cp).smul cW)
  refine scaled_degree h (R.b.emb x) _ ?_ H cH ?_ M hm ?_
  · intro p e
    change i (boxMap R x hk L s hs p) = OnePoint.some (R.b.emb x) at e
    rw [hi,OnePoint.coe_eq_coe] at e
    have eq := he.injective (e.trans (tube_at_zero R r x).symm)
    have hz := congrArg (fun p => (pull R).vector p = 0) eq
    have hv : L.lin ⟨simplexEquiv _ _ s p.2,hs p.2⟩ (center k p.1) = 0 := hz.mpr rfl
    exact Prod.ext (mid_unique ((map_eq_zero_iff _ (L.lin _).injective).mp hv))
      (mid_unique (hu p.2 (congrArg (pull R).proj eq)))
  · intro t p
    change i (boxMap R x hk L s hs (shrink t p)) = _
    rw [hi,tube_shrink,hd]
    apply congrArg OnePoint.some
    dsimp only [H,W]
    rw [smul_add,smul_comm t.val,add_right_comm]
  intro p
  simpa [H,W,movingNormal_zero R x hk L s hs hx] using h0 p

end Tube

def tangentAt (R : Representative n A) (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x)
    (a : V n) : V R.b.ambient :=
  derivative R.M R.b.emb x (b.equivFun.symm (fun j => a (Fin.cast R.dim j)))

def BaseSlope : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n : ℕ} (R : Representative n A), bd R.M = ∅ →
    ∀ (x : R.M) (b : IndexGeometry.GEO12.Frame R.M x)
      (P : V R.b.ambient →ₗ[ℝ] V n) (ρ : ℝ) (s : Simplex (space R.M) n),
    0 < ρ →
    (∀ j, P (derivative R.M R.b.emb x (b j)) = Pi.single (Fin.cast R.dim j) 1) →
    simplexEquiv _ _ s (mid n) = x →
    (∀ t j, P (R.b.emb (simplexEquiv _ _ s t) - R.b.emb x) j = ρ * center n t j) →
    ∃ D : Time × Sim n → V R.b.ambient, Continuous D ∧
      (∀ t u, R.b.emb (simplexEquiv _ _ s (dilate (mid n) t u)) =
        t.val • D (t,u) + R.b.emb x) ∧
      ∀ u, D (0,u) = ρ • tangentAt R x b (center n u)

def FrameRule : Prop :=
  ∀ {X : TopCat.{0}} {A : Oriented X} {n k : ℕ} (R : Representative n A),
    Even k → ∀ (h : R.b.ambient = k+n) (x : R.M)
      (b : IndexGeometry.GEO12.Frame R.M x) (ρ : ℝ), 0 < ρ →
    ∀ hk : (A.bundle.part (A.bundle.rank (R.f x))).rank + R.b.extra = k,
    ∃ M : Matrix (Fin R.b.ambient) (Fin R.b.ambient) ℝ,
      M.det ≠ 0 ∧ signZ M.det = signZ (frameDet R x b) ∧
      ∀ p : Sim k × Sim n, ρ • tangentAt R x b (center n p.2) +
        normalAt R x hk (center k p.1) = M *ᵥ delta h p

/-- The projection identity on a simplex gives the radial family in the
base slope theorem, including at the barycenter. -/
theorem base_slope : BaseSlope := by
  intro X A n R hb x b P ρ s hρ hP hx hs
  let y : Time × Sim n → R.M := fun p =>
    simplexEquiv _ _ s (dilate (mid n) p.1 p.2)
  have hy : Continuous y := (simplexEquiv _ _ s).continuous.comp (dilate_cont (mid n))
  refine FiberBaseSlope.base_slope R hb x b P ρ y hρ hP hy ?_ ?_
  · intro u
    have e : dilate (mid n) 0 u = mid n := by
      apply Convexity.StdSimplex.ext
      simp [dilate]
    exact (congrArg (simplexEquiv _ _ s) e).trans hx
  intro t u j
  change P (R.b.emb (simplexEquiv _ _ s (dilate (mid n) t u)) - R.b.emb x) j = _
  rw [hs,dilate_center (mid_center n)]
  rfl

open P202Specs.ShuffleTriangulation in
theorem delta_append (h : d = k+n) (p : Sim k × Sim n) :
    delta h p = fun j => Fin.append (center k p.1) (center n p.2) (Fin.cast h j) := by
  subst d
  funext j
  change (coords k n p - coords k n (mid k,mid n)) j =
    Fin.append (center k p.1) (center n p.2) j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp [coords,standardProductCoordinates,weights,center_weights (mid_center k),center,Fin.succ]
  intro i
  simp [coords,standardProductCoordinates,weights,center_weights (mid_center n),center,Fin.succ,
    Nat.not_lt.mpr (Nat.le_add_right k i.val)]

/-- The matrix acts on the normal block followed by the tangent block.
Even normal rank preserves the sign of the tangent-first frame. -/
theorem frame_rule : FrameRule := by
  intro X A n k R ev h x b ρ hρ hk
  obtain ⟨M,hm,hsgn,hact⟩ := FiberFrameSign.frame_sign R ev h x b ρ hρ hk
  refine ⟨M,hm,?_,?_⟩
  · change 0 < M.det ↔ 0 < frameDet R x b at hsgn
    simp only [signZ,hsgn]
  intro p
  rw [delta_append]
  exact hact (center k p.1) (center n p.2)

theorem ambient_of_slope (slope : BaseSlope) (frames : FrameRule) : AmbientDegree := by
  intro X A n k R hb r pos he ev h i hi x b P ρ s o hρ hP ho hx hp hk L hs
  rw [mid_unique ho] at hx
  obtain ⟨D,hc,hd,h0⟩ := slope R hb x b P ρ s hρ hP hx hp
  obtain ⟨M,hm,hz,hmul⟩ := frames R ev h x b ρ hρ hk
  rw [← hz]
  refine tube_degree R x hk L s hs r pos he h i hi hx ?_ D hc hd M hm ?_
  · intro u hu
    funext j
    have e := hp u j
    rw [hu,sub_self,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hρ.ne'
  intro p
  rw [h0,hmul]

end Degree

theorem local_cap_of_slope (slope : Degree.BaseSlope) (frames : Degree.FrameRule) :
    FixedFiberCapSpec.localCapType :=
  local_cap_of_degree (Degree.ambient_of_slope slope frames)

/-- The front cap of any excised positive sphere cycle with the normalized
Thom cocycle projects to the fundamental class of the representative. -/
theorem local_cap : FixedFiberCapSpec.localCapType :=
  local_cap_of_slope Degree.base_slope Degree.frame_rule

end IndexGeometry.TOP08.FixedFiberCap
