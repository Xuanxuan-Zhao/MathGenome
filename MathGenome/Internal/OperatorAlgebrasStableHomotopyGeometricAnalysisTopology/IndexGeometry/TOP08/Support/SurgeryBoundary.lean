import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryCollarDeterminant
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryPrismOrientation
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgerySpatialChart
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.BundleTransport
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Homology.TorusHomology
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Duality.ThomClass
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryBoundary
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryFundamental

noncomputable section
namespace IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts
open TOP05 TOP05.PlaneBundle TOP05.Transport JointTopology JointTopology.Bundles
open NormalSpec NormalMapSpec Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1300000

variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]

section Assemble
open Assembly
variable {I : Type} [TopologicalSpace I] [DiscreteTopology I]
    (f : C(Y,I)) (D : ∀ i, VBundle ℝ (Level f i)) (i : I)

def levelBase (x : Level f i) : Base f D (D i).rank :=
  ⟨x.val,congrArg (fun j => (D j).rank) x.property⟩

def levelIndex (x : Level f i) : Index f D (D i).rank := ⟨i,⟨x,rfl⟩⟩

theorem index_eq (x : Level f i) :
    (Assembly.core f D (D i).rank).indexAt (levelBase f D i x) = levelIndex f D i x := by
  obtain ⟨x,h⟩ := x
  subst i
  rfl

def assemblePoint (p : (D i).Total) : (Assembly.core f D (D i).rank).TotalSpace :=
  ⟨levelBase f D i p.1,coordinates (D i) _ rfl
    (VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E p.1 p.2)⟩

theorem chart_eq (a : Level f i) (p : (D i).Total)
    (hp : p.1 ∈ (chart (D i) a).baseSet) :
    (Assembly.core f D (D i).rank).localTriv (levelIndex f D i a) (assemblePoint f D i p) =
      (levelBase f D i p.1,coordinates (D i) _ rfl ((chart (D i) a) p).2) := by
  let e := coordinates (D i) _ rfl
  let g := VectorBundle.continuousLinearEquivAt ℝ (D i).F (D i).E p.1
  rw [VectorBundleCore.localTriv_apply]
  refine Prod.ext rfl ?_
  change (Assembly.core f D (D i).rank).coordChange
    ((Assembly.core f D (D i).rank).indexAt (levelBase f D i p.1))
    (levelIndex f D i a) (levelBase f D i p.1) (e (g p.2)) = _
  rw [index_eq]
  rw [show (Assembly.core f D (D i).rank).coordChange (levelIndex f D i p.1)
      (levelIndex f D i a) (levelBase f D i p.1) = _ from
    same f D _ ⟨p.1,rfl⟩ ⟨a,rfl⟩ _ p.1.property]
  change e (((chart (D i) p.1).coordChangeL ℝ (chart (D i) a) p.1)
    (e.symm (e (g p.2)))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply,
    ← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _
      ⟨FiberBundle.mem_baseSet_trivializationAt _ _ _,hp⟩]
  change e ((chart (D i) a).continuousLinearEquivAt ℝ p.1 hp (g.symm (g p.2))) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

theorem assemble_cont : Continuous (assemblePoint f D i) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  let a := p.1
  let e := (Assembly.core f D (D i).rank).localTriv (levelIndex f D i a)
  have ha : p.1 ∈ (chart (D i) a).baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have h : assemblePoint f D i p ∈ e.source := e.mem_source.mpr ⟨p.1.property,ha⟩
  have hn : (assemblePoint f D i) ⁻¹' e.source ∈ nhds p := by
    have hs : p ∈ (chart (D i) a).source := (chart (D i) a).mem_source.mpr ha
    filter_upwards [(chart (D i) a).open_source.mem_nhds hs] with q hq
    exact e.mem_source.mpr ⟨q.1.property,(chart (D i) a).mem_source.mp hq⟩
  apply (e.toOpenPartialHomeomorph.continuousAt_iff_continuousAt_comp_left hn).mpr
  have cb : Continuous (fun q : (D i).Total => levelBase f D i q.1) :=
    (continuous_subtype_val.comp (FiberBundle.continuous_proj (D i).F (D i).E)).subtype_mk _
  have hs : p ∈ (chart (D i) a).source := (chart (D i) a).mem_source.mpr ha
  have cc := (chart (D i) a).toOpenPartialHomeomorph.continuousAt hs
  apply (cb.continuousAt.prodMk ((coordinates (D i) _ rfl).continuous.continuousAt.comp
    cc.snd)).congr
  filter_upwards [(chart (D i) a).open_source.mem_nhds hs] with q hq
  exact (chart_eq f D i a q ((chart (D i) a).mem_source.mp hq)).symm

end Assemble
end IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts

namespace IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts
open TOP05 TOP05.PlaneBundle TOP05.Transport JointTopology JointTopology.Bundles
open NormalSpec NormalMapSpec Bundle
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {Y : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
    (A : Oriented Y) (j : ℕ)

def jointRank := A.bundle.rank.prodMk (PlaneBundle.trivial ℝ Y j).rank
def parts (i : ℕ × ℕ) :=
  let B := PlaneBundle.trivial ℝ Y j
  (A.bundle.jointLeft B i).sum (A.bundle.jointRight B i)

def joint {k : ℕ} (x : Level A.bundle.rank k) : Level (jointRank A j) (k,j) :=
  ⟨x.val,Prod.ext x.property rfl⟩

def joined {k : ℕ} (x : Level A.bundle.rank k) (v : A.bundle.Fiber x.val) (w : IndexGeometry.TOP05.BordismSpec.V j) :
    (parts A j (k,j)).Total := ⟨joint A j x,(atLevel A.bundle k x v,w)⟩

theorem joined_cont {k : ℕ} (x : Z → Level A.bundle.rank k) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z).val) (w : Z → IndexGeometry.TOP05.BordismSpec.V j)
    (hv : Continuous fun z => A.bundle.point (x z).val (v z)) (hw : Continuous w) :
    Continuous fun z => joined A j (x z) (v z) (w z) := by
  let B := PlaneBundle.trivial ℝ Y j
  let U := Level (jointRank A j) (k,j)
  let l : U → Level A.bundle.rank k := fun u => ⟨u.val,congrArg Prod.fst u.property⟩
  let r : U → Level B.rank j := fun u => ⟨u.val,rfl⟩
  have h : Continuous (fun z => joint A j (x z)) :=
    (continuous_subtype_val.comp hx).subtype_mk _
  let L := A.bundle.jointLeft B (k,j)
  let R := A.bundle.jointRight B (k,j)
  apply (FiberBundle.Prod.isInducing_diag L.F L.E R.F R.E).continuous_iff.mpr
  apply Continuous.prodMk
  · apply (inducing_pullbackTotalSpaceEmbedding (A.bundle.part k).F
      (A.bundle.part k).E l).continuous_iff.mpr
    exact h.prodMk ((level_cont A.bundle k x v).mp hv)
  · apply (inducing_pullbackTotalSpaceEmbedding (B.part j).F
      (B.part j).E r).continuous_iff.mpr
    apply h.prodMk
    exact (Trivial.homeomorphProd (Level B.rank j) (IndexGeometry.TOP05.BordismSpec.V j)).symm.continuous.comp
      (((continuous_subtype_val.comp hx).subtype_mk (fun _ => rfl)).prodMk hw)

theorem block_cont_level {k : ℕ} (x : Z → Level A.bundle.rank k) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z).val) (w : Z → IndexGeometry.TOP05.BordismSpec.V j)
    (hv : Continuous fun z => A.bundle.point (x z).val (v z)) (hw : Continuous w) :
    Continuous fun z => (stabilized A j).point (x z).val
      (NormalMapSpec.block A j (x z).val (v z,w z)) := by
  have eq (y : Level A.bundle.rank k) (a : A.bundle.Fiber y.val) (b : IndexGeometry.TOP05.BordismSpec.V j) :
      (stabilized A j).point y.val (NormalMapSpec.block A j y.val (a,b)) =
        ⟨(parts A j (k,j)).rank,
          assemblePoint (jointRank A j) (parts A j) (k,j) (joined A j y a b)⟩ := by
    obtain ⟨y,h⟩ := y
    subst k
    rfl
  simp_rw [eq]
  exact continuous_sigmaMk.comp ((assemble_cont (jointRank A j) (parts A j) (k,j)).comp
    (joined_cont A j x hx v w hv hw))

theorem block_cont (x : Z → Y) (hx : Continuous x)
    (v : ∀ z, A.bundle.Fiber (x z)) (w : Z → IndexGeometry.TOP05.BordismSpec.V j)
    (hv : Continuous fun z => A.bundle.point (x z) (v z)) (hw : Continuous w) :
    Continuous fun z => (stabilized A j).point (x z)
      (NormalMapSpec.block A j (x z) (v z,w z)) := by
  let r := A.bundle.rank.comp ⟨x,hx⟩
  apply local_rank r
  intro k
  exact block_cont_level A j (fun z : Level r k => ⟨x z.val,z.property⟩)
    ((hx.comp continuous_subtype_val).subtype_mk _) (fun z => v z.val) (w ∘ Subtype.val)
    (hv.comp continuous_subtype_val) (hw.comp continuous_subtype_val)

end IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts

namespace IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts
open TOP05 TOP05.PlaneBundle TOP05.Transport JointTopology JointTopology.Bundles
open NormalSpec NormalMapSpec Bundle Module
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000

variable {Y : TopCat.{0}} {Z : Type} [TopologicalSpace Z]
    (A : Oriented Y) (j : ℕ) {k : ℕ}

def localSign (a x : Level A.bundle.rank k)
    (h : x ∈ (chart (A.bundle.part k) a).baseSet) : ℝ :=
  if (A.orientation k).sign a ⟨x,h⟩ then 1 else -1

def localBasis (a x : Level A.bundle.rank k)
    (h : x ∈ (chart (A.bundle.part k) a).baseSet) :=
  let D := A.bundle.part k
  (finBasis ℝ D.F).map (((chart D a).continuousLinearEquivAt ℝ x h).symm.toLinearEquiv.trans
    (atLevel A.bundle k x).symm)

theorem basis_cont (a : Level A.bundle.rank k) (x : Z → Level A.bundle.rank k)
    (cx : Continuous x) (h : ∀ z, x z ∈ (chart (A.bundle.part k) a).baseSet)
    (i : Fin (A.bundle.part k).rank) :
    Continuous fun z => A.bundle.point (x z).val (localBasis A a (x z) (h z) i) := by
  rw [level_cont A.bundle k x]
  let D := A.bundle.part k
  let e := chart D a
  apply (e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (cx.prodMk (continuous_const (y := finBasis ℝ D.F i)))
      (fun z => e.mem_target.mpr (h z))).congr
  intro z
  change e.toOpenPartialHomeomorph.symm (x z,finBasis ℝ D.F i) = _
  rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) _ (h z)]
  simp only [localBasis,Basis.map_apply,LinearEquiv.trans_apply]
  rw [(atLevel A.bundle k (x z)).apply_symm_apply]
  rfl

theorem basis_change (a x : Level A.bundle.rank k)
    (h : x ∈ (chart (A.bundle.part k) a).baseSet) :
    let hx := FiberBundle.mem_baseSet_trivializationAt (A.bundle.part k).F (A.bundle.part k).E x
    let L := (chart (A.bundle.part k) a).coordChangeL ℝ (chart (A.bundle.part k) x) x
    ((localBasis A x x hx).toMatrix (localBasis A a x h)).det =
      LinearMap.det L.toLinearEquiv.toLinearMap := by
  intro hx L
  let b := finBasis ℝ (A.bundle.part k).F
  rw [← LinearMap.det_toMatrix b]
  congr 1
  ext i l
  rw [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  unfold L
  rw [← Trivialization.comp_continuousLinearEquivAt_eq_coord_change _ _ ⟨h,hx⟩]
  simp only [localBasis,Basis.map_apply,Basis.map_repr,LinearEquiv.trans_apply,
    LinearEquiv.symm_trans_apply,LinearEquiv.apply_symm_apply,LinearEquiv.symm_symm]
  rfl
end IndexGeometry.TOP08.Support.SurgeryBoundary.BundleCharts
namespace IndexGeometry.TOP08.Support.SurgeryBoundary
open CategoryTheory P202Specs.SingularChains P202Specs.RelativeSingularChains
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec NormalMapSpec NormalSpec
open PDSpec LocalSpec.Singular Surgery.Fundamental Filter
open P202Specs.RelativeFundamentalClass
open scoped Manifold ContDiff Topology
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000

variable {n d : ℕ} {M : Manifold} {o : GEO12.Orientation M} {u : M → V d}

/-- Any projection in the given local test isolates its centre. -/
lemma isolated_of_frame (hu : Embedded M u) (hn : M.dim = n)
    (x : M) (hx : x ∉ bd M) (b : Frame M x) (P : V d →ₗ[ℝ] V n)
    (hf : ∀ i, P (derivative M u x (b i)) = Pi.single (Fin.cast hn i) 1) :
    ∀ᶠ y in 𝓝 x, P (u y - u x) = 0 → y = x := by
  subst n
  have hP : P.comp (derivative M u x) = b.equivFun.toLinearMap := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,hf]
    ext j
    simp [Pi.single_apply,eq_comm]
  let L := P.toContinuousLinearMap
  have hi : Function.Injective (mfderiv M.model 𝓘(ℝ,V M.dim) (L ∘ u) x) := by
    rw [mfderiv_comp x L.differentiableAt.mdifferentiableAt
      (hu.1.mdifferentiable (by simp) x), L.mfderiv_eq]
    intro v w he
    change (P.comp (derivative M u x)) v = (P.comp (derivative M u x)) w at he
    rw [hP] at he
    exact b.equivFun.injective he
  obtain ⟨_,_,hi',_⟩ := local_section M x hx (L ∘ u)
    (L.contDiff.contDiffAt.contMDiffAt.comp x (hu.1 x)) hi
  filter_upwards [hi'] with y hy he
  rw [map_sub,sub_eq_zero] at he
  exact hy he

/-- Recover the actual local values of a prescribed class, allowing the
global representative in the local test to vary with the point. -/
theorem local_values_of_fundamental (hu : Embedded M u) {hn : M.dim = n+1}
    {z : H (X := space M) (bd M) (n+1)} (hz : NormalMapSpec.Fundamental M o u hn z) :
    ∃ D : ∀ x : M, x ∉ bd M → LocalData M o u hn x,
      HasInteriorValues ℤ (bd M) (n+1) (localChoice D)
        (relativeEquiv (space M) (bd M) n z) := by
  have h (x : M) (hx : x ∉ bd M) :
      ∃ D : LocalData M o u hn x,
        (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (enlargePair (off_boundary hx))
          (relativeEquiv (space M) (bd M) n z) = ordinaryClass (space M) ({x}ᶜ) n D.cycle := by
    obtain ⟨b,P,r,s,c,k,hr,hk,hf,hm,ht,hc,a,e,ha,he,hae⟩ := hz x hx
    let D : LocalData M o u hn x :=
      ⟨b,P,r,s,k,hr,hk,hf,isolated_of_frame hu hn x hx b P hf,hm,fun t => funext (ht t)⟩
    refine ⟨D,?_⟩
    have h₁ : enlarge (off_boundary hx) c = a := Subtype.ext ha.symm
    have h₂ : e = D.cycle := Subtype.ext he
    rw [← hc,relativeEquiv_cls,ordinaryClass_enlarge,h₁,← relativeEquiv_cls,hae,h₂,relativeEquiv_cls]
  choose D hD using h
  refine ⟨D,fun p => ?_⟩
  exact (hD p.val p.property).trans (localChoice_value D p).symm

theorem representative_class {X : TopCat.{0}} {A : Oriented X}
    (R : Representative (n+1) A) :
    ∃ D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x,
      P202Specs.LocalOrientation.IsOrientation ℤ (interiorAtlas R.dim) (localChoice D) ∧
      fundamentalClass ℤ (bd R.M) (n+1) (localChoice D) =
        relativeEquiv (space R.M) (bd R.M) n R.z := by
  let _ := R.compact
  obtain ⟨D,hD⟩ := local_values_of_fundamental R.b.regular R.fundamental
  have h := compatible_localChoice R.b.regular D
  exact ⟨D,h,P202.RelativeFundamentalClass.fundamentalClass_eq_of_hasInteriorValues ℤ
    (n+1) R.M (bd R.M) (closed_bd R.M) (collar R.M) (interiorAtlas R.dim)
    ⟨localChoice D,h⟩ isCompact_univ _ hD⟩


open LocalCoefficients.Singular
section Maps
variable {Y Z : TopCat.{0}} {B : Set Y} {C : Set Z} (f : Y ⟶ Z) (hf : Set.MapsTo f B C)
include hf

def mapCycle (hf : Set.MapsTo f B C) (a : cycles B (n+1)) : cycles C (n+1) := by
  refine ⟨((chainMap ℤ ℤ f).f (n+1)).hom a.val,?_⟩
  change π Z C n (boundary ℤ ℤ Z n _) = 0
  rw [← diff_π, ← push_π f hf]
  let g : (⟨Y,B⟩ : Pair) ⟶ (⟨Z,C⟩ : Pair) := ⟨f,hf⟩
  have h : diff Z C n (push f hf (n+1) (π Y B (n+1) a.val)) =
      push f hf n (diff Y B n (π Y B (n+1) a.val)) :=
    congrArg (fun k => k (π Y B (n+1) a.val)) ((relativeMap (chainFunctor ℤ ℤ) g).comm (n+1) n)
  have ha : π Y B n (boundary ℤ ℤ Y n a.val) = 0 := a.property
  rw [h,diff_π,ha,map_zero]

lemma natural_class (a : cycles B (n+1)) :
    (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map
      (show (⟨Y,B⟩ : Pair) ⟶ (⟨Z,C⟩ : Pair) from ⟨f,hf⟩)
      (ordinaryClass Y B n a) = ordinaryClass Z C n (mapCycle f hf a) := by
  let g : (⟨Y,B⟩ : Pair) ⟶ (⟨Z,C⟩ : Pair) := ⟨f,hf⟩
  let t := relativeMap (ordinaryFunctor ℤ ℤ) g
  let i : ℤ := (n+1 : ℕ)
  have hcy : HomologicalComplex.cyclesMap t i (ordinaryCycle a) =
      ordinaryCycle (mapCycle f hf a) := by
    apply (ModuleCat.mono_iff_injective ((complexOf Z C).iCycles i)).mp inferInstance
    have hc := congrArg (fun k => k (ordinaryCycle a)) (HomologicalComplex.cyclesMap_i t i)
    simp only [ModuleCat.comp_apply] at hc
    rw [hc]
    unfold i
    rw [ordinaryCycle_val,ordinaryCycle_val,projected_eq,projected_eq]
    have hp := congrArg (fun k => k.f i ((ordinaryNonnegativeIso ℤ ℤ Y (n+1)).inv a.val))
      (projection_map (ordinaryFunctor ℤ ℤ) g)
    have he := congrArg (fun k => k a.val)
      (P202.ThomClass.ordinaryNonnegativeIso_inv_natural ℤ f (n+1))
    simp only [ModuleCat.comp_apply] at he
    refine hp.trans ?_
    exact congrArg (fun y => (projection (ordinaryFunctor ℤ ℤ) ⟨Z,C⟩).f i y) he
  have hn := congrArg (fun k => k (ordinaryCycle a)) (HomologicalComplex.homologyπ_naturality t i)
  simp only [ModuleCat.comp_apply] at hn
  rw [hcy] at hn
  exact hn
end Maps

variable {X : TopCat.{0}} {A : Oriented X}

def endPair {T : NormalMapSpec.Trace n A} {R : Representative n A} {t : ℝ}
    (c : NormalMapSpec.Collar T R t) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : space R.M ⟶ TopCat.of T.W) (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x) :
    (⟨space R.M,bd R.M⟩ : Pair) ⟶ (⟨TopCat.of T.W,T.side⟩ : Pair) := by
  refine ⟨i,fun x hx => ?_⟩
  obtain ⟨p,hp,_,hs,_⟩ := c.product t ht (by simpa using c.small.1) x
  have e : i x = p := Subtype.ext ((hi x).trans hp.symm)
  exact e.symm ▸ (hs.mpr hx)


/-- The remaining equality lives in ordinary relative homology of the
trace modulo its full side. The inclusions are maps of pairs even at corners. -/
def endClass {T : NormalMapSpec.Trace (n+1) A} {R : Representative (n+1) A} {t : ℝ}
    (c : NormalMapSpec.Collar T R t) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (i : space R.M ⟶ TopCat.of T.W) (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x) :=
  (relativeHomologyFunctor ℤ ℤ ((n+1 : ℕ) : ℤ)).map (endPair c ht i hi)
    (relativeEquiv (space R.M) (bd R.M) n R.z)

theorem chains_of_endClass {R L : Representative (n+1) A} (w : FixedBordism R L)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x)
    (h : endClass w.top (by simp) i1 h1 = endClass w.bottom (by simp) i0 h0) :
    ∃ a : cycles (X := space R.M) (bd R.M) (n+1), cls a = R.z ∧
    ∃ b : cycles (X := space L.M) (bd L.M) (n+1), cls b = L.z ∧
    ∃ v : Rel (TopCat.of w.T.W) w.T.side (n+2),
      diff (TopCat.of w.T.W) w.T.side (n+1) v = π (TopCat.of w.T.W) w.T.side (n+1)
        (((chainMap ℤ ℤ i1).f (n+1)).hom b.val - ((chainMap ℤ ℤ i0).f (n+1)).hom a.val) := by
  obtain ⟨a,ha⟩ := (nullCycles (X := space R.M) (bd R.M) (n+1)).mkQ_surjective R.z
  obtain ⟨b,hb⟩ := (nullCycles (X := space L.M) (bd L.M) (n+1)).mkQ_surjective L.z
  change cls a = R.z at ha
  change cls b = L.z at hb
  refine ⟨a,ha,b,hb,?_⟩
  unfold endClass at h
  rw [← ha,← hb,relativeEquiv_cls,relativeEquiv_cls] at h
  let f := endPair w.bottom (by simp) i0 h0
  let g := endPair w.top (by simp) i1 h1
  have he : cls (mapCycle g.map g.mapsTo b) = cls (mapCycle f.map f.mapsTo a) := by
    apply (relativeEquiv (TopCat.of w.T.W) w.T.side n).injective
    rw [relativeEquiv_cls,relativeEquiv_cls,← natural_class,← natural_class]
    exact h
  exact (Submodule.Quotient.eq (nullCycles (X := TopCat.of w.T.W) w.T.side (n+1))).mp he

/-- Include the full boundary in the trace, then quotient by the side. -/
def intoTrace {Y : Type} [TopologicalSpace Y] (B S : Set Y) (q : ℕ) :=
  HomologicalComplex.homologyMap (inclusion (ordinaryFunctor ℤ ℤ) (boundaryPair Y B)) (q : ℤ) ≫
    HomologicalComplex.homologyMap (projection (ordinaryFunctor ℤ ℤ) (boundaryPair Y S)) (q : ℤ)

/-- Exactness kills the connecting image, with no condition on the
intersection of the marked faces with the side. -/
theorem intoTrace_boundary {Y : Type} [TopologicalSpace Y] (B S : Set Y)
    (h : P202Specs.ChainLES.DegreewiseShortExact
      (sequence (ordinaryFunctor ℤ ℤ) (boundaryPair Y B))) (q : ℕ)
    (g : relativeHomology ℤ ℤ (boundaryPair Y B) ((q+1 : ℕ) : ℤ)) :
    intoTrace B S q (boundaryHomSucc ℤ B h q g) = 0 := by
  rw [P202.RelativeFundamentalClass.CollarLocalization.boundaryHomSucc_eq_connecting]
  let E := HomologicalComplex.shortExact_of_degreewise_shortExact _ h
  have he := congrArg (fun f => f g) (E.δ_comp ((q+1 : ℕ) : ℤ) (q : ℤ) (by simp))
  simp only [ModuleCat.comp_apply] at he
  exact (congrArg (fun z => (HomologicalComplex.homologyMap
    (projection (ordinaryFunctor ℤ ℤ) (boundaryPair Y S)) (q : ℤ)) z) he).trans (map_zero _)

open P202Specs.LocalOrientation

/-- Compare two tests in one and the same interior chart. -/
lemma common_chart (hu : Embedded M u) (hn : M.dim = n) (p : Interior (bd M))
    (D E : LocalData M o u hn p.val) :
    ∃ (c : Chart n (Interior (bd M))) (hp : p ∈ c.source)
      (L K : V n ≃L[ℝ] V n),
      JointTopology.ChartSignSpec.Germ (transition (p := p) D c hp) L ∧
      JointTopology.ChartSignSpec.Germ (transition (p := p) E c hp) K ∧
      detSign L * D.k = detSign K * E.k := by
  subst n
  obtain ⟨c,hp,hc⟩ := adapted_exists M p
  refine ⟨c,hp,_,_,transition_germ hu p.val c hc p hp D,transition_germ hu p.val c hc p hp E,?_⟩
  apply Int.cast_injective (α := ℝ)
  exact (frame_orientation D (chartFrame M p.val p.val)).trans
    (frame_orientation E (chartFrame M p.val p.val)).symm

lemma localChoice_unique (hu : Embedded M u) {hn : M.dim = n+1}
    (D E : ∀ x : M, x ∉ bd M → LocalData M o u hn x) : localChoice D = localChoice E := by
  funext p
  obtain ⟨c,hp,L,K,hL,hK,h⟩ := common_chart hu hn p (D p.val p.property) (E p.val p.property)
  apply (chartValue (interiorAtlas hn) c ⟨p,hp⟩).injective
  rw [chart_eq_of_transition hu D c p hp L hL,chart_eq_of_transition hu E c p hp K hK,h]

/-- The specified end class is the fundamental class for *any* system
of compatible projected tests, including ones chosen in collar charts. -/
theorem end_fundamental (R : Representative (n+1) A)
    (D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x) :
    relativeEquiv (space R.M) (bd R.M) n R.z =
      fundamentalClass ℤ (bd R.M) (n+1) (localChoice D) := by
  obtain ⟨E,_,he⟩ := representative_class R
  rw [← he,localChoice_unique R.b.regular E D]

section Side
variable {R L : Representative n A} (w : FixedBordism R L)
  (i : space R.M ⟶ TopCat.of w.T.W)
  (hi : ∀ x, (i x).val = Surgery.Normal.atEnd w.bottom x)
include hi

lemma bottom_embedding : Topology.IsEmbedding (fun x : R.M => (i x).val.2) := by
  let _ := R.compact
  have hc : Continuous (fun x : R.M => (i x).val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp i.hom.continuous)
  apply Topology.IsClosedEmbedding.isEmbedding
  apply hc.isClosedEmbedding
  intro x y h
  apply R.b.regular.2.1.injective
  ext k
  change (i x).val.2 = (i y).val.2 at h
  rw [hi,hi] at h
  have he := congrFun h (Fin.cast w.bottom.spatial (Fin.castAdd w.bottom.pad k))
  simpa [Surgery.Normal.atEnd,resize] using he

lemma bottom_side (x : R.M) : i x ∈ w.T.side ↔ x ∈ bd R.M := by
  obtain ⟨p,hp,_,hs,_⟩ := w.bottom.product 0 (by simp) (by simpa using w.bottom.small.1) x
  rw [show i x = p from Subtype.ext ((hi x).trans hp.symm)]
  exact hs

/-- The stationary neighborhood is a product over the entire closed
interval, with the side corresponding to the old boundary at every height. -/
theorem side_product (hs : StationarySide w)
    (Z : Set (IndexGeometry.TOP05.BordismSpec.V w.T.d)) (hZ : IsClosed Z)
    (avoid : ∀ p ∈ w.T.side, p.val.2 ∉ Z) :
    ∃ (U : Set w.T.W) (V : Set R.M), IsOpen U ∧ w.T.side ⊆ U ∧ IsOpen V ∧ bd R.M ⊆ V ∧
      (∀ p ∈ U, p.val.2 ∉ Z) ∧ ∃ e : (unitInterval × V) ≃ₜ U, ∀ t x,
        (e (t,x)).val.val = (t.val,(i x.val).val.2) ∧
        ((e (t,x)).val ∈ w.T.side ↔ x.val ∈ bd R.M) := by
  obtain ⟨U₀,ho₀,hu₀,hs₀⟩ := hs
  let U : Set w.T.W := U₀ ∩ {p | p.val.2 ∉ Z}
  have ho : IsOpen U := ho₀.inter
    (hZ.isOpen_compl.preimage (continuous_snd.comp continuous_subtype_val))
  have hu : w.T.side ⊆ U := fun p hp => ⟨hu₀ hp,avoid p hp⟩
  have hs (p : w.T.W) (hp : p ∈ U) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      ∃ q ∈ U, q.val = (t,p.val.2) ∧ (p ∈ w.T.side ↔ q ∈ w.T.side) := by
    obtain ⟨q,hq,he,h,_⟩ := hs₀ p hp.1 t ht
    exact ⟨q,⟨hq,show q.val.2 ∉ Z by rw [he]; exact hp.2⟩,he,h⟩
  let V : Set R.M := i ⁻¹' U
  have hv : bd R.M ⊆ V := fun x hx => hu ((bottom_side w i hi x).mpr hx)
  refine ⟨U,V,ho,hu,ho.preimage i.hom.continuous,hv,fun _ h => h.2,?_⟩
  have ex (z : unitInterval × V) :
      ∃ p : U, p.val.val = (z.1.val,(i z.2.val).val.2) ∧
        (p.val ∈ w.T.side ↔ z.2.val ∈ bd R.M) := by
    obtain ⟨p,hp,he,he'⟩ := hs (i z.2.val) z.2.property z.1.val z.1.property
    exact ⟨⟨p,hp⟩,he,he'.symm.trans (bottom_side w i hi _)⟩
  choose f hf hf' using ex
  have emb := bottom_embedding w i hi
  have inj : Function.Injective f := by
    intro a b h
    have h' := (hf a).symm.trans ((congrArg (fun p : U => p.val.val) h).trans (hf b))
    exact Prod.ext (Subtype.ext (Prod.mk.inj h').1)
      (Subtype.ext (emb.injective (Prod.mk.inj h').2))
  have sur : Function.Surjective f := by
    intro p
    obtain ⟨q,hq,he,_⟩ := hs p.val p.property 0 (by simp)
    obtain ⟨x,hx⟩ := w.bottom.full q (by rw [he]; simpa using w.bottom.small.1)
    have eq : i x = q := by
      apply Subtype.ext
      rw [hi]
      exact Prod.ext (congrArg Prod.fst he).symm hx.symm
    let z : unitInterval × V := (⟨p.val.val.1,w.T.slab p.val⟩,⟨x,show i x ∈ U by rwa [eq]⟩)
    refine ⟨z,Subtype.ext (Subtype.ext ((hf z).trans ?_))⟩
    change (p.val.val.1,(i x).val.2) = p.val.val
    rw [eq,he]
  let e := Equiv.ofBijective f ⟨inj,sur⟩
  have cf : Continuous f := by
    apply continuous_induced_rng.mpr
    apply continuous_induced_rng.mpr
    change Continuous (fun z => (f z).val.val)
    simp only [hf]
    exact (continuous_subtype_val.comp continuous_fst).prodMk
      (emb.continuous.comp (continuous_subtype_val.comp continuous_snd))
  have ci : Continuous e.symm := by
    have he (p : U) : ((e.symm p).1.val,(i (e.symm p).2.val).val.2) = p.val.val :=
      (hf (e.symm p)).symm.trans (congrArg (fun q : U => q.val.val) (e.apply_symm_apply p))
    have cp : Continuous (fun p : U => p.val.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    apply Continuous.prodMk
    · apply continuous_induced_rng.mpr
      exact cp.fst.congr (fun p => (congrArg Prod.fst (he p)).symm)
    · apply continuous_induced_rng.mpr
      apply emb.isInducing.continuous_iff.mpr
      exact cp.snd.congr (fun p => (congrArg Prod.snd (he p)).symm)
  exact ⟨⟨e,cf,ci⟩,fun t x => ⟨hf (t,x),hf' (t,x)⟩⟩

end Side

namespace Faces
open Topology
local notation "I" => unitInterval
variable {Y K : Type} [TopologicalSpace Y] [TopologicalSpace K]

/-- A motion parameterized by the closed interval. At time t its image
is the closed region at normalized depth at least t/2. -/
structure Slide (Y : Type) [TopologicalSpace Y] where
  depth : Y → ℝ
  cont : Continuous depth
  nonneg : ∀ y, 0 ≤ depth y
  move : I → Y → Y
  joint : Continuous (fun p : I × Y => move p.1 p.2)
  start : ∀ y, move 0 y = y
  inj : ∀ t, Function.Injective (move t)
  shift : ∀ t y, depth (move t y) = (t.val / 2) + (1 - t.val / 2) * depth y
  covers : ∀ t y, t.val / 2 ≤ depth y → ∃ x, move t x = y

/-- A closed product band with open inner part, including its zero section. -/
structure Band (K Y : Type) [TopologicalSpace K] [TopologicalSpace Y] where
  f : K × I → Y
  cont : Continuous f
  inj : Function.Injective f
  early : IsOpen (f '' {p | p.2.val < 1})

namespace Band
variable (b : Band K Y)

def outside := (b.f '' {p | p.2.val < 1})ᶜ

def extend {Z : Type} (g : K × I → Z) (h : Y → Z) (y : Y) : Z := by
  classical
  exact if a : ∃ p, b.f p = y then g a.choose else h y

lemma on_band {Z : Type} (g : K × I → Z) (h : Y → Z) (p : K × I) :
    b.extend g h (b.f p) = g p := by
  unfold extend
  split
  · rename_i a
    rw [b.inj a.choose_spec]
  · exact False.elim (by rename_i a; exact a ⟨p,rfl⟩)

lemma off_band {Z : Type} (g : K × I → Z) (h : Y → Z)
    (hg : ∀ k, g (k,1) = h (b.f (k,1))) {y : Y} (hy : y ∈ b.outside) :
    b.extend g h y = h y := by
  by_cases he : ∃ p, b.f p = y
  · obtain ⟨⟨k,r⟩,rfl⟩ := he
    have hr : r = 1 := Subtype.ext (le_antisymm r.property.2
      (le_of_not_gt (fun h => hy ⟨(k,r),h,rfl⟩)))
    rw [hr,on_band,hg]
  · simp [extend,he]

lemma byRegion (y : Y) {P : Y → Prop} (inside : ∀ k r, P (b.f (k,r)))
    (out : ∀ z ∈ b.outside, P z) : P y := by
  by_cases h : y ∈ b.outside
  · exact out y h
  · obtain ⟨⟨k,r⟩,_,rfl⟩ := Set.notMem_compl_iff.mp h
    exact inside k r

variable [CompactSpace K] [CompactSpace Y] [T2Space Y]

lemma joint_continuous {Z : Type} [TopologicalSpace Z]
    (g : I → K × I → Z) (h : Y → Z)
    (cg : Continuous (fun p : I × (K × I) => g p.1 p.2)) (ch : Continuous h)
    (hg : ∀ t k, g t (k,1) = h (b.f (k,1))) :
    Continuous (fun p : I × Y => b.extend (g p.1) h p.2) := by
  let _ : CompactSpace b.outside := isCompact_iff_compactSpace.mp b.early.isClosed_compl.isCompact
  let q : (I × K × I) ⊕ (I × b.outside) → I × Y :=
    Sum.elim (fun p => (p.1,b.f p.2)) (fun p => (p.1,p.2.val))
  have cq : Continuous q := continuous_sumElim.mpr
    ⟨continuous_fst.prodMk (b.cont.comp continuous_snd),
      continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)⟩
  have sq : Function.Surjective q := by
    rintro ⟨t,y⟩
    induction y using b.byRegion
    · rename_i k r; exact ⟨Sum.inl (t,k,r),rfl⟩
    · rename_i z hz; exact ⟨Sum.inr (t,⟨z,hz⟩),rfl⟩
  rw [(IsQuotientMap.of_surjective_continuous sq cq).continuous_iff,continuous_sum_dom]
  exact ⟨cg.congr (fun p => (b.on_band (g p.1) h p.2).symm),
    (ch.comp (continuous_subtype_val.comp continuous_snd)).congr
      (fun p => (b.off_band (g p.1) h (hg p.1) p.2.property).symm)⟩

def depth := b.extend (fun p => p.2.val) (fun _ => (1:ℝ))

lemma depth_on (k : K) (r : I) : b.depth (b.f (k,r)) = r.val := b.on_band _ _ _
lemma depth_off {y : Y} (hy : y ∈ b.outside) : b.depth y = 1 :=
  b.off_band _ _ (fun _ => rfl) hy

def advance (t r : I) : I :=
  ⟨t.val / 2 + (1 - t.val / 2) * r.val, by
    have hp : 0 < 1 - t.val / 2 := by linarith [t.property.2]
    exact ⟨add_nonneg (div_nonneg t.property.1 (by norm_num)) (mul_nonneg hp.le r.property.1),
      by nlinarith [mul_le_mul_of_nonneg_left r.property.2 hp.le]⟩⟩

def move (t : I) := b.extend (fun p => b.f (p.1,advance t p.2)) id

lemma move_on (t : I) (k : K) (r : I) :
    b.move t (b.f (k,r)) = b.f (k,advance t r) := b.on_band _ _ _

lemma move_off (t : I) {y : Y} (hy : y ∈ b.outside) : b.move t y = y := by
  apply b.off_band _ id _ hy
  intro k
  have h : advance t 1 = 1 := Subtype.ext (by simp [advance])
  simp [h]


lemma move_shift (t : I) (y : Y) :
    b.depth (b.move t y) = t.val / 2 + (1 - t.val / 2) * b.depth y := by
  induction y using b.byRegion
  · rename_i k r
    rw [move_on,depth_on,depth_on]
    rfl
  · rename_i z hz
    rw [move_off _ _ hz,depth_off _ hz]
    ring

lemma move_inj (t : I) : Function.Injective (b.move t) := by
  intro x y h
  have hp : 0 < 1 - t.val / 2 := by linarith [t.property.2]
  have hd := congrArg b.depth h
  rw [move_shift,move_shift] at hd
  have he := mul_left_cancel₀ hp.ne' (add_left_cancel hd)
  by_cases hx : x ∈ b.outside
  · have hy : y ∈ b.outside := by
      rintro ⟨⟨k,r⟩,hr,rfl⟩
      rw [depth_off _ hx,depth_on] at he
      exact (show r.val < 1 from hr).ne he.symm
    rwa [move_off _ _ hx,move_off _ _ hy] at h
  obtain ⟨⟨k,r⟩,hr,rfl⟩ := Set.notMem_compl_iff.mp hx
  have hy : y ∉ b.outside := by
    intro hy
    rw [depth_off _ hy,depth_on] at he
    exact (show r.val < 1 from hr).ne he
  obtain ⟨⟨l,s⟩,_,rfl⟩ := Set.notMem_compl_iff.mp hy
  rw [depth_on,depth_on] at he
  rw [move_on,move_on] at h
  rw [(Prod.mk.inj (b.inj h)).1,show r = s from Subtype.ext he]

lemma move_covers (t : I) (y : Y) (hy : t.val / 2 ≤ b.depth y) :
    ∃ x, b.move t x = y := by
  by_cases ho : y ∈ b.outside
  · exact ⟨y,b.move_off t ho⟩
  obtain ⟨⟨k,r⟩,_,rfl⟩ := Set.notMem_compl_iff.mp ho
  rw [depth_on] at hy
  have hp : 0 < 1 - t.val / 2 := by linarith [t.property.2]
  let s : I := ⟨(r.val - t.val / 2) / (1 - t.val / 2),
    div_nonneg (sub_nonneg.mpr hy) hp.le,(div_le_iff₀ hp).mpr (by linarith [r.property.2])⟩
  have hs : advance t s = r := by
    apply Subtype.ext
    change t.val / 2 + (1 - t.val / 2) * ((r.val - t.val / 2) / (1 - t.val / 2)) = r.val
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  exact ⟨b.f (k,s),by rw [move_on,hs]⟩

def slide : Slide Y where
  depth := b.depth
  cont := by
    have h := b.joint_continuous (fun _ p => p.2.val) (fun _ => (1:ℝ))
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)) continuous_const
      (fun _ _ => rfl)
    exact h.comp ((show Continuous (fun _ : Y => (0 : I)) from continuous_const).prodMk continuous_id)
  nonneg y := by
    induction y using b.byRegion
    · rename_i k r
      rw [depth_on]
      exact r.property.1
    · rename_i z hz
      rw [depth_off _ hz]
      norm_num
  move := b.move
  joint := by
    apply b.joint_continuous (fun t p => b.f (p.1,advance t p.2)) id _ continuous_id
    · intro t k
      have h : advance t 1 = 1 := Subtype.ext (by simp [advance])
      simp [h]
    · apply b.cont.comp
      apply Continuous.prodMk (continuous_fst.comp continuous_snd)
      apply Continuous.subtype_mk
      fun_prop
  start y := by
    induction y using b.byRegion
    · rename_i k r
      rw [move_on,show advance 0 r = r from Subtype.ext (by simp [advance])]
    · rename_i z hz; exact b.move_off 0 hz
  inj := b.move_inj
  shift := b.move_shift
  covers := b.move_covers

lemma zero_iff (y : Y) : b.slide.depth y = 0 ↔ ∃ k, b.f (k,0) = y := by
  change b.depth y = 0 ↔ _
  constructor
  · intro h
    by_cases ho : y ∈ b.outside
    · rw [depth_off _ ho] at h
      norm_num at h
    obtain ⟨⟨k,r⟩,_,rfl⟩ := Set.notMem_compl_iff.mp ho
    rw [depth_on] at h
    exact ⟨k,by rw [show r = 0 from Subtype.ext h]⟩
  · rintro ⟨k,rfl⟩
    exact b.depth_on k 0

end Band

namespace Slide

variable (a b : Slide Y)

def Preserves : Prop := ∀ t y, b.depth (a.move t y) = b.depth y

def combine (ha : a.Preserves b) (hb : b.Preserves a) : Slide Y where
  depth y := min (a.depth y) (b.depth y)
  cont := a.cont.min b.cont
  nonneg y := le_min (a.nonneg y) (b.nonneg y)
  move t y := b.move t (a.move t y)
  joint := b.joint.comp (continuous_fst.prodMk a.joint)
  start y := by rw [a.start,b.start]
  inj t := (b.inj t).comp (a.inj t)
  shift t y := by
    rw [hb t _,b.shift,ha t _,a.shift]
    have hp : 0 ≤ 1 - t.val / 2 := by linarith [t.property.2]
    rcases le_total (a.depth y) (b.depth y) with h|h
    · rw [min_eq_left h,min_eq_left (add_le_add_right (mul_le_mul_of_nonneg_left h hp) _)]
    · rw [min_eq_right h,min_eq_right (add_le_add_right (mul_le_mul_of_nonneg_left h hp) _)]
  covers t y hy := by
    obtain ⟨h,k⟩ := le_min_iff.mp hy
    obtain ⟨z,rfl⟩ := b.covers t y k
    rw [hb t _] at h
    obtain ⟨x,rfl⟩ := a.covers t z h
    exact ⟨x,rfl⟩

def includeTime (s : CollarTime) : I := ⟨s.val,s.property.1,s.property.2.le⟩

/-- Restrict the closed motion to the zero set and to times below one.
The half-depth threshold recovers the parameter even at a corner. -/
def toCollar [CompactSpace Y] [T2Space Y] (B : Set Y)
    (hB : ∀ y, y ∈ B ↔ a.depth y = 0) :
    P202Specs.RelativeFundamentalClass.Collar B := by
  have closed : IsClosed B := by
    rw [show B = {y | a.depth y = 0} from Set.ext hB]
    exact isClosed_eq a.cont continuous_const
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp closed.isCompact
  let f : B × I → Y := fun z => a.move z.2 z.1.val
  have cf : Continuous f := a.joint.comp (continuous_snd.prodMk
    (continuous_subtype_val.comp continuous_fst))
  have hd (z : B × I) : a.depth (f z) = z.2.val / 2 := by
    rw [show f z = a.move z.2 z.1.val from rfl, a.shift,
      (hB _).mp z.1.property,mul_zero,add_zero]
  have hf : Function.Injective f := by
    rintro ⟨x,t⟩ ⟨y,s⟩ h
    have he := congrArg a.depth h
    rw [hd,hd] at he
    have : t = s := Subtype.ext (by change t.val / 2 = s.val / 2 at he; linarith)
    subst s
    exact Prod.ext (Subtype.ext (a.inj t h)) rfl
  have ht : IsEmbedding includeTime :=
    IsEmbedding.subtypeVal.of_comp_iff.mp IsEmbedding.subtypeVal
  let g := f ∘ Prod.map (id : B → B) includeTime
  have hg : IsEmbedding g := (cf.isClosedEmbedding hf).isEmbedding.comp
    (IsEmbedding.id.prodMap ht)
  have hr : Set.range g = {y | a.depth y < 1/2} := by
    ext y
    constructor
    · rintro ⟨⟨x,t⟩,rfl⟩
      change a.depth (f (x,includeTime t)) < 1/2
      rw [hd]
      exact div_lt_div_of_pos_right t.property.2 (by norm_num)
    · intro hy
      change a.depth y < 1/2 at hy
      let t : CollarTime := ⟨2 * a.depth y,by linarith [a.nonneg y],by linarith⟩
      have ht' : (includeTime t).val / 2 = a.depth y := by
        change 2 * a.depth y / 2 = _
        ring
      obtain ⟨x,hx⟩ := a.covers (includeTime t) y ht'.le
      have hz : a.depth x = 0 := by
        have h := a.shift (includeTime t) x
        rw [hx,ht'] at h
        exact (mul_eq_zero.mp (show (1 - a.depth y) * a.depth x = 0 by linarith)).resolve_left
          (by linarith)
      exact ⟨(⟨x,(hB _).mpr hz⟩,t),hx⟩
  refine ⟨Set.range g,hr.symm ▸ isOpen_lt a.cont (continuous_const (y := (1/2:ℝ))),
    hg.toHomeomorph,fun x => a.start x.val⟩


lemma combine_zero (ha : a.Preserves b) (hb : b.Preserves a) (y : Y) :
    (a.combine b ha hb).depth y = 0 ↔ a.depth y = 0 ∨ b.depth y = 0 := by
  change min (a.depth y) (b.depth y) = 0 ↔ _
  rcases le_total (a.depth y) (b.depth y) with h|h
  · rw [min_eq_left h]
    exact ⟨Or.inl,fun e => e.elim id (fun hb => le_antisymm (h.trans hb.le) (a.nonneg _))⟩
  · rw [min_eq_right h]
    exact ⟨Or.inr,fun e => e.elim (fun ha => le_antisymm (h.trans ha.le) (b.nonneg _)) id⟩

end Slide

section Ends
variable {T : NormalMapSpec.Trace n A} {R : Representative n A} {t : ℝ}
  (c : NormalMapSpec.Collar T R t)

/-- Make the existence of a closed product collar uniform at either end. -/
theorem end_band (ht : t = 0 ∨ t = 1) (i : space R.M ⟶ TopCat.of T.W)
    (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x) :
    ∃ b : Band R.M.carrier T.W, ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧ δ < c.width ∧
      (∀ x r, (b.f (x,r)).val = (t + (1 - 2*t) * (δ * r.val), (i x).val.2)) ∧
      (∀ y : T.W, ∀ r : I, |y.val.1 - t| = δ * r.val → ∃ x, b.f (x,r) = y) := by
  let δ := c.width / 2
  have hd : 0 < δ := half_pos c.small.1
  have hl : δ < c.width := half_lt_self c.small.1
  have hu : δ < 1/2 := hl.trans c.small.2
  let H (r : I) := t + (1 - 2*t) * (δ * r.val)
  have hr (r : I) : δ * r.val ∈ Set.Icc (0:ℝ) δ :=
    ⟨mul_nonneg hd.le r.property.1,mul_le_of_le_one_right hd.le r.property.2⟩
  have hs (r : I) : H r ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨h,k⟩ := hr r
    unfold H
    rcases ht with h'|h' <;> rw [h'] <;> constructor <;> linarith
  have he (r : I) : |H r - t| = δ * r.val := by
    unfold H
    rcases ht with h'|h' <;> rw [h'] <;> simp [abs_of_nonneg hd.le,abs_of_nonneg r.property.1] <;> norm_num
  have ex (p : R.M × I) : ∃ y : T.W, y.val = (H p.2,(i p.1).val.2) := by
    obtain ⟨y,hy,_⟩ := c.product (H p.2) (hs p.2) (by rw [he]; exact (hr _).2.trans_lt hl) p.1
    exact ⟨y,by rw [hi]; exact hy⟩
  choose f hf using ex
  have cf : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous (fun p => (f p).val)
    simp only [hf]
    exact (show Continuous H by unfold H; fun_prop).comp continuous_snd |>.prodMk
      (continuous_snd.comp (continuous_subtype_val.comp (i.hom.continuous.comp continuous_fst)))
  have inj : Function.Injective f := by
    rintro ⟨x,r⟩ ⟨y,s⟩ h
    have h' : (H r,(i x).val.2) = (H s,(i y).val.2) :=
      (hf _).symm.trans ((congrArg Subtype.val h).trans (hf _))
    obtain ⟨e,g⟩ := Prod.mk.inj h'
    refine Prod.ext (R.b.regular.2.1.injective ?_) (Subtype.ext (mul_left_cancel₀ hd.ne' ?_))
    · ext k
      rw [hi,hi] at g
      have hq := congrFun g (Fin.cast c.spatial (Fin.castAdd c.pad k))
      simpa [Surgery.Normal.atEnd,resize] using hq
    · rw [← he,← he,e]
  have full (y : T.W) (r : I) (hy : |y.val.1 - t| = δ * r.val) : ∃ x, f (x,r) = y := by
    obtain ⟨x,hx⟩ := c.full y (hy.trans_lt ((hr r).2.trans_lt hl))
    refine ⟨x,Subtype.ext ?_⟩
    rw [hf,hi]
    refine Prod.ext ?_ hx.symm
    change H r = y.val.1
    have e := (he r).trans hy.symm
    have a := hs r
    have b := T.slab y
    rcases ht with h|h
    · rw [h,sub_zero,sub_zero,abs_of_nonneg a.1,abs_of_nonneg b.1] at e
      exact e
    · rw [h,abs_of_nonpos (sub_nonpos.mpr a.2),abs_of_nonpos (sub_nonpos.mpr b.2)] at e
      linarith
  have op : IsOpen (f '' {p | p.2.val < 1}) := by
    have eq : f '' {p | p.2.val < 1} = {y | |y.val.1 - t| < δ} := by
      ext y
      constructor
      · rintro ⟨⟨x,r⟩,h,rfl⟩
        change |(f (x,r)).val.1 - t| < δ
        rw [hf]
        exact (he r).trans_lt (mul_lt_of_lt_one_right hd h)
      · intro h
        change |y.val.1 - t| < δ at h
        have h' := (div_lt_one hd).mpr h
        let r : I := ⟨|y.val.1 - t| / δ,div_nonneg (abs_nonneg _) hd.le,h'.le⟩
        obtain ⟨x,hx⟩ := full y r (mul_div_cancel₀ _ hd.ne').symm
        exact ⟨(x,r),h',hx⟩
    rw [eq]
    exact isOpen_lt (((continuous_fst.comp continuous_subtype_val).sub continuous_const).abs)
      continuous_const
  exact ⟨⟨f,cf,inj,op⟩,δ,hd,hu,hl,fun x r => hf (x,r),full⟩
end Ends


theorem shrink {M : Manifold} [CompactSpace M] (V : Set M) (ho : IsOpen V) (hv : bd M ⊆ V) :
    ∃ b : Band (bd M) V, (∀ x, (b.f (x,0)).val = x.val) ∧
      (∀ z : V, z.val ∈ bd M → ∃ x, b.f (x,0) = z) := by
  let c := Surgery.Fundamental.collar M
  let K : Set (Interior (bd M)) := Subtype.val ⁻¹' Vᶜ
  have hk : IsCompact K := by
    apply IsInducing.subtypeVal.isCompact_preimage' ho.isClosed_compl.isCompact
    intro x hx
    exact ⟨⟨x,fun h => hx (hv h)⟩,rfl⟩
  obtain ⟨t,ht,ht',hs⟩ := P202.RelativeFundamentalClass.Collar.cores_cofinal c (closed_bd M).isCompact K hk
  let δ := t/2
  have hd : 0 < δ := half_pos ht
  have hl : δ < t := half_lt_self ht
  have hlt (r : I) : δ * r.val < t := (mul_le_of_le_one_right hd.le r.property.2).trans_lt hl
  let time (r : I) : CollarTime := ⟨δ*r.val,mul_nonneg hd.le r.property.1,(hlt r).trans ht'⟩
  have mem (p : bd M × I) : c.map (p.1,time p.2) ∈ V := by
    by_contra h
    let x : Interior (bd M) := ⟨c.map (p.1,time p.2),fun h' => h (hv h')⟩
    exact hs (show x ∈ K from h) ⟨(p.1,time p.2),hlt p.2,rfl⟩
  let f : bd M × I → V := fun p => ⟨_,mem p⟩
  have cf : Continuous f := by
    apply Continuous.subtype_mk
    exact c.map.continuous.comp (continuous_fst.prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  have inj : Function.Injective f := by
    intro p q h
    have he : c.homeomorph (p.1,time p.2) = c.homeomorph (q.1,time q.2) :=
      Subtype.ext (congrArg (fun v : V => v.val) h)
    obtain ⟨a,b⟩ := Prod.mk.inj (c.homeomorph.injective he)
    exact Prod.ext a (Subtype.ext (mul_left_cancel₀ hd.ne' (congrArg Subtype.val b)))
  have op : IsOpen (f '' {p | p.2.val < 1}) := by
    have eq : f '' {p | p.2.val < 1} = Subtype.val ⁻¹' c.earlyRegion δ := by
      ext z
      constructor
      · rintro ⟨⟨x,r⟩,hr,rfl⟩
        exact ⟨(x,time r),mul_lt_of_lt_one_right hd hr,rfl⟩
      · rintro ⟨⟨x,s⟩,hs,hz⟩
        have hl' : s.val / δ < 1 := (div_lt_one hd).mpr hs
        let r : I := ⟨s.val / δ,div_nonneg s.property.1 hd.le,hl'.le⟩
        have he : time r = s := Subtype.ext (mul_div_cancel₀ _ hd.ne')
        refine ⟨(x,r),hl',Subtype.ext ?_⟩
        change c.map (x,time r) = z.val
        rw [he]
        exact hz
    rw [eq]
    exact (P202.RelativeFundamentalClass.Collar.earlyRegion_isOpen c δ).preimage continuous_subtype_val
  have hz (x : bd M) : (f (x,0)).val = x.val := by
    change c.map (x,time 0) = x.val
    rw [show time 0 = collarZero from Subtype.ext (by simp [time,collarZero])]
    exact c.zero_section x
  exact ⟨⟨f,cf,inj,op⟩,hz,fun z h => ⟨⟨z.val,h⟩,Subtype.ext (hz _)⟩⟩

section Stationary
variable {R L : Representative n A} (w : FixedBordism R L)

/-- Closed product band along the side. The last condition says the
same radial parameter is available at every height above a spatial point. -/
theorem side_band (hs : StationarySide w)
    (Z : Set (IndexGeometry.TOP05.BordismSpec.V w.T.d)) (hZ : IsClosed Z)
    (avoid : ∀ p ∈ w.T.side, p.val.2 ∉ Z)
    (i : space R.M ⟶ TopCat.of w.T.W)
    (hi : ∀ x, (i x).val = Surgery.Normal.atEnd w.bottom x) :
    ∃ b : Band (I × bd R.M) w.T.W,
      (∀ y : w.T.W, y ∈ w.T.side ↔ ∃ k, b.f (k,0) = y) ∧
      (∀ k r, (b.f (k,r)).val.1 = k.1.val) ∧
      (∀ k r, (b.f (k,r)).val.2 ∉ Z) ∧
      ∀ k r (y : w.T.W), (b.f (k,r)).val.2 = y.val.2 → ∃ l, b.f (l,r) = y := by
  let _ := R.compact
  obtain ⟨U,V,ho,hu,hv,hb,huZ,e,he⟩ := side_product w i hi hs Z hZ avoid
  obtain ⟨a,ha,ha'⟩ := shrink (M := R.M) V hv hb
  let f : (I × bd R.M) × I → w.T.W :=
    fun z => (e (z.1.1,a.f (z.1.2,z.2))).val
  have cf : Continuous f := continuous_subtype_val.comp (e.continuous.comp
    ((continuous_fst.comp continuous_fst).prodMk (a.cont.comp
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
  have inj : Function.Injective f := by
    rintro ⟨⟨t,x⟩,r⟩ ⟨⟨s,y⟩,q⟩ h
    have h' : (t,a.f (x,r)) = (s,a.f (y,q)) := e.injective (Subtype.ext h)
    obtain ⟨rfl,h''⟩ := Prod.mk.inj h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (a.inj h'')
    rfl
  have op : IsOpen (f '' {p | p.2.val < 1}) := by
    let D := a.f '' {p | p.2.val < 1}
    have eq : f '' {p | p.2.val < 1} =
        Subtype.val '' (e '' (Prod.snd ⁻¹' D)) := by
      ext y
      constructor
      · rintro ⟨⟨⟨t,x⟩,r⟩,hr,rfl⟩
        exact ⟨_,⟨(t,a.f (x,r)),⟨(x,r),hr,rfl⟩,rfl⟩,rfl⟩
      · rintro ⟨_,⟨⟨t,v⟩,hv,rfl⟩,rfl⟩
        change v ∈ D at hv
        obtain ⟨⟨x,r⟩,hr,rfl⟩ := hv
        exact ⟨((t,x),r),hr,rfl⟩
    rw [eq]
    exact ho.isOpenMap_subtype_val _ (e.isOpenMap _ (a.early.preimage continuous_snd))
  refine ⟨⟨f,cf,inj,op⟩,?_,?_,?_,?_⟩
  · intro y
    constructor
    · intro hy
      obtain ⟨⟨t,v⟩,hv⟩ := e.surjective ⟨y,hu hy⟩
      have h : v.val ∈ bd R.M := (he t v).2.mp (by rw [hv]; exact hy)
      obtain ⟨x,rfl⟩ := ha' v h
      exact ⟨(t,x),congrArg (fun u : U => u.val) hv⟩
    · rintro ⟨⟨t,x⟩,rfl⟩
      exact (he t (a.f (x,0))).2.mpr (by rw [ha]; exact x.property)
  · rintro ⟨t,x⟩ r
    exact congrArg Prod.fst (he t (a.f (x,r))).1
  · exact fun k r => huZ _ (e (k.1,a.f (k.2,r))).property
  · rintro ⟨t,x⟩ r y hy
    let s : I := ⟨y.val.1,w.T.slab y⟩
    refine ⟨(s,x),Subtype.ext ((he s (a.f (x,r))).1.trans (Prod.ext rfl ?_))⟩
    exact (congrArg Prod.snd (he t (a.f (x,r))).1).symm.trans hy

end Stationary

namespace Band
variable [CompactSpace K] [CompactSpace Y] [T2Space Y] (b : Band K Y)

lemma depth_eq {x y : Y}
    (h : ∀ r : I, (∃ k, b.f (k,r) = x) ↔ ∃ k, b.f (k,r) = y) :
    b.slide.depth x = b.slide.depth y := by
  change b.depth x = b.depth y
  by_cases he : x ∈ b.outside
  · have hy : y ∈ b.outside := by
      rintro ⟨⟨k,r⟩,hr,e⟩
      obtain ⟨l,hl⟩ := (h r).mpr ⟨k,e⟩
      exact he ⟨(l,r),hr,hl⟩
    rw [depth_off _ he,depth_off _ hy]
  · obtain ⟨⟨k,r⟩,_,rfl⟩ := Set.notMem_compl_iff.mp he
    obtain ⟨l,rfl⟩ := (h r).mp ⟨k,rfl⟩
    rw [depth_on,depth_on]

lemma preserves (a : Slide Y) (h : ∀ k r s, a.depth (b.f (k,r)) = a.depth (b.f (k,s))) :
    b.slide.Preserves a := by
  intro t y
  change a.depth (b.move t y) = a.depth y
  induction y using b.byRegion
  · rename_i k r
    rw [move_on]
    exact h k _ _
  · rename_i z hz
    rw [move_off _ _ hz]

lemma depths_of_levels {Z : Type} (π : Y → Z)
    (h : ∀ k r y, π (b.f (k,r)) = π y → ∃ l, b.f (l,r) = y)
    (x y : Y) (he : π x = π y) : b.slide.depth x = b.slide.depth y := by
  apply b.depth_eq
  intro r
  constructor
  · rintro ⟨k,rfl⟩
    exact h k r y he
  · rintro ⟨k,rfl⟩
    exact h k r x he.symm

end Band

variable {T : NormalMapSpec.Trace n A}

lemma end_slide [CompactSpace T.W] (t : ℝ) (b : Band K T.W) [CompactSpace K]
    (δ : ℝ) (hd : 0 < δ) (hu : δ < 1/2)
    (h : ∀ k r, |(b.f (k,r)).val.1 - t| = δ * r.val)
    (full : ∀ y : T.W, ∀ r : I, |y.val.1 - t| = δ * r.val → ∃ k, b.f (k,r) = y) :
    (∀ y, b.slide.depth y = 0 ↔ y.val.1 = t) ∧
    (∀ x y : T.W, x.val.1 = y.val.1 → b.slide.depth x = b.slide.depth y) ∧
    (∀ y : T.W, 1/2 ≤ |y.val.1 - t| → b.slide.depth y = 1) := by
  refine ⟨?_,?_,?_⟩
  · intro y
    rw [b.zero_iff]
    constructor
    · rintro ⟨k,rfl⟩
      exact sub_eq_zero.mp (abs_eq_zero.mp ((h k 0).trans (mul_zero δ)))
    · intro he
      exact full y 0 (by simp [he])
  · apply b.depths_of_levels (fun y => y.val.1)
    intro k r y he
    change (b.f (k,r)).val.1 = y.val.1 at he
    exact full y r (by rw [← he,h])
  · intro y hy
    apply b.depth_off
    rintro ⟨⟨k,r⟩,hr,rfl⟩
    rw [h] at hy
    exact (not_lt_of_ge hy) ((mul_le_of_le_one_right hd.le r.property.2).trans_lt hu)

def boundarySet (T : NormalMapSpec.Trace n A) : Set T.W :=
  {y | (y.val.1 = 0 ∨ y.val.1 = 1) ∨ y ∈ T.side}

lemma closed_boundary (T : NormalMapSpec.Trace n A) : IsClosed (boundarySet T) := by
  have h : Continuous (fun y : T.W => y.val.1) := continuous_fst.comp continuous_subtype_val
  exact ((isClosed_eq h continuous_const).union (isClosed_eq h continuous_const)).union T.closedSide

/-- A single topological collar of the trace boundary, with the old
boundary and the corners included. -/
theorem controlled_collar {R L : Representative n A} (w : FixedBordism R L)
    (hs : StationarySide w)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x)
    (Z : Set (IndexGeometry.TOP05.BordismSpec.V w.T.d)) (hZ : IsClosed Z)
    (avoid : ∀ p ∈ w.T.side, p.val.2 ∉ Z) :
    ∃ (c : P202Specs.RelativeFundamentalClass.Collar (boundarySet w.T))
      (d e : ℝ), 0 < d ∧ 0 < e ∧ d < w.bottom.width ∧ e < w.top.width ∧
      (∀ (y : boundarySet w.T) (r : CollarTime), y.val.val.2 ∈ Z → y.val.val.1 = 0 →
        (c.map (y,r)).val = (d * r.val,y.val.val.2)) ∧
      (∀ (y : boundarySet w.T) (r : CollarTime), y.val.val.2 ∈ Z → y.val.val.1 = 1 →
        (c.map (y,r)).val = (1 - e * r.val,y.val.val.2)) := by
  let _ := R.compact
  let _ := L.compact
  let _ : CompactSpace w.T.W := isCompact_iff_compactSpace.mp w.T.compact
  let _ : CompactSpace (bd R.M) := isCompact_iff_compactSpace.mp (closed_bd R.M).isCompact
  obtain ⟨a,d,hd,hd',hdw,ha,fa⟩ := end_band w.bottom (Or.inl rfl) i0 h0
  obtain ⟨b,e,he,he',hew,hb,fb⟩ := end_band w.top (Or.inr rfl) i1 h1
  obtain ⟨s,hz,hg,hsZ,fs⟩ := side_band w hs Z hZ avoid i0 h0
  have da (k : R.M) (r : I) : |(a.f (k,r)).val.1 - 0| = d * r.val := by
    rw [ha]
    simp [abs_of_nonneg hd.le,abs_of_nonneg r.property.1]
  have db (k : L.M) (r : I) : |(b.f (k,r)).val.1 - 1| = e * r.val := by
    rw [hb]
    simp [abs_of_nonneg he.le,abs_of_nonneg r.property.1] <;> norm_num
  obtain ⟨za,ca,oa⟩ := end_slide (T := w.T) 0 a d hd hd' da fa
  obtain ⟨zb,cb,ob⟩ := end_slide (T := w.T) 1 b e he he' db fb
  have ab : a.slide.Preserves b.slide := by
    apply a.preserves
    have h (k : R.M) (r : I) : b.slide.depth (a.f (k,r)) = 1 := by
      apply ob
      rw [ha]
      exact le_trans (by dsimp; linarith [mul_le_of_le_one_right hd.le r.property.2])
        (neg_le_abs _)
    exact fun k r t => (h k r).trans (h k t).symm
  have ba : b.slide.Preserves a.slide := by
    apply b.preserves
    have h (k : L.M) (r : I) : a.slide.depth (b.f (k,r)) = 1 := by
      apply oa
      rw [hb]
      exact le_trans (by dsimp; linarith [mul_le_of_le_one_right he.le r.property.2])
        (le_abs_self _)
    exact fun k r t => (h k r).trans (h k t).symm
  let ends := a.slide.combine b.slide ab ba
  have cs := s.depths_of_levels (fun y => y.val.2) fs
  have as' : a.slide.Preserves s.slide := by
    apply a.preserves
    intro k r t
    apply cs
    rw [ha,ha]
  have bs : b.slide.Preserves s.slide := by
    apply b.preserves
    intro k r t
    apply cs
    rw [hb,hb]
  have es : ends.Preserves s.slide := by
    intro t y
    exact (bs t _).trans (as' t y)
  have se : s.slide.Preserves ends := by
    apply s.preserves
    intro k r t
    have h := (hg k r).trans (hg k t).symm
    exact congrArg₂ min (ca _ _ h) (cb _ _ h)
  have hzero (y : w.T.W) : y ∈ boundarySet w.T ↔ (ends.combine s.slide es se).depth y = 0 := by
    rw [Slide.combine_zero,show ends.depth y = 0 ↔ _ from Slide.combine_zero _ _ ab ba y,
      za,zb,s.zero_iff,← hz]
    rfl
  let c := (ends.combine s.slide es se).toCollar (boundarySet w.T) hzero
  have formula (y : boundarySet w.T) (r : CollarTime) :
      c.map (y,r) = s.move (Slide.includeTime r)
        (b.move (Slide.includeTime r) (a.move (Slide.includeTime r) y.val)) := rfl
  have fixS (y : w.T.W) (hy : y.val.2 ∈ Z) (t : I) : s.move t y = y := by
    apply s.move_off
    rintro ⟨⟨k,r⟩,_,rfl⟩
    exact hsZ k r hy
  have fixA (y : w.T.W) (hy : y.val.1 = 1) (t : I) : a.move t y = y := by
    apply a.move_off
    rintro ⟨⟨k,r⟩,_,rfl⟩
    have h := da k r
    rw [hy] at h
    norm_num at h
    linarith [mul_le_of_le_one_right hd.le r.property.2]
  have fixB (y : w.T.W) (hy : y.val.1 < 1/2) (t : I) : b.move t y = y := by
    apply b.move_off
    rintro ⟨⟨k,r⟩,_,rfl⟩
    have h := db k r
    rw [abs_of_nonpos (by linarith)] at h
    linarith [mul_le_of_le_one_right he.le r.property.2]
  refine ⟨c,d/2,e/2,half_pos hd,half_pos he,(half_lt_self hd).trans hdw,(half_lt_self he).trans hew,?_,?_⟩
  · intro y r hy h
    obtain ⟨x,hx⟩ := fa y.val 0 (by simp [h])
    let z := Band.advance (Slide.includeTime r) 0
    have hlt : (a.f (x,z)).val.1 < 1/2 := by
      rw [ha]
      dsimp
      linarith [mul_le_of_le_one_right hd.le z.property.2]
    have hp : (a.f (x,z)).val.2 = y.val.val.2 := by rw [← hx,ha,ha]
    rw [formula,← hx,a.move_on,fixB _ hlt,fixS _ (hp.symm ▸ hy),ha,ha]
    simp [z,Band.advance,Slide.includeTime]
    <;> ring
  · intro y r hy h
    obtain ⟨x,hx⟩ := fb y.val 0 (by simp [h])
    let z := Band.advance (Slide.includeTime r) 0
    have hp : (b.f (x,z)).val.2 = y.val.val.2 := by rw [← hx,hb,hb]
    rw [formula,fixA _ h,← hx,b.move_on,fixS _ (hp.symm ▸ hy),hb,hb]
    simp [Band.advance,Slide.includeTime]
    <;> ring

theorem trace_collar {R L : Representative n A} (w : FixedBordism R L)
    (hs : StationarySide w)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x) :
    Nonempty (P202Specs.RelativeFundamentalClass.Collar (boundarySet w.T)) := by
  obtain ⟨c,_⟩ := controlled_collar w hs i0 i1 h0 h1 ∅ isClosed_empty (by simp)
  exact ⟨c⟩

theorem side_collar {R L : Representative n A} (w : FixedBordism R L)
    (hs : StationarySide w) (i : space R.M ⟶ TopCat.of w.T.W)
    (hi : ∀ x, (i x).val = Surgery.Normal.atEnd w.bottom x) :
    Nonempty (P202Specs.RelativeFundamentalClass.Collar w.T.side) := by
  let _ := R.compact
  let _ : CompactSpace w.T.W := isCompact_iff_compactSpace.mp w.T.compact
  let _ : CompactSpace (bd R.M) := isCompact_iff_compactSpace.mp (closed_bd R.M).isCompact
  obtain ⟨s,hz,_,_,_⟩ := side_band w hs ∅ isClosed_empty (by simp) i hi
  exact ⟨s.slide.toCollar _ (fun y => (hz y).trans (s.zero_iff y).symm)⟩

open P202.RelativeFundamentalClass P202Specs.CompactOrientation
open P202Specs.LocalOrientation

/-- Local values detect the restriction to every compact away from S.
There is no need for the closed set S to be a collared boundary in B. -/
theorem compact_detection {B : Type} [TopologicalSpace B] [T2Space B]
    (S : Set B) (hs : IsClosed S) (atlas : P202Specs.LocalOrientation.Manifold n (Interior S))
    (g k : relativeHomology ℤ ℤ (boundaryPair B S) (n : ℤ))
    (h : ∀ x : Interior S, (FH n).map (interiorPointMap S x) g =
      (FH n).map (interiorPointMap S x) k)
    (K : Set (Interior S)) (hk : IsCompact K) :
    (FH n).map (relativeToCompact S K) g = (FH n).map (relativeToCompact S K) k := by
  let _ : IsIso ((FH n).map (compactSupportInclusion S K)) :=
    compactSupportInclusion_isIso ℤ S hs K hk n
  let e := (asIso ((FH n).map (compactSupportInclusion S K))).toLinearEquiv
  obtain ⟨a,ha⟩ := e.surjective ((FH n).map (relativeToCompact S K) g)
  obtain ⟨b,hb⟩ := e.surjective ((FH n).map (relativeToCompact S K) k)
  rw [← ha,← hb]
  apply congrArg e
  apply P202.CompactOrientation.localDetection ℤ n (Interior S) atlas K hk
  funext x
  let _ : IsIso ((FH n).map (interiorLocalInclusion S x.val)) :=
    interiorLocalInclusion_isIso ℤ S hs x.val n
  apply (asIso ((FH n).map (interiorLocalInclusion S x.val))).toLinearEquiv.injective
  change (FH n).map (interiorLocalInclusion S x.val) ((FH n).map (pointMap x.property) a) =
    (FH n).map (interiorLocalInclusion S x.val) ((FH n).map (pointMap x.property) b)
  change (FH n).map (compactSupportInclusion S K) a = _ at ha
  change (FH n).map (compactSupportInclusion S K) b = _ at hb
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,
    ← compactPoint_square S K x.val x.property,Functor.map_comp,
    ModuleCat.comp_apply,ModuleCat.comp_apply,ha,hb,← ModuleCat.comp_apply,
    ← ModuleCat.comp_apply,← Functor.map_comp,relativePoint_square S K x.val x.property]
  exact h x.val

def edge (B S : Set Y) : Set B := Subtype.val ⁻¹' S

def boundaryIn (B S : Set Y) : boundaryPair B (edge B S) ⟶ boundaryPair Y S :=
  ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,fun _ h => h⟩

/-- After inclusion in the trace modulo S, equality can be tested away
from S. Enlarge S inside the trace, so no collar of S in B is needed. -/
theorem detect_in_trace [CompactSpace Y] [T2Space Y]
    (B S : Set Y) (hb : IsClosed B) (hs : IsClosed S)
    (c : P202Specs.RelativeFundamentalClass.Collar S)
    (atlas : P202Specs.LocalOrientation.Manifold n (Interior (edge B S)))
    (g k : relativeHomology ℤ ℤ (boundaryPair B (edge B S)) (n : ℤ))
    (h : ∀ x : Interior (edge B S), (FH n).map (interiorPointMap (edge B S) x) g =
      (FH n).map (interiorPointMap (edge B S) x) k) :
    (FH n).map (boundaryIn B S) g = (FH n).map (boundaryIn B S) k := by
  let _ : CompactSpace B := isCompact_iff_compactSpace.mp hb.isCompact
  let E := c.earlyRegion 1
  have he : IsOpen E := P202.RelativeFundamentalClass.Collar.earlyRegion_isOpen c 1
  have se : S ⊆ E := P202.RelativeFundamentalClass.Collar.boundary_subset_earlyRegion c zero_lt_one
  let K : Set (Interior (edge B S)) := {x | x.val.val ∉ E}
  have hk : IsCompact K := by
    apply IsInducing.subtypeVal.isCompact_preimage'
      (he.isClosed_compl.preimage (show Continuous (fun x : B => x.val) from continuous_subtype_val)).isCompact
    intro x hx
    exact ⟨⟨x,fun hx' => hx (se hx')⟩,rfl⟩
  let j : supportedPair B (Subtype.val '' K) ⟶ boundaryPair Y E :=
    ⟨TopCat.ofHom ⟨Subtype.val,continuous_subtype_val⟩,by
      intro x hx
      by_contra hn
      exact hx ⟨⟨x,fun hx' => hn (se hx')⟩,hn,rfl⟩⟩
  let u := P202.RelativeFundamentalClass.Collar.boundaryToEarly c zero_lt_one
  have eq : boundaryIn B S ≫ u = relativeToCompact (edge B S) K ≫ j :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  let _ : IsIso ((FH n).map u) :=
    P202.RelativeFundamentalClass.Collar.relativeToEarly_isIso c ℤ zero_lt_one _
  apply (asIso ((FH n).map u)).toLinearEquiv.injective
  change (FH n).map u ((FH n).map (boundaryIn B S) g) =
    (FH n).map u ((FH n).map (boundaryIn B S) k)
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,eq,
    Functor.map_comp,ModuleCat.comp_apply,ModuleCat.comp_apply,
    compact_detection (edge B S) (hs.preimage continuous_subtype_val) atlas g k h K hk]

abbrev FreeEnds (T : NormalMapSpec.Trace n A) := Interior (edge (boundarySet T) T.side)

section Face
variable {t : ℝ} {R : Representative n A} (c : NormalMapSpec.Collar T R t)
    (ht : t = 0 ∨ t = 1) (i : space R.M ⟶ TopCat.of T.W)
    (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x)

include hi in
lemma end_height (x : R.M) : (i x).val.1 = t := congrArg Prod.fst (hi x)

include ht hi in
lemma end_side (x : R.M) : i x ∈ T.side ↔ x ∈ bd R.M := by
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := by rcases ht with e|e <;> simp [e]
  obtain ⟨p,hp,_,hs,_⟩ := c.product t ht' (by simpa using c.small.1) x
  rw [show i x = p from Subtype.ext ((hi x).trans hp.symm)]
  exact hs

def facePair : boundaryPair R.M (bd R.M) ⟶ boundaryPair (boundarySet T) (edge (boundarySet T) T.side) :=
  ⟨TopCat.ofHom ⟨fun x => ⟨i x,Or.inl (by rw [end_height c i hi]; exact ht)⟩,
    i.hom.continuous.subtype_mk _⟩,fun x hx => (end_side c ht i hi x).mpr hx⟩

def faceInterior (x : Interior (bd R.M)) : FreeEnds T :=
  ⟨(facePair c ht i hi).map x.val,fun h => x.property ((end_side c ht i hi x.val).mp h)⟩

include ht hi in
lemma range_face (y : FreeEnds T) :
    y ∈ Set.range (faceInterior c ht i hi) ↔ y.val.val.val.1 = t := by
  constructor
  · rintro ⟨x,rfl⟩
    exact end_height c i hi x.val
  · intro hy
    obtain ⟨x,hx⟩ := c.full y.val.val (by rw [hy]; simpa using c.small.1)
    have e : i x = y.val.val := Subtype.ext ((hi x).trans (Prod.ext hy.symm hx.symm))
    have hx' : x ∉ bd R.M := fun h => y.property (show y.val.val ∈ T.side by
      rw [← e]; exact (end_side c ht i hi x).mpr h)
    exact ⟨⟨x,hx'⟩,Subtype.ext (Subtype.ext e)⟩

lemma height_cases (y : FreeEnds T) : y.val.val.val.1 = 0 ∨ y.val.val.val.1 = 1 :=
  y.val.property.resolve_right y.property

include ht hi in
lemma face_open : IsOpenEmbedding (faceInterior c ht i hi) := by
  let _ := R.compact
  have hi' : Function.Injective i := by
    intro x y h
    apply R.b.regular.2.1.injective
    ext k
    have g : (i x).val.2 = (i y).val.2 := by rw [h]
    rw [hi,hi] at g
    have he := congrFun g (Fin.cast c.spatial (Fin.castAdd c.pad k))
    simpa [Surgery.Normal.atEnd,resize] using he
  constructor
  · apply IsEmbedding.subtypeVal.of_comp_iff.mp
    apply IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (i.hom.continuous.isClosedEmbedding hi').isEmbedding.comp IsEmbedding.subtypeVal
  · have eq : Set.range (faceInterior c ht i hi) = {y : FreeEnds T | y.val.val.val.1 ≠ 1 - t} := by
      ext y
      rw [range_face,Set.mem_setOf_eq]
      rcases height_cases y with h|h <;> rcases ht with e|e <;> rw [h,e] <;> norm_num
    rw [eq]
    have hc : Continuous (fun y : FreeEnds T => y.val.val.val.1) :=
      continuous_fst.comp (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val))
    exact isOpen_ne_fun hc continuous_const

include ht hi in
lemma face_chart (y : FreeEnds T) (hy : y.val.val.val.1 = t) :
    ∃ a : Chart n (FreeEnds T), y ∈ a.source := by
  obtain ⟨x,rfl⟩ := (range_face c ht i hi y).mpr hy
  obtain ⟨a,_,ha⟩ := (interiorAtlas R.dim).covers x
  let _ : Nonempty (Coordinate n) := ⟨coordinateOrigin n⟩
  exact ⟨a.lift_openEmbedding (face_open c ht i hi),⟨x,ha,rfl⟩⟩
end Face

def freeAtlas {R L : Representative n A} (w : FixedBordism R L)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x) :
    P202Specs.LocalOrientation.Manifold n (FreeEnds w.T) where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := Set.univ
  covers y := by
    rcases height_cases y with h|h
    · obtain ⟨c,hc⟩ := face_chart w.bottom (.inl rfl) i0 h0 y h
      exact ⟨c,Set.mem_univ _,hc⟩
    · obtain ⟨c,hc⟩ := face_chart w.top (.inr rfl) i1 h1 y h
      exact ⟨c,Set.mem_univ _,hc⟩

section Detection
open HomologicalComplex

theorem exactPair (B : Set Y) : P202Specs.ChainLES.DegreewiseShortExact
    (sequence (ordinaryFunctor ℤ ℤ) (boundaryPair Y B)) :=
  P202.RelativeSingularChains.sequence_shortExact _ _

def boundaryMod (B S : Set Y) (n : ℕ) :=
  homologyMap (projection (ordinaryFunctor ℤ ℤ) (boundaryPair B (edge B S))) (n : ℤ)

lemma boundaryMod_local (B S : Set Y)
    (a : P202Specs.SingularChains.homology ℤ ℤ (TopCat.of B) (n : ℤ))
    (x : Interior (edge B S)) :
    (FH n).map (interiorPointMap (edge B S) x) (boundaryMod B S n a) =
      absoluteLocalValues ℤ n a x.val := by
  rw [CollarLocalization.absoluteLocalValues_eq_projection]
  have h := congrArg (fun f => homologyMap f (n : ℤ))
    (projection_map (ordinaryFunctor ℤ ℤ) (interiorPointMap (edge B S) x))
  have hid : (ordinaryFunctor ℤ ℤ).map (interiorPointMap (edge B S) x).map = 𝟙 _ :=
    (ordinaryFunctor ℤ ℤ).map_id _
  rw [hid,Category.id_comp,homologyMap_comp] at h
  exact congrArg (fun f => f a) h

lemma boundaryMod_into (B S : Set Y)
    (a : P202Specs.SingularChains.homology ℤ ℤ (TopCat.of B) (n : ℤ)) :
    (FH n).map (boundaryIn B S) (boundaryMod B S n a) = intoTrace B S n a := by
  have h := congrArg (fun f => homologyMap f (n : ℤ))
    (projection_map (ordinaryFunctor ℤ ℤ) (boundaryIn B S))
  rw [homologyMap_comp,homologyMap_comp] at h
  exact congrArg (fun f => f a) h

theorem vanishes_of_connecting [CompactSpace Y] [T2Space Y]
    (B S : Set Y) (hb : IsClosed B) (hs : IsClosed S)
    (c : P202Specs.RelativeFundamentalClass.Collar S)
    (atlas : P202Specs.LocalOrientation.Manifold n (Interior (edge B S)))
    (g : relativeHomology ℤ ℤ (boundaryPair B (edge B S)) (n : ℤ))
    (u : relativeHomology ℤ ℤ (boundaryPair Y B) ((n+1 : ℕ) : ℤ))
    (h : ∀ x : Interior (edge B S), (FH n).map (interiorPointMap (edge B S) x) g =
      connectingLocalValues ℤ B (exactPair B) n u x.val) :
    (FH n).map (boundaryIn B S) g = 0 := by
  let a := boundaryHomSucc ℤ B (exactPair B) n u
  rw [detect_in_trace B S hb hs c atlas g (boundaryMod B S n a)
    (fun x => (h x).trans (boundaryMod_local B S a x).symm),boundaryMod_into]
  exact intoTrace_boundary B S _ n u
end Detection

def faceClass {T : NormalMapSpec.Trace (n+1) A} {t : ℝ} {R : Representative (n+1) A}
    (c : NormalMapSpec.Collar T R t) (ht : t = 0 ∨ t = 1)
    (i : space R.M ⟶ TopCat.of T.W) (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x) :=
  (FH (n+1)).map (facePair c ht i hi) (relativeEquiv (space R.M) (bd R.M) n R.z)

/-- Only the local connecting comparisons on the two open end faces
are needed. The conclusion is in the side-relative group of the trace. -/
theorem ends_of_local {R L : Representative (n+1) A} (w : FixedBordism R L)
    (hs : StationarySide w)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x)
    (u : relativeHomology ℤ ℤ (boundaryPair w.T.W (boundarySet w.T)) ((n+2 : ℕ) : ℤ))
    (h : ∀ x : FreeEnds w.T,
      (FH (n+1)).map (interiorPointMap (edge (boundarySet w.T) w.T.side) x)
        (faceClass w.top (.inr rfl) i1 h1 - faceClass w.bottom (.inl rfl) i0 h0) =
      connectingLocalValues ℤ (boundarySet w.T) (exactPair _) (n+1) u x.val) :
    endClass w.top (by simp) i1 h1 = endClass w.bottom (by simp) i0 h0 := by
  let _ : CompactSpace w.T.W := isCompact_iff_compactSpace.mp w.T.compact
  obtain ⟨c⟩ := side_collar w hs i0 h0
  have hz := vanishes_of_connecting _ _ (closed_boundary w.T) w.T.closedSide c
    (freeAtlas w i0 i1 h0 h1) _ u h
  rw [map_sub,sub_eq_zero] at hz
  unfold faceClass at hz
  rw [← ModuleCat.comp_apply,← ModuleCat.comp_apply,← Functor.map_comp,← Functor.map_comp] at hz
  exact hz

abbrev OpenTrace (T : NormalMapSpec.Trace n A) := Interior (boundarySet T)

lemma regular_patch (x : OpenTrace T) :
    Patch T.W x.val.val (n+1) 0 (T.tangent x.val) := by
  classical
  have h₁ : ¬ (x.val.val.1 = 0 ∨ x.val.val.1 = 1) := fun h => x.property (Or.inl h)
  have h₂ : x.val ∉ T.side := fun h => x.property (Or.inr h)
  simpa only [if_neg h₁,if_neg h₂,Nat.zero_add] using T.smooth x.val

/-- Each interior point has an ambient smooth parametrization which
is an open embedding into the trace itself. -/
lemma trace_param (x : OpenTrace T) :
    ∃ (g : V (n+1) → Ambient T.d) (U : Set (V (n+1))) (_ : IsOpen U) (h : 0 ∈ U)
      (f : U → T.W), IsOpenEmbedding f ∧ f ⟨0,h⟩ = x.val ∧
      (∀ z, (f z).val = g z.val) ∧ ContDiffOn ℝ ∞ g U ∧
      Function.Injective (fderiv ℝ g 0) ∧
      T.tangent x.val = LinearMap.range (fderiv ℝ g 0).toLinearMap := by
  obtain ⟨_,g,U,O,ho,hz,hO,_,hg,hd,he,hi,ht,hW⟩ := regular_patch x
  simp at hW
  have mem (z : U) : g z.val ∈ T.W ∩ O := by
    rw [hW]
    exact ⟨z.val,z.property,rfl⟩
  let f : U → T.W := fun z => ⟨g z.val,(mem z).1⟩
  have hr : Set.range f = Subtype.val ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      exact (mem z).2
    · intro hy
      obtain ⟨z,hz',h⟩ := (show y.val ∈ g '' U from hW ▸
        (show y.val ∈ T.W ∩ O from ⟨y.property,hy⟩))
      exact ⟨⟨z,hz'⟩,Subtype.ext h⟩
  exact ⟨g,U,ho,hz,f,⟨IsEmbedding.subtypeVal.of_comp_iff.mp he,
    hr.symm ▸ hO.preimage continuous_subtype_val⟩,Subtype.ext hg,fun _ => rfl,hd,hi,ht⟩

def traceAtlas (T : NormalMapSpec.Trace n A) :
    P202Specs.LocalOrientation.Manifold (n+1) (OpenTrace T) where
  hausdorff := inferInstance
  secondCountable := inferInstance
  atlas := Set.univ
  covers x := by
    obtain ⟨g,U,ho,hz,f,he,hf,_⟩ := trace_param x
    let _ : Nonempty U := ⟨⟨0,hz⟩⟩
    let _ : Nonempty (Coordinate (n+1)) := ⟨coordinateOrigin _⟩
    let a : Chart (n+1) U := (ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
      (fun p : U => p.val)).transHomeomorph (Homeomorph.Set.univ (V (n+1))).symm
    let W : TopologicalSpace.Opens T.W := ⟨(boundarySet T)ᶜ,(closed_boundary T).isOpen_compl⟩
    let c := a.lift_openEmbedding he
    refine ⟨c.subtypeRestr (s := W) ⟨x⟩,Set.mem_univ _,?_⟩
    have h : x.val ∈ c.source := ⟨⟨0,hz⟩,Set.mem_univ _,hf⟩
    simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using h

section Values
variable {T : NormalMapSpec.Trace (n+1) A} {R : Representative (n+1) A} {t : ℝ}
    (c : NormalMapSpec.Collar T R t) (ht : t = 0 ∨ t = 1)
    (i : space R.M ⟶ TopCat.of T.W) (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x)

lemma absent_face (y : FreeEnds T) (hy : y.val.val.val.1 ≠ t) :
    (FH (n+1)).map (interiorPointMap (edge (boundarySet T) T.side) y)
      (faceClass c ht i hi) = 0 := by
  unfold faceClass
  rw [← ModuleCat.comp_apply,← Functor.map_comp]
  have h : ∀ x, ((facePair c ht i hi ≫ interiorPointMap (edge (boundarySet T) T.side) y).map x)
      ∈ (localPair (boundarySet T) y.val).subspace := by
    intro x he
    change (facePair c ht i hi).map x = y.val at he
    apply hy
    rw [← he]
    exact end_height c i hi x
  have hh := P202.Homology.TorusHomology.relativeHomologyMap_eq_zero_of_range_subset
    ℤ ℤ _ h ((n+1 : ℕ) : ℤ)
  unfold FH
  rw [hh]
  rfl

def facePoint (x : Interior (bd R.M)) :
    localPair (Interior (bd R.M)) x ⟶
      localPair (boundarySet T) (faceInterior c ht i hi x).val :=
  ⟨TopCat.ofHom ⟨fun z => (faceInterior c ht i hi z).val,
      continuous_subtype_val.comp (face_open c ht i hi).continuous⟩,
    fun _ h e => h ((face_open c ht i hi).injective (Subtype.ext e))⟩

lemma face_value (D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x)
    (x : Interior (bd R.M)) :
    (FH (n+1)).map (interiorPointMap (edge (boundarySet T) T.side) (faceInterior c ht i hi x))
      (faceClass c ht i hi) =
      (FH (n+1)).map (facePoint c ht i hi x) (localChoice D x) := by
  have hinj : Function.Injective i := by
    intro a b h
    apply R.b.regular.2.1.injective
    ext k
    have g : (i a).val.2 = (i b).val.2 := by rw [h]
    rw [hi,hi] at g
    have he := congrFun g (Fin.cast c.spatial (Fin.castAdd c.pad k))
    simpa [Surgery.Normal.atEnd,resize] using he
  let j : localPair R.M x.val ⟶ localPair (boundarySet T) (faceInterior c ht i hi x).val :=
    ⟨(facePair c ht i hi).map,fun _ h e => h (hinj (congrArg (fun p : boundarySet T => p.val) e))⟩
  have e₁ : facePair c ht i hi ≫
      interiorPointMap (edge (boundarySet T) T.side) (faceInterior c ht i hi x) =
      interiorPointMap (bd R.M) x ≫ j := P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  have e₂ : interiorLocalInclusion (bd R.M) x ≫ j = facePoint c ht i hi x :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  let _ := R.compact
  have hv := fundamentalClass_hasInteriorValues ℤ (n+1) R.M (bd R.M) (closed_bd R.M)
    (Surgery.Fundamental.collar R.M) (interiorAtlas R.dim)
    ⟨localChoice D,compatible_localChoice R.b.regular D⟩ isCompact_univ x
  unfold faceClass
  rw [end_fundamental R D,← ModuleCat.comp_apply,← Functor.map_comp,e₁,
    Functor.map_comp,ModuleCat.comp_apply,← e₂,Functor.map_comp,ModuleCat.comp_apply]
  exact congrArg (fun z => (FH (n+1)).map j z) hv
end Values

/-- A single geometric outward box at the marked point suffices.
The collar and chart can be selected separately at each point. -/
def OutwardAt (B : Set Y) (q : ℕ) (o : LocalChoice ℤ (q+1) (Interior B))
    (y : B) (v : LocalGroup ℤ B y q) : Prop :=
  ∃ (c : P202Specs.RelativeFundamentalClass.Collar B) (b : LocalChoice ℤ q B)
    (f : C(V q,B)) (hf : IsOpenEmbedding f),
    f 0 = y ∧ b y = v ∧
    P202Specs.RelativeFundamentalClass.BoundaryOrientation.IsOutwardInBox ℤ (V q) B c q o b f hf

lemma OutwardAt.connecting [T2Space Y] {B : Set Y} {q : ℕ}
    {o : LocalChoice ℤ (q+1) (Interior B)} {y : B} {v : LocalGroup ℤ B y q}
    (h : OutwardAt B q o y v)
    (u : relativeHomology ℤ ℤ (boundaryPair Y B) ((q+1 : ℕ) : ℤ))
    (hu : HasInteriorValues ℤ B (q+1) o u) :
    v = connectingLocalValues ℤ B (exactPair B) q u y := by
  obtain ⟨c,b,f,hf,rfl,rfl,hb⟩ := h
  exact (P202.RelativeFundamentalClass.BoundaryOrientation.outwardInBox_iff_local_boundary
    ℤ c q o b f hf (exactPair B) u hu).mp hb

theorem ends_of_outward {R L : Representative (n+1) A} (w : FixedBordism R L)
    (hs : StationarySide w)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x)
    (o : P202Specs.LocalOrientation.Orientation ℤ (traceAtlas w.T))
    (D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x)
    (E : ∀ x : L.M, x ∉ bd L.M → LocalData L.M L.o L.b.emb L.dim x)
    (lo : ∀ x : Interior (bd R.M), OutwardAt (boundarySet w.T) (n+1) o.val
      (faceInterior w.bottom (.inl rfl) i0 h0 x).val
      (-((FH (n+1)).map (facePoint w.bottom (.inl rfl) i0 h0 x) (localChoice D x))))
    (hi : ∀ x : Interior (bd L.M), OutwardAt (boundarySet w.T) (n+1) o.val
      (faceInterior w.top (.inr rfl) i1 h1 x).val
      ((FH (n+1)).map (facePoint w.top (.inr rfl) i1 h1 x) (localChoice E x))) :
    endClass w.top (by simp) i1 h1 = endClass w.bottom (by simp) i0 h0 := by
  let _ : CompactSpace w.T.W := isCompact_iff_compactSpace.mp w.T.compact
  obtain ⟨c⟩ := trace_collar w hs i0 i1 h0 h1
  obtain ⟨u,hu,_⟩ := (interiorClass ℤ (n+2) w.T.W (boundarySet w.T)
    (closed_boundary w.T) c (traceAtlas w.T) o isCompact_univ).1
  apply ends_of_local w hs i0 i1 h0 h1 u
  intro y
  rw [map_sub]
  rcases height_cases y with h|h
  · rw [absent_face w.top (.inr rfl) i1 h1 y (by rw [h]; norm_num),zero_sub]
    obtain ⟨x,rfl⟩ := (range_face w.bottom (.inl rfl) i0 h0 y).mpr h
    rw [face_value w.bottom (.inl rfl) i0 h0 D]
    exact (lo x).connecting u hu
  · rw [absent_face w.bottom (.inl rfl) i0 h0 y (by rw [h]; norm_num),sub_zero]
    obtain ⟨x,rfl⟩ := (range_face w.top (.inr rfl) i1 h1 y).mpr h
    rw [face_value w.top (.inr rfl) i1 h1 E]
    exact (hi x).connecting u hu

/-- For any chart in an open end face, choose a collar whose entire
closed test prism is the given spatial chart times affine height.
Stationarity prevents any side point from projecting onto that disk. -/
theorem product_box {R L : Representative n A} (w : FixedBordism R L)
    (hs : StationarySide w)
    (i0 : space R.M ⟶ TopCat.of w.T.W) (i1 : space L.M ⟶ TopCat.of w.T.W)
    (h0 : ∀ x, (i0 x).val = Surgery.Normal.atEnd w.bottom x)
    (h1 : ∀ x, (i1 x).val = Surgery.Normal.atEnd w.top x)
    (t : ℝ) (ht : t = 0 ∨ t = 1) (f : C(V n,boundarySet w.T))
    (hf : ∀ v, (f v).val.val.1 = t) (hfree : ∀ v, (f v).val ∉ w.T.side) :
    ∃ (c : P202Specs.RelativeFundamentalClass.Collar (boundarySet w.T))
      (a : ℝ), 0 < a ∧ a < (if t = 0 then w.bottom.width else w.top.width) ∧ ∀ z : I × P202Specs.RelativeFundamentalClass.Disk.UnitDisk (V n),
        (P202Specs.RelativeFundamentalClass.CollarChart.boxMap c f z).val =
          (t + (1 - 2*t) * (a * z.1.val),(f z.2.val).val.val.2) := by
  let g := fun v : V n => (f v).val.val.2
  have cg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp f.continuous))
  let Z := g '' Metric.closedBall (0 : V n) 1
  have hZ : IsClosed Z := ((isCompact_closedBall (0 : V n) 1).image cg).isClosed
  have avoid : ∀ p ∈ w.T.side, p.val.2 ∉ Z := by
    obtain ⟨U,_,hu,stat⟩ := hs
    rintro p hp ⟨v,_,hv⟩
    obtain ⟨q,_,he,hq,_⟩ := stat p (hu hp) (f v).val.val.1 (w.T.slab (f v).val)
    have eq : (f v).val = q := by
      apply Subtype.ext
      rw [he]
      exact Prod.ext rfl hv
    exact hfree v (eq.symm ▸ hq.mp hp)
  obtain ⟨c,d,e,hd,he,hdw,hew,lo,hi⟩ := controlled_collar w hs i0 i1 h0 h1 Z hZ avoid
  let τ (r : I) : CollarTime :=
    ⟨r.val / 4,div_nonneg r.property.1 (by norm_num),by linarith [r.property.2]⟩
  rcases ht with rfl|rfl
  · refine ⟨c,d/4,by positivity,by rw [if_pos rfl]; linarith,fun z => ?_⟩
    refine (lo (f z.2.val) (τ z.1) ⟨_,z.2.property,rfl⟩ (hf _)).trans ?_
    refine Prod.ext ?_ rfl
    dsimp [τ]
    ring
  · refine ⟨c,e/4,by positivity,by rw [if_neg one_ne_zero]; linarith,fun z => ?_⟩
    refine (hi (f z.2.val) (τ z.1) ⟨_,z.2.property,rfl⟩ (hf _)).trans ?_
    refine Prod.ext ?_ rfl
    dsimp [τ]
    ring

namespace Coordinates
open JointTopology.Orientation JointTopology.LinearSignSpec
open P202Specs.LocalOrientation
open JointTopology.DChartSign
open private smaller smallerIso from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DChartSign

variable {m : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An immersion can be cancelled on the target side of a C¹ test. -/
lemma cancel_immersion {f : V m → E} {z : V m}
    (hf : ContDiffAt ℝ 1 f z) (hi : Function.Injective (fderiv ℝ f z))
    {g : V m → V m} (hg : ContinuousAt g 0) (hz : g 0 = z)
    (h : ContDiffAt ℝ 1 (f ∘ g) 0) : ContDiffAt ℝ 1 g 0 := by
  obtain ⟨Q,hQ⟩ := (fderiv ℝ f z).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := Q.toContinuousLinearMap
  let F := L ∘ f
  have hc : ContDiffAt ℝ 1 F z := L.contDiff.contDiffAt.comp z hf
  have hD : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ (V m)).toContinuousLinearMap z := by
    have he : L.comp (fderiv ℝ f z) =
        (ContinuousLinearEquiv.refl ℝ (V m)).toContinuousLinearMap :=
      ContinuousLinearMap.ext fun v => DFunLike.congr_fun hQ v
    rw [← he]
    exact L.hasFDerivAt.comp z (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hF : ContDiffAt ℝ 1 (F ∘ g) 0 := L.contDiff.contDiffAt.comp 0 h
  have hl := hc.to_localInverse hD one_ne_zero
  have he : (F ∘ g) 0 = F z := by rw [Function.comp_apply,hz]
  rw [← he] at hl
  have ha := hl.comp 0 hF
  apply ha.congr_of_eventuallyEq
  let b := hc.toOpenPartialHomeomorph F hD one_ne_zero
  have hb : z ∈ b.source := hc.mem_toOpenPartialHomeomorph_source hD one_ne_zero
  filter_upwards [hg.preimage_mem_nhds (show b.source ∈ 𝓝 (g 0) by
    rw [hz]; exact b.open_source.mem_nhds hb)] with v hv
  exact (b.left_inv hv).symm

def ambient (e : P → E) (c : Chart m P) (v : V m) :=
  e (c.symm ⟨v,Set.mem_univ _⟩)

def slope (e : P → E) (c : Chart m P) (p : P) :=
  fderiv ℝ (ambient e c) (c p).val

structure Regular (e : P → E) (c : Chart m P) (p : P) : Prop where
  mem : p ∈ c.source
  smooth : ContDiffAt ℝ 1 (ambient e c) (c p).val
  inj : Function.Injective (slope e c p)

variable {e : P → E} {c d : Chart m P} {p : P}

lemma Regular.near (h : Regular e c p) :
    ContinuousAt (slope e c) p ∧ ∀ᶠ q in 𝓝 p, Regular e c q := by
  have hc : ContinuousAt (fun q => (c q).val) p :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt h.mem)
  have hd : ContinuousAt (slope e c) p :=
    (h.smooth.continuousAt_fderiv one_ne_zero).comp (f := fun q => (c q).val) hc
  refine ⟨hd,?_⟩
  filter_upwards [c.open_source.mem_nhds h.mem, hc.eventually (h.smooth.eventually (by simp)),
    hd.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds h.inj)] with q hq ha hb
  exact ⟨hq,ha,hb⟩

def changeCoord (c d : Chart m P) (x : c.source) (v : V m) : V m :=
  (d (c.symm (shift c x v))).val - (d x.val).val

lemma overlap (hc : Regular e c p) (hd : Regular e d p) :
    ∃ L : V m ≃L[ℝ] V m,
      JointTopology.ChartSignSpec.Germ (changeCoord c d ⟨p,hc.mem⟩) L ∧
        slope e c p = (slope e d p).comp L.toContinuousLinearMap := by
  let x : c.source := ⟨p,hc.mem⟩
  let u := fun v : V m => c.symm (shift c x v)
  have hz : shift c x 0 = c p := Subtype.ext (zero_add _)
  have hu : u 0 = p := by unfold u; rw [hz,c.left_inv hc.mem]
  have cu : ContinuousAt u 0 := (c.continuousAt_symm (hz.symm ▸ c.map_source hc.mem)).comp
    ((continuous_id.add continuous_const).subtype_mk _).continuousAt
  let g := fun v => (d (u v)).val
  have hg : g 0 = (d p).val := by simp [g,hu]
  have cg : ContinuousAt g 0 := continuous_subtype_val.continuousAt.comp
    ((d.continuousAt (show u 0 ∈ d.source by rw [hu]; exact hd.mem)).comp cu)
  let a := fun v : V m => v + (c p).val
  have ha : a 0 = (c p).val := zero_add _
  have he : ambient e d ∘ g =ᶠ[𝓝 0] ambient e c ∘ a := by
    filter_upwards [cu.preimage_mem_nhds (show d.source ∈ 𝓝 (u 0) by
      rw [hu]; exact d.open_source.mem_nhds hd.mem)] with v hv
    exact congrArg e (d.left_inv hv)
  have hc' : ContDiffAt ℝ 1 (ambient e c) (a 0) := ha.symm ▸ hc.smooth
  have h₁ : ContDiffAt ℝ 1 (ambient e d ∘ g) 0 :=
    (hc'.comp 0 (show ContDiffAt ℝ 1 a 0 from
      contDiffAt_id.add contDiffAt_const)).congr_of_eventuallyEq he
  have h₂ := cancel_immersion hd.smooth hd.inj cg hg h₁
  have h₃ : slope e c p = (slope e d p).comp (fderiv ℝ g 0) := by
    have hl : HasFDerivAt (ambient e c) (slope e c p) (a 0) := by
      rw [ha]; exact (hc.smooth.differentiableAt one_ne_zero).hasFDerivAt
    have hr : HasFDerivAt (ambient e d) (slope e d p) (g 0) := by
      rw [hg]; exact (hd.smooth.differentiableAt one_ne_zero).hasFDerivAt
    have hL := hl.comp 0 (show HasFDerivAt a (ContinuousLinearMap.id ℝ _) 0 from
      (hasFDerivAt_id _).add_const (c p).val)
    have hR := hr.comp 0 (h₂.differentiableAt one_ne_zero).hasFDerivAt
    rw [ContinuousLinearMap.comp_id] at hL
    exact hL.unique (hR.congr_of_eventuallyEq he.symm)
  have inj : Function.Injective (fderiv ℝ g 0) := by
    intro v w h
    apply hc.inj
    rw [h₃]
    exact congrArg (slope e d p) h
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ g 0).toLinearMap) rfl).mp inj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ g 0)
    (LinearMap.ker_eq_bot.mpr inj) (LinearMap.range_eq_top.mpr sur)
  refine ⟨L,⟨?_,h₂.sub contDiffAt_const,?_⟩,h₃⟩
  · exact sub_eq_zero.mpr hg
  · exact (h₂.differentiableAt one_ne_zero).hasFDerivAt.sub_const (d p).val


lemma chart_change (A : P202Specs.LocalOrientation.Manifold m P)
    (hc : p ∈ c.source) (hd : p ∈ d.source)
    (L : V m ≃L[ℝ] V m)
    (hL : JointTopology.ChartSignSpec.Germ (changeCoord c d ⟨p,hc⟩) L)
    (v : LocalGroup ℤ P p m) :
    chartValue A d ⟨p,hd⟩ v = detSign L • chartValue A c ⟨p,hc⟩ v := by
  let x : c.source := ⟨p,hc⟩
  let y : d.source := ⟨p,hd⟩
  let U := domain c x
  let u := fun z : V m => c.symm (shift c x z)
  have hz : shift c x 0 = c p := Subtype.ext (zero_add _)
  have hu : u 0 = p := by unfold u; rw [hz,c.left_inv hc]
  have cu : ContinuousAt u 0 := (c.continuousAt_symm (hz.symm ▸ c.map_source hc)).comp
    ((continuous_id.add continuous_const).subtype_mk _).continuousAt
  obtain ⟨W,hW,ho,hw⟩ := mem_nhds_iff.mp (cu.preimage_mem_nhds
    (show d.source ∈ 𝓝 (u 0) by rw [hu]; exact d.open_source.mem_nhds hd))
  let B : JointTopology.ChartSignSpec.Patch (V m) :=
    ⟨W ∩ U.carrier,ho.inter U.isOpen,hw,U.origin⟩
  have hs : B.carrier ⊆ U.carrier := Set.inter_subset_right
  let t := smaller (B := B) (U := U) hs ≫ (chartIso c x).inv
  let j := t ≫ chartInclusion c x
  let q : B.cut.excised ⟶ chartLocalPair d y :=
    ⟨TopCat.ofHom ⟨fun z => ⟨j.map z,hW (show z.val ∈ W from
        (show z.val ∈ B.carrier from not_not.mp z.property).1)⟩,
      j.map.hom.continuous.subtype_mk _⟩,
      fun z hv he => j.mapsTo hv he⟩
  let F := FH m
  have hi : IsIso (F.map (smaller (B := B) (U := U) hs)) :=
    smallerIso ℤ (B := B) (U := U) hs _
  have hj : IsIso (F.map j) := by
    have : IsIso (F.map (chartInclusion c x)) :=
      P202.LocalOrientation.chartExcision ℤ _ _ A c x _
    unfold j t
    rw [CategoryTheory.Functor.map_comp,CategoryTheory.Functor.map_comp]
    infer_instance
  obtain ⟨z,h⟩ := (ModuleCat.epi_iff_surjective (F.map j)).mp inferInstance v
  have hv : chartValue A c x v = F.map B.cut.inclusion z := by
    rw [← h]
    unfold j
    rw [CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,chartValue_apply,
      ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
    have eq : t ≫ JointTopology.OrientationSpec.centered c x = B.cut.inclusion := by
      have he : JointTopology.OrientationSpec.centered c x =
          (chartIso c x).hom ≫ U.cut.inclusion :=
        P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
      rw [he]
      unfold t
      rw [Category.assoc,Iso.inv_hom_id_assoc]
      exact P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
    rw [eq]
    rfl
  have hlin := (linearization ℤ _ _ _ L hL B (q ≫ JointTopology.OrientationSpec.centered d y)
    (fun _ => rfl) (m : ℤ)).2
  have hq : q ≫ chartInclusion d y = j := P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  change F.map (q ≫ JointTopology.OrientationSpec.centered d y) =
    F.map B.cut.inclusion ≫ F.map (induced L) at hlin
  change chartValue A d y v = detSign L • chartValue A c x v
  rw [hv,← h,← hq,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,chartValue_apply,
    ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp]
  change F.map (q ≫ JointTopology.OrientationSpec.centered d y) z = _
  rw [hlin,ModuleCat.comp_apply]
  exact linear_sign L _

/-- The sign of each tangent frame is computed in the ambient space.
Only regular inverse charts are used, even if the atlas contains other charts. -/
structure FrameSigns (e : P → E) (m : ℕ) where
  value : P → (V m →L[ℝ] E) → ℤ
  unit : ∀ p D, IsUnit (value p D)
  change : ∀ p (c : Chart m P) (L : V m ≃L[ℝ] V m),
    Regular e c p → value p ((slope e c p).comp L.toContinuousLinearMap) =
      detSign L * value p (slope e c p)
  stable : ∀ (c : Chart m P) p, Regular e c p →
    ∀ᶠ q in 𝓝 p, value q (slope e c q) = value p (slope e c p)

theorem orient (A : P202Specs.LocalOrientation.Manifold m P)
    (cover : ∀ p, ∃ c : Chart m P, c ∈ A.atlas ∧ Regular e c p)
    (s : FrameSigns e m) (z : LocalGroup ℤ (V m) 0 m) (hz : IsGenerator ℤ z) :
    ∃ o : P202Specs.LocalOrientation.Orientation ℤ A,
      ∀ (p : P) (c : Chart m P) (h : Regular e c p),
        chartValue A c ⟨p,h.mem⟩ (o.val p) = s.value p (slope e c p) • z := by
  choose c hc hr using cover
  let l : LocalChoice ℤ m P := fun p =>
    (chartValue A (c p) ⟨p,(hr p).mem⟩).symm (s.value p (slope e (c p) p) • z)
  have gen (p : P) : IsGenerator ℤ (l p) := by
    apply (P202.LocalOrientation.generator_map_iff ℤ
      (chartValue A (c p) ⟨p,(hr p).mem⟩).symm _).mpr
    have h := (P202.LocalOrientation.generator_smul_unit ℤ (s.unit p (slope e (c p) p)).unit z).mpr hz
    exact (congrArg (IsGenerator ℤ) (int_smul_eq_zsmul
      (inferInstance : Module ℤ (LocalGroup ℤ (V m) 0 m)) (s.value p (slope e (c p) p)) z)).mp h
  have eq (p : P) (d : Chart m P) (h : Regular e d p) :
      chartValue A d ⟨p,h.mem⟩ (l p) = s.value p (slope e d p) • z := by
    obtain ⟨L,hL,hD⟩ := overlap (hr p) h
    have hsq : detSign L * detSign L = 1 := by unfold detSign; split <;> norm_num
    rw [chart_change A (hr p).mem h.mem L hL]
    unfold l
    rw [LinearEquiv.apply_symm_apply,hD,s.change p d L h,← mul_smul,← mul_assoc,hsq,one_mul]
  refine ⟨⟨l,orientation_of_chartValues l gen ?_⟩,eq⟩
  intro p
  refine ⟨c p,hc p,(hr p).mem,?_⟩
  filter_upwards [(hr p).near.2,s.stable (c p) p (hr p)] with q hq hs
  intro _
  rw [eq q _ hq,eq p _ (hr p),hs]

def position (T : NormalMapSpec.Trace n A) (p : OpenTrace T) : Ambient T.d := p.val.val

lemma regular_chart (x : OpenTrace T) :
    ∃ c : Chart (n+1) (OpenTrace T), Regular (position T) c x ∧
      T.tangent x.val = LinearMap.range (slope (position T) c x).toLinearMap := by
  obtain ⟨g,U,ho,hz,f,he,hf,hg,hd,hi,ht⟩ := trace_param x
  let _ : Nonempty U := ⟨⟨0,hz⟩⟩
  let _ : Nonempty (Coordinate (n+1)) := ⟨coordinateOrigin _⟩
  let a : Chart (n+1) U := (ho.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (fun p : U => p.val)).transHomeomorph (Homeomorph.Set.univ (V (n+1))).symm
  let W : TopologicalSpace.Opens T.W := ⟨(boundarySet T)ᶜ,(closed_boundary T).isOpen_compl⟩
  let b := a.lift_openEmbedding he
  let c : Chart (n+1) (OpenTrace T) := b.subtypeRestr (s := W) ⟨x⟩
  have hc : x ∈ c.source := by
    have h : x.val ∈ b.source := ⟨⟨0,hz⟩,Set.mem_univ _,hf⟩
    simpa only [c,OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using h
  have ce : c x = coordinateOrigin _ := by
    change b x.val = _
    rw [← hf]
    exact a.lift_openEmbedding_apply he
  have cz : (c x).val = 0 := congrArg Subtype.val ce
  let inc := fun v : V (n+1) => (⟨v,Set.mem_univ _⟩ : Coordinate (n+1))
  have ci : Continuous inc := continuous_id.subtype_mk _
  have eq : ambient (position T) c =ᶠ[𝓝 0] g := by
    have hm : inc 0 ∈ c.target := by change coordinateOrigin _ ∈ c.target; rw [← ce]; exact c.map_source hc
    filter_upwards [ho.mem_nhds hz,ci.continuousAt.preimage_mem_nhds
      (c.open_target.mem_nhds hm)] with v hv hv'
    have h : b.symm (inc v) = f ⟨v,hv⟩ := by
      have h₁ : b (f ⟨v,hv⟩) = inc v := a.lift_openEmbedding_apply he
      rw [← h₁]
      exact b.left_inv ⟨⟨v,hv⟩,Set.mem_univ _,rfl⟩
    have h₂ : (c.symm (inc v)).val = b.symm (inc v) :=
      b.subtypeRestr_symm_apply (U := W) ⟨x⟩ hv'
    exact (congrArg Subtype.val (h₂.trans h)).trans (hg ⟨v,hv⟩)
  have hs : slope (position T) c x = fderiv ℝ g 0 := by
    unfold slope
    rw [cz,eq.fderiv_eq]
  refine ⟨c,⟨hc,?_,hs.symm ▸ hi⟩,by rw [hs,ht]⟩
  rw [cz]
  exact ((hd.contDiffAt (ho.mem_nhds hz)).of_le (by simp)).congr_of_eventuallyEq eq

lemma tangent_eq {x : OpenTrace T} {c : Chart (n+1) (OpenTrace T)}
    (h : Regular (position T) c x) :
    T.tangent x.val = LinearMap.range (slope (position T) c x).toLinearMap := by
  obtain ⟨d,hd,ht⟩ := regular_chart x
  obtain ⟨L,_,hL⟩ := overlap h hd
  rw [ht,hL]
  ext y
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨L.symm v,congrArg (slope (position T) d x) (L.apply_symm_apply v)⟩
  · rintro ⟨v,rfl⟩
    exact ⟨L v,rfl⟩

variable {d : ℕ}
open Module
section Linear
variable {r : ℕ} {N : Type} [AddCommGroup N] [Module ℝ N]
    (h : d = m + r) (D : V m →ₗ[ℝ] V d) (B : N →ₗ[ℝ] V d)

def columns (a : Basis (Fin m) ℝ (V m)) (b : Basis (Fin r) ℝ N) : Square d :=
  fun i j => Fin.append (fun k => D (a k)) (fun k => B (b k)) (Fin.cast h j) i

lemma columns_eq (a : Basis (Fin m) ℝ (V m)) (b : Basis (Fin r) ℝ N)
    (L : (V m × N) ≃ₗ[ℝ] V d) (hL : ∀ x y, L (x,y) = D x + B y) :
    columns h D B a b = (Pi.basisFun ℝ (Fin d)).toMatrix
      (((a.prod b).map L).reindex (finSumFinEquiv.trans (finCongr h.symm))) := by
  subst d
  ext i j
  cases j using Fin.addCases <;> simp [columns,Basis.toMatrix_apply,hL]

lemma columns_det (a : Basis (Fin m) ℝ (V m)) (b : Basis (Fin r) ℝ N)
    (L : (V m × N) ≃ₗ[ℝ] V d) (hL : ∀ x y, L (x,y) = D x + B y) :
    (columns h D B a b).det ≠ 0 := by
  rw [columns_eq h D B a b L hL]
  exact NormalBundles.nz _ _

lemma columns_change (a a' : Basis (Fin m) ℝ (V m)) (b b' : Basis (Fin r) ℝ N)
    (L : (V m × N) ≃ₗ[ℝ] V d) (hL : ∀ x y, L (x,y) = D x + B y) :
    (columns h D B a' b').det =
    (columns h D B a b).det * ((a.toMatrix a').det * (b.toMatrix b').det) := by
  rw [columns_eq h D B a' b' L hL,columns_eq h D B a b L hL]
  let w := finSumFinEquiv.trans (finCongr h.symm)
  let C := ((a.prod b).map L).reindex w
  let F := ((a'.prod b').map L).reindex w
  have eq : (C.toMatrix F).submatrix w w =
      Matrix.fromBlocks (a.toMatrix a') 0 0 (b.toMatrix b') := by
    ext i j
    cases i <;> cases j <;>
      simp [C,F,Matrix.submatrix_apply,Basis.toMatrix_apply]
  rw [← Basis.toMatrix_mul_toMatrix (Pi.basisFun ℝ (Fin d)) C F, Matrix.det_mul,
    ← Matrix.det_submatrix_equiv_self w (C.toMatrix F),eq,Matrix.det_fromBlocks_zero₂₁]

end Linear

abbrev flatten := Surgery.CollarDeterminant.flatten

lemma dot_pos {v : Ambient d} (h : dot v v = 0) : v = 0 := by
  simp only [dot,JointTopology.Bundles.Frames.pairing,star_trivial] at h
  have hn (i : Fin d) : 0 ≤ v.2 i * v.2 i := mul_self_nonneg _
  have h₁ : v.1 = 0 := by nlinarith [Finset.sum_nonneg (s := Finset.univ) (fun i _ => hn i)]
  refine Prod.ext h₁ (funext fun i => ?_)
  change v.2 i = 0
  have hi := Finset.single_le_sum (f := fun i => v.2 i * v.2 i)
    (fun i _ => hn i) (Finset.mem_univ i)
  nlinarith

section Split
variable {r : ℕ} {N : Type} [AddCommGroup N] [Module ℝ N]

lemma split_exists (h : d+1 = m+r) (D : V m →ₗ[ℝ] Ambient d)
    (B : N →ₗ[ℝ] Ambient d) (b : Basis (Fin r) ℝ N) (hi : Function.Injective D)
    (hj : Function.Injective B) (hp : ∀ x y, dot (D x) (B y) = 0) :
    ∃ L : (V m × N) ≃ₗ[ℝ] V (d+1),
      ∀ x y, L (x,y) = (flatten d) (D x) + (flatten d) (B y) := by
  let _ := Module.Finite.of_basis b
  let F := (flatten d).toLinearMap.comp (D.coprod B)
  have inj : Function.Injective F := by
    apply (flatten d).injective.comp
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ he
    change D x + B y = 0 at he
    have hx : D x = - B y := eq_neg_of_add_eq_zero_left he
    have hz := hp x y
    rw [hx] at hz
    have hy : B y = 0 := by
      apply dot_pos
      simp only [dot,JointTopology.Bundles.Frames.pairing,Prod.fst_neg,Prod.snd_neg,star_trivial,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,← neg_add,neg_eq_zero] at hz ⊢
      exact hz
    rw [hy,add_zero] at he
    exact Prod.ext (hi (he.trans D.map_zero.symm)) (hj (hy.trans B.map_zero.symm))
  have sur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := F)
    (by rw [Module.finrank_prod,Module.finrank_eq_card_basis b]; simp [V,h])).mp inj
  exact ⟨LinearEquiv.ofBijective F ⟨inj,sur⟩,fun x y => map_add (flatten d) (D x) (B y)⟩

end Split

open IndexGeometry.TOP05 IndexGeometry.TOP05.PlaneBundle BundleCharts

def extendBasis {k : ℕ} (A : Oriented X) (j : ℕ) (x : X)
    (b : Basis (Fin k) ℝ (A.bundle.Fiber x)) :
    Basis (Fin (k+j)) ℝ ((stabilized A j).Fiber x) :=
  ((b.prod (Pi.basisFun ℝ (Fin j))).map (NormalMapSpec.block A j x)).reindex finSumFinEquiv

lemma extendBasis_det {k : ℕ} (A : Oriented X) (j : ℕ) (x : X)
    (b b' : Basis (Fin k) ℝ (A.bundle.Fiber x)) :
    ((extendBasis A j x b).toMatrix (extendBasis A j x b')).det = (b.toMatrix b').det := by
  have eq : ((extendBasis A j x b).toMatrix (extendBasis A j x b')).submatrix
      finSumFinEquiv finSumFinEquiv = Matrix.fromBlocks (b.toMatrix b') 0 0 (1 : Square j) := by
    ext i l
    cases i <;> cases l <;>
      simp [extendBasis,Matrix.submatrix_apply,Basis.toMatrix_apply,Matrix.one_apply,Pi.single_apply,eq_comm]
  rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv,eq,Matrix.det_fromBlocks_zero₂₁]
  simp

section Frames
variable (T : NormalMapSpec.Trace n A)

open Surgery.CollarDeterminant (dim_eq)

def matrixAt (p : T.W) (D : V (n+1) →L[ℝ] Ambient T.d)
    {k : ℕ} (h : T.d+1 = (n+1)+(k+T.j))
    (b : Basis (Fin k) ℝ (A.bundle.Fiber (T.label p))) : Square (T.d+1) :=
  columns h ((flatten T.d).toLinearMap.comp D.toLinearMap)
    ((flatten T.d).toLinearMap.comp (T.lift p)) (Pi.basisFun ℝ _)
    (extendBasis A T.j (T.label p) b)

def refMatrix (p : T.W) (D : V (n+1) →L[ℝ] Ambient T.d) :=
  matrixAt T p D (dim_eq T (T.label p)) (NormalSpec.frame A (T.label p))

def frameSign (p : OpenTrace T) (D : V (n+1) →L[ℝ] Ambient T.d) : ℤ :=
  if polarity (refMatrix T p.val D).det * chartSign A (T.label p.val) = 1 then 1 else -1

lemma cast_frameSign (p : OpenTrace T) (D : V (n+1) →L[ℝ] Ambient T.d) :
    (frameSign T p D : ℝ) =
      polarity (refMatrix T p.val D).det * chartSign A (T.label p.val) := by
  unfold frameSign polarity chartSign
  split_ifs <;> norm_num at * <;> assumption

variable {T} {x : OpenTrace T} {a : Chart (n+1) (OpenTrace T)}
    (ha : Regular (position T) a x)

include ha in
lemma splitting :
    ∃ L : (V (n+1) × (stabilized A T.j).Fiber (T.label x.val)) ≃ₗ[ℝ] V (T.d+1),
      ∀ u v, L (u,v) = flatten T.d (slope (position T) a x u) +
        flatten T.d (T.lift x.val v) := by
  apply split_exists (dim_eq T (T.label x.val)) _ _
    (extendBasis A T.j (T.label x.val) (NormalSpec.frame A _)) ha.inj (T.injective _)
  intro u v
  exact (T.normal _ _).mp ⟨v,rfl⟩ _ (by rw [tangent_eq ha]; exact ⟨u,rfl⟩)

include ha in
lemma matrix_nz {k : ℕ} (h : T.d+1 = (n+1)+(k+T.j))
    (b : Basis (Fin k) ℝ (A.bundle.Fiber (T.label x.val))) :
    (matrixAt T x.val (slope (position T) a x) h b).det ≠ 0 := by
  obtain ⟨L,hL⟩ := splitting ha
  exact columns_det _ _ _ _ _ L hL

include ha in
lemma change_normal {k : ℕ} (h : T.d+1 = (n+1)+(k+T.j))
    (b b' : Basis (Fin k) ℝ (A.bundle.Fiber (T.label x.val))) :
    (matrixAt T x.val (slope (position T) a x) h b').det =
      (matrixAt T x.val (slope (position T) a x) h b).det * (b.toMatrix b').det := by
  obtain ⟨L,hL⟩ := splitting ha
  unfold matrixAt
  rw [columns_change _ _ _ (Pi.basisFun ℝ _) _
    (extendBasis A T.j (T.label x.val) b) _ L hL,extendBasis_det]
  simp

include ha in
lemma change_tangent (L : V (n+1) ≃L[ℝ] V (n+1)) :
    (refMatrix T x.val ((slope (position T) a x).comp L.toContinuousLinearMap)).det =
      (refMatrix T x.val (slope (position T) a x)).det * (LinearEquiv.det L.toLinearEquiv).val := by
  obtain ⟨F,hF⟩ := splitting ha
  let u := Pi.basisFun ℝ (Fin (n+1))
  let b := extendBasis A T.j (T.label x.val) (NormalSpec.frame A _)
  have hc := columns_change (dim_eq T (T.label x.val))
    ((flatten T.d).toLinearMap.comp (slope (position T) a x).toLinearMap)
    ((flatten T.d).toLinearMap.comp (T.lift x.val)) u (u.map L.toLinearEquiv) b b F hF
  have he : u.toMatrix (u.map L.toLinearEquiv) =
      LinearMap.toMatrix u u L.toLinearEquiv.toLinearMap := by
    ext
    simp [Basis.toMatrix_apply,LinearMap.toMatrix_apply]
  rw [he,LinearMap.det_toMatrix,← LinearEquiv.coe_det,Basis.toMatrix_self,Matrix.det_one,mul_one] at hc
  exact hc

include ha in
lemma sign_change (L : V (n+1) ≃L[ℝ] V (n+1)) :
    frameSign T x ((slope (position T) a x).comp L.toContinuousLinearMap) =
      detSign L * frameSign T x (slope (position T) a x) := by
  have hs : (detSign L : ℝ) = polarity (LinearEquiv.det L.toLinearEquiv).val := by
    unfold detSign polarity
    split <;> simp
  apply Int.cast_injective (α := ℝ)
  rw [cast_frameSign,Int.cast_mul,cast_frameSign,change_tangent ha,hs,
    NormalBundles.pol_mul (show (refMatrix T x.val (slope (position T) a x)).det ≠ 0 from matrix_nz ha _ _) (Units.ne_zero _)]
  ring

include ha in
lemma local_sign_eq {k : ℕ} (hk : A.bundle.rank (T.label x.val) = k)
    (z : Level A.bundle.rank k)
    (hz : (⟨T.label x.val,hk⟩ : Level A.bundle.rank k) ∈
      (PlaneBundle.chart (A.bundle.part k) z).baseSet)
    (h : T.d+1 = (n+1)+((A.bundle.part k).rank+T.j)) :
    (frameSign T x (slope (position T) a x) : ℝ) =
      polarity (matrixAt T x.val (slope (position T) a x) h
        (localBasis A z ⟨_,hk⟩ hz)).det * localSign A z ⟨_,hk⟩ hz := by
  subst k
  let y : Level A.bundle.rank (A.bundle.rank (T.label x.val)) := ⟨_,rfl⟩
  let hy := FiberBundle.mem_baseSet_trivializationAt (A.bundle.part (A.bundle.rank (T.label x.val))).F (A.bundle.part (A.bundle.rank (T.label x.val))).E y
  rw [cast_frameSign, change_normal ha h (localBasis A y y hy)]
  rw [NormalBundles.pol_mul, mul_assoc]
  rotate_left
  · exact matrix_nz ha _ _
  · exact NormalBundles.nz _ _
  have he := (A.orientation _).compatible z y y hz hy
  apply congrArg (fun t => polarity (refMatrix T x.val (slope (position T) a x)).det * t)
  change localSign A y y hy = polarity
    ((localBasis A y y hy).toMatrix (localBasis A z y hz)).det * localSign A z y hz
  erw [basis_change A z y hz]
  unfold polarity localSign
  split_ifs <;> simp_all only [← he] <;> grind

section Continuity
variable {Z : Type} [TopologicalSpace Z] {k : ℕ}
    (p : Z → T.W) (hp : Continuous p) (hk : ∀ q, A.bundle.rank (T.label (p q)) = k)
    (z : Level A.bundle.rank k)
    (hz : ∀ q, (⟨T.label (p q),hk q⟩ : Level A.bundle.rank k) ∈
      (PlaneBundle.chart (A.bundle.part k) z).baseSet)

include hp in
lemma lift_cont (i : Fin ((A.bundle.part k).rank+T.j)) :
    Continuous fun q => T.lift (p q) (extendBasis A T.j (T.label (p q))
      (localBasis A z ⟨_,hk q⟩ (hz q)) i) := by
  let f := fun q => (⟨T.label (p q),hk q⟩ : Level A.bundle.rank k)
  have cf : Continuous f := (T.label.continuous.comp hp).subtype_mk _
  let v := fun q => extendBasis A T.j (T.label (p q)) (localBasis A z (f q) (hz q)) i
  suffices hv : Continuous fun q => (stabilized A T.j).point (T.label (p q)) (v q) from
    T.continuous.comp ((Transport.pull_cont (stabilized A T.j) T.label p hp v).mpr hv)
  unfold v extendBasis
  simp only [Basis.reindex_apply,Basis.map_apply]
  generalize finSumFinEquiv.symm i = l
  cases l with
  | inl l =>
    simp only [Basis.prod_apply,Sum.elim_inl,LinearMap.inl_apply,Function.comp_apply]
    exact block_cont A T.j _ (T.label.continuous.comp hp) _ (fun _ => 0)
      (basis_cont A z f cf hz l) continuous_const
  | inr l =>
    simp only [Basis.prod_apply,Sum.elim_inr,LinearMap.inr_apply,Function.comp_apply]
    have c0 : Continuous fun q => A.bundle.point (f q).val 0 := by
      rw [Transport.level_cont A.bundle k f]
      simp only [map_zero]
      exact (Bundle.Trivialization.continuous_zeroSection (F := (A.bundle.part k).F) (E := (A.bundle.part k).E) ℝ).comp cf
    exact block_cont A T.j _ (T.label.continuous.comp hp) _ (fun _ => Pi.basisFun ℝ _ l)
      c0 continuous_const

include hp in
lemma determinant_cont (h : T.d+1 = (n+1)+((A.bundle.part k).rank+T.j)) :
    Continuous fun q : Z × (V (n+1) →L[ℝ] Ambient T.d) =>
      (matrixAt T (p q.1) q.2 h (localBasis A z ⟨_,hk q.1⟩ (hz q.1))).det := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  unfold matrixAt columns
  generalize Fin.cast h j = l
  have cf := (continuous_apply i).comp (flatten T.d).toContinuousLinearEquiv.continuous
  cases l using Fin.addCases with
  | left l =>
    simp only [Fin.append_left]
    exact cf.comp (continuous_snd.clm_apply (continuous_const (y := Pi.basisFun ℝ (Fin (n+1)) l)))
  | right l =>
    simp only [Fin.append_right]
    exact cf.comp ((lift_cont p hp hk z hz l).comp continuous_fst)
end Continuity

include ha in
lemma sign_stable :
    ∀ᶠ q in 𝓝 x, frameSign T q (slope (position T) a q) =
      frameSign T x (slope (position T) a x) := by
  let k := A.bundle.rank (T.label x.val)
  have hk (q : OpenTrace T) : A.bundle.rank (T.label q.val) = k := by
    have h₁ := T.size (T.label q.val)
    have h₂ := T.size (T.label x.val)
    unfold k
    omega
  let f := fun q => (⟨T.label q.val,hk q⟩ : Level A.bundle.rank k)
  have cf : Continuous f := (T.label.continuous.comp continuous_subtype_val).subtype_mk _
  let z := f x
  let U := f ⁻¹' (PlaneBundle.chart (A.bundle.part k) z).baseSet
  have ho : IsOpen U := (PlaneBundle.chart (A.bundle.part k) z).open_baseSet.preimage cf
  have hx : x ∈ U := FiberBundle.mem_baseSet_trivializationAt (A.bundle.part k).F (A.bundle.part k).E z
  let w : U := ⟨x,hx⟩
  let g : U → OpenTrace T := Subtype.val
  have cg : Continuous g := continuous_subtype_val
  let h := dim_eq T (T.label x.val)
  let M := fun q : U => matrixAt T (g q).val (slope (position T) a (g q)) h
    (localBasis A z (f (g q)) q.property)
  have cd : ContinuousAt (fun q => (M q).det) w := by
    have c := determinant_cont (T := T) (fun q : U => (g q).val)
      (continuous_subtype_val.comp cg) (fun q => hk (g q)) z (fun q => q.property) h
    have hd : ContinuousAt (fun q : U => slope (position T) a (g q)) w :=
      (show ContinuousAt (slope (position T) a) (g w) from ha.near.1).comp
        (f := g) (g := slope (position T) a) (cg.continuousAt (x := w))
    exact c.continuousAt.comp (f := fun q : U => (q,slope (position T) a (g q))) (continuousAt_id.prodMk hd)
  have ep : ∀ᶠ q in 𝓝 w, polarity (M q).det = polarity (M w).det := by
    have hn : (M w).det ≠ 0 := matrix_nz ha h (localBasis A z (f x) hx)
    rcases hn.lt_or_gt with ht|ht
    · filter_upwards [cd.eventually (Iio_mem_nhds ht)] with q hq
      have hl : (M q).det < 0 := hq
      simp [polarity,hl.not_gt,ht.not_gt]
    · filter_upwards [cd.eventually (Ioi_mem_nhds ht)] with q hq
      have hl : 0 < (M q).det := hq
      simp [polarity,hl,ht]
  let s := fun q : U => (A.orientation k).sign z ⟨f (g q),q.property⟩
  have cs : Continuous s := ((A.orientation k).sign z).continuous.comp
    ((cf.comp cg).subtype_mk _)
  have es : ∀ᶠ q in 𝓝 w, s q = s w := cs.continuousAt.preimage_mem_nhds
    (isOpen_discrete {s w} |>.mem_nhds (Set.mem_singleton _))
  rw [show 𝓝 x = Filter.map g (𝓝 w) from (ho.isOpenEmbedding_subtypeVal.map_nhds_eq w).symm,
    Filter.eventually_map]
  filter_upwards [es,ep,(cg.continuousAt (x := w)).eventually ha.near.2] with q hs he hq
  apply Int.cast_injective (α := ℝ)
  rw [local_sign_eq hq (hk (g q)) z q.property h,local_sign_eq ha (hk x) z hx h]
  change polarity (M q).det * (if s q then 1 else -1) =
    polarity (M w).det * (if s w then 1 else -1)
  rw [hs,he]

theorem trace_orientation (T : NormalMapSpec.Trace n A)
    (z : LocalGroup ℤ (V (n+1)) 0 (n+1)) (hz : IsGenerator ℤ z) :
    ∃ o : P202Specs.LocalOrientation.Orientation ℤ (traceAtlas T),
      ∀ (p : OpenTrace T) (c : Chart (n+1) (OpenTrace T)) (h : Regular (position T) c p),
        chartValue (traceAtlas T) c ⟨p,h.mem⟩ (o.val p) =
          frameSign T p (slope (position T) c p) • z := by
  let s : FrameSigns (position T) (n+1) :=
    { value := frameSign T
      unit := by intros; unfold frameSign; split <;> simp
      change := fun _ _ L h => sign_change h L
      stable := fun _ _ h => sign_stable h }
  apply orient (traceAtlas T) _ s z hz
  intro p
  obtain ⟨c,hc,_⟩ := regular_chart p
  exact ⟨c,Set.mem_univ _,hc⟩
end Frames
end Coordinates

section Spatial
open JointTopology.Orientation

lemma model_generator (m : ℕ) : IsGenerator ℤ (coordGen m zero_lt_one 1) := by
  have hh : IsIso ((FH m).map (centeredPair m zero_lt_one)) := centeredPair_isIso zero_lt_one _
  exact (P202.LocalOrientation.generator_map_iff ℤ
    (asIso ((FH m).map (centeredPair m zero_lt_one))).toLinearEquiv _).mpr
    (affine_generator m isUnit_one)

/-- In a parametrization whose columns are the prescribed test frame, the
projected transition has derivative the identity. -/
lemma param_value {R : Representative (n+1) A}
    (D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x)
    (g : C(V (n+1),Interior (bd R.M))) (hg : IsOpenEmbedding g)
    (hd : ContDiffAt ℝ 1 (fun v => R.b.emb (g v).val) 0)
    (hb : ∀ i, fderiv ℝ (fun v => R.b.emb (g v).val) 0
      (Pi.basisFun ℝ _ (Fin.cast R.dim i)) =
        derivative R.M R.b.emb (g 0).val ((D (g 0).val (g 0).property).b i)) :
    localChoice D (g 0) = (FH (n+1)).map (EmbeddingLocal.localMap g hg.injective 0)
      ((D (g 0).val (g 0).property).k • coordGen (n+1) zero_lt_one 1) := by
  let p := g 0
  let d := D p.val p.property
  let c : Chart (n+1) (Interior (bd R.M)) :=
    (hg.toOpenPartialHomeomorph g).symm.transHomeomorph (Homeomorph.Set.univ _).symm
  have hc (v) : g v ∈ c.source := (hg.toOpenPartialHomeomorph g).map_source (Set.mem_univ v)
  have hval (v) : (c (g v)).val = v := hg.toOpenPartialHomeomorph_left_inv
  let y : c.source := ⟨g 0,hc 0⟩
  let j : localPair (V (n+1)) 0 ⟶ chartLocalPair c y :=
    ⟨TopCat.ofHom ⟨fun v => ⟨g v,hc v⟩,g.continuous.subtype_mk _⟩,
      fun _ hv h => hv (hg.injective h)⟩
  have hj : j ≫ chartInclusion c y = EmbeddingLocal.localMap g hg.injective 0 :=
    P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
  have hcen : j ≫ JointTopology.OrientationSpec.centered c y = 𝟙 _ := by
    apply P202Specs.RelativeSingularChains.PairMap.ext
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro v
    change (c (g v)).val - (c (g 0)).val = v
    rw [hval,hval,sub_zero]
  let L := ContinuousLinearEquiv.refl ℝ (V (n+1))
  let u := fun v => R.b.emb (g v).val
  have ht : JointTopology.ChartSignSpec.Germ (transition (p := g 0) d c (hc 0)) L := by
    have eq : transition (p := g 0) d c (hc 0) = fun v => d.P (u v - u 0) := by
      funext v
      have h : c.symm (shift c y v) = g v := by
        have he : shift c y v = c (g v) := Subtype.ext (by
          change v + (c (g 0)).val = (c (g v)).val
          rw [hval,hval,add_zero])
        rw [he,c.left_inv (hc v)]
      change d.P (R.b.emb (c.symm (shift c y v)).val - _) = _
      rw [h]
    rw [eq]
    let P := d.P.toContinuousLinearMap
    have he : P.comp (fderiv ℝ u 0) = L.toContinuousLinearMap := by
      apply ContinuousLinearMap.coe_injective
      apply (Pi.basisFun ℝ (Fin (n+1))).ext
      intro i
      obtain ⟨i,rfl⟩ := (finCongr R.dim).surjective i
      change d.P (fderiv ℝ (fun v => R.b.emb (g v).val) 0
        (Pi.basisFun ℝ _ (Fin.cast R.dim i))) = Pi.basisFun ℝ _ (Fin.cast R.dim i)
      rw [hb]
      simpa only [Pi.basisFun_apply] using d.frame i
    refine ⟨by simp, P.contDiff.contDiffAt.comp 0 (hd.sub contDiffAt_const),?_⟩
    rw [← he]
    exact P.hasFDerivAt.comp 0 ((hd.differentiableAt one_ne_zero).hasFDerivAt.sub_const (u 0))
  have hl : detSign L = 1 := by
    apply ite_eq_left
    rw [LinearEquiv.coe_det]
    change 0 < LinearMap.det (LinearMap.id : V (n+1) →ₗ[ℝ] V (n+1))
    rw [LinearMap.det_id]
    exact zero_lt_one
  have hv := chart_eq_of_transition R.b.regular D c (g 0) (hc 0) L ht
  rw [hl,one_mul] at hv
  apply (chartValue (interiorAtlas R.dim) c y).injective
  rw [← hj,CategoryTheory.Functor.map_comp,ModuleCat.comp_apply,chartValue_apply,
    ← ModuleCat.comp_apply,← CategoryTheory.Functor.map_comp,hcen,CategoryTheory.Functor.map_id]
  exact hv
end Spatial


section Product
open Coordinates

/-- Ordered inclusion of the end ambient space into the spatial part of the trace. -/
def padL {d p e : ℕ} (h : d+p = e) : V d →L[ℝ] V e :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => resize h (Fin.append v (0 : V p))
      map_add' := by
        intro x y
        ext i
        simp only [resize,Function.comp_apply,Pi.add_apply]
        generalize Fin.cast h.symm i = k
        cases k using Fin.addCases <;> simp
      map_smul' := by
        intro r x
        ext i
        simp only [resize,Function.comp_apply,Pi.smul_apply,RingHom.id_apply]
        generalize Fin.cast h.symm i = k
        cases k using Fin.addCases <;> simp }

lemma padL_injective {d p e : ℕ} (h : d+p = e) : Function.Injective (padL h) := by
  intro x y he
  ext i
  have := congrFun he (Fin.cast h (Fin.castAdd p i))
  change resize h (Fin.append x (0 : V p)) _ = resize h (Fin.append y (0 : V p)) _ at this
  simpa [resize] using this

def restL (m : ℕ) : V (m+1) →L[ℝ] V m :=
  ContinuousLinearMap.pi (fun i : Fin m => ContinuousLinearMap.proj i.succ)

def firstL (m : ℕ) : V (m+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0

lemma box_deriv {d p e : ℕ} (h : d+p = e) (s r : ℝ) (hs : s ≠ 0)
    (u : V n → V d) (hu : ContDiffAt ℝ 1 u 0) (hi : Function.Injective (fderiv ℝ u 0))
    (F : V (n+1) → Ambient e)
    (hF : ∀ᶠ v in 𝓝 0, F v = (s * v 0 + r, padL h (u (Fin.tail v)))) :
    ContDiffAt ℝ 1 F 0 ∧ Function.Injective (fderiv ℝ F 0) ∧
    fderiv ℝ F 0 (Pi.basisFun ℝ _ 0) = (s,0) ∧
    ∀ i : Fin n, fderiv ℝ F 0 (Pi.basisFun ℝ _ i.succ) =
      (0,padL h (fderiv ℝ u 0 (Pi.basisFun ℝ _ i))) := by
  let H := s • firstL n
  let G := fun v => (H v + r,padL h (u (restL n v)))
  have he : F =ᶠ[𝓝 0] G := hF
  have hd : ContDiffAt ℝ 1 u (restL n 0) := by rw [map_zero]; exact hu
  have cf : ContDiffAt ℝ 1 G 0 :=
    (H.contDiff.contDiffAt.add contDiffAt_const).prodMk
      ((padL h).contDiff.contDiffAt.comp 0 (hd.comp 0 (restL n).contDiff.contDiffAt))
  have hg : HasFDerivAt G (H.prod ((padL h).comp
      ((fderiv ℝ u 0).comp (restL n)))) 0 := by
    have hu' : HasFDerivAt u (fderiv ℝ u 0) (restL n 0) := by
      rw [map_zero]
      exact (hu.differentiableAt one_ne_zero).hasFDerivAt
    exact (H.hasFDerivAt.add_const r).prodMk
      ((padL h).hasFDerivAt.comp 0 (hu'.comp 0 (restL n).hasFDerivAt))
  refine ⟨cf.congr_of_eventuallyEq he,?_⟩
  rw [(hg.congr_of_eventuallyEq he).fderiv]
  refine ⟨?_,?_,?_⟩
  · intro v w hEq
    obtain ⟨h1,h2⟩ := Prod.mk.inj hEq
    have eq := hi (padL_injective h h2)
    ext i
    cases i using Fin.cases with
    | zero => exact mul_left_cancel₀ hs h1
    | succ i => exact congrFun eq i
  · have h0 : restL n (Pi.basisFun ℝ _ 0) = 0 := by
      ext i
      change Pi.basisFun ℝ _ 0 i.succ = 0
      simp
    change (s * Pi.basisFun ℝ _ 0 (0 : Fin (n+1)),
      padL h (fderiv ℝ u 0 (restL n (Pi.basisFun ℝ _ 0)))) = _
    rw [h0]
    simp
  · intro i
    have hi' : restL n (Pi.basisFun ℝ _ i.succ) = Pi.basisFun ℝ _ i := by
      ext j
      change Pi.basisFun ℝ _ i.succ j.succ = _
      simp [Pi.single_apply]
    change (s * Pi.basisFun ℝ _ i.succ 0,
      padL h (fderiv ℝ u 0 (restL n (Pi.basisFun ℝ _ i.succ)))) = _
    rw [hi']
    simp
end Product

section Comparison
open Coordinates
open P202Specs.RelativeFundamentalClass.CollarChart

/-- A product germ with inward height parameter has the negative of
the outward sign. Here σ is -1 below and +1 above. -/
lemma product_sign {T : NormalMapSpec.Trace n A} {R : Representative n A} {t : ℝ}
    (c : NormalMapSpec.Collar T R t) (hid : IdentityTransport c.transport)
    (σ : ℤ) (hσ : t = 0 ∧ σ = -1 ∨ t = 1 ∧ σ = 1)
    (a : ℝ) (ha : 0 < a) (hw : a < c.width)
    (g : C(V n,Interior (bd R.M))) (b : Frame R.M (g 0).val)
    (k : ℤ) (hk : (k : ℝ) = R.o.sign (g 0).val b)
    (hd : ContDiffAt ℝ 1 (fun v => R.b.emb (g v).val) 0)
    (hi : Function.Injective (fderiv ℝ (fun v => R.b.emb (g v).val) 0))
    (hb : ∀ i, fderiv ℝ (fun v => R.b.emb (g v).val) 0
      (Pi.basisFun ℝ _ (Fin.cast R.dim i)) = derivative R.M R.b.emb (g 0).val (b i))
    (p : OpenTrace T) (d : Chart (n+1) (OpenTrace T)) (hp : p ∈ d.source)
    (hz : d p = coordinateOrigin (n+1))
    (he : ∀ᶠ v in 𝓝 (0 : V (n+1)), ambient (position T) d v =
      (t + (1-2*t) * (a * ((1 + v 0)/2)),padL c.spatial (R.b.emb (g (Fin.tail v)).val))) :
    Regular (position T) d p ∧ frameSign T p (Coordinates.slope (position T) d p) = -(σ * k) := by
  let s := (1-2*t) * a / 2
  let r := t+s
  have hs : s ≠ 0 := by
    unfold s
    rcases hσ with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> linarith
  have hsr : |r-t| < c.width := by
    rw [abs_lt]
    unfold r s
    rcases hσ with ⟨h,_⟩|⟨h,_⟩ <;> subst t <;> constructor <;> linarith
  have he' : ∀ᶠ v in 𝓝 (0 : V (n+1)), ambient (position T) d v =
      (s * v 0 + r,padL c.spatial (R.b.emb (g (Fin.tail v)).val)) := by
    filter_upwards [he] with v hv
    rw [hv]
    refine Prod.ext ?_ rfl
    dsimp [r,s]
    ring
  have hw' : p.val.val = (r,padL c.spatial (R.b.emb (g 0).val)) := by
    have h := he'.self_of_nhds
    have h0 : d.symm (coordinateOrigin (n+1)) = p := by rw [← hz,d.left_inv hp]
    have hz' : Fin.tail (0 : V (n+1)) = (0 : V n) := rfl
    change position T (d.symm (coordinateOrigin (n+1))) = _ at h
    rw [h0,hz'] at h
    simpa [position] using h
  have hr : r ∈ Set.Icc (0:ℝ) 1 := by
    have h := T.slab p.val
    rw [hw'] at h
    exact h
  obtain ⟨hc,hj,h0,h1⟩ := box_deriv c.spatial s r hs _ hd hi _ he'
  have hz' : (d p).val = 0 := congrArg Subtype.val hz
  have eq : Coordinates.slope (position T) d p = fderiv ℝ (ambient (position T) d) 0 := by
    unfold Coordinates.slope
    rw [hz']
  refine ⟨⟨hp,by rw [hz']; exact hc,by rw [eq]; exact hj⟩,?_⟩
  have hc' := Surgery.CollarDeterminant.product_sign c hid (g 0).val b r hr hsr
    p.val hw' s hs _ h0 (fun i => by rw [h1,hb]; rfl)
  have pol : polarity s = -(σ : ℝ) := by
    unfold polarity s
    rcases hσ with ⟨h,e⟩|⟨h,e⟩ <;> rw [h,e] <;> split <;> norm_num <;> linarith
  apply Int.cast_injective (α := ℝ)
  rw [eq,cast_frameSign,Int.cast_neg,Int.cast_mul,hk,← neg_mul,← pol]
  exact hc'

/-- One normalized model class in dimension n+1 works on every collar.
The geometric check on an inverse chart is local at the prism centre. -/
def BoxRule (T : NormalMapSpec.Trace n A)
    (o : P202Specs.LocalOrientation.Orientation ℤ (traceAtlas T)) : Prop :=
  ∀ (c : P202Specs.RelativeFundamentalClass.Collar (boundarySet T))
    (f : C(V n,boundarySet T)) (hf : IsOpenEmbedding f)
    (s : ℤ), IsUnit s →
    ∀ b : LocalChoice ℤ n (boundarySet T),
    b (f 0) = (FH n).map (EmbeddingLocal.localMap f hf.injective 0)
      (s • coordGen n zero_lt_one 1) →
    (∀ (p : OpenTrace T) (d : Chart (n+1) (OpenTrace T)), p ∈ d.source →
      d p = coordinateOrigin (n+1) →
      (∀ᶠ v : V (n+1) in 𝓝 0, ∃ (ht : (1 + v 0)/2 ∈ I)
        (hx : Fin.tail v ∈ Metric.closedBall (0 : V n) 1),
        (d.symm ⟨v,Set.mem_univ _⟩).val = boxMap c f (⟨_,ht⟩,⟨_,hx⟩)) →
      Regular (position T) d p ∧ frameSign T p (Coordinates.slope (position T) d p) = -s) →
    P202Specs.RelativeFundamentalClass.BoundaryOrientation.IsOutwardInBox ℤ (V n)
      (boundarySet T) c n o.val b f hf

theorem trace_boxes (T : NormalMapSpec.Trace n A) (hn : 2 ≤ n) :
    ∃ o : P202Specs.LocalOrientation.Orientation ℤ (traceAtlas T), BoxRule T o := by
  obtain ⟨Z,hZ,rule⟩ := Surgery.PrismOrientation.product_box hn _ (model_generator n)
  obtain ⟨o,ho⟩ := trace_orientation T Z hZ
  refine ⟨o,?_⟩
  intro c f hf s hs b hb H
  obtain ⟨p,d,hp,_,hz,he,h⟩ := rule (boundarySet T) (closed_boundary T) c f hf
  obtain ⟨hr,hsign⟩ := H p d hp hz he
  apply h s hs o.val b hb
  have hv := ho p d hr
  rw [hsign] at hv
  let i := (FH (n+1)).map (chartInclusion d ⟨p,hp⟩)
  have : IsIso i := P202.LocalOrientation.chartExcision ℤ _ _ (traceAtlas T) d ⟨p,hp⟩ _
  obtain ⟨a,ha⟩ := (ModuleCat.epi_iff_surjective i).mp inferInstance (o.val p)
  refine ⟨a,ha,?_⟩
  rw [← chartValue_apply (traceAtlas T) d ⟨p,hp⟩ a]
  exact (congrArg (chartValue (traceAtlas T) d ⟨p,hp⟩) ha).trans hv
end Comparison

section Outward
open P202Specs.RelativeFundamentalClass.CollarChart

/-- Pass the local homology class from the spatial chart to the end of the
trace. The test only uses the boundary choice at the marked point. -/
theorem outward_of_product {T : NormalMapSpec.Trace (n+1) A}
    {R : Representative (n+1) A} {t : ℝ} (c : NormalMapSpec.Collar T R t)
    (ht : t = 0 ∨ t = 1) (hid : IdentityTransport c.transport)
    (i : space R.M ⟶ TopCat.of T.W) (hi : ∀ x, (i x).val = Surgery.Normal.atEnd c x)
    (σ : ℤ) (hσ : t = 0 ∧ σ = -1 ∨ t = 1 ∧ σ = 1)
    (hn : 2 ≤ n+1)
    (o : P202Specs.LocalOrientation.Orientation ℤ (traceAtlas T)) (ho : BoxRule T o)
    (D : ∀ x : R.M, x ∉ bd R.M → LocalData R.M R.o R.b.emb R.dim x)
    (x : Interior (bd R.M))
    (chooseBox : ∀ f : C(V (n+1),boundarySet T),
      (∀ v, (f v).val.val.1 = t) → (∀ v, (f v).val ∉ T.side) →
      ∃ (C : P202Specs.RelativeFundamentalClass.Collar (boundarySet T))
        (a : ℝ), 0 < a ∧ a < c.width ∧
        ∀ z : I × P202Specs.RelativeFundamentalClass.Disk.UnitDisk (V (n+1)),
          (boxMap C f z).val =
            (t + (1 - 2*t) * (a * z.1.val),(f z.2.val).val.val.2)) :
    OutwardAt (boundarySet T) (n+1) o.val (faceInterior c ht i hi x).val
      (σ • (FH (n+1)).map (facePoint c ht i hi x) (localChoice D x)) := by
  classical
  obtain ⟨g,hg,hx,hd,hg',hb⟩ := Surgery.SpatialChart.exists_param R hn x (D x.val x.property).b
  subst x
  let d := D (g 0).val (g 0).property
  have he : IsOpenEmbedding (fun x => (faceInterior c ht i hi x).val) := by
    have op : IsOpen (edge (boundarySet T) T.side)ᶜ :=
      (T.closedSide.preimage continuous_subtype_val).isOpen_compl
    exact op.isOpenEmbedding_subtypeVal.comp (face_open c ht i hi)
  let f : C(V (n+1),boundarySet T) :=
    ⟨fun v => (faceInterior c ht i hi (g v)).val,he.continuous.comp g.continuous⟩
  have hf : IsOpenEmbedding f := he.comp hg
  obtain ⟨C,a,ha,hw,H⟩ := chooseBox f
    (fun v => end_height c i hi (g v).val)
    (fun v => (faceInterior c ht i hi (g v)).property)
  let z : LocalGroup ℤ (boundarySet T) (f 0) (n+1) :=
    σ • (FH (n+1)).map (facePoint c ht i hi (g 0)) (localChoice D (g 0))
  let b : LocalChoice ℤ (n+1) (boundarySet T) := Function.update (fun _ => 0) (f 0) z
  have h0 : b (f 0) = z := Function.update_self _ _ _
  refine ⟨C,b,f,hf,rfl,h0,?_⟩
  have hu : IsUnit σ := by rcases hσ with ⟨_,e⟩|⟨_,e⟩ <;> rw [e] <;> simp
  apply ho C f hf (σ*d.k) (hu.mul d.k_unit) b
  · have hj : EmbeddingLocal.localMap g hg.injective 0 ≫ facePoint c ht i hi (g 0) =
        EmbeddingLocal.localMap f hf.injective 0 :=
      P202Specs.RelativeSingularChains.PairMap.ext _ _ rfl
    rw [h0]
    unfold z
    rw [param_value (R := R) D g hg hd hb,← hj,CategoryTheory.Functor.map_comp,
      ModuleCat.comp_apply,mul_smul]
    simp only [map_zsmul,d]
    rfl
  intro p e hp hz h
  apply product_sign c hid σ hσ a ha hw g d.b d.k d.sign hd hg' hb p e hp hz
  filter_upwards [h] with v hv
  obtain ⟨ht',hx',he'⟩ := hv
  have eq := (congrArg Subtype.val he').trans (H (⟨_,ht'⟩,⟨_,hx'⟩))
  have hv := congrArg Prod.snd (hi (g (Fin.tail v)).val)
  exact eq.trans (Prod.ext rfl hv)

end Outward

end Faces

/-- The two induced boundary classes agree after mapping into the trace
modulo the side. Exactness in the quotient complex gives the stated chain. -/
theorem signed_boundary : signedBoundaryType := by
  intro X n hn A R L w hs i0 i1 h0 h1
  cases n with
  | zero => omega
  | succ n =>
    let D := localData R.M R.o R.b.emb R.b.regular R.dim
    let E := localData L.M L.o L.b.emb L.b.regular L.dim
    obtain ⟨o,ho⟩ := Faces.trace_boxes w.T hn
    apply chains_of_endClass w i0 i1 h0 h1
    apply Faces.ends_of_outward w hs i0 i1 h0 h1 o D E
    · intro x
      have h := Faces.outward_of_product w.bottom (.inl rfl) w.initial i0 h0 (-1)
        (.inl ⟨rfl,rfl⟩) hn o ho D x (by
          intro f hf hfree
          simpa only [ite_true] using
            Faces.product_box w hs i0 i1 h0 h1 0 (.inl rfl) f hf hfree)
      rw [neg_zsmul,one_zsmul] at h
      exact h
    · intro x
      have h := Faces.outward_of_product w.top (.inr rfl) w.terminal i1 h1 1
        (.inr ⟨rfl,rfl⟩) hn o ho E x (by
          intro f hf hfree
          simpa only [ite_eq_right one_ne_zero] using
            Faces.product_box w hs i0 i1 h0 h1 1 (.inr rfl) f hf hfree)
      rw [one_smul] at h
      exact h

end IndexGeometry.TOP08.Support.SurgeryBoundary
