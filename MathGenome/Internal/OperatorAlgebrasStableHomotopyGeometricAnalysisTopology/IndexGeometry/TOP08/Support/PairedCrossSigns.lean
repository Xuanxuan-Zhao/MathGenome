import Mathlib.Analysis.Normed.Module.Connected
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.AtlasComparison
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Surgery.C6_6
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.PairedCrossSigns
import Mathlib.LinearAlgebra.Basis.Prod
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
namespace IndexGeometry.TOP08.PairedCrossSigns
open PairedSignSpec
open Geometry JointTopology CategoryTheory Set
open JointTopology.HandleData JointTopology.DiskCopies JointTopology.DiskSpec JointTopology.Incidence
open P202Specs.RelativeSingularChains P202Specs.SpheresDisks P202Specs.LocalOrientation
open P202Specs.ChainLES P202Specs.CompactOrientation P202Specs.Topology
open JointTopology.LocalDegree JointTopology.ChartSignSpec
open scoped Manifold ContDiff Topology

variable {k l d n : ℕ} {M : Space}

def Adapted (a : Surface k → M) {x : Surface k} (c : Chart k x) : Prop :=
  ContMDiffAt 𝓘(ℝ,E k) M.model ∞ (a ∘ c.e) 0 ∧
  LinearMap.range (mfderiv 𝓘(ℝ,E k) M.model (a ∘ c.e) 0).toLinearMap =
    LinearMap.range (deriv a x).toLinearMap
  ∧ ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (round k ∘ c.e) 0

theorem normalGerm {a : Surface k → M} {b : Surface l → M}
    (N : Normal b k) {x : Surface k} {y : Surface l} (h : a x = b y)
    (span : LinearMap.range (deriv a x).toLinearMap ⊔
      LinearMap.range (deriv b y).toLinearMap = ⊤)
    (c : Chart k x) (hc : Adapted a c) {f : Surface k → E k}
    (hf : f =ᶠ[𝓝 x] N.proj ∘ a) :
    ∃ R : E k ≃L[ℝ] E k, Germ (f ∘ c.e) R ∧
      ∀ u, R u = mfderiv M.model 𝓘(ℝ,E k) N.proj (b y)
        (mfderiv 𝓘(ℝ,E k) M.model (a ∘ c.e) 0 u) := by
  have hz : (a ∘ c.e) 0 = b y := by rw [Function.comp_apply,c.center,h]
  have hp : ContMDiffAt M.model 𝓘(ℝ,E k) ∞ N.proj ((a ∘ c.e) 0) :=
    hz.symm ▸ N.regular y
  have he : f ∘ c.e =ᶠ[𝓝 0] N.proj ∘ (a ∘ c.e) :=
    hf.comp_tendsto (show Filter.Tendsto c.e (𝓝 0) (𝓝 x) by
      simpa only [c.center] using (c.e.continuousAt c.mem).tendsto)
  have hd : ContDiffAt ℝ 1 (f ∘ c.e) 0 :=
    ((contMDiffAt_iff_contDiffAt.mp (hp.comp 0 hc.1)).of_le (by simp)).congr_of_eventuallyEq he
  let L := mfderiv 𝓘(ℝ,E k) M.model (a ∘ c.e) 0
  let P := mfderiv M.model 𝓘(ℝ,E k) N.proj (b y)
  have eq : fderiv ℝ (f ∘ c.e) 0 = P.comp L := by
    rw [he.fderiv_eq]
    have chain := mfderiv_comp 0 (hp.mdifferentiableAt (by simp)) (hc.1.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at chain
    have aux : (mfderiv M.model 𝓘(ℝ,E k) N.proj ((a ∘ c.e) 0) : (Fin M.dim → ℝ) →L[ℝ] E k) = P := by
      unfold P
      rw [hz]
    exact chain.trans (congrArg (fun m : (Fin M.dim → ℝ) →L[ℝ] E k => m.comp L) aux)
  have sur : Function.Surjective (P.comp L) := by
    intro z
    obtain ⟨v,rfl⟩ := N.onto y z
    have hv : v ∈ LinearMap.range L.toLinearMap ⊔ LinearMap.ker P.toLinearMap := by
      rw [show LinearMap.range L.toLinearMap = _ from hc.2.1,
        show LinearMap.ker P.toLinearMap = _ from N.ker y,span]
      trivial
    obtain ⟨_,⟨u,rfl⟩,w,hw,hwv⟩ := Submodule.mem_sup.mp hv
    refine ⟨u,?_⟩
    change P (L u) = P v
    rw [← hwv,map_add,show P w = 0 from hw,add_zero]
    rfl
  let D := (P.comp L).toLinearMap
  let R := (LinearEquiv.ofBijective D ⟨LinearMap.injective_iff_surjective.mpr sur,sur⟩).toContinuousLinearEquiv
  refine ⟨R,⟨he.eq_of_nhds.trans ?_,hd,?_⟩,fun _ => rfl⟩
  · rw [Function.comp_apply,hz,N.zero]
  · have der := (hd.differentiableAt one_ne_zero).hasFDerivAt
    rw [eq] at der
    exact der

theorem joinedFrame {x : M} (slots : Fin k ⊕ Fin l ≃ Fin M.dim)
    (L : E k →ₗ[ℝ] GEO12.Tangent M x) (R : E l →ₗ[ℝ] GEO12.Tangent M x)
    (span : LinearMap.range L ⊔ LinearMap.range R = ⊤) :
    ∃ r : GEO12.Frame M x,
      (∀ i, r (slots (.inl i)) = L (EuclideanSpace.single i 1)) ∧
      (∀ j, r (slots (.inr j)) = R (EuclideanSpace.single j 1)) := by
  have sur : Function.Surjective (L.coprod R) :=
    LinearMap.range_eq_top.mp (by rw [LinearMap.range_coprod,span])
  have dim : Module.finrank ℝ (E k × E l) = Module.finrank ℝ (GEO12.Tangent M x) := by
    change _ = Module.finrank ℝ (Fin M.dim → ℝ)
    simpa [Module.finrank_prod,E] using Fintype.card_congr slots
  let e := LinearEquiv.ofBijective (L.coprod R)
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mpr sur,sur⟩
  let b := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.prod
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
  refine ⟨(b.map e).reindex slots,?_,?_⟩ <;> intro i <;>
    simp [e,b,LinearMap.coprod_apply]

theorem signedUnique {X : Type} [TopologicalSpace X] [T1Space X]
    {x : X} (c : Chart k x) {v : LocalGroup ℤ X x k} {s t : ℤˣ}
    (hs : Signed ℤ c s v) (ht : Signed ℤ c t v) : s = t := by
  obtain ⟨z,hz,ez⟩ := hs
  obtain ⟨u,hu,eu⟩ := ht
  let F := relativeHomologyFunctor ℤ ℤ (k : ℤ)
  let j := F.map (c.param c.domain Set.Subset.rfl)
  have : IsIso j := LocalDegree.paramIso ℤ c _ _
  have e : z = u := (ModuleCat.mono_iff_injective j).mp inferInstance (ez.trans eu.symm)
  subst u
  obtain ⟨a,⟨ha,hg⟩,_⟩ := DLinearSign.generators ℤ k (E k) (frame k) 1
  rw [DLinearSign.oriented_eq ℤ _ _ ha,Units.val_one,one_smul] at hg
  exact Units.ext ((zgen hg).1 ((DLinearSign.oriented_eq ℤ _ _ hz).symm.trans
    (DLinearSign.oriented_eq ℤ _ _ hu)))

local instance surfaceHausdorff (k : ℕ) : T2Space (Surface k) := (round k).symm.t2Space
abbrev ExactDisk (k : ℕ) := DegreewiseShortExact (sequence HandleBoundary.K (diskPair (k+1)))
abbrev boundaryAt (e : ExactDisk k) (w : DiskGen k) (x : Surface k) :=
  restrictPoint ℤ (mem_univ x) k (absoluteToSupported ℤ (Surface k) k
    (connecting e (↑(k+1 : ℕ)) k (by simp) w))

theorem signAt {x : Surface k} (c : Chart k x) (hk : 1 ≤ k)
    (w : DiskGen k) (hw : IsGenerator ℤ w) (e : ExactDisk k) :
    ∃! s, Signed ℤ c s (boundaryAt e w x) := by
  obtain ⟨s,hs⟩ := signedOfGenerator c (boundaryGenerator hk e w hw x)
  exact ⟨s,hs,fun _ h => signedUnique c h hs⟩

def detUnit (R : E k ≃L[ℝ] E k) : ℤˣ :=
  if 0 < (LinearEquiv.det R.toLinearEquiv).val then 1 else -1

theorem detUnit_val (R : E k ≃L[ℝ] E k) :
    (detUnit R).val = LinearSignSpec.sign R := by
  unfold detUnit LinearSignSpec.sign
  split <;> rfl

theorem readCharts {a : Surface k → M} {b : Surface l → M}
    {f : Surface k → E k} {w : DiskGen k} {o : LocalGen k}
    (N : Normal b k)
    (span : ∀ x y, a x = b y → LinearMap.range (deriv a x).toLinearMap ⊔
      LinearMap.range (deriv b y).toLinearMap = ⊤)
    (agree : ∀ x y, a x = b y → f =ᶠ[𝓝 x] N.proj ∘ a)
    (c : ∀ x : Surface k, Chart k x) (hc : ∀ x, Adapted a (c x))
    (pos : ∀ e : ExactDisk k, ∀ x, Signed ℤ (c x) 1 (boundaryAt e w x))
    (t : ℤˣ) (ht : Signed ℤ (BeltCount.standard k) t o) :
    ∃ C : OrientedCharts a b f w o, (∀ x h, C.α x h = c x) ∧
      ∀ x y (h : a x = b y), ∃ R : E k ≃L[ℝ] E k,
        C.ε x ⟨y,h.symm⟩ = t * detUnit R ∧
        ∀ u, R u = mfderiv M.model 𝓘(ℝ,E k) N.proj (b y)
          (mfderiv 𝓘(ℝ,E k) M.model (a ∘ (c x).e) 0 u) := by
  have existsR (x) (h : a x ∈ range b) : ∃ R, Germ (f ∘ (c x).e) R := by
    obtain ⟨y,hy⟩ := h
    obtain ⟨R,hR,_⟩ := normalGerm N hy.symm (span x y hy.symm) (c x) (hc x) (agree x y hy.symm)
    exact ⟨R,hR⟩
  choose R hR using existsR
  have unique (x) (h : a x ∈ range b) (S) (hs : Germ (f ∘ (c x).e) S) : S = R x h :=
    ContinuousLinearEquiv.ext (funext fun v => DFunLike.congr_fun (hs.2.2.unique (hR x h).2.2) v)
  refine ⟨⟨fun x _ => c x,?_,fun x h => t * detUnit (R x h),?_⟩,fun _ _ => rfl,?_⟩
  · intro x h
    refine ⟨(hR x h).2.1,?_⟩
    rw [(hR x h).2.2.fderiv]
    exact (R x h).surjective
  · intro e x h s t' S _ ht' hs hS
    refine ⟨signedUnique (c x) hs (pos e x),?_⟩
    rw [signedUnique _ ht' ht,unique x h S hS,Units.val_mul,detUnit_val]
  · intro x y h
    obtain ⟨S,hS,eq⟩ := normalGerm N h (span x y h) (c x) (hc x) (agree x y h)
    exact ⟨S,congrArg (fun T => t * detUnit T) (unique x ⟨y,h.symm⟩ S hS).symm,eq⟩

open scoped InnerProductSpace
theorem realizeSign (hk : 1 ≤ k) (s : ℤˣ) :
    ∃ R : E k ≃L[ℝ] E k, LinearSignSpec.sign R = s.val := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · refine ⟨ContinuousLinearEquiv.refl ℝ _,?_⟩
    unfold LinearSignSpec.sign
    change (if 0 < (LinearEquiv.det (LinearEquiv.refl ℝ (E k))).val then (1 : ℤ) else -1) = _
    simp
  · let i : Fin k := ⟨0,hk⟩
    let v : E k := EuclideanSpace.single i 1
    have hv : v ≠ 0 := by simp [v]
    let K := (Submodule.span ℝ {v})ᗮ
    refine ⟨K.reflection.toContinuousLinearEquiv,?_⟩
    have hd : Module.finrank ℝ Kᗮ = 1 := by
      rw [show Kᗮ = Submodule.span ℝ {v} from Submodule.orthogonal_orthogonal _]
      exact finrank_span_singleton hv
    unfold LinearSignSpec.sign
    change (if 0 < (LinearEquiv.det K.reflection.toLinearEquiv).val then (1 : ℤ) else -1) = _
    rw [LinearEquiv.coe_det,Submodule.det_reflection,hd]
    norm_num

theorem positiveChart {a : Surface k → M} {x : Surface k} (c : Chart k x)
    (hc : Adapted a c) (hk : 1 ≤ k) (w : DiskGen k) (hw : IsGenerator ℤ w)
    (e : ExactDisk k) :
    ∃ p : Chart k x, Adapted a p ∧ ∀ e' : ExactDisk k, Signed ℤ p 1 (boundaryAt e' w x) := by
  obtain ⟨s,⟨y,hy,ey⟩,_⟩ := signAt c hk w hw e
  obtain ⟨R,hR⟩ := realizeSign hk s
  let p : Chart k x := ⟨R.toHomeomorph.toOpenPartialHomeomorph.trans c.e,
    ⟨Set.mem_univ _,show R 0 ∈ c.e.source by rw [map_zero]; exact c.mem⟩,
    show c.e (R 0) = x by rw [map_zero,c.center]⟩
  refine ⟨p,?_,?_⟩
  · have h0 : ContMDiffAt 𝓘(ℝ,E k) M.model ∞ (a ∘ c.e) (R 0) := by rw [map_zero]; exact hc.1
    have hr : ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ R 0 :=
      contMDiffAt_iff_contDiffAt.mpr R.contDiff.contDiffAt
    refine ⟨h0.comp 0 hr,?_,?_⟩
    swap
    ·
      have hh := hc.2.2
      exact (show ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (round k ∘ c.e) (R 0) by rw [map_zero]; exact hh).comp 0 hr
    change LinearMap.range (mfderiv 𝓘(ℝ,E k) M.model ((a ∘ c.e) ∘ R) 0).toLinearMap = _
    rw [mfderiv_comp 0 (h0.mdifferentiableAt (by simp)) (hr.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv,R.hasFDerivAt.fderiv,map_zero,← hc.2.1]
    ext u
    exact ⟨fun ⟨z,hz⟩ => ⟨R z,hz⟩,fun ⟨z,hz⟩ =>
      ⟨R.symm z,by change mfderiv _ _ _ _ (R (R.symm z)) = _; rw [R.apply_symm_apply]; exact hz⟩⟩
  · intro e'
    obtain ⟨v,⟨⟨z,hz,ez⟩,_⟩,_⟩ := LocalDegree.generator ℤ k (Surface k) x p 1
    have hg : Germ R R := ⟨R.map_zero,R.contDiff.contDiffAt,R.hasFDerivAt⟩
    have h := (DChartSign.transition ℤ k (E k) (E k) R R hg p.domain c.domain
      (Surface k) x (p.param p.domain Set.Subset.rfl) (c.param c.domain Set.Subset.rfl)
      (Filter.Eventually.of_forall fun u a ha b hb => by
        change c.e (R a.val) = c.e b.val
        rw [ha,hb]) (frame k) (frame k) 1 s z y hz hy).1
    change _ = ((1 : ℤˣ).val * s.val * LinearSignSpec.sign R) • _ at h
    have hs : s.val * s.val = 1 := by rcases Int.units_eq_one_or s with rfl|rfl <;> simp
    rw [hR,Units.val_one,one_mul,hs,one_smul,ey] at h
    exact ⟨z,hz,h⟩

set_option backward.defeqAttrib.useBackward true in
theorem sphereChart {a : Surface k → M} (N : Normal a l) (x : Surface k) :
    ∃ c : Chart k x, Adapted a c := by
  let : Fact (Module.finrank ℝ (V (k+1)) = k+1) := ⟨by simp [V]⟩
  let u := round k x
  let C := chartAt (E k) u
  have hx : u ∈ C.source := mem_chart_source _ _
  have zero : C u = 0 := by
    change stereographic' k (-u) u = 0
    dsimp [stereographic']
    simp only [EmbeddingLike.map_eq_zero_iff]
    apply stereographic_neg_apply
  have ht : 0 ∈ C.target := zero ▸ C.map_source hx
  have hc : C.symm 0 = u := by rw [← zero,C.left_inv hx]
  let c : Chart k x := ⟨C.symm.trans (round k).symm.toOpenPartialHomeomorph,
    ⟨ht,mem_univ _⟩,show (round k).symm (C.symm 0) = x by rw [hc]; exact (round k).symm_apply_apply x⟩
  have hd : ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ C.symm 0 :=
    contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas u) ht
  have sur : Function.Surjective (mfderiv 𝓘(ℝ,E k) 𝓘(ℝ,E k) C.symm 0) := by
    have e := (mdifferentiable_chart (I := 𝓘(ℝ,E k)) u).symm_comp_deriv hx
    change (mfderiv 𝓘(ℝ,E k) 𝓘(ℝ,E k) C.symm (C u)).comp _ = _ at e
    rw [zero] at e
    exact fun v => ⟨_,DFunLike.congr_fun e v⟩
  refine ⟨c, (N.smooth (C.symm 0)).comp 0 hd,?_,?_⟩
  swap
  ·
    have h : round k ∘ c.e = C.symm := funext fun z => (round k).apply_symm_apply _
    rw [h]; exact hd
  change LinearMap.range (mfderiv 𝓘(ℝ,E k) M.model
    ((a ∘ (round k).symm) ∘ C.symm) 0).toLinearMap = _
  rw [mfderiv_comp 0 ((N.smooth _).mdifferentiableAt (by simp))
    (hd.mdifferentiableAt (by simp)),hc]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := sur z
    exact ⟨w,rfl⟩

theorem positiveAtlas {a : Surface k → M} (N : Normal a l) (hk : 1 ≤ k)
    (w : DiskGen k) (hw : IsGenerator ℤ w) :
    ∃ c : ∀ x : Surface k, Chart k x, (∀ x, Adapted a (c x)) ∧
      ∀ e : ExactDisk k, ∀ x, Signed ℤ (c x) 1 (boundaryAt e w x) := by
  obtain ⟨b,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
  choose q hq using sphereChart N
  choose c hc hp using fun x => positiveChart (q x) (hq x) hk w hw (b (diskPair (k+1)))
  exact ⟨c,hc,fun e x => hp x e⟩

open HomologicalComplex
open private gen_iff from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_2
theorem diskGenerator (k : ℕ) : ∃ w : DiskGen k, IsGenerator ℤ w := by
  obtain ⟨o,⟨_,ho⟩,_⟩ := LocalDegree.generator ℤ (k+1) (E (k+1)) 0 (BeltCount.standard (k+1)) 1
  have iso : IsIso (pushH (↑(k+1 : ℕ)) (intoLocal (k+1))) := by
    have := DiskProduct.diskToLocal ℤ (k+1)
    exact (quasiIsoAt_iff_isIso_homologyMap _ (↑(k+1 : ℕ) : ℤ)).mp (by infer_instance :
      QuasiIsoAt (relativeMap (P202Specs.SingularChains.ordinaryFunctor ℤ ℤ) (intoLocal (k+1))) (↑(k+1 : ℕ)))
  obtain ⟨w,hw⟩ := (ModuleCat.epi_iff_surjective (pushH (↑(k+1 : ℕ)) (intoLocal (k+1)))).mp inferInstance o
  exact ⟨w,(gen_iff ℤ (pushH (↑(k+1 : ℕ)) (intoLocal (k+1))) w).mp (by rw [hw]; exact ho)⟩

def Compatible {a : Surface k → M} (N : Normal a l) (O : GEO12.Orientation M)
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (w : DiskGen k) (t : ℤˣ) : Prop :=
  ∀ (x : Surface k) (c : Chart k x), Adapted a c →
    ∀ (e : ExactDisk k) (s : ℤˣ), Signed ℤ c s (boundaryAt e w x) →
    ∀ (r : GEO12.Frame M (a x)) (R : E l ≃L[ℝ] E l),
    (∀ i, r (slots (.inr i)) = mfderiv 𝓘(ℝ,E k) M.model (a ∘ c.e) 0 (EuclideanSpace.single i 1)) →
    (∀ j, R (EuclideanSpace.single j 1) =
      mfderiv M.model 𝓘(ℝ,E l) N.proj (a x) (r (slots (.inl j)))) →
    (((s * t * detUnit R).val : ℤ) : ℝ) = O.sign _ r

def UniformComparison : Prop :=
  ∀ {k l : ℕ} {M : Space}, 1 ≤ k → 1 ≤ l → ClosedSpace M →
    ∀ {a : Surface k → M} (N : Normal a l) (O : GEO12.Orientation M)
      (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (w : DiskGen k), IsGenerator ℤ w →
      ∃ t, Compatible N O slots w t

theorem compatibleNeg {a : Surface k → M} {N : Normal a l} {O : GEO12.Orientation M}
    {slots : Fin l ⊕ Fin k ≃ Fin M.dim} {w : DiskGen k} {t : ℤˣ}
    (h : Compatible N O slots w t) : Compatible N O slots (-w) (-t) := by
  intro x c hc e s hs r R hr hR
  have hn : Signed ℤ c (-s) (boundaryAt e w x) := by
    obtain ⟨z,hz,ez⟩ := hs
    refine ⟨-z,?_,?_⟩
    · rw [map_neg,DLinearSign.oriented_eq ℤ _ _ hz]
      simpa only [Units.val_neg,neg_zsmul] using DLinearSign.oriented ℤ (frame k) (-s)
    · rw [map_neg,ez]
      unfold boundaryAt
      rw [map_neg,map_neg,map_neg,neg_neg]
  simpa only [neg_mul,mul_neg] using h x c hc e (-s) hn r R hr hR

theorem reverseDisk (cmp : UniformComparison) {a : Surface k → M}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (cl : ClosedSpace M)
    (N : Normal a l) (O : GEO12.Orientation M) (slots : Fin l ⊕ Fin k ≃ Fin M.dim)
    (t : ℤˣ) : ∃ w, IsGenerator ℤ w ∧ Compatible N O slots w t := by
  obtain ⟨w,hw⟩ := diskGenerator k
  obtain ⟨u,hu⟩ := cmp hk hl cl N O slots w hw
  have e : t = u ∨ t = -u := by
    rcases Int.units_eq_one_or t with rfl|rfl <;> rcases Int.units_eq_one_or u with rfl|rfl <;> simp
  rcases e with rfl|rfl
  · exact ⟨w,hw,hu⟩
  · refine ⟨-w,?_,compatibleNeg hu⟩
    unfold IsGenerator at *
    simpa [Function.comp_def] using (Equiv.neg _).bijective.comp hw

theorem orientOfComparison (cmp : UniformComparison) : PairedSignSpec.statement := by
  intro d n M hd dim cl O A B f g T slots perm first second w o hw ho
  let rev := ((Equiv.sumComm (Fin (d-2)) (Fin 2)).trans slots).trans perm
  have hk : 1 ≤ d-2 := by omega
  have h2 : 1 ≤ 2 := by decide
  choose t ht using fun j => signedOfGenerator (BeltCount.standard 2) (ho j)
  choose v hv cv using fun j => reverseDisk cmp hk h2 cl (T.right j) O slots (t j)
  choose u cu using fun i => cmp h2 hk cl (T.left i) O rev (w i) (hw i)
  have localExists (i : Fin n) : ∃ p : LocalGen (d-2),
      Signed ℤ (BeltCount.standard (d-2)) (u i) p ∧ IsGenerator ℤ p :=
    (LocalDegree.generator ℤ (d-2) (E (d-2)) 0 (BeltCount.standard (d-2)) (u i)).exists
  choose p hp gp using localExists
  choose c hc pc using fun i => positiveAtlas (T.left i) h2 (w i) (hw i)
  choose b hb pb using fun j => positiveAtlas (T.right j) hk (v j) (hv j)
  choose F fchart fsign using fun i j =>
    readCharts (T.right j) (T.span i j) (T.front i j) (c i) (hc i) (pc i) (t j) (ht j)
  choose G gchart gsign using fun j i =>
    readCharts (T.left i) (fun y x h => (sup_comm _ _).trans (T.span i j x y h.symm))
      (T.back j i) (b j) (hb j) (pb j) (u i) (hp i)
  refine ⟨v,p,hv,gp,F,G,-1,?_⟩
  intro i j x y h hx hy
  let L := mfderiv 𝓘(ℝ,E 2) M.model (A i ∘ (c i x).e) 0
  let K := mfderiv 𝓘(ℝ,E (d-2)) M.model (B j ∘ (b j y).e) 0
  have span : LinearMap.range L.toLinearMap ⊔ LinearMap.range K.toLinearMap = ⊤ := by
    unfold L K
    rw [(hc i x).2.1,(hb j y).2.1,T.span i j x y h]
  obtain ⟨r,hr,hr'⟩ := joinedFrame (x := A i x) slots L.toLinearMap K.toLinearMap span
  refine ⟨r,by rw [fchart]; exact hr,by rw [gchart]; exact hr',?_,?_⟩
  · obtain ⟨R,e,hR⟩ := fsign i j x y h
    obtain ⟨D,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
    have he := cv j y (b j y) (hb j y) (D _) 1 (pb j _ y) r R hr' (fun z => by
      exact (hR _).trans (congrArg (mfderiv M.model 𝓘(ℝ,E 2) (T.right j).proj (B j y)) (hr z).symm))
    rw [one_mul] at he
    rw [e]
    exact he.trans (congrArg (fun z : M => O.sign z r) h.symm)
  · obtain ⟨R,e,hR⟩ := gsign j i y x h.symm
    obtain ⟨D,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
    have he := cu i x (c i x) (hc i x) (D _) 1 (pc i _ x) (r.reindex perm) R
      (fun z => by simp only [rev,Equiv.trans_apply,Module.Basis.reindex_apply,Equiv.symm_apply_apply]; exact hr z)
      (fun z => by
        simp only [rev,Equiv.trans_apply,Module.Basis.reindex_apply,Equiv.symm_apply_apply]
        exact (hR _).trans (congrArg (mfderiv M.model 𝓘(ℝ,E (d-2)) (T.left i).proj (A i x)) (hr' z).symm))
    rw [one_mul] at he
    rw [e,he]
    simp

set_option maxHeartbeats 240000
/-- Relative to a frame whose first block lifts the standard normal basis,
the other frame has block triangular transition matrix. -/
theorem normalBlockDet {V : Type} [AddCommGroup V] [Module ℝ V]
    (slots : Fin l ⊕ Fin k ≃ Fin d) (b : Module.Basis (Fin d) ℝ V) (r : Fin d → V)
    (P : V →ₗ[ℝ] E l) (L : E k →ₗ[ℝ] V)
    (R : E l →ₗ[ℝ] E l) (S : E k →ₗ[ℝ] E k)
    (hP : ∀ i, P (b (slots (.inl i))) = EuclideanSpace.single i 1)
    (hz : ∀ v, P (L v) = 0)
    (hL : ∀ j, b (slots (.inr j)) = L (EuclideanSpace.single j 1))
    (hR : ∀ i, P (r (slots (.inl i))) = R (EuclideanSpace.single i 1))
    (hS : ∀ j, r (slots (.inr j)) = L (S (EuclideanSpace.single j 1))) :
    (b.toMatrix r).det =
      R.det * S.det := by
  let u := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
  let v := (EuclideanSpace.basisFun (Fin k) ℝ).toBasis
  have hp (i : Fin l) : b.coord (slots (.inl i)) = (u.coord i).comp P := by
    apply b.ext
    intro z
    obtain ⟨j,rfl⟩ := slots.surjective z
    cases j with
    | inl j =>
      rw [LinearMap.comp_apply,hP,show EuclideanSpace.single j (1 : ℝ) = u j by simp [u]]
      simp [Finsupp.single_apply]
    | inr j =>
      rw [LinearMap.comp_apply,hL,hz,map_zero,← hL]
      simp
  have hl (i : Fin k) : (b.coord (slots (.inr i))).comp L = v.coord i := by
    apply v.ext
    intro j
    have e : L (v j) = b (slots (.inr j)) := by simp [v,hL]
    rw [LinearMap.comp_apply,e]
    simp [Finsupp.single_apply]
  let C := (b.toMatrix r).submatrix (fun j => slots (.inr j)) (fun i => slots (.inl i))
  have eq : (b.toMatrix r).submatrix slots slots =
      Matrix.fromBlocks (LinearMap.toMatrix u u R) 0 C
        (LinearMap.toMatrix v v S) := by
    ext i j
    cases i <;> cases j
    · simp only [Matrix.submatrix_apply,Module.Basis.toMatrix_apply,Matrix.fromBlocks_apply₁₁,
        LinearMap.toMatrix_apply]
      rw [show u _ = _ from EuclideanSpace.basisFun_apply _ _ _]
      exact (LinearMap.congr_fun (hp _) _).trans (by rw [LinearMap.comp_apply,hR]; rfl)
    · simp only [Matrix.submatrix_apply,Module.Basis.toMatrix_apply,Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact (LinearMap.congr_fun (hp _) _).trans (by rw [LinearMap.comp_apply,hS,hz,map_zero])
    · rfl
    · simp only [Matrix.submatrix_apply,Module.Basis.toMatrix_apply,Matrix.fromBlocks_apply₂₂,
        LinearMap.toMatrix_apply,hS]
      rw [show v _ = _ from EuclideanSpace.basisFun_apply _ _ _]
      exact LinearMap.congr_fun (hl _) _
  rw [← Matrix.det_submatrix_equiv_self slots,eq,Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix,LinearMap.det_toMatrix]


theorem normalBlockSign {x : M} (O : GEO12.Orientation M)
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (b r : GEO12.Frame M x)
    (P : GEO12.Tangent M x →ₗ[ℝ] E l) (L : E k →ₗ[ℝ] GEO12.Tangent M x)
    (R : E l ≃L[ℝ] E l) (S : E k ≃L[ℝ] E k)
    (hP : ∀ i, P (b (slots (.inl i))) = EuclideanSpace.single i 1)
    (hz : ∀ v, P (L v) = 0)
    (hL : ∀ j, b (slots (.inr j)) = L (EuclideanSpace.single j 1))
    (hR : ∀ i, P (r (slots (.inl i))) = R (EuclideanSpace.single i 1))
    (hS : ∀ j, r (slots (.inr j)) = L (S (EuclideanSpace.single j 1))) :
    O.sign x r = ((detUnit R).val : ℝ) * ((detUnit S).val : ℝ) * O.sign x b := by
  have e : (b.toMatrix r).det = (LinearEquiv.det R.toLinearEquiv).val * (LinearEquiv.det S.toLinearEquiv).val := by
    rw [LinearEquiv.coe_det,LinearEquiv.coe_det]
    exact normalBlockDet slots b r P L R.toLinearMap S.toLinearMap hP hz hL hR hS
  rw [O.change x b r,e]
  congr 1
  rw [detUnit_val,detUnit_val]
  unfold LinearSignSpec.sign
  generalize LinearEquiv.det R.toLinearEquiv = u
  generalize LinearEquiv.det S.toLinearEquiv = v
  rcases lt_or_gt_of_ne u.ne_zero with hu|hu <;>
    rcases lt_or_gt_of_ne v.ne_zero with hv|hv
  · simp [hu.not_gt,hv.not_gt,mul_pos_of_neg_of_neg hu hv]
  · simp [hu.not_gt,hv,(mul_neg_of_neg_of_pos hu hv).not_gt]
  · simp [hu,hv.not_gt,(mul_neg_of_pos_of_neg hu hv).not_gt]
  · simp [hu,hv,mul_pos hu hv]

/-- The sign of a change of centered parameters for a fixed generator. -/
theorem signTransition {X : Type} [TopologicalSpace X] {x : X}
    (p q : Chart k x) {s t : ℤˣ} {v : LocalGroup ℤ X x k}
    (hv : IsGenerator ℤ v) (hp : Signed ℤ p s v) (hq : Signed ℤ q t v)
    (S : E k ≃L[ℝ] E k) (hS : Germ (q.e.symm ∘ p.e) S) :
    s * t * detUnit S = 1 := by
  obtain ⟨z,hz,ez⟩ := hp
  obtain ⟨w,hw,ew⟩ := hq
  have sub : ∀ᶠ u in 𝓝 0, p.e u ∈ q.e.target := by
    apply (p.e.continuousAt p.mem).eventually
    apply q.e.open_target.mem_nhds
    rw [p.center.trans q.center.symm]
    exact q.e.map_source q.mem
  have h := (DChartSign.transition ℤ k (E k) (E k) (q.e.symm ∘ p.e) S hS
    p.domain q.domain X x (p.param p.domain Set.Subset.rfl) (q.param q.domain Set.Subset.rfl)
    (sub.mono fun u hu a ha b hb => by
      change p.e a.val = q.e b.val
      rw [ha,hb,Function.comp_apply,q.e.right_inv hu]) (frame k) (frame k) s t z w hz hw).1
  change _ = (s.val * t.val * LinearSignSpec.sign S) • _ at h
  rw [ez,ew] at h
  apply Units.ext
  rw [Units.val_mul,Units.val_mul,detUnit_val,Units.val_one]
  apply (zgen hv).1
  exact h.symm.trans (one_smul ℤ v).symm


section Translate
open P202.LocalOrientation
variable {X : Type} [TopologicalSpace X]
    (p : OpenPartialHomeomorph (E k) X) (full : p.source = univ)
include full

def shifted (full : p.source = univ) (u : E k) : Chart k (p u) where
  e := (Homeomorph.addRight u).toOpenPartialHomeomorph.trans p
  mem := ⟨mem_univ _,by rw [full]; trivial⟩
  center := by change p (0 + u) = _; rw [zero_add]

abbrev InPatch (K : Set X) := supportedPair p.target (Subtype.val ⁻¹' K)

def subtractCenter (K : Set X) (u : E k) (hu : p u ∈ K) :
    InPatch p K ⟶ localPair (E k) 0 where
  map := TopCat.ofHom ⟨fun z => p.symm z.val - u,
    p.symm.continuousOn.domRestrict.sub continuous_const⟩
  mapsTo := by
    intro z hz eq
    change p.symm z.val - u = 0 at eq
    apply hz
    change z.val ∈ K
    rwa [← p.right_inv z.property,sub_eq_zero.mp eq]

theorem shiftedSigned [T1Space X] {K : Set X} (u : E k) (hu : p u ∈ K)
    (v : SupportedGroup ℤ X univ k)
    (z : H (InPatch p K) k)
    (hz : pushH k (openSupportInclusion p.target K) z = pushH k (supportMap (subset_univ K)) v)
    (s : ℤˣ) :
    Signed ℤ (shifted p full u) s (restrictPoint ℤ (mem_univ (p u)) k v) ↔
      LinearSignSpec.Oriented ℤ (frame k) s (pushH k (subtractCenter p K u hu) z) := by
  let c := shifted p full u
  let F := relativeHomologyFunctor ℤ ℤ (k : ℤ)
  have mem (x : p.target) : p.symm x.val - u ∈ c.e.source :=
    ⟨mem_univ _,by rw [full]; trivial⟩
  let g : InPatch p K ⟶ c.domain.cut.excised := {
    map := TopCat.ofHom ⟨fun x => ⟨p.symm x.val - u,not_not.mpr (mem x)⟩,
      (p.symm.continuousOn.domRestrict.sub continuous_const).subtype_mk _⟩
    mapsTo := fun x hx => (subtractCenter p K u hu).mapsTo hx }
  let j := c.param c.domain Set.Subset.rfl
  have gj : g ≫ j = openSupportInclusion p.target K ≫ pointMap hu := by
    apply PairMap.ext
    ext x
    change p (p.symm x.val - u + u) = x.val
    rw [sub_add_cancel,p.right_inv x.property]
  have ej : F.map j (F.map g z) = restrictPoint ℤ (mem_univ (p u)) k v := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp,gj,Functor.map_comp,ModuleCat.comp_apply]
    change F.map (pointMap hu) (pushH k (openSupportInclusion p.target K) z) = _
    rw [hz]
    change F.map (pointMap hu) (F.map (supportMap (subset_univ K)) v) = _
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    rfl
  have ev : F.map c.domain.cut.inclusion (F.map g z) = pushH k (subtractCenter p K u hu) z := by
    rw [← ModuleCat.comp_apply,← Functor.map_comp]
    rfl
  constructor
  · rintro ⟨y,hy,ey⟩
    have : IsIso (F.map j) := LocalDegree.paramIso ℤ c _ _
    have e : y = F.map g z := (ModuleCat.mono_iff_injective (F.map j)).mp inferInstance (ey.trans ej.symm)
    rw [← ev,← e]
    exact hy
  · intro h
    rw [← ev] at h
    exact ⟨_,h,ej⟩

theorem shiftedConst [T2Space X] (u v : E k) (a : SupportedGroup ℤ X univ k)
    (s : ℤˣ) (hs : Signed ℤ (shifted p full u) s (restrictPoint ℤ (mem_univ (p u)) k a)) :
    Signed ℤ (shifted p full v) s (restrictPoint ℤ (mem_univ (p v)) k a) := by
  let γ := Path.segment u v
  have cp : Continuous p := continuousOn_univ.mp (full ▸ p.continuousOn)
  let K := range (p ∘ γ)
  have hK : IsClosed K := (isCompact_range (cp.comp γ.continuous)).isClosed
  have sub : K ⊆ p.target := by
    rintro _ ⟨t,rfl⟩
    exact p.map_source (by rw [full]; trivial)
  have hu : p u ∈ K := ⟨0,congrArg p γ.source⟩
  have hv : p v ∈ K := ⟨1,congrArg p γ.target⟩
  let i := openSupportInclusion p.target K
  have hi : IsIso (pushH k i) := openSupportInclusion_isIso ℤ p.target p.open_target K hK sub k
  obtain ⟨z,hz⟩ := (ModuleCat.epi_iff_surjective (pushH k i)).mp inferInstance
    (pushH k (supportMap (subset_univ K)) a)
  have Ht : P202Specs.PrismHomotopy.PairHomotopy
      (subtractCenter p K u hu) (subtractCenter p K v hv) := {
    homotopy := {
      toFun := fun w => p.symm w.2.val - γ w.1
      continuous_toFun := (p.symm.continuousOn.domRestrict.comp continuous_snd).sub
        (γ.continuous.comp continuous_fst)
      map_zero_left := fun z => congrArg (fun t => p.symm z.val - t) γ.source
      map_one_left := fun z => congrArg (fun t => p.symm z.val - t) γ.target }
    preserves := by
      intro t x e
      change p.symm x.val.val - γ t = 0 at e
      apply x.property
      exact ⟨t,(congrArg p (sub_eq_zero.mp e).symm).trans (p.right_inv x.val.property)⟩ }
  have eq : pushH k (subtractCenter p K u hu) = pushH k (subtractCenter p K v hv) :=
    (P202.PrismHomotopy.relativeHomology ℤ ℤ Ht k).1
  apply (shiftedSigned p full v hv a z hz s).mpr
  rw [← eq]
  exact (shiftedSigned p full u hu a z hz s).mp hs
end Translate

section Normalized
abbrev Model (M : Space) := Fin M.dim → ℝ
abbrev BasisM (M : Space) := Module.Basis (Fin M.dim) ℝ (Model M)

def Normalized (slots : Fin l ⊕ Fin k ≃ Fin M.dim)
    (P : Model M →ₗ[ℝ] E l) (L : E k →ₗ[ℝ] Model M) (b : BasisM M) : Prop :=
    (∀ i, P (b (slots (.inl i))) = EuclideanSpace.single i 1) ∧
    (∀ j, b (slots (.inr j)) = L (EuclideanSpace.single j 1))

theorem normalizedExists (x : M) (slots : Fin l ⊕ Fin k ≃ Fin M.dim)
    (P : Model M →ₗ[ℝ] E l) (L : E k →ₗ[ℝ] Model M) (hp : Function.Surjective P)
    (ker : LinearMap.ker P = LinearMap.range L) :
    ∃ b, Normalized (M := M) slots P L b := by
  obtain ⟨H,hH⟩ := P.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hp)
  have hi (u) : P (H u) = u := LinearMap.congr_fun hH u
  have span : LinearMap.range H ⊔ LinearMap.range L = ⊤ := by
    rw [← ker,eq_top_iff]
    intro v _
    exact Submodule.mem_sup.mpr ⟨_,⟨P v,rfl⟩,v-H (P v),
      LinearMap.mem_ker.mpr (by rw [map_sub,hi,sub_self]),add_sub_cancel _ _⟩
  obtain ⟨b,hb,hb'⟩ := joinedFrame (x := x) slots H L span
  exact ⟨b,fun i => (congrArg P (hb i)).trans (hi _),hb'⟩
end Normalized

abbrev tangentD (a : Surface k → M) {x : Surface k} (c : Chart k x) :
    E k →ₗ[ℝ] Model M := (mfderiv 𝓘(ℝ,E k) M.model (a ∘ c.e) 0).toLinearMap

theorem tangentInj {a : Surface k → M} (N : Normal a l) {x : Surface k} (c : Chart k x)
    (hc : Adapted a c) : Function.Injective (tangentD a c) := by
  have dim : Module.finrank ℝ (LinearMap.range (tangentD a c)) = Module.finrank ℝ (E k) := by
    unfold tangentD
    rw [hc.2.1]
    exact LinearMap.finrank_range_of_inj (f := (deriv a x).toLinearMap) (N.inj x)
  have h := (tangentD a c).finrank_range_add_finrank_ker
  rw [dim,add_eq_left] at h
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp h)

theorem changeCoordinates {a : Surface k → M} (N : Normal a l) {x : Surface k}
    (c q : Chart k x) (hc : Adapted a c) (hq : Adapted a q)
    (hd : ContDiffAt ℝ 1 (q.e.symm ∘ c.e) 0) :
    ∃ S : E k ≃L[ℝ] E k, Germ (q.e.symm ∘ c.e) S ∧
      ∀ v, tangentD a c v = tangentD a q (S v) := by
  let f := q.e.symm ∘ c.e
  have h0 : f 0 = 0 := by
    unfold f
    rw [Function.comp_apply,c.center.trans q.center.symm,q.e.left_inv q.mem]
  have h : a ∘ c.e =ᶠ[𝓝 0] (a ∘ q.e) ∘ f := by
    have mem : c.e 0 ∈ q.e.target := by
      rw [c.center.trans q.center.symm]; exact q.e.map_source q.mem
    filter_upwards [(c.e.continuousAt c.mem).eventually (q.e.open_target.mem_nhds mem)] with v hv
    exact congrArg a (q.e.right_inv hv).symm
  have hq' := hq.1
  have hq0 : ContMDiffAt 𝓘(ℝ,E k) M.model ∞ (a ∘ q.e) (f 0) := by rw [h0]; exact hq'
  have eq (v) : tangentD a c v = tangentD a q (fderiv ℝ f 0 v) := by
    have e := mfderiv_comp 0 (hq0.mdifferentiableAt (by simp))
      (contMDiffAt_iff_contDiffAt.mpr hd |>.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at e
    have t := DFunLike.congr_fun ((h.mfderiv_eq (I := 𝓘(ℝ,E k)) (I' := M.model)).trans e) v
    simp only at t
    change tangentD a c v = mfderiv 𝓘(ℝ,E k) M.model (a ∘ q.e) (f 0) (fderiv ℝ f 0 v) at t
    rw [h0] at t
    exact t
  have hi : Function.Injective (fderiv ℝ f 0).toLinearMap := by
    intro v u e
    exact tangentInj N c hc ((eq v).trans ((congrArg (tangentD a q) e).trans (eq u).symm))
  let S := (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  exact ⟨S,⟨h0,hd,(hd.differentiableAt one_ne_zero).hasFDerivAt⟩,eq⟩

structure SphereParam (k : ℕ) where
  p : OpenPartialHomeomorph (E k) (Surface k)
  full : p.source = univ
  sm : ContMDiff 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (round k ∘ p)
  inv : ∀ u, ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (p.symm ∘ (round k).symm) (round k (p u))
  onto : ∀ u, Function.Surjective (mfderiv 𝓘(ℝ,E k) 𝓘(ℝ,E k) (round k ∘ p) u)

namespace SphereParam
variable (q : SphereParam k) {a : Surface k → M} (N : Normal a l)
abbrev atPoint (u : E k) := shifted q.p q.full u
include N in
theorem smooth : ContMDiff 𝓘(ℝ,E k) M.model ∞ (a ∘ q.p) := by
  have eq : a ∘ q.p = (a ∘ (round k).symm) ∘ (round k ∘ q.p) :=
    funext fun u => congrArg a ((round k).symm_apply_apply _).symm
  rw [eq]; exact N.smooth.comp q.sm

include N in
theorem tangent (u : E k) :
    tangentD a (q.atPoint u) = (mfderiv 𝓘(ℝ,E k) M.model (a ∘ q.p) u).toLinearMap := by
  let f : E k → E k := fun v => v + u
  have hd : HasFDerivAt f (ContinuousLinearMap.id ℝ (E k)) 0 := (hasFDerivAt_id 0).add_const u
  unfold tangentD
  change (mfderiv 𝓘(ℝ,E k) M.model ((a ∘ q.p) ∘ f) 0).toLinearMap = _
  rw [mfderiv_comp 0 ((q.smooth N) _ |>.mdifferentiableAt (by simp))
    hd.differentiableAt.mdifferentiableAt,mfderiv_eq_fderiv,hd.fderiv,show f 0 = u from zero_add u]
  rfl

include N in
theorem adapted (u : E k) : Adapted a (q.atPoint u) := by
  have h : ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (fun z => z + u) 0 :=
    contMDiffAt_iff_contDiffAt.mpr (contDiff_id.add contDiff_const).contDiffAt
  refine ⟨((q.smooth N) _).comp 0 h,?_,(q.sm _).comp 0 h⟩
  change LinearMap.range (tangentD a (q.atPoint u)) = _
  rw [q.tangent N]
  have eq : a ∘ q.p = (a ∘ (round k).symm) ∘ (round k ∘ q.p) :=
    funext fun v => congrArg a ((round k).symm_apply_apply _).symm
  rw [eq,mfderiv_comp u ((N.smooth _).mdifferentiableAt (by simp))
    ((q.sm u).mdifferentiableAt (by simp))]
  ext v
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,rfl⟩
  · rintro ⟨z,rfl⟩
    obtain ⟨w,rfl⟩ := q.onto u z
    exact ⟨w,rfl⟩

theorem transition (u : E k) (c : Chart k (q.p u)) (hc : Adapted a c) :
    ContDiffAt ℝ 1 ((q.atPoint u).e.symm ∘ c.e) 0 := by
  have h : ContMDiffAt 𝓘(ℝ,E k) 𝓘(ℝ,E k) ∞ (q.p.symm ∘ (round k).symm) ((round k ∘ c.e) 0) := by
    rw [Function.comp_apply,c.center]; exact q.inv u
  have hd := contMDiffAt_iff_contDiffAt.mp (h.comp 0 hc.2.2)
  have eq : (q.p.symm ∘ (round k).symm) ∘ (round k ∘ c.e) = q.p.symm ∘ c.e :=
    funext fun z => congrArg q.p.symm ((round k).symm_apply_apply _)
  rw [eq] at hd
  exact (hd.sub contDiffAt_const).of_le (by simp)
end SphereParam

open IndexGeometry.GEO12.Atlas IndexGeometry.TOP08.Atlas
open Filter
theorem frameCoord {z y : M} (hy : y ∈ (triv M z).baseSet) :
    (chartFrame M z y).equivFun = (triv M z).linearEquivAt ℝ y hy := by
  classical
  simp only [chartFrame,dite_eq_left hy,Bundle.Trivialization.basisAt,Module.Basis.map_equivFun,Pi.basisFun_equivFun]
  rfl

theorem tangentCoords {F : E k → M} (hF : ContMDiff 𝓘(ℝ,E k) M.model ∞ F)
    (x v : E k) :
    ContinuousAt (fun u => (chartFrame M (F x) (F u)).equivFun
      (mfderiv 𝓘(ℝ,E k) M.model F u v)) x := by
  let T := triv M (F x)
  have hm : F x ∈ T.baseSet := mem_chart_source _ _
  have h : ContinuousAt (fun u => (⟨F u,mfderiv 𝓘(ℝ,E k) M.model F u v⟩ : TangentBundle M.model M)) x :=
    (hF.continuous_tangentMap (by simp)).continuousAt.comp
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E k)).symm.continuous.comp
        (continuous_id.prodMk (continuous_const (y := v)))).continuousAt
  have e := (T.continuousAt (x := ⟨F x,mfderiv 𝓘(ℝ,E k) M.model F x v⟩)
    (T.mem_source.mpr hm)).comp_of_eq h rfl
  apply e.snd.congr
  filter_upwards [hF.continuous.continuousAt.eventually (T.open_baseSet.mem_nhds hm)] with u hu
  rw [frameCoord hu]
  rfl

theorem projCoords {F : E k → M} (hF : Continuous F) (P : M → E l)
    (x : E k) (hp : ContMDiffAt M.model 𝓘(ℝ,E l) ∞ P (F x)) (v : Model M) :
    ContinuousAt (fun u => mfderiv M.model 𝓘(ℝ,E l) P (F u)
      ((chartFrame M (F x) (F u)).equivFun.symm v) : E k → E l) x := by
  let T := triv M (F x)
  have hm : F x ∈ T.baseSet := mem_chart_source _ _
  have h : ContinuousAt (fun u => (⟨F u,(chartFrame M (F x) (F u)).equivFun.symm v⟩ :
      TangentBundle M.model M)) x := by
    apply ((T.continuousAt_symm_prodMk_left (v := v) hm).comp hF.continuousAt).congr
    filter_upwards [hF.continuousAt.eventually (T.open_baseSet.mem_nhds hm)] with u hu
    rw [frameCoord hu]
    exact (T.mk_symm hu v).symm
  have e := hp.continuousAt_tangentMap
    (x₀ := ⟨F x,(chartFrame M (F x) (F x)).equivFun.symm v⟩) (by simp)
  exact ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,E l)).continuous.continuousAt.comp (e.comp_of_eq h rfl)).snd

theorem detContinuous {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}
    (A : X → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i j, ContinuousAt (fun y => A y i j) x) :
    ContinuousAt (fun y => (A y).det) x := by
  have ha : ContinuousAt A x := continuousAt_pi.mpr fun i => continuousAt_pi.mpr (h i)
  exact (continuous_id.matrix_det (n := Fin n) (R := ℝ)).continuousAt.comp ha

theorem alongDet {F : E k → M} (hF : ContMDiff 𝓘(ℝ,E k) M.model ∞ F)
    (π : M → E l) (hp : ∀ u, ContMDiffAt M.model 𝓘(ℝ,E l) ∞ π (F u))
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (b : E k → BasisM M)
    (P : E k → Model M →ₗ[ℝ] E l) (L : E k → E k →ₗ[ℝ] Model M)
    (ep : ∀ u, P u = (mfderiv M.model 𝓘(ℝ,E l) π (F u)).toLinearMap)
    (el : ∀ u, L u = (mfderiv 𝓘(ℝ,E k) M.model F u).toLinearMap)
    (sur : ∀ u, Function.Surjective (P u)) (kill : ∀ u v, P u (L u v) = 0)
    (hb : ∀ u, Normalized (M := M) slots (P u) (L u) (b u)) (x : E k) :
    ContinuousAt (fun u => ((chartFrame M (F x) (F u)).toMatrix (b u)).det) x := by
  let B : E k → BasisM M := fun u => chartFrame M (F x) (F u)
  obtain ⟨H,hH⟩ := (P x).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr (sur x))
  let D := (B x).equivFun.toLinearMap.comp H
  let W := fun u => (B u).equivFun.symm.toLinearMap.comp D
  let Z := fun u => (P u).comp (W u)
  have zx : Z x = LinearMap.id := by
    apply LinearMap.ext; intro v
    change P x ((B x).equivFun.symm ((B x).equivFun (H v))) = _
    rw [LinearEquiv.symm_apply_apply]
    exact LinearMap.congr_fun hH _
  have hz : ContinuousAt (fun u => (Z u).det) x := by
    let e := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
    simp_rw [← LinearMap.det_toMatrix e (Z _)]
    apply detContinuous
    intro i j
    simp only [LinearMap.toMatrix_apply]
    have hc : ContinuousAt (fun u => Z u (e j)) x := by
      simp only [Z,LinearMap.comp_apply,ep]
      exact projCoords hF.continuous π x (hp x) (D (e j))
    exact (e.coord i).continuous_of_finiteDimensional.continuousAt.comp hc
  let r := fun u i => Sum.elim (fun j => W u (EuclideanSpace.single j 1))
    (fun j => L u (EuclideanSpace.single j 1)) (slots.symm i)
  have hr : ContinuousAt (fun u => ((B u).toMatrix (r u)).det) x := by
    apply detContinuous
    intro i j
    change ContinuousAt (fun u => (B u).equivFun (r u j) i) x
    obtain ⟨j,rfl⟩ := slots.surjective j
    cases j with
    | inl j =>
      simp only [r,Equiv.symm_apply_apply,Sum.elim_inl,W,LinearMap.comp_apply,
        LinearEquiv.coe_coe,LinearEquiv.apply_symm_apply]
      exact continuousAt_const
    | inr j =>
      simp only [r,Equiv.symm_apply_apply,Sum.elim_inr,el]
      exact (continuous_apply i).continuousAt.comp (tangentCoords hF x (EuclideanSpace.single j 1))
  have ne : (Z x).det ≠ 0 := by rw [zx,LinearMap.det_id]; exact one_ne_zero
  apply (hr.div hz ne).congr
  filter_upwards [hz.eventually_ne ne] with u hu
  have eq := normalBlockDet slots (b u) (r u) (P u) (L u) (Z u) LinearMap.id
    (hb u).1 (kill u) (hb u).2 (fun i => by simp [r,Z]) (fun j => by simp [r])
  rw [LinearMap.det_id,mul_one] at eq
  change ((B u).toMatrix (r u)).det / (Z u).det = ((B u).toMatrix (b u)).det
  rw [div_eq_iff hu,← eq,← Matrix.det_mul,Module.Basis.toMatrix_mul_toMatrix]

theorem alongSign {F : E k → M} (hF : ContMDiff 𝓘(ℝ,E k) M.model ∞ F)
    (O : GEO12.Orientation M) (b : E k → BasisM M)
    (hd : ∀ x, ContinuousAt (fun u => ((chartFrame M (F x) (F u)).toMatrix (b u)).det) x) :
    IsLocallyConstant (fun u => O.sign (F u) (b u)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let B := fun u => chartFrame M (F x) (F u)
  have hc : ContinuousAt (fun u => O.sign (F u) (B u)) x :=
    ((O.continuous _ (chart M (F x)).open_source _ (chartFrame_smooth M (F x))).continuousAt
      ((chart M (F x)).open_source.mem_nhds (mem_chart_source _ _))).comp hF.continuous.continuousAt
  have ev : ∀ᶠ u in 𝓝 x, O.sign (F u) (B u) = O.sign (F x) (B x) := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num))] with u hu
    change dist (O.sign (F u) (B u)) (O.sign (F x) (B x)) < 1 at hu
    rw [Real.dist_eq,abs_lt] at hu
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (O.unit _ (B u)) with h|h <;>
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp (O.unit _ (B x)) with e|e <;> linarith
  let D := fun u => ((B u).toMatrix (b u)).det
  have ne : D x ≠ 0 := ((B x).isUnit_det (b x)).ne_zero
  have ds : ∀ᶠ u in 𝓝 x, 0 < D u ↔ 0 < D x := by
    rcases lt_or_gt_of_ne ne with h|h
    · filter_upwards [(hd x).eventually (gt_mem_nhds h)] with u hu
      exact iff_of_false (not_lt_of_gt hu) (not_lt_of_gt h)
    · filter_upwards [(hd x).eventually (lt_mem_nhds h)] with u hu
      exact iff_of_true hu h
  filter_upwards [ev,ds] with u hu h
  rw [O.change (F u) (B u) (b u),O.change (F x) (B x) (b x),hu]
  simp only [D] at h
  exact congrArg (fun a : ℝ => a * O.sign (F x) (B x)) (if_congr h rfl rfl)

abbrev normalD {a : Surface k → M} (N : Normal a l) (x : Surface k) : Model M →ₗ[ℝ] E l :=
  (mfderiv M.model 𝓘(ℝ,E l) N.proj (a x)).toLinearMap

def AtSign {a : Surface k → M} (N : Normal a l) (O : GEO12.Orientation M)
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (w : DiskGen k) (x : Surface k) (t : ℤˣ) :=
  ∀ (c : Chart k x), Adapted a c →
    ∀ (e : ExactDisk k) (s : ℤˣ), Signed ℤ c s (boundaryAt e w x) →
    ∀ (r : GEO12.Frame M (a x)) (R : E l ≃L[ℝ] E l),
    (∀ i, r (slots (.inr i)) = tangentD a c (EuclideanSpace.single i 1)) →
    (∀ j, R (EuclideanSpace.single j 1) = normalD N x (r (slots (.inl j)))) →
    (((s * t * detUnit R).val : ℤ) : ℝ) = O.sign _ r

theorem atSignUnique {a : Surface k → M} (N : Normal a l) (O : GEO12.Orientation M)
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (w : DiskGen k)
    (hk : 1 ≤ k) (hw : IsGenerator ℤ w) (x : Surface k) (t t' : ℤˣ)
    (h : AtSign N O slots w x t) (h' : AtSign N O slots w x t') : t = t' := by
  obtain ⟨q,hq⟩ := sphereChart N x
  obtain ⟨D,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
  obtain ⟨s,hs,_⟩ := signAt q hk w hw (D _)
  have ker : LinearMap.ker (normalD N x) = LinearMap.range (tangentD a q) :=
    (N.ker x).trans hq.2.1.symm
  obtain ⟨b,hb⟩ := normalizedExists (a x) slots (normalD N x) (tangentD a q) (N.onto x) ker
  let R := ContinuousLinearEquiv.refl ℝ (E l)
  have eq := (h q hq (D _) s hs b R hb.2 (fun j => (hb.1 j).symm)).trans
    (h' q hq (D _) s hs b R hb.2 (fun j => (hb.1 j).symm)).symm
  exact mul_left_cancel (mul_right_cancel (Units.ext (Int.cast_injective (α := ℝ) eq)))

theorem unitReal (r : ℝ) (h : |r| = 1) : ∃ t : ℤˣ, (t.val : ℝ) = r := by
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with e|e
  · exact ⟨1,by simp [e]⟩
  · exact ⟨-1,by simp [e]⟩

theorem paramSign {a : Surface k → M} (N : Normal a l) (O : GEO12.Orientation M)
    (slots : Fin l ⊕ Fin k ≃ Fin M.dim) (w : DiskGen k)
    (hk : 1 ≤ k) (hw : IsGenerator ℤ w) (q : SphereParam k) :
    ∃ t, ∀ u, AtSign N O slots w (q.p u) t := by
  let P := fun u => normalD N (q.p u)
  let L := fun u => tangentD a (q.atPoint u)
  have ker (u) : LinearMap.ker (P u) = LinearMap.range (L u) :=
    (N.ker _).trans (q.adapted N u).2.1.symm
  have kill (u v) : P u (L u v) = 0 :=
    LinearMap.mem_ker.mp ((ker u).symm ▸ (show L u v ∈ LinearMap.range (L u) from ⟨v,rfl⟩))
  choose b hb using fun u => normalizedExists (a (q.p u)) slots (P u) (L u) (N.onto _) (ker u)
  have loc := alongSign (q.smooth N) O b (alongDet (q.smooth N) N.proj
    (fun u => N.regular (q.p u)) slots b P L (fun _ => rfl) (q.tangent N) (fun _ => N.onto _) kill hb)
  obtain ⟨d,hd⟩ := unitReal _ (O.unit (a (q.p 0)) (b 0))
  obtain ⟨D,_⟩ := JointTopology.Singular.ordinary_les.{0,0,0} ℤ ℤ
  obtain ⟨t,ht,_⟩ := signAt (q.atPoint 0) hk w hw (D _)
  refine ⟨t * d,?_⟩
  intro u c hc e s hs r R hr hR
  have ht' : Signed ℤ (q.atPoint u) t (boundaryAt e w (q.p u)) :=
    shiftedConst q.p q.full 0 u _ t ht
  obtain ⟨S,hS,hv⟩ := changeCoordinates N c (q.atPoint u) hc (q.adapted N u) (q.transition u c hc)
  have st := signTransition c (q.atPoint u) (boundaryGenerator hk e w hw _) hs ht' S hS
  have eq := normalBlockSign (x := a (q.p u)) O slots (b u) r (P u) (L u) R S
    (hb u).1 (kill u) (hb u).2 (fun i => (hR i).symm) (fun j => (hr j).trans (hv _))
  have sd : s * t = detUnit S := by
    have hss : detUnit S * detUnit S = 1 := by
      rcases Int.units_eq_one_or (detUnit S) with h|h <;> simp [h]
    exact mul_right_cancel (st.trans hss.symm)
  have db : O.sign (a (q.p u)) (b u) = (d.val : ℝ) :=
    (loc.apply_eq_of_preconnectedSpace u 0).trans hd.symm
  rw [eq,db,← mul_assoc,sd,Units.val_mul,Units.val_mul,Int.cast_mul,Int.cast_mul]
  ring

theorem sphereChartParam (C : OpenPartialHomeomorph (Surgery.S k) (E k))
    (hC : C ∈ IsManifold.maximalAtlas 𝓘(ℝ,E k) ∞ (Surgery.S k))
    (hd : C.MDifferentiable 𝓘(ℝ,E k) 𝓘(ℝ,E k))
    (all : C.target = univ) (x : Surface k) (hx : round k x ∈ C.source) :
    ∃ q : SphereParam k, x ∈ q.p.target := by
  let p := C.symm.trans (round k).symm.toOpenPartialHomeomorph
  have mem (u : E k) : u ∈ C.target := all.symm ▸ mem_univ u
  have eq : round k ∘ p = C.symm := funext fun u => (round k).apply_symm_apply _
  have eq' : p.symm ∘ (round k).symm = C := funext fun y =>
    congrArg C ((round k).apply_symm_apply y)
  have hx : x ∈ p.target := by
    change x ∈ (Set.univ : Set (Surface k)) ∧ round k x ∈ C.source
    exact ⟨mem_univ _,hx⟩
  refine ⟨⟨p,eq_univ_of_forall (fun u => ⟨mem u,mem_univ _⟩),?_,?_,?_⟩,
    hx⟩
  · rw [eq]
    exact fun u => contMDiffAt_symm_of_mem_maximalAtlas hC (mem u)
  · intro u
    rw [eq',show round k (p u) = _ from congrFun eq u]
    exact contMDiffAt_of_mem_maximalAtlas hC (C.map_target (mem u))
  · intro u
    rw [eq]
    have e' := hd.symm_comp_deriv (C.map_target (mem u))
    change (mfderiv 𝓘(ℝ,E k) 𝓘(ℝ,E k) C.symm (C (C.symm u))).comp _ = _ at e'
    rw [C.right_inv (mem u)] at e'
    exact fun v => ⟨_,DFunLike.congr_fun e' v⟩

theorem sphereParamAt (x : Surface k) : ∃ q : SphereParam k, x ∈ q.p.target := by
  let z := round k x
  have all : (chartAt (E k) z).target = univ := by
    let : Fact (Module.finrank ℝ (V (k+1)) = k+1) := ⟨by simp [V]⟩
    exact stereographic'_target (-z)
  exact sphereChartParam (chartAt (E k) z) (IsManifold.chart_mem_maximalAtlas z)
    (mdifferentiable_chart z) all x (mem_chart_source (E k) z)
theorem uniformComparison : UniformComparison := by
  intro k l M hk hl cl a N O slots w hw
  have around (x : Surface k) : ∃ t, ∀ᶠ y in 𝓝 x, AtSign N O slots w y t := by
    obtain ⟨q,hq⟩ := sphereParamAt x
    obtain ⟨t,ht⟩ := paramSign N O slots w hk hw q
    refine ⟨t,?_⟩
    filter_upwards [q.p.open_target.mem_nhds hq] with y hy
    simpa only [q.p.right_inv hy] using ht (q.p.symm y)
  choose t ht using around
  have loc : IsLocallyConstant t := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    filter_upwards [ht x] with y hy
    exact atSignUnique N O slots w hk hw y _ _ (ht y).self_of_nhds hy
  have : PreconnectedSpace (Surgery.S k) := isPreconnected_iff_preconnectedSpace.mp
    (isPreconnected_sphere (Module.one_lt_rank_of_one_lt_finrank
      (by simp [V,show 0 < k from hk])) _ _)
  by_cases h : Nonempty (Surface k)
  · obtain ⟨x⟩ := h
    refine ⟨t x,?_⟩
    intro y
    have e := (loc.comp_continuous (round k).symm.continuous).apply_eq_of_preconnectedSpace
      (round k x) (round k y)
    simp only [Function.comp_apply,Homeomorph.symm_apply_apply] at e
    rw [e]
    exact (ht y).self_of_nhds
  · exact ⟨1,fun y => (h ⟨y⟩).elim⟩

theorem orient : PairedSignSpec.statement := orientOfComparison uniformComparison
end IndexGeometry.TOP08.PairedCrossSigns
