import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP05.Support.Collars
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.DeformationTrace
import Mathlib.Topology.Order.ProjIcc

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.GEO12 IndexGeometry.TOP05.BordismSpec Set Filter
namespace IndexGeometry.TOP05.DeformationTrace
open Collars SmoothManifolds.ModelData SmoothManifolds.AtlasData
variable {M : Manifold} {d : ℕ}

def reflect (b : Bool) (t : ℝ) := if b then 1-t else t
@[simp] theorem twice (b : Bool) (t : ℝ) : reflect b (reflect b t) = t := by
  cases b <;> simp [reflect]
theorem reflects (b : Bool) {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) :
    reflect b t ∈ Icc (0:ℝ) 1 := by
  cases b
  · exact h
  · simp only [reflect, ite_true]; constructor <;> linarith [h.1,h.2]
theorem refSmooth (b : Bool) : ContDiff ℝ ∞ (reflect b) := by
  cases b <;> unfold reflect <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> fun_prop

def headVec (z : Euclidean (d+1)) : Euclidean d := Fin.init z
def tailVal (z : Euclidean (d+1)) : ℝ := z (Fin.last d)
theorem headSmooth (d : ℕ) : ContDiff ℝ ∞ (@headVec d) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin (d+1) => ℝ) i.castSucc
theorem tailSmooth (d : ℕ) : ContDiff ℝ ∞ (@tailVal d) :=
  contDiff_apply ℝ (fun _ : Fin (d+1) => ℝ) (Fin.last d)
@[simp] theorem headJoin (v : Euclidean d) (t : ℝ) : headVec (joinTime (v,t)) = v :=
  Fin.init_snoc _ _
@[simp] theorem tailJoin (v : Euclidean d) (t : ℝ) : tailVal (joinTime (v,t)) = t :=
  by simp [tailVal,joinTime]

def patch (h : Closed M) (x : M) (b : Bool) :
    ModelChart (M.dim+1) .halfSpace (Time × M) :=
  let e := fullChart h x
  { toFun := fun p => ⟨joinTime (e p.2,reflect b p.1.val),by
      change tailVal (joinTime _) ≥ 0
      rw [tailJoin]; exact (reflects b p.1.property).1⟩
    invFun := fun z => (projIcc 0 1 zero_le_one (reflect b (tailVal z.val)),e.symm (headVec z.val))
    source := {p | reflect b p.val < 1} ×ˢ e.source
    target := {z | tailVal z.val < 1 ∧ headVec z.val ∈ e.target}
    map_source' := by
      rintro p ⟨ht,hx⟩
      exact ⟨by rw [tailJoin]; exact ht,by rw [headJoin]; exact e.map_source hx⟩
    map_target' := by
      rintro z ⟨ht,hx⟩
      refine ⟨?_,e.map_target hx⟩
      change reflect b (projIcc (0:ℝ) 1 zero_le_one (reflect b (tailVal z.val))).val < 1
      rw [projIcc_of_mem _ (reflects b (show tailVal z.val ∈ Icc 0 1 from ⟨z.property,ht.le⟩))]
      simpa using ht
    left_inv' := by
      rintro ⟨t,y⟩ ⟨_,hy⟩
      simp only [tailJoin,twice,headJoin,e.left_inv hy]
      simp
    right_inv' := by
      rintro z ⟨ht,hx⟩
      apply Subtype.ext
      dsimp only
      rw [e.right_inv hx,projIcc_of_mem _ (reflects b (show tailVal z.val ∈ Icc 0 1 from ⟨z.property,ht.le⟩))]
      simp only [twice]
      exact Fin.snoc_init_self _
    open_source := (isOpen_lt ((refSmooth b).continuous.comp continuous_subtype_val)
      continuous_const).prod e.open_source
    open_target := (isOpen_lt ((tailSmooth _).continuous.comp continuous_subtype_val)
      continuous_const).inter (e.open_target.preimage ((headSmooth _).continuous.comp continuous_subtype_val))
    continuousOn_toFun := by
      apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
      exact (joinTime_smooth _).continuous.comp_continuousOn
        ((e.continuousOn.comp continuous_snd.continuousOn (fun _ h => h.2)).prodMk
          ((refSmooth b).continuous.comp (continuous_subtype_val.comp continuous_fst)).continuousOn)
    continuousOn_invFun := (continuous_projIcc.comp ((refSmooth b).continuous.comp
      ((tailSmooth _).continuous.comp continuous_subtype_val))).continuousOn.prodMk
        (e.continuousOn_symm.comp ((headSmooth _).continuous.comp continuous_subtype_val).continuousOn
          (fun _ h => h.2)) }

theorem patchVal (h : Closed M) (x : M) (b : Bool) (p : Time × M) :
    (patch h x b p).val = joinTime (fullChart h x p.2,reflect b p.1.val) := rfl

def patches (h : Closed M) := {e | ∃ x b, e = patch h x b}

theorem compatible (h : Closed M) : IsContDiffAtlas ⊤ (patches h) := by
  apply atlas_of_extends
  · intro p
    have ht : ∃ b, reflect b p.1.val < 1 := by
      by_cases hh : p.1.val < 1
      · exact ⟨false,hh⟩
      · exact ⟨true,by change 1 - p.1.val < 1; linarith⟩
    obtain ⟨b,hb⟩ := ht
    exact ⟨_,⟨p.2,b,rfl⟩,hb,mem_extChartAt_source _⟩
  rintro _ ⟨x,b,rfl⟩ _ ⟨y,c,rfl⟩ p hx hy
  let e := fullChart h x
  let f := fullChart h y
  have he : p.2 ∈ e.source := hx.2
  have hf : p.2 ∈ f.source := hy.2
  let U := headVec ⁻¹' (e.symm.trans f).source
  have hu : IsOpen U := (e.symm.trans f).open_source.preimage (headSmooth _).continuous
  refine ⟨U,hu,?_,fun z => joinTime (f (e.symm (headVec z)),reflect c (reflect b (tailVal z))),?_,?_⟩
  · change headVec (patch h x b p).val ∈ (e.symm.trans f).source
    rw [patchVal,headJoin]
    exact ⟨e.map_source he, by change e.symm (e p.2) ∈ f.source; rwa [e.left_inv he]⟩
  · exact (joinTime_smooth _).comp_contDiffOn
      (((full_change h x y).comp (headSmooth _).contDiffOn (mapsTo_preimage _ _)).prodMk
        ((refSmooth c).comp ((refSmooth b).comp (tailSmooth _))).contDiffOn)
  · filter_upwards [(e.open_source.preimage (continuous_snd (X := Time))).mem_nhds he] with w hw
    rw [patchVal,patchVal,headJoin,tailJoin,twice]
    rw [show e.symm (fullChart h x w.2) = w.2 from e.left_inv hw]

theorem regular {W : Manifold} (h : Closed M) (f : W → ℝ × M)
    (p : W) (x : M) (b : Bool) (hd : W.dim = M.dim+1)
    (hc : Continuous f)
    (hx : (f p).2 ∈ (fullChart h x).source)
    (L : Euclidean W.dim ≃L[ℝ] Euclidean (M.dim+1))
    (he : ∀ y, L (extChartAt W.model p y) =
      joinTime (fullChart h x (f y).2,reflect b (f y).1)) :
    ContMDiffAt W.model (𝓘(ℝ).prod M.model) ∞ f p ∧
    Function.Bijective (mfderiv W.model (𝓘(ℝ).prod M.model) f p) := by
  let e := fullChart h x
  have hs : ContMDiffAt W.model 𝓘(ℝ,Euclidean (M.dim+1)) ∞
      (fun y => L (extChartAt W.model p y)) p :=
    (L.contDiff.contMDiff _).comp p contMDiffAt_extChartAt
  have h1 : ContMDiffAt W.model 𝓘(ℝ) ∞ (fun y => (f y).1) p := by
    apply (((refSmooth b).comp (tailSmooth _)).contMDiff _ |>.comp p hs).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => by simp only [Function.comp_apply,he,tailJoin,twice]
  have h2 : ContMDiffAt W.model 𝓘(ℝ,Euclidean M.dim) ∞ (fun y => e (f y).2) p := by
    apply (((headSmooth _).contMDiff _).comp p hs).congr_of_eventuallyEq
    exact Eventually.of_forall fun y => by simp only [Function.comp_apply,he,headJoin]; rfl
  have hinv : ContMDiffAt 𝓘(ℝ,Euclidean M.dim) M.model ∞ e.symm (e (f p).2) :=
    (contMDiffOn_extChartAt_symm x).contMDiffAt (e.open_target.mem_nhds (e.map_source hx))
  have hf : ContMDiffAt W.model (𝓘(ℝ).prod M.model) ∞ f p := by
    apply h1.prodMk
    apply (hinv.comp p h2).congr_of_eventuallyEq
    -- local inversion requires source membership
    filter_upwards [(e.open_source.preimage hc.snd).mem_nhds hx] with y hy
    exact (e.left_inv hy).symm
  have hg : ContMDiffAt (𝓘(ℝ).prod M.model) 𝓘(ℝ,Euclidean (M.dim+1)) ∞
      (fun z => joinTime (e z.2,reflect b z.1)) (f p) := by
    have hc : ContMDiffAt M.model 𝓘(ℝ,Euclidean M.dim) ∞ e (f p).2 :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source M.model]; exact hx)
    exact ((joinTime_smooth _).contMDiff _).comp _ ((hc.comp _ contMDiffAt_snd).prodMk_space
      (((refSmooth b).contMDiff _).comp _ contMDiffAt_fst))
  have hi : Function.Injective (mfderiv W.model (𝓘(ℝ).prod M.model) f p) := by
    have hu := (regular_reparam (I := W.model) (x := p) (L.contDiff) (L.symm.contDiff)
      L.symm_apply_apply).2
    have eq : L ∘ extChartAt W.model p =
        (fun z : ℝ × M => joinTime (e z.2,reflect b z.1)) ∘ f := funext he
    rw [eq,mfderiv_comp p (hg.mdifferentiableAt (by simp)) (hf.mdifferentiableAt (by simp))] at hu
    intro u v huv
    apply hu
    simp only [ContinuousLinearMap.comp_apply,huv]
  refine ⟨hf,hi,?_⟩
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (mfderiv W.model (𝓘(ℝ).prod M.model) f p).toLinearMap) ?_).mp hi
  change Module.finrank ℝ (Euclidean W.dim) = Module.finrank ℝ (ℝ × Euclidean M.dim)
  simp [Module.finrank_prod,Euclidean,hd,add_comm]

theorem face (W : Manifold) (p : W) :
    p ∈ W.model.boundary W ↔ (chartAt (CSpace W) p p).val ∈
      SmoothManifolds.BoundaryData.modelFace W.dim W.kind := by
  have hr : range W.model = modelSet W.dim W.kind := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      rw [W.inclusion]
      exact x.property
    · exact fun hz => ⟨⟨z,hz⟩,W.inclusion _⟩
  change W.model.IsBoundaryPoint p ↔ _
  rw [SmoothManifolds.mem_modelFace_iff_not_mem_interior]
  apply not_iff_not.mp
  rw [← ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not]
  unfold ModelWithCorners.IsInteriorPoint
  rw [hr,ext_value]

theorem cylinder : DeformationTraceSpec.cylinder := by
  intro M h
  let : CompactSpace M := h.1
  let W := fromAtlas (lastModel M.dim) (lastModel_val _) (patches h) (compatible h)
  let e : W ≃ₜ Time × M := Homeomorph.refl _
  have chart (p : W) : ∃ x b, chartAt (CSpace W) p = patch h x b :=
    show chartAt (CSpace W) p ∈ patches h from chart_mem_atlas (CSpace W) p
  refine ⟨W,show CompactSpace (Time × M) from inferInstance,rfl,e,?_,?_⟩
  · intro p
    obtain ⟨x,b,hb⟩ := chart p
    have hp := mem_chart_source (CSpace W) p
    rw [face,hb] 
    rw [hb] at hp
    have ht : reflect b (e p).1.val < 1 := hp.1
    change tailVal (patch h x b (e p)).val = 0 ↔ _
    rw [patchVal,tailJoin]
    cases b <;> simp only [reflect, Bool.false_eq_true,ite_true,ite_false] at ht ⊢ <;> constructor <;> intro H <;> first | left; linarith | right; linarith | rcases H with H|H <;> linarith
  · let f := fun w : W => ((e w).1.val,(e w).2)
    have hr (p : W) : ContMDiffAt W.model (𝓘(ℝ).prod M.model) ∞ f p ∧
        Function.Bijective (mfderiv W.model (𝓘(ℝ).prod M.model) f p) := by
      obtain ⟨x,b,hb⟩ := chart p
      have hp := mem_chart_source (CSpace W) p
      rw [hb] at hp
      exact regular (W := W) h (fun w => ((e w).1.val,(e w).2)) p x b rfl
        ((continuous_subtype_val.comp e.continuous.fst).prodMk e.continuous.snd) hp.2
        (ContinuousLinearEquiv.refl ℝ _) (fun y => by rw [ext_value,hb]; rfl)
    exact ⟨fun p => (hr p).1,fun p => (hr p).2⟩

def speed (t : ℝ) := Real.smoothTransition (2*t-1/2)
theorem speedSmooth : ContDiff ℝ ∞ speed :=
  Real.smoothTransition.contDiff.comp (show ContDiff ℝ ∞ (fun t : ℝ => 2*t-1/2) by fun_prop)
def clock (t : Time) : Time :=
  ⟨speed t.val,Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
theorem clockContinuous : Continuous clock :=
  (speedSmooth.continuous.comp continuous_subtype_val).subtype_mk _
theorem clockMono : Monotone clock := by
  intro t s h
  exact Real.smoothTransition.monotone (show 2*t.val-1/2 ≤ 2*s.val-1/2 by
    linarith [show t.val ≤ s.val from h])
theorem early {t : ℝ} (h : t < 1/4) : speed t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)
theorem late {t : ℝ} (h : 3/4 < t) : speed t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

abbrev domain (M : Manifold) := 𝓘(ℝ).prod M.model
def velocity (M : Manifold) (f : ℝ × M → V d) (p : ℝ × M) : V d :=
  mfderiv (domain M) 𝓘(ℝ,V d) f p ((1:ℝ),(0 : Euclidean M.dim))

theorem velocityContinuous {f : ℝ × M → V d}
    (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f) : Continuous (velocity M f) := by
  have hr : Continuous (fun z : ℝ × M => (⟨z.1,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
      (continuous_fst.prodMk continuous_const)
  have hm : Continuous (fun z : ℝ × M => (⟨z.2,0⟩ : TangentBundle M.model M)) :=
    (Bundle.Trivialization.continuous_zeroSection ℝ (F := Euclidean M.dim) (E := (TangentSpace M.model : M → Type))).comp continuous_snd
  have ht := (contMDiff_equivTangentBundleProd_symm (n := ∞) (I := 𝓘(ℝ)) (M := ℝ)
    (I' := M.model) (M' := M)).continuous.comp (hr.prodMk hm)
  exact continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ,V d)).continuous.comp
    ((hf.continuous_tangentMap (by simp)).comp ht))

theorem velocityZero {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    (p : ℝ × M) (he : ∀ᶠ t in 𝓝 p.1, f (t,p.2) = f p) : velocity M f p = 0 := by
  have hh : (f ∘ fun t => (t,p.2)) =ᶠ[𝓝 p.1] fun _ => f p := he
  have eq := hh.mfderiv_eq (I := 𝓘(ℝ)) (I' := 𝓘(ℝ,V d))
  rw [mfderiv_comp (f := fun t : ℝ => (t,p.2)) p.1 (hf.mdifferentiable (by simp) _)
    (mdifferentiableAt_id.prodMk mdifferentiableAt_const),mfderiv_prod_left,mfderiv_const] at eq
  rw [ContinuousLinearMap.comp_zero] at eq
  exact DFunLike.congr_fun eq (1:ℝ)

def joinLinear (d : ℕ) : (V d × ℝ) →L[ℝ] V (d+1) :=
  LinearMap.toContinuousLinearMap {
    toFun := joinTime
    map_add' := by intros; ext i; cases i using Fin.lastCases <;> simp [joinTime]
    map_smul' := by intros; ext i; cases i using Fin.lastCases <;> simp [joinTime] }

def graph (M : Manifold) (f : ℝ × M → V d) (p : ℝ × M) : V (d+1) :=
  Fin.snoc (f p) p.1

theorem graphSmooth {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f) :
    ContMDiff (domain M) 𝓘(ℝ,V (d+1)) ∞ (graph M f) :=
  (joinLinear d).contMDiff.comp (hf.prodMk_space contMDiff_fst)


def sliceD (M : Manifold) (f : ℝ × M → V d) (p : ℝ × M) :
    Tangent M p.2 →L[ℝ] V d :=
  mfderiv M.model 𝓘(ℝ,V d) (fun y => f (p.1,y)) p.2

theorem differential {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    (p : ℝ × M) (a : ℝ) (u : Tangent M p.2) :
    (mfderiv (domain M) 𝓘(ℝ,V d) f p (a,u) : V d) =
      a • velocity M f p + sliceD M f p u := by
  let L : (ℝ × Euclidean M.dim) →L[ℝ] V d := mfderiv (domain M) 𝓘(ℝ,V d) f p
  have h : sliceD M f p u = L (0,u) := by
    change mfderiv M.model 𝓘(ℝ,V d) (f ∘ fun y => (p.1,y)) p.2 u = _
    rw [mfderiv_comp (f := fun y : M => (p.1,y)) p.2 (hf.mdifferentiable (by simp) _)
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id),mfderiv_prod_right]
    rfl
  change L (a,u) = a • L (1,0) + _
  rw [h,← map_smul,← map_add]
  congr 1; apply Prod.ext <;> simp
  exact (zero_add (u : Euclidean M.dim)).symm

theorem diffLinear {N : Type} [NormedAddCommGroup N] [NormedSpace ℝ N]
    {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    (p : ℝ × M) (a : ℝ) (u : Tangent M p.2) (L : V d →L[ℝ] N) :
    mfderiv (domain M) 𝓘(ℝ,N) (L ∘ f) p (a,u) =
      L (mfderiv (domain M) 𝓘(ℝ,V d) f p (a,u)) := by
  rw [mfderiv_comp _ (L.contMDiff.mdifferentiable (n := ∞) (by simp) _)
    (hf.mdifferentiable (by simp) _),mfderiv_eq_fderiv,L.hasFDerivAt.fderiv]
  rfl

theorem graphDerivative {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    (p : ℝ × M) (a : ℝ) (u : Tangent M p.2) :
    (mfderiv (domain M) 𝓘(ℝ,V (d+1)) (graph M f) p (a,u) : V (d+1)) =
      joinTime (a • velocity M f p + sliceD M f p u,a) := by
  funext i
  have he := diffLinear (graphSmooth hf) p a u (ContinuousLinearMap.proj i)
  cases i using Fin.lastCases with
  | last =>
    have eq : (ContinuousLinearMap.proj (Fin.last d) : V (d+1) →L[ℝ] ℝ) ∘ graph M f = Prod.fst := by
      ext; simp [graph]
    rw [eq,mfderiv_fst] at he
    simp only [joinTime,Fin.snoc_last]
    exact he.symm
  | cast i =>
    have eq : (ContinuousLinearMap.proj i.castSucc : V (d+1) →L[ℝ] ℝ) ∘ graph M f =
        (ContinuousLinearMap.proj i : V d →L[ℝ] ℝ) ∘ f := by ext; simp [graph]
    rw [eq,diffLinear hf] at he
    rw [show ∀ (v : V d), joinTime (v,a) i.castSucc = v i from fun v => congrFun (headJoin v a) i,← differential hf]
    exact he.symm

universe u
variable {g : StructureGroup} {r q n e s l : ℕ} {X : Type u} [TopologicalSpace X]

def normalSpace (P : Submodule ℝ (V d)) (v : V d) : Submodule ℝ (V (d+1)) where
  carrier := {w | headVec w ∈ P ∧ tailVal w = -(headVec w ⬝ᵥ v)}
  zero_mem' := by
    change (0 : V d) ∈ P ∧ (0:ℝ) = -((0 : V d) ⬝ᵥ v)
    simp
  add_mem' := by
    rintro x y ⟨hx,ex⟩ ⟨hy,ey⟩
    refine ⟨P.add_mem hx hy,?_⟩
    change tailVal x + tailVal y = -((headVec x + headVec y) ⬝ᵥ v)
    rw [ex,ey,add_dotProduct,neg_add]
  smul_mem' := by
    rintro a x ⟨hx,ex⟩
    refine ⟨P.smul_mem a hx,?_⟩
    change a • tailVal x = -((a • headVec x) ⬝ᵥ v)
    rw [ex,smul_dotProduct,smul_neg]

def liftNormal (P : Submodule ℝ (V d)) (v : V d) : P ≃ₗ[ℝ] normalSpace P v where
  toFun x := ⟨joinTime (x.val,-(x.val ⬝ᵥ v)),by
    constructor
    · rw [headJoin]; exact x.property
    · rw [tailJoin,headJoin]⟩
  invFun w := ⟨headVec w.val,w.property.1⟩
  left_inv x := Subtype.ext (headJoin _ _)
  right_inv w := by
    apply Subtype.ext
    change joinTime (headVec w.val,-(headVec w.val ⬝ᵥ v)) = w.val
    rw [← w.property.2]
    exact Fin.snoc_init_self _
  map_add' x y := by
    apply Subtype.ext
    funext i
    cases i using Fin.lastCases <;> simp [joinTime,add_dotProduct,add_comm]
  map_smul' a x := by
    apply Subtype.ext
    funext i
    cases i using Fin.lastCases <;> simp [joinTime,smul_dotProduct]

abbrev push (a : Datum g r d q) {P : Submodule ℝ (V e)}
    (L : a.normal ≃ₗ[ℝ] P) : Datum g r e q :=
  ⟨P, a.plane, L.symm.trans a.iso⟩

theorem push_iso (a : Datum g r d q) {P : Submodule ℝ (V e)}
    (L : a.normal ≃ₗ[ℝ] P) (v : a.normal) :
    (push a L).iso (L v) = a.iso v := by
  change a.iso (L.symm (L v)) = _
  rw [L.symm_apply_apply]

theorem push_orient (a : Datum g r d q) {P : Submodule ℝ (V e)}
    (L : a.normal ≃ₗ[ℝ] P) (b : Module.Basis (Fin r) ℝ a.normal) :
    orient (push a L) (b.map L) = orient a b := by
  apply congrArg a.plane.sign
  ext i
  simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

theorem push_family {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r d q}
    (hf : Family F) {P : Y → Submodule ℝ (V e)} (L : ∀ y, (F y).normal ≃ₗ[ℝ] P y)
    (hL : ∀ (U : Set Y) (v : ∀ y : U, (F y.val).normal),
      Continuous (fun y => (v y).val) → Continuous (fun y => (L y.val (v y)).val)) :
    Family (fun y => push (F y) (L y)) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := hf x
  refine ⟨U,ho,hx,fun y => (b y).map (L y.val), ?_, ?_, ?_⟩
  · intro i
    simp only [Module.Basis.map_apply]
    exact hL U (fun y => b y i) (hb i)
  · intro i
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
    exact hc i
  · intro y
    exact (push_orient _ _ _).trans ((hs y).trans (push_orient _ _ _).symm)

theorem push_carries {a : Datum g s l n} {b : Datum g r d q}
    {i : V l → V d} {j : V n → V q} (h : Carries a b i j)
    {P : Submodule ℝ (V e)} (L : b.normal ≃ₗ[ℝ] P)
    (k : V l → V e) (hk : ∀ v (w : b.normal), w.val = i v → (L w).val = k v) :
    Carries a (push b L) k j := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v
    obtain ⟨w,hw,he⟩ := h.2.1 v
    exact ⟨L w,hk _ w hw,by rw [push_iso]; exact he⟩
  · intro u
    obtain ⟨v,hv,hr,he⟩ := h.2.2 u
    exact ⟨v.map L, (push_orient _ _ _).trans hv, hr, fun a => by
      rw [Module.Basis.map_apply]; exact hk _ _ (he a)⟩

theorem family_comp {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {F : Y → Datum g r d q} (h : Family F) {f : Z → Y} (hf : Continuous f) :
    Family (F ∘ f) := by
  intro x
  obtain ⟨U,ho,hx,b,hb,hc,hs⟩ := h (f x)
  let j : (f ⁻¹' U) → U := fun z => ⟨f z.val,z.property⟩
  have hj : Continuous j := (hf.comp continuous_subtype_val).subtype_mk _
  exact ⟨_,ho.preimage hf,hx,fun z => b (j z),fun i => (hb i).comp hj,
    fun i => (hc i).comp hj,fun z => hs (j z)⟩

theorem carries_id (a : Datum g r d q) : Carries a a (resize rfl) (resize rfl) :=
  ⟨rfl, fun v => ⟨v,rfl,rfl⟩,fun b => ⟨b,rfl,rfl,fun _ => rfl⟩⟩

abbrev graphDatum (a : Datum g r d q) (v : V d) := push a (liftNormal a.normal v)

theorem projection (a : Datum g r d q) (v : V d) :
    Carries (graphDatum a v) a (fun w => resize rfl (Fin.init w)) (resize rfl) := by
  let L := liftNormal a.normal v
  refine ⟨rfl,fun w => ⟨L.symm w,rfl,rfl⟩,fun b => ⟨b.map L.symm,?_,rfl,?_⟩⟩
  · apply congrArg a.plane.sign
    ext i
    simp only [Module.Basis.map_apply, LinearEquiv.trans_apply]
    rfl
  · intro i
    rw [Module.Basis.map_apply]
    rfl

theorem graphFamily {Y : Type} [TopologicalSpace Y] {F : Y → Datum g r d q}
    (hf : Family F) {v : Y → V d} (hv : Continuous v) :
    Family (fun y => graphDatum (F y) (v y)) := by
  apply push_family hf
  intro U w hw
  apply (joinTime_smooth d).continuous.comp
  apply hw.prodMk
  change Continuous (fun y : U => -((w y).val ⬝ᵥ v y.val))
  unfold dotProduct
  apply Continuous.neg
  exact continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hw).mul ((continuous_apply i).comp (hv.comp continuous_subtype_val))

theorem reverseCarries {a : Datum g r d q} {b : Datum g s e l} {hd : d = e} {hq : q = l}
    (h : Carries a b (resize hd) (resize hq)) :
    Carries b a (resize hd.symm) (resize hq.symm) := by
  subst e l
  obtain ⟨hr,hv,hb⟩ := h
  subst s
  have sub : a.normal ≤ b.normal := by
    intro x hx
    obtain ⟨y,hy,_⟩ := hv ⟨x,hx⟩
    exact (show y.val = x from hy) ▸ y.property
  have he : a.normal = b.normal := Submodule.eq_of_le_of_finrank_eq sub
    (by rw [a.iso.finrank_eq,b.iso.finrank_eq,a.plane.rank,b.plane.rank])
  let L := LinearEquiv.ofEq _ _ he
  refine ⟨rfl,fun w => ⟨L.symm w,rfl,?_⟩,fun c => ⟨c.map L.symm,?_,rfl,?_⟩⟩
  · obtain ⟨z,hz,hiso⟩ := hv (L.symm w)
    have hw : z = w := Subtype.ext hz
    subst z
    exact hiso.symm
  · obtain ⟨u,hu,_,heq⟩ := hb (c.map L.symm)
    have eq : u = c := by
      ext i
      specialize heq i
      rw [Module.Basis.map_apply] at heq
      exact congrFun heq _
    rw [eq] at hu
    exact hu.symm
  · intro i
    rw [Module.Basis.map_apply]
    rfl

theorem collarLift {a : Datum g r d q} {b : Datum g s e l} {hd : d = e} {hq : q = l}
    (h : Carries a b (resize hd) (resize hq)) :
    Carries a (graphDatum b 0) (fun v => Fin.snoc (resize hd v) 0) (resize hq) := by
  apply push_carries h
  intro v w hw
  change joinTime (w.val,-(w.val ⬝ᵥ (0 : V e))) = _
  rw [dotProduct_zero,neg_zero,hw]
  rfl

theorem joinDot (z : V (d+1)) (y : V d) (a : ℝ) :
    z ⬝ᵥ joinTime (y,a) = headVec z ⬝ᵥ y + tailVal z * a := by
  rw [dotProduct,Fin.sum_univ_castSucc]
  simp only [joinTime,Fin.snoc_castSucc,Fin.snoc_last]
  rfl

theorem graphOrthogonal {f : ℝ × M → V d} (p : ℝ × M) (b : Datum g r d q)
    (hn : NormalAt M (fun y => f (p.1,y)) p.2 b) (z : V (d+1)) :
    z ∈ (graphDatum b (velocity M f p)).normal ↔
      ∀ (a : ℝ) (u : Tangent M p.2),
        z ⬝ᵥ joinTime (a • velocity M f p + sliceD M f p u,a) = 0 := by
  change (headVec z ∈ b.normal ∧ tailVal z = -(headVec z ⬝ᵥ velocity M f p)) ↔ _
  rw [hn]
  simp only [joinDot,dotProduct_add,dotProduct_smul,smul_eq_mul]
  constructor
  · rintro ⟨h,e⟩ a u
    have hz : headVec z ⬝ᵥ sliceD M f p u = 0 := h u
    rw [hz,e]
    ring
  · intro h
    constructor
    · intro u
      exact show headVec z ⬝ᵥ sliceD M f p u = 0 by simpa using h 0 u
    · have hh := h 1 0
      rw [map_zero,dotProduct_zero] at hh
      linarith

theorem joinInjective (d : ℕ) : Function.Injective (@joinTime d) :=
  (joinHomeo d).injective

theorem graphImmersion {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    (p : ℝ × M) (hs : Embedded M (fun x => f (p.1,x))) :
    Function.Injective (mfderiv (domain M) 𝓘(ℝ,V (d+1)) (graph M f) p) := by
  intro v w h
  let v' : ℝ × Tangent M p.2 := v
  let w' : ℝ × Tangent M p.2 := w
  have eq := (graphDerivative hf p v'.1 v'.2).symm.trans
    (h.trans (graphDerivative hf p w'.1 w'.2))
  have eq' := (joinInjective d) eq
  have he : v'.1 = w'.1 := congrArg Prod.snd eq'
  have hu := congrArg Prod.fst eq'
  dsimp only at hu
  rw [he] at hu
  exact show v' = w' from Prod.ext he (hs.2.2 p.2 (show sliceD M f p v'.2 = sliceD M f p w'.2 from add_left_cancel hu))

variable {W : Manifold}

theorem graphEmbedded [CompactSpace W] {f : ℝ × M → V d}
    (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f) {j : W → ℝ × M}
    (hj : ContMDiff W.model (domain M) ∞ j) (hi : Function.Injective j)
    (hd : ∀ w, Function.Bijective (mfderiv W.model (domain M) j w))
    (hs : ∀ w, Embedded M (fun x => f ((j w).1,x))) :
    Embedded W (graph M f ∘ j) := by
  have h := (graphSmooth hf).comp hj
  refine ⟨h,(h.continuous.isClosedEmbedding ?_).isEmbedding,?_⟩
  · intro v w he
    have eq : (f (j v),(j v).1) = (f (j w),(j w).1) := joinInjective d he
    apply hi
    have ht : (j v).1 = (j w).1 := congrArg Prod.snd eq
    refine Prod.ext ht ((hs w).2.1.injective ?_)
    rw [← ht]
    exact (congrArg Prod.fst eq).trans (by dsimp; rw [ht])
  · intro w
    rw [mfderiv_comp _ ((graphSmooth hf).mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)]
    exact (graphImmersion hf _ (hs w)).comp (hd w).1

theorem graphNormal {f : ℝ × M → V d} (hf : ContMDiff (domain M) 𝓘(ℝ,V d) ∞ f)
    {j : W → ℝ × M} (hj : ContMDiff W.model (domain M) ∞ j) (w : W)
    (hd : Function.Bijective (mfderiv W.model (domain M) j w))
    (b : Datum g r d q) (hn : NormalAt M (fun y => f ((j w).1,y)) (j w).2 b) :
    NormalAt W (graph M f ∘ j) w (graphDatum b (velocity M f (j w))) := by
  intro z
  rw [graphOrthogonal (f := f) (j w) b hn,
    mfderiv_comp _ ((graphSmooth hf).mdifferentiable (by simp) _) (hj.mdifferentiable (by simp) _)]
  let L := mfderiv W.model (domain M) j w
  let K := mfderiv (domain M) 𝓘(ℝ,V (d+1)) (graph M f) (j w)
  change _ ↔ ∀ u : Tangent W w, z ⬝ᵥ (K (L u) : V (d+1)) = 0
  constructor
  · intro h u
    let v : ℝ × Tangent M (j w).2 := L u
    exact (congrArg (fun y : V (d+1) => z ⬝ᵥ y) (graphDerivative hf (j w) v.1 v.2)).trans
      (h v.1 v.2)
  · intro h a u
    obtain ⟨y,hy⟩ := hd.2 (a,u)
    have hh := h y
    change L y = _ at hy
    rw [hy] at hh
    rw [← graphDerivative hf]
    exact hh

variable {A B : Cycle g n X}

def travel (D : Deformation A B) (p : ℝ × A.M) := D.path (speed p.1,p.2)
theorem travelSmooth (D : Deformation A B) :
    ContMDiff (domain A.M) 𝓘(ℝ,V A.d) ∞ (travel D) := by
  exact D.smooth.comp_contMDiff
    ((speedSmooth.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
    (fun _ => ⟨⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩,trivial⟩)

theorem earlyStop (D : Deformation A B) (t : Time) (x : A.M) (ht : t.val < 1/4) :
    clock t = 0 ∧ velocity A.M (travel D) (t.val,x) = 0 := by
  refine ⟨Subtype.ext (early ht),velocityZero (travelSmooth D) _ ?_⟩
  filter_upwards [gt_mem_nhds ht] with s hs
  simp only [travel,early hs,early ht]

theorem lateStop (D : Deformation A B) (t : Time) (x : A.M) (ht : 3/4 < t.val) :
    clock t = 1 ∧ velocity A.M (travel D) (t.val,x) = 0 := by
  refine ⟨Subtype.ext (late ht),velocityZero (travelSmooth D) _ ?_⟩
  filter_upwards [lt_mem_nhds ht] with s hs
  simp only [travel,late hs,late ht]

theorem unresize {v : V d} {w : V e} {h : d = e} (he : resize h v = w) :
    v = resize h.symm w := by
  subst e
  subst w
  rfl

set_option maxHeartbeats 1200000 in
theorem realize : DeformationTraceSpec.realize := by
  intro g n X _ A B D
  obtain ⟨W,hc,hw,e,hb,hj,hd⟩ := cylinder A.M A.closed
  let j : W → ℝ × A.M := fun w => ((e w).1.val,(e w).2)
  let k : W → Time × A.M := fun w => (clock (e w).1,(e w).2)
  let v := velocity A.M (travel D)
  have hi : Function.Injective j := by
    intro a b h
    exact e.injective (Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (@Prod.snd ℝ A.M) h))
  have hk : Continuous k :=
    (clockContinuous.comp e.continuous.fst).prodMk e.continuous.snd
  have hs := travelSmooth D
  let T : Trace g n X := {
    W := W
    dim := hw.trans (congrArg (· + 1) A.dim)
    compact := hc
    label := ⟨fun w => A.label (e w).2,A.label.continuous.comp e.continuous.snd⟩
    r := A.r
    d := A.d
    q := A.q
    size := A.size
    fits := A.fits
    unitaryStage := A.unitaryStage
    framedStage := A.framedStage
    space := fun w => D.path ((clock (e w).1).val,(e w).2)
    height := fun w => (e w).1.val
    interval := fun w => (e w).1.property
    boundary := hb
    embedded := graphEmbedded hs hj hi hd (fun w => D.slices (clock (e w).1))
    data := fun w => graphDatum (D.data (k w)) (v (j w))
    normal := fun w => graphNormal hs hj w (hd w) _ (D.normal (clock (e w).1) (e w).2)
    regular := graphFamily (family_comp D.regular hk) ((velocityContinuous hs).comp hj.continuous) }
  have hearly (t : Time) (ht : t.val < 1/4) : clock t = 0 := Subtype.ext (early ht)
  have hlate (t : Time) (ht : 3/4 < t.val) : clock t = 1 := Subtype.ext (late ht)
  refine ⟨T,?_,?_,rfl,rfl,clock,clockContinuous,clockMono,hearly 0 (by norm_num),
    hlate 1 (by norm_num),e.symm.toEquiv,?_⟩
  · refine ⟨1/4,by norm_num,by norm_num,rfl,rfl,rfl,?_⟩
    intro h hh ha
    have ht : h < 1/4 := by linarith [(abs_lt.mp ha).2]
    constructor
    · intro w hw'
      refine ⟨(e w).2,?_⟩
      change D.path ((clock (e w).1).val,(e w).2) = A.emb (e w).2
      rw [hearly _ (show (e w).1.val < 1/4 by rw [show (e w).1.val = h from hw']; exact ht)]
      exact (D.start _).1
    · intro x
      let t : Time := ⟨h,hh⟩
      refine ⟨e.symm (t,x),?_⟩
      obtain ⟨hz,hv⟩ := earlyStop D t x ht
      dsimp only [T,k,j,v,ContinuousMap.coe_mk]
      rw [e.apply_symm_apply]
      dsimp only
      rw [hz,hv]
      change h = h ∧ D.path (0,x) = A.emb x ∧ A.label x = A.label x ∧
        Carries (A.data x) (graphDatum (D.data (0,x)) 0) _ _
      rw [(D.start x).2]
      exact ⟨rfl,(D.start x).1,rfl,collarLift (carries_id _)⟩
  · refine ⟨1/4,by norm_num,by norm_num,D.hd.symm,D.hq.symm,D.hr.symm,?_⟩
    intro h hh ha
    have ht : 3/4 < h := by linarith [(abs_lt.mp ha).1]
    constructor
    · intro w hw'
      refine ⟨D.u (e w).2,?_⟩
      change D.path ((clock (e w).1).val,(e w).2) = resize D.hd.symm (B.emb (D.u (e w).2))
      rw [hlate _ (show 3/4 < (e w).1.val by rw [show (e w).1.val = h from hw']; exact ht)]
      exact unresize (D.finish _).1
    · intro y
      obtain ⟨x,rfl⟩ := D.u.surjective y
      let t : Time := ⟨h,hh⟩
      refine ⟨e.symm (t,x),?_⟩
      obtain ⟨hz,hv⟩ := lateStop D t x ht
      dsimp only [T,k,j,v,ContinuousMap.coe_mk]
      rw [e.apply_symm_apply]
      dsimp only
      rw [hz,hv]
      exact ⟨rfl,unresize (D.finish x).1,(D.param.2.2 x).symm,
        collarLift (reverseCarries (D.finish x).2)⟩
  · intro t x
    dsimp only [T,k,j,ContinuousMap.coe_mk]
    rw [show e (e.symm.toEquiv (t,x)) = (t,x) from e.apply_symm_apply _]
    exact ⟨rfl,rfl,rfl,projection _ _⟩

end IndexGeometry.TOP05.DeformationTrace
