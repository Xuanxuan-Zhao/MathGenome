import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Bundles.BSmoothClassify
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothGrass
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Bundles.BSmoothFrames
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Partition
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences

noncomputable section
namespace JointTopology.Bundles.SmoothClassify
open SmoothManifolds.ModelData SmoothManifolds.BundleData Frames Grass SmoothFrames SmoothGrass
open Specs.Geo0702.Core.Principal SmoothManifolds.FrameData Filter Topology
open private smooth_comp smooth_to_open smooth_of_restrictions openChart_mem from
  MathGenome.Internal.RiemannianGeometry02.Geo0702.Core.PrincipalGluing
set_option maxHeartbeats 800000

theorem strata : strataType := by
  classical
  intro X _ r hr C hc P h
  have cl (k : ℕ) : IsClopen (r ⁻¹' {k}) :=
    ⟨isClosed_singleton.preimage hr, (isOpen_discrete _).preimage hr⟩
  have fin := (hc.image hr).finite_of_discrete
  choose U hu sub N hn using fun k : r '' C => h k.val k.property
  let W := ⋃ k, Subtype.val '' U k
  have eq (k : r '' C) :
      (Subtype.val : (r ⁻¹' {k.val} : Set X) → X) ⁻¹' W = U k := by
    ext z
    constructor
    · intro hz
      obtain ⟨l,y,hy,he⟩ := Set.mem_iUnion.mp (show z.val ∈ W from hz)
      have e : l = k := Subtype.ext ((show r y.val = l.val from y.property).symm.trans
        ((congrArg r he).trans z.property))
      subst l
      exact (Subtype.ext he : y = z) ▸ hy
    · intro hz
      exact Set.mem_iUnion.mpr ⟨k,z,hz,rfl⟩
  have incl : C ⊆ W := by
    intro x hx
    let k : r '' C := ⟨r x,x,hx,rfl⟩
    exact Set.mem_iUnion.mpr ⟨k,⟨x,rfl⟩,sub k hx,rfl⟩
  let := fin.fintype
  refine ⟨cl,fin,W,Finset.univ.sup N,isOpen_iUnion fun k =>
    (cl k.val).2.isOpenMap_subtype_val _ (hu k),incl,?_,?_⟩
  · apply Set.Subset.antisymm _ (Set.image_mono incl)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨k,z,_,rfl⟩ := Set.mem_iUnion.mp hx
    exact (show r z.val = k.val from z.property).symm ▸ k.property
  · intro k hk M hM
    rw [eq ⟨k,hk⟩]
    exact hn ⟨k,hk⟩ M ((Finset.le_sup (f := N) (Finset.mem_univ _)).trans hM)

variable {n N d : ℕ} {X Y K : Type} [TopologicalSpace X] [TopologicalSpace Y] [RCLike K]
  {S : Manifold n .euclidean X} {V : VBundle K X} {A : Lift S V} {m : V.Metric}
  {U : Set X} {T : Manifold d .euclidean Y}

lemma hasFrame (hm : Regular A (some m)) (x : X) : ∃ c : LocalFrame A m, x ∈ c.U := by
  obtain ⟨W,ho,hx,a,ha,hs⟩ := localFrames A hm x
  exact ⟨⟨W,ho,a,ha,hs⟩,hx⟩

structure Bump (A : Lift S V) (m : V.Metric) extends LocalFrame A m where
  b : X → ℝ
  reg : VectorSmooth S.smoothStructure.val b
  supp : tsupport b ⊆ U

lemma bumps (hm : Regular A (some m)) (C : Set X) (hc : IsCompact C) :
    ∃ (I : Type) (_ : Fintype I) (c : I → Bump A m), ∀ x ∈ C, ∃ i, 0 < (c i).b x := by
  classical
  let := S.topologicalManifold.hausdorff
  have h (x : X) : ∃ c : Bump A m, 0 < c.b x := by
    obtain ⟨c,hx⟩ := hasFrame hm x
    obtain ⟨b,hb,_,⟨W,_,hw,he⟩,hs⟩ :=
      Partition.smoothCutoff S {x} c.U isClosed_singleton c.ho (Set.singleton_subset_iff.mpr hx)
    refine ⟨⟨c,b,(SmoothManifolds.OrientationResults.vectorSmooth_scalar_iff _ _).mpr hb,hs⟩,?_⟩
    change 0 < b x
    rw [he (hw (Set.mem_singleton x))]
    exact zero_lt_one
  choose c hpos using h
  obtain ⟨s,hs⟩ := hc.elim_finite_subcover (fun x => {y | 0 < (c x).b y})
    (fun x => isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
      fun y => ((c x).reg y).1)) (fun x _ => Set.mem_iUnion.mpr ⟨x,hpos x⟩)
  refine ⟨s,inferInstance,fun x => c x.val,fun x hx => ?_⟩
  obtain ⟨i,hi,hp⟩ := Set.mem_iUnion₂.mp (hs hx)
  exact ⟨⟨i,hi⟩,hp⟩

private lemma fromOpen {W : Set Y} (ho : IsOpen W) {y : Y} (hy : y ∈ W)
    {f : Y → K} (hf : VectorSmoothAt (openManifold T W ho).smoothStructure.val
      (fun z => f z.val) (⟨y,hy⟩ : W)) : VectorSmoothAt T.smoothStructure.val f y := by
  let z : W := ⟨y,hy⟩
  have ct : ContinuousAt (f ∘ (Subtype.val : W → Y)) z := hf.1
  refine ⟨ho.isOpenEmbedding_subtypeVal.continuousAt_iff.mp ct,?_⟩
  intro c hc hcy
  obtain ⟨D,hD,hw,F,hF,he⟩ := hf.2 _ (openChart_mem (S := T) ho z c hc)
    (by simpa only [OpenPartialHomeomorph.subtypeRestr_source,Set.mem_preimage] using hcy)
  refine ⟨D,hD,hw,F,hF,?_⟩
  change _ =ᶠ[𝓝 z.val] _
  rw [← ho.isOpenEmbedding_subtypeVal.map_nhds_eq z]
  exact he

open scoped Classical in
def Bump.coord (c : Bump A m) (x : X) : V.E x →ₗ[K] Std K V.rank :=
  if h : x ∈ c.U then (c.a ⟨x,h⟩).symm.toLinearMap else 0

lemma Bump.coord_pair (c : Bump A m) {x : X} (h : x ∈ c.U) (v w : V.E x) :
    pairing (c.coord x v) (c.coord x w) = m.inner x v w := by
  simp only [coord,dite_eq_left h,LinearEquiv.coe_coe]
  rw [← c.orth ⟨x,h⟩]
  simp

lemma Bump.coord_smooth (c : Bump A m) (hm : Regular A (some m))
    (p : Y → X) (v : ∀ y, V.E (p y)) (hv : Plot A T (fun y => ⟨p y,v y⟩))
    (j : Fin V.rank) (y : Y) (hy : p y ∈ c.U) :
    VectorSmoothAt T.smoothStructure.val (fun z => c.coord (p z) (v z) j) y := by
  have hp : IsSmooth T S p := plotBase A hv
  let W := p ⁻¹' c.U
  have ho : IsOpen W := c.ho.preimage (continuous_iff_continuousAt.mpr fun z => (hp z).1)
  have inc : IsSmooth (openManifold T W ho) T Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold T W ho).choose_spec.2.2
  have r := smooth_to_open c.ho _ (smooth_comp inc hp) (fun z => z.property)
  let u : Std K V.rank := Pi.single j 1
  have h := innerPlot A hm (fun z : W => p z.val)
    (fun z => c.a ⟨p z.val,z.property⟩ u) (fun z => v z.val)
    ((c.smooth u).comp r) (hv.comp inc)
  apply fromOpen (T := T) ho (show y ∈ W from hy)
  apply VectorSmoothAt.congr (h ⟨y,hy⟩ (Set.mem_univ _))
  filter_upwards with z
  have hz : p z.val ∈ c.U := z.property
  have e := c.orth ⟨p z.val,hz⟩ u ((c.a ⟨p z.val,hz⟩).symm (v z.val))
  rw [LinearEquiv.apply_symm_apply] at e
  simp [coord,hz,e,pairing,u,Pi.single_apply]

variable {I : Type} [Fintype I]

def energy (c : I → Bump A m) (x : X) : ℝ := ∑ i, (c i).b x * (c i).b x
def weight (c : I → Bump A m) (x : X) (i : I) : ℝ :=
  (c i).b x / Real.sqrt (energy c x)

lemma energy_smooth (c : I → Bump A m) : VectorSmooth S.smoothStructure.val (energy c) := by
  intro x
  apply VectorSmoothAt.sum
  intro i
  exact (((c i).reg x).prod ((c i).reg x)).postcomp contDiff_mul

lemma weights (c : I → Bump A m) (x : X) (hx : 0 < energy c x) :
    ∑ i, weight c x i * weight c x i = 1 := by
  unfold weight
  simp_rw [div_mul_div_comm]
  rw [← Finset.sum_div, Real.mul_self_sqrt hx.le]
  exact div_self hx.ne'

lemma weight_smooth (c : I → Bump A m) (i : I) (x : X) (hx : 0 < energy c x) :
    VectorSmoothAt S.smoothStructure.val (fun z => weight c z i) x := by
  have h := (energy_smooth c x).postcompOn (s := {t : ℝ | t ≠ 0}) (h := Real.sqrt)
    (isOpen_ne_fun continuous_id continuous_const) hx.ne' (contDiffOn_id.sqrt (fun _ ht => ht))
  have hi := h.postcompOn (s := {t : ℝ | t ≠ 0}) (h := fun t => t⁻¹)
    (isOpen_ne_fun continuous_id continuous_const) (Real.sqrt_pos.2 hx).ne'
    (contDiffOn_id.inv (fun _ ht => ht))
  simp only [weight,div_eq_mul_inv]
  exact (((c i).reg x).prod hi).postcomp contDiff_mul

lemma off (c : Bump A m) {x : X} (hx : x ∉ tsupport c.b) : c.b x = 0 :=
  by_contra fun h => hx (subset_closure (show x ∈ Function.support c.b from h))

def block (c : I → Bump A m) (x : X) (i : I) : V.E x →ₗ[K] Std K V.rank :=
  (weight c x i : K) • (c i).coord x

lemma block_smooth (c : I → Bump A m) (hm : Regular A (some m))
    (p : Y → X) (v : ∀ y, V.E (p y)) (hv : Plot A T (fun y => ⟨p y,v y⟩))
    (i : I) (j : Fin V.rank) (y : Y) (hy : 0 < energy c (p y)) :
    VectorSmoothAt T.smoothStructure.val (fun z => block c (p z) i (v z) j) y := by
  have hp : IsSmooth T S p := plotBase A hv
  by_cases h : p y ∈ (c i).U
  · have hw := VectorSmoothAt.comp (g := p) S.smoothStructure.property.1.1
      (weight_smooth c i _ hy) (hp y)
    exact (((hw.postcomp (RCLike.ofRealCLM (K := K)).contDiff).prod
      ((c i).coord_smooth hm p v hv j y h))).postcomp contDiff_mul
  apply (VectorSmoothAt.const _ (0 : K) y).congr
  have hn : p y ∈ (tsupport (c i).b)ᶜ := fun hz => h ((c i).supp hz)
  filter_upwards [(hp y).1.preimage_mem_nhds
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hn)] with z hz
  simp [block,weight,off (c i) (x := p z) hz]

lemma block_pair (c : I → Bump A m) (x : X) (i : I) (v w : V.E x) :
    pairing (block c x i v) (block c x i w) =
      ((weight c x i * weight c x i : ℝ) : K) * m.inner x v w := by
  by_cases h : x ∈ (c i).U
  · rw [← (c i).coord_pair h, RCLike.ofReal_mul]
    simp only [block,pairing,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,
      star_mul',RCLike.star_def,RCLike.conj_ofReal,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · have hz := off (c i) (x := x) (fun hx => h ((c i).supp hx))
    simp [block,weight,hz,pairing]

def stack (c : I → Bump A m) (e : Fin N ≃ I × Fin V.rank) (x : X) :
    V.E x →ₗ[K] (ℕ → K) where
  toFun v i := if h : i < N then
    block c x (e ⟨i,h⟩).1 v (e ⟨i,h⟩).2 else 0
  map_add' := by intro v w; ext i; by_cases h : i < N <;> simp [h]
  map_smul' := by intro k v; ext i; by_cases h : i < N <;> simp [h]

lemma stack_pair (c : I → Bump A m) (e : Fin N ≃ I × Fin V.rank)
    (x : X) (hx : 0 < energy c x) (v w : V.E x) :
    pairing (n := N) (fun i => stack c e x v i.val) (fun i => stack c e x w i.val) =
      m.inner x v w := by
  let f := fun t : I × Fin V.rank => star (block c x t.1 v t.2) * block c x t.1 w t.2
  calc
    _ = ∑ i, f (e i) := by simp [pairing,f,stack]
    _ = ∑ t, f t := Equiv.sum_comp e f
    _ = ∑ i, pairing (block c x i v) (block c x i w) := Fintype.sum_prod_type f
    _ = _ := by
      simp_rw [block_pair]
      rw [← Finset.sum_mul, ← RCLike.ofReal_sum, weights c x hx, RCLike.ofReal_one,one_mul]

lemma embed (hm : Regular A (some m)) (C : Set X) (hc : IsCompact C) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ ∃ N, Nonempty (Embedding A m U N) := by
  obtain ⟨I,fi,c,hc⟩ := bumps hm C hc
  let U := {x | 0 < energy c x}
  let N := Fintype.card (I × Fin V.rank)
  let e : Fin N ≃ I × Fin V.rank := (Fintype.equivFin _).symm
  refine ⟨U,isOpen_lt continuous_const (continuous_iff_continuousAt.mpr
    fun x => (energy_smooth c x).1),?_,N,⟨stack c e,?_,stack_pair c e,?_,?_⟩⟩
  · intro x hx
    obtain ⟨i,hi⟩ := hc x hx
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg ((c j).b x))
      ⟨i,Finset.mem_univ _,mul_pos hi hi⟩
  · intro x _ v i hi
    simp [stack,not_lt.mpr hi]
  · intro x hx
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    by_contra h
    have hp := m.pos x v h
    rw [← stack_pair c e x hx,hv] at hp
    simp [pairing] at hp
  · intro d Y _ T p v hp hv i y _
    by_cases hi : i < N
    · simp only [stack,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi]
      exact block_smooth c hm p v hv _ _ y (hp y)
    · simp only [stack,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hi]
      exact VectorSmoothAt.const _ _ _

def Embedding.enlarge (E : Embedding A m U N) {M : ℕ} (h : N ≤ M) : Embedding A m U M where
  L := E.L
  zero x hx v i hi := E.zero x hx v i (h.trans hi)
  inj := E.inj
  smooth := E.smooth
  iso := by
    intro x hx v w
    rw [← E.iso x hx v w]
    unfold pairing
    rw [← Finset.sum_range (fun i => star (E.L x v i) * E.L x w i),
      ← Finset.sum_range (fun i => star (E.L x v i) * E.L x w i)]
    symm
    apply Finset.sum_subset (Finset.range_mono h)
    intro i _ hi
    rw [E.zero x hx w i (le_of_not_gt (mt Finset.mem_range.mpr hi)),mul_zero]

namespace Embedding
variable (E : Embedding A m U N)

def push (c : LocalFrame A m) (x : X) (hx : x ∈ U) (hc : x ∈ c.U) :
    Stiefel K V.rank ↑N where
  eval := (E.L x).comp (c.a ⟨x,hc⟩).toLinearMap
  inj := (E.inj x hx).comp (c.a ⟨x,hc⟩).injective
  orth := ⟨N,le_rfl,fun v => E.zero x hx (c.a ⟨x,hc⟩ v),fun v w =>
    (E.iso x hx _ _).trans (c.orth ⟨x,hc⟩ v w)⟩

lemma push_range (c : LocalFrame A m) (x : X) (hx : x ∈ U) (hc : x ∈ c.U) :
    (spanMap (E.push c x hx hc)).space = LinearMap.range (E.L x) := by
  change LinearMap.range ((E.L x).comp (c.a ⟨x,hc⟩).toLinearMap) = _
  rw [LinearMap.range_comp,LinearEquiv.range,Submodule.map_top]

def plane (hm : Regular A (some m)) (x : U) : Plane K V.rank ↑N where
  space := LinearMap.range (E.L x.val)
  represented := by
    obtain ⟨c,hc⟩ := hasFrame hm x.val
    exact ⟨E.push c _ x.property hc,E.push_range c _ x.property hc⟩

lemma push_smooth (c : LocalFrame A m) (p : Y → X) (hp : IsSmooth T S p)
    (hu : ∀ y, p y ∈ U) (hc : ∀ y, p y ∈ c.U) :
    FrameSmooth T (fun y => E.push c (p y) (hu y) (hc y)) := by
  have r := smooth_to_open c.ho _ hp hc
  intro i j
  exact E.smooth T p (fun y => c.a ⟨p y,hc y⟩ (Pi.single j 1)) hu
    ((c.smooth _).comp r) i.val

lemma push_span (hm : Regular A (some m)) (c : LocalFrame A m) (x : X)
    (hx : x ∈ U) (hc : x ∈ c.U) :
    spanMap (E.push c x hx hc) = E.plane hm ⟨x,hx⟩ :=
  plane_ext (E.push_range c x hx hc)

private lemma smooth_local {Z : Type} [TopologicalSpace Z] {e : ℕ}
    {R : Manifold e .euclidean Z} (ho : IsOpen U) (f : U → Z)
    (c : U → LocalFrame A m) (cover : ∀ x, x.val ∈ (c x).U)
    (hf : ∀ (x : U) {d : ℕ} {Y : Type} [TopologicalSpace Y]
      (T : Manifold d .euclidean Y) (p : Y → X) (_ : IsSmooth T S p)
      (hu : ∀ y, p y ∈ U) (_ : ∀ y, p y ∈ (c x).U),
      IsSmooth T R (fun y => f ⟨p y,hu y⟩)) :
    IsSmooth (openManifold S U ho) R f := by
  let W := fun x : U => (Subtype.val : U → X) ⁻¹' (c x).U
  have hw (x) : IsOpen (W x) := (c x).ho.preimage continuous_subtype_val
  apply smooth_of_restrictions W hw (fun x => ⟨x,cover x⟩)
  intro x
  have inc : IsSmooth (openManifold S U ho) S Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold S U ho).choose_spec.2.2
  have inc' : IsSmooth (openManifold (openManifold S U ho) _ (hw x))
      (openManifold S U ho) Subtype.val :=
    (SmoothManifolds.exists_openSubset_smoothManifold _ _ (hw x)).choose_spec.2.2
  exact hf x _ (fun z : W x => z.val.val) (smooth_comp inc' inc)
    (fun z => z.val.property) (fun z => z.property)

theorem classified (hm : Regular A (some m)) (ho : IsOpen U) (D : Geometry K N V.rank) :
    Classified ho E D (E.plane hm) := by
  choose c hc using fun x : U => hasFrame hm x.val
  refine ⟨smooth_local ho _ c hc ?_,fun z => rfl,?_⟩
  · intro x d Y _ T p hp hu hw
    have hs := D.charts.bundle.smooth_proj
    rw [D.charts.projection] at hs
    have hb := (D.charts.test T _).mpr (E.push_smooth (c x) p hp hu hw)
    have eq : (fun y => E.plane hm ⟨p y,hu y⟩) =
        spanMap ∘ (fun y => E.push (c x) (p y) (hu y) (hw y)) :=
      funext fun y => (E.push_span hm _ _ _ _).symm
    rw [eq]
    exact smooth_comp (g := spanMap) (f := fun y => E.push (c x) (p y) (hu y) (hw y)) hb hs
  · intro x hx
    obtain ⟨a,ha⟩ := hasFrame hm x
    have inc : IsSmooth (openManifold S _ (ho.inter a.ho)) S Subtype.val :=
      (SmoothManifolds.exists_openSubset_smoothManifold S _ (ho.inter a.ho)).choose_spec.2.2
    exact ⟨a,ha,fun z => E.push a z.val z.property.1 z.property.2,
      (D.charts.test _ _).mpr (E.push_smooth a _ inc (fun z => z.property.1) (fun z => z.property.2)),
      fun z => ⟨E.push_span hm _ _ _ _,fun _ => rfl⟩⟩

section Real
variable {W : VBundle ℝ X} {B : Lift S W} {l : W.Metric} (F : Embedding B l U N)

theorem oriented (hm : Regular B (some l)) (ho : IsOpen U) (D : Geometry ℝ N W.rank)
    (R : OrientedGeometry D) (o : Orientation B l) :
    OrientedLift ho F D (F.plane hm) o := by
  choose c hc pos using fun x : U => o.cover x.val
  let b := fun x : U => F.push (c x) x.val x.property (hc x)
  let g := fun x : U => orientedSpan (b x)
  refine ⟨R,g,smooth_local ho g c hc ?_,fun z => F.push_span hm _ _ _ _,
    fun z => ⟨(c z).a ⟨z.val,hc z⟩,b z,pos z ⟨z.val,hc z⟩,rfl,fun _ => rfl⟩,
    fun h => ⟨_,(o.continuous h).comp continuous_subtype_val,fun _ => rfl⟩⟩
  intro x d Y _ T p hp hu hw
  have hs := R.charts.bundle.smooth_proj
  rw [R.charts.projection] at hs
  have hb := (R.charts.test T _).mpr (F.push_smooth (c x) p hp hu hw)
  have eq : (fun y => g ⟨p y,hu y⟩) =
      orientedSpan ∘ (fun y => F.push (c x) (p y) (hu y) (hw y)) := by
    funext y
    let z : U := ⟨p y,hu y⟩
    obtain ⟨a,ha⟩ := o.change (p y) _ _ (pos z ⟨p y,hc z⟩) (pos x ⟨p y,hw y⟩)
    apply Quotient.sound (s := rotationRel W.rank ↑N)
    refine ⟨a,frame_ext ?_⟩
    apply LinearMap.ext
    intro v
    exact congrArg (F.L (p y)) (ha v).symm
  rw [eq]
  exact smooth_comp (g := orientedSpan) (f := fun y => F.push (c x) (p y) (hu y) (hw y)) hb hs
end Real
end Embedding

theorem real : realType := by
  intro n X _ S V A m hm C hc
  obtain ⟨U,ho,hs,N,⟨E⟩⟩ := embed hm C hc
  refine ⟨U,ho,hs,N,E,fun M h => ?_⟩
  let F := E.enlarge h
  exact ⟨F,ordinaryGeometry ℝ M V.rank,F.plane hm,rfl,
    F.classified hm ho _,F.oriented hm ho _ (orientedGeometry M V.rank)⟩

theorem complex : complexType := by
  intro n X _ S V A m hm C hc
  obtain ⟨U,ho,hs,N,⟨E⟩⟩ := embed hm C hc
  refine ⟨U,ho,hs,N,E,fun M h => ?_⟩
  let F := E.enlarge h
  exact ⟨F,ordinaryGeometry ℂ M V.rank,F.plane hm,rfl,F.classified hm ho _,True.intro⟩

/-- Apply with real or complex classification, using the restrictions of
the bundle to its clopen rank strata. The conclusion also allows an arbitrary
clopen partition into constant-rank pieces. -/
theorem classifyStrata
    {extra : ∀ {n : ℕ} {X : Type} [TopologicalSpace X] {S : Manifold n .euclidean X}
      {V : VBundle K X} {A : Lift S V} {m : V.Metric} {U : Set X} {N : ℕ},
      IsOpen U → Embedding A m U N → Geometry K N V.rank → (U → Plane K V.rank ↑N) → Prop}
    (classify : classificationType K extra)
    (r : X → ℕ) (hr : Continuous r) (C : Set X) (hc : IsCompact C)
    {S : Manifold n .euclidean X}
    (V : ∀ k : ℕ, VBundle K (r ⁻¹' {k} : Set X))
    (A : ∀ k, Lift (openManifold S _ ((isOpen_discrete {k}).preimage hr)) (V k))
    (m : ∀ k, (V k).Metric) (hm : ∀ k, Regular (A k) (some (m k))) :
    (∀ k, IsClopen (r ⁻¹' {k})) ∧ (r '' C).Finite ∧
    ∃ (W : Set X) (N : ℕ), IsOpen W ∧ C ⊆ W ∧ r '' W = r '' C ∧
      ∀ k ∈ r '' C, ∀ M ≥ N,
        let U := (Subtype.val : (r ⁻¹' {k} : Set X) → X) ⁻¹' W
        ∃ (ho : IsOpen U) (F : Embedding (A k) (m k) U M)
          (D : Geometry K M (V k).rank) (f : U → Plane K (V k).rank ↑M),
          Classified ho F D f ∧ extra ho F D f := by
  apply strata r hr C hc (fun k U M =>
    ∃ (ho : IsOpen U) (F : Embedding (A k) (m k) U M)
      (D : Geometry K M (V k).rank) (f : U → Plane K (V k).rank ↑M),
      Classified ho F D f ∧ extra ho F D f)
  intro k _
  have hclosed : IsClosed (r ⁻¹' {k}) := isClosed_singleton.preimage hr
  obtain ⟨U,ho,hsub,N,E,h⟩ := classify (A k) (m k) (hm k) _
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
  refine ⟨U,ho,hsub,N,fun M hM => ?_⟩
  obtain ⟨F,D,f,_,hf,he⟩ := h M hM
  exact ⟨ho,F,D,f,hf,he⟩

end JointTopology.Bundles.SmoothClassify
