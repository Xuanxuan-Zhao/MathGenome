import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP08.Support.SurgeryTraceEmbedding
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.SurgeryTopCollar
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.AtlasComparison
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.TOP08.Support.NormalBundles
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
open scoped Manifold ContDiff Topology
open IndexGeometry.TOP05.BordismSpec Set Filter
namespace IndexGeometry.TOP08.SurgeryTraceEmbedding
open Surgery Surgery.Normal NormalSpec NormalMapSpec PDSpec

variable {X : TopCat.{0}} {n p r : ℕ} {Y : Set X} {z : H Y n}
  (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
abbrev Output.Data : DataType := @IndexGeometry.TOP08.SurgeryTraceEmbedding.Data
variable {M : GEO12.Manifold} {d j : ℕ}

private lemma rank_of_projection {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {f : M → H} (hf : ContMDiff M.model 𝓘(ℝ,H) ∞ f)
    (L : H →L[ℝ] Coord d) {x : M} {u : M → Coord d}
    (he : L ∘ f =ᶠ[𝓝 x] u) (hu : Function.Injective (derivative M u x)) :
    Function.Injective (mfderiv M.model 𝓘(ℝ,H) f x) := by
  have h := L.hasMFDerivAt.comp x (hf.mdifferentiable (by simp) x).hasMFDerivAt
  have eq := (h.congr_of_eventuallyEq he.symm).mfderiv
  intro a b hab
  apply hu
  change mfderiv M.model 𝓘(ℝ,Coord d) u x a = mfderiv M.model 𝓘(ℝ,Coord d) u x b
  rw [eq]
  exact congrArg L hab

/-- Extend a prescribed embedding germ over a compact manifold. Two
cutoffs leave one of the blocks unscaled locally at every point. -/
theorem relative_embedding (M : GEO12.Manifold) [CompactSpace M]
    {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (u : M → Coord d) (hu : ContMDiffOn M.model 𝓘(ℝ,Coord d) ∞ u U)
    (hi : InjOn u U) (hr : ∀ x ∈ U, Function.Injective (derivative M u x))
    (v : M → Coord j) (hv : Embedded M v) :
    ∃ f : M → Coord (d+(j+1)), Embedded M f ∧
      ∀ᶠ x in 𝓝ˢ K, f x = Fin.append (u x) (0 : Coord (j+1)) := by
  obtain ⟨a,ha0,ha1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    hU.isClosed_compl hK (disjoint_compl_left.mono_right hKU) (n := ⊤)
  obtain ⟨O,ho,hko,hao⟩ := mem_nhdsSet_iff_exists.mp ha1
  obtain ⟨b,hb0,hb1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    hK ho.isClosed_compl (disjoint_compl_right.mono_left hko) (n := ⊤)
  have hou : O ⊆ U := by
    intro x hx
    by_contra hn
    have he : a x = 1 := hao hx
    exact zero_ne_one ((ha0.self_of_nhdsSet x hn).symm.trans he)
  let H := Coord d × ℝ × Coord j
  let F : M → H := fun x => (a x • u x,b x,b x • v x)
  have ha : ContMDiff M.model 𝓘(ℝ,Coord d) ∞ (fun x => a x • u x) := by
    intro x
    by_cases hx : x ∈ U
    · exact (a.contMDiff x).smul (hu.contMDiffAt (hU.mem_nhds hx))
    · apply (contMDiffAt_const (c := (0 : Coord d))).congr_of_eventuallyEq
      filter_upwards [eventually_nhdsSet_iff_forall.mp ha0 x hx] with y hy
      simp [hy]
  have hf : ContMDiff M.model 𝓘(ℝ,H) ∞ F :=
    ha.prodMk_space (b.contMDiff.prodMk_space (b.contMDiff.smul hv.1))
  have hinj : Function.Injective F := by
    intro x y h
    have e : b x = b y := congrArg (fun t : H => t.2.1) h
    by_cases h1 : b x = 1
    · have h2 : b y = 1 := e.symm.trans h1
      have eq : b x • v x = b y • v y := congrArg (fun t : H => t.2.2) h
      exact hv.2.1.injective (by simpa only [h1,h2,one_smul] using eq)
    · have hx : x ∈ O := by
        by_contra hn
        exact h1 (hb1.self_of_nhdsSet x hn)
      have hy : y ∈ O := by
        by_contra hn
        exact h1 (e.trans (hb1.self_of_nhdsSet y hn))
      have eq : a x • u x = a y • u y := congrArg Prod.fst h
      have ax : a x = 1 := hao hx
      have ay : a y = 1 := hao hy
      exact hi (hou hx) (hou hy) (by simpa only [ax,ay,one_smul] using eq)
  have rank (x : M) : Function.Injective (mfderiv M.model 𝓘(ℝ,H) F x) := by
    by_cases hx : x ∈ O
    · refine rank_of_projection hf (ContinuousLinearMap.fst ℝ _ _) ?_ (hr x (hou hx))
      filter_upwards [ho.mem_nhds hx] with y hy
      have ay : a y = 1 := hao hy
      exact (congrArg (· • u y) ay).trans (one_smul ℝ _)
    · refine rank_of_projection hf ((ContinuousLinearMap.snd ℝ ℝ (Coord j)).comp
        (ContinuousLinearMap.snd ℝ (Coord d) _)) (u := v) ?_ (hv.2.2 x)
      filter_upwards [eventually_nhdsSet_iff_forall.mp hb1 x hx] with y hy
      exact (congrArg (· • v y) hy).trans (one_smul ℝ _)
  let C : (ℝ × Coord j) ≃ₗ[ℝ] Coord (j+1) := Fin.consLinearEquiv ℝ (fun _ => ℝ)
  let L : H →ₗ[ℝ] Coord (d+(j+1)) :=
    { toFun := fun t => Fin.append t.1 (C t.2)
      map_add' := by
        intro x y
        funext i
        cases i using Fin.addCases <;> simp [H]
      map_smul' := by
        intro c x
        change Fin.append (c • x.1) (C (c • x.2)) = c • Fin.append x.1 (C x.2)
        funext i
        cases i using Fin.addCases <;> simp }
  have li : Function.Injective L := by
    intro x y h
    change Fin.append x.1 (C x.2) = Fin.append y.1 (C y.2) at h
    exact Prod.ext (funext fun i => by simpa using congrFun h (Fin.castAdd (j+1) i))
      (C.injective (funext fun i => by simpa using congrFun h (Fin.natAdd d i)))
  let l := L.toContinuousLinearMap
  have hs := (l.contMDiff (n := ∞)).comp hf
  refine ⟨l ∘ F,⟨hs,(hs.continuous.isClosedEmbedding (li.comp hinj)).isEmbedding,?_⟩,?_⟩
  · intro x
    rw [(l.hasMFDerivAt.comp x (hf.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv]
    exact li.comp (rank x)
  · filter_upwards [ha1,hb0] with x ax bx
    change Fin.append (a x • u x) (C (b x,b x • v x)) = _
    rw [ax,bx,one_smul,zero_smul,show ((0:ℝ),(0:Coord j)) = 0 from rfl,map_zero]


section Collars
open Geometry
variable {B N : Space} {i : BoundaryMarking B M} {j' : BoundaryMarking B N}
  (c : CollarChart i) (b : CollarChart j')

def overlap : Set M := {x | ∃ h : x ∈ c.patch, (c.coord ⟨x,h⟩).2 < b.width}

theorem open_overlap : IsOpen (overlap c b) := by
  have eq : overlap c b = Subtype.val '' {x : c.patch | (c.coord x).2 < b.width} := by
    ext x
    constructor
    · rintro ⟨h,hx⟩
      exact ⟨⟨x,h⟩,hx,rfl⟩
    · rintro ⟨y,h,rfl⟩
      exact ⟨y.property,h⟩
  rw [eq]
  exact (c.patch.isOpen.isOpenMap_subtype_val) _ (isOpen_lt
    c.inverseSmooth.continuous.snd continuous_const)

theorem overlap_boundary : range i.incl ⊆ overlap c b := by
  rintro _ ⟨x,rfl⟩
  rw [← c.zero x]
  refine ⟨c.into _ ⟨le_rfl,c.positive⟩,?_⟩
  rw [c.left (x,0) ⟨le_rfl,c.positive⟩]
  exact b.positive

open scoped Classical in
def switch (y : N) (x : M) : N :=
  if h : x ∈ c.patch then b.enter (c.coord ⟨x,h⟩) else y

theorem switch_smooth (y : N) (x : M) (hx : x ∈ overlap c b) :
    ContMDiffAt M.model N.model ∞ (switch c b y) x := by
  obtain ⟨h,hx⟩ := hx
  let a : c.patch := ⟨x,h⟩
  let T : Set c.patch := {w | (c.coord w).2 < b.width}
  have ho : IsOpen T := isOpen_lt c.inverseSmooth.continuous.snd continuous_const
  have hs : ContMDiffOn M.model N.model ∞ (b.enter ∘ c.coord) T :=
    b.smooth.comp c.inverseSmooth.contMDiffOn (fun w hw => ⟨(c.bounds w).1,hw⟩)
  apply (contMDiffAt_subtype_iff (U := c.patch) (x := a)).mp
  apply (hs.contMDiffAt (ho.mem_nhds hx)).congr_of_eventuallyEq
  exact Eventually.of_forall fun w => dite_eq_left w.property

theorem switch_inverse (x₀ : M) (y₀ : N) (x : M) (hx : x ∈ overlap c b) :
    switch c b y₀ x ∈ overlap b c ∧ switch b c x₀ (switch c b y₀ x) = x := by
  obtain ⟨h,hx⟩ := hx
  let a : c.patch := ⟨x,h⟩
  have t : (c.coord a).2 ∈ Ico 0 b.width := ⟨(c.bounds a).1,hx⟩
  rw [switch,dite_eq_left h]
  constructor
  · refine ⟨b.into _ t,?_⟩
    rw [b.left _ t]
    exact (c.bounds a).2
  · rw [switch,dite_eq_left (b.into _ t),b.left _ t]
    exact c.right a

theorem switch_rank (y : N) (x : M) (hx : x ∈ overlap c b) :
    Function.Injective (mfderiv M.model N.model (switch c b y) x) := by
  have h := ((switch_smooth b c x _ (switch_inverse c b x y x hx).1).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp x
        ((switch_smooth c b y x hx).mdifferentiableAt (by simp)).hasMFDerivAt
  have he : id =ᶠ[𝓝 x] switch b c x ∘ switch c b y := by
    filter_upwards [(open_overlap c b).mem_nhds hx] with w hw
    exact (switch_inverse c b x y w hw).2.symm
  have eq := (h.congr_of_eventuallyEq he).mfderiv
  rw [mfderiv_id] at eq
  intro v w h
  have e := DFunLike.congr_fun eq v
  have f := DFunLike.congr_fun eq w
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] at e f
  exact e.trans ((congrArg _ h).trans f.symm)

set_option maxHeartbeats 900000 in
theorem extend_collar [CompactSpace M] (hc : range i.incl = M.model.boundary M)
    (u : N → Coord d) (hu : Embedded N u) (v : M → Coord j) (hv : Embedded M v) :
    ∃ f : M → Coord (d+(j+1)), Embedded M f ∧
      ∀ x : B, ∀ᶠ z in 𝓝[{p : B × ℝ | 0 ≤ p.2}] (x,0),
        f (c.enter z) = Fin.append (u (b.enter z)) (0 : Coord (j+1)) := by
  classical
  let g := fun x : M => if h : x ∈ c.patch then u (b.enter (c.coord ⟨x,h⟩)) else 0
  have eq (y : N) (x : M) (h : x ∈ c.patch) : g x = u (switch c b y x) := by
    simp only [g,switch,dite_eq_left h]
  have agree (y : N) (x : M) (h : x ∈ c.patch) : g =ᶠ[𝓝 x] u ∘ switch c b y := by
    filter_upwards [c.patch.isOpen.mem_nhds h] with w hw
    exact eq y w hw
  have hs : ContMDiffOn M.model 𝓘(ℝ,Coord d) ∞ g (overlap c b) := by
    intro x hx
    have h := hx.choose
    let y := b.enter (c.coord ⟨x,h⟩)
    exact (((hu.1 _).comp x (switch_smooth c b y x hx)).congr_of_eventuallyEq
      (agree y x h)).contMDiffWithinAt
  have hi : InjOn g (overlap c b) := by
    intro x hx w hw e
    have h := hx.choose
    have h' := hw.choose
    let y := b.enter (c.coord ⟨x,h⟩)
    rw [eq y x h,eq y w h'] at e
    exact (switch_inverse c b x y x hx).2.symm.trans
      ((congrArg (switch b c x) (hu.2.1.injective e)).trans (switch_inverse c b x y w hw).2)
  have hr (x : M) (hx : x ∈ overlap c b) : Function.Injective (derivative M g x) := by
    have h := hx.choose
    let y := b.enter (c.coord ⟨x,h⟩)
    have he := (hu.1.mdifferentiable (by simp) (switch c b y x)).hasMFDerivAt.comp x
      ((switch_smooth c b y x hx).mdifferentiableAt (by simp)).hasMFDerivAt
    change Function.Injective (mfderiv M.model 𝓘(ℝ,Coord d) g x)
    rw [(he.congr_of_eventuallyEq (agree y x h)).mfderiv]
    exact (hu.2.2 _).comp (switch_rank c b y x hx)
  have hk : IsClosed (range i.incl) := by
    rw [hc]
    exact M.model.isClosed_boundary (n := ∞) (by simp)
  obtain ⟨f,hf,h⟩ := relative_embedding M hk (open_overlap c b) (overlap_boundary c b)
    g hs hi hr v hv
  refine ⟨f,hf,fun x => ?_⟩
  have t : (x,(0:ℝ)).2 ∈ Ico 0 c.width := ⟨le_rfl,c.positive⟩
  have ev := eventually_nhdsSet_iff_forall.mp h (c.enter (x,0)) ⟨x,(c.zero x).symm⟩
  have ev' := (c.smooth.continuousOn _ t).eventually ev
  have hm : 𝓝[{p : B × ℝ | 0 ≤ p.2}] (x,0) ≤
      𝓝[{p : B × ℝ | p.2 ∈ Ico 0 c.width}] (x,0) := by
    apply nhdsWithin_le_iff.mpr
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_snd.continuousAt (gt_mem_nhds c.positive))] with w hw ht
    exact ⟨hw,ht⟩
  apply Eventually.filter_mono hm
  filter_upwards [ev',self_mem_nhdsWithin] with w he hw
  rw [he,eq (b.enter w) _ (c.into w hw),switch,dite_eq_left (c.into w hw),c.left w hw]

end Collars

/-- Every sufficiently large spatial stage works, so this construction
can be synchronized with the even stabilization of the handle frame. -/
theorem outgoing_embedding {G : Germs A} (P : Presentation A G) (H : Rounding.Ends G P) :
    ∃ m₀, ∀ m : ℕ, m₀ ≤ m →
      ∃ u : P.N → Coord (R.rep.b.ambient + m), Embedded P.N u ∧
        ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
          outgoingMap A (P.level.symm (H.product.enter z)) =
            cylinder A (G.product.enter z,1) ∧
          u (H.product.enter z) =
            Fin.append (R.rep.b.emb (G.product.enter z)) (0 : Coord m) := by
  have : CompactSpace P.N := (H.compact R.rep.compact).1
  obtain ⟨d,v,hv⟩ := (NormalBundles.ambient P.N).1
  refine ⟨d+1,fun m hm => ?_⟩
  obtain ⟨k,hk⟩ : ∃ k : ℕ, m = d+k+1 := ⟨m-(d+1),by omega⟩
  subst m
  obtain ⟨u,hu,he⟩ := extend_collar H.product G.product H.full R.rep.b.emb
    R.rep.b.regular _ ((NormalBundles.padding P.N d v hv k).1)
  refine ⟨u,hu,fun x => ?_⟩
  filter_upwards [he x,H.preserved x] with z hz hp
  exact ⟨P.body.injective hp,hz⟩
open scoped Classical
set_option maxHeartbeats 2000000

namespace PatchFrames
open Module
variable {m d : ℕ}

theorem inverse (g : Coord m → Ambient d) (hg : ContDiffAt ℝ ∞ g 0)
    (hi : Function.Injective (fderiv ℝ g 0)) :
    ∃ h : Ambient d → Coord m, ContDiffAt ℝ 1 h (g 0) ∧
      ∀ᶠ v in 𝓝 0, h (g v) = v := by
  obtain ⟨l,hl⟩ := (fderiv ℝ g 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let L := l.toContinuousLinearMap
  have hc : ContDiffAt ℝ 1 (L ∘ g) 0 :=
    L.contDiff.contDiffAt.comp _ (hg.of_le (by simp))
  have hd : HasFDerivAt (L ∘ g)
      ((ContinuousLinearEquiv.refl ℝ (Coord m)) : Coord m →L[ℝ] Coord m) 0 := by
    have eq : L.comp (fderiv ℝ g 0) = ContinuousLinearEquiv.refl ℝ (Coord m) :=
      ContinuousLinearMap.ext fun x => DFunLike.congr_fun hl x
    rw [← eq]
    exact L.hasFDerivAt.comp _ (hg.differentiableAt (by simp)).hasFDerivAt
  refine ⟨hc.localInverse hd one_ne_zero ∘ L,
    (hc.to_localInverse hd one_ne_zero).comp (g 0) (f := L) L.contDiff.contDiffAt,?_⟩
  exact (hc.hasStrictFDerivAt' hd one_ne_zero).eventually_left_inverse

end PatchFrames


namespace PatchFrames
variable {m d k : ℕ}

/-- Local fullness and an injective differential suffice for the exact embedded
orthant chart, with the tangent plane given by the differential. -/
theorem of_parametrization {S : Set (Ambient d)} (hk : k ≤ m)
    (g : Coord m → Ambient d) (hs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v)
    (hi : Function.Injective (fderiv ℝ g 0))
    (hm : ∀ᶠ v in 𝓝 0, (∀ i : Fin m, i.val < k → 0 ≤ v i) → g v ∈ S)
    (hf : ∀ B ∈ 𝓝 (0 : Coord m),
      g '' {v ∈ B | ∀ i : Fin m, i.val < k → 0 ≤ v i} ∈ 𝓝[S] (g 0)) :
    Patch S (g 0) m k (LinearMap.range (fderiv ℝ g 0).toLinearMap) := by
  obtain ⟨h,hc,he⟩ := inverse g hs.self_of_nhds hi
  obtain ⟨W,hw,hwo,hw0⟩ := mem_nhds_iff.mp (hc.eventually (by simp))
  have H : Continuous (W.domRestrict h) := by
    apply continuousOn_iff_continuous_domRestrict.mp
    intro x hx
    exact (show ContDiffAt ℝ 1 h x from hw hx).continuousAt.continuousWithinAt
  obtain ⟨B,hb,hbo,hb0⟩ := mem_nhds_iff.mp (((hs.and he).and hm).and
    (hs.self_of_nhds.continuousAt.preimage_mem_nhds (hwo.mem_nhds hw0)))
  obtain ⟨O,ho,ho'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hf B (hbo.mem_nhds hb0))
  obtain ⟨P,hp,hpo,hp0⟩ := mem_nhds_iff.mp ho
  let U := B ∩ g ⁻¹' P
  have hU : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro v hv
    have c : ContDiffAt ℝ ∞ g v := (hb hv.1).1.1.1
    exact inter_mem (hbo.mem_nhds hv.1)
      (c.continuousAt.preimage_mem_nhds (hpo.mem_nhds hv.2))
  have hg : ContDiffOn ℝ ∞ g U := fun v hv =>
    (show ContDiffAt ℝ ∞ g v from (hb hv.1).1.1.1).contDiffWithinAt
  refine ⟨hk,g,U,P,hU,⟨hb0,hp0⟩,hpo,hp0,rfl,hg,?_,hi,rfl,?_⟩
  · let j : U → W := fun v => ⟨g v.val,(hb v.property.1).2⟩
    have cj : Continuous j := (continuousOn_iff_continuous_domRestrict.mp
      hg.continuousOn).subtype_mk _
    have ej : Topology.IsEmbedding j := by
      apply Topology.IsEmbedding.of_comp cj H
      have eq : W.domRestrict h ∘ j = (Subtype.val : U → Coord m) :=
        funext fun v => (hb v.property.1).1.1.2
      rw [eq]
      exact .subtypeVal
    exact Topology.IsEmbedding.subtypeVal.comp ej
  · ext y
    constructor
    · intro hy
      obtain ⟨z,⟨hz,hkz⟩,rfl⟩ := ho' (show y ∈ O ∩ S from ⟨hp hy.2,hy.1⟩)
      exact ⟨z,⟨⟨hz,hy.2⟩,hkz⟩,rfl⟩
    · rintro ⟨z,⟨hz,hkz⟩,rfl⟩
      exact ⟨(hb hz.1).1.2 hkz,hz.2⟩

end PatchFrames

section Extension

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def RegularAt (M : GEO12.Manifold) (f : M → E) (x : M) : Prop :=
  ContMDiffAt M.model 𝓘(ℝ,E) ∞ f x ∧ Function.Injective (mfderiv M.model 𝓘(ℝ,E) f x)

lemma projection_rank {x : M} {f : M → E} {u : M → F}
    (hf : ContMDiffAt M.model 𝓘(ℝ,E) ∞ f x)
    (L : E →L[ℝ] F) (he : L ∘ f =ᶠ[𝓝 x] u)
    (hu : Function.Injective (mfderiv M.model 𝓘(ℝ,F) u x)) :
    Function.Injective (mfderiv M.model 𝓘(ℝ,E) f x) := by
  have h := L.hasMFDerivAt.comp x (hf.mdifferentiableAt (by simp)).hasMFDerivAt
  intro a b hab
  apply hu
  rw [(h.congr_of_eventuallyEq he.symm).mfderiv]
  exact congrArg L hab

lemma RegularAt.post {x : M} {f : M → E} (hf : RegularAt M f x)
    (L : E →L[ℝ] F) (hi : Function.Injective L) : RegularAt M (L ∘ f) x := by
  refine ⟨L.contMDiff.contMDiffAt.comp x hf.1,?_⟩
  rw [(L.hasMFDerivAt.comp x (hf.1.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv]
  exact hi.comp hf.2

/-- Cut off towards a fixed point, retaining a separating coordinate and
an auxiliary immersion. At exceptional corners only continuity is used. -/
theorem extend_relative (M : GEO12.Manifold) [CompactSpace M]
    {K U B : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (u : M → E) (hc : ContinuousOn u U) (hi : InjOn u U)
    (hr : ∀ x ∈ U, x ∉ B → RegularAt M u x)
    (v : M → Coord j) (hv : Embedded M v) (c : E) :
    ∃ f : M → E × ℝ × Coord j, Topology.IsEmbedding f ∧
      (∀ x ∉ B, RegularAt M f x) ∧
      (∀ᶠ x in 𝓝ˢ K, f x = (u x,0)) ∧
      ∀ x, (f x).1 = c ∨ x ∈ U ∧
        ∃ a ∈ Icc (0:ℝ) 1, (f x).1 = a • (u x - c) + c := by
  obtain ⟨a,ha0,ha1,ha⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    hU.isClosed_compl hK (disjoint_compl_left.mono_right hKU) (n := ⊤)
  obtain ⟨O,ho,hko,hao⟩ := mem_nhdsSet_iff_exists.mp ha1
  obtain ⟨b,hb0,hb1,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    hK ho.isClosed_compl (disjoint_compl_right.mono_left hko) (n := ⊤)
  have hou : O ⊆ U := by
    intro x hx
    by_contra hn
    exact zero_ne_one ((ha0.self_of_nhdsSet x hn).symm.trans (show a x = 1 from hao hx))
  let g := fun x => a x • (u x - c) + c
  have outside (x : M) (hx : x ∉ U) : g =ᶠ[𝓝 x] fun _ => c := by
    filter_upwards [eventually_nhdsSet_iff_forall.mp ha0 x hx] with y hy
    simp [g,hy]
  have inside (x : M) (hx : x ∈ O) : g x = u x := by
    simp [g,show a x = 1 from hao hx]
  have cg : Continuous g := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ U
    · exact ((a.contMDiff.continuous.continuousAt.smul
        ((hc.continuousAt (hU.mem_nhds hx)).sub continuousAt_const)).add continuousAt_const)
    · exact continuousAt_const.congr (outside x hx).symm
  let f : M → E × ℝ × Coord j := fun x => (g x,b x,b x • v x)
  have cf : Continuous f := cg.prodMk (b.contMDiff.continuous.prodMk (b.contMDiff.continuous.smul hv.1.continuous))
  have inj : Function.Injective f := by
    intro x y e
    have eq : b x = b y := congrArg (fun t : E × ℝ × Coord j => t.2.1) e
    by_cases h : b x = 1
    · have e' : b x • v x = b y • v y := congrArg (fun t : E × ℝ × Coord j => t.2.2) e
      exact hv.2.1.injective (by simpa only [← eq,h,one_smul] using e')
    · have hx : x ∈ O := by
        by_contra hn
        exact h (hb1.self_of_nhdsSet x hn)
      have hy : y ∈ O := by
        by_contra hn
        exact h (eq.trans (hb1.self_of_nhdsSet y hn))
      exact hi (hou hx) (hou hy) ((inside x hx).symm.trans
        ((congrArg Prod.fst e).trans (inside y hy)))
  refine ⟨f,(cf.isClosedEmbedding inj).isEmbedding,?_,?_,?_⟩
  · intro x hx
    have gs : ContMDiffAt M.model 𝓘(ℝ,E) ∞ g x := by
      by_cases h : x ∈ U
      · exact ((a.contMDiff x).smul ((hr x h hx).1.sub contMDiffAt_const)).add contMDiffAt_const
      · exact contMDiffAt_const.congr_of_eventuallyEq (outside x h)
    have fs : ContMDiffAt M.model 𝓘(ℝ,E × ℝ × Coord j) ∞ f x :=
      gs.prodMk_space ((b.contMDiff x).prodMk_space ((b.contMDiff x).smul (hv.1 x)))
    refine ⟨fs,?_⟩
    by_cases h : x ∈ O
    · apply projection_rank fs (ContinuousLinearMap.fst ℝ _ _) _ (hr x (hou h) hx).2
      filter_upwards [ho.mem_nhds h] with y hy
      exact inside y hy
    · refine projection_rank fs ((ContinuousLinearMap.snd ℝ ℝ (Coord j)).comp
        (ContinuousLinearMap.snd ℝ E _)) (u := v) ?_ (hv.2.2 x)
      filter_upwards [eventually_nhdsSet_iff_forall.mp hb1 x h] with y hy
      exact (congrArg (· • v y) hy).trans (one_smul ℝ _)
  · filter_upwards [ha1,hb0] with x ax bx
    simp [f,g,ax,bx]
  · intro x
    by_cases hx : x ∈ U
    · exact Or.inr ⟨hx,a x,ha x,rfl⟩
    · exact Or.inl (outside x hx).self_of_nhds

end Extension

section Slab
variable {a k : ℕ}

def castCoord {l h : ℕ} (e : l = h) : Coord l ≃ₗ[ℝ] Coord h :=
  LinearEquiv.funCongrLeft ℝ ℝ (finCongr e).symm

def padSpace (a k j : ℕ) : Coord (a+k) × Coord j →ₗ[ℝ] Coord (a+(k+j)) :=
  (castCoord (Nat.add_assoc a k j)).toLinearMap.comp NormalBundles.join

lemma padSpace_inj : Function.Injective (padSpace a k j) :=
  fun _ _ h => NormalBundles.join_inj ((castCoord (Nat.add_assoc a k j)).injective h)

lemma padSpace_zero (x : Coord a) :
    padSpace a k j (Fin.append x (0 : Coord k),0) = Fin.append x (0 : Coord (k+j)) := by
  change castCoord _ (Fin.append (Fin.append x (0 : Coord k)) (0 : Coord j)) = _
  rw [Fin.append_assoc]
  have hz : Fin.append (0 : Coord k) (0 : Coord j) = (0 : Coord (k+j)) :=
    map_zero (NormalBundles.join (d := k) (e := j))
  rw [hz]
  funext i
  exact congrArg (Fin.append x (0 : Coord (k+j))) (show Fin.cast (Nat.add_assoc a k j) (Fin.cast (Nat.add_assoc a k j).symm i) = i from Fin.ext rfl)

def padMap (a k j : ℕ) : Coord (a+k) →L[ℝ] Coord (a+(k+j)) :=
  ((padSpace a k j).comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap

lemma padMap_inj : Function.Injective (padMap a k j) := by
  intro x y h
  exact congrArg Prod.fst (show (x,(0 : Coord j)) = (y,0) from padSpace_inj h)

lemma pad_embedded [CompactSpace M] {f : M → Coord (a+k)} (hf : Embedded M f) :
    Embedded M (padMap a k j ∘ f) := by
  have hc := (padMap a k j).contMDiff (n := ∞) |>.comp hf.1
  refine ⟨hc,(hc.continuous.isClosedEmbedding (padMap_inj.comp hf.2.1.injective)).isEmbedding,?_⟩
  intro x
  exact (RegularAt.post (M := M) (f := f) (x := x) ⟨hf.1 x,hf.2.2 x⟩
    (padMap a k j) padMap_inj).2

def packSlab (a k j : ℕ) :
    (Ambient (a+k) × ℝ × Coord j) →L[ℝ] Ambient (a+(k+(j+1))) :=
  let C : (ℝ × Coord j) ≃ₗ[ℝ] Coord (j+1) := Fin.consLinearEquiv ℝ (fun _ => ℝ)
  LinearMap.toContinuousLinearMap
    { toFun := fun t => (t.1.1,padSpace a k (j+1) (t.1.2,C t.2))
      map_add' := by
        intro x y
        simp only [Prod.fst_add,Prod.snd_add,map_add]
        exact Prod.ext rfl (map_add (padSpace a k (j+1)) (x.1.2,C x.2) (y.1.2,C y.2))
      map_smul' := by
        intro c x
        simp only [Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply]
        exact Prod.ext rfl (map_smul (padSpace a k (j+1)) c (x.1.2,C x.2)) }

lemma packSlab_inj : Function.Injective (packSlab a k j) := by
  let C : (ℝ × Coord j) ≃ₗ[ℝ] Coord (j+1) := Fin.consLinearEquiv ℝ (fun _ => ℝ)
  intro x y e
  have h : (x.1.2,C x.2) = (y.1.2,C y.2) := padSpace_inj (a := a) (k := k)
    (congrArg Prod.snd e)
  exact Prod.ext (Prod.ext (show (packSlab a k j x).1 = (packSlab a k j y).1 from congrArg Prod.fst e) (congrArg Prod.fst h))
    (C.injective (congrArg Prod.snd h))

/-- The extra spatial dimensions can be chosen with any sufficiently
large total padding, including cofinally many even stages. -/
theorem slab_extension (M : GEO12.Manifold) [CompactSpace M]
    {K U B : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (u : M → Ambient (a+k)) (hc : ContinuousOn u U) (hi : InjOn u U)
    (hr : ∀ x ∈ U, x ∉ B → RegularAt M u x)
    (hs : ∀ x ∈ U, (u x).1 ∈ Icc (0:ℝ) 1)
    (he : ∀ x ∈ U, (u x).1 = 0 ∨ (u x).1 = 1 → x ∈ K)
    (b : ℕ) :
    ∃ l : ℕ, b ≤ k+l ∧ Even (k+l) ∧
      ∃ f : M → Ambient (a+(k+l)), Topology.IsEmbedding f ∧
      (∀ x ∉ B, RegularAt M f x) ∧
      (∀ᶠ x in 𝓝ˢ K, f x = ((u x).1,padMap a k l (u x).2)) ∧
      (∀ x, (f x).1 ∈ Icc (0:ℝ) 1) ∧
      ∀ x, (f x).1 = 0 ∨ (f x).1 = 1 → x ∈ K := by
  obtain ⟨d,v,hv⟩ := (NormalBundles.ambient M).1
  let t := k + d + b + 1
  let i := k + d + b + b + 1
  let j := d+i
  obtain ⟨g,hg,hg',eg,sg⟩ := extend_relative M hK hU hKU u hc hi hr _
    (NormalBundles.padding M d v hv i).1 ((1/2:ℝ),0)
  let L := packSlab a k j
  have h (x : M) : (g x).1.1 ∈ Ioo (0:ℝ) 1 ∨ (g x).1.1 ∈ Icc (0:ℝ) 1 ∧ x ∈ K := by
    rcases sg x with e | ⟨hx,r,⟨h0,h1⟩,e⟩
    · rw [e]; norm_num
    have ⟨h2,h3⟩ := hs x hx
    rw [e]
    change r * ((u x).1 - 1/2) + 1/2 ∈ Ioo (0:ℝ) 1 ∨
      r * ((u x).1 - 1/2) + 1/2 ∈ Icc (0:ℝ) 1 ∧ x ∈ K
    by_cases hy : (u x).1 = 0 ∨ (u x).1 = 1
    · exact Or.inr ⟨⟨by nlinarith,by nlinarith⟩,he x hx hy⟩
    push Not at hy
    have := lt_of_le_of_ne h2 (Ne.symm hy.1)
    have := lt_of_le_of_ne h3 hy.2
    exact Or.inl ⟨by nlinarith,by nlinarith⟩
  refine ⟨j+1,by unfold j i; omega,⟨t,by unfold j i t; omega⟩,L ∘ g,
    ((L.continuous.comp hg.continuous).isClosedEmbedding
      (packSlab_inj.comp hg.injective)).isEmbedding,
    fun x hx => (hg' x hx).post L packSlab_inj,?_,fun x => ?_,fun x hx => ?_⟩
  · filter_upwards [eg] with x ex
    rw [Function.comp_apply,ex]
    let C : (ℝ × Coord j) ≃ₗ[ℝ] Coord (j+1) := Fin.consLinearEquiv ℝ (fun _ => ℝ)
    change ((u x).1,padSpace a k (j+1) ((u x).2,C 0)) = _
    rw [map_zero]
    rfl
  · exact (h x).elim (fun H => ⟨H.1.le,H.2.le⟩) And.left
  · change (g x).1.1 = 0 ∨ (g x).1.1 = 1 at hx
    exact (h x).elim (fun H => (hx.elim (ne_of_gt H.1) (ne_of_lt H.2)).elim) And.right

end Slab

section Faces
open SurgeryTopCollar
variable {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  (C : SurgeryTopCollar.Collar G P H) {k : ℕ}

lemma zero_face (x : C.U) : face P (C.i x) = cylinder A (x.val,1) := by
  rw [face,← C.start,C.product]
  exact congrArg (fun t => cylinder A (x.val,t)) (Subtype.ext (sub_zero (1:ℝ)))

/-- The two collar choices need not have identical parameters on their
domains. Their zero-height inclusions agree by injectivity of the face. -/
lemma matching_side (u : P.N → Coord (R.rep.b.ambient+k))
    (hu : ∀ x : G.B, ∀ᶠ z in 𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0),
          outgoingMap A (P.level.symm (H.product.enter z)) =
            cylinder A (G.product.enter z,1) ∧
          u (H.product.enter z) =
            Fin.append (R.rep.b.emb (G.product.enter z)) (0 : Coord k)) :
    ∃ V : Set R.rep.M, IsOpen V ∧ bd R.rep.M ⊆ V ∧ V ⊆ C.U ∧
      ∀ x : C.U, x.val ∈ V → u (C.i x) = Fin.append (R.rep.b.emb x.val) (0 : Coord k) := by
  let S := {x : R.rep.M | ∃ h : x ∈ C.U,
    u (C.i ⟨x,h⟩) = Fin.append (R.rep.b.emb x) (0 : Coord k)}
  refine ⟨interior S,isOpen_interior,?_,fun _ h => (interior_subset h).choose,
    fun x hx => (interior_subset hx).choose_spec⟩
  intro m hm
  have hm' := C.contains hm
  obtain ⟨x,rfl⟩ := (show m ∈ range G.side.incl from G.full.symm ▸ hm)
  let c := G.product
  have h0 : ((x,(0:ℝ))).2 ∈ Ico 0 c.width := ⟨le_rfl,c.positive⟩
  let w : c.patch := ⟨G.side.incl x,c.zero x ▸ c.into (x,0) h0⟩
  have ew : c.coord w = (x,0) := by
    rw [show w = ⟨c.enter (x,0),c.into _ h0⟩ from Subtype.ext (c.zero x).symm]
    exact c.left _ h0
  have ht : Tendsto c.coord (𝓝 w) (𝓝[{p : G.B × ℝ | 0 ≤ p.2}] (x,0)) := by
    rw [← ew]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c.coord
      c.inverseSmooth.continuous.continuousAt (Eventually.of_forall fun y => (c.bounds y).1)
  apply mem_interior_iff_mem_nhds.mpr
  change S ∈ 𝓝 w.val
  rw [← c.patch.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq w]
  apply Filter.mem_map.mpr
  filter_upwards [ht.eventually (hu x),
    continuous_subtype_val.continuousAt.preimage_mem_nhds (C.isOpen.mem_nhds
      (show w.val ∈ C.U from hm'))] with y hy hy'
  have e : face P (H.product.enter (c.coord y)) = cylinder A (y.val,1) := by
    rw [show y.val = G.product.enter (c.coord y) from (c.right y).symm]
    exact hy.1
  refine ⟨hy',?_⟩
  rw [face_inj P ((zero_face R A C ⟨y.val,hy'⟩).trans e.symm),hy.2]
  exact congrArg (fun v => Fin.append (R.rep.b.emb v) (0 : Coord k)) (c.right y)

end Faces

section Thin
open SurgeryTopCollar Topology
variable {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  (C : SurgeryTopCollar.Collar G P H)

def shallow := {s : Ico (0:ℝ) C.a | s.val < C.a/2}

lemma compact_strip : IsCompact {s : Ico (0:ℝ) C.a | s.val ≤ C.a/2} := by
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  have e : (Subtype.val '' {s : Ico (0:ℝ) C.a | s.val ≤ C.a/2}) = Icc 0 (C.a/2) := by
    ext t
    constructor
    · rintro ⟨s,h,rfl⟩
      exact ⟨s.property.1,h⟩
    · intro ht
      exact ⟨⟨t,ht.1,ht.2.trans_lt (half_lt_self C.small.1)⟩,ht.2,rfl⟩
  rw [e]
  exact isCompact_Icc

/-- Exclude the closed part of the short outgoing collar where the two spatial
formulas need not agree. It misses both the incoming face and the old side. -/
def badTop (V : Set R.rep.M) :=
  C.c '' ((C.i '' {x : C.U | x.val ∈ V})ᶜ ×ˢ {s : Ico (0:ℝ) C.a | s.val ≤ C.a/2})

lemma bad_closed {V : Set R.rep.M} (ho : IsOpen V) : IsClosed (badTop R A C V) := by
  have : T2Space (Surgery.Trace A) := P.body.isEmbedding.t2Space
  have : CompactSpace P.N := (H.compact R.rep.compact).1
  have op : IsOpen (C.i '' {x : C.U | x.val ∈ V}) :=
    C.incl.isOpenMap _ (ho.preimage continuous_subtype_val)
  exact ((op.isClosed_compl.isCompact.prod (compact_strip R A C)).image
    C.embedding.continuous).isClosed

lemma side_good {V : Set R.rep.M} (hv : bd R.rep.M ⊆ V)
    (x : R.rep.M) (hx : x ∈ bd R.rep.M) (s : unitInterval) :
    cylinder A (x,s) ∉ badTop R A C V := by
  rintro ⟨⟨y,t⟩,⟨hy,_⟩,e⟩
  have hb : (y,t) ∈ C.c ⁻¹' (cylinder A '' {z | z.1 ∈ bd R.rep.M}) :=
    ⟨(x,s),hx,e.symm⟩
  rw [C.side] at hb
  obtain ⟨w,rfl⟩ := C.full (show y ∈ bd P.N from hb)
  exact hy ⟨w,hv ((C.boundary w).mp hb),rfl⟩

def rawDomain (V : Set R.rep.M) : Set (R.rep.M × unitInterval) :=
  {z | (z.1 ∈ V ∨ z.2.val < 1/2) ∧ cylinder A z ∉ badTop R A C V}

lemma raw_open {V : Set R.rep.M} (ho : IsOpen V) : IsOpen (rawDomain R A C V) :=
  ((ho.preimage continuous_fst).union
    (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)).inter
    ((bad_closed R A C ho).isOpen_compl.preimage (Rounding.trace_legs A).1.continuous)

lemma raw_chart {V : Set R.rep.M} (ho : IsOpen V) (hv : V ⊆ C.U) :
    IsOpenEmbedding (cylinder A ∘ (Subtype.val : rawDomain R A C V → _)) := by
  apply TraceCharts.leg_open (Rounding.trace_legs A).1.isEmbedding
    (Rounding.trace_legs A).2.isClosed_range (TraceCharts.legs A)
    (raw_open R A C ho).isOpenEmbedding_subtypeVal
  intro z
  apply (TraceCharts.safe_iff (Rounding.leg_intersection A) _).mp
  intro h
  rcases z.property.1 with hx|ht
  · exact disjoint_left.mp C.avoids (hv hx)
  · rw [h] at ht
    norm_num at ht

end Thin

section Glue
variable {Z Y₁ Y₂ V : Type} [TopologicalSpace Z] [TopologicalSpace Y₁]
  [TopologicalSpace Y₂] [TopologicalSpace V] [Zero V]

lemma glue_charts {i : Y₁ → Z} {j : Y₂ → Z}
    (hi : Topology.IsOpenEmbedding i) (hj : Topology.IsOpenEmbedding j)
    {f : Y₁ → V} {g : Y₂ → V} (cf : Continuous f) (cg : Continuous g)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (match' : ∀ x y, i x = j y ↔ f x = g y) :
    ∃ u : Z → V, ContinuousOn u (range i ∪ range j) ∧ InjOn u (range i ∪ range j) ∧
      (∀ x, u (i x) = f x) ∧ (∀ y, u (j y) = g y) := by
  classical
  let u := fun z => if h : z ∈ range i then f h.choose else
    if h : z ∈ range j then g h.choose else 0
  have l (x) : u (i x) = f x := by
    rw [show u (i x) = _ from dite_eq_left (mem_range_self (f := i) x)]
    exact congrArg f (hi.injective (mem_range_self (f := i) x).choose_spec)
  have r (y) : u (j y) = g y := by
    unfold u
    split
    · rename_i h
      exact (match' _ _).mp h.choose_spec
    · rw [dite_eq_left (mem_range_self (f := j) y)]
      exact congrArg g (hj.injective (mem_range_self (f := j) y).choose_spec)
  refine ⟨u,?_,?_,l,r⟩
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    unfold ContinuousAt
    rcases hz with ⟨x,rfl⟩|⟨y,rfl⟩
    · rw [← hi.map_nhds_eq,tendsto_map'_iff,show u ∘ i = f from funext l,l]
      exact cf.continuousAt
    · rw [← hj.map_nhds_eq,tendsto_map'_iff,show u ∘ j = g from funext r,r]
      exact cg.continuousAt
  · rintro _ (⟨x,rfl⟩|⟨y,rfl⟩) _ (⟨a,rfl⟩|⟨b,rfl⟩) e
    · rw [l,l] at e
      exact congrArg i (hf e)
    · rw [l,r] at e
      exact (match' _ _).mpr e
    · rw [r,l] at e
      exact ((match' _ _).mpr e.symm).symm
    · rw [r,r] at e
      exact congrArg j (hg e)

end Glue

section Assembly
open SurgeryTopCollar Topology
variable {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  (C : SurgeryTopCollar.Collar G P H) {k : ℕ}
  (V : Set R.rep.M) (u : P.N → Coord (R.rep.b.ambient+k))

abbrev Low := rawDomain R A C V
abbrev High := P.N × ↥(shallow R A C)

def lowMap (x : Low R A C V) := cylinder A x.val
def highMap (y : High R A C) := C.c (y.1,y.2.val)
def lowCoord (x : Low R A C V) : Ambient (R.rep.b.ambient+k) :=
  (x.val.2.val,Fin.append (R.rep.b.emb x.val.1) (0 : Coord k))
def highCoord (y : High R A C) : Ambient (R.rep.b.ambient+k) :=
  (1-y.2.val.val,u y.1)

def agreeOn : Prop := ∀ x : C.U, x.val ∈ V →
  u (C.i x) = Fin.append (R.rep.b.emb x.val) (0 : Coord k)

lemma high_chart : IsOpenEmbedding (highMap R A C) := by
  have ho : IsOpen (shallow R A C) := isOpen_lt continuous_subtype_val continuous_const
  exact C.embedding.comp (IsOpenEmbedding.id.prodMap ho.isOpenEmbedding_subtypeVal)

lemma overlap_iff (hv : V ⊆ C.U) (hu : Function.Injective u) (h : agreeOn R A C V u)
    (x : Low R A C V) (y : High R A C) :
    lowMap R A C V x = highMap R A C y ↔ lowCoord R A C (k := k) V x = highCoord R A C u y := by
  constructor
  · intro e
    have hy : y.1 ∈ C.i '' {w : C.U | w.val ∈ V} := by
      by_contra hn
      exact x.property.2 ⟨(y.1,y.2.val),⟨hn,(show y.2.val.val < C.a/2 from y.2.property).le⟩,e.symm⟩
    obtain ⟨w,hw,ew⟩ := hy
    unfold lowMap highMap at e
    rw [← ew,C.product] at e
    have ex := (Rounding.trace_legs A).1.injective e
    unfold lowCoord highCoord
    rw [← ew,h w hw,ex]
  · intro e
    have ht : x.val.2.val = 1-y.2.val.val := congrArg Prod.fst e
    have hx : x.val.1 ∈ V := by
      rcases x.property.1 with hx|hx
      · exact hx
      · linarith [C.small.2,y.2.val.property.2]
    let w : C.U := ⟨x.val.1,hv hx⟩
    have he : C.i w = y.1 := hu ((h w hx).trans (congrArg Prod.snd e))
    unfold highMap
    rw [← he,C.product]
    exact congrArg (fun t => cylinder A (x.val.1,t)) (Subtype.ext ht)

def neighborhood := range (lowMap R A C V) ∪ range (highMap R A C)

lemma coordinate_germ (ho : IsOpen V) (hv : V ⊆ C.U) (hu : Embedded P.N u)
    (h : agreeOn R A C V u) :
    IsOpen (neighborhood R A C V) ∧
    ∃ f : Surgery.Trace A → Ambient (R.rep.b.ambient+k),
      ContinuousOn f (neighborhood R A C V) ∧ InjOn f (neighborhood R A C V) ∧
      (∀ x, f (lowMap R A C V x) = lowCoord R A C V x) ∧
      (∀ y, f (highMap R A C y) = highCoord R A C u y) := by
  have hl := raw_chart R A C ho hv
  have hh := high_chart R A C
  refine ⟨hl.isOpen_range.union hh.isOpen_range,glue_charts
    (i := lowMap R A C V) hl hh ?_ ?_ ?_ ?_
    (overlap_iff R A C V u hv hu.2.1.injective h)⟩
  · let L : Coord R.rep.b.ambient × Coord k →L[ℝ] Coord (R.rep.b.ambient+k) :=
      NormalBundles.join.toContinuousLinearMap
    exact (continuous_subtype_val.comp continuous_subtype_val.snd).prodMk (L.continuous.comp
      ((R.rep.b.regular.1.continuous.comp continuous_subtype_val.fst).prodMk continuous_const))
  · exact (continuous_const.sub
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).prodMk
        (hu.1.continuous.comp continuous_fst)
  · intro x y e
    have eq : (R.rep.b.emb x.val.1,(0 : Coord k)) = (R.rep.b.emb y.val.1,0) :=
      NormalBundles.join_inj (congrArg Prod.snd e)
    exact Subtype.ext (Prod.ext (R.rep.b.regular.2.1.injective (congrArg Prod.fst eq))
      (Subtype.ext (congrArg Prod.fst e)))
  · intro x y e
    have eq : 1-x.2.val.val = 1-y.2.val.val := congrArg Prod.fst e
    exact Prod.ext (hu.2.1.injective (congrArg Prod.snd e))
      (Subtype.ext (Subtype.ext (by linarith)))

def faces := range (incoming A) ∪ range (outgoingMap A) ∪ oldSide A

def tick : ↥(shallow R A C) :=
  ⟨⟨0,le_rfl,C.small.1⟩,half_pos C.small.1⟩

lemma top_tick (y : P.N) : highMap R A C (y,tick R A C) = face P y := C.start y

lemma face_subset (hv : bd R.rep.M ⊆ V) :
    faces R A ⊆ neighborhood R A C V := by
  rintro _ ((⟨x,rfl⟩|⟨x,rfl⟩)|⟨⟨x,t⟩,hx,rfl⟩)
  · left
    have hn : incoming A x ∉ badTop R A C V := by
      rintro ⟨y,_,e⟩
      exact disjoint_left.mp C.separate ⟨y,e⟩ (mem_range_self x)
    exact ⟨⟨(x,0),Or.inr (by norm_num),hn⟩,rfl⟩
  · right
    refine ⟨(P.level x,tick R A C),?_⟩
    rw [top_tick,face,Homeomorph.symm_apply_apply]
  · exact Or.inl ⟨⟨(x,t),Or.inl (hv hx),side_good R A C hv x hx t⟩,rfl⟩

lemma face_slab (hv : V ⊆ C.U) (f : Surgery.Trace A → Ambient (R.rep.b.ambient+k))
    (l : ∀ x, f (lowMap R A C V x) = lowCoord R A C V x)
    (r : ∀ y, f (highMap R A C y) = highCoord R A C u y)
    (x : Surgery.Trace A) (hx : x ∈ neighborhood R A C V) :
    (f x).1 ∈ Icc (0:ℝ) 1 ∧
    ((f x).1 = 0 → x ∈ range (incoming A)) ∧ ((f x).1 = 1 → x ∈ range (outgoingMap A)) := by
  rcases hx with ⟨z,rfl⟩|⟨z,rfl⟩
  · rw [l]
    refine ⟨z.val.2.property,fun h => ⟨z.val.1,?_⟩,fun h => ?_⟩
    · exact congrArg (fun t => cylinder A (z.val.1,t)) (Subtype.ext h.symm)
    · have ht : z.val.2 = 1 := Subtype.ext h
      have hz : z.val.1 ∈ V := z.property.1.resolve_right (by rw [ht]; norm_num)
      -- This case will use the old inclusion in the top chart.
      have hsafe : z.val.1 ∉ range A.a := by
        exact disjoint_left.mp C.avoids (hv hz)
      exact ⟨LevelCharts.old A ⟨z.val.1,hsafe⟩,
        congrArg (fun t => cylinder A (z.val.1,t)) ht.symm⟩
  · rw [r]
    have h₁ := z.2.val.property.1
    have h₂ := z.2.val.property.2.trans C.small.2
    change 1-z.2.val.val ∈ Icc (0:ℝ) 1 ∧ (1-z.2.val.val = 0 → _) ∧ (1-z.2.val.val = 1 → _)
    refine ⟨⟨by linarith,by linarith⟩,fun h => by linarith,fun h => ?_⟩
    have ht : z.2 = tick R A C := Subtype.ext (Subtype.ext (show z.2.val.val = 0 by linarith))
    refine ⟨P.level.symm z.1,?_⟩
    exact (top_tick R A C z.1).symm.trans (congrArg (fun t => highMap R A C (z.1,t)) ht.symm)

end Assembly

section Coordinates
open JointTopology.HandleData
open IndexGeometry.GEO12.Support.AtlasComparison
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma chart_extension {f : M → E} {x : M}
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,E) ∞ f y) :
    ∃ F : Coord M.dim → E, (∀ᶠ y in 𝓝 (extChartAt M.model x x), ContDiffAt ℝ ∞ F y) ∧
      F ∘ extChartAt M.model x =ᶠ[𝓝 x] f ∧
      ∀ v : GEO12.Tangent M x, fderiv ℝ F (extChartAt M.model x x) v =
        mfderiv M.model 𝓘(ℝ,E) f x v := by
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp hs
  have hc : ContMDiffOn M.model 𝓘(ℝ,E) ∞ f U :=
    fun _ h => (show ContMDiffAt M.model 𝓘(ℝ,E) ∞ f _ from hU h).contMDiffWithinAt
  let e := extChartAt M.model x
  have hn : e.symm ⁻¹' U ∈ 𝓝[range M.model] (e x) := by
    have hh := ho.mem_nhds hx
    rw [← map_extChartAt_symm_nhdsWithin_range (I := M.model) x] at hh
    exact hh
  have hd : ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' U) := by
    have hh := (contMDiffOn_iff.mp hc).2 x (f x)
    rw [extChartAt_model_space_eq_id] at hh
    change ContDiffOn ℝ ∞ (f ∘ e.symm) (e.target ∩ e.symm ⁻¹' (U ∩ f ⁻¹' univ)) at hh
    simpa only [preimage_univ, inter_univ] using hh
  obtain ⟨V,hv,hx',F,hF,hg⟩ := allCharts Seeley.halfSpaceExtension M x E _ _
    (inter_mem (extChartAt_target_mem_nhdsWithin x) hn) hd
  refine ⟨F,?_,?_,?_⟩
  · filter_upwards [hv.mem_nhds hx'] with y hy using hF.contDiffAt (hv.mem_nhds hy)
  · rw [← map_extChartAt_nhds] at hg
    filter_upwards [eventually_map.mp hg,extChartAt_source_mem_nhds (I := M.model) x] with y hy ht
    exact hy.trans (congrArg f (e.left_inv ht))
  · have der := ((hF.contDiffAt (hv.mem_nhds hx')).differentiableAt (by simp)).hasFDerivAt
    have eq := (der.hasFDerivWithinAt.congr_of_eventuallyEq hg.symm
      (hg.symm.self_of_nhdsWithin (mem_range_self _))).fderivWithin
      M.model.uniqueDiffWithinAt_image
    intro v
    rw [mfderiv,ite_eq_left (hs.self_of_nhds.mdifferentiableAt (by simp))]
    exact (DFunLike.congr_fun eq v).symm

omit [FiniteDimensional ℝ E] in
lemma test_smooth {f : M → E} {x : M}
    (h : ∀ (d : ℕ) (s : Set (Coord d)) (g : s → M) (z : s), g z = x →
      charts M.presentation s g z → Atlas.Plot (f ∘ g) z) :
    ContMDiffAt M.model 𝓘(ℝ,E) ∞ f x := by
  let e := extChartAt M.model x
  let s := range M.model
  let z : s := ⟨e x,mem_range_self _⟩
  let g : s → M := e.symm ∘ Subtype.val
  have hx : g z = x := e.left_inv (mem_extChartAt_source _)
  have hc : ContinuousAt g z :=
    (continuousAt_extChartAt_symm (I := M.model) x).comp (x := z) continuous_subtype_val.continuousAt
  have hg : charts M.presentation s g z := by
    apply Atlas.chartPlot hc
    rw [hx]
    refine ⟨univ,isOpen_univ,trivial,id,contDiff_id.contDiffOn,?_⟩
    have ht : ∀ᶠ y in 𝓝 z, y.val ∈ e.target :=
      (tendsto_nhdsWithin_iff.mpr ⟨continuous_subtype_val.continuousAt,
        Eventually.of_forall fun y : s => y.property⟩ : Tendsto Subtype.val (𝓝 z) (𝓝[s] z.val))
        (extChartAt_target_mem_nhdsWithin x)
    filter_upwards [ht] with y hy using (e.right_inv hy).symm
  have hf := h _ s g z hx hg
  rw [contMDiffAt_iff]
  constructor
  · have hh : ContinuousAt (fun y => (⟨e y,mem_range_self _⟩ : s)) x :=
      Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (continuousAt_extChartAt x)
    apply (hf.cont.comp hh).congr
    filter_upwards [extChartAt_source_mem_nhds (I := M.model) x] with y hy using
      congrArg f (e.left_inv hy)
  · obtain ⟨U,ho,hu,F,hF,eq⟩ := hf
    apply (hF.contDiffAt (ho.mem_nhds hu)).contDiffWithinAt.congr_of_eventuallyEq
    · rw [nhds_subtype] at eq
      obtain ⟨V,hV,hsub⟩ := eq
      filter_upwards [mem_nhdsWithin_of_mem_nhds hV,self_mem_nhdsWithin] with y hy hys
      exact (hsub (a := (⟨y,hys⟩ : s)) hy).symm
    · exact eq.eq_of_nhds.symm

end Coordinates

section Products
open JointTopology.HandleData Topology
variable {B : Type} [TopologicalSpace B] {N : GEO12.Manifold}
  {i : B → N} {l : B → M} {t : B → ℝ} {z : B}

def ProductTest (M N : GEO12.Manifold) (i : B → N) (l : B → M) (t : B → ℝ) (z : B) : Prop :=
  ∀ (d : ℕ) (s : Set (Coord d)) (g : s → B) (x : s), g x = z → ContinuousAt g x →
    (charts N.presentation s (i ∘ g) x ↔
      charts M.presentation s (l ∘ g) x ∧ Atlas.Plot (t ∘ g) x)

/-- Test both directions on Euclidean subsets. The inverse plot on the image
provides a left inverse for the differential in the preferred chart. -/
lemma coordinate_rank (hi : IsOpenEmbedding i)
    (hl : IsEmbedding (fun b => (l b,t b))) (h : ProductTest M N i l t z)
    (a : N → Coord M.dim × ℝ)
    (ha : ∀ b, a (i b) = (extChartAt M.model (l z) (l b),t b)) :
    RegularAt N a (i z) := by
  have : Nonempty B := ⟨z⟩
  let j := hi.toOpenPartialHomeomorph i
  have hs : ContMDiffAt N.model 𝓘(ℝ,Coord M.dim × ℝ) ∞ a (i z) := by
    apply test_smooth
    intro d s g x ex hg
    have hx : g x ∈ j.target := ex.symm ▸ j.map_source (x := z) trivial
    have cg := (j.continuousAt_symm hx).comp hg.1
    have e : (j.symm ∘ g) x = z := by rw [Function.comp_apply,ex]; exact j.left_inv trivial
    have ee : i ∘ j.symm ∘ g =ᶠ[𝓝 x] g := by
      filter_upwards [hg.1.eventually (j.open_target.eventually_mem hx)] with y hy
      exact j.right_inv hy
    obtain ⟨h₁,h₂⟩ := (h d s _ x e cg).mp (CollarTransfer.chart_congr hg ee.symm)
    have hp := Atlas.plotChart (M := M) h₁
    rw [show (l ∘ j.symm ∘ g) x = l z from congrArg l e] at hp
    apply TraceCharts.plot_congr (hp.pair h₂)
    filter_upwards [ee] with y hy
    exact (ha ((j.symm ∘ g) y)).symm.trans (congrArg a hy)
  let e := extChartAt M.model (l z)
  let c := Atlas.splitLast M.dim
  let J := fun b => c.symm (a (i b))
  let S := l ⁻¹' e.source
  have hz : z ∈ S := mem_extChartAt_source _
  let s := J '' S
  let x : s := ⟨J z,z,hz,rfl⟩
  have ex : ∀ y : s, ∃ b ∈ S, J b = y.val := fun y => y.property
  choose g hS eg using ex
  have ev (y : s) : (e.symm (c y.val).1,(c y.val).2) = (l (g y),t (g y)) := by
    rw [← eg y,show c (J (g y)) = a (i (g y)) from c.apply_symm_apply _,ha]
    exact Prod.ext (e.left_inv (hS y)) rfl
  have hx : g x = z := by
    apply hl.injective
    refine (ev x).symm.trans ?_
    rw [show c x.val = a (i z) from c.apply_symm_apply _,ha]
    exact Prod.ext (e.left_inv hz) rfl
  have cg : ContinuousAt g x := by
    apply hl.isInducing.continuousAt_iff.mpr
    have cc : ContinuousAt (fun y : s => c y.val) x :=
      c.continuous.continuousAt.comp continuous_subtype_val.continuousAt
    have ct : ContinuousAt e.symm (c x.val).1 := by
      rw [show c x.val = a (i z) from c.apply_symm_apply _,ha]
      exact continuousAt_extChartAt_symm (I := M.model) (l z)
    exact ((ct.comp (x := x) (f := fun y : s => (c y.val).1) cc.fst).prodMk cc.snd).congr
      (Eventually.of_forall (fun y => ev y))
  have hp : Atlas.Plot (fun y => c y.val) x :=
    ⟨univ,isOpen_univ,trivial,c,c.contDiff.contDiffOn,EventuallyEq.rfl⟩
  have he : ∀ y : s, c y.val = (e (l (g y)),t (g y)) := by
    intro y
    rw [← eg y,show c (J (g y)) = a (i (g y)) from c.apply_symm_apply _,ha]
  have hpair := (TraceCharts.plot_pair (x := x) _).mp
    (TraceCharts.plot_congr hp (Eventually.of_forall he))
  have hch : charts M.presentation s (l ∘ g) x := by
    apply Atlas.chartPlot ((hl.continuous.fst.continuousAt).comp cg)
    rw [Function.comp_apply,hx]
    exact hpair.1
  have hinv := Atlas.plotChart (M := N) ((h _ s g x hx cg).mpr ⟨hch,hpair.2⟩)
  rw [Function.comp_apply,hx] at hinv
  obtain ⟨U,ho,hu,F,hF,heF⟩ := hinv
  have heq : extChartAt N.model (i z) =ᶠ[𝓝 (i z)] (F ∘ c.symm) ∘ a := by
    rw [← hi.map_nhds_eq]
    apply eventually_map.mpr
    have hs' : S ∈ 𝓝 z := hl.continuous.fst.continuousAt (extChartAt_source_mem_nhds _)
    have cj : ContinuousAt J z := c.symm.continuous.continuousAt.comp
      (hs.continuousAt.comp hi.continuous.continuousAt)
    rw [nhds_subtype] at heF
    obtain ⟨V,hV,hv⟩ := heF
    filter_upwards [hs',cj hV] with b hb hb'
    let y : s := ⟨J b,b,hb,rfl⟩
    have ey : g y = b := by
      apply hl.injective
      refine (ev y).symm.trans ?_
      rw [show c y.val = a (i b) from c.apply_symm_apply _,ha]
      exact Prod.ext (e.left_inv hb) rfl
    exact (congrArg (extChartAt N.model (i z) ∘ i) ey.symm).trans
      (hv (a := y) hb').symm
  have hd : ContMDiffAt 𝓘(ℝ,Coord M.dim × ℝ) 𝓘(ℝ,Coord N.dim) ∞
      (F ∘ c.symm) (a (i z)) :=
    contMDiffAt_iff_contDiffAt.mpr ((hF.contDiffAt (ho.mem_nhds (show c.symm (a (i z)) ∈ U from hu))).comp (f := c.symm) _ c.symm.contDiff.contDiffAt)
  have eq := (((hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp (i z)
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq heq).mfderiv
  rw [mfderiv_extChartAt_self] at eq
  refine ⟨hs,fun v w hv => ?_⟩
  exact (DFunLike.congr_fun eq v).trans
    ((congrArg _ hv).trans (DFunLike.congr_fun eq w).symm)


lemma product_rank (hi : IsOpenEmbedding i)
    (hl : IsEmbedding (fun b => (l b,t b))) (h : ProductTest M N i l t z)
    (dim : N.dim = M.dim + 1)
    {u : M → Coord d} (hu : Embedded M u) {f : N → Ambient d}
    (ef : ∀ᶠ b in 𝓝 z, f (i b) = (t b,u (l b))) :
    RegularAt N f (i z) ∧
    range (mfderiv N.model 𝓘(ℝ,Ambient d) f (i z)) =
      range (fun v : ℝ × GEO12.Tangent M (l z) => (v.1,derivative M u (l z) v.2)) := by
  have : Nonempty B := ⟨z⟩
  let x := l z
  let e := extChartAt M.model x
  let a := fun y => let b := Function.invFun i y; (e (l b),t b)
  have ha (b) : a (i b) = (e (l b),t b) := by
    simp only [a,Function.leftInverse_invFun hi.injective b]
  obtain ⟨as',ai⟩ := coordinate_rank hi hl h a ha
  let L := mfderiv N.model 𝓘(ℝ,Coord M.dim × ℝ) a (i z)
  have surj : Function.Surjective L := by
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) _).mp ai
    change Module.finrank ℝ (Coord N.dim) = Module.finrank ℝ (Coord M.dim × ℝ)
    simp [Coord,TOP05.BordismSpec.V,Module.finrank_prod,dim]
  obtain ⟨F,hF,eq,dF⟩ := chart_extension (x := x) (Eventually.of_forall hu.1)
  let G := fun v : Coord M.dim × ℝ => (v.2,F v.1)
  have hs : ContDiffAt ℝ ∞ G (a (i z)) := by
    rw [ha]
    exact contDiffAt_snd.prodMk (hF.self_of_nhds.comp (f := Prod.fst) _ contDiffAt_fst)
  have hg : f =ᶠ[𝓝 (i z)] G ∘ a := by
    rw [← hi.map_nhds_eq]
    apply eventually_map.mpr
    filter_upwards [ef,hl.continuous.fst.continuousAt.eventually eq] with b hb hb'
    rw [Function.comp_apply,ha,hb]
    exact Prod.ext rfl hb'.symm
  let D := (ContinuousLinearMap.snd ℝ (Coord M.dim) ℝ).prod
    ((fderiv ℝ F (e x)).comp (ContinuousLinearMap.fst ℝ _ ℝ))
  have hd : HasFDerivAt G D (a (i z)) := by
    rw [ha]
    exact (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt.prodMk
      ((hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (e x,t z) (f := (ContinuousLinearMap.fst ℝ (Coord M.dim) ℝ))
        (ContinuousLinearMap.fst ℝ (Coord M.dim) ℝ).hasFDerivAt)
  have ed := ((hd.hasMFDerivAt.comp (i z)
      (as'.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq hg).mfderiv
  have formula (v : GEO12.Tangent N (i z)) :
      mfderiv N.model 𝓘(ℝ,Ambient d) f (i z) v =
        ((L v).2,derivative M u x (L v).1) :=
    (DFunLike.congr_fun ed v).trans (Prod.ext rfl (dF (L v).1))
  refine ⟨⟨((contMDiffAt_iff_contDiffAt.mpr hs).comp _ as').congr_of_eventuallyEq hg,?_⟩,?_⟩
  · intro v w hw
    rw [formula,formula] at hw
    exact ai (Prod.ext (hu.2.2 x (congrArg Prod.snd hw)) (congrArg Prod.fst hw))
  · ext v
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨((L w).2,(L w).1),(formula w).symm⟩
    · rintro ⟨⟨r,w⟩,rfl⟩
      obtain ⟨b,hb⟩ := surj (w,r)
      exact ⟨b,by rw [formula,hb]⟩

end Products

section FaceRanks
open SurgeryTopCollar Topology
variable {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  (C : SurgeryTopCollar.Collar G P H) {k : ℕ}
  (V : Set R.rep.M) (u : P.N → Coord (R.rep.b.ambient+k))

def corners (P : Presentation A G) : Set P.W :=
  {y | ∃ x ∈ bd R.rep.M, ∃ s : unitInterval, (s.val = 0 ∨ s.val = 1) ∧
    y = P.body (cylinder A (x,s))}

lemma low_rank (ho : IsOpen V) (hv : V ⊆ C.U)
    {f : P.W → Ambient d} {v : R.rep.M → Coord d} (h : Embedded R.rep.M v)
    (x : Low R A C V) (hx : P.body (lowMap R A C V x) ∉ corners R A P)
    (e : ∀ᶠ y : Low R A C V in 𝓝 x,
      f (P.body (lowMap R A C V y)) = (y.val.2.val,v y.val.1)) :
    RegularAt P.W f (P.body (lowMap R A C V x)) ∧
    range (mfderiv P.W.model 𝓘(ℝ,Ambient d) f (P.body (lowMap R A C V x))) =
      range (fun w : ℝ × GEO12.Tangent R.rep.M x.val.1 =>
        (w.1,derivative R.rep.M v x.val.1 w.2)) := by
  refine product_rank (i := P.body ∘ lowMap R A C V) (l := fun z => z.val.1)
    (t := fun z => z.val.2.val) (P.body.isOpenEmbedding.comp (raw_chart R A C ho hv))
    ((IsEmbedding.id.prodMap IsEmbedding.subtypeVal).comp IsEmbedding.subtypeVal)
    ?_ P.traceDim h e
  intro d s g y hy _
  let r := fun a => (g a).val
  have s₁ : TraceCharts.Safe A (r y) := by
    rw [show r y = x.val from congrArg Subtype.val hy]
    intro ht
    exact disjoint_left.mp C.avoids (hv (x.property.1.resolve_right (by rw [ht];norm_num)))
  have s₂ : TraceCharts.Regular R.rep.M (r y) := by
    rw [show r y = x.val from congrArg Subtype.val hy]
    intro hb
    exact ⟨fun ht => hx ⟨_,hb,_,Or.inl (congrArg Subtype.val ht),rfl⟩,
      fun ht => hx ⟨_,hb,_,Or.inr (congrArg Subtype.val ht),rfl⟩⟩
  exact (P.traceAtlas _ d s (cylinder A ∘ r) y rfl).symm.trans
    (TraceCharts.regular_test (Rounding.trace_legs A).1.injective
      (Rounding.leg_intersection A) s₁ s₂)

lemma high_rank (hu : Embedded P.N u) {f : P.W → Ambient (R.rep.b.ambient+k)}
    (y : High R A C) (hy : y.1 ∉ bd P.N)
    (e : ∀ᶠ b in 𝓝 y, f (P.body (highMap R A C b)) = highCoord R A C u b) :
    RegularAt P.W f (P.body (highMap R A C y)) := by
  let t : ↥(shallow R A C) → ℝ := fun z => 1-z.val.val
  have ht : IsEmbedding t := by
    apply IsEmbedding.of_comp (g := fun x : ℝ => 1-x)
      (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val))
      (continuous_const.sub continuous_id)
    change IsEmbedding ((fun x : ℝ => 1-x) ∘ t)
    rw [show (fun x : ℝ => 1-x) ∘ t = Subtype.val ∘ Subtype.val from funext fun z =>
      sub_sub_cancel _ _]
    exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  refine (product_rank (i := P.body ∘ highMap R A C) (l := Prod.fst)
    (t := t ∘ Prod.snd) (P.body.isOpenEmbedding.comp (high_chart R A C))
    (IsEmbedding.id.prodMap ht) ?_ (P.levelDim.symm ▸ P.traceDim) hu e).1
  intro d s g x hx _
  let r := fun a => ((g a).1,(g a).2.val)
  have hr := C.smooth (y.1,y.2.val) hy d s r x (by simp [r,hx])
  exact hr.symm.trans (and_congr Iff.rfl
    (TraceCharts.plot_depth (x := x) true (fun a => (g a).2.val.val)).symm)

lemma face_rank (ho : IsOpen V) (hv : V ⊆ C.U) (hb : bd R.rep.M ⊆ V)
    (hu : Embedded P.N u)
    (f : Surgery.Trace A → Ambient (R.rep.b.ambient+k))
    (l : ∀ x, f (lowMap R A C V x) = lowCoord R A C V x)
    (r : ∀ y, f (highMap R A C y) = highCoord R A C u y)
    (w : P.W) (hw : P.body.symm w ∈ neighborhood R A C V) (hn : w ∉ corners R A P) :
    RegularAt P.W (f ∘ P.body.symm) w := by
  have hlow (x : Low R A C V) (hx : lowMap R A C V x = P.body.symm w) :
      RegularAt P.W (f ∘ P.body.symm) w := by
    have eq := P.body.eq_symm_apply.mp hx
    rw [← eq] at hn ⊢
    have := R.rep.compact
    refine (low_rank R A C V ho hv (NormalBundles.padding R.rep.M _ _ R.rep.b.regular k).1
      x hn ?_).1
    filter_upwards with y
    rw [Function.comp_apply,Homeomorph.symm_apply_apply,l]
    rfl
  rcases hw with ⟨x,hx⟩|⟨y,hy⟩
  · exact hlow x hx
  by_cases h : y.1 ∈ bd P.N
  · have hside : (y.1,y.2.val) ∈ C.c ⁻¹' oldSide A := by
      unfold oldSide
      rw [C.side]
      exact h
    obtain ⟨⟨x,t⟩,hx,ex⟩ := hside
    exact hlow ⟨(x,t),Or.inl (hb hx),side_good R A C hb x hx t⟩ (ex.trans hy)
  · rw [← P.body.eq_symm_apply.mp hy]
    refine high_rank R A C u hu y h ?_
    filter_upwards with b
    rw [Function.comp_apply,Homeomorph.symm_apply_apply,r]

end FaceRanks

section Global
open SurgeryTopCollar Topology
variable {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  (C : SurgeryTopCollar.Collar G P H)

lemma boundary_iff (P : Presentation A G) (w : P.W) :
    w ∈ bd P.W ↔ P.body.symm w ∈ faces R A := by
  change w ∈ P.W.model.boundary P.W ↔ _
  rw [P.boundary]
  simp only [faces,oldSide,range_comp,image_comp,mem_union,Homeomorph.image_eq_preimage_symm,mem_preimage,bd]

structure Global (m : ℕ) where
  f : P.W → Ambient (R.rep.b.ambient+m)
  emb : IsEmbedding f
  regular : ∀ x ∉ corners R A P, RegularAt P.W f x
  u : P.N → Coord (R.rep.b.ambient+m)
  embedded : Embedded P.N u
  slab : ∀ w, (f w).1 ∈ Icc (0:ℝ) 1
  start : ∀ w, (f w).1 = 0 → P.body.symm w ∈ range (incoming A)
  finish : ∀ w, (f w).1 = 1 → P.body.symm w ∈ range (outgoingMap A)
  bottomSide : ∀ z : R.rep.M × unitInterval, z.1 ∈ bd R.rep.M ∨ z.2 = 0 →
    ∀ᶠ y in 𝓝 z, f (P.body (cylinder A y)) =
      (y.2.val,Fin.append (R.rep.b.emb y.1) (0 : Coord m))
  upper : ∀ y : P.N, ∀ᶠ z in 𝓝 (y,tick R A C),
    f (P.body (highMap R A C z)) = (1-z.2.val.val,u z.1)

lemma global_embedding (b : ℕ) :
    ∃ m, b ≤ m ∧ Even m ∧ Nonempty (Global R A C m) := by
  have := R.rep.compact
  have := (H.compact R.rep.compact).1
  have := (H.compact R.rep.compact).2
  obtain ⟨k,hk⟩ := outgoing_embedding R A P H
  obtain ⟨u,hu,hmatch⟩ := hk k le_rfl
  obtain ⟨V,ho,hb,hv,hh⟩ := matching_side R A C u hmatch
  obtain ⟨op,g,cg,ig,lg,rg⟩ := coordinate_germ R A C V u ho hv hu hh
  let U := P.body.symm ⁻¹' neighborhood R A C V
  have hU : IsOpen U := op.preimage P.body.symm.continuous
  have sub : bd P.W ⊆ U :=
    fun w hw => face_subset R A C V hb ((boundary_iff R A P w).mp hw)
  have heights (w : P.W) (hw : w ∈ U) := face_slab R A C V u hv g lg rg _ hw
  obtain ⟨l,hl,he,f,hf,hr,eq,slab,ends⟩ := slab_extension P.W
    (a := R.rep.b.ambient) (k := k) (B := corners R A P)
    (P.W.model.isClosed_boundary (n := ∞) (by simp)) hU sub (g ∘ P.body.symm)
    (cg.comp P.body.symm.continuous.continuousOn (mapsTo_preimage _ _))
    (ig.comp P.body.symm.injective.injOn (mapsTo_preimage _ _))
    (face_rank R A C V u ho hv hb hu g lg rg)
    (fun w hw => (heights w hw).1) (by
      intro w hw e
      apply (boundary_iff R A P w).mpr
      rcases e with h|h
      · exact Or.inl (Or.inl ((heights w hw).2.1 h))
      · exact Or.inl (Or.inr ((heights w hw).2.2 h))) b
  have germ (x : Surgery.Trace A) (hx : x ∈ faces R A) :
      ∀ᶠ y in 𝓝 x, f (P.body y) = ((g y).1,padMap R.rep.b.ambient k l (g y).2) := by
    have hy : P.body x ∈ bd P.W := (boundary_iff R A P _).mpr (by simpa using hx)
    filter_upwards [P.body.continuous.continuousAt.eventually
      (eventually_nhdsSet_iff_forall.mp eq (P.body x) hy)] with y e
    simpa only [Function.comp_apply,Homeomorph.symm_apply_apply] using e
  refine ⟨k+l,hl,he,⟨⟨f,hf,hr,padMap _ _ _ ∘ u,pad_embedded hu,slab,?_,?_,?_,?_⟩⟩⟩
  · intro w hw
    have h := ends w (Or.inl hw)
    exact (heights w (sub h)).2.1 ((congrArg Prod.fst (eq.self_of_nhdsSet w h)).symm.trans hw)
  · intro w hw
    have h := ends w (Or.inr hw)
    exact (heights w (sub h)).2.2 ((congrArg Prod.fst (eq.self_of_nhdsSet w h)).symm.trans hw)
  · intro z hz
    have h : cylinder A z ∈ faces R A := by
      rcases hz with h|h
      · exact Or.inr ⟨z,h,rfl⟩
      · exact Or.inl (Or.inl ⟨z.1,congrArg (fun t => cylinder A (z.1,t)) h.symm⟩)
    have hz' : z ∈ rawDomain R A C V := by
      rcases hz with h|h
      · exact ⟨Or.inl (hb h),side_good R A C hb _ h _⟩
      · refine ⟨Or.inr (by rw [h];norm_num),?_⟩
        rintro ⟨y,_,e⟩
        exact disjoint_left.mp C.separate ⟨y,e⟩
          ⟨z.1,congrArg (fun t => cylinder A (z.1,t)) h.symm⟩
    filter_upwards [(Rounding.trace_legs A).1.continuous.continuousAt.eventually
      (germ _ h),(raw_open R A C ho).mem_nhds hz'] with y ey hy
    rw [ey,show g (cylinder A y) = _ from lg ⟨y,hy⟩]
    exact Prod.ext rfl (padSpace_zero (R.rep.b.emb y.1))
  · intro y
    have h : highMap R A C (y,tick R A C) ∈ faces R A := by
      rw [top_tick]
      exact Or.inl (Or.inr ⟨_,rfl⟩)
    filter_upwards [(high_chart R A C).continuous.continuousAt.eventually (germ _ h)] with z ez
    rw [ez,rg]
    rfl

end Global

namespace Param
open IndexGeometry.GEO12.Support.AtlasComparison
open SmoothManifolds.ModelData
variable {m k : ℕ}

def orth (m k : ℕ) : Set (Coord m) := {v | ∀ i : Fin m, i.val < k → 0 ≤ v i}

lemma patch {S : Set (Ambient d)} (hk : k ≤ m) (g : Coord m → Ambient d)
    (hs : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v)
    (hi : Function.Injective (fderiv ℝ g 0))
    (eq : map g (𝓝[orth m k] 0) = 𝓝[S] (g 0)) :
    Patch S (g 0) m k (LinearMap.range (fderiv ℝ g 0).toLinearMap) := by
  refine PatchFrames.of_parametrization hk g hs hi ?_ ?_
  · apply eventually_nhdsWithin_iff.mp
    exact eventually_map.mp (eq.symm ▸ (show ∀ᶠ x in 𝓝[S] (g 0), x ∈ S from self_mem_nhdsWithin))
  · intro B hB
    rw [← eq]
    exact image_mem_map (inter_mem (mem_nhdsWithin_of_mem_nhds hB) self_mem_nhdsWithin)

lemma positive {x : M} (hx : x ∈ bd M) : 0 < M.dim := by
  change extChartAt M.model x x ∈ frontier (range M.model) at hx
  rw [modelRange] at hx
  suffices ∀ (n : ℕ) (q : Coord n), q ∈ frontier (modelSet n M.kind) → 0 < n from this _ _ hx
  intro n q h
  cases n with
  | zero => cases hk : M.kind <;> simp [hk,modelSet,halfSpaceSet] at h
  | succ => omega

lemma shift_orth (p : Coord m) (h : p ∈ frontier (modelSet m M.kind)) :
    ∃ L : Coord m ≃L[ℝ] Coord m, (fun x => p + L x) '' orth m 1 = modelSet m M.kind := by
  generalize M.kind = a at *
  cases a with
  | euclidean => simp [modelSet] at h
  | halfSpace =>
    cases m with
    | zero => simp [modelSet,halfSpaceSet] at h
    | succ n =>
      change p ∈ frontier {v : Coord (n+1) | 0 ≤ v (Fin.last n)} at h
      have hp : p (Fin.last n) = 0 := by
        have hc : IsClosed {v : Coord (n+1) | 0 ≤ v (Fin.last n)} :=
          isClosed_le continuous_const (continuous_apply _)
        refine le_antisymm (le_of_not_gt fun hp => h.2 ?_) (hc.frontier_subset h)
        exact mem_interior_iff_mem_nhds.mpr ((continuous_apply (Fin.last n)).continuousAt
          (Ici_mem_nhds hp))
      let L : Coord (n+1) ≃L[ℝ] Coord (n+1) :=
        (LinearEquiv.funCongrLeft ℝ ℝ Fin.revPerm).toContinuousLinearEquiv
      have last (v : Coord (n+1)) : (p + L v) (Fin.last n) = v 0 := by
        change p (Fin.last n) + v (Fin.last n).rev = _
        rw [hp,Fin.rev_last,zero_add]
      refine ⟨L,?_⟩
      ext y
      change _ ↔ 0 ≤ y (Fin.last n)
      constructor
      · rintro ⟨v,hv,rfl⟩
        change 0 ≤ (p + L v) (Fin.last n)
        rw [last]
        exact hv 0 (by simp)
      · intro hy
        obtain ⟨v,hv⟩ := L.surjective (y-p)
        have e : p + L v = y := by rw [hv,add_sub_cancel]
        refine ⟨v,fun i hi => ?_,e⟩
        rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)),← last v,e]
        exact hy

lemma shift (x : M) :
    ∃ L : Coord M.dim ≃L[ℝ] Coord M.dim,
      map (fun v => extChartAt M.model x x + L v)
        (𝓝[orth M.dim (if x ∈ bd M then 1 else 0)] 0) =
        𝓝[range M.model] (extChartAt M.model x x) := by
  let p := extChartAt M.model x x
  have eq (L : Coord M.dim ≃L[ℝ] Coord M.dim) (k : ℕ) :
      map (fun v => p + L v) (𝓝[orth M.dim k] 0) =
        𝓝[(fun v => p + L v) '' orth M.dim k] p := by
    have he : Topology.IsEmbedding (fun v => p + L v) :=
      (Homeomorph.addLeft p).isEmbedding.comp L.toHomeomorph.isEmbedding
    rw [he.map_nhdsWithin_eq,map_zero,add_zero]
  split
  · rename_i hx
    change p ∈ frontier (range M.model) at hx
    rw [modelRange] at hx ⊢
    obtain ⟨L,hL⟩ := shift_orth (M := M) p hx
    exact ⟨L,(eq L 1).trans (by rw [hL])⟩
  · rename_i hx
    have hn : range M.model ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp
      ((M.model.isInteriorPoint_iff_not_isBoundaryPoint x).mpr hx)
    refine ⟨ContinuousLinearEquiv.refl ℝ _,?_⟩
    rw [show orth M.dim 0 = univ by ext; simp [orth],nhdsWithin_univ,nhdsWithin_eq_nhds.mpr hn]
    exact ((Homeomorph.addLeft p).map_nhds_eq 0).trans (by simp [p])

lemma parametrize {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : M → E} {x : M} (hr : RegularAt M f x)
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,E) ∞ f y) :
    ∃ g : Coord M.dim → E, g 0 = f x ∧ (∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ g v) ∧
      Function.Injective (fderiv ℝ g 0) ∧
      range (fderiv ℝ g 0) = range (mfderiv M.model 𝓘(ℝ,E) f x) ∧
      map g (𝓝[orth M.dim (if x ∈ bd M then 1 else 0)] 0) = map f (𝓝 x) := by
  obtain ⟨F,hF,eF,dF⟩ := chart_extension hs
  obtain ⟨L,hL⟩ := shift x
  let p := extChartAt M.model x x
  let J := fun v => p + L v
  have j0 : J 0 = p := by simp [J]
  have cj : ContDiff ℝ ∞ J := contDiff_const.add L.contDiff
  have dj : HasFDerivAt J L.toContinuousLinearMap 0 := L.hasFDerivAt.const_add p
  have ed : fderiv ℝ (F ∘ J) 0 = (fderiv ℝ F p).comp L.toContinuousLinearMap := by
    have hf : HasFDerivAt F (fderiv ℝ F p) (J 0) := by
      rw [j0]
      exact (hF.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    exact (hf.comp 0 dj).fderiv
  have formula (v) : fderiv ℝ (F ∘ J) 0 v = mfderiv M.model 𝓘(ℝ,E) f x (L v) := by
    rw [ed]
    exact dF (L v)
  refine ⟨F ∘ J,by rw [Function.comp_apply,j0];exact eF.eq_of_nhds,?_,?_,?_,?_⟩
  · have h : Tendsto J (𝓝 0) (𝓝 p) := j0 ▸ cj.continuous.continuousAt
    filter_upwards [h.eventually hF] with y hy using hy.comp _ cj.contDiffAt
  · intro v w h
    rw [formula,formula] at h
    exact L.injective (hr.2 h)
  · ext y
    constructor
    · rintro ⟨v,rfl⟩
      exact ⟨L v,(formula v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨L.symm v,(formula _).trans (congrArg _ (L.apply_symm_apply v))⟩
  · rw [← map_map,show map J _ = _ from hL,← map_extChartAt_nhds,map_map]
    exact Filter.map_congr eF


lemma ordinary {f : M → Ambient d} (hf : Topology.IsEmbedding f) (x : M)
    (hr : RegularAt M f x)
    (hs : ∀ᶠ y in 𝓝 x, ContMDiffAt M.model 𝓘(ℝ,Ambient d) ∞ f y) :
    Patch (range f) (f x) M.dim (if x ∈ bd M then 1 else 0)
      (LinearMap.range (mfderiv M.model 𝓘(ℝ,Ambient d) f x).toLinearMap) := by
  obtain ⟨g,h0,hg,hi,he,hm⟩ := parametrize hr hs
  have hk : (if x ∈ bd M then 1 else 0) ≤ M.dim := by
    split
    · exact positive (by assumption : x ∈ bd M)
    · exact Nat.zero_le _
  rw [hf.map_nhds_eq,← h0] at hm
  have h := patch hk g hg hi hm
  rw [h0,show LinearMap.range (fderiv ℝ g 0).toLinearMap =
    LinearMap.range (mfderiv M.model 𝓘(ℝ,Ambient d) f x).toLinearMap from SetLike.coe_injective he] at h
  exact h

lemma time (s : unitInterval) (hs : s.val = 0 ∨ s.val = 1) :
    ∃ τ : ℝ → ℝ, τ 0 = s.val ∧ ContDiff ℝ ∞ τ ∧ Function.Bijective (fderiv ℝ τ 0) ∧
      map τ (𝓝[≥] (0:ℝ)) = map Subtype.val (𝓝 s) := by
  rw [Topology.IsEmbedding.subtypeVal.map_nhds_eq,Subtype.range_val]
  rcases hs with h|h
  · refine ⟨id,h.symm,contDiff_id,?_,?_⟩
    · rw [fderiv_id]
      exact Function.bijective_id
    · rw [map_id,h]
      exact (nhdsWithin_Icc_eq_nhdsGE zero_lt_one).symm
  · let τ := fun x : ℝ => 1-x
    have hi : Topology.IsEmbedding τ :=
      Topology.IsEmbedding.of_comp (g := τ) (continuous_const.sub continuous_id)
        (continuous_const.sub continuous_id)
        (by rw [show τ ∘ τ = id from funext fun _ => sub_sub_cancel _ _]; exact .id)
    refine ⟨τ,by simp [τ,h],contDiff_const.sub contDiff_id,?_,?_⟩
    · have d := (hasFDerivAt_id (𝕜 := ℝ) (0:ℝ)).const_sub 1
      rw [show fderiv ℝ τ 0 = _ from d.fderiv]
      exact neg_involutive.bijective
    · have he : τ '' Ici 0 = Iic 1 := by
        ext x
        constructor
        · rintro ⟨y,hy,rfl⟩
          exact sub_le_self (1:ℝ) (show 0 ≤ y from hy)
        · intro hx
          exact ⟨1-x,show (0:ℝ) ≤ 1-x from sub_nonneg.mpr (show x ≤ 1 from hx),sub_sub_cancel _ _⟩
      rw [hi.map_nhdsWithin_eq,he,h,show τ 0 = 1 from sub_zero _]
      exact (nhdsWithin_Icc_eq_nhdsLE zero_lt_one).symm

def peel (n : ℕ) : Coord (n+1) ≃L[ℝ] ℝ × Coord n :=
  (Fin.consLinearEquiv ℝ (fun _ => ℝ)).symm.toContinuousLinearEquiv

lemma peel_map (n : ℕ) :
    map (peel n) (𝓝[orth (n+1) 2] 0) = 𝓝[≥] (0:ℝ) ×ˢ 𝓝[orth n 1] 0 := by
  have he : peel n '' orth (n+1) 2 = Ici (0:ℝ) ×ˢ orth n 1 := by
    ext v
    obtain ⟨u,rfl⟩ := (peel n).surjective v
    rw [(peel n).injective.mem_set_image]
    change (∀ i : Fin (n+1), i.val < 2 → 0 ≤ u i) ↔
      0 ≤ u 0 ∧ ∀ j : Fin n, j.val < 1 → 0 ≤ u j.succ
    constructor
    · exact fun h => ⟨h 0 (by simp),fun j hj => h j.succ (by simp;omega)⟩
    · rintro ⟨h,h'⟩ i
      cases i using Fin.cases with
      | zero => exact fun _ => h
      | succ j => exact fun hj => h' j (by simpa using hj)
  rw [(show Topology.IsEmbedding (peel n) from (peel n).toHomeomorph.isEmbedding).map_nhdsWithin_eq,he,map_zero]
  exact nhdsWithin_prod_eq _ _ _ _

/-- At an old corner, use inward time first, then the spatial half-space.
This parametrization does not differentiate the angle change in the rounded atlas. -/
lemma corner {u : M → Coord d} (hu : Embedded M u)
    (x : M) (hx : x ∈ bd M) (s : unitInterval) (hs : s.val = 0 ∨ s.val = 1)
    {S : Set (Ambient d)} {D : Submodule ℝ (Ambient d)}
    (hD : (D : Set _) = range (fun v : ℝ × GEO12.Tangent M x => (v.1,derivative M u x v.2)))
    (hm : map (fun y : unitInterval × M => (y.1.val,u y.2)) (𝓝 (s,x)) =
      𝓝[S] (s.val,u x)) :
    Patch S (s.val,u x) (M.dim+1) 2 D := by
  obtain ⟨g,h0,hg,hi,he,hmap⟩ := parametrize (M := M) (x := x) (f := u)
    ⟨hu.1 x,hu.2.2 x⟩ (Eventually.of_forall hu.1)
  rw [ite_eq_left hx] at hmap
  obtain ⟨τ,ht,hτ,hb,hτm⟩ := time s hs
  let L := peel M.dim
  let G := Prod.map τ g ∘ L
  have hG : G 0 = (s.val,u x) := by rw [show G 0 = Prod.map τ g (L 0) from rfl,map_zero];exact Prod.ext ht h0
  have sm : ∀ᶠ v in 𝓝 0, ContDiffAt ℝ ∞ G v := by
    have ct : Tendsto (fun v => (L v).2) (𝓝 0) (𝓝 0) := by
      simpa using (L.continuous.snd.tendsto 0)
    filter_upwards [ct.eventually hg] with v hv
    exact (hτ.contDiffAt.comp v L.contDiff.contDiffAt.fst).prodMk
      (hv.comp v L.contDiff.contDiffAt.snd)
  have deriv : ∀ v, fderiv ℝ G 0 v = (fderiv ℝ τ 0 (L v).1,fderiv ℝ g 0 (L v).2) := by
    have h := (hτ.differentiable (by simp) 0).hasFDerivAt.prodMap (p := ((0:ℝ),(0:Coord M.dim)))
      (hg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
    have h' := h
    rw [show ((0:ℝ),(0:Coord M.dim)) = L 0 by simp] at h'
    intro v
    exact DFunLike.congr_fun (h'.comp 0 L.hasFDerivAt).fderiv v
  have inj : Function.Injective (fderiv ℝ G 0) := by
    intro v w h
    rw [deriv,deriv] at h
    exact L.injective (Prod.ext (hb.1 (congrArg Prod.fst h)) (hi (congrArg Prod.snd h)))
  have ran : LinearMap.range (fderiv ℝ G 0).toLinearMap = D := by
    apply SetLike.coe_injective
    rw [hD]
    change range (fderiv ℝ G 0) = _
    ext v
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨a,ha⟩ := (show fderiv ℝ g 0 (L w).2 ∈ range (mfderiv M.model 𝓘(ℝ,Coord d) u x) by rw [← he];exact ⟨_,rfl⟩)
      exact ⟨(fderiv ℝ τ 0 (L w).1,a),by rw [deriv];exact Prod.ext rfl ha⟩
    · rintro ⟨⟨r,b⟩,rfl⟩
      obtain ⟨t,ht'⟩ := hb.2 r
      obtain ⟨y,hy⟩ := (show derivative M u x b ∈ range (fderiv ℝ g 0) by rw [he];exact ⟨b,rfl⟩)
      obtain ⟨v,hv⟩ := L.surjective (t,y)
      exact ⟨v,by rw [deriv,hv];exact Prod.ext ht' hy⟩
  have hfilter : map G (𝓝[orth (M.dim+1) 2] 0) = 𝓝[S] (G 0) := by
    rw [hG,← hm,nhds_prod_eq]
    unfold G L
    rw [← map_map,peel_map,← prod_map_map_eq',hτm,hmap,prod_map_map_eq]
  have hh := patch (show 2 ≤ M.dim+1 by have := positive hx; omega) G sm inj hfilter
  rwa [hG,ran] at hh

end Param

namespace Global
open SurgeryTopCollar Topology
variable {R A} {G : Germs A} {P : Presentation A G} {H : Rounding.Ends G P}
  {C : SurgeryTopCollar.Collar G P H} {m : ℕ} (T : Global R A C m)

def spatial (R : NormalMapSpec.PairMap Y n z) (m : ℕ) (x : R.rep.M) :=
  Fin.append (R.rep.b.emb x) (0 : Coord m)

lemma spatial_emb (R : NormalMapSpec.PairMap Y n z) (m : ℕ) :
    Embedded R.rep.M (spatial R m) := by
  have := R.rep.compact
  exact (NormalBundles.padding _ _ _ R.rep.b.regular m).1

lemma spatial_deriv (R : NormalMapSpec.PairMap Y n z) (m : ℕ) (x : R.rep.M)
    (v : GEO12.Tangent R.rep.M x) :
    derivative R.rep.M (spatial R m) x v =
      Fin.append (derivative R.rep.M R.rep.b.emb x v) (0 : Coord m) := by
  let L : Coord R.rep.b.ambient →L[ℝ] Coord (R.rep.b.ambient+m) :=
    (NormalBundles.join.comp (LinearMap.inl ℝ _ _)).toContinuousLinearMap
  exact DFunLike.congr_fun (L.hasMFDerivAt.comp x
    (R.rep.b.regular.1.mdifferentiable (by simp) x).hasMFDerivAt).mfderiv v

lemma zero (x : R.rep.M) : T.f (P.body (incoming A x)) = (0,spatial R m x) :=
  (T.bottomSide (x,0) (Or.inr rfl)).self_of_nhds

lemma one (x : Outgoing A) : T.f (P.body (outgoingMap A x)) = (1,T.u (P.level x)) := by
  have e := (T.upper (P.level x)).self_of_nhds
  rw [top_tick,face,Homeomorph.symm_apply_apply] at e
  exact e.trans (Prod.ext (sub_zero _) rfl)

def side (A : Datum R.rep.M p r) {G : Germs A} (P : Presentation A G) :=
  P.body.symm ⁻¹' oldSide A

lemma side_cyl (x : R.rep.M) (s : unitInterval) :
    P.body (cylinder A (x,s)) ∈ side (R := R) A P ↔ x ∈ bd R.rep.M := by
  rw [side,mem_preimage,Homeomorph.symm_apply_apply]
  constructor
  · rintro ⟨z,hz,e⟩
    rwa [((Rounding.trace_legs A).1.injective e)] at hz
  · exact fun h => ⟨(x,s),h,rfl⟩

lemma onSide {w : P.W} (hw : w ∈ side (R := R) A P) :
    ∃ x ∈ bd R.rep.M, ∃ t : unitInterval, w = P.body (cylinder A (x,t)) := by
  obtain ⟨⟨x,s⟩,hx,e⟩ := hw
  exact ⟨x,hx,s,(P.body.eq_symm_apply.mp e).symm⟩

lemma corner_iff (w : P.W) : w ∈ corners R A P ↔
    ((T.f w).1 = 0 ∨ (T.f w).1 = 1) ∧ w ∈ side (R := R) A P := by
  constructor
  · rintro ⟨x,hx,s,hs,rfl⟩
    rw [(T.bottomSide (x,s) (Or.inl hx)).self_of_nhds]
    exact ⟨hs,(side_cyl x s).mpr hx⟩
  · rintro ⟨h,hw⟩
    obtain ⟨x,hx,t,rfl⟩ := onSide hw
    rw [(T.bottomSide (x,t) (Or.inl hx)).self_of_nhds] at h
    exact ⟨x,hx,t,h,rfl⟩

lemma boundary (w : P.W) : w ∈ bd P.W ↔
    ((T.f w).1 = 0 ∨ (T.f w).1 = 1) ∨ w ∈ side (R := R) A P := by
  rw [boundary_iff R A]
  apply or_congr _ Iff.rfl
  constructor
  · rintro (⟨x,hx⟩|⟨x,hx⟩)
    · rw [← show P.body (incoming A x) = w from P.body.eq_symm_apply.mp hx,T.zero]
      exact Or.inl rfl
    · rw [← show P.body (outgoingMap A x) = w from P.body.eq_symm_apply.mp hx,T.one]
      exact Or.inr rfl
  · exact Or.imp (T.start w) (T.finish w)

lemma closed_corners (R : NormalMapSpec.PairMap Y n z) (A : Datum R.rep.M p r)
    {G : Germs A} (P : Presentation A G) : IsClosed (corners R A P) := by
  have := R.rep.compact
  have hb : IsClosed (bd R.rep.M) := R.rep.M.model.isClosed_boundary (n := ∞) (by simp)
  have ht : IsClosed {s : unitInterval | s.val = 0 ∨ s.val = 1} :=
    (isClosed_eq continuous_subtype_val continuous_const).union
      (isClosed_eq continuous_subtype_val continuous_const)
  have eq : corners R A P = (P.body ∘ cylinder A) ''
      (bd R.rep.M ×ˢ {s : unitInterval | s.val = 0 ∨ s.val = 1}) := by
    ext y
    constructor
    · rintro ⟨x,hx,s,hs,rfl⟩
      exact ⟨(x,s),⟨hx,hs⟩,rfl⟩
    · rintro ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩
      exact ⟨x,hx,s,hs,rfl⟩
  rw [eq]
  exact ((hb.isCompact.prod ht.isCompact).image
    (P.body.continuous.comp (Rounding.trace_legs A).1.continuous)).isClosed

def planes (w : P.W) : Submodule ℝ (Ambient (R.rep.b.ambient+m)) :=
  if h : w ∈ corners R A P then
    LinearMap.range ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).prodMap
      (derivative R.rep.M (spatial R m) h.choose))
  else LinearMap.range (mfderiv P.W.model 𝓘(ℝ,Ambient (R.rep.b.ambient+m)) T.f w).toLinearMap

lemma plane_corner (x : R.rep.M) (s : unitInterval)
    (h : P.body (cylinder A (x,s)) ∈ corners R A P) :
    (T.planes (P.body (cylinder A (x,s))) : Set _) =
      range (fun v : ℝ × GEO12.Tangent R.rep.M x =>
        (v.1,derivative R.rep.M (spatial R m) x v.2)) := by
  rw [planes,dite_eq_left h]
  obtain ⟨_,t,_,e⟩ := h.choose_spec
  have eq : x = h.choose :=
    congrArg Prod.fst ((Rounding.trace_legs A).1.injective (P.body.injective e))
  conv_rhs => rw [eq]
  rfl

lemma raw_mem (C : SurgeryTopCollar.Collar G P H) (z : R.rep.M × unitInterval)
    (hz : z.1 ∈ bd R.rep.M ∨ z.2 = 0) : z ∈ rawDomain R A C C.U := by
  rcases hz with h|h
  · exact ⟨Or.inl (C.contains h),side_good R A C C.contains _ h _⟩
  · refine ⟨Or.inr (by rw [h];norm_num),?_⟩
    rintro ⟨y,_,e⟩
    exact disjoint_left.mp C.separate ⟨y,e⟩
      ⟨z.1,congrArg (fun t => cylinder A (z.1,t)) h.symm⟩

lemma cylinder_nhds (C : SurgeryTopCollar.Collar G P H) (z : R.rep.M × unitInterval)
    (hz : z.1 ∈ bd R.rep.M ∨ z.2 = 0) :
    map (P.body ∘ cylinder A) (𝓝 z) = 𝓝 (P.body (cylinder A z)) := by
  let w : Low R A C C.U := ⟨z,raw_mem C z hz⟩
  have em := (raw_open R A C C.isOpen).isOpenEmbedding_subtypeVal
  rw [show 𝓝 z = map Subtype.val (𝓝 w) from (em.map_nhds_eq w).symm,map_map]
  exact (P.body.isOpenEmbedding.comp (raw_chart R A C C.isOpen (Subset.refl _))).map_nhds_eq w

lemma smooth (w : P.W) :
    Patch (range T.f) (T.f w) (n+1)
      ((if (T.f w).1 = 0 ∨ (T.f w).1 = 1 then 1 else 0) +
        (if w ∈ side (R := R) A P then 1 else 0)) (T.planes w) := by
  by_cases h : w ∈ corners R A P
  · rw [ite_eq_left ((T.corner_iff w).mp h).1,ite_eq_left ((T.corner_iff w).mp h).2]
    obtain ⟨x,hx,t,ht,rfl⟩ := h
    have eq := T.bottomSide (x,t) (Or.inl hx)
    have he : T.f (P.body (cylinder A (x,t))) = (t.val,spatial R m x) := eq.self_of_nhds
    rw [he,← show R.rep.M.dim+1 = n+1 by rw [R.rep.dim]]
    refine Param.corner (spatial_emb R m) x hx t ht
      (T.plane_corner x t ⟨x,hx,t,ht,rfl⟩) ?_
    rw [← he,← T.emb.map_nhds_eq,← cylinder_nhds C (x,t) (Or.inl hx),map_map]
    have sw := (Homeomorph.prodComm unitInterval R.rep.M).map_nhds_eq (t,x)
    change map Prod.swap (𝓝 (t,x)) = 𝓝 (x,t) at sw
    rw [← sw,map_map]
    apply Filter.map_congr
    filter_upwards [continuous_swap.continuousAt.eventually eq] with y hy using hy.symm
  · have hd : ((if (T.f w).1 = 0 ∨ (T.f w).1 = 1 then 1 else 0) +
        (if w ∈ side (R := R) A P then 1 else 0)) =
        (if w ∈ bd P.W then 1 else 0 : ℕ) := by
      rw [T.boundary]
      rw [T.corner_iff] at h
      split_ifs <;> simp_all only [not_true_eq_false,and_self] <;> tauto
    rw [hd,← show P.W.dim = n+1 by rw [P.traceDim,R.rep.dim],planes,dite_eq_right h]
    apply Param.ordinary T.emb w (T.regular w h)
    filter_upwards [(closed_corners R A P).isOpen_compl.mem_nhds h] with y hy
    exact (T.regular y hy).1

def productSet (T : Global R A C m) : Set (R.rep.M × unitInterval) :=
  rawDomain R A C C.U ∩ interior {y | T.f (P.body (cylinder A y)) =
    (y.2.val,spatial R m y.1)}

lemma product_mem (z : R.rep.M × unitInterval) (hz : z.1 ∈ bd R.rep.M ∨ z.2 = 0) :
    z ∈ T.productSet :=
  ⟨raw_mem C z hz,mem_interior_iff_mem_nhds.mpr (T.bottomSide z hz)⟩

lemma product_identity (x : R.rep.M) (s : unitInterval) (h : (x,s) ∈ T.productSet) :
    T.f (P.body (cylinder A (x,s))) = (s.val,spatial R m x) ∧
    (T.planes (P.body (cylinder A (x,s))) : Set _) =
      range (fun v : ℝ × GEO12.Tangent R.rep.M x =>
        (v.1,Fin.append (derivative R.rep.M R.rep.b.emb x v.2) (0 : Coord m))) := by
  refine ⟨?_,?_⟩
  · have ht : ∀ᶠ y in 𝓝 (x,s), T.f (P.body (cylinder A y)) = (y.2.val,spatial R m y.1) := mem_interior_iff_mem_nhds.mp h.2
    exact ht.self_of_nhds
  simp_rw [← spatial_deriv R m]
  by_cases hc : P.body (cylinder A (x,s)) ∈ corners R A P
  · exact T.plane_corner _ _ hc
  rw [planes,dite_eq_right hc]
  let z : Low R A C C.U := ⟨(x,s),h.1⟩
  refine (low_rank R A C C.U C.isOpen (Subset.refl _) (f := T.f) (spatial_emb R m)
    z hc ?_).2
  exact continuous_subtype_val.continuousAt (x := z) (mem_interior_iff_mem_nhds.mp h.2)

lemma uniform :
    ∃ U : Set R.rep.M, IsOpen U ∧ bd R.rep.M ⊆ U ∧ (∀ u, A.a u ∉ U) ∧
    ∃ δ : ℝ, 0 < δ ∧ ∀ (x : R.rep.M) (s : unitInterval), x ∈ U ∨ s.val < δ →
      (x,s) ∈ T.productSet := by
  have := R.rep.compact
  have hb : IsClosed (bd R.rep.M) := R.rep.M.model.isClosed_boundary (n := ∞) (by simp)
  have ho : IsOpen T.productSet := (raw_open R A C C.isOpen).inter isOpen_interior
  obtain ⟨U,_,hu,_,bu,full,sub⟩ := generalized_tube_lemma hb.isCompact isCompact_univ ho
    (fun z hz => T.product_mem z (Or.inl hz.1))
  obtain ⟨_,V,_,hv,allX,zero',sub'⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (0:unitInterval))) ho
    (fun z hz => T.product_mem z (Or.inr hz.2))
  obtain ⟨δ,hδ,hv'⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (zero' (mem_singleton _)))
  refine ⟨U ∩ C.U,hu.inter C.isOpen,subset_inter bu C.contains,
    fun u h => disjoint_left.mp C.avoids h.2 (mem_range_self _),δ,hδ,?_⟩
  rintro x s (h|h)
  · exact sub ⟨h.1,full (mem_univ _)⟩
  · refine sub' ⟨allX (mem_univ _),hv' ?_⟩
    change dist s (0:unitInterval) < δ
    rw [Subtype.dist_eq,Real.dist_eq]
    change |s.val - 0| < δ
    rwa [sub_zero,abs_of_nonneg s.property.1]

def moves (y : P.W × unitInterval) : Prop :=
  ∃ q : P.W, T.f q = (y.2.val,(T.f y.1).2) ∧
    (y.1 ∈ side (R := R) A P ↔ q ∈ side (R := R) A P)

lemma moves_of_chart {B S : Type} [TopologicalSpace B] [TopologicalSpace S]
    (i : B × S → P.W) (τ : S → unitInterval)
    (u : B → Coord (R.rep.b.ambient+m)) (D : Set B) (z : B × S)
    (hi : map i (𝓝 z) = 𝓝 (i z)) (ht : map τ (𝓝 z.2) = 𝓝 (τ z.2))
    (hs : ∀ y, i y ∈ side (R := R) A P ↔ y.1 ∈ D)
    (h : ∀ᶠ y in 𝓝 z, T.f (i y) = ((τ y.2).val,u y.1)) :
    ∀ᶠ y in 𝓝 (i z,τ z.2), T.moves y := by
  rw [nhds_prod_eq,← hi,← ht,prod_map_map_eq']
  apply eventually_map.mpr
  rw [← nhds_prod_eq]
  have hc : Tendsto (fun y : (B × S) × S => (y.1.1,y.2)) (𝓝 (z,z.2)) (𝓝 z) :=
    (continuous_fst.fst.prodMk continuous_snd).continuousAt
  filter_upwards [continuous_fst.continuousAt.eventually h,hc.eventually h] with y hy hy'
  refine ⟨i (y.1.1,y.2),?_,(hs y.1).trans (hs (y.1.1,y.2)).symm⟩
  change T.f (i (y.1.1,y.2)) = ((τ y.2).val,(T.f (i y.1)).2)
  rw [hy,hy']

def topTime (C : SurgeryTopCollar.Collar G P H) : ↥(shallow R A C) → unitInterval :=
  unitInterval.symmHomeomorph ∘
    Set.inclusion (show Ico (0:ℝ) C.a ⊆ Icc 0 1 from
      fun _ h => ⟨h.1,by linarith [h.2,C.small.2]⟩) ∘ Subtype.val

lemma topTime_open (C : SurgeryTopCollar.Collar G P H) : IsOpenEmbedding (topTime C) := by
  have ho : IsOpen (shallow R A C) := isOpen_lt continuous_subtype_val continuous_const
  apply unitInterval.symmHomeomorph.isOpenEmbedding.comp
  refine IsOpenEmbedding.comp (IsOpenEmbedding.inclusion _ ?_) ho.isOpenEmbedding_subtypeVal
  have e : (Subtype.val : unitInterval → ℝ) ⁻¹' Ico (0:ℝ) C.a =
      {x : unitInterval | x.val < C.a} := by
    ext x
    exact ⟨fun a => a.2,fun a => ⟨x.property.1,a⟩⟩
  rw [e]
  exact isOpen_lt continuous_subtype_val continuous_const

lemma ends (w : P.W) (t : unitInterval) (he : (T.f w).1 = t.val)
    (ht : t.val = 0 ∨ t.val = 1) : ∀ᶠ y in 𝓝 (w,t), T.moves y := by
  rcases ht with h|h
  · obtain ⟨x,hx⟩ := T.start w (he.trans h)
    have ew : P.body (incoming A x) = w := P.body.eq_symm_apply.mp hx
    rw [← ew,show t = 0 from Subtype.ext h]
    exact T.moves_of_chart (P.body ∘ cylinder A) id (spatial R m) (bd R.rep.M) (x,0)
      (cylinder_nhds C _ (Or.inr rfl)) (by simp) (fun z => side_cyl z.1 z.2)
      (T.bottomSide _ (Or.inr rfl))
  · obtain ⟨x,hx⟩ := T.finish w (he.trans h)
    let z := (P.level x,tick R A C)
    have ew : P.body (highMap R A C z) = w := by
      unfold z
      rw [top_tick,face,Homeomorph.symm_apply_apply]
      exact P.body.eq_symm_apply.mp hx
    have et : t = topTime C z.2 := Subtype.ext (h.trans (sub_zero _).symm)
    rw [← ew,et]
    refine T.moves_of_chart (P.body ∘ highMap R A C) (topTime C) T.u (bd P.N) z
      ((P.body.isOpenEmbedding.comp (high_chart R A C)).map_nhds_eq z)
      ((topTime_open C).map_nhds_eq _) ?_ (T.upper _)
    intro y
    rw [Function.comp_apply,side,mem_preimage,Homeomorph.symm_apply_apply]
    change (y.1,y.2.val) ∈ C.c ⁻¹' oldSide A ↔ _
    rw [oldSide,C.side]
    rfl

def e := P.body.trans T.emb.toHomeomorph

lemma e_side (w : P.W) :
    T.emb.toHomeomorph w ∈ T.e '' oldSide A ↔ w ∈ side (R := R) A P := by
  constructor
  · rintro ⟨x,hx,he⟩
    have hw : P.body x = w := T.emb.toHomeomorph.injective he
    rw [side,mem_preimage,← hw,Homeomorph.symm_apply_apply]
    exact hx
  · exact fun h => ⟨P.body.symm w,h,congrArg T.emb.toHomeomorph
      (P.body.apply_symm_apply w)⟩

include T in
lemma toData : Nonempty (Data R A P m) := by
  obtain ⟨U,ho,hb,ha,δ,hδ,h⟩ := T.uniform
  let j := T.emb.toHomeomorph
  refine ⟨⟨range T.f,?_,T.e,T.planes ∘ j.symm,?_,T.zero,?_,T.u,T.embedded,T.one,
    ?_,?_,U,ho,hb,ha,δ,hδ,?_,?_⟩⟩
  · rintro ⟨_,w,rfl⟩
    exact T.slab w
  · intro w
    obtain ⟨y,rfl⟩ := j.surjective w
    rw [Function.comp_apply,Homeomorph.symm_apply_apply]
    have eq : j y ∈ T.e '' (cylinder A '' {z | z.1 ∈ bd R.rep.M}) ↔
        y ∈ side (R := R) A P := T.e_side y
    simp only [eq]
    exact T.smooth y
  · intro w
    obtain ⟨y,rfl⟩ := j.surjective w
    intro hy
    obtain ⟨x,hx⟩ := T.start y hy
    exact ⟨x,congrArg j (P.body.eq_symm_apply.mp hx)⟩
  · intro w
    obtain ⟨y,rfl⟩ := j.surjective w
    intro hy
    obtain ⟨x,hx⟩ := T.finish y hy
    exact ⟨x,congrArg j (P.body.eq_symm_apply.mp hx)⟩
  · intro w t
    obtain ⟨y,rfl⟩ := j.surjective w
    intro hy ht
    have hm := (j.isOpenEmbedding.prodMap (IsOpenEmbedding.id (X := unitInterval))).map_nhds_eq
      (y,t)
    change map (Prod.map j id) (𝓝 (y,t)) = 𝓝 (j y,t) at hm
    rw [← hm]
    apply eventually_map.mpr
    filter_upwards [T.ends y t hy ht] with z hz
    obtain ⟨q,hq,hside⟩ := hz
    exact ⟨j q,hq,(T.e_side z.1).trans (hside.trans (T.e_side q).symm)⟩
  · intro x s hx
    have eq : T.e (cylinder A (x,s)) = j (P.body (cylinder A (x,s))) := rfl
    rw [eq,Function.comp_apply,Homeomorph.symm_apply_apply]
    exact T.product_identity x s (h x s hx)
  · intro y hy
    have hn : y ∉ corners R A P := by
      rintro ⟨x,hx,s,hs,he⟩
      exact hy x hx s hs he
    have he : T.e (P.body.symm y) = j y := congrArg j (P.body.apply_symm_apply y)
    have ef : Subtype.val ∘ T.e ∘ P.body.symm = T.f :=
      funext fun w => congrArg T.f (P.body.apply_symm_apply w)
    dsimp only
    rw [ef,he,Function.comp_apply,Homeomorph.symm_apply_apply,planes,dite_eq_right hn]
    exact ⟨(T.regular y hn).1,(T.regular y hn).2,rfl⟩

end Global

/-- A relative embedding of the trace, with product corners along the old side. -/
theorem exists_embedding : existence := by
  intro X n p r Y z R A h b
  obtain ⟨G,P,H,⟨C⟩⟩ := SurgeryTopCollar.exists_collar R A h
  obtain ⟨m,hm,he,⟨T⟩⟩ := global_embedding R A C b
  exact ⟨G,P,H,m,hm,he,T.toData⟩

end IndexGeometry.TOP08.SurgeryTraceEmbedding
