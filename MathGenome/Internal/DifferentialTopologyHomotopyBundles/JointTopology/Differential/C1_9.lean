import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.C1_9
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiagonal
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_2
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.Parametric
import Batteries.Tactic.OpenPrivate

namespace JointTopology.Differential
open SmoothManifolds SmoothManifolds.ProductData SmoothManifolds.ParametricTransversality
  Diagonal Filter Topology Set
open private pull pullLocal from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DCoordinates
open private fiber from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDiagonal
noncomputable section
set_option linter.style.haveILetI false
set_option maxHeartbeats 1200000
universe u
variable {m n k d : ℕ} {a b c : ModelKind} {X Y Z P : Type u}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace P]
  {A : Manifold m a X} {B : Manifold n b Y} {T : Manifold k c Z}
  {f : X → Z} {g : Y → Z}
open private sum_chart from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
open LinearMap hiding id range
open FiniteRegularityData

private theorem backCoord (T : Manifold k c Z) {z t : Z} (h : z = t)
    (F : Fiber T z) (e : ModelChart k c Z) (he : e ∈ T.smoothStructure.val)
    (hz : z ∈ e.source) (ht : t ∈ e.source) (v : Tangent T t) :
    F.coordinates e he hz (back T h F v) = (move T h F).coordinates e he ht v := by
  subst t
  rfl

private theorem sumChart (hf : IsSmooth A T f) (hg : IsSmooth B T g)
    (x : X) (y : Y) (h : f x = g y)
    (i : ModelChart m a X) (j : ModelChart n b Y) (e : ModelChart k c Z)
    (hi : i ∈ A.smoothStructure.val) (hj : j ∈ B.smoothStructure.val)
    (he : e ∈ T.smoothStructure.val) (hx : x ∈ i.source) (hy : y ∈ j.source)
    (hz : f x ∈ e.source) :
    SumAt A B T f g x y ↔ LinearMap.range (FiniteRegularityData.chartDerivative i e f x).toLinearMap ⊔
      LinearMap.range (FiniteRegularityData.chartDerivative j e g y).toLinearMap = ⊤ := by
  have ht : g y ∈ e.source := h ▸ hz
  have test (U : Fiber A x) (V : Fiber B y) (F : Fiber T (f x)) :
      letI := U.group; letI := U.module; letI := V.group; letI := V.module
      letI := F.group; letI := F.module
      letI := (move T h F).group; letI := (move T h F).module
      ∀ L K, HasDifferential A T f x U F L → HasDifferential B T g y V (move T h F) K →
      (LinearMap.range L ⊔ LinearMap.range ((back T h F).toLinearMap.comp K) = ⊤ ↔
        LinearMap.range (FiniteRegularityData.chartDerivative i e f x).toLinearMap ⊔
        LinearMap.range (FiniteRegularityData.chartDerivative j e g y).toLinearMap = ⊤) := by
    letI := U.group; letI := U.module; letI := V.group; letI := V.module
    letI := F.group; letI := F.module
    letI := (move T h F).group; letI := (move T h F).module
    intro L K hl hk
    exact sum_chart (U.coordinates i hi hx) (F.coordinates e he hz) (V.coordinates j hj hy)
      L ((back T h F).toLinearMap.comp K) _ _ (hl.2 i e hi he hx hz)
      (fun v => (backCoord T h F e he hz ht (K v)).trans (hk.2 j e hj he hy ht v))
  constructor
  · intro s
    obtain ⟨U,V,F,L,K,hl,hk,hs⟩ := s h
    exact (test U V F L K hl hk).mp hs
  · intro s _
    obtain ⟨U⟩ := fiber A x
    obtain ⟨V⟩ := fiber B y
    obtain ⟨F⟩ := fiber T (f x)
    obtain ⟨L,hl,_⟩ := (DCoordinates.differential A T f hf x).2 U F
    obtain ⟨K,hk,_⟩ := (DCoordinates.differential B T g hg y).2 V (move T h F)
    exact ⟨U,V,F,L,K,hl,hk,(test U V F L K hl hk).mpr s⟩

/-- A transverse restriction already supplies all normal directions. -/
private theorem extendTest {s : Set Z} {R : Manifold d .euclidean s}
    {i : X → Y} (hi : IsSmooth A B i) (hg : IsSmooth B T g) (x : X)
    (ht : IsTransverseAt A T R (g ∘ i) x) : IsTransverseAt B T R g (i x) := by
  intro h
  obtain ⟨U,F,H,L,I,hl,hi',hs⟩ := ht h
  obtain ⟨V⟩ := fiber B (i x)
  obtain ⟨J,hj,_⟩ := (DCoordinates.differential A B i hi x).2 U V
  obtain ⟨K,hk,_⟩ := (DCoordinates.differential B T g hg (i x)).2 V F
  have ch := DCoordinates.chain A B T i g hi hg
  have eq := ((DCoordinates.differential A T _ ch.1 x).2 U F).unique hl
    (ch.2 x U V F J K hj hk)
  refine ⟨V,F,H,K,I,hk,hi',?_⟩
  subst L
  intro w
  obtain ⟨v,hv⟩ := hs w
  exact ⟨J v,hv⟩

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

private theorem domain (U : Set (Euclidean d)) (ho : IsOpen U) (hz : (0 : Euclidean d) ∈ U) :
    ∃ (P : Type u) (_ : TopologicalSpace P) (D : Manifold d .euclidean P)
      (e : ModelChart d .euclidean P), e ∈ D.smoothStructure.val ∧ e.source = univ ∧
        Set.range (fun p => (e p).val) = U := by
  let P := ULift.{u} U
  letI : Nonempty P := ⟨ULift.up ⟨0,hz⟩⟩
  let h : P ≃ₜ U := Homeomorph.ulift
  let j : Euclidean d ≃ₜ ModelSpace d .euclidean := (Homeomorph.Set.univ _).symm
  let i := j ∘ Subtype.val ∘ h
  have hi : IsOpenEmbedding i := j.isOpenEmbedding.comp
    (ho.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding)
  let e : ModelChart d .euclidean P := hi.toOpenPartialHomeomorph i
  have hs : e.source = univ := rfl
  have ha : IsContDiffAtlas (⊤ : ℕ∞) {e} := by
    refine ⟨fun x => ⟨e,rfl,hs.symm ▸ mem_univ x⟩,?_⟩
    rintro _ rfl _ rfl
    constructor <;> intro x hx <;>
      exact ⟨univ,isOpen_univ,mem_univ _,id,contDiffOn_id,
        fun y hy _ => congrArg Subtype.val (e.right_inv hy.1).symm⟩
  let D : Manifold d .euclidean P :=
    ⟨⟨inferInstance,h.secondCountableTopology,{e},ha.1⟩,⟨_,maximalExtension_isMaximal ha⟩⟩
  refine ⟨P,_,D,e,subset_maximalExtension ha rfl,hs,?_⟩
  ext t
  exact ⟨by rintro ⟨p,rfl⟩; exact p.down.property,fun ht => ⟨ULift.up ⟨t,ht⟩,rfl⟩⟩

open private RegularAt from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4
variable {D : Manifold d .euclidean P} {e : ModelChart d .euclidean P}
  {L : Euclidean d ≃L[ℝ] E d} {F : E d × X → Z}

private theorem familySmooth (he : e ∈ D.smoothStructure.val) (hs : e.source = univ)
    (hr : ∀ (p : P) (x : X), RegularAt A T F (L (e p).val,x))
    {j : Y → P} {i : Y → X} (hj : IsSmooth B D j) (hi : IsSmooth B A i) :
    IsSmooth B T (fun y => F (L (e (j y)).val,i y)) := by
  intro y
  have hp : j y ∈ e.source := hs.symm ▸ mem_univ _
  obtain ⟨b,hb,hy⟩ := B.smoothStructure.property.1.1 y
  obtain ⟨a,ha,hx⟩ := A.smoothStructure.property.1.1 (i y)
  obtain ⟨t,ht,hz⟩ := T.smoothStructure.property.1.1 (F (L (e (j y)).val,i y))
  let w := fun v => (L (e (j v)).val,i v)
  have cw : ContinuousAt w y :=
    (L.continuous.continuousAt.comp (continuous_subtype_val.continuousAt.comp
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds hp)).comp (hj y).1))).prodMk_nhds
        (hi y).1
  apply (manifoldContDiffAt_iff_oneChart _ _ _ B.smoothStructure.property.1
    T.smoothStructure.property.1 _ _).2
  refine ⟨(hr (j y) (i y)).1.comp (f := w) cw,b,hb,t,ht,hy,hz,?_⟩
  obtain ⟨U,hu,mu,G,hG,eg⟩ := (hj y).2 b hb e he hy hp
  obtain ⟨V,hv,mv,H,hH,eh⟩ := (hi y).2 b hb a ha hy hx
  refine pullLocal (h := w) (y := y) (i := fun z => (z.1,(a z.2).val))
    (g := fun z => (t (F z)).val) ((hr _ _).2 a ha t ht hx hz) cw (fun v => (b v).val)
    (fun z => (L (G z), H z)) (U ∩ V) (hu.inter hv) ⟨mu,mv⟩
    ((L.contDiff.comp_contDiffOn (hG.mono inter_subset_left)).prodMk (hH.mono inter_subset_right)) ?_
  filter_upwards [eg,eh] with v ev fv
  exact Prod.ext (congrArg L ev) fv

private theorem paramOnto (p : P) (x : X) (hp : p ∈ e.source)
    (hr : RegularAt A T F (L (e p).val,x)) (t : ModelChart k c Z)
    (ht : t ∈ T.smoothStructure.val) (hz : F (L (e p).val,x) ∈ t.source)
    (hs : Function.Surjective (fderiv ℝ (fun u => (t (F (u,x))).val) (L (e p).val))) :
    Function.Surjective (FiniteRegularityData.chartDerivative e t
      (fun q => F (L (e q).val,x)) p) := by
  obtain ⟨i,hi,hx⟩ := A.smoothStructure.property.1.1 x
  obtain ⟨U,hu,hm,G,hg,eg⟩ := hr.2 i hi t ht hx hz
  let w := fun u : E d => (u,x)
  have hw : ContinuousAt w (L (e p).val) := continuousAt_id.prodMk_nhds continuousAt_const
  let g := fun u => (t (F (u,x))).val
  have hd : DifferentiableAt ℝ g (L (e p).val) := by
    have h := (hg.contDiffAt (hu.mem_nhds hm)).differentiableAt (by simp)
    exact (h.comp (f := fun u : E d => (u,(i x).val)) (L (e p).val)
      (differentiableAt_id.prodMk (differentiableAt_const _))).congr_of_eventuallyEq
        (eg.comp_tendsto hw).symm
  have h := hd.hasFDerivAt.comp (e p).val L.hasFDerivAt
  unfold FiniteRegularityData.chartDerivative
  rw [FiniteRegularity.coordinateDerivative_eq e (fun q => (t (F (L (e q).val,x))).val)
    p hp _ ⟨g ∘ L,h,Eventually.of_forall fun _ => rfl⟩]
  exact hs.comp L.surjective

private theorem unchanged (hf : IsSmooth A T f) (hg : IsSmooth B T g)
    {l : X → Z} (hl : IsSmooth A T l) (x : X) (y : Y) (hs : SumAt A B T f g x y)
    (eq : l x = f x)
    (hd : ∀ i ∈ A.smoothStructure.val, ∀ t ∈ T.smoothStructure.val,
      x ∈ i.source → f x ∈ t.source → ∃ G H, ChartExtension i t l x G ∧
        ChartExtension i t f x H ∧ fderiv ℝ G (i x).val = fderiv ℝ H (i x).val) :
    SumAt A B T l g x y := by
  intro h
  obtain ⟨i,hi,hx⟩ := A.smoothStructure.property.1.1 x
  obtain ⟨j,hj,hy⟩ := B.smoothStructure.property.1.1 y
  obtain ⟨t,ht,hz⟩ := T.smoothStructure.property.1.1 (f x)
  obtain ⟨G,H,⟨U,hu,mu,hg',eg⟩,⟨V,hv,mv,hh,eh⟩,de⟩ := hd i hi t ht hx hz
  refine (sumChart hl hg x y h i j t hi hj ht hx hy (eq.symm ▸ hz)).mpr ?_ h
  have r := (sumChart hf hg x y (eq.symm.trans h) i j t hi hj ht hx hy hz).mp hs
  have dG := ((hg'.contDiffAt (hu.mem_nhds mu)).differentiableAt (by simp)).hasFDerivAt
  have dH := ((hh.contDiffAt (hv.mem_nhds mv)).differentiableAt (by simp)).hasFDerivAt
  have E : FiniteRegularityData.chartDerivative i t l x =
      FiniteRegularityData.chartDerivative i t f x :=
    (FiniteRegularity.coordinateDerivative_eq i _ x hx _ ⟨G,dG,eg⟩).trans
      (de.trans (FiniteRegularity.coordinateDerivative_eq i _ x hx _ ⟨H,dH,eh⟩).symm)
  rwa [E]

/-- At each point it suffices to pass the diagonal test on either the X × Y
section or the parameter × Y section. -/
private theorem goodSlice {M : Manifold (m+n) .euclidean (X × Y)}
    {Q : Manifold (k+k) .euclidean (Z × Z)}
    {R : Manifold k .euclidean (Set.diagonal Z)}
    (hm : Product A B M) (hq : Product T T Q) (sr : Structure T Q R)
    (hb : IsBoundaryless B) (hg : IsSmooth B T g)
    (he : e ∈ D.smoothStructure.val) (hs : e.source = univ)
    (hr : ∀ (p : P) (x : X), RegularAt A T F (L (e p).val,x))
    (h : ∀ p x y, SumAt A B T (fun z => F (L (e p).val,z)) g x y ∨
      SumAt D B T (fun q => F (L (e q).val,x)) g p y) :
    ∃ bad : Set P, MeasureTheory.volume ((fun p => (e p).val) '' bad) = 0 ∧
      ∀ p ∉ bad, ∀ x y, SumAt A B T (fun z => F (L (e p).val,z)) g x y := by
  have bd : IsBoundaryless D := intrinsicBoundary_euclidean D
  obtain ⟨D',S,C,N,C',N',i,j,bs,hn,hn'⟩ := Parametric.products D M bd
  have prod := DCoordinates.product.{u,u,u} D' M C N hn
  have pr := DDiagonal.projections hm
  let H := fun z : P × X × Y => (F (L (e z.1).val,z.2.1),g z.2.2)
  have sm : IsSmooth N Q H := DDiagonal.pair hq
    (familySmooth he hs hr (DCoordinates.chain N D' D Prod.fst id prod.1 j).1
      (DCoordinates.chain N M A Prod.snd Prod.fst prod.2.1 pr.1).1)
    (DCoordinates.chain N B T _ g
      (DCoordinates.chain N M B Prod.snd Prod.snd prod.2.1 pr.2).1 hg).1
  have tr : IsTransverse N Q R H := by
    rintro ⟨p,x,y⟩
    rcases h p x y with h | h
    · have sl : IsSmooth A T (fun z => F (L (e p).val,z)) :=
        familySmooth he hs hr (smooth_constant A D p)
          (manifoldContDiff_id _ _ A.smoothStructure.property.1)
      exact extendTest (smooth_slice D' M C N hn p) sm (x,y)
        (((DDiagonal.test A B T M Q R hm hq sr _ g sl hg).2.1 x y).mpr h)
    · obtain ⟨W,hw,_⟩ := DDiagonal.products D B bd hb
      have pw := DDiagonal.projections hw
      have inc : IsSmooth W N (fun z => (z.1,x,z.2)) :=
        prod.2.2.2.1 W _ _ (DCoordinates.chain W D D' Prod.fst id pw.1 i).1
          (DDiagonal.pair hm (smooth_constant W A x) pw.2)
      have par : IsSmooth D T (fun q => F (L (e q).val,x)) :=
        familySmooth he hs hr (manifoldContDiff_id _ _ D.smoothStructure.property.1)
          (smooth_constant D A x)
      exact extendTest inc sm (p,y)
        (((DDiagonal.test D B T W Q R hw hq sr _ g par hg).2.1 p y).mpr h)
  have tb : IsTransverse N' Q R (fun z => H (z.1,z.2.val)) := by
    intro z
    have hz := z.2.property
    exact (Set.notMem_empty _ ((intrinsicBoundary_euclidean M).subset hz)).elim
  obtain ⟨bad,hnull,_,good⟩ := Parametric.slices D D' M Q R S C N C' N' H bd i j bs hn hn'
    (intrinsicBoundary_euclidean Q) sr.1 sr.2.1 sm tr tb
  refine ⟨bad,Parametric.coordinates D e he hs bad hnull,?_⟩
  intro p hp
  have sl : IsSmooth A T (fun z => F (L (e p).val,z)) :=
    familySmooth he hs hr (smooth_constant A D p)
      (manifoldContDiff_id _ _ A.smoothStructure.property.1)
  exact (DDiagonal.test A B T M Q R hm hq sr _ g sl hg).2.2.mp (good p hp).2.1

open private radialBall from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C1_4

private theorem radialSmooth {r : ℝ}
    (hr : ∀ z : E d × X, z.1 ∈ Metric.ball (0 : E d) r → RegularAt A T F z)
    {p : E d} (hp : p ∈ Metric.ball (0 : E d) r) :
    IsSmoothPathFamily A T (fun z => F (z.1.val • p,z.2)) := by
  let w := fun z : unitInterval × X => (z.1.val • p,z.2)
  have cw : Continuous w := ((continuous_subtype_val.comp continuous_fst).smul
    continuous_const).prodMk continuous_snd
  have reg (z : unitInterval × X) := hr (w z) (radialBall hp z.1.property)
  refine ⟨continuous_iff_continuousAt.mpr (fun z =>
    (reg z).1.comp (f := w) cw.continuousAt),?_⟩
  intro z i hi t ht hx hz
  exact pull (h := w) (y := z) (i := fun q => (q.1,(i q.2).val))
    (g := fun q => (t (F q)).val) ((reg z).2 i hi t ht hx hz) cw.continuousAt
    (fun q => (q.1.val,(i q.2).val)) (fun q => (q.1 • p,q.2))
    ((contDiff_fst.smul contDiff_const).prodMk contDiff_snd) (fun _ => rfl)

open MeasureTheory

/-- TOP02-1.9. Only the first map varies, including during the relative homotopy. -/
theorem relativePair : relativePairType.{u} := by
  intro m n k a b c X Y Z _ _ _ A B T ha hb ht cx cy f g hf hg C hc hC W hW
  letI := A.topologicalManifold.hausdorff
  obtain ⟨M,hm,_⟩ := DDiagonal.products A B ha hb
  obtain ⟨Q,hq,_⟩ := DDiagonal.products T T ht ht
  obtain ⟨closed,emb⟩ := DDiagonal.embedded T ht
  obtain ⟨R,sr⟩ := emb Q hq
  have test := DDiagonal.test A B T M Q R hm hq sr f g hf hg
  let bad := {z : X × Y | ¬ IsTransverseAt M Q R (Prod.map f g) z}
  have cl : IsClosed bad := (closedFailures M Q R _ test.1 closed sr.1 sr.2.1).1
  let U := (Prod.fst '' bad)ᶜ
  have op : IsOpen U := (cl.isCompact.image continuous_fst).isClosed.isOpen_compl
  have sub : C ⊆ U := by
    rintro _ hx ⟨⟨x,y⟩,hxy,rfl⟩
    exact hxy ((test.2.1 x y).mpr (hC x hx y))
  obtain ⟨d,_,r,hr,ρ,_,bounds,zeros,F,h0,reg,onto,flat,
    ⟨V,hv,cv,fix⟩,lift,agree,lim,_⟩ := compactParameters A T cx ht f hf C U hc op sub
  obtain ⟨L,_⟩ := DCoordinates.euclidean d
  have nh : Metric.ball (0 : E d) r ∩ lift ⁻¹' W ∈ 𝓝 (0 : E d) :=
    inter_mem (Metric.ball_mem_nhds _ hr) (lim hW)
  obtain ⟨O,os,oo,oz⟩ := mem_nhds_iff.mp nh
  have ol := oo.preimage L.continuous
  have zl : (0 : Euclidean d) ∈ L ⁻¹' O := by simpa using oz
  obtain ⟨P,top,D,e,he,hs,ran⟩ := domain.{u} _ ol zl
  have mem (p : P) : L (e p).val ∈ Metric.ball (0 : E d) r ∩ lift ⁻¹' W :=
    os (ran.subset ⟨p,rfl⟩)
  have regular (p : P) (x : X) : RegularAt A T F (L (e p).val,x) :=
    reg _ (mem p).1
  have casesAt (p : P) (x : X) (y : Y) :
      SumAt A B T (fun z => F (L (e p).val,z)) g x y ∨
      SumAt D B T (fun q => F (L (e q).val,x)) g p y := by
    rcases (bounds x).1.eq_or_lt with h | h
    · left
      have hx := zeros x h.symm
      have pass : IsTransverseAt M Q R (Prod.map f g) (x,y) :=
        Classical.byContradiction fun neg => hx ⟨(x,y),neg,rfl⟩
      obtain ⟨eq,de⟩ := flat _ (mem p).1 x h.symm
      refine unchanged hf hg (familySmooth he hs regular (smooth_constant A D p)
        (manifoldContDiff_id _ _ A.smoothStructure.property.1)) x y
        ((test.2.1 x y).mp pass) eq ?_
      intro i hi t ht hx hz
      obtain ⟨G,H,u,v,w,_⟩ := de i hi t ht hx hz
      exact ⟨G,H,u,v,w⟩
    · right
      intro eq
      obtain ⟨t,ht,hz,full⟩ := onto _ (mem p).1 x h
      obtain ⟨j,hj,hy⟩ := B.smoothStructure.property.1.1 y
      have hp : p ∈ e.source := hs.symm ▸ mem_univ _
      have sm : IsSmooth D T (fun q => F (L (e q).val,x)) :=
        familySmooth he hs regular (manifoldContDiff_id _ _ D.smoothStructure.property.1)
          (smooth_constant D A x)
      refine (sumChart sm hg p y eq e j t he hj ht hp hy hz).mpr ?_ eq
      rw [LinearMap.range_eq_top.mpr (paramOnto p x hp (regular p x) t ht hz full),top_sup_eq]
  obtain ⟨S,null,good⟩ := goodSlice hm hq sr hb hg he hs regular casesAt
  obtain ⟨p,hp⟩ : ∃ p, p ∉ S := by
    by_contra! all
    apply (ol.measure_pos (μ := volume) ⟨0,zl⟩).ne'
    apply measure_mono_null _ null
    rw [← ran]
    exact Set.range_subset_iff.mpr fun q => ⟨q,all q,rfl⟩
  let u := L (e p).val
  have hu : u ∈ Metric.ball (0 : E d) r := (mem p).1
  refine ⟨lift u,(mem p).2,?_,V,hv,cv,?_,fun z => F (z.1.val • u,z.2),
    ⟨radialSmooth reg hu,?_,?_⟩,?_⟩
  · rw [show (lift u).val = fun x => F (u,x) from funext (agree u hu)]
    exact good p hp
  · intro x hx
    exact (agree u hu x).trans ((fix x hx).2 u hu).1
  · intro x
    simpa using h0 x
  · intro x
    simpa using (agree u hu x).symm
  · intro t x hx
    exact (((fix x hx).2 u hu).2 t).2

end
end JointTopology.Differential
