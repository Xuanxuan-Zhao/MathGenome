import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C2_6
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalParity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDifferenceZeros
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DTransversality
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.BoundaryInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch04.ParametricTransversality
import Batteries.Tactic.OpenPrivate

noncomputable section
namespace JointTopology.NormalParity
open SmoothManifolds ModelData DoubleData DifferenceData Filter Topology Set MeasureTheory
  ProductData ParametricTransversalityData AtlasData MapData FiniteRegularityData
open scoped ContDiff RealInnerProductSpace
universe u
set_option maxHeartbeats 1800000
open private sard patch from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
open private euclideanInteriorAtlas_isContDiffAtlas euclideanInteriorChart
  euclideanInteriorChart_source chart_interior_of_boundary_empty euclideanInteriorChart_val
  from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
variable {m : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : Manifold m a M} {f s : M → Ambient m}
local notation "E" => ModelData.Euclidean m
local notation "A" => Ambient m
local notation "B" => ModelData.Euclidean m × ModelData.Euclidean m

/-- Solve the Gram equations in the dual of the chart space. -/
private lemma projection (D : E → E →L[ℝ] A) (x : E)
    (hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ D y) (hi : Function.Injective (D x))
    (w : A) :
    ∃ v : E → E, (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ v y) ∧
      ∀ᶠ y in 𝓝 x, ∀ P : Submodule ℝ A, range (D y) = ↑P →
        P.starProjection w = D y (v y) := by
  let L : A →L[ℝ] A →L[ℝ] ℝ := innerSL ℝ
  let T := fun y => L.precompL E (D y)
  let G := fun y => (T y).comp (D y)
  have hL : ContDiff ℝ ∞ ⇑(L.precompL E) := by
    apply ContinuousLinearMap.contDiff
  have ht (y) (h : ContDiffAt ℝ ∞ D y) : ContDiffAt ℝ ∞ T y :=
    hL.contDiffAt.comp y h
  have hg (y) (h : ContDiffAt ℝ ∞ D y) : ContDiffAt ℝ ∞ G y :=
    (ht y h).clm_comp h
  have hin : Function.Injective (G x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v hv
    have h := DFunLike.congr_fun hv v
    change ⟪D x v,D x v⟫ = 0 at h
    exact hi (by rw [inner_self_eq_zero.mp h,map_zero])
  have dim : Module.finrank ℝ E = Module.finrank ℝ (E →L[ℝ] ℝ) := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq,Module.finrank_linearMap_self]
  have inv : (G x).IsInvertible :=
    ⟨(LinearEquiv.ofBijective (G x).toLinearMap ⟨hin,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp hin⟩).toContinuousLinearEquiv,rfl⟩
  have ev := (hg x hd.self_of_nhds).continuousAt.eventually
    (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem inv)
  let v := fun y => (G y).inverse (T y w)
  refine ⟨v,?_,?_⟩
  · filter_upwards [hd,ev] with y hy i
    exact (i.contDiffAt_map_inverse.comp y (hg y hy)).clm_apply ((ht y hy).clm_apply contDiffAt_const)
  filter_upwards [ev] with y i P hP
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · change _ ∈ (P : Set A)
    rw [← hP]
    exact mem_range_self _
  intro z hz
  obtain ⟨u,rfl⟩ := show z ∈ range (D y) from hP.symm ▸ (show z ∈ (P : Set A) from hz)
  have eq : G y (v y) = T y w := (i.inverse_apply_eq.mp rfl).symm
  rw [real_inner_comm,inner_sub_right,sub_eq_zero]
  exact (DFunLike.congr_fun eq u).symm

/-- Differentiate the residual w - D(x)v(x) at a regular preimage of w under tangent evaluation. -/
private lemma vertical (D : E → E →L[ℝ] A) (v : E → E) (x : E) (w : A)
    (hd : ContDiffAt ℝ ∞ D x) (hv : ContDiffAt ℝ ∞ v x)
    (hs : Function.Surjective (fderiv ℝ (fun p : B => D p.1 p.2) (x,v x))) :
    ∀ z, ∃ u t, D x u + fderiv ℝ (fun y => w - D y (v y)) x t = z := by
  have d := (hd.differentiableAt (by simp)).hasFDerivAt
  have fstD : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ E E) (x,v x) := hasFDerivAt_fst
  have sndD : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ E E) (x,v x) := hasFDerivAt_snd
  have a := (d.comp (x,v x) fstD).clm_apply sndD
  have b := (d.clm_apply (hv.differentiableAt (by simp)).hasFDerivAt).const_sub w
  erw [a.fderiv] at hs
  intro z
  obtain ⟨⟨p,q⟩,h⟩ := hs z
  refine ⟨q - fderiv ℝ v x p,-p,?_⟩
  rw [b.fderiv,← h]
  simp

private lemma section_exists (P : M → Submodule ℝ A) (h : TangentImage S f P) :
    ∃ s, ∀ x, ∃ C : Sheet S f s x, range (fderiv ℝ C.g (C.c x).val) = ↑(P x) := by
  have := S.topologicalManifold.secondCountable
  let e : A ≃L[ℝ] ModelData.Euclidean (m+m) := PiLp.continuousLinearEquiv 2 ℝ _
  let s := fun (w : ModelData.Euclidean (m+m)) (x : M) => e.symm w - (P x).starProjection (e.symm w)
  suffices H : ∀ᵐ w ∂volume, ∀ x ∈ (univ : Set M),
      ∃ C : Sheet S f (s w) x, range (fderiv ℝ C.g (C.c x).val) = ↑(P x) by
    obtain ⟨w,hw⟩ := H.exists
    exact ⟨s w,fun x => hw x trivial⟩
  apply patch (HereditarilyLindelofSpace.isLindelof _)
  intro x _
  obtain ⟨c,hc,hx,g,hg,hi,he⟩ := h x
  let D := fderiv ℝ g
  have hd : ∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ D z :=
    hg.mono fun _ hz => hz.fderiv_right (by simp)
  have inj : ∀ᶠ z in 𝓝 (c x).val, Function.Injective (D z) := by
    obtain ⟨L,hl⟩ := (D (c x).val).toLinearMap.exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hi)
    let R := L.toContinuousLinearMap
    have inv : (R.comp (D (c x).val)).IsInvertible := by
      refine ⟨ContinuousLinearEquiv.refl ℝ _,?_⟩
      ext v : 1
      exact (LinearMap.congr_fun hl v).symm
    have ct : ContinuousAt (fun z => R.comp (D z)) (c x).val :=
      ((contDiffAt_const (c := R)).clm_comp hd.self_of_nhds).continuousAt
    filter_upwards [ct.eventually
      (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem inv)] with z hz
    exact fun _ _ eq => hz.injective (congrArg R eq)
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (hg.and (hd.and inj))
  have ct : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  let G := fun p : B => D p.1 p.2
  have sm (p : B) (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ G p :=
    ((hU hp).2.1.comp p contDiffAt_fst).clm_apply contDiffAt_snd
  refine ⟨_,inter_mem (c.open_source.mem_nhds hx)
    (inter_mem he.eventually_nhds (ct.preimage_mem_nhds (ho.mem_nhds hu))),?_⟩
  filter_upwards [sard (ho.preimage (continuous_fst (Y := E))) (e ∘ G)
    (fun p hp => e.contDiff.contDiffAt.comp p (sm p hp))] with w hw y hy
  obtain ⟨hyc,hey,hyU⟩ := hy
  let z := (c y).val
  have ed : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ D t :=
    (ho.eventually_mem hyU).mono fun _ ht => (hU ht).2.1
  obtain ⟨v,hv,pr⟩ := projection D z ed (hU hyU).2.2 (e.symm w)
  let H := fun t => e.symm w - D t (v t)
  have eq : ∀ᶠ p in 𝓝 y, g (c p).val = f p ∧ H (c p).val = s w p ∧
      ∀ u, ⟪D (c p).val u,s w p⟫ = 0 := by
    have cy : ContinuousAt (fun p => (c p).val) y :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hyc)
    filter_upwards [hey,cy.eventually pr] with p hp hpr
    refine ⟨hp.1,by simp only [s,H,hpr _ hp.2],fun u => ?_⟩
    rw [real_inner_comm]
    apply Submodule.starProjection_inner_eq_zero
    change _ ∈ (P p : Set A)
    rw [← hp.2]
    exact mem_range_self _
  refine ⟨⟨c,hc,hyc,g,H,?_,eq,(hU hyU).2.2,?_⟩,hey.self_of_nhds.2⟩
  · filter_upwards [ho.eventually_mem hyU,hv] with t ht hvt
    exact ⟨(hU ht).1,contDiffAt_const.sub ((hU ht).2.1.clm_apply hvt)⟩
  intro zero
  apply vertical D v z _ ed.self_of_nhds hv.self_of_nhds
  have h0 : e.symm w = G (z,v z) := sub_eq_zero.mp (eq.self_of_nhds.2.1.trans zero)
  have sur := hw (z,v z) hyU (by simp [Function.comp_apply,← h0])
  rw [fderiv_comp _ e.differentiable.differentiableAt
    ((sm (z,v z) hyU).differentiableAt (by simp))] at sur
  intro b
  obtain ⟨p,hp⟩ := sur (e b)
  exact ⟨p,e.injective (by rw [e.fderiv] at hp; exact hp)⟩

open ParametricTransversality CountData
private lemma constantSmooth {n k : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (Q : Manifold n .euclidean X) (T : Manifold k .euclidean Y) (b : Y) :
    IsSmooth Q T (fun _ => b) := by
  intro x
  refine ⟨continuousAt_const,?_⟩
  intro c _ d _ _ _
  exact ⟨univ,isOpen_univ,trivial,fun _ => (d b).val,contDiffOn_const,EventuallyEq.rfl⟩

private lemma point {n : ℕ} {Y : Type u} [TopologicalSpace Y]
    (T : Manifold n .euclidean Y) (b : Y) :
    ∃ R : Manifold 0 .euclidean ({b} : Set Y), IsSmoothEmbedding R T Subtype.val := by
  have := T.topologicalManifold.hausdorff
  have := T.topologicalManifold.secondCountable
  let e : ModelData.ModelChart 0 .euclidean ({b} : Set Y) :=
    ((Homeomorph.homeomorphOfUnique _ (ModelData.Euclidean 0)).trans
      (Homeomorph.Set.univ _).symm).toOpenPartialHomeomorph
  obtain ⟨R,hr⟩ := BoundaryInverse.smoothManifold_of_globalChart e rfl
  have sm : IsSmooth R T Subtype.val := by
    rw [show (Subtype.val : ({b} : Set Y) → Y) = fun _ => b from funext fun x => x.property]
    exact constantSmooth R T b
  refine ⟨R,sm,Subtype.val_injective,?_,IsEmbedding.subtypeVal.toHomeomorph,fun _ => rfl⟩
  intro p
  obtain ⟨d,hd,hp⟩ := T.smoothStructure.property.1.1 p.val
  apply (MapClasses.chart_invariants R T Subtype.val
    (manifoldContDiff_of_le (⊤ : ℕ∞) 1 _ _ _ (by simp) sm) p e d hr hd (mem_univ _) hp).2.1.mpr
  exact fun _ _ _ => Subsingleton.elim _ _

/-- Compare with a nonzero constant in a universe lift of the Euclidean target. -/
private lemma countZero (inv : Differential.countInvarianceType.{u})
    {n : ℕ} (hn : 0 < n) {X : Type u} [TopologicalSpace X]
    (Q : Manifold n .euclidean X) [CompactSpace X] (F : X → ModelData.Euclidean n)
    (sm : ∀ x, ∃ c ∈ Q.smoothStructure.val, x ∈ c.source ∧
      ∃ G : ModelData.Euclidean n → ModelData.Euclidean n,
        (∀ᶠ y in 𝓝 (c x).val, ContDiffAt ℝ ∞ G y) ∧
        (fun y => G (c y).val) =ᶠ[𝓝 x] F)
    (reg : ∀ x, F x = 0 → ∃ c ∈ Q.smoothStructure.val, x ∈ c.source ∧
      ∃ G : ModelData.Euclidean n → ModelData.Euclidean n,
        (fun y => G (c y).val) =ᶠ[𝓝 x] F ∧ ContDiffAt ℝ ∞ G (c x).val ∧
        Function.Surjective (fderiv ℝ G (c x).val)) :
    {x | F x = 0}.Finite ∧ ({x | F x = 0}.ncard : ZMod 2) = 0 := by
  let d := liftedEuclideanChart.{u} n
  obtain ⟨T,hd⟩ := BoundaryInverse.smoothManifold_of_globalChart d rfl
  let b : ULift.{u} (ModelData.Euclidean n) := ULift.up 0
  obtain ⟨R,he⟩ := point T b
  let f := fun x => ULift.up.{u} (F x)
  have hf : IsSmooth Q T f := by
    intro x
    obtain ⟨c,hc,hx,G,hg,eq⟩ := sm x
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hg
    have ct : ContinuousAt (fun y => (c y).val) x :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
    have cf : ContinuousAt F x :=
      ((hg.self_of_nhds.continuousAt.comp (f := fun y => (c y).val) ct)).congr eq
    apply (manifoldContDiffAt_iff_oneChart (⊤ : ℕ∞) _ _
      Q.smoothStructure.property.1 T.smoothStructure.property.1 f x).mpr
    exact ⟨Homeomorph.ulift.symm.continuous.continuousAt.comp cf,c,hc,d,hd,hx,mem_univ _,
      U,ho,hu,G,fun z h => (show ContDiffAt ℝ ∞ G z from hU h).contDiffWithinAt,eq⟩
  have tr : IsTransverse Q T R f := by
    intro x hx
    obtain ⟨c,hc,hp,G,eq,hg,sur⟩ := reg x (congrArg ULift.down (show f x = b from hx))
    obtain ⟨r,hr,hy⟩ := R.smoothStructure.property.1.1 ⟨f x,hx⟩
    have test := (DTransversality.chartTest Q T R f hf he x hx c d r hc hd hr hp
      (mem_univ _) hy).1
    have der : FiniteRegularityData.chartDerivative c d f x = fderiv ℝ G (c x).val :=
      FiniteRegularity.coordinateDerivative_eq c _ x hp _ ⟨G,
        (hg.differentiableAt (by simp)).hasFDerivAt,eq⟩
    apply (test.mpr ?_) hx
    rw [der,LinearMap.range_eq_top.mpr sur,top_sup_eq]
  have dim : 0+n=n := Nat.zero_add _
  obtain ⟨fin,compare,_⟩ := inv Q T R ⟨inferInstance,intrinsicBoundary_euclidean Q⟩ dim
    isClosed_singleton (intrinsicBoundary_euclidean T) (intrinsicBoundary_euclidean R) he
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨w,hw⟩ := exists_ne (0 : ModelData.Euclidean n)
  let g : X → ULift.{u} (ModelData.Euclidean n) := fun _ => ULift.up w
  have hg := constantSmooth Q T (ULift.up.{u} w)
  have tg : IsTransverse Q T R g := fun _ h => False.elim
    (hw (congrArg ULift.down (show ULift.up.{u} w = b from h)))
  let H := fun p : unitInterval × X => ULift.up.{u}
    ((1-p.1.val) • F p.2 + p.1.val • w)
  have cf : Continuous F := Homeomorph.ulift.continuous.comp
    (show Continuous f from continuous_iff_continuousAt.mpr fun x => (hf x).1)
  have ch : Continuous H := Homeomorph.ulift.symm.continuous.comp
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst) |>.smul
      (cf.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).smul continuous_const))
  have h := (compare f g ⟨dim,he,hf,tr,fin f hf tr⟩ ⟨dim,he,hg,tg,fin g hg tg⟩ H ch
    (by intro x; simp [H,f]) (by intro x; simp [H,g])).1
  have eq : f ⁻¹' {b} = {x | F x = 0} := by ext; simp [f,b]
  have emp : g ⁻¹' {b} = ∅ := by ext; simp [g,b,hw]
  refine ⟨eq ▸ fin f hf tr,?_⟩
  unfold modTwoCountValue at h
  simpa only [← Set.ncard_eq_toFinset_card,eq,emp,ncard_empty,Nat.cast_zero] using h

private lemma product (hs : IsBoundaryless S) :
    ∃ Q : Manifold (m+m) .euclidean (M × M), ∃ L : B ≃L[ℝ] ModelData.Euclidean (m+m),
    ∀ c ∈ S.smoothStructure.val, ∀ d ∈ S.smoothStructure.val,
    ∃ e ∈ Q.smoothStructure.val, ∀ p : M × M, p.1 ∈ c.source → p.2 ∈ d.source →
      p ∈ e.source ∧ (e p).val = L ((c p.1).val,(d p.2).val) := by
  have := S.topologicalManifold.hausdorff
  have := S.topologicalManifold.secondCountable
  have hA := euclideanInteriorAtlas_isContDiffAtlas S hs
  let T : Manifold m .euclidean M := {
    topologicalManifold := ⟨inferInstance,inferInstance,_,hA.1⟩
    smoothStructure := ⟨_,maximalExtension_isMaximal hA⟩ }
  obtain ⟨C⟩ := exists_euclidean_productCoordinates m m
  obtain ⟨Q,_,hq⟩ := exists_product_smoothManifold T T C
  refine ⟨Q,C.linearEquiv,?_⟩
  intro c hc d hd
  have atc : euclideanInteriorChart c ∈ T.smoothStructure.val :=
    subset_maximalExtension hA ⟨c,hc,rfl⟩
  have atd : euclideanInteriorChart d ∈ T.smoothStructure.val :=
    subset_maximalExtension hA ⟨d,hd,rfl⟩
  refine ⟨productChart C (euclideanInteriorChart c) (euclideanInteriorChart d),?_,?_⟩
  · rw [hq]
    exact subset_maximalExtension (productAtlas_isContDiffAtlas C _ _ _
      T.smoothStructure.property.1 T.smoothStructure.property.1) ⟨_,atc,_,atd,rfl⟩
  intro p hp hq'
  refine ⟨?_,rfl⟩
  rw [productChart_source,euclideanInteriorChart_source,euclideanInteriorChart_source]
  exact ⟨⟨hp,chart_interior_of_boundary_empty S hs hc hp⟩,
    hq',chart_interior_of_boundary_empty S hs hd hq'⟩

private lemma differenceCount (inv : Differential.countInvarianceType.{u})
    (hm : 2 ≤ m) (hs : IsClosedManifold S) (C : ∀ x, Sheet S f s x)
    (t : ℝ) (reg : ∀ p, difference f s t p = 0 → Regular S (difference f s t) p) :
    {p | difference f s t p = 0}.Finite ∧
      ({p | difference f s t p = 0}.ncard : ZMod 2) = 0 := by
  have := hs.1
  obtain ⟨Q,L,H⟩ := product hs.2
  let R : A ≃L[ℝ] ModelData.Euclidean (m+m) := PiLp.continuousLinearEquiv 2 ℝ _
  let F := R ∘ difference f s t
  have eq : {p | difference f s t p = 0} = {p | F p = 0} := by ext; simp [F]
  rw [eq]
  apply countZero inv (by omega : 0 < m+m) Q F
  · rintro ⟨x,y⟩
    let c := C x
    let d := C y
    obtain ⟨e,he,h⟩ := H c.c c.chart d.c d.chart
    let G := fun z : B => c.g z.1 - d.g z.2 - t • d.h z.2
    obtain ⟨hp,ep⟩ := h (x,y) c.mem d.mem
    refine ⟨e,he,hp,R ∘ G ∘ L.symm,?_,?_⟩
    · rw [ep]
      have a : ∀ᶠ z in 𝓝 (L ((c.c x).val,(d.c y).val)),
          ContDiffAt ℝ ∞ G (L.symm z) := by
        have ht := L.symm.continuous.tendsto (L ((c.c x).val,(d.c y).val))
        rw [L.symm_apply_apply] at ht
        filter_upwards [(continuous_fst.continuousAt.tendsto.comp ht).eventually c.smooth,
          (continuous_snd.continuousAt.tendsto.comp ht).eventually d.smooth] with z hz hw
        exact ((hz.1.comp (L.symm z) contDiffAt_fst).sub (hw.1.comp (L.symm z) contDiffAt_snd)).sub
          ((contDiffAt_const (c := t)).smul (hw.2.comp (L.symm z) contDiffAt_snd))
      exact a.mono fun z hz => R.contDiff.contDiffAt.comp z
        (hz.comp z L.symm.contDiff.contDiffAt)
    filter_upwards [(continuous_fst.tendsto (x,y)).eventually
        ((c.c.open_source.eventually_mem c.mem).and c.expr),
      (continuous_snd.tendsto (x,y)).eventually
        ((d.c.open_source.eventually_mem d.mem).and d.expr)] with p a b
    simp only [F,Function.comp_apply,(h p a.1 b.1).2,L.symm_apply_apply,G,
      a.2.1,b.2.1,b.2.2.1,difference]
  intro p hz
  obtain ⟨c,hc,hx,d,hd,hy,G,eg,sm,sur⟩ := reg p (by simpa [F] using hz)
  obtain ⟨e,he,h⟩ := H c hc d hd
  obtain ⟨hp,ep⟩ := h p hx hy
  refine ⟨e,he,hp,R ∘ G ∘ L.symm,?_,?_⟩
  · filter_upwards [(continuous_fst.tendsto p).eventually (c.open_source.eventually_mem hx),
      (continuous_snd.tendsto p).eventually (d.open_source.eventually_mem hy),eg]
      with q a b egq
    simp only [Function.comp_apply,(h q a b).2,L.symm_apply_apply,F,egq]
  rw [ep]
  let z := ((c p.1).val,(d p.2).val)
  have k : ContDiffAt ℝ ∞ G (L.symm (L z)) := by rwa [L.symm_apply_apply]
  refine ⟨R.contDiff.contDiffAt.comp _ (k.comp _ L.symm.contDiff.contDiffAt),?_⟩
  have der := R.hasFDerivAt.comp (L z)
    (((k.differentiableAt (by simp)).hasFDerivAt).comp (L z) L.symm.hasFDerivAt)
  rw [der.fderiv,L.symm_apply_apply]
  exact R.surjective.comp (sur.comp L.symm.surjective)

omit [TopologicalSpace M] in
private lemma pairs_even (fin : (pairs f).Finite) : ((pairs f).ncard : ZMod 2) = 0 := by
  classical
  rw [ncard_eq_toFinset_card _ fin]
  have h : ∑ _p ∈ fin.toFinset, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      exact (neg_eq_iff_add_eq_zero.mp (ZMod.neg_eq_self_mod_two (1 : ZMod 2)))
    · intro p hp _ he
      exact (fin.mem_toFinset.mp hp).1 (congrArg Prod.snd he)
    · intro p hp
      have h := fin.mem_toFinset.mp hp
      exact fin.mem_toFinset.mpr ⟨Ne.symm h.1,h.2.symm⟩
    · intros; rfl
  simpa using h

/-- Split the perturbed zero set into the diagonal and the disjoint inverse branches. -/
private lemma conclude (inv : Differential.countInvarianceType.{u})
    (hm : 2 ≤ m) (hs : IsClosedManifold S) (ht : TripleFree f)
    (P : M → Submodule ℝ A) (hd : ∀ x y, DoublePair f x y → IsCompl (P x) (P y))
    (h : ∀ x, ∃ C : Sheet S f s x, range (fderiv ℝ C.g (C.c x).val) = ↑(P x)) :
    {x | s x = 0}.Finite ∧ Even {x | s x = 0}.ncard := by
  classical
  choose C hc using h
  have cross : ∀ x y, DoublePair f x y → ∀ z, ∃ v w,
      fderiv ℝ (C x).g ((C x).c x).val v -
      fderiv ℝ (C y).g ((C y).c y).val w = z := by
    intro x y xy z
    obtain ⟨a,ha,b,hb,eq⟩ := Submodule.mem_sup.mp
      (show z ∈ P x ⊔ P y by rw [(hd x y xy).sup_eq_top]; trivial)
    obtain ⟨v,hv⟩ := (Set.ext_iff.mp (hc x) a).mpr ha
    obtain ⟨w,hw⟩ := (Set.ext_iff.mp (hc y) b).mpr hb
    exact ⟨v,-w,by rw [map_neg,hv,hw,sub_neg_eq_add,eq]⟩
  obtain ⟨fin,loc⟩ := DifferenceZeros.zeros S f s hm hs ht C cross
  obtain ⟨U,hu,dis,ev⟩ := loc (fun _ => univ) (fun _ => univ_mem)
  obtain ⟨t,unique,exhaust,diag⟩ := ev.exists
  obtain ⟨finiteZ,evenZ⟩ := differenceCount inv hm hs C t (fun p hp => (exhaust p hp).1)
  choose p hp using fun i => (unique i).exists
  let D := fun x : M => (x,x)
  have inj : Function.Injective D := fun _ _ e => congrArg Prod.fst e
  have ip : Function.Injective p := by
    intro i j e
    by_contra ne
    exact disjoint_left.mp (dis ne) (hp i).1 (e.symm ▸ (hp j).1)
  have eq : {q | difference f s t q = 0} = D '' {x | s x = 0} ∪ range p := by
    ext q
    constructor
    · intro hq
      rcases (exhaust q hq).2 with h|⟨i,hi⟩
      · exact Or.inl ⟨q.2,h.2,Prod.ext h.1.symm rfl⟩
      exact Or.inr ⟨i,(unique i).unique (hp i) ⟨hi,hq⟩⟩
    rintro (⟨x,hx,rfl⟩|⟨i,rfl⟩)
    · exact (diag x).mpr hx
    exact (hp i).2
  have dj : Disjoint (D '' {x | s x = 0}) (range p) := by
    apply disjoint_left.mpr
    rintro _ ⟨x,_,rfl⟩ ⟨i,hi⟩
    exact (hu i).2.2 _ (hp i).1 (by rw [hi])
  rw [eq] at finiteZ evenZ
  rw [ncard_union_eq dj (finiteZ.subset subset_union_left) (finiteZ.subset subset_union_right),
    ncard_image_of_injective _ inj,ncard_range_of_injective ip,Nat.card_coe_set_eq,
    Nat.cast_add,pairs_even fin,add_zero] at evenZ
  exact ⟨Set.Finite.of_finite_image (finiteZ.subset subset_union_left) inj.injOn,
    even_iff_two_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp evenZ)⟩

private theorem result (inv : Differential.countInvarianceType.{u}) : parityType.{u} := by
  intro m a M _ S f P hm hs ht h hd
  exact ⟨section_exists P h,fun _ => conclude inv hm hs ht P hd⟩

theorem parity : parityType.{u} :=
  result Differential.countInvariance

end JointTopology.NormalParity
