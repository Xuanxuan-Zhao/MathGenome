import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.ParallelFrames
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.IndexGeometry.GEO12.Support.TensorCalculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped Manifold ContDiff Topology
open Filter Set
namespace IndexGeometry.GEO12.ParallelFrames
open Geometry Forms
set_option maxHeartbeats 800000
variable {M : Manifold} {E : SmoothBundle M ℂ} {U : Set M} {a : M}

theorem globalGerm (hU : IsOpen U) (ha : a ∈ U) {s : Sec E} (hs : E.SectionOn U s) :
    ∃ t : E.Section, ∀ᶠ x in 𝓝 a, t.val x = s x := by
  let := M.model.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (SmoothManifolds.ModelData.ModelSpace M.dim M.kind) M
  obtain ⟨b,hb,hz,_⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed M.model
    (n := ⊤) hU.isClosed_compl (isClosed_singleton (x := a))
    (Set.disjoint_singleton_right.mpr (not_not.mpr ha))
  refine ⟨⟨fun x => (b x : ℂ) • s x, ?_⟩, ?_⟩
  · intro p i x hx
    apply ContMDiffAt.contMDiffWithinAt
    simp only [map_smul, Pi.smul_apply, smul_eq_mul]
    by_cases h : x ∈ U
    · simp only [← Complex.real_smul]
      exact (b.contMDiff x).smul
        ((hs p i).contMDiffAt ((hU.inter (E.opened p)).mem_nhds ⟨h,hx.2⟩))
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hb.filter_mono (nhds_le_nhdsSet (show x ∈ Uᶜ from h))] with y hy
      simp [hy]
  · rw [nhdsSet_singleton] at hz
    filter_upwards [hz] with y hy
    simp [hy]

theorem localCompatible {D : E.Connection} {h : E.Metric}
    (hc : Integration.Compatible D h) (hU : IsOpen U) (ha : a ∈ U)
    {s t : Sec E} (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (L : ℂ →L[ℝ] ℝ) (v : Tangent M a) :
    d (fun x => L (h.h x (s x) (t x))) a v =
      L (h.h a (covD D s a v) (t a)) + L (h.h a (s a) (covD D t a v)) := by
  obtain ⟨S,hS⟩ := globalGerm hU ha hs
  obtain ⟨T,hT⟩ := globalGerm hU ha ht
  obtain ⟨V,hV,hVo,haV⟩ := mem_nhds_iff.mp ((hS.and hT).and (hU.eventually_mem ha))
  have loc (r : E.Section) (u : Sec E) (hu : E.SectionOn U u)
      (he : ∀ x ∈ V, r.val x = u x) : D.D r.val a = D.D u a :=
    D.locality V hVo _ _ (fun p i => (r.property p i).mono
      (fun x hx => ⟨mem_univ x,hx.2⟩))
      (fun p i => (hu p i).mono (fun x hx => ⟨(hV hx.1).2,hx.2⟩)) he a haV
  have he : (fun x => L (h.h x (S.val x) (T.val x))) =ᶠ[𝓝 a]
      (fun x => L (h.h x (s x) (t x))) := by
    filter_upwards [hS,hT] with x hx hy
    simp only [hx,hy]
  have e := hc S T L a v
  unfold d covD at *
  rw [he.mfderiv_eq, loc S s hs (fun _ hx => (hV hx).1.1),
    loc T t ht (fun _ hx => (hV hx).1.2), hS.self_of_nhds, hT.self_of_nhds] at e
  exact e

theorem constantGerm (hU : IsOpen U) (ha : a ∈ U) (f : M → ℝ)
    (hf : ScalarOn M U f) (hz : ∀ x ∈ U, ∀ v, d f x v = 0) :
    ∀ᶠ x in 𝓝 a, f x = f a := by
  let c := extChartAt M.model a
  have ha' : a ∈ c.source := mem_extChartAt_source a
  have hn : c.symm ⁻¹' U ∈ 𝓝 (c a) :=
    (continuousAt_extChartAt_symm (I := M.model) a).preimage_mem_nhds
      (hU.mem_nhds (by change c.symm (c a) ∈ U; rwa [c.left_inv ha']))
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhdsWithin_iff.mp
    (inter_mem (extChartAt_target_mem_nhdsWithin (I := M.model) a) (mem_nhdsWithin_of_mem_nhds hn))
  let S := Metric.ball (c a) r ∩ range M.model
  have hd : ∀ z ∈ S, HasFDerivWithinAt (f ∘ c.symm) (0 : _ →L[ℝ] ℝ) S z := by
    intro z h
    have hu : c.symm z ∈ U := (hs h).2
    have h0 : mfderiv M.model 𝓘(ℝ,ℝ) f (c.symm z) = 0 :=
      ContinuousLinearMap.ext (hz _ hu)
    have h1 := ((hf.contMDiffAt (hU.mem_nhds hu)).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h0] at h1
    have h2 := mdifferentiableWithinAt_extChartAt_symm (I := M.model) (x := a) (hs h).1
    exact (hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp
      (h1.comp_hasMFDerivWithinAt z h2.hasMFDerivWithinAt)).mono inter_subset_right
  have hconv : Convex ℝ S := (convex_ball _ _).inter M.model.convex_range
  have hmem (x : M) : c x ∈ range M.model := ⟨_, rfl⟩
  have hca : ContinuousAt c a := continuousAt_extChartAt a
  filter_upwards [hca.preimage_mem_nhds (Metric.ball_mem_nhds _ hr),
    (isOpen_extChartAt_source a).mem_nhds ha'] with x hx hx'
  have e := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hd
    (C := 0) (fun _ _ => by simp) ⟨Metric.mem_ball_self hr,hmem a⟩ ⟨hx,hmem x⟩
  simpa [Function.comp_apply,c.left_inv hx',c.left_inv ha',sub_eq_zero] using e

theorem metric_zero (h : E.Metric) (x : M) (v : E.fiber x) : h.h x 0 v = 0 := by
  simpa using h.linear x 0 v v

@[instance_reducible] private def fiberCore (h : E.Metric) (x : M) : InnerProductSpace.Core ℂ (E.fiber x) where
  inner u v := h.h x v u
  conj_inner_symm u v := (h.hermitian x u v).symm
  re_inner_nonneg u := by
    by_cases hu : u = 0
    · simp [hu, metric_zero]
    exact (h.positive x u hu).le
  add_left u v w := by
    rw [h.hermitian x (u+v) w,h.add,star_add,← h.hermitian,← h.hermitian]
  smul_left u v r := by
    rw [h.hermitian x (r • u) v,h.linear,star_mul,← h.hermitian,mul_comm]
    rfl
  definite u hu := by
    by_contra hn
    have hp := h.positive x u hn
    rw [hu] at hp
    simp at hp

theorem fiberFrames (h : E.Metric) (x : M) :
    (∃ b : Fin E.rank → E.fiber x, ∀ i j, h.h x (b i) (b j) = if i=j then 1 else 0) ∧
    ∀ b : Fin E.rank → E.fiber x, (∀ i j, h.h x (b i) (b j) = if i=j then 1 else 0) →
      ∃ B : Module.Basis (Fin E.rank) ℂ (E.fiber x), ∀ i, B i = b i := by
  let c := fiberCore h x
  let : NormedAddCommGroup (E.fiber x) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ (E.fiber x) := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℂ (E.fiber x))
  have : FiniteDimensional ℂ (E.fiber x) := (E.coord x x).symm.finiteDimensional
  have hr : Module.finrank ℂ (E.fiber x) = E.rank := by
    rw [(E.coord x x).finrank_eq, Module.finrank_pi, Fintype.card_fin]
  constructor
  · let b := (stdOrthonormalBasis ℂ (E.fiber x)).reindex (finCongr hr)
    refine ⟨b, fun i j => ?_⟩
    change inner ℂ (b j) (b i) = _
    simpa only [eq_comm (a := j)] using (orthonormal_iff_ite.mp b.orthonormal j i)
  · intro b hb
    have ho : Orthonormal ℂ b := orthonormal_iff_ite.mpr fun i j => by
      change h.h x (b j) (b i) = _
      simp only [hb,eq_comm (a := j)]
    have hi := ho.linearIndependent
    refine ⟨Module.Basis.mk hi (hi.span_eq_top_of_card_eq_finrank' (by simp [hr])).ge, ?_⟩
    intro i
    simp

theorem pairingGerm {D : E.Connection} {h : E.Metric}
    (hc : Integration.Compatible D h) (hU : IsOpen U) (ha : a ∈ U)
    {s t : Sec E} (hs : E.SectionOn U s) (ht : E.SectionOn U t)
    (ps : ∀ x ∈ U, ∀ v, covD D s x v = 0)
    (pt : ∀ x ∈ U, ∀ v, covD D t x v = 0) :
    ∀ᶠ x in 𝓝 a, h.h x (s x) (t x) = h.h a (s a) (t a) := by
  have aux (L : ℂ →L[ℝ] ℝ) :
      ∀ᶠ x in 𝓝 a, L (h.h x (s x) (t x)) = L (h.h a (s a) (t a)) := by
    apply constantGerm hU ha (fun x => L (h.h x (s x) (t x)))
    · exact L.contMDiff.comp_contMDiffOn (h.smooth U hU s t hs ht)
    intro x hx v
    rw [localCompatible hc hU hx hs ht,ps x hx,pt x hx,h.hermitian x 0 (s x)]
    simp [metric_zero]
  filter_upwards [aux Complex.reCLM,aux Complex.imCLM] with x h₁ h₂
  exact Complex.ext h₁ h₂

def ParallelExtension (D : E.Connection) (a : M) : Prop :=
  ∀ w : E.fiber a, ∃ (s : Sec E) (V : Set M), IsOpen V ∧ a ∈ V ∧
    E.SectionOn V s ∧ s a = w ∧ ∀ x ∈ V, ∀ v, covD D s x v = 0

theorem framesOfExtension {D : E.Connection} {h : E.Metric}
    (hc : Integration.Compatible D h) (he : ParallelExtension D a) :
    ∃ U : Set M, IsOpen U ∧ a ∈ U ∧
    ∃ s : Fin E.rank → Sec E, (∀ i, E.SectionOn U (s i)) ∧
      ∀ x ∈ U, (∀ i v, covD D (s i) x v = 0) ∧
        (∀ i j, h.h x (s i x) (s j x) = if i=j then 1 else 0) ∧
        (∃ b : Module.Basis (Fin E.rank) ℂ (E.fiber x), ∀ i, b i = s i x) := by
  obtain ⟨b,hb⟩ := (fiberFrames h a).1
  choose s V ho ha hs hi hp using fun i => he (b i)
  let W := ⋂ i, V i
  have hw : IsOpen W := isOpen_iInter_of_finite ho
  have haw : a ∈ W := mem_iInter.mpr ha
  have sm (i) : E.SectionOn W (s i) :=
    fun p k => (hs i p k).mono (fun x hx => ⟨mem_iInter.mp hx.1 i,hx.2⟩)
  have par (i) : ∀ x ∈ W, ∀ v, covD D (s i) x v = 0 :=
    fun x hx => hp i x (mem_iInter.mp hx i)
  have hn : ∀ᶠ x in 𝓝 a, ∀ i j, h.h x (s i x) (s j x) = if i=j then 1 else 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [pairingGerm hc hw haw (sm i) (sm j) (par i) (par j)] with x hx
    rw [hx,hi,hi,hb]
  obtain ⟨U,hU,hu,haU⟩ := mem_nhds_iff.mp ((hw.eventually_mem haw).and hn)
  refine ⟨U,hu,haU,s,fun i p k => (sm i p k).mono (fun x hx => ⟨(hU hx.1).1,hx.2⟩),
    fun x hx => ⟨fun i => par i x (hU hx).1,(hU hx).2,?_⟩⟩
  exact (fiberFrames h x).2 (fun i => s i x) (hU hx).2

section Coordinates

variable (E) (a : M)

def column (j : Fin E.rank) : Sec E :=
  fun x => (E.coord a x).symm (Pi.single j 1)

theorem column_smooth (j : Fin E.rank) : E.SectionOn (E.patch a) (column E a j) :=
  fun b i => (E.transition b a (Pi.single j 1) i).mono (fun _ hx => ⟨hx.2,hx.1⟩)

def assemble (f : Fin E.rank → M → ℂ) : Sec E :=
  fun x => ∑ j, f j x • column E a j x

@[simp] theorem assemble_coord (f : Fin E.rank → M → ℂ) (x : M) (i : Fin E.rank) :
    E.coord a x (assemble E a f x) i = f i x := by
  simp [assemble,column,map_sum,Finset.sum_apply,Pi.single_apply]

variable {E a}

private theorem covSum (D : E.Connection) (ho : IsOpen U) (u : Fin E.rank → Sec E)
    (hu : ∀ i, E.SectionOn U (u i)) (I : Finset (Fin E.rank)) :
    E.SectionOn U (fun x => ∑ i ∈ I, u i x) ∧
    ∀ x ∈ U, ∀ v, covD D (fun y => ∑ i ∈ I, u i y) x v =
      ∑ i ∈ I, covD D (u i) x v := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hz : E.SectionOn U (fun _ => 0) := by
      intro p i
      simp only [map_zero,Pi.zero_apply]
      exact contMDiffOn_const
    refine ⟨hz, fun x hx v => ?_⟩
    have e := D.add U ho _ _ hz hz x hx
    simp only [add_zero] at e
    have ee : covD D (fun _ => 0) x v = covD D (fun _ => 0) x v + covD D (fun _ => 0) x v :=
      DFunLike.congr_fun e v
    exact add_left_cancel (ee.symm.trans (add_zero _).symm)
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    constructor
    · intro p k
      simp only [map_add,Pi.add_apply]
      exact (hu i p k).add (ih.1 p k)
    intro x hx v
    unfold covD
    rw [D.add U ho _ _ (hu i) ih.1 x hx,LinearMap.add_apply]
    exact congrArg (fun w => covD D (u i) x v + w) (ih.2 x hx v)

def coeff (D : E.Connection) (a x : M) (v : Tangent M x) (i j : Fin E.rank) : ℂ :=
  E.coord a x (covD D (column E a j) x v) i

theorem covAssemble (D : E.Connection) (ho : IsOpen U) (hu : U ⊆ E.patch a)
    (f : Fin E.rank → M → ℂ) (hf : ∀ i, ScalarOn M U (f i)) :
    E.SectionOn U (assemble E a f) ∧
    ∀ x ∈ U, ∀ v i, E.coord a x (covD D (assemble E a f) x v) i =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (f i) x v) + ∑ j, f j x * coeff D a x v i j := by
  let u (j : Fin E.rank) : Sec E := fun x => f j x • column E a j x
  have hc (j) : E.SectionOn U (column E a j) :=
    fun p i => (column_smooth E a j p i).mono (fun _ hx => ⟨hu hx.1,hx.2⟩)
  have hs (j) : E.SectionOn U (u j) := by
    intro p k x hx
    simp only [u,map_smul,Pi.smul_apply,smul_eq_mul]
    apply ContMDiffAt.contMDiffWithinAt
    exact ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.contMDiffAt.comp x
      ((hf j).contMDiffAt (ho.mem_nhds hx.1))).clm_apply
      ((hc j p k).contMDiffAt ((ho.inter (E.opened p)).mem_nhds hx))
  obtain ⟨hs',he⟩ := covSum D ho u hs Finset.univ
  refine ⟨hs', fun x hx v i => ?_⟩
  unfold assemble
  rw [he x hx v,map_sum,Finset.sum_apply]
  have hterm (j) : covD D (u j) x v =
      (@id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (f j) x v)) • column E a j x +
      f j x • covD D (column E a j) x v :=
    D.leibniz U ho _ _ (hf j) (hc j) x hx v
  simp only [hterm,map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib]
  simp [column,Pi.single_apply,coeff]

theorem covCoordinates (D : E.Connection) (ho : IsOpen U) (hu : U ⊆ E.patch a)
    (s : Sec E) (hs : E.SectionOn U s) (x : M) (hx : x ∈ U) (v : Tangent M x)
    (i : Fin E.rank) :
    E.coord a x (covD D s x v) i =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (fun y => E.coord a y (s y) i) x v) +
      ∑ j, E.coord a x (s x) j * coeff D a x v i j := by
  let f (j : Fin E.rank) (y : M) := E.coord a y (s y) j
  have he : assemble E a f = s := by
    funext y
    apply (E.coord a y).injective
    funext j
    exact assemble_coord E a f y j
  have e := (covAssemble D ho hu f (fun j => (hs a j).mono
    (fun _ hy => ⟨hy,hu hy⟩))).2 x hx v i
  rwa [he] at e

def entry (D : E.Connection) (a : M) (X : TangentField M) (i j : Fin E.rank)
    (x : M) : ℂ := coeff D a x (X x) i j

theorem columnDerivative (D : E.Connection) (ho : IsOpen U) (hu : U ⊆ E.patch a)
    {X : TangentField M} (hX : VectorFieldOn M U X) (j : Fin E.rank) :
    E.SectionOn U (bundleNabla D X (column E a j)) :=
  D.smooth U ho _ X (fun p i => (column_smooth E a j p i).mono
    (fun _ hx => ⟨hu hx.1,hx.2⟩)) hX

theorem entrySmooth (D : E.Connection) (ho : IsOpen U) (hu : U ⊆ E.patch a)
    {X : TangentField M} (hX : VectorFieldOn M U X) (i j : Fin E.rank) :
    ScalarOn M U (entry D a X i j) :=
  (columnDerivative D ho hu hX j a i).mono (fun _ hx => ⟨hx,hu hx⟩)

theorem flatCoefficients {D : E.Connection} (hd : Flat D) (ho : IsOpen U)
    (hu : U ⊆ E.patch a) {X Y : TangentField M}
    (hX : VectorFieldOn M U X) (hY : VectorFieldOn M U Y)
    (x : M) (hx : x ∈ U) (hb : bracket X Y x = 0) (i j : Fin E.rank) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (entry D a Y i j) x (X x)) +
        ∑ k, entry D a Y k j x * entry D a X i k x =
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (entry D a X i j) x (Y x)) +
        ∑ k, entry D a X k j x * entry D a Y i k x := by
  have e := hd U ho X Y hX hY (column E a j)
    (fun p k => (column_smooth E a j p k).mono (fun _ hy => ⟨hu hy.1,hy.2⟩)) x hx
  have ez : bundleNabla D (bracket X Y) (column E a j) x = 0 := by
    unfold bundleNabla covD
    rw [hb,map_zero]
    rfl
  unfold bundleCurvature at e
  rw [ez,sub_zero,sub_eq_zero] at e
  exact ((covCoordinates D ho hu _ (columnDerivative D ho hu hY j) x hx (X x) i).symm.trans
    (congrArg (fun w => E.coord a x w i) e)).trans
      (covCoordinates D ho hu _ (columnDerivative D ho hu hX j) x hx (Y x) i)

open TensorCalculus Transport.Native

theorem pullDerivative {W : Set (Model M)} (ho : IsOpen U)
    (hu : U ⊆ (extChartAt M.model a).source)
    (hw : MapsTo (extChartAt M.model a) U W)
    {f : Model M → ℂ} (hf : ContDiffOn ℝ ∞ f W) {x : M} (hx : x ∈ U)
    (i : Fin M.dim) :
    @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (f ∘ extChartAt M.model a) x (coordField a i x)) =
    fderivWithin ℝ f W (extChartAt M.model a x) (Pi.single i 1) := by
  have hc : MDifferentiableAt M.model 𝓘(ℝ,Model M) (extChartAt M.model a) x :=
    mdifferentiableAt_extChartAt (by simpa using hu hx)
  have h1 := ((contMDiffOn_iff_contDiffOn.mpr hf) _ (hw hx)).mdifferentiableWithinAt (by simp)
  have h2 := h1.hasMFDerivWithinAt.comp x
    hc.hasMFDerivAt.hasMFDerivWithinAt (show U ⊆ _ from hw)
  rw [(h2.hasMFDerivAt (ho.mem_nhds hx)).mfderiv,ContinuousLinearMap.comp_apply]
  have h : components a x (coordField a i x) = components a a (basis a i) :=
    ((isInvertible_mfderiv_extChartAt (hu hx)).inverse_apply_eq.mp rfl).symm
  rw [coord_basis] at h
  unfold components at h
  rw [h,mfderivWithin_eq_fderivWithin,Pi.basisFun_apply]
  rfl

/-- Flat linear system in relative coordinates. The range can include its boundary. -/
def LocalSystem (n r : ℕ) : Prop :=
  ∀ (R W : Set (Fin n → ℝ)) (p : Fin n → ℝ), IsClosed R → Convex ℝ R → (interior R).Nonempty →
    p ∈ W → W ⊆ R → (∀ z ∈ W, W ∈ 𝓝[R] z) →
    ∀ A : Fin n → Fin r → Fin r → (Fin n → ℝ) → ℂ,
    (∀ i k l, ContDiffOn ℝ ∞ (A i k l) W) →
    (∀ z ∈ W, ∀ i j k l,
      fderivWithin ℝ (A j k l) W z (Pi.single i 1) + ∑ m, A j m l z * A i k m z =
      fderivWithin ℝ (A i k l) W z (Pi.single j 1) + ∑ m, A i m l z * A j k m z) →
    ∀ w : Fin r → ℂ, ∃ (V : Set (Fin n → ℝ)) (f : Fin r → (Fin n → ℝ) → ℂ),
      V ∈ 𝓝[R] p ∧ V ⊆ W ∧ (∀ k, ContDiffOn ℝ ∞ (f k) V) ∧ (∀ k, f k p = w k) ∧
      ∀ z ∈ V, ∀ i k, fderivWithin ℝ (f k) V z (Pi.single i 1) +
        ∑ l, f l z * A i k l z = 0

theorem parallelOfSystem (sys : LocalSystem M.dim E.rank) {D : E.Connection}
    (hd : Flat D) (a : M) : ParallelExtension D a := by
  let c := extChartAt M.model a
  let O := c.source ∩ E.patch a
  have ho : IsOpen O := (isOpen_extChartAt_source a).inter (E.opened a)
  have ha : a ∈ O := ⟨mem_extChartAt_source a,E.covers a⟩
  let W := c.target ∩ c.symm ⁻¹' O
  have hW : MapsTo c O W := by
    intro x hx
    exact ⟨c.map_source hx.1,show c.symm (c x) ∈ O by rwa [c.left_inv hx.1]⟩
  have hr : W ⊆ range M.model := by
    intro z hz
    rw [← c.right_inv hz.1]
    exact ⟨_,rfl⟩
  have hn : ∀ z ∈ W, W ∈ 𝓝[range M.model] z := by
    intro z hz
    exact inter_mem (extChartAt_target_mem_nhdsWithin_of_mem hz.1)
      (mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm'' hz.1).preimage_mem_nhds
        (ho.mem_nhds hz.2)))
  have hv (i) : VectorFieldOn M O (coordField a i) :=
    (extend_smooth a (basis a i)).mono inter_subset_left
  let A := fun i k l => entry D a (coordField a i) k l ∘ c.symm
  have hs (i k l) : ContDiffOn ℝ ∞ (A i k l) W := by
    apply contMDiffOn_iff_contDiffOn.mp
    exact (entrySmooth D ho (show O ⊆ E.patch a from inter_subset_right) (hv i) k l).comp
      ((contMDiffOn_extChartAt_symm a).mono inter_subset_left) (fun _ hz => hz.2)
  have he (x : M) (hx : x ∈ O) (i j k l) :
      fderivWithin ℝ (A j k l) W (c x) (Pi.single i 1) =
      @id ℂ (mfderiv M.model 𝓘(ℝ,ℂ) (entry D a (coordField a j) k l) x (coordField a i x)) := by
    rw [← pullDerivative ho (show O ⊆ c.source from inter_subset_left) hW (hs j k l) hx i]
    have ee : A j k l ∘ c =ᶠ[𝓝 x] entry D a (coordField a j) k l := by
      filter_upwards [ho.mem_nhds hx] with y hy
      simp only [A, Function.comp_apply, c.left_inv hy.1]
    rw [ee.mfderiv_eq]
    rfl
  have hmc (z) (hz : z ∈ W) (i j k l) :
      fderivWithin ℝ (A j k l) W z (Pi.single i 1) + ∑ m, A j m l z * A i k m z =
      fderivWithin ℝ (A i k l) W z (Pi.single j 1) + ∑ m, A i m l z * A j k m z := by
    have hx : c.symm z ∈ O := hz.2
    have e := he (c.symm z) hx
    rw [c.right_inv hz.1] at e
    rw [e,e]
    exact flatCoefficients hd ho (show O ⊆ E.patch a from inter_subset_right)
      (hv i) (hv j) _ hx (bracket_extend a _ _ _ hx.1) k l
  intro w
  obtain ⟨V,f,hnV,hVW,hf,hi,hp⟩ := sys _ W _ M.model.isClosed_range M.model.convex_range
    M.model.nonempty_interior (hW ha) hr hn A hs hmc (E.coord a a w)
  obtain ⟨B,hB,hbo,hab⟩ := mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha)
    (extChartAt_preimage_mem_nhds_of_mem_nhdsWithin ha.1 hnV))
  let g := fun k => f k ∘ c
  have hBV : MapsTo c B V := fun _ hx => (hB hx).2
  have hBc : B ⊆ c.source := fun _ hx => (hB hx).1.1
  have hg (k) : ScalarOn M B (g k) := (contMDiffOn_iff_contDiffOn.mpr (hf k)).comp
    (fun y hy => (contMDiffAt_extChartAt' (by simpa [c] using hBc hy)).contMDiffWithinAt) hBV
  obtain ⟨sm,eq⟩ := covAssemble D hbo (show B ⊆ E.patch a from fun _ hx => (hB hx).1.2) g hg
  refine ⟨assemble E a g,B,hbo,hab,sm,?_,?_⟩
  · apply (E.coord a a).injective
    funext k
    rw [assemble_coord]
    exact hi k
  intro x hx v
  have hz (i) : covD D (assemble E a g) x (coordField a i x) = 0 := by
    apply (E.coord a x).injective
    funext k
    rw [eq x hx, map_zero,Pi.zero_apply]
    have e := hp (c x) (hBV hx) i k
    simp only [A,Function.comp_apply,c.left_inv (hBc hx)] at e
    unfold g
    rw [pullDerivative hbo hBc hBV (hf k) hx i]
    exact e
  unfold covD at *
  rw [← coframe_span (hBc hx) v,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_smul, hz]
  exact smul_zero _

end Coordinates

theorem systemRegularity {n r : ℕ} {V : Set (Fin n → ℝ)}
    {A : Fin n → Fin r → Fin r → (Fin n → ℝ) → ℂ}
    {f : Fin r → (Fin n → ℝ) → ℂ}
    (ha : ∀ i k l, ContDiffOn ℝ ∞ (A i k l) V)
    (hf : ∀ k, DifferentiableOn ℝ (f k) V)
    (he : ∀ z ∈ V, ∀ i k, fderivWithin ℝ (f k) V z (Pi.single i 1) +
      ∑ l, f l z * A i k l z = 0) :
    ∀ k, ContDiffOn ℝ ∞ (f k) V := by
  suffices ∀ d : ℕ, ∀ k, ContDiffOn ℝ d (f k) V from
    fun k => contDiffOn_infty.mpr (fun d => this d k)
  intro d
  induction d with
  | zero => exact fun k => contDiffOn_zero.mpr (hf k).continuousOn
  | succ d ih =>
    intro k
    rw [Nat.cast_succ]
    refine contDiffOn_succ_of_fderiv_apply (hf k) (by simp) (fun y => ?_)
    have h : ContDiffOn ℝ d
        (fun z => ∑ i : Fin n, y i • (-(∑ l, f l z * A i k l z))) V :=
      ContDiffOn.sum fun i _ => (contDiffOn_const (c := y i)).smul
        (ContDiffOn.sum (s := Finset.univ) fun l _ => (ih l).mul (contDiffOn_infty.mp (ha i k l) d)).neg
    apply h.congr
    intro z hz
    have hy : (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) = y := by
      simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr y
    calc
      _ = (fderivWithin ℝ (f k) V z) (∑ i : Fin n, y i • Pi.single i (1 : ℝ)) := by rw [hy]
      _ = _ := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [map_smul, eq_neg_of_add_eq_zero_left (he z hz i k)]

theorem framesOfSystems (systems : ∀ n r, LocalSystem n r) :
    Specs.IndexGeometry.GEO12.ParallelFrames.parallelFrames := by
  intro M E D h hd hc a
  exact framesOfExtension hc (parallelOfSystem (systems _ _) hd a)

open scoped NNReal
open Metric
section Radial
variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "J" => Icc (0:ℝ) 1
local notation "Op" => X →L[ℝ] Y →L[ℝ] Y
set_option maxHeartbeats 1000000

def ray (p x : X) (t : ℝ) := p + t • (x-p)

lemma rayD (p x : X) (t : ℝ) : HasDerivWithinAt (ray p x) (x-p) J t := by
  unfold ray
  simpa only [ray,one_smul] using (((hasDerivAt_id' t).smul_const (x-p)).const_add p).hasDerivWithinAt (s := J)

variable {V : Set X} {p : X} {B : X → X →L[ℝ] Y →L[ℝ] Y} 

def Sol (B : X → Op) (p x : X) (w : Y) (u : ℝ → Y) : Prop :=
  u 0 = w ∧ ∀ t ∈ J, HasDerivWithinAt u (B (ray p x t) (x-p) (u t)) J t

lemma radialExistence [CompleteSpace Y] (hc : Convex ℝ V) (hp : p ∈ V)
    (hb : ContinuousOn B V) (small : ∀ z ∈ V, ∀ x ∈ V, ‖B z (x-p)‖ ≤ 1/2)
    (x : X) (hx : x ∈ V) (w : Y) : ∃ u : ℝ → Y, Sol B p x w u := by
  let a : ℝ≥0 := ‖w‖₊
  have h : IsPicardLindelof (fun t y => B (ray p x t) (x-p) y)
      (⟨0,by simp⟩ : Icc (0:ℝ) 1) w a 0 a 1 := by
    constructor
    · intro t ht
      apply LipschitzWith.lipschitzOnWith
      apply ContinuousLinearMap.lipschitzWith_of_opNorm_le
      push_cast
      exact (small _ (hc.add_smul_sub_mem hp hx ht) x hx).trans (by norm_num)
    · intro y _
      exact ((hb.comp (fun t _ => (rayD p x t).continuousWithinAt)
        (fun t ht => hc.add_smul_sub_mem hp hx ht)).clm_apply
          continuousOn_const).clm_apply continuousOn_const
    · intro t ht y hy
      have hy' := mem_closedBall.mp hy
      rw [dist_eq_norm] at hy'
      have e := (B (ray p x t) (x-p)).le_of_opNorm_le
        (small _ (hc.add_smul_sub_mem hp hx ht) x hx) y
      change ‖B _ _ y‖ ≤ ‖w‖
      change ‖y-w‖ ≤ ‖w‖ at hy'
      linarith [norm_le_norm_sub_add y w]
    · simp
  exact h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

lemma stability {e e' : ℝ → Y} {δ : ℝ}
    (he : e 0 = 0) (hd : ∀ t ∈ J, HasDerivWithinAt e (e' t) J t)
    (hb : ∀ t ∈ J, ‖e' t‖ ≤ ‖e t‖ / 2 + δ) : ‖e 1‖ ≤ 2 * δ := by
  have hc : ContinuousOn e J := fun t ht => (hd t ht).continuousWithinAt
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hc.norm
  have h := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd (C := ‖e z‖ / 2 + δ) (fun t ht => (hb t ht).trans
      (by linarith [show ‖e t‖ ≤ ‖e z‖ from hm ht])) (left_mem_Icc.mpr zero_le_one) hz
  rw [he,sub_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg hz.1] at h
  have hn : 0 ≤ ‖e z‖ / 2 + δ := (norm_nonneg _).trans (hb z hz)
  linarith [mul_le_of_le_one_right hn hz.2, show ‖e 1‖ ≤ ‖e z‖ from hm (by simp : (1:ℝ) ∈ J)]

lemma uniformTaylor {G : ℝ → X → Y} {L : ℝ → X → X →L[ℝ] Y}
    (hv : IsCompact V) (hc : Convex ℝ V)
    (hg : ∀ t ∈ J, ∀ y ∈ V, HasFDerivWithinAt (G t) (L t y) V y)
    (hl : ContinuousOn (fun q : ℝ × X => L q.1 q.2) (J ×ˢ V))
    {x : X} (hx : x ∈ V) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ y in 𝓝[V] x, ∀ t ∈ J,
      ‖G t y - G t x - L t x (y-x)‖ ≤ ε * ‖y-x‖ := by
  obtain ⟨δ,hδ,h⟩ := uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hv).uniformContinuousOn_of_continuous hl) ε he
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hδ)]
    with y hy hyd
  intro t ht
  apply (hc.inter (convex_ball x δ)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := L t) (fun z hz => (hg t ht z hz.1).mono inter_subset_left)
    _ ⟨hx,mem_ball_self hδ⟩ ⟨hy,hyd⟩
  intro z hz
  rw [← dist_eq_norm]
  exact (h (t,z) ⟨ht,hz.1⟩ (t,x) ⟨ht,hx⟩ (by simpa [Prod.dist_eq] using mem_ball.mp hz.2)).le

variable {DB : X → X →L[ℝ] X →L[ℝ] Y →L[ℝ] Y}

def IntegrableField (B : X → Op) (DB : X → X →L[ℝ] Op) (V : Set X) :=
  ∀ z ∈ V, ∀ u v w, DB z u v w + B z v (B z u w) = DB z v u w + B z u (B z v w)
set_option backward.isDefEq.respectTransparency false

theorem endpoint [FiniteDimensional ℝ X] (hv : IsCompact V) (hc : Convex ℝ V) (hp : p ∈ V)
    (hb : ContinuousOn B V) (hd : ∀ z ∈ V, HasFDerivWithinAt B (DB z) V z)
    (hdb : ContinuousOn DB V) (flat : IntegrableField B DB V)
    (small : ∀ z ∈ V, ∀ x ∈ V, ‖B z (x-p)‖ ≤ 1/2)
    {w : Y} {u : X → ℝ → Y} (hu : ∀ x ∈ V, Sol B p x w (u x))
    {x : X} (hx : x ∈ V) :
    HasFDerivWithinAt (fun y => u y 1) ((B x).flip (u x 1)) V x := by
  let R := fun t y => B (ray p y t)
  let T := fun t => t • (R t x).flip (u x t)
  let Z := fun t y => u x t + T t (y-x)
  let G := fun t y => R t y (y-p) (Z t y)
  let L := fun t y => (R t y (y-p)).comp (T t) +
    (R t y + (t • DB (ray p y t)).flip (y-p)).flip (Z t y)
  have hr (t) (ht : t ∈ J) (y) (hy : y ∈ V) : ray p y t ∈ V :=
    hc.add_smul_sub_mem hp hy ht
  have hg (t) (ht : t ∈ J) (y) (hy : y ∈ V) : HasFDerivWithinAt (G t) (L t y) V y := by
    have hi := (hasFDerivAt_id (𝕜 := ℝ) y).hasFDerivWithinAt (s := V)
    have hR : HasFDerivWithinAt (R t) (t • DB (ray p y t)) V y := by
      have e := (hd _ (hr t ht y hy)).comp (g := B) y
        (((hi.sub_const p).const_smul t).const_add p) (fun z hz => hr t ht z hz)
      convert e using 1
      · rfl
      ext v
      simp
    have hZ : HasFDerivWithinAt (Z t) (T t) V y := by
      simpa only [ContinuousLinearMap.comp_id] using!
        (((T t).hasFDerivAt.comp_hasFDerivWithinAt y (hi.sub_const x)).const_add (u x t))
    simpa only [ContinuousLinearMap.comp_id,id_eq] using! (hR.clm_apply (hi.sub_const p)).clm_apply hZ
  have hl : ContinuousOn (fun q : ℝ × X => L q.1 q.2) (J ×ˢ V) := by
    have hu' : ContinuousOn (u x) J := fun t ht => ((hu x hx).2 t ht).continuousWithinAt
    have h1 : ContinuousOn (fun q : ℝ × X => ray p q.2 q.1) (J ×ˢ V) := by unfold ray; fun_prop
    have h2 : ContinuousOn (fun q : ℝ × X => ray p x q.1) (J ×ˢ V) := by unfold ray; fun_prop
    have h3 := hb.comp h1 (fun _ h => hr _ h.1 _ h.2)
    have h4 := hdb.comp h1 (fun _ h => hr _ h.1 _ h.2)
    have h5 := hb.comp h2 (fun _ h => hr _ h.1 _ hx)
    have h6 := hu'.comp (continuousOn_fst (s := J ×ˢ V)) (fun _ h => h.1)
    simp only [Function.comp_def] at h3 h4 h5 h6
    apply continuousOn_clm_apply.mpr
    intro v
    simp only [L,Z,T,R,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,smul_apply]
    repeat' first | exact h3 | exact h4 | exact h5 | exact h6 | exact continuousOn_const | exact continuousOn_fst | exact continuousOn_snd | apply ContinuousOn.add | apply ContinuousOn.sub | apply ContinuousOn.smul | apply ContinuousOn.clm_apply
  have hZ (y : X) (t) (ht : t ∈ J) :
      HasDerivWithinAt (fun s => Z s y) (G t x + L t x (y-x)) J t := by
    have hR := (hd _ (hr t ht x hx)).comp_hasDerivWithinAt (l := B) t (rayD p x t) (fun _ h => hr _ h x hx)
    have H := (hu x hx).2 t ht
    have e := H.add ((hasDerivAt_id' t).hasDerivWithinAt.smul
      ((hR.clm_apply (hasDerivWithinAt_const t J (y-x))).clm_apply H))
    convert e using 1
    · rfl
    simp only [G,L,Z,T,R,add_apply,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply,smul_apply,sub_self,map_zero,add_zero,zero_apply,smul_zero,
      map_add,map_smul,Function.comp_apply,one_smul]
    rw [flat _ (hr t ht x hx) (x-p) (y-x)]
    simp only [smul_add]
    abel
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε he
  filter_upwards [self_mem_nhdsWithin,uniformTaylor hv hc hg hl hx (half_pos he)] with y hy h
  let e := fun t => u y t - Z t y
  let e' := fun t => R t y (y-p) (u y t) - (G t x + L t x (y-x))
  have he0 : e 0 = 0 := by simp [e,Z,T,(hu x hx).1,(hu y hy).1]
  have he' (t) (ht : t ∈ J) : HasDerivWithinAt e (e' t) J t :=
    ((hu y hy).2 t ht).sub (hZ y t ht)
  have bound (t) (ht : t ∈ J) : ‖e' t‖ ≤ ‖e t‖ / 2 + ε/2 * ‖y-x‖ := by
    have eq : e' t = R t y (y-p) (e t) + (G t y - G t x - L t x (y-x)) := by
      simp only [e',e,G,map_sub]
      abel
    rw [eq]
    refine (norm_add_le _ _).trans (add_le_add ?_ (h t ht))
    rw [div_eq_inv_mul]
    exact (R t y (y-p)).le_of_opNorm_le (by simpa using small _ (hr t ht y hy) y hy) _
  have hst := stability he0 he' bound
  rw [← mul_assoc, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hst
  simpa [e,Z,T,R,ray,sub_add_eq_sub_sub] using hst

theorem localSolution [FiniteDimensional ℝ X] [CompleteSpace Y]
    {R : Set X} (hr : IsClosed R) (hc : Convex ℝ R) (hi : (interior R).Nonempty)
    (hp : p ∈ V) (hs : V ⊆ R) (hn : ∀ z ∈ V, V ∈ 𝓝[R] z)
    (hb : ContinuousOn B V) (hd : ∀ z ∈ V, HasFDerivWithinAt B (DB z) V z)
    (hdb : ContinuousOn DB V) (flat : IntegrableField B DB V) (w : Y) :
    ∃ (U : Set X) (f : X → Y), U ∈ 𝓝[R] p ∧ U ⊆ V ∧ UniqueDiffOn ℝ U ∧ f p = w ∧
      ∀ x ∈ U, HasFDerivWithinAt f ((B x).flip (f x)) U x := by
  have hl : ∀ᶠ z in 𝓝[R] p, ‖B z‖ < ‖B p‖ + 1 := by
    apply Filter.Eventually.filter_mono (nhdsWithin_le_of_mem (hn p hp))
    filter_upwards [(hb p hp).preimage_mem_nhdsWithin (ball_mem_nhds (B p) zero_lt_one)] with z hz
    have he : dist (B z) (B p) < 1 := hz
    erw [dist_eq_norm (B z) (B p)] at he
    linarith [norm_le_norm_sub_add (B z) (B p)]
  have hk : ∀ᶠ z in 𝓝[R] p, (‖B p‖+1) * ‖z-p‖ < 1/2 :=
    (show ContinuousWithinAt (fun z => (‖B p‖+1) * ‖z-p‖) R p by fun_prop).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨d,hd',hm⟩ := Metric.mem_nhdsWithin_iff.mp
    (show {z | z ∈ V ∧ ‖B z‖ < ‖B p‖+1 ∧ (‖B p‖+1)*‖z-p‖ < 1/2} ∈ 𝓝[R] p from
      (show ∀ᶠ z in 𝓝[R] p, z ∈ V from hn p hp).and (hl.and hk))
  let S := R ∩ closedBall p (d/2)
  have hsub (z) (hz : z ∈ S) := hm (show z ∈ ball p d ∩ R from
    ⟨closedBall_subset_ball (half_lt_self hd') hz.2,hz.1⟩)
  have sv : S ⊆ V := fun z hz => (hsub z hz).1
  have cp : IsCompact S := (isCompact_closedBall p (d/2)).inter_left hr
  have cv : Convex ℝ S := hc.inter (convex_closedBall p _)
  have ps : p ∈ S := ⟨hs hp, mem_closedBall_self (by positivity)⟩
  have small (z) (hz : z ∈ S) (x) (hx : x ∈ S) : ‖B z (x-p)‖ ≤ 1/2 :=
    (B z).le_of_opNorm_le (hsub z hz).2.1.le _ |>.trans (hsub x hx).2.2.le
  choose! u hu using fun x hx => radialExistence cv ps (hb.mono sv) small x hx w
  let U := R ∩ ball p (d/2)
  have us : U ⊆ S := inter_subset_inter_right _ ball_subset_closedBall
  refine ⟨U,fun x => u x 1, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hd'))),us.trans sv,
    fun x hx => (uniqueDiffOn_convex hc hi x hx.1).inter (isOpen_ball.mem_nhds hx.2),?_,?_⟩
  · have e := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (hu p ps).2 (C := 0) (by simp) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    simpa [sub_eq_zero,(hu p ps).1] using e
  intro x hx
  exact (endpoint cp cv ps (hb.mono sv) (fun z hz => (hd z (sv hz)).mono sv)
    (hdb.mono sv) (fun z hz => flat z (sv hz)) small hu (us hx)).mono us
end Radial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n r : ℕ}
abbrev Arr (n r : ℕ) := Fin n → Fin r → Fin r → ℂ
abbrev RX (n : ℕ) := Fin n → ℝ
abbrev CY (r : ℕ) := Fin r → ℂ
def op (A : Arr n r) : RX n →L[ℝ] CY r →L[ℝ] CY r :=
  LinearMap.toContinuousLinearMap.comp
    (LinearMap.mk₂ ℝ
      (fun (v : RX n) (w : CY r) (k : Fin r) => -(∑ i, v i • ∑ l, w l * A i k l))
      (by intros; funext k; simp [add_smul,Finset.sum_add_distrib,add_comm])
      (by intros; funext k; simp [Finset.smul_sum,mul_smul])
      (by intros; funext k; simp [add_mul,Finset.sum_add_distrib,smul_add,add_comm])
      (by intros; funext k; simp [Finset.smul_sum,mul_left_comm,mul_comm])) |>.toContinuousLinearMap

theorem op_apply (A : Arr n r) (v : RX n) (w : CY r) (k : Fin r) :
    op A v w k = -(∑ i, v i • ∑ l, w l * A i k l) := rfl

lemma op_single (A : Arr n r) (i : Fin n) (w : CY r) (k : Fin r) :
    op A (Pi.single i 1) w k = -(∑ l, w l * A i k l) := by
  simp [op_apply,Pi.single_apply,ite_smul]

def fieldMap : Arr n r →L[ℝ] RX n →L[ℝ] CY r →L[ℝ] CY r :=
  LinearMap.toContinuousLinearMap {
    toFun := op
    map_add' := by
      intro a b
      ext v w k
      simp [op_apply, mul_add, Finset.sum_add_distrib, smul_add, add_comm]
    map_smul' := by
      intro a b
      ext v w k
      simp [op_apply, Finset.smul_sum, mul_left_comm, mul_comm] }

theorem opFlat (A : Arr n r) (D : RX n →L[ℝ] Arr n r)
    (he : ∀ i j k l,
      D (Pi.single i 1) j k l + ∑ m, A j m l * A i k m =
      D (Pi.single j 1) i k l + ∑ m, A i m l * A j k m)
    (u v : RX n) (w : CY r) :
    op (D u) v w + op A v (op A u w) = op (D v) u w + op A u (op A v w) := by
  have base (i j : Fin n) :
      op (D (Pi.single i 1)) (Pi.single j 1) w + op A (Pi.single j 1) (op A (Pi.single i 1) w) =
      op (D (Pi.single j 1)) (Pi.single i 1) w + op A (Pi.single i 1) (op A (Pi.single j 1) w) := by
    funext k
    simp only [Pi.add_apply,op_single,neg_mul,Finset.sum_neg_distrib,neg_neg,Finset.sum_mul]
    rw [Finset.sum_comm (f := fun l m => w m * A i l m * A j k l),
      Finset.sum_comm (f := fun l m => w m * A j l m * A i k l)]
    simp only [← Finset.sum_neg_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    have h := congrArg (fun z => w l * z) (he i j k l)
    simp only [mul_add,Finset.mul_sum,mul_assoc] at h ⊢
    linear_combination -h
  let F : Arr n r →L[ℝ] RX n →L[ℝ] CY r →L[ℝ] CY r := fieldMap
  have hu (a : RX n) : (∑ i, a i • Pi.single i (1:ℝ)) = a := by
    simpa [Pi.basisFun_apply] using (Pi.basisFun ℝ (Fin n)).sum_repr a
  have step (i : Fin n) :
      F (D (Pi.single i 1)) v w + F A v (F A (Pi.single i 1) w) =
      F (D v) (Pi.single i 1) w + F A (Pi.single i 1) (F A v w) := by
    rw [← hu v]
    simp only [map_sum,map_smul,sum_apply,smul_apply,← Finset.sum_add_distrib,
      ← smul_add]
    apply Finset.sum_congr rfl
    intro j _
    exact congrArg (fun z => v j • z) (base i j)
  change F (D u) v w + F A v (F A u w) = F (D v) u w + F A u (F A v w)
  rw [← hu u]
  simp only [map_sum,map_smul,sum_apply,smul_apply,← Finset.sum_add_distrib,
    ← smul_add]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun z => u i • z) (step i)

theorem solveSystem (n r : ℕ) : LocalSystem n r := by
  intro R W p hclosed hc hi hp hs hn A ha hmc w
  have hw : UniqueDiffOn ℝ W := by
    intro z hz
    obtain ⟨s,hm,ht⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (hn z hz)
    exact ((uniqueDiffOn_convex hc hi z (hs hz)).inter hm).mono (inter_comm R s ▸ ht)
  let a : RX n → Arr n r := fun x i k l => A i k l x
  let D : RX n → RX n →L[ℝ] Arr n r := fun x => ContinuousLinearMap.pi fun i =>
    ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun l =>
      fderivWithin ℝ (A i k l) W x
  have hda (x) (hx : x ∈ W) : HasFDerivWithinAt a (D x) W x := by
    exact hasFDerivWithinAt_pi.mpr fun i => hasFDerivWithinAt_pi.mpr fun k =>
      hasFDerivWithinAt_pi.mpr fun l =>
        ((ha i k l).differentiableOn (by simp) x hx).hasFDerivWithinAt
  let F : Arr n r →L[ℝ] RX n →L[ℝ] CY r →L[ℝ] CY r := fieldMap
  let B := F ∘ a
  let DB := fun x => F.comp (D x)
  have hB : ContDiffOn ℝ ∞ B W := by
    apply contDiffOn_clm_apply.mpr
    intro v
    apply contDiffOn_clm_apply.mpr
    intro b
    apply contDiffOn_pi.mpr
    intro k
    change ContDiffOn ℝ ∞ (fun x => op (a x) v b k) W
    simp only [op_apply,a]
    exact (ContDiffOn.sum (s := Finset.univ) fun i _ => (contDiffOn_const (c := v i)).smul
      (ContDiffOn.sum (s := Finset.univ) fun l _ => (contDiffOn_const (c := b l)).mul (ha i k l))).neg
  have hD (x) (hx : x ∈ W) : HasFDerivWithinAt B (DB x) W x :=
    HasFDerivAt.comp_hasFDerivWithinAt (𝕜 := ℝ) (E := RX n) (F := Arr n r)
      (G := RX n →L[ℝ] CY r →L[ℝ] CY r) (f := a) (f' := D x) x (g := ⇑F) (g' := F)
      (@ContinuousLinearMap.hasFDerivAt ℝ _ (Arr n r) _ _ _ (RX n →L[ℝ] CY r →L[ℝ] CY r) _ _ _ F (a x)) (hda x hx)
  let : NormedAddCommGroup (RX n →L[ℝ] CY r →L[ℝ] CY r) := inferInstance
  let : NormedSpace ℝ (RX n →L[ℝ] CY r →L[ℝ] CY r) := inferInstance
  have hd : ContinuousOn DB W :=
    ((contDiffOn_infty_iff_fderivWithin hw).mp hB).2.continuousOn.congr
      fun x hx => ((hD x hx).fderivWithin (hw x hx)).symm
  have hflat : IntegrableField B DB W :=
    fun z hz u v b => opFlat (a z) (D z) (hmc z hz) u v b
  obtain ⟨U,f,hu,hus,hud,hp',hf⟩ :=
    localSolution hclosed hc hi hp hs hn hB.continuousOn hD hd hflat w
  let g := fun k x => f x k
  have hg (k : Fin r) (x) (hx : x ∈ U) :
      HasFDerivWithinAt (g k) ((ContinuousLinearMap.proj k : CY r →L[ℝ] ℂ).comp
        ((B x).flip (f x))) U x :=
    (ContinuousLinearMap.proj k : CY r →L[ℝ] ℂ).hasFDerivAt.comp_hasFDerivWithinAt x (hf x hx)
  have eq (z) (hz : z ∈ U) (i k) :
      fderivWithin ℝ (g k) U z (Pi.single i 1) + ∑ l, g l z * A i k l z = 0 := by
    rw [(hg k z hz).fderivWithin (hud z hz)]
    change op (a z) (Pi.single i 1) (f z) k + _ = _
    rw [op_single]
    exact neg_add_cancel _
  exact ⟨U,g,hu,hus,systemRegularity (fun i k l => (ha i k l).mono hus)
    (fun k z hz => (hg k z hz).differentiableWithinAt) eq,fun k => congrFun hp' k,eq⟩

theorem parallelFrames : Specs.IndexGeometry.GEO12.ParallelFrames.parallelFrames :=
  framesOfSystems solveSystem

end IndexGeometry.GEO12.ParallelFrames
