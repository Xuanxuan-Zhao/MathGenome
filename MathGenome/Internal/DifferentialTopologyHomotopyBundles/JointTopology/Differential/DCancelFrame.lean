import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Orientations.Equivalences
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Models
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DCancelFrame
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DMovePoints
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DTransport
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles

namespace JointTopology.CancelFrame
open SmoothManifolds ModelData DoubleData BundleDefs Filter Topology Set
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    {B : NormalBundle S T f} {t : DetData.SmoothOrientation T}
    {σ τ : NormalSection B} {x : M} {s : ℝ}

noncomputable section
open scoped ContDiff
abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure Disk (S : Manifold m k M) extends OpenPartialHomeomorph M (V m) where
  covers : ∀ z, ‖z‖ ≤ 1 → z ∈ toOpenPartialHomeomorph.target
  forward : BundleData.SmoothOnBase S toOpenPartialHomeomorph toOpenPartialHomeomorph.source
  backward : ∀ z ∈ toOpenPartialHomeomorph.target, ∀ c ∈ S.smoothStructure.val,
    toOpenPartialHomeomorph.symm z ∈ c.source →
      ContDiffAt ℝ ∞ (fun w => (c (toOpenPartialHomeomorph.symm w)).val) z

def scaleChart (v : V m) (r : ℝ) (hr : 0 < r) : ModelData.Euclidean m ≃ₜ V m :=
  let e := (EuclideanSpace.equiv (Fin m) ℝ).symm
  { toFun := fun x => r⁻¹ • (e x - v)
    invFun := fun z => e.symm (r • z + v)
    left_inv := by intro x; simp [smul_inv_smul₀ hr.ne']
    right_inv := by intro z; simp [inv_smul_smul₀ hr.ne']
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

theorem scaleNorm (v : V m) (r : ℝ) (hr : 0 < r) (x : ModelData.Euclidean m) :
    ‖scaleChart v r hr x‖ = dist ((EuclideanSpace.equiv (Fin m) ℝ).symm x) v / r := by
  simp [scaleChart, norm_smul, Real.norm_eq_abs, abs_of_pos hr, dist_eq_norm,
    div_eq_inv_mul]


def Disk.inside (D : Disk S) : Set M :=
  {y | y ∈ D.source ∧ ‖D.toOpenPartialHomeomorph y‖ < 1}

set_option maxHeartbeats 800000 in
theorem diskExists (S : Manifold m k M) (E : Manifold m .euclidean M)
    (hSE : IsSmooth S E id) (hES : IsSmooth E S id)
    (c : ModelData.ModelChart m .euclidean M) (hc : c ∈ E.smoothStructure.val)
    (h : M → M) (hh : IsDiffeomorphism S S h)
    (a : M) (r : ℝ) (hr : 0 < r)
    (ht : ∀ z, radius c a z ≤ r → z ∈ c.target) :
    ∃ D : Disk S, D.inside = region c h a r ∧
      ∀ z, ‖z‖ ≤ 1 → ∃ w, radius c a w ≤ r ∧
        h (D.toOpenPartialHomeomorph.symm z) = c.symm w := by
  obtain ⟨hf,g,hg,hi,hj⟩ := hh
  let H : M ≃ₜ M := ⟨⟨h,g,hi,hj⟩,continuous_iff_continuousAt.mpr fun y => (hf y).1,
    continuous_iff_continuousAt.mpr fun y => (hg y).1⟩
  let v := (EuclideanSpace.equiv (Fin m) ℝ).symm (c a).val
  let L := scaleChart v r hr
  let d := (H.toOpenPartialHomeomorph.trans (MovePoints.chartE c)).trans
    L.toOpenPartialHomeomorph
  have le (z : V m) (hz : ‖z‖ ≤ 1) :
      radius c a ⟨L.symm z,trivial⟩ ≤ r := by
    have e := scaleNorm v r hr (L.symm z)
    change ‖L (L.symm z)‖ = radius c a ⟨L.symm z,trivial⟩ / r at e
    rw [L.apply_symm_apply] at e
    exact (div_le_one hr).mp (e ▸ hz)
  have cover (z : V m) (hz : ‖z‖ ≤ 1) : z ∈ d.target :=
    ⟨trivial,⟨trivial,ht _ (le z hz)⟩,trivial⟩
  have fwd : BundleData.SmoothOnBase S d d.source := by
    intro y hy
    refine ⟨d.continuousAt hy,fun b hb hb' => ?_⟩
    have h' : IsSmooth S E h := manifoldContDiff_comp _ _ _ _
      S.smoothStructure.property.1.1 h id hf hSE
    obtain ⟨U,ho,hu,F,hF,he⟩ := (h' y).2 b hb c hc hb' hy.1.2.1
    have hL : ContDiff ℝ ∞ L := by
      change ContDiff ℝ ∞ (fun x => r⁻¹ • ((EuclideanSpace.equiv (Fin m) ℝ).symm x - v))
      fun_prop
    exact ⟨U,ho,hu,L ∘ F,hL.comp_contDiffOn hF,he.fun_comp L⟩
  have bwd : ∀ z ∈ d.target, ∀ b ∈ S.smoothStructure.val, d.symm z ∈ b.source →
      ContDiffAt ℝ ∞ (fun w => (b (d.symm w)).val) z := by
    intro z hz b hb hb'
    have h' : IsSmooth E S g := manifoldContDiff_comp _ _ _ _
      S.smoothStructure.property.1.1 id g hES hg
    let y := fun w => c.symm (⟨L.symm w,trivial⟩ : ModelData.ModelSpace m .euclidean)
    have cy (w) (hw : w ∈ d.target) : (c (y w)).val = L.symm w :=
      congrArg Subtype.val (c.right_inv hw.2.1.2)
    obtain ⟨U,ho,hu,F,hF,he⟩ := (h' (y z)).2 c hc b hb (c.map_target hz.2.1.2) hb'
    have hL : ContDiff ℝ ∞ L.symm := by
      change ContDiff ℝ ∞ (fun w => (EuclideanSpace.equiv (Fin m) ℝ) (r • w + v))
      fun_prop
    change (c (y z)).val ∈ U at hu
    rw [cy z hz] at hu
    have hy : ContinuousAt y z := (c.symm.continuousAt hz.2.1.2).comp
      (f := fun w => (⟨L.symm w,trivial⟩ : ModelData.ModelSpace m .euclidean))
      (L.symm.continuous.subtype_mk (fun _ => trivial)).continuousAt
    apply ((hF.contDiffAt (ho.mem_nhds hu)).comp z hL.contDiffAt).congr_of_eventuallyEq
    filter_upwards [d.open_target.mem_nhds hz,hy.eventually he] with w hw he'
    change (b (g (y w))).val = F (L.symm w)
    rw [← cy w hw]
    exact he'.symm
  refine ⟨⟨d,cover,fwd,bwd⟩,?_,fun z hz => ⟨_,le z hz,hj _⟩⟩
  ext y
  change (y ∈ d.source ∧ ‖L (c (h y)).val‖ < 1) ↔ h y ∈ c.source ∧ radius c a (c (h y)) < r
  rw [show ‖L (c (h y)).val‖ = radius c a (c (h y)) / r from scaleNorm v r hr _,
    div_lt_one hr]
  exact and_congr ⟨fun h => h.1.2.1,fun h => ⟨⟨trivial,h,trivial⟩,trivial⟩⟩ Iff.rfl

variable (D : Disk S)
local notation "d" => D.toOpenPartialHomeomorph

theorem Disk.fromBase {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : M → Y} {U : Set M} (hf : BundleData.SmoothOnBase S F U)
    (z : V m) (hz : z ∈ D.toOpenPartialHomeomorph.target) (hu : D.toOpenPartialHomeomorph.symm z ∈ U) :
    ContDiffAt ℝ ∞ (F ∘ D.toOpenPartialHomeomorph.symm) z := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (D.toOpenPartialHomeomorph.symm z)
  obtain ⟨W,ho,hw,G,hG,he⟩ := (hf _ hu).2 c hc hx
  apply ((hG.contDiffAt (ho.mem_nhds hw)).comp z
    (D.backward z hz c hc hx)).congr_of_eventuallyEq
  exact (D.toOpenPartialHomeomorph.symm.continuousAt hz).eventually he.symm

theorem Disk.toBase {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : M → Y} {U : Set M} (ho : IsOpen U) (hu : U ⊆ D.toOpenPartialHomeomorph.source)
    (hf : ∀ z ∈ D.toOpenPartialHomeomorph.target, D.toOpenPartialHomeomorph.symm z ∈ U → ContDiffAt ℝ ∞ (F ∘ D.toOpenPartialHomeomorph.symm) z) :
    BundleData.SmoothOnBase S F U := by
  let W := D.toOpenPartialHomeomorph.target ∩ D.toOpenPartialHomeomorph.symm ⁻¹' U
  have hw : IsOpen W := D.toOpenPartialHomeomorph.symm.isOpen_inter_preimage ho
  have hF : ContDiffOn ℝ ∞ (F ∘ D.toOpenPartialHomeomorph.symm) W :=
    fun z hz => (hf z hz.1 hz.2).contDiffWithinAt
  intro y hy
  have hs := hu hy
  have ht : d y ∈ W := ⟨D.toOpenPartialHomeomorph.map_source hs,by simp [D.toOpenPartialHomeomorph.left_inv hs,hy]⟩
  have he : (F ∘ D.toOpenPartialHomeomorph.symm) ∘ d =ᶠ[𝓝 y] F := by
    filter_upwards [D.toOpenPartialHomeomorph.open_source.mem_nhds hs] with p hp
    simp [D.toOpenPartialHomeomorph.left_inv hp]
  refine ⟨(((hf _ ht.1 ht.2).continuousAt).comp (f := d) (D.toOpenPartialHomeomorph.continuousAt hs)).congr he,?_⟩
  intro c hc hx
  obtain ⟨A,ha,hx',G,hG,hg⟩ := (D.forward y hs).2 c hc hx
  refine ⟨A ∩ G ⁻¹' W, hG.continuousOn.isOpen_inter_preimage ha hw,
    ⟨hx',?_⟩,(F ∘ D.toOpenPartialHomeomorph.symm) ∘ G,hF.comp (hG.mono inter_subset_left) inter_subset_right,?_⟩
  · rw [mem_preimage, show G (c y).val = d y from hg.self_of_nhds]; exact ht
  · exact (hg.fun_comp (F ∘ D.toOpenPartialHomeomorph.symm)).trans he

def Trivializes (B : NormalBundle S T f) (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) : Prop :=
  letI := B.ambientRealization.space.topology
  letI := B.pullback.space.topology
  letI := B.quotient.topology
  ∀ z, ‖z‖ ≤ 1 → ∀ i, D.toOpenPartialHomeomorph.symm z ∈ B.quotient.bundle.baseSet i →
    (∀ v : ModelData.Euclidean ((m+m)-m),
      ContDiffAt ℝ ∞ (fun p : V m × ModelData.Euclidean ((m+m)-m) =>
        F (D.toOpenPartialHomeomorph.symm p.1) ((B.quotient.bundle.trivialization i).symm (D.toOpenPartialHomeomorph.symm p.1) p.2)) (z,v)) ∧
    ∀ v : V m, ContDiffAt ℝ ∞ (fun p : V m × V m =>
      (B.quotient.bundle.trivialization i ⟨D.toOpenPartialHomeomorph.symm p.1,(F (D.toOpenPartialHomeomorph.symm p.1)).symm p.2⟩).2) (z,v)

def coords (σ : NormalSection B) (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) (z : V m) :=
  F (D.toOpenPartialHomeomorph.symm z) (σ.val (D.toOpenPartialHomeomorph.symm z))

theorem smoothCoords (σ : NormalSection B) {F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m}
    (hF : Trivializes D B F) (z : V m) (hz : ‖z‖ ≤ 1) :
    ContDiffAt ℝ ∞ (coords D σ F) z := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  let e := D.toOpenPartialHomeomorph
  obtain ⟨i,hi⟩ := B.quotient.bundle.covers (e.symm z)
  let t := B.quotient.bundle.trivialization i
  have ht : e.symm z ∈ t.baseSet := by rwa [show t.baseSet = _ from B.quotient.bundle.trivialization_baseSet i]
  have hs := D.fromBase (σ.property i) z (D.covers z hz) hi
  apply ((hF z hz i hi |>.1 _).comp z (contDiffAt_id.prodMk hs)).congr_of_eventuallyEq
  filter_upwards [(e.symm.continuousAt (D.covers z hz)).eventually
    (t.open_baseSet.eventually_mem ht)] with w hw
  exact congrArg (F (e.symm w)) (t.symm_apply_apply_mk hw (σ.val _)).symm

private theorem eqZero {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (L : X ≃ₗ[ℝ] Y) (x : X) : L x = 0 ↔ x = 0 := by
  rw [← map_zero L,L.injective.eq_iff]

theorem Disk.collar (ρ : ℝ) (hρ : ρ < 1) (y : M) (hy : y ∉ D.inside) :
    ∀ᶠ z in 𝓝 y, z ∈ D.inside → ρ < ‖D.toOpenPartialHomeomorph z‖ := by
  let := S.topologicalManifold.hausdorff
  let e := D.toOpenPartialHomeomorph
  have sub : Metric.closedBall (0 : V m) ρ ⊆ e.target :=
    fun z hz => D.covers z (le_trans (by simpa using Metric.mem_closedBall.mp hz : ‖z‖ ≤ ρ) hρ.le)
  have hc := (isCompact_closedBall (0 : V m) ρ).image_of_continuousOn
    (e.continuousOn_symm.mono sub)
  have hn : y ∉ e.symm '' Metric.closedBall (0 : V m) ρ := by
    rintro ⟨z,hz,rfl⟩
    apply hy
    refine ⟨e.map_target (sub hz),?_⟩
    change ‖e (e.symm z)‖ < 1
    rw [e.right_inv (sub hz)]
    exact lt_of_le_of_lt (by simpa using Metric.mem_closedBall.mp hz) hρ
  filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hn] with z hz h
  exact lt_of_not_ge fun hle => hz ⟨e z,Metric.mem_closedBall.mpr (by simpa using hle),e.left_inv h.1⟩


set_option maxHeartbeats 700000 in
theorem pullPatch (σ : NormalSection B) {F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m}
    (hF : Trivializes D B F) (G : V m → V m)
    (hg : ∀ z, ‖z‖ < 1 → ContDiffAt ℝ ∞ G z)
    (hn : ∀ z, ‖z‖ < 1 → G z ≠ 0)
    (ρ : ℝ) (hr : ρ < 1) (he : ∀ z, ρ < ‖z‖ → ‖z‖ < 1 → G z = coords D σ F z) :
    Patch σ D.inside := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  let e := D.toOpenPartialHomeomorph
  refine ⟨fun y => (F y).symm (G (e y)),?_,fun y hy => ?_,fun y hy => ?_⟩
  · intro i
    have ho : IsOpen D.inside := e.isOpen_inter_preimage (isOpen_lt continuous_norm continuous_const)
    have hb : IsOpen (B.quotient.bundle.baseSet i) := by
      rw [← B.quotient.bundle.trivialization_baseSet i]
      exact (B.quotient.bundle.trivialization i).open_baseSet
    apply D.toBase (hb.inter ho) (fun _ h => h.2.1)
    intro z hz hu
    have h : ‖z‖ < 1 := by
      have H : ‖e (e.symm z)‖ < 1 := hu.2.2
      rwa [e.right_inv hz] at H
    apply ((hF z h.le i hu.1 |>.2 (G z)).comp z
      (contDiffAt_id.prodMk (hg z h))).congr_of_eventuallyEq
    filter_upwards [e.open_target.mem_nhds hz] with w hw
    simp only [Function.comp_apply,id_eq,e,D.toOpenPartialHomeomorph.right_inv hw]
  · intro heq
    apply hn _ hy.2
    exact (eqZero (F y).symm _).mp heq
  · filter_upwards [D.collar ρ hr y hy] with z hz h
    have eq := he (e z) (hz h) h.2
    unfold coords at eq
    change G (e z) = F (e.symm (e z)) (σ.val (e.symm (e z))) at eq
    rw [e.left_inv h.1] at eq
    rw [eq,LinearEquiv.symm_apply_apply]

def frameExistence : Prop :=
  ∀ {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    (D : Disk S) (B : NormalBundle S T f), ∃ F, Trivializes D B F

def signComparison : Prop :=
  ∀ {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    (D : Disk S) (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
    (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m), Trivializes D B F →
    ∃ ε : ℝ, ∀ (σ : NormalSection B) (y : M), y ∈ D.inside → ∀ s,
      HasZeroSign B t σ y s →
      let A := fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph y)
      Function.Bijective A ∧ Real.sign (LinearMap.det A.toLinearMap) = ε * s

theorem signedZero (hs : HasZeroSign B t σ x s) : σ.val x = 0 := by
  obtain ⟨_,_,_,_,⟨hz,_⟩,_⟩ := hs
  exact hz

set_option maxHeartbeats 900000 in
theorem frameOfComparison (existence : frameExistence.{u}) (compare : signComparison.{u}) :
    frameType.{u} := by
  intro m k l M N _ _ S T f _ B t σ a b hab s ha hb E hSE hES c hc h hh r hr fixA hac hbc hbr avoid
  obtain ⟨D,reg,hD⟩ := diskExists S E hSE hES c hc h hh a r hr (fun z hz => (avoid z hz).1)
  obtain ⟨F,hF⟩ := existence D B
  obtain ⟨ε,hε⟩ := compare D B t F hF
  let e := D.toOpenPartialHomeomorph
  have ia : a ∈ D.inside := by
    rw [reg]
    change h a ∈ c.source ∧ radius c a (c (h a)) < r
    rw [fixA]
    exact ⟨hac,by simpa [radius] using hr⟩
  have ib : b ∈ D.inside := reg.symm ▸ (show b ∈ region c h a r from ⟨hbc,hbr⟩)
  have ne : e a ≠ e b := fun eq => hab (e.injOn ia.1 ib.1 eq)
  obtain ⟨ba,sa⟩ := hε σ a ia s ha
  obtain ⟨bb,sb⟩ := hε σ b ib (-s) hb
  refine ⟨coords D σ F,e a,e b,ne,ia.2,ib.2,smoothCoords D σ hF,?_,ba,bb,?_,?_⟩
  · intro z hz
    change F (e.symm z) (σ.val (e.symm z)) = 0 ↔ _
    rw [eqZero]
    constructor
    · intro he
      obtain ⟨w,hw,heq⟩ := hD z hz
      have eq : e.symm z = a ∨ e.symm z = b := by
        by_contra! hn
        exact (avoid w hw).2 _ he hn.1 hn.2 heq
      exact eq.imp (fun h => (e.right_inv (D.covers z hz)).symm.trans (congrArg e h))
        (fun h => (e.right_inv (D.covers z hz)).symm.trans (congrArg e h))
    · rintro (rfl|rfl)
      · rw [e.left_inv ia.1]; exact signedZero ha
      · rw [e.left_inv ib.1]; exact signedZero hb
  · change Real.sign (LinearMap.det (fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph a)).toLinearMap) =
      -Real.sign (LinearMap.det (fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph b)).toLinearMap)
    rw [sa,sb,mul_neg,neg_neg]
  · intro G hg hn ρ _ hρ he
    rw [← reg]
    exact pullPatch D σ hF G hg hn ρ hρ he

section Radial

open scoped RealInnerProductSpace
open Submodule
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The time-one frame on a convex coordinate neighborhood, with each
column smooth as a map into the fixed ambient space. -/
theorem radialBasis (U : Set (V m)) (hu : Convex ℝ U) (h0 : 0 ∈ U)
    (K : V m → Submodule ℝ H)
    (hK : ∀ x ∈ U, ∃ W : Set (V m), IsOpen W ∧ x ∈ W ∧
      ∃ b : Fin m → V m → H, (∀ i, ContDiffOn ℝ ∞ (b i) W) ∧
      ∀ y ∈ W ∩ U, ∃ B : Module.Basis (Fin m) ℝ (K y), ∀ i, (B i).val = b i y) :
    ∃ b : V m → Fin m → H, (∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U) ∧
      ∀ x ∈ U, ∃ B : OrthonormalBasis (Fin m) ℝ (K x), ∀ i, (B i).val = b x i := by
  obtain ⟨⟨W,hw,sub,P,hp,he⟩,hb⟩ := Transport.projectionOfBasis U K m hK
  obtain ⟨b,hb0⟩ := (hb 0 h0).2
  obtain ⟨e,hs,hf⟩ := Transport.radial U W hu hw sub K P hp he m (fun x hx => (hb x hx).1)
    0 h0 b hb0
  have h1 : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨e 1,fun i => ?_,fun x hx => ?_⟩
  · obtain ⟨A,_,ha,hA⟩ := hs i
    exact hA.comp (f := fun x => (1,x)) (by fun_prop) fun x hx => ha ⟨h1,hx⟩
  · have frame : Transport.Frame (K x) (e 1 x) := by simpa using (hf x hx).2.2 1 h1
    let w : Fin m → K x := fun i => ⟨e 1 x i,by
      rw [← frame.2]
      exact subset_span (mem_range_self i)⟩
    have onb : Orthonormal ℝ w := by
      rw [orthonormal_iff_ite]
      exact orthonormal_iff_ite.mp frame.1
    have sp : span ℝ (range w) = ⊤ := by
      apply Submodule.eq_of_le_of_finrank_eq le_top
      rw [finrank_span_eq_card onb.linearIndependent,finrank_top,(hb x hx).1,Fintype.card_fin]
    exact ⟨OrthonormalBasis.mk onb sp.ge,fun i => by rw [OrthonormalBasis.coe_mk]⟩

omit [FiniteDimensional ℝ H] in
theorem smoothPairings {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (b : V m → Fin m → H) (J : V m × Y → H) (z : V m) (v : Y)
    (hb : ∀ i, ContDiffAt ℝ ∞ (fun x => b x i) z)
    (hj : ContDiffAt ℝ ∞ J (z,v)) :
    ContDiffAt ℝ ∞ (fun p : V m × Y =>
      (WithLp.toLp 2 (fun i => ⟪b p.1 i,J p⟫) : V m)) (z,v) := by
  apply contDiffAt_euclidean.mpr
  intro i
  exact ((hb i).comp (z,v) contDiffAt_fst).inner ℝ hj

end Radial

section Orientation
open Matrix Module
open private blocks from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DDoubles

private theorem signProduct (a b : ℝ) : Real.sign (a*b) = Real.sign a * Real.sign b := by
  rcases lt_trichotomy a 0 with ha|rfl|ha <;>
    rcases lt_trichotomy b 0 with hb|rfl|hb <;> try simp only [zero_mul,mul_zero,Real.sign_zero]
  · rw [Real.sign_of_neg ha, Real.sign_of_neg hb,Real.sign_of_pos (mul_pos_of_neg_of_neg ha hb)]
    simp
  · rw [Real.sign_of_neg ha,Real.sign_of_pos hb,Real.sign_of_neg (mul_neg_of_neg_of_pos ha hb),mul_one]
  · rw [Real.sign_of_pos ha,Real.sign_of_neg hb,Real.sign_of_neg (mul_neg_of_pos_of_neg ha hb),one_mul]
  · rw [Real.sign_of_pos ha,Real.sign_of_pos hb,Real.sign_of_pos (mul_pos ha hb),one_mul]

theorem orderedSign_right (A B : Block m) (C : Matrix (Fin m) (Fin m) ℝ) :
    orderedSign A (B * C) = orderedSign A B * Real.sign C.det := by
  have h := Matrix.det_mul (joinFrames A B)
    (fromBlocks (1 : Matrix (Fin m) (Fin m) ℝ) (0 : Matrix (Fin m) (Fin m) ℝ)
      (0 : Matrix (Fin m) (Fin m) ℝ) C)
  rw [blocks,det_fromBlocks_zero₂₁,Matrix.mul_one,Matrix.mul_zero,add_zero,
    Matrix.mul_zero,zero_add,det_one,one_mul] at h
  unfold orderedSign
  rw [h,signProduct]

/-- K lifts the inverse frame composed with the chart differential R.
The derivative L in the sign test can use any lift and any tangent basis. -/
theorem signFactor {X W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W]
    [Module ℝ W] (e : Basis (Fin m ⊕ Fin m) ℝ W) (p q : Basis (Fin m) ℝ X)
    (A L K : X →ₗ[ℝ] W) (R : X ≃ₗ[ℝ] V m) (C : V m →ₗ[ℝ] V m)
    (h : (LinearMap.range A).mkQ.comp L =
      (LinearMap.range A).mkQ.comp (K.comp (R.symm.toLinearMap.comp (C.comp R.toLinearMap)))) :
    zeroSign e p A L = zeroSign e q A K * Real.sign (LinearMap.det C) := by
  have hi := DDoubles.independent e p q A L _ h
  rw [hi]
  unfold zeroSign
  rw [LinearMap.toMatrix_comp q q e,orderedSign_right,LinearMap.det_toMatrix]
  exact congrArg (fun z => orderedSign (LinearMap.toMatrix q e A) (LinearMap.toMatrix q e K) *
    Real.sign z) (LinearMap.det_conj C R.symm)

end Orientation

/-- At a zero there is no term involving differentiation of the frame. -/
theorem derivativeChange {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (x : X) (u : X → Y) (φ : X × Y → Z) (L : Y →L[ℝ] Z)
    (hu : DifferentiableAt ℝ u x) (hz : u x = 0)
    (hp : DifferentiableAt ℝ φ (x,0)) (h0 : ∀ᶠ y in 𝓝 x, φ (y,0) = 0)
    (hl : ∀ v, φ (x,v) = L v) :
    fderiv ℝ (fun y => φ (y,u y)) x = L.comp (fderiv ℝ u x) := by
  let P := fderiv ℝ φ (x,0)
  have hP : HasFDerivAt φ P (x,0) := hp.hasFDerivAt
  have ha := hP.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (0 : Y))
  have hb := hP.comp (0 : Y) (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (0 : Y))
  have ea := ha.unique ((hasFDerivAt_const (0 : Z) x).congr_of_eventuallyEq h0)
  have eb := hb.unique (L.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall hl))
  have hc : HasFDerivAt φ P (x,u x) := by rwa [hz]
  refine (hc.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)).fderiv.trans ?_
  ext v
  change P (v,fderiv ℝ u x v) = L (fderiv ℝ u x v)
  have h1 : P (v,0) = 0 := DFunLike.congr_fun ea v
  have h2 (w : Y) : P (0,w) = L w := DFunLike.congr_fun eb w
  rw [show (v,fderiv ℝ u x v) = (v,(0:Y)) + ((0:X),fderiv ℝ u x v) by simp,
    map_add,h1,h2,zero_add]

open OrientationData

/-- Separate the differential of the parametrization from the lift of
the frame. Neither depends on the section being tested. -/
def Compatible (B : NormalBundle S T f) (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m)
    (y : M) (R : TangentSpace S y ≃ₗ[ℝ] V m) : Prop :=
  ∀ (σ : NormalSection B) (A : TangentSpace S y →ₗ[ℝ] NormalFiber B y),
    IsZeroDerivative B σ y A →
    ∀ v, fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph y) (R v) = F y (A v)

def OrientedAt (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
    (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) (y : M)
    (R : TangentSpace S y ≃ₗ[ℝ] V m) (ε : ℝ) : Prop :=
  ∀ e : Module.Basis (Fin (m+m)) ℝ (TangentSpace T (f y)),
    IsPositive (t.val (f y)) (exteriorPower.ιMulti ℝ (m+m) e) →
    ∃ (q : Module.Basis (Fin m) ℝ (TangentSpace S y))
      (K : TangentSpace S y →ₗ[ℝ] TangentSpace T (f y)),
      (∀ v, (LinearMap.range (B.differential y)).mkQ (K v) = (F y).symm (R v)) ∧
      zeroSign (m := m) (V := TangentSpace S y) (W := TangentSpace T (f y)) (e.reindex finSumFinEquiv.symm) q (B.differential y) K = ε

theorem compareLinear {X W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W]
    [Module ℝ W] (e : Module.Basis (Fin m ⊕ Fin m) ℝ W) (p q : Module.Basis (Fin m) ℝ X)
    (I L K : X →ₗ[ℝ] W) (R : X ≃ₗ[ℝ] V m) (C : V m →ₗ[ℝ] V m)
    (F : (W ⧸ LinearMap.range I) ≃ₗ[ℝ] V m) (A : X →ₗ[ℝ] (W ⧸ LinearMap.range I))
    (hA : Function.Bijective A) (hL : (LinearMap.range I).mkQ.comp L = A)
    (hK : ∀ v, (LinearMap.range I).mkQ (K v) = F.symm (R v))
    (hC : ∀ v, C (R v) = F (A v)) (ε : ℝ) (he : ε * ε = 1)
    (hε : zeroSign e q I K = ε) :
    Function.Bijective C ∧ Real.sign (LinearMap.det C) = ε * zeroSign e p I L := by
  constructor
  · have eq : ⇑C = F ∘ A ∘ R.symm := by
      funext z
      simp only [Function.comp_apply,← hC,R.apply_symm_apply]
    change Function.Bijective C
    rw [eq]
    exact F.bijective.comp (hA.comp R.symm.bijective)
  · have eq : (LinearMap.range (I)).mkQ.comp L =
        (LinearMap.range (I)).mkQ.comp
          (K.comp (R.symm.toLinearMap.comp (C.comp R.toLinearMap))) := by
      apply LinearMap.ext
      intro v
      change (LinearMap.range (I)).mkQ (L v) =
        (LinearMap.range (I)).mkQ (K (R.symm (C (R v))))
      rw [hK,R.apply_symm_apply,hC,LinearEquiv.symm_apply_apply]
      exact DFunLike.congr_fun hL v
    rw [signFactor (m := m) (X := X) (W := W) e p q _ L K R C eq,hε,← mul_assoc,he,one_mul]


end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds BundleData Filter Topology Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
universe u
variable {m : ℕ} {k : ModelKind} {M : Type u} [TopologicalSpace M] {S : Manifold m k M}
abbrev P (m : ℕ) := ModelData.Euclidean m

theorem cutoffs {I : Type u} (U : I → Set (V m)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : V m, ‖x‖ ≤ 1 → ∃ i, x ∈ U i) :
    ∃ (ι : Type) (_ : Fintype ι) (j : ι → I) (w : ι → V m → ℝ) (r : ℝ),
      1 < r ∧ (∀ a, ContDiff ℝ ∞ (w a) ∧ tsupport (w a) ⊆ U (j a)) ∧
      ∀ x ∈ Metric.ball (0 : V m) r, ∃ a, w a x ≠ 0 := by
  classical
  let K := Metric.closedBall (0 : V m) 1
  have hk : IsCompact K := isCompact_closedBall _ _
  have h (x : K) : ∃ (i : I) (f : V m → ℝ), ContDiff ℝ ∞ f ∧
      tsupport f ⊆ U i ∧ f x = 1 := by
    obtain ⟨i,hi⟩ := hc x (by simpa using Metric.mem_closedBall.mp x.property)
    obtain ⟨f,hf,_,hs,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤) ((ho i).mem_nhds hi)
    exact ⟨i,f,hs,hf,he⟩
  choose j w hs ht he using h
  let A := fun a => {x | w a x ≠ 0}
  have ha : ∀ a, IsOpen (A a) := fun a => isOpen_ne_fun (hs a).continuous continuous_const
  obtain ⟨s,sub⟩ := hk.elim_finite_subcover A ha (fun x hx =>
    mem_iUnion.mpr ⟨⟨x,hx⟩, ne_of_eq_of_ne (he ⟨x,hx⟩) one_ne_zero⟩)
  obtain ⟨δ,hδ,hb⟩ := hk.exists_thickening_subset_open
    (isOpen_biUnion (fun a _ => ha a)) sub
  rw [thickening_closedBall hδ zero_le_one] at hb
  refine ⟨s,inferInstance,fun a => j a,fun a => w a,δ+1,by linarith,
    fun a => ⟨hs a,ht a⟩,fun x hx => ?_⟩
  obtain ⟨a,ha',hax⟩ := mem_iUnion₂.mp (hb hx)
  exact ⟨⟨a,ha'⟩,hax⟩

theorem smoothEquiv (L : V m → P m ≃ₗ[ℝ] V m) (z : V m)
    (h : ∀ v, ContDiffAt ℝ ∞ (fun x => L x v) z) :
    (∀ v, ContDiffAt ℝ ∞ (fun p : V m × P m => L p.1 p.2) (z,v)) ∧
    ∀ v, ContDiffAt ℝ ∞ (fun p : V m × V m => (L p.1).symm p.2) (z,v) := by
  let C := fun x => (L x).toContinuousLinearEquiv.toContinuousLinearMap
  have hc : ContDiffAt ℝ ∞ C z := by
    have eq : C = fun x => ∑ j : Fin m,
        (ContinuousLinearMap.proj j : P m →L[ℝ] ℝ).smulRight (L x (Pi.single j 1)) := by
      funext x
      apply ContinuousLinearMap.ext
      intro v
      simp only [sum_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.proj_apply,← map_smul,← map_sum]
      rw [show ∑ j : Fin m, v j • Pi.single j (1:ℝ) = v by
        ext i; simp [Finset.sum_apply,Pi.single_apply]]
      rfl
    rw [eq]
    exact ContDiffAt.sum (fun j _ => contDiffAt_const.smulRight (h _))
  constructor
  · intro v
    exact (hc.comp (z,v) contDiffAt_fst).clm_apply contDiffAt_snd
  · intro v
    have hi := (contDiffAt_map_inverse (n := ∞) (L z).toContinuousLinearEquiv).comp
      (f := C) z hc
    have hh := (hi.comp (z,v) contDiffAt_fst).clm_apply contDiffAt_snd
    simp only [Function.comp_apply,C,ContinuousLinearMap.inverse_equiv] at hh
    exact hh

section Bundles
open BundleMetrics
variable {E : M → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (Bundle.TotalSpace (P m) E)]
    (D : Disk S) (A : BundleData.SmoothVectorBundle S m M E)

def domain (i : M) := D.target ∩ D.symm ⁻¹' A.baseSet i

theorem domainOpen (i : M) : IsOpen (domain D A i) := by
  apply D.symm.isOpen_inter_preimage
  rw [← A.trivialization_baseSet i]
  exact (A.trivialization i).open_baseSet

variable {ι : Type} [Fintype ι]
abbrev Ambient (ι : Type) [Fintype ι] (m : ℕ) := EuclideanSpace ℝ (ι × Fin m)

/- The finite family of weighted local coordinates embeds each fiber wherever at least one weight is nonzero. -/
def stack (j : ι → M) (w : ι → V m → ℝ) (y : M) : E y →ₗ[ℝ] Ambient ι m :=
  (WithLp.linearEquiv 2 ℝ ((ι × Fin m) → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun a => w a.1 (D.toOpenPartialHomeomorph y) •
      ((LinearMap.proj a.2).comp (coordinateMap A (j a.1) y)))

theorem stack_injective (j : ι → M) (w : ι → V m → ℝ)
    (hw : ∀ a, tsupport (w a) ⊆ domain D A (j a))
    (z : V m) (h : ∃ a, w a z ≠ 0) :
    Function.Injective (stack D A j w (D.symm z)) := by
  obtain ⟨a,ha⟩ := h
  have hz := hw a (show z ∈ tsupport (w a) from subset_closure ha)
  intro x y hxy
  apply (A.fiberCoordinates (j a) (D.symm z) hz.2).injective
  ext i
  have eq := congrArg (fun b : Ambient ι m => b (a,i)) hxy
  change w a (D.toOpenPartialHomeomorph (D.symm z)) * coordinateMap A (j a) _ x i =
    w a (D.toOpenPartialHomeomorph (D.symm z)) * coordinateMap A (j a) _ y i at eq
  rw [D.right_inv hz.1,coordinateMap_of_mem A _ _ hz.2,coordinateMap_of_mem A _ _ hz.2] at eq
  exact mul_left_cancel₀ ha eq

theorem stack_smooth (j : ι → M) (w : ι → V m → ℝ)
    (hw : ∀ a, ContDiff ℝ ∞ (w a) ∧ tsupport (w a) ⊆ domain D A (j a))
    (i : M) (v : P m) (z : V m) (hz : z ∈ domain D A i) :
    ContDiffAt ℝ ∞ (fun x => stack D A j w (D.symm x)
      ((A.trivialization i).symm (D.symm x) v)) z := by
  apply contDiffAt_euclidean.mpr
  rintro ⟨a,b⟩
  let g := fun y => coordinateMap A (j a) y ((A.trivialization i).symm y v)
  have eq : (fun x => (stack D A j w (D.symm x)
      ((A.trivialization i).symm (D.symm x) v)) (a,b)) =ᶠ[𝓝 z]
        fun x => w a x * g (D.symm x) b := by
    filter_upwards [D.open_target.mem_nhds hz.1] with x hx
    change w a (D.toOpenPartialHomeomorph (D.symm x)) * g (D.symm x) b = _
    rw [D.right_inv hx]
  by_cases h : z ∈ tsupport (w a)
  · have hg : SmoothOnBase S g (A.baseSet i ∩ A.baseSet (j a)) :=
      fun y hy => transitionVector_smoothAt A i (j a) v y hy.1 hy.2
    have h' := D.fromBase hg z hz.1 ⟨hz.2,((hw a).2 h).2⟩
    exact ((hw a).1.contDiffAt.mul (contDiffAt_pi.mp h' b)).congr_of_eventuallyEq eq
  · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    apply eq.trans
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with x hx
    simp [hx]

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem diskBasis (U : Set (V m)) (hc : Convex ℝ U) (h0 : 0 ∈ U)
    (ht : U ⊆ D.target) (J : ∀ y, E y →ₗ[ℝ] H)
    (hj : ∀ z ∈ U, Function.Injective (J (D.symm z)))
    (hs : ∀ i v z, z ∈ domain D A i → ContDiffAt ℝ ∞
      (fun x => J (D.symm x) ((A.trivialization i).symm (D.symm x) v)) z) :
    ∃ b : V m → Fin m → H, (∀ i, ContDiffOn ℝ ∞ (fun x => b x i) U) ∧
      ∀ x ∈ U, ∃ B : OrthonormalBasis (Fin m) ℝ (LinearMap.range (J (D.symm x))),
        ∀ i, (B i).val = b x i := by
  apply radialBasis U hc h0 (fun z => LinearMap.range (J (D.symm z)))
  intro z hz
  obtain ⟨i,hi⟩ := A.covers (D.symm z)
  let c := Pi.basisFun ℝ (Fin m)
  refine ⟨domain D A i, domainOpen D A i, ⟨ht hz,hi⟩,
    fun a x => J (D.symm x) ((A.trivialization i).symm (D.symm x) (c a)),
    fun a x hx => (hs i (c a) x hx).contDiffWithinAt, ?_⟩
  intro x hx
  let L := (A.fiberCoordinates i (D.symm x) hx.1.2).symm.trans
    (LinearEquiv.ofInjective _ (hj x hx.2))
  exact ⟨c.map L,fun a => by rw [Module.Basis.map_apply]; rfl⟩

omit [FiniteDimensional ℝ H] in
theorem reprEquiv {X : Type u} [AddCommGroup X] [Module ℝ X] (J : X →ₗ[ℝ] H)
    (hj : Function.Injective J) (b : Fin m → H)
    (hb : ∃ B : OrthonormalBasis (Fin m) ℝ (LinearMap.range J), ∀ i, (B i).val = b i) :
    ∃ F : X ≃ₗ[ℝ] V m, ∀ v i, F v i = ⟪b i,J v⟫ := by
  obtain ⟨B,hB⟩ := hb
  refine ⟨(LinearEquiv.ofInjective J hj).trans B.repr.toLinearEquiv, fun v i => ?_⟩
  change B.repr (LinearEquiv.ofInjective J hj v) i = _
  rw [OrthonormalBasis.repr_apply_apply,← hB]
  rfl

omit [FiniteDimensional ℝ H] in
include A in
theorem globalEquiv (U : Set (V m)) (ht : U ⊆ D.target) (J : ∀ y, E y →ₗ[ℝ] H)
    (hj : ∀ z ∈ U, Function.Injective (J (D.symm z))) (b : V m → Fin m → H)
    (hb : ∀ x ∈ U, ∃ B : OrthonormalBasis (Fin m) ℝ (LinearMap.range (J (D.symm x))),
        ∀ i, (B i).val = b x i) :
    ∃ F : ∀ y, E y ≃ₗ[ℝ] V m, ∀ z ∈ U, ∀ v i,
      F (D.symm z) v i = ⟪b z i,J (D.symm z) v⟫ := by
  classical
  have aux (y : M) : ∃ L : E y ≃ₗ[ℝ] V m, ∀ z ∈ U, D.symm z = y →
      ∀ v i, L v i = ⟪b z i,J y v⟫ := by
    by_cases h : ∃ z ∈ U, D.symm z = y
    · obtain ⟨z,hz,rfl⟩ := h
      obtain ⟨L,hL⟩ := reprEquiv _ (hj z hz) _ (hb z hz)
      refine ⟨L,fun w hw he => ?_⟩
      have eq : w = z := D.symm.injOn (ht hw) (ht hz) he
      subst w
      exact hL
    · obtain ⟨i,hi⟩ := A.covers y
      exact ⟨(A.fiberCoordinates i y hi).trans (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv,
        fun z hz he => (h ⟨z,hz,he⟩).elim⟩
  choose F hF using aux
  exact ⟨F,fun z hz => hF _ z hz rfl⟩

def SmoothFrame (F : ∀ y, E y ≃ₗ[ℝ] V m) : Prop :=
  ∀ z, ‖z‖ ≤ 1 → ∀ i, D.symm z ∈ A.baseSet i →
    (∀ v : P m, ContDiffAt ℝ ∞ (fun p : V m × P m =>
        F (D.symm p.1) ((A.trivialization i).symm (D.symm p.1) p.2)) (z,v)) ∧
    ∀ v : V m, ContDiffAt ℝ ∞ (fun p : V m × V m =>
      (A.trivialization i ⟨D.symm p.1,(F (D.symm p.1)).symm p.2⟩).2) (z,v)

theorem frameFromColumns (F : ∀ y, E y ≃ₗ[ℝ] V m)
    (hs : ∀ z, ‖z‖ ≤ 1 → ∀ i, D.symm z ∈ A.baseSet i → ∀ v,
      ContDiffAt ℝ ∞ (fun x => F (D.symm x) ((A.trivialization i).symm (D.symm x) v)) z) :
    SmoothFrame D A F := by
  classical
  intro z hz i hi
  let L := fun x => if hx : D.symm x ∈ A.baseSet i then
    (A.fiberCoordinates i (D.symm x) hx).symm.trans (F (D.symm x))
    else (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv
  have ev : ∀ᶠ x in 𝓝 z, D.symm x ∈ A.baseSet i :=
    ((domainOpen D A i).eventually_mem ⟨D.covers z hz,hi⟩).mono fun _ h => h.2
  have hL : ∀ v, ContDiffAt ℝ ∞ (fun x => L x v) z := by
    intro v
    apply (hs z hz i hi v).congr_of_eventuallyEq
    filter_upwards [ev] with x hx
    simp only [L,dite_eq_left hx]
    rfl
  obtain ⟨h1,h2⟩ := smoothEquiv L z hL
  constructor
  · intro v
    apply (h1 v).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (z,v))).eventually ev] with p hp
    simp only [L,dite_eq_left hp]
    rfl
  · intro v
    apply (h2 v).congr_of_eventuallyEq
    filter_upwards [(continuousAt_fst (p := (z,v))).eventually ev] with p hp
    simp only [L,dite_eq_left hp]
    rfl

set_option maxHeartbeats 600000 in
/- Embed in a fixed Euclidean space on a slightly larger ball, transport an orthonormal basis radially, and use its pairings as coefficients. -/
theorem smoothFrameExists : ∃ F, SmoothFrame D A F := by
  classical
  obtain ⟨ι,inst,j,w,r,hr,hw,hc⟩ := cutoffs (domain D A) (domainOpen D A)
    (fun z hz => by
      obtain ⟨i,hi⟩ := A.covers (D.symm z)
      exact ⟨i,D.covers z hz,hi⟩)
  let U := Metric.ball (0 : V m) r
  have ht : U ⊆ D.target := by
    intro z hz
    obtain ⟨a,ha⟩ := hc z hz
    exact ((hw a).2 (show z ∈ tsupport (w a) from subset_closure ha)).1
  let J := stack D A j w
  have hj : ∀ z ∈ U, Function.Injective (J (D.symm z)) :=
    fun z hz => stack_injective D A j w (fun a => (hw a).2) z (hc z hz)
  have hs := stack_smooth D A j w hw
  obtain ⟨b,hb,hb'⟩ := diskBasis D A U (convex_ball _ _) (Metric.mem_ball_self (by linarith))
    ht J hj hs
  obtain ⟨F,hF⟩ := globalEquiv D A U ht J hj b hb'
  refine ⟨F,frameFromColumns D A F ?_⟩
  intro z hz i hi v
  have hu : U ∈ 𝓝 z := Metric.isOpen_ball.mem_nhds
    (Metric.mem_ball.mpr (by simpa using hz.trans_lt hr))
  apply contDiffAt_euclidean.mpr
  intro a
  apply ((hb a |>.contDiffAt hu).inner ℝ (hs i v z ⟨D.covers z hz,hi⟩)).congr_of_eventuallyEq
  filter_upwards [hu] with x hx
  exact hF x hx _ a

end Bundles

theorem smoothFrameRank (D : Disk S) {r : ℕ} (hr : r = m)
    {E : M → Type u} [∀ y, AddCommGroup (E y)] [∀ y, Module ℝ (E y)]
    [TopologicalSpace (Bundle.TotalSpace (P r) E)] (A : BundleData.SmoothVectorBundle S r M E) :
    ∃ F : ∀ y, E y ≃ₗ[ℝ] V m, ∀ z, ‖z‖ ≤ 1 → ∀ i, D.symm z ∈ A.baseSet i →
    (∀ v : P r, ContDiffAt ℝ ∞ (fun p : V m × P r =>
        F (D.symm p.1) ((A.trivialization i).symm (D.symm p.1) p.2)) (z,v)) ∧
    ∀ v : V m, ContDiffAt ℝ ∞ (fun p : V m × V m =>
      (A.trivialization i ⟨D.symm p.1,(F (D.symm p.1)).symm p.2⟩).2) (z,v) := by
  subst r
  exact smoothFrameExists D A

theorem existsFrame : frameExistence.{u} := by
  intro m k l M N _ _ S T f D B
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  exact smoothFrameRank D (show m+m-m = m by omega) B.quotient.bundle

end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds BundleDefs DoubleData Filter Topology Set OrientationData
open scoped ContDiff
noncomputable section
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    {B : NormalBundle S T f} (D : Disk S)

/- Tangent coordinates for the disk parametrization, specified by their action on every scalar germ. -/
def Param (z : V m) (R : TangentSpace S (D.symm z) ≃ₗ[ℝ] V m) : Prop :=
  ∀ (g : TangentData.SmoothGerm S (D.symm z)) (G : M → ℝ),
    g.val = Germ.ofFun G → ∀ v, fderiv ℝ (G ∘ D.symm) z (R v) = v.val g

theorem diskJacobian (z : V m) (hz : z ∈ D.target) (c : ModelData.ModelChart m k M)
    (hc : c ∈ S.smoothStructure.val) (hx : D.symm z ∈ c.source) :
    ∃ L : V m ≃ₗ[ℝ] ModelData.Euclidean m, ∀ v,
      L v = fderiv ℝ (fun x => (c (D.symm x)).val) z v := by
  let b := fun x => (c (D.symm x)).val
  obtain ⟨W,ho,hw,G,hG,he⟩ := (D.forward _ (D.map_target hz)).2 c hc hx
  have hb : DifferentiableAt ℝ b z := (D.backward z hz c hc hx).differentiableAt (by simp)
  have hg : DifferentiableAt ℝ G (b z) :=
    (hG.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
  have eq : G ∘ b =ᶠ[𝓝 z] id := by
    filter_upwards [(D.symm.continuousAt hz).eventually he,D.open_target.mem_nhds hz] with x hx' hx''
    exact hx'.trans (D.right_inv hx'')
  have h := fderiv_comp z hg hb
  rw [eq.fderiv_eq,fderiv_id] at h
  have hi : Function.Injective (fderiv ℝ b z) :=
    Function.LeftInverse.injective (g := fderiv ℝ G (b z)) fun x => DFunLike.congr_fun h.symm x
  exact ⟨LinearMap.linearEquivOfInjective (fderiv ℝ b z).toLinearMap hi
    (EuclideanSpace.equiv (Fin m) ℝ).toLinearEquiv.finrank_eq,fun _ => rfl⟩

theorem existsParam (z : V m) (hz : z ∈ D.target) : ∃ R, Param D z R := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 (D.symm z)
  obtain ⟨L,hL⟩ := diskJacobian D z hz c hc hx
  obtain ⟨xs,_,E,_,hE,_,hf⟩ := coordinate_tangent_model S _ c hc hx
  refine ⟨E.trans L.symm,?_⟩
  intro g G hg v
  let b := fun x => (c (D.symm x)).val
  obtain ⟨F,hF⟩ := exists_germChartExtension S _ c hc hx g
  obtain ⟨W,ho,hw,hW⟩ := hF.1
  have hfg : (fun y => F (c y).val) =ᶠ[𝓝 (D.symm z)] G := Germ.coe_eq.mp (hF.2.trans hg)
  have eq : F ∘ b =ᶠ[𝓝 z] G ∘ D.symm := (D.symm.continuousAt hz).eventually hfg
  have hb : DifferentiableAt ℝ b z := (D.backward z hz c hc hx).differentiableAt (by simp)
  have hh : DifferentiableAt ℝ F (b z) :=
    (hW.contDiffAt (ho.mem_nhds hw)).differentiableAt (by simp)
  rw [← eq.fderiv_eq,fderiv_comp z hh hb,ContinuousLinearMap.comp_apply]
  change fderiv ℝ F (b z) (fderiv ℝ b z (L.symm (E v))) = _
  rw [show fderiv ℝ b z (L.symm (E v)) = E v from (hL _).symm.trans (L.apply_symm_apply _),
    hf v g F hF]
  have decomp : E v = ∑ i, v.val (xs i) • (Pi.single i (1:ℝ) : ModelData.Euclidean m) := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,hE]
  rw [decomp,map_sum]
  simp only [map_smul,smul_eq_mul,b]

theorem paramVector {r : ℕ} (z : V m) (R : TangentSpace S (D.symm z) ≃ₗ[ℝ] V m)
    (hR : Param D z R) (G : M → ModelData.Euclidean r)
    (hg : DifferentiableAt ℝ (G ∘ D.symm) z)
    (v : TangentSpace S (D.symm z)) (w : ModelData.Euclidean r)
    (h : ∀ i, ∃ g : TangentData.SmoothGerm S (D.symm z),
      g.val = Germ.ofFun (fun y => G y i) ∧ v.val g = w i) :
    fderiv ℝ (G ∘ D.symm) z (R v) = w := by
  ext i
  obtain ⟨g,hg',he⟩ := h i
  have eq := hR g _ hg' v
  change fderiv ℝ (fun x => (G ∘ D.symm) x i) z (R v) = _ at eq
  rw [fderiv_apply hg] at eq
  exact eq.trans he


set_option maxHeartbeats 500000 in
theorem sectionDerivative {r : ℕ} {E : M → Type u} [∀ y, AddCommGroup (E y)]
    [∀ y, Module ℝ (E y)] [TopologicalSpace (Bundle.TotalSpace (ModelData.Euclidean r) E)]
    (A : BundleData.SmoothVectorBundle S r M E)
    (F : ∀ y, E y ≃ₗ[ℝ] V m) (σ : ∀ y, E y)
    (z : V m) (hz : z ∈ D.target) (R : TangentSpace S (D.symm z) ≃ₗ[ℝ] V m)
    (hR : Param D z R) (i : M) (hi : D.symm z ∈ A.baseSet i)
    (hs : BundleData.SmoothOnBase S (fun y => (A.trivialization i ⟨y,σ y⟩).2) (A.baseSet i))
    (h0 : σ (D.symm z) = 0)
    (hF : ContDiffAt ℝ ∞ (fun p : V m × ModelData.Euclidean r =>
        F (D.symm p.1) ((A.trivialization i).symm (D.symm p.1) p.2)) (z,0))
    (v : TangentSpace S (D.symm z)) (w : E (D.symm z))
    (h : ∀ j, ∃ g : TangentData.SmoothGerm S (D.symm z),
      g.val = Germ.ofFun (fun y => (A.trivialization i ⟨y,σ y⟩).2 j) ∧
        v.val g = (A.trivialization i ⟨D.symm z,w⟩).2 j) :
    fderiv ℝ (fun x => F (D.symm x) (σ (D.symm x))) z (R v) = F (D.symm z) w := by
  let G := fun y => (A.trivialization i ⟨y,σ y⟩).2
  let φ := fun p : V m × ModelData.Euclidean r =>
    F (D.symm p.1) ((A.trivialization i).symm (D.symm p.1) p.2)
  let C := A.fiberCoordinates i (D.symm z) hi
  let L := (C.symm.trans (F (D.symm z))).toContinuousLinearEquiv.toContinuousLinearMap
  have hg : DifferentiableAt ℝ (G ∘ D.symm) z :=
    (D.fromBase hs z hz hi).differentiableAt (by simp)
  have he := paramVector D z R hR G hg v (C w) h
  have hzero : (G ∘ D.symm) z = 0 := by
    change C (σ (D.symm z)) = 0
    rw [h0,map_zero]
  have ho : IsOpen (A.baseSet i) := by
    rw [← A.trivialization_baseSet i]
    exact (A.trivialization i).open_baseSet
  have ev := (D.symm.continuousAt hz).eventually (ho.eventually_mem hi)
  have hp : ∀ᶠ x in 𝓝 z, φ (x,0) = 0 := by
    filter_upwards [ev] with x hx
    change F (D.symm x) ((A.fiberCoordinates i (D.symm x) hx).symm 0) = 0
    rw [map_zero,map_zero]
  have eq : (fun x => F (D.symm x) (σ (D.symm x))) =ᶠ[𝓝 z]
      fun x => φ (x,(G ∘ D.symm) x) := by
    filter_upwards [ev] with x hx
    exact congrArg (F (D.symm x))
      ((A.fiberCoordinates i (D.symm x) hx).symm_apply_apply (σ _)).symm
  rw [eq.fderiv_eq,derivativeChange z (G ∘ D.symm) φ L hg hzero
    (hF.differentiableAt (by simp)) hp (fun _ => rfl),ContinuousLinearMap.comp_apply,he]
  exact congrArg (F (D.symm z)) (C.symm_apply_apply w)

theorem paramCompatible (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m)
    (hF : Trivializes D B F) (z : V m) (hz : ‖z‖ ≤ 1)
    (R : TangentSpace S (D.symm z) ≃ₗ[ℝ] V m) (hR : Param D z R) :
    Compatible D B F (D.symm z) R := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  intro σ A hA v
  obtain ⟨i,hi⟩ := B.quotient.bundle.covers (D.symm z)
  rw [D.right_inv (D.covers z hz)]
  exact sectionDerivative D B.quotient.bundle F σ.val z (D.covers z hz) R hR i hi
    (σ.property i) hA.1 ((hF z hz i hi).1 0) v (A v) (fun j => by
      obtain ⟨g,hg,he⟩ := hA.2.2 i hi j
      exact ⟨g,hg,he v⟩)

end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds BundleDefs DoubleData Filter Topology Set OrientationData
open scoped ContDiff
noncomputable section
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    {B : NormalBundle S T f} (D : Disk S)
set_option maxHeartbeats 500000 in
/- Specializing to submodules here keeps the additive instances used by point derivations in the application below. -/
theorem subCompare {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (X : Submodule ℝ Y) (W : Submodule ℝ Z)
    (e : Module.Basis (Fin m ⊕ Fin m) ℝ W)
    (p q : Module.Basis (Fin m) ℝ X)
    (I L K : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (C : V m →ₗ[ℝ] V m)
    (F : (W ⧸ LinearMap.range I) ≃ₗ[ℝ] V m) (A : X →ₗ[ℝ] (W ⧸ LinearMap.range I)) :
    Function.Bijective A →
    (LinearMap.range I).mkQ.comp L = A →
    (∀ v, (LinearMap.range I).mkQ (K v) = F.symm (R v)) →
    (∀ v, C (R v) = F (A v)) → ∀ ε : ℝ, ε * ε = 1 →
    zeroSign (m := m) (V := X) (W := W) e q I K = ε →
    Function.Bijective C ∧ Real.sign (LinearMap.det C) =
      ε * zeroSign (m := m) (V := X) (W := W) e p I L :=
  compareLinear (X := X) (W := W) (m := m) e p q I L K R C F A
set_option maxHeartbeats 320000 in
theorem compareAt (t : DetData.SmoothOrientation T) (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m)
    (y : M) (R : TangentSpace S y ≃ₗ[ℝ] V m) (ε : ℝ) (he : ε * ε = 1)
    (hc : Compatible D B F y R) (ho : OrientedAt B t F y R ε)
    (σ : NormalSection B) (s : ℝ) (hs : HasZeroSign B t σ y s) :
    let C := fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph y)
    Function.Bijective C ∧ Real.sign (LinearMap.det C.toLinearMap) = ε * s := by
  obtain ⟨A,L,p,e,hA,hL,hp,hsign⟩ := hs
  obtain ⟨q,K,hK,hε⟩ := ho e hp
  let C := fderiv ℝ (coords D σ F) (D.toOpenPartialHomeomorph y)
  have hC (v) : C (R v) = F y (A v) := hc σ A hA v
  rw [← hsign]
  exact subCompare (m := m) (TangentData.pointDerivations (TangentData.germEvaluation S y))
    (TangentData.pointDerivations (TangentData.germEvaluation T (f y)))
    (e.reindex finSumFinEquiv.symm) p q (B.differential y) L K R C.toLinearMap
    (F y) A hA.2.1 hL hK hC ε he hε

end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds OrientationData DoubleData Module Filter Topology Set

noncomputable section
universe u
variable {m : ℕ}
section Algebra
variable {X W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]

theorem joinedBasis (q : Basis (Fin m) ℝ X)
    (A K : X →ₗ[ℝ] W) (ha : Function.Injective A)
    (hk : Function.Bijective ((LinearMap.range A).mkQ.comp K)) :
    ∃ b : Basis (Fin m ⊕ Fin m) ℝ W, ∀ E : Basis (Fin m ⊕ Fin m) ℝ W,
      zeroSign E q A K = Real.sign (E.det b) := by
  let L := A.coprod K
  have hl : Function.Bijective L := by
    constructor
    · apply (injective_iff_map_eq_zero L).mpr
      rintro ⟨x,y⟩ h
      change A x + K y = 0 at h
      have hq := congrArg (LinearMap.range A).mkQ h
      rw [map_add,map_zero,show (LinearMap.range A).mkQ (A x) = 0 by simp,zero_add] at hq
      have hy : y = 0 := hk.1 (hq.trans (map_zero _).symm)
      subst y
      rw [map_zero,add_zero] at h
      have hx : x = 0 := ha (h.trans (map_zero _).symm)
      subst x
      rfl
    · intro w
      obtain ⟨y,hy⟩ := hk.2 ((LinearMap.range A).mkQ w)
      have hw : w - K y ∈ LinearMap.range A := by
        rw [← Submodule.ker_mkQ (LinearMap.range A),LinearMap.mem_ker,map_sub,sub_eq_zero]
        exact hy.symm
      obtain ⟨x,hx⟩ := hw
      exact ⟨(x,y),show A x + K y = w by rw [hx,sub_add_cancel]⟩
  let b := (q.prod q).map (LinearEquiv.ofBijective L hl)
  refine ⟨b,fun E => ?_⟩
  have mat : joinFrames (LinearMap.toMatrix q E A) (LinearMap.toMatrix q E K) =
      E.toMatrix b := by
    ext i j
    cases j <;> simp [joinFrames,LinearMap.toMatrix_apply,Basis.toMatrix_apply,
      b,Basis.prod_apply, L]
  unfold zeroSign orderedSign
  rw [mat,Basis.det_apply]

theorem detReindex {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (e f : Basis (Fin n) ℝ W) (s : Fin n ≃ ι) :
    (e.reindex s).det (f.reindex s) = e.det f := by
  rw [Basis.det_apply,Basis.det_apply,← Matrix.det_reindex_self s (e.toMatrix f)]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply,Matrix.reindex_apply]

theorem signedBasisChange {n : ℕ} (e f : Basis (Fin n) ℝ W)
    (o : Module.Ray ℝ (⋀[ℝ]^n W)) (a b : ℝ)
    (ha : IsPositive o (a • exteriorPower.ιMulti ℝ n e))
    (hb : IsPositive o (b • exteriorPower.ιMulti ℝ n f))
    (h1 : Real.sign a = a) (h2 : Real.sign b = b) :
    a = b * Real.sign (e.det f) := by
  obtain ⟨he,he'⟩ := ha
  obtain ⟨hf,hf'⟩ := hb
  obtain ⟨r,hr,eq⟩ := (OrientationResults.positive_iff_pos_smul _ he _).mp
    ⟨hf,hf'.trans he'.symm⟩
  have t := congrArg (exteriorPower.alternatingMapLinearEquiv e.det) eq
  rw [map_smul,map_smul,map_smul,exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,Basis.det_self,smul_eq_mul,smul_eq_mul,
    smul_eq_mul,mul_one] at t
  have h := congrArg Real.sign t
  rw [signProduct,signProduct,h1,h2,Real.sign_of_pos hr,one_mul] at h
  exact h.symm

/- The ambient chart may have either orientation. The factor a corrects its sign before comparing with the lifted frame. -/
def FrameSign (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m) (ε : ℝ) : Prop :=
  ∃ (e : Basis (Fin (m+m)) ℝ W) (a : ℝ) (q : Basis (Fin m) ℝ X) (K : X →ₗ[ℝ] W),
    Real.sign a = a ∧ IsPositive o (a • exteriorPower.ιMulti ℝ (m+m) e) ∧
    (∀ v, (LinearMap.range A).mkQ (K v) = F.symm (R v)) ∧
    a * zeroSign (e.reindex finSumFinEquiv.symm) q A K = ε

variable {o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)} {A : X →ₗ[ℝ] W}
    {R : X ≃ₗ[ℝ] V m} {F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m} {ε : ℝ}

theorem FrameSign.value (h : FrameSign o A R F ε) (ha : Function.Injective A)
    (f : Basis (Fin (m+m)) ℝ W) (b : ℝ) (hb : Real.sign b = b)
    (hp : IsPositive o (b • exteriorPower.ιMulti ℝ (m+m) f)) :
    ∃ (q : Basis (Fin m) ℝ X) (K : X →ₗ[ℝ] W),
      (∀ v, (LinearMap.range A).mkQ (K v) = F.symm (R v)) ∧
      b * zeroSign (f.reindex finSumFinEquiv.symm) q A K = ε := by
  obtain ⟨e,a,q,K,hs,he,hk,rfl⟩ := h
  have bij : Function.Bijective ((LinearMap.range A).mkQ.comp K) := by
    have eq : ⇑((LinearMap.range A).mkQ.comp K) = F.symm ∘ R := funext hk
    rw [eq]
    exact F.symm.bijective.comp R.bijective
  obtain ⟨u,hu⟩ := joinedBasis q A K ha bij
  refine ⟨q,K,hk,?_⟩
  rw [hu,hu,← Basis.det_mul_det (e.reindex finSumFinEquiv.symm) (f.reindex finSumFinEquiv.symm) u,
    detReindex,signProduct,← mul_assoc,signedBasisChange e f o a b he hp hs hb]
  rcases Real.sign_apply_eq_of_ne_zero _ (e.isUnit_det f).ne_zero with h|h <;> rw [h] <;> ring

theorem FrameSign.unique {δ : ℝ} (h : FrameSign o A R F ε) (ha : Function.Injective A)
    (h' : FrameSign o A R F δ) : ε = δ := by
  obtain ⟨e,a,q,K,hs,he,hk,rfl⟩ := h'
  obtain ⟨p,L,hl,rfl⟩ := h.value ha e a hs he
  exact congrArg (a * ·) (DDoubles.independent _ p q A L K
    (LinearMap.ext fun v => (hl v).trans (hk v).symm))

theorem FrameSign.square (h : FrameSign o A R F ε) (ha : Function.Injective A) :
    ε * ε = 1 := by
  obtain ⟨e,a,q,K,hs,he,hk,rfl⟩ := h
  have bij : Function.Bijective ((LinearMap.range A).mkQ.comp K) := by
    have eq : ⇑((LinearMap.range A).mkQ.comp K) = F.symm ∘ R := funext hk
    rw [eq]
    exact F.symm.bijective.comp R.bijective
  obtain ⟨u,hu⟩ := joinedBasis q A K ha bij
  have hn : a ≠ 0 := by
    intro eq
    exact he.choose (by rw [eq,zero_smul])
  rw [hu]
  rcases Real.sign_apply_eq_of_ne_zero _ hn with h1|h1 <;>
    rcases Real.sign_apply_eq_of_ne_zero _ (((e.reindex finSumFinEquiv.symm).isUnit_det u).ne_zero)
      with h2|h2 <;> rw [← hs,h1,h2] <;> norm_num

end Algebra

section RightInverse

theorem localRightInverse {Y Z : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (Q : V m → Y →L[ℝ] Z) (z : V m)
    (hc : ContinuousAt Q z) (hs : Function.Surjective (Q z)) :
    ∃ L : V m → Z →L[ℝ] Y, ContinuousAt L z ∧ ∀ᶠ x in 𝓝 z, ∀ v, Q x (L x v) = v := by
  obtain ⟨g,hg⟩ := (Q z).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hs)
  let G := g.toContinuousLinearMap
  let U := fun x => (Q x).comp G
  have hu : ContinuousAt U z := hc.clm_comp continuousAt_const
  have hi : (U z).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ Z,?_⟩
    apply ContinuousLinearMap.ext
    exact fun v => (LinearMap.congr_fun hg v).symm
  refine ⟨fun x => G.comp (U x).inverse,
    continuousAt_const.clm_comp ((hi.contDiffAt_map_inverse (n := 1)).continuousAt.comp hu),?_⟩
  filter_upwards [hu.eventually hi.eventually_nhds] with x hx
  intro v
  change U x ((U x).inverse v) = v
  obtain ⟨e,he⟩ := hx
  rw [← he, ContinuousLinearMap.inverse_equiv]
  exact e.apply_symm_apply v

end RightInverse

section InSubmodules
variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (X : Submodule ℝ Y) (W : Submodule ℝ Z)

def Good (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m) (ε : ℝ) : Prop :=
  FrameSign (X := X) (W := W) (m := m) o A R F ε

theorem good_unique (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m) (ε δ : ℝ)
    (ha : Function.Injective A) (h : Good X W o A R F ε) (h' : Good X W o A R F δ) : ε = δ :=
  FrameSign.unique (X := X) (W := W) (A := A) (R := R) (F := F) (o := o) h ha h'

theorem good_value (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m) (ε : ℝ)
    (ha : Function.Injective A) (h : Good X W o A R F ε) :
    ε * ε = 1 ∧ ∀ e : Basis (Fin (m+m)) ℝ W,
      IsPositive o (exteriorPower.ιMulti ℝ (m+m) e) →
      ∃ (q : Basis (Fin m) ℝ X) (K : X →ₗ[ℝ] W),
        (∀ v, (LinearMap.range A).mkQ (K v) = F.symm (R v)) ∧
        zeroSign (m := m) (V := X) (W := W) (e.reindex finSumFinEquiv.symm) q A K = ε := by
  have hh : FrameSign (X := X) (W := W) (m := m) o A R F ε := h
  refine ⟨hh.square ha,fun e he => ?_⟩
  obtain ⟨q,K,hK,heq⟩ := hh.value ha e 1 Real.sign_one (by rwa [one_smul])
  rw [one_mul] at heq
  exact ⟨q,K,hK,heq⟩

end InSubmodules

theorem propagate {Z : Type*} [TopologicalSpace Z] {U : Set Z} (hu : IsPreconnected U)
    (P : Z → ℝ → Prop)
    (unique : ∀ z ∈ U, ∀ a b, P z a → P z b → a = b)
    (h : ∀ z ∈ U, ∃ a, ∀ᶠ x in 𝓝 z, P x a) :
    ∃ a, ∀ z ∈ U, P z a := by
  classical
  by_cases hn : U.Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨a,ha⟩ := h z hz
    refine ⟨a,fun y hy => ?_⟩
    let L := interior {x | P x a}
    let R := ⋃ b : {b : ℝ // b ≠ a}, interior {x | P x b.val}
    have sub : U ⊆ L ∪ R := by
      intro x hx
      obtain ⟨b,hb⟩ := h x hx
      by_cases he : b = a
      · subst b
        exact Or.inl (mem_interior_iff_mem_nhds.mpr hb)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨b,he⟩,mem_interior_iff_mem_nhds.mpr hb⟩)
    rcases sub hy with hL|hR
    · exact interior_subset (s := {x | P x a}) hL
    · obtain ⟨x,hx,hxl,hxr⟩ := hu L R isOpen_interior (isOpen_iUnion fun _ => isOpen_interior)
        sub ⟨z,hz,mem_interior_iff_mem_nhds.mpr ha⟩ ⟨y,hy,hR⟩
      obtain ⟨b,hb⟩ := mem_iUnion.mp hxr
      exact (b.property (unique x hx _ _ (interior_subset (s := {x | P x b.val}) hb) (interior_subset (s := {x | P x a}) hxl))).elim
  · exact ⟨0,fun z hz => (hn ⟨z,hz⟩).elim⟩

end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds OrientationData DoubleData Module Filter Topology Set
noncomputable section
universe u
variable {m : ℕ}

def diskBasisStd (m : ℕ) : Basis (Fin m) ℝ (V m) :=
  (Pi.basisFun ℝ (Fin m)).map (EuclideanSpace.equiv (Fin m) ℝ).symm.toLinearEquiv

def modelBasis (m : ℕ) : Basis (Fin m ⊕ Fin m) ℝ (P (m+m)) :=
  (Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm

def orientMatrix (I L : V m →L[ℝ] P (m+m)) :=
  joinFrames (LinearMap.toMatrix (diskBasisStd m) (modelBasis m) I.toLinearMap)
    (LinearMap.toMatrix (diskBasisStd m) (modelBasis m) L.toLinearMap)

theorem orientContinuous (m : ℕ) : Continuous (fun p :
    (V m →L[ℝ] P (m+m)) × (V m →L[ℝ] P (m+m)) => (orientMatrix p.1 p.2).det) := by
  apply Continuous.matrix_det
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  let e := ((modelBasis m).coord i).toContinuousLinearMap
  cases j with
  | inl j =>
    simp only [orientMatrix,joinFrames,Matrix.of_apply,Sum.elim_inl,LinearMap.toMatrix_apply]
    exact e.continuous.comp (continuous_fst.clm_apply (continuous_const (y := diskBasisStd m j)))
  | inr j =>
    simp only [orientMatrix,joinFrames,Matrix.of_apply,Sum.elim_inr,LinearMap.toMatrix_apply]
    exact e.continuous.comp (continuous_snd.clm_apply (continuous_const (y := diskBasisStd m j)))

section Linear
variable {X W : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup W] [Module ℝ W]
    (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m)
    (C : W ≃ₗ[ℝ] P (m+m))

theorem coordFrameSign (a : ℝ) (hs : Real.sign a = a)
    (hp : IsPositive o (a • exteriorPower.ιMulti ℝ (m+m)
      ((Pi.basisFun ℝ (Fin (m+m))).map C.symm)))
    (I L : V m →L[ℝ] P (m+m))
    (hi : ∀ v, I (R v) = C (A v))
    (hl : ∀ v, F ((LinearMap.range A).mkQ (C.symm (L v))) = v) :
    FrameSign o A R F (a * Real.sign (orientMatrix I L).det) := by
  let K := C.symm.toLinearMap.comp (L.toLinearMap.comp R.toLinearMap)
  let q := (diskBasisStd m).map R.symm
  let e := (Pi.basisFun ℝ (Fin (m+m))).map C.symm
  refine ⟨e,a,q,K,hs,hp,fun v => F.injective ?_,?_⟩
  · rw [LinearEquiv.apply_symm_apply]
    exact hl (R v)
  · have hmat : ∀ (B : X →ₗ[ℝ] W) (J : V m →L[ℝ] P (m+m)),
        (∀ v, J (R v) = C (B v)) →
        LinearMap.toMatrix q (e.reindex finSumFinEquiv.symm) B =
          LinearMap.toMatrix (diskBasisStd m) (modelBasis m) J.toLinearMap := by
      intro B J h
      ext i j
      have eq := h (R.symm (diskBasisStd m j))
      rw [LinearEquiv.apply_symm_apply] at eq
      simp [q,e,modelBasis,LinearMap.toMatrix_apply,← eq]
    unfold zeroSign orderedSign orientMatrix
    rw [hmat A I hi,hmat K L (fun v => (C.apply_symm_apply _).symm)]
end Linear

section Sub
variable {Y Z : Type*} [AddCommGroup Y] [Module ℝ Y] [AddCommGroup Z] [Module ℝ Z]
    (X : Submodule ℝ Y) (W : Submodule ℝ Z)

theorem subFrameSign (o : Module.Ray ℝ (⋀[ℝ]^(m+m) W)) (A : X →ₗ[ℝ] W)
    (R : X ≃ₗ[ℝ] V m) (F : (W ⧸ LinearMap.range A) ≃ₗ[ℝ] V m)
    (C : W ≃ₗ[ℝ] P (m+m)) (a : ℝ) (hs : Real.sign a = a)
    (hp : IsPositive o (a • exteriorPower.ιMulti ℝ (m+m)
      ((Pi.basisFun ℝ (Fin (m+m))).map C.symm)))
    (I L : V m →L[ℝ] P (m+m))
    (hi : ∀ v, I (R v) = C (A v))
    (hl : ∀ v, F ((LinearMap.range A).mkQ (C.symm (L v))) = v) :
    Good X W o A R F (a * Real.sign (orientMatrix I L).det) :=
  coordFrameSign (X := X) (W := W) o A R F C a hs hp I L hi hl

end Sub

theorem stableSign {g : V m → ℝ} {z : V m} (hg : ContinuousAt g z) (hn : g z ≠ 0) :
    ∀ᶠ x in 𝓝 z, Real.sign (g x) = Real.sign (g z) := by
  rcases hn.lt_or_gt with h|h
  · filter_upwards [hg.eventually (gt_mem_nhds h)] with x hx
    rw [Real.sign_of_neg hx,Real.sign_of_neg h]
  · filter_upwards [hg.eventually (lt_mem_nhds h)] with x hx
    rw [Real.sign_of_pos hx,Real.sign_of_pos h]


end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds BundleDefs DoubleData Filter Topology Set OrientationData TangentBundleData
open scoped ContDiff
noncomputable section
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    (D : Disk S)

theorem normalSmooth (B : NormalBundle S T f) : IsSmooth S T f := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  exact manifoldContDiff_comp _ _ _ _
    B.ambientRealization.space.bundle.totalManifold.smoothStructure.property.1.1 _ _
    (manifoldContDiff_comp _ _ _ _ B.pullback.space.bundle.totalManifold.smoothStructure.property.1.1
      _ _ B.pullback.space.bundle.zero_smooth B.pullback.canonical_smooth)
    B.ambientRealization.space.bundle.projection_smooth

variable (B : NormalBundle S T f) (c : BundleOperationsData.TangentIndex T)


include B in
theorem chartSmooth : BundleData.SmoothOnBase S (fun y => (c.val (f y)).val)
    (f ⁻¹' c.val.source) := by
  intro y hy
  have h := normalSmooth B y
  exact ⟨continuous_subtype_val.continuousAt.comp ((c.val.continuousAt hy).comp h.1),
    fun a ha hya => h.2 a ha c.val c.property hya hy⟩

def injection (f : M → N) (c : BundleOperationsData.TangentIndex T) (x : V m) : V m →L[ℝ] P (m+m) :=
  fderiv ℝ (fun y => (c.val (f (D.symm y))).val) x

include B in
theorem injectionContinuous (z : V m) (hz : z ∈ D.target)
    (hc : f (D.symm z) ∈ c.val.source) : ContinuousAt (injection D f c) z := by
  let U := D.target ∩ D.symm ⁻¹' (f ⁻¹' c.val.source)
  have hu : IsOpen U := D.symm.isOpen_inter_preimage
    (c.val.open_source.preimage (continuous_iff_continuousAt.mpr (fun y => (normalSmooth B y).1)))
  have h : ContDiffOn ℝ ∞ (fun y => (c.val (f (D.symm y))).val) U :=
    fun x hx => (D.fromBase (chartSmooth B c) x hx.1 hx.2).contDiffWithinAt
  exact (h.fderiv_of_isOpen hu (m := ∞) (by simp)).continuousOn.continuousAt
    (hu.mem_nhds ⟨hz,hc⟩)

theorem injectionApply (z : V m) (hz : z ∈ D.target)
    (hc : f (D.symm z) ∈ c.val.source)
    (R : TangentSpace S (D.symm z) ≃ₗ[ℝ] V m) (hR : Param D z R)
    (v : TangentSpace S (D.symm z)) :
    injection D f c z (R v) =
      B.ambientTangent.fiberCoordinates.equiv c.val c.property _ hc (B.differential _ v) := by
  let G := fun y => (c.val (f y)).val
  have hg := chartSmooth B c
  have h := D.fromBase hg z hz hc
  apply paramVector D z R hR G (h.differentiableAt (by simp)) v
  intro j
  obtain ⟨xs,hx,he⟩ := B.ambientTangent.fiberCoordinates.isCoordinates c.val c.property _ hc
  have hs : FrameData.VectorSmoothAt S.smoothStructure.val G (D.symm z) := hg _ hc
  have hj := hs.postcomp (h := fun w => w j) (contDiff_apply ℝ _ j)
  let g : TangentData.SmoothGerm S (D.symm z) :=
    ⟨Germ.ofFun (fun y => G y j), (mem_smoothGermAlgebra_iff S _ _).mpr
      ⟨_,(scalarContDiffAt_iff _ _ _ _).mpr hj,rfl⟩⟩
  refine ⟨g,rfl,?_⟩
  rw [he]
  exact (B.isDifferential _ v (xs j) g (fun q => (c.val q).val j) (hx j).symm rfl).symm

abbrev amb (y : M) (h : f y ∈ c.val.source) :=
  B.ambientTangent.fiberCoordinates.equiv c.val c.property _ h

abbrev project (y : M) :=
  QuotientData.quotientProjection (E := fun p => TangentSpace T (f p))
    (fun p => LinearMap.range (B.differential p)) y

open Classical in
def projection (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) (x : V m) : P (m+m) →L[ℝ] V m :=
  let y := D.symm x
  if h : f y ∈ c.val.source then
    ((F y).toLinearMap.comp ((project B y).comp (amb B c y h).symm.toLinearMap)).toContinuousLinearMap
  else 0

theorem projectionApply (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) (x : V m)
    (h : f (D.symm x) ∈ c.val.source) (v : P (m+m)) :
    projection D B c F x v = F (D.symm x)
      (project B (D.symm x) ((amb B c (D.symm x) h).symm v)) := by
  simp only [projection,dite_eq_left h]
  rfl

theorem projectionSurj (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m) (x : V m)
    (h : f (D.symm x) ∈ c.val.source) : Function.Surjective (projection D B c F x) := by
  intro v
  obtain ⟨w,hw⟩ := (F (D.symm x)).surjective v
  obtain ⟨u,hu⟩ := (show Function.Surjective (project B (D.symm x)) from
    Submodule.mkQ_surjective _) w
  exact ⟨amb B c (D.symm x) h u,by rw [projectionApply D B c F x h,LinearEquiv.symm_apply_apply,hu,hw]⟩

theorem pullbackCoord (y : M) (hy : f y ∈ c.val.source) :
    letI := B.ambientRealization.space.topology
    letI := B.pullback.space.topology
    y ∈ B.pullback.space.bundle.baseSet c ∧ ∀ v,
      (B.pullback.space.bundle.trivialization c).symm y v = (amb B c y hy).symm v := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  have h : f y ∈ B.ambientRealization.space.bundle.baseSet c := by
    rwa [B.ambientRealization.baseSet]
  have h' : y ∈ B.pullback.space.bundle.baseSet c := by
    rw [B.pullback.baseSet]
    exact h
  refine ⟨h',fun v => ?_⟩
  apply (B.pullback.space.bundle.fiberCoordinates c y h').injective
  rw [← BundleData.SmoothVectorBundle.fiberCoordinates_symm_apply _ _ _ h',
    LinearEquiv.apply_symm_apply,BundleData.SmoothVectorBundle.fiberCoordinates_apply,
    B.pullback.coordinates c y h,B.ambientRealization.coordinates c _ hy]
  exact ((amb B c y hy).apply_symm_apply v).symm

include B in
theorem chartDomain (z : V m) (hz : z ∈ D.target) (hc : f (D.symm z) ∈ c.val.source) :
    ∀ᶠ x in 𝓝 z, f (D.symm x) ∈ c.val.source :=
  ((normalSmooth B _).1.comp (f := D.symm) (D.symm.continuousAt hz)).eventually
    (c.val.open_source.eventually_mem hc)

set_option maxHeartbeats 500000 in
theorem projectionContinuous (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m)
    (hF : Trivializes D B F) (z : V m) (hz : ‖z‖ ≤ 1)
    (hc : f (D.symm z) ∈ c.val.source) : ContinuousAt (projection D B c F) z := by
  let := B.ambientRealization.space.topology
  let := B.pullback.space.topology
  let := B.quotient.topology
  let A := B.pullback.space.bundle
  let C := B.quotient.bundle
  let y := D.symm z
  obtain ⟨i,hi⟩ := C.covers y
  have ht := D.covers z hz
  have ho : IsOpen (C.baseSet i) := by
    rw [← C.trivialization_baseSet i]
    exact (C.trivialization i).open_baseSet
  apply continuousAt_clm_apply.mpr
  intro v
  let u := fun y => (A.trivialization c).symm y v
  let g : M → Bundle.TotalSpace (P (m+m)) (fun y => TangentSpace T (f y)) :=
    fun y => ⟨y,u y⟩
  have hg : ContinuousAt g y := by
    have h : y ∈ A.baseSet c := (pullbackCoord B c y hc).1
    have h' : y ∈ (A.trivialization c).baseSet := by rwa [A.trivialization_baseSet]
    apply ((A.trivialization c).continuousAt_symm_prodMk_left (v := v) h').congr_of_eventuallyEq
    filter_upwards [(A.trivialization c).open_baseSet.eventually_mem h'] with p hp
    exact (A.trivialization c).mk_symm hp v
  let H := fun y => (C.trivialization i ⟨y,project B y (u y)⟩).2
  have hH : ContinuousAt H y :=
    (Frames.trivializationCoordinates_smoothAt C i ⟨y, project B y (u y)⟩ hi).1.comp
      (f := fun y => (⟨y,project B y (u y)⟩ : Bundle.TotalSpace (P ((m+m)-m)) (NormalFiber B))) ((B.quotient.projection_smooth (g y)).1.comp (f := g) hg)
  have hφ := ((hF z hz i hi).1 (H y)).continuousAt
  apply (hφ.comp (f := fun x => (x,H (D.symm x)))
    (continuousAt_id.prodMk (hH.comp (f := D.symm) (D.symm.continuousAt ht)))).congr_of_eventuallyEq
  filter_upwards [chartDomain D B c z ht hc,(D.symm.continuousAt ht).eventually
    (ho.eventually_mem hi)] with x hx hx'
  rw [projectionApply D B c F x hx]
  change _ = F (D.symm x) ((C.fiberCoordinates i (D.symm x) hx').symm
    ((C.fiberCoordinates i (D.symm x) hx') (project B (D.symm x) (u (D.symm x)))))
  rw [LinearEquiv.symm_apply_apply,show u (D.symm x) = _ from (pullbackCoord B c _ hx).2 v]

end
end JointTopology.CancelFrame

namespace JointTopology.CancelFrame
open SmoothManifolds BundleDefs DoubleData Filter Topology Set OrientationData OrientationResults
open scoped ContDiff
noncomputable section
universe u
variable {m : ℕ} {k l : ModelKind} {M N : Type u} [TopologicalSpace M]
    [TopologicalSpace N] {S : Manifold m k M} {T : Manifold (m+m) l N} {f : M → N}
    (D : Disk S) (B : NormalBundle S T f) (t : DetData.SmoothOrientation T)
    (F : ∀ y, NormalFiber B y ≃ₗ[ℝ] V m)

abbrev tangentSub {n : ℕ} {a : ModelKind} {Y : Type u} [TopologicalSpace Y]
    (S : Manifold n a Y) (y : Y) := TangentData.pointDerivations (TangentData.germEvaluation S y)

def Valid (z : V m) (ε : ℝ) : Prop :=
  ∀ R, Param D z R →
    Good (m := m) (tangentSub S (D.symm z)) (tangentSub T (f (D.symm z)))
      (t.val (f (D.symm z))) (B.differential (D.symm z)) R (F (D.symm z)) ε

theorem validUnique (z : V m) (hz : z ∈ D.target) (a b : ℝ)
    (ha : Valid D B t F z a) (hb : Valid D B t F z b) : a = b := by
  obtain ⟨R,hR⟩ := existsParam D z hz
  exact good_unique (m := m) (tangentSub S (D.symm z)) (tangentSub T (f (D.symm z)))
    (t.val (f (D.symm z))) (B.differential (D.symm z)) R (F (D.symm z)) a b
    (B.injective _) (ha R hR) (hb R hR)

theorem validValue (z : V m) (hz : z ∈ D.target) (a : ℝ)
    (ha : Valid D B t F z a) :
    a * a = 1 ∧ ∃ R, Param D z R ∧ OrientedAt B t F (D.symm z) R a := by
  obtain ⟨R,hR⟩ := existsParam D z hz
  have h := good_value (m := m) (tangentSub S (D.symm z)) (tangentSub T (f (D.symm z)))
    (t.val (f (D.symm z))) (B.differential (D.symm z)) R (F (D.symm z)) a
    (B.injective _) (ha R hR)
  exact ⟨h.1,R,hR,h.2⟩

variable (c : BundleOperationsData.TangentIndex T)

set_option maxHeartbeats 650000 in
theorem chartOrientation (z : V m) (hz : z ∈ D.target)
    (hc : f (D.symm z) ∈ c.val.source) :
    ∃ a : ℝ, Real.sign a = a ∧ ∀ᶠ x in 𝓝 z, ∃ h : f (D.symm x) ∈ c.val.source,
      IsPositive (t.val (f (D.symm x))) (a • coordinateVector B.ambientTangent.fiberCoordinates
        c.val c.property ⟨f (D.symm x),h⟩) := by
  let K := B.ambientTangent.fiberCoordinates
  let p : c.val.source := ⟨f (D.symm z),hc⟩
  let s := chartSign K t.val c.val c.property
  obtain ⟨U,ho,hp,he⟩ := (chartSign_locallyConstant K t.val t.property c.val c.property).exists_open p
  refine ⟨signValue (s p),by cases (s p) <;> simp [signValue,Real.sign_neg],?_⟩
  have hU := IsOpen.isOpenMap_subtype_val c.val.open_source U ho
  have hf := (normalSmooth B (D.symm z)).1.comp (f := D.symm) (D.symm.continuousAt hz)
  filter_upwards [hf.eventually (hU.eventually_mem ⟨p,hp,rfl⟩)] with x hx
  obtain ⟨q,hq,eq⟩ := hx
  change q.val = f (D.symm x) at eq
  have h : f (D.symm x) ∈ c.val.source := eq ▸ q.property
  refine ⟨h,?_⟩
  have hq' : (⟨f (D.symm x),h⟩ : c.val.source) ∈ U :=
    (show q = ⟨f (D.symm x),h⟩ from Subtype.ext eq) ▸ hq
  have heq : s ⟨f (D.symm x),h⟩ = s p := he _ hq'
  rw [← heq]
  exact chartSign_represents K K t.val c.val c.property ⟨f (D.symm x),h⟩

set_option maxHeartbeats 450000 in
theorem validChart (x : V m) (hx : x ∈ D.target)
    (hc : f (D.symm x) ∈ c.val.source)
    (a : ℝ) (ha : Real.sign a = a)
    (hp : IsPositive (t.val (f (D.symm x))) (a • coordinateVector B.ambientTangent.fiberCoordinates
        c.val c.property ⟨f (D.symm x),hc⟩))
    (L : V m →L[ℝ] P (m+m)) (hl : ∀ v, projection D B c F x (L v) = v) :
    Valid D B t F x (a * Real.sign (orientMatrix (injection D f c x) L).det) := by
  intro R hR
  refine subFrameSign (m := m) (tangentSub S (D.symm x)) (tangentSub T (f (D.symm x)))
    (t.val (f (D.symm x))) (B.differential (D.symm x)) R (F (D.symm x))
    (amb B c (D.symm x) hc) a ha ?_ (injection D f c x) L
    (injectionApply D B c x hx hc R hR) ?_
  · rw [Module.Basis.coe_map]
    exact hp
  · intro v
    exact (projectionApply D B c F x hc (L v)).symm.trans (hl v)

/- Choose lifts in one ambient chart using a continuous local right inverse. The joined determinant is nonzero at the center, so its sign persists near that point. -/
theorem validLocal (hF : Trivializes D B F) (z : V m) (hz : ‖z‖ ≤ 1) :
    ∃ ε, ∀ᶠ x in 𝓝 z, Valid D B t F x ε := by
  obtain ⟨c',hc',hc⟩ := T.smoothStructure.property.1.1 (f (D.symm z))
  let c : BundleOperationsData.TangentIndex T := ⟨c',hc'⟩
  have ht := D.covers z hz
  obtain ⟨L,hL,hl⟩ := localRightInverse (projection D B c F) z
    (projectionContinuous D B c F hF z hz hc) (projectionSurj D B c F z hc)
  obtain ⟨a,ha,hp⟩ := chartOrientation D B t c z ht hc
  let g := fun x => (orientMatrix (injection D f c x) (L x)).det
  have hg : ContinuousAt g z := (orientContinuous m).continuousAt.comp
    (f := fun x => (injection D f c x,L x)) ((injectionContinuous D B c z ht hc).prodMk hL)
  have ev : ∀ᶠ x in 𝓝 z, Valid D B t F x (a * Real.sign (g x)) := by
    filter_upwards [D.open_target.mem_nhds ht,hp,hl] with x hx hpx hlx
    obtain ⟨h,hp'⟩ := hpx
    exact validChart D B t F c x hx h a ha hp' (L x) hlx
  have hn : g z ≠ 0 := by
    intro he
    have h := (validValue D B t F z ht _ ev.self_of_nhds).1
    simp [he] at h
  refine ⟨a * Real.sign (g z),?_⟩
  filter_upwards [ev,stableSign hg hn] with x hx he
  rwa [he] at hx

theorem compareSigns : signComparison.{u} := by
  intro m k l M N _ _ S T f D B t F hF
  let U := Metric.ball (0 : V m) 1
  have sub (z : V m) (hz : z ∈ U) : ‖z‖ < 1 := by simpa using Metric.mem_ball.mp hz
  obtain ⟨ε,hε⟩ := propagate (U := U) (convex_ball _ _).isPreconnected
    (Valid D B t F)
    (fun z hz => validUnique D B t F z (D.covers z (sub z hz).le))
    (fun z hz => validLocal D B t F hF z (sub z hz).le)
  refine ⟨ε,fun σ y hy s hs => ?_⟩
  have aux : ε * ε = 1 ∧ ∃ R, Compatible D B F y R ∧ OrientedAt B t F y R ε := by
    let z := D.toOpenPartialHomeomorph y
    have hz : ‖z‖ < 1 := hy.2
    obtain ⟨he,R,hR,ho⟩ := validValue D B t F z (D.map_source hy.1) ε
      (hε z (Metric.mem_ball.mpr (by simpa using hz)))
    refine ⟨he,?_⟩
    have ev : ∃ R, Compatible D B F (D.symm z) R ∧ OrientedAt B t F (D.symm z) R ε :=
      ⟨R,paramCompatible D F hF z hz.le R hR,ho⟩
    rwa [show D.symm z = y from D.left_inv hy.1] at ev
  obtain ⟨he,R,hc,ho⟩ := aux
  exact compareAt D t F y R ε he hc ho σ s hs

theorem frame : frameType.{u} :=
  frameOfComparison existsFrame compareSigns

end
end JointTopology.CancelFrame
