import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.MapClasses
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.Specs.JointTopology.Differential.DNormalBalance
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalInvariant
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProjectedLocalIndex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DScaledKinkIndex
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Common.DSubbundles
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalParity
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DProperDouble
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch03.InteriorInverse
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products
import MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
import Batteries.Tactic.OpenPrivate
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.FiniteRegularity
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

/-! The sign-balance step of Lemma 5.6. We project one fixed Cartesian
vector throughout. In a chart adapted to this vector, the local kink
changes the signed sum by two in either direction. -/

noncomputable section
namespace JointTopology.NormalIndex
open SmoothManifolds DoubleData SectionData
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable {m : ℕ} {a : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  {S : Manifold m a M} {T : Manifold (m+m) .euclidean N} {f : M → N}
section Cartesian
open DifferenceData NormalParity Filter Topology Set
open scoped ContDiff
local notation "Space" => Ambient m
local notation "Coord" => ModelData.Euclidean (m+m)

private def toPi (m : ℕ) : Ambient m ≃L[ℝ] ModelData.Euclidean (m+m) :=
  PiLp.continuousLinearEquiv 2 ℝ _

variable (B : BundleDefs.NormalBundle S T f) (e : BundleOperationsData.TangentIndex T)
  (he : e.val.source = univ)
private def cart (e : BundleOperationsData.TangentIndex T) (z : N) : Space :=
  (toPi m).symm (e.val z).val

include he in
private lemma cart_inj : Function.Injective (cart e) := by
  intro x y h
  exact e.val.injOn (by rw [he]; trivial) (by rw [he]; trivial)
    (Subtype.ext ((toPi m).symm.injective h))

private def trivialize (B : BundleDefs.NormalBundle S T f)
    (e : BundleOperationsData.TangentIndex T) (he : e.val.source = univ) (z : N) :
    TangentData.TangentSpace T z ≃ₗ[ℝ] Space :=
  (B.ambientTangent.fiberCoordinates.equiv e.val e.property z
    (by rw [he]; trivial)).trans (toPi m).symm.toLinearEquiv

private def plane (B : BundleDefs.NormalBundle S T f)
    (e : BundleOperationsData.TangentIndex T) (he : e.val.source = univ) (x : M) :=
  (LinearMap.range (B.differential x)).map (trivialize B e he (f x)).toLinearMap

private lemma plane_at (hf : IsSmooth S T f) {x : M} {z : N}
    {L : TangentData.TangentSpace S x →ₗ[ℝ] TangentData.TangentSpace T z}
    (hL : AtValue S T f x z L) :
    plane B e he x = (LinearMap.range L).map (trivialize B e he z).toLinearMap := by
  obtain ⟨rfl,hL⟩ := hL
  change DifferentialData.IsDifferential S T f x L at hL
  rw [(differential_exists S T f hf x).unique hL (B.isDifferential x)]
  rfl

private lemma cart_compl (hf : IsSmooth S T f)
    (hd : ∀ x y, DoublePair f x y → TransverseDouble S T f x y)
    (x y : M) (h : DoublePair (cart e ∘ f) x y) :
    IsCompl (plane B e he x) (plane B e he y) := by
  obtain ⟨_,A,D,hA,hD,hc⟩ := hd x y ⟨h.1,cart_inj e he h.2⟩
  rw [plane_at B e he hf hA, plane_at B e he hf hD]
  exact Submodule.isCompl_map _ hc

private def residual (P : M → Submodule ℝ Space) (w : Coord) (x : M) : Space :=
  (toPi m).symm w - (P x).starProjection ((toPi m).symm w)

private lemma zero_eq (w : Coord) :
    {x | project B e he w x = 0} = {x | residual (plane B e he) w x = 0} := by
  ext x
  let d := B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x) (by rw [he]; trivial)
  let L := trivialize B e he (f x)
  have hl : L (d.symm w) = (toPi m).symm w := by
    change (toPi m).symm (d (d.symm w)) = _
    rw [d.apply_symm_apply]
  change (LinearMap.range (B.differential x)).mkQ (d.symm w) = 0 ↔
    (toPi m).symm w - (plane B e he x).starProjection ((toPi m).symm w) = 0
  refine Iff.trans (show (LinearMap.range (B.differential x)).mkQ (d.symm w) = 0 ↔ d.symm w ∈ LinearMap.range (B.differential x) from Submodule.Quotient.mk_eq_zero _) ?_
  rw [sub_eq_zero, eq_comm (a := (toPi m).symm w),
    Submodule.starProjection_eq_self_iff]
  exact ⟨fun h => ⟨_,h,hl⟩,fun ⟨v,hv,h⟩ => (L.injective (h.trans hl.symm)) ▸ hv⟩

private lemma jacobian_plane (hf : IsSmooth S T f)
    (c : ModelChart m a M) (hc : c ∈ S.smoothStructure.val)
    (x : M) (hx : x ∈ c.source)
    (G : ModelData.Euclidean m → Coord) (hg : ContDiffAt ℝ ∞ G (c x).val)
    (heq : ∀ᶠ y in 𝓝 x, G (c y).val = (e.val (f y)).val) :
    let J := fderiv ℝ ((toPi m).symm ∘ G) (c x).val
    Function.Injective J ∧ range J = ↑(plane B e he x) := by
  let C := B.sourceTangent.fiberCoordinates.equiv c hc x hx
  let D := B.ambientTangent.fiberCoordinates.equiv e.val e.property (f x) (by rw [he]; trivial)
  have hd := hg.differentiableAt (by simp)
  have der : FiniteRegularityData.chartDerivative c e.val f x = fderiv ℝ G (c x).val :=
    FiniteRegularity.coordinateDerivative_eq c _ x hx _ ⟨G,hd.hasFDerivAt,heq⟩
  let J := fderiv ℝ ((toPi m).symm ∘ G) (c x).val
  let L := trivialize B e he (f x)
  have H (v : TangentData.TangentSpace S x) : J (C v) = L (B.differential x v) := by
    have eq := FiniteRegularity.smooth_jacobian_coordinateDerivative S T f hf x
      (B.differential x) (B.isDifferential x) c e.val hc e.property hx (by rw [he]; trivial)
      C D (B.sourceTangent.fiberCoordinates.isCoordinates ..)
      (B.ambientTangent.fiberCoordinates.isCoordinates ..) v
    rw [der] at eq
    unfold J
    rw [fderiv_comp _ (toPi m).symm.differentiable.differentiableAt hd,
      (toPi m).symm.fderiv, ContinuousLinearMap.comp_apply, ← eq]
    rfl
  change Function.Injective J ∧ range J = _
  constructor
  · intro u v huv
    obtain ⟨u,rfl⟩ := C.surjective u
    obtain ⟨v,rfl⟩ := C.surjective v
    rw [H,H] at huv
    exact congrArg C (B.injective x (L.injective huv))
  · ext z
    constructor
    · rintro ⟨w,rfl⟩
      obtain ⟨v,rfl⟩ := C.surjective w
      exact ⟨_,⟨v,rfl⟩,(H v).symm⟩
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨_,H v⟩

private lemma cart_local (hf : IsSmooth S T f) (x : M) :
    ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ g : ModelData.Euclidean m → Space,
      (∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ g z) ∧
      ∀ᶠ y in 𝓝 x, g (c y).val = cart e (f y) ∧
        Function.Injective (fderiv ℝ g (c y).val) ∧
        range (fderiv ℝ g (c y).val) = ↑(plane B e he y) := by
  obtain ⟨c,hc,hx⟩ := S.smoothStructure.property.1.1 x
  obtain ⟨U,ho,hu,G,hg,h⟩ := (hf x).2 c hc e.val e.property hx (by rw [he]; trivial)
  have ct : ContinuousAt (fun y => (c y).val) x :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hx)
  refine ⟨c,hc,hx,(toPi m).symm ∘ G,?_,?_⟩
  · filter_upwards [ho.mem_nhds hu] with z hz
    exact (toPi m).symm.contDiff.contDiffAt.comp z (hg.contDiffAt (ho.mem_nhds hz))
  · filter_upwards [c.open_source.mem_nhds hx,ct.preimage_mem_nhds (ho.mem_nhds hu),
      h.eventuallyEq_nhds] with y hy hyU hyG
    exact ⟨congrArg (toPi m).symm hyG.eq_of_nhds,
      jacobian_plane B e he hf c hc y hy G (hg.contDiffAt (ho.mem_nhds hyU)) hyG⟩

open MeasureTheory
open scoped RealInnerProductSpace
open private sard patch spanning projected smooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral
open private projection vertical from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DNormalParity
local notation "Src" => ModelData.Euclidean m

/-- Test regular values of evaluation on the tangent plane family.
The parameter is expressed in the same coordinates used by project. -/
private lemma tangent_sard (D : Src → Src →L[ℝ] Space) :
    ∀ᵐ w : Coord ∂volume, ∀ z, (∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ D t) →
      ∀ v, D z v = (toPi m).symm w →
        Function.Surjective (fderiv ℝ (fun p : Src × Src => D p.1 p.2) (z,v)) := by
  let U := interior {z | ContDiffAt ℝ ∞ D z}
  let G := fun p : Src × Src => D p.1 p.2
  have hg (p : Src × Src) (hp : p.1 ∈ U) : ContDiffAt ℝ ∞ G p := by
    have hd : ContDiffAt ℝ ∞ D p.1 := interior_subset hp
    exact (hd.comp p contDiffAt_fst).clm_apply contDiffAt_snd
  have ho : IsOpen (Prod.fst ⁻¹' U : Set (Src × Src)) := isOpen_interior.preimage continuous_fst
  filter_upwards [sard ho (toPi m ∘ G)
    (fun p hp => (toPi m).contDiff.contDiffAt.comp p (hg p hp))] with w hw z hz v h
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr hz
  have sur := hw (z,v) hu (by change (toPi m) (D z v) = w; rw [h, (toPi m).apply_symm_apply])
  rw [fderiv_comp _ (toPi m).differentiable.differentiableAt
    ((hg (z,v) hu).differentiableAt (by simp)), (toPi m).fderiv] at sur
  intro q
  obtain ⟨p,hp⟩ := sur (toPi m q)
  exact ⟨p,(toPi m).injective hp⟩

private lemma residual_regular (hf : IsSmooth S T f) :
    ∀ᵐ w : Coord ∂volume, ∀ y ∈ (univ : Set M),
      ∃ C : Sheet S (cart e ∘ f) (residual (plane B e he) w) y,
        range (fderiv ℝ C.g (C.c y).val) = ↑(plane B e he y) := by
  let := S.topologicalManifold.secondCountable
  apply patch isLindelof_univ
  intro x _
  obtain ⟨c,hc,hx,g,hg,h⟩ := cart_local B e he hf x
  let D := fderiv ℝ g
  have ct (y : M) (hy : y ∈ c.source) : ContinuousAt (fun p => (c p).val) y :=
    continuous_subtype_val.continuousAt.comp (c.continuousAt hy)
  have H := (c.open_source.eventually_mem hx).and
    (h.eventually_nhds.and ((ct x hx).eventually hg.eventually_nhds))
  obtain ⟨U,hU,hu⟩ := H.exists_mem
  refine ⟨U,hU,?_⟩
  filter_upwards [tangent_sard D] with w hw y hy
  obtain ⟨hcy,hyf,hyg⟩ := hu y hy
  let z := (c y).val
  have hd : ∀ᶠ t in 𝓝 z, ContDiffAt ℝ ∞ D t :=
    hyg.mono fun _ ht => ht.fderiv_right (by simp)
  obtain ⟨v,hv,hvD⟩ := projection D z hd hyf.self_of_nhds.2.1 ((toPi m).symm w)
  let R := fun t => (toPi m).symm w - D t (v t)
  let s := residual (plane B e he) w
  have eq : ∀ᶠ p in 𝓝 y, g (c p).val = (cart e ∘ f) p ∧ R (c p).val = s p ∧
      ∀ u, ⟪D (c p).val u,s p⟫ = 0 := by
    filter_upwards [hyf,(ct y hcy).eventually hvD] with p hp hpr
    refine ⟨hp.1,congrArg (fun b => (toPi m).symm w - b) (hpr _ hp.2.2).symm,?_⟩
    intro u
    rw [real_inner_comm]
    apply Submodule.starProjection_inner_eq_zero
    exact (show range (D (c p).val) ⊆ ↑(plane B e he p) from hp.2.2.le) (mem_range_self u)
  refine ⟨⟨c,hc,hcy,g,R,?_,eq,hyf.self_of_nhds.2.1,?_⟩,hyf.self_of_nhds.2.2⟩
  · exact (hyg.and (hd.and hv)).mono fun t ht =>
      ⟨ht.1,contDiffAt_const.sub (ht.2.1.clm_apply ht.2.2)⟩
  · intro zero
    exact vertical D v z _ hd.self_of_nhds hv.self_of_nhds
      (hw z hd _ (sub_eq_zero.mp (eq.self_of_nhds.2.1.trans zero)).symm)

omit [TopologicalSpace M] in
private lemma cart_triple (ht : TripleFree f) (i : Function.Injective (cart e)) :
    TripleFree (cart e ∘ f) := by
  intro z
  by_cases hz : ∃ x, cart e (f x) = z
  · obtain ⟨x,rfl⟩ := hz
    rcases ht (f x) with h|⟨u,v,h⟩
    · exact Or.inl (fun _ hp _ hq => h (i hp) (i hq))
    · exact Or.inr ⟨u,v,fun p hp => h p (i hp)⟩
  · exact Or.inl (fun p hp => (hz ⟨p,hp⟩).elim)

private lemma simultaneous (par : parityType.{u}) (hm : 2 ≤ m)
    (hc : IsClosedManifold S) (hf : IsSmooth S T f) (ht : TripleFree f)
    (hd : ∀ x y, DoublePair f x y → TransverseDouble S T f x y) :
    letI := (normal B).topology
    ∃ (w : Coord) (p : BundleDefs.NormalSection B), p.val = project B e he w ∧
      SectionData.Regular (normal B).bundle p.val ∧ Even {x | p.val x = 0}.ncard := by
  let := (normal B).topology
  let Q := (normal B).bundle
  have tangent : TangentImage S (cart e ∘ f) (plane B e he) := by
    intro x
    obtain ⟨c,hc,hx,g,hg,h⟩ := cart_local B e he hf x
    exact ⟨c,hc,hx,g,hg,h.self_of_nhds.2.1,h.mono fun _ hy => ⟨hy.1,hy.2.2⟩⟩
  have hp := par S _ _ hm hc (cart_triple e ht (cart_inj e he)) tangent (cart_compl B e he hf hd)
  obtain ⟨A,hA⟩ := spanning B e he
  obtain ⟨w,hr,hw⟩ := ((projected Q _ A hA).and (residual_regular B e he hf)).exists
  refine ⟨w,⟨project B e he w, smooth Q _ A hA w⟩,rfl,hr,?_⟩
  change Even {x | project B e he w x = 0}.ncard
  rw [zero_eq]
  exact (hp.2 _ (fun x => hw x trivial)).2

end Cartesian
section Adapted
open Filter
open ModelData
open scoped ContDiff Topology

private lemma extendMono {V W Z : Type} [AddCommGroup V] [AddCommGroup W] [AddCommGroup Z]
    [Module ℝ V] [Module ℝ W] [Module ℝ Z] [FiniteDimensional ℝ W] [FiniteDimensional ℝ Z]
    (i : V →ₗ[ℝ] W) (j : V →ₗ[ℝ] Z)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (dim : Module.finrank ℝ W = Module.finrank ℝ Z) :
    ∃ L : W ≃ₗ[ℝ] Z, ∀ v, L (i v) = j v := by
  let A := LinearEquiv.ofFinrankEq W Z dim
  let f := A.toLinearMap.comp i
  let F := LinearEquiv.ofInjective f (A.injective.comp hi)
  let G := LinearEquiv.ofInjective j hj
  obtain ⟨P,hP⟩ := Submodule.exists_linearEquiv_restrict_eq (F.symm.trans G)
  refine ⟨A.trans P,fun v => ?_⟩
  have h := (hP (F v)).symm
  rw [LinearEquiv.trans_apply, F.symm_apply_apply] at h
  exact h

/-- Complete a tangent injection with a prescribed first normal vector. -/
private lemma adapted [NeZero m] (J : ModelData.Euclidean m →L[ℝ] ModelData.Euclidean (m+m))
    (hi : Function.Injective J) {w : ModelData.Euclidean (m+m)} (hw : w ∉ Set.range J) :
    ∃ L : (ModelData.Euclidean m × ModelData.Euclidean m) ≃L[ℝ] ModelData.Euclidean (m+m),
      (∀ u, L (u,0) = J u) ∧ L (0,Pi.single 0 1) = w := by
  let v : ModelData.Euclidean m := Pi.single 0 1
  let i := (LinearMap.id (M := ModelData.Euclidean m) (R := ℝ)).prodMap (LinearMap.toSpanSingleton ℝ _ v)
  let j := J.toLinearMap.coprod (LinearMap.toSpanSingleton ℝ _ w)
  have hii : Function.Injective i := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,t⟩ h
    change (u,t • v) = (0,0) at h
    have ht := congrFun (congrArg Prod.snd h) 0
    have hu : u = 0 := congrArg Prod.fst h
    exact Prod.ext hu (by simpa [v] using ht)
  have hj : Function.Injective j := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨u,t⟩ h
    change J u + t • w = 0 at h
    have ht : t = 0 := by
      by_contra hn
      apply hw
      refine ⟨t⁻¹ • (-u),?_⟩
      rw [map_smul,map_neg,eq_neg_of_add_eq_zero_left h,neg_neg,inv_smul_smul₀ hn]
    subst t
    rw [zero_smul,add_zero] at h
    exact Prod.ext (hi (h.trans (map_zero J).symm)) rfl
  obtain ⟨L,hL⟩ := extendMono i j hii hj (by simp [Module.finrank_prod,ModelData.Euclidean])
  refine ⟨L.toContinuousLinearEquiv,?_,?_⟩
  · intro u
    have h := hL (u,0)
    change L (u,(0 : ℝ) • v) = J u + (0 : ℝ) • w at h
    simpa using h
  · have h := hL (0,1)
    change L (0,(1 : ℝ) • v) = J 0 + (1 : ℝ) • w at h
    simpa using h

local notation "X" => ModelData.Euclidean m
local notation "Y" => ModelData.Euclidean (m+m)

/-- Straightening map with vertical fibers parallel to a fixed complement.
The prescribed ambient vector is the image of the first vertical vector
at every point of the patch. -/
private lemma flatten [NeZero m] {G : X → Y} {x : X} {w : Y}
    (hg : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ G z)
    (hi : Function.Injective (fderiv ℝ G x)) (hw : w ∉ Set.range (fderiv ℝ G x)) :
    ∃ (L : X →L[ℝ] Y) (V : Set (X × X)), L (Pi.single 0 1) = w ∧
      V ∈ 𝓝 0 ∧ Set.InjOn (fun p => G (x + p.1) + L p.2) V ∧
      ∀ p ∈ V, ContDiffAt ℝ ∞ G (x + p.1) ∧
        (fderiv ℝ (fun q : X × X => G (x + q.1) + L q.2) p).IsInvertible := by
  obtain ⟨A,hA,hAw⟩ := adapted _ hi hw
  let L := A.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ X X)
  let H := fun q : X × X => G (x + q.1) + L q.2
  have ct : Continuous (fun q : X × X => x + q.1) := continuous_const.add continuous_fst
  have hg' : ∀ᶠ q : X × X in 𝓝 0, ContDiffAt ℝ ∞ G (x + q.1) :=
    (ct.tendsto 0).eventually (by simpa using hg)
  have sm : ∀ᶠ q in 𝓝 (0 : X × X), ContDiffAt ℝ ∞ H q := by
    filter_upwards [hg'] with q hq
    exact (hq.comp q (contDiffAt_const.add contDiffAt_fst)).add
      (L.contDiff.contDiffAt.comp q contDiffAt_snd)
  have d : HasFDerivAt H A.toContinuousLinearMap 0 := by
    have h := (((hg'.self_of_nhds.differentiableAt (by simp)).hasFDerivAt.comp (0 : X × X)
      (hasFDerivAt_fst.const_add x))).add (L.hasFDerivAt.comp (0 : X × X) hasFDerivAt_snd)
    have he : A.toContinuousLinearMap =
        (fderiv ℝ G (x + (0 : X))).comp (ContinuousLinearMap.fst ℝ X X) +
          L.comp (ContinuousLinearMap.snd ℝ X X) := by
      apply ContinuousLinearMap.ext
      intro p
      change A p = fderiv ℝ G (x + (0 : X)) p.1 + A (0,p.2)
      rw [add_zero,← hA,← map_add]
      simp
    rw [he]
    exact h
  let E := (sm.self_of_nhds.toOpenPartialHomeomorph H d (by simp))
  have hm : E.source ∈ 𝓝 0 := E.open_source.mem_nhds
    (sm.self_of_nhds.mem_toOpenPartialHomeomorph_source d (by simp))
  have hc : ContinuousAt (fderiv ℝ H) 0 :=
    (sm.self_of_nhds.fderiv_right (m := (1 : WithTop ℕ∞)) (by simp)).continuousAt
  have inv : (fderiv ℝ H 0).IsInvertible := ⟨A,d.fderiv.symm⟩
  have hv := hc.eventually (ContinuousLinearMap.isOpen_setOfPred_isInvertible.eventually_mem inv)
  exact ⟨L, E.source ∩ {q | ContDiffAt ℝ ∞ G (x + q.1) ∧ (fderiv ℝ H q).IsInvertible},
    hAw, Filter.inter_mem hm (hg'.and hv), E.injOn.mono Set.inter_subset_left, fun _ h => h.2⟩
end Adapted
private lemma unitSum {X : Type*} (Z : Finset X) (s : X → ℝ)
    (h : ∀ x ∈ Z, s x = 1 ∨ s x = -1) :
    ∃ k : ℤ, ∑ x ∈ Z, s x = 2 * (k : ℝ) + Z.card := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x Z hx ih =>
    obtain ⟨k,hk⟩ := ih (fun y hy => h y (Finset.mem_insert_of_mem hy))
    rw [Finset.sum_insert hx, Finset.card_insert_of_notMem hx, hk]
    rcases h x (Finset.mem_insert_self ..) with h1|h1
    · exact ⟨k, by rw [h1]; push_cast; ring⟩
    · exact ⟨k-1, by rw [h1]; push_cast; ring⟩

theorem evenSum (B : BundleDefs.NormalBundle S T f) (o : DetData.SmoothOrientation T)
    (p : BundleDefs.NormalSection B) {r : ℝ} (hr : HasSum B o p r)
    (he : Even {x | p.val x = 0}.ncard) : ∃ k : ℤ, r = 2 * (k : ℝ) := by
  obtain ⟨Z,s,hZ,hs,rfl⟩ := hr
  obtain ⟨k,hk⟩ := unitSum Z s (fun x hx => sign_unit B o p (hs x hx))
  have eq : {x | p.val x = 0} = (Z : Set M) := Set.ext fun x => (hZ x).symm
  rw [eq, Set.ncard_coe_finset] at he
  obtain ⟨n,hn⟩ := he
  exact ⟨k+n, by rw [hk,hn]; push_cast; ring⟩

/-- Each surgery can change the sum by two in either direction. -/
lemma iterateChanges (P : ℝ → Prop)
    (step : ∀ r, P r → P (r+2) ∧ P (r-2)) (k : ℤ) (h : P (2 * (k : ℝ))) :
    P 0 := by
  have aux (n : ℕ) : (P (2 * (n : ℝ)) → P 0) ∧ (P (-2 * (n : ℝ)) → P 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      constructor
      · intro hp
        apply ih.1
        convert (step _ hp).2 using 1
        push_cast
        ring
      · intro hp
        apply ih.2
        convert (step _ hp).1 using 1
        push_cast
        ring
  cases k with
  | ofNat n => exact (aux n).1 (by simpa using h)
  | negSucc n => exact (aux (n+1)).2 (by simpa [mul_add, add_comm] using h)

section Surgery
open ProperDoubleData Filter Topology Set
open private chart_interior_of_boundary_empty from MathGenome.Internal.SmoothManifolds.SmoothManifolds.Foundations.Products

/-- A fresh point in any unused open patch can be chosen away from the
old zeros and crossing preimages. -/
private lemma fresh (hm : 2 ≤ m) (hc : IsClosedManifold S)
    {U : Set M} (hu : IsOpen U) (hn : U.Nonempty) {F : Set M} (hF : F.Finite) :
    ∃ x ∈ U, x ∉ F := by
  let : NeZero m := ⟨by omega⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨c,hc',hcx⟩ := S.smoothStructure.property.1.1 x
  let d := InteriorInverse.ambientChart c
  have hx' : x ∈ d.source := ⟨hcx,chart_interior_of_boundary_empty S hc.2 hc' hcx⟩
  have hmem : d.target ∩ d.symm ⁻¹' U ∈ 𝓝 (d x) :=
    inter_mem (d.open_target.mem_nhds (d.map_source hx'))
      ((d.continuousAt_symm (d.map_source hx')).preimage_mem_nhds
        (hu.mem_nhds (by rwa [d.left_inv hx'])))
  obtain ⟨z,⟨hz,hzu⟩,hnz⟩ := (infinite_of_mem_nhds _ hmem).exists_notMem_finite (hF.image d)
  exact ⟨d.symm z,hzu,fun h => hnz ⟨_,h,d.right_inv hz⟩⟩

omit [TopologicalSpace M] [TopologicalSpace N] in
private lemma triple_insert {g : M → N} {i j : M} (h : TripleFree f)
    (hi : i ∉ preimages f) (hj : j ∉ preimages f)
    (hp : ∀ p q, DoublePair g p q ↔ DoublePair f p q ∨
      (p = i ∧ q = j) ∨ (p = j ∧ q = i)) : TripleFree g := by
  intro z
  by_cases hz : g i = z
  · right
    refine ⟨i,j,fun p hgz => ?_⟩
    by_cases e : i = p
    · exact Or.inl e.symm
    rcases (hp i p).mp ⟨e,hz.trans hgz.symm⟩ with hh|hh|hh
    · exact (hi ⟨p,hh⟩).elim
    · exact Or.inr hh.2
    · exact Or.inl hh.2
  by_cases hjz : g j = z
  · right
    refine ⟨i,j,fun p hgz => ?_⟩
    by_cases e : j = p
    · exact Or.inr e.symm
    rcases (hp j p).mp ⟨e,hjz.trans hgz.symm⟩ with hh|hh|hh
    · exact (hj ⟨p,hh⟩).elim
    · exact Or.inr hh.2
    · exact Or.inl hh.2
  by_cases H : ∃ p, g p = z
  · obtain ⟨p,rfl⟩ := H
    have hf (q) (hq : g q = g p) : f q = f p := by
      by_cases eq : p = q
      · rw [eq]
      rcases (hp p q).mp ⟨eq,hq.symm⟩ with hd|hd|hd
      · exact hd.2.symm
      · exact (hz (congrArg g hd.1.symm)).elim
      · exact (hjz (congrArg g hd.1.symm)).elim
    rcases h (f p) with hh|⟨x,y,hh⟩
    · exact Or.inl (fun a ha b hb => hh (hf a ha) (hf b hb))
    · exact Or.inr ⟨x,y,fun a ha => hh a (hf a ha)⟩
  exact Or.inl (fun p hp => (H ⟨p,hp⟩).elim)

private lemma addZeros {g : M → N} {B : BundleDefs.NormalBundle S T f}
    {C : BundleDefs.NormalBundle S T g} {o : DetData.SmoothOrientation T}
    {p : BundleDefs.NormalSection B} {q : BundleDefs.NormalSection C}
    {r s : ℝ} (hr : HasSum B o p r) {x y : M}
    (hxy : x ≠ y) (hx : p.val x ≠ 0) (hy : p.val y ≠ 0)
    (zeros : ∀ z, q.val z = 0 ↔ p.val z = 0 ∨ z = x ∨ z = y)
    (old : ∀ z, p.val z = 0 → ∀ t, HasZeroSign B o p z t → HasZeroSign C o q z t)
    (sx : HasZeroSign C o q x s) (sy : HasZeroSign C o q y s) :
    HasSum C o q (r + 2*s) := by
  classical
  obtain ⟨Z,t,hZ,ht,rfl⟩ := hr
  have nx : x ∉ Z := fun h => hx ((hZ x).mp h)
  have ny : y ∉ Z := fun h => hy ((hZ y).mp h)
  let t' := fun z => if z ∈ Z then t z else s
  refine ⟨insert x (insert y Z),t',?_,?_,?_⟩
  · intro z
    simp only [Finset.mem_insert,zeros,← hZ]
    tauto
  · intro z hz
    simp only [Finset.mem_insert] at hz
    rcases hz with rfl|rfl|hz
    · simpa [t',nx] using sx
    · simpa [t',ny] using sy
    · simp only [t',ite_eq_left hz]
      exact old z ((hZ z).mp hz) _ (ht z hz)
  · have eq : ∑ z ∈ Z, t' z = ∑ z ∈ Z, t z :=
      Finset.sum_congr rfl fun z hz => ite_eq_left hz
    rw [Finset.sum_insert (by simp [hxy,nx]),Finset.sum_insert ny,eq]
    simp only [t',ite_eq_right nx,ite_eq_right ny]
    ring
local notation "X" => ModelData.Euclidean m
local notation "Y" => ModelData.Euclidean (m+m)
open scoped ContDiff

open private scaledSheetDerivative vertical from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DScaledKinkIndex

/-- In the straightening chart the constant vector is exactly the pushforward
of normalE. In particular the intrinsic projection can vanish on the new
patch only at the two specified model zeros. -/
private lemma kinkJacobian [NeZero m] (d : ℝ) (hd : 0 < d) (z : X)
    (G : X → Y) (L : X →L[ℝ] Y) {vec : Y} (hl : L (Pi.single 0 1) = vec)
    (H : X × X → Y) (hH : H = fun p => G (z + p.1) + L p.2)
    (θ : ℝ → ℝ) (b : X) (model : Kink.model θ 3 b) (zeros : Kink.normalModel θ 3 b)
    (x : X) (hg : ContDiffAt ℝ ∞ G (z + (d • Kink.F θ 3 b x).1))
    (inv : (fderiv ℝ H (d • Kink.F θ 3 b x)).IsInvertible) :
    let J := fderiv ℝ (fun t => H (d • Kink.F θ 3 b (d⁻¹ • (t-z)))) (z + d • x)
    Function.Injective J ∧
      (vec ∈ range J ↔ ∃ t : ℝ, t^2 = Kink.rootSq ∧ x = Kink.axis m t) := by
  subst H
  let F := Kink.F θ 3 b
  let H := fun p : X × X => G (z + p.1) + L p.2
  let y := d • F x
  have hh : DifferentiableAt ℝ H y :=
    ((hg.comp y (contDiffAt_const.add contDiffAt_fst)).add
      (L.contDiff.contDiffAt.comp y contDiffAt_snd)).differentiableAt (by simp)
  have he : fderiv ℝ H y (Kink.normalE m) = vec := (vertical z G L y hg).trans hl
  have df : DifferentiableAt ℝ F x := model.1.contDiffAt.differentiableAt (by simp)
  dsimp only
  rw [(scaledSheetDerivative d hd z H F x df hh).fderiv]
  refine ⟨inv.injective.comp (model.2.2.1 x),?_⟩
  rw [← zeros.1 x]
  refine Iff.trans ?_ (show Kink.normalE m ∈ Kink.tangentRange F x ↔
    Kink.sectionE F x = 0 from (Submodule.Quotient.mk_eq_zero _).symm)
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,inv.injective (hu.trans he.symm)⟩
  · rintro ⟨u,hu⟩
    exact ⟨u,(congrArg (fderiv ℝ H y) hu).trans he⟩

section LocalChart
variable (e : BundleOperationsData.TangentIndex T) (he : e.val.source = univ)

private def LocalExpr (e : BundleOperationsData.TangentIndex T) (f : M → N)
    (p : M) (c : ModelChart m a M) (R : X → Y) : Prop :=
  p ∈ c.source ∧ (∀ᶠ z in 𝓝 (c p).val, ContDiffAt ℝ ∞ R z) ∧
    ∀ᶠ y in 𝓝 p, R (c y).val = (e.val (f y)).val

private lemma LocalExpr.deriv {p : M} {c : ModelChart m a M} {R : X → Y}
    (h : LocalExpr e f p c R) :
    FiniteRegularityData.chartDerivative c e.val f p = fderiv ℝ R (c p).val :=
  FiniteRegularity.coordinateDerivative_eq c _ p h.1 _
    ⟨R,(h.2.1.self_of_nhds.differentiableAt (by simp)).hasFDerivAt,h.2.2⟩

private def LocalImm (S : Manifold m a M) (e : BundleOperationsData.TangentIndex T)
    (f : M → N) (p : M) :=
  ∃ c ∈ S.smoothStructure.val, ∃ R : X → Y,
    LocalExpr e f p c R ∧ Function.Injective (fderiv ℝ R (c p).val)

include he in
private lemma localImm_of_imm (hi : IsSmoothImmersion S T f) (p : M) : LocalImm S e f p := by
  obtain ⟨c,hc,hp⟩ := S.smoothStructure.property.1.1 p
  have hq : f p ∈ e.val.source := by rw [he]; trivial
  obtain ⟨U,ho,hu,R,hR,h⟩ := (hi.1 p).2 c hc e.val e.property hp hq
  have h1 := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hi.1
  have inj := (MapClasses.chart_invariants S T f h1 p c e.val hc e.property hp hq).2.1.mp (hi.2 p)
  have hr : LocalExpr e f p c R :=
    ⟨hp,(ho.eventually_mem hu).mono fun _ hz => hR.contDiffAt (ho.mem_nhds hz),h⟩
  rw [LocalExpr.deriv e hr] at inj
  exact ⟨c,hc,R,hr,inj⟩

private lemma LocalImm.congr {g : M → N} {p : M} (h : LocalImm S e f p)
    (eq : g =ᶠ[𝓝 p] f) : LocalImm S e g p := by
  obtain ⟨c,hc,R,⟨hp,hr,heq⟩,hi⟩ := h
  refine ⟨c,hc,R,⟨hp,hr,?_⟩,hi⟩
  filter_upwards [eq,heq] with y hy hy'
  rwa [hy]

include he in
private lemma imm_of_local (h : ∀ p, LocalImm S e f p) : IsSmoothImmersion S T f := by
  have ht (p) : f p ∈ e.val.source := by rw [he]; trivial
  have hs : IsSmooth S T f := by
    intro p
    obtain ⟨c,hc,R,⟨hp,hr,heq⟩,_⟩ := h p
    obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hr
    have ct : ContinuousAt (fun y => (c y).val) p :=
      continuous_subtype_val.continuousAt.comp (c.continuousAt hp)
    let E := InteriorInverse.ambientChart e.val
    have hE (y) : f y ∈ E.source := ⟨ht y,by
      change (e.val (f y)).val ∈ interior (ModelData.modelSet (m+m) .euclidean)
      simp [ModelData.modelSet]⟩
    have cr : ContinuousAt (fun y => R (c y).val) p := hr.self_of_nhds.continuousAt.comp (f := fun y => (c y).val) ct
    have hm : R (c p).val ∈ E.target := by rw [heq.self_of_nhds]; exact E.map_source (hE p)
    apply (manifoldContDiffAt_iff_oneChart ⊤ _ _
      (InteriorInverse.smoothAtlas_contDiff S _) (InteriorInverse.smoothAtlas_contDiff T _) f p).mpr
    refine ⟨?_,c,hc,e.val,e.property,hp,ht p,U,ho,hu,R,
      fun z hz => (show ContDiffAt ℝ ∞ R z from hU hz).contDiffWithinAt,heq⟩
    apply ((E.symm.continuousAt hm).comp (f := fun y => R (c y).val) cr).congr
    filter_upwards [heq] with y hy
    simp only [Function.comp_apply,hy]
    exact E.left_inv (hE y)
  refine ⟨hs,fun p => ?_⟩
  obtain ⟨c,hc,R,hr,hi⟩ := h p
  have h1 := manifoldContDiff_of_le ⊤ 1 _ _ f (by simp) hs
  apply (MapClasses.chart_invariants S T f h1 p c e.val hc e.property hr.1 (ht p)).2.1.mpr
  rw [LocalExpr.deriv e hr]
  exact hi
end LocalChart

section MatrixCross
open Module
local notation "PX" => Pi.basisFun ℝ (Fin m)
private lemma blockDet (A B : X →ₗ[ℝ] (X × X)) :
    (joinFrames (LinearMap.toMatrix PX ((PX).prod PX) A)
      (LinearMap.toMatrix PX ((PX).prod PX) B)).det = (A.coprod B).det := by
  rw [← LinearMap.det_toMatrix ((PX).prod PX)]
  congr 1
  ext i j
  cases j <;> simp [joinFrames,LinearMap.toMatrix_apply]

private lemma modelCompl [NeZero m] {θ : ℝ → ℝ} {b : X} (h : Kink.model θ 3 b) :
    IsCompl (Kink.tangentRange (Kink.F θ 3 b) (Kink.axis m 1))
      (Kink.tangentRange (Kink.F θ 3 b) (Kink.axis m (-1))) := by
  let F := Kink.F θ 3 b
  let A := (fderiv ℝ F (Kink.axis m 1)).toLinearMap
  let B := (fderiv ℝ F (Kink.axis m (-1))).toLinearMap
  have hf (x : X) : Kink.frame F x =
      LinearMap.toMatrix PX ((PX).prod PX) (fderiv ℝ F x).toLinearMap := by
    ext i j
    cases i <;> simp [Kink.frame,LinearMap.toMatrix_apply]
  have hd : (A.coprod B).det ≠ 0 := by
    rw [← blockDet]
    unfold A B
    rw [← hf,← hf]
    exact h.2.2.2.2.2
  let P := LinearMap.equivOfDetNeZero (A.coprod B) hd
  have hc := Submodule.isCompl_map P LinearMap.isCompl_range_inl_inr
  rw [← LinearMap.range_comp,← LinearMap.range_comp] at hc
  change IsCompl (LinearMap.range A) (LinearMap.range B)
  change IsCompl (LinearMap.range ((A.coprod B).comp (LinearMap.inl ℝ X X)))
    (LinearMap.range ((A.coprod B).comp (LinearMap.inr ℝ X X))) at hc
  simpa using hc
end MatrixCross

section PlaneChange
variable (e : BundleOperationsData.TangentIndex T) (he : e.val.source = univ)
  (B : BundleDefs.NormalBundle S T f)

private lemma fromPlanes (hf : IsSmooth S T f) {x y : M} (hd : DoublePair f x y)
    (hc : IsCompl (plane B e he x) (plane B e he y)) :
    TransverseDouble S T f x y := by
  have ex (z : N) (hz : z = f y) :
      ∃ L : TangentData.TangentSpace S y →ₗ[ℝ] TangentData.TangentSpace T z,
        AtValue S T f y z L := by
    subst z
    exact ⟨_,rfl,B.isDifferential y⟩
  obtain ⟨L,hL⟩ := ex _ hd.2
  have hA : AtValue S T f x (f x) (B.differential x) := ⟨rfl,B.isDifferential x⟩
  refine ⟨hd,_,L,hA,hL,?_⟩
  rw [plane_at B e he hf hA, plane_at B e he hf hL] at hc
  let E := trivialize B e he (f x)
  have undo (P : Submodule ℝ (TangentData.TangentSpace T (f x))) :
      (P.map E.toLinearMap).map E.symm.toLinearMap = P :=
    (Submodule.map_symm_eq_iff E).mpr rfl
  have h := Submodule.isCompl_map E.symm hc
  rwa [undo,undo] at h

private lemma planeExpr (hf : IsSmooth S T f) {x : M} {c : ModelChart m a M}
    (hc : c ∈ S.smoothStructure.val) {R : X → Y} (h : LocalExpr e f x c R) :
    plane B e he x = (LinearMap.range (fderiv ℝ R (c x).val).toLinearMap).map
      (toPi m).symm.toLinearEquiv.toLinearMap := by
  have eq := (jacobian_plane B e he hf c hc x h.1 R h.2.1.self_of_nhds h.2.2).2
  rw [fderiv_comp _ (toPi m).symm.differentiable.differentiableAt
      (h.2.1.self_of_nhds.differentiableAt (by simp)),(toPi m).symm.fderiv] at eq
  rw [← LinearMap.range_comp]
  exact SetLike.coe_injective eq.symm

private lemma zeroExpr (hf : IsSmooth S T f) {x : M} {c : ModelChart m a M}
    (hc : c ∈ S.smoothStructure.val) {R : X → Y} (h : LocalExpr e f x c R) (vec : Y) :
    project B e he vec x = 0 ↔ vec ∈ range (fderiv ℝ R (c x).val) := by
  change x ∈ {y | project B e he vec y = 0} ↔ _
  rw [zero_eq]
  simp only [mem_ofPred_eq,residual,sub_eq_zero,eq_comm (a := (toPi m).symm vec),
    Submodule.starProjection_eq_self_iff,planeExpr e he B hf hc h]
  exact ⟨fun ⟨v,hv,eq⟩ => (toPi m).symm.injective eq ▸ hv,fun hv => ⟨_,hv,rfl⟩⟩

private lemma planeGerm {g : M → N} (C : BundleDefs.NormalBundle S T g)
    (hf : IsSmoothImmersion S T f) (hg : IsSmooth S T g) {x : M} (h : g =ᶠ[𝓝 x] f) :
    plane C e he x = plane B e he x := by
  obtain ⟨c,hc,R,hr,_⟩ := localImm_of_imm e he hf x
  have h' : LocalExpr e g x c R := by
    refine ⟨hr.1,hr.2.1,?_⟩
    filter_upwards [h,hr.2.2] with y hy hy'
    rwa [hy]
  rw [planeExpr e he C hg hc h',planeExpr e he B hf.1 hc hr]
end PlaneChange

open private offCore from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.C5_5
section Inserted
open Kink (disk radiusSq model normalModel F smoothRadius)
variable [NeZero m]

/-- Local data for the scaled map in one source chart. The vertical derivative
of H sends the first normal coordinate to the same ambient vector everywhere. -/
private structure Inserted (S : Manifold m a M) (e : BundleOperationsData.TangentIndex T)
    (f g : M → N) (c : ModelChart m a M) (z : X) (d : ℝ) (H : X × X → Y)
    (G : X → Y) (L : X →L[ℝ] Y) (vec : Y) (θ : ℝ → ℝ) (b : X) (U : X → M) : Prop where
  chart : c ∈ S.smoothStructure.val
  pos : 0 < d
  shape : H = fun q => G (z + q.1) + L q.2
  vertical : L (Pi.single 0 1) = vec
  form : model θ 3 b
  normal : normalModel θ 3 b
  src : ∀ t ∈ disk m, z + d • t ∈ (InteriorInverse.ambientChart c).target
  param : ∀ t, U t = (InteriorInverse.ambientChart c).symm (z + d • t)
  equation : ∀ t ∈ disk m, (e.val (g (U t))).val = H (d • F θ 3 b t)
  smooth : ∀ t ∈ disk m, ContDiffAt ℝ ∞ G (z + (d • F θ 3 b t).1)
  invert : ∀ t ∈ disk m, (fderiv ℝ H (d • F θ 3 b t)).IsInvertible
  collar : ∀ t ∈ disk m, 36 < radiusSq t → g (U t) = f (U t)
  outside : ∀ y, y ∉ U '' disk m → g y = f y

variable {e : BundleOperationsData.TangentIndex T} {g : M → N}
  {c : ModelChart m a M} {z : (ModelData.Euclidean m)} {d : ℝ} {H : (ModelData.Euclidean m) × (ModelData.Euclidean m) → (ModelData.Euclidean (m+m))}
  {G : (ModelData.Euclidean m) → (ModelData.Euclidean (m+m))} {L : (ModelData.Euclidean m) →L[ℝ] (ModelData.Euclidean (m+m))} {vec : (ModelData.Euclidean (m+m))} {θ : ℝ → ℝ} {b : (ModelData.Euclidean m)} {U : (ModelData.Euclidean m) → M}
  (I : Inserted S e f g c z d H G L vec θ b U)
include I

private lemma Inserted.atParam {t : X} (ht : t ∈ disk m) :
    U t ∈ (InteriorInverse.ambientChart c).source ∧ (c (U t)).val = z + d • t := by
  rw [I.param]
  exact ⟨(InteriorInverse.ambientChart c).map_target (I.src t ht),
    (InteriorInverse.ambientChart c).right_inv (I.src t ht)⟩

private lemma Inserted.inject : InjOn U (disk m) := by
  intro t ht r hr eq
  have h := (I.atParam ht).2
  rw [eq,(I.atParam hr).2] at h
  exact smul_right_injective _ I.pos.ne' (add_left_cancel h.symm)

private lemma Inserted.off (y : M) (hy : y ∉ U '' {t | radiusSq t ≤ 36}) :
    g =ᶠ[𝓝 y] f := by
  let := S.topologicalManifold.hausdorff
  let D := (Homeomorph.addLeft z).transOpenPartialHomeomorph (InteriorInverse.ambientChart c).symm
  have eq : U = (fun t : X => D (d • t)) := funext I.param
  have onDisk : ∀ t ∈ disk m, d • t ∈ D.source := fun t ht => I.src t ht
  have h := offCore (g := g) (f := f) (e := D) I.pos onDisk
    (by intro t ht; change _ → g ((fun r => D (d • r)) t) = f ((fun r => D (d • r)) t); rw [← eq]; exact I.collar t ht)
    (by rw [← eq]; exact I.outside)
  by_cases hmem : y ∈ U '' disk m
  · obtain ⟨t,ht,rfl⟩ := hmem
    rw [eq]
    exact h.2 t ht (lt_of_not_ge fun hh => hy ⟨t,hh,rfl⟩)
  exact h.1 _ (by rw [← eq]; exact hmem)

private lemma Inserted.inside {t : X} (ht : radiusSq t ≤ 36) :
    LocalExpr e g (U t) c (fun r => H (d • F θ 3 b (d⁻¹ • (r-z)))) := by
  let D := InteriorInverse.ambientChart c
  let k := fun r : X => d⁻¹ • (r-z)
  let P := fun r => d • F θ 3 b (k r)
  have smk : ContDiff ℝ ∞ k := by unfold k; fun_prop
  have smp : ContDiff ℝ ∞ P := (I.form.1.comp smk).const_smul _
  have mem : t ∈ disk m := le_trans ht (by norm_num : (36:ℝ) ≤ 3600)
  have hc := I.atParam mem
  have hk : k (c (U t)).val = t := by
    simp [k,hc.2,inv_smul_smul₀ I.pos.ne']
  have hd : ∀ᶠ r in 𝓝 (c (U t)).val, k r ∈ disk m := by
    have hlt : radiusSq (k (c (U t)).val) < 3600 := by rw [hk]; linarith
    exact ((smoothRadius.continuous.comp smk.continuous).continuousAt.eventually
      (gt_mem_nhds hlt)).mono fun _ h => le_of_lt h
  refine ⟨hc.1.1,?_,?_⟩
  · filter_upwards [hd] with r hr
    change ContDiffAt ℝ ∞ (fun q => H (P q)) r
    rw [I.shape]
    exact ((I.smooth _ hr).comp r (contDiffAt_const.add smp.contDiffAt.fst)).add
      (L.contDiff.contDiffAt.comp r smp.contDiffAt.snd)
  · have ct : ContinuousAt (fun y => (c y).val) (U t) := D.continuousAt hc.1
    filter_upwards [ct.eventually hd,D.open_source.mem_nhds hc.1] with y hy hys
    have h : U (k (c y).val) = y := by
      rw [I.param]
      simp only [k,smul_inv_smul₀ I.pos.ne',add_sub_cancel]
      exact D.left_inv hys
    exact (I.equation _ hy).symm.trans (congrArg (fun p => (e.val (g p)).val) h)

private lemma Inserted.immersion (he : e.val.source = univ)
    (hi : IsSmoothImmersion S T f) : IsSmoothImmersion S T g := by
  apply imm_of_local e he
  intro y
  by_cases h : y ∈ U '' {t | radiusSq t ≤ 36}
  · obtain ⟨t,ht,rfl⟩ := h
    have mem : t ∈ disk m := le_trans (show radiusSq t ≤ 36 from ht) (by norm_num : (36:ℝ) ≤ 3600)
    refine ⟨c,I.chart,_,I.inside ht,?_⟩
    rw [(I.atParam mem).2]
    exact (kinkJacobian d I.pos z G L I.vertical H I.shape θ b I.form I.normal t
      (I.smooth t mem) (I.invert t mem)).1
  exact LocalImm.congr e (localImm_of_imm e he hi y) (I.off y h)

open Kink (axis rootSq tangentRange radius_axis root_bounds)
variable (he : e.val.source = univ) (B : BundleDefs.NormalBundle S T f)
    (C : BundleDefs.NormalBundle S T g)

private lemma Inserted.crossing (hg : IsSmooth S T g) :
    IsCompl (plane C e he (U (axis m 1))) (plane C e he (U (axis m (-1)))) := by
  let i := axis m 1
  let j := axis m (-1)
  have h1 : radiusSq i ≤ 36 := by simp [i,radius_axis]
  have h2 : radiusSq j ≤ 36 := by simp [j,radius_axis]
  have eq : F θ 3 b j = F θ 3 b i :=
    ((I.form.2.2.2.1 j i).mpr (.inr ⟨rfl,rfl⟩)).2
  obtain ⟨A,hA⟩ := I.invert i (show radiusSq i ≤ 3600 by linarith)
  let E := A.toLinearEquiv.trans (toPi m).symm.toLinearEquiv
  have planeEq (t : X) (ht : radiusSq t ≤ 36) (h : F θ 3 b t = F θ 3 b i) :
      plane C e he (U t) = (tangentRange (F θ 3 b) t).map E.toLinearMap := by
    have mem : t ∈ disk m := show radiusSq t ≤ 3600 by linarith
    have ds : DifferentiableAt ℝ H (d • F θ 3 b t) := by
      rw [I.shape]
      exact (((I.smooth _ mem).comp (d • F θ 3 b t) (contDiffAt_const.add contDiffAt_fst)).add
        (L.contDiff.contDiffAt.comp (d • F θ 3 b t) contDiffAt_snd)).differentiableAt (by simp)
    have der := scaledSheetDerivative d I.pos z H (F θ 3 b) t
      (I.form.1.contDiffAt.differentiableAt (by simp)) ds
    rw [planeExpr e he C hg I.chart (I.inside ht),(I.atParam mem).2,der.fderiv,h,← hA]
    rw [tangentRange,← LinearMap.range_comp,← LinearMap.range_comp]
    rfl
  rw [planeEq i h1 rfl,planeEq j h2 eq]
  exact Submodule.isCompl_map E (modelCompl I.form)

include he B C in
private lemma Inserted.doubles (hi : IsSmoothImmersion S T f) (hg : IsSmooth S T g)
    (hd : ∀ x y, DoublePair f x y → TransverseDouble S T f x y)
    (avoid : ∀ t ∈ disk m, U t ∉ ProperDoubleData.preimages f)
    (pairs : ∀ x y, DoublePair g x y ↔ DoublePair f x y ∨
      (x = U (axis m 1) ∧ y = U (axis m (-1))) ∨ (x = U (axis m (-1)) ∧ y = U (axis m 1))) :
    ∀ x y, DoublePair g x y → TransverseDouble S T g x y := by
  intro x y pair
  apply fromPlanes e he C hg pair
  rcases (pairs x y).mp pair with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have old (z) (hz : z ∈ ProperDoubleData.preimages f) : plane C e he z = plane B e he z := by
      apply planeGerm e he B C hi hg
      apply I.off
      rintro ⟨t,ht,rfl⟩
      exact avoid t (le_trans (show radiusSq t ≤ 36 from ht) (by norm_num : (36:ℝ) ≤ 3600)) hz
    rw [old x ⟨y,h⟩,old y ⟨x,h.1.symm,h.2.symm⟩]
    exact cart_compl B e he hi.1 hd x y ⟨h.1,congrArg (cart e) h.2⟩
  · exact I.crossing he C hg
  · exact (I.crossing he C hg).symm

private lemma Inserted.zeroInside (hg : IsSmooth S T g) (t : X) (ht : radiusSq t ≤ 36) :
    project C e he vec (U t) = 0 ↔ ∃ r : ℝ, r^2 = rootSq ∧ t = axis m r := by
  have mem : t ∈ disk m := show radiusSq t ≤ 3600 by linarith
  rw [zeroExpr e he C hg I.chart (I.inside ht),(I.atParam mem).2]
  exact (kinkJacobian d I.pos z G L I.vertical H I.shape θ b I.form I.normal t
    (I.smooth t mem) (I.invert t mem)).2

private lemma Inserted.zeroSet (hi : IsSmoothImmersion S T f) (hg : IsSmooth S T g)
    (avoid : ∀ t ∈ disk m, project B e he vec (U t) ≠ 0) (x : M) :
    project C e he vec x = 0 ↔ project B e he vec x = 0 ∨
      x = U (axis m (Real.sqrt rootSq)) ∨ x = U (axis m (-Real.sqrt rootSq)) := by
  have sq := Real.sq_sqrt root_bounds.1.le
  have small (r : ℝ) (hr : r^2 = rootSq) : radiusSq (axis m r) ≤ 36 := by
    rw [radius_axis,hr]; linarith [root_bounds.2]
  constructor
  · intro hz
    by_cases hx : x ∈ U '' {t | radiusSq t ≤ 36}
    · obtain ⟨t,ht,rfl⟩ := hx
      obtain ⟨r,hr,rfl⟩ := (I.zeroInside he C hg t ht).mp hz
      rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hr.trans sq.symm) with rfl|rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr rfl)
    · left
      change x ∈ {y | project C e he vec y = 0} at hz
      change x ∈ {y | project B e he vec y = 0}
      rw [zero_eq] at hz ⊢
      simp only [mem_ofPred_eq,residual,planeGerm e he B C hi hg (I.off x hx)] at hz
      exact hz
  · rintro (hz|rfl|rfl)
    · have hx : x ∉ U '' {t | radiusSq t ≤ 36} := by
        rintro ⟨t,ht,rfl⟩
        exact avoid t (le_trans (show radiusSq t ≤ 36 from ht) (by norm_num : (36:ℝ) ≤ 3600)) hz
      change x ∈ {y | project B e he vec y = 0} at hz
      change x ∈ {y | project C e he vec y = 0}
      rw [zero_eq] at hz ⊢
      simp only [mem_ofPred_eq,residual,planeGerm e he B C hi hg (I.off x hx)]
      exact hz
    · exact (I.zeroInside he C hg _ (small _ sq)).mpr ⟨_,sq,rfl⟩
    · have hn : (-Real.sqrt rootSq)^2 = rootSq := by rwa [neg_sq]
      exact (I.zeroInside he C hg _ (small _ hn)).mpr ⟨_,hn,rfl⟩

end Inserted

open private spanning smooth from MathGenome.Internal.DifferentialTopologyHomotopyBundles.JointTopology.Differential.DSectionGeneral

/-- Shrink the ambient chart so that only the chosen patch lies over
it. The coordinate map here is directed from Euclidean space to N. -/
private lemma isolatedPatch (hc : IsClosedManifold S) (hf : IsSmoothImmersion S T f)
    (x : M) (hx : x ∉ preimages f)
    (D : OpenPartialHomeomorph M X) (E : OpenPartialHomeomorph N Y)
    (hD : x ∈ D.source) (hE : f x ∈ E.source)
    (H : X × X → Y) (hH : ContinuousAt H 0)
    (hcoord : ∀ᶠ p in 𝓝 x, p ∈ D.source ∧ f p ∈ E.source ∧
      H (D p - D x,0) = E (f p))
    {U : Set M} (hU : U ∈ 𝓝 x)
    {V : Set (X × X)} (hV : V ∈ 𝓝 0) (inj : InjOn H V) :
    let u := fun z => D.symm (D x + z)
    let v := E.symm ∘ H
    ∃ W ∈ 𝓝 (0 : X × X), W ⊆ V ∧ InjOn v W ∧
      (∀ z ∈ W, H z ∈ E.target ∧ D x + z.1 ∈ D.target ∧ u z.1 ∈ U) ∧
      (∀ z ∈ W, ∀ p, f p = v z ↔ z.2 = 0 ∧ p = u z.1) := by
  let := hc.1
  let u := fun z => D.symm (D x + z)
  let v := E.symm ∘ H
  have hv : H 0 = E (f x) := by
    have hh := hcoord.self_of_nhds.2.2
    rw [sub_self] at hh
    exact hh
  have h0 : H 0 ∈ E.target := hv.symm ▸ E.map_source hE
  have hv0 : v 0 = f x := by simp [v,hv,E.left_inv hE]
  have hu0 : u 0 = x := by simp [u,D.left_inv hD]
  have ct : ContinuousAt (fun p => (D p - D x,(0 : X))) x :=
    ((D.continuousAt hD).sub continuousAt_const).prodMk continuousAt_const
  have hd : ∀ᶠ p in 𝓝 x, (D p - D x,(0 : X)) ∈ V :=
    ct.eventually (by simp only [sub_self]; exact hV)
  have single (y : M) (hy : f y = f x) : y = x :=
    Classical.byContradiction fun ne => hx ⟨y,Ne.symm ne,hy.symm⟩
  obtain ⟨O,ho,hfo,hin,_⟩ := DProperDouble.singleSheet S T f hf
    (ProperEmbedding.compact_isProper S T f hf.1) x single _ (hcoord.and hd)
  have cv : ContinuousAt v 0 := (E.symm.continuousAt h0).comp hH
  have ca : ContinuousAt (fun z : X × X => D x + z.1) 0 :=
    continuousAt_const.add continuousAt_fst
  have ca0 : D x + (0 : X × X).1 ∈ D.target := by simpa using D.map_source hD
  have cu : ContinuousAt (fun z : X × X => u z.1) 0 := by
    have h := (D.symm.continuousAt ca0).comp (f := fun z : X × X => D x + z.1) ca
    exact h
  have hw : ∀ᶠ z in 𝓝 (0 : X × X), z ∈ V ∧ H z ∈ E.target ∧ v z ∈ O ∧
      D x + z.1 ∈ D.target ∧ u z.1 ∈ U ∧ f (u z.1) ∈ E.source ∧
      H (D (u z.1) - D x,0) = E (f (u z.1)) := by
    filter_upwards [hV,hH.preimage_mem_nhds (E.open_target.mem_nhds h0),
      cv.preimage_mem_nhds (ho.mem_nhds (hv0.symm ▸ hfo)),
      ca.preimage_mem_nhds (D.open_target.mem_nhds ca0),
      cu.eventually (show ∀ᶠ p in 𝓝 (u (0 : X × X).1), p ∈ U ∧ p ∈ D.source ∧
        f p ∈ E.source ∧ H (D p - D x,0) = E (f p) by
          rw [Prod.fst_zero,hu0]; exact inter_mem hU hcoord)]
        with z hz ht hzO ha hu
    exact ⟨hz,ht,hzO,ha,hu.1,hu.2.2⟩
  obtain ⟨W,hW,h⟩ := hw.exists_mem
  refine ⟨W,hW,fun _ hz => (h _ hz).1,?_,?_,?_⟩
  · exact fun z hz y hy eq => inj (h _ hz).1 (h _ hy).1
      (E.symm.injOn (h _ hz).2.1 (h _ hy).2.1 eq)
  · intro z hz
    obtain ⟨_,ht,_,ha,hu,_⟩ := h _ hz
    exact ⟨ht,ha,hu⟩
  · intro z hz p
    obtain ⟨hzV,ht,hzO,ha,_,hfs,hg⟩ := h _ hz
    change f p = E.symm (H z) ↔ z.2 = 0 ∧ p = u z.1
    constructor
    · intro eq
      have hp : f p ∈ O := eq.symm ▸ hzO
      obtain ⟨⟨hpd,_,hpeq⟩,hpv⟩ := hin hp
      have heq := inj hpv hzV (hpeq.trans ((congrArg E eq).trans (E.right_inv ht)))
      rw [← heq]
      simp [u,D.left_inv hpd]
    · rintro ⟨h2,rfl⟩
      have hd' : D (u z.1) = D x + z.1 := D.right_inv ha
      rw [hd',add_sub_cancel_left,← h2,Prod.mk.eta] at hg
      rw [hg,E.left_inv hfs]

variable (e : BundleOperationsData.TangentIndex T) (he : e.val.source = Set.univ)
  (o : DetData.SmoothOrientation T)

/-- The pointwise conclusion of SectionData.Regular in the normal quotient. -/
private def regularAt (B : BundleDefs.NormalBundle S T f) (p : BundleDefs.NormalSection B)
    (x : M) : Prop :=
  letI := (normal B).topology
  let D := (normal B).bundle
  ∃ i, x ∈ D.baseSet i ∧ ∃ c ∈ S.smoothStructure.val, x ∈ c.source ∧
    ∃ F : X → ModelData.Euclidean ((m+m)-m), ContDiffAt ℝ ∞ F (c x).val ∧
      (fun y => F (c y).val) =ᶠ[𝓝 x] (fun y => (D.trivialization i ⟨y,p.val y⟩).2) ∧
      Function.Surjective (fderiv ℝ F (c x).val)

/-- At an unchanged zero choose v with DR(t)v = w. Then w - DR(·)v
represents the projection for both maps and vanishes at t. The local
index formula uses the same ambient orientation function for both. -/
private lemma oldIndex (hm : 2 ≤ m) {g : M → N}
    (hi : IsSmoothImmersion S T f) (hg : IsSmoothImmersion S T g)
    (B : BundleDefs.NormalBundle S T f) (p : BundleDefs.NormalSection B)
    (C : BundleDefs.NormalBundle S T g) (q : BundleDefs.NormalSection C)
    (w : Y) (hp : p.val = project B e he w) (hq : q.val = project C e he w)
    (hr : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (x : M) (hz : p.val x = 0) (hz' : q.val x = 0) (eq : g =ᶠ[𝓝 x] f) :
    regularAt C q x ∧ ∀ t, HasZeroSign B o p x t → HasZeroSign C o q x t := by
  obtain ⟨γ,_,_,test⟩ := projectedLocalIndex S T hm e he o B.ambientTangent.fiberCoordinates
  obtain ⟨c,hc,R,hR,_⟩ := localImm_of_imm e he hi x
  obtain ⟨v,hv⟩ := (zeroExpr e he B hi.1 hc hR w).mp (by rw [← hp]; exact hz)
  let K := fun u => w - fderiv ℝ R u v
  have hK : ContDiffAt ℝ ∞ K (c x).val :=
    contDiffAt_const.sub ((hR.2.1.self_of_nhds.fderiv_right (m := ∞)
      (by simp)).clm_apply contDiffAt_const)
  have h0 : K (c x).val = 0 := sub_eq_zero.mpr hv.symm
  have lift : ∀ᶠ u in 𝓝 (c x).val, w - K u ∈ range (fderiv ℝ R u) :=
    Eventually.of_forall fun u => ⟨v,by simp [K]⟩
  have hgR : ∀ᶠ y in 𝓝 x, R (c y).val = (e.val (g y)).val := by
    filter_upwards [hR.2.2,eq] with y hy hy'
    rwa [hy']
  have old := test f hi B p w hp x hz c hc hR.1 R K hR.2.1 hR.2.2 hK h0 lift
  have new := test g hg C q w hq x hz' c hc hR.1 R K hR.2.1 hgR hK h0 lift
  have hj := old.1.mp (hr x hz)
  refine ⟨new.1.mpr hj,fun t ht => ?_⟩
  rw [sign_unique B o p ht (old.2 hj),← eq.eq_of_nhds]
  exact new.2 hj

private def coordinateDisk (S : Manifold m a M) (D : Set M) : Prop :=
  ∃ c ∈ S.smoothStructure.val, ∃ (z : X) (d : ℝ), 0 < d ∧
    (∀ t ∈ Kink.disk m, z + d • t ∈ (InteriorInverse.ambientChart c).target) ∧
    D = (fun t => (InteriorInverse.ambientChart c).symm (z + d • t)) '' Kink.disk m

/-- Record the closed disks already used and a nonempty open set reserved
for future insertions. The map agrees with the initial one off the disks. -/
private def onDisjointDisks (S : Manifold m a M) (base g : M → N) : Prop :=
  ∃ (used : List (Set M)) (P : Set M), used.Pairwise Disjoint ∧
    (∀ D ∈ used, coordinateDisk S D) ∧ IsOpen P ∧ P.Nonempty ∧
    (∀ D ∈ used, Disjoint P D) ∧
    ∀ x, (∀ D ∈ used, x ∉ D) → g x = base x

private def attainable (S : Manifold m a M) (T : Manifold (m+m) .euclidean N)
    (e : BundleOperationsData.TangentIndex T) (he : e.val.source = Set.univ)
    (o : DetData.SmoothOrientation T) (w : Y) (base : M → N) (r : ℝ) : Prop :=
  ∃ g : M → N, onDisjointDisks S base g ∧ IsSmoothImmersion S T g ∧ TripleFree g ∧
    (∀ x y, DoublePair g x y → TransverseDouble S T g x y) ∧
    ∃ (B : BundleDefs.NormalBundle S T g) (p : BundleDefs.NormalSection B),
      letI := (normal B).topology
      p.val = project B e he w ∧ Regular (normal B).bundle p.val ∧ HasSum B o p r

/-- Up to the orientation of the adapted chart, the two indices in the
local model are the intrinsic ones. Shrinking is allowed before insertion. -/
private lemma transportInsertion (vec : Y) [NeZero m] (hm : 2 ≤ m)
    (hi : IsSmoothImmersion S T f)
    (hd : ∀ x y, DoublePair f x y → TransverseDouble S T f x y)
    (B : BundleDefs.NormalBundle S T f) (p : BundleDefs.NormalSection B)
    (hp : p.val = project B e he vec)
    (hr : letI := (normal B).topology; Regular (normal B).bundle p.val)
    (c : ModelChart m a M) (hc' : c ∈ S.smoothStructure.val)
    (x : M) (G : X → Y) (hG : ∀ᶠ z in 𝓝 (c x).val, ContDiffAt ℝ ∞ G z)
    (L : X →L[ℝ] Y) (hl : L (Pi.single 0 1) = vec)
    (W : Set (X × X)) (hw : W ∈ 𝓝 0)
    (H : X × X → Y) (hH : H = fun z => G ((c x).val + z.1) + L z.2)
    (hs : ∀ z ∈ W, ContDiffAt ℝ ∞ G ((c x).val + z.1) ∧ (fderiv ℝ H z).IsInvertible)
    (u : X → M) (hu : u = fun z => (InteriorInverse.ambientChart c).symm ((c x).val + z))
    (v : X × X → N) (hv : v = (InteriorInverse.ambientChart e.val).symm ∘ H)
    (cv : ContinuousAt v 0) (P : Set M)
    (hW : ∀ z ∈ W, H z ∈ (InteriorInverse.ambientChart e.val).target ∧
      (c x).val + z.1 ∈ (InteriorInverse.ambientChart c).target ∧
      u z.1 ∈ P ∧ p.val (u z.1) ≠ 0 ∧ u z.1 ∉ preimages f) :
    ∃ V ∈ 𝓝 (0 : X × X), V ⊆ W ∧ ∃ α : ℝ, (α = 1 ∨ α = -1) ∧
    ∀ (θ : ℝ → ℝ) (b : X) (s : ℝ), Kink.insertion f u v V θ b →
      (∀ t : ℝ, t^2 = Kink.rootSq → Kink.indexE θ 3 b (Kink.axis m t) = s) →
      ∃ (g : M → N) (D : Set M), coordinateDisk S D ∧ D ⊆ P ∧
        (∀ y, y ∉ D → g y = f y) ∧ ∃ i j, i ∉ preimages f ∧ j ∉ preimages f ∧
        (∀ a b, DoublePair g a b ↔ DoublePair f a b ∨ (a = i ∧ b = j) ∨ (a = j ∧ b = i)) ∧
        IsSmoothImmersion S T g ∧
        (∀ a b, DoublePair g a b → TransverseDouble S T g a b) ∧
        ∃ (C : BundleDefs.NormalBundle S T g) (q : BundleDefs.NormalSection C),
          letI := (normal C).topology
          q.val = project C e he vec ∧ Regular (normal C).bundle q.val ∧
          ∃ a b, a ≠ b ∧ p.val a ≠ 0 ∧ p.val b ≠ 0 ∧
            (∀ z, q.val z = 0 ↔ p.val z = 0 ∨ z = a ∨ z = b) ∧
            (∀ z, p.val z = 0 → ∀ t, HasZeroSign B o p z t → HasZeroSign C o q z t) ∧
            HasZeroSign C o q a (α*s) ∧ HasZeroSign C o q b (α*s) := by
  obtain ⟨γ,unit,lc,test⟩ := projectedLocalIndex S T hm e he o B.ambientTangent.fiberCoordinates
  subst H
  let H := fun z : X × X => G ((c x).val + z.1) + L z.2
  obtain ⟨V₀,hV₀,β,hβ,scaled⟩ := scaledKinkIndex hm (c x).val G hG L
    (hs 0 (mem_of_mem_nhds hw)).2
  let V := W ∩ V₀ ∩ {z | γ (v z) = γ (v 0)}
  have hV : V ∈ 𝓝 (0 : X × X) := inter_mem (inter_mem hw hV₀) (cv.eventually (lc (v 0)))
  have sub : V ⊆ W := fun _ hz => hz.1.1
  let α := γ (v 0) * β
  have hα : α = 1 ∨ α = -1 := by
    rcases unit (v 0) with h|h <;> rcases hβ with k|k <;> simp [α,h,k]
  refine ⟨V,hV,sub,α,hα,?_⟩
  intro θ b s ins index
  obtain ⟨model,ext,d,hd',g,hin,hout,_,_,pairs⟩ := ins
  let U := fun t : X => u (d • t)
  have onDisk (t) (ht : t ∈ Kink.disk m) := hW _ (sub (hin t ht).1)
  have img (t) (ht : t ∈ Kink.disk m) := sub (hin t ht).2.1
  have I : Inserted S e f g c (c x).val d H G L vec θ b U := by
    refine ⟨hc',hd',rfl,hl,model,ext.1,fun t ht => (onDisk t ht).2.1,
      fun t => by simp [U,hu],?_,fun t ht => (hs _ (img t ht)).1,
      fun t ht => (hs _ (img t ht)).2,fun t ht => (hin t ht).2.2.2,hout⟩
    intro t ht
    unfold U
    rw [(hin t ht).2.2.1,hv]
    exact (InteriorInverse.ambientChart e.val).right_inv (hW _ (img t ht)).1
  have avoid (t) (ht : t ∈ Kink.disk m) : U t ∉ preimages f := (onDisk t ht).2.2.2.2
  have nz (t) (ht : t ∈ Kink.disk m) : p.val (U t) ≠ 0 := (onDisk t ht).2.2.2.1
  have hg := I.immersion he hi
  obtain ⟨C⟩ := SubbundleResults.immersion S T g hg
  let := (normal C).topology
  obtain ⟨A,hA⟩ := spanning C e he
  let q : BundleDefs.NormalSection C :=
    ⟨project C e he vec,smooth (normal C).bundle _ A hA vec⟩
  have mem (r : ℝ) (h : r^2 ≤ 36) : Kink.axis m r ∈ Kink.disk m := by
    change Kink.radiusSq _ ≤ 3600
    rw [Kink.radius_axis]; linarith
  let r := Real.sqrt Kink.rootSq
  have pos : 0 < r := Real.sqrt_pos.mpr Kink.root_bounds.1
  have sq : r^2 = Kink.rootSq := Real.sq_sqrt Kink.root_bounds.1.le
  have ma := mem r (by linarith [Kink.root_bounds.2])
  have mb := mem (-r) (by rw [neg_sq]; linarith [Kink.root_bounds.2])
  have eq (y) : q.val y = 0 ↔ p.val y = 0 ∨ y = U (Kink.axis m r) ∨ y = U (Kink.axis m (-r)) := by
    rw [hp]
    exact I.zeroSet he B C hi hg.1 (by rw [← hp]; exact nz) y
  have old (y) (hy : p.val y = 0) :
      regularAt C q y ∧ ∀ t, HasZeroSign B o p y t → HasZeroSign C o q y t := by
    apply oldIndex e he o hm hi hg B p C q vec hp rfl hr y hy ((eq y).mpr (.inl hy))
    apply I.off
    rintro ⟨t,ht,rfl⟩
    exact nz t (le_trans (show Kink.radiusSq t ≤ 36 from ht) (by norm_num : (36:ℝ) ≤ 3600)) hy
  have new (t : ℝ) (ht : t^2 = Kink.rootSq) :
      regularAt C q (U (Kink.axis m t)) ∧ HasZeroSign C o q (U (Kink.axis m t)) (α*s) := by
    let y := Kink.axis m t
    have small : Kink.radiusSq y ≤ 36 := by
      rw [Kink.radius_axis,ht]
      linarith [Kink.root_bounds.2]
    have inD : y ∈ Kink.disk m := mem t (by linarith [Kink.root_bounds.2])
    have hV' := (hin y inD).2.1
    have loc := I.inside small
    have hz : q.val (U y) = 0 := (I.zeroInside he C hg.1 y small).mpr ⟨t,ht,rfl⟩
    obtain ⟨K,hK,h0,lift,hJ,hval⟩ := scaled θ b model ext.1 d hd' t ht hV'.1.2
    let R := fun u : X => H (d • Kink.F θ 3 b (d⁻¹ • (u - (c x).val)))
    have atZero := test g hg C q vec rfl (U y) hz c hc' loc.1 R K loc.2.1 loc.2.2
    rw [(I.atParam inD).2] at atZero
    have result := atZero hK.self_of_nhds h0 (by rw [← hl]; exact lift)
    refine ⟨result.1.mpr hJ,?_⟩
    have same : γ (g (U y)) = γ (v 0) :=
      (congrArg γ (hin y inD).2.2.1).trans hV'.2
    have hsign := result.2 hJ
    have value : DoubleData.zeroSign
        ((Pi.basisFun ℝ (Fin (m+m))).reindex finSumFinEquiv.symm)
        (Pi.basisFun ℝ (Fin m)) (fderiv ℝ R ((c x).val + d • y)).toLinearMap
        (fderiv ℝ K ((c x).val + d • y)).toLinearMap = β * Kink.indexE θ 3 b y := hval
    rw [same,value,index t ht,← mul_assoc] at hsign
    exact hsign
  have plus := new r sq
  have minus := new (-r) (by rwa [neg_sq])
  have reg : Regular (normal C).bundle q.val := by
    intro y hy
    rcases (eq y).mp hy with h|rfl|rfl
    · exact (old y h).1
    · exact plus.1
    · exact minus.1
  have disk : coordinateDisk S (U '' Kink.disk m) :=
    ⟨c,hc',(c x).val,d,hd',I.src,congrArg (fun j => j '' Kink.disk m) (funext I.param)⟩
  have contained : U '' Kink.disk m ⊆ P := by
    rintro _ ⟨t,ht,rfl⟩
    exact (onDisk t ht).2.2.1
  refine ⟨g,_,disk,contained,hout,_,_,avoid _ (mem 1 (by norm_num)),
    avoid _ (mem (-1) (by norm_num)),pairs,hg,I.doubles he B C hi hg.1 hd avoid pairs,
    C,q,rfl,reg,_,_,?_,nz _ ma,nz _ mb,eq,fun z hz => (old z hz).2,plus.2,minus.2⟩
  intro h
  have bad := congrFun (I.inject ma mb h) 0
  simp only [Kink.axis_zero] at bad
  linarith

private lemma insertStep (vec : Y) (base : M → N) (kink : Kink.localKinkType.{u,u})
    (hm : 2 ≤ m) (hc : IsClosedManifold S) (hev : Even m)
    (r : ℝ) (h : attainable S T e he o vec base r) :
    attainable S T e he o vec base (r+2) ∧ attainable S T e he o vec base (r-2) := by
  let := hc.1
  let := S.topologicalManifold.hausdorff
  let : NeZero m := ⟨by omega⟩
  obtain ⟨g,history,hi,ht,hd,B,p,hp,hr,hs⟩ := h
  have fin : {x | p.val x = 0}.Finite := by
    obtain ⟨Z,t,hZ,_⟩ := hs
    exact Z.finite_toSet.subset fun x hx => (hZ x).mpr hx
  have fd := (DProperDouble.finite S T g hi hd).2
  obtain ⟨used,P,hused,disks,ho,hn,reserve,outside⟩ := history
  obtain ⟨x,hxP,hx⟩ := fresh hm hc ho hn (fin.union fd)
  obtain ⟨y,hyP,hy⟩ := fresh hm hc ho hn (Set.finite_singleton x)
  obtain ⟨A,R,hA,hR,hxA,hyR,hsep⟩ := t2_separation (show x ≠ y from
    fun h => hy (Set.mem_singleton_iff.mpr h.symm))
  let O := P ∩ A
  let U := {z | z ∈ O ∧ p.val z ≠ 0 ∧ z ∉ preimages g}
  have hu : U ∈ 𝓝 x := ((ho.inter hA).inter
    (fin.isClosed.isOpen_compl.inter fd.isClosed.isOpen_compl)).mem_nhds
    ⟨⟨hxP,hxA⟩,fun h => hx (.inl h),fun h => hx (.inr h)⟩
  obtain ⟨c,hc',G,hG,ij⟩ := localImm_of_imm e he hi x
  have hcx := hG.1
  have sm := hG.2.1
  have hge := hG.2.2
  have he' (y : N) : y ∈ e.val.source := by rw [he]; trivial
  have hw' : vec ∉ range (fderiv ℝ G (c x).val) := by
    intro h
    apply hx
    left
    change p.val x = 0
    rw [hp]
    exact (zeroExpr e he B hi.1 hc' hG vec).mpr h
  obtain ⟨L,V,hl,hv,hin,hsm⟩ := flatten sm ij hw'
  let D := InteriorInverse.ambientChart c
  let E := InteriorInverse.ambientChart e.val
  have hd' : x ∈ D.source := ⟨hcx,chart_interior_of_boundary_empty S hc.2 hc' hcx⟩
  have et (y : N) : y ∈ E.source := ⟨he' y,by change (e.val y).val ∈ interior (ModelData.modelSet (m+m) .euclidean); simp [ModelData.modelSet]⟩
  let H := fun z : X × X => G (D x + z.1) + L z.2
  have ct : ContinuousAt H 0 := by
    have h0 : ContinuousAt G (D x + (0 : X × X).1) := by
      rw [Prod.fst_zero,add_zero]
      exact sm.self_of_nhds.continuousAt
    have h1 := h0.comp (f := fun z : X × X => D x + z.1) (continuousAt_const.add continuousAt_fst)
    exact h1.add (L.continuous.continuousAt.comp continuousAt_snd)
  have coord : ∀ᶠ y in 𝓝 x, y ∈ D.source ∧ g y ∈ E.source ∧
      H (D y - D x,0) = E (g y) := by
    filter_upwards [D.open_source.mem_nhds hd',hge] with y hy hy'
    exact ⟨hy,et _,by simp only [H,add_sub_cancel,map_zero,add_zero]; exact hy'⟩
  obtain ⟨W,hW,hWV,iv,hpatch,hflat⟩ := isolatedPatch hc hi x (fun h => hx (.inr h))
    D E hd' (et _) H ct coord hu hv hin
  let u := fun z => D.symm (D x + z)
  let v := E.symm ∘ H
  have cv : ContinuousAt v 0 :=
    (E.symm.continuousAt (hpatch 0 (mem_of_mem_nhds hW)).1).comp ct
  obtain ⟨V',hV',sub,α,hα,transfer⟩ := transportInsertion e he o vec hm hi hd B p hp hr
    c hc' x G sm L hl W hW H rfl (fun z hz => hsm z (hWV hz)) u rfl v rfl cv O hpatch
  obtain ⟨_,_,θ,b,_,pos,neg,_,_,indices⟩ := kink hm g u v V' hV' (iv.mono sub)
    (fun z hz => hflat z (sub hz))
  have applyOne (b : X) (s : ℝ) (ins : Kink.insertion g u v V' θ b)
      (ind : ∀ t : ℝ, t^2 = Kink.rootSq → Kink.indexE θ 3 b (Kink.axis m t) = s) :
      attainable S T e he o vec base (r + 2 * (α*s)) := by
    obtain ⟨g',Z,hZ,hZO,hoff,i,j,hi',hj',pairs,hg',hdg,C,q,hq,hreg,a,b,hab,ha,hb,hz,old,sa,sb⟩ :=
      transfer θ b s ins ind
    refine ⟨g',?_,hg',triple_insert ht hi' hj' pairs,hdg,C,q,hq,hreg,
      addZeros hs hab ha hb hz old sa sb⟩
    have hZP : Z ⊆ P := hZO.trans inter_subset_left
    have hZA : Z ⊆ A := hZO.trans inter_subset_right
    refine ⟨Z :: used,P ∩ R,List.pairwise_cons.mpr ⟨?_,hused⟩,?_,ho.inter hR,
      ⟨y,hyP,hyR⟩,?_,?_⟩
    · exact fun D hD => (reserve D hD).mono_left hZP
    · intro D hD
      rcases List.mem_cons.mp hD with rfl|h
      · exact hZ
      · exact disks D h
    · intro D hD
      rcases List.mem_cons.mp hD with rfl|h
      · exact hsep.symm.mono inter_subset_right hZA
      · exact (reserve D h).mono_left inter_subset_left
    · intro z hz
      exact (hoff z (hz Z List.mem_cons_self)).trans
        (outside z fun D hD => hz D (List.mem_cons_of_mem _ hD))
  have plus := applyOne 1 1 pos (fun t ht => (indices hev t ht).1)
  have minus := applyOne b (-1) neg (fun t ht => (indices hev t ht).2)
  rcases hα with rfl|rfl
  · simpa [sub_eq_add_neg] using And.intro plus minus
  · simpa [sub_eq_add_neg] using And.intro minus plus

end Surgery

theorem balance : balanceType.{u} := by
  intro m a M N _ _ S T f hm hc hi ht hd e he o
  obtain ⟨B⟩ := SubbundleResults.immersion S T f hi
  let := (normal B).topology
  obtain ⟨w,p,hp,hr,count⟩ := simultaneous B e he NormalParity.parity hm hc hi.1 ht hd
  obtain ⟨r,h,ho⟩ := invariant S T f hm hc hi B e he o
  have hs := (h p hr r).mpr rfl
  by_cases hz : r = 0
  · subst r
    exact ⟨f,fun _ => rfl,hi,ht,hd,B,p,hr,hs⟩
  have notOdd : ¬Odd m := fun h => hz (ho h)
  have hev : Even m := Nat.not_odd_iff_even.mp notOdd
  have hn : Nonempty M := by
    by_contra hempty
    obtain ⟨Z,t,_,_,rfl⟩ := hs
    exact hz (Finset.sum_eq_zero (fun x _ => (hempty ⟨x⟩).elim))
  obtain ⟨k,hk⟩ := evenSum B o p hs count
  have init : onDisjointDisks S f f := by
    refine ⟨[],Set.univ,by simp,by simp,isOpen_univ,Set.univ_nonempty,by simp,fun _ _ => rfl⟩
  have start : attainable S T e he o w f r := ⟨f,init,hi,ht,hd,B,p,hp,hr,hs⟩
  rw [hk] at start
  obtain ⟨g,_,hg,htr,hdd,C,q,_,hq,hzero⟩ := iterateChanges _
    (insertStep e he o w f Kink.localKink hm hc hev) k start
  exact ⟨g,fun h => (notOdd h).elim,hg,htr,hdd,C,q,hq,hzero⟩

end JointTopology.NormalIndex
